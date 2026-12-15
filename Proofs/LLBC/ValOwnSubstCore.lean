import Proofs.LLBC.ValOwnSubstDepth

/-!
# Step-Indexed Substitution Transport for `evalTyAppPreds` (`LLBC/ValOwnSubstCore.lean`)

`evalOwnNoAddr_subst_dist`, `evalOwnPlace_subst_dist`, `evalShrPlace_subst_dist`,
`evalTyAppPreds_subst`, and the component bi-entailments `evalTyAppPreds_subst_ownNoAddr`,
`evalTyAppPreds_subst_ownPlace`, `evalTyAppPreds_subst_shrPlace`. The `CallWP`-ready
corollaries live in `ValOwnSubst.lean`.
-/
namespace LLBC

local stepindex Nat

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly

/-! ## Step-Indexed Substitution Transport (`evalTyAppPreds_subst`) -/

section StepIndexedSubstitution

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

private theorem inBounds_map_poly_subst {xs : List PolyTyId} {ts : List TyApp} {cs : List Int}
    {trs : List (TraitArg TyApp)} {nt nb : Nat}
    (hbd : ∀ t ∈ ts, t.inBounds nt nb = true)
    (hbdTr : ∀ tr ∈ trs, TyApp.inBounds.inBoundsTraitArg nt nb tr = true) :
    ∀ x ∈ xs.map (fun tid => TyApp.poly tid ts cs trs), x.inBounds nt nb = true := by
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨tid, _, rfl⟩
  rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨hbd, hbdTr⟩

private theorem assocCovered_map_poly_subst {trSub : List (TraitArg TyApp)}
    {assocSub : Nat → Nat → Option TyApp} {xs : List PolyTyId} {ts : List TyApp}
    {cs : List Int} {trs : List (TraitArg TyApp)}
    (hcov : ∀ t ∈ ts, t.AssocCovered trSub assocSub)
    (hcovTr : ∀ tr ∈ trs, TyApp.AssocCovered.AssocCoveredTraitArg trSub assocSub tr) :
    ∀ x ∈ xs.map (fun tid => TyApp.poly tid ts cs trs), x.AssocCovered trSub assocSub := by
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨tid, _, rfl⟩
  rw [TyApp.assocCovered_poly]
  exact ⟨hcov, hcovTr⟩

private theorem concreteAssocsPolyRoot_map_poly_subst {xs : List PolyTyId} {ts : List TyApp}
    {cs : List Int} {trs : List (TraitArg TyApp)}
    (hconc : ∀ t ∈ ts, t.ConcreteAssocsPolyRoot)
    (hconcTr : ∀ tr ∈ trs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr) :
    ∀ x ∈ xs.map (fun tid => TyApp.poly tid ts cs trs), x.ConcreteAssocsPolyRoot := by
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨tid, _, rfl⟩
  rw [TyApp.concreteAssocsPolyRoot_poly]
  exact ⟨hconc, hconcTr⟩

private theorem subst_map_poly_subst (tySub : List TyApp) (cSub : List Int)
    (trSub : List (TraitArg TyApp)) (assocSub : Nat → Nat → Option TyApp)
    (xs : List PolyTyId) (ts : List TyApp) (cs : List Int) (trs : List (TraitArg TyApp)) :
    (xs.map (fun tid => TyApp.poly tid ts cs trs)).map (TyApp.subst tySub cSub trSub assocSub) =
      xs.map (fun tid => TyApp.poly tid (ts.map (TyApp.subst tySub cSub trSub assocSub)) cs
        (trs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub))) := by
  simp only [List.map_map, Function.comp_def, TyApp.subst_poly]

private theorem match_resolve_toOption_congr {α : Type _} {e₁ e₂ : Except String α}
    (h : e₁.toOption = e₂.toOption) (f : α → Prop) (d : Prop) :
    (match e₁ with | .ok x => f x | .error _ => d) =
    (match e₂ with | .ok x => f x | .error _ => d) := by
  cases e₁ <;> cases e₂ <;> simp [Except.toOption] at h ⊢
  · simp [h]

private theorem has_resolve_eq_iff_toOption {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} {κ₁ κ₂ : InstCtx T GF pc sem}
    {t₁ t₂ : TyApp} {ty : Ty} {po : PointeeInfo}
    (h : (TyApp.resolve? T pc κ₁ t₁ false 64).toOption.map (fun r => (r.ty, r.pointee)) =
         (TyApp.resolve? T pc κ₂ t₂ false 64).toOption.map (fun r => (r.ty, r.pointee))) :
    (∃ r_a, TyApp.resolve? T pc κ₁ t₁ false 64 = .ok r_a ∧ r_a.ty = ty ∧ r_a.pointee = po) ↔
    (∃ r_a, TyApp.resolve? T pc κ₂ t₂ false 64 = .ok r_a ∧ r_a.ty = ty ∧ r_a.pointee = po) := by
  cases h1 : TyApp.resolve? T pc κ₁ t₁ false 64 <;>
  cases h2 : TyApp.resolve? T pc κ₂ t₂ false 64 <;>
  simp only [h1, h2, Except.toOption, Option.map_none, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at h
  · constructor <;> rintro ⟨_, hx, _⟩ <;> cases hx
  · cases h
  · cases h
  · constructor <;> rintro ⟨_, hx, hty, hpo⟩ <;> simp only [Except.ok.injEq] at hx <;> subst hx
    · exact ⟨_, rfl, by rw [← h.1, hty], by rw [← h.2, hpo]⟩
    · exact ⟨_, rfl, by rw [h.1, hty], by rw [h.2, hpo]⟩

private structure SubstCtx (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc} where
  κ_caller : InstCtx T GF pc sem
  κ_callee : InstCtx T GF pc sem
  tySub : List TyApp
  cSub : List Int
  trSub : List (TraitArg TyApp)
  assocSub : Nat → Nat → Option TyApp
  htyLen : κ_callee.tyArgs.length = tySub.length
  hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
    κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
    ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
      if I.resolvedTy.isPointeeOnly && !allowPo then none
      else some I.resolvedTy
  htrLen : κ_callee.traitArgs.length = trSub.length
  htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
    κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
    TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef
  hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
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
      | _ => True

private structure SubstFuelPreds {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) (kArg aliasFuel : Nat) : Prop where
  htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
    kArg ≤ af → af ≤ max aliasFuel 64 →
    ctx.κ_callee.tyArgs[i]? = some I → ctx.tySub[i]? = some a →
    I.preds = evalStepFuel ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a af
  hassocPreds : ∀ (c aid : Nat), c < ctx.κ_callee.traitArgs.length →
    match ctx.assocSub c aid with
    | some a =>
      ∃ I, ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
        (∀ (af : Nat), kArg ≤ af → af ≤ max aliasFuel 64 →
          I.preds = evalStepFuel ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a af)
    | none =>
      match ctx.trSub[c]? with
      | some (.clause c') =>
        ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          ctx.κ_caller.traitArgs[c']?.bind (·.assocSem aid)
      | _ => True
  htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
    c < ctx.κ_callee.traitArgs.length → ctx.trSub[c]? = some ta →
    match ta with
    | .clause c' =>
      (ctx.assocSub c aid = some (.assoc c' aid)) ∨
      (ctx.assocSub c aid = none ∧
        ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          ctx.κ_caller.traitArgs[c']?.bind (·.assocSem aid))
    | .concrete r assocTys =>
      match (assocTys.find? (·.1 == aid)).map (·.2) with
      | some a =>
        ctx.assocSub c aid = some a ∧
        (∀ (nst : Bool),
          (TyApp.resolve? T pc ctx.κ_caller (a.withNst nst) false 64).toOption.map
              (fun r_a => (r_a.ty, r_a.pointee)) =
            (TyApp.resolve? T pc ctx.κ_caller a false 64).toOption.map
              (fun r_a => (r_a.ty, r_a.pointee))) ∧
        (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
          kArg ≤ af → af ≤ max aliasFuel 64 →
          (concretizesApp ctx.κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
           concretizesApp ctx.κ_caller a v mv af))
      | none =>
        (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
          TyApp.resolve? T pc ctx.κ_callee (.assoc c aid) false 64 = .ok rty →
          ((match ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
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
          ∃ r_a, TyApp.resolve? T pc ctx.κ_callee (.assoc c aid) false 64 = .ok r_a ∧
            r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee)
  htrAssocPreds : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
    c < ctx.κ_callee.traitArgs.length → ctx.trSub[c]? = some ta →
    match ta with
    | .concrete _ assocTys =>
      match (assocTys.find? (·.1 == aid)).map (·.2) with
      | some a =>
        (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
          kArg ≤ af → af ≤ max aliasFuel 64 →
          (evalOwnNoAddr ctx.κ_caller (evalTyAppPreds ctx.κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
           evalOwnNoAddr ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a γt v af)) ∧
        (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
          kArg ≤ af → af ≤ max aliasFuel 64 →
          (evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
           evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a γt p v af)) ∧
        (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
          kArg ≤ af → af ≤ max aliasFuel 64 →
          (evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
           evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a γt q p v af))
      | none =>
        (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
          (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
          TyApp.resolve? T pc ctx.κ_callee (.assoc c aid) false 64 = .ok rty →
          ((match ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
            | some I => I.ownNoAddr γt v
            | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
           (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
            else iprop(⌜False⌝)))) ∧
        (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
          (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
          TyApp.resolve? T pc ctx.κ_callee (.assoc c aid) false 64 = .ok rty →
          ((match ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
            | some I => I.ownPlace γt p v
            | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
           (if isPureScalarTy rty.ty then
             iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
               concretizesResolvedTy T pc rty.ty v mv)
            else iprop(⌜False⌝)))) ∧
        (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
          TyApp.resolve? T pc ctx.κ_callee (.assoc c aid) false 64 = .ok rty →
          ((match ctx.κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
            | some I => I.shrPlace γt q p v
            | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
           (if isPureScalarTy rty.ty then
             iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
               concretizesResolvedTy T pc rty.ty v mv)
            else iprop(⌜False⌝))))
    | .clause _ => True

section Helpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

omit [LLBCBaseGS GF] in
private theorem later_distLater_ownPlace_subst {n : Nat}
    {P₁ P₂ : SemTyPreds GF} (hdist : OFE.DistLater n P₁ P₂)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    iprop(▷ P₁.ownPlace γt p v) ≡{n}≡ iprop(▷ P₂.ownPlace γt p v) :=
  (BILaterContractive.toContractive (PROP := IProp GF)).distLater_dist fun m hm =>
    (SemTyPreds.dist_iff.mp (hdist m hm)).2.2.1 γt p v

omit [LLBCBaseGS GF] in
private theorem later_distLater_shrPlace_subst {n : Nat}
    {P₁ P₂ : SemTyPreds GF} (hdist : OFE.DistLater n P₁ P₂)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    iprop(▷ P₁.shrPlace γt q p v) ≡{n}≡ iprop(▷ P₂.shrPlace γt q p v) :=
  (BILaterContractive.toContractive (PROP := IProp GF)).distLater_dist fun m hm =>
    (SemTyPreds.dist_iff.mp (hdist m hm)).2.2.2 γt q p v

omit [LLBCBaseGS GF] in
private theorem later_distLater_ownNoAddr_subst {n : Nat}
    {P₁ P₂ : SemTyPreds GF} (hdist : OFE.DistLater n P₁ P₂)
    (γt : LLBCThreadId) (v : LLBCVal) :
    iprop(▷ P₁.ownNoAddr γt v) ≡{n}≡ iprop(▷ P₂.ownNoAddr γt v) :=
  (BILaterContractive.toContractive (PROP := IProp GF)).distLater_dist fun m hm =>
    (SemTyPreds.dist_iff.mp (hdist m hm)).2.1 γt v

private theorem SubstFuelPreds.mono {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {ctx : SubstCtx T pc (sem := sem)} {kArg af₁ af₂ : Nat}
    (hle : max af₁ 64 ≤ max af₂ 64)
    (hf : SubstFuelPreds ctx kArg af₂) : SubstFuelPreds ctx kArg af₁ where
  htyPreds i I a af hlo hhi := hf.htyPreds i I a af hlo (Nat.le_trans hhi hle)
  hassocPreds c aid hc := by
    have hs := hf.hassocPreds c aid hc
    cases ha : ctx.assocSub c aid with
    | none => rw [ha] at hs; exact hs
    | some a =>
      rw [ha] at hs
      obtain ⟨I, hI, hp⟩ := hs
      exact ⟨I, hI, fun af hlo hhi => hp af hlo (Nat.le_trans hhi hle)⟩
  htrAssoc c ta aid hc hta := by
    have h1 := hf.htrAssoc c ta aid hc hta
    cases ta with
    | clause _ => exact h1
    | concrete r assocTys =>
      dsimp only at h1 ⊢
      cases hm : (assocTys.find? (·.1 == aid)).map (·.2) with
      | none => simp only [hm] at h1 ⊢; exact h1
      | some a =>
        simp only [hm] at h1 ⊢
        exact ⟨h1.1, h1.2.1, fun nst v mv af hlo hhi => h1.2.2 nst v mv af hlo (Nat.le_trans hhi hle)⟩
  htrAssocPreds c ta aid hc hta := by
    have h1 := hf.htrAssocPreds c ta aid hc hta
    cases ta with
    | clause _ => exact h1
    | concrete r assocTys =>
      dsimp only at h1 ⊢
      cases hm : (assocTys.find? (·.1 == aid)).map (·.2) with
      | none => simp only [hm] at h1 ⊢; exact h1
      | some a =>
        simp only [hm] at h1 ⊢
        exact ⟨fun nst γt v af hlo hhi => h1.1 nst γt v af hlo (Nat.le_trans hhi hle),
          fun nst γt p v af hlo hhi => h1.2.1 nst γt p v af hlo (Nat.le_trans hhi hle),
          fun nst γt q p v af hlo hhi => h1.2.2 nst γt q p v af hlo (Nat.le_trans hhi hle)⟩

private theorem SubstFuelPreds.to64 {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {ctx : SubstCtx T pc (sem := sem)} {kArg aliasFuel : Nat}
    (hf : SubstFuelPreds ctx kArg aliasFuel) : SubstFuelPreds ctx kArg 64 :=
  hf.mono (by omega)

private theorem SubstFuelPreds.toPred {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {ctx : SubstCtx T pc (sem := sem)} {kArg aliasFuel' : Nat}
    (hf : SubstFuelPreds ctx kArg (aliasFuel' + 1)) : SubstFuelPreds ctx kArg aliasFuel' :=
  hf.mono (by omega)

private theorem SubstFuelPreds.concretizesApp_subst {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) {kArg aliasFuel : Nat}
    (hf : SubstFuelPreds ctx kArg aliasFuel)
    (kCallee structFuel : Nat) (hk : kCallee + kArg ≤ aliasFuel)
    (t : TyApp) (v : LLBCVal) (mv : MrValue)
    (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
    (hcov : t.AssocCovered ctx.trSub ctx.assocSub)
    (hconc : t.ConcreteAssocsPolyRoot)
    (hdepth : TyApp.aliasDepthLe pc.bundle t kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
    concretizesApp ctx.κ_callee t v mv aliasFuel ⊣⊢@{IProp GF}
      concretizesApp ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) v mv aliasFuel :=
  LLBC.concretizesApp_subst pc ctx.κ_caller ctx.κ_callee ctx.tySub ctx.cSub ctx.trSub ctx.assocSub
    aliasFuel kCallee kArg structFuel hk ctx.htyLen ctx.hty
    (fun i I a v' mv' af hlo hhi h1 h2 =>
      BIBase.BiEntails.of_eq (congrArg (fun P => P.concretizes v' mv') (hf.htyPreds i I a af hlo hhi h1 h2)))
    ctx.htrLen ctx.htr ctx.hassoc
    (fun c aid hc => by
      have hs := hf.hassocPreds c aid hc
      cases ha : ctx.assocSub c aid with
      | none => rw [ha] at hs; exact hs
      | some a =>
        rw [ha] at hs
        obtain ⟨I, hI, hp⟩ := hs
        exact ⟨I, hI, fun v' mv' af hlo hhi =>
          BIBase.BiEntails.of_eq (congrArg (fun P => P.concretizes v' mv') (hp af hlo hhi))⟩)
    hf.htrAssoc t v mv hbd hcov hconc hdepth

private theorem SubstFuelPreds.concretizesList_subst {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) {kArg aliasFuel : Nat}
    (hf : SubstFuelPreds ctx kArg aliasFuel)
    (kCallee structFuel : Nat) (hk : kCallee + kArg ≤ aliasFuel)
    (ts : List TyApp) (vs : List LLBCVal) (mvs : List MrValue)
    (hbd : ∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
    (hcov : ∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub)
    (hconc : ∀ t ∈ ts, t.ConcreteAssocsPolyRoot)
    (hdepth : ∀ t ∈ ts, TyApp.aliasDepthLe pc.bundle t kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
    concretizesList ctx.κ_callee aliasFuel ts vs mvs ⊣⊢@{IProp GF}
      concretizesList ctx.κ_caller aliasFuel
        (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) vs mvs :=
  LLBC.concretizesList_subst pc ctx.κ_caller ctx.κ_callee ctx.tySub ctx.cSub ctx.trSub ctx.assocSub
    aliasFuel kCallee kArg structFuel hk ctx.htyLen ctx.hty
    (fun i I a v' mv' af hlo hhi h1 h2 =>
      BIBase.BiEntails.of_eq (congrArg (fun P => P.concretizes v' mv') (hf.htyPreds i I a af hlo hhi h1 h2)))
    ctx.htrLen ctx.htr ctx.hassoc
    (fun c aid hc => by
      have hs := hf.hassocPreds c aid hc
      cases ha : ctx.assocSub c aid with
      | none => rw [ha] at hs; exact hs
      | some a =>
        rw [ha] at hs
        obtain ⟨I, hI, hp⟩ := hs
        exact ⟨I, hI, fun v' mv' af hlo hhi =>
          BIBase.BiEntails.of_eq (congrArg (fun P => P.concretizes v' mv') (hp af hlo hhi))⟩)
    hf.htrAssoc ts vs mvs hbd hcov hconc hdepth

omit [LLBCBaseGS GF] in
private theorem customAdt_argPreds_fst_subst
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp)
    (f₁ f₂ : TyApp × ResolvedTy → ResolvedTy × SemTyPreds GF)
    (hf₁ : ∀ x, (f₁ x).1 = x.2) (hf₂ : ∀ x, (f₂ x).1 = x.2) :
    ∀ (subApps : List TyApp) (rSub : List ResolvedTy),
      ((subApps.zip rSub).map f₁).map (·.1) =
        (((subApps.map (TyApp.subst tySub cSub trSub assocSub)).zip rSub).map f₂).map (·.1)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: subApps', r :: rSub' => by
    simp only [List.map_cons, List.zip_cons_cons, hf₁ (a, r),
      hf₂ (a.subst tySub cSub trSub assocSub, r),
      customAdt_argPreds_fst_subst tySub cSub trSub assocSub f₁ f₂ hf₁ hf₂ subApps' rSub']

private theorem evalStep_customAdt_subst_dist {n kArg : Nat}
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) (hf : SubstFuelPreds ctx kArg 64)
    (hΦ : ∀ (kC sf : Nat) (t : TyApp),
      kC + kArg ≤ 64 →
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
      OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
        (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
    (entry : SemAdtEntry T GF pc)
    (subApps : List TyApp) (rSub : List ResolvedTy) (mConsts' : List Int) (rty : ResolvedTy)
    (kSub sfSub : Nat) (hkSub : kSub + kArg ≤ 64)
    (hbd : ∀ a ∈ subApps, a.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
    (hcov : ∀ a ∈ subApps, a.AssocCovered ctx.trSub ctx.assocSub)
    (hconc : ∀ a ∈ subApps, a.ConcreteAssocsPolyRoot)
    (hdepth : ∀ a ∈ subApps, TyApp.evalAliasDepthLe pc.bundle a kSub
      (fun id => (sem.adtEnv id).map (·.isContractive)) sfSub = true) :
    entry.mkPreds ((subApps.zip rSub).map fun (a, r) =>
      (r, if entry.isContractive then
          { evalTyAppPreds ctx.κ_callee a with concretizes := concretizesApp ctx.κ_callee a }
        else
          { (evalTyAppPreds ctx.κ_callee a).later with concretizes := concretizesApp ctx.κ_callee a }))
      mConsts' rty ≡{n}≡
    entry.mkPreds (((subApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)).zip rSub).map fun (a, r) =>
      (r, if entry.isContractive then
          { evalTyAppPreds ctx.κ_caller a with concretizes := concretizesApp ctx.κ_caller a }
        else
          { (evalTyAppPreds ctx.κ_caller a).later with concretizes := concretizesApp ctx.κ_caller a }))
      mConsts' rty := by
  have hconcr : ∀ a, a ∈ subApps →
      ∀ v mv, concretizesApp ctx.κ_callee a v mv 64 =
        concretizesApp ctx.κ_caller (a.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) v mv 64 :=
    fun a ha v mv => BIBase.BiEntails.to_eq (hf.concretizesApp_subst ctx kSub sfSub hkSub a v mv
      (hbd a ha) (hcov a ha) (hconc a ha)
      (TyApp.evalAliasDepthLe_implies_aliasDepthLe pc.bundle _ kSub sfSub a (hdepth a ha)))
  cases hc : entry.isContractive
  · have hfst := customAdt_argPreds_fst_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub
      (fun (a, r) => (r, if false then
          { evalTyAppPreds ctx.κ_callee a with concretizes := concretizesApp ctx.κ_callee a }
        else
          { (evalTyAppPreds ctx.κ_callee a).later with concretizes := concretizesApp ctx.κ_callee a }))
      (fun (a, r) => (r, if false then
          { evalTyAppPreds ctx.κ_caller a with concretizes := concretizesApp ctx.κ_caller a }
        else
          { (evalTyAppPreds ctx.κ_caller a).later with concretizes := concretizesApp ctx.κ_caller a }))
      (fun _ => rfl) (fun _ => rfl) subApps rSub
    refine entry.mkPreds_ne hfst ?_
    clear hfst
    induction subApps generalizing rSub with
    | nil => cases rSub <;> exact .nil
    | cons a subApps' ih =>
      cases rSub with
      | nil => exact .nil
      | cons r rSub' =>
        simp only [List.map_cons, List.zip_cons_cons, Bool.false_eq_true, ↓reduceIte]
        refine .cons ?_ (ih rSub'
          (fun x hx => hbd x (List.mem_cons_of_mem _ hx))
          (fun x hx => hcov x (List.mem_cons_of_mem _ hx))
          (fun x hx => hconc x (List.mem_cons_of_mem _ hx))
          (fun x hx => hdepth x (List.mem_cons_of_mem _ hx))
          (fun x hx => hconcr x (List.mem_cons_of_mem _ hx)))
        have ha_mem : a ∈ a :: subApps' := by simp
        have hdist := hΦ kSub sfSub a hkSub
          (hbd a ha_mem) (hcov a ha_mem) (hconc a ha_mem) (hdepth a ha_mem)
        rw [SemTyPreds.dist_iff]
        refine ⟨fun v mv => OFE.Dist.of_eq (hconcr a ha_mem v mv),
          fun γt v => later_distLater_ownNoAddr_subst hdist γt v,
          fun γt p v => later_distLater_ownPlace_subst hdist γt p v,
          fun γt q p v => later_distLater_shrPlace_subst hdist γt q p v⟩
  · have hfst := customAdt_argPreds_fst_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub
      (fun (a, r) => (r, if true then
          { evalTyAppPreds ctx.κ_callee a with concretizes := concretizesApp ctx.κ_callee a }
        else
          { (evalTyAppPreds ctx.κ_callee a).later with concretizes := concretizesApp ctx.κ_callee a }))
      (fun (a, r) => (r, if true then
          { evalTyAppPreds ctx.κ_caller a with concretizes := concretizesApp ctx.κ_caller a }
        else
          { (evalTyAppPreds ctx.κ_caller a).later with concretizes := concretizesApp ctx.κ_caller a }))
      (fun _ => rfl) (fun _ => rfl) subApps rSub
    refine entry.mkPreds_contractive hc hfst ?_
    clear hfst
    induction subApps generalizing rSub with
    | nil => cases rSub <;> exact .nil
    | cons a subApps' ih =>
      cases rSub with
      | nil => exact .nil
      | cons r rSub' =>
        simp only [List.map_cons, List.zip_cons_cons, ↓reduceIte]
        refine .cons ?_ (ih rSub'
          (fun x hx => hbd x (List.mem_cons_of_mem _ hx))
          (fun x hx => hcov x (List.mem_cons_of_mem _ hx))
          (fun x hx => hconc x (List.mem_cons_of_mem _ hx))
          (fun x hx => hdepth x (List.mem_cons_of_mem _ hx))
          (fun x hx => hconcr x (List.mem_cons_of_mem _ hx)))
        have ha_mem : a ∈ a :: subApps' := by simp
        intro m hm
        have hdist := SemTyPreds.dist_iff.mp
          (hΦ kSub sfSub a hkSub (hbd a ha_mem) (hcov a ha_mem) (hconc a ha_mem) (hdepth a ha_mem) m hm)
        rw [SemTyPreds.dist_iff]
        refine ⟨fun v mv => OFE.Dist.of_eq (hconcr a ha_mem v mv),
          hdist.2.1, hdist.2.2.1, hdist.2.2.2⟩

private noncomputable def evalOwnNoAddrAdtBody
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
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
      | af' + 1 =>
        guardAliasResolve
          (TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty)
          (fAlias inner subApps mConsts' subTrArgs af')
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
          | .Union _ => iprop(∃ cs : List (List ByteVal), ⌜v = LLBCVal.union cs⌝)
          | .Opaque | .Alias _ => iprop(⌜False⌝)
  | _, _ => iprop(⌜False⌝)

private theorem evalOwnNoAddr_adt_subst_dist {n kArg : Nat}
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) {aliasFuel : Nat}
    (kCallee structFuel : Nat) (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
    (hf : SubstFuelPreds ctx kArg aliasFuel)
    (hΦ : ∀ (kC sf : Nat) (t : TyApp),
      kC + kArg ≤ 64 →
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
      OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
        (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
    (rty : ResolvedTy) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (v : LLBCVal)
    (id : PolyTyId) (declId : Nat) (tArgs : List PolyTyId) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (hpty : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hbd : ∀ a ∈ tyApps, a.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
    (hbdTr : ∀ tr ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length tr = true)
    (hcov : ∀ a ∈ tyApps, a.AssocCovered ctx.trSub ctx.assocSub)
    (hcovTr : ∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr)
    (hconc : ∀ a ∈ tyApps, a.ConcreteAssocsPolyRoot)
    (hconcTr : ∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr)
    (nst : Bool := true)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs) kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (fAlias₁ fAlias₂ : PolyTyId → List TyApp → List Int → List (TraitArg TyApp) → Nat → IProp GF)
    (fBox₁ fBox₂ : TyApp → MrPlace → LLBCVal → IProp GF)
    (fList₁ fList₂ : List TyApp → List LLBCVal → IProp GF)
    (hAlias : ∀ inner subApps mConsts' subTrArgs af' kC',
      aliasFuel = af' + 1 → kCallee = kC' + 1 →
      (∀ x ∈ subApps, x.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) →
      (∀ tr ∈ subTrArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length tr = true) →
      (∀ x ∈ subApps, x.AssocCovered ctx.trSub ctx.assocSub) →
      (∀ tr ∈ subTrArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr) →
      (∀ x ∈ subApps, x.ConcreteAssocsPolyRoot) →
      (∀ tr ∈ subTrArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr) →
      TyApp.evalAliasDepthLe pc.bundle (TyApp.polyWith nst inner subApps mConsts' subTrArgs) kC'
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true →
      fAlias₁ inner subApps mConsts' subTrArgs af' ≡{n}≡
        fAlias₂ inner (subApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) mConsts'
          (subTrArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) af')
    (hBox : ∀ innerApp p' inner_v sf',
      structFuel = sf' + 1 →
      innerApp.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      innerApp.AssocCovered ctx.trSub ctx.assocSub →
      innerApp.ConcreteAssocsPolyRoot →
      TyApp.evalAliasDepthLe pc.bundle innerApp kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) sf' = true →
      sizeOf inner_v < sizeOf v →
      fBox₁ innerApp p' inner_v ≡{n}≡ fBox₂ (innerApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) p' inner_v)
    (hList : ∀ ts vs sf',
      structFuel = sf' + 1 →
      (∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) →
      (∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub) →
      (∀ t ∈ ts, t.ConcreteAssocsPolyRoot) →
      (∀ t ∈ ts, TyApp.evalAliasDepthLe pc.bundle t kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) sf' = true) →
      sizeOf vs < sizeOf v →
      fList₁ ts vs ≡{n}≡ fList₂ (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) vs) :
    evalOwnNoAddrAdtBody ctx.κ_callee (evalTyAppPreds ctx.κ_callee) fAlias₁ fBox₁ fList₁
      rty rTys tyApps cArgs rTrs trArgs γt v aliasFuel declId tArgs cArgs' trArgs' nst ≡{n}≡
    evalOwnNoAddrAdtBody ctx.κ_caller (evalTyAppPreds ctx.κ_caller) fAlias₂ fBox₂ fList₂
      rty rTys (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
      cArgs rTrs (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
      γt v aliasFuel declId tArgs cArgs' trArgs' nst := by
  rw [TyApp.evalAliasDepthLe_polyWith] at hdepth
  unfold TyApp.evalAliasDepthLe at hdepth
  rw [hpty] at hdepth; dsimp only at hdepth
  unfold evalOwnNoAddrAdtBody
  dsimp only
  cases hadt : findAdt? pc.bundle declId with
  | error _ => exact .rfl
  | ok adt =>
    rw [hadt] at hdepth; dsimp only at hdepth
    cases hct : resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
    | error _ => exact .rfl
    | ok cr =>
      rcases cr with ⟨mConsts', rTraits'⟩
      dsimp only
      have hsubBd := mkAdtSubApps_inBounds (cArgs := cArgs) pc.bundle adt tArgs hbd hbdTr nst
      have hsubTrBd := buildTraitArgs_inBounds (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hbd hbdTr
      have hsubCov := mkAdtSubApps_assocCovered (cArgs := cArgs) pc.bundle adt tArgs hcov hcovTr nst
      have hsubTrCov := buildTraitArgs_assocCovered (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hcov hcovTr
      have hsubConc := mkAdtSubApps_concreteAssocsPolyRoot (cArgs := cArgs) pc.bundle adt tArgs hconc hconcTr nst
      have hsubTrConc := buildTraitArgs_concreteAssocsPolyRoot (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hconc hconcTr
      have hct' : resolveConstsAndTraits T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
          .ok (mConsts', rTraits') := hct
      have hsubEq := TyApp.resolveList?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true hsubBd hsubCov
      rw [mkAdtSubApps_subst (needSelfTrees := nst)] at hsubEq
      by_cases hal : ∃ inner, adt.kind = .Alias inner
      · rcases hal with ⟨inner, hkind⟩
        simp only [hkind] at hdepth ⊢
        cases hkC : kCallee with
        | zero => rw [hkC] at hdepth; cases hdepth
        | succ kC' =>
          rw [hkC] at hdepth; dsimp only at hdepth
          cases haf : aliasFuel with
          | zero => omega
          | succ af' =>
            rw [← TyApp.evalAliasDepthLe_adt_member_eq pc.bundle
              { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
              adt inner tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
              kC' (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel nst nst hct'] at hdepth
            have hbodyBd : (TyApp.polyWith nst inner
                (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')).inBounds
                ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
              rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
              exact ⟨hsubBd, hsubTrBd⟩
            have hbodyCov : (TyApp.polyWith nst inner
                (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')).AssocCovered
                ctx.trSub ctx.assocSub := by
              rw [TyApp.assocCovered_polyWith]; exact ⟨hsubCov, hsubTrCov⟩
            have hresInner := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
              ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
              ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
              (TyApp.polyWith nst inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
              false hbodyBd hbodyCov
            simp only [TyApp.subst_polyWith] at hresInner
            rw [← mkAdtSubApps_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle adt tArgs tyApps cArgs trArgs nst,
              ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits']
            have hpureEq :
                (TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst inner
                  (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                  (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) false 64 = .ok rty) =
                (TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst inner
                  ((mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst).map
                    (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) mConsts'
                  ((buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits').map
                    (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 = .ok rty) := by
              apply propext
              cases hL1 : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst inner
                  (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                  (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) false 64 <;>
              cases hR1 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst inner
                  ((mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst).map
                    (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) mConsts'
                  ((buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits').map
                    (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 <;>
              simp [hL1, hR1, Except.toOption] at hresInner ⊢
              · simp [hresInner]
            exact guardAliasResolve_dist_congr hpureEq
              (hAlias inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits') af' kC'
                haf hkC hsubBd hsubTrBd hsubCov hsubTrCov hsubConc hsubTrConc hdepth)
      · have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun inner h => hal ⟨inner, h⟩
        have hmatch : ∀ {α : Type _} (x : PolyTyId → α) (y : α),
            (match adt.kind with | .Alias inner => x inner | _ => y) = y := by
          intro α x y
          cases hk' : adt.kind with
          | Alias inner => exact absurd hk' (hnotAlias inner)
          | _ => rfl
        rw [hmatch, hmatch]
        split at hdepth
        · rename_i inner hkind; exact absurd hkind (hnotAlias inner)
        cases he : sem.adtEnv declId with
        | some entry =>
          simp only [he, Option.map_some] at hdepth
          cases hr1 : TyApp.resolveList? T pc ctx.κ_callee
              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 with
          | error _ =>
            cases hr2 : TyApp.resolveList? T pc ctx.κ_caller
                (mkAdtSubApps pc.bundle adt tArgs
                  (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) nst) true 64 with
            | error _ => exact .rfl
            | ok _ => rw [hr1, hr2] at hsubEq; simp [Except.toOption] at hsubEq
          | ok rSub =>
            cases hr2 : TyApp.resolveList? T pc ctx.κ_caller
                (mkAdtSubApps pc.bundle adt tArgs
                  (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) nst) true 64 with
            | error _ => rw [hr1, hr2] at hsubEq; simp [Except.toOption] at hsubEq
            | ok rSub' =>
              rw [hr1, hr2] at hsubEq; simp only [Except.toOption, Option.some.injEq] at hsubEq
              subst hsubEq
              rw [← mkAdtSubApps_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle adt tArgs tyApps cArgs trArgs nst]
              cases hcontr : entry.isContractive
              · rw [hcontr] at hdepth
                cases hkC : kCallee with
                | zero => rw [hkC] at hdepth; cases hdepth
                | succ kC' =>
                  rw [hkC] at hdepth; dsimp only at hdepth
                  rw [List.all_eq_true] at hdepth
                  have hsubDepth := TyApp.evalAliasDepthLe_mem_mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
                    kC' _ structFuel nst hdepth
                  exact (SemTyPreds.dist_iff.mp
                    (evalStep_customAdt_subst_dist ctx hf.to64 hΦ entry _ rSub mConsts' rty
                      kC' structFuel (by omega) hsubBd hsubCov hsubConc hsubDepth)).2.1 γt v
              · rw [hcontr] at hdepth
                cases hsf : structFuel with
                | zero => rw [hsf] at hdepth; cases hdepth
                | succ sf' =>
                  rw [hsf] at hdepth; dsimp only at hdepth
                  rw [List.all_eq_true] at hdepth
                  have hsubDepth := TyApp.evalAliasDepthLe_mem_mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
                    kCallee _ sf' nst hdepth
                  exact (SemTyPreds.dist_iff.mp
                    (evalStep_customAdt_subst_dist ctx hf.to64 hΦ entry _ rSub mConsts' rty
                      kCallee sf' (by omega) hsubBd hsubCov hsubConc hsubDepth)).2.1 γt v
        | none =>
          simp only [he, Option.map_none] at hdepth
          by_cases hbox : adt.isBox
          · simp only [hbox, ↓reduceIte] at hdepth ⊢
            cases h0 : tArgs[0]? with
            | none => dsimp only; exact .rfl
            | some inner =>
              rw [h0] at hdepth; dsimp only at hdepth ⊢
              cases hsf : structFuel with
              | zero => rw [hsf] at hdepth; cases hdepth
              | succ sf' =>
                rw [hsf] at hdepth; dsimp only at hdepth
                have hinnerBd : (TyApp.poly inner tyApps cArgs trArgs).inBounds
                    ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                  rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact ⟨hbd, hbdTr⟩
                have hinnerCov : (TyApp.poly inner tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub := by
                  rw [TyApp.assocCovered_poly]; exact ⟨hcov, hcovTr⟩
                have hinnerConc : (TyApp.poly inner tyApps cArgs trArgs).ConcreteAssocsPolyRoot := by
                  rw [TyApp.concreteAssocsPolyRoot_poly]; exact ⟨hconc, hconcTr⟩
                have hinnerEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                  ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                  (.poly inner tyApps cArgs trArgs) false hinnerBd hinnerCov
                rw [TyApp.subst_poly] at hinnerEq
                cases v with
                | box p' inner_v =>
                  dsimp only
                  refine exists_ne fun id' => exists_ne fun sz => exists_ne fun al => ?_
                  refine sep_ne.ne (OFE.Dist.of_eq (congrArg
                    (fun P => iprop(⌜p'.ptr.thin_pointer.provenance = some (id', ()) ∧
                      p'.ptr.metadata = none ∧ p'.aligned = true ∧
                      0 < p'.ptr.thin_pointer.addr ∧
                      al.isAligned p'.ptr.thin_pointer.addr = true ∧ P⌝ : IProp GF)) ?_))
                    (sep_ne.ne .rfl ?_)
                  · cases hr1 : TyApp.resolve? T pc ctx.κ_callee (.poly inner tyApps cArgs trArgs) false 64 <;>
                    cases hr2 : TyApp.resolve? T pc ctx.κ_caller (.poly inner
                      (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                      (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 <;>
                    simp only [hr1, hr2, Except.toOption, Option.some.injEq] at hinnerEq <;>
                    cases hinnerEq <;> rfl
                  · simpa [TyApp.subst_poly] using
                      hBox (.poly inner tyApps cArgs trArgs) p' inner_v sf' hsf
                        hinnerBd hinnerCov hinnerConc hdepth
                        (by simp only [LLBCVal.box.sizeOf_spec]; omega)
                | _ => exact .rfl
          · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
            simp only [hboxf, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
            by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
            · simp only [hucp, ↓reduceIte]; exact .rfl
            · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
              simp only [hucpf, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
              cases hkind : adt.kind with
              | Struct fields =>
                rw [hkind] at hdepth; dsimp only at hdepth ⊢
                cases hsf : structFuel with
                | zero => rw [hsf] at hdepth; cases hdepth
                | succ sf' =>
                  rw [hsf] at hdepth; dsimp only at hdepth
                  rw [List.all_eq_true] at hdepth
                  cases rty.ty with
                  | Tuple _ _ tail =>
                    cases tail with
                    | some _ => exact .rfl
                    | none =>
                      cases v with
                      | tuple vs =>
                        refine sep_ne.ne .rfl ?_
                        rw [← mkAdtSubApps_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle adt tArgs tyApps cArgs trArgs nst,
                          ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                          ← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub fields
                            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                        exact hList _ vs sf' hsf
                          (inBounds_map_poly_subst hsubBd hsubTrBd)
                          (assocCovered_map_poly_subst hsubCov hsubTrCov)
                          (concreteAssocsPolyRoot_map_poly_subst hsubConc hsubTrConc)
                          (fun u hu => by
                            simp only [List.mem_map] at hu; rcases hu with ⟨fid, hfid, rfl⟩
                            have hadtEq := TyApp.evalAliasDepthLe_adt_member_eq pc.bundle
                              { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                              adt fid tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                              kCallee (fun id => (sem.adtEnv id).map (·.isContractive)) sf' true nst hct'
                            dsimp only [TyApp.polyWith] at hadtEq
                            simp only [↓reduceIte] at hadtEq
                            rw [hadtEq]
                            exact hdepth fid hfid)
                          (by simp only [LLBCVal.tuple.sizeOf_spec]; omega)
                      | _ => exact .rfl
                  | _ => exact .rfl
              | Enum variants =>
                rw [hkind] at hdepth; dsimp only at hdepth ⊢
                cases hsf : structFuel with
                | zero => rw [hsf] at hdepth; cases hdepth
                | succ sf' =>
                  rw [hsf] at hdepth; dsimp only at hdepth
                  rw [List.all_eq_true] at hdepth
                  cases rty.ty with
                  | Enum vmap _ _ _ _ =>
                    cases v with
                    | variant d vs =>
                      dsimp only
                      cases hfind : variants.find? (fun (_, vd, _) => vd == d) with
                      | none => exact .rfl
                      | some vf =>
                        rcases vf with ⟨vn, vd, vFields⟩
                        cases vmap.get d with
                        | none => exact .rfl
                        | some _ =>
                          have hmem := List.mem_of_find?_eq_some hfind
                          have hvDepth := List.all_eq_true.mp (hdepth (vn, vd, vFields) hmem)
                          dsimp only at hvDepth
                          refine sep_ne.ne .rfl ?_
                          rw [← mkAdtSubApps_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle adt tArgs tyApps cArgs trArgs nst,
                            ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                            ← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub vFields
                              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                              (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                          exact hList _ vs sf' hsf
                            (inBounds_map_poly_subst hsubBd hsubTrBd)
                            (assocCovered_map_poly_subst hsubCov hsubTrCov)
                            (concreteAssocsPolyRoot_map_poly_subst hsubConc hsubTrConc)
                            (fun u hu => by
                              simp only [List.mem_map] at hu; rcases hu with ⟨fid, hfid, rfl⟩
                              have hadtEq := TyApp.evalAliasDepthLe_adt_member_eq pc.bundle
                                { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                                adt fid tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                                kCallee (fun id => (sem.adtEnv id).map (·.isContractive)) sf' true nst hct'
                              dsimp only [TyApp.polyWith] at hadtEq
                              simp only [↓reduceIte] at hadtEq
                              rw [hadtEq]
                              exact hvDepth fid hfid)
                            (by simp only [LLBCVal.variant.sizeOf_spec]; omega)
                    | _ => exact .rfl
                  | _ => exact .rfl
              | Union _ | Opaque => exact .rfl
              | Alias inner => exact absurd hkind (hnotAlias inner)

private noncomputable def evalOwnPlaceAdtBody
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (fAlias : PolyTyId → List TyApp → List Int → List (TraitArg TyApp) → Nat → IProp GF)
    (fBox : TyApp → MrPlace → LLBCVal → IProp GF)
    (fFields : List TyApp → List (Offset × Ty) → List LLBCVal → IProp GF)
    (fList : List TyApp → List LLBCVal → IProp GF)
    (rty : ResolvedTy) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat)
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
      | af' + 1 =>
        guardAliasResolve
          (TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty)
          (fAlias inner subApps mConsts' subTrArgs af')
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

private theorem evalOwnPlace_adt_subst_dist {n kArg : Nat}
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) {aliasFuel : Nat}
    (kCallee structFuel : Nat) (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
    (hf : SubstFuelPreds ctx kArg aliasFuel)
    (hΦ : ∀ (kC sf : Nat) (t : TyApp),
      kC + kArg ≤ 64 →
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
      OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
        (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
    (rty : ResolvedTy) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (id : PolyTyId) (declId : Nat) (tArgs : List PolyTyId) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (hpty : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hbd : ∀ a ∈ tyApps, a.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
    (hbdTr : ∀ tr ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length tr = true)
    (hcov : ∀ a ∈ tyApps, a.AssocCovered ctx.trSub ctx.assocSub)
    (hcovTr : ∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr)
    (hconc : ∀ a ∈ tyApps, a.ConcreteAssocsPolyRoot)
    (hconcTr : ∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr)
    (nst : Bool := true)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs) kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (fAlias₁ fAlias₂ : PolyTyId → List TyApp → List Int → List (TraitArg TyApp) → Nat → IProp GF)
    (fBox₁ fBox₂ : TyApp → MrPlace → LLBCVal → IProp GF)
    (fFields₁ fFields₂ : List TyApp → List (Offset × Ty) → List LLBCVal → IProp GF)
    (fList₁ fList₂ : List TyApp → List LLBCVal → IProp GF)
    (hAlias : ∀ inner subApps mConsts' subTrArgs af' kC',
      aliasFuel = af' + 1 → kCallee = kC' + 1 →
      (∀ x ∈ subApps, x.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) →
      (∀ tr ∈ subTrArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length tr = true) →
      (∀ x ∈ subApps, x.AssocCovered ctx.trSub ctx.assocSub) →
      (∀ tr ∈ subTrArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr) →
      (∀ x ∈ subApps, x.ConcreteAssocsPolyRoot) →
      (∀ tr ∈ subTrArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr) →
      TyApp.evalAliasDepthLe pc.bundle (TyApp.polyWith nst inner subApps mConsts' subTrArgs) kC'
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true →
      fAlias₁ inner subApps mConsts' subTrArgs af' ≡{n}≡
        fAlias₂ inner (subApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) mConsts'
          (subTrArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) af')
    (hBox : ∀ innerApp p' inner_v sf',
      structFuel = sf' + 1 →
      innerApp.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      innerApp.AssocCovered ctx.trSub ctx.assocSub →
      innerApp.ConcreteAssocsPolyRoot →
      TyApp.evalAliasDepthLe pc.bundle innerApp kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) sf' = true →
      sizeOf inner_v < sizeOf v →
      fBox₁ innerApp p' inner_v ≡{n}≡ fBox₂ (innerApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) p' inner_v)
    (hFields : ∀ ts fs vs sf',
      structFuel = sf' + 1 →
      (∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) →
      (∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub) →
      (∀ t ∈ ts, t.ConcreteAssocsPolyRoot) →
      (∀ t ∈ ts, TyApp.evalAliasDepthLe pc.bundle t kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) sf' = true) →
      sizeOf vs < sizeOf v →
      fFields₁ ts fs vs ≡{n}≡ fFields₂ (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) fs vs)
    (hList : ∀ ts vs sf',
      structFuel = sf' + 1 →
      (∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) →
      (∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub) →
      (∀ t ∈ ts, t.ConcreteAssocsPolyRoot) →
      (∀ t ∈ ts, TyApp.evalAliasDepthLe pc.bundle t kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) sf' = true) →
      sizeOf vs < sizeOf v →
      fList₁ ts vs ≡{n}≡ fList₂ (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) vs) :
    evalOwnPlaceAdtBody ctx.κ_callee (evalTyAppPreds ctx.κ_callee) fAlias₁ fBox₁ fFields₁ fList₁
      rty rTys tyApps cArgs rTrs trArgs γt p v aliasFuel declId tArgs cArgs' trArgs' nst ≡{n}≡
    evalOwnPlaceAdtBody ctx.κ_caller (evalTyAppPreds ctx.κ_caller) fAlias₂ fBox₂ fFields₂ fList₂
      rty rTys (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
      cArgs rTrs (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
      γt p v aliasFuel declId tArgs cArgs' trArgs' nst := by
  rw [TyApp.evalAliasDepthLe_polyWith] at hdepth
  unfold TyApp.evalAliasDepthLe at hdepth
  rw [hpty] at hdepth; dsimp only at hdepth
  unfold evalOwnPlaceAdtBody
  dsimp only
  cases hadt : findAdt? pc.bundle declId with
  | error _ => exact .rfl
  | ok adt =>
    rw [hadt] at hdepth; dsimp only at hdepth
    cases hct : resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
    | error _ => exact .rfl
    | ok cr =>
      rcases cr with ⟨mConsts', rTraits'⟩
      dsimp only
      have hsubBd := mkAdtSubApps_inBounds (cArgs := cArgs) pc.bundle adt tArgs hbd hbdTr nst
      have hsubTrBd := buildTraitArgs_inBounds (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hbd hbdTr
      have hsubCov := mkAdtSubApps_assocCovered (cArgs := cArgs) pc.bundle adt tArgs hcov hcovTr nst
      have hsubTrCov := buildTraitArgs_assocCovered (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hcov hcovTr
      have hsubConc := mkAdtSubApps_concreteAssocsPolyRoot (cArgs := cArgs) pc.bundle adt tArgs hconc hconcTr nst
      have hsubTrConc := buildTraitArgs_concreteAssocsPolyRoot (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hconc hconcTr
      have hct' : resolveConstsAndTraits T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
          .ok (mConsts', rTraits') := hct
      have hsubEq := TyApp.resolveList?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true hsubBd hsubCov
      rw [mkAdtSubApps_subst (needSelfTrees := nst)] at hsubEq
      by_cases hal : ∃ inner, adt.kind = .Alias inner
      · rcases hal with ⟨inner, hkind⟩
        simp only [hkind] at hdepth ⊢
        cases hkC : kCallee with
        | zero => rw [hkC] at hdepth; cases hdepth
        | succ kC' =>
          rw [hkC] at hdepth; dsimp only at hdepth
          cases haf : aliasFuel with
          | zero => omega
          | succ af' =>
            rw [← TyApp.evalAliasDepthLe_adt_member_eq pc.bundle
              { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
              adt inner tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
              kC' (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel nst nst hct'] at hdepth
            have hbodyBd : (TyApp.polyWith nst inner
                (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')).inBounds
                ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
              rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
              exact ⟨hsubBd, hsubTrBd⟩
            have hbodyCov : (TyApp.polyWith nst inner
                (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')).AssocCovered
                ctx.trSub ctx.assocSub := by
              rw [TyApp.assocCovered_polyWith]; exact ⟨hsubCov, hsubTrCov⟩
            have hresInner := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
              ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
              ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
              (TyApp.polyWith nst inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
              false hbodyBd hbodyCov
            simp only [TyApp.subst_polyWith] at hresInner
            rw [← mkAdtSubApps_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle adt tArgs tyApps cArgs trArgs nst,
              ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits']
            have hpureEq :
                (TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst inner
                  (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                  (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) false 64 = .ok rty) =
                (TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst inner
                  ((mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst).map
                    (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) mConsts'
                  ((buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits').map
                    (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 = .ok rty) := by
              apply propext
              cases hL1 : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst inner
                  (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                  (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) false 64 <;>
              cases hR1 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst inner
                  ((mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst).map
                    (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) mConsts'
                  ((buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits').map
                    (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 <;>
              simp [hL1, hR1, Except.toOption] at hresInner ⊢
              · simp [hresInner]
            exact guardAliasResolve_dist_congr hpureEq
              (hAlias inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits') af' kC'
                haf hkC hsubBd hsubTrBd hsubCov hsubTrCov hsubConc hsubTrConc hdepth)
      · have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun inner h => hal ⟨inner, h⟩
        have hmatch : ∀ {α : Type _} (x : PolyTyId → α) (y : α),
            (match adt.kind with | .Alias inner => x inner | _ => y) = y := by
          intro α x y
          cases hk' : adt.kind with
          | Alias inner => exact absurd hk' (hnotAlias inner)
          | _ => rfl
        rw [hmatch, hmatch]
        split at hdepth
        · rename_i inner hkind; exact absurd hkind (hnotAlias inner)
        cases he : sem.adtEnv declId with
        | some entry =>
          simp only [he, Option.map_some] at hdepth
          cases hr1 : TyApp.resolveList? T pc ctx.κ_callee
              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 with
          | error _ =>
            cases hr2 : TyApp.resolveList? T pc ctx.κ_caller
                (mkAdtSubApps pc.bundle adt tArgs
                  (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) nst) true 64 with
            | error _ => exact .rfl
            | ok _ => rw [hr1, hr2] at hsubEq; simp [Except.toOption] at hsubEq
          | ok rSub =>
            cases hr2 : TyApp.resolveList? T pc ctx.κ_caller
                (mkAdtSubApps pc.bundle adt tArgs
                  (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) nst) true 64 with
            | error _ => rw [hr1, hr2] at hsubEq; simp [Except.toOption] at hsubEq
            | ok rSub' =>
              rw [hr1, hr2] at hsubEq; simp only [Except.toOption, Option.some.injEq] at hsubEq
              subst hsubEq
              rw [← mkAdtSubApps_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle adt tArgs tyApps cArgs trArgs nst]
              cases hcontr : entry.isContractive
              · rw [hcontr] at hdepth
                cases hkC : kCallee with
                | zero => rw [hkC] at hdepth; cases hdepth
                | succ kC' =>
                  rw [hkC] at hdepth; dsimp only at hdepth
                  rw [List.all_eq_true] at hdepth
                  have hsubDepth := TyApp.evalAliasDepthLe_mem_mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
                    kC' _ structFuel nst hdepth
                  exact (SemTyPreds.dist_iff.mp
                    (evalStep_customAdt_subst_dist ctx hf.to64 hΦ entry _ rSub mConsts' rty
                      kC' structFuel (by omega) hsubBd hsubCov hsubConc hsubDepth)).2.2.1 γt p v
              · rw [hcontr] at hdepth
                cases hsf : structFuel with
                | zero => rw [hsf] at hdepth; cases hdepth
                | succ sf' =>
                  rw [hsf] at hdepth; dsimp only at hdepth
                  rw [List.all_eq_true] at hdepth
                  have hsubDepth := TyApp.evalAliasDepthLe_mem_mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
                    kCallee _ sf' nst hdepth
                  exact (SemTyPreds.dist_iff.mp
                    (evalStep_customAdt_subst_dist ctx hf.to64 hΦ entry _ rSub mConsts' rty
                      kCallee sf' (by omega) hsubBd hsubCov hsubConc hsubDepth)).2.2.1 γt p v
        | none =>
          simp only [he, Option.map_none] at hdepth
          by_cases hbox : adt.isBox
          · simp only [hbox, ↓reduceIte] at hdepth ⊢
            cases h0 : tArgs[0]? with
            | none => dsimp only; exact .rfl
            | some inner =>
              rw [h0] at hdepth; dsimp only at hdepth ⊢
              cases hsf : structFuel with
              | zero => rw [hsf] at hdepth; cases hdepth
              | succ sf' =>
                rw [hsf] at hdepth; dsimp only at hdepth
                have hinnerBd : (TyApp.poly inner tyApps cArgs trArgs).inBounds
                    ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                  rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact ⟨hbd, hbdTr⟩
                have hinnerCov : (TyApp.poly inner tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub := by
                  rw [TyApp.assocCovered_poly]; exact ⟨hcov, hcovTr⟩
                have hinnerConc : (TyApp.poly inner tyApps cArgs trArgs).ConcreteAssocsPolyRoot := by
                  rw [TyApp.concreteAssocsPolyRoot_poly]; exact ⟨hconc, hconcTr⟩
                have hinnerEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                  ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                  (.poly inner tyApps cArgs trArgs) false hinnerBd hinnerCov
                rw [TyApp.subst_poly] at hinnerEq
                cases v with
                | box p' inner_v =>
                  dsimp only
                  refine exists_ne fun id' => exists_ne fun sz => exists_ne fun al => ?_
                  refine sep_ne.ne (OFE.Dist.of_eq (congrArg
                    (fun P => iprop(⌜p'.ptr.thin_pointer.provenance = some (id', ()) ∧
                      p'.ptr.metadata = none ∧ p'.aligned = true ∧
                      0 < p'.ptr.thin_pointer.addr ∧
                      al.isAligned p'.ptr.thin_pointer.addr = true ∧ P⌝ : IProp GF)) ?_))
                    (sep_ne.ne .rfl (sep_ne.ne .rfl ?_))
                  · cases hr1 : TyApp.resolve? T pc ctx.κ_callee (.poly inner tyApps cArgs trArgs) false 64 <;>
                    cases hr2 : TyApp.resolve? T pc ctx.κ_caller (.poly inner
                      (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                      (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 <;>
                    simp only [hr1, hr2, Except.toOption, Option.some.injEq] at hinnerEq <;>
                    cases hinnerEq <;> rfl
                  · simpa [TyApp.subst_poly] using
                      hBox (.poly inner tyApps cArgs trArgs) p' inner_v sf' hsf
                        hinnerBd hinnerCov hinnerConc hdepth
                        (by simp only [LLBCVal.box.sizeOf_spec]; omega)
                | _ => exact .rfl
          · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
            simp only [hboxf, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
            by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
            · simp only [hucp, ↓reduceIte]; exact .rfl
            · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
              simp only [hucpf, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
              cases hkind : adt.kind with
              | Struct fields =>
                rw [hkind] at hdepth; dsimp only at hdepth ⊢
                cases hsf : structFuel with
                | zero => rw [hsf] at hdepth; cases hdepth
                | succ sf' =>
                  rw [hsf] at hdepth; dsimp only at hdepth
                  rw [List.all_eq_true] at hdepth
                  cases rty.ty with
                  | Tuple sizedFields head tail =>
                    cases tail with
                    | some _ => exact .rfl
                    | none =>
                      cases v with
                      | tuple vs =>
                        dsimp only
                        have hfBd := inBounds_map_poly_subst (xs := fields) (cs := mConsts') hsubBd hsubTrBd
                        have hfCov := assocCovered_map_poly_subst (xs := fields) (cs := mConsts') hsubCov hsubTrCov
                        have hfConc := concreteAssocsPolyRoot_map_poly_subst (xs := fields) (cs := mConsts') hsubConc hsubTrConc
                        have hfDepth : ∀ u ∈ fields.map (fun fid => TyApp.poly fid
                            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                            mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')),
                            TyApp.evalAliasDepthLe pc.bundle u kCallee
                              (fun id => (sem.adtEnv id).map (·.isContractive)) sf' = true := by
                          intro u hu
                          simp only [List.mem_map] at hu; rcases hu with ⟨fid, hfid, rfl⟩
                          have hadtEq := TyApp.evalAliasDepthLe_adt_member_eq pc.bundle
                            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                            adt fid tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                            kCallee (fun id => (sem.adtEnv id).map (·.isContractive)) sf' true nst hct'
                          dsimp only [TyApp.polyWith] at hadtEq
                          simp only [↓reduceIte] at hadtEq
                          rw [hadtEq]
                          exact hdepth fid hfid
                        rw [← mkAdtSubApps_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle adt tArgs tyApps cArgs trArgs nst,
                          ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                          ← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub fields
                            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                        conv => rhs; rw [List.length_map]
                        by_cases hlen : (vs.length == sizedFields.length &&
                            vs.length == (fields.map (fun fid => TyApp.poly fid
                              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                              mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length) = true
                        · simp only [hlen, ↓reduceIte]
                          by_cases hal : tupleFieldsAligned T p sizedFields = true
                          · simp only [hal, ↓reduceIte]
                            refine exists_ne fun _ => exists_ne fun _ =>
                              sep_ne.ne .rfl (sep_ne.ne ?_ .rfl)
                            exact hFields _ sizedFields vs sf' hsf hfBd hfCov hfConc hfDepth
                              (by simp only [LLBCVal.tuple.sizeOf_spec]; omega)
                          · have half : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr hal
                            simp only [half, Bool.false_eq_true, ↓reduceIte]
                            refine exists_ne fun mvs => sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne ?_ ?_))
                            · exact OFE.Dist.of_eq (BIBase.BiEntails.to_eq
                                (hf.concretizesList_subst ctx kCallee sf' hk _ vs mvs hfBd hfCov hfConc
                                  (fun u hu => TyApp.evalAliasDepthLe_implies_aliasDepthLe pc.bundle _
                                    kCallee sf' u (hfDepth u hu))))
                            · exact hList _ vs sf' hsf hfBd hfCov hfConc hfDepth
                                (by simp only [LLBCVal.tuple.sizeOf_spec]; omega)
                        · have hlenf : (vs.length == sizedFields.length &&
                              vs.length == (fields.map (fun fid => TyApp.poly fid
                                (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length) = false :=
                            Bool.eq_false_iff.mpr hlen
                          simp only [hlenf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                      | _ => exact .rfl
                  | _ => exact .rfl
              | Enum variants =>
                rw [hkind] at hdepth; dsimp only at hdepth ⊢
                cases hsf : structFuel with
                | zero => rw [hsf] at hdepth; cases hdepth
                | succ sf' =>
                  rw [hsf] at hdepth; dsimp only at hdepth
                  rw [List.all_eq_true] at hdepth
                  cases rty.ty with
                  | Enum vmap _ _ size _ =>
                    cases v with
                    | variant d vs =>
                      dsimp only
                      cases hfind : variants.find? (fun (_, vd, _) => vd == d) with
                      | none => exact .rfl
                      | some vf =>
                        rcases vf with ⟨vn, vd, vFields⟩
                        cases vmap.get d with
                        | none => exact .rfl
                        | some var =>
                          dsimp only
                          cases var.ty with
                          | Tuple vSized _ tail =>
                            cases tail with
                            | some _ => exact .rfl
                            | none =>
                              have hmem := List.mem_of_find?_eq_some hfind
                              have hvDepth := List.all_eq_true.mp (hdepth (vn, vd, vFields) hmem)
                              dsimp only at hvDepth
                              have hfBd := inBounds_map_poly_subst (xs := vFields) (cs := mConsts') hsubBd hsubTrBd
                              have hfCov := assocCovered_map_poly_subst (xs := vFields) (cs := mConsts') hsubCov hsubTrCov
                              have hfConc := concreteAssocsPolyRoot_map_poly_subst (xs := vFields) (cs := mConsts') hsubConc hsubTrConc
                              have hfDepth : ∀ u ∈ vFields.map (fun fid => TyApp.poly fid
                                  (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                  mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')),
                                  TyApp.evalAliasDepthLe pc.bundle u kCallee
                                    (fun id => (sem.adtEnv id).map (·.isContractive)) sf' = true := by
                                intro u hu
                                simp only [List.mem_map] at hu; rcases hu with ⟨fid, hfid, rfl⟩
                                have hadtEq := TyApp.evalAliasDepthLe_adt_member_eq pc.bundle
                                  { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                                  adt fid tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                                  kCallee (fun id => (sem.adtEnv id).map (·.isContractive)) sf' true nst hct'
                                dsimp only [TyApp.polyWith] at hadtEq
                                simp only [↓reduceIte] at hadtEq
                                rw [hadtEq]
                                exact hvDepth fid hfid
                              rw [← mkAdtSubApps_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle adt tArgs tyApps cArgs trArgs nst,
                                ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                                ← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub vFields
                                  (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                                  (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                              conv => rhs; rw [List.length_map]
                              by_cases hlen : (vs.length == vSized.length &&
                                  vs.length == (vFields.map (fun fid => TyApp.poly fid
                                    (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                    mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length) = true
                              · simp only [hlen, ↓reduceIte]
                                by_cases hok : (intervalsDisjoint (tupleFieldIntervals T vSized)
                                    (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized) = true
                                · simp only [hok, ↓reduceIte]
                                  refine exists_ne fun _ => exists_ne fun _ =>
                                    sep_ne.ne .rfl (sep_ne.ne ?_ (sep_ne.ne .rfl .rfl))
                                  exact hFields _ vSized vs sf' hsf hfBd hfCov hfConc hfDepth
                                    (by simp only [LLBCVal.variant.sizeOf_spec]; omega)
                                · have hokf : (intervalsDisjoint (tupleFieldIntervals T vSized)
                                      (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized) = false :=
                                    Bool.eq_false_iff.mpr hok
                                  simp only [hokf, Bool.false_eq_true, ↓reduceIte]
                                  refine exists_ne fun mvs => sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne ?_ ?_))
                                  · exact OFE.Dist.of_eq (BIBase.BiEntails.to_eq
                                      (hf.concretizesList_subst ctx kCallee sf' hk _ vs mvs hfBd hfCov hfConc
                                        (fun u hu => TyApp.evalAliasDepthLe_implies_aliasDepthLe pc.bundle _
                                          kCallee sf' u (hfDepth u hu))))
                                  · exact hList _ vs sf' hsf hfBd hfCov hfConc hfDepth
                                      (by simp only [LLBCVal.variant.sizeOf_spec]; omega)
                              · have hlenf : (vs.length == vSized.length &&
                                    vs.length == (vFields.map (fun fid => TyApp.poly fid
                                      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                      mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length) = false :=
                                  Bool.eq_false_iff.mpr hlen
                                simp only [hlenf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                          | _ => exact .rfl
                    | _ => exact .rfl
                  | _ => exact .rfl
              | Union _ | Opaque => exact .rfl
              | Alias inner => exact absurd hkind (hnotAlias inner)

private noncomputable def evalShrPlaceAdtBody
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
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
      | af' + 1 =>
        guardAliasResolve
          (TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty)
          (fAlias inner subApps mConsts' subTrArgs af')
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

private theorem evalShrPlace_adt_subst_dist {n kArg : Nat}
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) {aliasFuel : Nat}
    (kCallee structFuel : Nat) (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
    (hf : SubstFuelPreds ctx kArg aliasFuel)
    (hΦ : ∀ (kC sf : Nat) (t : TyApp),
      kC + kArg ≤ 64 →
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
      OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
        (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
    (rty : ResolvedTy) (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
    (id : PolyTyId) (declId : Nat) (tArgs : List PolyTyId) (cArgs' : List PolyConst) (trArgs' : List TraitRefId)
    (hpty : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hbd : ∀ a ∈ tyApps, a.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
    (hbdTr : ∀ tr ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length tr = true)
    (hcov : ∀ a ∈ tyApps, a.AssocCovered ctx.trSub ctx.assocSub)
    (hcovTr : ∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr)
    (hconc : ∀ a ∈ tyApps, a.ConcreteAssocsPolyRoot)
    (hconcTr : ∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr)
    (nst : Bool := true)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs) kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (fAlias₁ fAlias₂ : PolyTyId → List TyApp → List Int → List (TraitArg TyApp) → Nat → IProp GF)
    (fBox₁ fBox₂ : TyApp → MrPlace → LLBCVal → IProp GF)
    (fFields₁ fFields₂ : List TyApp → List (Offset × Ty) → List LLBCVal → IProp GF)
    (hAlias : ∀ inner subApps mConsts' subTrArgs af' kC',
      aliasFuel = af' + 1 → kCallee = kC' + 1 →
      (∀ x ∈ subApps, x.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) →
      (∀ tr ∈ subTrArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length tr = true) →
      (∀ x ∈ subApps, x.AssocCovered ctx.trSub ctx.assocSub) →
      (∀ tr ∈ subTrArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr) →
      (∀ x ∈ subApps, x.ConcreteAssocsPolyRoot) →
      (∀ tr ∈ subTrArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr) →
      TyApp.evalAliasDepthLe pc.bundle (TyApp.polyWith nst inner subApps mConsts' subTrArgs) kC'
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true →
      fAlias₁ inner subApps mConsts' subTrArgs af' ≡{n}≡
        fAlias₂ inner (subApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) mConsts'
          (subTrArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) af')
    (hBox : ∀ innerApp p' inner_v sf',
      structFuel = sf' + 1 →
      innerApp.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      innerApp.AssocCovered ctx.trSub ctx.assocSub →
      innerApp.ConcreteAssocsPolyRoot →
      TyApp.evalAliasDepthLe pc.bundle innerApp kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) sf' = true →
      sizeOf inner_v < sizeOf v →
      fBox₁ innerApp p' inner_v ≡{n}≡ fBox₂ (innerApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) p' inner_v)
    (hFields : ∀ ts fs vs sf',
      structFuel = sf' + 1 →
      (∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) →
      (∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub) →
      (∀ t ∈ ts, t.ConcreteAssocsPolyRoot) →
      (∀ t ∈ ts, TyApp.evalAliasDepthLe pc.bundle t kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) sf' = true) →
      sizeOf vs < sizeOf v →
      fFields₁ ts fs vs ≡{n}≡ fFields₂ (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) fs vs) :
    evalShrPlaceAdtBody ctx.κ_callee (evalTyAppPreds ctx.κ_callee) fAlias₁ fBox₁ fFields₁
      rty rTys tyApps cArgs rTrs trArgs γt q p v aliasFuel declId tArgs cArgs' trArgs' nst ≡{n}≡
    evalShrPlaceAdtBody ctx.κ_caller (evalTyAppPreds ctx.κ_caller) fAlias₂ fBox₂ fFields₂
      rty rTys (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
      cArgs rTrs (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
      γt q p v aliasFuel declId tArgs cArgs' trArgs' nst := by
  rw [TyApp.evalAliasDepthLe_polyWith] at hdepth
  unfold TyApp.evalAliasDepthLe at hdepth
  rw [hpty] at hdepth; dsimp only at hdepth
  unfold evalShrPlaceAdtBody
  dsimp only
  cases hadt : findAdt? pc.bundle declId with
  | error _ => exact .rfl
  | ok adt =>
    rw [hadt] at hdepth; dsimp only at hdepth
    cases hct : resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
    | error _ => exact .rfl
    | ok cr =>
      rcases cr with ⟨mConsts', rTraits'⟩
      dsimp only
      have hsubBd := mkAdtSubApps_inBounds (cArgs := cArgs) pc.bundle adt tArgs hbd hbdTr nst
      have hsubTrBd := buildTraitArgs_inBounds (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hbd hbdTr
      have hsubCov := mkAdtSubApps_assocCovered (cArgs := cArgs) pc.bundle adt tArgs hcov hcovTr nst
      have hsubTrCov := buildTraitArgs_assocCovered (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hcov hcovTr
      have hsubConc := mkAdtSubApps_concreteAssocsPolyRoot (cArgs := cArgs) pc.bundle adt tArgs hconc hconcTr nst
      have hsubTrConc := buildTraitArgs_concreteAssocsPolyRoot (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hconc hconcTr
      have hct' : resolveConstsAndTraits T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
          .ok (mConsts', rTraits') := hct
      have hsubEq := TyApp.resolveList?_subst pc ctx.κ_caller ctx.κ_callee
        ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true hsubBd hsubCov
      rw [mkAdtSubApps_subst (needSelfTrees := nst)] at hsubEq
      by_cases hal : ∃ inner, adt.kind = .Alias inner
      · rcases hal with ⟨inner, hkind⟩
        simp only [hkind] at hdepth ⊢
        cases hkC : kCallee with
        | zero => rw [hkC] at hdepth; cases hdepth
        | succ kC' =>
          rw [hkC] at hdepth; dsimp only at hdepth
          cases haf : aliasFuel with
          | zero => omega
          | succ af' =>
            rw [← TyApp.evalAliasDepthLe_adt_member_eq pc.bundle
              { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
              adt inner tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
              kC' (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel nst nst hct'] at hdepth
            have hbodyBd : (TyApp.polyWith nst inner
                (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')).inBounds
                ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
              rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
              exact ⟨hsubBd, hsubTrBd⟩
            have hbodyCov : (TyApp.polyWith nst inner
                (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')).AssocCovered
                ctx.trSub ctx.assocSub := by
              rw [TyApp.assocCovered_polyWith]; exact ⟨hsubCov, hsubTrCov⟩
            have hresInner := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
              ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
              ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
              (TyApp.polyWith nst inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
              false hbodyBd hbodyCov
            simp only [TyApp.subst_polyWith] at hresInner
            rw [← mkAdtSubApps_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle adt tArgs tyApps cArgs trArgs nst,
              ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits']
            have hpureEq :
                (TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst inner
                  (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                  (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) false 64 = .ok rty) =
                (TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst inner
                  ((mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst).map
                    (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) mConsts'
                  ((buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits').map
                    (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 = .ok rty) := by
              apply propext
              cases hL1 : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst inner
                  (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                  (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) false 64 <;>
              cases hR1 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst inner
                  ((mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst).map
                    (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) mConsts'
                  ((buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits').map
                    (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 <;>
              simp [hL1, hR1, Except.toOption] at hresInner ⊢
              · simp [hresInner]
            exact guardAliasResolve_dist_congr hpureEq
              (hAlias inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits') af' kC'
                haf hkC hsubBd hsubTrBd hsubCov hsubTrCov hsubConc hsubTrConc hdepth)
      · have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun inner h => hal ⟨inner, h⟩
        have hmatch : ∀ {α : Type _} (x : PolyTyId → α) (y : α),
            (match adt.kind with | .Alias inner => x inner | _ => y) = y := by
          intro α x y
          cases hk' : adt.kind with
          | Alias inner => exact absurd hk' (hnotAlias inner)
          | _ => rfl
        rw [hmatch, hmatch]
        split at hdepth
        · rename_i inner hkind; exact absurd hkind (hnotAlias inner)
        cases he : sem.adtEnv declId with
        | some entry =>
          simp only [he, Option.map_some] at hdepth
          cases hr1 : TyApp.resolveList? T pc ctx.κ_callee
              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 with
          | error _ =>
            cases hr2 : TyApp.resolveList? T pc ctx.κ_caller
                (mkAdtSubApps pc.bundle adt tArgs
                  (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) nst) true 64 with
            | error _ => exact .rfl
            | ok _ => rw [hr1, hr2] at hsubEq; simp [Except.toOption] at hsubEq
          | ok rSub =>
            cases hr2 : TyApp.resolveList? T pc ctx.κ_caller
                (mkAdtSubApps pc.bundle adt tArgs
                  (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) nst) true 64 with
            | error _ => rw [hr1, hr2] at hsubEq; simp [Except.toOption] at hsubEq
            | ok rSub' =>
              rw [hr1, hr2] at hsubEq; simp only [Except.toOption, Option.some.injEq] at hsubEq
              subst hsubEq
              rw [← mkAdtSubApps_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle adt tArgs tyApps cArgs trArgs nst]
              cases hcontr : entry.isContractive
              · rw [hcontr] at hdepth
                cases hkC : kCallee with
                | zero => rw [hkC] at hdepth; cases hdepth
                | succ kC' =>
                  rw [hkC] at hdepth; dsimp only at hdepth
                  rw [List.all_eq_true] at hdepth
                  have hsubDepth := TyApp.evalAliasDepthLe_mem_mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
                    kC' _ structFuel nst hdepth
                  exact (SemTyPreds.dist_iff.mp
                    (evalStep_customAdt_subst_dist ctx hf.to64 hΦ entry _ rSub mConsts' rty
                      kC' structFuel (by omega) hsubBd hsubCov hsubConc hsubDepth)).2.2.2 γt q p v
              · rw [hcontr] at hdepth
                cases hsf : structFuel with
                | zero => rw [hsf] at hdepth; cases hdepth
                | succ sf' =>
                  rw [hsf] at hdepth; dsimp only at hdepth
                  rw [List.all_eq_true] at hdepth
                  have hsubDepth := TyApp.evalAliasDepthLe_mem_mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
                    kCallee _ sf' nst hdepth
                  exact (SemTyPreds.dist_iff.mp
                    (evalStep_customAdt_subst_dist ctx hf.to64 hΦ entry _ rSub mConsts' rty
                      kCallee sf' (by omega) hsubBd hsubCov hsubConc hsubDepth)).2.2.2 γt q p v
        | none =>
          simp only [he, Option.map_none] at hdepth
          by_cases hbox : adt.isBox
          · simp only [hbox, ↓reduceIte] at hdepth ⊢
            cases h0 : tArgs[0]? with
            | none => dsimp only; exact .rfl
            | some inner =>
              rw [h0] at hdepth; dsimp only at hdepth ⊢
              cases hsf : structFuel with
              | zero => rw [hsf] at hdepth; cases hdepth
              | succ sf' =>
                rw [hsf] at hdepth; dsimp only at hdepth
                have hinnerBd : (TyApp.poly inner tyApps cArgs trArgs).inBounds
                    ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                  rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact ⟨hbd, hbdTr⟩
                have hinnerCov : (TyApp.poly inner tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub := by
                  rw [TyApp.assocCovered_poly]; exact ⟨hcov, hcovTr⟩
                have hinnerConc : (TyApp.poly inner tyApps cArgs trArgs).ConcreteAssocsPolyRoot := by
                  rw [TyApp.concreteAssocsPolyRoot_poly]; exact ⟨hconc, hconcTr⟩
                have hinnerEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                  ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                  (.poly inner tyApps cArgs trArgs) false hinnerBd hinnerCov
                rw [TyApp.subst_poly] at hinnerEq
                cases v with
                | box p' inner_v =>
                  dsimp only
                  refine exists_ne fun id' => exists_ne fun sz => exists_ne fun al => ?_
                  refine sep_ne.ne (OFE.Dist.of_eq (congrArg
                    (fun P => iprop(⌜p'.ptr.thin_pointer.provenance = some (id', ()) ∧
                      p'.ptr.metadata = none ∧ p'.aligned = true ∧
                      0 < p'.ptr.thin_pointer.addr ∧
                      al.isAligned p'.ptr.thin_pointer.addr = true ∧ P⌝ : IProp GF)) ?_))
                    (sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl ?_)))
                  · cases hr1 : TyApp.resolve? T pc ctx.κ_callee (.poly inner tyApps cArgs trArgs) false 64 <;>
                    cases hr2 : TyApp.resolve? T pc ctx.κ_caller (.poly inner
                      (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                      (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 <;>
                    simp only [hr1, hr2, Except.toOption, Option.some.injEq] at hinnerEq <;>
                    cases hinnerEq <;> rfl
                  · simpa [TyApp.subst_poly] using
                      hBox (.poly inner tyApps cArgs trArgs) p' inner_v sf' hsf
                        hinnerBd hinnerCov hinnerConc hdepth
                        (by simp only [LLBCVal.box.sizeOf_spec]; omega)
                | _ => exact .rfl
          · have hboxf : adt.isBox = false := Bool.eq_false_iff.mpr hbox
            simp only [hboxf, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
            by_cases hucp : (adt.isUnsafeCell || adt.isUnsafePinned)
            · simp only [hucp, ↓reduceIte]; exact .rfl
            · have hucpf : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr hucp
              simp only [hucpf, Bool.false_eq_true, ↓reduceIte] at hdepth ⊢
              cases hkind : adt.kind with
              | Struct fields =>
                rw [hkind] at hdepth; dsimp only at hdepth ⊢
                cases hsf : structFuel with
                | zero => rw [hsf] at hdepth; cases hdepth
                | succ sf' =>
                  rw [hsf] at hdepth; dsimp only at hdepth
                  rw [List.all_eq_true] at hdepth
                  cases rty.ty with
                  | Tuple sizedFields head tail =>
                    cases tail with
                    | some _ => exact .rfl
                    | none =>
                      cases v with
                      | tuple vs =>
                        dsimp only
                        have hfBd := inBounds_map_poly_subst (xs := fields) (cs := mConsts') hsubBd hsubTrBd
                        have hfCov := assocCovered_map_poly_subst (xs := fields) (cs := mConsts') hsubCov hsubTrCov
                        have hfConc := concreteAssocsPolyRoot_map_poly_subst (xs := fields) (cs := mConsts') hsubConc hsubTrConc
                        have hfDepth : ∀ u ∈ fields.map (fun fid => TyApp.poly fid
                            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                            mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')),
                            TyApp.evalAliasDepthLe pc.bundle u kCallee
                              (fun id => (sem.adtEnv id).map (·.isContractive)) sf' = true := by
                          intro u hu
                          simp only [List.mem_map] at hu; rcases hu with ⟨fid, hfid, rfl⟩
                          have hadtEq := TyApp.evalAliasDepthLe_adt_member_eq pc.bundle
                            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                            adt fid tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                            kCallee (fun id => (sem.adtEnv id).map (·.isContractive)) sf' true nst hct'
                          dsimp only [TyApp.polyWith] at hadtEq
                          simp only [↓reduceIte] at hadtEq
                          rw [hadtEq]
                          exact hdepth fid hfid
                        rw [← mkAdtSubApps_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle adt tArgs tyApps cArgs trArgs nst,
                          ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                          ← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub fields
                            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                        conv => rhs; rw [List.length_map]
                        by_cases hlen : (vs.length == sizedFields.length &&
                            vs.length == (fields.map (fun fid => TyApp.poly fid
                              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                              mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length) = true
                        · simp only [hlen, ↓reduceIte]
                          by_cases hal : tupleFieldsAligned T p sizedFields = true
                          · simp only [hal, ↓reduceIte]
                            refine exists_ne fun _ => exists_ne fun _ =>
                              sep_ne.ne .rfl (sep_ne.ne ?_ .rfl)
                            exact hFields _ sizedFields vs sf' hsf hfBd hfCov hfConc hfDepth
                              (by simp only [LLBCVal.tuple.sizeOf_spec]; omega)
                          · have half : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr hal
                            simp only [half, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                        · have hlenf : (vs.length == sizedFields.length &&
                              vs.length == (fields.map (fun fid => TyApp.poly fid
                                (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length) = false :=
                            Bool.eq_false_iff.mpr hlen
                          simp only [hlenf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                      | _ => exact .rfl
                  | _ => exact .rfl
              | Enum variants =>
                rw [hkind] at hdepth; dsimp only at hdepth ⊢
                cases hsf : structFuel with
                | zero => rw [hsf] at hdepth; cases hdepth
                | succ sf' =>
                  rw [hsf] at hdepth; dsimp only at hdepth
                  rw [List.all_eq_true] at hdepth
                  cases rty.ty with
                  | Enum vmap _ _ size _ =>
                    cases v with
                    | variant d vs =>
                      dsimp only
                      cases hfind : variants.find? (fun (_, vd, _) => vd == d) with
                      | none => exact .rfl
                      | some vf =>
                        rcases vf with ⟨vn, vd, vFields⟩
                        cases vmap.get d with
                        | none => exact .rfl
                        | some var =>
                          dsimp only
                          cases var.ty with
                          | Tuple vSized _ tail =>
                            cases tail with
                            | some _ => exact .rfl
                            | none =>
                              have hmem := List.mem_of_find?_eq_some hfind
                              have hvDepth := List.all_eq_true.mp (hdepth (vn, vd, vFields) hmem)
                              dsimp only at hvDepth
                              have hfBd := inBounds_map_poly_subst (xs := vFields) (cs := mConsts') hsubBd hsubTrBd
                              have hfCov := assocCovered_map_poly_subst (xs := vFields) (cs := mConsts') hsubCov hsubTrCov
                              have hfConc := concreteAssocsPolyRoot_map_poly_subst (xs := vFields) (cs := mConsts') hsubConc hsubTrConc
                              have hfDepth : ∀ u ∈ vFields.map (fun fid => TyApp.poly fid
                                  (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                  mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')),
                                  TyApp.evalAliasDepthLe pc.bundle u kCallee
                                    (fun id => (sem.adtEnv id).map (·.isContractive)) sf' = true := by
                                intro u hu
                                simp only [List.mem_map] at hu; rcases hu with ⟨fid, hfid, rfl⟩
                                have hadtEq := TyApp.evalAliasDepthLe_adt_member_eq pc.bundle
                                  { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                                  adt fid tArgs tyApps cArgs trArgs cArgs' trArgs' mConsts' rTraits'
                                  kCallee (fun id => (sem.adtEnv id).map (·.isContractive)) sf' true nst hct'
                                dsimp only [TyApp.polyWith] at hadtEq
                                simp only [↓reduceIte] at hadtEq
                                rw [hadtEq]
                                exact hvDepth fid hfid
                              rw [← mkAdtSubApps_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle adt tArgs tyApps cArgs trArgs nst,
                                ← buildTraitArgs_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                                ← subst_map_poly_subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub vFields
                                  (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                                  (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                              conv => rhs; rw [List.length_map]
                              by_cases hlen : (vs.length == vSized.length &&
                                  vs.length == (vFields.map (fun fid => TyApp.poly fid
                                    (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                    mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length) = true
                              · simp only [hlen, ↓reduceIte]
                                by_cases hok : (intervalsDisjoint (tupleFieldIntervals T vSized)
                                    (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized) = true
                                · simp only [hok, ↓reduceIte]
                                  refine exists_ne fun _ => exists_ne fun _ =>
                                    sep_ne.ne .rfl (sep_ne.ne ?_ (sep_ne.ne .rfl .rfl))
                                  exact hFields _ vSized vs sf' hsf hfBd hfCov hfConc hfDepth
                                    (by simp only [LLBCVal.variant.sizeOf_spec]; omega)
                                · have hokf : (intervalsDisjoint (tupleFieldIntervals T vSized)
                                      (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized) = false :=
                                    Bool.eq_false_iff.mpr hok
                                  simp only [hokf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                              · have hlenf : (vs.length == vSized.length &&
                                    vs.length == (vFields.map (fun fid => TyApp.poly fid
                                      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                      mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length) = false :=
                                  Bool.eq_false_iff.mpr hlen
                                simp only [hlenf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                          | _ => exact .rfl
                    | _ => exact .rfl
                  | _ => exact .rfl
              | Union _ | Opaque => exact .rfl
              | Alias inner => exact absurd hkind (hnotAlias inner)

end Helpers

section TraitTypeSubstHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

private theorem evalOwnNoAddrPoly_subst_traitType {n kArg : Nat}
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) (aliasFuel kCallee structFuel : Nat)
    (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
    (hf : SubstFuelPreds ctx kArg aliasFuel)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (v : LLBCVal)
    (houter : (fun x : LLBCVal => match x with | .bot => False | .loanMut _ => False | .loanShr _ _ => False | _ => True) v)
    (hbd : (∀ x ∈ tyApps, x.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) ∧
           (∀ x ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length x = true))
    (hcov : (∀ t ∈ tyApps, t.AssocCovered ctx.trSub ctx.assocSub) ∧
            (∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr))
    (hconc : (∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot) ∧
             (∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr))
    (hdepth : TyApp.evalAliasDepthLe pc.bundle (.poly id tyApps cArgs trArgs) kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 = .ok rty)
    (hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 = .ok rTys)
    (hlist2 : TyApp.resolveList? T pc ctx.κ_caller (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs = .ok rTrs)
    (htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) = .ok rTrs)
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    (hpty : getPolyTy? pc.bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (ihNoAddr : ∀ (af' kC' : Nat), af' < aliasFuel → kC' + kArg ≤ af' → kC' + kArg ≤ 64 →
      SubstFuelPreds ctx kArg af' →
      ∀ (t : TyApp),
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      TyApp.evalAliasDepthLe pc.bundle t kC' (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true →
      evalOwnNoAddr ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt v af' ≡{n}≡
        evalOwnNoAddr ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt v af') :
    evalOwnNoAddrPoly ctx.κ_callee (evalTyAppPreds ctx.κ_callee) nst id tyApps cArgs trArgs γt v aliasFuel ≡{n}≡
      evalOwnNoAddrPoly ctx.κ_caller (evalTyAppPreds ctx.κ_caller) nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt v aliasFuel := by
  unfold evalOwnNoAddrPoly
  rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty]
  dsimp only
  suffices hmain :
      (fun af : Nat =>
        match af with
        | 0 => iprop(False)
        | aliasFuel' + 1 =>
          match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs trId assocId
              extraTys extraConsts extraTrs nst with
          | some a =>
            iprop(⌜∃ r_a, TyApp.resolve? T pc ctx.κ_callee a false 64 = Except.ok r_a ∧
                      r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee⌝ ∗
                  evalOwnNoAddr ctx.κ_callee (evalTyAppPreds ctx.κ_callee) a γt v aliasFuel')
          | none =>
            if isPureScalarTy rty.ty = true then
              iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
            else iprop(False)) aliasFuel ≡{n}≡
      (fun af : Nat =>
        match af with
        | 0 => iprop(False)
        | aliasFuel' + 1 =>
          match resolveTraitTypeApp? T pc.bundle rTys
              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
              cArgs rTrs
              (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
              trId assocId extraTys extraConsts extraTrs nst with
          | some a =>
            iprop(⌜∃ r_a, TyApp.resolve? T pc ctx.κ_caller a false 64 = Except.ok r_a ∧
                      r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee⌝ ∗
                  evalOwnNoAddr ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a γt v aliasFuel')
          | none =>
            if isPureScalarTy rty.ty = true then
              iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
            else iprop(False)) aliasFuel by
    cases v <;> first | exact False.elim houter | exact hmain
  dsimp only
  cases hkC : kCallee with
  | zero =>
    unfold TyApp.evalAliasDepthLe at hdepth
    rw [hpty, hkC] at hdepth; cases hdepth
  | succ kCallee' =>
    unfold TyApp.evalAliasDepthLe at hdepth
    rw [hpty, hkC] at hdepth; dsimp only at hdepth
    cases aliasFuel with
    | zero => omega
    | succ af' =>
      dsimp only
      have hf' := hf.toPred
      unfold resolveTraitTypeApp?
      cases hdef : getTraitRefDef? pc.bundle trId with
      | error _ => dsimp only; exact .rfl
      | ok trd =>
        cases trd with
        | Clause depth c traitId =>
          dsimp only
          by_cases hcond :
              (depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty) = true
          · simp only [hcond, ↓reduceIte, List.getElem?_map]
            rw [hdef] at hdepth; dsimp only at hdepth; simp only [hcond, ↓reduceIte] at hdepth
            cases hta : trArgs[c]? with
            | none => exact .rfl
            | some ta =>
              rw [hta] at hdepth
              cases ta with
              | clause c' =>
                have hc' : c' < ctx.κ_callee.traitArgs.length := by
                  simpa [TyApp.inBoundsTraitArg_clause] using
                    hbd.2 (.clause c') (List.mem_of_getElem? hta)
                have hc'_tr : c' < ctx.trSub.length := by have := ctx.htrLen; omega
                have hgetTr : ctx.trSub[c']? = some ctx.trSub[c'] :=
                  List.getElem?_eq_getElem hc'_tr
                have htaSpec := hf'.htrAssoc c' ctx.trSub[c'] assocId hc' hgetTr
                have htaPreds := hf'.htrAssocPreds c' ctx.trSub[c'] assocId hc' hgetTr
                rw [Option.map_some, TyApp.substTraitArg_clause, hgetTr, Option.getD_some]
                cases hsubc : ctx.trSub[c'] with
                | clause c'' =>
                  rw [hsubc] at htaSpec; dsimp only
                  have haCov : TyApp.AssocCovered ctx.trSub ctx.assocSub (.assoc c' assocId) := by
                    rw [TyApp.assocCovered_assoc]
                    rcases htaSpec with haEq | ⟨_, _⟩
                    · left; simp [haEq]
                    · right; exact ⟨c'', by simp [hgetTr, hsubc]⟩
                  have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                    ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                    ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc (.assoc c' assocId) false
                    (by simpa [TyApp.inBounds] using hc') haCov
                  have hsubA : (.assoc c' assocId : TyApp).subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub =
                      .assoc c'' assocId := by
                    rcases htaSpec with haEq | ⟨haNone, _⟩
                    · simp [TyApp.subst, haEq]
                    · simp [TyApp.subst, haNone, hgetTr, hsubc]
                  rw [hsubA] at hresA
                  have ihA := ihNoAddr af' kCallee' (by omega) (by omega) (by omega) hf'
                    (.assoc c' assocId) (by simpa [TyApp.inBounds] using hc') haCov trivial
                    (TyApp.evalAliasDepthLe_assoc _ _ _ _ _ _)
                  rw [hsubA] at ihA
                  have hpureEq :
                      (∃ r_a, TyApp.resolve? T pc ctx.κ_callee (.assoc c' assocId) false 64 = .ok r_a ∧
                        r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) =
                      (∃ r_a, TyApp.resolve? T pc ctx.κ_caller (.assoc c'' assocId) false 64 = .ok r_a ∧
                        r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) :=
                    propext (has_resolve_eq_iff_toOption (by rw [hresA]))
                  rw [hpureEq]
                  exact sep_ne.ne .rfl ihA
                | concrete r assocTys' =>
                  rw [hsubc] at htaSpec htaPreds; dsimp only at htaSpec htaPreds ⊢
                  cases hf2 : assocTys'.find? (·.1 == assocId) with
                  | some p2 =>
                    simp only [hf2, Option.map_some] at htaSpec htaPreds ⊢
                    have haCov : TyApp.AssocCovered ctx.trSub ctx.assocSub (.assoc c' assocId) := by
                      rw [TyApp.assocCovered_assoc]; left; simp [htaSpec.1]
                    have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                      ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc (.assoc c' assocId) false
                      (by simpa [TyApp.inBounds] using hc') haCov
                    have hsubA : (.assoc c' assocId : TyApp).subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub = p2.2 := by
                      simp [TyApp.subst, htaSpec.1]
                    rw [hsubA] at hresA
                    have hresNst := has_resolve_eq_iff_toOption (pc := pc) (κ₁ := ctx.κ_callee)
                      (κ₂ := ctx.κ_caller) (t₁ := .assoc c' assocId) (t₂ := p2.2.withNst nst) (ty := rty.ty)
                      (po := rty.pointee) (by
                        have hw := htaSpec.2.1 nst
                        calc (TyApp.resolve? T pc ctx.κ_callee (.assoc c' assocId) false 64).toOption.map
                               (fun r => (r.ty, r.pointee))
                            = (TyApp.resolve? T pc ctx.κ_caller p2.2 false 64).toOption.map
                               (fun r => (r.ty, r.pointee)) := congrArg (Option.map _) hresA
                          _ = (TyApp.resolve? T pc ctx.κ_caller (p2.2.withNst nst) false 64).toOption.map
                               (fun r => (r.ty, r.pointee)) := hw.symm)
                    have ihA := ihNoAddr af' kCallee' (by omega) (by omega) (by omega) hf'
                      (.assoc c' assocId) (by simpa [TyApp.inBounds] using hc') haCov trivial
                      (TyApp.evalAliasDepthLe_assoc _ _ _ _ _ _)
                    rw [hsubA] at ihA
                    have hnstOwn := OFE.Dist.of_eq (n := n) (BIBase.BiEntails.to_eq
                      (htaPreds.1 nst γt v af' (by omega) (by omega)))
                    rw [propext hresNst]
                    exact sep_ne.ne .rfl (ihA.trans hnstOwn.symm)
                  | none =>
                    simp only [hf2, Option.map_none] at htaSpec htaPreds ⊢
                    refine OFE.Dist.of_eq (BIBase.BiEntails.to_eq ⟨?_, ?_⟩)
                    · cases hsem : ctx.κ_callee.traitArgs[c']?.bind (·.assocSem assocId) with
                      | none =>
                        unfold evalOwnNoAddr; rw [hsem]; dsimp only
                        iintro ⟨%ha, %hfalse⟩
                        cases hfalse
                      | some I =>
                        unfold evalOwnNoAddr; rw [hsem]; dsimp only
                        iintro ⟨%ha, Hc⟩
                        rcases ha with ⟨r_a, ha, hty_eq, _⟩
                        have h1 := (htaPreds.1 r_a γt v houter ha).1
                        rw [hsem, hty_eq] at h1
                        iapply h1; iexact Hc
                    · by_cases hps : isPureScalarTy rty.ty = true
                      · simp only [hps, ↓reduceIte]
                        have hnd : depth = 0 := by
                          simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.1.1
                        have hex1 : extraTys = [] := by
                          cases extraTys with
                          | nil => rfl
                          | cons _ _ => simp at hcond
                        have hex2 : extraConsts = [] := by
                          cases extraConsts with
                          | nil => rfl
                          | cons _ _ => simp at hcond
                        have hex3 : extraTrs = [] := by
                          cases extraTrs with
                          | nil => rfl
                          | cons _ _ => simp at hcond
                        subst hnd hex1 hex2 hex3
                        have hresPoly : MiniRust.Poly.resolvePoly? T pc.bundle
                            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                            id false 64 = .ok rty := by
                          have hrp := hres
                          rw [TyApp.resolve?_polyWith pc ctx.κ_callee] at hrp
                          obtain ⟨rTys', hlist', hrest0⟩ := except_bind_ok hrp
                          obtain ⟨rTrs', htrs', hpoly'⟩ := except_bind_ok hrest0
                          rw [hlist] at hlist'; cases hlist'
                          rw [htrs] at htrs'; cases htrs'
                          exact hpoly'
                        have htrC : rTrs[c]? = some r := by
                          have hta_res : TraitArg.resolve? ctx.κ_callee (.clause c') = .ok r := by
                            unfold TraitArg.resolve?
                            have hsk : ctx.κ_callee.traitArgs[c']? = some ctx.κ_callee.traitArgs[c'] :=
                              List.getElem?_eq_getElem hc'
                            have htrSpec := ctx.htr c' ctx.κ_callee.traitArgs[c'] (.concrete r assocTys') hsk
                              (by rw [hgetTr, hsubc])
                            unfold TraitArg.resolve? at htrSpec
                            simp only [Pure.pure, Except.pure, Except.ok.injEq] at htrSpec
                            simp [hsk, Pure.pure, Except.pure, htrSpec]
                          have hgetRes : ∀ (xs : List (TraitArg TyApp)) (rs : List ResolvedTraitRef)
                              (idx : Nat) (ta0 : TraitArg TyApp) (r0 : ResolvedTraitRef),
                              TyApp.resolveTraitArgs? T pc ctx.κ_callee xs = .ok rs →
                              xs[idx]? = some ta0 → TraitArg.resolve? ctx.κ_callee ta0 = .ok r0 →
                              rs[idx]? = some r0 := by
                            intro xs
                            induction xs with
                            | nil => intro rs idx _ _ _ hx _; cases hx
                            | cons x xs ih =>
                              intro rs idx ta0 r0 hx hidx hres0
                              unfold TyApp.resolveTraitArgs? at hx
                              obtain ⟨r1, hr1, hr2⟩ := except_bind_ok hx
                              obtain ⟨rs1, hrs1, hr3⟩ := except_bind_ok hr2
                              simp only [Pure.pure, Except.pure, Except.ok.injEq] at hr3; subst hr3
                              cases idx with
                              | zero =>
                                simp only [List.getElem?_cons_zero, Option.some.injEq] at hidx; subst hidx
                                rw [hr1] at hres0; cases hres0; rfl
                              | succ idx' => exact ih rs1 idx' ta0 r0 hrs1 hidx hres0
                          exact hgetRes trArgs rTrs c (.clause c') r htrs hta hta_res
                        have hinv := resolvePoly?_traitType_clause_inv pc.bundle hpty hdef htrC hresPoly
                        obtain ⟨r_a, ha, hty_eq, hpt_eq⟩ := htaSpec.2 rty hps hinv
                        have h1 := (htaPreds.1 r_a γt v houter ha).2
                        have hps0 : isPureScalarTy r_a.ty = true := by rw [hty_eq]; exact hps
                        simp only [hps0, ↓reduceIte] at h1
                        rw [hty_eq] at h1
                        iintro Hrhs
                        isplitr
                        · ipureintro; exact ⟨r_a, ha, hty_eq, hpt_eq⟩
                        · cases hsem : ctx.κ_callee.traitArgs[c']?.bind (·.assocSem assocId) with
                          | none =>
                            unfold evalOwnNoAddr; rw [hsem] at h1 ⊢; dsimp only at h1 ⊢
                            iapply h1; iexact Hrhs
                          | some I =>
                            unfold evalOwnNoAddr; rw [hsem] at h1 ⊢; dsimp only at h1 ⊢
                            iapply h1; iexact Hrhs
                      · have hpf : isPureScalarTy rty.ty = false := Bool.eq_false_iff.mpr hps
                        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
                        iintro %h; cases h
              | concrete r assocTys =>
                simp only [Option.map_some, TyApp.substTraitArg_concrete]
                have hfind : ∀ (xs : List (Nat × TyApp)),
                    (xs.map (fun (aid, a) => (aid, TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub a))).find? (·.1 == assocId) =
                    (xs.find? (·.1 == assocId)).map (fun (aid, a) => (aid, TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub a)) := by
                  intro xs; induction xs with
                  | nil => rfl
                  | cons p rest ih =>
                    rcases p with ⟨aid, a⟩; simp only [List.map_cons, List.find?_cons]
                    cases (aid == assocId); exact ih; rfl
                rw [hfind assocTys]
                cases hf_find : assocTys.find? (·.1 == assocId) with
                | none => simp only [Option.map_none]; exact .rfl
                | some p =>
                  rcases p with ⟨aid0, a0⟩
                  simp only [Option.map_some, hf_find] at hdepth ⊢
                  have hc := hconc.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                  rw [TyApp.concreteAssocsPolyRootTraitArg_concrete] at hc
                  obtain ⟨⟨id0, ts0, cs0, trs0, hp0 | hp0⟩, hcRoot⟩ :=
                    hc (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                  · have hp0' : a0 = TyApp.poly id0 ts0 cs0 trs0 := hp0
                    have hsubNst : (a0.withNst nst).subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub =
                        (a0.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub).withNst nst := by
                      rw [hp0']; cases nst <;> simp
                    have hcov0 := hcov.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                    rw [TyApp.assocCoveredTraitArg_concrete] at hcov0
                    have haCov0 : TyApp.AssocCovered ctx.trSub ctx.assocSub (a0.withNst nst) := by
                      rw [TyApp.assocCovered_withNst]
                      exact hcov0 (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                    have haBd0 : (a0.withNst nst).inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                      have hbc := hbd.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                      rw [TyApp.inBoundsTraitArg_concrete, List.all_eq_true] at hbc
                      rw [TyApp.inBounds_withNst]
                      exact hbc (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                    have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                      ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc (a0.withNst nst) false haBd0 haCov0
                    have ihA := ihNoAddr af' kCallee' (by omega) (by omega) (by omega) hf'
                      (a0.withNst nst) haBd0 haCov0
                      (by rw [TyApp.concreteAssocsPolyRoot_withNst]; exact hcRoot)
                      (by rw [TyApp.evalAliasDepthLe_withNst]; exact hdepth)
                    rw [hsubNst] at hresA ihA
                    have hpureEq :
                        (∃ r_a, TyApp.resolve? T pc ctx.κ_callee (a0.withNst nst) false 64 = .ok r_a ∧
                          r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) =
                        (∃ r_a, TyApp.resolve? T pc ctx.κ_caller
                          ((a0.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub).withNst nst) false 64 = .ok r_a ∧
                          r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) :=
                      propext (has_resolve_eq_iff_toOption (by rw [hresA]))
                    rw [hpureEq]
                    exact sep_ne.ne .rfl ihA
                  · have hp0' : a0 = TyApp.polyNoTrees id0 ts0 cs0 trs0 := hp0
                    have hsubNst : (a0.withNst nst).subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub =
                        (a0.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub).withNst nst := by
                      rw [hp0']; cases nst <;> simp
                    have hcov0 := hcov.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                    rw [TyApp.assocCoveredTraitArg_concrete] at hcov0
                    have haCov0 : TyApp.AssocCovered ctx.trSub ctx.assocSub (a0.withNst nst) := by
                      rw [TyApp.assocCovered_withNst]
                      exact hcov0 (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                    have haBd0 : (a0.withNst nst).inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                      have hbc := hbd.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                      rw [TyApp.inBoundsTraitArg_concrete, List.all_eq_true] at hbc
                      rw [TyApp.inBounds_withNst]
                      exact hbc (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                    have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                      ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc (a0.withNst nst) false haBd0 haCov0
                    have ihA := ihNoAddr af' kCallee' (by omega) (by omega) (by omega) hf'
                      (a0.withNst nst) haBd0 haCov0
                      (by rw [TyApp.concreteAssocsPolyRoot_withNst]; exact hcRoot)
                      (by rw [TyApp.evalAliasDepthLe_withNst]; exact hdepth)
                    rw [hsubNst] at hresA ihA
                    have hpureEq :
                        (∃ r_a, TyApp.resolve? T pc ctx.κ_callee (a0.withNst nst) false 64 = .ok r_a ∧
                          r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) =
                        (∃ r_a, TyApp.resolve? T pc ctx.κ_caller
                          ((a0.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub).withNst nst) false 64 = .ok r_a ∧
                          r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) :=
                      propext (has_resolve_eq_iff_toOption (by rw [hresA]))
                    rw [hpureEq]
                    exact sep_ne.ne .rfl ihA
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            exact .rfl
        | TraitImpl implId _ tArgs cArgs' trArgs' =>
          dsimp only
          rw [hdef] at hdepth; dsimp only at hdepth
          cases hfi : findTraitImpl? pc.bundle implId with
          | error _ => exact .rfl
          | ok timpl =>
            rw [hfi] at hdepth; dsimp only at hdepth
            cases hct : resolveConstsAndTraits T pc.bundle
                { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                (cArgs' ++ extraConsts) (trArgs' ++ extraTrs) 63 with
            | error _ => exact .rfl
            | ok pr =>
              rcases pr with ⟨mConsts', rTraits'⟩; dsimp only
              cases hf_impl : timpl.types.find? (·.1 == assocId) with
              | none => exact .rfl
              | some p =>
                rcases p with ⟨fst, assocPolyTy⟩
                rw [hf_impl] at hdepth; dsimp only at hdepth ⊢
                let body := TyApp.polyWith nst assocPolyTy
                  ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                  mConsts'
                  (buildTraitArgs pc.bundle tyApps cArgs trArgs (trArgs' ++ extraTrs) rTraits')
                have haBd : body.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                  rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
                  refine ⟨fun x hx => ?_, buildTraitArgs_inBounds hbd.1 hbd.2⟩
                  simp only [List.mem_map] at hx; rcases hx with ⟨tid, _, rfl⟩
                  rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
                  exact hbd
                have haCov : body.AssocCovered ctx.trSub ctx.assocSub := by
                  rw [TyApp.assocCovered_polyWith]
                  refine ⟨fun x hx => ?_, buildTraitArgs_assocCovered hcov.1 hcov.2⟩
                  simp only [List.mem_map] at hx; rcases hx with ⟨tid, _, rfl⟩
                  rw [TyApp.assocCovered_poly]; exact hcov
                have haConc : body.ConcreteAssocsPolyRoot := by
                  rw [TyApp.concreteAssocsPolyRoot_polyWith]
                  refine ⟨fun x hx => ?_, buildTraitArgs_concreteAssocsPolyRoot hconc.1 hconc.2⟩
                  simp only [List.mem_map] at hx; rcases hx with ⟨tid, _, rfl⟩
                  rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc
                have hctInv := resolveConstsAndTraits_traitRefs_inv hct
                have haDepth : TyApp.evalAliasDepthLe pc.bundle body kCallee'
                    (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true := by
                  have hbt := buildTraitArgs_stripMeta_eq_synth pc.bundle
                    { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                    tyApps cArgs trArgs (trArgs' ++ extraTrs) rTraits' 63 hctInv.1 hctInv.2
                  have hshape : (TyApp.poly assocPolyTy
                      ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
                      ((trArgs' ++ extraTrs).map (synthTraitArgForDepth 16 pc.bundle tyApps cArgs trArgs))).stripMeta =
                      body.stripMeta := by
                    simp only [body, TyApp.stripMeta_poly, TyApp.stripMeta_polyWith,
                      List.map_map, Function.comp_def, hbt]
                  rw [← TyApp.evalAliasDepthLe_congr_shape pc.bundle
                    (fun id => (sem.adtEnv id).map (·.isContractive)) kCallee' structFuel hshape]
                  exact hdepth
                have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                  ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                  ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc body false haBd haCov
                have ihA := ihNoAddr af' kCallee' (by omega) (by omega) (by omega) hf'
                  body haBd haCov haConc haDepth
                have hbodySub : body.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub =
                    TyApp.polyWith nst assocPolyTy
                      ((tArgs ++ extraTys).map fun tid => TyApp.poly tid
                        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
                      mConsts'
                      (buildTraitArgs pc.bundle
                        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
                        (trArgs' ++ extraTrs) rTraits') := by
                  simp only [body, TyApp.subst_polyWith, TyApp.subst_poly, List.map_map,
                    Function.comp_def, buildTraitArgs_subst]
                rw [hbodySub] at hresA ihA
                have hpureEq :
                    (∃ r_a, TyApp.resolve? T pc ctx.κ_callee body false 64 = .ok r_a ∧
                      r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) =
                    (∃ r_a, TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst assocPolyTy
                        ((tArgs ++ extraTys).map fun tid => TyApp.poly tid
                          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
                        mConsts'
                        (buildTraitArgs pc.bundle
                          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
                          (trArgs' ++ extraTrs) rTraits')) false 64 = .ok r_a ∧
                      r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) :=
                  propext (has_resolve_eq_iff_toOption (by rw [hresA]))
                rw [hpureEq]
                exact sep_ne.ne .rfl ihA
        | _ => dsimp only; exact .rfl

private theorem evalOwnPlacePoly_subst_traitType {n kArg : Nat}
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) (aliasFuel kCallee structFuel : Nat)
    (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
    (hf : SubstFuelPreds ctx kArg aliasFuel)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (houter : (fun x : LLBCVal => match x with | .bot => False | .loanMut _ => False | .loanShr _ _ => False | _ => True) v)
    (hbd : (∀ x ∈ tyApps, x.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) ∧
           (∀ x ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length x = true))
    (hcov : (∀ t ∈ tyApps, t.AssocCovered ctx.trSub ctx.assocSub) ∧
            (∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr))
    (hconc : (∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot) ∧
             (∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr))
    (hdepth : TyApp.evalAliasDepthLe pc.bundle (.poly id tyApps cArgs trArgs) kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 = .ok rty)
    (hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 = .ok rTys)
    (hlist2 : TyApp.resolveList? T pc ctx.κ_caller (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs = .ok rTrs)
    (htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) = .ok rTrs)
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    (hpty : getPolyTy? pc.bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (ihPlace : ∀ (af' kC' : Nat), af' < aliasFuel → kC' + kArg ≤ af' → kC' + kArg ≤ 64 →
      SubstFuelPreds ctx kArg af' →
      ∀ (t : TyApp),
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      TyApp.evalAliasDepthLe pc.bundle t kC' (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true →
      evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt p v af' ≡{n}≡
        evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt p v af') :
    evalOwnPlacePoly ctx.κ_callee (evalTyAppPreds ctx.κ_callee) nst id tyApps cArgs trArgs γt p v aliasFuel ≡{n}≡
      evalOwnPlacePoly ctx.κ_caller (evalTyAppPreds ctx.κ_caller) nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt p v aliasFuel := by
  unfold evalOwnPlacePoly
  rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty]
  dsimp only
  suffices hmain :
      (fun af : Nat =>
        match af with
        | 0 => iprop(False)
        | aliasFuel' + 1 =>
          match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs trId assocId
              extraTys extraConsts extraTrs nst with
          | some a =>
            iprop(⌜∃ r_a, TyApp.resolve? T pc ctx.κ_callee a false 64 = Except.ok r_a ∧
                      r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee⌝ ∗
                  evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) a γt p v aliasFuel')
          | none =>
            if isPureScalarTy rty.ty = true then
              iprop(∃ mv, live_place_pts T pc.env p (DFrac.own 1) mv rty.ty ∗ concretizesResolvedTy T pc rty.ty v mv)
            else iprop(False)) aliasFuel ≡{n}≡
      (fun af : Nat =>
        match af with
        | 0 => iprop(False)
        | aliasFuel' + 1 =>
          match resolveTraitTypeApp? T pc.bundle rTys
              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
              cArgs rTrs
              (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
              trId assocId extraTys extraConsts extraTrs nst with
          | some a =>
            iprop(⌜∃ r_a, TyApp.resolve? T pc ctx.κ_caller a false 64 = Except.ok r_a ∧
                      r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee⌝ ∗
                  evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) a γt p v aliasFuel')
          | none =>
            if isPureScalarTy rty.ty = true then
              iprop(∃ mv, live_place_pts T pc.env p (DFrac.own 1) mv rty.ty ∗ concretizesResolvedTy T pc rty.ty v mv)
            else iprop(False)) aliasFuel by
    cases v <;> first | exact False.elim houter | exact hmain
  dsimp only
  cases hkC : kCallee with
  | zero =>
    unfold TyApp.evalAliasDepthLe at hdepth
    rw [hpty, hkC] at hdepth; cases hdepth
  | succ kCallee' =>
    unfold TyApp.evalAliasDepthLe at hdepth
    rw [hpty, hkC] at hdepth; dsimp only at hdepth
    cases aliasFuel with
    | zero => omega
    | succ af' =>
      dsimp only
      have hf' := hf.toPred
      unfold resolveTraitTypeApp?
      cases hdef : getTraitRefDef? pc.bundle trId with
      | error _ => dsimp only; exact .rfl
      | ok trd =>
        cases trd with
        | Clause depth c traitId =>
          dsimp only
          by_cases hcond :
              (depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty) = true
          · simp only [hcond, ↓reduceIte, List.getElem?_map]
            rw [hdef] at hdepth; dsimp only at hdepth; simp only [hcond, ↓reduceIte] at hdepth
            cases hta : trArgs[c]? with
            | none => exact .rfl
            | some ta =>
              rw [hta] at hdepth
              cases ta with
              | clause c' =>
                have hc' : c' < ctx.κ_callee.traitArgs.length := by
                  simpa [TyApp.inBoundsTraitArg_clause] using
                    hbd.2 (.clause c') (List.mem_of_getElem? hta)
                have hc'_tr : c' < ctx.trSub.length := by have := ctx.htrLen; omega
                have hgetTr : ctx.trSub[c']? = some ctx.trSub[c'] :=
                  List.getElem?_eq_getElem hc'_tr
                have htaSpec := hf'.htrAssoc c' ctx.trSub[c'] assocId hc' hgetTr
                have htaPreds := hf'.htrAssocPreds c' ctx.trSub[c'] assocId hc' hgetTr
                rw [Option.map_some, TyApp.substTraitArg_clause, hgetTr, Option.getD_some]
                cases hsubc : ctx.trSub[c'] with
                | clause c'' =>
                  rw [hsubc] at htaSpec; dsimp only
                  have haCov : TyApp.AssocCovered ctx.trSub ctx.assocSub (.assoc c' assocId) := by
                    rw [TyApp.assocCovered_assoc]
                    rcases htaSpec with haEq | ⟨_, _⟩
                    · left; simp [haEq]
                    · right; exact ⟨c'', by simp [hgetTr, hsubc]⟩
                  have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                    ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                    ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc (.assoc c' assocId) false
                    (by simpa [TyApp.inBounds] using hc') haCov
                  have hsubA : (.assoc c' assocId : TyApp).subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub =
                      .assoc c'' assocId := by
                    rcases htaSpec with haEq | ⟨haNone, _⟩
                    · simp [TyApp.subst, haEq]
                    · simp [TyApp.subst, haNone, hgetTr, hsubc]
                  rw [hsubA] at hresA
                  have ihA := ihPlace af' kCallee' (by omega) (by omega) (by omega) hf'
                    (.assoc c' assocId) (by simpa [TyApp.inBounds] using hc') haCov trivial
                    (TyApp.evalAliasDepthLe_assoc _ _ _ _ _ _)
                  rw [hsubA] at ihA
                  have hpureEq :
                      (∃ r_a, TyApp.resolve? T pc ctx.κ_callee (.assoc c' assocId) false 64 = .ok r_a ∧
                        r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) =
                      (∃ r_a, TyApp.resolve? T pc ctx.κ_caller (.assoc c'' assocId) false 64 = .ok r_a ∧
                        r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) :=
                    propext (has_resolve_eq_iff_toOption (by rw [hresA]))
                  rw [hpureEq]
                  exact sep_ne.ne .rfl ihA
                | concrete r assocTys' =>
                  rw [hsubc] at htaSpec htaPreds; dsimp only at htaSpec htaPreds ⊢
                  cases hf2 : assocTys'.find? (·.1 == assocId) with
                  | some p2 =>
                    simp only [hf2, Option.map_some] at htaSpec htaPreds ⊢
                    have haCov : TyApp.AssocCovered ctx.trSub ctx.assocSub (.assoc c' assocId) := by
                      rw [TyApp.assocCovered_assoc]; left; simp [htaSpec.1]
                    have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                      ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc (.assoc c' assocId) false
                      (by simpa [TyApp.inBounds] using hc') haCov
                    have hsubA : (.assoc c' assocId : TyApp).subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub = p2.2 := by
                      simp [TyApp.subst, htaSpec.1]
                    rw [hsubA] at hresA
                    have hresNst := has_resolve_eq_iff_toOption (pc := pc) (κ₁ := ctx.κ_callee)
                      (κ₂ := ctx.κ_caller) (t₁ := .assoc c' assocId) (t₂ := p2.2.withNst nst) (ty := rty.ty)
                      (po := rty.pointee) (by
                        have hw := htaSpec.2.1 nst
                        calc (TyApp.resolve? T pc ctx.κ_callee (.assoc c' assocId) false 64).toOption.map
                               (fun r => (r.ty, r.pointee))
                            = (TyApp.resolve? T pc ctx.κ_caller p2.2 false 64).toOption.map
                               (fun r => (r.ty, r.pointee)) := congrArg (Option.map _) hresA
                          _ = (TyApp.resolve? T pc ctx.κ_caller (p2.2.withNst nst) false 64).toOption.map
                               (fun r => (r.ty, r.pointee)) := hw.symm)
                    have ihA := ihPlace af' kCallee' (by omega) (by omega) (by omega) hf'
                      (.assoc c' assocId) (by simpa [TyApp.inBounds] using hc') haCov trivial
                      (TyApp.evalAliasDepthLe_assoc _ _ _ _ _ _)
                    rw [hsubA] at ihA
                    have hnstOwn := OFE.Dist.of_eq (n := n) (BIBase.BiEntails.to_eq
                      (htaPreds.2.1 nst γt p v af' (by omega) (by omega)))
                    rw [propext hresNst]
                    exact sep_ne.ne .rfl (ihA.trans hnstOwn.symm)
                  | none =>
                    simp only [hf2, Option.map_none] at htaSpec htaPreds ⊢
                    refine OFE.Dist.of_eq (BIBase.BiEntails.to_eq ⟨?_, ?_⟩)
                    · cases hsem : ctx.κ_callee.traitArgs[c']?.bind (·.assocSem assocId) with
                      | none =>
                        unfold evalOwnPlace; rw [hsem]; dsimp only
                        iintro ⟨%ha, %hfalse⟩
                        cases hfalse
                      | some I =>
                        unfold evalOwnPlace; rw [hsem]; dsimp only
                        iintro ⟨%ha, Hc⟩
                        rcases ha with ⟨r_a, ha, hty_eq, _⟩
                        have h1 := (htaPreds.2.1 r_a γt p v houter ha).1
                        rw [hsem, hty_eq] at h1
                        iapply h1; iexact Hc
                    · by_cases hps : isPureScalarTy rty.ty = true
                      · simp only [hps, ↓reduceIte]
                        have hnd : depth = 0 := by
                          simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.1.1
                        have hex1 : extraTys = [] := by
                          cases extraTys with
                          | nil => rfl
                          | cons _ _ => simp at hcond
                        have hex2 : extraConsts = [] := by
                          cases extraConsts with
                          | nil => rfl
                          | cons _ _ => simp at hcond
                        have hex3 : extraTrs = [] := by
                          cases extraTrs with
                          | nil => rfl
                          | cons _ _ => simp at hcond
                        subst hnd hex1 hex2 hex3
                        have hresPoly : MiniRust.Poly.resolvePoly? T pc.bundle
                            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                            id false 64 = .ok rty := by
                          have hrp := hres
                          rw [TyApp.resolve?_polyWith pc ctx.κ_callee] at hrp
                          obtain ⟨rTys', hlist', hrest0⟩ := except_bind_ok hrp
                          obtain ⟨rTrs', htrs', hpoly'⟩ := except_bind_ok hrest0
                          rw [hlist] at hlist'; cases hlist'
                          rw [htrs] at htrs'; cases htrs'
                          exact hpoly'
                        have htrC : rTrs[c]? = some r := by
                          have hta_res : TraitArg.resolve? ctx.κ_callee (.clause c') = .ok r := by
                            unfold TraitArg.resolve?
                            have hsk : ctx.κ_callee.traitArgs[c']? = some ctx.κ_callee.traitArgs[c'] :=
                              List.getElem?_eq_getElem hc'
                            have htrSpec := ctx.htr c' ctx.κ_callee.traitArgs[c'] (.concrete r assocTys') hsk
                              (by rw [hgetTr, hsubc])
                            unfold TraitArg.resolve? at htrSpec
                            simp only [Pure.pure, Except.pure, Except.ok.injEq] at htrSpec
                            simp [hsk, Pure.pure, Except.pure, htrSpec]
                          have hgetRes : ∀ (xs : List (TraitArg TyApp)) (rs : List ResolvedTraitRef)
                              (idx : Nat) (ta0 : TraitArg TyApp) (r0 : ResolvedTraitRef),
                              TyApp.resolveTraitArgs? T pc ctx.κ_callee xs = .ok rs →
                              xs[idx]? = some ta0 → TraitArg.resolve? ctx.κ_callee ta0 = .ok r0 →
                              rs[idx]? = some r0 := by
                            intro xs
                            induction xs with
                            | nil => intro rs idx _ _ _ hx _; cases hx
                            | cons x xs ih =>
                              intro rs idx ta0 r0 hx hidx hres0
                              unfold TyApp.resolveTraitArgs? at hx
                              obtain ⟨r1, hr1, hr2⟩ := except_bind_ok hx
                              obtain ⟨rs1, hrs1, hr3⟩ := except_bind_ok hr2
                              simp only [Pure.pure, Except.pure, Except.ok.injEq] at hr3; subst hr3
                              cases idx with
                              | zero =>
                                simp only [List.getElem?_cons_zero, Option.some.injEq] at hidx; subst hidx
                                rw [hr1] at hres0; cases hres0; rfl
                              | succ idx' => exact ih rs1 idx' ta0 r0 hrs1 hidx hres0
                          exact hgetRes trArgs rTrs c (.clause c') r htrs hta hta_res
                        have hinv := resolvePoly?_traitType_clause_inv pc.bundle hpty hdef htrC hresPoly
                        obtain ⟨r_a, ha, hty_eq, hpt_eq⟩ := htaSpec.2 rty hps hinv
                        have h1 := (htaPreds.2.1 r_a γt p v houter ha).2
                        have hps0 : isPureScalarTy r_a.ty = true := by rw [hty_eq]; exact hps
                        simp only [hps0, ↓reduceIte] at h1
                        rw [hty_eq] at h1
                        iintro Hrhs
                        isplitr
                        · ipureintro; exact ⟨r_a, ha, hty_eq, hpt_eq⟩
                        · cases hsem : ctx.κ_callee.traitArgs[c']?.bind (·.assocSem assocId) with
                          | none =>
                            unfold evalOwnPlace; rw [hsem] at h1 ⊢; dsimp only at h1 ⊢
                            iapply h1; iexact Hrhs
                          | some I =>
                            unfold evalOwnPlace; rw [hsem] at h1 ⊢; dsimp only at h1 ⊢
                            iapply h1; iexact Hrhs
                      · have hpf : isPureScalarTy rty.ty = false := Bool.eq_false_iff.mpr hps
                        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
                        iintro %h; cases h
              | concrete r assocTys =>
                simp only [Option.map_some, TyApp.substTraitArg_concrete]
                have hfind : ∀ (xs : List (Nat × TyApp)),
                    (xs.map (fun (aid, a) => (aid, TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub a))).find? (·.1 == assocId) =
                    (xs.find? (·.1 == assocId)).map (fun (aid, a) => (aid, TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub a)) := by
                  intro xs; induction xs with
                  | nil => rfl
                  | cons p rest ih =>
                    rcases p with ⟨aid, a⟩; simp only [List.map_cons, List.find?_cons]
                    cases (aid == assocId); exact ih; rfl
                rw [hfind assocTys]
                cases hf_find : assocTys.find? (·.1 == assocId) with
                | none => simp only [Option.map_none]; exact .rfl
                | some p =>
                  rcases p with ⟨aid0, a0⟩
                  simp only [Option.map_some, hf_find] at hdepth ⊢
                  have hc := hconc.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                  rw [TyApp.concreteAssocsPolyRootTraitArg_concrete] at hc
                  obtain ⟨⟨id0, ts0, cs0, trs0, hp0 | hp0⟩, hcRoot⟩ :=
                    hc (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                  · have hp0' : a0 = TyApp.poly id0 ts0 cs0 trs0 := hp0
                    have hsubNst : (a0.withNst nst).subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub =
                        (a0.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub).withNst nst := by
                      rw [hp0']; cases nst <;> simp
                    have hcov0 := hcov.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                    rw [TyApp.assocCoveredTraitArg_concrete] at hcov0
                    have haCov0 : TyApp.AssocCovered ctx.trSub ctx.assocSub (a0.withNst nst) := by
                      rw [TyApp.assocCovered_withNst]
                      exact hcov0 (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                    have haBd0 : (a0.withNst nst).inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                      have hbc := hbd.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                      rw [TyApp.inBoundsTraitArg_concrete, List.all_eq_true] at hbc
                      rw [TyApp.inBounds_withNst]
                      exact hbc (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                    have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                      ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc (a0.withNst nst) false haBd0 haCov0
                    have ihA := ihPlace af' kCallee' (by omega) (by omega) (by omega) hf'
                      (a0.withNst nst) haBd0 haCov0
                      (by rw [TyApp.concreteAssocsPolyRoot_withNst]; exact hcRoot)
                      (by rw [TyApp.evalAliasDepthLe_withNst]; exact hdepth)
                    rw [hsubNst] at hresA ihA
                    have hpureEq :
                        (∃ r_a, TyApp.resolve? T pc ctx.κ_callee (a0.withNst nst) false 64 = .ok r_a ∧
                          r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) =
                        (∃ r_a, TyApp.resolve? T pc ctx.κ_caller
                          ((a0.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub).withNst nst) false 64 = .ok r_a ∧
                          r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) :=
                      propext (has_resolve_eq_iff_toOption (by rw [hresA]))
                    rw [hpureEq]
                    exact sep_ne.ne .rfl ihA
                  · have hp0' : a0 = TyApp.polyNoTrees id0 ts0 cs0 trs0 := hp0
                    have hsubNst : (a0.withNst nst).subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub =
                        (a0.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub).withNst nst := by
                      rw [hp0']; cases nst <;> simp
                    have hcov0 := hcov.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                    rw [TyApp.assocCoveredTraitArg_concrete] at hcov0
                    have haCov0 : TyApp.AssocCovered ctx.trSub ctx.assocSub (a0.withNst nst) := by
                      rw [TyApp.assocCovered_withNst]
                      exact hcov0 (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                    have haBd0 : (a0.withNst nst).inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                      have hbc := hbd.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                      rw [TyApp.inBoundsTraitArg_concrete, List.all_eq_true] at hbc
                      rw [TyApp.inBounds_withNst]
                      exact hbc (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                    have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                      ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc (a0.withNst nst) false haBd0 haCov0
                    have ihA := ihPlace af' kCallee' (by omega) (by omega) (by omega) hf'
                      (a0.withNst nst) haBd0 haCov0
                      (by rw [TyApp.concreteAssocsPolyRoot_withNst]; exact hcRoot)
                      (by rw [TyApp.evalAliasDepthLe_withNst]; exact hdepth)
                    rw [hsubNst] at hresA ihA
                    have hpureEq :
                        (∃ r_a, TyApp.resolve? T pc ctx.κ_callee (a0.withNst nst) false 64 = .ok r_a ∧
                          r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) =
                        (∃ r_a, TyApp.resolve? T pc ctx.κ_caller
                          ((a0.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub).withNst nst) false 64 = .ok r_a ∧
                          r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) :=
                      propext (has_resolve_eq_iff_toOption (by rw [hresA]))
                    rw [hpureEq]
                    exact sep_ne.ne .rfl ihA
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            exact .rfl
        | TraitImpl implId _ tArgs cArgs' trArgs' =>
          dsimp only
          rw [hdef] at hdepth; dsimp only at hdepth
          cases hfi : findTraitImpl? pc.bundle implId with
          | error _ => exact .rfl
          | ok timpl =>
            rw [hfi] at hdepth; dsimp only at hdepth
            cases hct : resolveConstsAndTraits T pc.bundle
                { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                (cArgs' ++ extraConsts) (trArgs' ++ extraTrs) 63 with
            | error _ => exact .rfl
            | ok pr =>
              rcases pr with ⟨mConsts', rTraits'⟩; dsimp only
              cases hf_impl : timpl.types.find? (·.1 == assocId) with
              | none => exact .rfl
              | some p =>
                rcases p with ⟨fst, assocPolyTy⟩
                rw [hf_impl] at hdepth; dsimp only at hdepth ⊢
                let body := TyApp.polyWith nst assocPolyTy
                  ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                  mConsts'
                  (buildTraitArgs pc.bundle tyApps cArgs trArgs (trArgs' ++ extraTrs) rTraits')
                have haBd : body.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                  rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
                  refine ⟨fun x hx => ?_, buildTraitArgs_inBounds hbd.1 hbd.2⟩
                  simp only [List.mem_map] at hx; rcases hx with ⟨tid, _, rfl⟩
                  rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
                  exact hbd
                have haCov : body.AssocCovered ctx.trSub ctx.assocSub := by
                  rw [TyApp.assocCovered_polyWith]
                  refine ⟨fun x hx => ?_, buildTraitArgs_assocCovered hcov.1 hcov.2⟩
                  simp only [List.mem_map] at hx; rcases hx with ⟨tid, _, rfl⟩
                  rw [TyApp.assocCovered_poly]; exact hcov
                have haConc : body.ConcreteAssocsPolyRoot := by
                  rw [TyApp.concreteAssocsPolyRoot_polyWith]
                  refine ⟨fun x hx => ?_, buildTraitArgs_concreteAssocsPolyRoot hconc.1 hconc.2⟩
                  simp only [List.mem_map] at hx; rcases hx with ⟨tid, _, rfl⟩
                  rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc
                have hctInv := resolveConstsAndTraits_traitRefs_inv hct
                have haDepth : TyApp.evalAliasDepthLe pc.bundle body kCallee'
                    (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true := by
                  have hbt := buildTraitArgs_stripMeta_eq_synth pc.bundle
                    { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                    tyApps cArgs trArgs (trArgs' ++ extraTrs) rTraits' 63 hctInv.1 hctInv.2
                  have hshape : (TyApp.poly assocPolyTy
                      ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
                      ((trArgs' ++ extraTrs).map (synthTraitArgForDepth 16 pc.bundle tyApps cArgs trArgs))).stripMeta =
                      body.stripMeta := by
                    simp only [body, TyApp.stripMeta_poly, TyApp.stripMeta_polyWith,
                      List.map_map, Function.comp_def, hbt]
                  rw [← TyApp.evalAliasDepthLe_congr_shape pc.bundle
                    (fun id => (sem.adtEnv id).map (·.isContractive)) kCallee' structFuel hshape]
                  exact hdepth
                have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                  ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                  ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc body false haBd haCov
                have ihA := ihPlace af' kCallee' (by omega) (by omega) (by omega) hf'
                  body haBd haCov haConc haDepth
                have hbodySub : body.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub =
                    TyApp.polyWith nst assocPolyTy
                      ((tArgs ++ extraTys).map fun tid => TyApp.poly tid
                        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
                      mConsts'
                      (buildTraitArgs pc.bundle
                        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
                        (trArgs' ++ extraTrs) rTraits') := by
                  simp only [body, TyApp.subst_polyWith, TyApp.subst_poly, List.map_map,
                    Function.comp_def, buildTraitArgs_subst]
                rw [hbodySub] at hresA ihA
                have hpureEq :
                    (∃ r_a, TyApp.resolve? T pc ctx.κ_callee body false 64 = .ok r_a ∧
                      r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) =
                    (∃ r_a, TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst assocPolyTy
                        ((tArgs ++ extraTys).map fun tid => TyApp.poly tid
                          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
                        mConsts'
                        (buildTraitArgs pc.bundle
                          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
                          (trArgs' ++ extraTrs) rTraits')) false 64 = .ok r_a ∧
                      r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) :=
                  propext (has_resolve_eq_iff_toOption (by rw [hresA]))
                rw [hpureEq]
                exact sep_ne.ne .rfl ihA
        | _ => dsimp only; exact .rfl

private theorem evalShrPlacePoly_subst_traitType {n kArg : Nat}
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) (aliasFuel kCallee structFuel : Nat)
    (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
    (hf : SubstFuelPreds ctx kArg aliasFuel)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
    (hbd : (∀ x ∈ tyApps, x.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true) ∧
           (∀ x ∈ trArgs, TyApp.inBounds.inBoundsTraitArg ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length x = true))
    (hcov : (∀ t ∈ tyApps, t.AssocCovered ctx.trSub ctx.assocSub) ∧
            (∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg ctx.trSub ctx.assocSub tr))
    (hconc : (∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot) ∧
             (∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr))
    (hdepth : TyApp.evalAliasDepthLe pc.bundle (.poly id tyApps cArgs trArgs) kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 = .ok rty)
    (hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 = .ok rTys)
    (hlist2 : TyApp.resolveList? T pc ctx.κ_caller (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs = .ok rTrs)
    (htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) = .ok rTrs)
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    (hpty : getPolyTy? pc.bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (ihShr : ∀ (af' kC' : Nat), af' < aliasFuel → kC' + kArg ≤ af' → kC' + kArg ≤ 64 →
      SubstFuelPreds ctx kArg af' →
      ∀ (t : TyApp),
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      TyApp.evalAliasDepthLe pc.bundle t kC' (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true →
      evalShrPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt q p v af' ≡{n}≡
        evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt q p v af') :
    evalShrPlacePoly ctx.κ_callee (evalTyAppPreds ctx.κ_callee) nst id tyApps cArgs trArgs γt q p v aliasFuel ≡{n}≡
      evalShrPlacePoly ctx.κ_caller (evalTyAppPreds ctx.κ_caller) nst id
        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt q p v aliasFuel := by
  unfold evalShrPlacePoly
  rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty]
  dsimp only
  cases hkC : kCallee with
  | zero =>
    unfold TyApp.evalAliasDepthLe at hdepth
    rw [hpty, hkC] at hdepth; cases hdepth
  | succ kCallee' =>
    unfold TyApp.evalAliasDepthLe at hdepth
    rw [hpty, hkC] at hdepth; dsimp only at hdepth
    cases aliasFuel with
    | zero => omega
    | succ af' =>
      dsimp only
      have hf' := hf.toPred
      unfold resolveTraitTypeApp?
      cases hdef : getTraitRefDef? pc.bundle trId with
      | error _ => dsimp only; exact .rfl
      | ok trd =>
        cases trd with
        | Clause depth c traitId =>
          dsimp only
          by_cases hcond :
              (depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty) = true
          · simp only [hcond, ↓reduceIte, List.getElem?_map]
            rw [hdef] at hdepth; dsimp only at hdepth; simp only [hcond, ↓reduceIte] at hdepth
            cases hta : trArgs[c]? with
            | none => exact .rfl
            | some ta =>
              rw [hta] at hdepth
              cases ta with
              | clause c' =>
                have hc' : c' < ctx.κ_callee.traitArgs.length := by
                  simpa [TyApp.inBoundsTraitArg_clause] using
                    hbd.2 (.clause c') (List.mem_of_getElem? hta)
                have hc'_tr : c' < ctx.trSub.length := by have := ctx.htrLen; omega
                have hgetTr : ctx.trSub[c']? = some ctx.trSub[c'] :=
                  List.getElem?_eq_getElem hc'_tr
                have htaSpec := hf'.htrAssoc c' ctx.trSub[c'] assocId hc' hgetTr
                have htaPreds := hf'.htrAssocPreds c' ctx.trSub[c'] assocId hc' hgetTr
                rw [Option.map_some, TyApp.substTraitArg_clause, hgetTr, Option.getD_some]
                cases hsubc : ctx.trSub[c'] with
                | clause c'' =>
                  rw [hsubc] at htaSpec; dsimp only
                  have haCov : TyApp.AssocCovered ctx.trSub ctx.assocSub (.assoc c' assocId) := by
                    rw [TyApp.assocCovered_assoc]
                    rcases htaSpec with haEq | ⟨_, _⟩
                    · left; simp [haEq]
                    · right; exact ⟨c'', by simp [hgetTr, hsubc]⟩
                  have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                    ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                    ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc (.assoc c' assocId) false
                    (by simpa [TyApp.inBounds] using hc') haCov
                  have hsubA : (.assoc c' assocId : TyApp).subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub =
                      .assoc c'' assocId := by
                    rcases htaSpec with haEq | ⟨haNone, _⟩
                    · simp [TyApp.subst, haEq]
                    · simp [TyApp.subst, haNone, hgetTr, hsubc]
                  rw [hsubA] at hresA
                  have ihA := ihShr af' kCallee' (by omega) (by omega) (by omega) hf'
                    (.assoc c' assocId) (by simpa [TyApp.inBounds] using hc') haCov trivial
                    (TyApp.evalAliasDepthLe_assoc _ _ _ _ _ _)
                  rw [hsubA] at ihA
                  have hpureEq :
                      (∃ r_a, TyApp.resolve? T pc ctx.κ_callee (.assoc c' assocId) false 64 = .ok r_a ∧
                        r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) =
                      (∃ r_a, TyApp.resolve? T pc ctx.κ_caller (.assoc c'' assocId) false 64 = .ok r_a ∧
                        r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) :=
                    propext (has_resolve_eq_iff_toOption (by rw [hresA]))
                  rw [hpureEq]
                  exact sep_ne.ne .rfl ihA
                | concrete r assocTys' =>
                  rw [hsubc] at htaSpec htaPreds; dsimp only at htaSpec htaPreds ⊢
                  cases hf2 : assocTys'.find? (·.1 == assocId) with
                  | some p2 =>
                    simp only [hf2, Option.map_some] at htaSpec htaPreds ⊢
                    have haCov : TyApp.AssocCovered ctx.trSub ctx.assocSub (.assoc c' assocId) := by
                      rw [TyApp.assocCovered_assoc]; left; simp [htaSpec.1]
                    have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                      ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc (.assoc c' assocId) false
                      (by simpa [TyApp.inBounds] using hc') haCov
                    have hsubA : (.assoc c' assocId : TyApp).subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub = p2.2 := by
                      simp [TyApp.subst, htaSpec.1]
                    rw [hsubA] at hresA
                    have hresNst := has_resolve_eq_iff_toOption (pc := pc) (κ₁ := ctx.κ_callee)
                      (κ₂ := ctx.κ_caller) (t₁ := .assoc c' assocId) (t₂ := p2.2.withNst nst) (ty := rty.ty)
                      (po := rty.pointee) (by
                        have hw := htaSpec.2.1 nst
                        calc (TyApp.resolve? T pc ctx.κ_callee (.assoc c' assocId) false 64).toOption.map
                               (fun r => (r.ty, r.pointee))
                            = (TyApp.resolve? T pc ctx.κ_caller p2.2 false 64).toOption.map
                               (fun r => (r.ty, r.pointee)) := congrArg (Option.map _) hresA
                          _ = (TyApp.resolve? T pc ctx.κ_caller (p2.2.withNst nst) false 64).toOption.map
                               (fun r => (r.ty, r.pointee)) := hw.symm)
                    have ihA := ihShr af' kCallee' (by omega) (by omega) (by omega) hf'
                      (.assoc c' assocId) (by simpa [TyApp.inBounds] using hc') haCov trivial
                      (TyApp.evalAliasDepthLe_assoc _ _ _ _ _ _)
                    rw [hsubA] at ihA
                    have hnstShr := OFE.Dist.of_eq (n := n) (BIBase.BiEntails.to_eq
                      (htaPreds.2.2 nst γt q p v af' (by omega) (by omega)))
                    rw [propext hresNst]
                    exact sep_ne.ne .rfl (ihA.trans hnstShr.symm)
                  | none =>
                    simp only [hf2, Option.map_none] at htaSpec htaPreds ⊢
                    refine OFE.Dist.of_eq (BIBase.BiEntails.to_eq ⟨?_, ?_⟩)
                    · cases hsem : ctx.κ_callee.traitArgs[c']?.bind (·.assocSem assocId) with
                      | none =>
                        unfold evalShrPlace; rw [hsem]; dsimp only
                        iintro ⟨%ha, %hfalse⟩
                        cases hfalse
                      | some I =>
                        unfold evalShrPlace; rw [hsem]; dsimp only
                        iintro ⟨%ha, Hc⟩
                        rcases ha with ⟨r_a, ha, hty_eq, _⟩
                        have h1 := (htaPreds.2.2 r_a γt q p v ha).1
                        rw [hsem, hty_eq] at h1
                        iapply h1; iexact Hc
                    · by_cases hps : isPureScalarTy rty.ty = true
                      · simp only [hps, ↓reduceIte]
                        have hnd : depth = 0 := by
                          simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.1.1
                        have hex1 : extraTys = [] := by
                          cases extraTys with
                          | nil => rfl
                          | cons _ _ => simp at hcond
                        have hex2 : extraConsts = [] := by
                          cases extraConsts with
                          | nil => rfl
                          | cons _ _ => simp at hcond
                        have hex3 : extraTrs = [] := by
                          cases extraTrs with
                          | nil => rfl
                          | cons _ _ => simp at hcond
                        subst hnd hex1 hex2 hex3
                        have hresPoly : MiniRust.Poly.resolvePoly? T pc.bundle
                            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                            id false 64 = .ok rty := by
                          have hrp := hres
                          rw [TyApp.resolve?_polyWith pc ctx.κ_callee] at hrp
                          obtain ⟨rTys', hlist', hrest0⟩ := except_bind_ok hrp
                          obtain ⟨rTrs', htrs', hpoly'⟩ := except_bind_ok hrest0
                          rw [hlist] at hlist'; cases hlist'
                          rw [htrs] at htrs'; cases htrs'
                          exact hpoly'
                        have htrC : rTrs[c]? = some r := by
                          have hta_res : TraitArg.resolve? ctx.κ_callee (.clause c') = .ok r := by
                            unfold TraitArg.resolve?
                            have hsk : ctx.κ_callee.traitArgs[c']? = some ctx.κ_callee.traitArgs[c'] :=
                              List.getElem?_eq_getElem hc'
                            have htrSpec := ctx.htr c' ctx.κ_callee.traitArgs[c'] (.concrete r assocTys') hsk
                              (by rw [hgetTr, hsubc])
                            unfold TraitArg.resolve? at htrSpec
                            simp only [Pure.pure, Except.pure, Except.ok.injEq] at htrSpec
                            simp [hsk, Pure.pure, Except.pure, htrSpec]
                          have hgetRes : ∀ (xs : List (TraitArg TyApp)) (rs : List ResolvedTraitRef)
                              (idx : Nat) (ta0 : TraitArg TyApp) (r0 : ResolvedTraitRef),
                              TyApp.resolveTraitArgs? T pc ctx.κ_callee xs = .ok rs →
                              xs[idx]? = some ta0 → TraitArg.resolve? ctx.κ_callee ta0 = .ok r0 →
                              rs[idx]? = some r0 := by
                            intro xs
                            induction xs with
                            | nil => intro rs idx _ _ _ hx _; cases hx
                            | cons x xs ih =>
                              intro rs idx ta0 r0 hx hidx hres0
                              unfold TyApp.resolveTraitArgs? at hx
                              obtain ⟨r1, hr1, hr2⟩ := except_bind_ok hx
                              obtain ⟨rs1, hrs1, hr3⟩ := except_bind_ok hr2
                              simp only [Pure.pure, Except.pure, Except.ok.injEq] at hr3; subst hr3
                              cases idx with
                              | zero =>
                                simp only [List.getElem?_cons_zero, Option.some.injEq] at hidx; subst hidx
                                rw [hr1] at hres0; cases hres0; rfl
                              | succ idx' => exact ih rs1 idx' ta0 r0 hrs1 hidx hres0
                          exact hgetRes trArgs rTrs c (.clause c') r htrs hta hta_res
                        have hinv := resolvePoly?_traitType_clause_inv pc.bundle hpty hdef htrC hresPoly
                        obtain ⟨r_a, ha, hty_eq, hpt_eq⟩ := htaSpec.2 rty hps hinv
                        have h1 := (htaPreds.2.2 r_a γt q p v ha).2
                        have hps0 : isPureScalarTy r_a.ty = true := by rw [hty_eq]; exact hps
                        simp only [hps0, ↓reduceIte] at h1
                        rw [hty_eq] at h1
                        iintro Hrhs
                        isplitr
                        · ipureintro; exact ⟨r_a, ha, hty_eq, hpt_eq⟩
                        · cases hsem : ctx.κ_callee.traitArgs[c']?.bind (·.assocSem assocId) with
                          | none =>
                            unfold evalShrPlace; rw [hsem] at h1 ⊢; dsimp only at h1 ⊢
                            iapply h1; iexact Hrhs
                          | some I =>
                            unfold evalShrPlace; rw [hsem] at h1 ⊢; dsimp only at h1 ⊢
                            iapply h1; iexact Hrhs
                      · have hpf : isPureScalarTy rty.ty = false := Bool.eq_false_iff.mpr hps
                        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
                        iintro %h; cases h
              | concrete r assocTys =>
                simp only [Option.map_some, TyApp.substTraitArg_concrete]
                have hfind : ∀ (xs : List (Nat × TyApp)),
                    (xs.map (fun (aid, a) => (aid, TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub a))).find? (·.1 == assocId) =
                    (xs.find? (·.1 == assocId)).map (fun (aid, a) => (aid, TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub a)) := by
                  intro xs; induction xs with
                  | nil => rfl
                  | cons p rest ih =>
                    rcases p with ⟨aid, a⟩; simp only [List.map_cons, List.find?_cons]
                    cases (aid == assocId); exact ih; rfl
                rw [hfind assocTys]
                cases hf_find : assocTys.find? (·.1 == assocId) with
                | none => simp only [Option.map_none]; exact .rfl
                | some p =>
                  rcases p with ⟨aid0, a0⟩
                  simp only [Option.map_some, hf_find] at hdepth ⊢
                  have hc := hconc.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                  rw [TyApp.concreteAssocsPolyRootTraitArg_concrete] at hc
                  obtain ⟨⟨id0, ts0, cs0, trs0, hp0 | hp0⟩, hcRoot⟩ :=
                    hc (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                  · have hp0' : a0 = TyApp.poly id0 ts0 cs0 trs0 := hp0
                    have hsubNst : (a0.withNst nst).subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub =
                        (a0.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub).withNst nst := by
                      rw [hp0']; cases nst <;> simp
                    have hcov0 := hcov.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                    rw [TyApp.assocCoveredTraitArg_concrete] at hcov0
                    have haCov0 : TyApp.AssocCovered ctx.trSub ctx.assocSub (a0.withNst nst) := by
                      rw [TyApp.assocCovered_withNst]
                      exact hcov0 (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                    have haBd0 : (a0.withNst nst).inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                      have hbc := hbd.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                      rw [TyApp.inBoundsTraitArg_concrete, List.all_eq_true] at hbc
                      rw [TyApp.inBounds_withNst]
                      exact hbc (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                    have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                      ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc (a0.withNst nst) false haBd0 haCov0
                    have ihA := ihShr af' kCallee' (by omega) (by omega) (by omega) hf'
                      (a0.withNst nst) haBd0 haCov0
                      (by rw [TyApp.concreteAssocsPolyRoot_withNst]; exact hcRoot)
                      (by rw [TyApp.evalAliasDepthLe_withNst]; exact hdepth)
                    rw [hsubNst] at hresA ihA
                    have hpureEq :
                        (∃ r_a, TyApp.resolve? T pc ctx.κ_callee (a0.withNst nst) false 64 = .ok r_a ∧
                          r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) =
                        (∃ r_a, TyApp.resolve? T pc ctx.κ_caller
                          ((a0.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub).withNst nst) false 64 = .ok r_a ∧
                          r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) :=
                      propext (has_resolve_eq_iff_toOption (by rw [hresA]))
                    rw [hpureEq]
                    exact sep_ne.ne .rfl ihA
                  · have hp0' : a0 = TyApp.polyNoTrees id0 ts0 cs0 trs0 := hp0
                    have hsubNst : (a0.withNst nst).subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub =
                        (a0.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub).withNst nst := by
                      rw [hp0']; cases nst <;> simp
                    have hcov0 := hcov.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                    rw [TyApp.assocCoveredTraitArg_concrete] at hcov0
                    have haCov0 : TyApp.AssocCovered ctx.trSub ctx.assocSub (a0.withNst nst) := by
                      rw [TyApp.assocCovered_withNst]
                      exact hcov0 (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                    have haBd0 : (a0.withNst nst).inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                      have hbc := hbd.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                      rw [TyApp.inBoundsTraitArg_concrete, List.all_eq_true] at hbc
                      rw [TyApp.inBounds_withNst]
                      exact hbc (aid0, a0) (List.mem_of_find?_eq_some hf_find)
                    have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                      ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc (a0.withNst nst) false haBd0 haCov0
                    have ihA := ihShr af' kCallee' (by omega) (by omega) (by omega) hf'
                      (a0.withNst nst) haBd0 haCov0
                      (by rw [TyApp.concreteAssocsPolyRoot_withNst]; exact hcRoot)
                      (by rw [TyApp.evalAliasDepthLe_withNst]; exact hdepth)
                    rw [hsubNst] at hresA ihA
                    have hpureEq :
                        (∃ r_a, TyApp.resolve? T pc ctx.κ_callee (a0.withNst nst) false 64 = .ok r_a ∧
                          r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) =
                        (∃ r_a, TyApp.resolve? T pc ctx.κ_caller
                          ((a0.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub).withNst nst) false 64 = .ok r_a ∧
                          r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) :=
                      propext (has_resolve_eq_iff_toOption (by rw [hresA]))
                    rw [hpureEq]
                    exact sep_ne.ne .rfl ihA
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            exact .rfl
        | TraitImpl implId _ tArgs cArgs' trArgs' =>
          dsimp only
          rw [hdef] at hdepth; dsimp only at hdepth
          cases hfi : findTraitImpl? pc.bundle implId with
          | error _ => exact .rfl
          | ok timpl =>
            rw [hfi] at hdepth; dsimp only at hdepth
            cases hct : resolveConstsAndTraits T pc.bundle
                { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                (cArgs' ++ extraConsts) (trArgs' ++ extraTrs) 63 with
            | error _ => exact .rfl
            | ok pr =>
              rcases pr with ⟨mConsts', rTraits'⟩; dsimp only
              cases hf_impl : timpl.types.find? (·.1 == assocId) with
              | none => exact .rfl
              | some p =>
                rcases p with ⟨fst, assocPolyTy⟩
                rw [hf_impl] at hdepth; dsimp only at hdepth ⊢
                let body := TyApp.polyWith nst assocPolyTy
                  ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                  mConsts'
                  (buildTraitArgs pc.bundle tyApps cArgs trArgs (trArgs' ++ extraTrs) rTraits')
                have haBd : body.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                  rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
                  refine ⟨fun x hx => ?_, buildTraitArgs_inBounds hbd.1 hbd.2⟩
                  simp only [List.mem_map] at hx; rcases hx with ⟨tid, _, rfl⟩
                  rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
                  exact hbd
                have haCov : body.AssocCovered ctx.trSub ctx.assocSub := by
                  rw [TyApp.assocCovered_polyWith]
                  refine ⟨fun x hx => ?_, buildTraitArgs_assocCovered hcov.1 hcov.2⟩
                  simp only [List.mem_map] at hx; rcases hx with ⟨tid, _, rfl⟩
                  rw [TyApp.assocCovered_poly]; exact hcov
                have haConc : body.ConcreteAssocsPolyRoot := by
                  rw [TyApp.concreteAssocsPolyRoot_polyWith]
                  refine ⟨fun x hx => ?_, buildTraitArgs_concreteAssocsPolyRoot hconc.1 hconc.2⟩
                  simp only [List.mem_map] at hx; rcases hx with ⟨tid, _, rfl⟩
                  rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc
                have hctInv := resolveConstsAndTraits_traitRefs_inv hct
                have haDepth : TyApp.evalAliasDepthLe pc.bundle body kCallee'
                    (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true := by
                  have hbt := buildTraitArgs_stripMeta_eq_synth pc.bundle
                    { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                    tyApps cArgs trArgs (trArgs' ++ extraTrs) rTraits' 63 hctInv.1 hctInv.2
                  have hshape : (TyApp.poly assocPolyTy
                      ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
                      ((trArgs' ++ extraTrs).map (synthTraitArgForDepth 16 pc.bundle tyApps cArgs trArgs))).stripMeta =
                      body.stripMeta := by
                    simp only [body, TyApp.stripMeta_poly, TyApp.stripMeta_polyWith,
                      List.map_map, Function.comp_def, hbt]
                  rw [← TyApp.evalAliasDepthLe_congr_shape pc.bundle
                    (fun id => (sem.adtEnv id).map (·.isContractive)) kCallee' structFuel hshape]
                  exact hdepth
                have hresA := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                  ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64
                  ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc body false haBd haCov
                have ihA := ihShr af' kCallee' (by omega) (by omega) (by omega) hf'
                  body haBd haCov haConc haDepth
                have hbodySub : body.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub =
                    TyApp.polyWith nst assocPolyTy
                      ((tArgs ++ extraTys).map fun tid => TyApp.poly tid
                        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
                      mConsts'
                      (buildTraitArgs pc.bundle
                        (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                        (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
                        (trArgs' ++ extraTrs) rTraits') := by
                  simp only [body, TyApp.subst_polyWith, TyApp.subst_poly, List.map_map,
                    Function.comp_def, buildTraitArgs_subst]
                rw [hbodySub] at hresA ihA
                have hpureEq :
                    (∃ r_a, TyApp.resolve? T pc ctx.κ_callee body false 64 = .ok r_a ∧
                      r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) =
                    (∃ r_a, TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst assocPolyTy
                        ((tArgs ++ extraTys).map fun tid => TyApp.poly tid
                          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
                        mConsts'
                        (buildTraitArgs pc.bundle
                          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))
                          (trArgs' ++ extraTrs) rTraits')) false 64 = .ok r_a ∧
                      r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) :=
                  propext (has_resolve_eq_iff_toOption (by rw [hresA]))
                rw [hpureEq]
                exact sep_ne.ne .rfl ihA
        | _ => dsimp only; exact .rfl

end TraitTypeSubstHelpers

section MutualSubst

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

mutual
  private theorem evalOwnNoAddrPoly_subst_dist_aux {n kArg : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel kCallee structFuel : Nat)
      (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
      (hf : SubstFuelPreds ctx kArg aliasFuel)
      (hΦ : ∀ (kC sf : Nat) (t : TyApp),
        kC + kArg ≤ 64 →
        t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        t.AssocCovered ctx.trSub ctx.assocSub →
        t.ConcreteAssocsPolyRoot →
        TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (v : LLBCVal)
      (hbd : (TyApp.polyWith nst id tyApps cArgs trArgs).inBounds
        ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : (TyApp.polyWith nst id tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub)
      (hconc : (TyApp.polyWith nst id tyApps cArgs trArgs).ConcreteAssocsPolyRoot)
      (hdepth : TyApp.evalAliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs) kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
      evalOwnNoAddrPoly ctx.κ_callee (evalTyAppPreds ctx.κ_callee) nst id tyApps cArgs trArgs γt v aliasFuel ≡{n}≡
        evalOwnNoAddrPoly ctx.κ_caller (evalTyAppPreds ctx.κ_caller) nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt v aliasFuel := by
    have hbdOrig := hbd
    have hcovOrig := hcov
    have hconcOrig := hconc
    have hdepthOrig := hdepth
    rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
    rw [TyApp.assocCovered_polyWith] at hcov
    rw [TyApp.concreteAssocsPolyRoot_polyWith] at hconc
    rw [TyApp.evalAliasDepthLe_polyWith] at hdepth
    have hresEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
      (TyApp.polyWith nst id tyApps cArgs trArgs) false hbdOrig hcovOrig
    have hlistEq := TyApp.resolveList?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
      tyApps true hbd.1 hcov.1
    have htrEq := TyApp.resolveTraitArgs?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub ctx.htrLen ctx.htr trArgs hbd.2
    rw [TyApp.subst_polyWith] at hresEq
    unfold evalOwnNoAddrPoly
    cases hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ =>
      cases hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
      | error _ => exact .rfl
      | ok _ => rw [hres, hres2] at hresEq; simp [Except.toOption] at hresEq
    | ok rty =>
      cases hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
      | error _ => rw [hres, hres2] at hresEq; simp [Except.toOption] at hresEq
      | ok rty' =>
        rw [hres, hres2] at hresEq; simp only [Except.toOption, Option.some.injEq] at hresEq; subst hresEq
        cases hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 with
        | error _ =>
          cases hlist2 : TyApp.resolveList? T pc ctx.κ_caller
              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 with
          | error _ => exact .rfl
          | ok _ => rw [hlist, hlist2] at hlistEq; simp [Except.toOption] at hlistEq
        | ok rTys =>
          cases hlist2 : TyApp.resolveList? T pc ctx.κ_caller
              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 with
          | error _ => rw [hlist, hlist2] at hlistEq; simp [Except.toOption] at hlistEq
          | ok rTys' =>
            rw [hlist, hlist2] at hlistEq; simp only [Except.toOption, Option.some.injEq] at hlistEq; subst hlistEq
            cases htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs with
            | error _ =>
              cases htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) with
              | error _ => exact .rfl
              | ok _ => rw [htrs, htrs2] at htrEq; simp [Except.toOption] at htrEq
            | ok rTrs =>
              cases htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) with
              | error _ => rw [htrs, htrs2] at htrEq; simp [Except.toOption] at htrEq
              | ok rTrs' =>
                rw [htrs, htrs2] at htrEq; simp only [Except.toOption, Option.some.injEq] at htrEq; subst htrEq
                cases hpty : getPolyTy? pc.bundle id with
                | error _ => exact .rfl
                | ok pty =>
                  dsimp only
                  split
                  · exact .rfl
                  · rename_i houter
                    have houterPred : (fun x : LLBCVal => match x with | .bot => False | .loanMut _ => False | .loanShr _ _ => False | _ => True) v := by
                      cases v <;> simp at houter <;> trivial
                    cases pty with
                    | Int _ _ | Bool | Char | RawByte | Str | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
                    | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ => exact .rfl
                    | Ref mutbl inner =>
                      cases mutbl with
                      | Immutable => exact .rfl
                      | Mutable =>
                        unfold TyApp.evalAliasDepthLe at hdepth
                        rw [hpty] at hdepth; dsimp only at hdepth
                        cases hsf : structFuel with
                        | zero => rw [hsf] at hdepth; cases hdepth
                        | succ sf' =>
                          rw [hsf] at hdepth; dsimp only at hdepth
                          cases v with
                          | borrowMut _ v_in =>
                            refine exists_ne fun p' => sep_ne.ne .rfl ?_
                            have ih := evalOwnPlace_subst_dist_aux ctx 64 kCallee sf' hk64 hk64 hf.to64 hΦ
                              (.poly inner tyApps cArgs trArgs) γt p' v_in
                              (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                              (by rw [TyApp.assocCovered_poly]; exact hcov)
                              (by rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc)
                              hdepth
                            simpa [TyApp.subst_poly] using ih
                          | borrowRes _ => exact .rfl
                          | _ => exact .rfl
                    | PtrMetadata _ =>
                      refine exists_ne fun mv => ?_
                      have hconcApp := hf.to64.concretizesApp_subst ctx kCallee structFuel hk64
                        (TyApp.polyWith nst id tyApps cArgs trArgs) v mv hbdOrig hcovOrig hconcOrig
                        (TyApp.evalAliasDepthLe_implies_aliasDepthLe pc.bundle _ kCallee structFuel _ hdepthOrig)
                      simpa [TyApp.subst_polyWith] using OFE.Dist.of_eq (BIBase.BiEntails.to_eq hconcApp)
                    | Box inner _ =>
                      unfold TyApp.evalAliasDepthLe at hdepth
                      rw [hpty] at hdepth; dsimp only at hdepth
                      cases hsf : structFuel with
                      | zero => rw [hsf] at hdepth; cases hdepth
                      | succ sf' =>
                        rw [hsf] at hdepth; dsimp only at hdepth
                        cases v with
                        | box p' inner_v =>
                          have hinnerBd : (TyApp.poly inner tyApps cArgs trArgs).inBounds
                              ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                            rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd
                          have hinnerCov : (TyApp.poly inner tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub := by
                            rw [TyApp.assocCovered_poly]; exact hcov
                          have hinnerConc : (TyApp.poly inner tyApps cArgs trArgs).ConcreteAssocsPolyRoot := by
                            rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc
                          have hinnerEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                            ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                            (.poly inner tyApps cArgs trArgs) false hinnerBd hinnerCov
                          rw [TyApp.subst_poly] at hinnerEq
                          dsimp only
                          refine exists_ne fun id' => exists_ne fun sz => exists_ne fun al => ?_
                          refine sep_ne.ne (OFE.Dist.of_eq (congrArg
                            (fun P => iprop(⌜p'.ptr.thin_pointer.provenance = some (id', ()) ∧
                              p'.ptr.metadata = none ∧ p'.aligned = true ∧
                              0 < p'.ptr.thin_pointer.addr ∧
                              al.isAligned p'.ptr.thin_pointer.addr = true ∧ P⌝ : IProp GF)) ?_))
                            (sep_ne.ne .rfl ?_)
                          · cases hr1 : TyApp.resolve? T pc ctx.κ_callee (.poly inner tyApps cArgs trArgs) false 64 <;>
                            cases hr2 : TyApp.resolve? T pc ctx.κ_caller (.poly inner
                              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                              (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 <;>
                            simp only [hr1, hr2, Except.toOption, Option.some.injEq] at hinnerEq <;>
                            cases hinnerEq <;> rfl
                          · have ih := evalOwnPlace_subst_dist_aux ctx 64 kCallee sf' hk64 hk64 hf.to64 hΦ
                              (.poly inner tyApps cArgs trArgs) γt p' inner_v
                              hinnerBd hinnerCov hinnerConc hdepth
                            simpa [TyApp.subst_poly] using ih
                        | _ => exact .rfl
                    | Array elem _ =>
                      dsimp only
                      unfold TyApp.evalAliasDepthLe at hdepth
                      rw [hpty] at hdepth; dsimp only at hdepth
                      cases hsf : structFuel with
                      | zero => rw [hsf] at hdepth; cases hdepth
                      | succ sf' =>
                        rw [hsf] at hdepth; dsimp only at hdepth
                        cases rty.ty with
                        | Array _ mCount =>
                          cases v with
                          | array vs =>
                            dsimp only
                            refine sep_ne.ne .rfl ?_
                            have hrep : (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs)).map
                                (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) =
                                List.replicate vs.length (TyApp.polyWith nst elem
                                  (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) := by
                              simp [List.map_replicate, TyApp.subst_polyWith]
                            rw [← hrep]
                            exact evalOwnNoAddrList_subst_dist_aux ctx aliasFuel kCallee sf' hk hk64 hf hΦ
                              (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs)) γt vs
                              (fun x hx => by
                                rw [List.mem_replicate] at hx
                                rw [hx.2, TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                              (fun x hx => by
                                rw [List.mem_replicate] at hx
                                rw [hx.2, TyApp.assocCovered_polyWith]; exact hcov)
                              (fun x hx => by
                                rw [List.mem_replicate] at hx
                                rw [hx.2, TyApp.concreteAssocsPolyRoot_polyWith]; exact hconc)
                              (fun x hx => by
                                rw [List.mem_replicate] at hx
                                rw [hx.2, TyApp.evalAliasDepthLe_polyWith]; exact hdepth)
                          | _ => exact .rfl
                        | _ => exact .rfl
                    | Pattern baseId _ =>
                      unfold TyApp.evalAliasDepthLe at hdepth
                      rw [hpty] at hdepth; dsimp only at hdepth
                      cases hkC : kCallee with
                      | zero => rw [hkC] at hdepth; cases hdepth
                      | succ kC' =>
                        rw [hkC] at hdepth; dsimp only at hdepth
                        cases aliasFuel with
                        | zero => omega
                        | succ af' =>
                          have ih := evalOwnNoAddr_subst_dist_aux ctx af' kC' structFuel
                            (by omega) (by omega) hf.toPred hΦ
                            (TyApp.polyWith nst baseId tyApps cArgs trArgs) γt v
                            (by rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                            (by rw [TyApp.assocCovered_polyWith]; exact hcov)
                            (by rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact hconc)
                            (by rw [TyApp.evalAliasDepthLe_polyWith]; exact hdepth)
                          simpa [TyApp.subst_polyWith] using ih
                    | TypeVar depth vid =>
                      by_cases hd : (depth == 0) = true
                      · simp only [hd, ↓reduceIte]
                        split
                        · rename_i a harg
                          have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                            have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                            rw [TyApp.polyWith_sizeOf]; omega
                          rw [TyApp.evalAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty] at hdepth
                          simp only [hd, ↓reduceIte, harg] at hdepth
                          split
                          · rename_i a' harg'
                            rw [List.getElem?_map, harg, Option.map_some, Option.some.injEq] at harg'
                            subst harg'
                            exact evalOwnNoAddr_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ a γt v
                              (hbd.1 a (List.mem_of_getElem? harg))
                              (hcov.1 a (List.mem_of_getElem? harg))
                              (hconc.1 a (List.mem_of_getElem? harg))
                              hdepth
                          · rename_i hnone
                            rw [List.getElem?_map, harg] at hnone; cases hnone
                        · rename_i hnone
                          split
                          · rename_i a' harg'
                            rw [List.getElem?_map, hnone] at harg'; cases harg'
                          · exact .rfl
                      · have hdf : (depth == 0) = false := Bool.eq_false_iff.mpr hd
                        simp only [hdf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                    | TraitType trId assocId extraTys extraConsts extraTrs =>
                      have hgoal := evalOwnNoAddrPoly_subst_traitType ctx aliasFuel kCallee structFuel
                        hk hk64 hf nst id tyApps cArgs trArgs γt v houterPred hbd hcov hconc hdepth
                        hres hres2 hlist hlist2 htrs htrs2 hpty
                        (fun af' kC' _ hkc hk64' hf' t' htBd htCov htConc htDepth =>
                          evalOwnNoAddr_subst_dist_aux ctx af' kC' structFuel hkc hk64' hf' hΦ t' γt v
                            htBd htCov htConc htDepth)
                      unfold evalOwnNoAddrPoly at hgoal
                      rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty] at hgoal
                      dsimp only at hgoal
                      split at hgoal
                      · rename_i heq; rw [houter] at heq; cases heq
                      · exact hgoal
                    | Adt declId tArgs cArgs' trArgs' =>
                      dsimp only
                      exact evalOwnNoAddr_adt_subst_dist ctx kCallee structFuel hk hk64 hf hΦ
                        rty rTys tyApps cArgs rTrs trArgs γt v id declId tArgs cArgs' trArgs' hpty
                        hbd.1 hbd.2 hcov.1 hcov.2 hconc.1 hconc.2 nst hdepthOrig
                        (fun inner subApps mConsts' subTrArgs af' => evalOwnNoAddr ctx.κ_callee (evalTyAppPreds ctx.κ_callee)
                          (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt v af')
                        (fun inner subApps mConsts' subTrArgs af' => evalOwnNoAddr ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
                          (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt v af')
                        (fun innerApp p' inner_v => evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) innerApp γt p' inner_v 64)
                        (fun innerApp p' inner_v => evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) innerApp γt p' inner_v 64)
                        (fun ts vs => evalOwnNoAddrList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts γt vs aliasFuel)
                        (fun ts vs => evalOwnNoAddrList ctx.κ_caller (evalTyAppPreds ctx.κ_caller) ts γt vs aliasFuel)
                        (fun inner subApps mConsts' subTrArgs af' kC' haf hkC hsubBd hsubTrBd hsubCov hsubTrCov hsubConc hsubTrConc hsubD => by
                          subst haf; subst hkC
                          have ih := evalOwnNoAddr_subst_dist_aux ctx af' kC' structFuel (by omega) (by omega) hf.toPred hΦ
                            (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt v
                            (by rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact ⟨hsubBd, hsubTrBd⟩)
                            (by rw [TyApp.assocCovered_polyWith]; exact ⟨hsubCov, hsubTrCov⟩)
                            (by rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact ⟨hsubConc, hsubTrConc⟩)
                            hsubD
                          rw [TyApp.subst_polyWith] at ih; exact ih)
                        (fun innerApp p' inner_v sf' hsf hinnerBd hinnerCov hinnerConc hinnerD hsz =>
                          evalOwnPlace_subst_dist_aux ctx 64 kCallee sf' hk64 hk64 hf.to64 hΦ
                            innerApp γt p' inner_v hinnerBd hinnerCov hinnerConc hinnerD)
                        (fun ts vs sf' hsf htsBd htsCov htsConc htsD hsz =>
                          evalOwnNoAddrList_subst_dist_aux ctx aliasFuel kCallee sf' hk hk64 hf hΦ
                            ts γt vs htsBd htsCov htsConc htsD)
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; exact hsz)
      | (apply Prod.Lex.left; change _ < _;
          (try rw [LLBCVal.borrowMut.sizeOf_spec]);
          (try rw [LLBCVal.box.sizeOf_spec]);
          (try rw [LLBCVal.array.sizeOf_spec]);
          omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  private theorem evalOwnNoAddr_subst_dist_aux {n kArg : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel kCallee structFuel : Nat)
      (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
      (hf : SubstFuelPreds ctx kArg aliasFuel)
      (hΦ : ∀ (kC sf : Nat) (t : TyApp),
        kC + kArg ≤ 64 →
        t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        t.AssocCovered ctx.trSub ctx.assocSub →
        t.ConcreteAssocsPolyRoot →
        TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (t : TyApp) (γt : LLBCThreadId) (v : LLBCVal)
      (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : t.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : t.ConcreteAssocsPolyRoot)
      (hdepth : TyApp.evalAliasDepthLe pc.bundle t kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
      evalOwnNoAddr ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt v aliasFuel ≡{n}≡
        evalOwnNoAddr ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt v aliasFuel := by
    match t with
    | .base i =>
      have hi : i < ctx.κ_callee.tyArgs.length := by simpa [TyApp.inBounds] using hbd
      have hi' : i < ctx.tySub.length := by have := ctx.htyLen; omega
      have h1 : ctx.κ_callee.tyArgs[i]? = some ctx.κ_callee.tyArgs[i] := List.getElem?_eq_getElem hi
      have h2 : ctx.tySub[i]? = some ctx.tySub[i] := List.getElem?_eq_getElem hi'
      rw [TyApp.subst, h2, Option.getD_some]
      conv => lhs; unfold evalOwnNoAddr; rw [h1]; dsimp only
      exact OFE.Dist.of_eq (congrArg (fun P => P.ownNoAddr γt v)
        (hf.htyPreds i ctx.κ_callee.tyArgs[i] ctx.tySub[i] aliasFuel (by omega) (Nat.le_max_left _ _) h1 h2))
    | .assoc c a =>
      have hc : c < ctx.κ_callee.traitArgs.length := by simpa [TyApp.inBounds] using hbd
      have hcov' : ctx.assocSub c a ≠ none ∨ (∃ c', ctx.trSub[c]? = some (.clause c')) := by
        simpa [TyApp.assocCovered_assoc] using hcov
      have hspec := hf.hassocPreds c a hc
      cases ha : ctx.assocSub c a with
      | some a' =>
        rw [ha] at hspec
        obtain ⟨I, hI, hp⟩ := hspec
        simp only [TyApp.subst, ha]
        conv => lhs; unfold evalOwnNoAddr; rw [hI]; dsimp only
        exact OFE.Dist.of_eq (congrArg (fun P => P.ownNoAddr γt v)
          (hp aliasFuel (by omega) (Nat.le_max_left _ _)))
      | none =>
        rw [ha] at hspec hcov'
        rcases hcov' with hne | ⟨c', hc'⟩
        · exact absurd rfl hne
        · rw [hc'] at hspec
          simp only [TyApp.subst, ha, hc']
          unfold evalOwnNoAddr; rw [hspec]
    | .poly id tyApps cArgs trArgs =>
      rw [TyApp.subst_poly, evalOwnNoAddr_poly (aliasFuel := aliasFuel), evalOwnNoAddr_poly (aliasFuel := aliasFuel)]
      exact evalOwnNoAddrPoly_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ
        true id tyApps cArgs trArgs γt v hbd hcov hconc hdepth
    | .polyNoTrees id tyApps cArgs trArgs =>
      rw [TyApp.subst_polyNoTrees, evalOwnNoAddr_polyNoTrees (aliasFuel := aliasFuel), evalOwnNoAddr_polyNoTrees (aliasFuel := aliasFuel)]
      exact evalOwnNoAddrPoly_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ
        false id tyApps cArgs trArgs γt v hbd hcov hconc hdepth
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  private theorem evalOwnPlacePoly_subst_dist_aux {n kArg : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel kCallee structFuel : Nat)
      (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
      (hf : SubstFuelPreds ctx kArg aliasFuel)
      (hΦ : ∀ (kC sf : Nat) (t : TyApp),
        kC + kArg ≤ 64 →
        t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        t.AssocCovered ctx.trSub ctx.assocSub →
        t.ConcreteAssocsPolyRoot →
        TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
      (hbd : (TyApp.polyWith nst id tyApps cArgs trArgs).inBounds
        ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : (TyApp.polyWith nst id tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub)
      (hconc : (TyApp.polyWith nst id tyApps cArgs trArgs).ConcreteAssocsPolyRoot)
      (hdepth : TyApp.evalAliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs) kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
      evalOwnPlacePoly ctx.κ_callee (evalTyAppPreds ctx.κ_callee) nst id tyApps cArgs trArgs γt p v aliasFuel ≡{n}≡
        evalOwnPlacePoly ctx.κ_caller (evalTyAppPreds ctx.κ_caller) nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt p v aliasFuel := by
    have hbdOrig := hbd
    have hcovOrig := hcov
    have hconcOrig := hconc
    have hdepthOrig := hdepth
    rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
    rw [TyApp.assocCovered_polyWith] at hcov
    rw [TyApp.concreteAssocsPolyRoot_polyWith] at hconc
    rw [TyApp.evalAliasDepthLe_polyWith] at hdepth
    have hresEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
      (TyApp.polyWith nst id tyApps cArgs trArgs) false hbdOrig hcovOrig
    have hlistEq := TyApp.resolveList?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
      tyApps true hbd.1 hcov.1
    have htrEq := TyApp.resolveTraitArgs?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub ctx.htrLen ctx.htr trArgs hbd.2
    rw [TyApp.subst_polyWith] at hresEq
    unfold evalOwnPlacePoly
    cases hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ =>
      cases hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
      | error _ => exact .rfl
      | ok _ => rw [hres, hres2] at hresEq; simp [Except.toOption] at hresEq
    | ok rty =>
      cases hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
      | error _ => rw [hres, hres2] at hresEq; simp [Except.toOption] at hresEq
      | ok rty' =>
        rw [hres, hres2] at hresEq; simp only [Except.toOption, Option.some.injEq] at hresEq; subst hresEq
        cases hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 with
        | error _ =>
          cases hlist2 : TyApp.resolveList? T pc ctx.κ_caller
              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 with
          | error _ => exact .rfl
          | ok _ => rw [hlist, hlist2] at hlistEq; simp [Except.toOption] at hlistEq
        | ok rTys =>
          cases hlist2 : TyApp.resolveList? T pc ctx.κ_caller
              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 with
          | error _ => rw [hlist, hlist2] at hlistEq; simp [Except.toOption] at hlistEq
          | ok rTys' =>
            rw [hlist, hlist2] at hlistEq; simp only [Except.toOption, Option.some.injEq] at hlistEq; subst hlistEq
            cases htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs with
            | error _ =>
              cases htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) with
              | error _ => exact .rfl
              | ok _ => rw [htrs, htrs2] at htrEq; simp [Except.toOption] at htrEq
            | ok rTrs =>
              cases htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) with
              | error _ => rw [htrs, htrs2] at htrEq; simp [Except.toOption] at htrEq
              | ok rTrs' =>
                rw [htrs, htrs2] at htrEq; simp only [Except.toOption, Option.some.injEq] at htrEq; subst htrEq
                cases hpty : getPolyTy? pc.bundle id with
                | error _ => exact .rfl
                | ok pty =>
                  dsimp only
                  split
                  · exact .rfl
                  · rename_i houter
                    have houterPred : (fun x : LLBCVal => match x with | .bot => False | .loanMut _ => False | .loanShr _ _ => False | _ => True) v := by
                      cases v <;> simp at houter <;> trivial
                    cases pty with
                    | Int _ _ | Bool | Char | RawByte | Str | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
                    | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ => exact .rfl
                    | PtrMetadata _ =>
                      refine exists_ne fun mv => sep_ne.ne .rfl ?_
                      have hconcApp := hf.to64.concretizesApp_subst ctx kCallee structFuel hk64
                        (TyApp.polyWith nst id tyApps cArgs trArgs) v mv hbdOrig hcovOrig hconcOrig
                        (TyApp.evalAliasDepthLe_implies_aliasDepthLe pc.bundle _ kCallee structFuel _ hdepthOrig)
                      simpa [TyApp.subst_polyWith] using OFE.Dist.of_eq (BIBase.BiEntails.to_eq hconcApp)
                    | Ref mutbl inner =>
                      cases mutbl with
                      | Immutable => exact .rfl
                      | Mutable =>
                        unfold TyApp.evalAliasDepthLe at hdepth
                        rw [hpty] at hdepth; dsimp only at hdepth
                        cases hsf : structFuel with
                        | zero => rw [hsf] at hdepth; cases hdepth
                        | succ sf' =>
                          rw [hsf] at hdepth; dsimp only at hdepth
                          cases v with
                          | borrowMut _ v_in =>
                            refine exists_ne fun p' => sep_ne.ne .rfl (sep_ne.ne .rfl ?_)
                            have ih := evalOwnPlace_subst_dist_aux ctx 64 kCallee sf' hk64 hk64 hf.to64 hΦ
                              (.poly inner tyApps cArgs trArgs) γt p' v_in
                              (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                              (by rw [TyApp.assocCovered_poly]; exact hcov)
                              (by rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc)
                              hdepth
                            simpa [TyApp.subst_poly] using ih
                          | borrowRes _ => exact .rfl
                          | _ => exact .rfl
                    | Box inner _ =>
                      unfold TyApp.evalAliasDepthLe at hdepth
                      rw [hpty] at hdepth; dsimp only at hdepth
                      cases hsf : structFuel with
                      | zero => rw [hsf] at hdepth; cases hdepth
                      | succ sf' =>
                        rw [hsf] at hdepth; dsimp only at hdepth
                        cases v with
                        | box p' inner_v =>
                          have hinnerBd : (TyApp.poly inner tyApps cArgs trArgs).inBounds
                              ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                            rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd
                          have hinnerCov : (TyApp.poly inner tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub := by
                            rw [TyApp.assocCovered_poly]; exact hcov
                          have hinnerConc : (TyApp.poly inner tyApps cArgs trArgs).ConcreteAssocsPolyRoot := by
                            rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc
                          have hinnerEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                            ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                            (.poly inner tyApps cArgs trArgs) false hinnerBd hinnerCov
                          rw [TyApp.subst_poly] at hinnerEq
                          dsimp only
                          refine exists_ne fun id' => exists_ne fun sz => exists_ne fun al => ?_
                          refine sep_ne.ne (OFE.Dist.of_eq (congrArg
                            (fun P => iprop(⌜p'.ptr.thin_pointer.provenance = some (id', ()) ∧
                              p'.ptr.metadata = none ∧ p'.aligned = true ∧
                              0 < p'.ptr.thin_pointer.addr ∧
                              al.isAligned p'.ptr.thin_pointer.addr = true ∧ P⌝ : IProp GF)) ?_))
                            (sep_ne.ne .rfl (sep_ne.ne .rfl ?_))
                          · cases hr1 : TyApp.resolve? T pc ctx.κ_callee (.poly inner tyApps cArgs trArgs) false 64 <;>
                            cases hr2 : TyApp.resolve? T pc ctx.κ_caller (.poly inner
                              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                              (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 <;>
                            simp only [hr1, hr2, Except.toOption, Option.some.injEq] at hinnerEq <;>
                            cases hinnerEq <;> rfl
                          · have ih := evalOwnPlace_subst_dist_aux ctx 64 kCallee sf' hk64 hk64 hf.to64 hΦ
                              (.poly inner tyApps cArgs trArgs) γt p' inner_v
                              hinnerBd hinnerCov hinnerConc hdepth
                            simpa [TyApp.subst_poly] using ih
                        | _ => exact .rfl
                    | Array elem _ =>
                      dsimp only
                      unfold TyApp.evalAliasDepthLe at hdepth
                      rw [hpty] at hdepth; dsimp only at hdepth
                      cases hsf : structFuel with
                      | zero => rw [hsf] at hdepth; cases hdepth
                      | succ sf' =>
                        rw [hsf] at hdepth; dsimp only at hdepth
                        cases rty.ty with
                        | Array mElem mCount =>
                          cases v with
                          | array vs =>
                            dsimp only
                            cases mElem.layout? T with
                            | none => exact .rfl
                            | some lay =>
                              cases lay with
                              | Sized elemSz _ =>
                                by_cases hlen : (vs.length == mCount.toNat) = true
                                · simp only [hlen, ↓reduceIte]
                                  refine exists_ne fun _ => exists_ne fun _ => sep_ne.ne .rfl ?_
                                  have ih := evalOwnPlaceArrayElems_subst_dist_aux ctx aliasFuel kCallee sf'
                                    hk hk64 hf hΦ
                                    (TyApp.polyWith nst elem tyApps cArgs trArgs) p elemSz 0 γt vs
                                    (by rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                                    (by rw [TyApp.assocCovered_polyWith]; exact hcov)
                                    (by rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact hconc)
                                    (by rw [TyApp.evalAliasDepthLe_polyWith]; exact hdepth)
                                  simpa [TyApp.subst_polyWith] using ih
                                · have hlenf : (vs.length == mCount.toNat) = false := Bool.eq_false_iff.mpr hlen
                                  simp only [hlenf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                              | _ => exact .rfl
                          | _ => exact .rfl
                        | _ => exact .rfl
                    | Pattern baseId _ =>
                      unfold TyApp.evalAliasDepthLe at hdepth
                      rw [hpty] at hdepth; dsimp only at hdepth
                      cases hkC : kCallee with
                      | zero => rw [hkC] at hdepth; cases hdepth
                      | succ kC' =>
                        rw [hkC] at hdepth; dsimp only at hdepth
                        cases aliasFuel with
                        | zero => omega
                        | succ af' =>
                          refine exists_ne fun mv => sep_ne.ne .rfl (sep_ne.ne ?_ ?_)
                          · have hconcApp := hf.concretizesApp_subst ctx (kC' + 1) structFuel (hkC ▸ hk)
                              (TyApp.polyWith nst id tyApps cArgs trArgs) v mv hbdOrig hcovOrig hconcOrig
                              (TyApp.evalAliasDepthLe_implies_aliasDepthLe pc.bundle _ (kC' + 1) structFuel _
                                (by rw [← hkC]; exact hdepthOrig))
                            simpa [TyApp.subst_polyWith] using OFE.Dist.of_eq (BIBase.BiEntails.to_eq hconcApp)
                          · have ih := evalOwnNoAddr_subst_dist_aux ctx af' kC' structFuel
                              (by omega) (by omega) hf.toPred hΦ
                              (TyApp.polyWith nst baseId tyApps cArgs trArgs) γt v
                              (by rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                              (by rw [TyApp.assocCovered_polyWith]; exact hcov)
                              (by rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact hconc)
                              (by rw [TyApp.evalAliasDepthLe_polyWith]; exact hdepth)
                            simpa [TyApp.subst_polyWith] using ih
                    | TypeVar depth vid =>
                      by_cases hd : (depth == 0) = true
                      · simp only [hd, ↓reduceIte]
                        split
                        · rename_i a harg
                          have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                            have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                            rw [TyApp.polyWith_sizeOf]; omega
                          rw [TyApp.evalAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty] at hdepth
                          simp only [hd, ↓reduceIte, harg] at hdepth
                          split
                          · rename_i a' harg'
                            rw [List.getElem?_map, harg, Option.map_some, Option.some.injEq] at harg'
                            subst harg'
                            exact evalOwnPlace_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ a γt p v
                              (hbd.1 a (List.mem_of_getElem? harg))
                              (hcov.1 a (List.mem_of_getElem? harg))
                              (hconc.1 a (List.mem_of_getElem? harg))
                              hdepth
                          · rename_i hnone
                            rw [List.getElem?_map, harg] at hnone; cases hnone
                        · rename_i hnone
                          split
                          · rename_i a' harg'
                            rw [List.getElem?_map, hnone] at harg'; cases harg'
                          · exact .rfl
                      · have hdf : (depth == 0) = false := Bool.eq_false_iff.mpr hd
                        simp only [hdf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                    | TraitType trId assocId extraTys extraConsts extraTrs =>
                      have hgoal := evalOwnPlacePoly_subst_traitType ctx aliasFuel kCallee structFuel
                        hk hk64 hf nst id tyApps cArgs trArgs γt p v houterPred hbd hcov hconc hdepth
                        hres hres2 hlist hlist2 htrs htrs2 hpty
                        (fun af' kC' _ hkc hk64' hf' t' htBd htCov htConc htDepth =>
                          evalOwnPlace_subst_dist_aux ctx af' kC' structFuel hkc hk64' hf' hΦ t' γt p v
                            htBd htCov htConc htDepth)
                      unfold evalOwnPlacePoly at hgoal
                      rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty] at hgoal
                      dsimp only at hgoal
                      split at hgoal
                      · rename_i heq; rw [houter] at heq; cases heq
                      · exact hgoal
                    | Adt declId tArgs cArgs' trArgs' =>
                      dsimp only
                      exact evalOwnPlace_adt_subst_dist ctx kCallee structFuel hk hk64 hf hΦ
                        rty rTys tyApps cArgs rTrs trArgs γt p v id declId tArgs cArgs' trArgs' hpty
                        hbd.1 hbd.2 hcov.1 hcov.2 hconc.1 hconc.2 nst hdepthOrig
                        (fun inner subApps mConsts' subTrArgs af' => evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee)
                          (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt p v af')
                        (fun inner subApps mConsts' subTrArgs af' => evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
                          (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt p v af')
                        (fun innerApp p' inner_v => evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) innerApp γt p' inner_v 64)
                        (fun innerApp p' inner_v => evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) innerApp γt p' inner_v 64)
                        (fun ts fs vs => evalOwnPlaceFieldList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts p fs γt vs aliasFuel)
                        (fun ts fs vs => evalOwnPlaceFieldList ctx.κ_caller (evalTyAppPreds ctx.κ_caller) ts p fs γt vs aliasFuel)
                        (fun ts vs => evalOwnNoAddrList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts γt vs aliasFuel)
                        (fun ts vs => evalOwnNoAddrList ctx.κ_caller (evalTyAppPreds ctx.κ_caller) ts γt vs aliasFuel)
                        (fun inner subApps mConsts' subTrArgs af' kC' haf hkC hsubBd hsubTrBd hsubCov hsubTrCov hsubConc hsubTrConc hsubD => by
                          subst haf; subst hkC
                          have ih := evalOwnPlace_subst_dist_aux ctx af' kC' structFuel (by omega) (by omega) hf.toPred hΦ
                            (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt p v
                            (by rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact ⟨hsubBd, hsubTrBd⟩)
                            (by rw [TyApp.assocCovered_polyWith]; exact ⟨hsubCov, hsubTrCov⟩)
                            (by rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact ⟨hsubConc, hsubTrConc⟩)
                            hsubD
                          rw [TyApp.subst_polyWith] at ih; exact ih)
                        (fun innerApp p' inner_v sf' hsf hinnerBd hinnerCov hinnerConc hinnerD hsz =>
                          evalOwnPlace_subst_dist_aux ctx 64 kCallee sf' hk64 hk64 hf.to64 hΦ
                            innerApp γt p' inner_v hinnerBd hinnerCov hinnerConc hinnerD)
                        (fun ts fs vs sf' hsf htsBd htsCov htsConc htsD hsz =>
                          evalOwnPlaceFieldList_subst_dist_aux ctx aliasFuel kCallee sf' hk hk64 hf hΦ
                            ts p fs γt vs htsBd htsCov htsConc htsD)
                        (fun ts vs sf' hsf htsBd htsCov htsConc htsD hsz =>
                          evalOwnNoAddrList_subst_dist_aux ctx aliasFuel kCallee sf' hk hk64 hf hΦ
                            ts γt vs htsBd htsCov htsConc htsD)
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; exact hsz)
      | (apply Prod.Lex.left; change _ < _;
          (try rw [LLBCVal.borrowMut.sizeOf_spec]);
          (try rw [LLBCVal.box.sizeOf_spec]);
          (try rw [LLBCVal.array.sizeOf_spec]);
          omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  private theorem evalOwnPlace_subst_dist_aux {n kArg : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel kCallee structFuel : Nat)
      (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
      (hf : SubstFuelPreds ctx kArg aliasFuel)
      (hΦ : ∀ (kC sf : Nat) (t : TyApp),
        kC + kArg ≤ 64 →
        t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        t.AssocCovered ctx.trSub ctx.assocSub →
        t.ConcreteAssocsPolyRoot →
        TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
      (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : t.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : t.ConcreteAssocsPolyRoot)
      (hdepth : TyApp.evalAliasDepthLe pc.bundle t kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
      evalOwnPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt p v aliasFuel ≡{n}≡
        evalOwnPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt p v aliasFuel := by
    match t with
    | .base i =>
      have hi : i < ctx.κ_callee.tyArgs.length := by simpa [TyApp.inBounds] using hbd
      have hi' : i < ctx.tySub.length := by have := ctx.htyLen; omega
      have h1 : ctx.κ_callee.tyArgs[i]? = some ctx.κ_callee.tyArgs[i] := List.getElem?_eq_getElem hi
      have h2 : ctx.tySub[i]? = some ctx.tySub[i] := List.getElem?_eq_getElem hi'
      rw [TyApp.subst, h2, Option.getD_some]
      conv => lhs; unfold evalOwnPlace; rw [h1]; dsimp only
      exact OFE.Dist.of_eq (congrArg (fun P => P.ownPlace γt p v)
        (hf.htyPreds i ctx.κ_callee.tyArgs[i] ctx.tySub[i] aliasFuel (by omega) (Nat.le_max_left _ _) h1 h2))
    | .assoc c a =>
      have hc : c < ctx.κ_callee.traitArgs.length := by simpa [TyApp.inBounds] using hbd
      have hcov' : ctx.assocSub c a ≠ none ∨ (∃ c', ctx.trSub[c]? = some (.clause c')) := by
        simpa [TyApp.assocCovered_assoc] using hcov
      have hspec := hf.hassocPreds c a hc
      cases ha : ctx.assocSub c a with
      | some a' =>
        rw [ha] at hspec
        obtain ⟨I, hI, hp⟩ := hspec
        simp only [TyApp.subst, ha]
        conv => lhs; unfold evalOwnPlace; rw [hI]; dsimp only
        exact OFE.Dist.of_eq (congrArg (fun P => P.ownPlace γt p v)
          (hp aliasFuel (by omega) (Nat.le_max_left _ _)))
      | none =>
        rw [ha] at hspec hcov'
        rcases hcov' with hne | ⟨c', hc'⟩
        · exact absurd rfl hne
        · rw [hc'] at hspec
          simp only [TyApp.subst, ha, hc']
          unfold evalOwnPlace; rw [hspec]
    | .poly id tyApps cArgs trArgs =>
      rw [TyApp.subst_poly, evalOwnPlace_poly (aliasFuel := aliasFuel), evalOwnPlace_poly (aliasFuel := aliasFuel)]
      exact evalOwnPlacePoly_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ
        true id tyApps cArgs trArgs γt p v hbd hcov hconc hdepth
    | .polyNoTrees id tyApps cArgs trArgs =>
      rw [TyApp.subst_polyNoTrees, evalOwnPlace_polyNoTrees (aliasFuel := aliasFuel), evalOwnPlace_polyNoTrees (aliasFuel := aliasFuel)]
      exact evalOwnPlacePoly_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ
        false id tyApps cArgs trArgs γt p v hbd hcov hconc hdepth
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  private theorem evalOwnNoAddrList_subst_dist_aux {n kArg : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel kCallee structFuel : Nat)
      (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
      (hf : SubstFuelPreds ctx kArg aliasFuel)
      (hΦ : ∀ (kC sf : Nat) (t : TyApp),
        kC + kArg ≤ 64 →
        t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        t.AssocCovered ctx.trSub ctx.assocSub →
        t.ConcreteAssocsPolyRoot →
        TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (ts : List TyApp) (γt : LLBCThreadId) (vs : List LLBCVal)
      (hbd : ∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : ∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : ∀ t ∈ ts, t.ConcreteAssocsPolyRoot)
      (hdepth : ∀ t ∈ ts, TyApp.evalAliasDepthLe pc.bundle t kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
      evalOwnNoAddrList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts γt vs aliasFuel ≡{n}≡
        evalOwnNoAddrList ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt vs aliasFuel := by
    cases ts with
    | nil => cases vs <;> unfold evalOwnNoAddrList <;> exact .rfl
    | cons t ts' =>
      cases vs with
      | nil => unfold evalOwnNoAddrList; exact .rfl
      | cons v vs' =>
        simp only [List.map_cons, evalOwnNoAddrList]
        exact sep_ne.ne
          (evalOwnNoAddr_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ t γt v
            (hbd t (by simp)) (hcov t (by simp)) (hconc t (by simp)) (hdepth t (by simp)))
          (evalOwnNoAddrList_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ ts' γt vs'
            (fun y hy => hbd y (List.mem_cons_of_mem _ hy))
            (fun y hy => hcov y (List.mem_cons_of_mem _ hy))
            (fun y hy => hconc y (List.mem_cons_of_mem _ hy))
            (fun y hy => hdepth y (List.mem_cons_of_mem _ hy)))
  termination_by (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; change _ < _; simp only [List.cons.sizeOf_spec]; omega

  private theorem evalOwnPlaceFieldList_subst_dist_aux {n kArg : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel kCallee structFuel : Nat)
      (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
      (hf : SubstFuelPreds ctx kArg aliasFuel)
      (hΦ : ∀ (kC sf : Nat) (t : TyApp),
        kC + kArg ≤ 64 →
        t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        t.AssocCovered ctx.trSub ctx.assocSub →
        t.ConcreteAssocsPolyRoot →
        TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (ts : List TyApp) (p : MrPlace) (fs : List (Offset × Ty)) (γt : LLBCThreadId) (vs : List LLBCVal)
      (hbd : ∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : ∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : ∀ t ∈ ts, t.ConcreteAssocsPolyRoot)
      (hdepth : ∀ t ∈ ts, TyApp.evalAliasDepthLe pc.bundle t kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
      evalOwnPlaceFieldList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts p fs γt vs aliasFuel ≡{n}≡
        evalOwnPlaceFieldList ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) p fs γt vs aliasFuel := by
    cases ts with
    | nil => cases fs <;> cases vs <;> unfold evalOwnPlaceFieldList <;> exact .rfl
    | cons t ts' =>
      cases fs with
      | nil => unfold evalOwnPlaceFieldList; exact .rfl
      | cons f fs' =>
        cases vs with
        | nil => unfold evalOwnPlaceFieldList; exact .rfl
        | cons v vs' =>
          simp only [List.map_cons, evalOwnPlaceFieldList]
          exact sep_ne.ne
            (evalOwnPlace_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ t γt (placeOffset p f.1) v
              (hbd t (by simp)) (hcov t (by simp)) (hconc t (by simp)) (hdepth t (by simp)))
            (evalOwnPlaceFieldList_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ ts' p fs' γt vs'
              (fun y hy => hbd y (List.mem_cons_of_mem _ hy))
              (fun y hy => hcov y (List.mem_cons_of_mem _ hy))
              (fun y hy => hconc y (List.mem_cons_of_mem _ hy))
              (fun y hy => hdepth y (List.mem_cons_of_mem _ hy)))
  termination_by (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; change _ < _; simp only [List.cons.sizeOf_spec]; omega

  private theorem evalOwnPlaceArrayElems_subst_dist_aux {n kArg : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel kCallee structFuel : Nat)
      (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
      (hf : SubstFuelPreds ctx kArg aliasFuel)
      (hΦ : ∀ (kC sf : Nat) (t : TyApp),
        kC + kArg ≤ 64 →
        t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        t.AssocCovered ctx.trSub ctx.assocSub →
        t.ConcreteAssocsPolyRoot →
        TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (elemApp : TyApp) (p : MrPlace) (elemSz : Size) (idx : Nat) (γt : LLBCThreadId) (vs : List LLBCVal)
      (hbd : elemApp.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : elemApp.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : elemApp.ConcreteAssocsPolyRoot)
      (hdepth : TyApp.evalAliasDepthLe pc.bundle elemApp kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
      evalOwnPlaceArrayElems ctx.κ_callee (evalTyAppPreds ctx.κ_callee) elemApp p elemSz idx γt vs aliasFuel ≡{n}≡
        evalOwnPlaceArrayElems ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (elemApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) p elemSz idx γt vs aliasFuel := by
    cases vs with
    | nil => unfold evalOwnPlaceArrayElems; exact .rfl
    | cons v vs' =>
      unfold evalOwnPlaceArrayElems
      exact sep_ne.ne
        (evalOwnPlace_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ
          elemApp γt (placeOffset p ⟨idx * elemSz.raw⟩) v hbd hcov hconc hdepth)
        (evalOwnPlaceArrayElems_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ
          elemApp p elemSz (idx + 1) γt vs' hbd hcov hconc hdepth)
  termination_by (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; change _ < _; simp only [List.cons.sizeOf_spec]; omega
end

mutual
  private theorem evalShrPlacePoly_subst_dist_aux {n kArg : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel kCallee structFuel : Nat)
      (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
      (hf : SubstFuelPreds ctx kArg aliasFuel)
      (hΦ : ∀ (kC sf : Nat) (t : TyApp),
        kC + kArg ≤ 64 →
        t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        t.AssocCovered ctx.trSub ctx.assocSub →
        t.ConcreteAssocsPolyRoot →
        TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
      (hbd : (TyApp.polyWith nst id tyApps cArgs trArgs).inBounds
        ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : (TyApp.polyWith nst id tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub)
      (hconc : (TyApp.polyWith nst id tyApps cArgs trArgs).ConcreteAssocsPolyRoot)
      (hdepth : TyApp.evalAliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs) kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
      evalShrPlacePoly ctx.κ_callee (evalTyAppPreds ctx.κ_callee) nst id tyApps cArgs trArgs γt q p v aliasFuel ≡{n}≡
        evalShrPlacePoly ctx.κ_caller (evalTyAppPreds ctx.κ_caller) nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) γt q p v aliasFuel := by
    have hbdOrig := hbd
    have hcovOrig := hcov
    have hconcOrig := hconc
    have hdepthOrig := hdepth
    rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
    rw [TyApp.assocCovered_polyWith] at hcov
    rw [TyApp.concreteAssocsPolyRoot_polyWith] at hconc
    rw [TyApp.evalAliasDepthLe_polyWith] at hdepth
    have hresEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
      (TyApp.polyWith nst id tyApps cArgs trArgs) false hbdOrig hcovOrig
    have hlistEq := TyApp.resolveList?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
      tyApps true hbd.1 hcov.1
    have htrEq := TyApp.resolveTraitArgs?_subst pc ctx.κ_caller ctx.κ_callee
      ctx.tySub ctx.cSub ctx.trSub ctx.assocSub ctx.htrLen ctx.htr trArgs hbd.2
    rw [TyApp.subst_polyWith] at hresEq
    unfold evalShrPlacePoly
    cases hres : TyApp.resolve? T pc ctx.κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ =>
      cases hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
      | error _ => exact .rfl
      | ok _ => rw [hres, hres2] at hresEq; simp [Except.toOption] at hresEq
    | ok rty =>
      cases hres2 : TyApp.resolve? T pc ctx.κ_caller (TyApp.polyWith nst id
          (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 with
      | error _ => rw [hres, hres2] at hresEq; simp [Except.toOption] at hresEq
      | ok rty' =>
        rw [hres, hres2] at hresEq; simp only [Except.toOption, Option.some.injEq] at hresEq; subst hresEq
        cases hlist : TyApp.resolveList? T pc ctx.κ_callee tyApps true 64 with
        | error _ =>
          cases hlist2 : TyApp.resolveList? T pc ctx.κ_caller
              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 with
          | error _ => exact .rfl
          | ok _ => rw [hlist, hlist2] at hlistEq; simp [Except.toOption] at hlistEq
        | ok rTys =>
          cases hlist2 : TyApp.resolveList? T pc ctx.κ_caller
              (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) true 64 with
          | error _ => rw [hlist, hlist2] at hlistEq; simp [Except.toOption] at hlistEq
          | ok rTys' =>
            rw [hlist, hlist2] at hlistEq; simp only [Except.toOption, Option.some.injEq] at hlistEq; subst hlistEq
            cases htrs : TyApp.resolveTraitArgs? T pc ctx.κ_callee trArgs with
            | error _ =>
              cases htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) with
              | error _ => exact .rfl
              | ok _ => rw [htrs, htrs2] at htrEq; simp [Except.toOption] at htrEq
            | ok rTrs =>
              cases htrs2 : TyApp.resolveTraitArgs? T pc ctx.κ_caller
                  (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) with
              | error _ => rw [htrs, htrs2] at htrEq; simp [Except.toOption] at htrEq
              | ok rTrs' =>
                rw [htrs, htrs2] at htrEq; simp only [Except.toOption, Option.some.injEq] at htrEq; subst htrEq
                cases hpty : getPolyTy? pc.bundle id with
                | error _ => exact .rfl
                | ok pty =>
                  dsimp only
                  cases pty with
                  | Int _ _ | Bool | Char | RawByte | Str | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
                  | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ => exact .rfl
                  | PtrMetadata _ =>
                    refine exists_ne fun mv => sep_ne.ne .rfl ?_
                    have hconcApp := hf.to64.concretizesApp_subst ctx kCallee structFuel hk64
                      (TyApp.polyWith nst id tyApps cArgs trArgs) v mv hbdOrig hcovOrig hconcOrig
                      (TyApp.evalAliasDepthLe_implies_aliasDepthLe pc.bundle _ kCallee structFuel _ hdepthOrig)
                    simpa [TyApp.subst_polyWith] using OFE.Dist.of_eq (BIBase.BiEntails.to_eq hconcApp)
                  | Ref mutbl inner =>
                    cases mutbl with
                    | Immutable => exact .rfl
                    | Mutable =>
                      unfold TyApp.evalAliasDepthLe at hdepth
                      rw [hpty] at hdepth; dsimp only at hdepth
                      cases hsf : structFuel with
                      | zero => rw [hsf] at hdepth; cases hdepth
                      | succ sf' =>
                        rw [hsf] at hdepth; dsimp only at hdepth
                        cases v with
                        | borrowMut _ v_in =>
                          refine exists_ne fun p' => sep_ne.ne .rfl (sep_ne.ne .rfl ?_)
                          have ih := evalShrPlace_subst_dist_aux ctx 64 kCallee sf' hk64 hk64 hf.to64 hΦ
                            (.poly inner tyApps cArgs trArgs) γt q p' v_in
                            (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                            (by rw [TyApp.assocCovered_poly]; exact hcov)
                            (by rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc)
                            hdepth
                          simpa [TyApp.subst_poly] using ih
                        | borrowRes _ => exact .rfl
                        | _ => exact .rfl
                  | Box inner _ =>
                    unfold TyApp.evalAliasDepthLe at hdepth
                    rw [hpty] at hdepth; dsimp only at hdepth
                    cases hsf : structFuel with
                    | zero => rw [hsf] at hdepth; cases hdepth
                    | succ sf' =>
                      rw [hsf] at hdepth; dsimp only at hdepth
                      cases v with
                      | box p' inner_v =>
                        have hinnerBd : (TyApp.poly inner tyApps cArgs trArgs).inBounds
                            ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true := by
                          rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd
                        have hinnerCov : (TyApp.poly inner tyApps cArgs trArgs).AssocCovered ctx.trSub ctx.assocSub := by
                          rw [TyApp.assocCovered_poly]; exact hcov
                        have hinnerConc : (TyApp.poly inner tyApps cArgs trArgs).ConcreteAssocsPolyRoot := by
                          rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc
                        have hinnerEq := TyApp.resolve?_subst pc ctx.κ_caller ctx.κ_callee
                          ctx.tySub ctx.cSub ctx.trSub ctx.assocSub 64 ctx.htyLen ctx.hty ctx.htrLen ctx.htr ctx.hassoc
                          (.poly inner tyApps cArgs trArgs) false hinnerBd hinnerCov
                        rw [TyApp.subst_poly] at hinnerEq
                        dsimp only
                        refine exists_ne fun id' => exists_ne fun sz => exists_ne fun al => ?_
                        refine sep_ne.ne (OFE.Dist.of_eq (congrArg
                          (fun P => iprop(⌜p'.ptr.thin_pointer.provenance = some (id', ()) ∧
                            p'.ptr.metadata = none ∧ p'.aligned = true ∧
                            0 < p'.ptr.thin_pointer.addr ∧
                            al.isAligned p'.ptr.thin_pointer.addr = true ∧ P⌝ : IProp GF)) ?_))
                          (sep_ne.ne .rfl (sep_ne.ne .rfl (sep_ne.ne .rfl ?_)))
                        · cases hr1 : TyApp.resolve? T pc ctx.κ_callee (.poly inner tyApps cArgs trArgs) false 64 <;>
                          cases hr2 : TyApp.resolve? T pc ctx.κ_caller (.poly inner
                            (tyApps.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) cArgs
                            (trArgs.map (TyApp.subst.substTraitArg ctx.tySub ctx.cSub ctx.trSub ctx.assocSub))) false 64 <;>
                          simp only [hr1, hr2, Except.toOption, Option.some.injEq] at hinnerEq <;>
                          cases hinnerEq <;> rfl
                        · have ih := evalShrPlace_subst_dist_aux ctx 64 kCallee sf' hk64 hk64 hf.to64 hΦ
                            (.poly inner tyApps cArgs trArgs) γt q p' inner_v
                            hinnerBd hinnerCov hinnerConc hdepth
                          simpa [TyApp.subst_poly] using ih
                      | _ => exact .rfl
                  | Array elem _ =>
                    dsimp only
                    unfold TyApp.evalAliasDepthLe at hdepth
                    rw [hpty] at hdepth; dsimp only at hdepth
                    cases hsf : structFuel with
                    | zero => rw [hsf] at hdepth; cases hdepth
                    | succ sf' =>
                      rw [hsf] at hdepth; dsimp only at hdepth
                      cases rty.ty with
                      | Array mElem mCount =>
                        cases v with
                        | array vs =>
                          dsimp only
                          cases mElem.layout? T with
                          | none => exact .rfl
                          | some lay =>
                            cases lay with
                            | Sized elemSz _ =>
                              by_cases hlen : (vs.length == mCount.toNat) = true
                              · simp only [hlen, ↓reduceIte]
                                refine exists_ne fun _ => exists_ne fun _ => sep_ne.ne .rfl ?_
                                have ih := evalShrPlaceArrayElems_subst_dist_aux ctx aliasFuel kCallee sf'
                                  hk hk64 hf hΦ
                                  (TyApp.polyWith nst elem tyApps cArgs trArgs) q p elemSz 0 γt vs
                                  (by rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                                  (by rw [TyApp.assocCovered_polyWith]; exact hcov)
                                  (by rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact hconc)
                                  (by rw [TyApp.evalAliasDepthLe_polyWith]; exact hdepth)
                                simpa [TyApp.subst_polyWith] using ih
                              · have hlenf : (vs.length == mCount.toNat) = false := Bool.eq_false_iff.mpr hlen
                                simp only [hlenf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                            | _ => exact .rfl
                        | _ => exact .rfl
                      | _ => exact .rfl
                  | Pattern _ _ =>
                    unfold TyApp.evalAliasDepthLe at hdepth
                    rw [hpty] at hdepth; dsimp only at hdepth
                    cases hkC : kCallee with
                    | zero => rw [hkC] at hdepth; cases hdepth
                    | succ kC' =>
                      cases aliasFuel with
                      | zero => omega
                      | succ af' =>
                        refine exists_ne fun mv => sep_ne.ne .rfl ?_
                        have hconcApp := hf.concretizesApp_subst ctx (kC' + 1) structFuel (hkC ▸ hk)
                          (TyApp.polyWith nst id tyApps cArgs trArgs) v mv hbdOrig hcovOrig hconcOrig
                          (TyApp.evalAliasDepthLe_implies_aliasDepthLe pc.bundle _ (kC' + 1) structFuel _
                            (by rw [← hkC]; exact hdepthOrig))
                        simpa [TyApp.subst_polyWith] using OFE.Dist.of_eq (BIBase.BiEntails.to_eq hconcApp)
                  | TypeVar depth vid =>
                    by_cases hd : (depth == 0) = true
                    · simp only [hd, ↓reduceIte]
                      split
                      · rename_i a harg
                        have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                          have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                          rw [TyApp.polyWith_sizeOf]; omega
                        rw [TyApp.evalAliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty] at hdepth
                        simp only [hd, ↓reduceIte, harg] at hdepth
                        split
                        · rename_i a' harg'
                          rw [List.getElem?_map, harg, Option.map_some, Option.some.injEq] at harg'
                          subst harg'
                          exact evalShrPlace_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ a γt q p v
                            (hbd.1 a (List.mem_of_getElem? harg))
                            (hcov.1 a (List.mem_of_getElem? harg))
                            (hconc.1 a (List.mem_of_getElem? harg))
                            hdepth
                        · rename_i hnone
                          rw [List.getElem?_map, harg] at hnone; cases hnone
                      · rename_i hnone
                        split
                        · rename_i a' harg'
                          rw [List.getElem?_map, hnone] at harg'; cases harg'
                        · exact .rfl
                    · have hdf : (depth == 0) = false := Bool.eq_false_iff.mpr hd
                      simp only [hdf, Bool.false_eq_true, ↓reduceIte]; exact .rfl
                  | TraitType trId assocId extraTys extraConsts extraTrs =>
                    have hgoal := evalShrPlacePoly_subst_traitType ctx aliasFuel kCallee structFuel
                      hk hk64 hf nst id tyApps cArgs trArgs γt q p v hbd hcov hconc hdepth
                      hres hres2 hlist hlist2 htrs htrs2 hpty
                      (fun af' kC' _ hkc hk64' hf' t' htBd htCov htConc htDepth =>
                        evalShrPlace_subst_dist_aux ctx af' kC' structFuel hkc hk64' hf' hΦ t' γt q p v
                          htBd htCov htConc htDepth)
                    unfold evalShrPlacePoly at hgoal
                    rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty] at hgoal
                    exact hgoal
                  | Adt declId tArgs cArgs' trArgs' =>
                    dsimp only
                    exact evalShrPlace_adt_subst_dist ctx kCallee structFuel hk hk64 hf hΦ
                      rty rTys tyApps cArgs rTrs trArgs γt q p v id declId tArgs cArgs' trArgs' hpty
                      hbd.1 hbd.2 hcov.1 hcov.2 hconc.1 hconc.2 nst hdepthOrig
                      (fun inner subApps mConsts' subTrArgs af' => evalShrPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee)
                        (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt q p v af')
                      (fun inner subApps mConsts' subTrArgs af' => evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
                        (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt q p v af')
                      (fun innerApp p' inner_v => evalShrPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) innerApp γt q p' inner_v 64)
                      (fun innerApp p' inner_v => evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller) innerApp γt q p' inner_v 64)
                      (fun ts fs vs => evalShrPlaceFieldList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts q p fs γt vs aliasFuel)
                      (fun ts fs vs => evalShrPlaceFieldList ctx.κ_caller (evalTyAppPreds ctx.κ_caller) ts q p fs γt vs aliasFuel)
                      (fun inner subApps mConsts' subTrArgs af' kC' haf hkC hsubBd hsubTrBd hsubCov hsubTrCov hsubConc hsubTrConc hsubD => by
                        subst haf; subst hkC
                        have ih := evalShrPlace_subst_dist_aux ctx af' kC' structFuel (by omega) (by omega) hf.toPred hΦ
                          (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt q p v
                          (by rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact ⟨hsubBd, hsubTrBd⟩)
                          (by rw [TyApp.assocCovered_polyWith]; exact ⟨hsubCov, hsubTrCov⟩)
                          (by rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact ⟨hsubConc, hsubTrConc⟩)
                          hsubD
                        rw [TyApp.subst_polyWith] at ih; exact ih)
                      (fun innerApp p' inner_v sf' hsf hinnerBd hinnerCov hinnerConc hinnerD hsz =>
                        evalShrPlace_subst_dist_aux ctx 64 kCallee sf' hk64 hk64 hf.to64 hΦ
                          innerApp γt q p' inner_v hinnerBd hinnerCov hinnerConc hinnerD)
                      (fun ts fs vs sf' hsf htsBd htsCov htsConc htsD hsz =>
                        evalShrPlaceFieldList_subst_dist_aux ctx aliasFuel kCallee sf' hk hk64 hf hΦ
                          ts q p fs γt vs htsBd htsCov htsConc htsD)
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; exact hsz)
      | (apply Prod.Lex.left; change _ < _;
          (try rw [LLBCVal.borrowMut.sizeOf_spec]);
          (try rw [LLBCVal.box.sizeOf_spec]);
          (try rw [LLBCVal.array.sizeOf_spec]);
          omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  private theorem evalShrPlace_subst_dist_aux {n kArg : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel kCallee structFuel : Nat)
      (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
      (hf : SubstFuelPreds ctx kArg aliasFuel)
      (hΦ : ∀ (kC sf : Nat) (t : TyApp),
        kC + kArg ≤ 64 →
        t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        t.AssocCovered ctx.trSub ctx.assocSub →
        t.ConcreteAssocsPolyRoot →
        TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (t : TyApp) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
      (hbd : t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : t.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : t.ConcreteAssocsPolyRoot)
      (hdepth : TyApp.evalAliasDepthLe pc.bundle t kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
      evalShrPlace ctx.κ_callee (evalTyAppPreds ctx.κ_callee) t γt q p v aliasFuel ≡{n}≡
        evalShrPlace ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) γt q p v aliasFuel := by
    match t with
    | .base i =>
      have hi : i < ctx.κ_callee.tyArgs.length := by simpa [TyApp.inBounds] using hbd
      have hi' : i < ctx.tySub.length := by have := ctx.htyLen; omega
      have h1 : ctx.κ_callee.tyArgs[i]? = some ctx.κ_callee.tyArgs[i] := List.getElem?_eq_getElem hi
      have h2 : ctx.tySub[i]? = some ctx.tySub[i] := List.getElem?_eq_getElem hi'
      rw [TyApp.subst, h2, Option.getD_some]
      conv => lhs; unfold evalShrPlace; rw [h1]; dsimp only
      exact OFE.Dist.of_eq (congrArg (fun P => P.shrPlace γt q p v)
        (hf.htyPreds i ctx.κ_callee.tyArgs[i] ctx.tySub[i] aliasFuel (by omega) (Nat.le_max_left _ _) h1 h2))
    | .assoc c a =>
      have hc : c < ctx.κ_callee.traitArgs.length := by simpa [TyApp.inBounds] using hbd
      have hcov' : ctx.assocSub c a ≠ none ∨ (∃ c', ctx.trSub[c]? = some (.clause c')) := by
        simpa [TyApp.assocCovered_assoc] using hcov
      have hspec := hf.hassocPreds c a hc
      cases ha : ctx.assocSub c a with
      | some a' =>
        rw [ha] at hspec
        obtain ⟨I, hI, hp⟩ := hspec
        simp only [TyApp.subst, ha]
        conv => lhs; unfold evalShrPlace; rw [hI]; dsimp only
        exact OFE.Dist.of_eq (congrArg (fun P => P.shrPlace γt q p v)
          (hp aliasFuel (by omega) (Nat.le_max_left _ _)))
      | none =>
        rw [ha] at hspec hcov'
        rcases hcov' with hne | ⟨c', hc'⟩
        · exact absurd rfl hne
        · rw [hc'] at hspec
          simp only [TyApp.subst, ha, hc']
          unfold evalShrPlace; rw [hspec]
    | .poly id tyApps cArgs trArgs =>
      rw [TyApp.subst_poly, evalShrPlace_poly (aliasFuel := aliasFuel), evalShrPlace_poly (aliasFuel := aliasFuel)]
      exact evalShrPlacePoly_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ
        true id tyApps cArgs trArgs γt q p v hbd hcov hconc hdepth
    | .polyNoTrees id tyApps cArgs trArgs =>
      rw [TyApp.subst_polyNoTrees, evalShrPlace_polyNoTrees (aliasFuel := aliasFuel), evalShrPlace_polyNoTrees (aliasFuel := aliasFuel)]
      exact evalShrPlacePoly_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ
        false id tyApps cArgs trArgs γt q p v hbd hcov hconc hdepth
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  private theorem evalShrPlaceFieldList_subst_dist_aux {n kArg : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel kCallee structFuel : Nat)
      (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
      (hf : SubstFuelPreds ctx kArg aliasFuel)
      (hΦ : ∀ (kC sf : Nat) (t : TyApp),
        kC + kArg ≤ 64 →
        t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        t.AssocCovered ctx.trSub ctx.assocSub →
        t.ConcreteAssocsPolyRoot →
        TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (ts : List TyApp) (q : Qp) (p : MrPlace) (fs : List (Offset × Ty)) (γt : LLBCThreadId) (vs : List LLBCVal)
      (hbd : ∀ t ∈ ts, t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : ∀ t ∈ ts, t.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : ∀ t ∈ ts, t.ConcreteAssocsPolyRoot)
      (hdepth : ∀ t ∈ ts, TyApp.evalAliasDepthLe pc.bundle t kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
      evalShrPlaceFieldList ctx.κ_callee (evalTyAppPreds ctx.κ_callee) ts q p fs γt vs aliasFuel ≡{n}≡
        evalShrPlaceFieldList ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (ts.map (TyApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) q p fs γt vs aliasFuel := by
    cases ts with
    | nil => cases fs <;> cases vs <;> unfold evalShrPlaceFieldList <;> exact .rfl
    | cons t ts' =>
      cases fs with
      | nil => unfold evalShrPlaceFieldList; exact .rfl
      | cons f fs' =>
        cases vs with
        | nil => unfold evalShrPlaceFieldList; exact .rfl
        | cons v vs' =>
          simp only [List.map_cons, evalShrPlaceFieldList]
          exact sep_ne.ne
            (evalShrPlace_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ t γt q (placeOffset p f.1) v
              (hbd t (by simp)) (hcov t (by simp)) (hconc t (by simp)) (hdepth t (by simp)))
            (evalShrPlaceFieldList_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ ts' q p fs' γt vs'
              (fun y hy => hbd y (List.mem_cons_of_mem _ hy))
              (fun y hy => hcov y (List.mem_cons_of_mem _ hy))
              (fun y hy => hconc y (List.mem_cons_of_mem _ hy))
              (fun y hy => hdepth y (List.mem_cons_of_mem _ hy)))
  termination_by (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; change _ < _; simp only [List.cons.sizeOf_spec]; omega

  private theorem evalShrPlaceArrayElems_subst_dist_aux {n kArg : Nat}
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (ctx : SubstCtx T pc (sem := sem)) (aliasFuel kCallee structFuel : Nat)
      (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
      (hf : SubstFuelPreds ctx kArg aliasFuel)
      (hΦ : ∀ (kC sf : Nat) (t : TyApp),
        kC + kArg ≤ 64 →
        t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        t.AssocCovered ctx.trSub ctx.assocSub →
        t.ConcreteAssocsPolyRoot →
        TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee t)
          (evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)))
      (elemApp : TyApp) (q : Qp) (p : MrPlace) (elemSz : Size) (idx : Nat) (γt : LLBCThreadId) (vs : List LLBCVal)
      (hbd : elemApp.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true)
      (hcov : elemApp.AssocCovered ctx.trSub ctx.assocSub)
      (hconc : elemApp.ConcreteAssocsPolyRoot)
      (hdepth : TyApp.evalAliasDepthLe pc.bundle elemApp kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
      evalShrPlaceArrayElems ctx.κ_callee (evalTyAppPreds ctx.κ_callee) elemApp q p elemSz idx γt vs aliasFuel ≡{n}≡
        evalShrPlaceArrayElems ctx.κ_caller (evalTyAppPreds ctx.κ_caller)
          (elemApp.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) q p elemSz idx γt vs aliasFuel := by
    cases vs with
    | nil => unfold evalShrPlaceArrayElems; exact .rfl
    | cons v vs' =>
      unfold evalShrPlaceArrayElems
      exact sep_ne.ne
        (evalShrPlace_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ
          elemApp γt q (placeOffset p ⟨idx * elemSz.raw⟩) v hbd hcov hconc hdepth)
        (evalShrPlaceArrayElems_subst_dist_aux ctx aliasFuel kCallee structFuel hk hk64 hf hΦ
          elemApp q p elemSz (idx + 1) γt vs' hbd hcov hconc hdepth)
  termination_by (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; change _ < _; simp only [List.cons.sizeOf_spec]; omega
end

private theorem evalTyAppPreds_subst_dist_ctx {kArg : Nat}
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (ctx : SubstCtx T pc (sem := sem)) (hf : SubstFuelPreds ctx kArg 64) :
    ∀ (n kCallee structFuel : Nat) (t : TyApp),
      kCallee + kArg ≤ 64 →
      t.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
      t.AssocCovered ctx.trSub ctx.assocSub →
      t.ConcreteAssocsPolyRoot →
      TyApp.evalAliasDepthLe pc.bundle t kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true →
      evalTyAppPreds ctx.κ_callee t ≡{n}≡
        evalTyAppPreds ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub) := by
  intro n
  refine Nat.strongRecOn n fun n ih => by
    intro kCallee structFuel t hk hbd hcov hconc hdepth
    have hΦ : ∀ (kC sf : Nat) (u : TyApp),
        kC + kArg ≤ 64 →
        u.inBounds ctx.κ_callee.tyArgs.length ctx.κ_callee.traitArgs.length = true →
        u.AssocCovered ctx.trSub ctx.assocSub →
        u.ConcreteAssocsPolyRoot →
        TyApp.evalAliasDepthLe pc.bundle u kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
        OFE.DistLater n (evalTyAppPreds ctx.κ_callee u)
          (evalTyAppPreds ctx.κ_caller (u.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)) :=
      fun kC sf u hku huBd huCov huConc huD m hm => ih m hm kC sf u hku huBd huCov huConc huD
    rw [evalTyAppPreds_unfold ctx.κ_callee t,
      evalTyAppPreds_unfold ctx.κ_caller (t.subst ctx.tySub ctx.cSub ctx.trSub ctx.assocSub)]
    rw [SemTyPreds.dist_iff]
    refine ⟨fun v mv => ?_, fun γt v => ?_, fun γt p v => ?_, fun γt q p v => ?_⟩
    · exact OFE.Dist.of_eq (BIBase.BiEntails.to_eq
        (hf.concretizesApp_subst ctx kCallee structFuel hk t v mv hbd hcov hconc
          (TyApp.evalAliasDepthLe_implies_aliasDepthLe pc.bundle _ kCallee structFuel t hdepth)))
    · exact evalOwnNoAddr_subst_dist_aux ctx 64 kCallee structFuel hk hk hf hΦ t γt v hbd hcov hconc hdepth
    · exact evalOwnPlace_subst_dist_aux ctx 64 kCallee structFuel hk hk hf hΦ t γt p v hbd hcov hconc hdepth
    · exact evalShrPlace_subst_dist_aux ctx 64 kCallee structFuel hk hk hf hΦ t γt q p v hbd hcov hconc hdepth

theorem evalOwnNoAddr_subst_dist {n : Nat}
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (aliasFuel kCallee kArg structFuel : Nat)
    (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      kArg ≤ af → af ≤ max aliasFuel 64 →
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
          (∀ (af : Nat), kArg ≤ af → af ≤ max aliasFuel 64 →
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
            kArg ≤ af → af ≤ max aliasFuel 64 →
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
            kArg ≤ af → af ≤ max aliasFuel 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ max aliasFuel 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ max aliasFuel 64 →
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
    (hΦ : ∀ (kC sf : Nat) (t : TyApp),
      kC + kArg ≤ 64 →
      t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true →
      t.AssocCovered trSub assocSub →
      t.ConcreteAssocsPolyRoot →
      TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
      OFE.DistLater n (evalTyAppPreds κ_callee t)
        (evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub)))
    (t : TyApp) (γt : LLBCThreadId) (v : LLBCVal)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true)
    (hcov : t.AssocCovered trSub assocSub)
    (hconc : t.ConcreteAssocsPolyRoot)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle t kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
    evalOwnNoAddr κ_callee (evalTyAppPreds κ_callee) t γt v aliasFuel ≡{n}≡
      evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller)
        (t.subst tySub cSub trSub assocSub) γt v aliasFuel :=
  evalOwnNoAddr_subst_dist_aux
    ⟨κ_caller, κ_callee, tySub, cSub, trSub, assocSub, htyLen, hty, htrLen, htr, hassoc⟩
    aliasFuel kCallee structFuel hk hk64 ⟨htyPreds, hassocPreds, htrAssoc, htrAssocPreds⟩
    hΦ t γt v hbd hcov hconc hdepth

theorem evalOwnPlace_subst_dist {n : Nat}
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (aliasFuel kCallee kArg structFuel : Nat)
    (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      kArg ≤ af → af ≤ max aliasFuel 64 →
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
          (∀ (af : Nat), kArg ≤ af → af ≤ max aliasFuel 64 →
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
            kArg ≤ af → af ≤ max aliasFuel 64 →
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
            kArg ≤ af → af ≤ max aliasFuel 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ max aliasFuel 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ max aliasFuel 64 →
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
    (hΦ : ∀ (kC sf : Nat) (t : TyApp),
      kC + kArg ≤ 64 →
      t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true →
      t.AssocCovered trSub assocSub →
      t.ConcreteAssocsPolyRoot →
      TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
      OFE.DistLater n (evalTyAppPreds κ_callee t)
        (evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub)))
    (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true)
    (hcov : t.AssocCovered trSub assocSub)
    (hconc : t.ConcreteAssocsPolyRoot)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle t kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
    evalOwnPlace κ_callee (evalTyAppPreds κ_callee) t γt p v aliasFuel ≡{n}≡
      evalOwnPlace κ_caller (evalTyAppPreds κ_caller)
        (t.subst tySub cSub trSub assocSub) γt p v aliasFuel :=
  evalOwnPlace_subst_dist_aux
    ⟨κ_caller, κ_callee, tySub, cSub, trSub, assocSub, htyLen, hty, htrLen, htr, hassoc⟩
    aliasFuel kCallee structFuel hk hk64 ⟨htyPreds, hassocPreds, htrAssoc, htrAssocPreds⟩
    hΦ t γt p v hbd hcov hconc hdepth

theorem evalShrPlace_subst_dist {n : Nat}
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (aliasFuel kCallee kArg structFuel : Nat)
    (hk : kCallee + kArg ≤ aliasFuel) (hk64 : kCallee + kArg ≤ 64)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyPreds : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (af : Nat),
      kArg ≤ af → af ≤ max aliasFuel 64 →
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
          (∀ (af : Nat), kArg ≤ af → af ≤ max aliasFuel 64 →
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
            kArg ≤ af → af ≤ max aliasFuel 64 →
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
            kArg ≤ af → af ≤ max aliasFuel 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ max aliasFuel 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ max aliasFuel 64 →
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
    (hΦ : ∀ (kC sf : Nat) (t : TyApp),
      kC + kArg ≤ 64 →
      t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true →
      t.AssocCovered trSub assocSub →
      t.ConcreteAssocsPolyRoot →
      TyApp.evalAliasDepthLe pc.bundle t kC (fun id => (sem.adtEnv id).map (·.isContractive)) sf = true →
      OFE.DistLater n (evalTyAppPreds κ_callee t)
        (evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub)))
    (t : TyApp) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true)
    (hcov : t.AssocCovered trSub assocSub)
    (hconc : t.ConcreteAssocsPolyRoot)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle t kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
    evalShrPlace κ_callee (evalTyAppPreds κ_callee) t γt q p v aliasFuel ≡{n}≡
      evalShrPlace κ_caller (evalTyAppPreds κ_caller)
        (t.subst tySub cSub trSub assocSub) γt q p v aliasFuel :=
  evalShrPlace_subst_dist_aux
    ⟨κ_caller, κ_callee, tySub, cSub, trSub, assocSub, htyLen, hty, htrLen, htr, hassoc⟩
    aliasFuel kCallee structFuel hk hk64 ⟨htyPreds, hassocPreds, htrAssoc, htrAssocPreds⟩
    hΦ t γt q p v hbd hcov hconc hdepth

theorem evalTyAppPreds_subst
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
    (t : TyApp)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true)
    (hcov : t.AssocCovered trSub assocSub)
    (hconc : t.ConcreteAssocsPolyRoot)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle t kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
    evalTyAppPreds κ_callee t =
      evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub) :=
  OFE.eq_dist.mpr fun n =>
    evalTyAppPreds_subst_dist_ctx
      ⟨κ_caller, κ_callee, tySub, cSub, trSub, assocSub, htyLen, hty, htrLen, htr, hassoc⟩
      ⟨by simpa using htyPreds, by simpa using hassocPreds,
        by simpa using htrAssoc, by simpa using htrAssocPreds⟩
      n kCallee structFuel t hk hbd hcov hconc hdepth

theorem evalTyAppPreds_subst_ownNoAddr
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
    (t : TyApp) (γt : LLBCThreadId) (v : LLBCVal)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true)
    (hcov : t.AssocCovered trSub assocSub)
    (hconc : t.ConcreteAssocsPolyRoot)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle t kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
    (evalTyAppPreds κ_callee t).ownNoAddr γt v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub)).ownNoAddr γt v :=
  BIBase.BiEntails.of_eq
    (congrArg (fun P => P.ownNoAddr γt v)
      (evalTyAppPreds_subst pc κ_caller κ_callee tySub cSub trSub assocSub
        kCallee kArg structFuel hk htyLen hty htyPreds htrLen htr hassoc hassocPreds
        htrAssoc htrAssocPreds t hbd hcov hconc hdepth))

theorem evalTyAppPreds_subst_ownPlace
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
    (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true)
    (hcov : t.AssocCovered trSub assocSub)
    (hconc : t.ConcreteAssocsPolyRoot)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle t kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
    (evalTyAppPreds κ_callee t).ownPlace γt p v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub)).ownPlace γt p v :=
  BIBase.BiEntails.of_eq
    (congrArg (fun P => P.ownPlace γt p v)
      (evalTyAppPreds_subst pc κ_caller κ_callee tySub cSub trSub assocSub
        kCallee kArg structFuel hk htyLen hty htyPreds htrLen htr hassoc hassocPreds
        htrAssoc htrAssocPreds t hbd hcov hconc hdepth))

theorem evalTyAppPreds_subst_shrPlace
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
    (t : TyApp) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)
    (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true)
    (hcov : t.AssocCovered trSub assocSub)
    (hconc : t.ConcreteAssocsPolyRoot)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle t kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
    (evalTyAppPreds κ_callee t).shrPlace γt q p v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller (t.subst tySub cSub trSub assocSub)).shrPlace γt q p v :=
  BIBase.BiEntails.of_eq
    (congrArg (fun P => P.shrPlace γt q p v)
      (evalTyAppPreds_subst pc κ_caller κ_callee tySub cSub trSub assocSub
        kCallee kArg structFuel hk htyLen hty htyPreds htrLen htr hassoc hassocPreds
        htrAssoc htrAssocPreds t hbd hcov hconc hdepth))

end MutualSubst

end StepIndexedSubstitution

end LLBC
