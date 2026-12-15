/-
  Phase-2 DAG Forwarders (`aliasInnerLoan`, `mintFreshLoan`, `absPerm`, `charonWire_*`)
  (`Aeneas.IrisWP.OwnStateSubstAndDag`, Milestone `M47` Part 2 / Barrier `B3a`).

  Imports `OwnStateSubstAndDagSymB` (`OwnStateSubstAndDagSymB_p2_stage.lean`, which exports
  `CharonStateInterp_substSymB{_withExtPin}` and imports `OwnStateSubstAndDagCore` &
  `OwnStateDagSplitPending`), keeping every module cleanly `≤ 3,450` LoC with `0` `sorry`s,
  `0` banned tokens, 9-field `CharonExtPinHook`, raw-`Ω` `ExtRootLoanMapInj`, `InterpAbsShrDagEager`,
  7-field `CharonWireCoherent`, `AnonMutPayloads`, `OwnAnonPolyVals`, `LocalShrSidecar`,
  `AbsShrSidecar`, `CallShrWandsBag` (`cancelledFracSym`), `DynStaticShrLoanReserve`, `vals_symB`,
  and `extShrLoans`.
-/
import Proofs.Aeneas.IrisWP.OwnStateSubstAndDagSymB

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section ZeroUnfoldSubstAndSplit

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-! #### 2.5c DAG Forwarders, Congruences, `absPerm`, & `charonWire_*` -/

private theorem os_findLoanShr?_hole_congr {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons) {ℓ : LLBC.Loan} {h : SymHole}
    (hf : findLoanShr? Ω₁ ℓ = some (.symHole h)) :
    findLoanShr? Ω₂ ℓ = some (.symHole h) := by
  have hmem_findSome : ∀ {α β : Type _} {xs : List α} {f : α → Option β} {y : β},
      xs.findSome? f = some y → ∃ x ∈ xs, f x = some y := by
    intro α β xs f y h; induction xs with
    | nil => simp at h
    | cons x xs ih =>
      simp only [List.findSome?_cons] at h
      cases fx : f x with
      | some z => simp [fx] at h; subst h; exact ⟨x, .head _, fx⟩
      | none => simp [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩
  simp only [findLoanShr?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hf ⊢
  split at hf
  · exact hf
  · split at hf
    · exact hf
    · exfalso; split at hf
      · simp only [Option.some.injEq] at hf; rename_i t3 h3
        obtain ⟨A, _, hfa'⟩ := hmem_findSome h3
        cases hfa'' : Ω₁.findAbs? A.id with
        | none => simp [hfa''] at hfa'
        | some _ => simp only [hfa'', Option.map_eq_some_iff] at hfa'; rcases hfa' with ⟨⟨_, _⟩, _, heq⟩; rw [← heq] at hf; cases hf
      · simp only [Option.map_eq_some_iff] at hf; rcases hf with ⟨_, _, hmk⟩; cases hmk

private theorem os_findLoanShr?_hole_congr_gen {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons)
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}
    (hf : findLoanShr? Ω₁ ℓ = some t) (ht : t.isHoleTarget = true)
    (hr : t.read? Ω₁ = some (.loanShr ℓ snap)) :
    ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
      t'.read? Ω₂ = some (.loanShr ℓ snap) := by
  cases t with
  | symHole h =>
    refine ⟨.symHole h, os_findLoanShr?_hole_congr hloc han hf, rfl, ?_⟩
    cases h <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← han] using hr
  | absHole aid idx C => exact habs_shr ℓ aid idx C snap hf hr
  | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht

private theorem os_extract?_loanShr_containsBorrowShrRes (ℓ_drop : LLBC.Loan) :
    ∀ (C : SymValCtx) (v : SymVal) {ℓ' : LLBC.Loan} {snap : SymVal},
      C.extract? v = some (.loanShr ℓ' snap) →
      snap.containsBorrowShrRes ℓ_drop = true →
      v.containsBorrowShrRes ℓ_drop = true
  | .hole, v, _, _, h, hs => by
    simp only [SymValCtx.extract?_hole, Option.some.injEq] at h; subst h; simpa [SymVal.containsBorrowShrRes] using hs
  | .box C, v, _, _, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    simpa [SymVal.containsBorrowShrRes] using os_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ h hs
  | .borrowMut _ C, v, _, _, h, hs | .loanShr _ C, v, _, _, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simpa [SymVal.containsBorrowShrRes] using os_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ h hs
  | .tuple _ C _, v, _, _, h, hs => by
    cases v <;> simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h <;> try contradiction
    rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, os_extract?_loanShr_containsBorrowShrRes ℓ_drop C mid hm hs⟩
  | .variant _ _ _ _ C _, v, _, _, h, hs | .array _ _ C _, v, _, _, h, hs | .slice _ _ C _, v, _, _, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h; rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, os_extract?_loanShr_containsBorrowShrRes ℓ_drop C mid hm hs⟩

private theorem os_readTarget_loanShr_containsBorrowShrRes {Ω : SymState} {t : SymReadTarget}
    {ℓ' ℓ_drop : LLBC.Loan} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω = some (.loanShr ℓ' snap))
    (hs : snap.containsBorrowShrRes ℓ_drop = true) :
    Ω.containsBorrowShrRes ℓ_drop := by
  cases t with
  | symHole h =>
    cases h with
    | localHole x C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
      rename_i s; cases s <;> simp only at hr <;> try contradiction
      exact Or.inl ⟨x, _, hx, os_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ hr hs⟩
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      exact Or.inr (Or.inl ⟨u, _, hu, os_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ hr hs⟩)
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
    have hc := os_extract?_loanShr_containsBorrowShrRes ℓ_drop C v hex hs
    refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
    cases e with
    | borrowMut _ _ | loanShr _ _ =>
      simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
      simpa [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes] using hc
    | _ => simp [AbsProjEntry.val?] at hv
  | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht

private theorem os_evalSymVal_congr_loc_an_stat_guarded {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (keep : LLBC.Loan → Prop)
    (habs_shr : ∀ ℓ aid idx C snap, keep ℓ →
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hkeep_Ω : ∀ (t : SymReadTarget) (ℓ' : LLBC.Loan) (snap : SymVal) (ℓ : LLBC.Loan),
      t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ' snap) →
      snap.containsBorrowShrRes ℓ = true → keep ℓ)
    (hvals : Γ₁ = Γ₂) :
    (∀ {v τ a}, EvalSymVal krate opaqueAdts ctx sglob Ω₁ Γ₁ v τ a →
      (∀ ℓ, v.containsBorrowShrRes ℓ = true → keep ℓ) →
      EvalSymVal krate opaqueAdts ctx sglob Ω₂ Γ₂ v τ a) := by
  subst hvals; intro v τ a h hk
  refine @EvalSymVal.rec Eff krate opaqueAdts fd ctx sglob Ω₁ Γ₁
    (fun v τ a _ => (∀ ℓ, v.containsBorrowShrRes ℓ = true → keep ℓ) → EvalSymVal krate opaqueAdts ctx sglob Ω₂ Γ₁ v τ a)
    (fun vs el as' _ => (∀ v ∈ vs, ∀ ℓ, v.containsBorrowShrRes ℓ = true → keep ℓ) → EvalSymValList krate opaqueAdts ctx sglob Ω₂ Γ₁ vs el as')
    (fun vs τs tup _ => (∀ v ∈ vs, ∀ ℓ, v.containsBorrowShrRes ℓ = true → keep ℓ) → EvalSymValTuple krate opaqueAdts ctx sglob Ω₂ Γ₁ vs τs tup)
    (fun b _ => .bool b) (fun _ _ _ hu _ => .uint _ _ _ hu) (fun _ _ _ hi _ => .sint _ _ _ hi)
    (fun c _ => .char c) (fun hfp heq _ => .fnDef hfp heq) (fun hty heq _ => .boxDerefPtr hty heq)
    (fun hg hty heq _ => .sym hg hty heq) (fun hg hty heq _ => .symB hg hty heq)
    (fun hg hty heq _ => .symSliceAsArray hg hty heq) (fun hg hty heq _ => .symBSliceAsArray hg hty heq)
    (fun _ ih hk0 => .box (ih fun ℓ hc => hk0 ℓ (by simpa [SymVal.containsBorrowShrRes] using hc)))
    (fun _ ih hk0 => .borrowMut (ih fun ℓ hc => hk0 ℓ (by simpa [SymVal.containsBorrowShrRes] using hc)))
    (fun {ℓ _ _ _ t_loan snap _} hf ht hr _ ih hk0 =>
      have hkℓ : keep ℓ := hk0 ℓ (by simp [SymVal.containsBorrowShrRes])
      have hsub : ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
          t'.read? Ω₂ = some (.loanShr ℓ snap) := by
        cases t_loan with
        | symHole sh =>
          refine ⟨.symHole sh, os_findLoanShr?_hole_congr hloc hanon hf, rfl, ?_⟩
          cases sh <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr
        | absHole aid idx C => exact habs_shr ℓ aid idx C snap hkℓ hf hr
        | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht
      let ⟨_, hf', ht', hr'⟩ := hsub
      .borrowShrLocal hf' ht' hr' (ih fun ℓ₀ hc => hkeep_Ω t_loan ℓ snap ℓ₀ ht hr hc))
    (fun {ℓ _ _ _ t_loan snap _} hf ht hr _ ih hk0 =>
      have hkℓ : keep ℓ := hk0 ℓ (by simp [SymVal.containsBorrowShrRes])
      have hsub : ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
          t'.read? Ω₂ = some (.loanShr ℓ snap) := by
        cases t_loan with
        | symHole sh =>
          refine ⟨.symHole sh, os_findLoanShr?_hole_congr hloc hanon hf, rfl, ?_⟩
          cases sh <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr
        | absHole aid idx C => exact habs_shr ℓ aid idx C snap hkℓ hf hr
        | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht
      let ⟨_, hf', ht', hr'⟩ := hsub
      .borrowRes hf' ht' hr' (ih fun ℓ₀ hc => hkeep_Ω t_loan ℓ snap ℓ₀ ht hr hc))
    (fun hs hl hty heq _ => .borrowShrStatic hs hl hty heq)
    (fun hst hng hg hty heq _ => .borrowShrDynStatic (by simpa [SymState.getStaticLoan?, ← hstat] using hst) hng hg hty heq)
    (fun _ ih hk0 => .loanShr (ih fun ℓ hc => hk0 ℓ (by simpa [SymVal.containsBorrowShrRes] using hc)))
    (fun hty hlen _ ih hk0 => .array hty hlen (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)))
    (fun hty _ ih hk0 => .slice hty (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)))
    (fun hty _ ih hk0 => .arrayAsSlice hty (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)))
    (fun hty hlen _ ih hk0 => .sliceAsArray hty hlen (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)))
    (fun _ heq ha ih hk0 => .tuple (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)) heq ha)
    (fun _ heq ih hk0 => .pattern (ih hk0) heq)
    (fun hfl _ hpk ih hk0 => .structAdt hfl (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)) hpk)
    (fun hfl _ hpk ih hk0 => .enumAdt hfl (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)) hpk)
    (fun elemTy _ => .nil elemTy)
    (fun _ _ ih1 ih2 hk0 => .cons (ih1 (hk0 _ (.head _))) (ih2 fun f hf => hk0 f (.tail _ hf)))
    (fun _ => .nil) (fun _ ih hk0 => .single (ih (hk0 _ (.head _))))
    (fun _ _ ih1 ih2 hk0 => .cons (ih1 (hk0 _ (.head _))) (ih2 fun f hf => hk0 f (.tail _ hf)))
    v τ a h hk

private theorem os_evalSymVal_congr_loc_an_stat {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hvals : Γ₁ = Γ₂) :
    (∀ {v τ a}, EvalSymVal krate opaqueAdts ctx sglob Ω₁ Γ₁ v τ a →
      EvalSymVal krate opaqueAdts ctx sglob Ω₂ Γ₂ v τ a) := fun h =>
  os_evalSymVal_congr_loc_an_stat_guarded hloc hanon hstat (fun _ => True)
    (fun ℓ aid idx C snap _ => habs_shr ℓ aid idx C snap) (fun _ _ _ _ _ _ _ => trivial) hvals h (fun _ _ => trivial)

mutual
  private theorem os_nestedInnerAddrPins_congr_io_pin (krate : Crate) (L io₁ io₂ : LLBC.Loan → LLBC.Loan)
      (placePin₁ placePin₂ : BackSlotKey → List MrPlace) (ℓ : LLBC.Loan)
      (hpin : ∀ r, placePin₂ (.loanInner (io₂ ℓ) r) = placePin₁ (.loanInner (io₁ ℓ) r)) :
      ∀ (v : SymVal) (τ : SymTy) (nextIdx : RegionVar → Nat),
        NestedInnerAddrPinsStep (GF := GF) krate L io₂ placePin₂ ℓ nextIdx v τ =
          NestedInnerAddrPinsStep (GF := GF) krate L io₁ placePin₁ ℓ nextIdx v τ
    | v, .pattern τ_in _, nextIdx => by rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact os_nestedInnerAddrPins_congr_io_pin krate L io₁ io₂ placePin₁ placePin₂ ℓ hpin v τ_in nextIdx
    | v, .box τ_in, nextIdx => by rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; cases v with | box w => exact os_nestedInnerAddrPins_congr_io_pin krate L io₁ io₂ placePin₁ placePin₂ ℓ hpin w τ_in nextIdx | _ => rfl
    | v, .ref r τ_in kd, _ => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; cases kd with | Shared => rfl | Mut => cases v with
      | borrowMut _ w =>
        dsimp only; rw [hpin r]
        cases τ_in.hasBorrows
        · rfl
        · rw [os_nestedInnerAddrPins_congr_io_pin krate L io₁ io₂ placePin₁ placePin₂ ℓ hpin w τ_in _]
      | _ => rfl
    | v, .tuple τs, nextIdx => by rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; cases v with | tuple vs => exact os_nestedInnerAddrPinsList_congr_io_pin krate L io₁ io₂ placePin₁ placePin₂ ℓ hpin vs τs nextIdx | _ => rfl
    | v, .adt id rs ts cs trs, nextIdx => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; cases v with
      | tuple vs => dsimp only; cases structFieldSymTys? krate id rs ts cs trs with | none => rfl | some fTys => exact os_nestedInnerAddrPinsList_congr_io_pin krate L io₁ io₂ placePin₁ placePin₂ ℓ hpin vs fTys nextIdx
      | variant tyId vid disc vs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | none => rfl
          | some vTys => exact os_nestedInnerAddrPinsList_congr_io_pin krate L io₁ io₂ placePin₁ placePin₂ ℓ hpin vs vTys nextIdx
        · rfl
      | _ => rfl
    | v, .array _ _, nextIdx | v, .slice _, nextIdx => by rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; cases v with | array _ es | slice _ es => exact os_nestedInnerAddrPinsList_congr_io_pin krate L io₁ io₂ placePin₁ placePin₂ ℓ hpin es _ nextIdx | _ => rfl
    | _, .scalar _, _ | _, .rawPtr _ _, _ | _, .fnPtr _ _, _ | _, .fnDef _ _, _ | _, .typeVar _, _ | _, .traitType _ _, _ | _, .never, _ => by rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
  termination_by v τ _ => (sizeOf v, sizeOf τ)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

  private theorem os_nestedInnerAddrPinsList_congr_io_pin (krate : Crate) (L io₁ io₂ : LLBC.Loan → LLBC.Loan)
      (placePin₁ placePin₂ : BackSlotKey → List MrPlace) (ℓ : LLBC.Loan)
      (hpin : ∀ r, placePin₂ (.loanInner (io₂ ℓ) r) = placePin₁ (.loanInner (io₁ ℓ) r)) :
      ∀ (vs : List SymVal) (τs : List SymTy) (nextIdx : RegionVar → Nat),
        NestedInnerAddrPinsList (GF := GF) krate L io₂ placePin₂ ℓ nextIdx vs τs =
          NestedInnerAddrPinsList (GF := GF) krate L io₁ placePin₁ ℓ nextIdx vs τs
    | v :: vs, τ :: τs, nextIdx => by
      rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; dsimp only
      rw [os_nestedInnerAddrPins_congr_io_pin krate L io₁ io₂ placePin₁ placePin₂ ℓ hpin v τ nextIdx,
          os_nestedInnerAddrPinsList_congr_io_pin krate L io₁ io₂ placePin₁ placePin₂ ℓ hpin vs τs _]
    | [], _, _ | _ :: _, [], _ => by rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]
  termination_by vs _ _ => (sizeOf vs, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

private theorem os_anonMutPayloads_congr_general {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes₁ slotRes₂ : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin₁ placePin₂ : BackSlotKey → List MrPlace)
    {Ω₁ Ω₂ : SymState} {env₁ env₂ : SymExecEnv ctx}
    (anonApp? : LLBC.Unnamed → Option TyApp) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hsr_loan : ∀ ℓ τ a, slotRes₁ (.loan ℓ) τ a = slotRes₂ (.loan ℓ) τ a)
    (hvals : env₁.vals = env₂.vals)
    (hpin : ∀ u v, Ω₁.getAnon? u = some v → ∀ ℓ, v.containsBorrowMut ℓ = true → ∀ r,
      placePin₂ (.loanInner (env₂.innerOrigin ℓ) r) = placePin₁ (.loanInner (env₁.innerOrigin ℓ) r)) :
    AnonMutPayloads env ctx bridge L γt slotRes₁ U opaqueAdts sglobSig anonTy? placePin₁ Ω₁ env₁ anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig anonTy? placePin₂ Ω₂ env₂ anonApp? llbcAnon :=
  AnonMutPayloads_congr_eval_guarded env ctx bridge (L₁ := L) (L₂ := L) γt
    (slotRes₁ := slotRes₁) (slotRes₂ := slotRes₂) U opaqueAdts sglobSig anonTy?
    (placePin₁ := placePin₁) (placePin₂ := placePin₂) (Ω₁ := Ω₁) (Ω₂ := Ω₂)
    (env_exec₁ := env₁) (env_exec₂ := env₂)
    (fun _ _ => rfl)
    (fun ℓ _ τ a => by rw [hsr_loan ℓ τ a])
    (fun _ _ _ _ _ _ hev => os_evalSymVal_congr_loc_an_stat hloc hanon hstat habs_shr hvals hev)
    (fun _ _ _ => by rw [hvals])
    (fun _ _ _ _ h => by rw [hvals]; exact h)
    (fun ℓ w τ_in _ ⟨u, v, hu, hbm⟩ _ => by
      rw [show NestedInnerAddrPins krate L env₂.innerOrigin placePin₂ ℓ (fun _ => 0) w τ_in =
          NestedInnerAddrPins krate L env₁.innerOrigin placePin₁ ℓ (fun _ => 0) w τ_in from
        congrArg Prod.fst (os_nestedInnerAddrPins_congr_io_pin krate L env₁.innerOrigin env₂.innerOrigin
          placePin₁ placePin₂ ℓ (hpin u v hu ℓ hbm) w τ_in (fun _ => 0))])
    hanon.symm anonApp? llbcAnon

/-- `env_exec.aliasInnerLoan ℓ_new ℓ₀` preservation (`ℓ_new` absent from `Ω.abs` and `Ω.anons` `.borrowMut`),
    preserving 9-field `{extPin}` and all 7 fields of `CharonWireCoherent`. -/
theorem CharonStateInterpBody_aliasInnerLoan
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (ℓ_new ℓ₀ : LLBC.Loan)
    (hno_abs_new : ∀ A ∈ Ω.abs, A.containsLoan ℓ_new = false ∧ A.containsBorrowMut ℓ_new = false)
    (hno_anon_new : ∀ u v, Ω.getAnon? u = some v → v.containsBorrowMut ℓ_new = false)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      CharonStateInterpBody sc γt γf fr Ω (env_exec.aliasInnerLoan ℓ_new ℓ₀)
        { wit with ledger := wit.ledger, absLedger := wit.absLedger, statRes := wit.statRes, dynStatRes := wit.dynStatRes } extPin := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, Hrest⟩
  have hio_abs_ne : ∀ A ∈ Ω.abs, ∀ ℓ, (A.containsLoan ℓ = true ∨ A.containsBorrowMut ℓ = true) →
      (env_exec.aliasInnerLoan ℓ_new ℓ₀).innerOrigin ℓ = env_exec.innerOrigin ℓ := fun A hA ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun h => by
      subst h; rcases hc with hc | hc
      · rw [(hno_abs_new A hA).1] at hc; cases hc
      · rw [(hno_abs_new A hA).2] at hc; cases hc
    dsimp only [SymExecEnv.aliasInnerLoan]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  have hwire' : CharonWireCoherent Ω (env_exec.aliasInnerLoan ℓ_new ℓ₀).innerOrigin wit.ectx :=
    { outerPipeIn_backed := hwire.outerPipeIn_backed
      innerIn_backed := fun C hC o r τ hm => let ⟨hr1, hr2, hd⟩ := hwire.innerIn_backed C hC o r τ hm; ⟨hr1, hr2, hd.elim (fun ⟨P, hP, hp1, ℓ₁, v₁, ty₁, he_p, hpt, htb, hio_eq, hgb⟩ => Or.inl ⟨P, hP, hp1, ℓ₁, v₁, ty₁, he_p, hpt, htb, (hio_abs_ne P hP ℓ₁ (Or.inl (List.any_eq_true.mpr ⟨_, he_p, by simp [AbsProjEntry.containsLoan]⟩))).trans hio_eq, hgb⟩) Or.inr⟩
      innerOut_backed := fun P hP o r τ hm => let ⟨hr1, hr2, hd⟩ := hwire.innerOut_backed P hP o r τ hm; ⟨hr1, hr2, hd.elim (fun ⟨Al, hAl, hpa, ℓ₁, ty_in, hm_al, htb, hio_eq, hgb⟩ => Or.inl ⟨Al, hAl, hpa, ℓ₁, ty_in, hm_al, htb, (hio_abs_ne Al hAl ℓ₁ (Or.inl (List.any_eq_true.mpr ⟨_, hm_al, by simp [AbsProjEntry.containsLoan]⟩))).trans hio_eq, hgb⟩) Or.inr⟩
      loanMut_origin_ty_compat := fun A₁ hA₁ ℓ₁ ty₁ hm1 A₂ hA₂ ℓ₂ ty₂ hm2 heq =>
        hwire.loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ hm1 A₂ hA₂ ℓ₂ ty₂ hm2 ((hio_abs_ne A₁ hA₁ ℓ₁ (Or.inl (List.any_eq_true.mpr ⟨_, hm1, by simp [AbsProjEntry.containsLoan]⟩))).symm.trans (heq.trans (hio_abs_ne A₂ hA₂ ℓ₂ (Or.inl (List.any_eq_true.mpr ⟨_, hm2, by simp [AbsProjEntry.containsLoan]⟩)))))
      borrowMut_origin_inj := fun A hA hc ℓ₁ v₁ ty₁ hm1 hpt1 htb1 ℓ₂ v₂ ty₂ hm2 hpt2 htb2 hne => by
        rw [hio_abs_ne A hA ℓ₁ (Or.inl (List.any_eq_true.mpr ⟨_, hm1, by simp [AbsProjEntry.containsLoan]⟩)), hio_abs_ne A hA ℓ₂ (Or.inl (List.any_eq_true.mpr ⟨_, hm2, by simp [AbsProjEntry.containsLoan]⟩))]
        exact hwire.borrowMut_origin_inj A hA hc ℓ₁ v₁ ty₁ hm1 hpt1 htb1 ℓ₂ v₂ ty₂ hm2 hpt2 htb2 hne
      innerOut_unsplit_complete_exact := fun Ao hAo ℓ ty_in hm => by rw [hio_abs_ne Ao hAo ℓ (Or.inl (List.any_eq_true.mpr ⟨_, hm, by simp [AbsProjEntry.containsLoan]⟩))]; exact hwire.innerOut_unsplit_complete_exact Ao hAo ℓ ty_in hm
      innerIn_unreleased_complete_exact := fun P hP hc ℓ v₀ ty₀ hm => by rw [hio_abs_ne P hP ℓ (Or.inl (List.any_eq_true.mpr ⟨_, hm, by simp [AbsProjEntry.containsLoan]⟩))]; exact hwire.innerIn_unreleased_complete_exact P hP hc ℓ v₀ ty₀ hm }
  have hvals : env_exec.vals = (env_exec.aliasInnerLoan ℓ_new ℓ₀).vals := rfl
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L (env_exec.aliasInnerLoan ℓ_new ℓ₀) wit.vals_symB wit.extShrLoans :=
    { staticSigValid := hcoh.staticSigValid, staticLoansWf := hcoh.staticLoansWf
      symCoherent := fun σ τ hc => by simpa only [← hvals] using hcoh.symCoherent σ τ hc
      symBCoherent := fun σ τ hc => by simpa only [← hvals] using hcoh.symBCoherent σ τ hc
      symBPlainSymCoherent := hcoh.symBPlainSymCoherent, symBInnerCoherent := hcoh.symBInnerCoherent
      pinCoherent := fun ℓ sn H a w u hr hp => by simpa only [← hvals] using hcoh.pinCoherent ℓ sn H a w u hr hp
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by simpa only [← hvals] using hcoh.shrLoanSnapEval ℓ ty_b τ hc heq hcar
      resLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by simpa only [← hvals] using hcoh.resLoanSnapEval ℓ ty_b τ hc heq hcar }
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact ⟨hwire', hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree,
    { slotResWitSome := hp6.slotResWitSome, ledgerPolyCompat := hp6.ledgerPolyCompat,
      absShrAligned := hp6.absShrAligned, endableFlatMut := hp6.endableFlatMut, opaqueBagCoh := hp6.opaqueBagCoh }, hextPin⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · iexact Hloc
  isplitl [Han]; · iexact Han
  isplitl [Hpoly]; · iexact Hpoly
  isplitl [HanonMut]
  · iapply (os_anonMutPayloads_congr_general sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin wit.placePin
      (Ω₁ := Ω) (Ω₂ := Ω) (env₁ := env_exec) (env₂ := env_exec.aliasInnerLoan ℓ_new ℓ₀)
      wit.anonApp? wit.llbcAnon
      rfl rfl rfl (fun ℓ aid idx C snap hf hr => ⟨.absHole aid idx C, hf, rfl, hr⟩)
      (fun _ _ _ => rfl) rfl fun u v hu ℓ hc r => by
        have hne : ℓ ≠ ℓ_new := fun he => by subst he; rw [hno_anon_new u v hu] at hc; cases hc
        dsimp only [SymExecEnv.aliasInnerLoan]; simp [beq_false_of_ne hne])
    iexact HanonMut
  isplitr; · iexact Hbdp
  isplitl [Hdag]; · iapply (InterpAbsDag_aliasInnerLoan ℓ_new ℓ₀); iexact Hdag
  dsimp only [SymExecEnv.aliasInnerLoan]; iexact Hrest

theorem CharonStateInterp_aliasInnerLoan
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (ℓ_new ℓ₀ : LLBC.Loan)
    (hno_abs_new : ∀ A ∈ Ω.abs, A.containsLoan ℓ_new = false ∧ A.containsBorrowMut ℓ_new = false)
    (hno_anon_new : ∀ u v, Ω.getAnon? u = some v → v.containsBorrowMut ℓ_new = false)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω (env_exec.aliasInnerLoan ℓ_new ℓ₀) extPin :=
  CharonStateInterp_elim fun wit =>
    (CharonStateInterpBody_aliasInnerLoan sc γt γf fr Ω env_exec wit ℓ_new ℓ₀ hno_abs_new hno_anon_new extPin).trans
      (CharonStateInterp_intro _)

theorem os_mintFreshLoan_vals_eq {ctx : PolyTyCtx Eff krate fd} (env_exec : SymExecEnv ctx)
    (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan) :
    (env_exec.mintFreshLoan liveLoans ℓ_fresh).vals = env_exec.vals := by
  dsimp only [SymExecEnv.mintFreshLoan]; split <;> rfl

noncomputable def DynStaticShrLoanReserve.castVals
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {vals₁ vals₂ : SymValEnv ctx} {Ω : SymState}
    (h : vals₁ = vals₂)
    (res : DynStaticShrLoanReserve T GF env ctx bridge sglobSig S L γt vals₁ Ω) :
    DynStaticShrLoanReserve T GF env ctx bridge sglobSig S L γt vals₂ Ω :=
  match vals₂, h with
  | _, rfl => res

private theorem DynStaticShrLoanReserve.castVals_inv
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {vals₁ vals₂ : SymValEnv ctx} {Ω : SymState}
    (h : vals₁ = vals₂)
    (res : DynStaticShrLoanReserve T GF env ctx bridge sglobSig S L γt vals₁ Ω) :
    (res.castVals h).inv = res.inv := by
  cases h; rfl

noncomputable def CharonStateWit.withMintFreshLoan
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId} {Ω : SymState}
    {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec)
    (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan)
    (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF)
    (placePin' : BackSlotKey → List MrPlace)
    (slotResWit' : Option (CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt slotRes')) :
    CharonStateWit sc γt Ω (env_exec.mintFreshLoan liveLoans ℓ_fresh) :=
  { L := wit.L, Γ := wit.Γ, Γ_symB := wit.Γ_symB, vals_symB := wit.vals_symB, S := wit.S,
    anonTy? := wit.anonTy?, anonApp? := wit.anonApp?, F_loc := wit.F_loc, F_anon := wit.F_anon,
    F_abs := wit.F_abs, complSyms := wit.complSyms, llbcLoc := wit.llbcLoc, llbcAnon := wit.llbcAnon,
    slotRes := slotRes', U := wit.U, ectx := ectx', edges := wit.edges, shrReqs := wit.shrReqs,
    shrReqsNil := wit.shrReqsNil, loanTy? := wit.loanTy?, ledger := wit.ledger,
    callShrBag := wit.callShrBag, callShrBagRetPinned := wit.callShrBagRetPinned,
    callShrBagParkedPinned := wit.callShrBagParkedPinned, callShrSubpinsPinned := wit.callShrSubpinsPinned,
    absLedger := wit.absLedger, statRes := wit.statRes,
    dynStatRes := wit.dynStatRes.castVals (os_mintFreshLoan_vals_eq env_exec liveLoans ℓ_fresh).symm,
    extShrRetired := wit.extShrRetired, localShrSide := wit.localShrSide, absShrSide := wit.absShrSide,
    placePin := placePin', slotResWit := slotResWit', Γ_symB_free := wit.Γ_symB_free,
    F_abs_free := wit.F_abs_free, extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub,
    opaqueSymBBag := wit.opaqueSymBBag }

/-- `env_exec.mintFreshLoan liveLoans ℓ_fresh` preservation with 9-field `{extPin}` and
    `[P2-1]` `ectx'.edgeRes = wit.ectx.edgeRes ∧ ectx'.consumers = wit.ectx.consumers`. -/
theorem CharonStateInterpBody_mintFreshLoan_withExtPin_rel
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_fresh)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF),
      (∀ ℓ, slotRes' (.loan ℓ) = wit.slotRes (.loan ℓ)) →
      (∀ σ r, slotRes' (.proj σ r) = wit.slotRes (.proj σ r)) →
      ectx'.edgeRes = wit.ectx.edgeRes → ectx'.consumers = wit.ectx.consumers →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω wit.L wit.S slotRes' wit.U wit.edges ectx' wit.F_abs wit.shrReqs wit.extShrRetired) :
    let env' := env_exec.mintFreshLoan liveLoans ℓ_fresh
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF) (placePin' : BackSlotKey → List MrPlace)
        (slotResWit' : Option (CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt slotRes')),
        ⌜(∀ ℓ, slotRes' (.loan ℓ) = wit.slotRes (.loan ℓ)) ∧
         (∀ σ r, slotRes' (.proj σ r) = wit.slotRes (.proj σ r)) ∧
         (env'.innerOrigin ℓ_fresh = ℓ_fresh ∧ ℓ_fresh ∈ env'.usedOrigins ∧
          (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
          (∀ x ∈ liveLoans, x ≠ ℓ_fresh → env'.innerOrigin x ≠ ℓ_fresh) ∧
          (∀ x, x ≠ ℓ_fresh → env_exec.innerOrigin x ≠ ℓ_fresh → env'.innerOrigin x = env_exec.innerOrigin x)) ∧
         (∃ sw : LLBC.Loan → LLBC.Loan, Function.Injective sw ∧
           (∀ x ∈ Ω.allLoans, x ≠ ℓ_fresh → sw (env_exec.innerOrigin x) = env'.innerOrigin x) ∧
           (∀ o r, slotRes' (.loanInner (sw o) r) = wit.slotRes (.loanInner o r) ∧
             slotRes' (.outerToPipe (sw o) r) = wit.slotRes (.outerToPipe o r)) ∧
           (∀ o r, placePin' (.loanInner (sw o) r) = wit.placePin (.loanInner o r)) ∧
           (∀ id, ectx'.innerIn id = (wit.ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.innerOut id = (wit.ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeIn id = (wit.ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeOut id = (wit.ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
           (∀ w : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes,
             wit.slotResWit = some w →
             ∃ w' : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt slotRes',
               slotResWit' = some w' ∧ w'.loanOrig? = w.loanOrig? ∧ w'.loanResKind = w.loanResKind ∧
               (∀ σ r, w'.placePin (.proj σ r) = w.placePin (.proj σ r) ∧
                 w'.wireOrig? (.proj σ r) = w.wireOrig? (.proj σ r) ∧
                 w'.wireOuterLoanOf (.proj σ r) = w.wireOuterLoanOf (.proj σ r)) ∧
               (∀ o r, w'.placePin (.loanInner (sw o) r) = w.placePin (.loanInner o r) ∧
                 w'.wireOrig? (.loanInner (sw o) r) = w.wireOrig? (.loanInner o r) ∧
                 w'.wireOuterLoanOf (.loanInner (sw o) r) = w.wireOuterLoanOf (.loanInner o r)))) ∧
         ectx'.edgeRes = wit.ectx.edgeRes ∧ ectx'.consumers = wit.ectx.consumers⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env'
          (wit.withMintFreshLoan liveLoans ℓ_fresh slotRes' ectx' placePin' slotResWit') extPin := by
  intro env'
  unfold CharonStateWit.withMintFreshLoan CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have hm_vals : env'.vals = env_exec.vals := by dsimp only [env', SymExecEnv.mintFreshLoan]; split <;> rfl
  have hdag_step :
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ⊢@{IProp GF}
      ∃ (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF)
        (slotResWit' : Option (CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt slotRes')),
        ⌜(∀ ℓ, slotRes' (.loan ℓ) = wit.slotRes (.loan ℓ)) ∧
         (∀ σ r, slotRes' (.proj σ r) = wit.slotRes (.proj σ r)) ∧
         (env'.innerOrigin ℓ_fresh = ℓ_fresh ∧ ℓ_fresh ∈ env'.usedOrigins ∧
          (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
          (∀ x ∈ liveLoans, x ≠ ℓ_fresh → env'.innerOrigin x ≠ ℓ_fresh) ∧
          (∀ x, x ≠ ℓ_fresh → env_exec.innerOrigin x ≠ ℓ_fresh → env'.innerOrigin x = env_exec.innerOrigin x)) ∧
         (∃ sw : LLBC.Loan → LLBC.Loan, Function.Injective sw ∧
           (∀ x ∈ Ω.allLoans, x ≠ ℓ_fresh → sw (env_exec.innerOrigin x) = env'.innerOrigin x) ∧
           (∀ o r, slotRes' (.loanInner (sw o) r) = wit.slotRes (.loanInner o r) ∧
             slotRes' (.outerToPipe (sw o) r) = wit.slotRes (.outerToPipe o r)) ∧
           (∀ id, ectx'.innerIn id = (wit.ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.innerOut id = (wit.ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeIn id = (wit.ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeOut id = (wit.ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
           (∀ w : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes,
             wit.slotResWit = some w →
             ∃ w' : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt slotRes',
               slotResWit' = some w' ∧ w'.loanOrig? = w.loanOrig? ∧ w'.loanResKind = w.loanResKind ∧
               (∀ σ r, w'.placePin (.proj σ r) = w.placePin (.proj σ r) ∧
                 w'.wireOrig? (.proj σ r) = w.wireOrig? (.proj σ r) ∧
                 w'.wireOuterLoanOf (.proj σ r) = w.wireOuterLoanOf (.proj σ r)) ∧
               (∀ o r, w'.placePin (.loanInner (sw o) r) = w.placePin (.loanInner o r) ∧
                 w'.wireOrig? (.loanInner (sw o) r) = w.wireOrig? (.loanInner o r) ∧
                 w'.wireOuterLoanOf (.loanInner (sw o) r) = w.wireOuterLoanOf (.loanInner o r)))) ∧
         ectx'.edgeRes = wit.ectx.edgeRes ∧ ectx'.consumers = wit.ectx.consumers ∧
         (wit.ectx.spWireInv ⊢@{IProp GF} ectx'.spWireInv)⌝ ∗
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          slotRes' wit.U ectx' wit.edges wit.F_abs Ω env' := by
    cases hw : wit.slotResWit with
    | none =>
      refine (InterpAbsDag_mintFreshLoan liveLoans ℓ_fresh).trans ?_
      iintro ⟨%slotRes', %ectx', %⟨hsr_loan, hsr_proj, _, henv_m, _, ⟨sw, hinj_sw, hio_sw, hsr_wire, hect_eq⟩, hedge_eq, hcons_eq, hsp⟩, Hdag'⟩
      iexists slotRes', ectx', none; isplitr
      · ipureintro; exact ⟨hsr_loan, hsr_proj, henv_m, ⟨sw, hinj_sw, hio_sw, hsr_wire, hect_eq, fun _ h => by cases h⟩, hedge_eq, hcons_eq, hsp⟩
      · iexact Hdag'
    | some w =>
      refine (InterpAbsDag_mintFreshLoan_wit w liveLoans ℓ_fresh).trans ?_
      iintro ⟨%slotRes', %ectx', %⟨hsr_loan, hsr_proj, henv_m, _, ⟨sw, w', hinj_sw, hio_sw, hsr_wire, hect_eq, hlo, hlk, hwp, hwi⟩, hedge_eq, hcons_eq, hsp⟩, Hdag'⟩
      iexists slotRes', ectx', (some w'); isplitr
      · ipureintro; refine ⟨hsr_loan, hsr_proj, henv_m, ⟨sw, hinj_sw, hio_sw, hsr_wire, hect_eq, fun w₀ hw₀ => ?_⟩, hedge_eq, hcons_eq, hsp⟩
        cases hw₀; exact ⟨w', rfl, hlo, hlk, hwp, hwi⟩
      · iexact Hdag'
  icases hdag_step $$ Hdag with
    ⟨%slotRes', %ectx', %slotResWit', %⟨hsr_loan, hsr_proj, henv_m, ⟨sw, hinj_sw, hio_sw, hsr_wire, hect_eq, hsrw_pres⟩, hedge_eq, hcons_eq, hsp⟩, Hdag'⟩
  have hio_abs_eq : ∀ (A : RegionAbs), A ∈ Ω.abs → ∀ (ℓ : LLBC.Loan), A.containsLoan ℓ = true →
      env'.innerOrigin ℓ = sw (env_exec.innerOrigin ℓ) := fun A hA ℓ hl =>
    have hm_Ω : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA, hl⟩)))
    (hio_sw ℓ hm_Ω (fun h => hfresh ((mem_allLoans_iff_containsLoan Ω _).mp (h ▸ hm_Ω)))).symm
  have hwire' : CharonWireCoherent Ω env'.innerOrigin ectx' :=
    { outerPipeIn_backed := fun C hC ⟨o, r, τ⟩ hm => by
        rw [(hect_eq C.id).2.2.1, List.mem_map] at hm; rcases hm with ⟨⟨o₀, r₀, τ₀⟩, hm₀, heq⟩; cases heq
        obtain ⟨P, hP, hp1, hp2⟩ := hwire.outerPipeIn_backed C hC (o₀, r, τ) hm₀
        exact ⟨P, hP, hp1, by rw [(hect_eq P.id).2.2.2]; exact List.mem_map.mpr ⟨(o₀, r, τ), hp2, rfl⟩⟩
      innerIn_backed := fun C hC o r τ hm => by
        rw [(hect_eq C.id).1, List.mem_map] at hm; rcases hm with ⟨⟨o₀, r₀, τ₀⟩, hm₀, heq⟩; cases heq
        obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerIn_backed C hC o₀ r τ hm₀
        refine ⟨hr1, hr2, hdisj.elim (fun ⟨P, hP, hp1, ℓ₀, v₀, ty₀, he_p, hpt, htb, ho_eq, hgb⟩ => Or.inl
          ⟨P, hP, hp1, ℓ₀, v₀, ty₀, he_p, hpt, htb,
            (hio_abs_eq P hP ℓ₀ (List.any_eq_true.mpr ⟨_, he_p, by simp [AbsProjEntry.containsLoan]⟩)).trans (congrArg sw ho_eq), hgb⟩) Or.inr⟩
      innerOut_backed := fun P hP o r τ hm => by
        rw [(hect_eq P.id).2.1, List.mem_map] at hm; rcases hm with ⟨⟨o₀, r₀, τ₀⟩, hm₀, heq⟩; cases heq
        obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerOut_backed P hP o₀ r τ hm₀
        refine ⟨hr1, hr2, hdisj.elim (fun ⟨Al, hAl, hpa, ℓ₀, ty_in, hm_al, htb, ho_eq, hgb⟩ => Or.inl
          ⟨Al, hAl, hpa, ℓ₀, ty_in, hm_al, htb,
            (hio_abs_eq Al hAl ℓ₀ (List.any_eq_true.mpr ⟨_, hm_al, by simp [AbsProjEntry.containsLoan]⟩)).trans (congrArg sw ho_eq), hgb⟩) Or.inr⟩
      loanMut_origin_ty_compat := fun A₁ hA₁ ℓ₁ ty₁ hm1 A₂ hA₂ ℓ₂ ty₂ hm2 heq => by
        have h1 := hio_abs_eq A₁ hA₁ ℓ₁ (List.any_eq_true.mpr ⟨_, hm1, by simp [AbsProjEntry.containsLoan]⟩)
        have h2 := hio_abs_eq A₂ hA₂ ℓ₂ (List.any_eq_true.mpr ⟨_, hm2, by simp [AbsProjEntry.containsLoan]⟩)
        exact hwire.loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ hm1 A₂ hA₂ ℓ₂ ty₂ hm2 (hinj_sw (h1.symm.trans (heq.trans h2)))
      borrowMut_origin_inj := fun A hA hc ℓ₁ v₁ ty₁ hm1 hpt1 htb1 ℓ₂ v₂ ty₂ hm2 hpt2 htb2 hne => by
        have h1 := hio_abs_eq A hA ℓ₁ (List.any_eq_true.mpr ⟨_, hm1, by simp [AbsProjEntry.containsLoan]⟩)
        have h2 := hio_abs_eq A hA ℓ₂ (List.any_eq_true.mpr ⟨_, hm2, by simp [AbsProjEntry.containsLoan]⟩)
        rw [h1, h2]; exact fun heq => hwire.borrowMut_origin_inj A hA hc ℓ₁ v₁ ty₁ hm1 hpt1 htb1 ℓ₂ v₂ ty₂ hm2 hpt2 htb2 hne (hinj_sw heq)
      innerOut_unsplit_complete_exact := fun Ao hAo ℓ ty_in hm htb r τ hr hreg hgb hP => by
        obtain ⟨Pt, hPt, hp_par, hp_reg, hp_out, hp_uniq⟩ := hwire.innerOut_unsplit_complete_exact Ao hAo ℓ ty_in hm htb r τ hr hreg hgb hP
        have hℓ₀ := hio_abs_eq Ao hAo ℓ (List.any_eq_true.mpr ⟨_, hm, by simp [AbsProjEntry.containsLoan]⟩)
        refine ⟨Pt, hPt, hp_par, hp_reg, ?_, ?_⟩
        · rw [(hect_eq Pt.id).2.1, hℓ₀]; exact List.mem_map.mpr ⟨(env_exec.innerOrigin ℓ, r, τ), hp_out, rfl⟩
        · intro τ₀ hm₀'; rw [(hect_eq Pt.id).2.1, hℓ₀, List.mem_map] at hm₀'
          rcases hm₀' with ⟨⟨o₀, r₀, τ₀'⟩, hmem₀, heq⟩
          obtain ⟨hinj_o, rfl, rfl⟩ := Prod.mk.inj heq; exact hp_uniq τ₀ (hinj_sw hinj_o ▸ hmem₀)
      innerIn_unreleased_complete_exact := fun P hP hc ℓ v₀ ty₀ hm hpt htb r τ hr hreg hgb hC => by
        obtain ⟨Ct, hCt, hc_par, hc_reg, hc_in, hc_uniq⟩ := hwire.innerIn_unreleased_complete_exact P hP hc ℓ v₀ ty₀ hm hpt htb r τ hr hreg hgb hC
        have hℓ₀ := hio_abs_eq P hP ℓ (List.any_eq_true.mpr ⟨_, hm, by simp [AbsProjEntry.containsLoan]⟩)
        refine ⟨Ct, hCt, hc_par, hc_reg, ?_, ?_⟩
        · rw [(hect_eq Ct.id).1, hℓ₀]; exact List.mem_map.mpr ⟨(env_exec.innerOrigin ℓ, r, τ), hc_in, rfl⟩
        · intro τ₀ hm₀'; rw [(hect_eq Ct.id).1, hℓ₀, List.mem_map] at hm₀'
          rcases hm₀' with ⟨⟨o₀, r₀, τ₀'⟩, hmem₀, heq⟩
          obtain ⟨hinj_o, rfl, rfl⟩ := Prod.mk.inj heq; exact hc_uniq τ₀ (hinj_sw hinj_o ▸ hmem₀) }
  have huns' : UnsizeReadyInv sc.ctx slotRes' wit.L wit.U Ω :=
    ⟨fun ℓ e₁ e₂ len hact hU heq her hnb a₁ a₂ hlen hcast => by
      rw [hsr_loan]; exact huns.1 ℓ e₁ e₂ len hact hU heq her hnb a₁ a₂ hlen hcast,
     huns.2.1, huns.2.2.1, huns.2.2.2⟩
  letI := Classical.propDecidable
  let inv_sw : LLBC.Loan → LLBC.Loan :=
    fun o => if h : ∃ o₀, sw o₀ = o then Classical.choose h else 0
  let placePin' : BackSlotKey → List MrPlace := fun k => match k with
    | .loanInner o r => wit.placePin (.loanInner (inv_sw o) r) | _ => wit.placePin k
  have hpin_eq : ∀ o r, placePin' (.loanInner (sw o) r) = wit.placePin (.loanInner o r) := fun o r => by
    dsimp only [placePin', inv_sw]
    split
    · rename_i hex; exact congrArg (fun x => wit.placePin (.loanInner x r)) (hinj_sw (Classical.choose_spec hex))
    · rename_i hne; exact False.elim (hne ⟨o, rfl⟩)
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env' wit.vals_symB wit.extShrLoans :=
    { staticSigValid := hcoh.staticSigValid, staticLoansWf := hcoh.staticLoansWf
      symCoherent := fun σ τ hc => by simpa only [← hm_vals] using hcoh.symCoherent σ τ hc
      symBCoherent := fun σ τ hc => by simpa only [← hm_vals] using hcoh.symBCoherent σ τ hc
      symBPlainSymCoherent := hcoh.symBPlainSymCoherent
      symBInnerCoherent := hcoh.symBInnerCoherent
      pinCoherent := fun ℓ sn H a w u hr hp => by simpa only [← hm_vals] using hcoh.pinCoherent ℓ sn H a w u hr hp
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by simpa only [← hm_vals] using hcoh.shrLoanSnapEval ℓ ty_b τ hc heq hcar
      resLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by simpa only [← hm_vals] using hcoh.resLoanSnapEval ℓ ty_b τ hc heq hcar }
  have hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env' :=
    ⟨fun s hs τ => by rw [hm_vals]; exact hsbLeaf.1 s hs τ,
     fun ℓ ty hst => by rw [hm_vals]; exact hsbLeaf.2.1 ℓ ty hst,
     hsbLeaf.2.2⟩
  iexists slotRes', ectx', placePin', slotResWit'
  isplitr; · ipureintro; exact ⟨hsr_loan, hsr_proj, henv_m, ⟨sw, hinj_sw, hio_sw, hsr_wire, hpin_eq, hect_eq, hsrw_pres⟩, hedge_eq, hcons_eq⟩
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact ⟨hwire', hpin_all, huns', hsbLeaf', hqret, hlocSide, habsSide, hsymBFree, hfAbsFree,
    { slotResWitSome := by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hp6.slotResWitSome
        obtain ⟨w', hsw', _⟩ := hsrw_pres w hw; simp [hsw']
      ledgerPolyCompat := hp6.ledgerPolyCompat
      absShrAligned := hp6.absShrAligned
      endableFlatMut := hp6.endableFlatMut
      opaqueBagCoh := hp6.opaqueBagCoh },
    hExtPin slotRes' ectx' hsr_loan hsr_proj hedge_eq hcons_eq hextPin⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · iexact Hloc
  isplitl [Han]; · iexact Han
  isplitl [Hpoly]; · iexact Hpoly
  isplitl [HanonMut]
  · iapply (os_anonMutPayloads_congr_general sc.env sc.ctx sc.bridge wit.L γt wit.slotRes slotRes' wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin placePin'
      (Ω₁ := Ω) (Ω₂ := Ω) (env₁ := env_exec) (env₂ := env')
      wit.anonApp? wit.llbcAnon
      rfl rfl rfl (fun ℓ aid idx C snap hf hr => ⟨.absHole aid idx C, hf, rfl, hr⟩)
      (fun ℓ τ a => (hsr_loan ℓ).symm ▸ rfl) hm_vals.symm fun u v hu ℓ hc r => by
        have hm_Ω : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu, SymVal.containsLoan_of_containsBorrowMut hc⟩))
        have hne_f : ℓ ≠ ℓ_fresh := fun h => hfresh ((mem_allLoans_iff_containsLoan Ω _).mp (h ▸ hm_Ω))
        rw [← hio_sw ℓ hm_Ω hne_f, hpin_eq])
    iexact HanonMut
  isplitr; · iexact Hbdp
  isplitl [Hdag']; · dsimp only; iexact Hdag'
  dsimp only; rw [DynStaticShrLoanReserve.castVals_inv]
  ihave Hret' := CharonExtRetInv_congr (fun r hr _ => ⟨r, hr, rfl, rfl, rfl⟩) hsp $$ Hret
  iframe HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret'

theorem CharonStateInterpBody_mintFreshLoan_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_fresh)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF),
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω wit.L wit.S slotRes' wit.U wit.edges ectx' wit.F_abs wit.shrReqs wit.extShrRetired) :
    let env' := env_exec.mintFreshLoan liveLoans ℓ_fresh
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF) (placePin' : BackSlotKey → List MrPlace)
        (slotResWit' : Option (CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt slotRes')),
        ⌜(∀ ℓ, slotRes' (.loan ℓ) = wit.slotRes (.loan ℓ)) ∧
         (∀ σ r, slotRes' (.proj σ r) = wit.slotRes (.proj σ r)) ∧
         (env'.innerOrigin ℓ_fresh = ℓ_fresh ∧ ℓ_fresh ∈ env'.usedOrigins ∧
          (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
          (∀ x ∈ liveLoans, x ≠ ℓ_fresh → env'.innerOrigin x ≠ ℓ_fresh) ∧
          (∀ x, x ≠ ℓ_fresh → env_exec.innerOrigin x ≠ ℓ_fresh → env'.innerOrigin x = env_exec.innerOrigin x)) ∧
         (∃ sw : LLBC.Loan → LLBC.Loan, Function.Injective sw ∧
           (∀ x ∈ Ω.allLoans, x ≠ ℓ_fresh → sw (env_exec.innerOrigin x) = env'.innerOrigin x) ∧
           (∀ o r, slotRes' (.loanInner (sw o) r) = wit.slotRes (.loanInner o r) ∧
             slotRes' (.outerToPipe (sw o) r) = wit.slotRes (.outerToPipe o r)) ∧
           (∀ o r, placePin' (.loanInner (sw o) r) = wit.placePin (.loanInner o r)) ∧
           (∀ id, ectx'.innerIn id = (wit.ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.innerOut id = (wit.ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeIn id = (wit.ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeOut id = (wit.ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
           (∀ w : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes,
             wit.slotResWit = some w →
             ∃ w' : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt slotRes',
               slotResWit' = some w' ∧ w'.loanOrig? = w.loanOrig? ∧ w'.loanResKind = w.loanResKind ∧
               (∀ σ r, w'.placePin (.proj σ r) = w.placePin (.proj σ r) ∧
                 w'.wireOrig? (.proj σ r) = w.wireOrig? (.proj σ r) ∧
                 w'.wireOuterLoanOf (.proj σ r) = w.wireOuterLoanOf (.proj σ r)) ∧
               (∀ o r, w'.placePin (.loanInner (sw o) r) = w.placePin (.loanInner o r) ∧
                 w'.wireOrig? (.loanInner (sw o) r) = w.wireOrig? (.loanInner o r) ∧
                 w'.wireOuterLoanOf (.loanInner (sw o) r) = w.wireOuterLoanOf (.loanInner o r)))) ∧
         ectx'.edgeRes = wit.ectx.edgeRes ∧ ectx'.consumers = wit.ectx.consumers⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env'
          (wit.withMintFreshLoan liveLoans ℓ_fresh slotRes' ectx' placePin' slotResWit') extPin :=
  CharonStateInterpBody_mintFreshLoan_withExtPin_rel sc γt γf fr Ω env_exec wit liveLoans ℓ_fresh hfresh
    extPin (fun sr ec _ _ _ _ => hExtPin sr ec)

theorem CharonStateInterpBody_mintFreshLoan
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan) (hfresh : Ω.LoanFresh ℓ_fresh) :
    let env' := env_exec.mintFreshLoan liveLoans ℓ_fresh
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ∃ (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF) (placePin' : BackSlotKey → List MrPlace)
        (slotResWit' : Option (CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt slotRes')),
        ⌜(∀ ℓ, slotRes' (.loan ℓ) = wit.slotRes (.loan ℓ)) ∧
         (∀ σ r, slotRes' (.proj σ r) = wit.slotRes (.proj σ r)) ∧
         (env'.innerOrigin ℓ_fresh = ℓ_fresh ∧ ℓ_fresh ∈ env'.usedOrigins ∧
          (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
          (∀ x ∈ liveLoans, x ≠ ℓ_fresh → env'.innerOrigin x ≠ ℓ_fresh) ∧
          (∀ x, x ≠ ℓ_fresh → env_exec.innerOrigin x ≠ ℓ_fresh → env'.innerOrigin x = env_exec.innerOrigin x)) ∧
         (∃ sw : LLBC.Loan → LLBC.Loan, Function.Injective sw ∧
           (∀ x ∈ Ω.allLoans, x ≠ ℓ_fresh → sw (env_exec.innerOrigin x) = env'.innerOrigin x) ∧
           (∀ o r, slotRes' (.loanInner (sw o) r) = wit.slotRes (.loanInner o r) ∧
             slotRes' (.outerToPipe (sw o) r) = wit.slotRes (.outerToPipe o r)) ∧
           (∀ o r, placePin' (.loanInner (sw o) r) = wit.placePin (.loanInner o r)) ∧
           (∀ id, ectx'.innerIn id = (wit.ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.innerOut id = (wit.ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeIn id = (wit.ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeOut id = (wit.ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
           (∀ w : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes,
             wit.slotResWit = some w →
             ∃ w' : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt slotRes',
               slotResWit' = some w' ∧ w'.loanOrig? = w.loanOrig? ∧ w'.loanResKind = w.loanResKind ∧
               (∀ σ r, w'.placePin (.proj σ r) = w.placePin (.proj σ r) ∧
                 w'.wireOrig? (.proj σ r) = w.wireOrig? (.proj σ r) ∧
                 w'.wireOuterLoanOf (.proj σ r) = w.wireOuterLoanOf (.proj σ r)) ∧
               (∀ o r, w'.placePin (.loanInner (sw o) r) = w.placePin (.loanInner o r) ∧
                 w'.wireOrig? (.loanInner (sw o) r) = w.wireOrig? (.loanInner o r) ∧
                 w'.wireOuterLoanOf (.loanInner (sw o) r) = w.wireOuterLoanOf (.loanInner o r)))) ∧
         ectx'.edgeRes = wit.ectx.edgeRes ∧ ectx'.consumers = wit.ectx.consumers⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env'
          (wit.withMintFreshLoan liveLoans ℓ_fresh slotRes' ectx' placePin' slotResWit') :=
  CharonStateInterpBody_mintFreshLoan_withExtPin sc γt γf fr Ω env_exec wit liveLoans ℓ_fresh hfresh
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ h => h)

theorem CharonStateInterp_mintFreshLoan_withExtPin_rel
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan) (hfresh : Ω.LoanFresh ℓ_fresh)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ (wit : CharonStateWit sc γt Ω env_exec) (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF),
      (∀ ℓ, slotRes' (.loan ℓ) = wit.slotRes (.loan ℓ)) →
      (∀ σ r, slotRes' (.proj σ r) = wit.slotRes (.proj σ r)) →
      ectx'.edgeRes = wit.ectx.edgeRes → ectx'.consumers = wit.ectx.consumers →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω wit.L wit.S slotRes' wit.U wit.edges ectx' wit.F_abs wit.shrReqs wit.extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω (env_exec.mintFreshLoan liveLoans ℓ_fresh) extPin :=
  CharonStateInterp_elim fun wit =>
    (CharonStateInterpBody_mintFreshLoan_withExtPin_rel sc γt γf fr Ω env_exec wit liveLoans ℓ_fresh hfresh extPin (hExtPin wit)).trans
      (by iintro ⟨%sr', %ec', %pp', %srw', %_, Hb⟩; iapply (CharonStateInterp_intro _); iexact Hb)

theorem CharonStateInterp_mintFreshLoan_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan) (hfresh : Ω.LoanFresh ℓ_fresh)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ (wit : CharonStateWit sc γt Ω env_exec) (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF),
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω wit.L wit.S slotRes' wit.U wit.edges ectx' wit.F_abs wit.shrReqs wit.extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω (env_exec.mintFreshLoan liveLoans ℓ_fresh) extPin :=
  CharonStateInterp_mintFreshLoan_withExtPin_rel sc γt γf fr Ω env_exec liveLoans ℓ_fresh hfresh
    extPin (fun wit sr ec _ _ _ _ => hExtPin wit sr ec)

theorem CharonStateInterp_mintFreshLoan
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan) (hfresh : Ω.LoanFresh ℓ_fresh) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω (env_exec.mintFreshLoan liveLoans ℓ_fresh) :=
  CharonStateInterp_mintFreshLoan_withExtPin sc γt γf fr Ω env_exec liveLoans ℓ_fresh hfresh
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ h => h)

private theorem os_resolvePlace_congr_loc_an {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) {bp : SymPlace} {hb : SymHole}
    (h : ResolvePlace Ω₁ bp hb) : ResolvePlace Ω₂ bp hb := by
  have hread : ∀ (h₀ : SymHole) (w : SymVal), h₀.read? Ω₁ = some w → h₀.read? Ω₂ = some w := fun h₀ w hr => by
    cases h₀ <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr
  induction h with
  | loc hx => exact .loc (by simpa [SymState.getLocal?, ← hloc] using hx)
  | fieldTuple _ hr hf ih => exact .fieldTuple ih (hread _ _ hr) hf
  | fieldVariant _ hr hf ih => exact .fieldVariant ih (hread _ _ hr) hf
  | indexArray _ hr hi ih => exact .indexArray ih (hread _ _ hr) hi
  | indexSlice _ hr hi ih => exact .indexSlice ih (hread _ _ hr) hi
  | derefMut _ hr ih => exact .derefMut ih (hread _ _ hr)
  | derefBox _ hr ih => exact .derefBox ih (hread _ _ hr)
  | derefBoxPtr _ hr1 _ hr2 ih1 ih2 => exact .derefBoxPtr ih1 (hread _ _ hr1) ih2 (hread _ _ hr2)

theorem os_boxDerefPtrCoherence_congr_loc_an (env : HiTypeEnv T GF Eff pc)
    (fr : StackFrame (BasicMem T)) (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    {Ω₁ Ω₂ : SymState} (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₁ ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₂ := by
  have hall : Ω₂.allBoxDerefPtrPlaces = Ω₁.allBoxDerefPtrPlaces := by simp [SymState.allBoxDerefPtrPlaces, hloc, hanon]
  have hread_iff : ∀ (h : SymHole) w, h.read? Ω₂ = some w ↔ h.read? Ω₁ = some w := fun h w => by
    cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, hanon]
  have hbdp_unfold : BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₁ ⊢@{IProp GF}
      ⌜Ω₁.boxDerefPtrsAlive⌝ ∗ BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₁ := by
    unfold BoxDerefPtrCoherence; iintro ⟨%halive, #Hlist⟩
    isplitr; · ipureintro; exact halive
    isplitr; · ipureintro; exact halive
    iexact Hlist
  iintro Hbdp; icases hbdp_unfold $$ Hbdp with ⟨%halive, Hbdp⟩
  iapply (BoxDerefPtrCoherence_of_preserve env (fr := fr) (fr' := fr) localPty?
    (llbcLoc := llbcLoc) (llbcAnon := llbcAnon) (llbcLoc' := llbcLoc) (llbcAnon' := llbcAnon)
    (fun bp hm => by obtain ⟨hb, inner, hr, hrd⟩ := halive bp (hall ▸ hm); exact ⟨hb, inner, os_resolvePlace_congr_loc_an hloc hanon hr, (hread_iff hb _).mpr hrd⟩)
    (fun bp hm => hall ▸ hm)
    (fun bp hb inner p_heap inner_v _ hres hread hll hraw =>
      ⟨inner, inner_v, os_resolvePlace_congr_loc_an hloc hanon hres, (hread_iff hb _).mpr hread, hll,
       fun h_src it hs => hraw h_src it ((hread_iff h_src _).mp hs), fun _ _ _ => ⟨rfl, rfl⟩,
       fun u C hhb => by
         subst hhb; simp only [SymHole.read?] at hread
         cases hget : Ω₁.getAnon? u <;> simp [hget] at hread
         simp only [SymState.getAnon?, ← hanon]; exact Option.isSome_iff_exists.mpr ⟨_, hget⟩⟩))
  iexact Hbdp

private theorem os_count_shrLoansInVal_extract?_pos {C : SymValCtx} {v : SymVal} {ℓ : LLBC.Loan} {snap : SymVal}
    (h : C.extract? v = some (.loanShr ℓ snap)) : 1 ≤ (shrLoansInVal v).count ℓ := by
  rw [SymValCtx.extract?_eq_some_iff] at h; subst h; rw [count_shrLoansInVal_plug]
  have h1 : (shrLoansInVal (.loanShr ℓ snap)).count ℓ = 1 + (shrLoansInVal snap).count ℓ := by simp [shrLoansInVal, collectInVal_loanShr]; omega
  omega

private theorem os_sum_list_append_cons_ge {α : Type _} (f : α → Nat)
    (pre₁ pre₂ post₁ post₂ : List α) (m₁ m₂ : α)
    (heq : pre₁ ++ m₁ :: post₁ = pre₂ ++ m₂ :: post₂) (hlt : pre₁.length < pre₂.length) :
    f m₁ + f m₂ ≤ ((pre₂ ++ m₂ :: post₂).map f).sum := by
  have hget := congrArg (·[pre₁.length]?) heq
  simp only [List.getElem?_append_left hlt, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
  obtain ⟨a, b, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hget.symm)
  simp only [List.append_assoc, List.cons_append, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega

private theorem os_extract?_list_unique {ℓ : LLBC.Loan} {fs : List SymVal}
    (hc : (shrLoansInVal (.tuple fs)).count ℓ ≤ 1)
    {pre₁ pre₂ post₁ post₂ : List SymVal} {mid₁ mid₂ snap₁ snap₂ : SymVal} {C₁ C₂ : SymValCtx}
    (heq : pre₁ ++ mid₁ :: post₁ = pre₂ ++ mid₂ :: post₂) (hfs : fs = pre₁ ++ mid₁ :: post₁)
    (h1 : C₁.extract? mid₁ = some (.loanShr ℓ snap₁)) (h2 : C₂.extract? mid₂ = some (.loanShr ℓ snap₂)) :
    mid₁ = mid₂ ∧ (shrLoansInVal mid₁).count ℓ ≤ 1 := by
  subst hfs
  have hsum : ((pre₁ ++ mid₁ :: post₁).map fun f => (shrLoansInVal f).count ℓ).sum ≤ 1 := by
    simpa [shrLoansInVal, collectInVal_tuple, count_flatMap_eq_sum, List.map_attach_eq_pmap, List.pmap_eq_map] using hc
  have hm1 := os_count_shrLoansInVal_extract?_pos h1; have hm2 := os_count_shrLoansInVal_extract?_pos h2
  have hlen : pre₁.length = pre₂.length := by
    by_cases hlt : pre₁.length < pre₂.length
    · have := os_sum_list_append_cons_ge (fun f => (shrLoansInVal f).count ℓ) pre₁ pre₂ post₁ post₂ mid₁ mid₂ heq hlt; rw [← heq] at this; omega
    · by_cases hgt : pre₂.length < pre₁.length
      · have := os_sum_list_append_cons_ge (fun f => (shrLoansInVal f).count ℓ) pre₂ pre₁ post₂ post₁ mid₂ mid₁ heq.symm hgt; omega
      · omega
  obtain ⟨_, rfl, _⟩ := append_cons_inj_of_length_eq hlen heq
  exact ⟨rfl, by simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum; omega⟩

private theorem os_extract?_loanShr_unique {ℓ : LLBC.Loan} :
    ∀ (C₁ C₂ : SymValCtx) (v snap₁ snap₂ : SymVal),
      (shrLoansInVal v).count ℓ ≤ 1 → C₁.extract? v = some (.loanShr ℓ snap₁) →
      C₂.extract? v = some (.loanShr ℓ snap₂) → snap₁ = snap₂
  | .hole, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    simp only [SymValCtx.extract?_hole, Option.some.injEq] at h1; subst h1
    cases C₂ with
    | hole => simp only [SymValCtx.extract?_hole, Option.some.injEq, SymVal.loanShr.injEq] at h2; exact h2.2
    | loanShr _ _ =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      have hp := os_count_shrLoansInVal_extract?_pos h2
      have hcnt : (shrLoansInVal (.loanShr ℓ snap₁)).count ℓ = 1 + (shrLoansInVal snap₁).count ℓ := by simp [shrLoansInVal, collectInVal_loanShr]; omega
      omega
    | _ => simp [SymValCtx.extract?] at h2
  | .box C₁', C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    cases C₂ with | box C₂' => exact os_extract?_loanShr_unique C₁' C₂' _ snap₁ snap₂ (by simpa [shrLoansInVal, collectInVal_box] using hc) h1 h2 | _ => simp [SymValCtx.extract?] at h2
  | .borrowMut _ C₁', C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    split at h1 <;> try contradiction
    cases C₂ with
    | borrowMut _ C₂' =>
      simp only [SymValCtx.extract?] at h2
      split at h2 <;> try contradiction
      exact os_extract?_loanShr_unique C₁' C₂' _ snap₁ snap₂ (by simpa [shrLoansInVal, collectInVal_borrowMut] using hc) h1 h2
    | _ => simp [SymValCtx.extract?] at h2
  | .loanShr ℓ₁ C₁', C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i ℓ₀ snap; split at h1 <;> try contradiction
    rename_i hEq; simp only [beq_iff_eq] at hEq; subst hEq
    have hp := os_count_shrLoansInVal_extract?_pos h1
    have hcnt : (shrLoansInVal (.loanShr ℓ₁ snap)).count ℓ = (if ℓ₁ = ℓ then 1 else 0) + (shrLoansInVal snap).count ℓ := by
      have hplug := count_shrLoansInVal_plug (.loanShr ℓ₁ .hole) snap ℓ
      have hctx : (shrLoansInCtx (.loanShr ℓ₁ .hole)).count ℓ = if ℓ₁ = ℓ then 1 else 0 := by change ([ℓ₁]).count ℓ = _; simp only [List.count_cons, List.count_nil, beq_iff_eq]; split <;> omega
      rw [SymValCtx.plug, SymValCtx.plug_hole] at hplug; omega
    have hne : ℓ₁ ≠ ℓ := fun h0 => by subst h0; simp only [↓reduceIte] at hcnt; omega
    cases C₂ with
    | hole => simp only [SymValCtx.extract?_hole, Option.some.injEq, SymVal.loanShr.injEq] at h2; exact absurd h2.1 hne
    | loanShr _ C₂' =>
      simp only [SymValCtx.extract?] at h2
      split at h2 <;> try contradiction
      exact os_extract?_loanShr_unique C₁' C₂' snap snap₁ snap₂ (by omega) h1 h2
    | _ => simp [SymValCtx.extract?] at h2
  | .tuple pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1 <;> try contradiction
    rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | tuple _ C₂' _ =>
      simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2; rcases h2 with ⟨mid₂, heq, h2'⟩
      obtain ⟨hm, hc'⟩ := os_extract?_list_unique hc heq rfl h1' h2'; subst hm; exact os_extract?_loanShr_unique C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2
  | .variant _ _ _ pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    split at h1 <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1; rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | variant _ _ _ _ C₂' _ =>
      simp only [SymValCtx.extract?] at h2
      split at h2 <;> try contradiction
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2; rcases h2 with ⟨mid₂, heq, h2'⟩
      obtain ⟨hm, hc'⟩ := os_extract?_list_unique (by simpa [shrLoansInVal, collectInVal_variant, collectInVal_tuple] using hc) heq rfl h1' h2'; subst hm; exact os_extract?_loanShr_unique C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2
  | .array _ pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    split at h1 <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1; rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | array _ _ C₂' _ =>
      simp only [SymValCtx.extract?] at h2
      split at h2 <;> try contradiction
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2; rcases h2 with ⟨mid₂, heq, h2'⟩
      obtain ⟨hm, hc'⟩ := os_extract?_list_unique (by simpa [shrLoansInVal, collectInVal_array, collectInVal_tuple] using hc) heq rfl h1' h2'; subst hm; exact os_extract?_loanShr_unique C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2
  | .slice _ pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    split at h1 <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1; rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | slice _ _ C₂' _ =>
      simp only [SymValCtx.extract?] at h2
      split at h2 <;> try contradiction
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2; rcases h2 with ⟨mid₂, heq, h2'⟩
      obtain ⟨hm, hc'⟩ := os_extract?_list_unique (by simpa [shrLoansInVal, collectInVal_slice, collectInVal_tuple] using hc) heq rfl h1' h2'; subst hm; exact os_extract?_loanShr_unique C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2

private theorem os_absHole_unique_snap {Ω : SymState} {ℓ : LLBC.Loan}
    (huniq : Ω.UniqueLoanDefs) {aid₁ aid₂ idx₁ idx₂ C₁ C₂ snap₁ snap₂}
    (hr₁ : (SymReadTarget.absHole aid₁ idx₁ C₁).read? Ω = some (.loanShr ℓ snap₁))
    (hr₂ : (SymReadTarget.absHole aid₂ idx₂ C₂).read? Ω = some (.loanShr ℓ snap₂)) :
    snap₁ = snap₂ := by
  have h1 := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp huniq ℓ
  rw [SymState.AtMostOneLoanDef, SymState.count_allLoanDefs_eq] at h1; simp only [count_flatMap_eq_sum] at h1
  have habs_val : ∀ (e : AbsProjEntry) (v : SymVal), e.val? = some v → (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := fun e v hv => by
    cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal_loanShr]
  have habs_idx : ∀ (es : List AbsProjEntry) (idx : Nat) (e : AbsProjEntry), es[idx]? = some e →
      (shrLoansInAbsEntry e).count ℓ ≤ (es.flatMap shrLoansInAbsEntry).count ℓ := fun es idx e he => by
    obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_getElem? he); rw [hsp, List.flatMap_append, List.flatMap_cons]; simp [List.count_append]; omega
  simp only [SymReadTarget.read?] at hr₁ hr₂
  cases hfa₁ : Ω.findAbs? aid₁ <;> simp only [hfa₁] at hr₁ <;> try contradiction
  rename_i A₁; cases he₁ : A₁.entries[idx₁]? <;> simp only [he₁] at hr₁ <;> try contradiction
  rename_i e₁; simp only [Option.bind_eq_some_iff] at hr₁; rcases hr₁ with ⟨v₁, hv₁, hr₁'⟩
  cases hfa₂ : Ω.findAbs? aid₂ <;> simp only [hfa₂] at hr₂ <;> try contradiction
  rename_i A₂; cases he₂ : A₂.entries[idx₂]? <;> simp only [he₂] at hr₂ <;> try contradiction
  rename_i e₂; simp only [Option.bind_eq_some_iff] at hr₂; rcases hr₂ with ⟨v₂, hv₂, hr₂'⟩
  have he₁_pos : 1 ≤ (shrLoansInAbsEntry e₁).count ℓ := Nat.le_trans (os_count_shrLoansInVal_extract?_pos hr₁') (habs_val e₁ v₁ hv₁)
  have he₂_pos : 1 ≤ (shrLoansInAbsEntry e₂).count ℓ := Nat.le_trans (os_count_shrLoansInVal_extract?_pos hr₂') (habs_val e₂ v₂ hv₂)
  have hp₁ := Nat.le_trans he₁_pos (habs_idx A₁.entries idx₁ e₁ he₁)
  have hp₂ := Nat.le_trans he₂_pos (habs_idx A₂.entries idx₂ e₂ he₂)
  have habs_le : (shrLoansInAbs A₁).count ℓ ≤ (Ω.abs.map fun A => (shrLoansInAbs A).count ℓ).sum := by
    obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa₁); rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
  rw [shrLoansInAbs] at habs_le
  by_cases haid : aid₁ = aid₂
  · subst haid; rw [hfa₁] at hfa₂; injection hfa₂ with hA; subst hA
    have hc_abs : (A₁.entries.flatMap shrLoansInAbsEntry).count ℓ ≤ 1 := by omega
    by_cases hidx : idx₁ = idx₂
    · subst hidx; rw [he₁] at he₂; injection he₂ with heq; subst heq; rw [hv₁] at hv₂; injection hv₂ with hv; subst hv
      exact os_extract?_loanShr_unique C₁ C₂ v₁ snap₁ snap₂ (Nat.le_trans (Nat.le_trans (habs_val e₁ v₁ hv₁) (habs_idx A₁.entries idx₁ e₁ he₁)) hc_abs) hr₁' hr₂'
    · have aux : ∀ (es : List AbsProjEntry) (i j : Nat) (x y : AbsProjEntry), i < j →
          es[i]? = some x → es[j]? = some y → (shrLoansInAbsEntry x).count ℓ + (shrLoansInAbsEntry y).count ℓ ≤ (es.flatMap shrLoansInAbsEntry).count ℓ := by
        intro es i j x y hlt hxi hxj; induction es generalizing i j with | nil => simp at hxi | cons e es ih =>
          cases i with
          | zero => cases j with | zero => omega | succ j' =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hxi; subst hxi
            have := habs_idx es j' y hxj; simp only [List.flatMap_cons, List.count_append]; omega
          | succ i' => cases j with | zero => omega | succ j' =>
            have := ih i' j' (by omega) hxi hxj; simp only [List.flatMap_cons, List.count_append]; omega
      by_cases hlt : idx₁ < idx₂
      · have := aux A₁.entries idx₁ idx₂ e₁ e₂ hlt he₁ he₂; omega
      · have := aux A₁.entries idx₂ idx₁ e₂ e₁ (by omega) he₂ he₁; omega
  · obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa₁)
    have hmem₂ := List.mem_of_find?_eq_some hfa₂
    have hid₁ := (List.find?_eq_some_iff_append.mp hfa₁).1; have hid₂ := (List.find?_eq_some_iff_append.mp hfa₂).1
    have hneA : A₁ ≠ A₂ := fun heq => by subst heq; simp only [beq_iff_eq] at hid₁ hid₂; exact haid (hid₁.symm.trans hid₂)
    rw [hsp, List.mem_append, List.mem_cons] at hmem₂; simp only [shrLoansInAbs] at h1 habs_le
    rcases hmem₂ with hp | heq | hq
    · obtain ⟨c, d, rfl⟩ := List.append_of_mem hp; rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1; omega
    · exact absurd heq.symm hneA
    · obtain ⟨c, d, rfl⟩ := List.append_of_mem hq; rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1; omega

private theorem os_findLoanShrInList?_isSome :
    ∀ (pre post : List SymVal) (mid : SymVal) (ℓ : LLBC.Loan),
      (findLoanShrInVal? ℓ mid).isSome = true → (findLoanShrInList? ℓ (pre ++ mid :: post)).isSome = true
  | [], _, mid, ℓ, hm => by rw [findLoanShrInList?.eq_def]; cases h : findLoanShrInVal? ℓ mid <;> simp [h] at hm ⊢
  | x :: xs, post, mid, ℓ, hm => by
    rw [findLoanShrInList?.eq_def]; dsimp only; cases h : findLoanShrInVal? ℓ x <;> simp [h]
    have h2 := os_findLoanShrInList?_isSome xs post mid ℓ hm
    cases hf : findLoanShrInList? ℓ (xs ++ mid :: post) <;> simp [hf] at h2 ⊢

private theorem os_extract?_loanShr_findLoanShrInVal? :
    ∀ (C : SymValCtx) (v : SymVal) {ℓ : LLBC.Loan} {snap : SymVal},
      C.extract? v = some (.loanShr ℓ snap) → (findLoanShrInVal? ℓ v).isSome = true
  | .hole, v, _, _, h => by
    simp only [SymValCtx.extract?_hole, Option.some.injEq] at h; subst h; rw [findLoanShrInVal?.eq_def]; simp
  | .box C, v, _, _, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    rw [findLoanShrInVal?.eq_def]; simp only [Option.isSome_map]
    exact os_extract?_loanShr_findLoanShrInVal? C _ h
  | .borrowMut _ C, v, _, _, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    rw [findLoanShrInVal?.eq_def]; simp only [Option.isSome_map]
    exact os_extract?_loanShr_findLoanShrInVal? C _ h
  | .loanShr _ C, v, ℓ, _, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    rename_i ℓ₀ _
    split at h <;> try contradiction
    rw [findLoanShrInVal?.eq_def]; dsimp only
    cases hb : (ℓ₀ == ℓ)
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_map]
      exact os_extract?_loanShr_findLoanShrInVal? C _ h
    · simp
  | .tuple pre C post, v, ℓ, _, h => by
    cases v <;> simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h <;> try contradiction
    rcases h with ⟨mid, rfl, hm⟩
    rw [findLoanShrInVal?.eq_def]; simp only [Option.isSome_map]
    exact os_findLoanShrInList?_isSome pre post mid ℓ (os_extract?_loanShr_findLoanShrInVal? C mid hm)
  | .variant _ _ _ pre C post, v, ℓ, _, h | .array _ pre C post, v, ℓ, _, h | .slice _ pre C post, v, ℓ, _, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid, rfl, hm⟩
    rw [findLoanShrInVal?.eq_def]; simp only [Option.isSome_map]
    exact os_findLoanShrInList?_isSome pre post mid ℓ (os_extract?_loanShr_findLoanShrInVal? C mid hm)

theorem os_findLoanShr?_abs_preserve {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons)
    (hua₂ : Ω₂.AllUniqueAbs) (huniq₂ : Ω₂.UniqueLoanDefs)
    {ℓ : LLBC.Loan} {aid : AbsId} {idx : Nat} {C : SymValCtx} {snap : SymVal}
    (hf : findLoanShr? Ω₁ ℓ = some (.absHole aid idx C))
    (hex₂ : ∃ A₂ ∈ Ω₂.abs, ∃ (idx₂ : Nat) (C₂ : SymValCtx),
      (A₂.entries[idx₂]?.bind (fun (e : AbsProjEntry) => e.val?.bind C₂.extract?)) = some (.loanShr ℓ snap)) :
    ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
      t'.read? Ω₂ = some (.loanShr ℓ snap) := by
  have hmem_findSome : ∀ {α β : Type _} {xs : List α} {f : α → Option β} {y : β},
      xs.findSome? f = some y → ∃ x ∈ xs, f x = some y := by
    intro α β xs f y h; induction xs with | nil => simp at h | cons x xs ih =>
      simp only [List.findSome?_cons] at h; cases fx : f x with
      | some z => simp [fx] at h; subst h; exact ⟨x, .head _, fx⟩
      | none => simp [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩
  have hfindAbs_self : ∀ {Ω : SymState}, Ω.AllUniqueAbs → ∀ {A : RegionAbs}, A ∈ Ω.abs → Ω.findAbs? A.id = some A := by
    intro Ω hua A hA
    have his : (Ω.findAbs? A.id).isSome = true := by dsimp only [SymState.findAbs?]; rw [List.find?_isSome]; exact ⟨A, hA, by simp⟩
    obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp his; exact hua.eq_of_findAbs? hB hA rfl ▸ hB
  obtain ⟨A₂, hA₂, idx₂, C₂, hread₂⟩ := hex₂; have hfa₂_self := hfindAbs_self hua₂ hA₂
  have hr_orig₂ : (SymReadTarget.absHole A₂.id idx₂ C₂).read? Ω₂ = some (.loanShr ℓ snap) := by
    simp only [SymReadTarget.read?, hfa₂_self]; cases h : A₂.entries[idx₂]? <;> simp_all
  dsimp only [findLoanShr?] at hf ⊢; simp only [hloc, hanon] at hf ⊢
  have hgetL : ∀ x, Ω₁.getLocal? x = Ω₂.getLocal? x := fun x => by simp [SymState.getLocal?, hloc]
  have hgetA : ∀ u, Ω₁.getAnon? u = Ω₂.getAnon? u := fun u => by simp [SymState.getAnon?, hanon]
  simp only [hgetL, hgetA] at hf
  split at hf
  · rename_i t₁ hL; obtain ⟨⟨x, _⟩, _, hfx⟩ := hmem_findSome hL
    cases hgx : Ω₂.getLocal? x <;> rw [hgx] at hfx <;> try contradiction
    rename_i s; cases s <;> dsimp only at hfx <;> try contradiction
    simp only [Option.map_eq_some_iff] at hfx; rcases hfx with ⟨_, _, rfl⟩; cases hf
  · split at hf
    · rename_i t₂ hAn; obtain ⟨⟨u, _⟩, _, hfu⟩ := hmem_findSome hAn
      cases hgu : Ω₂.getAnon? u <;> rw [hgu] at hfu <;> try contradiction
      simp only [Option.map_eq_some_iff] at hfu; rcases hfu with ⟨_, _, rfl⟩; cases hf
    · rename_i _ hL_n _ hAn_n; try rw [hL_n, hAn_n]
      split
      · rename_i t₃ hAb₂; obtain ⟨B', _, hB'_eq⟩ := hmem_findSome hAb₂
        have ht₃_hole : t₃.isHoleTarget = true := by
          cases hfa' : Ω₂.findAbs? B'.id with
          | none => simp [hfa'] at hB'_eq
          | some _ => simp only [hfa', Option.map_eq_some_iff] at hB'_eq; rcases hB'_eq with ⟨⟨_, _⟩, _, rfl⟩; rfl
        have hfin₂ : findLoanShr? Ω₂ ℓ = some t₃ := by dsimp only [findLoanShr?]; simp only [hL_n, hAn_n, hAb₂]
        obtain ⟨snap', hr'⟩ : ∃ snap', t₃.read? Ω₂ = some (.loanShr ℓ snap') := by
          rcases findLoanShr?_sound hfin₂ with ⟨_, s, hrs⟩ | ⟨_, _, heq⟩
          · exact ⟨s, hrs⟩
          · rw [heq] at ht₃_hole; cases ht₃_hole
        cases t₃ with
        | absHole aid' idx' C' => exact ⟨.absHole aid' idx' C', rfl, rfl, (os_absHole_unique_snap huniq₂ hr' hr_orig₂) ▸ hr'⟩
        | symHole _ | staticLoan _ _ _ | global _ _ =>
          cases hfa' : Ω₂.findAbs? B'.id with
          | none => simp [hfa'] at hB'_eq
          | some _ => simp only [hfa', Option.map_eq_some_iff] at hB'_eq; rcases hB'_eq with ⟨⟨_, _⟩, _, hmk⟩; cases hmk
      · rename_i heq₃; exfalso
        have hnone_sub := List.findSome?_eq_none_iff.mp heq₃ A₂ hA₂; rw [hfa₂_self] at hnone_sub
        simp only [Option.map_eq_none_iff] at hnone_sub; clear hr_orig₂
        generalize A₂.entries = es at hnone_sub hread₂; generalize (0 : Nat) = k₀ at hnone_sub
        induction es generalizing k₀ idx₂ with
        | nil => cases idx₂ <;> simp at hread₂
        | cons e es ih =>
          cases idx₂ with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.bind_some, Option.bind_eq_some_iff] at hread₂; rcases hread₂ with ⟨v, hv, hex⟩
            have his := os_extract?_loanShr_findLoanShrInVal? C₂ v hex; conv at hnone_sub => lhs; whnf
            rw [hv, Option.bind_some] at hnone_sub; cases hfv : findLoanShrInVal? ℓ v <;> simp [hfv] at his hnone_sub
          | succ j =>
            simp only [List.getElem?_cons_succ] at hread₂; conv at hnone_sub => lhs; whnf
            cases hv : e.val? with
            | none => rw [hv, Option.bind_none] at hnone_sub; exact ih (k₀ := k₀ + 1) (idx₂ := j) hread₂ hnone_sub
            | some v =>
              rw [hv, Option.bind_some] at hnone_sub
              cases hfv : findLoanShrInVal? ℓ v with
              | none => exact ih (k₀ := k₀ + 1) (idx₂ := j) hread₂ (by simpa [hfv] using hnone_sub)
              | some _ => simp [hfv] at hnone_sub

private theorem os_findLoanShr?_abs_perm {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hperm : Ω₁.abs.Perm Ω₂.abs)
    (hua₂ : Ω₂.AllUniqueAbs) (huniq₂ : Ω₂.UniqueLoanDefs) {ℓ aid idx C snap}
    (hf : findLoanShr? Ω₁ ℓ = some (.absHole aid idx C))
    (hr : (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap)) :
    ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ snap) := by
  simp only [SymReadTarget.read?] at hr
  cases hfa₁ : Ω₁.findAbs? aid with | none => simp [hfa₁] at hr | some A₁ =>
    simp only [hfa₁] at hr
    exact os_findLoanShr?_abs_preserve hloc hanon hua₂ huniq₂ hf
      ⟨A₁, hperm.subset (List.mem_of_find?_eq_some hfa₁), idx, C, by cases h : A₁.entries[idx]? <;> simp_all⟩

mutual
  private theorem os_symBInnerCoherent_congr_loc_an_stat_guarded {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
      (keep : LLBC.Loan → Prop)
      (habs_shr : ∀ ℓ aid idx C snap, keep ℓ →
        findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
        (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ snap))
      (hkeep_Ω : ∀ (t : SymReadTarget) (ℓ' : LLBC.Loan) (snap : SymVal) (ℓ : LLBC.Loan),
        t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ' snap) → snap.containsBorrowShrRes ℓ = true → keep ℓ)
      (hvals : Γ₁ = Γ₂) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        SymBInnerCoherent opaqueAdts ctx sglob Ω₁ Γ₁ snap v_sym τ →
        (∀ ℓ, snap.containsBorrowShrRes ℓ = true → keep ℓ) →
        SymBInnerCoherent opaqueAdts ctx sglob Ω₂ Γ₂ snap v_sym τ
    | .none, _, _, _, _ => by rw [SymBInnerCoherent.eq_def]; trivial
    | .shr v_in _ sub _ _ _, _, τ, hc, hk => by
      rw [SymBInnerCoherent.eq_def] at hc ⊢; dsimp only at hc ⊢
      generalize ovsStripPatternsCore τ = τ_s at hc ⊢
      cases τ_s with
      | ref _ innerTy kd =>
        cases kd with
        | Mut => trivial
        | Shared =>
          dsimp only at hc ⊢
          refine ⟨let ⟨a_in, hev⟩ := hc.1; ⟨a_in, os_evalSymVal_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals hev
            fun ℓ h => hk ℓ (by rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; simp [h])⟩,
            os_symBInnerCoherent_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals sub v_in innerTy hc.2
              (fun ℓ h => hk ℓ (by rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; simp [h]))⟩
      | _ => trivial
    | .fields ss, v_sym, τ, hc, hk => by
      have hk_ss : ∀ s ∈ ss, ∀ ℓ, s.containsBorrowShrRes ℓ = true → keep ℓ := fun s hs ℓ h =>
        hk ℓ (by rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; exact List.any_eq_true.mpr ⟨⟨s, hs⟩, List.mem_attach _ _, h⟩)
      rw [SymBInnerCoherent.eq_def] at hc ⊢; dsimp only at hc ⊢
      cases v_sym with
      | tuple fs =>
        cases hs : ovsStripPatternsCore τ with
        | tuple τs =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hlen : (ss.length == fs.length && fs.length == τs.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hlen, ↓reduceIte] at hc ⊢
            exact os_symBInnerCoherentList_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals ss fs τs hc hk_ss
        | adt id rs ts cs trs =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hst : structFieldSymTys? krate id rs ts cs trs with
          | none => trivial
          | some fTys =>
            rw [hst] at hc; dsimp only at hc ⊢
            cases hlen : (ss.length == fs.length && fs.length == fTys.length)
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · simp only [hlen, ↓reduceIte] at hc ⊢
              exact os_symBInnerCoherentList_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals ss fs fTys hc hk_ss
        | _ => trivial
      | variant tyId vid disc fs =>
        cases hs : ovsStripPatternsCore τ with
        | adt tyId' rs ts cs trs =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hty : (tyId == tyId')
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hty, ↓reduceIte] at hc ⊢
            cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
            | none => trivial
            | some vTys =>
              rw [hen] at hc; dsimp only at hc ⊢
              cases hlen : (ss.length == fs.length && fs.length == vTys.length)
              · simp only [Bool.false_eq_true, ↓reduceIte]
              · simp only [hlen, ↓reduceIte] at hc ⊢
                exact os_symBInnerCoherentList_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals ss fs vTys hc hk_ss
        | _ => trivial
      | array _ es =>
        cases hs : ovsStripPatternsCore τ with
        | array elemTy' _ =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hlen : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hlen, ↓reduceIte] at hc ⊢
            exact os_symBInnerCoherentList_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals ss es _ hc hk_ss
        | _ => trivial
      | slice _ es =>
        cases hs : ovsStripPatternsCore τ with
        | slice elemTy' =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hlen : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hlen, ↓reduceIte] at hc ⊢
            exact os_symBInnerCoherentList_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals ss es _ hc hk_ss
        | array elemTy' _ =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hlen : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hlen, ↓reduceIte] at hc ⊢
            exact os_symBInnerCoherentList_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals ss es _ hc hk_ss
        | _ => trivial
      | box inner =>
        cases hs : ovsStripPatternsCore τ with
        | box innerTy =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases h1 : ss with
          | nil => trivial
          | cons s ss' =>
            cases h2 : ss' with
            | nil =>
              have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
              rw [h1, h2] at hc; dsimp only at hc ⊢
              exact os_symBInnerCoherent_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals s inner innerTy hc
                (hk_ss s (by subst h2 h1; exact .head _))
            | cons _ _ => trivial
        | _ => trivial
      | borrowMut _ inner =>
        cases hs : ovsStripPatternsCore τ with
        | ref _ innerTy k =>
          rw [hs] at hc
          cases k with
          | Shared => trivial
          | Mut =>
            dsimp only at hc ⊢
            cases h1 : ss with
            | nil => trivial
            | cons s ss' =>
              cases h2 : ss' with
              | nil =>
                have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
                rw [h1, h2] at hc; dsimp only at hc ⊢
                exact os_symBInnerCoherent_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals s inner innerTy hc
                  (hk_ss s (by subst h2 h1; exact .head _))
              | cons _ _ => trivial
        | _ => trivial
      | _ => cases ovsStripPatternsCore τ <;> exact True.intro
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem os_symBInnerCoherentList_congr_loc_an_stat_guarded {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
      (keep : LLBC.Loan → Prop)
      (habs_shr : ∀ ℓ aid idx C snap, keep ℓ →
        findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
        (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ snap))
      (hkeep_Ω : ∀ (t : SymReadTarget) (ℓ' : LLBC.Loan) (snap : SymVal) (ℓ : LLBC.Loan),
        t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ' snap) → snap.containsBorrowShrRes ℓ = true → keep ℓ)
      (hvals : Γ₁ = Γ₂) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        SymBInnerCoherentList opaqueAdts ctx sglob Ω₁ Γ₁ ss fs τs →
        (∀ s ∈ ss, ∀ ℓ, s.containsBorrowShrRes ℓ = true → keep ℓ) →
        SymBInnerCoherentList opaqueAdts ctx sglob Ω₂ Γ₂ ss fs τs
    | [], [], [], _, _ => by rw [SymBInnerCoherentList.eq_def]; trivial
    | s :: ss, f :: fs, t :: ts, hc, hk => by
      rw [SymBInnerCoherentList.eq_def] at hc ⊢
      exact ⟨os_symBInnerCoherent_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals s f t hc.1 (hk s (.head _)),
       os_symBInnerCoherentList_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals ss fs ts hc.2 (fun z hz => hk z (.tail _ hz))⟩
    | [], _ :: _, _, _, _ | [], [], _ :: _, _, _ | _ :: _, [], _, _, _ | _ :: _, _ :: _, [], _, _ => by
      rw [SymBInnerCoherentList.eq_def]; trivial
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem os_symEnvCoherence_congr_loc_an_stat_ne {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {env₁ env₂ : SymExecEnv ctx}
    {vals_symB : SymValEnv ctx} {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (ℓ_drop : LLBC.Loan)
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (hnoBor : ¬ Ω₁.containsBorrowShrRes ℓ_drop)
    (hsb_sub : ∀ σ, Ω₂.containsSymB σ → Ω₁.containsSymB σ)
    (hsb_ty_sub : ∀ σ τ', SymStateContainsEnvSymBTy Ω₂ σ τ' → SymStateContainsEnvSymBTy Ω₁ σ τ')
    (hsym_ty_sub : ∀ σ τ', SymStateContainsEnvSymTy Ω₂ σ τ' → SymStateContainsEnvSymTy Ω₁ σ τ')
    (habs_shr_sub : ∀ ℓ ty_b A, A ∈ Ω₂.abs →
      ((.borrowShr ℓ ty_b ∈ A.entries) ∨
       (∃ ℓ' v, .loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
       (∃ ℓ' v, .borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)) →
      ∃ A' ∈ Ω₁.abs,
        (.borrowShr ℓ ty_b ∈ A'.entries) ∨
        (∃ ℓ' v, .loanShr ℓ' v ∈ A'.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
        (∃ ℓ' v, .borrowMut ℓ' v ∈ A'.entries ∧ symValContainsBorrowShrTy ℓ ty_b v))
    (hnoSymB : ∀ σ e, Ω₁.containsSymB σ → Γ_symB.get? σ = some e →
      e.valSym.containsBorrowShrRes ℓ_drop = false ∧ e.inner.containsBorrowShrRes ℓ_drop = false)
    (habs_shr : ∀ ℓ aid idx C snap, ℓ ≠ ℓ_drop →
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hvals : env₁.vals = env₂.vals)
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω₁ Γ Γ_symB S L env₁ vals_symB extShrLoans) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω₂ Γ Γ_symB S L env₂ vals_symB extShrLoans :=
  have hkeep_Ω : ∀ (t : SymReadTarget) ℓ' snap ℓ, t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ' snap) → snap.containsBorrowShrRes ℓ = true → ℓ ≠ ℓ_drop :=
    fun t _ _ ℓ ht hr hs heq => hnoBor (heq ▸ os_readTarget_loanShr_containsBorrowShrRes ht hr hs)
  have hev_ne : ∀ {v τ a}, EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env₁.vals v τ a → (∀ ℓ, v.containsBorrowShrRes ℓ = true → ℓ ≠ ℓ_drop) → EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env₂.vals v τ a :=
    os_evalSymVal_congr_loc_an_stat_guarded hloc hanon hstat (fun ℓ => ℓ ≠ ℓ_drop) habs_shr hkeep_Ω hvals
  have hstat_gh : (Ω₁.withGhostStaticLoans extShrLoans).staticLoans = (Ω₂.withGhostStaticLoans extShrLoans).staticLoans := by unfold SymState.withGhostStaticLoans; rw [hstat]
  have habs_shr_gh : ∀ ℓ aid idx C snap, ℓ ≠ ℓ_drop → findLoanShr? (Ω₁.withGhostStaticLoans extShrLoans) ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? (Ω₁.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? (Ω₂.withGhostStaticLoans extShrLoans) ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? (Ω₂.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ snap) := fun ℓ aid idx C snap hne hf hr => by
    rw [SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff _ _ _ rfl] at hf; rw [SymState.withGhostStaticLoans_readTarget_read? _ _ rfl] at hr
    obtain ⟨t', hf', ht', hr'⟩ := habs_shr ℓ aid idx C snap hne hf hr
    exact ⟨t', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff _ _ _ ht').mpr hf', ht', (SymState.withGhostStaticLoans_readTarget_read? _ _ ht').trans hr'⟩
  have hkeep_gh : ∀ (t : SymReadTarget) ℓ' snap ℓ, t.isHoleTarget = true → t.read? (Ω₁.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ' snap) →
      snap.containsBorrowShrRes ℓ = true → ℓ ≠ ℓ_drop := fun t ℓ' snap ℓ ht hr => hkeep_Ω t ℓ' snap ℓ ht ((SymState.withGhostStaticLoans_readTarget_read? Ω₁ extShrLoans ht).symm.trans hr)
  have hev_gh : ∀ {v τ a},
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω₁.withGhostStaticLoans extShrLoans) vals_symB v τ a →
      (∀ ℓ, v.containsBorrowShrRes ℓ = true → ℓ ≠ ℓ_drop) →
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω₂.withGhostStaticLoans extShrLoans) vals_symB v τ a :=
    os_evalSymVal_congr_loc_an_stat_guarded
      (by simpa [SymState.withGhostStaticLoans] using hloc)
      (by simpa [SymState.withGhostStaticLoans] using hanon)
      hstat_gh (fun ℓ => ℓ ≠ ℓ_drop) habs_shr_gh hkeep_gh rfl
  have hin_gh := os_symBInnerCoherent_congr_loc_an_stat_guarded (Ω₁ := Ω₁.withGhostStaticLoans extShrLoans) (Ω₂ := Ω₂.withGhostStaticLoans extShrLoans) hloc hanon hstat_gh (fun ℓ => ℓ ≠ ℓ_drop) habs_shr_gh hkeep_gh rfl
  have hshr_ty_res : ∀ {ℓ : LLBC.Loan} {ty : SymTy} {v : SymVal}, symValContainsBorrowShrTy ℓ ty v → v.containsBorrowShrRes ℓ = true := by
    intro ℓ ty v h; induction h <;> simp_all [SymVal.containsBorrowShrRes]; all_goals ((try simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]); exact ⟨_, ‹_›, ‹_›⟩)
  have hres_ty_res : ∀ {ℓ : LLBC.Loan} {ty : SymTy} {v : SymVal}, symValContainsBorrowResTy ℓ ty v → v.containsBorrowShrRes ℓ = true := by
    intro ℓ ty v h; induction h <;> simp_all [SymVal.containsBorrowShrRes]; all_goals ((try simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]); exact ⟨_, ‹_›, ‹_›⟩)
  { staticSigValid := fun g e hs => by simpa [SymState.getStaticLoan?, ← hstat] using hcoh.staticSigValid g e hs
    staticLoansWf := by simpa [← hstat] using hcoh.staticLoansWf
    symCoherent := fun σ τ hc => by simpa only [← hvals] using hcoh.symCoherent σ τ (hsym_ty_sub σ τ hc)
    symBCoherent := fun σ τ hc => by
      have hsb₂ := os_symStateContainsSymB_of_containsEnvSymBTy hc
      rcases hcoh.symBCoherent σ τ (hsb_ty_sub σ τ hc) with ⟨e, a_l1, heq, hget, hτ, hv, hev⟩ | ⟨el, len, e, a_sl, a_arr, heq, rfl, heq_o, hget, hsl, harr, hlen, hca, hev⟩
      · exact Or.inl ⟨e, a_l1, heq, hget, hτ, hvals ▸ hv, hev_gh hev fun ℓ hc' heq' => by rw [heq', (hnoSymB σ e (hsb_sub σ hsb₂) hget).1] at hc'; cases hc'⟩
      · exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, rfl, heq_o, hget, hvals ▸ hsl, hvals ▸ harr, hlen, hca, hev_gh hev fun ℓ hc' heq' => by rw [heq', (hnoSymB σ e (hsb_sub σ hsb₂) hget).1] at hc'; cases hc'⟩
    symBPlainSymCoherent := fun σ_b e s τ₀ hΩ => hcoh.symBPlainSymCoherent σ_b e s τ₀ (hsb_sub σ_b hΩ)
    symBInnerCoherent := fun σ_b e hΩ hget => hin_gh e.inner e.valSym e.origTy (hcoh.symBInnerCoherent σ_b e (hsb_sub σ_b hΩ) hget) fun ℓ hc heq => by rw [heq, (hnoSymB σ_b e (hsb_sub σ_b hΩ) hget).2] at hc; cases hc
    pinCoherent := fun ℓ sn H a w u ⟨h, hr⟩ hp => by
      have hr1 : h.read? Ω₁ = some (.loanShr ℓ sn) := by cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hr
      obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ sn H a w u ⟨h, hr1⟩ hp
      exact ⟨τ_s, hres, a_l1, hrel, hev_ne hev fun ℓ₀ hc => hkeep_Ω (.symHole h) ℓ sn ℓ₀ rfl hr1 hc⟩
    sglobCoherent := hcoh.sglobCoherent
    shrLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
      have hc' : (∃ x v, Ω₁.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨ (∃ u v, Ω₁.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
          (∃ A ∈ Ω₁.abs, (.borrowShr ℓ ty_b ∈ A.entries) ∨ (∃ ℓ' v, .loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨ (∃ ℓ' v, .borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)) :=
        hc.elim (fun ⟨x, v, hx, hv⟩ => Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩)
          (fun h => h.elim (fun ⟨u, v, hu, hv⟩ => Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)) (fun ⟨A, hA, hm⟩ => Or.inr (Or.inr (habs_shr_sub ℓ ty_b A hA hm))))
      rcases hcoh.shrLoanSnapEval ℓ ty_b τ hc' heq hcar with ⟨t, sn, hf, ht, hr, a, hev⟩ | hst | ⟨ty_s, a_st, hst, hng, hget, heqT, heqC⟩
      · have hne : ℓ ≠ ℓ_drop := fun heq0 => hnoBor (by
          subst heq0; rcases hc' with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hmem⟩
          · exact Or.inl ⟨x, v, hx, hshr_ty_res hv⟩
          · exact Or.inr (Or.inl ⟨u, v, hu, hshr_ty_res hv⟩)
          · rcases hmem with hbs | ⟨ℓ', v, hls, hv⟩ | ⟨ℓ', v, hbm, hv⟩
            · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hbs, by simp [AbsProjEntry.containsBorrowShrRes]⟩⟩)
            · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hls, by simp [AbsProjEntry.containsBorrowShrRes, hshr_ty_res hv]⟩⟩)
            · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hbm, by simp [AbsProjEntry.containsBorrowShrRes, hshr_ty_res hv]⟩⟩))
        obtain ⟨t', hf', ht', hr'⟩ : ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ sn) := by
          cases t with | symHole sh => exact ⟨.symHole sh, os_findLoanShr?_hole_congr hloc hanon hf, rfl, by cases sh <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr⟩ | absHole aid idx C => exact habs_shr ℓ aid idx C sn hne hf hr | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht
        exact Or.inl ⟨t', sn, hf', ht', hr', a, hev_ne hev fun ℓ₀ hc0 => hkeep_Ω t ℓ sn ℓ₀ ht hr hc0⟩
      · exact Or.inr (Or.inl hst)
      · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, ← hstat] using hst, hng, by rw [← hvals]; exact hget, heqT, heqC⟩)
    resLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
      have hc' : (∃ x v, Ω₁.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty_b v) ∨ (∃ u v, Ω₁.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty_b v) :=
        hc.elim (fun ⟨x, v, hx, hv⟩ => Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩) (fun ⟨u, v, hu, hv⟩ => Or.inr ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
      obtain ⟨t, sn, hf, ht, hr, a, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ hc' heq hcar
      have hne : ℓ ≠ ℓ_drop := fun heq0 => hnoBor (by
        subst heq0; rcases hc' with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩
        · exact Or.inl ⟨x, v, hx, hres_ty_res hv⟩
        · exact Or.inr (Or.inl ⟨u, v, hu, hres_ty_res hv⟩))
      obtain ⟨t', hf', ht', hr'⟩ : ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ sn) := by
        cases t with | symHole sh => exact ⟨.symHole sh, os_findLoanShr?_hole_congr hloc hanon hf, rfl, by cases sh <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr⟩ | absHole aid idx C => exact habs_shr ℓ aid idx C sn hne hf hr | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht
      exact ⟨t', sn, hf', ht', hr', a, hev_ne hev fun ℓ₀ hc0 => hkeep_Ω t ℓ sn ℓ₀ ht hr hc0⟩ }

theorem os_symEnvCoherence_congr_loc_an_stat {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {env₁ env₂ : SymExecEnv ctx}
    {vals_symB : SymValEnv ctx} {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (habs_sub : ∀ A ∈ Ω₂.abs, A ∈ Ω₁.abs)
    (habs_shr : ∀ ℓ aid idx C snap, findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) → (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hvals : env₁.vals = env₂.vals)
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω₁ Γ Γ_symB S L env₁ vals_symB extShrLoans) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω₂ Γ Γ_symB S L env₂ vals_symB extShrLoans :=
  have hstat_gh : (Ω₁.withGhostStaticLoans extShrLoans).staticLoans = (Ω₂.withGhostStaticLoans extShrLoans).staticLoans := by unfold SymState.withGhostStaticLoans; rw [hstat]
  have habs_shr_gh : ∀ ℓ aid idx C snap, findLoanShr? (Ω₁.withGhostStaticLoans extShrLoans) ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? (Ω₁.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? (Ω₂.withGhostStaticLoans extShrLoans) ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? (Ω₂.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ snap) := fun ℓ aid idx C snap hf hr => by
    rw [SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff _ _ _ rfl] at hf; rw [SymState.withGhostStaticLoans_readTarget_read? _ _ rfl] at hr
    obtain ⟨t', hf', ht', hr'⟩ := habs_shr ℓ aid idx C snap hf hr
    exact ⟨t', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff _ _ _ ht').mpr hf', ht', (SymState.withGhostStaticLoans_readTarget_read? _ _ ht').trans hr'⟩
  have hev_gh : ∀ {v τ a},
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω₁.withGhostStaticLoans extShrLoans) vals_symB v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω₂.withGhostStaticLoans extShrLoans) vals_symB v τ a :=
    os_evalSymVal_congr_loc_an_stat
      (by simpa [SymState.withGhostStaticLoans] using hloc)
      (by simpa [SymState.withGhostStaticLoans] using hanon)
      hstat_gh habs_shr_gh rfl
  have hin_gh := os_symBInnerCoherent_congr_loc_an_stat_guarded (Ω₁ := Ω₁.withGhostStaticLoans extShrLoans) (Ω₂ := Ω₂.withGhostStaticLoans extShrLoans) hloc hanon hstat_gh (fun _ => True) (fun ℓ aid idx C sn _ => habs_shr_gh ℓ aid idx C sn) (fun _ _ _ _ _ _ _ => trivial) rfl
  have hsb_sub : ∀ σ, Ω₂.containsSymB σ → Ω₁.containsSymB σ := fun _ h =>
    h.elim (fun ⟨x, v, hx, hv⟩ => Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩)
      (fun h => h.elim (fun ⟨u, v, hu, hv⟩ => Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)) (fun ⟨A, hA, hc⟩ => Or.inr (Or.inr ⟨A, habs_sub A hA, hc⟩)))
  { staticSigValid := fun g e hs => by simpa [SymState.getStaticLoan?, ← hstat] using hcoh.staticSigValid g e hs
    staticLoansWf := by simpa [← hstat] using hcoh.staticLoansWf
    symCoherent := fun σ τ hc => by
      have hc' : SymStateContainsEnvSymTy Ω₁ σ τ := hc.elim (fun ⟨x, v, hx, hv⟩ => Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩)
        (fun h => h.elim (fun ⟨u, v, hu, hv⟩ => Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)) (fun ⟨A, hA, sub⟩ => Or.inr (Or.inr ⟨A, habs_sub A hA, sub⟩)))
      simpa only [← hvals] using hcoh.symCoherent σ τ hc'
    symBCoherent := fun σ τ hc => by
      have hc' : SymStateContainsEnvSymBTy Ω₁ σ τ := hc.elim (fun ⟨x, v, hx, hv⟩ => Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩)
        (fun h => h.elim (fun ⟨u, v, hu, hv⟩ => Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)) (fun ⟨A, hA, sub⟩ => Or.inr (Or.inr ⟨A, habs_sub A hA, sub⟩)))
      rcases hcoh.symBCoherent σ τ hc' with ⟨e, a_l1, heq, hget, hτ, hv, hev⟩ | ⟨el, len, e, a_sl, a_arr, heq, rfl, heq_o, hget, hsl, harr, hlen, hca, hev⟩
      · exact Or.inl ⟨e, a_l1, heq, hget, hτ, hvals ▸ hv, hev_gh hev⟩
      · exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, rfl, heq_o, hget, hvals ▸ hsl, hvals ▸ harr, hlen, hca, hev_gh hev⟩
    symBPlainSymCoherent := fun σ_b e s τ₀ hΩ => hcoh.symBPlainSymCoherent σ_b e s τ₀ (hsb_sub σ_b hΩ)
    symBInnerCoherent := fun σ_b e hΩ hget => hin_gh e.inner e.valSym e.origTy (hcoh.symBInnerCoherent σ_b e (hsb_sub σ_b hΩ) hget) (fun _ _ => trivial)
    pinCoherent := fun ℓ sn H a w u ⟨h, hr⟩ hp => by
      have hr1 : h.read? Ω₁ = some (.loanShr ℓ sn) := by cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hr
      obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ sn H a w u ⟨h, hr1⟩ hp; exact ⟨τ_s, hres, a_l1, hrel, os_evalSymVal_congr_loc_an_stat hloc hanon hstat habs_shr hvals hev⟩
    sglobCoherent := hcoh.sglobCoherent
    shrLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
      have hc' : (∃ x v, Ω₁.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨ (∃ u v, Ω₁.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
          (∃ A ∈ Ω₁.abs, (.borrowShr ℓ ty_b ∈ A.entries) ∨ (∃ ℓ' v, .loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨ (∃ ℓ' v, .borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)) :=
        hc.elim (fun ⟨x, v, hx, hv⟩ => Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩)
          (fun h => h.elim (fun ⟨u, v, hu, hv⟩ => Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)) (fun ⟨A, hA, hmem⟩ => Or.inr (Or.inr ⟨A, habs_sub A hA, hmem⟩)))
      rcases hcoh.shrLoanSnapEval ℓ ty_b τ hc' heq hcar with ⟨t, sn, hf, ht, hr, a, hev⟩ | hst | ⟨ty_s, a_st, hst, hng, hget, heqT, heqC⟩
      · obtain ⟨t', hf', ht', hr'⟩ := os_findLoanShr?_hole_congr_gen hloc hanon habs_shr hf ht hr
        exact Or.inl ⟨t', sn, hf', ht', hr', a, os_evalSymVal_congr_loc_an_stat hloc hanon hstat habs_shr hvals hev⟩
      · exact Or.inr (Or.inl hst)
      · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, ← hstat] using hst, hng, by rw [← hvals]; exact hget, heqT, heqC⟩)
    resLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
      have hc' : (∃ x v, Ω₁.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty_b v) ∨ (∃ u v, Ω₁.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty_b v) :=
        hc.elim (fun ⟨x, v, hx, hv⟩ => Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩) (fun ⟨u, v, hu, hv⟩ => Or.inr ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
      obtain ⟨t, sn, hf, ht, hr, a, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ hc' heq hcar
      obtain ⟨t', hf', ht', hr'⟩ := os_findLoanShr?_hole_congr_gen hloc hanon habs_shr hf ht hr
      exact ⟨t', sn, hf', ht', hr', a, os_evalSymVal_congr_loc_an_stat hloc hanon hstat habs_shr hvals hev⟩ }

/-- Abstraction-list permutation (`Ω₁.abs.Perm Ω₂.abs`) transport for `CharonStateInterpBody` with 9-field `{extPin}`. -/
theorem CharonStateInterpBody_absPerm_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω₁ Ω₂ : SymState} (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω₁ env_exec)
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons)
    (hstat : Ω₁.staticLoans = Ω₂.staticLoans) (hperm : Ω₁.abs.Perm Ω₂.abs)
    (hwf₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin :
      extPin Ω₁ wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω₂ wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    CharonStateInterpBody sc γt γf fr Ω₁ env_exec wit extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω₂ env_exec,
        ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
          wit'.S = wit.S ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
          wit'.U = wit.U ∧ wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧
          wit'.F_abs = wit.F_abs ∧ wit'.F_abs_free = wit.F_abs_free ∧ wit'.Γ_symB_free = wit.Γ_symB_free ∧
          wit'.slotRes = wit.slotRes ∧ wit'.loanTy? = wit.loanTy? ∧ wit'.extShrRetired = wit.extShrRetired ∧
          wit'.callShrBag ≍ wit.callShrBag ∧ wit'.extShrLoans = wit.extShrLoans⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω₂ env_exec wit' extPin := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf₁, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ snap) := fun ℓ aid idx C snap hf hr =>
    os_findLoanShr?_abs_perm hloc hanon hperm hwf₂.partialWF.allUniqueAbs hwf₂.partialWF.uniqueLoanDefs hf hr
  have hcoh₂ := os_symEnvCoherence_congr_loc_an_stat hloc hanon hstat hperm.symm.subset habs_shr rfl hcoh
  have hloc_an : ∀ (h : SymHole) w, h.read? Ω₂ = some w ↔ h.read? Ω₁ = some w := fun h w => by
    cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, hanon]
  have hcb_sub : ∀ ℓ, Ω₂.containsBorrowMut ℓ → Ω₁.containsBorrowMut ℓ := fun ℓ hc =>
    hc.elim (fun ⟨x, v, hx, hv⟩ => Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩)
      (fun h => h.elim (fun ⟨u, v, hu, hv⟩ => Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩))
        (fun ⟨A, hA, ha⟩ => Or.inr (Or.inr ⟨A, hperm.symm.subset hA, ha⟩)))
  have hinj₂ : ExtRootLoanMapInj sc.ext Ω₂ sc.sglob wit.L :=
    hinj.mono (fun _ _ _ h => by simpa [SymState.getStaticLoan?, hstat] using h)
      (fun _ hr => hr.elim (fun ⟨h, s, hr⟩ => Or.inl ⟨h, s, (hloc_an h _).mp hr⟩)
        (fun h => h.elim (fun hst => Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hstat] using hst)))
          (fun h => h.elim (fun ⟨h, t, hr⟩ => Or.inr (Or.inr (Or.inl ⟨h, t, (hloc_an h _).mp hr⟩)))
            (fun ⟨hm, hcb⟩ => Or.inr (Or.inr (Or.inr ⟨hm, hcb_sub _ hcb⟩))))))
      (fun _ hns => hns.elim (fun ⟨h, s, hr⟩ => Or.inl ⟨h, s, (hloc_an h _).mp hr⟩)
        (fun h => h.elim (fun ⟨h, t, hr⟩ => Or.inr (Or.inl ⟨h, t, (hloc_an h _).mp hr⟩))
          (fun ⟨hm, hcb⟩ => Or.inr (Or.inr ⟨hm, hcb_sub _ hcb⟩))))
      (fun _ ⟨h, s, hr⟩ => ⟨h, s, (hloc_an h _).mp hr⟩)
      (fun _ ⟨A, hA, sn, hs⟩ => ⟨A, hperm.symm.subset hA, sn, hs⟩)
  have hsum_eq : ∀ o L₀ ℓ_p,
      stateShrFracSumPhys o sc.env.krate Ω₂ wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms =
      stateShrFracSumPhys o sc.env.krate Ω₁ wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms :=
    fun o L₀ ℓ_p => by unfold stateShrFracSumPhys; rw [hloc, hanon, (os_rat_perm_sum_eq (hperm.map _)).symm]
  have hres_eq : ∀ o L₀ ℓ_p,
      stateResOnlyFracSum o Ω₂ L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p =
      stateResOnlyFracSum o Ω₁ L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p :=
    fun o L₀ ℓ_p => by unfold stateResOnlyFracSum; rw [hloc, hanon, (os_rat_perm_sum_eq (hperm.map _)).symm]
  have habs_hd : ∀ {head : AbsProjEntry → Prop} {ℓ₀},
      AbsHeadShadowsBorrowShr Ω₁ head ℓ₀ → AbsHeadShadowsBorrowShr Ω₂ head ℓ₀ :=
    AbsHeadShadowsBorrowShr.map_abs fun B hB =>
      ⟨B, hperm.subset hB, fun e he hh => ⟨e, he, hh⟩, fun _ sn hls => ⟨sn, hls⟩, fun _ e he hm => ⟨e, he, hm⟩⟩
  have hsh_tr : ∀ ℓ_r ℓ_p,
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω₁ wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω₂ wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms :=
    fun ℓ_r ℓ_p ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩ =>
    ⟨⟨fun x v hx => (hl x v (by simpa [SymState.getLocal?, hloc] using hx)).imp id habs_hd,
      fun u v hu => (ha u v (by simpa [SymState.getAnon?, hanon] using hu)).imp id habs_hd,
      fun A hA => (hab A (hperm.symm.subset hA)).imp id habs_hd,
      hcp.imp id habs_hd⟩,
     ⟨fun ℓ_v hne hL => by
        rw [show stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω₂ wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms =
          stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω₁ wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms from hsum_eq _ id ℓ_v]
        exact (hs ℓ_v hne hL).imp id habs_hd,
      fun ℓ_v hne hL => by rw [hres_eq _ id ℓ_v]; exact hr ℓ_v hne hL⟩⟩
  obtain ⟨ledger', hLed, hsn_led, hled_entries⟩ := os_localLedger_transport_full wit.ledger
    (fun e _ =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap
        ownSnapRel := e.ownSnapRel
        hosted := let ⟨h, hr⟩ := e.hosted; ⟨h, by cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr⟩
        hL := e.hL, hS := e.hS, hsnap_noLoans := e.hsnap_noLoans, hsnap_noBdp := e.hsnap_noBdp, howns_noBor := e.howns_noBor
        hsum := by rw [hsum_eq]; exact e.hsum
        hshadow := hsh_tr e.ℓ_root e.ℓ_phys e.hshadow, unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac })
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ ⟨h, sn, hr⟩ => ⟨h, sn, by cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hr⟩)
  obtain ⟨absLedger', hAbsLed, habs_entries⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω₂)
    (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs)
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms) (cancelledSym₂ := wit.callShrBag.cancelledFracSym)
    (fun _ ⟨A, hA, sn, hs⟩ => ⟨A, hperm.symm.subset hA, sn, hs⟩)
    (fun e _ => e.hL) (fun e _ => e.hS)
    (fun e _ _ => let ⟨A, hA, hid, sn, hs⟩ := e.hosted; ⟨A, hperm.subset hA, hid, sn, hs⟩)
    (fun e _ A hA hid hc q hlk => e.hq_tot A (hperm.symm.subset hA) hid hc q hlk)
    (fun e _ => congrArg (· + _) (hsum_eq _ id e.ℓ_root))
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω₂.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => by dsimp only [SymState.crateStaticView]; rw [← hstat]; exact wit.statRes.inView x hx
      covers := fun ℓ τ hs => by dsimp only [SymState.crateStaticView] at hs; rw [← hstat] at hs; exact wit.statRes.covers ℓ τ hs }
  obtain ⟨dynStatRes', hDyn⟩ := wit.dynStatRes.transport_congr
    (L₂ := wit.L) (vals₂ := env_exec.vals) (Ω₂ := Ω₂)
    (fun ℓ symTy hst _ => by simpa [SymState.getStaticLoan?, hstat] using hst)
    (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => e.hstat) wit.dynStatRes.statUniq
  let wit' : CharonStateWit sc γt Ω₂ env_exec :=
    { wit with ledger := ledger', absLedger := absLedger', statRes := statRes', dynStatRes := dynStatRes' }
  have hwire₂ : CharonWireCoherent Ω₂ env_exec.innerOrigin wit.ectx := hwire.perm hperm
  have hsb₂ : ∀ σ, Ω₂.containsSymB σ → Ω₁.containsSymB σ := fun σ hσ =>
    hσ.elim (fun ⟨x, v, hx, hv⟩ => Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩)
      (fun h => h.elim (fun ⟨u, v, hu, hv⟩ => Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩))
        (fun ⟨A, hA, hc⟩ => Or.inr (Or.inr ⟨A, hperm.symm.subset hA, hc⟩)))
  have hpin_all₂ : AllShrRefLoansPinned Ω₂ wit.Γ_symB wit.S wit.L (ledger'.entries.map (·.snap)) wit.complSyms :=
    ⟨fun x v hx => hpin_all.1 x v (by simpa [SymState.getLocal?, hloc] using hx),
     fun u v hu => hpin_all.2.1 u v (by simpa [SymState.getAnon?, hanon] using hu),
     fun A hA => hpin_all.2.2.1 A (hperm.symm.subset hA),
     fun σ e hc => hpin_all.2.2.2.1 σ e (hc.imp_left (hsb₂ σ)),
     hsn_led ▸ hpin_all.2.2.2.2⟩
  have hloans₂ : ∀ ℓ ∈ Ω₂.allLoans, ℓ ∈ Ω₁.allLoans := fun ℓ hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hst | ⟨A, hA, hc⟩
    · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
    · exact Or.inr (Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hstat] using hst)))
    · exact Or.inr (Or.inr (Or.inr ⟨A, hperm.symm.subset hA, hc⟩))
  have huns₂ : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω₂ := by
    have hmut₂ : ∀ ℓ ty, hasLoanMutAt Ω₂ ℓ ty → hasLoanMutAt Ω₁ ℓ ty := fun ℓ ty hm => by
      rcases hm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
      · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
      · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
      · exact Or.inr (Or.inr ⟨A, hperm.symm.subset hA, e, he, hsub⟩)
    exact ⟨fun ℓ e₁ e₂ len ⟨hact_m, ℓ_arr', e_arr, len_arr, hm_arr, heqL⟩ =>
        huns.1 ℓ e₁ e₂ len ⟨hloans₂ ℓ hact_m, ℓ_arr', e_arr, len_arr, hmut₂ _ _ hm_arr, heqL⟩,
      fun ℓ₀ e₀ len₀ hm₀ hU A hA => huns.2.1 ℓ₀ e₀ len₀ (hmut₂ _ _ hm₀) hU A (hperm.symm.subset hA),
      fun ℓ e₀ len₀ n hm₀ => huns.2.2.1 ℓ e₀ len₀ n (hmut₂ _ _ hm₀),
      fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 => huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ (hmut₂ _ _ h1) (hmut₂ _ _ h2)⟩
  have hsbLeaf₂ : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω₂ wit.Γ wit.Γ_symB wit.vals_symB env_exec :=
    ⟨fun s hs => hsbLeaf.1 s (by
        rw [mem_allSyms_iff_containsSym] at hs ⊢
        exact hs.elim (fun ⟨x, v, hx, hv⟩ => Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩)
          (fun h => h.elim (fun ⟨u, v, hu, hv⟩ => Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩))
            (fun ⟨A, hA, hc⟩ => Or.inr (Or.inr ⟨A, hperm.symm.subset hA, hc⟩)))),
     fun ℓ ty hst => hsbLeaf.2.1 ℓ ty (by simpa [SymState.getStaticLoan?, hstat] using hst),
     fun σ e hσ => hsbLeaf.2.2 σ e (hsb₂ σ hσ)⟩
  have hqret₂ : ∀ e' ∈ ledger'.entries, e'.q_ret.isSome = true := fun e' he' => by
    obtain ⟨e, he, rfl⟩ := hled_entries e' he'; exact hqret e he
  have hlocSide₂ : wit.localShrSide.Covers ledger' (some wit.callShrBag.addrPins) :=
    LocalShrSidecar.Covers.transport_ledger hlocSide fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hled_entries e' he'; exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have habsSide₂ : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) :=
    AbsShrSidecar.Covers.of_addrPins (fun p' hp' => by
      simp only [List.mem_map] at hp'; rcases hp' with ⟨e', he', rfl⟩
      obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_entries e' he'
      obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide.lookup (List.mem_map_of_mem he)
      exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩) habsSide.2
  have hfAbsFree₂ : CallShrWandsBag.fAbsFreeCoherent Ω₂ wit.F_abs wit.F_abs_free wit.callShrBag :=
    ⟨fun w hw p hp hnc => let ⟨A, hA, hid, ty, he⟩ := hfAbsFree.1 w hw p hp hnc; ⟨A, hperm.subset hA, hid, ty, he⟩,
     ⟨hfAbsFree.2.1.1, fun r hr =>
       let ⟨hnc, hsm⟩ := hfAbsFree.2.1.2 r hr
       ⟨fun hc => hnc ((mem_allLoans_iff_containsLoan Ω₁ _).mp (hloans₂ _ ((mem_allLoans_iff_containsLoan Ω₂ _).mpr hc))), hsm⟩⟩,
     fun A hA => hfAbsFree.2.2.1 A (hperm.symm.subset hA),
     by
       have haux : ∀ ws : List (CallShrRegionWand T GF Eff pc wit.S wit.L γt),
           CallShrWandsBag.WandListWf Ω₁ ws wit.callShrBag.relays →
           CallShrWandsBag.WandListWf Ω₂ ws wit.callShrBag.relays := by
         intro ws; induction ws with | nil => intro _; trivial | cons w ws ih =>
           intro hw
           refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun p hp hqc => ?_,
             hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, fun p hp hnc => ?_, ih hw.2.2.2.2.2.2.2.2⟩
           · obtain ⟨hor, haid⟩ := hw.2.2.2.2.1 p hp hqc
             exact ⟨hor.elim (fun ⟨A, hA, hid, sn, hsn⟩ => Or.inl ⟨A, hperm.subset hA, hid, sn, hsn⟩) Or.inr, haid⟩
           · exact (hw.2.2.2.2.2.2.2.1 p hp hnc).elim
               (fun ⟨A, hA, hid, sn, hsn⟩ => Or.inl ⟨A, hperm.subset hA, hid, sn, hsn⟩) Or.inr
       exact haux wit.callShrBag.wands hfAbsFree.2.2.2⟩
  iexists wit'; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .rfl, rfl⟩
  isplitr; · ipureintro; exact hwf₂
  isplitr; · ipureintro; exact hcoh₂
  isplitr; · ipureintro; exact hinj₂
  isplitr; · ipureintro; exact ⟨hwire₂, hpin_all₂, huns₂, hsbLeaf₂, hqret₂, hlocSide₂, habsSide₂, hsymBFree, hfAbsFree₂,
    { slotResWitSome := hp6.slotResWitSome
      ledgerPolyCompat := fun e' he' => by obtain ⟨e, he, rfl⟩ := hled_entries e' he'; exact hp6.ledgerPolyCompat e he
      absShrAligned := fun A hA => hp6.absShrAligned A (hperm.symm.subset hA)
      endableFlatMut := fun A hA => hp6.endableFlatMut A (hperm.symm.subset hA)
      opaqueBagCoh := ⟨hp6.opaqueBagCoh.1, fun e he =>
        let ⟨hid, ⟨h, hr⟩, huniq⟩ := hp6.opaqueBagCoh.2 e he
        ⟨hid, ⟨h, (hloc_an h _).mpr hr⟩, fun h' τ' hr' => huniq h' τ' ((hloc_an h' _).mp hr')⟩⟩ },
    hExtPin hextPin⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · unfold OwnLocalSlots; rw [← hloc]; iexact Hloc
  isplitl [Han]; · unfold OwnAnonSlots; rw [← hanon]; iexact Han
  isplitl [Hpoly]; · rw [OwnAnonPolyVals_absPerm sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon hanon]; iexact Hpoly
  isplitl [HanonMut]
  · iapply (os_anonMutPayloads_congr_general sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin wit.placePin wit.anonApp? wit.llbcAnon
      hloc hanon hstat habs_shr (fun _ _ _ => rfl) rfl fun _ _ _ _ _ _ => rfl)
    iexact HanonMut
  isplitr; · iapply (os_boxDerefPtrCoherence_congr_loc_an sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon hloc hanon); iexact Hbdp
  isplitl [Hdag]; · iapply (InterpAbsDag_absPerm hloc hanon hstat hperm); iexact Hdag
  isplitl [HshrDag]; · iapply (InterpAbsShrDagEager_absPerm hperm); iexact HshrDag
  isplitl [Hbag]; · dsimp only [wit']; iexact Hbag
  isplitl [Hled]; · iapply hLed; iexact Hled
  isplitl [HabsLed]; · iapply hAbsLed; iexact HabsLed
  isplitl [Hstat]; · have hst_inv : wit.statRes.inv = statRes'.inv := rfl; rw [← hst_inv]; iexact Hstat
  isplitl [Hdyn]; · iapply hDyn; iexact Hdyn
  iframe Hcomp Hlb Hret

theorem CharonStateInterpBody_absPerm
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω₁ Ω₂ : SymState} (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω₁ env_exec)
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons)
    (hstat : Ω₁.staticLoans = Ω₂.staticLoans) (hperm : Ω₁.abs.Perm Ω₂.abs)
    (hwf₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂) :
    CharonStateInterpBody sc γt γf fr Ω₁ env_exec wit ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω₂ env_exec,
        ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
          wit'.S = wit.S ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
          wit'.U = wit.U ∧ wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧
          wit'.F_abs = wit.F_abs ∧ wit'.F_abs_free = wit.F_abs_free ∧ wit'.Γ_symB_free = wit.Γ_symB_free ∧
          wit'.slotRes = wit.slotRes ∧ wit'.loanTy? = wit.loanTy? ∧ wit'.extShrRetired = wit.extShrRetired ∧
          wit'.callShrBag ≍ wit.callShrBag ∧ wit'.extShrLoans = wit.extShrLoans⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω₂ env_exec wit' :=
  CharonStateInterpBody_absPerm_withExtPin sc γt γf fr env_exec wit hloc hanon hstat hperm hwf₂
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun h => h)

theorem CharonStateInterp_absPerm_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω₁ Ω₂ : SymState} (env_exec : SymExecEnv sc.ctx)
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons)
    (hstat : Ω₁.staticLoans = Ω₂.staticLoans) (hperm : Ω₁.abs.Perm Ω₂.abs)
    (hwf₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
        (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
        (edges : List (HandoffEdge sc.ctx GF)) (ectx : EdgeResCtx sc.ctx GF)
        (F_abs : AbsId → List AbsEntryFrac) (shrReqs : AbsId → List (LLBC.Loan × Qp))
        (extShrRetired : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)),
      extPin Ω₁ L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin Ω₂ L S slotRes U edges ectx F_abs shrReqs extShrRetired) :
    CharonStateInterp sc γt γf fr Ω₁ env_exec extPin ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω₂ env_exec extPin :=
  CharonStateInterp_elim fun wit =>
    (CharonStateInterpBody_absPerm_withExtPin sc γt γf fr env_exec wit hloc hanon hstat hperm hwf₂ extPin
      (hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired)).trans
      (by iintro ⟨%wit', _, Hb⟩; iapply (CharonStateInterp_intro wit'); iexact Hb)

theorem CharonStateInterp_absPerm
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω₁ Ω₂ : SymState} (env_exec : SymExecEnv sc.ctx)
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons)
    (hstat : Ω₁.staticLoans = Ω₂.staticLoans) (hperm : Ω₁.abs.Perm Ω₂.abs)
    (hwf₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂) :
    CharonStateInterp sc γt γf fr Ω₁ env_exec ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω₂ env_exec :=
  CharonStateInterp_absPerm_withExtPin sc γt γf fr env_exec hloc hanon hstat hperm hwf₂
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ h => h)

omit [LLBCBaseGS GF] in
theorem os_unsizeReadyInv_mono {ctx : PolyTyCtx Eff krate fd}
    {slotRes : SlotResMap ctx GF} {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {Ω₁ Ω₂ : SymState}
    (hloans_sub : ∀ ℓ ∈ Ω₂.allLoans, ℓ ∈ Ω₁.allLoans)
    (hmut_sub : ∀ ℓ ty, hasLoanMutAt Ω₂ ℓ ty → hasLoanMutAt Ω₁ ℓ ty)
    (habs_sub : ∀ A' ∈ Ω₂.abs, (∀ ℓ' ty, .loanMut ℓ' ty ∈ A'.entries → ∃ A ∈ Ω₁.abs, .loanMut ℓ' ty ∈ A.entries) ∧
      (∀ ℓ' v, .borrowMut ℓ' v ∈ A'.entries → ∃ A ∈ Ω₁.abs, .borrowMut ℓ' v ∈ A.entries))
    (h : UnsizeReadyInv ctx slotRes L U Ω₁) :
    UnsizeReadyInv ctx slotRes L U Ω₂ :=
  ⟨fun ℓ e₁ e₂ len ⟨hact_m, ℓ_arr, e_arr, len_arr, hm_arr, heqL⟩ =>
      h.1 ℓ e₁ e₂ len ⟨hloans_sub ℓ hact_m, ℓ_arr, e_arr, len_arr, hmut_sub _ _ hm_arr, heqL⟩,
   fun ℓ₀ e₀ len₀ hm₀ hU A' hA' =>
     ⟨fun ℓ' ty e_sl hm_e hsl =>
       let ⟨A, hA, he⟩ := (habs_sub A' hA').1 ℓ' ty hm_e
       (h.2.1 ℓ₀ e₀ len₀ (hmut_sub _ _ hm₀) hU A hA).1 ℓ' ty e_sl he hsl,
      fun ℓ' v τ e_sl hm_e hpt hsl =>
       let ⟨A, hA, he⟩ := (habs_sub A' hA').2 ℓ' v hm_e
       (h.2.1 ℓ₀ e₀ len₀ (hmut_sub _ _ hm₀) hU A hA).2 ℓ' v τ e_sl he hpt hsl⟩,
   fun ℓ e₀ len₀ n hm₀ => h.2.2.1 ℓ e₀ len₀ n (hmut_sub _ _ hm₀),
   fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 => h.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ (hmut_sub _ _ h1) (hmut_sub _ _ h2)⟩

theorem os_allShrRefLoansPinned_mono {Ω₁ Ω₂ : SymState} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {snaps₁ snaps₂ : List SymVal} {complSyms : List SymId}
    (hloc : Ω₂.locals = Ω₁.locals) (hanon : Ω₂.anons = Ω₁.anons)
    (habs_sub : ∀ A' ∈ Ω₂.abs, ∀ e ∈ A'.entries,
      (∃ A ∈ Ω₁.abs, e ∈ A.entries) ∨
      (∀ ℓ, (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) → (S.get? (L ℓ)).isSome = true))
    (hsb_sub : ∀ σ, Ω₂.containsSymB σ → Ω₁.containsSymB σ)
    (hsn_sub : ∀ sn ∈ snaps₂, sn ∈ snaps₁ ∨
      ∀ ℓ, (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) → (S.get? (L ℓ)).isSome = true)
    (h : AllShrRefLoansPinned Ω₁ Γ_symB S L snaps₁ complSyms) :
    AllShrRefLoansPinned Ω₂ Γ_symB S L snaps₂ complSyms :=
  ⟨fun x v hx => h.1 x v (by simpa [SymState.getLocal?, hloc] using hx),
   fun u v hu => h.2.1 u v (by simpa [SymState.getAnon?, hanon] using hu),
   fun A' hA' e he ℓ hlr =>
     (habs_sub A' hA' e he).elim (fun ⟨A, hA, he0⟩ => h.2.2.1 A hA e he0 ℓ hlr) (fun hp => hp ℓ hlr),
   fun σ e hc hg => h.2.2.2.1 σ e (hc.imp_left (hsb_sub σ)) hg,
   fun sn hsn ℓ hlr => (hsn_sub sn hsn).elim (fun h0 => h.2.2.2.2 sn h0 ℓ hlr) (fun hp => hp ℓ hlr)⟩

theorem os_perm_ext_iff_nodup {α : Type _} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys :=
  (List.perm_ext_iff_of_nodup hx hy).mpr hiff

theorem os_nodup_map_of_inj {α β : Type _} {xs : List α} {f : α → β}
    (hx : xs.Nodup) (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) : (xs.map f).Nodup := by
  induction xs with | nil => exact .nil | cons x xs ih =>
    rw [List.nodup_cons] at hx; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hx.2⟩
    rcases List.mem_map.mp hm with ⟨y, hy, heq⟩; exact hx.1 (hinj y x heq ▸ hy)

omit [LLBCBaseGS GF] in
/-- Type-compatibility consequence of Phase-2 7-field `CharonWireCoherent.innerOut_backed`
    when every parent intermediary `M` on `A_pipe` has `M.canEnd = true`. -/
theorem charonWire_innerOut_ty_compat {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {innerOrigin : LLBC.Loan → LLBC.Loan} {ectx : EdgeResCtx ctx GF}
    (hwire : CharonWireCoherent Ω innerOrigin ectx)
    {outerId pipeId : AbsId} {idx : Nat} {ℓ : LLBC.Loan} {ty_in : SymTy}
    {A_pipe : RegionAbs}
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hpipe : Ω.findAbs? pipeId = some A_pipe)
    (hno_inter : ∀ M ∈ Ω.abs, M.id ∈ A_pipe.parents → M.canEnd = true)
    {r : RegionVar} {τ₀ : SymTy} (hm_out : (innerOrigin ℓ, r, τ₀) ∈ ectx.innerOut pipeId) :
    ∃ Al ∈ Ω.abs, Al.id ∈ A_pipe.parents ∧ ∃ ℓ' ty', .loanMut ℓ' ty' ∈ Al.entries ∧
      innerOrigin ℓ' = innerOrigin ℓ ∧
      ty'.giveBackSlotTy? [r] = some τ₀ ∧
      (∀ τ_s, ty_in.giveBackSlotTy? [r] = some τ_s →
        mutBorrowLoanTyCompat τ_s τ₀ = true ∨ mutBorrowLoanTyCompat τ₀ τ_s = true) := by
  dsimp only [SymLoanTarget.read?] at hloan
  cases hfa : Ω.findAbs? outerId with | none => simp [hfa] at hloan | some A_outer =>
    rw [hfa] at hloan; dsimp only at hloan
    cases hent : A_outer.entries[idx]? with | none => simp [hent] at hloan | some e_o =>
      rw [hent] at hloan; dsimp only at hloan
      cases e_o with
      | loanMut ℓ' ty' =>
        simp only [AbsProjEntry.loanVal?, Option.bind_some, SymValCtx.extract?_hole, Option.some.injEq,
          SymVal.loanMut.injEq] at hloan
        obtain ⟨hℓ, hty⟩ := hloan; subst ℓ' ty'
        have hAo_mem : A_outer ∈ Ω.abs := List.mem_of_find?_eq_some hfa
        have he_o_mem : .loanMut ℓ ty_in ∈ A_outer.entries := List.mem_of_getElem? hent
        have hAp_mem : A_pipe ∈ Ω.abs := List.mem_of_find?_eq_some hpipe
        have hAp_id : A_pipe.id = pipeId := os_findAbs?_id hpipe
        obtain ⟨_, _, hdisj⟩ := hwire.innerOut_backed A_pipe hAp_mem (innerOrigin ℓ) r τ₀ (hAp_id ▸ hm_out)
        rcases hdisj with ⟨Al, hAl, hal_par, ℓ', ty', hm_al, _, hio', hgb'⟩ | ⟨M, hM, hm_par, hc⟩
        · exact ⟨Al, hAl, hal_par, ℓ', ty', hm_al, hio', hgb', fun τ_s hgb_s =>
            hwire.loanMut_origin_ty_compat A_outer hAo_mem ℓ ty_in he_o_mem Al hAl ℓ' ty' hm_al hio'.symm r τ_s τ₀ hgb_s hgb'⟩
        · rw [hno_inter M hM hm_par] at hc; cases hc
      | _ => simp [AbsProjEntry.loanVal?] at hloan

omit [LLBCBaseGS GF] in
/-- Derive `hwire_perm` for `InterpAbsDag_splitPendingMutBorrow{,Multi}` from
    `EdgeResCtxWF` + exactness/completeness on `ectx.innerOut pipeId`. -/
theorem charonWire_hwire_perm {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} (innerOrigin : LLBC.Loan → LLBC.Loan) {ectx : EdgeResCtx ctx GF}
    (hwf_c : EdgeResCtxWF Ω ectx)
    {pipeId : AbsId} (ℓ : LLBC.Loan) (ty_in : SymTy)
    (R_reg : List RegionVar) {A_pipe : RegionAbs}
    (hpipe : Ω.findAbs? pipeId = some A_pipe)
    (hreg : R_reg.Nodup)
    (hexact_out : ∀ r ∈ R_reg, ∀ τ₀, (innerOrigin ℓ, r, τ₀) ∈ ectx.innerOut pipeId →
      ty_in.giveBackSlotTy? [r] = some τ₀)
    (hcomplete_out : ∀ r ∈ R_reg, ∀ τ_s, ty_in.giveBackSlotTy? [r] = some τ_s →
      (innerOrigin ℓ, r, τ_s) ∈ ectx.innerOut pipeId) :
    (((ectx.innerOut pipeId).filter (fun p => p.1 == innerOrigin ℓ && R_reg.contains p.2.1)).map
      (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).Perm
      (dagSplitPending_wireKeys (innerOrigin ℓ) R_reg ty_in) := by
  have hAp_mem : A_pipe ∈ Ω.abs := List.mem_of_find?_eq_some hpipe
  have hAp_id : A_pipe.id = pipeId := os_findAbs?_id hpipe
  have hnd_outW : ((ectx.outWiresOf pipeId).map Prod.fst).Nodup := by
    obtain ⟨as₁, as₂, hsp⟩ := List.append_of_mem hAp_mem
    have hnd := hwf_c.2.2.2.2.2.1
    rw [hsp, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append, hAp_id] at hnd
    exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
  have hnd_inOut_k : ((ectx.innerOut pipeId).map (fun (o, r, _) => BackSlotKey.loanInner o r)).Nodup := by
    dsimp only [EdgeResCtx.outWiresOf] at hnd_outW
    rw [List.map_append, List.map_map, Function.comp_def] at hnd_outW
    simpa [Function.comp_def] using (List.nodup_append.mp hnd_outW).1
  have hnd_lhs_k : ((((ectx.innerOut pipeId).filter (fun p => p.1 == innerOrigin ℓ && R_reg.contains p.2.1)).map
      (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).map Prod.fst).Nodup := by
    rw [List.map_map, Function.comp_def]
    exact hnd_inOut_k.sublist (List.filter_sublist.map _)
  have hnd_lhs : (((ectx.innerOut pipeId).filter (fun p => p.1 == innerOrigin ℓ && R_reg.contains p.2.1)).map
      (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).Nodup := by
    have hof : ∀ {α β : Type _} {f : α → β} {xs : List α}, (xs.map f).Nodup → xs.Nodup := by
      intro α β f xs h; induction xs with | nil => exact .nil | cons x xs ih =>
        rw [List.map_cons, List.nodup_cons] at h; rw [List.nodup_cons]
        exact ⟨fun hm => h.1 (List.mem_map_of_mem hm), ih h.2⟩
    exact hof hnd_lhs_k
  have hnd_rhs : (dagSplitPending_wireKeys (innerOrigin ℓ) R_reg ty_in).Nodup := by
    dsimp only [dagSplitPending_wireKeys]
    clear hwf_c hpipe hAp_mem hAp_id hexact_out hcomplete_out hnd_outW hnd_inOut_k hnd_lhs_k hnd_lhs
    induction R_reg with | nil => simp | cons r rs ih =>
      rw [List.nodup_cons] at hreg; simp only [List.filterMap_cons]
      cases hgb : ty_in.giveBackSlotTy? [r] with
      | none => exact ih hreg.2
      | some τ_s =>
        dsimp only [Option.map_some]; rw [List.nodup_cons]; refine ⟨fun hm => ?_, ih hreg.2⟩
        rw [List.mem_filterMap] at hm; rcases hm with ⟨r', hr', hmp⟩
        simp only [Option.map_eq_some_iff] at hmp; rcases hmp with ⟨τ', _, heq⟩
        injection heq with hk _; injection hk with _ hreq; exact hreg.1 (hreq ▸ hr')
  refine os_perm_ext_iff_nodup hnd_lhs hnd_rhs fun ⟨k, τ⟩ => ?_
  constructor
  · intro hm
    rw [List.mem_map] at hm; rcases hm with ⟨⟨o, r, τ₀⟩, hfm, heq⟩
    cases heq; rw [List.mem_filter] at hfm
    rcases hfm with ⟨hm_out, hc⟩; simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
    rcases hc with ⟨rfl, hr_reg⟩
    have hgb := hexact_out r hr_reg τ hm_out
    dsimp only [dagSplitPending_wireKeys]; rw [List.mem_filterMap]
    exact ⟨r, hr_reg, by rw [hgb]; rfl⟩
  · intro hm
    dsimp only [dagSplitPending_wireKeys] at hm; rw [List.mem_filterMap] at hm
    rcases hm with ⟨r, hr_reg, hmp⟩; simp only [Option.map_eq_some_iff] at hmp
    rcases hmp with ⟨τ_s, hgb, heq⟩; cases heq
    have hm_out := hcomplete_out r hr_reg τ hgb
    rw [List.mem_map]; refine ⟨(innerOrigin ℓ, r, τ), List.mem_filter.mpr ⟨hm_out, ?_⟩, rfl⟩
    simp [hr_reg]

section SubstAndDagCanaries

private example := @CharonStateInterp_substSymB_withExtPin
private example := @CharonStateInterp_aliasInnerLoan
private example := @CharonStateInterp_mintFreshLoan_withExtPin
private example := @CharonStateInterp_absPerm_withExtPin
private example := @os_unsizeReadyInv_mono
private example := @os_allShrRefLoansPinned_mono
private example := @charonWire_innerOut_ty_compat
private example := @charonWire_hwire_perm

end SubstAndDagCanaries

end ZeroUnfoldSubstAndSplit

end Aeneas.IrisWP
