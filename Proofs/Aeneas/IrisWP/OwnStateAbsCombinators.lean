/-
  Wave-3A `InterpAbsBackSpec` Leaf Builders, Unified `BackTreePermSpec`, & `eraseSlotTy` Retyping
  (`Aeneas.IrisWP.OwnStateAbsCombinators`, Stage B1 of Milestone `M47b`).

  Builds on `Proofs.Aeneas.IrisWP.OwnStateBackDag` (`InterpAbsBackSpec`, `InterpAbsDag`,
  `BackTreeRun`, `BackTreePlan`):
  - **Section 1 (`SlotResEraseInvar` & `eraseSlotTy` Retyping)**: `SlotResEraseInvar`,
      `SlotResEraseInvar.iff`, `SlotValMap.getTyped?_of_eqUpToErasedRegions_cast`,
      `SlotCarrierBridgeRel_of_eraseSlotTy_eq`, `SlotResEntry_of_eraseSlotTy_eq`, and
      `WireSlotBag_of_eraseSlotTy_eq`.
  - **Section 2 (Leaf Builders)**: `InterpAbsBackSpec_pure_id` / `InterpAbsBack_pure_id` and
      `InterpAbsBackSpec_of_applySlotClosureToMap` / `InterpAbsBack_of_applySlotClosureToMap`.
  - **Unified `BackTreePermSection`**: `BackTreePermSpec`, `BackTree.perm`, `BackTreePlan_perm`,
      and `BackTreeRun_perm_iff` across all 7 `BackTree` constructors.
  - **Section 3 (`InterpAbsBackSpec` Permutation & `eraseSlotTy` Retyping)**:
      `InterpAbsBackSpec_perm`, `InterpAbsBackSpec_retype_eraseSlotTy`, and
      `InterpAbsBackSpec_retype_wire`.
  - **Section 4**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.OwnStateBackDag
import Proofs.Aeneas.ITree.WeakestPreLaws

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section AbsBackCombinators

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-! ## Section 1: `SlotResEraseInvar` & `eraseSlotTy` Retyping -/

section EraseSlotTyRetype

variable {krate : Crate} {fd : FunDecl}

/-- Compatibility invariant requiring a `SlotResMap` to be invariant under `eraseSlotTy`
    along `PolyTyCtx.carrier_eq_of_eraseSlotTy_eq`. -/
def SlotResEraseInvar {ctx : PolyTyCtx Eff krate fd}
    (slotRes : SlotResMap ctx GF) : Prop :=
  ∀ (k : BackSlotKey) {τ₁ τ₂ : SymTy} (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (a₁ : ctx.carrier τ₁),
    slotRes k τ₁ a₁ ⊢@{IProp GF} slotRes k τ₂ (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem SlotResEraseInvar.iff {ctx : PolyTyCtx Eff krate fd}
    {slotRes : SlotResMap ctx GF} (hinvar : SlotResEraseInvar slotRes)
    (k : BackSlotKey) {τ₁ τ₂ : SymTy} (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (a₁ : ctx.carrier τ₁) :
    slotRes k τ₁ a₁ ⊣⊢@{IProp GF}
      slotRes k τ₂ (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) :=
  ⟨hinvar k her a₁, by
    have h2 := hinvar k her.symm (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁)
    rw [cast_cast] at h2
    simpa only [cast_eq] using h2⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem SlotValMap.getTyped?_of_eqUpToErasedRegions_cast {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) (k : BackSlotKey)
    {τ₁ τ₂ : SymTy} (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (href : (∀ e len, τ₁ ≠ .array e len) ∨ (∀ ρ inner kd, τ₂ ≠ .ref ρ inner kd))
    {a₁ : ctx.carrier τ₁} (hg : m.getTyped? k τ₁ = some a₁) :
    m.getTyped? k τ₂ = some (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) := by
  unfold SlotValMap.getTyped? at hg ⊢
  cases hm : m k with
  | none => rw [hm] at hg; cases hg
  | some p =>
    rcases p with ⟨τ', a'⟩
    rw [hm] at hg; dsimp only at hg ⊢
    by_cases h1 : τ' = τ₁
    · subst h1
      simp only [↓reduceDIte, Option.some.injEq] at hg
      subst hg
      by_cases h2 : τ' = τ₂
      · subst h2; simp
      · simp [h2, her]
    · simp only [h1, ↓reduceDIte] at hg
      by_cases he1 : τ'.eraseSlotTy = τ₁.eraseSlotTy
      · simp only [he1, ↓reduceDIte, Option.some.injEq] at hg
        subst hg
        have he2 : τ'.eraseSlotTy = τ₂.eraseSlotTy := he1.trans her
        by_cases h2 : τ' = τ₂
        · subst h2; simp [cast_cast]
        · simp [h2, he2, cast_cast]
      · simp only [he1, ↓reduceDIte] at hg
        cases τ' <;> cases τ₁ <;> try cases hg
        rename_i e₁ e_m len
        rcases href with harr | href
        · exact absurd rfl (harr e_m len)
        · dsimp only at hg
          by_cases he₂ : e₁.eraseSlotTy = e_m.eraseSlotTy
          · simp only [he₂, ↓reduceDIte] at hg
            split at hg <;> try cases hg
            rename_i hlen
            cases τ₂ with
            | array e₂ len' =>
              simp only [SymTy.eraseSlotTy, SymTy.array.injEq] at her
              obtain ⟨he_m2, rfl⟩ := her
              have he₁₂ : e₁.eraseSlotTy = e₂.eraseSlotTy := he₂.trans he_m2
              have hne_s : SymTy.slice e₁ ≠ SymTy.array e₂ len := fun hc => by cases hc
              have hne_er : (SymTy.slice e₁).eraseSlotTy ≠ (SymTy.array e₂ len).eraseSlotTy := by
                intro hc; simp [SymTy.eraseSlotTy] at hc
              simp only [hne_s, ↓reduceDIte, hne_er, he₁₂, hlen, ↓reduceIte, Option.some.injEq]
              have hlist_cast : ∀ {α β : Type} (h : α = β) (xs : List α) (h' : List α = List β),
                  cast (congrArg List h) xs = cast h' xs := fun h _ _ => by cases h; rfl
              rw [hlist_cast (ctx.carrier_eq_of_eraseSlotTy_eq he₁₂) _
                  (congrArg List (ctx.carrier_eq_of_eraseSlotTy_eq he₁₂)),
                hlist_cast (ctx.carrier_eq_of_eraseSlotTy_eq he₂) _
                  (congrArg List (ctx.carrier_eq_of_eraseSlotTy_eq he₂))]
              repeat rw [cast_cast]
            | ref ρ inner kd => exact absurd rfl (href ρ inner kd)
            | _ => simp [SymTy.eraseSlotTy] at her
          · simp [he₂] at hg

theorem SlotCarrierBridgeRel_of_eraseSlotTy_eq
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {τ₁ τ₂ : SymTy}
    (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (hres : ∀ H₂, env.resolve? τ₂ = some H₂ → ∃ H₁, env.resolve? τ₁ = some H₁)
    {a₁ : ctx.carrier τ₁} (hrel : SlotCarrierBridgeRel env ctx bridge τ₁ a₁) :
    SlotCarrierBridgeRel env ctx bridge τ₂ (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) := by
  intro H₂ h₂
  obtain ⟨H₁, h₁⟩ := hres H₂ h₂
  obtain ⟨b₁, hb₁⟩ := hrel H₁ h₁
  exact bridge.rel_eq_of_eraseSlotTy_eq h₁ h₂ her a₁ b₁ hb₁

theorem SlotResEntry_of_eraseSlotTy_eq
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (hinvar : SlotResEraseInvar slotRes)
    {k : BackSlotKey} {τ₁ τ₂ : SymTy} {m : SlotValMap ctx}
    (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (href : (∀ e len, τ₁ ≠ .array e len) ∨ (∀ ρ inner kd, τ₂ ≠ .ref ρ inner kd))
    (hres : ∀ H₂, env.resolve? τ₂ = some H₂ → ∃ H₁, env.resolve? τ₁ = some H₁)
    (hloan : (∀ ℓ, k ≠ .loan ℓ) ∨
      (∀ ℓ (a₁ : ctx.carrier τ₁), k = .loan ℓ →
        LoanMutSlotPayload env ctx bridge L γt slotRes (.loan ℓ) τ₁ a₁ ⊢@{IProp GF}
          LoanMutSlotPayload env ctx bridge L γt slotRes (.loan ℓ) τ₂
            (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁))) :
    SlotResEntry env ctx bridge L γt slotRes k τ₁ m ⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes k τ₂ m := by
  unfold SlotResEntry
  iintro ⟨%a₁, %⟨hg1, hrel1⟩, Hpay⟩
  iexists (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁)
  isplitr
  · ipureintro
    exact ⟨SlotValMap.getTyped?_of_eqUpToErasedRegions_cast m k her href hg1,
      SlotCarrierBridgeRel_of_eraseSlotTy_eq her hres hrel1⟩
  · cases k with
    | loan ℓ =>
      rcases hloan with hnl | hlo
      · exact absurd rfl (hnl ℓ)
      · iapply (hlo ℓ a₁ rfl); iexact Hpay
    | proj σ ρ | loanInner ℓ ρ | callWire aid tag idx =>
      dsimp only [LoanMutSlotPayload]
      iapply (hinvar _ her a₁); iexact Hpay

theorem SlotResEntry_of_eraseSlotTy_eq_nonLoan
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (hinvar : SlotResEraseInvar slotRes)
    {k : BackSlotKey} {τ₁ τ₂ : SymTy} {m : SlotValMap ctx}
    (hnl : ∀ ℓ, k ≠ .loan ℓ)
    (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (href : (∀ e len, τ₁ ≠ .array e len) ∨ (∀ ρ inner kd, τ₂ ≠ .ref ρ inner kd))
    (hres : ∀ H₂, env.resolve? τ₂ = some H₂ → ∃ H₁, env.resolve? τ₁ = some H₁) :
    SlotResEntry env ctx bridge L γt slotRes k τ₁ m ⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes k τ₂ m :=
  SlotResEntry_of_eraseSlotTy_eq hinvar her href hres (Or.inl hnl)

private theorem LoanMutSlotPayload_eq_of_resolve_none
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (ℓ : LLBC.Loan) {τ : SymTy} (a : ctx.carrier τ)
    (hn : env.resolve? τ = none) :
    LoanMutSlotPayload env ctx bridge L γt slotRes (.loan ℓ) τ a = slotRes (.loan ℓ) τ a := by
  unfold LoanMutSlotPayload
  dsimp only
  split
  · rename_i heq; rw [hn] at heq; cases heq
  · rfl

theorem SlotResEntry_of_eraseSlotTy_eq_unresolved
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (hinvar : SlotResEraseInvar slotRes)
    {k : BackSlotKey} {τ₁ τ₂ : SymTy} {m : SlotValMap ctx}
    (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (href : (∀ e len, τ₁ ≠ .array e len) ∨ (∀ ρ inner kd, τ₂ ≠ .ref ρ inner kd))
    (hn1 : env.resolve? τ₁ = none) (hn2 : env.resolve? τ₂ = none) :
    SlotResEntry env ctx bridge L γt slotRes k τ₁ m ⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes k τ₂ m :=
  SlotResEntry_of_eraseSlotTy_eq hinvar her href
    (fun _ h2 => by rw [hn2] at h2; cases h2)
    (Or.inr fun ℓ a₁ _ => by
      rw [LoanMutSlotPayload_eq_of_resolve_none ℓ a₁ hn1,
        LoanMutSlotPayload_eq_of_resolve_none ℓ (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) hn2]
      exact hinvar (.loan ℓ) her a₁)

theorem WireSlotBag_of_eraseSlotTy_eq
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (hinvar : SlotResEraseInvar slotRes)
    (m : SlotValMap ctx) :
    ∀ {ks₁ ks₂ : List (BackSlotKey × SymTy)},
      List.Forall₂ (fun p q =>
        p.1 = q.1 ∧
        ∃ her : p.2.eraseSlotTy = q.2.eraseSlotTy,
          ((∀ e len, p.2 ≠ .array e len) ∨ (∀ ρ inner kd, q.2 ≠ .ref ρ inner kd)) ∧
          (∀ H₂, env.resolve? q.2 = some H₂ → ∃ H₁, env.resolve? p.2 = some H₁) ∧
          ((∀ ℓ, p.1 ≠ .loan ℓ) ∨
            (∀ ℓ (a₁ : ctx.carrier p.2), p.1 = .loan ℓ →
              LoanMutSlotPayload env ctx bridge L γt slotRes (.loan ℓ) p.2 a₁ ⊢@{IProp GF}
                LoanMutSlotPayload env ctx bridge L γt slotRes (.loan ℓ) q.2
                  (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁)))) ks₁ ks₂ →
      WireSlotBag env ctx bridge L γt slotRes ks₁ m ⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes ks₂ m
  | [], [], .nil => .rfl
  | p :: ps, q :: qs, .cons hhd htl => by
    rcases hhd with ⟨hk, her, href, hres, hloan⟩
    refine (WireSlotBag_cons env ctx bridge L γt slotRes p ps m).1.trans ?_
    refine .trans ?_ (WireSlotBag_cons env ctx bridge L γt slotRes q qs m).2
    refine BI.sep_mono ?_ (WireSlotBag_of_eraseSlotTy_eq hinvar m htl)
    rw [← hk]
    exact SlotResEntry_of_eraseSlotTy_eq hinvar her href hres hloan

end EraseSlotTyRetype

/-! ## Section 2: Leaf Builders (`pure_id` & `applySlotClosureToMap`) -/

section LeafBuilders

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
  (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
  (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
  (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

/-- Pure-identity backward closure (`fun m => pure m`) for abstractions with no backward input
    or output wire keys (`absInKeys A = []`, `absOutKeys A = []`). -/
theorem InterpAbsBackSpec_pure_id
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    (hIn : absInKeys A = []) (hOut : absOutKeys A = []) :
    InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs -∗
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      true [] [] [] [] [] [] [] [] [] [] {} [] [] [] m A fs (fun m => pure m) :=
  InterpAbsBackSpec.of_pure_id env ctx bridge L Γ Γ_symB S γt slotRes MSpecs hIn hOut

/-- Existentially packaged `InterpAbsBack` for pure-identity backward closures. -/
theorem InterpAbsBack_pure_id
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    (hIn : absInKeys A = []) (hOut : absOutKeys A = []) :
    InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs -∗
    InterpAbsBack env ctx bridge L Γ Γ_symB S γt slotRes MSpecs m A fs (fun m => pure m) :=
  InterpAbsBack.of_pure_id env ctx bridge L Γ Γ_symB S γt slotRes MSpecs hIn hOut

/-- Linear slot payloads matching `rightProdType (τs.map ctx.carrier)` in `applySlotClosureToMap`
    before `writeSlotKeysRightProd`. -/
noncomputable def OutSlotPayloads :
    (ks : List BackSlotKey) → (τs : List SymTy) →
    rightProdType (τs.map ctx.carrier) → IProp GF
  | [], [], _ => iprop(emp)
  | [k], [τ], a =>
    iprop(⌜SlotCarrierBridgeRel env ctx bridge τ a⌝ ∗
      LoanMutSlotPayload env ctx bridge L γt slotRes k τ a)
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: ts, (a₁, tl) =>
    iprop(⌜SlotCarrierBridgeRel env ctx bridge τ₁ a₁⌝ ∗
      LoanMutSlotPayload env ctx bridge L γt slotRes k₁ τ₁ a₁ ∗
      OutSlotPayloads (k₂ :: ks) (τ₂ :: ts) tl)
  | _, _, _ => iprop(⌜False⌝)

theorem OutSlotPayloads_to_wireSlotBag (m m' : SlotValMap ctx) :
    ∀ (ks : List BackSlotKey) (τs : List SymTy) (a_out : rightProdType (τs.map ctx.carrier)),
      ks.Nodup →
      ks.length = τs.length →
      writeSlotKeysRightProd ctx m ks τs a_out = some m' →
      OutSlotPayloads env ctx bridge L γt slotRes ks τs a_out ⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes (ks.zip τs) m'
  | [], [], _, _, _, _ => by
    simp only [List.zip_nil_left, WireSlotBag_nil]; iintro _; itrivial
  | [k], [τ], a, _, _, hw => by
    simp only [writeSlotKeysRightProd, Option.some.injEq] at hw
    subst hw
    simp only [List.zip_cons_cons, List.zip_nil_left, OutSlotPayloads]
    iintro ⟨%hrel, Hpay⟩
    iapply (WireSlotBag_cons env ctx bridge L γt slotRes (k, τ) [] (m.insert k τ a)).mpr
    isplitl [Hpay]
    · unfold SlotResEntry; iexists a
      isplitr; · ipureintro; exact ⟨SlotValMap.getTyped?_insert_self m k τ a, hrel⟩
      · iexact Hpay
    · simp only [WireSlotBag_nil]; itrivial
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: ts, (a₁, tl), hnd, hlen, hw => by
    rw [List.nodup_cons] at hnd
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [writeSlotKeysRightProd] at hw
    simp only [OutSlotPayloads]
    iintro ⟨%hrel1, Hpay1, Htl⟩
    rw [List.zip_cons_cons]
    iapply (WireSlotBag_cons env ctx bridge L γt slotRes (k₁, τ₁) ((k₂ :: ks).zip (τ₂ :: ts)) m').mpr
    isplitl [Hpay1]
    · unfold SlotResEntry; iexists a₁
      isplitr
      · ipureintro
        refine ⟨?_, hrel1⟩
        unfold SlotValMap.getTyped?
        rw [writeSlotKeysRightProd_eq_of_not_mem (k₂ :: ks) (τ₂ :: ts) (m.insert k₁ τ₁ a₁) m' tl k₁ hnd.1 hw]
        exact SlotValMap.getTyped?_insert_self m k₁ τ₁ a₁
      · iexact Hpay1
    · iapply (OutSlotPayloads_to_wireSlotBag (m.insert k₁ τ₁ a₁) m' (k₂ :: ks) (τ₂ :: ts) tl
        hnd.2 (by simpa using hlen) hw)
      iexact Htl
  | [], _ :: _, _, _, hlen, _ | _ :: _, [], _, _, hlen, _
  | [_], _ :: _ :: _, _, _, hlen, _ | _ :: _ :: _, [_], _, _, hlen, _ => by
    simp at hlen

/-- Build `InterpAbsBackSpec` (supporting both `isDirect = true` and `isDirect = false`)
    directly from `applySlotClosureToMap`, allowing `eraseSlotTy` / permutation bridging between
    `absInKeys A ++ wireIn` / `absOutKeys A ++ wireOut` and `(inKeys.zip inSlots)` /
    `(outKeys.zip outSlots)`. -/
theorem InterpAbsBackSpec_of_applySlotClosureToMap {isDirect : Bool}
    {firedKey : BackSlotKey} {inKeys outKeys internalKeys : List BackSlotKey}
    {inSlots outSlots : List SymTy}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts inSlots outSlots ctx.adtMap}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    (absHeld : IProp GF)
    (hdisj_m : SlotMapDisjoint m (firedKey :: outKeys))
    (hnot_mem : firedKey ∉ outKeys)
    (hnd_out : outKeys.Nodup)
    (hnd_out_wire : ((absOutKeys A ++ wireOut).map Prod.fst).Nodup)
    (hout_ni : ∀ q ∈ absOutKeys A ++ wireOut, q.1 ∉ internalKeys)
    (hout_fired : ∀ q ∈ absOutKeys A ++ wireOut, q.1 ∈ firedKey :: outKeys)
    (hlen_in : inKeys.length = inSlots.length)
    (hlen_out : outKeys.length = outSlots.length)
    (hlen_fs : A.entries.length = fs.length)
    (hin_has : ∀ m₀ : SlotValMap ctx,
      SlotMapHasKeys m₀ (inKeys.zip inSlots) → SlotMapHasKeys m₀ (absInKeys A ++ wireIn))
    (hin_bag : ∀ m₀ : SlotValMap ctx,
      WireSlotBag env ctx bridge L γt slotRes (absInKeys A ++ wireIn) m₀ ⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes (inKeys.zip inSlots) m₀)
    (hout_bag : ∀ m₀ : SlotValMap ctx,
      WireSlotBag env ctx bridge L γt slotRes (outKeys.zip outSlots) m₀ ⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes (absOutKeys A ++ wireOut) m₀)
    (hint_nil : internalKeys = [] := by rfl) :
    (if isDirect then InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs else iprop(emp)) -∗
    absHeld -∗
    (∀ (m_in : SlotValMap ctx) (a_in : rightProdType (inSlots.map ctx.carrier))
        (TermPost' : TerminationInfo → IProp GF) (F : List BackSlotKey)
        (Ψ_cl : rightProdType (outSlots.map ctx.carrier) → IProp GF),
      ⌜SlotMapDisjoint m_in (firedKey :: outKeys) ∧ SlotMapDisjoint m_in F ∧
        (∀ k ∈ F, k ∉ internalKeys ++ (firedKey :: outKeys) ++
          (absOutKeys A ++ wireOut).map Prod.fst) ∧
        readSlotKeysRightProd? ctx m_in inKeys inSlots = some a_in⌝ -∗
      absHeld -∗
      NaPool γt (↑unsyncN) -∗
      WireSlotBag env ctx bridge L γt slotRes (inKeys.zip inSlots) m_in -∗
      _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (cl a_in) Ψ_cl -∗
      |={⊤}=> ∃ a_out : rightProdType (outSlots.map ctx.carrier),
        NaPool γt (↑unsyncN) ∗
        (if isDirect then iprop(emp)
         else InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs) ∗
        OutSlotPayloads env ctx bridge L γt slotRes outKeys outSlots a_out ∗
        Ψ_cl a_out) -∗
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect (firedKey :: outKeys) (firedKey :: outKeys) []
      (internalKeys ++ (firedKey :: outKeys) ++ (absOutKeys A ++ wireOut).map Prod.fst)
      wireIn wireOut [] [] [] []
      (BackDepSummary.forLeaf (absInKeys A ++ wireIn) (absOutKeys A ++ wireOut))
      (if (absInKeys A ++ wireIn).length ≤ 1 then [] else [absInKeys A ++ wireIn]) [] [] m A fs
      (applySlotClosureToMap ctx firedKey inKeys outKeys inSlots outSlots cl) := by
  iintro Hent Hheld Hwand
  have hpure : ∀ m₀, SlotMapDisjoint m₀ (firedKey :: outKeys) →
      ¬ SlotMapHasKeys m₀ (absInKeys A ++ wireIn) →
      PureRelayEq (applySlotClosureToMap ctx firedKey inKeys outKeys inSlots outSlots cl m₀) m₀ :=
    fun m₀ hd hnh => by
      have hf_none : m₀ firedKey = none := hd firedKey (.head _)
      have hnh_in : ¬ SlotMapHasKeys m₀ (inKeys.zip inSlots) := fun h => hnh (hin_has m₀ h)
      unfold PureRelayEq applySlotClosureToMap
      simp only [hf_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [readSlotKeysRightProd?_none_of_not_hasKeys m₀ inKeys inSlots hlen_in hnh_in]
  have hidem : ∀ m₀, SlotMapAllFired m₀ (firedKey :: outKeys) →
      PureRelayEq (applySlotClosureToMap ctx firedKey inKeys outKeys inSlots outSlots cl m₀) m₀ :=
    fun m₀ hall => by
      have hsome : (m₀ firedKey).isSome = true := hall firedKey (.head _)
      unfold PureRelayEq applySlotClosureToMap
      simp [hsome]
  let postRes : IProp GF := if isDirect then iprop(emp) else InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs
  let u : BackLeaf ctx GF :=
    { fn := applySlotClosureToMap ctx firedKey inKeys outKeys inSlots outSlots cl
      firedSet := firedKey :: outKeys
      internalKeys := internalKeys
      inKeys := absInKeys A ++ wireIn
      outKeys := absOutKeys A ++ wireOut
      held := absHeld
      post := postRes }
  have hleaf_ent : absHeld ∗ LeafReadySpec env ctx bridge L γt slotRes MSpecs u ⊢@{IProp GF}
      InterpBackTreeInit env ctx bridge L γt slotRes MSpecs (.leaf u) (.leaf u.inKeys) := by
    unfold InterpBackTreeInit
    iintro ⟨Hh, Hs⟩; isplitr; · ipureintro; rfl
    iframe Hh Hs
  ihave Hleaf := hleaf_ent $$ [Hheld Hwand]
  · isplitl [Hheld]; · iexact Hheld
    unfold LeafReadySpec
    isplitr; · ipureintro; exact ⟨hpure, hidem⟩
    iintro %m_in %TermPost' %F %Ψ_leaf %⟨hd, hF, hnw, hhas⟩ Hh Hpool Hin Hwp
    ihave Hin' := hin_bag m_in $$ Hin
    ihave %hhas' := WireSlotBag_to_hasKeys $$ Hin'
    obtain ⟨a_in, ha_in⟩ := readSlotKeysRightProd?_of_hasKeys m_in inKeys inSlots hlen_in hhas'
    have hf_none : m_in firedKey = none := hd firedKey (.head _)
    have hrun_eq : applySlotClosureToMap ctx firedKey inKeys outKeys inSlots outSlots cl m_in =
        (do
          let a_out ← cl a_in
          match writeSlotKeysRightProd ctx m_in outKeys outSlots a_out with
          | none => Aeneas.ITree.ub "call backward closure arity mismatch"
          | some m' => pure (m'.insert firedKey .unit (cast ctx.carrier_unit.symm ()))) := by
      unfold applySlotClosureToMap
      simp only [hf_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ha_in]
      rfl
    irevert Hwp; dsimp only [u]; rw [hrun_eq, _root_.Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
    ihave Hw1 := Hwand $$ %m_in %a_in %TermPost' %F
      %(fun a_out => _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost'
        (match writeSlotKeysRightProd ctx m_in outKeys outSlots a_out with
         | none => Aeneas.ITree.ub "call backward closure arity mismatch"
         | some m' => pure (m'.insert firedKey .unit (cast ctx.carrier_unit.symm ()))) Ψ_leaf)
      [] Hh Hpool Hin' Hwp
    · ipureintro; exact ⟨hd, hF, hnw, ha_in⟩
    imod Hw1 with ⟨%a_out, Hpool', Hpost', HoutPay, Hψ⟩
    obtain ⟨m_w, hm_w⟩ := writeSlotKeysRightProd_some_of_length_eq outKeys outSlots m_in a_out hlen_out
    let m_out := m_w.insert firedKey .unit (cast ctx.carrier_unit.symm ())
    have hm_w_fired : m_w firedKey = none := by
      rw [writeSlotKeysRightProd_eq_of_not_mem outKeys outSlots m_in m_w a_out firedKey hnot_mem hm_w]
      exact hf_none
    have hext_mw : SlotMapExtends m_in m_w :=
      writeSlotKeysRightProd_extends_of_disjoint outKeys outSlots m_in m_w a_out
        (fun k hk => hd k (.tail _ hk)) hm_w
    have hext_out : SlotMapExtends m_w m_out :=
      SlotMapExtends.insert_of_none hm_w_fired .unit (cast ctx.carrier_unit.symm ())
    have hall_w : SlotMapAllFired m_w outKeys :=
      writeSlotKeysRightProd_allFired outKeys outSlots m_in m_w a_out hm_w
    have hall_out : SlotMapAllFired m_out (firedKey :: outKeys) :=
      SlotMapAllFired.cons.mpr ⟨SlotMapAllFired.insert_self _ _ _,
        hext_out.allFired hall_w⟩
    have hF_w : SlotMapDisjoint m_w F :=
      writeSlotKeysRightProd_preserves_disjoint outKeys outSlots m_in m_w a_out F hF
        (fun k hk hc => hnw k hk (List.mem_append_left _ (List.mem_append_right _ (.tail _ hc)))) hm_w
    have hF_out : SlotMapDisjoint m_out F :=
      hF_w.insert_of_not_mem (fun hm =>
        hnw firedKey hm (List.mem_append_left _ (List.mem_append_right _ (.head _)))) _ _
    irevert Hψ; dsimp only; rw [hm_w]; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hψ
    imod Hψ with Hψ'
    imodintro; iexists m_out
    isplitr
    · ipureintro; exact ⟨hext_mw.trans hext_out, hall_out, hF_out⟩
    isplitl [Hpool']; · iexact Hpool'
    isplitl [Hpost']; · iexact Hpost'
    isplitr [Hψ']
    · iapply (hout_bag m_out)
      iapply (WireSlotBag_extends (outKeys.zip outSlots) hext_out)
      iapply (OutSlotPayloads_to_wireSlotBag env ctx bridge L γt slotRes m_in m_w outKeys outSlots
        a_out hnd_out hlen_out hm_w)
      iexact HoutPay
    · iexact Hψ'
  have hdep : ∀ blocked readyOut, (∀ q ∈ readyOut, q ∈ absOutKeys A ++ wireOut) →
      (BackDepSummary.forLeaf (absInKeys A ++ wireIn) (absOutKeys A ++ wireOut)).allows blocked readyOut →
      BackTreeUnblockedOut (.leaf u) [] (.leaf u.inKeys) (BackTree.leaf u).allOutKeyTree blocked readyOut := by
    intro blocked readyOut hr hall
    rcases hall with rfl | hdisj
    · exact .mono_ready hr .empty_blocked
    · cases readyOut with
      | nil => exact .nil
      | cons q₀ qs =>
        refine .mono_ready hr (BackTreeUnblockedOut.leaf fun p hp hn => ?_)
        exact (hdisj q₀ (.head _)).2 p hp (by
          simp only [BackDepSummary.forLeaf, List.mem_flatMap, List.mem_map]
          exact ⟨p, hn, q₀, hr q₀ (.head _), rfl⟩)
  have h_of := InterpAbsBackSpec.of_init env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
    (isDirect := isDirect) (.leaf u) (.leaf u.inKeys) [] u.inKeys wireIn wireOut
    (BackDepSummary.forLeaf (absInKeys A ++ wireIn) (absOutKeys A ++ wireOut))
    (if (absInKeys A ++ wireIn).length ≤ 1 then [] else [absInKeys A ++ wireIn])
    hdisj_m hlen_fs
    rfl (fun _ => rfl) (.leaf u _ _) (fun _ h => by cases h) .nil (fun _ h => by cases h)
    (fun q => by simp [BackTree.allOutKeys, u]) hnd_out_wire hout_ni hdep
    (BackTree.Partitionable.of_cleanSingle m (.leaf u) (absInKeys A ++ wireIn)
      (if (absInKeys A ++ wireIn).length ≤ 1 then [] else [absInKeys A ++ wireIn])
      ⟨hint_nil, hout_fired, fun hf => by cases hf⟩
      (by by_cases hlen1 : (absInKeys A ++ wireIn).length ≤ 1
          · exact Or.inl hlen1
          · exact Or.inr ⟨absInKeys A ++ wireIn, ite_eq_right (fun h => False.elim (hlen1 h)) ▸ .head _, fun _ h => h⟩))
    (fun _ hk => by simp [BackTree.zeroFiredLeafInKeys, u] at hk)
  dsimp only [BackTree.firedSet, BackTree.guardKeys, BackTree.writtenKeys, BackLeaf.writtenKeys,
    BackTree.bypassReqs, BackTree.ownedBypasses, BackTree.guardInKeys, BackTree.postOldOutPairs,
    BackTree.fn, u] at h_of
  simp only [List.map_nil, List.append_assoc] at h_of ⊢
  ihave Hspec := h_of $$ [Hent] [Hleaf] []
  · iexact Hent
  · iexact Hleaf
  · iintro H; dsimp only [BackTree.allPost, u, postRes]; cases isDirect <;> iexact H
  unfold InterpAbsBackSpec
  icases Hspec with ⟨%t, %need, %unemOut, %done, %cancel, %extIn,
    %⟨h1, h2, h3, h4, h5, h6, h7, _, hrest⟩, Hent', Hrun', Hpost'⟩
  iexists t, need, unemOut, done, cancel, extIn
  isplitr; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, (fun _ h => by cases h), hrest⟩
  iframe Hent' Hrun' Hpost'

/-- Existentially packaged `InterpAbsBack` for `applySlotClosureToMap`. -/
theorem InterpAbsBack_of_applySlotClosureToMap {isDirect : Bool}
    {firedKey : BackSlotKey} {inKeys outKeys internalKeys : List BackSlotKey}
    {inSlots outSlots : List SymTy}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts inSlots outSlots ctx.adtMap}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    (absHeld : IProp GF)
    (hdisj_m : SlotMapDisjoint m (firedKey :: outKeys))
    (hnot_mem : firedKey ∉ outKeys)
    (hnd_out : outKeys.Nodup)
    (hnd_out_wire : ((absOutKeys A ++ wireOut).map Prod.fst).Nodup)
    (hout_ni : ∀ q ∈ absOutKeys A ++ wireOut, q.1 ∉ internalKeys)
    (hout_fired : ∀ q ∈ absOutKeys A ++ wireOut, q.1 ∈ firedKey :: outKeys)
    (hlen_in : inKeys.length = inSlots.length)
    (hlen_out : outKeys.length = outSlots.length)
    (hlen_fs : A.entries.length = fs.length)
    (hin_has : ∀ m₀ : SlotValMap ctx,
      SlotMapHasKeys m₀ (inKeys.zip inSlots) → SlotMapHasKeys m₀ (absInKeys A ++ wireIn))
    (hin_bag : ∀ m₀ : SlotValMap ctx,
      WireSlotBag env ctx bridge L γt slotRes (absInKeys A ++ wireIn) m₀ ⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes (inKeys.zip inSlots) m₀)
    (hout_bag : ∀ m₀ : SlotValMap ctx,
      WireSlotBag env ctx bridge L γt slotRes (outKeys.zip outSlots) m₀ ⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes (absOutKeys A ++ wireOut) m₀)
    (hint_nil : internalKeys = [] := by rfl) :
    (if isDirect then InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs else iprop(emp)) -∗
    absHeld -∗
    (∀ (m_in : SlotValMap ctx) (a_in : rightProdType (inSlots.map ctx.carrier))
        (TermPost' : TerminationInfo → IProp GF) (F : List BackSlotKey)
        (Ψ_cl : rightProdType (outSlots.map ctx.carrier) → IProp GF),
      ⌜SlotMapDisjoint m_in (firedKey :: outKeys) ∧ SlotMapDisjoint m_in F ∧
        (∀ k ∈ F, k ∉ internalKeys ++ (firedKey :: outKeys) ++
          (absOutKeys A ++ wireOut).map Prod.fst) ∧
        readSlotKeysRightProd? ctx m_in inKeys inSlots = some a_in⌝ -∗
      absHeld -∗
      NaPool γt (↑unsyncN) -∗
      WireSlotBag env ctx bridge L γt slotRes (inKeys.zip inSlots) m_in -∗
      _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (cl a_in) Ψ_cl -∗
      |={⊤}=> ∃ a_out : rightProdType (outSlots.map ctx.carrier),
        NaPool γt (↑unsyncN) ∗
        (if isDirect then iprop(emp)
         else InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs) ∗
        OutSlotPayloads env ctx bridge L γt slotRes outKeys outSlots a_out ∗
        Ψ_cl a_out) -∗
    InterpAbsBack env ctx bridge L Γ Γ_symB S γt slotRes MSpecs m A fs
      (applySlotClosureToMap ctx firedKey inKeys outKeys inSlots outSlots cl) := by
  iintro Hent Hheld Hwand
  unfold InterpAbsBack
  iexists isDirect, (firedKey :: outKeys), (firedKey :: outKeys), [],
    (internalKeys ++ (firedKey :: outKeys) ++ (absOutKeys A ++ wireOut).map Prod.fst),
    wireIn, wireOut, [], [], [], [],
    (BackDepSummary.forLeaf (absInKeys A ++ wireIn) (absOutKeys A ++ wireOut)),
    (if (absInKeys A ++ wireIn).length ≤ 1 then [] else [absInKeys A ++ wireIn]), [], []
  iapply (InterpAbsBackSpec_of_applySlotClosureToMap env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
    absHeld hdisj_m hnot_mem hnd_out hnd_out_wire hout_ni hout_fired hlen_in hlen_out hlen_fs
    hin_has hin_bag hout_bag hint_nil) $$
    Hent Hheld Hwand

end LeafBuilders

/-! ## Shared Involutive `BackTree` Key/Type Permutation Infrastructure (`BackTreePerm`) -/

section BackTreePermSection

/-- Involutive key/type permutation specification unifying `eraseSlotTy` retyping
    (`InterpAbsBackSpec_retype_eraseSlotTy`) and `.symB` renaming (`InterpAbsBackSpec_swapSymB`). -/
structure BackTreePermSpec {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L L' : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes slotRes' : SlotResMap ctx GF) : Type 2 where
  fk       : BackSlotKey → BackSlotKey
  fk_inv   : ∀ k, fk (fk k) = k
  fk_loan  : ∀ ℓ, fk (.loan ℓ) = .loan ℓ
  fp       : BackSlotKey × SymTy → BackSlotKey × SymTy
  fp_fst   : ∀ p, (fp p).1 = fk p.1
  fp_inv   : ∀ p, fp (fp p) = p
  fc       : BackSlotKey × SymTy × SymTy → BackSlotKey × SymTy × SymTy
  fc_fst   : ∀ c, (fc c).1 = fk c.1
  fc_snd1  : ∀ c, ((fc c).1, (fc c).2.1) = fp (c.1, c.2.1)
  fc_snd2  : ∀ c, ((fc c).1, (fc c).2.2) = fp (c.1, c.2.2)
  fc_inv   : ∀ c, fc (fc c) = c
  fm       : SlotValMap ctx → SlotValMap ctx
  fm_apply : ∀ m k, fm m k = m (fk k)
  hasKey_iff : ∀ m p, SlotMapHasKey m (fp p) ↔ SlotMapHasKey (fm m) p
  slotRes_iff : ∀ m p,
    SlotResEntry env ctx bridge L γt slotRes p.1 p.2 (fm m) ⊣⊢@{IProp GF}
      SlotResEntry env ctx bridge L' γt slotRes' (fp p).1 (fp p).2 m

namespace BackTreePermSpec

variable {krate : Crate} {fd : FunDecl}
  {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
  {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
  {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
  (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')

def fb (b : BypassSig) : BypassSig :=
  b.map P.fk P.fp

theorem fk_inj : Function.Injective P.fk := fun _ _ h => by have := congrArg P.fk h; simpa only [P.fk_inv] using this
theorem fp_inj : Function.Injective P.fp := fun _ _ h => by have := congrArg P.fp h; simpa only [P.fp_inv] using this
theorem fc_inj : Function.Injective P.fc := fun _ _ h => by have := congrArg P.fc h; simpa only [P.fc_inv] using this

theorem fb_inv (b : BypassSig) : P.fb (P.fb b) = b := by
  cases b; simp only [fb, BypassSig.map, List.map_map, Function.comp_def, P.fk_inv, P.fp_inv, List.map_id']

theorem fb_inj : Function.Injective P.fb := fun _ _ h => by have := congrArg P.fb h; simpa only [P.fb_inv] using this

theorem fb_doneKeys (b : BypassSig) :
    (P.fb b).doneKeys = b.doneKeys.map P.fk := by
  simp [fb, BypassSig.map, BypassSig.doneKeys, List.map_append, List.map_map, Function.comp_def, P.fp_fst]

theorem fb_guardKeys (b : BypassSig) :
    (P.fb b).guardKeys = b.guardKeys.map P.fk := by
  simp [fb, BypassSig.map, BypassSig.guardKeys, List.map_append, List.map_map, Function.comp_def, P.fp_fst]

theorem fm_inv (m : SlotValMap ctx) : P.fm (P.fm m) = m := by
  funext k; rw [P.fm_apply, P.fm_apply, P.fk_inv]

/-- Package `BackTreePermSpec` as a pure `BackSlotPerm ctx` to reuse `BackTree.mapSlotPerm`
    and `BackTree.Partitionable.mapSlotPerm`. -/
def toSlotPerm : BackSlotPerm ctx where
  fk := P.fk
  fk_inv := P.fk_inv
  fp := P.fp
  fp_fst := P.fp_fst
  fp_inv := P.fp_inv
  fc := P.fc
  fc_fst := P.fc_fst
  fc_snd1 := fun c => congrArg Prod.snd (P.fc_snd1 c)
  fc_snd2 := fun c => congrArg Prod.snd (P.fc_snd2 c)
  fc_inv := P.fc_inv
  fm := P.fm
  fm_inv := P.fm_inv
  fm_none := fun m k => by rw [P.fm_apply]
  hasKey_iff := fun m p => (P.hasKey_iff m p).symm
  extends_fm := fun h k v hm => by rw [P.fm_apply] at hm ⊢; exact h _ v hm

theorem mem_map_fk_iff {xs : List BackSlotKey} {k : BackSlotKey} :
    k ∈ xs.map P.fk ↔ P.fk k ∈ xs :=
  ⟨fun h => by rw [List.mem_map] at h; rcases h with ⟨a, ha, rfl⟩; simpa [P.fk_inv] using ha,
   fun h => List.mem_map.mpr ⟨P.fk k, h, P.fk_inv k⟩⟩

theorem mem_map_fp_iff {xs : List (BackSlotKey × SymTy)} {p : BackSlotKey × SymTy} :
    p ∈ xs.map P.fp ↔ P.fp p ∈ xs :=
  ⟨fun h => by rw [List.mem_map] at h; rcases h with ⟨a, ha, rfl⟩; simpa [P.fp_inv] using ha,
   fun h => List.mem_map.mpr ⟨P.fp p, h, P.fp_inv p⟩⟩

theorem mem_map_fc_iff {xs : List (BackSlotKey × SymTy × SymTy)} {c : BackSlotKey × SymTy × SymTy} :
    c ∈ xs.map P.fc ↔ P.fc c ∈ xs :=
  ⟨fun h => by rw [List.mem_map] at h; rcases h with ⟨a, ha, rfl⟩; simpa [P.fc_inv] using ha,
   fun h => List.mem_map.mpr ⟨P.fc c, h, P.fc_inv c⟩⟩

theorem mem_map_fb_iff {xs : List BypassSig} {b : BypassSig} :
    b ∈ xs.map P.fb ↔ P.fb b ∈ xs :=
  ⟨fun h => by rw [List.mem_map] at h; rcases h with ⟨a, ha, rfl⟩; simpa [P.fb_inv] using ha,
   fun h => List.mem_map.mpr ⟨P.fb b, h, P.fb_inv b⟩⟩

theorem disjoint_map_fk_iff (m : SlotValMap ctx) (ks : List BackSlotKey) :
    SlotMapDisjoint m (ks.map P.fk) ↔ SlotMapDisjoint (P.fm m) ks := by
  constructor
  · intro h k hk; rw [P.fm_apply]; exact h _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
  · intro h k hk; rw [P.mem_map_fk_iff] at hk
    have h0 := h _ hk; rw [P.fm_apply, P.fk_inv] at h0; exact h0

theorem allFired_map_fk_iff (m : SlotValMap ctx) (ks : List BackSlotKey) :
    SlotMapAllFired m (ks.map P.fk) ↔ SlotMapAllFired (P.fm m) ks := by
  constructor
  · intro h k hk; rw [P.fm_apply]; exact h _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
  · intro h k hk; rw [P.mem_map_fk_iff] at hk
    have h0 := h _ hk; rw [P.fm_apply, P.fk_inv] at h0; exact h0

theorem hasKeys_map_fp_iff (m : SlotValMap ctx) (ps : List (BackSlotKey × SymTy)) :
    SlotMapHasKeys m (ps.map P.fp) ↔ SlotMapHasKeys (P.fm m) ps := by
  constructor
  · intro h p hp; exact (P.hasKey_iff m p).mp (h (P.fp p) (List.mem_map.mpr ⟨p, hp, rfl⟩))
  · intro h p hp; rw [P.mem_map_fp_iff] at hp
    have h0 := (P.hasKey_iff m (P.fp p)).mpr (h (P.fp p) hp)
    rwa [P.fp_inv] at h0

theorem overwritten_map_fp_iff (m : SlotValMap ctx) (ps : List (BackSlotKey × SymTy)) :
    SlotMapOverwritten m (ps.map P.fp) ↔ SlotMapOverwritten (P.fm m) ps := by
  constructor
  · intro h p hp
    have ⟨hs, hnh⟩ := h (P.fp p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    rw [P.fm_apply, ← P.fp_fst]
    exact ⟨hs, fun hh => hnh ((P.hasKey_iff m p).mpr hh)⟩
  · intro h p hp; rw [P.mem_map_fp_iff] at hp
    have ⟨hs, hnh⟩ := h (P.fp p) hp
    rw [P.fm_apply, ← P.fp_fst, P.fp_inv] at hs
    refine ⟨hs, fun hh => hnh ((P.hasKey_iff m (P.fp p)).mp (by rwa [P.fp_inv]))⟩

theorem pureRelayEq_perm_iff (fn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (m₀ m₁ : SlotValMap ctx) :
    PureRelayEq (do let x ← fn (P.fm m₀); pure (P.fm x)) m₁ ↔
      PureRelayEq (fn (P.fm m₀)) (P.fm m₁) := by
  constructor
  · intro h; have h1 := congrArg (· >>= fun (y : SlotValMap ctx) => Pure.pure (P.fm y)) h
    simpa [PureRelayEq, bind_assoc, pure_bind, P.fm_inv] using h1
  · intro h; show (do let x ← fn (P.fm m₀); pure (P.fm x)) = pure m₁
    rw [h, LawfulMonad.pure_bind, P.fm_inv]

theorem postDoneIdem_perm_iff (m : SlotValMap ctx)
    (post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (postOldOut postNewOut : List (BackSlotKey × SymTy)) (postOverwrite : List BackSlotKey) :
    let post' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m₀ => do let x ← post (P.fm m₀); pure (P.fm x)
    PostDoneIdem m post' (postOldOut.map P.fp) (postNewOut.map P.fp) (postOverwrite.map P.fk) ↔
      PostDoneIdem (P.fm m) post postOldOut postNewOut postOverwrite := by
  intro post'
  have hnew_fst : (postNewOut.map P.fp).map Prod.fst = (postNewOut.map Prod.fst).map P.fk := by
    simp [List.map_map, Function.comp_def, P.fp_fst]
  have hfn_af :
      (∀ m_ext, SlotMapAllFired m_ext ((postNewOut.map P.fp).map Prod.fst) → PureRelayEq (post' m_ext) m_ext) ↔
      (∀ m_ext, SlotMapAllFired m_ext (postNewOut.map Prod.fst) → PureRelayEq (post m_ext) m_ext) := by
    rw [hnew_fst]; constructor
    · intro h m_ext hm
      have hm' : SlotMapAllFired (P.fm m_ext) ((postNewOut.map Prod.fst).map P.fk) :=
        (P.allFired_map_fk_iff (P.fm m_ext) (postNewOut.map Prod.fst)).mpr
          (by simpa [P.fm_inv] using hm)
      simpa only [P.fm_inv] using
        (P.pureRelayEq_perm_iff post (P.fm m_ext) (P.fm m_ext)).mp (h _ hm')
    · intro h m_ext hm
      exact (P.pureRelayEq_perm_iff post m_ext m_ext).mpr
        (h _ ((P.allFired_map_fk_iff m_ext (postNewOut.map Prod.fst)).mp hm))
  have hfn_nh :
      (∀ m_ext, ¬ SlotMapHasKeys m_ext (postOldOut.map P.fp) → PureRelayEq (post' m_ext) m_ext) ↔
      (∀ m_ext, ¬ SlotMapHasKeys m_ext postOldOut → PureRelayEq (post m_ext) m_ext) := by
    constructor
    · intro h m_ext hnh
      have hnh' : ¬ SlotMapHasKeys (P.fm m_ext) (postOldOut.map P.fp) := fun hh => hnh (by
        simpa only [P.fm_inv] using (P.hasKeys_map_fp_iff _ _).mp hh)
      simpa only [P.fm_inv] using
        (P.pureRelayEq_perm_iff post (P.fm m_ext) (P.fm m_ext)).mp (h _ hnh')
    · intro h m_ext hnh
      exact (P.pureRelayEq_perm_iff post m_ext m_ext).mpr
        (h _ fun hh => hnh ((P.hasKeys_map_fp_iff _ _).mpr hh))
  unfold PostDoneIdem
  simp only [ne_eq, List.map_eq_nil_iff]
  exact or_congr
    (and_congr .rfl (and_congr (hnew_fst ▸ P.allFired_map_fk_iff m (postNewOut.map Prod.fst)) hfn_af))
    (and_congr .rfl (and_congr .rfl (and_congr (P.overwritten_map_fp_iff m postOldOut) hfn_nh)))

theorem extends_perm_iff (m₁ m₂ : SlotValMap ctx) :
    SlotMapExtends m₁ m₂ ↔ SlotMapExtends (P.fm m₁) (P.fm m₂) := by
  constructor
  · intro h k v hv; rw [P.fm_apply] at hv ⊢; exact h _ v hv
  · intro h k v hv
    have := h (P.fk k) v (by rw [P.fm_apply, P.fk_inv]; exact hv)
    rwa [P.fm_apply, P.fk_inv] at this

theorem extendsExcept_perm_iff (ks : List BackSlotKey) (m₁ m₂ : SlotValMap ctx) :
    SlotMapExtendsExcept (ks.map P.fk) m₁ m₂ ↔ SlotMapExtendsExcept ks (P.fm m₁) (P.fm m₂) := by
  constructor
  · intro h k hnot v hv
    rw [P.fm_apply] at hv ⊢
    exact h _ (fun hm => hnot (by rw [P.mem_map_fk_iff] at hm; simpa [P.fk_inv] using hm)) v hv
  · intro h k hnot v hv
    have := h (P.fk k) (fun hm => hnot (List.mem_map.mpr ⟨_, hm, P.fk_inv _⟩)) v
      (by rw [P.fm_apply, P.fk_inv]; exact hv)
    rwa [P.fm_apply, P.fk_inv] at this

theorem doneAt_perm_iff (m : SlotValMap ctx) (b : BypassSig) :
    (P.fb b).DoneAt m ↔ b.DoneAt (P.fm m) := by
  simp only [BypassSig.DoneAt, fb, BypassSig.map, P.allFired_map_fk_iff, P.overwritten_map_fp_iff]

theorem idleAt_perm_iff (m : SlotValMap ctx) (b : BypassSig) :
    (P.fb b).IdleAt m ↔ b.IdleAt (P.fm m) := by
  simp only [BypassSig.IdleAt, P.fb_doneKeys, P.disjoint_map_fk_iff]
  simp only [fb, BypassSig.map, List.mem_map]
  refine and_congr .rfl ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, hnone⟩
    exact ⟨p, hp, by simpa only [P.fm_apply, P.fp_fst] using hnone⟩
  · rintro ⟨p, hp, hnone⟩
    exact ⟨P.fp p, ⟨p, hp, rfl⟩, by simpa only [P.fm_apply, P.fp_fst] using hnone⟩

theorem bypassReady_perm_iff (m : SlotValMap ctx) (b : BypassSig) :
    BypassReady m (P.fb b) ↔ BypassReady (P.fm m) b :=
  or_congr (P.doneAt_perm_iff m b) (P.idleAt_perm_iff m b)

theorem wireSlotBag_perm_iff (m : SlotValMap ctx) :
    ∀ ks : List (BackSlotKey × SymTy),
      WireSlotBag env ctx bridge L γt slotRes ks (P.fm m) ⊣⊢@{IProp GF}
        WireSlotBag env ctx bridge L' γt slotRes' (ks.map P.fp) m
  | [] => by simp [WireSlotBag_nil]
  | p :: ps => by
    simp only [List.map_cons]
    refine (WireSlotBag_cons env ctx bridge L γt slotRes p ps (P.fm m)).trans ?_
    refine .trans ?_ (WireSlotBag_cons env ctx bridge L' γt slotRes' (P.fp p) (ps.map P.fp) m).symm
    exact BI.sep_congr (P.slotRes_iff m p) (wireSlotBag_perm_iff m ps)

end BackTreePermSpec

/-- Key/type permutation across all 7 constructors of `BackTree` (backed by `BackTree.mapSlotPerm`). -/
noncomputable def BackTree.perm {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (t : BackTree ctx GF) : BackTree ctx GF :=
  t.mapSlotPerm P.toSlotPerm

private theorem BackTree.perm_leaf {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes') (u : BackLeaf ctx GF) :
    (BackTree.leaf u).perm P = .leaf {
      fn := fun m => do let m' ← u.fn (P.fm m); pure (P.fm m')
      firedSet := u.firedSet.map P.fk, internalKeys := u.internalKeys.map P.fk
      inKeys := u.inKeys.map P.fp, outKeys := u.outKeys.map P.fp
      held := u.held, post := u.post } := rfl

private theorem BackTree.perm_compose {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (t₁ t₂ : BackTree ctx GF) :
    (t₁.compose t₂).perm P = (t₁.perm P).compose (t₂.perm P) := rfl

private theorem BackTree.perm_seq {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (t₁ t₂ : BackTree ctx GF) :
    (t₁.seq t₂).perm P = (t₁.perm P).seq (t₂.perm P) := rfl

private theorem BackTree.perm_preWrap {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (pre : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (preNewIn preOldIn : List (BackSlotKey × SymTy)) (preFired preInternal : List BackSlotKey)
    (t : BackTree ctx GF) :
    (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).perm P =
      .preWrap (fun m => do let m' ← pre (P.fm m); pure (P.fm m'))
        (preNewIn.map P.fp) (preOldIn.map P.fp) (preFired.map P.fk) (preInternal.map P.fk)
        (t.perm P) := rfl

private theorem BackTree.perm_postWrap {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (t : BackTree ctx GF)
    (post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (postOldOut postNewOut : List (BackSlotKey × SymTy)) (postOverwrite postInternal : List BackSlotKey) :
    (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).perm P =
      .postWrap (t.perm P) (fun m => do let m' ← post (P.fm m); pure (P.fm m'))
        (postOldOut.map P.fp) (postNewOut.map P.fp) (postOverwrite.map P.fk)
        (postInternal.map P.fk) := rfl

private theorem BackTree.perm_scopedPreWrap {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (wrapFn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (coercions : List (BackSlotKey × SymTy × SymTy)) (t : BackTree ctx GF) :
    (BackTree.scopedPreWrap wrapFn coercions t).perm P =
      .scopedPreWrap (fun m => do let m' ← wrapFn (P.fm m); pure (P.fm m'))
        (coercions.map P.fc) (t.perm P) := rfl

private theorem BackTree.perm_bypass {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (fn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (sig : BypassSig) (internalKeys : List BackSlotKey) :
    (BackTree.bypass fn sig internalKeys).perm P =
      .bypass (fun m => do let m' ← fn (P.fm m); pure (P.fm m'))
        (P.fb sig) (internalKeys.map P.fk) := rfl

theorem BackTree.perm_fn {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes') :
    ∀ t : BackTree ctx GF,
      (t.perm P).fn = fun m => do let m' ← t.fn (P.fm m); pure (P.fm m')
  | .leaf _ | .scopedPreWrap _ _ _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ => by
    funext m; simp only [BackTree.perm_compose, BackTree.fn,
      BackTree.perm_fn P t₁, BackTree.perm_fn P t₂, bind_assoc, pure_bind, P.fm_inv]
  | .seq t₁ t₂ => by
    funext m; simp only [BackTree.perm_seq, BackTree.fn,
      BackTree.perm_fn P t₁, BackTree.perm_fn P t₂, bind_assoc, pure_bind, P.fm_inv]
  | .preWrap _ _ _ _ _ t => by
    funext m; simp only [BackTree.perm_preWrap, BackTree.fn,
      BackTree.perm_fn P t, bind_assoc, pure_bind, P.fm_inv]
  | .postWrap t _ _ _ _ _ => by
    funext m; simp only [BackTree.perm_postWrap, BackTree.fn,
      BackTree.perm_fn P t, bind_assoc, pure_bind, P.fm_inv]

theorem BackTree.perm_involutive {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (t : BackTree ctx GF) : (t.perm P).perm P = t :=
  t.mapSlotPerm_involutive P.toSlotPerm

theorem BackTree.perm_props {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (t : BackTree ctx GF) :
      (t.perm P).firedSet = t.firedSet.map P.fk ∧
      (t.perm P).guardKeys = t.guardKeys.map P.fk ∧
      (t.perm P).internalKeys = t.internalKeys.map P.fk ∧
      (t.perm P).writtenKeys = t.writtenKeys.map P.fk ∧
      (t.perm P).rawOwnedBypasses = t.rawOwnedBypasses.map P.fb ∧
      (t.perm P).ownedBypasses = t.ownedBypasses.map P.fb ∧
      (t.perm P).bypassReqs = t.bypassReqs.map P.fb ∧
      (t.perm P).bypassGuardKeys = t.bypassGuardKeys.map P.fk ∧
      (t.perm P).allOutKeys = t.allOutKeys.map P.fp ∧
      (t.perm P).allOutKeyTree = t.allOutKeyTree.map P.fp ∧
      (t.perm P).allPost = t.allPost :=
  t.mapSlotPerm_props P.toSlotPerm

theorem BackTree.perm_guardInKeys {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (t : BackTree ctx GF) : (t.perm P).guardInKeys = t.guardInKeys.map P.fk :=
  t.mapSlotPerm_guardInKeys P.toSlotPerm

theorem BackTree.perm_postOldOutPairs {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (t : BackTree ctx GF) : (t.perm P).postOldOutPairs = t.postOldOutPairs.map P.fp :=
  t.mapSlotPerm_postOldOutPairs P.toSlotPerm

theorem BackTree.perm_keyNonInterf_iff {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (t : BackTree ctx GF) (k : BackSlotKey) :
    (t.perm P).KeyNonInterf (P.fk k) ↔ t.KeyNonInterf k := by
  obtain ⟨hf, _, hi, _, _, _, _, _, ho, _, _⟩ := BackTree.perm_props P t
  have hof : ((t.perm P).allOutKeys.map Prod.fst) = (t.allOutKeys.map Prod.fst).map P.fk := by
    simp [ho, List.map_map, Function.comp_def, P.fp_fst]
  unfold BackTree.KeyNonInterf; rw [hi, hf, hof]; simp only [List.mem_map]
  constructor
  · rintro ⟨hni, hfi⟩
    refine ⟨fun hk => hni ⟨k, hk, rfl⟩, fun hk => ?_⟩
    obtain ⟨a, ha, hfa⟩ := hfi ⟨k, hk, rfl⟩
    exact (P.fk_inj hfa) ▸ ha
  · rintro ⟨hni, hfi⟩
    refine ⟨fun ⟨a, ha, hfa⟩ => hni ((P.fk_inj hfa) ▸ ha), fun ⟨a, ha, hfa⟩ => ?_⟩
    exact ⟨k, hfi ((P.fk_inj hfa) ▸ ha), rfl⟩

theorem BackTreeUnblockedOut_perm {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes') :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)}
      {nt ot : BackKeyTree} {blocked readyOut : List (BackSlotKey × SymTy)},
      BackTreeUnblockedOut t remSelf nt ot blocked readyOut →
      BackTreeUnblockedOut (t.perm P) (remSelf.map P.fp) (nt.map P.fp) (ot.map P.fp)
        (blocked.map P.fp) (readyOut.map P.fp) := by
  intro t remSelf nt ot blocked readyOut hu
  induction hu with
  | nil => exact .nil
  | @empty_blocked t₀ remSelf₀ nt₀ ot₀ =>
    have hb := BackTreeUnblockedOut.empty_blocked (t := t₀.perm P)
      (remSelf := remSelf₀.map P.fp) (nt := nt₀.map P.fp) (ot := ot₀.map P.fp)
    simpa only [List.map_nil, BackKeyTree.flatten_map] using hb
  | mono_ready hs _ ih =>
    refine .mono_ready (fun q hq => ?_) ih
    rw [List.mem_map] at hq ⊢; rcases hq with ⟨a, ha, rfl⟩; exact ⟨a, hs a ha, rfl⟩
  | append _ _ ih1 ih2 =>
    simpa only [List.map_append] using BackTreeUnblockedOut.append ih1 ih2
  | @leaf u remSelf₀ nt₀ ot₀ blocked₀ hdisj =>
    have hlf := BackTreeUnblockedOut.leaf
      (u := (u.fn |> fun f => {
        fn := fun m => do let m' ← f (P.fm m); pure (P.fm m')
        firedSet := u.firedSet.map P.fk, internalKeys := u.internalKeys.map P.fk
        inKeys := u.inKeys.map P.fp, outKeys := u.outKeys.map P.fp
        held := u.held, post := u.post }))
      (remSelf := remSelf₀.map P.fp) (nt := nt₀.map P.fp) (ot := ot₀.map P.fp) (blocked := blocked₀.map P.fp)
      (fun p hp hm => by
        rw [List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hm
        rcases hp with ⟨a, ha, rfl⟩; rcases hm with ⟨b, hb, hba⟩
        exact hdisj a ha ((P.fp_inj hba).symm ▸ hb))
    rw [BackTree.perm_leaf]
    simpa only [BackKeyTree.flatten_map] using hlf
  | preWrapFalse hdisjNew _ ih =>
    exact .preWrapFalse (fun p hp hm => by
      rw [List.mem_map] at hp hm
      rcases hp with ⟨a, ha, rfl⟩; rcases hm with ⟨b, hb, hba⟩
      exact hdisjNew a ha ((P.fp_inj hba) ▸ hb)) ih
  | preWrapTrue _ ih => exact .preWrapTrue ih
  | postWrapFalse hdisjOld hsub _ ih =>
    exact .postWrapFalse
      (fun q hq hm => by
        rw [List.mem_map] at hq hm
        rcases hq with ⟨a, ha, rfl⟩; rcases hm with ⟨b, hb, hba⟩
        exact hdisjOld a ha ((P.fp_inj hba) ▸ hb))
      (fun q hq => by
        rw [List.mem_map] at hq; rw [BackKeyTree.flatten_map, List.mem_map]
        rcases hq with ⟨a, ha, rfl⟩; exact ⟨a, hsub a ha, rfl⟩) ih
  | postWrapFalse_conv hsub _ ih =>
    exact .postWrapFalse_conv (fun q hq => by
      rw [List.mem_map] at hq; rw [BackKeyTree.flatten_map, List.mem_map]
      rcases hq with ⟨a, ha, rfl⟩; exact ⟨a, hsub a ha, rfl⟩) ih
  | postWrapTrue _ ih => exact .postWrapTrue ih
  | @scopedPreWrap _ cs _ _ _ _ _ blocked_s _ _ ih =>
    have hcoe : (blocked_s.map P.fp).map (fwdCoerce (cs.map P.fc)) = (blocked_s.map (fwdCoerce cs)).map P.fp := by
      simp only [List.map_map, Function.comp_def]; congr 1; funext p
      simp only [fwdCoerce, List.find?_map]
      have hpred : (fun c : BackSlotKey × SymTy × SymTy =>
          ((P.fp p).1 == (P.fc c).1) && ((P.fp p).2 == (P.fc c).2.1)) =
          (fun c => (p.1 == c.1) && (p.2 == c.2.1)) := by
        funext c
        have hc1 := congrArg Prod.fst (P.fc_snd1 c); have hc2 := congrArg Prod.snd (P.fc_snd1 c)
        apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨h1, h2⟩
          have hp := P.fp_inj (Prod.ext (h1.trans hc1) (h2.trans hc2))
          exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
        · rintro ⟨h1, h2⟩
          have hp := congrArg P.fp (Prod.ext (y := (c.1, c.2.1)) h1 h2)
          rw [← P.fc_snd1 c] at hp
          exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
      rw [show List.find? ((fun c : BackSlotKey × SymTy × SymTy =>
            (P.fp p).1 == c.1 && (P.fp p).2 == c.2.1) ∘ P.fc) cs =
          List.find? (fun c => p.1 == c.1 && p.2 == c.2.1) cs from congrArg (fun f => List.find? f cs) hpred]
      cases List.find? (fun c => (p.1 == c.1) && (p.2 == c.2.1)) cs with
      | none => rfl
      | some c => exact P.fc_snd2 c
    rw [BackTree.perm_scopedPreWrap]; refine .scopedPreWrap ?_; rw [hcoe]; exact ih
  | @compose_left t₁ t₂ remSelf₀ s₁ edge₁ s₂ edge₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1o hs2o hni2 hni1 ho12 _ ih =>
    rw [BackTree.perm_compose]
    refine .compose_left (s₁ := s₁.map P.fp) (edge₁ := edge₁.map P.fp) (s₂ := s₂.map P.fp) (edge₂ := edge₂.map P.fp)
      (fun q => by simp only [list_count_map_swap_gen _ P.fp_inv]; exact hrem (P.fp q))
      (fun q => by simp only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv]; exact hs1o (P.fp q))
      (fun q => by simp only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv]; exact hs2o (P.fp q))
      (fun p hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩ <;>
          exact hni2 a (by simp [ha]) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩ <;>
          exact hni1 a (by simp [ha]) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by rw [BackKeyTree.flatten_map, List.mem_map] at hp hf; rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩; exact ho12 a ha ((P.fp_inj hba) ▸ hb))
      (by simpa only [List.map_append] using ih)
  | @compose_right t₁ t₂ remSelf₀ s₁ edge₁ s₂ edge₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1o hs2o hni2 hni1 ho12 _ _ ih1 ih2 =>
    rw [BackTree.perm_compose]
    refine .compose_right (s₁ := s₁.map P.fp) (edge₁ := edge₁.map P.fp) (s₂ := s₂.map P.fp) (edge₂ := edge₂.map P.fp)
      (fun q => by simp only [list_count_map_swap_gen _ P.fp_inv]; exact hrem (P.fp q))
      (fun q => by simp only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv]; exact hs1o (P.fp q))
      (fun q => by simp only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv]; exact hs2o (P.fp q))
      (fun p hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩ <;>
          exact hni2 a (by simp [ha]) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩ <;>
          exact hni1 a (by simp [ha]) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by rw [BackKeyTree.flatten_map, List.mem_map] at hp hf; rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩; exact ho12 a ha ((P.fp_inj hba) ▸ hb))
      (by simpa only [List.map_append] using ih1) ih2
  | @seq_left t₁ t₂ remSelf₀ s₁ edge₂ s₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1o hs2o hni2 hni1 ho12 _ ih =>
    refine .seq_left (s₁ := s₁.map P.fp) (edge₂ := edge₂.map P.fp) (s₂ := s₂.map P.fp)
      (fun q => by simp only [list_count_map_swap_gen _ P.fp_inv]; exact hrem (P.fp q))
      (fun q => by simp only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv]; exact hs1o (P.fp q))
      (fun q => by simp only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv]; exact hs2o (P.fp q))
      (fun p hp hf => by rw [List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf; rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩; exact hni2 a ha ((P.fp_inj hba) ▸ hb))
      (fun p hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩ <;>
          exact hni1 a (by simp [ha]) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by rw [BackKeyTree.flatten_map, List.mem_map] at hp hf; rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩; exact ho12 a ha ((P.fp_inj hba) ▸ hb))
      ih
  | @seq_right t₁ t₂ remSelf₀ s₁ edge₂ s₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1o hs2o hni2 hni1 ho12 _ _ ih1 ih2 =>
    refine .seq_right (s₁ := s₁.map P.fp) (edge₂ := edge₂.map P.fp) (s₂ := s₂.map P.fp)
      (fun q => by simp only [list_count_map_swap_gen _ P.fp_inv]; exact hrem (P.fp q))
      (fun q => by simp only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv]; exact hs1o (P.fp q))
      (fun q => by simp only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv]; exact hs2o (P.fp q))
      (fun p hp hf => by rw [List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf; rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩; exact hni2 a ha ((P.fp_inj hba) ▸ hb))
      (fun p hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩ <;>
          exact hni1 a (by simp [ha]) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by rw [BackKeyTree.flatten_map, List.mem_map] at hp hf; rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩; exact ho12 a ha ((P.fp_inj hba) ▸ hb))
      ih1 ih2

theorem BackTreePlan_perm {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes') :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree},
      BackTreePlan t remSelf nt ot →
      BackTreePlan (t.perm P) (remSelf.map P.fp) (nt.map P.fp) (ot.map P.fp)
  | _, _, _, _, .leaf _ _ _ => .leaf _ _ _
  | _, _, _, _, .bypass _ _ _ _ _ => .bypass _ _ _ _ _
  | _, _, _, _, .preWrapFalse _ _ _ _ _ hp h1 h2 h3 h4 => by
    rw [BackTree.perm_preWrap]
    exact .preWrapFalse _ _ _ _ _ (BackTreePlan_perm P hp)
      (fun p hp_m hr => by rw [List.mem_map] at hp_m hr; rcases hp_m with ⟨a, ha, rfl⟩; rcases hr with ⟨b, hb, hba⟩; exact h1 a ha ((P.fp_inj hba) ▸ hb))
      (fun p hp_m hr => by rw [List.mem_map] at hp_m hr; rcases hp_m with ⟨a, ha, rfl⟩; rcases hr with ⟨b, hb, hba⟩; exact h2 a ha ((P.fp_inj hba) ▸ hb))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv] using h3 (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv] using h4 (P.fp q))
  | _, _, _, _, .preWrapTrue _ _ _ _ _ hp => by
    rw [BackTree.perm_preWrap]; exact .preWrapTrue _ _ _ _ _ (BackTreePlan_perm P hp)
  | _, _, _, _, .postWrapFalse _ _ _ _ _ hp h1 h2 h3 => by
    rw [BackTree.perm_postWrap]
    exact .postWrapFalse _ _ _ _ _ (BackTreePlan_perm P hp)
      (fun p hp_m hr => by rw [List.mem_map] at hp_m hr; rcases hp_m with ⟨a, ha, rfl⟩; rcases hr with ⟨b, hb, hba⟩; exact h1 a ha ((P.fp_inj hba) ▸ hb))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv] using h2 (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv] using h3 (P.fp q))
  | _, _, _, _, .postWrapTrue _ _ _ _ _ hp => by
    rw [BackTree.perm_postWrap]; exact .postWrapTrue _ _ _ _ _ (BackTreePlan_perm P hp)
  | _, _, _, _, .scopedPreWrap _ _ cs_rem hp hcs hcnt => by
    rw [BackTree.perm_scopedPreWrap]
    refine .scopedPreWrap _ _ (cs_rem.map P.fc) (BackTreePlan_perm P hp)
      (fun c hc => by
        rw [List.mem_map] at hc; rcases hc with ⟨c₀, hc₀, rfl⟩
        obtain ⟨hm, hn1, hn2⟩ := hcs c₀ hc₀
        refine ⟨List.mem_map.mpr ⟨c₀, hm, rfl⟩, fun hr => ?_, fun hr => ?_⟩ <;>
          (rw [List.mem_map] at hr; rcases hr with ⟨b, hb, hba⟩)
        · rw [P.fc_snd1 c₀] at hba; exact hn1 ((P.fp_inj hba).symm ▸ hb)
        · rw [P.fc_snd2 c₀] at hba; exact hn2 ((P.fp_inj hba).symm ▸ hb))
      (fun q => by
        have hm1 : ((cs_rem.map P.fc).map fun c => (c.1, c.2.2)) = (cs_rem.map fun c => (c.1, c.2.2)).map P.fp := by
          simp [List.map_map, Function.comp_def, P.fc_snd2]
        have hm2 : ((cs_rem.map P.fc).map fun c => (c.1, c.2.1)) = (cs_rem.map fun c => (c.1, c.2.1)).map P.fp := by
          simp [List.map_map, Function.comp_def, P.fc_snd1]
        rw [hm1, hm2]; simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv] using hcnt (P.fp q))
  | _, _, _, _, .compose_rlr (edge₁ := edge₁) (edge₂ := edge₂) h1 h2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 hu =>
    .compose_rlr (edge₁ := edge₁.map P.fp) (edge₂ := edge₂.map P.fp) (BackTreePlan_perm P h1) (BackTreePlan_perm P h2)
      (fun q => by simpa only [list_count_map_swap_gen _ P.fp_inv] using hrem (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv] using hs1 (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv] using hs2 (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv] using hn1 (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv] using hn2 (P.fp q))
      (fun p hp hf => by simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf; rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩ <;> exact hni2 a (by simp [ha]) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf; rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩ <;> exact hni1 a (by simp [ha]) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by rw [BackKeyTree.flatten_map, List.mem_map] at hp hf; rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩; exact ho12 a ha ((P.fp_inj hba) ▸ hb))
      (BackTreeUnblockedOut_perm P hu)
  | _, _, _, _, .seq (edge₂ := edge₂) h1 h2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 =>
    .seq (edge₂ := edge₂.map P.fp) (BackTreePlan_perm P h1) (BackTreePlan_perm P h2)
      (fun q => by simpa only [list_count_map_swap_gen _ P.fp_inv] using hrem (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv] using hs1 (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv] using hs2 (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv] using hn1 (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv] using hn2 (P.fp q))
      (fun p hp hf => by rw [List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf; rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨q, hq, hqp⟩; exact hni2 a ha ((P.fp_inj hqp) ▸ hq))
      (fun p hp hf => by simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf; rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩ <;> exact hni1 a (by simp [ha]) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by rw [BackKeyTree.flatten_map, List.mem_map] at hp hf; rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩; exact ho12 a ha ((P.fp_inj hba) ▸ hb))

namespace BackTreePermSpec

variable {krate : Crate} {fd : FunDecl}
  {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
  {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
  {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
  (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')

/-- Symmetric involution `BackTreePermSpec` swapping `(L, slotRes)` and `(L', slotRes')`. -/
def symm : BackTreePermSpec env ctx bridge L' L γt slotRes' slotRes where
  fk := P.fk
  fk_inv := P.fk_inv
  fk_loan := P.fk_loan
  fp := P.fp
  fp_fst := P.fp_fst
  fp_inv := P.fp_inv
  fc := P.fc
  fc_fst := P.fc_fst
  fc_snd1 := P.fc_snd1
  fc_snd2 := P.fc_snd2
  fc_inv := P.fc_inv
  fm := P.fm
  fm_apply := P.fm_apply
  hasKey_iff := P.hasKey_iff
  slotRes_iff := fun m p => by
    have h := (P.slotRes_iff (P.fm m) (P.fp p)).symm
    rwa [P.fm_inv, P.fp_inv] at h

theorem backKeyTree_map_inv (k : BackKeyTree) : (k.map P.fp).map P.fp = k := by
  rw [BackKeyTree.map_comp]
  induction k with
  | leaf ks => simp [BackKeyTree.map, P.fp_inv]
  | compose _ _ ih1 ih2 => simp [BackKeyTree.map, ih1, ih2]
  | seq _ _ ih1 ih2 => simp [BackKeyTree.map, ih1, ih2]
  | preWrap _ _ _ ih1 ih2 => simp [BackKeyTree.map, ih1, ih2]
  | postWrap _ _ _ ih1 ih2 => simp [BackKeyTree.map, ih1, ih2]
  | scopedPreWrap _ _ ih1 ih2 => simp [BackKeyTree.map, ih1, ih2]

end BackTreePermSpec

private theorem BackTree.perm_symm_involutive {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes') (t : BackTree ctx GF) :
    (t.perm P).perm P.symm = t := by
  have h : ∀ u : BackTree ctx GF, u.perm P.symm = u.perm P := fun u => by
    induction u with
    | leaf _ | bypass _ _ _ => rfl
    | compose _ _ ih1 ih2 => rw [BackTree.perm_compose, BackTree.perm_compose, ih1, ih2]
    | seq _ _ ih1 ih2 => rw [BackTree.perm_seq, BackTree.perm_seq, ih1, ih2]
    | preWrap _ _ _ _ _ _ ih => rw [BackTree.perm_preWrap, BackTree.perm_preWrap, ih]; rfl
    | postWrap _ _ _ _ _ _ ih => rw [BackTree.perm_postWrap, BackTree.perm_postWrap, ih]; rfl
    | scopedPreWrap _ _ _ ih => rw [BackTree.perm_scopedPreWrap, BackTree.perm_scopedPreWrap, ih]; rfl
  rw [h, BackTree.perm_involutive P t]

private theorem LeafReadySpec_perm_fwd {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (u : BackLeaf ctx GF) :
    let u' : BackLeaf ctx GF :=
      { fn := fun m => do let m' ← u.fn (P.fm m); pure (P.fm m')
        firedSet := u.firedSet.map P.fk
        internalKeys := u.internalKeys.map P.fk
        inKeys := u.inKeys.map P.fp
        outKeys := u.outKeys.map P.fp
        held := u.held, post := u.post }
    LeafReadySpec env ctx bridge L γt slotRes MSpecs u ⊢@{IProp GF}
      LeafReadySpec env ctx bridge L' γt slotRes' MSpecs u' := by
  intro u'
  unfold LeafReadySpec
  iintro ⟨%⟨hpure, hidem⟩, Hwand⟩
  isplitr
  · ipureintro; refine ⟨fun m hd hnh => ?_, fun m hall => ?_⟩
    · have hd1 := (P.disjoint_map_fk_iff m u.firedSet).mp hd
      have hnh1 : ¬ SlotMapHasKeys (P.fm m) u.inKeys := fun h =>
        hnh ((P.hasKeys_map_fp_iff m u.inKeys).mpr h)
      exact (P.pureRelayEq_perm_iff u.fn m m).mpr (hpure _ hd1 hnh1)
    · have hall1 := (P.allFired_map_fk_iff m u.firedSet).mp hall
      exact (P.pureRelayEq_perm_iff u.fn m m).mpr (hidem _ hall1)
  · iintro %m_in %TermPost' %F %Ψ_leaf %⟨hd, hF, hnw, hhas⟩ Hheld Hpool Hin Hwp
    ihave Hin1 := (P.wireSlotBag_perm_iff m_in u.inKeys).2 $$ Hin
    have hd1 := (P.disjoint_map_fk_iff m_in u.firedSet).mp hd
    have hF1 : SlotMapDisjoint (P.fm m_in) (F.map P.fk) := fun k hk => by
      rw [List.mem_map] at hk; rcases hk with ⟨k', hk', rfl⟩
      rw [P.fm_apply, P.fk_inv]; exact hF k' hk'
    have hnw1 : ∀ k ∈ F.map P.fk, k ∉ u.writtenKeys := fun k hk hc => by
      rw [List.mem_map] at hk; rcases hk with ⟨k', hk', rfl⟩
      apply hnw k' hk'
      simp only [BackLeaf.writtenKeys, List.mem_append, List.mem_map] at hc
      simp only [u', BackLeaf.writtenKeys, List.mem_append]
      rcases hc with (hc1 | hc2) | ⟨p, hp, hpk⟩
      · exact Or.inl (Or.inl (List.mem_map.mpr ⟨P.fk k', hc1, P.fk_inv _⟩))
      · exact Or.inl (Or.inr (List.mem_map.mpr ⟨P.fk k', hc2, P.fk_inv _⟩))
      · exact Or.inr (List.mem_map.mpr ⟨P.fp p, List.mem_map.mpr ⟨p, hp, rfl⟩,
          by simpa only [P.fp_fst, P.fk_inv] using congrArg P.fk hpk⟩)
    have hhas1 : SlotMapHasKeys (P.fm m_in) u.inKeys := (P.hasKeys_map_fp_iff m_in u.inKeys).mp hhas
    irevert Hwp; dsimp only [u']; rw [_root_.Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
    ihave Hw1 := Hwand $$ %(P.fm m_in) %TermPost' %(F.map P.fk)
      %(fun m_out => _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost'
        (pure (P.fm m_out)) Ψ_leaf)
      [] Hheld Hpool Hin1 Hwp
    · ipureintro; exact ⟨hd1, hF1, hnw1, hhas1⟩
    imod Hw1 with ⟨%m_out, %⟨hext', hall', hF'⟩, Hpool', Hpost, Hout1, Hψ⟩
    irevert Hψ; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hψ
    imod Hψ with Hψ'
    imodintro
    iexists P.fm m_out
    isplitr
    · ipureintro; refine ⟨(fun k v hv => ?_), (fun k hk => ?_), (fun k hk => ?_)⟩
      · rw [P.fm_apply]; exact hext' _ v (by rw [P.fm_apply, P.fk_inv]; exact hv)
      · rw [List.mem_map] at hk; rcases hk with ⟨a, ha, rfl⟩
        rw [P.fm_apply, P.fk_inv]; exact hall' a ha
      · rw [P.fm_apply]; exact hF' _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
    isplitl [Hpool']; · iexact Hpool'
    isplitl [Hpost]; · iexact Hpost
    isplitr [Hψ']
    · iapply (P.wireSlotBag_perm_iff (P.fm m_out) u.outKeys).1
      irevert Hout1; rw [P.fm_inv]; iintro Hout1; iexact Hout1
    · iexact Hψ'

private theorem perm_guard_none_written_iff {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (m : SlotValMap ctx) (a b : BackTree ctx GF) :
    (∀ k ∈ (a.perm P).guardKeys, m k = none → k ∉ (b.perm P).writtenKeys) ↔
      (∀ k ∈ a.guardKeys, (P.fm m) k = none → k ∉ b.writtenKeys) := by
  obtain ⟨_, ga, _, _, _, _, _, _, _, _, _⟩ := BackTree.perm_props P a
  obtain ⟨_, _, _, wb, _, _, _, _, _, _, _⟩ := BackTree.perm_props P b
  rw [ga, wb]; constructor
  · intro h k hk hm hc; rw [P.fm_apply] at hm
    exact h _ (List.mem_map.mpr ⟨k, hk, rfl⟩) hm (List.mem_map.mpr ⟨k, hc, rfl⟩)
  · intro h k hk hm hc; rw [P.mem_map_fk_iff] at hk hc
    exact h _ hk (by rw [P.fm_apply, P.fk_inv]; exact hm) hc

private theorem perm_bypass_ready_or_written_iff {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (m : SlotValMap ctx) (a b : BackTree ctx GF) :
    (∀ br ∈ (a.perm P).bypassReqs,
      br.DoneAt m ∨ br ∈ (b.perm P).ownedBypasses ∨ br ∈ (b.perm P).rawOwnedBypasses ∨
      ∀ k ∈ br.guardKeys, m k = none → k ∉ (b.perm P).writtenKeys) ↔
    (∀ br ∈ a.bypassReqs,
      br.DoneAt (P.fm m) ∨ br ∈ b.ownedBypasses ∨ br ∈ b.rawOwnedBypasses ∨
      ∀ k ∈ br.guardKeys, (P.fm m) k = none → k ∉ b.writtenKeys) := by
  obtain ⟨_, _, _, _, _, _, bra, _, _, _, _⟩ := BackTree.perm_props P a
  obtain ⟨_, _, _, wb, rb, obb, _, _, _, _, _⟩ := BackTree.perm_props P b
  rw [bra, rb, obb, wb]; constructor
  · intro h br hbr
    rcases h (P.fb br) (List.mem_map.mpr ⟨br, hbr, rfl⟩) with hf | hm | hrm | hd
    · exact Or.inl ((P.doneAt_perm_iff m br).mp hf)
    · exact Or.inr (Or.inl (by rw [P.mem_map_fb_iff] at hm; simpa [P.fb_inv] using hm))
    · exact Or.inr (Or.inr (Or.inl (by rw [P.mem_map_fb_iff] at hrm; simpa [P.fb_inv] using hrm)))
    · refine Or.inr (Or.inr (Or.inr fun k hk hm0 hc => ?_))
      rw [P.fm_apply] at hm0
      exact hd (P.fk k) (by rw [P.fb_guardKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩)
        hm0 (List.mem_map.mpr ⟨k, hc, rfl⟩)
  · intro h br hbr; rw [P.mem_map_fb_iff] at hbr
    rcases h (P.fb br) hbr with hf | hm | hrm | hd
    · exact Or.inl (by simpa only [P.fb_inv] using (P.doneAt_perm_iff m (P.fb br)).mpr hf)
    · exact Or.inr (Or.inl (P.mem_map_fb_iff.mpr hm))
    · exact Or.inr (Or.inr (Or.inl (P.mem_map_fb_iff.mpr hrm)))
    · refine Or.inr (Or.inr (Or.inr fun k hk hm0 hc => ?_)); rw [P.mem_map_fk_iff] at hc
      exact hd (P.fk k) (by rw [P.fb_guardKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩)
        (by rw [P.fm_apply, P.fk_inv]; exact hm0) hc

private theorem perm_preWrap_pure_imp {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (pre : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (preNewIn preOldIn : List (BackSlotKey × SymTy)) (preFired preInternal : List BackSlotKey)
    (t : BackTree ctx GF) (m : SlotValMap ctx) (preConv : Bool) (n_ext n_t : BackKeyTree) :
    let pre' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m₀ => do let x ← pre (P.fm m₀); pure (P.fm x)
    ((∀ p ∈ preOldIn.map P.fp, p.1 ∈ preFired.map P.fk) ∧
      (preNewIn.map P.fp ≠ [] → preOldIn.map P.fp ≠ []) ∧
      (∀ m_ext, SlotMapAllFired m_ext (preFired.map P.fk) → PureRelayEq (pre' m_ext) m_ext) ∧
      ((preOldIn.map P.fp).map Prod.fst).Nodup ∧
      (∀ k ∈ (preOldIn.map P.fp).map Prod.fst, k ∉ (t.perm P).internalKeys ++ (t.perm P).guardKeys) ∧
      (∀ p ∈ preOldIn.map P.fp, ∀ q ∈ (t.perm P).allOutKeys, p.1 ≠ q.1) ∧
      (∀ p ∈ preOldIn.map P.fp, p.1 ∉ (t.perm P).writtenKeys) ∧
      (∀ p ∈ preNewIn.map P.fp, p.1 ∉ (t.perm P).writtenKeys) ∧
      (∀ k ∈ preFired.map P.fk, k ∉ (t.perm P).writtenKeys) ∧
      (preConv = false →
        SlotMapDisjoint m (preFired.map P.fk) ∧
        (∀ p ∈ preNewIn.map P.fp, (n_t.map P.fp).flatten.count p ≤ (preOldIn.map P.fp).count p) ∧
        (∀ q, (preOldIn.map P.fp).count q ≤ (n_t.map P.fp).flatten.count q) ∧
        (∀ q, (n_ext.map P.fp).flatten.count q + (preOldIn.map P.fp).count q =
          (n_t.map P.fp).flatten.count q + (preNewIn.map P.fp).count q) ∧
        (∀ b ∈ (t.perm P).bypassReqs, b.DoneAt m ∨
          ∀ k ∈ b.guardKeys, k ∉ preInternal.map P.fk ++ preFired.map P.fk ++ (preOldIn.map P.fp).map Prod.fst)) ∧
      (preConv = true →
        n_t.map P.fp = n_ext.map P.fp ∧ SlotMapAllFired m (preFired.map P.fk) ∧
        (∀ m_ext, SlotMapAllFired m_ext (preFired.map P.fk) → PureRelayEq (pre' m_ext) m_ext) ∧
        (∀ b ∈ (BackTree.preWrap pre' (preNewIn.map P.fp) (preOldIn.map P.fp)
            (preFired.map P.fk) (preInternal.map P.fk) (t.perm P)).ownedBypasses,
          BypassReady m b)) ∧
      (∀ m₀, ¬ SlotMapHasKeys m₀ (preNewIn.map P.fp) → PureRelayEq (pre' m₀) m₀) ∧
      (∀ m₀ F, SlotMapDisjoint m₀ (preFired.map P.fk) → SlotMapDisjoint m₀ F →
        (∀ k ∈ F, k ∉ preInternal.map P.fk ++ preFired.map P.fk ++ (preOldIn.map P.fp).map Prod.fst) →
        SlotMapHasKeys m₀ (preNewIn.map P.fp) →
        ∃ m', PureRelayEq (pre' m₀) m' ∧ SlotMapExtends m₀ m' ∧
          SlotMapAllFired m' (preFired.map P.fk) ∧ SlotMapDisjoint m' F ∧
          (∀ k ∈ (t.perm P).guardKeys, (m' k).isSome = (m₀ k).isSome) ∧
          (∀ m_ext, SlotMapAllFired m_ext (preFired.map P.fk) → PureRelayEq (pre' m_ext) m_ext))) →
    ((∀ p ∈ preOldIn, p.1 ∈ preFired) ∧
      (preNewIn ≠ [] → preOldIn ≠ []) ∧
      (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext) ∧
      (preOldIn.map Prod.fst).Nodup ∧
      (∀ k ∈ preOldIn.map Prod.fst, k ∉ t.internalKeys ++ t.guardKeys) ∧
      (∀ p ∈ preOldIn, ∀ q ∈ t.allOutKeys, p.1 ≠ q.1) ∧
      (∀ p ∈ preOldIn, p.1 ∉ t.writtenKeys) ∧
      (∀ p ∈ preNewIn, p.1 ∉ t.writtenKeys) ∧
      (∀ k ∈ preFired, k ∉ t.writtenKeys) ∧
      (preConv = false →
        SlotMapDisjoint (P.fm m) preFired ∧
        (∀ p ∈ preNewIn, n_t.flatten.count p ≤ preOldIn.count p) ∧
        (∀ q, preOldIn.count q ≤ n_t.flatten.count q) ∧
        (∀ q, n_ext.flatten.count q + preOldIn.count q = n_t.flatten.count q + preNewIn.count q) ∧
        (∀ b ∈ t.bypassReqs, b.DoneAt (P.fm m) ∨
          ∀ k ∈ b.guardKeys, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst)) ∧
      (preConv = true →
        n_t = n_ext ∧ SlotMapAllFired (P.fm m) preFired ∧
        (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext) ∧
        (∀ b ∈ (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).ownedBypasses,
          BypassReady (P.fm m) b)) ∧
      (∀ m₀, ¬ SlotMapHasKeys m₀ preNewIn → PureRelayEq (pre m₀) m₀) ∧
      (∀ m₀ F, SlotMapDisjoint m₀ preFired → SlotMapDisjoint m₀ F →
        (∀ k ∈ F, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst) →
        SlotMapHasKeys m₀ preNewIn →
        ∃ m', PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
          SlotMapAllFired m' preFired ∧ SlotMapDisjoint m' F ∧
          (∀ k ∈ t.guardKeys, (m' k).isSome = (m₀ k).isSome) ∧
          (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext))) := by
  intro pre' ⟨h1, hne, hid_pre, h2, h3, h4, h4w1, h4w2, h4wf, hf, ht, hno, hok⟩
  obtain ⟨_, gt, it, wt, _, _, brt, _, aot, _, _⟩ := BackTree.perm_props P t
  obtain ⟨_, _, _, _, _, ob_wrap, _, _, _, _, _⟩ :=
    BackTree.perm_props P (.preWrap pre preNewIn preOldIn preFired preInternal t)
  have h_old_fst : (preOldIn.map P.fp).map Prod.fst = (preOldIn.map Prod.fst).map P.fk := by
    simp [List.map_map, Function.comp_def, P.fp_fst]
  have h_w : preInternal.map P.fk ++ preFired.map P.fk ++ (preOldIn.map P.fp).map Prod.fst =
      (preInternal ++ preFired ++ preOldIn.map Prod.fst).map P.fk := by
    rw [h_old_fst, List.map_append, List.map_append]
  refine ⟨(fun p hp => by
      have hm := h1 (P.fp p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [P.mem_map_fk_iff] at hm; simpa only [P.fp_fst, P.fk_inv] using hm),
    (fun hni => by
      have hm := hne (by simpa only [ne_eq, List.map_eq_nil_iff] using hni)
      simpa only [ne_eq, List.map_eq_nil_iff] using hm),
    (fun m_ext hm => by
      have hm' := (P.allFired_map_fk_iff (P.fm m_ext) preFired).mpr (by simpa [P.fm_inv] using hm)
      simpa only [P.fm_inv] using
        (P.pureRelayEq_perm_iff pre (P.fm m_ext) (P.fm m_ext)).mp (hid_pre (P.fm m_ext) hm')),
    (nodup_map_inj_iff P.fk_inj _).mp (h_old_fst ▸ h2),
    (fun k hk hc => h3 (P.fk k) (h_old_fst ▸ List.mem_map.mpr ⟨k, hk, rfl⟩)
      (by rw [it, gt, ← List.map_append]; exact List.mem_map.mpr ⟨k, hc, rfl⟩)),
    (fun p hp q hq heq => h4 (P.fp p) (List.mem_map.mpr ⟨p, hp, rfl⟩) (P.fp q)
      (aot ▸ List.mem_map.mpr ⟨q, hq, rfl⟩) (by simp only [P.fp_fst, heq])),
    (fun p hp hc => h4w1 (P.fp p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      (by rw [P.fp_fst, wt]; exact List.mem_map.mpr ⟨p.1, hc, rfl⟩)),
    (fun p hp hc => h4w2 (P.fp p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      (by rw [P.fp_fst, wt]; exact List.mem_map.mpr ⟨p.1, hc, rfl⟩)),
    (fun k hk hc => h4wf (P.fk k) (List.mem_map.mpr ⟨k, hk, rfl⟩) (wt ▸ List.mem_map.mpr ⟨k, hc, rfl⟩)),
    (fun hc => let ⟨ha, hb, hcd, hd, hbp⟩ := hf hc
      ⟨(P.disjoint_map_fk_iff _ _).mp ha,
       fun p hp => by
         simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv, P.fp_inv]
           using hb (P.fp p) (List.mem_map.mpr ⟨p, hp, rfl⟩),
       fun q => by
         simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv, P.fp_inv] using hcd (P.fp q),
       fun q => by
         simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv, P.fp_inv] using hd (P.fp q),
       fun b hb_mem =>
         (hbp (P.fb b) (brt ▸ List.mem_map.mpr ⟨b, hb_mem, rfl⟩)).elim
           (fun hdn => Or.inl ((P.doneAt_perm_iff m b).mp hdn))
           (fun hni => Or.inr fun k hk hc => hni (P.fk k)
             (by rw [P.fb_guardKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩)
             (h_w ▸ List.mem_map.mpr ⟨k, hc, rfl⟩))⟩),
    (fun hc => let ⟨ha, hb, hcd, he⟩ := ht hc
      ⟨by rw [← BackTreePermSpec.backKeyTree_map_inv P n_t, ha, BackTreePermSpec.backKeyTree_map_inv P],
       (P.allFired_map_fk_iff _ _).mp hb,
       (fun m_ext hm => by
         have hm' := (P.allFired_map_fk_iff (P.fm m_ext) preFired).mpr (by simpa [P.fm_inv] using hm)
         simpa only [P.fm_inv] using
           (P.pureRelayEq_perm_iff pre (P.fm m_ext) (P.fm m_ext)).mp (hcd (P.fm m_ext) hm')),
       (fun b hb_mem => (P.bypassReady_perm_iff m b).mp
         (he (P.fb b) (by simpa [BackTree.perm, BackTree.mapSlotPerm, pre'] using ob_wrap ▸ List.mem_map.mpr ⟨b, hb_mem, rfl⟩)))⟩),
    (fun m₀ hnh => by
      have hnh' : ¬ SlotMapHasKeys (P.fm m₀) (preNewIn.map P.fp) := fun h => hnh (by
        have h' := (P.hasKeys_map_fp_iff (P.fm m₀) preNewIn).mp h
        simpa only [P.fm_inv] using h')
      have h0 := (P.pureRelayEq_perm_iff pre (P.fm m₀) (P.fm m₀)).mp (hno _ hnh')
      simpa only [P.fm_inv] using h0),
    (fun m₀ F hFd hF2 hni hhas => by
      have hFd1 : SlotMapDisjoint (P.fm m₀) (preFired.map P.fk) :=
        (P.disjoint_map_fk_iff _ _).mpr (by simpa [P.fm_inv] using hFd)
      have hF21 : SlotMapDisjoint (P.fm m₀) (F.map P.fk) :=
        (P.disjoint_map_fk_iff _ _).mpr (by simpa [P.fm_inv] using hF2)
      have hni1 : ∀ k ∈ F.map P.fk, k ∉ preInternal.map P.fk ++ preFired.map P.fk ++ (preOldIn.map P.fp).map Prod.fst :=
        fun k hk hc => by rw [P.mem_map_fk_iff] at hk; rw [h_w, P.mem_map_fk_iff] at hc; exact hni _ hk hc
      have hhas1 : SlotMapHasKeys (P.fm m₀) (preNewIn.map P.fp) :=
        (P.hasKeys_map_fp_iff _ _).mpr (by simpa [P.fm_inv] using hhas)
      obtain ⟨m', hp', he', haf', hF', hgk', hid'⟩ := hok _ _ hFd1 hF21 hni1 hhas1
      have hp''' := (P.pureRelayEq_perm_iff pre (P.fm m₀) m').mp hp'
      simp only [P.fm_inv] at hp'''
      have he'' := (P.extends_perm_iff (P.fm m₀) m').mp he'
      simp only [P.fm_inv] at he''
      refine ⟨P.fm m', hp''', he'', (P.allFired_map_fk_iff _ _).mp haf', (P.disjoint_map_fk_iff _ _).mp hF',
        (fun k hk => by
          have h0 := hgk' (P.fk k) (gt ▸ List.mem_map.mpr ⟨k, hk, rfl⟩)
          rw [P.fm_apply]; rwa [P.fm_apply, P.fk_inv] at h0),
        (fun m_ext hm => by
          have hm' := (P.allFired_map_fk_iff (P.fm m_ext) preFired).mpr (by simpa [P.fm_inv] using hm)
          simpa only [P.fm_inv] using
            (P.pureRelayEq_perm_iff pre (P.fm m_ext) (P.fm m_ext)).mp (hid' (P.fm m_ext) hm'))⟩)⟩

private theorem perm_postWrap_pure_imp {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (t : BackTree ctx GF) (post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (postOldOut postNewOut : List (BackSlotKey × SymTy)) (postOverwrite postInternal : List BackSlotKey)
    (m : SlotValMap ctx) (postConv : Bool) (n_t o_ext o_t : BackKeyTree)
    (hfp_post : postOverwrite ≠ [] → ∀ p ∈ postOldOut, ∀ τ, (P.fp (p.1, τ)).2 = τ) :
    let post' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m₀ => do let x ← post (P.fm m₀); pure (P.fm x)
    ((postOldOut.map P.fp).length ≤ 1 ∧
      ((postNewOut.map P.fp) ≠ [] → (postOldOut.map P.fp) ≠ []) ∧
      ((postOldOut.map P.fp).map Prod.fst).Nodup ∧
      (∀ k ∈ postOverwrite.map P.fk, k ∈ (postOldOut.map P.fp).map Prod.fst) ∧
      (∀ p ∈ postOldOut.map P.fp, p.1 ∉ (t.perm P).internalKeys ++ (t.perm P).guardInKeys) ∧
      (∀ p ∈ postOldOut.map P.fp, p.1 ∉ (n_t.map P.fp).flatten.map Prod.fst) ∧
      (∀ p ∈ postNewOut.map P.fp, p.1 ∉ (t.perm P).internalKeys ∧
        (p.1 ∈ (t.perm P).firedSet → p.1 ∈ (t.perm P).allOutKeys.map Prod.fst) ∧
        ((postOverwrite.map P.fk).isEmpty = true → p.1 ∉ (t.perm P).writtenKeys)) ∧
      (∀ p ∈ postNewOut.map P.fp, p.1 ∉ (n_t.map P.fp).flatten.map Prod.fst) ∧
      (∀ p ∈ postOldOut.map P.fp, ∀ q ∈ (t.perm P).allOutKeys, p.1 = q.1 → p = q) ∧
      (∀ k ∈ postOverwrite.map P.fk, ∀ p ∈ postOldOut.map P.fp, k = p.1 → (t.perm P).allOutKeys.count p ≤ 1) ∧
      (∀ q, (postOldOut.map P.fp).count q ≤ (t.perm P).allOutKeys.count q) ∧
      (∀ q ∈ postNewOut.map P.fp, (t.perm P).allOutKeys.count q ≤ (postOldOut.map P.fp).count q) ∧
      (∀ p ∈ (t.perm P).postOldOutPairs, ∀ q ∈ postNewOut.map P.fp,
        p.1 ∈ postOverwrite.map P.fk → p.1 = q.1 →
        ∀ m' : SlotValMap ctx, (∃ a : ctx.carrier q.2, m' q.1 = some ⟨q.2, a⟩) → ¬ SlotMapHasKey m' p) ∧
      (postConv = false →
        SlotMapDisjoint m ((postOldOut.map P.fp).map Prod.fst) ∧
        SlotMapDisjoint m (if (postOverwrite.map P.fk).isEmpty then (postNewOut.map P.fp).map Prod.fst else []) ∧
        (∀ q, (postOldOut.map P.fp).count q ≤ (o_t.map P.fp).flatten.count q) ∧
        (∀ q, (o_t.map P.fp).flatten.count q ≤ (t.perm P).allOutKeys.count q) ∧
        (∀ q, (o_ext.map P.fp).flatten.count q + (postOldOut.map P.fp).count q =
          (o_t.map P.fp).flatten.count q + (postNewOut.map P.fp).count q) ∧
        (∀ b ∈ (t.perm P).bypassReqs, b.DoneAt m ∨
          ∀ k ∈ b.guardKeys, k ∉ postInternal.map P.fk ++ postOverwrite.map P.fk ++ (postNewOut.map P.fp).map Prod.fst)) ∧
      (postConv = true →
        o_ext.map P.fp = o_t.map P.fp ∧
        (∀ q, (o_t.map P.fp).flatten.count q + (postOldOut.map P.fp).count q ≤ (t.perm P).allOutKeys.count q) ∧
        PostDoneIdem m post' (postOldOut.map P.fp) (postNewOut.map P.fp) (postOverwrite.map P.fk)) ∧
      (∀ m₁, ¬ SlotMapHasKeys m₁ (postOldOut.map P.fp) → PureRelayEq (post' m₁) m₁) ∧
      (∀ m₁, (postWrapBypassSig (postOldOut.map P.fp) (postNewOut.map P.fp) (postOverwrite.map P.fk)).DoneAt m₁ →
        PureRelayEq (post' m₁) m₁) ∧
      (∀ m₁ F, SlotMapDisjoint m₁ F →
        SlotMapDisjoint m₁ (if (postOverwrite.map P.fk).isEmpty then (postNewOut.map P.fp).map Prod.fst else []) →
        (∀ k ∈ F, k ∉ postInternal.map P.fk ++ postOverwrite.map P.fk ++ (postNewOut.map P.fp).map Prod.fst) →
        SlotMapHasKeys m₁ (postOldOut.map P.fp) →
        ∃ m₂, PureRelayEq (post' m₁) m₂ ∧ SlotMapExtendsExcept (postOverwrite.map P.fk) m₁ m₂ ∧
          SlotMapDisjoint m₂ F ∧
          (∀ k ∈ (t.perm P).guardKeys, (m₂ k).isSome = (m₁ k).isSome) ∧
          PostDoneIdem m₂ post' (postOldOut.map P.fp) (postNewOut.map P.fp) (postOverwrite.map P.fk) ∧
          (∀ k ∈ postOverwrite.map P.fk, ∃ q ∈ postNewOut.map P.fp, q.1 = k ∧
            ∃ a : ctx.carrier q.2, m₂ k = some ⟨q.2, a⟩))) →
    (postOldOut.length ≤ 1 ∧
      (postNewOut ≠ [] → postOldOut ≠ []) ∧
      (postOldOut.map Prod.fst).Nodup ∧
      (∀ k ∈ postOverwrite, k ∈ postOldOut.map Prod.fst) ∧
      (∀ p ∈ postOldOut, p.1 ∉ t.internalKeys ++ t.guardInKeys) ∧
      (∀ p ∈ postOldOut, p.1 ∉ n_t.flatten.map Prod.fst) ∧
      (∀ p ∈ postNewOut, p.1 ∉ t.internalKeys ∧ (p.1 ∈ t.firedSet → p.1 ∈ t.allOutKeys.map Prod.fst) ∧
        (postOverwrite.isEmpty = true → p.1 ∉ t.writtenKeys)) ∧
      (∀ p ∈ postNewOut, p.1 ∉ n_t.flatten.map Prod.fst) ∧
      (∀ p ∈ postOldOut, ∀ q ∈ t.allOutKeys, p.1 = q.1 → p = q) ∧
      (∀ k ∈ postOverwrite, ∀ p ∈ postOldOut, k = p.1 → t.allOutKeys.count p ≤ 1) ∧
      (∀ q, postOldOut.count q ≤ t.allOutKeys.count q) ∧
      (∀ q ∈ postNewOut, t.allOutKeys.count q ≤ postOldOut.count q) ∧
      (∀ p ∈ t.postOldOutPairs, ∀ q ∈ postNewOut, p.1 ∈ postOverwrite → p.1 = q.1 →
        ∀ m' : SlotValMap ctx, (∃ a : ctx.carrier q.2, m' q.1 = some ⟨q.2, a⟩) → ¬ SlotMapHasKey m' p) ∧
      (postConv = false →
        SlotMapDisjoint (P.fm m) (postOldOut.map Prod.fst) ∧
        SlotMapDisjoint (P.fm m) (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
        (∀ q, postOldOut.count q ≤ o_t.flatten.count q) ∧
        (∀ q, o_t.flatten.count q ≤ t.allOutKeys.count q) ∧
        (∀ q, o_ext.flatten.count q + postOldOut.count q = o_t.flatten.count q + postNewOut.count q) ∧
        (∀ b ∈ t.bypassReqs, b.DoneAt (P.fm m) ∨
          ∀ k ∈ b.guardKeys, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst)) ∧
      (postConv = true →
        o_ext = o_t ∧ (∀ q, o_t.flatten.count q + postOldOut.count q ≤ t.allOutKeys.count q) ∧
        PostDoneIdem (P.fm m) post postOldOut postNewOut postOverwrite) ∧
      (∀ m₁, ¬ SlotMapHasKeys m₁ postOldOut → PureRelayEq (post m₁) m₁) ∧
      (∀ m₁, (postWrapBypassSig postOldOut postNewOut postOverwrite).DoneAt m₁ → PureRelayEq (post m₁) m₁) ∧
      (∀ m₁ F, SlotMapDisjoint m₁ F →
        SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) →
        (∀ k ∈ F, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst) →
        SlotMapHasKeys m₁ postOldOut →
        ∃ m₂, PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧
          SlotMapDisjoint m₂ F ∧
          (∀ k ∈ t.guardKeys, (m₂ k).isSome = (m₁ k).isSome) ∧
          PostDoneIdem m₂ post postOldOut postNewOut postOverwrite ∧
          (∀ k ∈ postOverwrite, ∃ q ∈ postNewOut, q.1 = k ∧
            ∃ a : ctx.carrier q.2, m₂ k = some ⟨q.2, a⟩))) := by
  intro post' ⟨h1, hne, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, hno_coll, h13, h14, h15, hno_done, h16⟩
  obtain ⟨ft, gt, it, wt, _, _, brt, _, aot, _, _⟩ := BackTree.perm_props P t
  have gin_t := BackTree.perm_guardInKeys P t
  have pop_t := BackTree.perm_postOldOutPairs P t
  have h_sig : postWrapBypassSig (postOldOut.map P.fp) (postNewOut.map P.fp) (postOverwrite.map P.fk) =
      P.fb (postWrapBypassSig postOldOut postNewOut postOverwrite) := by
    cases postOverwrite <;>
      simp [postWrapBypassSig, BackTreePermSpec.fb, BypassSig.map, List.map_map, Function.comp_def, P.fp_fst]
  have h_old_fst : (postOldOut.map P.fp).map Prod.fst = (postOldOut.map Prod.fst).map P.fk := by
    simp [List.map_map, Function.comp_def, P.fp_fst]
  have h_new_fst : (postNewOut.map P.fp).map Prod.fst = (postNewOut.map Prod.fst).map P.fk := by
    simp [List.map_map, Function.comp_def, P.fp_fst]
  have h_nt_fst : ((n_t.map P.fp).flatten.map Prod.fst) = (n_t.flatten.map Prod.fst).map P.fk := by
    simp [BackKeyTree.flatten_map, List.map_map, Function.comp_def, P.fp_fst]
  have h_w : postInternal.map P.fk ++ postOverwrite.map P.fk ++ (postNewOut.map P.fp).map Prod.fst =
      (postInternal ++ postOverwrite ++ postNewOut.map Prod.fst).map P.fk := by
    rw [h_new_fst, List.map_append, List.map_append]
  refine ⟨by simpa using h1,
    (fun hno => by
      have hm := hne (by simpa only [ne_eq, List.map_eq_nil_iff] using hno)
      simpa only [ne_eq, List.map_eq_nil_iff] using hm),
    (nodup_map_inj_iff P.fk_inj _).mp (h_old_fst ▸ h2),
    (fun k hk => by
      have hm := h3 (P.fk k) (List.mem_map.mpr ⟨k, hk, rfl⟩)
      rw [h_old_fst, P.mem_map_fk_iff] at hm; simpa only [P.fk_inv] using hm),
    (fun p hp hc => h4 (P.fp p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      (by rw [P.fp_fst, it, gin_t, ← List.map_append]; exact List.mem_map.mpr ⟨p.1, hc, rfl⟩)),
    (fun p hp hc => h5 (P.fp p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      (by rw [P.fp_fst, h_nt_fst]; exact List.mem_map.mpr ⟨p.1, hc, rfl⟩)),
    (fun p hp => let ⟨ha, hb, hcw⟩ := h6 (P.fp p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      ⟨fun hc => ha (by rw [P.fp_fst, it]; exact List.mem_map.mpr ⟨p.1, hc, rfl⟩),
       fun hfp => by
         have hb' := hb (by rw [P.fp_fst, ft]; exact List.mem_map.mpr ⟨p.1, hfp, rfl⟩)
         rw [aot] at hb'; simp only [List.map_map, Function.comp_def, P.fp_fst, List.mem_map] at hb'
         obtain ⟨q, hq, hqe⟩ := hb'
         exact List.mem_map.mpr ⟨q, hq, P.fk_inj (P.fp_fst p ▸ hqe)⟩,
       fun hempty hc => by
         have hempty' : (postOverwrite.map P.fk).isEmpty = true := by cases postOverwrite <;> simp at hempty ⊢
         exact hcw hempty' (by rw [P.fp_fst, wt]; exact List.mem_map.mpr ⟨p.1, hc, rfl⟩)⟩),
    (fun p hp hc => h7 (P.fp p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      (by rw [P.fp_fst, h_nt_fst]; exact List.mem_map.mpr ⟨p.1, hc, rfl⟩)),
    (fun p hp q hq heq => P.fp_inj
      (h8 (P.fp p) (List.mem_map.mpr ⟨p, hp, rfl⟩) (P.fp q) (aot ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
        (by simp only [P.fp_fst, heq]))),
    (fun k hk p hp heq => by
      have hc := h9 (P.fk k) (List.mem_map.mpr ⟨k, hk, rfl⟩) (P.fp p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
        (by rw [P.fp_fst, heq])
      simpa only [aot, list_count_map_swap_gen _ P.fp_inv, P.fp_inv] using hc),
    (fun q => by simpa only [aot, list_count_map_swap_gen _ P.fp_inv, P.fp_inv] using h11 (P.fp q)),
    (fun q hq => by
      simpa only [aot, list_count_map_swap_gen _ P.fp_inv, P.fp_inv]
        using h12 (P.fp q) (List.mem_map.mpr ⟨q, hq, rfl⟩)),
    (fun p hp q hq hk heq m' ⟨a, hm'⟩ hhas => by
      have hm_old : p.1 ∈ postOldOut.map Prod.fst := by
        have hm := h3 (P.fk p.1) (List.mem_map.mpr ⟨p.1, hk, rfl⟩)
        rw [h_old_fst, P.mem_map_fk_iff] at hm; simpa only [P.fk_inv] using hm
      obtain ⟨r, hr, hrp⟩ := List.mem_map.mp hm_old
      have hq_ty : (P.fp q).2 = q.2 := by
        have h := hfp_post (List.ne_nil_of_mem hk) r hr q.2
        rw [hrp, heq] at h; exact h
      have h0 := hno_coll (P.fp p) (pop_t ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
        (P.fp q) (List.mem_map.mpr ⟨q, hq, rfl⟩) (List.mem_map.mpr ⟨p.1, hk, (P.fp_fst p).symm⟩)
        (by simp only [P.fp_fst, heq])
        (P.fm m') (by rw [hq_ty]; exact ⟨a, by simpa [P.fp_fst, P.fm_apply, P.fk_inv] using hm'⟩)
      exact h0 ((P.hasKey_iff (P.fm m') p).mpr (by simpa only [P.fm_inv] using hhas))),
    (fun hc => let ⟨ha, ha2, hb, hcd, hd, hbp⟩ := h13 hc
      ⟨(P.disjoint_map_fk_iff _ _).mp (h_old_fst ▸ ha),
       (by cases postOverwrite <;>
         simp only [List.map_nil, List.isEmpty_nil, List.map_cons, List.isEmpty_cons,
           Bool.false_eq_true, ↓reduceIte] at ha2 ⊢
           · exact (P.disjoint_map_fk_iff _ _).mp (h_new_fst ▸ ha2)
           · exact fun k hk => by cases hk),
       fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv, P.fp_inv] using hb (P.fp q),
       fun q => by simpa only [aot, BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv, P.fp_inv] using hcd (P.fp q),
       fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv, P.fp_inv] using hd (P.fp q),
       fun b hb_mem =>
         (hbp (P.fb b) (brt ▸ List.mem_map.mpr ⟨b, hb_mem, rfl⟩)).elim
           (fun hdn => Or.inl ((P.doneAt_perm_iff m b).mp hdn))
           (fun hni => Or.inr fun k hk hc => hni (P.fk k)
             (by rw [P.fb_guardKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩)
             (h_w ▸ List.mem_map.mpr ⟨k, hc, rfl⟩))⟩),
    (fun hc => let ⟨ha, hb, hcd⟩ := h14 hc
      ⟨by rw [← BackTreePermSpec.backKeyTree_map_inv P o_ext, ha, BackTreePermSpec.backKeyTree_map_inv P],
       fun q => by simpa only [aot, BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv, P.fp_inv] using hb (P.fp q),
       (P.postDoneIdem_perm_iff m post postOldOut postNewOut postOverwrite).mp hcd⟩),
    (fun m₁ hnh => by
      have hnh' : ¬ SlotMapHasKeys (P.fm m₁) (postOldOut.map P.fp) := fun h => hnh (by
        have h' := (P.hasKeys_map_fp_iff (P.fm m₁) postOldOut).mp h
        simpa only [P.fm_inv] using h')
      have h0 := (P.pureRelayEq_perm_iff post (P.fm m₁) (P.fm m₁)).mp (h15 _ hnh')
      simpa only [P.fm_inv] using h0),
    (fun m₁ hdn => by
      have hdn' : (postWrapBypassSig (postOldOut.map P.fp) (postNewOut.map P.fp) (postOverwrite.map P.fk)).DoneAt
          (P.fm m₁) := by
        rw [h_sig]
        exact (P.doneAt_perm_iff (P.fm m₁) _).mpr (by simpa [P.fm_inv] using hdn)
      simpa only [P.fm_inv] using
        (P.pureRelayEq_perm_iff post (P.fm m₁) (P.fm m₁)).mp (hno_done _ hdn')),
    (fun m₁ F hFd hFd2 hni hhas => by
      have hFd1 : SlotMapDisjoint (P.fm m₁) (F.map P.fk) :=
        (P.disjoint_map_fk_iff _ _).mpr (by simpa [P.fm_inv] using hFd)
      have hFd21 : SlotMapDisjoint (P.fm m₁)
          (if (postOverwrite.map P.fk).isEmpty then (postNewOut.map P.fp).map Prod.fst else []) := by
        cases postOverwrite <;>
          simp only [List.map_nil, List.isEmpty_nil, List.map_cons, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte] at hFd2 ⊢
        · rw [h_new_fst]
          exact (P.disjoint_map_fk_iff (P.fm m₁) (postNewOut.map Prod.fst)).mpr
            (by simpa [P.fm_inv] using hFd2)
        · exact fun k hk => by cases hk
      have hni1 : ∀ k ∈ F.map P.fk, k ∉ postInternal.map P.fk ++ postOverwrite.map P.fk ++ (postNewOut.map P.fp).map Prod.fst :=
        fun k hk hc => by rw [P.mem_map_fk_iff] at hk; rw [h_w, P.mem_map_fk_iff] at hc; exact hni _ hk hc
      have hhas1 : SlotMapHasKeys (P.fm m₁) (postOldOut.map P.fp) :=
        (P.hasKeys_map_fp_iff _ _).mpr (by simpa [P.fm_inv] using hhas)
      obtain ⟨m₂, hp', he', hF', hgk', hid', hov'⟩ := h16 _ _ hFd1 hFd21 hni1 hhas1
      have hp''' := (P.pureRelayEq_perm_iff post (P.fm m₁) m₂).mp hp'
      simp only [P.fm_inv] at hp'''
      have he'' := (P.extendsExcept_perm_iff postOverwrite (P.fm m₁) m₂).mp he'
      simp only [P.fm_inv] at he''
      refine ⟨P.fm m₂, hp''', he'', (P.disjoint_map_fk_iff _ _).mp hF',
        (fun k hk => by
          have h0 := hgk' (P.fk k) (gt ▸ List.mem_map.mpr ⟨k, hk, rfl⟩)
          rw [P.fm_apply]; rwa [P.fm_apply, P.fk_inv] at h0),
        (P.postDoneIdem_perm_iff m₂ post postOldOut postNewOut postOverwrite).mp hid',
        (fun k hk => by
          obtain ⟨q', hq', hq'k, a, ha⟩ := hov' (P.fk k) (List.mem_map.mpr ⟨k, hk, rfl⟩)
          rw [List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
          have hqk : q.1 = k := P.fk_inj (P.fp_fst q ▸ hq'k)
          have hm_old : k ∈ postOldOut.map Prod.fst := by
            have hm := h3 (P.fk k) (List.mem_map.mpr ⟨k, hk, rfl⟩)
            rw [h_old_fst, P.mem_map_fk_iff] at hm; simpa only [P.fk_inv] using hm
          obtain ⟨r, hr, hrk⟩ := List.mem_map.mp hm_old
          have hq_ty : (P.fp q).2 = q.2 := by
            have h := hfp_post (List.ne_nil_of_mem hk) r hr q.2
            rw [hrk, ← hqk] at h; exact h
          refine ⟨q, hq, hqk, ?_⟩
          rw [← hq_ty]; exact ⟨a, by rw [P.fm_apply]; exact ha⟩)⟩)⟩

private theorem perm_scopedPreWrap_pure_imp {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (wrapFn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (coercions cs_rem : List (BackSlotKey × SymTy × SymTy)) (t : BackTree ctx GF)
    (n_ext n_t : BackKeyTree)
    (preOf : SlotValMap ctx → SlotValMap ctx) (restoreOf : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx) :
    let wrapFn' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m₀ => do let x ← wrapFn (P.fm m₀); pure (P.fm x)
    let preOf' : SlotValMap ctx → SlotValMap ctx := fun m₀ => P.fm (preOf (P.fm m₀))
    let restoreOf' : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx :=
      fun m₀ m' => P.fm (restoreOf (P.fm m₀) (P.fm m'))
    (((coercions.map P.fc).map Prod.fst).Nodup ∧
      (∀ c ∈ coercions.map P.fc, c.2.1 ≠ c.2.2) ∧
      (∀ c ∈ coercions.map P.fc, c.1 ∉ (t.perm P).internalKeys ++ (t.perm P).writtenKeys ++ (t.perm P).guardKeys) ∧
      (∀ c ∈ coercions.map P.fc, ∀ q ∈ (t.perm P).allOutKeys, c.1 ≠ q.1) ∧
      (∀ b ∈ (t.perm P).bypassReqs, ∀ k ∈ b.doneKeys, k ∉ (coercions.map P.fc).map Prod.fst) ∧
      (∀ c ∈ cs_rem.map P.fc, c ∈ coercions.map P.fc ∧ (c.1, c.2.2) ∈ (n_t.map P.fp).flatten) ∧
      (∀ c ∈ coercions.map P.fc, (c.1, c.2.2) ∈ (n_t.map P.fp).flatten → c ∈ cs_rem.map P.fc) ∧
      ((cs_rem.map P.fc).map Prod.fst).Nodup ∧
      (∀ c ∈ coercions.map P.fc, ∀ p ∈ (n_t.map P.fp).flatten, p.1 = c.1 → p = (c.1, c.2.2)) ∧
      (∀ c ∈ coercions.map P.fc, (n_t.map P.fp).flatten.count (c.1, c.2.2) ≤ 1) ∧
      (∀ q, (n_ext.map P.fp).flatten.count q + ((cs_rem.map P.fc).map fun c => (c.1, c.2.2)).count q =
            (n_t.map P.fp).flatten.count q + ((cs_rem.map P.fc).map fun c => (c.1, c.2.1)).count q) ∧
      (∀ m₀, wrapFn' m₀ = (do let m' ← (t.perm P).fn (preOf' m₀); pure (restoreOf' m₀ m'))) ∧
      (∀ m₀ k, k ∉ (coercions.map P.fc).map Prod.fst → preOf' m₀ k = m₀ k) ∧
      (∀ m₀, ∀ c ∈ coercions.map P.fc, preOf' m₀ c.1 = none ↔ m₀ c.1 = none) ∧
      (∀ m₀ m', SlotMapExtends (preOf' m₀) m' → (∀ c ∈ coercions.map P.fc, m' c.1 = preOf' m₀ c.1) →
        (∀ k, k ∉ (coercions.map P.fc).map Prod.fst → restoreOf' m₀ m' k = m' k) ∧
        (∀ c ∈ coercions.map P.fc, restoreOf' m₀ m' c.1 = m₀ c.1))) →
    ((coercions.map Prod.fst).Nodup ∧
      (∀ c ∈ coercions, c.2.1 ≠ c.2.2) ∧
      (∀ c ∈ coercions, c.1 ∉ t.internalKeys ++ t.writtenKeys ++ t.guardKeys) ∧
      (∀ c ∈ coercions, ∀ q ∈ t.allOutKeys, c.1 ≠ q.1) ∧
      (∀ b ∈ t.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ coercions.map Prod.fst) ∧
      (∀ c ∈ cs_rem, c ∈ coercions ∧ (c.1, c.2.2) ∈ n_t.flatten) ∧
      (∀ c ∈ coercions, (c.1, c.2.2) ∈ n_t.flatten → c ∈ cs_rem) ∧
      (cs_rem.map Prod.fst).Nodup ∧
      (∀ c ∈ coercions, ∀ p ∈ n_t.flatten, p.1 = c.1 → p = (c.1, c.2.2)) ∧
      (∀ c ∈ coercions, n_t.flatten.count (c.1, c.2.2) ≤ 1) ∧
      (∀ q, n_ext.flatten.count q + (cs_rem.map fun c => (c.1, c.2.2)).count q =
            n_t.flatten.count q + (cs_rem.map fun c => (c.1, c.2.1)).count q) ∧
      (∀ m₀, wrapFn m₀ = (do let m' ← t.fn (preOf m₀); pure (restoreOf m₀ m'))) ∧
      (∀ m₀ k, k ∉ coercions.map Prod.fst → preOf m₀ k = m₀ k) ∧
      (∀ m₀, ∀ c ∈ coercions, preOf m₀ c.1 = none ↔ m₀ c.1 = none) ∧
      (∀ m₀ m', SlotMapExtends (preOf m₀) m' → (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1) →
        (∀ k, k ∉ coercions.map Prod.fst → restoreOf m₀ m' k = m' k) ∧
        (∀ c ∈ coercions, restoreOf m₀ m' c.1 = m₀ c.1))) := by
  intro wrapFn' preOf' restoreOf' ⟨h1, h1ne, h2, h3, hbp, h3a, h3b, h3c, h3d, h3e, h4, h5, h6, h7, h8⟩
  obtain ⟨_, gt, it, wt, _, _, brt, _, aot, _, _⟩ := BackTree.perm_props P t
  have hc_fst : (coercions.map P.fc).map Prod.fst = (coercions.map Prod.fst).map P.fk := by
    simp [List.map_map, Function.comp_def, P.fc_fst]
  have hcr_fst : (cs_rem.map P.fc).map Prod.fst = (cs_rem.map Prod.fst).map P.fk := by
    simp [List.map_map, Function.comp_def, P.fc_fst]
  have hm1 : ((cs_rem.map P.fc).map fun c => (c.1, c.2.2)) = (cs_rem.map fun c => (c.1, c.2.2)).map P.fp := by
    simp [List.map_map, Function.comp_def, P.fc_snd2]
  have hm2 : ((cs_rem.map P.fc).map fun c => (c.1, c.2.1)) = (cs_rem.map fun c => (c.1, c.2.1)).map P.fp := by
    simp [List.map_map, Function.comp_def, P.fc_snd1]
  refine ⟨(nodup_map_inj_iff P.fk_inj _).mp (hc_fst ▸ h1),
    fun c hc heq => h1ne (P.fc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      (congrArg Prod.snd ((P.fc_snd1 c).trans ((congrArg (fun τ => P.fp (c.1, τ)) heq).trans (P.fc_snd2 c).symm))),
    fun c hc hc_mem => h2 (P.fc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      (by rw [P.fc_fst, it, wt, gt, ← List.map_append, ← List.map_append]; exact List.mem_map.mpr ⟨c.1, hc_mem, rfl⟩),
    fun c hc q hq heq => h3 (P.fc c) (List.mem_map.mpr ⟨c, hc, rfl⟩) (P.fp q)
      (aot ▸ List.mem_map.mpr ⟨q, hq, rfl⟩) (by rw [P.fc_fst, P.fp_fst, heq]),
    fun b hb k hk hc => hbp (P.fb b) (brt ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
      (P.fk k) (by rw [P.fb_doneKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩)
      (hc_fst ▸ List.mem_map.mpr ⟨k, hc, rfl⟩),
    fun c hc => by
      obtain ⟨ha, hb⟩ := h3a (P.fc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      rw [P.mem_map_fc_iff, P.fc_inv] at ha
      rw [P.fc_snd2 c, BackKeyTree.flatten_map, P.mem_map_fp_iff, P.fp_inv] at hb
      exact ⟨ha, hb⟩,
    fun c hc hm => by
      have hm' := h3b (P.fc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
        (by rw [P.fc_snd2 c, BackKeyTree.flatten_map]; exact List.mem_map.mpr ⟨(c.1, c.2.2), hm, rfl⟩)
      rw [P.mem_map_fc_iff] at hm'; simpa only [P.fc_inv] using hm',
    (nodup_map_inj_iff P.fk_inj _).mp (hcr_fst ▸ h3c),
    fun c hc p hp heq => P.fp_inj (by
      have h0 := h3d (P.fc c) (List.mem_map.mpr ⟨c, hc, rfl⟩) (P.fp p)
        (BackKeyTree.flatten_map P.fp n_t ▸ List.mem_map.mpr ⟨p, hp, rfl⟩) (by rw [P.fp_fst, P.fc_fst, heq])
      rwa [← P.fc_snd2 c]),
    fun c hc => by
      have h0 := h3e (P.fc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      rwa [P.fc_snd2 c, BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv, P.fp_inv] at h0,
    fun q => by
      have h4q := h4 (P.fp q); rw [hm1, hm2] at h4q
      simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv, P.fp_inv] using h4q,
    fun m₀ => by
      have hfn := h5 (P.fm m₀)
      rw [BackTree.perm_fn] at hfn
      have hfn' : (do let x ← wrapFn m₀; Pure.pure (P.fm x)) =
          (do let x ← t.fn (preOf m₀); Pure.pure (P.fm (restoreOf m₀ x))) := by
        simpa only [wrapFn', preOf', restoreOf', P.fm_inv, bind_assoc, pure_bind] using hfn
      have hfn'' := congrArg (· >>= fun (y : SlotValMap ctx) => Pure.pure (P.fm y)) hfn'
      simp only [bind_assoc, pure_bind, P.fm_inv, bind_pure] at hfn''
      exact hfn'',
    fun m₀ k hk => by
      have hnot_m : P.fk k ∉ (coercions.map P.fc).map Prod.fst := fun hc => by
        rw [hc_fst, P.mem_map_fk_iff] at hc; exact hk (by simpa only [P.fk_inv] using hc)
      have h1' := h6 (P.fm m₀) (P.fk k) hnot_m
      simpa only [preOf', P.fm_apply, P.fk_inv, P.fm_inv] using h1',
    fun m₀ c hc => by
      have h1' := h7 (P.fm m₀) (P.fc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      simpa only [preOf', P.fm_apply, P.fc_fst, P.fk_inv, P.fm_inv] using h1',
    fun m₀ m' hext hm' => by
      have hext1 : SlotMapExtends (preOf' (P.fm m₀)) (P.fm m') :=
        (P.extends_perm_iff _ _).mp (by simpa only [preOf', P.fm_inv] using hext)
      have hm'1 : ∀ c ∈ coercions.map P.fc, (P.fm m') c.1 = preOf' (P.fm m₀) c.1 := fun c hc => by
        rw [P.mem_map_fc_iff] at hc
        simpa only [preOf', P.fm_apply, P.fc_fst, P.fk_inv, P.fm_inv] using hm' (P.fc c) hc
      obtain ⟨ha, hb⟩ := h8 (P.fm m₀) (P.fm m') hext1 hm'1
      refine ⟨fun k hk => ?_, fun c hc => ?_⟩
      · have hnot_m : P.fk k ∉ (coercions.map P.fc).map Prod.fst := fun hmem => by
          rw [hc_fst, P.mem_map_fk_iff] at hmem; exact hk (by simpa only [P.fk_inv] using hmem)
        have ha' := ha (P.fk k) hnot_m
        simpa only [restoreOf', P.fm_apply, P.fk_inv, P.fm_inv] using ha'
      · have hb' := hb (P.fc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
        simpa only [restoreOf', P.fm_apply, P.fc_fst, P.fk_inv, P.fm_inv] using hb'⟩

/-- Bidirectional key/type permutation transport on `BackTreeRun` across all 7 `BackTree` constructors. -/
theorem BackTreeRun_perm_iff {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes') :
    ∀ (t : BackTree ctx GF),
      (∀ p ∈ t.postOldOutPairs, ∀ τ, (P.fp (p.1, τ)).2 = τ ∧ (P.fp (P.fk p.1, τ)).2 = τ) →
      ∀ (m : SlotValMap ctx) (need unemOut : BackKeyTree) (done : Bool),
        BackTreeRun env ctx bridge L' γt slotRes' MSpecs m (t.perm P) need unemOut done ⊣⊢@{IProp GF}
          BackTreeRun env ctx bridge L γt slotRes MSpecs (P.fm m) t (need.map P.fp) (unemOut.map P.fp) done := by
  intro t
  induction t with
  | leaf u =>
    intro _ m need unemOut done
    have hneed_iff : need = .leaf (u.inKeys.map P.fp) ↔ need.map P.fp = .leaf u.inKeys :=
      ⟨by rintro rfl; simp [BackKeyTree.map, List.map_map, Function.comp_def, P.fp_inv],
       fun hm => by rw [← BackTreePermSpec.backKeyTree_map_inv P need, hm]; rfl⟩
    have huo_iff : unemOut = .leaf (u.outKeys.map P.fp) ↔ unemOut.map P.fp = .leaf u.outKeys :=
      ⟨by rintro rfl; simp [BackKeyTree.map, List.map_map, Function.comp_def, P.fp_inv],
       fun hm => by rw [← BackTreePermSpec.backKeyTree_map_inv P unemOut, hm]; rfl⟩
    have hidem_iff :
        (∀ m₀, SlotMapAllFired m₀ (u.firedSet.map P.fk) →
          PureRelayEq (do let x ← u.fn (P.fm m₀); pure (P.fm x)) m₀) ↔
        (∀ m₀, SlotMapAllFired m₀ u.firedSet → PureRelayEq (u.fn m₀) m₀) :=
      ⟨fun h m₀ hm₀ => by
         have hm1 : SlotMapAllFired (P.fm m₀) (u.firedSet.map P.fk) :=
           (P.allFired_map_fk_iff _ _).mpr (by simpa [P.fm_inv] using hm₀)
         have h1 := (P.pureRelayEq_perm_iff u.fn (P.fm m₀) (P.fm m₀)).mp (h _ hm1)
         simpa only [P.fm_inv] using h1,
       fun h m₀ hm₀ => (P.pureRelayEq_perm_iff u.fn m₀ m₀).mpr (h _ ((P.allFired_map_fk_iff _ _).mp hm₀))⟩
    cases done
    · rw [BackTree.perm_leaf]; unfold BackTreeRun
      refine BI.sep_congr (BI.pure_congr (and_congr hneed_iff (and_congr huo_iff (P.disjoint_map_fk_iff _ _))))
        (BI.sep_congr .rfl ?_)
      constructor
      · have hfwd := LeafReadySpec_perm_fwd MSpecs P.symm
          { fn := fun m => do let m' ← u.fn (P.fm m); pure (P.fm m')
            firedSet := u.firedSet.map P.fk, internalKeys := u.internalKeys.map P.fk
            inKeys := u.inKeys.map P.fp, outKeys := u.outKeys.map P.fp
            held := u.held, post := u.post }
        simpa only [BackTreePermSpec.symm, List.map_map, Function.comp_def, P.fk_inv, P.fp_inv,
          List.map_id', bind_assoc, pure_bind, P.fm_inv, bind_pure] using hfwd
      · exact LeafReadySpec_perm_fwd MSpecs P u
    · rw [BackTree.perm_leaf]; unfold BackTreeRun LeafFiredState
      have hn_nil : need.flatten = [] ↔ (need.map P.fp).flatten = [] := by
        rw [BackKeyTree.flatten_map, List.map_eq_nil_iff]
      have ho_nil : unemOut.flatten = [] ↔ (unemOut.map P.fp).flatten = [] := by
        rw [BackKeyTree.flatten_map, List.map_eq_nil_iff]
      exact BI.sep_congr (BI.pure_congr (by simp only [hn_nil, ho_nil]))
        (BI.sep_congr (BI.pure_congr (and_congr (P.allFired_map_fk_iff _ _) hidem_iff)) .rfl)
  | compose t₁ t₂ ih₁ ih₂ =>
    intro hcompat m need unemOut done
    have hc1 : ∀ p ∈ t₁.postOldOutPairs, ∀ τ, (P.fp (p.1, τ)).2 = τ ∧ (P.fp (P.fk p.1, τ)).2 = τ :=
      fun p hp => hcompat p (List.mem_append_left _ hp)
    have hc2 : ∀ p ∈ t₂.postOldOutPairs, ∀ τ, (P.fp (p.1, τ)).2 = τ ∧ (P.fp (P.fk p.1, τ)).2 = τ :=
      fun p hp => hcompat p (List.mem_append_right _ hp)
    have hg21 := perm_guard_none_written_iff P m t₂ t₁
    have hg12 := perm_guard_none_written_iff P m t₁ t₂
    have hb21 := perm_bypass_ready_or_written_iff P m t₂ t₁
    have hb12 := perm_bypass_ready_or_written_iff P m t₁ t₂
    rw [BackTree.perm_compose]; unfold BackTreeRun; constructor
    · iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hd, h1, h2, h3, h4⟩, H1, H2⟩
      iexists (n₁.map P.fp), (n₂.map P.fp), (o₁.map P.fp), (o₂.map P.fp), d₁, d₂
      isplitr; · ipureintro; exact ⟨rfl, rfl, hd, hg21.mp h1, hg12.mp h2, hb21.mp h3, hb12.mp h4⟩
      isplitl [H1]; · iapply (ih₁ hc1 m n₁ o₁ d₁).1; iexact H1
      · iapply (ih₂ hc2 m n₂ o₂ d₂).1; iexact H2
    · iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨hn, ho, hd, h1, h2, h3, h4⟩, H1, H2⟩
      iexists (n₁.map P.fp), (n₂.map P.fp), (o₁.map P.fp), (o₂.map P.fp), d₁, d₂
      isplitr; · ipureintro; refine ⟨?_, ?_, hd, hg21.mpr h1, hg12.mpr h2, hb21.mpr h3, hb12.mpr h4⟩
                 · rw [← BackTreePermSpec.backKeyTree_map_inv P need, hn]; rfl
                 · rw [← BackTreePermSpec.backKeyTree_map_inv P unemOut, ho]; rfl
      isplitl [H1]; · iapply (ih₁ hc1 m (n₁.map P.fp) (o₁.map P.fp) d₁).2; irevert H1; simp only [BackTreePermSpec.backKeyTree_map_inv P]; iintro H1; iexact H1
      · iapply (ih₂ hc2 m (n₂.map P.fp) (o₂.map P.fp) d₂).2; irevert H2; simp only [BackTreePermSpec.backKeyTree_map_inv P]; iintro H2; iexact H2
  | seq t₁ t₂ ih₁ ih₂ =>
    obtain ⟨_, _, i1, _, _, _, _, _, _, _, _⟩ := BackTree.perm_props P t₁
    obtain ⟨_, _, _, _, _, _, _, _, o2, _, _⟩ := BackTree.perm_props P t₂
    intro hcompat m need unemOut done
    have hc1 : ∀ p ∈ t₁.postOldOutPairs, ∀ τ, (P.fp (p.1, τ)).2 = τ ∧ (P.fp (P.fk p.1, τ)).2 = τ :=
      fun p hp => hcompat p (List.mem_append_left _ hp)
    have hc2 : ∀ p ∈ t₂.postOldOutPairs, ∀ τ, (P.fp (p.1, τ)).2 = τ ∧ (P.fp (P.fk p.1, τ)).2 = τ :=
      fun p hp => hcompat p (List.mem_append_right _ hp)
    have hg21 := perm_guard_none_written_iff P m t₂ t₁
    have hg12 := perm_guard_none_written_iff P m t₁ t₂
    have hb21 := perm_bypass_ready_or_written_iff P m t₂ t₁
    have hb12 := perm_bypass_ready_or_written_iff P m t₁ t₂
    have hio : (∀ k ∈ (t₁.perm P).internalKeys, k ∉ (t₂.perm P).allOutKeys.map Prod.fst) ↔
        (∀ k ∈ t₁.internalKeys, k ∉ t₂.allOutKeys.map Prod.fst) := by
      rw [i1, o2]; constructor
      · intro h k hk hc; rw [List.mem_map] at hc; rcases hc with ⟨q, hq, rfl⟩
        exact h _ (List.mem_map.mpr ⟨q.1, hk, rfl⟩)
          (List.mem_map.mpr ⟨P.fp q, List.mem_map.mpr ⟨q, hq, rfl⟩, P.fp_fst q⟩)
      · intro h k hk hc; rw [P.mem_map_fk_iff] at hk; rw [List.mem_map] at hc; rcases hc with ⟨q, hq, rfl⟩
        rw [P.mem_map_fp_iff] at hq
        exact h _ hk (List.mem_map.mpr ⟨P.fp q, hq, P.fp_fst q⟩)
    rw [BackTree.perm_seq]; unfold BackTreeRun; constructor
    · iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hd, h1, h2, h3, h4, h5, h6⟩, H1, H2⟩
      iexists (n₁.map P.fp), (n₂.map P.fp), (o₁.map P.fp), (o₂.map P.fp), d₁, d₂
      isplitr
      · ipureintro
        refine ⟨rfl, rfl, hd, hg21.mp h1, hg12.mp h2, hb21.mp h3, hb12.mp h4, (fun p hp q hq heq => ?_), hio.mp h6⟩
        rw [BackKeyTree.flatten_map, List.mem_map] at hp; rcases hp with ⟨a, ha, rfl⟩
        have heq' : a.1 = (P.fp q).1 := by
          have := congrArg P.fk heq; simpa only [P.fp_fst, P.fk_inv] using this
        exact h5 a ha (P.fp q) (o2 ▸ List.mem_map.mpr ⟨q, hq, rfl⟩) heq'
      isplitl [H1]; · iapply (ih₁ hc1 m n₁ o₁ d₁).1; iexact H1
      · iapply (ih₂ hc2 m n₂ o₂ d₂).1; iexact H2
    · iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨hn, ho, hd, h1, h2, h3, h4, h5, h6⟩, H1, H2⟩
      iexists (n₁.map P.fp), (n₂.map P.fp), (o₁.map P.fp), (o₂.map P.fp), d₁, d₂
      isplitr
      · ipureintro
        refine ⟨?_, ?_, hd, hg21.mpr h1, hg12.mpr h2, hb21.mpr h3, hb12.mpr h4, (fun p hp q hq heq => ?_), hio.mpr h6⟩
        · rw [← BackTreePermSpec.backKeyTree_map_inv P need, hn]; rfl
        · rw [← BackTreePermSpec.backKeyTree_map_inv P unemOut, ho]; rfl
        · rw [BackKeyTree.flatten_map, List.mem_map] at hp; rw [o2, List.mem_map] at hq
          rcases hp with ⟨a, ha, rfl⟩; rcases hq with ⟨b, hb, rfl⟩
          exact h5 a ha b hb (P.fk_inj (by simpa only [P.fp_fst] using heq))
      isplitl [H1]; · iapply (ih₁ hc1 m (n₁.map P.fp) (o₁.map P.fp) d₁).2; irevert H1; simp only [BackTreePermSpec.backKeyTree_map_inv P]; iintro H1; iexact H1
      · iapply (ih₂ hc2 m (n₂.map P.fp) (o₂.map P.fp) d₂).2; irevert H2; simp only [BackTreePermSpec.backKeyTree_map_inv P]; iintro H2; iexact H2
  | preWrap pre preNewIn preOldIn preFired preInternal t ih =>
    let pre' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m => do let m' ← pre (P.fm m); pure (P.fm m')
    intro hcompat m need unemOut done
    cases done
    · have hconv_iff : ∀ preConv : Bool,
          (if preConv then iprop(emp) else
            □ iprop(∀ (m₀ m' : SlotValMap ctx),
              ⌜PureRelayEq (pre' m₀) m' ∧ SlotMapExtends m₀ m' ∧
                SlotMapDisjoint m₀ (preFired.map P.fk) ∧ SlotMapHasKeys m₀ (preNewIn.map P.fp)⌝ -∗
              WireSlotBag env ctx bridge L' γt slotRes' (preNewIn.map P.fp) m₀ -∗
              WireSlotBag env ctx bridge L' γt slotRes' (preOldIn.map P.fp) m')) ⊣⊢@{IProp GF}
          (if preConv then iprop(emp) else
            □ iprop(∀ (m₀ m' : SlotValMap ctx),
              ⌜PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
                SlotMapDisjoint m₀ preFired ∧ SlotMapHasKeys m₀ preNewIn⌝ -∗
              WireSlotBag env ctx bridge L γt slotRes preNewIn m₀ -∗
              WireSlotBag env ctx bridge L γt slotRes preOldIn m')) := by
        intro preConv; cases preConv
        · simp only [Bool.false_eq_true, ↓reduceIte]; constructor
          · iintro #Hc; imodintro; iintro %m₀ %m' %⟨hp, he, hdisj, hh⟩ Hin
            irevert Hin; rw [← P.fm_inv m₀]; iintro Hin
            ihave Hin' := (BackTreePermSpec.wireSlotBag_perm_iff P (P.fm m₀) preNewIn).1 $$ Hin
            ihave Hout' := Hc $$ %(P.fm m₀) %(P.fm m') [] Hin'
            · ipureintro
              refine ⟨(by dsimp only [pre']; rw [P.fm_inv, hp, LawfulMonad.pure_bind]; rfl),
                (P.extends_perm_iff _ _).mp he,
                (P.disjoint_map_fk_iff (P.fm m₀) preFired).mpr (by simpa only [P.fm_inv] using hdisj),
                (P.hasKeys_map_fp_iff (P.fm m₀) preNewIn).mpr (by simpa only [P.fm_inv] using hh)⟩
            ihave Hout'' := (BackTreePermSpec.wireSlotBag_perm_iff P (P.fm m') preOldIn).2 $$ Hout'
            irevert Hout''; rw [P.fm_inv]; iintro Hout''; iexact Hout''
          · iintro #Hc; imodintro; iintro %m₀ %m' %⟨hp, he, hdisj, hh⟩ Hin
            ihave Hin' := (BackTreePermSpec.wireSlotBag_perm_iff P m₀ preNewIn).2 $$ Hin
            ihave Hout' := Hc $$ %(P.fm m₀) %(P.fm m') [] Hin'
            · ipureintro; exact ⟨(P.pureRelayEq_perm_iff pre _ _).mp hp,
                (P.extends_perm_iff _ _).mp he,
                (P.disjoint_map_fk_iff _ _).mp hdisj,
                (P.hasKeys_map_fp_iff _ _).mp hh⟩
            iapply (BackTreePermSpec.wireSlotBag_perm_iff P m' preOldIn).1; iexact Hout'
        · simp only [↓reduceIte]; exact .rfl
      rw [BackTree.perm_preWrap]; unfold BackTreeRun; constructor
      · iintro ⟨%preConv, %n_ext, %n_t, %o_t, %d_t, %⟨rfl, rfl, hp_rest⟩, Hconv, Ht⟩
        iexists preConv, (n_ext.map P.fp), (n_t.map P.fp), (o_t.map P.fp), d_t
        isplitr
        · ipureintro; exact ⟨rfl, rfl, perm_preWrap_pure_imp P pre preNewIn preOldIn preFired preInternal
            t m preConv (n_ext.map P.fp) (n_t.map P.fp)
            (by simpa only [BackTreePermSpec.backKeyTree_map_inv P] using hp_rest)⟩
        isplitl [Hconv]; · iapply (hconv_iff preConv).1; iexact Hconv
        · iapply (ih hcompat m n_t o_t d_t).1; iexact Ht
      · iintro ⟨%preConv, %n_ext, %n_t, %o_t, %d_t, %⟨hn, ho, hp_rest⟩, Hconv, Ht⟩
        iexists preConv, (n_ext.map P.fp), (n_t.map P.fp), (o_t.map P.fp), d_t
        have hback := perm_preWrap_pure_imp P.symm pre' (preNewIn.map P.fp) (preOldIn.map P.fp)
          (preFired.map P.fk) (preInternal.map P.fk) (t.perm P) (P.fm m) preConv (n_ext.map P.fp) (n_t.map P.fp)
        have hclean : ∀ m₀ : SlotValMap ctx, (do let x ← pre' (P.fm m₀); pure (P.fm x)) = pre m₀ := fun m₀ => by
          simp [pre', P.fm_inv]
        have hperm_symm : (t.perm P).perm P.symm = t := BackTree.perm_symm_involutive P t
        have hrest := hback (by
          rw [hperm_symm]
          simpa only [BackTreePermSpec.symm, List.map_map, Function.comp_def, P.fk_inv, P.fp_inv, List.map_id',
            BackTreePermSpec.backKeyTree_map_inv P, P.fm_inv, hclean] using hp_rest)
        simp only [BackTreePermSpec.symm, P.fm_inv] at hrest
        isplitr
        · ipureintro; refine ⟨?_, ?_, hrest⟩
          · rw [← BackTreePermSpec.backKeyTree_map_inv P need, hn]; rfl
          · rw [← BackTreePermSpec.backKeyTree_map_inv P unemOut, ho]; rfl
        isplitl [Hconv]; · iapply (hconv_iff preConv).2; iexact Hconv
        · iapply (ih hcompat m (n_t.map P.fp) (o_t.map P.fp) d_t).2; irevert Ht; simp only [BackTreePermSpec.backKeyTree_map_inv P]; iintro Ht; iexact Ht
    · rw [BackTree.perm_preWrap]; unfold BackTreeRun
      have hn_nil : need.flatten = [] ↔ (need.map P.fp).flatten = [] := by rw [BackKeyTree.flatten_map, List.map_eq_nil_iff]
      have ho_nil : unemOut.flatten = [] ↔ (unemOut.map P.fp).flatten = [] := by rw [BackKeyTree.flatten_map, List.map_eq_nil_iff]
      have hidem_iff :
          (∀ m_ext, SlotMapAllFired m_ext (preFired.map P.fk) → PureRelayEq (pre' m_ext) m_ext) ↔
          (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext) := by
        constructor
        · intro h m_ext hm
          have hm' := (P.allFired_map_fk_iff (P.fm m_ext) preFired).mpr (by simpa [P.fm_inv] using hm)
          simpa only [P.fm_inv] using (P.pureRelayEq_perm_iff pre (P.fm m_ext) (P.fm m_ext)).mp (h _ hm')
        · intro h m_ext hm
          exact (P.pureRelayEq_perm_iff pre m_ext m_ext).mpr (h _ ((P.allFired_map_fk_iff m_ext preFired).mp hm))
      constructor
      · iintro ⟨%n_t, %o_t, %⟨hn, hne_n, hni_eq, ho, hall, hid⟩, Ht⟩
        iexists (n_t.map P.fp), (o_t.map P.fp)
        isplitr
        · ipureintro
          refine ⟨hn_nil.mp hn,
            (fun n_e n_i he => by
              cases need with
              | preWrap c a b => cases c <;> simp [BackKeyTree.map] at he; exact hne_n a b rfl
              | _ => simp [BackKeyTree.map] at he),
            (fun n_e n_i he => by
              cases need with
              | preWrap c a b => simp [BackKeyTree.map] at he; rcases he with ⟨rfl, _, rfl⟩; rw [hni_eq a b rfl]
              | _ => simp [BackKeyTree.map] at he),
            ho_nil.mp ho, (P.allFired_map_fk_iff m preFired).mp hall, hidem_iff.mp hid⟩
        · iapply (ih hcompat m n_t o_t true).1; iexact Ht
      · iintro ⟨%n_t, %o_t, %⟨hn, hne_n, hni_eq, ho, hall, hid⟩, Ht⟩
        iexists (n_t.map P.fp), (o_t.map P.fp)
        isplitr
        · ipureintro
          refine ⟨hn_nil.mpr (by simpa [BackTreePermSpec.backKeyTree_map_inv P] using hn),
            (fun n_e n_i he => hne_n (n_e.map P.fp) (n_i.map P.fp) (by rw [he]; rfl)),
            (fun n_e n_i he => by
              have hni := hni_eq (n_e.map P.fp) (n_i.map P.fp) (by rw [he]; rfl)
              rw [← BackTreePermSpec.backKeyTree_map_inv P n_i, hni]),
            ho_nil.mpr (by simpa [BackTreePermSpec.backKeyTree_map_inv P] using ho),
            (P.allFired_map_fk_iff m preFired).mpr hall, hidem_iff.mpr hid⟩
        · iapply (ih hcompat m (n_t.map P.fp) (o_t.map P.fp) true).2; irevert Ht; simp only [BackTreePermSpec.backKeyTree_map_inv P]; iintro Ht; iexact Ht
  | postWrap t post postOldOut postNewOut postOverwrite postInternal ih =>
    let post' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m => do let m' ← post (P.fm m); pure (P.fm m')
    intro hcompat m need unemOut done
    have hcompat_t : ∀ p ∈ t.postOldOutPairs, ∀ τ, (P.fp (p.1, τ)).2 = τ ∧ (P.fp (P.fk p.1, τ)).2 = τ :=
      fun p hp τ => hcompat p (by cases postOverwrite <;> simp [BackTree.postOldOutPairs, hp]) τ
    have hfp_post : postOverwrite ≠ [] → ∀ p ∈ postOldOut, ∀ τ, (P.fp (p.1, τ)).2 = τ :=
      fun hne p hp τ => (hcompat p (by cases hpo : postOverwrite with
        | nil => exact absurd hpo hne
        | cons _ _ => simp [BackTree.postOldOutPairs, hp]) τ).1
    have hfp_post_symm : postOverwrite.map P.fk ≠ [] →
        ∀ p' ∈ postOldOut.map P.fp, ∀ τ, (P.symm.fp (p'.1, τ)).2 = τ := fun hne p' hp' τ => by
      rw [List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
      have hne' : postOverwrite ≠ [] := fun h => hne (by simp [h])
      simpa only [BackTreePermSpec.symm, P.fp_fst] using (hcompat p (by cases hpo : postOverwrite with
        | nil => exact absurd hpo hne'
        | cons _ _ => simp [BackTree.postOldOutPairs, hp]) τ).2
    cases done
    · have hconv_iff : ∀ postConv : Bool,
          (if postConv then iprop(emp) else
            □ iprop(∀ (m₁ m₂ : SlotValMap ctx),
              ⌜PureRelayEq (post' m₁) m₂ ∧ SlotMapExtendsExcept (postOverwrite.map P.fk) m₁ m₂ ∧
                SlotMapDisjoint m₁ (if (postOverwrite.map P.fk).isEmpty then (postNewOut.map P.fp).map Prod.fst else []) ∧
                SlotMapHasKeys m₁ (postOldOut.map P.fp)⌝ -∗
              WireSlotBag env ctx bridge L' γt slotRes' (postOldOut.map P.fp) m₁ -∗
              WireSlotBag env ctx bridge L' γt slotRes' (postNewOut.map P.fp) m₂)) ⊣⊢@{IProp GF}
          (if postConv then iprop(emp) else
            □ iprop(∀ (m₁ m₂ : SlotValMap ctx),
              ⌜PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧
                SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
                SlotMapHasKeys m₁ postOldOut⌝ -∗
              WireSlotBag env ctx bridge L γt slotRes postOldOut m₁ -∗
              WireSlotBag env ctx bridge L γt slotRes postNewOut m₂)) := by
        intro postConv; cases postConv
        · simp only [Bool.false_eq_true, ↓reduceIte]; constructor
          · iintro #Hc; imodintro; iintro %m₁ %m₂ %⟨hp, he, hdisj, hh⟩ Hin
            irevert Hin; rw [← P.fm_inv m₁]; iintro Hin
            ihave Hin' := (BackTreePermSpec.wireSlotBag_perm_iff P (P.fm m₁) postOldOut).1 $$ Hin
            ihave Hout' := Hc $$ %(P.fm m₁) %(P.fm m₂) [] Hin'
            · ipureintro
              have hdisj' : SlotMapDisjoint (P.fm m₁)
                  (if (postOverwrite.map P.fk).isEmpty then (postNewOut.map P.fp).map Prod.fst else []) := by
                have h_new_fst : (postNewOut.map P.fp).map Prod.fst = (postNewOut.map Prod.fst).map P.fk := by
                  simp [List.map_map, Function.comp_def, P.fp_fst]
                cases postOverwrite <;>
                  simp only [List.map_nil, List.isEmpty_nil, List.map_cons, List.isEmpty_cons,
                    Bool.false_eq_true, ↓reduceIte] at hdisj ⊢
                · rw [h_new_fst]
                  exact (P.disjoint_map_fk_iff (P.fm m₁) (postNewOut.map Prod.fst)).mpr
                    (by simpa only [P.fm_inv] using hdisj)
                · exact fun k hk => by cases hk
              refine ⟨(by dsimp only [post']; rw [P.fm_inv, hp, LawfulMonad.pure_bind]; rfl),
                (P.extendsExcept_perm_iff _ _ _).mpr (by simpa only [P.fm_inv] using he),
                hdisj',
                (P.hasKeys_map_fp_iff (P.fm m₁) postOldOut).mpr (by simpa only [P.fm_inv] using hh)⟩
            ihave Hout'' := (BackTreePermSpec.wireSlotBag_perm_iff P (P.fm m₂) postNewOut).2 $$ Hout'
            irevert Hout''; rw [P.fm_inv]; iintro Hout''; iexact Hout''
          · iintro #Hc; imodintro; iintro %m₁ %m₂ %⟨hp, he, hdisj, hh⟩ Hin
            ihave Hin' := (BackTreePermSpec.wireSlotBag_perm_iff P m₁ postOldOut).2 $$ Hin
            ihave Hout' := Hc $$ %(P.fm m₁) %(P.fm m₂) [] Hin'
            · ipureintro
              have hdisj' : SlotMapDisjoint (P.fm m₁)
                  (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) := by
                have h_new_fst : (postNewOut.map P.fp).map Prod.fst = (postNewOut.map Prod.fst).map P.fk := by
                  simp [List.map_map, Function.comp_def, P.fp_fst]
                cases postOverwrite <;>
                  simp only [List.map_nil, List.isEmpty_nil, List.map_cons, List.isEmpty_cons,
                    Bool.false_eq_true, ↓reduceIte] at hdisj ⊢
                · exact (P.disjoint_map_fk_iff _ _).mp (h_new_fst ▸ hdisj)
                · exact fun k hk => by cases hk
              exact ⟨(P.pureRelayEq_perm_iff post _ _).mp hp,
                (P.extendsExcept_perm_iff _ _ _).mp he,
                hdisj',
                (P.hasKeys_map_fp_iff _ _).mp hh⟩
            iapply (BackTreePermSpec.wireSlotBag_perm_iff P m₂ postNewOut).1; iexact Hout'
        · simp only [↓reduceIte]; exact .rfl
      rw [BackTree.perm_postWrap]; unfold BackTreeRun; constructor
      · iintro ⟨%postConv, %n_t, %o_ext, %o_t, %d_t,
          %⟨rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hnc, h13, h14, h15, hno_done, h16⟩, Hconv, Ht⟩
        iexists postConv, (n_t.map P.fp), (o_ext.map P.fp), (o_t.map P.fp), d_t
        have hrest := perm_postWrap_pure_imp P t post postOldOut postNewOut postOverwrite postInternal
          m postConv (n_t.map P.fp) (o_ext.map P.fp) (o_t.map P.fp) hfp_post
          (by simpa only [BackTreePermSpec.backKeyTree_map_inv P] using
            (⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hnc, h13, h14, h15, hno_done, h16⟩))
        isplitr
        · ipureintro; exact ⟨rfl, rfl, hrest⟩
        isplitl [Hconv]; · iapply (hconv_iff postConv).1; iexact Hconv
        · iapply (ih hcompat_t m n_t o_t d_t).1; iexact Ht
      · iintro ⟨%postConv, %n_t, %o_ext, %o_t, %d_t,
          %⟨hn, ho, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hnc, h13, h14, h15, hno_done, h16⟩, Hconv, Ht⟩
        iexists postConv, (n_t.map P.fp), (o_ext.map P.fp), (o_t.map P.fp), d_t
        have hback := perm_postWrap_pure_imp P.symm (t.perm P) post'
          (postOldOut.map P.fp) (postNewOut.map P.fp) (postOverwrite.map P.fk) (postInternal.map P.fk)
          (P.fm m) postConv (n_t.map P.fp) (o_ext.map P.fp) (o_t.map P.fp) hfp_post_symm
        have hclean : ∀ m₀ : SlotValMap ctx, (do let x ← post' (P.fm m₀); pure (P.fm x)) = post m₀ := fun m₀ => by
          simp [post', P.fm_inv]
        have hperm_symm : (t.perm P).perm P.symm = t := BackTree.perm_symm_involutive P t
        have hrest := hback (by
          rw [hperm_symm]
          simpa only [BackTreePermSpec.symm, List.map_map, Function.comp_def, P.fk_inv, P.fp_inv, List.map_id',
            BackTreePermSpec.backKeyTree_map_inv P, P.fm_inv, hclean] using
            ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hnc, h13, h14, h15, hno_done, h16⟩)
        simp only [BackTreePermSpec.symm, P.fm_inv] at hrest
        isplitr
        · ipureintro; refine ⟨?_, ?_, hrest⟩
          · rw [← BackTreePermSpec.backKeyTree_map_inv P need, hn]; rfl
          · rw [← BackTreePermSpec.backKeyTree_map_inv P unemOut, ho]; rfl
        isplitl [Hconv]; · iapply (hconv_iff postConv).2; iexact Hconv
        · iapply (ih hcompat_t m (n_t.map P.fp) (o_t.map P.fp) d_t).2; irevert Ht; simp only [BackTreePermSpec.backKeyTree_map_inv P]; iintro Ht; iexact Ht
    · rw [BackTree.perm_postWrap]; unfold BackTreeRun
      have hn_nil : need.flatten = [] ↔ (need.map P.fp).flatten = [] := by rw [BackKeyTree.flatten_map, List.map_eq_nil_iff]
      have ho_nil : unemOut.flatten = [] ↔ (unemOut.map P.fp).flatten = [] := by rw [BackKeyTree.flatten_map, List.map_eq_nil_iff]
      have hidem_iff := P.postDoneIdem_perm_iff m post postOldOut postNewOut postOverwrite
      constructor
      · iintro ⟨%n_t, %o_t, %⟨hn, hni_eq, ho, hid⟩, Ht⟩
        iexists (n_t.map P.fp), (o_t.map P.fp)
        isplitr
        · ipureintro
          refine ⟨hn_nil.mp hn,
            (fun c n_e n_i he => by
              cases need with
              | postWrap c' a b => simp [BackKeyTree.map] at he; rcases he with ⟨_, _, rfl⟩; rw [hni_eq c' a b rfl]
              | _ => simp [BackKeyTree.map] at he),
            ho_nil.mp ho, hidem_iff.mp hid⟩
        · iapply (ih hcompat_t m n_t o_t true).1; iexact Ht
      · iintro ⟨%n_t, %o_t, %⟨hn, hni_eq, ho, hid⟩, Ht⟩
        iexists (n_t.map P.fp), (o_t.map P.fp)
        isplitr
        · ipureintro
          refine ⟨hn_nil.mpr (by simpa [BackTreePermSpec.backKeyTree_map_inv P] using hn),
            (fun c n_e n_i he => by
              have hni := hni_eq c (n_e.map P.fp) (n_i.map P.fp) (by rw [he]; rfl)
              rw [← BackTreePermSpec.backKeyTree_map_inv P n_i, hni]),
            ho_nil.mpr (by simpa [BackTreePermSpec.backKeyTree_map_inv P] using ho), hidem_iff.mpr hid⟩
        · iapply (ih hcompat_t m (n_t.map P.fp) (o_t.map P.fp) true).2; irevert Ht; simp only [BackTreePermSpec.backKeyTree_map_inv P]; iintro Ht; iexact Ht
  | scopedPreWrap wrapFn coercions t ih =>
    let wrapFn' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m => do let m' ← wrapFn (P.fm m); pure (P.fm m')
    intro hcompat m need unemOut done
    cases done
    · rw [BackTree.perm_scopedPreWrap]; unfold BackTreeRun; constructor
      · iintro ⟨%n_ext, %n_t, %o_t, %d_t, %cs_rem, %preOf, %restoreOf,
          %⟨rfl, rfl, h1, h1ne, h2, h3, hbp, h3a, h3b, h3c, h3d, h3e, h4, h5, h6, h7, h8⟩, #Hf, #Hb, Ht⟩
        let preOf0 : SlotValMap ctx → SlotValMap ctx := fun m₀ => P.fm (preOf (P.fm m₀))
        let restoreOf0 : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx :=
          fun m₀ m' => P.fm (restoreOf (P.fm m₀) (P.fm m'))
        have hrest := perm_scopedPreWrap_pure_imp P wrapFn coercions (cs_rem.map P.fc) t
          (n_ext.map P.fp) (n_t.map P.fp) preOf0 restoreOf0 (by
            have hclean_p : ∀ m₀ : SlotValMap ctx, P.fm (preOf0 (P.fm m₀)) = preOf m₀ := fun m₀ => by simp [preOf0, P.fm_inv]
            have hclean_r : ∀ m₀ m' : SlotValMap ctx, P.fm (restoreOf0 (P.fm m₀) (P.fm m')) = restoreOf m₀ m' := fun m₀ m' => by simp [restoreOf0, P.fm_inv]
            have hcr_inv : (cs_rem.map P.fc).map P.fc = cs_rem := by simp [List.map_map, Function.comp_def, P.fc_inv]
            have hm_inv1 : ((cs_rem.map P.fc).map (fun c => (c.1, c.2.2))).map P.fp = cs_rem.map (fun c => (c.1, c.2.2)) := by
              simp [List.map_map, Function.comp_def, P.fc_snd2, P.fp_inv]
            have hm_inv2 : ((cs_rem.map P.fc).map (fun c => (c.1, c.2.1))).map P.fp = cs_rem.map (fun c => (c.1, c.2.1)) := by
              simp [List.map_map, Function.comp_def, P.fc_snd1, P.fp_inv]
            have hco_inv : (coercions.map P.fc).map P.fc = coercions := by simp [List.map_map, Function.comp_def, P.fc_inv]
            simpa only [hcr_inv, hm_inv1, hm_inv2, hco_inv, BackTreePermSpec.backKeyTree_map_inv P,
              hclean_p, hclean_r] using ⟨h1, h1ne, h2, h3, hbp, h3a, h3b, h3c, h3d, h3e, h4, h5, h6, h7, h8⟩)
        iexists (n_ext.map P.fp), (n_t.map P.fp), (o_t.map P.fp), d_t, (cs_rem.map P.fc), preOf0, restoreOf0
        isplitr
        · ipureintro; exact ⟨rfl, rfl, hrest⟩
        isplitl []
        · imodintro; iintro %m₀ %cs %hcs Hin
          have hm1 : (cs.map P.fc).map (fun c => (c.1, c.2.1)) = (cs.map fun c => (c.1, c.2.1)).map P.fp := by
            simp [List.map_map, Function.comp_def, P.fc_snd1]
          have hm2 : (cs.map P.fc).map (fun c => (c.1, c.2.2)) = (cs.map fun c => (c.1, c.2.2)).map P.fp := by
            simp [List.map_map, Function.comp_def, P.fc_snd2]
          irevert Hin; rw [← P.fm_inv m₀]; iintro Hin
          ihave Hin' := (BackTreePermSpec.wireSlotBag_perm_iff P (P.fm m₀) _).1 $$ Hin
          irevert Hin'; rw [← hm1]; iintro Hin'
          ihave Hout' := Hf $$ %(P.fm m₀) %(cs.map P.fc) [] Hin'
          · ipureintro; intro c hc; rw [P.mem_map_fc_iff] at hc
            exact List.mem_map.mpr ⟨_, hcs _ hc, P.fc_inv c⟩
          irevert Hout'; rw [hm2]; iintro Hout'
          dsimp only [preOf0]; rw [P.fm_inv]
          iapply (BackTreePermSpec.wireSlotBag_perm_iff P (preOf (P.fm m₀)) _).2; iexact Hout'
        isplitl []
        · imodintro; iintro %m₀ %m' %cs %⟨hcs, hext, hmc⟩ Hin
          have hm1 : (cs.map P.fc).map (fun c => (c.1, c.2.1)) = (cs.map fun c => (c.1, c.2.1)).map P.fp := by
            simp [List.map_map, Function.comp_def, P.fc_snd1]
          have hm2 : (cs.map P.fc).map (fun c => (c.1, c.2.2)) = (cs.map fun c => (c.1, c.2.2)).map P.fp := by
            simp [List.map_map, Function.comp_def, P.fc_snd2]
          irevert Hin; rw [← P.fm_inv m']; iintro Hin
          ihave Hin' := (BackTreePermSpec.wireSlotBag_perm_iff P (P.fm m') _).1 $$ Hin
          irevert Hin'; rw [← hm2]; iintro Hin'
          ihave Hout' := Hb $$ %(P.fm m₀) %(P.fm m') %(cs.map P.fc) [] Hin'
          · ipureintro; refine ⟨fun c hc => ?_, ?_, fun c hc => ?_⟩
            · rw [P.mem_map_fc_iff] at hc; exact List.mem_map.mpr ⟨_, hcs _ hc, P.fc_inv c⟩
            · simpa only [preOf0, P.fm_inv] using (P.extends_perm_iff _ _).mp hext
            · rw [P.mem_map_fc_iff] at hc
              simpa only [preOf0, P.fm_apply, P.fc_fst, P.fk_inv, P.fm_inv] using hmc _ hc
          irevert Hout'; rw [hm1]; iintro Hout'
          dsimp only [restoreOf0]; rw [P.fm_inv]
          iapply (BackTreePermSpec.wireSlotBag_perm_iff P (restoreOf (P.fm m₀) (P.fm m')) _).2; iexact Hout'
        · iapply (ih hcompat m n_t o_t d_t).1; iexact Ht
      · iintro ⟨%n_ext, %n_t, %o_t, %d_t, %cs_rem, %preOf, %restoreOf,
          %⟨hn, ho, h1, h1ne, h2, h3, hbp, h3a, h3b, h3c, h3d, h3e, h4, h5, h6, h7, h8⟩, #Hf, #Hb, Ht⟩
        let preOf' : SlotValMap ctx → SlotValMap ctx := fun m₀ => P.fm (preOf (P.fm m₀))
        let restoreOf' : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx :=
          fun m₀ m' => P.fm (restoreOf (P.fm m₀) (P.fm m'))
        have hback := perm_scopedPreWrap_pure_imp P.symm wrapFn' (coercions.map P.fc)
          (cs_rem.map P.fc) (t.perm P) (n_ext.map P.fp) (n_t.map P.fp) preOf' restoreOf'
        have hclean_w : ∀ m₀ : SlotValMap ctx, (do let x ← wrapFn' (P.fm m₀); pure (P.fm x)) = wrapFn m₀ := fun m₀ => by
          simp [wrapFn', P.fm_inv]
        have hclean_p : ∀ m₀ : SlotValMap ctx, P.fm (preOf' (P.fm m₀)) = preOf m₀ := fun m₀ => by simp [preOf', P.fm_inv]
        have hclean_r : ∀ m₀ m' : SlotValMap ctx, P.fm (restoreOf' (P.fm m₀) (P.fm m')) = restoreOf m₀ m' := fun m₀ m' => by
          simp [restoreOf', P.fm_inv]
        have hperm_symm : (t.perm P).perm P.symm = t := BackTree.perm_symm_involutive P t
        have hrest := hback (by
          rw [hperm_symm]
          simpa only [BackTreePermSpec.symm, List.map_map, Function.comp_def, P.fc_inv, P.fp_inv, List.map_id',
            BackTreePermSpec.backKeyTree_map_inv P, P.fm_inv,
            hclean_w, hclean_p, hclean_r] using ⟨h1, h1ne, h2, h3, hbp, h3a, h3b, h3c, h3d, h3e, h4, h5, h6, h7, h8⟩)
        iexists (n_ext.map P.fp), (n_t.map P.fp), (o_t.map P.fp), d_t, (cs_rem.map P.fc), preOf', restoreOf'
        isplitr
        · ipureintro; refine ⟨?_, ?_, hrest⟩
          · rw [← BackTreePermSpec.backKeyTree_map_inv P need, hn]; rfl
          · rw [← BackTreePermSpec.backKeyTree_map_inv P unemOut, ho]; rfl
        isplitl []
        · imodintro; iintro %m₀ %cs %hcs Hin
          have hm1 : cs.map (fun c => (c.1, c.2.1)) = ((cs.map P.fc).map fun c => (c.1, c.2.1)).map P.fp := by
            simp [List.map_map, Function.comp_def, P.fc_snd1, P.fp_inv]
          have hm2 : cs.map (fun c => (c.1, c.2.2)) = ((cs.map P.fc).map fun c => (c.1, c.2.2)).map P.fp := by
            simp [List.map_map, Function.comp_def, P.fc_snd2, P.fp_inv]
          irevert Hin; rw [hm1]; iintro Hin
          ihave Hin' := (BackTreePermSpec.wireSlotBag_perm_iff P m₀ _).2 $$ Hin
          ihave Hout' := Hf $$ %(P.fm m₀) %(cs.map P.fc) [] Hin'
          · ipureintro; intro c hc; rw [P.mem_map_fc_iff] at hc
            have hm := hcs _ hc; rw [P.mem_map_fc_iff] at hm; simpa only [P.fc_inv] using hm
          irevert Hout'; rw [← P.fm_inv (preOf (P.fm m₀))]; iintro Hout'
          ihave Hout'' := (BackTreePermSpec.wireSlotBag_perm_iff P (P.fm (preOf (P.fm m₀))) _).1 $$ Hout'
          irevert Hout''; rw [← hm2]; iintro Hout''; iexact Hout''
        isplitl []
        · imodintro; iintro %m₀ %m' %cs %⟨hcs, hext, hmc⟩ Hin
          have hm1 : cs.map (fun c => (c.1, c.2.1)) = ((cs.map P.fc).map fun c => (c.1, c.2.1)).map P.fp := by
            simp [List.map_map, Function.comp_def, P.fc_snd1, P.fp_inv]
          have hm2 : cs.map (fun c => (c.1, c.2.2)) = ((cs.map P.fc).map fun c => (c.1, c.2.2)).map P.fp := by
            simp [List.map_map, Function.comp_def, P.fc_snd2, P.fp_inv]
          irevert Hin; rw [hm2]; iintro Hin
          ihave Hin' := (BackTreePermSpec.wireSlotBag_perm_iff P m' _).2 $$ Hin
          ihave Hout' := Hb $$ %(P.fm m₀) %(P.fm m') %(cs.map P.fc) [] Hin'
          · ipureintro; refine ⟨fun c hc => ?_, ?_, fun c hc => ?_⟩
            · rw [P.mem_map_fc_iff] at hc; have hm := hcs _ hc; rw [P.mem_map_fc_iff] at hm
              simpa only [P.fc_inv] using hm
            · simpa only [preOf', P.fm_inv] using (P.extends_perm_iff _ _).mp hext
            · simpa only [preOf', P.fm_apply, P.fc_fst, P.fk_inv, P.fm_inv] using hmc (P.fc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
          irevert Hout'; rw [← P.fm_inv (restoreOf (P.fm m₀) (P.fm m'))]; iintro Hout'
          ihave Hout'' := (BackTreePermSpec.wireSlotBag_perm_iff P (P.fm (restoreOf (P.fm m₀) (P.fm m'))) _).1 $$ Hout'
          irevert Hout''; rw [← hm1]; iintro Hout''; iexact Hout''
        · iapply (ih hcompat m (n_t.map P.fp) (o_t.map P.fp) d_t).2; irevert Ht; simp only [BackTreePermSpec.backKeyTree_map_inv P]; iintro Ht; iexact Ht
    · rw [BackTree.perm_scopedPreWrap]; unfold BackTreeRun
      have hn_nil : need.flatten = [] ↔ (need.map P.fp).flatten = [] := by rw [BackKeyTree.flatten_map, List.map_eq_nil_iff]
      have ho_nil : unemOut.flatten = [] ↔ (unemOut.map P.fp).flatten = [] := by rw [BackKeyTree.flatten_map, List.map_eq_nil_iff]
      have hc_fst : (coercions.map P.fc).map Prod.fst = (coercions.map Prod.fst).map P.fk := by
        simp [List.map_map, Function.comp_def, P.fc_fst]
      constructor
      · iintro ⟨%n_t, %o_t, %preOf, %restoreOf, %⟨hn, hni_eq, ho, h2, hbp, h5, h6, h7, h8⟩, Ht⟩
        let preOf0 : SlotValMap ctx → SlotValMap ctx := fun m₀ => P.fm (preOf (P.fm m₀))
        let restoreOf0 : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx :=
          fun m₀ m' => P.fm (restoreOf (P.fm m₀) (P.fm m'))
        obtain ⟨_, gt, it, wt, _, _, brt, _, _, _, _⟩ := BackTree.perm_props P t
        iexists (n_t.map P.fp), (o_t.map P.fp), preOf0, restoreOf0
        isplitr
        · ipureintro
          refine ⟨hn_nil.mp hn,
            (fun n_e n_i he => by
              cases need with
              | scopedPreWrap a b => simp [BackKeyTree.map] at he; rcases he with ⟨_, rfl⟩; rw [hni_eq a b rfl]
              | _ => simp [BackKeyTree.map] at he),
            ho_nil.mp ho,
            fun c hc hc_mem => h2 (P.fc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
              (by rw [P.fc_fst, it, wt, gt, ← List.map_append, ← List.map_append]; exact List.mem_map.mpr ⟨c.1, hc_mem, rfl⟩),
            fun b hb k hk hc => hbp (P.fb b) (brt ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
              (P.fk k) (by rw [P.fb_doneKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩)
              (hc_fst ▸ List.mem_map.mpr ⟨k, hc, rfl⟩),
            fun m₀ => by
              have hfn := h5 (P.fm m₀); rw [BackTree.perm_fn] at hfn
              have hfn' : (do let x ← wrapFn m₀; Pure.pure (P.fm x)) =
                  (do let x ← t.fn (preOf0 m₀); Pure.pure (P.fm (restoreOf0 m₀ x))) := by
                simpa only [wrapFn', preOf0, restoreOf0, P.fm_inv, bind_assoc, pure_bind] using hfn
              have hfn'' := congrArg (· >>= fun (y : SlotValMap ctx) => Pure.pure (P.fm y)) hfn'
              simpa only [bind_assoc, pure_bind, P.fm_inv, bind_pure] using hfn'',
            fun m₀ k hk => by
              have hnot_m : P.fk k ∉ (coercions.map P.fc).map Prod.fst := fun hmem => by
                rw [hc_fst, P.mem_map_fk_iff] at hmem; apply hk; simpa only [P.fk_inv] using hmem
              simpa only [preOf0, P.fm_apply, P.fk_inv, P.fm_inv] using h6 (P.fm m₀) (P.fk k) hnot_m,
            fun m₀ c hc => by
              simpa only [preOf0, P.fm_apply, P.fc_fst, P.fk_inv, P.fm_inv]
                using h7 (P.fm m₀) (P.fc c) (List.mem_map.mpr ⟨c, hc, rfl⟩),
            fun m₀ m' hext hm' => by
              have hext1 : SlotMapExtends (preOf (P.fm m₀)) (P.fm m') := by
                simpa only [preOf0, P.fm_inv] using (P.extends_perm_iff (preOf0 m₀) m').mp hext
              have hm'1 : ∀ c ∈ coercions.map P.fc, (P.fm m') c.1 = preOf (P.fm m₀) c.1 := fun c hc => by
                rw [P.mem_map_fc_iff] at hc
                simpa only [preOf0, P.fm_apply, P.fc_fst, P.fk_inv, P.fm_inv] using hm' _ hc
              obtain ⟨ha, hb⟩ := h8 (P.fm m₀) (P.fm m') hext1 hm'1
              refine ⟨fun k hk => ?_, fun c hc => ?_⟩
              · have hnot_m : P.fk k ∉ (coercions.map P.fc).map Prod.fst := fun hmem => by
                  rw [hc_fst, P.mem_map_fk_iff] at hmem; apply hk; simpa only [P.fk_inv] using hmem
                simpa only [restoreOf0, P.fm_apply, P.fk_inv, P.fm_inv] using ha (P.fk k) hnot_m
              · simpa only [restoreOf0, P.fm_apply, P.fc_fst, P.fk_inv, P.fm_inv]
                  using hb (P.fc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩
        · iapply (ih hcompat m n_t o_t true).1; iexact Ht
      · iintro ⟨%n_t, %o_t, %preOf, %restoreOf, %⟨hn, hni_eq, ho, h2, hbp, h5, h6, h7, h8⟩, Ht⟩
        let preOf' : SlotValMap ctx → SlotValMap ctx := fun m₀ => P.fm (preOf (P.fm m₀))
        let restoreOf' : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx :=
          fun m₀ m' => P.fm (restoreOf (P.fm m₀) (P.fm m'))
        obtain ⟨_, gt, it, wt, _, _, brt, _, _, _, _⟩ := BackTree.perm_props P t
        iexists (n_t.map P.fp), (o_t.map P.fp), preOf', restoreOf'
        isplitr
        · ipureintro
          refine ⟨hn_nil.mpr (by simpa [BackTreePermSpec.backKeyTree_map_inv P] using hn),
            (fun n_e n_i he => by
              have hni := hni_eq (n_e.map P.fp) (n_i.map P.fp) (by rw [he]; rfl)
              rw [← BackTreePermSpec.backKeyTree_map_inv P n_i, hni]),
            ho_nil.mpr (by simpa [BackTreePermSpec.backKeyTree_map_inv P] using ho),
            fun c hc hc_mem => by
              rw [P.mem_map_fc_iff] at hc
              have hc_mem' : (P.fc c).1 ∈ t.internalKeys ++ t.writtenKeys ++ t.guardKeys := by
                rw [it, wt, gt, ← List.map_append, ← List.map_append, P.mem_map_fk_iff] at hc_mem
                simpa only [P.fc_fst] using hc_mem
              exact h2 (P.fc c) hc hc_mem',
            fun b hb k hk hc => by
              rw [brt, P.mem_map_fb_iff] at hb
              rw [hc_fst, P.mem_map_fk_iff] at hc
              exact hbp (P.fb b) hb (P.fk k) (by rw [P.fb_doneKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩) hc,
            fun m₀ => by
              have hfn := h5 (P.fm m₀)
              have hfn' : (do let x ← wrapFn (P.fm m₀); Pure.pure (P.fm x)) =
                  (do let x ← t.fn (preOf (P.fm m₀)); Pure.pure (P.fm (restoreOf (P.fm m₀) x))) := by
                rw [hfn, bind_assoc]; congr 1; funext y; simp
              simpa only [wrapFn', BackTree.perm_fn, preOf', restoreOf', bind_assoc, pure_bind, P.fm_inv] using hfn',
            fun m₀ k hk => by
              have hnot_m : P.fk k ∉ coercions.map Prod.fst := fun hmem => hk (by
                rw [hc_fst]; exact List.mem_map.mpr ⟨P.fk k, hmem, P.fk_inv k⟩)
              simpa only [preOf', P.fm_apply, P.fk_inv] using h6 (P.fm m₀) (P.fk k) hnot_m,
            fun m₀ c hc => by
              rw [P.mem_map_fc_iff] at hc
              simpa only [preOf', P.fm_apply, P.fc_fst, P.fk_inv]
                using h7 (P.fm m₀) (P.fc c) hc,
            fun m₀ m' hext hm' => by
              have hext1 : SlotMapExtends (preOf (P.fm m₀)) (P.fm m') := by
                simpa only [preOf', P.fm_inv] using (P.extends_perm_iff (preOf' m₀) m').mp hext
              have hm'1 : ∀ c ∈ coercions, (P.fm m') c.1 = preOf (P.fm m₀) c.1 := fun c hc => by
                simpa only [preOf', P.fm_apply, P.fc_fst, P.fk_inv, P.fm_inv]
                  using hm' (P.fc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
              obtain ⟨ha, hb⟩ := h8 (P.fm m₀) (P.fm m') hext1 hm'1
              refine ⟨fun k hk => ?_, fun c hc => ?_⟩
              · have hnot_m : P.fk k ∉ coercions.map Prod.fst := fun hmem => hk (by
                  rw [hc_fst]; exact List.mem_map.mpr ⟨P.fk k, hmem, P.fk_inv k⟩)
                simpa only [restoreOf', P.fm_apply, P.fk_inv] using ha (P.fk k) hnot_m
              · rw [P.mem_map_fc_iff] at hc
                simpa only [restoreOf', P.fm_apply, P.fc_fst, P.fk_inv] using hb (P.fc c) hc⟩
        · iapply (ih hcompat m (n_t.map P.fp) (o_t.map P.fp) true).2; irevert Ht; simp only [BackTreePermSpec.backKeyTree_map_inv P]; iintro Ht; iexact Ht
  | bypass fn sig internalKeys =>
    intro _ m need unemOut done
    have hn_iff : need = .leaf [] ↔ need.map P.fp = .leaf [] :=
      ⟨by rintro rfl; rfl, fun hm => by rw [← BackTreePermSpec.backKeyTree_map_inv P need, hm]; rfl⟩
    have ho_iff : unemOut = .leaf [] ↔ unemOut.map P.fp = .leaf [] :=
      ⟨by rintro rfl; rfl, fun hm => by rw [← BackTreePermSpec.backKeyTree_map_inv P unemOut, hm]; rfl⟩
    let fn' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m₀ => do let m' ← fn (P.fm m₀); pure (P.fm m')
    have h1_iff :
        (∀ m₀, (P.fb sig).IdleAt m₀ → PureRelayEq (fn' m₀) m₀) ↔
        (∀ m₀, sig.IdleAt m₀ → PureRelayEq (fn m₀) m₀) :=
      ⟨fun h m₀ hid => by
         simpa only [P.fm_inv] using
           (P.pureRelayEq_perm_iff fn (P.fm m₀) (P.fm m₀)).mp
             (h (P.fm m₀) ((P.idleAt_perm_iff (P.fm m₀) sig).mpr (by simpa [P.fm_inv] using hid))),
       fun h m₀ hid => (P.pureRelayEq_perm_iff fn m₀ m₀).mpr (h (P.fm m₀) ((P.idleAt_perm_iff m₀ sig).mp hid))⟩
    have h2_iff :
        (∀ m₀, (P.fb sig).DoneAt m₀ → PureRelayEq (fn' m₀) m₀) ↔
        (∀ m₀, sig.DoneAt m₀ → PureRelayEq (fn m₀) m₀) :=
      ⟨fun h m₀ hdn => by
         simpa only [P.fm_inv] using
           (P.pureRelayEq_perm_iff fn (P.fm m₀) (P.fm m₀)).mp
             (h (P.fm m₀) ((P.doneAt_perm_iff (P.fm m₀) sig).mpr (by simpa [P.fm_inv] using hdn))),
       fun h m₀ hdn => (P.pureRelayEq_perm_iff fn m₀ m₀).mpr (h (P.fm m₀) ((P.doneAt_perm_iff m₀ sig).mp hdn))⟩
    cases done
    · rw [BackTree.perm_bypass]; unfold BackTreeRun
      exact BI.pure_congr (and_congr hn_iff (and_congr ho_iff (and_congr h1_iff h2_iff)))
    · rw [BackTree.perm_bypass]; unfold BackTreeRun
      exact BI.pure_congr (and_congr hn_iff (and_congr ho_iff (and_congr h1_iff h2_iff)))

end BackTreePermSection

/-! ## Section 3: `InterpAbsBackSpec` Permutation & `eraseSlotTy` Retyping -/

section InterpAbsBackPermSection

variable {krate : Crate} {fd : FunDecl}
  {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
  {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
  {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
  (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

private theorem mem_usedLoans_perm
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes') :
    ∀ (t : BackTree ctx GF) (ℓ : LLBC.Loan),
      ℓ ∈ (t.perm P).usedLoans → ℓ ∈ t.usedLoans := by
  have aux_list : ∀ (ks : List BackSlotKey) (ℓ : LLBC.Loan),
      ℓ ∈ (ks.map P.fk).filterMap (fun | .loan l => some l | _ => none) →
      ℓ ∈ ks.filterMap (fun | .loan l => some l | _ => none) := by
    intro ks ℓ hmem
    simp only [List.mem_filterMap, List.mem_map] at hmem ⊢
    rcases hmem with ⟨k, ⟨k₀, hk₀, rfl⟩, hkl⟩
    cases hfk : P.fk k₀ <;> rw [hfk] at hkl
    · cases hkl
      exact ⟨.loan ℓ, (by have := congrArg P.fk hfk; rwa [P.fk_inv, P.fk_loan] at this : k₀ = .loan ℓ) ▸ hk₀, rfl⟩
    all_goals cases hkl
  intro t; induction t with
  | leaf u =>
    intro ℓ hℓ; rw [BackTree.perm_leaf] at hℓ; simp only [BackTree.usedLoans] at hℓ ⊢
    rw [show (u.inKeys.map P.fp).map Prod.fst ++ (u.outKeys.map P.fp).map Prod.fst ++
          u.internalKeys.map P.fk ++ u.firedSet.map P.fk =
        (u.inKeys.map Prod.fst ++ u.outKeys.map Prod.fst ++ u.internalKeys ++ u.firedSet).map P.fk by
      simp [List.map_append, List.map_map, Function.comp_def, P.fp_fst]] at hℓ
    exact aux_list _ ℓ hℓ
  | compose _ _ ih₁ ih₂ =>
    intro ℓ hℓ; rw [BackTree.perm_compose] at hℓ; simp only [BackTree.usedLoans, List.mem_append] at hℓ ⊢
    exact hℓ.imp (ih₁ ℓ) (ih₂ ℓ)
  | seq _ _ ih₁ ih₂ =>
    intro ℓ hℓ; rw [BackTree.perm_seq] at hℓ; simp only [BackTree.usedLoans, List.mem_append] at hℓ ⊢
    exact hℓ.imp (ih₁ ℓ) (ih₂ ℓ)
  | preWrap _ preNewIn preOldIn preFired preInternal t ih =>
    intro ℓ hℓ; rw [BackTree.perm_preWrap] at hℓ; simp only [BackTree.usedLoans, List.mem_append] at hℓ ⊢
    rcases hℓ with h1 | h2
    · rw [show preInternal.map P.fk ++ preFired.map P.fk ++
            (preOldIn.map P.fp).map Prod.fst ++ (preNewIn.map P.fp).map Prod.fst =
          (preInternal ++ preFired ++ preOldIn.map Prod.fst ++ preNewIn.map Prod.fst).map P.fk by
        simp [List.map_append, List.map_map, Function.comp_def, P.fp_fst]] at h1
      exact Or.inl (aux_list _ ℓ h1)
    · exact Or.inr (ih ℓ h2)
  | postWrap t _ postOldOut postNewOut postOverwrite postInternal ih =>
    intro ℓ hℓ; rw [BackTree.perm_postWrap] at hℓ; simp only [BackTree.usedLoans, List.mem_append] at hℓ ⊢
    rcases hℓ with h1 | h2
    · rw [show postInternal.map P.fk ++ postOverwrite.map P.fk ++
            (postOldOut.map P.fp).map Prod.fst ++ (postNewOut.map P.fp).map Prod.fst =
          (postInternal ++ postOverwrite ++ postOldOut.map Prod.fst ++ postNewOut.map Prod.fst).map P.fk by
        simp [List.map_append, List.map_map, Function.comp_def, P.fp_fst]] at h1
      exact Or.inl (aux_list _ ℓ h1)
    · exact Or.inr (ih ℓ h2)
  | scopedPreWrap _ coercions t ih =>
    intro ℓ hℓ; rw [BackTree.perm_scopedPreWrap] at hℓ; simp only [BackTree.usedLoans, List.mem_append] at hℓ ⊢
    rcases hℓ with h1 | h2
    · rw [show (coercions.map P.fc).map Prod.fst = (coercions.map Prod.fst).map P.fk by
        simp [List.map_map, Function.comp_def, P.fc_fst]] at h1
      exact Or.inl (aux_list _ ℓ h1)
    · exact Or.inr (ih ℓ h2)
  | bypass _ _ internalKeys =>
    intro ℓ hℓ; rw [BackTree.perm_bypass] at hℓ; simp only [BackTree.usedLoans] at hℓ ⊢
    exact aux_list internalKeys ℓ hℓ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oac_backDepSummary_map_allows_iff {f : BackSlotKey × SymTy → BackSlotKey × SymTy}
    (finv : ∀ p, f (f p) = p)
    (ds : BackDepSummary) (blocked readyOut : List (BackSlotKey × SymTy)) :
    (ds.map f).allows blocked readyOut ↔ ds.allows (blocked.map f) (readyOut.map f) := by
  unfold BackDepSummary.allows BackDepSummary.map
  dsimp only
  rw [List.map_eq_nil_iff]
  refine or_congr .rfl ⟨fun h q hq => ?_, fun h q hq => ?_⟩
  · rw [List.mem_map] at hq; rcases hq with ⟨q₀, hq₀, rfl⟩
    obtain ⟨hnp, hnd⟩ := h q₀ hq₀
    refine ⟨fun hc => hnp (List.mem_map.mpr ⟨f q₀, hc, finv q₀⟩), fun p hp hc => ?_⟩
    rw [List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
    exact hnd p₀ hp₀ (List.mem_map.mpr ⟨(f p₀, f q₀), hc, by simp [finv]⟩)
  · obtain ⟨hnp, hnd⟩ := h (f q) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    refine ⟨fun hc => hnp ?_, fun p hp hc => ?_⟩
    · rw [List.mem_map] at hc; rcases hc with ⟨x, hx, hxq⟩
      have hx' : f q = x := by rw [← hxq, finv x]
      exact hx' ▸ hx
    · rw [List.mem_map] at hc; rcases hc with ⟨⟨x, y⟩, hxy, hpe⟩
      simp only [Prod.mk.injEq] at hpe
      have hx : f p = x := by rw [← hpe.1, finv x]
      have hy : f q = y := by rw [← hpe.2, finv y]
      subst hx; subst hy
      exact hnd (f p) (List.mem_map.mpr ⟨p, hp, rfl⟩) hxy

theorem BackTree.perm_eq_mapSlotPerm {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (t : BackTree ctx GF) : t.perm P = t.mapSlotPerm P.toSlotPerm := rfl

theorem BackTree.perm_treeBypasses {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    (t : BackTree ctx GF) : (t.perm P).treeBypasses = t.treeBypasses.map P.fb :=
  t.mapSlotPerm_treeBypasses P.toSlotPerm

/-- Transport `InterpAbsBackSpec` along an arbitrary involutive `BackTreePermSpec`. -/
theorem InterpAbsBackSpec_perm
    (P : BackTreePermSpec env ctx bridge L L' γt slotRes slotRes')
    {Γ : SymValTypedEnv T GF Eff pc} {Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc}
    {isDirect : Bool} {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireIn' wireOut wireOut' : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A A' : RegionAbs} {fs fs' : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hlen' : A'.entries.length = fs'.length)
    (hin_eq : ∀ q, (absInKeys A' ++ wireIn').count q = ((absInKeys A ++ wireIn).map P.fp).count q)
    (hout_eq : ∀ q, (absOutKeys A' ++ wireOut').count q = ((absOutKeys A ++ wireOut).map P.fp).count q)
    (hEnt : InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs ⊢@{IProp GF}
      InterpAbsEntriesF env L' Γ' Γ_symB' S' γt A'.entries fs')
    (hfp_pop : ∀ p ∈ postOldOutPairs, ∀ τ, (P.fp (p.1, τ)).2 = τ ∧ (P.fp (P.fk p.1, τ)).2 = τ :=
      by intro _ h; cases h) :
    let back' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m₀ => do let m' ← back (P.fm m₀); pure (P.fm m')
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back ⊢@{IProp GF}
      InterpAbsBackSpec env ctx bridge L' Γ' Γ_symB' S' γt slotRes' MSpecs
        isDirect (firedSet.map P.fk) (guardKeys.map P.fk)
        (cancelKeys.map P.fk) (writtenKeys.map P.fk) wireIn' wireOut'
        (bypassReqs.map P.fb) (ownedBypasses.map P.fb)
        (guardInKeys.map P.fk) (postOldOutPairs.map P.fp) (depSum.map P.fp)
        (wireGroups.map (List.map P.fp))
        (rawOwnedBypasses.map P.fb) (reservedBypasses.map P.fb) (P.fm m) A' fs' back' := by
  intro back'
  unfold InterpAbsBackSpec
  iintro ⟨%t, %need, %unemOut, %done, %cancel, %extIn,
    %⟨rfl, rfl, hgk, hck, htw, hbr, hob, hrob, hresv, hused, _, hrm, hext_cnt, hplan, hni, hnd, hco, hcnt,
      hnd_unem, hfn_out, hout_ni, hraw, hgin, hpop, hdep, hzero, hpart⟩,
    Hent, Hrun, Hpost⟩
  obtain ⟨ft, gt, it, wt, rbt, obt, brt, _, aot, _, apt⟩ := BackTree.perm_props P t
  have gin_t := BackTree.perm_guardInKeys P t
  have pop_t := BackTree.perm_postOldOutPairs P t
  have tbt := BackTree.perm_treeBypasses P t
  iexists (t.perm P), (need.map P.fp), (unemOut.map P.fp), done, (cancel.map P.fp), (extIn.map P.fp)
  isplitr
  · ipureintro
    refine ⟨BackTree.perm_fn P t, ft, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlen', ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; rw [gt, List.mem_map] at hk; rcases hk with ⟨k₀, hk₀, rfl⟩
      rcases hgk k₀ hk₀ with hs | hg
      · left; rw [P.fm_apply, P.fk_inv]; exact hs
      · right; exact List.mem_map.mpr ⟨k₀, hg, rfl⟩
    · simp only [List.map_map, Function.comp_def, ← hck, P.fp_fst]
    · intro k hk; rw [wt, List.mem_map] at hk; rcases hk with ⟨k₀, hk₀, rfl⟩
      exact List.mem_map.mpr ⟨k₀, htw k₀ hk₀, rfl⟩
    · intro b hb; rw [brt, List.mem_map] at hb; rcases hb with ⟨b₀, hb₀, rfl⟩
      rcases hbr b₀ hb₀ with hd | hm
      · exact Or.inl ((P.doneAt_perm_iff (P.fm m) b₀).mpr (by simpa only [P.fm_inv] using hd))
      · exact Or.inr (List.mem_map.mpr ⟨b₀, hm, rfl⟩)
    · intro b hb; rw [List.mem_map] at hb; rcases hb with ⟨b₀, hb₀, rfl⟩
      exact obt ▸ List.mem_map.mpr ⟨b₀, hob b₀ hb₀, rfl⟩
    · intro b hb; rw [List.mem_map] at hb; rcases hb with ⟨b₀, hb₀, rfl⟩
      exact rbt ▸ List.mem_map.mpr ⟨b₀, hrob b₀ hb₀, rfl⟩
    · intro b hb; rw [List.mem_map] at hb; rcases hb with ⟨b₀, hb₀, rfl⟩
      obtain ⟨htb, hdone, p₀, hp₀_mem, hp₀_gk⟩ := hresv b₀ hb₀
      refine ⟨tbt ▸ List.mem_map.mpr ⟨b₀, htb, rfl⟩, fun k hk => ?_,
        ⟨P.fp p₀, List.mem_map.mpr ⟨p₀, hp₀_mem, rfl⟩, ?_⟩⟩
      · rw [P.fb_doneKeys, List.mem_map] at hk; rcases hk with ⟨k₀, hk₀, rfl⟩
        exact List.mem_map.mpr ⟨k₀, hdone k₀ hk₀, rfl⟩
      · rw [P.fp_fst, ← List.map_append]; exact List.mem_map.mpr ⟨p₀.1, hp₀_gk, rfl⟩
    · intro ℓ hℓ
      have hℓ₀ := mem_usedLoans_perm P t ℓ hℓ
      rcases hused ℓ hℓ₀ with ⟨p, hp, hpk⟩ | hw | hm
      · refine Or.inl ⟨P.fp p, BackKeyTree.flatten_map P.fp need ▸ List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
        rw [P.fp_fst, hpk, P.fk_loan]
      · exact Or.inr (Or.inl (P.fk_loan ℓ ▸ List.mem_map.mpr ⟨.loan ℓ, hw, rfl⟩))
      · exact Or.inr (Or.inr (by rw [P.fm_apply, P.fk_loan]; exact hm))
    · rw [BackKeyTree.flatten_map, removeSlotKeys?_map_opt P.fp_inj, hrm]; rfl
    · intro q
      have h1 := hext_cnt (P.fp q)
      have h2 := hin_eq q
      rw [list_count_map_swap_gen _ P.fp_inv]
      rw [list_count_map_swap_gen _ P.fp_inv] at h2
      rw [h2, ← h1]
    · exact BackTreePlan_perm P hplan
    · intro k hk
      simp only [List.map_map, Function.comp_def] at hk
      rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
      have hnip := hni p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      refine ⟨fun hc => ?_, fun hf => ?_⟩
      · rw [it, List.mem_map] at hc; rcases hc with ⟨a, ha, hpa⟩
        exact hnip.1 ((P.fk_inj (P.fp_fst p ▸ hpa)) ▸ ha)
      · rw [ft, List.mem_map] at hf; rcases hf with ⟨a, ha, hpa⟩
        have hpa' := P.fk_inj (P.fp_fst p ▸ hpa)
        obtain ⟨q, hq, hqp⟩ := List.mem_map.mp (hnip.2 (hpa' ▸ ha))
        rw [aot]; exact List.mem_map.mpr ⟨P.fp q, List.mem_map.mpr ⟨q, hq, rfl⟩, by rw [P.fp_fst, P.fp_fst, hqp]⟩
    · have hcomp : (cancel.map P.fp).map Prod.fst = (cancel.map Prod.fst).map P.fk := by
        simp [List.map_map, Function.comp_def, P.fp_fst]
      rw [hcomp]; exact (nodup_map_inj_iff P.fk_inj _).mpr hnd
    · intro p hp q hq heq
      rw [List.mem_map] at hp; rw [aot, List.mem_map] at hq
      rcases hp with ⟨p₀, hp₀, rfl⟩; rcases hq with ⟨q₀, hq₀, rfl⟩
      exact congrArg P.fp (hco p₀ hp₀ q₀ hq₀ (P.fk_inj (by simpa only [P.fp_fst] using heq)))
    · intro q
      have h1 := hcnt (P.fp q)
      have h2 := hout_eq q
      rw [BackKeyTree.flatten_map, list_count_map_swap_gen _ P.fp_inv]
      rw [list_count_map_swap_gen _ P.fp_inv] at h2
      rw [list_count_map_swap_gen _ P.fp_inv]; omega
    · have hcomp : ((unemOut.map P.fp).flatten.map Prod.fst) = (unemOut.flatten.map Prod.fst).map P.fk := by
        simp [BackKeyTree.flatten_map, List.map_map, Function.comp_def, P.fp_fst]
      rw [hcomp]; exact (nodup_map_inj_iff P.fk_inj _).mpr hnd_unem
    · intro p hp q hq heq
      rw [aot, List.mem_map] at hp hq
      rcases hp with ⟨p₀, hp₀, rfl⟩; rcases hq with ⟨q₀, hq₀, rfl⟩
      exact congrArg P.fp (hfn_out p₀ hp₀ q₀ hq₀ (P.fk_inj (by simpa only [P.fp_fst] using heq)))
    · intro q hq hc
      rw [BackKeyTree.flatten_map, List.mem_map] at hq; rcases hq with ⟨q₀, hq₀, rfl⟩
      rw [it, List.mem_map] at hc; rcases hc with ⟨a, ha, hqa⟩
      exact hout_ni q₀ hq₀ ((P.fk_inj (P.fp_fst q₀ ▸ hqa)) ▸ ha)
    · intro b hb k hk
      rw [tbt, List.mem_map] at hb; rcases hb with ⟨b₀, hb₀, rfl⟩
      simp only [BackTreePermSpec.fb, BypassSig.map, List.map_map, Function.comp_def, List.mem_map] at hk
      rcases hk with ⟨p₀, hp₀, rfl⟩
      rcases hraw b₀ hb₀ p₀.1 (List.mem_map.mpr ⟨p₀, hp₀, rfl⟩) with hs | hm
      · left; rw [P.fp_fst, P.fm_apply, P.fk_inv]; exact hs
      · right; simp only [List.mem_append] at hm ⊢
        rcases hm with ((hg | hw) | hc) | hm_in
        · exact Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨p₀.1, hg, (P.fp_fst p₀).symm⟩)))
        · exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨p₀.1, hw, (P.fp_fst p₀).symm⟩)))
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨p₀.1, hc, (P.fp_fst p₀).symm⟩))
        · rw [List.mem_map] at hm_in
          rcases hm_in with ⟨q, hq, hqp⟩
          have hpos : 0 < (absInKeys A' ++ wireIn').count (P.fp q) := by
            rw [hin_eq, list_count_map_swap_gen _ P.fp_inv, P.fp_inv]
            exact List.count_pos_iff.mpr hq
          exact Or.inr (List.mem_map.mpr ⟨P.fp q, List.count_pos_iff.mp hpos, by rw [P.fp_fst, P.fp_fst, hqp]⟩)
    · intro k hk; rw [gin_t, List.mem_map] at hk; rcases hk with ⟨k₀, hk₀, rfl⟩
      rcases hgin k₀ hk₀ with hs | hg
      · left; rw [P.fm_apply, P.fk_inv]; exact hs
      · right; exact List.mem_map.mpr ⟨k₀, hg, rfl⟩
    · intro p hp; rw [pop_t, List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
      exact List.mem_map.mpr ⟨p₀, hpop p₀ hp₀, rfl⟩
    · intro blocked readyOut hr hal
      have hal' := (oac_backDepSummary_map_allows_iff P.fp_inv depSum blocked readyOut).mp hal
      have hr' : ∀ q ∈ readyOut.map P.fp, q ∈ absOutKeys A ++ wireOut := fun q hq => by
        rw [List.mem_map] at hq; rcases hq with ⟨q₀, hq₀, rfl⟩
        have hpos : 0 < ((absOutKeys A ++ wireOut).map P.fp).count q₀ := by
          rw [← hout_eq q₀]; exact List.count_pos_iff.mpr (hr q₀ hq₀)
        rw [list_count_map_swap_gen _ P.fp_inv] at hpos
        exact List.count_pos_iff.mp hpos
      have hu := BackTreeUnblockedOut_perm P (hdep (blocked.map P.fp) (readyOut.map P.fp) hr' hal')
      simpa only [List.map_map, Function.comp_def, P.fp_inv, List.map_id',
        BackTreePermSpec.backKeyTree_map_inv P] using hu
    · intro k hk
      rw [BackTree.perm_eq_mapSlotPerm, t.zeroFiredLeafInKeys_mapSlotPerm P.toSlotPerm, List.mem_map] at hk
      rcases hk with ⟨k₀, hk₀, rfl⟩
      dsimp only [BackTreePermSpec.toSlotPerm]
      rcases hzero k₀ hk₀ with ⟨hm0, hi0, hg0⟩ | hcin
      · refine Or.inl ⟨by rw [P.fm_apply, P.fk_inv]; exact hm0,
          it ▸ List.mem_map.mpr ⟨k₀, hi0, rfl⟩, List.mem_map.mpr ⟨k₀, hg0, rfl⟩⟩
      · refine Or.inr ?_
        rcases List.mem_append.mp hcin with hc | hin
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨k₀, hc, rfl⟩)
        · rw [List.mem_map] at hin; rcases hin with ⟨q, hq, rfl⟩
          have hpos : 0 < (absInKeys A' ++ wireIn').count (P.fp q) := by
            rw [hin_eq, list_count_map_swap_gen _ P.fp_inv, P.fp_inv]
            exact List.count_pos_iff.mpr hq
          exact List.mem_append_right _ (List.mem_map.mpr ⟨P.fp q, List.count_pos_iff.mp hpos, P.fp_fst q⟩)
    · rw [BackTree.perm_eq_mapSlotPerm]
      exact (hpart.mapSlotPerm P.toSlotPerm).mono_ext
        (fun q hq => by
          change q ∈ (absInKeys A ++ wireIn).map P.fp
          exact List.count_pos_iff.mp (by rw [← hin_eq q]; exact List.count_pos_iff.mpr hq))
  cases isDirect
  · simp only [Bool.false_eq_true, ↓reduceIte]
    isplitl []; · itrivial
    isplitl [Hrun]
    · have hiff := (BackTreeRun_perm_iff MSpecs P t
          (fun p hp τ => hfp_pop p (hpop p hp) τ) (P.fm m) (need.map P.fp) (unemOut.map P.fp) done).2
      simp only [P.fm_inv, BackTreePermSpec.backKeyTree_map_inv P] at hiff
      iapply hiff; iexact Hrun
    · rw [apt]; iintro Hp; iapply hEnt; iapply Hpost; iexact Hp
  · simp only [↓reduceIte]
    isplitl [Hent]; · iapply hEnt; iexact Hent
    isplitl [Hrun]
    · have hiff := (BackTreeRun_perm_iff MSpecs P t
          (fun p hp τ => hfp_pop p (hpop p hp) τ) (P.fm m) (need.map P.fp) (unemOut.map P.fp) done).2
      simp only [P.fm_inv, BackTreePermSpec.backKeyTree_map_inv P] at hiff
      iapply hiff; iexact Hrun
    · rw [apt]; iexact Hpost

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem slotMapHasKey_iff_of_eraseSlotTy_eq
    (m : SlotValMap ctx) (k : BackSlotKey) {τ₁ τ₂ : SymTy} (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (href12 : (∀ e len, τ₁ ≠ .array e len) ∨ (∀ ρ inner kd, τ₂ ≠ .ref ρ inner kd))
    (href21 : (∀ e len, τ₂ ≠ .array e len) ∨ (∀ ρ inner kd, τ₁ ≠ .ref ρ inner kd)) :
    SlotMapHasKey m (k, τ₁) ↔ SlotMapHasKey m (k, τ₂) := by
  constructor <;> intro h
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    exact Option.isSome_iff_exists.mpr
      ⟨_, SlotValMap.getTyped?_of_eqUpToErasedRegions_cast m k her href12 ha⟩
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    exact Option.isSome_iff_exists.mpr
      ⟨_, SlotValMap.getTyped?_of_eqUpToErasedRegions_cast m k her.symm href21 ha⟩

/-- Build a `BackTreePermSpec` that keeps all `BackSlotKey`s fixed (`fk = id`, `fm = id`)
    and retypes slot values along an involutive `eraseSlotTy`-preserving map `fpTy`. -/
noncomputable def BackTreePermSpec.ofEraseSlotTy
    (hinvar : SlotResEraseInvar slotRes)
    (fpTy : BackSlotKey → SymTy → SymTy)
    (hfp_inv : ∀ k τ, fpTy k (fpTy k τ) = τ)
    (hfp_erase : ∀ k τ, (fpTy k τ).eraseSlotTy = τ.eraseSlotTy)
    (hfp_ref : ∀ k τ, (∀ e len, τ ≠ .array e len) ∨ (∀ ρ inner kd, fpTy k τ ≠ .ref ρ inner kd))
    (hfp_res : ∀ k τ H₂, env.resolve? (fpTy k τ) = some H₂ → ∃ H₁, env.resolve? τ = some H₁)
    (hfp_loan : ∀ ℓ τ, fpTy (.loan ℓ) τ = τ ∨
      ∀ (a₁ : ctx.carrier τ),
        LoanMutSlotPayload env ctx bridge L γt slotRes (.loan ℓ) τ a₁ ⊢@{IProp GF}
          LoanMutSlotPayload env ctx bridge L γt slotRes (.loan ℓ) (fpTy (.loan ℓ) τ)
            (cast (ctx.carrier_eq_of_eraseSlotTy_eq (hfp_erase (.loan ℓ) τ).symm) a₁)) :
    BackTreePermSpec env ctx bridge L L γt slotRes slotRes where
  fk := id
  fk_inv _ := rfl
  fk_loan _ := rfl
  fp p := (p.1, fpTy p.1 p.2)
  fp_fst _ := rfl
  fp_inv p := by cases p; simp [hfp_inv]
  fc c := (c.1, fpTy c.1 c.2.1, fpTy c.1 c.2.2)
  fc_fst _ := rfl
  fc_snd1 _ := rfl
  fc_snd2 _ := rfl
  fc_inv c := by cases c; simp [hfp_inv]
  fm := id
  fm_apply _ _ := rfl
  hasKey_iff m p :=
    slotMapHasKey_iff_of_eraseSlotTy_eq m p.1 (hfp_erase p.1 p.2)
      (by simpa [hfp_inv] using hfp_ref p.1 (fpTy p.1 p.2))
      (hfp_ref p.1 p.2)
  slotRes_iff m p := by
    have hcast_id : ∀ (k : BackSlotKey) (τ τ' : SymTy) (heq : τ' = τ) (her : τ.eraseSlotTy = τ'.eraseSlotTy)
        (a₁ : ctx.carrier τ),
        LoanMutSlotPayload env ctx bridge L γt slotRes k τ a₁ ⊢@{IProp GF}
          LoanMutSlotPayload env ctx bridge L γt slotRes k τ'
            (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) := by
      intro k τ _ rfl _ a₁; exact .rfl
    have hfwd : ∀ (k : BackSlotKey) (τ : SymTy),
        SlotResEntry env ctx bridge L γt slotRes k τ m ⊢@{IProp GF}
          SlotResEntry env ctx bridge L γt slotRes k (fpTy k τ) m := fun k τ =>
      SlotResEntry_of_eraseSlotTy_eq hinvar (hfp_erase k τ).symm (hfp_ref k τ) (hfp_res k τ)
        (Or.inr fun ℓ a₁ hk => by
          subst hk
          rcases hfp_loan ℓ τ with heq | hwand
          · exact hcast_id (.loan ℓ) τ (fpTy (.loan ℓ) τ) heq (hfp_erase (.loan ℓ) τ).symm a₁
          · exact hwand a₁)
    constructor
    · exact hfwd p.1 p.2
    · have hbwd := hfwd p.1 (fpTy p.1 p.2)
      rwa [hfp_inv p.1 p.2] at hbwd

/-- Retype slot types inside `InterpAbsBackSpec` along an involutive `eraseSlotTy`-preserving
    mapping `fpTy` (`SlotResEraseInvar slotRes`), keeping `L`, `m`, `back`, `firedSet`, `guardKeys`,
    `cancelKeys`, and `writtenKeys` completely fixed. -/
theorem InterpAbsBackSpec_retype_eraseSlotTy
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    (hinvar : SlotResEraseInvar slotRes)
    (fpTy : BackSlotKey → SymTy → SymTy)
    (hfp_inv : ∀ k τ, fpTy k (fpTy k τ) = τ)
    (hfp_erase : ∀ k τ, (fpTy k τ).eraseSlotTy = τ.eraseSlotTy)
    (hfp_ref : ∀ k τ, (∀ e len, τ ≠ .array e len) ∨ (∀ ρ inner kd, fpTy k τ ≠ .ref ρ inner kd))
    (hfp_res : ∀ k τ H₂, env.resolve? (fpTy k τ) = some H₂ → ∃ H₁, env.resolve? τ = some H₁)
    (hfp_loan : ∀ ℓ τ, fpTy (.loan ℓ) τ = τ ∨
      ∀ (a₁ : ctx.carrier τ),
        LoanMutSlotPayload env ctx bridge L γt slotRes (.loan ℓ) τ a₁ ⊢@{IProp GF}
          LoanMutSlotPayload env ctx bridge L γt slotRes (.loan ℓ) (fpTy (.loan ℓ) τ)
            (cast (ctx.carrier_eq_of_eraseSlotTy_eq (hfp_erase (.loan ℓ) τ).symm) a₁))
    {isDirect : Bool} {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireIn' wireOut wireOut' : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A A' : RegionAbs} {fs fs' : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hlen' : A'.entries.length = fs'.length)
    (hin_eq : ∀ q, (absInKeys A' ++ wireIn').count q =
      ((absInKeys A ++ wireIn).map fun p => (p.1, fpTy p.1 p.2)).count q)
    (hout_eq : ∀ q, (absOutKeys A' ++ wireOut').count q =
      ((absOutKeys A ++ wireOut).map fun p => (p.1, fpTy p.1 p.2)).count q)
    (hEnt : InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs ⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt A'.entries fs')
    (hfp_pop : ∀ p ∈ postOldOutPairs, ∀ τ, fpTy p.1 τ = τ := by intro _ h; cases h) :
    let fpB : BypassSig → BypassSig :=
      BypassSig.map id (fun p => (p.1, fpTy p.1 p.2))
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back ⊢@{IProp GF}
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        isDirect firedSet guardKeys cancelKeys writtenKeys wireIn' wireOut'
        (bypassReqs.map fpB) (ownedBypasses.map fpB)
        guardInKeys postOldOutPairs
        (depSum.map fun p => (p.1, fpTy p.1 p.2))
        (wireGroups.map (List.map fun p => (p.1, fpTy p.1 p.2)))
        (rawOwnedBypasses.map fpB) (reservedBypasses.map fpB) m A' fs' back := by
  intro fpB
  let P := BackTreePermSpec.ofEraseSlotTy hinvar fpTy hfp_inv hfp_erase hfp_ref hfp_res hfp_loan
  have hperm := InterpAbsBackSpec_perm MSpecs P (isDirect := isDirect) (firedSet := firedSet)
    (guardKeys := guardKeys) (cancelKeys := cancelKeys) (writtenKeys := writtenKeys)
    (bypassReqs := bypassReqs) (ownedBypasses := ownedBypasses)
    (guardInKeys := guardInKeys) (postOldOutPairs := postOldOutPairs) (depSum := depSum)
    (wireGroups := wireGroups) (rawOwnedBypasses := rawOwnedBypasses)
    (reservedBypasses := reservedBypasses) (m := m) (back := back) hlen' hin_eq hout_eq hEnt
    (fun p hp τ => ⟨hfp_pop p hp τ, hfp_pop p hp τ⟩)
  have hback : (fun m₀ => do let m' ← back (P.fm m₀); pure (P.fm m')) = back := by
    funext m₀; simp [P, BackTreePermSpec.ofEraseSlotTy]
  have hb_br : bypassReqs.map P.fb = bypassReqs.map fpB := rfl
  have hb_ob : ownedBypasses.map P.fb = ownedBypasses.map fpB := rfl
  have hb_rob : rawOwnedBypasses.map P.fb = rawOwnedBypasses.map fpB := rfl
  have hb_resv : reservedBypasses.map P.fb = reservedBypasses.map fpB := rfl
  have hpop : postOldOutPairs.map P.fp = postOldOutPairs :=
    list_map_eq_self _ _ fun ⟨k, τ⟩ hp => congrArg (Prod.mk k) (hfp_pop (k, τ) hp τ)
  have hdep : depSum.map P.fp = depSum.map fun p => (p.1, fpTy p.1 p.2) := rfl
  have hwg : wireGroups.map (List.map P.fp) =
      wireGroups.map (List.map fun p => (p.1, fpTy p.1 p.2)) := rfl
  have hid : ∀ ks : List BackSlotKey, ks.map P.fk = ks := fun ks => by simp [P, BackTreePermSpec.ofEraseSlotTy]
  have hm : P.fm m = m := rfl
  rw [hb_br, hb_ob, hb_rob, hb_resv, hpop, hdep, hwg, hback, hid, hid, hid, hid, hid, hm] at hperm
  exact hperm

/-- Specialization of `InterpAbsBackSpec_retype_eraseSlotTy` leaving `A`, `fs`, `bypassReqs`,
    `ownedBypasses`, `rawOwnedBypasses`, and `reservedBypasses` fixed when `fpTy` acts as identity
    on `absInKeys A`, `absOutKeys A`, `bypassReqs`, `ownedBypasses`, `rawOwnedBypasses`, and
    `reservedBypasses`. -/
theorem InterpAbsBackSpec_retype_wire
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    (hinvar : SlotResEraseInvar slotRes)
    (fpTy : BackSlotKey → SymTy → SymTy)
    (hfp_inv : ∀ k τ, fpTy k (fpTy k τ) = τ)
    (hfp_erase : ∀ k τ, (fpTy k τ).eraseSlotTy = τ.eraseSlotTy)
    (hfp_ref : ∀ k τ, (∀ e len, τ ≠ .array e len) ∨ (∀ ρ inner kd, fpTy k τ ≠ .ref ρ inner kd))
    (hfp_res : ∀ k τ H₂, env.resolve? (fpTy k τ) = some H₂ → ∃ H₁, env.resolve? τ = some H₁)
    (hfp_loan : ∀ ℓ τ, fpTy (.loan ℓ) τ = τ ∨
      ∀ (a₁ : ctx.carrier τ),
        LoanMutSlotPayload env ctx bridge L γt slotRes (.loan ℓ) τ a₁ ⊢@{IProp GF}
          LoanMutSlotPayload env ctx bridge L γt slotRes (.loan ℓ) (fpTy (.loan ℓ) τ)
            (cast (ctx.carrier_eq_of_eraseSlotTy_eq (hfp_erase (.loan ℓ) τ).symm) a₁))
    {isDirect : Bool} {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireIn' wireOut wireOut' : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hfix_abs : ∀ p ∈ absInKeys A ++ absOutKeys A, fpTy p.1 p.2 = p.2)
    (hfix_bp : ∀ b ∈ bypassReqs ++ ownedBypasses ++ rawOwnedBypasses ++ reservedBypasses,
      ∀ p ∈ b.overOldPairs ++ b.idleInKeys, fpTy p.1 p.2 = p.2)
    (hin_eq : ∀ q, wireIn'.count q = (wireIn.map fun p => (p.1, fpTy p.1 p.2)).count q)
    (hout_eq : ∀ q, wireOut'.count q = (wireOut.map fun p => (p.1, fpTy p.1 p.2)).count q)
    (hfp_pop : ∀ p ∈ postOldOutPairs, ∀ τ, fpTy p.1 τ = τ := by intro _ h; cases h) :
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back ⊢@{IProp GF}
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        isDirect firedSet guardKeys cancelKeys writtenKeys wireIn' wireOut' bypassReqs ownedBypasses
        guardInKeys postOldOutPairs
        (depSum.map fun p => (p.1, fpTy p.1 p.2))
        (wireGroups.map (List.map fun p => (p.1, fpTy p.1 p.2)))
        rawOwnedBypasses reservedBypasses m A fs back := by
  iintro H
  icases (InterpAbsBackSpec_entries_len_eq env ctx bridge L Γ Γ_symB S γt slotRes MSpecs) $$ H with
    ⟨%hlen, H'⟩
  have hin : ∀ q, (absInKeys A ++ wireIn').count q =
      ((absInKeys A ++ wireIn).map fun p => (p.1, fpTy p.1 p.2)).count q := fun q => by
    rw [List.map_append, list_map_eq_self _ _ fun ⟨k, τ⟩ hp =>
      congrArg (Prod.mk k) (hfix_abs (k, τ) (List.mem_append_left _ hp))]
    simp only [List.count_append]; have := hin_eq q; omega
  have hout : ∀ q, (absOutKeys A ++ wireOut').count q =
      ((absOutKeys A ++ wireOut).map fun p => (p.1, fpTy p.1 p.2)).count q := fun q => by
    rw [List.map_append, list_map_eq_self _ _ fun ⟨k, τ⟩ hp =>
      congrArg (Prod.mk k) (hfix_abs (k, τ) (List.mem_append_right _ hp))]
    simp only [List.count_append]; have := hout_eq q; omega
  have hfix_map : ∀ xs : List BypassSig, (∀ b ∈ xs, b ∈ bypassReqs ++ ownedBypasses ++ rawOwnedBypasses ++ reservedBypasses) →
      xs.map (BypassSig.map id fun p => (p.1, fpTy p.1 p.2)) = xs := fun xs hxs =>
    list_map_eq_self _ _ fun b hb => by
      cases b; simp only [BypassSig.map, List.map_id]; congr 1
      · exact list_map_eq_self _ _ fun ⟨k, τ⟩ hp =>
          congrArg (Prod.mk k) (hfix_bp _ (hxs _ hb) (k, τ) (List.mem_append_left _ hp))
      · exact list_map_eq_self _ _ fun ⟨k, τ⟩ hp =>
          congrArg (Prod.mk k) (hfix_bp _ (hxs _ hb) (k, τ) (List.mem_append_right _ hp))
  have hbr : bypassReqs.map (BypassSig.map id fun p => (p.1, fpTy p.1 p.2)) = bypassReqs :=
    hfix_map bypassReqs fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  have hob : ownedBypasses.map (BypassSig.map id fun p => (p.1, fpTy p.1 p.2)) = ownedBypasses :=
    hfix_map ownedBypasses fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  have hrob : rawOwnedBypasses.map (BypassSig.map id fun p => (p.1, fpTy p.1 p.2)) = rawOwnedBypasses :=
    hfix_map rawOwnedBypasses fun _ h => List.mem_append_left _ (List.mem_append_right _ h)
  have hresv : reservedBypasses.map (BypassSig.map id fun p => (p.1, fpTy p.1 p.2)) = reservedBypasses :=
    hfix_map reservedBypasses fun _ h => List.mem_append_right _ h
  ihave Hres := InterpAbsBackSpec_retype_eraseSlotTy MSpecs hinvar fpTy hfp_inv hfp_erase hfp_ref hfp_res hfp_loan
    hlen hin hout (.rfl) hfp_pop $$ H'
  irevert Hres; rw [hbr, hob, hrob, hresv]; iintro Hres; iexact Hres

end InterpAbsBackPermSection

/-! ## Section 4: Silent Kernel Sanity Canaries -/

section SilentCanaries

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

private example
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (m : SlotValMap ctx)
    (A : RegionAbs) (fs : List AbsEntryFrac)
    (hnoIn : absInKeys A = []) (hnoOut : absOutKeys A = []) :
    InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs ⊢@{IProp GF}
      InterpAbsBack env ctx bridge L Γ Γ_symB S γt slotRes MSpecs m A fs (fun m => pure m) := by
  iintro H
  iapply (InterpAbsBack_pure_id env ctx bridge L Γ Γ_symB S γt slotRes MSpecs hnoIn hnoOut)
  iexact H

private example
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (hinvar : SlotResEraseInvar slotRes)
    (τ₁ τ₂ : SymTy) (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy) (k : BackSlotKey)
    (hnl : ∀ ℓ, k ≠ .loan ℓ)
    (href : (∀ e len, τ₁ ≠ .array e len) ∨ (∀ ρ inner kd, τ₂ ≠ .ref ρ inner kd))
    (hres : ∀ H₂, env.resolve? τ₂ = some H₂ → ∃ H₁, env.resolve? τ₁ = some H₁)
    (m : SlotValMap ctx) :
    SlotResEntry env ctx bridge L γt slotRes k τ₁ m ⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes k τ₂ m :=
  SlotResEntry_of_eraseSlotTy_eq_nonLoan hinvar hnl her href hres

end SilentCanaries

end AbsBackCombinators

end Aeneas.IrisWP
