/-
  Single-Wand DAG Combinators (`Aeneas.IrisWP.OwnStateDagCombinators`, Hybrid Approach C Seam 2).

  Imports ONLY `Proofs.Aeneas.IrisWP.OwnStateDagCore` and provides:
  - **Section 1 (Empty, Pure-Relay, & `Call` Builders)**:
      `OwnAbsDagNoEdge` (`OwnAbsDagNoEdge_congr_back`, `.to_entry`),
      `OwnAbsDagEntry_empty`, `OwnAbsDagEntry_of_pure_relay`, `OwnAbsDagEntry_of_const_loan`,
      `OwnAbsDagEntry_of_loan_relay`, `OwnAbsDagEntry_of_initParamBack`,
      `OwnAbsDagEntry_of_valToSymB`, `OwnAbsDagEntry_of_toAbsSymB`,
      `OwnAbsDagEntry_of_toAbsMutBorrowNested`,
      `dagCallEdgePred`, `dagCallEdgePred_scoped`, `readSlotKeysRightProd?_of_write_slice`,
      `dagCallEdgePred_of_write_slice`, and `OwnAbsDagEntry_of_makeCallBack`.
  - **Section 2 (Partial Application & Pre/Post Map Adapters)**:
      `OwnAbsDagEntry_partialApplyKey`, `OwnAbsDagEntry_partialApplyKey_loan`,
      `OwnAbsDagEntry_partialApplyMap`, `OwnAbsDagEntry_partialApplyMap_of_wireBag`,
      `OwnAbsDagEntry_preMap`, `OwnAbsDagEntry_postMap`.
  - **Section 3 (Renaming & Aliasing)**:
      `InterpAbsDag_mintFreshLoan`, `InterpAbsDag_renameLoanKey`,
      `InterpAbsDag_renameSymBKey`, `InterpAbsDag_aliasInnerLoan`.
  - **Section 4**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.OwnStateDagCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Empty, Pure-Relay, & `Call` Builders -/

section BuildersAndCall

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_bigSepL_mono_mem {α : Type} {xs : List α} {Φ Ψ : α → IProp GF}
    (h : ∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) :
    ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x) := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans
      (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
    exact BI.sep_mono (h x (.head _)) (ih fun y hy => h y (.tail _ hy))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_bigSepL_of_mem {α : Type} {xs : List α} {Φ : α → IProp GF}
    (h : ∀ x ∈ xs, ⊢@{IProp GF} Φ x) : ⊢@{IProp GF} ([∗list] x ∈ xs, Φ x) := by
  induction xs with
  | nil => iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons x xs ih =>
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl []
    · iapply (h x (.head _))
    · iapply (ih fun y hy => h y (.tail _ hy))

private theorem dagComb_wireSlotBag_perm {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) {U : LLBC.Loan → Option Nat}
    {ks₁ ks₂ : List (BackSlotKey × SymTy)} (hp : ks₁.Perm ks₂) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L γt slotRes U ks₁ m ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U ks₂ m :=
  (BigSepL.bigSepL_perm (PROP := IProp GF)
    (Φ := fun p : BackSlotKey × SymTy => SlotResEntry env ctx bridge L γt slotRes U p.1 p.2 m) hp).1

private theorem dagComb_foldl_eq_of_not_mem {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}
    (f : SlotValMap ctx → ((BackSlotKey × SymTy) × (BackSlotKey × SymTy)) → SlotValMap ctx)
    (hf : ∀ acc p k, k ≠ p.2.1 → f acc p k = acc k) :
    ∀ (ps : List ((BackSlotKey × SymTy) × (BackSlotKey × SymTy))) (acc : SlotValMap ctx) (k : BackSlotKey),
      (∀ p ∈ ps, k ≠ p.2.1) → ps.foldl f acc k = acc k
  | [], acc, _, _ => rfl
  | p :: ps, acc, k, hne => by
    simp only [List.foldl_cons]
    rw [dagComb_foldl_eq_of_not_mem f hf ps _ k (fun q hq => hne q (.tail _ hq))]
    exact hf acc p k (hne p (.head _))

/-- Stronger non-edge variant of `OwnAbsDagEntry` used for `ToAbsBackSync` leaf/nested
    subtrees whose closures never emit `.edge` keys. -/
noncomputable def OwnAbsDagNoEdge {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat := fun _ => none)
    (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (A : RegionAbs) (fs : List AbsEntryFrac) : IProp GF :=
  iprop(∃ held : IProp GF,
    held ∗ ⌜A.entries.length = fs.length⌝ ∗
    ∀ (m_in : SlotValMap ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SlotValMap ctx → IProp GF),
      held -∗ NaPool γt (↑unsyncN) -∗ InterpAbsInEntries env ctx bridge L γt slotRes U m_in A.entries -∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) m_in -∗
      ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id m_in) -∗
      ([∗list] p ∈ edgesExtraIn edges A.id, p.2 m_in) -∗
      _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (env_exec.backs A.id m_in) Ψ -∗
      |={⊤}=> ∃ (m_out : SlotValMap ctx),
        ⌜OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out ∧
          (∀ p c k, (m_out (.edge p c k)).isSome = true → False) ∧
          (∀ p ∈ absOutKeys A, ∀ τ' a', m_out p.1 = some ⟨τ', a'⟩ → τ'.eraseSlotTy = p.2.eraseSlotTy)⌝ ∗
        NaPool γt (↑unsyncN) ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ∗
        WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) m_out ∗
        ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ∗
        ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out) ∗ Ψ m_out)

private theorem dagComb_ownAbsDagNoEdge_intro {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs : List AbsEntryFrac} (held : IProp GF) (hlen : A.entries.length = fs.length) :
    held -∗
    (∀ (m_in : SlotValMap ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SlotValMap ctx → IProp GF),
      held -∗ NaPool γt (↑unsyncN) -∗ InterpAbsInEntries env ctx bridge L γt slotRes U m_in A.entries -∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) m_in -∗
      ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id m_in) -∗
      ([∗list] p ∈ edgesExtraIn edges A.id, p.2 m_in) -∗
      _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (env_exec.backs A.id m_in) Ψ -∗
      |={⊤}=> ∃ (m_out : SlotValMap ctx),
        ⌜OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out ∧
          (∀ p c k, (m_out (.edge p c k)).isSome = true → False) ∧
          (∀ p ∈ absOutKeys A, ∀ τ' a', m_out p.1 = some ⟨τ', a'⟩ → τ'.eraseSlotTy = p.2.eraseSlotTy)⌝ ∗
        NaPool γt (↑unsyncN) ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ∗
        WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) m_out ∗
        ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ∗
        ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out) ∗ Ψ m_out) -∗
    OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  unfold OwnAbsDagNoEdge; iintro Hh Hw; iexists held; isplitl [Hh]; · iexact Hh
  isplitr; · ipureintro; exact hlen
  iexact Hw

theorem OwnAbsDagNoEdge_congr_back {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {env₁ env₂ : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs : List AbsEntryFrac}
    (hback : env₁.backs A.id = env₂.backs A.id) :
    OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₁ edges A fs ⊢@{IProp GF}
      OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₂ edges A fs := by
  unfold OwnAbsDagNoEdge; rw [hback]

theorem OwnAbsDagNoEdge.to_entry {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs : List AbsEntryFrac} :
    OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  unfold OwnAbsDagNoEdge OwnAbsDagEntry InterpAbsDagWand
  iintro ⟨%held, Hheld, %hlen, Hwand⟩
  iexists held; isplitl [Hheld]; · iexact Hheld
  isplitr; · ipureintro; exact hlen
  iintro %m_in %TermPost %Ψ Hh Hpool Hin Hwin Hpar HexIn Hwp
  imod Hwand $$ %m_in %TermPost %Ψ Hh Hpool Hin Hwin Hpar HexIn Hwp with
    ⟨%m_out, %⟨hdom, _, _⟩, Hpool', Hout, Hwout, Hcons, HexOut, Hψ⟩
  imodintro; iexists m_out; isplitr; · ipureintro; exact hdom
  iframe Hpool' Hout Hwout Hcons HexOut Hψ

/-- Empty / pure-shared abstraction builder (`OwnAbsDagNoEdge` form). -/
theorem OwnAbsDagNoEdge_empty {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (A : RegionAbs) (fs : List AbsEntryFrac) (hlen : A.entries.length = fs.length)
    (hnoOut : absOutKeys A = []) (hwo : ectx.outWiresOf A.id = [])
    (hcons : ∀ cid ∈ ectx.consumers A.id, ∀ m, ⊢@{IProp GF} ectx.edgeRes A.id cid m)
    (hexOut : edgesExtraOut edges A.id = [])
    (hback : env_exec.backs A.id = fun _ => pure (SlotValMap.empty ctx)) :
    ⊢@{IProp GF} OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  iapply (dagComb_ownAbsDagNoEdge_intro iprop(emp) hlen); · itrivial
  iintro %m_in %TermPost %Ψ _ Hpool _ _ _ _ Hwp
  irevert Hwp; rw [hback, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
  imodintro; iexists (SlotValMap.empty ctx)
  isplitr
  · ipureintro; exact ⟨OutputKeyDom_empty A _ _, fun _ _ _ h => by simp [SlotValMap.empty] at h,
      fun _ hp => by rw [hnoOut] at hp; cases hp⟩
  isplitl [Hpool]; · iexact Hpool
  isplitl []
  · iapply (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes
      (SlotValMap.empty ctx) A.entries fs hlen).mpr
    dsimp only [absOutKeys] at hnoOut; rw [hnoOut, WireSlotBag_nil]; itrivial
  isplitl []; · rw [hwo, WireSlotBag_nil]; itrivial
  isplitl []; · iapply (dagComb_bigSepL_of_mem fun cid hc => hcons cid hc _)
  isplitl []; · rw [hexOut]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  iexact Hψ

/-- Empty / pure-shared abstraction builder (`absOutKeys A = []`, `outWiresOf = []`,
    trivial `consumers` edges, `edgesExtraOut = []`, constant empty `backs`). -/
theorem OwnAbsDagEntry_empty {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (A : RegionAbs) (fs : List AbsEntryFrac) (hlen : A.entries.length = fs.length)
    (hnoOut : absOutKeys A = []) (hwo : ectx.outWiresOf A.id = [])
    (hcons : ∀ cid ∈ ectx.consumers A.id, ∀ m, ⊢@{IProp GF} ectx.edgeRes A.id cid m)
    (hexOut : edgesExtraOut edges A.id = [])
    (hback : env_exec.backs A.id = fun _ => pure (SlotValMap.empty ctx)) :
    ⊢@{IProp GF} OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs :=
  (OwnAbsDagNoEdge_empty env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx env_exec edges A fs
    hlen hnoOut hwo hcons hexOut hback).trans OwnAbsDagNoEdge.to_entry

/-- General 0-step pure-relay `OwnAbsDagEntry` constructor packaging an explicit `held` resource
    with its consuming-polarity `wpWith` wand. -/
theorem OwnAbsDagEntry_of_pure_relay {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (A : RegionAbs) (fs : List AbsEntryFrac) (held : IProp GF) (hlen : A.entries.length = fs.length) :
    held -∗
    (∀ (m_in : SlotValMap ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SlotValMap ctx → IProp GF),
      held -∗ NaPool γt (↑unsyncN) -∗ InterpAbsInEntries env ctx bridge L γt slotRes U m_in A.entries -∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) m_in -∗
      ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id m_in) -∗
      ([∗list] p ∈ edgesExtraIn edges A.id, p.2 m_in) -∗
      _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (env_exec.backs A.id m_in) Ψ -∗
      |={⊤}=> ∃ (m_out : SlotValMap ctx),
        ⌜OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out⌝ ∗
        NaPool γt (↑unsyncN) ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ∗
        WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) m_out ∗
        ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ∗
        ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out) ∗ Ψ m_out) -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  unfold OwnAbsDagEntry InterpAbsDagWand
  iintro Hheld Hwand; iexists held; isplitl [Hheld]; · iexact Hheld
  isplitr; · ipureintro; exact hlen
  iexact Hwand

/-- Constant single-loan abstraction constructor (`OwnAbsDagNoEdge` form). -/
theorem OwnAbsDagNoEdge_of_const_loan {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (A : RegionAbs) (fs : List AbsEntryFrac) (ℓ : LLBC.Loan) (ty : SymTy) (a : ctx.carrier ty)
    (hlen : A.entries.length = fs.length) (houtA : absOutKeys A = [(.loan ℓ, ty)])
    (hwo : ectx.outWiresOf A.id = []) (hcons : ectx.consumers A.id = [])
    (hexOut : edgesExtraOut edges A.id = [])
    (hback : env_exec.backs A.id = fun _ => pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)) :
    ⌜SlotCarrierBridgeRel env ctx bridge ty a⌝ -∗
    LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty a -∗
    OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  let held : IProp GF := iprop(⌜SlotCarrierBridgeRel env ctx bridge ty a⌝ ∗
    LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty a)
  iintro %hrel Hpay
  have h_mk : SlotCarrierBridgeRel env ctx bridge ty a →
      LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty a ⊢@{IProp GF} held := fun hr => by
    dsimp only [held]; iintro Hp; isplitr; · { ipureintro; exact hr }; · iexact Hp
  ihave Hh := h_mk hrel $$ Hpay
  ihave Hentry := dagComb_ownAbsDagNoEdge_intro held hlen $$ Hh
  iapply Hentry
  iintro %m_in %TermPost %Ψ Hheld' Hpool _ _ _ _ Hwp
  irevert Hheld'; dsimp only [held]; iintro ⟨%hrel', Hpay'⟩
  let m_out : SlotValMap ctx := (SlotValMap.empty ctx).insert (.loan ℓ) ty a
  irevert Hwp; rw [hback, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
  imodintro; iexists m_out
  have hmem : (.loan ℓ : BackSlotKey) ∈ (absOutKeys A ++ ectx.outWiresOf A.id).map Prod.fst ++ ectx.retiredWires A.id :=
    List.mem_append_left _ (by rw [houtA]; simp)
  have hdom : OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out :=
    OutputKeyDom_insert_nonEdge ty a (fun _ _ _ h => by cases h) hmem (OutputKeyDom_empty A _ _)
  have h_er : ∀ p ∈ absOutKeys A, ∀ τ' a', m_out p.1 = some ⟨τ', a'⟩ → τ'.eraseSlotTy = p.2.eraseSlotTy := fun p hp _ _ hm => by
    rw [houtA, List.mem_singleton] at hp; subst hp
    dsimp only [m_out, SlotValMap.insert] at hm
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hm; cases hm; rfl
  isplitr; · ipureintro; exact ⟨hdom, fun p c k hs => by simp [m_out, SlotValMap.insert, SlotValMap.empty] at hs, h_er⟩
  isplitl [Hpool]; · iexact Hpool
  isplitl [Hpay']
  · iapply (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries fs hlen).mpr
    dsimp only [absOutKeys] at houtA; rw [houtA]
    iapply (WireSlotBag_cons env ctx bridge L γt slotRes (.loan ℓ, ty) [] m_out).mpr
    isplitl [Hpay']
    · unfold SlotResEntry; iexists a
      isplitr; · ipureintro; exact ⟨SlotValMap.getTyped?_insert_self _ (.loan ℓ) ty a, hrel'⟩
      · iexact Hpay'
    · rw [WireSlotBag_nil]; itrivial
  isplitl []; · rw [hwo, WireSlotBag_nil]; itrivial
  isplitl []; · rw [hcons]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · rw [hexOut]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  iexact Hψ

/-- Constant single-loan abstraction constructor (`freshMutLoanAbs`, `ToAbsBackSync.mutBorrowPlain`). -/
theorem OwnAbsDagEntry_of_const_loan {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (A : RegionAbs) (fs : List AbsEntryFrac) (ℓ : LLBC.Loan) (ty : SymTy) (a : ctx.carrier ty)
    (hlen : A.entries.length = fs.length) (houtA : absOutKeys A = [(.loan ℓ, ty)])
    (hwo : ectx.outWiresOf A.id = []) (hcons : ectx.consumers A.id = [])
    (hexOut : edgesExtraOut edges A.id = [])
    (hback : env_exec.backs A.id = fun _ => pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)) :
    ⌜SlotCarrierBridgeRel env ctx bridge ty a⌝ -∗
    LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty a -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  iintro %hrel Hpay
  iapply (OwnAbsDagNoEdge.to_entry (env := env) (ctx := ctx) (bridge := bridge) (MSpecs := MSpecs))
  iapply (OwnAbsDagNoEdge_of_const_loan env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx
    env_exec edges A fs ℓ ty a hlen houtA hwo hcons hexOut hback)
  · ipureintro; exact hrel
  · iexact Hpay

/-- Single-slot input-to-output relay constructor (`OwnAbsDagNoEdge` form, UB-message-agnostic). -/
theorem OwnAbsDagNoEdge_of_loan_relay {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (A : RegionAbs) (fs : List AbsEntryFrac) (k_in k_out : BackSlotKey) (ty_in ty_out : SymTy)
    (hlen : A.entries.length = fs.length) (hinA : absInKeys A = [(k_in, ty_in)])
    (houtA : absOutKeys A = [(k_out, ty_out)]) (hwo : ectx.outWiresOf A.id = [])
    (hcons : ectx.consumers A.id = []) (hexOut : edgesExtraOut edges A.id = [])
    (hk_out_ne : ∀ p c i, k_out ≠ .edge p c i)
    (hback : ∀ m_in a, m_in.getTyped? k_in ty_in = some a →
      env_exec.backs A.id m_in = pure ((SlotValMap.empty ctx).insert k_out ty_in a))
    (hpay : ∀ (a : ctx.carrier ty_in), SlotCarrierBridgeRel env ctx bridge ty_in a →
      LoanMutSlotPayload env ctx bridge L γt slotRes U k_in ty_in a ⊢@{IProp GF}
        SlotResEntry env ctx bridge L γt slotRes U k_out ty_out ((SlotValMap.empty ctx).insert k_out ty_in a))
    (her_io : ty_in.eraseSlotTy = ty_out.eraseSlotTy := by rfl) :
    ⊢@{IProp GF} OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  iapply (dagComb_ownAbsDagNoEdge_intro iprop(emp) hlen); · itrivial
  iintro %m_in %TermPost %Ψ _ Hpool Hin _ _ _ Hwp
  ihave HinB := (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m_in A.entries).1 $$ Hin
  have hinA' : A.entries.flatMap absInKeysOfEntry = [(k_in, ty_in)] := hinA
  irevert HinB; rw [hinA']; iintro HinB
  icases (WireSlotBag_cons env ctx bridge L γt slotRes (k_in, ty_in) [] m_in).1 $$ HinB with ⟨Hent, _⟩
  irevert Hent; unfold SlotResEntry; iintro ⟨%a, %⟨hg, hrel⟩, Hpay_in⟩
  let m_out : SlotValMap ctx := (SlotValMap.empty ctx).insert k_out ty_in a
  irevert Hwp; rw [hback m_in a hg, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
  imod Hwp with Hψ; imodintro; iexists m_out
  have hmem : k_out ∈ (absOutKeys A ++ ectx.outWiresOf A.id).map Prod.fst ++ ectx.retiredWires A.id :=
    List.mem_append_left _ (by rw [houtA]; simp)
  have hdom : OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out :=
    OutputKeyDom_insert_nonEdge ty_in a hk_out_ne hmem (OutputKeyDom_empty A _ _)
  have hedge : ∀ p c k, (m_out (.edge p c k)).isSome = true → False := fun p c k hs => by
    simp only [m_out, SlotValMap.insert, beq_false_of_ne (hk_out_ne p c k).symm,
      Bool.false_eq_true, ↓reduceIte, SlotValMap.empty] at hs; simp at hs
  have h_er : ∀ p ∈ absOutKeys A, ∀ τ' a', m_out p.1 = some ⟨τ', a'⟩ → τ'.eraseSlotTy = p.2.eraseSlotTy := fun p hp _ _ hm => by
    rw [houtA, List.mem_singleton] at hp; subst hp
    dsimp only [m_out, SlotValMap.insert] at hm
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hm; cases hm; exact her_io
  isplitr; · ipureintro; exact ⟨hdom, hedge, h_er⟩
  isplitl [Hpool]; · iexact Hpool
  isplitl [Hpay_in]
  · iapply (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries fs hlen).mpr
    dsimp only [absOutKeys] at houtA; rw [houtA]
    iapply (WireSlotBag_cons env ctx bridge L γt slotRes (k_out, ty_out) [] m_out).mpr
    isplitl [Hpay_in]
    · iapply (hpay a hrel); iexact Hpay_in
    · rw [WireSlotBag_nil]; itrivial
  isplitl []; · rw [hwo, WireSlotBag_nil]; itrivial
  isplitl []; · rw [hcons]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · rw [hexOut]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  iexact Hψ

/-- Single-slot input-to-output relay constructor covering `reborrowMutBorAbs`,
    `reborrowMutLoanAbs`, `ToAbsBackSync.mutBorrowLoan`, and `expandSymRefMut`. -/
theorem OwnAbsDagEntry_of_loan_relay {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (A : RegionAbs) (fs : List AbsEntryFrac) (k_in k_out : BackSlotKey) (ty_in ty_out : SymTy)
    (hlen : A.entries.length = fs.length) (hinA : absInKeys A = [(k_in, ty_in)])
    (houtA : absOutKeys A = [(k_out, ty_out)]) (hwo : ectx.outWiresOf A.id = [])
    (hcons : ectx.consumers A.id = []) (hexOut : edgesExtraOut edges A.id = [])
    (hk_out_ne : ∀ p c i, k_out ≠ .edge p c i)
    (hback : ∀ m_in a, m_in.getTyped? k_in ty_in = some a →
      env_exec.backs A.id m_in = pure ((SlotValMap.empty ctx).insert k_out ty_in a))
    (hpay : ∀ (a : ctx.carrier ty_in), SlotCarrierBridgeRel env ctx bridge ty_in a →
      LoanMutSlotPayload env ctx bridge L γt slotRes U k_in ty_in a ⊢@{IProp GF}
        SlotResEntry env ctx bridge L γt slotRes U k_out ty_out ((SlotValMap.empty ctx).insert k_out ty_in a))
    (her_io : ty_in.eraseSlotTy = ty_out.eraseSlotTy := by rfl) :
    ⊢@{IProp GF} OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs :=
  (OwnAbsDagNoEdge_of_loan_relay env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx env_exec edges A fs
    k_in k_out ty_in ty_out hlen hinA houtA hwo hcons hexOut hk_out_ne hback hpay her_io).trans OwnAbsDagNoEdge.to_entry

private theorem dagComb_foldl_initRelay_bag {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) {U : LLBC.Loan → Option Nat}
    (step : SlotValMap ctx → SlotValMap ctx → ((BackSlotKey × SymTy) × (BackSlotKey × SymTy)) → SlotValMap ctx)
    (hstep_pres : ∀ m_in acc p k, k ≠ p.2.1 → step m_in acc p k = acc k)
    (hstep_ent : ∀ m_in acc p,
      SlotResEntry env ctx bridge L γt slotRes U p.1.1 p.1.2 m_in ⊢@{IProp GF}
        SlotResEntry env ctx bridge L γt slotRes U p.2.1 p.2.2 (step m_in acc p)) :
    ∀ (pairs : List ((BackSlotKey × SymTy) × (BackSlotKey × SymTy))) (m_in acc : SlotValMap ctx),
      ((pairs.map Prod.snd).map Prod.fst).Nodup → (∀ p ∈ pairs, ∀ q r s, p.2.1 ≠ .edge q r s) →
      WireSlotBag env ctx bridge L γt slotRes U (pairs.map Prod.fst) m_in ⊢@{IProp GF}
        ⌜(∀ p q r, (pairs.foldl (step m_in) acc (.edge p q r)).isSome = (acc (.edge p q r)).isSome) ∧
         (∀ k, (∀ q r s, k ≠ .edge q r s) → (pairs.foldl (step m_in) acc k).isSome = true →
            (acc k).isSome = true ∨ k ∈ (pairs.map Prod.snd).map Prod.fst)⌝ ∗
        WireSlotBag env ctx bridge L γt slotRes U (pairs.map Prod.snd) (pairs.foldl (step m_in) acc)
  | [], _, _, _, _ => by
    iintro _; isplitr; · ipureintro; exact ⟨fun _ _ _ => rfl, fun _ _ hs => Or.inl hs⟩
    · simp only [List.map_nil, List.foldl_nil, WireSlotBag_nil]; itrivial
  | p :: ps, m_in, acc, hnd, hne_edge => by
    rw [List.map_cons, List.map_cons, List.nodup_cons] at hnd
    have hnot_tl : ∀ q ∈ ps, p.2.1 ≠ q.2.1 := fun q hq heq => by
      rw [List.mem_map] at hnd; exact hnd.1 ⟨q.2, List.mem_map.mpr ⟨q, hq, rfl⟩, heq.symm⟩
    refine (WireSlotBag_cons env ctx bridge L γt slotRes p.1 (ps.map Prod.fst) m_in).1.trans ?_
    iintro ⟨Hhd, Htl⟩
    ihave Hhd_out := hstep_ent m_in acc p $$ Hhd
    icases (dagComb_foldl_initRelay_bag env ctx bridge L γt slotRes step hstep_pres hstep_ent
      ps m_in (step m_in acc p) hnd.2 (fun q hq => hne_edge q (.tail _ hq))) $$ Htl with
      ⟨%⟨h_edge_tl, h_non_tl⟩, Htl_out⟩
    isplitr
    · ipureintro; constructor
      · intro q r s; simp only [List.foldl_cons]
        rw [h_edge_tl q r s, hstep_pres m_in acc p (.edge q r s) (hne_edge p (.head _) q r s).symm]
      · intro k hk hs; simp only [List.foldl_cons] at hs
        rcases h_non_tl k hk hs with hacc1 | hmem
        · by_cases heq : k = p.2.1
          · exact Or.inr (heq ▸ .head _)
          · rw [hstep_pres m_in acc p k heq] at hacc1; exact Or.inl hacc1
        · exact Or.inr (.tail _ hmem)
    · simp only [List.map_cons, List.foldl_cons]
      iapply (WireSlotBag_cons env ctx bridge L γt slotRes p.2 (ps.map Prod.snd)
        (ps.foldl (step m_in) (step m_in acc p))).mpr
      isplitl [Hhd_out]
      · rw [SlotResEntry_congr_map (dagComb_foldl_eq_of_not_mem (step m_in)
          (hstep_pres m_in) ps (step m_in acc p) p.2.1 hnot_tl).symm]; iexact Hhd_out
      · iexact Htl_out

/-- General paired-fold abstraction builder covering `initParamBacks` (both `main` and `pipe`!). -/
theorem OwnAbsDagEntry_of_initParamBack {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (A : RegionAbs) (fs : List AbsEntryFrac) (pairs : List ((BackSlotKey × SymTy) × (BackSlotKey × SymTy)))
    (step : SlotValMap ctx → SlotValMap ctx → ((BackSlotKey × SymTy) × (BackSlotKey × SymTy)) → SlotValMap ctx)
    (hlen : A.entries.length = fs.length)
    (hpin : (pairs.map Prod.fst).Perm (absInKeys A ++ ectx.inWiresOf A.id))
    (hpout : (absOutKeys A ++ ectx.outWiresOf A.id).Perm (pairs.map Prod.snd))
    (hnd_out : ((pairs.map Prod.snd).map Prod.fst).Nodup)
    (hne_edge : ∀ p ∈ pairs, ∀ q r s, p.2.1 ≠ .edge q r s)
    (hcons : ∀ cid ∈ ectx.consumers A.id, ∀ m, ⊢@{IProp GF} ectx.edgeRes A.id cid m)
    (hexOut : edgesExtraOut edges A.id = [])
    (hback : env_exec.backs A.id = fun m_in => pure (pairs.foldl (step m_in) (SlotValMap.empty ctx)))
    (hstep_pres : ∀ m_in acc p k, k ≠ p.2.1 → step m_in acc p k = acc k)
    (hstep_ent : ∀ m_in acc p,
      SlotResEntry env ctx bridge L γt slotRes U p.1.1 p.1.2 m_in ⊢@{IProp GF}
        SlotResEntry env ctx bridge L γt slotRes U p.2.1 p.2.2 (step m_in acc p)) :
    ⊢@{IProp GF} OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  iapply (OwnAbsDagEntry_of_pure_relay env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx
    env_exec edges A fs iprop(emp) hlen)
  · itrivial
  · iintro %m_in %TermPost %Ψ _ Hpool Hin Hwin _ _ Hwp
    ihave Hin' := (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m_in A.entries).1 $$ Hin
    ihave Htot := (WireSlotBag_append env ctx bridge L γt slotRes (absInKeys A)
      (ectx.inWiresOf A.id) m_in).2 $$ [Hin' Hwin]
    · dsimp only [absInKeys]
      isplitl [Hin']
      · iexact Hin'
      · iexact Hwin
    ihave Hpairs_in := (dagComb_wireSlotBag_perm env ctx bridge L γt slotRes hpin.symm m_in) $$ Htot
    let m_out := pairs.foldl (step m_in) (SlotValMap.empty ctx)
    irevert Hwp; rw [hback, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
    icases (dagComb_foldl_initRelay_bag env ctx bridge L γt slotRes step hstep_pres hstep_ent
      pairs m_in (SlotValMap.empty ctx) hnd_out hne_edge) $$ Hpairs_in with ⟨%⟨h_edge, h_non⟩, Hpairs_out⟩
    have hdom : OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out := by
      refine ⟨fun p q r hs => ?_, fun k hk hs => ?_⟩
      · have := h_edge p q r; rw [hs] at this; simp [SlotValMap.empty] at this
      · rcases h_non k hk hs with h0 | hmem
        · simp [SlotValMap.empty] at h0
        · rw [List.mem_map] at hmem; rcases hmem with ⟨q, hq, rfl⟩
          exact List.mem_append_left _ (List.mem_map.mpr ⟨q, hpout.symm.subset hq, rfl⟩)
    ihave Hout_tot := (dagComb_wireSlotBag_perm env ctx bridge L γt slotRes hpout.symm m_out) $$ Hpairs_out
    icases (WireSlotBag_append env ctx bridge L γt slotRes
      (absOutKeys A) (ectx.outWiresOf A.id) m_out).1 $$ Hout_tot with ⟨HoutA, Hwout⟩
    imodintro; iexists m_out; isplitr; · ipureintro; exact hdom
    isplitl [Hpool]; · iexact Hpool
    isplitl [HoutA]
    · iapply (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries fs hlen).mpr
      dsimp only [absOutKeys]; iexact HoutA
    isplitl [Hwout]; · iexact Hwout
    isplitl []; · iapply (dagComb_bigSepL_of_mem fun cid hc => hcons cid hc _)
    isplitl []; · rw [hexOut]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    iexact Hψ

/-- `valToSymB` relay constructor (`valToSymBRelay`), parameterized cleanly by the Iris
    transfer update from `InterpAbsInEntries` into `InterpAbsOutEntries` at `valToSymBRelay`. -/
theorem OwnAbsDagEntry_of_valToSymB {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (opaqueAdts : List TypeDeclId) (σ : SymId) (ty : SymTy) (v : SymVal)
    (A : RegionAbs) (fs : List AbsEntryFrac) (held : IProp GF) (hlen : A.entries.length = fs.length)
    (hwo : ectx.outWiresOf A.id = []) (hcons : ectx.consumers A.id = [])
    (hexOut : edgesExtraOut edges A.id = [])
    (hback : env_exec.backs A.id = fun m_in => pure (valToSymBRelay opaqueAdts ctx σ ty v m_in))
    (hdom : ∀ m_in, OutputKeyDom A [] [] (valToSymBRelay opaqueAdts ctx σ ty v m_in))
    (htrans : ∀ m_in, held -∗ InterpAbsInEntries env ctx bridge L γt slotRes U m_in A.entries -∗
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U
        (valToSymBRelay opaqueAdts ctx σ ty v m_in) A.entries fs) :
    held -∗ OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  iintro Hheld
  ihave Hentry := OwnAbsDagEntry_of_pure_relay env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx
    env_exec edges A fs held hlen $$ Hheld
  iapply Hentry
  iintro %m_in %TermPost %Ψ Hh Hpool Hin _ _ _ Hwp
  let m_out := valToSymBRelay opaqueAdts ctx σ ty v m_in
  irevert Hwp; rw [hback, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
  have hdom' : OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out := by
    rw [hwo]
    exact OutputKeyDom_mono (ret₁ := []) (ret₂ := ectx.retiredWires A.id) rfl
      (fun k hk => List.mem_append_left _ (by simp only [List.append_nil] at hk ⊢; exact hk)) (hdom m_in)
  imodintro; iexists m_out; isplitr; · ipureintro; exact hdom'
  isplitl [Hpool]; · iexact Hpool
  isplitl [Hh Hin]
  · ihave Hres := htrans m_in $$ Hh Hin; iexact Hres
  isplitl []; · rw [hwo, WireSlotBag_nil]; itrivial
  isplitl []; · rw [hcons]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · rw [hexOut]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  iexact Hψ

/-- `ToAbsBackSync.symB` relay constructor (`OwnAbsDagNoEdge` form). -/
theorem OwnAbsDagNoEdge_of_toAbsSymB {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (A : RegionAbs) (fs : List AbsEntryFrac) (m_out : SlotValMap ctx) (held : IProp GF)
    (hlen : A.entries.length = fs.length) (hwo : ectx.outWiresOf A.id = [])
    (hcons : ectx.consumers A.id = []) (hexOut : edgesExtraOut edges A.id = [])
    (hback : env_exec.backs A.id = fun _ => pure m_out) (hdom : OutputKeyDom A [] [] m_out)
    (hnoEdge : ∀ p c k, (m_out (.edge p c k)).isSome = true → False)
    (hexact : ∀ p ∈ absOutKeys A, ∀ τ' a', m_out p.1 = some ⟨τ', a'⟩ → τ'.eraseSlotTy = p.2.eraseSlotTy)
    (hout : held ⊢@{IProp GF} InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs) :
    held -∗ OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  iintro Hheld
  ihave Hentry := dagComb_ownAbsDagNoEdge_intro held hlen $$ Hheld
  iapply Hentry
  iintro %m_in %TermPost %Ψ Hh Hpool _ _ _ _ Hwp
  irevert Hwp; rw [hback, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
  have hdom' : OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out := by
    rw [hwo]
    exact OutputKeyDom_mono (ret₁ := []) (ret₂ := ectx.retiredWires A.id) rfl
      (fun k hk => List.mem_append_left _ (by simp only [List.append_nil] at hk ⊢; exact hk)) hdom
  imodintro; iexists m_out; isplitr; · ipureintro; exact ⟨hdom', hnoEdge, hexact⟩
  isplitl [Hpool]; · iexact Hpool
  isplitl [Hh]; · iapply hout; iexact Hh
  isplitl []; · rw [hwo, WireSlotBag_nil]; itrivial
  isplitl []; · rw [hcons]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · rw [hexOut]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  iexact Hψ

/-- `ToAbsBackSync.symB` relay constructor packaging extracted `.proj σ r` payloads into `held`. -/
theorem OwnAbsDagEntry_of_toAbsSymB {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (A : RegionAbs) (fs : List AbsEntryFrac) (m_out : SlotValMap ctx) (held : IProp GF)
    (hlen : A.entries.length = fs.length) (hwo : ectx.outWiresOf A.id = [])
    (hcons : ectx.consumers A.id = []) (hexOut : edgesExtraOut edges A.id = [])
    (hback : env_exec.backs A.id = fun _ => pure m_out) (hdom : OutputKeyDom A [] [] m_out)
    (hnoEdge : ∀ p c k, (m_out (.edge p c k)).isSome = true → False)
    (hexact : ∀ p ∈ absOutKeys A, ∀ τ' a', m_out p.1 = some ⟨τ', a'⟩ → τ'.eraseSlotTy = p.2.eraseSlotTy)
    (hout : held ⊢@{IProp GF} InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs) :
    held -∗ OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  iintro Hheld
  iapply (OwnAbsDagNoEdge.to_entry (env := env) (ctx := ctx) (bridge := bridge) (MSpecs := MSpecs))
  ihave Hno := OwnAbsDagNoEdge_of_toAbsSymB env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx
    env_exec edges A fs m_out held hlen hwo hcons hexOut hback hdom hnoEdge hexact hout $$ Hheld
  iexact Hno

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_foldl_bind_assoc {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}
    (f : RegionAbs → SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)) :
    ∀ (xs : List RegionAbs) (accIt : _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
      (g : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)),
      xs.foldl (fun accM A => do let m ← accM; f A m) (do let x ← accIt; g x) =
        do let x ← accIt; xs.foldl (fun accM A => do let m ← accM; f A m) (g x)
  | [], _, _ => rfl
  | x :: xs, accIt, g => by
    simp only [List.foldl_cons]
    have hassoc : (do let m ← (do let y ← accIt; g y); f x m) =
        (do let y ← accIt; do let m ← g y; f x m) := by simp [bind_assoc]
    rw [hassoc]; exact dagComb_foldl_bind_assoc f xs accIt (fun y => do let m ← g y; f x m)

private theorem dagComb_foldl_toAbsNested {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env₁ : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (F_abs : AbsId → List AbsEntryFrac) (TermPost : TerminationInfo → IProp GF) :
    ∀ (As_rem : List RegionAbs) (m_in m_acc : SlotValMap ctx)
      (doneOutKeys : List (BackSlotKey × SymTy)) (Ψ : SlotValMap ctx → IProp GF),
      (∀ B ∈ As_rem, ectx.inWiresOf B.id = [] ∧ ectx.outWiresOf B.id = [] ∧
        ectx.retiredWires B.id = [] ∧ B.parents = [] ∧ ectx.consumers B.id = [] ∧
        edgesExtraIn edges B.id = [] ∧ edgesExtraOut edges B.id = []) →
      (∀ B ∈ As_rem, ∀ p ∈ absInKeys B, p.1 ∉ doneOutKeys.map Prod.fst) →
      (∀ B ∈ As_rem, ∀ q ∈ absOutKeys B, q.1 ∉ doneOutKeys.map Prod.fst) →
      As_rem.Pairwise (fun A B =>
        (∀ p ∈ absInKeys B, p.1 ∉ (absOutKeys A).map Prod.fst) ∧
        (∀ q ∈ absOutKeys B, q.1 ∉ (absOutKeys A).map Prod.fst)) →
      (∀ p q r, (m_acc (.edge p q r)).isSome = true → False) →
      (∀ k, (∀ p q r, k ≠ .edge p q r) → (m_acc k).isSome = true → k ∈ doneOutKeys.map Prod.fst) →
      (∀ p ∈ doneOutKeys, ∀ τ' a', m_acc p.1 = some ⟨τ', a'⟩ → τ'.eraseSlotTy = p.2.eraseSlotTy) →
      ([∗list] B ∈ As_rem, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₁ edges B (F_abs B.id)) -∗
      NaPool γt (↑unsyncN) -∗ WireSlotBag env ctx bridge L γt slotRes U doneOutKeys m_acc -∗
      WireSlotBag env ctx bridge L γt slotRes U (As_rem.flatMap absInKeys) m_in -∗
      _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost
        (As_rem.foldl (fun accM A => do let m_acc' ← accM; let m_a ← env₁.backs A.id (m_acc'.union m_in); pure (m_a.union m_acc')) (pure m_acc)) Ψ -∗
      |={⊤}=> ∃ (m_out : SlotValMap ctx),
        ⌜(∀ p q r, (m_out (.edge p q r)).isSome = true → False) ∧
          (∀ k, (∀ p q r, k ≠ .edge p q r) → (m_out k).isSome = true → k ∈ (As_rem.flatMap absOutKeys ++ doneOutKeys).map Prod.fst) ∧
          (∀ p ∈ As_rem.flatMap absOutKeys ++ doneOutKeys, ∀ τ' a', m_out p.1 = some ⟨τ', a'⟩ → τ'.eraseSlotTy = p.2.eraseSlotTy)⌝ ∗
        NaPool γt (↑unsyncN) ∗ WireSlotBag env ctx bridge L γt slotRes U (As_rem.flatMap absOutKeys ++ doneOutKeys) m_out ∗ Ψ m_out
  | [], m_in, m_acc, doneOutKeys, Ψ, _, _, _, _, hedge, hnon, h_er => by
    iintro _ Hpool Hdone _ Hwp
    irevert Hwp; simp only [List.foldl_nil, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
    imod Hwp with Hψ; imodintro; iexists m_acc
    simp only [List.flatMap_nil, List.nil_append]
    isplitr; · ipureintro; exact ⟨hedge, hnon, h_er⟩
    iframe Hpool Hdone Hψ
  | A :: As_rest, m_in, m_acc, doneOutKeys, Ψ, hflat, hdisj_in, hdisj_out, hpw, hedge, hnon, h_er => by
    rw [List.pairwise_cons] at hpw
    obtain ⟨hwi_A, hwo_A, hret_A, hpar_A, hcons_A, hexIn_A, hexOut_A⟩ := hflat A (.head _)
    have hdisj_in_rest : ∀ B ∈ As_rest, ∀ p ∈ absInKeys B, p.1 ∉ (absOutKeys A ++ doneOutKeys).map Prod.fst := fun B hB p hp hc => by
      rw [List.map_append, List.mem_append] at hc
      rcases hc with h1 | h2
      · exact (hpw.1 B hB).1 p hp h1
      · exact hdisj_in B (.tail _ hB) p hp h2
    have hdisj_out_rest : ∀ B ∈ As_rest, ∀ q ∈ absOutKeys B, q.1 ∉ (absOutKeys A ++ doneOutKeys).map Prod.fst := fun B hB q hq hc => by
      rw [List.map_append, List.mem_append] at hc
      rcases hc with h1 | h2
      · exact (hpw.1 B hB).2 q hq h1
      · exact hdisj_out B (.tail _ hB) q hq h2
    have hacc_disj_A : ∀ p ∈ absInKeys A, m_acc p.1 = none := fun p hp => by
      cases hm : m_acc p.1 with | none => rfl | some _ =>
        exfalso; by_cases hed : ∃ a b c, p.1 = .edge a b c
        · rcases hed with ⟨a, b, c, heq⟩; rw [heq] at hm; exact hedge a b c (by simp [hm])
        · exact hdisj_in A (.head _) p hp (hnon p.1 (fun a b c he => hed ⟨a, b, c, he⟩) (by simp [hm]))
    iintro Hentries Hpool Hdone Hin_all Hwp
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hentries with ⟨HA, Hrest⟩
    irevert Hin_all; simp only [List.flatMap_cons]; iintro Hin_all
    icases (WireSlotBag_append env ctx bridge L γt slotRes (absInKeys A) (As_rest.flatMap absInKeys) m_in).1 $$
      Hin_all with ⟨HinA, Hin_rest⟩
    have h_absIn : A.entries.flatMap absInKeysOfEntry = absInKeys A := rfl
    have h_absOut : A.entries.flatMap absOutKeysOfEntry = absOutKeys A := rfl
    ihave HA_unfold := (by unfold OwnAbsDagNoEdge; exact .rfl :
      OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₁ edges A (F_abs A.id) ⊢@{IProp GF}
      iprop(∃ held : IProp GF, held ∗ ⌜A.entries.length = (F_abs A.id).length⌝ ∗
        ∀ (m_in : SlotValMap ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SlotValMap ctx → IProp GF),
          held -∗ NaPool γt (↑unsyncN) -∗ InterpAbsInEntries env ctx bridge L γt slotRes U m_in A.entries -∗
          WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) m_in -∗
          ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id m_in) -∗ ([∗list] p ∈ edgesExtraIn edges A.id, p.2 m_in) -∗
          _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (env₁.backs A.id m_in) Ψ -∗
          |={⊤}=> ∃ (m_out : SlotValMap ctx),
            ⌜OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out ∧ (∀ p c k, (m_out (.edge p c k)).isSome = true → False) ∧
              (∀ p ∈ absOutKeys A, ∀ τ' a', m_out p.1 = some ⟨τ', a'⟩ → τ'.eraseSlotTy = p.2.eraseSlotTy)⌝ ∗
            NaPool γt (↑unsyncN) ∗ InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries (F_abs A.id) ∗
            WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) m_out ∗
            ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ∗
            ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out) ∗ Ψ m_out)) $$ HA
    icases HA_unfold with ⟨%held_A, Hheld_A, %hlen_A, Hwand_A⟩
    ihave HinA_u := (WireSlotBag_union_right (ks := absInKeys A) hacc_disj_A) $$ HinA
    irevert HinA_u; rw [← h_absIn]; iintro HinA_u
    ihave HinA_ent := (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (m_acc.union m_in) A.entries).2 $$ HinA_u
    have hstep_rw :
        (A :: As_rest).foldl (fun accM B => do let m_acc' ← accM; let m_a ← env₁.backs B.id (m_acc'.union m_in); pure (m_a.union m_acc')) (pure m_acc) =
        (do let m_a ← env₁.backs A.id (m_acc.union m_in)
            As_rest.foldl (fun accM B => do let m_acc' ← accM; let m_a' ← env₁.backs B.id (m_acc'.union m_in); pure (m_a'.union m_acc')) (pure (m_a.union m_acc))) := by
      simp only [List.foldl_cons, pure_bind]
      exact dagComb_foldl_bind_assoc _ As_rest (env₁.backs A.id (m_acc.union m_in)) (fun m_a => pure (m_a.union m_acc))
    irevert Hwp; rw [hstep_rw, _root_.Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
    have hwin_e : ⊢@{IProp GF} WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) (m_acc.union m_in) := by
      rw [hwi_A, WireSlotBag_nil]; itrivial
    have hpar_e : ⊢@{IProp GF} [∗list] pid ∈ A.parents, ectx.edgeRes pid A.id (m_acc.union m_in) := by
      rw [hpar_A]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    have hex_e : ⊢@{IProp GF} [∗list] p ∈ edgesExtraIn edges A.id, p.2 (m_acc.union m_in) := by
      rw [hexIn_A]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    ihave Hwin_e := hwin_e; ihave Hpar_e := hpar_e; ihave Hex_e := hex_e
    imod Hwand_A $$ %(m_acc.union m_in) %TermPost %_ Hheld_A Hpool HinA_ent Hwin_e Hpar_e Hex_e Hwp with
      ⟨%m_a, %⟨hdom_a, hne_a, h_er_a⟩, Hpool1, HoutA, _, _, _, Hwp_rest⟩
    have hedge' : ∀ p q r, ((m_a.union m_acc) (.edge p q r)).isSome = true → False := fun p q r hs => by
      dsimp only [SlotValMap.union] at hs
      cases h1 : m_a (.edge p q r) with | some _ => exact hne_a p q r (by simp [h1]) | none => rw [h1] at hs; exact hedge p q r hs
    have hnon' : ∀ k, (∀ p q r, k ≠ .edge p q r) → ((m_a.union m_acc) k).isSome = true →
        k ∈ (absOutKeys A ++ doneOutKeys).map Prod.fst := fun k hk hs => by
      dsimp only [SlotValMap.union] at hs
      cases h1 : m_a k with
      | some _ => have hm := hdom_a.2 k hk (by simp [h1]); rw [hwo_A, hret_A, List.append_nil, List.append_nil] at hm; rw [List.map_append]; exact List.mem_append_left _ hm
      | none => rw [h1] at hs; rw [List.map_append]; exact List.mem_append_right _ (hnon k hk hs)
    have hdisj_ma_done : ∀ q ∈ doneOutKeys, m_a q.1 = none := fun q hq => by
      by_cases hed : ∃ p c i, q.1 = .edge p c i
      · rcases hed with ⟨p, c, i, heq⟩; rw [heq]
        cases hm : m_a (.edge p c i) with | none => rfl | some _ => exact absurd (by simp [hm]) (hne_a p c i)
      · exact OutputKeyDom_none_of_not_mem hdom_a (fun p c i he => hed ⟨p, c, i, he⟩) fun hm => by
          rw [hwo_A, hret_A, List.append_nil, List.append_nil, List.mem_map] at hm; rcases hm with ⟨q', hq', hqeq⟩
          exact hdisj_out A (.head _) q' hq' (hqeq ▸ List.mem_map_of_mem hq)
    have h_er' : ∀ p ∈ absOutKeys A ++ doneOutKeys, ∀ τ' a',
        (m_a.union m_acc) p.1 = some ⟨τ', a'⟩ → τ'.eraseSlotTy = p.2.eraseSlotTy := fun p hp τ' a' hm => by
      rcases List.mem_append.mp hp with hpA | hpd
      · have hacc_none : m_acc p.1 = none := by
          cases hm0 : m_acc p.1 with | none => rfl | some _ =>
            exfalso; by_cases hed : ∃ a b c, p.1 = .edge a b c
            · rcases hed with ⟨a, b, c, heq⟩; rw [heq] at hm0; exact hedge a b c (by simp [hm0])
            · exact hdisj_out A (.head _) p hpA (hnon p.1 (fun a b c he => hed ⟨a, b, c, he⟩) (by simp [hm0]))
        dsimp only [SlotValMap.union] at hm
        cases h1 : m_a p.1 with
        | some v1 => rw [h1] at hm; cases hm; exact h_er_a p hpA τ' a' h1
        | none => rw [h1, hacc_none] at hm; cases hm
      · dsimp only [SlotValMap.union] at hm; rw [hdisj_ma_done p hpd] at hm; exact h_er p hpd τ' a' hm
    ihave HoutA_bag := (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_a A.entries (F_abs A.id) hlen_A).1 $$ HoutA
    irevert HoutA_bag; rw [h_absOut]; iintro HoutA_bag
    ihave HoutA_u := (WireSlotBag_union_left (ks := absOutKeys A) (m₁ := m_a) (m₂ := m_acc)) $$ HoutA_bag
    ihave Hdone_u := (WireSlotBag_union_right (ks := doneOutKeys) (m₁ := m_a) (m₂ := m_acc) hdisj_ma_done) $$ Hdone
    ihave Hdone' := (WireSlotBag_append env ctx bridge L γt slotRes (absOutKeys A) doneOutKeys (m_a.union m_acc)).2 $$ [HoutA_u Hdone_u]
    · isplitl [HoutA_u]
      · iexact HoutA_u
      · iexact Hdone_u
    imod dagComb_foldl_toAbsNested env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx env₁ edges F_abs
      TermPost As_rest m_in (m_a.union m_acc) (absOutKeys A ++ doneOutKeys) Ψ
      (fun B hB => hflat B (.tail _ hB)) hdisj_in_rest hdisj_out_rest hpw.2 hedge' hnon' h_er'
      $$ Hrest Hpool1 Hdone' Hin_rest Hwp_rest with ⟨%m_out, %⟨hedge_fin, hnon_fin, h_er_fin⟩, Hpool2, Hout_fin, Hψ⟩
    have hp_out : (As_rest.flatMap absOutKeys ++ (absOutKeys A ++ doneOutKeys)).Perm
        (absOutKeys A ++ As_rest.flatMap absOutKeys ++ doneOutKeys) := by
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := As_rest.flatMap absOutKeys) (l₂ := absOutKeys A)).append_right doneOutKeys
    imodintro; iexists m_out
    isplitr
    · ipureintro; refine ⟨hedge_fin, fun k hk hs => ?_, fun p hp τ' a' hm => h_er_fin p (hp_out.symm.subset hp) τ' a' hm⟩
      rw [List.mem_map]; have hm := hnon_fin k hk hs; rw [List.mem_map] at hm; rcases hm with ⟨q, hq, rfl⟩
      exact ⟨q, hp_out.subset hq, rfl⟩
    iframe Hpool2 Hψ; iapply (dagComb_wireSlotBag_perm env ctx bridge L γt slotRes hp_out m_out); iexact Hout_fin

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_flatMap_absKeys (xs : List RegionAbs) :
    (xs.flatMap RegionAbs.entries).flatMap absInKeysOfEntry = xs.flatMap absInKeys ∧
    (xs.flatMap RegionAbs.entries).flatMap absOutKeysOfEntry = xs.flatMap absOutKeys := by
  induction xs with | nil => exact ⟨rfl, rfl⟩ | cons B Bs ih =>
    simp only [List.flatMap_cons, List.flatMap_append, absInKeys, absOutKeys]; exact ⟨congrArg _ ih.1, congrArg _ ih.2⟩

/-- Nested mutable-borrow relay constructor (`ToAbsBackSync.mutBorrowNested` against the
    un-erased `m_out_in.insert (.loan ℓ) ty_outer a` map), combining `As_in` sequentially
    for any `env_outer` satisfying `hback_id : env_outer.backs aid = back_outer`
    (`OwnAbsDagNoEdge` form). -/
theorem OwnAbsDagNoEdge_of_toAbsMutBorrowNested {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env₁ env_outer : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (F_abs : AbsId → List AbsEntryFrac) (aid : AbsId) (regions : List RegionVar)
    (ℓ ℓ_in : LLBC.Loan) (ty_outer τ_in : SymTy) (As_in : List RegionAbs)
    (back_outer : LocalBackClosure ctx) (held_outer : IProp GF)
    (hlen_As : ∀ B ∈ As_in, B.entries.length = (F_abs B.id).length)
    (hflat_As : ∀ B ∈ As_in, ectx.inWiresOf B.id = [] ∧ ectx.outWiresOf B.id = [] ∧
      ectx.retiredWires B.id = [] ∧ B.parents = [] ∧ ectx.consumers B.id = [] ∧
      edgesExtraIn edges B.id = [] ∧ edgesExtraOut edges B.id = [])
    (hpw : As_in.Pairwise (fun A B =>
      (∀ p ∈ absInKeys B, p.1 ∉ (absOutKeys A).map Prod.fst) ∧
      (∀ q ∈ absOutKeys B, q.1 ∉ (absOutKeys A).map Prod.fst)))
    (hmem_in : (.loan ℓ_in, τ_in) ∈ As_in.flatMap absOutKeys)
    (her_in : τ_in.eraseSlotTy = ty_outer.eraseSlotTy)
    (hcompat_in : ∀ (m : SlotValMap ctx) (a₁ : ctx.carrier τ_in) (a₂ : ctx.carrier ty_outer),
      m.getTyped? (.loan ℓ_in) τ_in = some a₁ → m.getTyped? (.loan ℓ_in) ty_outer = some a₂ →
      SlotCarrierBridgeRel env ctx bridge τ_in a₁ → SlotCarrierBridgeRel env ctx bridge ty_outer a₂)
    (hnot_ell : ∀ q ∈ As_in.flatMap absOutKeys, q.1 ≠ .loan ℓ)
    (hpay_outer : ∀ (a : ctx.carrier ty_outer), SlotCarrierBridgeRel env ctx bridge ty_outer a →
      held_outer ⊢@{IProp GF} LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty_outer a)
    (hback : back_outer = fun m_in => do
      let m_out_in ← As_in.foldl (fun accM A => do let m_acc ← accM; let m_a ← env₁.backs A.id (m_acc.union m_in); pure (m_a.union m_acc)) (pure (SlotValMap.empty ctx))
      match m_out_in.getTyped? (.loan ℓ_in) ty_outer with
      | some a => pure (m_out_in.insert (.loan ℓ) ty_outer a)
      | none => _root_.Aeneas.ITree.ub "missing ToAbs mutBorrowNested input")
    (hback_id : env_outer.backs aid = back_outer) :
    let A_outer : RegionAbs := { id := aid, regions, entries := .borrowMut ℓ (.ignored ty_outer) :: As_in.flatMap RegionAbs.entries }
    let fs_outer : List AbsEntryFrac := .none :: As_in.flatMap (fun A => F_abs A.id)
    (hwo_outer : ectx.outWiresOf aid = []) →
    (hcons_outer : ectx.consumers aid = []) → (hexOut_outer : edgesExtraOut edges aid = []) →
    ([∗list] B ∈ As_in, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₁ edges B (F_abs B.id)) -∗
    held_outer -∗
    OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_outer edges A_outer fs_outer := by
  intro A_outer fs_outer hwo_outer hcons_outer hexOut_outer
  have hlen_tail : (As_in.flatMap RegionAbs.entries).length = (As_in.flatMap (fun A => F_abs A.id)).length := by
    simp only [List.length_flatMap]; congr 1; exact List.map_congr_left fun B hB => hlen_As B hB
  have hlen_outer : A_outer.entries.length = fs_outer.length := by dsimp only [A_outer, fs_outer]; simp [hlen_tail]
  let held : IProp GF := iprop(held_outer ∗
    [∗list] B ∈ As_in, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₁ edges B (F_abs B.id))
  iintro HAs Hhold
  ihave Hentry := dagComb_ownAbsDagNoEdge_intro held hlen_outer $$ [HAs Hhold]
  · dsimp only [held]
    isplitl [Hhold]
    · iexact Hhold
    · iexact HAs
  iapply Hentry
  iintro %m_in %TermPost %Ψ Hhold' Hpool Hin _ _ _ Hwp
  irevert Hhold'; dsimp only [held]; iintro ⟨Hho, HAs'⟩
  have h_out_eq := (dagComb_flatMap_absKeys As_in).2
  have h_in_eq : A_outer.entries.flatMap absInKeysOfEntry = As_in.flatMap absInKeys := by
    dsimp only [A_outer]; simp only [List.flatMap_cons, absInKeysOfEntry, List.nil_append]
    exact (dagComb_flatMap_absKeys As_in).1
  ihave Hin_bag := (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m_in A_outer.entries).1 $$ Hin
  irevert Hin_bag; rw [h_in_eq]; iintro Hin_bag
  irevert Hwp; dsimp only [A_outer]; rw [hback_id, hback, _root_.Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
  have hdone_empty : ⊢@{IProp GF} WireSlotBag env ctx bridge L γt slotRes U ([] : List (BackSlotKey × SymTy)) (SlotValMap.empty ctx) := by
    rw [WireSlotBag_nil]; itrivial
  ihave Hdone_empty := hdone_empty
  imod dagComb_foldl_toAbsNested env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx env₁ edges F_abs
    TermPost As_in m_in (SlotValMap.empty ctx) [] _
    hflat_As (fun _ _ _ _ hm => by cases hm) (fun _ _ _ _ hm => by cases hm) hpw
    (fun _ _ _ h => by simp [SlotValMap.empty] at h) (fun _ _ h => by simp [SlotValMap.empty] at h)
    (fun _ hp _ _ _ => by cases hp)
    $$ HAs' Hpool Hdone_empty Hin_bag Hwp with ⟨%m_out_in, %⟨hedge_in, hnon_in, h_er_in⟩, Hpool1, Hbag_in, Hwp_cont⟩
  irevert Hbag_in; rw [List.append_nil] at h_er_in ⊢; iintro Hbag_in
  obtain ⟨pre_k, suf_k, hmem_sp⟩ := List.mem_iff_append.mp hmem_in
  have hsplit := hmem_sp ▸ (WireSlotBag_append env ctx bridge L γt slotRes (U := U) pre_k ((.loan ℓ_in, τ_in) :: suf_k) m_out_in).1
  icases hsplit $$ Hbag_in with ⟨Hpre_k, Hrest_k⟩
  icases (WireSlotBag_cons env ctx bridge L γt slotRes (U := U) (.loan ℓ_in, τ_in) suf_k m_out_in).1 $$ Hrest_k with ⟨Hslot_in, Hsuf_k⟩
  irevert Hslot_in; unfold SlotResEntry; iintro ⟨%a₁, %⟨hg1, hrel1⟩, Hpay1⟩
  obtain ⟨a₂, hg2⟩ : ∃ a₂ : ctx.carrier ty_outer, m_out_in.getTyped? (.loan ℓ_in) ty_outer = some a₂ := by
    unfold SlotValMap.getTyped? at hg1
    cases hm : m_out_in (.loan ℓ_in) with
    | none => rw [hm] at hg1; cases hg1
    | some p =>
      rcases p with ⟨τ', a'⟩
      have he2 : τ'.eraseSlotTy = ty_outer.eraseSlotTy := (h_er_in (.loan ℓ_in, τ_in) hmem_in τ' a' hm).trans her_in
      unfold SlotValMap.getTyped?; rw [hm]; dsimp only
      by_cases h2 : τ' = ty_outer
      · subst h2; exact ⟨a', by simp⟩
      · simp [h2, he2]
  have hrel2 := hcompat_in m_out_in a₁ a₂ hg1 hg2 hrel1
  have h_mk_slot : ∀ (k : BackSlotKey) (τ : SymTy) (a : ctx.carrier τ),
      m_out_in.getTyped? k τ = some a → SlotCarrierBridgeRel env ctx bridge τ a →
      LoanMutSlotPayload env ctx bridge L γt slotRes U k τ a ⊢@{IProp GF}
        SlotResEntry env ctx bridge L γt slotRes U k τ m_out_in := fun k τ a hg hr => by
    unfold SlotResEntry; iintro Hp; iexists a; isplitr; · { ipureintro; exact ⟨hg, hr⟩ }; · iexact Hp
  ihave Hslot_in' := h_mk_slot (.loan ℓ_in) τ_in a₁ hg1 hrel1 $$ Hpay1
  ihave Hrest_out := (WireSlotBag_cons env ctx bridge L γt slotRes (U := U) (.loan ℓ_in, τ_in) suf_k m_out_in).2 $$ [Hslot_in' Hsuf_k]
  · isplitl [Hslot_in']
    · iexact Hslot_in'
    · iexact Hsuf_k
  ihave Hbag_out_in := (WireSlotBag_append env ctx bridge L γt slotRes (U := U) pre_k ((.loan ℓ_in, τ_in) :: suf_k) m_out_in).2 $$ [Hpre_k Hrest_out]
  · isplitl [Hpre_k]
    · iexact Hpre_k
    · iexact Hrest_out
  irevert Hbag_out_in; rw [← hmem_sp]; iintro Hbag_out_in
  let m_out := m_out_in.insert (.loan ℓ) ty_outer a₂
  irevert Hwp_cont; rw [hg2, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp_cont; imod Hwp_cont with Hψ
  have hdom : OutputKeyDom A_outer (ectx.outWiresOf A_outer.id) (ectx.retiredWires A_outer.id) m_out := by
    refine ⟨fun p c i hs => ?_, fun k hk hs => ?_⟩
    · dsimp only [m_out, SlotValMap.insert] at hs; simp only [show (BackSlotKey.edge p c i == .loan ℓ) = false by simp, Bool.false_eq_true, ↓reduceIte] at hs
      exact False.elim (hedge_in p c i hs)
    · by_cases heq : k = .loan ℓ
      · subst heq; simp [A_outer, absOutKeys, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?]
      · dsimp only [m_out, SlotValMap.insert] at hs; simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hs
        have hm := hnon_in k hk hs; rw [List.append_nil] at hm; rw [List.mem_map] at hm
        rcases hm with ⟨q, hq, rfl⟩
        refine List.mem_append_left _ (List.mem_map.mpr ⟨q, List.mem_append_left _ ?_, rfl⟩)
        dsimp only [A_outer, absOutKeys]; simp only [List.flatMap_cons, h_out_eq]; exact List.mem_append_right _ hq
  have hno_edge : ∀ p c k, (m_out (.edge p c k)).isSome = true → False := fun p c k hs => by
    dsimp only [m_out, SlotValMap.insert] at hs; simp only [show (BackSlotKey.edge p c k == .loan ℓ) = false by simp, Bool.false_eq_true, ↓reduceIte] at hs
    exact hedge_in p c k hs
  ihave Hbag_out_tail := (WireSlotBag_congr_map (ks := As_in.flatMap absOutKeys) (m₁ := m_out_in) (m₂ := m_out)
    fun q hq => by simp [m_out, SlotValMap.insert, beq_false_of_ne (hnot_ell q hq)]).1 $$ Hbag_out_in
  have h_er_out : ∀ p ∈ absOutKeys A_outer, ∀ τ' a', m_out p.1 = some ⟨τ', a'⟩ → τ'.eraseSlotTy = p.2.eraseSlotTy := by
    intro p hp τ' a' hm
    dsimp only [A_outer, absOutKeys] at hp
    simp only [List.flatMap_cons, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?, Option.toList_some,
      List.map_cons, List.map_nil, List.singleton_append, h_out_eq, List.mem_cons] at hp
    rcases hp with rfl | hp_tl
    · dsimp only [m_out, SlotValMap.insert] at hm
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hm; cases hm; rfl
    · dsimp only [m_out, SlotValMap.insert] at hm
      simp only [beq_false_of_ne (hnot_ell p hp_tl), Bool.false_eq_true, ↓reduceIte] at hm
      exact h_er_in p hp_tl τ' a' hm
  ihave Hpay_out := hpay_outer a₂ hrel2 $$ Hho
  imodintro; iexists m_out; isplitr; · ipureintro; exact ⟨hdom, hno_edge, h_er_out⟩
  isplitl [Hpool1]; · iexact Hpool1
  isplitl [Hpay_out Hbag_out_tail]
  · iapply (InterpAbsOutEntries_cons env ctx bridge L Γ Γ_symB S γt slotRes m_out
      (.borrowMut ℓ (.ignored ty_outer)) (As_in.flatMap RegionAbs.entries) .none (As_in.flatMap (fun A => F_abs A.id))).mpr
    isplitl [Hpay_out]
    · dsimp only [InterpAbsOutEntry, SymVal.absBorrowMutPointeeTy?]; unfold SlotResEntry; iexists a₂
      isplitr; · ipureintro; exact ⟨SlotValMap.getTyped?_insert_self _ (.loan ℓ) ty_outer a₂, hrel2⟩
      · iexact Hpay_out
    · iapply (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out
        (As_in.flatMap RegionAbs.entries) (As_in.flatMap (fun A => F_abs A.id)) hlen_tail).mpr
      rw [h_out_eq]; iexact Hbag_out_tail
  isplitl []; · rw [hwo_outer]; simp only [WireSlotBag_nil]; itrivial
  isplitl []; · rw [hcons_outer]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · rw [hexOut_outer]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  iexact Hψ

/-- `OwnAbsDagEntry` wrapper for `OwnAbsDagNoEdge_of_toAbsMutBorrowNested`. -/
theorem OwnAbsDagEntry_of_toAbsMutBorrowNested {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env₁ env_outer : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (F_abs : AbsId → List AbsEntryFrac) (aid : AbsId) (regions : List RegionVar)
    (ℓ ℓ_in : LLBC.Loan) (ty_outer τ_in : SymTy) (As_in : List RegionAbs)
    (back_outer : LocalBackClosure ctx) (held_outer : IProp GF)
    (hlen_As : ∀ B ∈ As_in, B.entries.length = (F_abs B.id).length)
    (hflat_As : ∀ B ∈ As_in, ectx.inWiresOf B.id = [] ∧ ectx.outWiresOf B.id = [] ∧
      ectx.retiredWires B.id = [] ∧ B.parents = [] ∧ ectx.consumers B.id = [] ∧
      edgesExtraIn edges B.id = [] ∧ edgesExtraOut edges B.id = [])
    (hpw : As_in.Pairwise (fun A B =>
      (∀ p ∈ absInKeys B, p.1 ∉ (absOutKeys A).map Prod.fst) ∧
      (∀ q ∈ absOutKeys B, q.1 ∉ (absOutKeys A).map Prod.fst)))
    (hmem_in : (.loan ℓ_in, τ_in) ∈ As_in.flatMap absOutKeys)
    (her_in : τ_in.eraseSlotTy = ty_outer.eraseSlotTy)
    (hcompat_in : ∀ (m : SlotValMap ctx) (a₁ : ctx.carrier τ_in) (a₂ : ctx.carrier ty_outer),
      m.getTyped? (.loan ℓ_in) τ_in = some a₁ → m.getTyped? (.loan ℓ_in) ty_outer = some a₂ →
      SlotCarrierBridgeRel env ctx bridge τ_in a₁ → SlotCarrierBridgeRel env ctx bridge ty_outer a₂)
    (hnot_ell : ∀ q ∈ As_in.flatMap absOutKeys, q.1 ≠ .loan ℓ)
    (hpay_outer : ∀ (a : ctx.carrier ty_outer), SlotCarrierBridgeRel env ctx bridge ty_outer a →
      held_outer ⊢@{IProp GF} LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty_outer a)
    (hback : back_outer = fun m_in => do
      let m_out_in ← As_in.foldl (fun accM A => do let m_acc ← accM; let m_a ← env₁.backs A.id (m_acc.union m_in); pure (m_a.union m_acc)) (pure (SlotValMap.empty ctx))
      match m_out_in.getTyped? (.loan ℓ_in) ty_outer with
      | some a => pure (m_out_in.insert (.loan ℓ) ty_outer a)
      | none => _root_.Aeneas.ITree.ub "missing ToAbs mutBorrowNested input")
    (hback_id : env_outer.backs aid = back_outer) :
    let A_outer : RegionAbs := { id := aid, regions, entries := .borrowMut ℓ (.ignored ty_outer) :: As_in.flatMap RegionAbs.entries }
    let fs_outer : List AbsEntryFrac := .none :: As_in.flatMap (fun A => F_abs A.id)
    (hwo_outer : ectx.outWiresOf aid = []) →
    (hcons_outer : ectx.consumers aid = []) → (hexOut_outer : edgesExtraOut edges aid = []) →
    ([∗list] B ∈ As_in, OwnAbsDagNoEdge env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₁ edges B (F_abs B.id)) -∗
    held_outer -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_outer edges A_outer fs_outer := by
  intro A_outer fs_outer hwo_outer hcons_outer hexOut_outer
  iintro HAs Hho
  iapply (OwnAbsDagNoEdge.to_entry (env := env) (ctx := ctx) (bridge := bridge) (MSpecs := MSpecs))
  ihave Hno := OwnAbsDagNoEdge_of_toAbsMutBorrowNested env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx
    env₁ env_outer edges F_abs aid regions ℓ ℓ_in ty_outer τ_in As_in back_outer held_outer
    hlen_As hflat_As hpw hmem_in her_in hcompat_in hnot_ell hpay_outer hback hback_id
    hwo_outer hcons_outer hexOut_outer $$ HAs Hho
  iexact Hno

/-! ### `Call` Edge Predicate (`dagCallEdgePred`) & `OwnAbsDagEntry_of_makeCallBack` -/

private theorem dagComb_readSlotKeysRightProd?_congr_map {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {m₁ m₂ : SlotValMap ctx} :
    ∀ (ks : List BackSlotKey) (τs : List SymTy),
      (∀ k ∈ ks, m₁ k = m₂ k) → readSlotKeysRightProd? ctx m₁ ks τs = readSlotKeysRightProd? ctx m₂ ks τs
  | [], [], _ => rfl
  | [k], [τ], h => by simp only [readSlotKeysRightProd?]; exact SlotValMap.getTyped?_congr (h k (.head _))
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, h => by
    simp only [readSlotKeysRightProd?]
    rw [SlotValMap.getTyped?_congr (h k₁ (.head _)),
      dagComb_readSlotKeysRightProd?_congr_map (k₂ :: ks) (τ₂ :: τs) (fun k hk => h k (.tail _ hk))]
  | [], _ :: _, _ | [_], [], _ | _ :: _ :: _, [], _ | [_], _ :: _ :: _, _ | _ :: _ :: _, [_], _ => rfl

/-- `EdgeResCtx.edgeRes` predicate reading `(List.range slotTys.length).map (.edge prodId consId)`
    for `pipe_ρ → main_ρ` (`pipeOutWire`) or `main_{r_short} → main_{r_long}` (`mainOutWire`). -/
noncomputable def dagCallEdgePred {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (prodId consId : AbsId) (slotTys : List SymTy)
    (wirePred : Nat → (τ : SymTy) → ctx.carrier τ → IProp GF) (m : SlotValMap ctx) : IProp GF :=
  let keys := (List.range slotTys.length).map (BackSlotKey.edge prodId consId)
  iprop(∃ a : rightProdType (slotTys.map ctx.carrier),
    ⌜readSlotKeysRightProd? ctx m keys slotTys = some a⌝ ∗
    [∗list] k ↦ p ∈ unpackRightProd ctx slotTys a, wirePred k p.1 p.2)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Every `dagCallEdgePred ctx prodId consId ...` depends strictly on `.edge prodId consId _` keys. -/
theorem dagCallEdgePred_scoped {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (prodId consId : AbsId) (slotTys : List SymTy)
    (wirePred : Nat → (τ : SymTy) → ctx.carrier τ → IProp GF) {m₁ m₂ : SlotValMap ctx}
    (h : ∀ k, m₁ (.edge prodId consId k) = m₂ (.edge prodId consId k)) :
    dagCallEdgePred (GF := GF) ctx prodId consId slotTys wirePred m₁ ⊣⊢@{IProp GF}
      dagCallEdgePred ctx prodId consId slotTys wirePred m₂ := by
  unfold dagCallEdgePred; dsimp only
  rw [dagComb_readSlotKeysRightProd?_congr_map
    ((List.range slotTys.length).map (BackSlotKey.edge prodId consId)) slotTys
    (m₁ := m₁) (m₂ := m₂) fun k hk => by rw [List.mem_map] at hk; rcases hk with ⟨i, _, rfl⟩; exact h i]
  exact .rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_unpackRightProd_map_fst {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
    ∀ (τs : List SymTy) (a : rightProdType (τs.map ctx.carrier)), (unpackRightProd ctx τs a).map Sigma.fst = τs
  | [], _ | [_], _ => rfl
  | τ₁ :: τ₂ :: τs, (_, tl) => by
    simp only [unpackRightProd, List.map_cons]; exact congrArg (τ₁ :: ·) (dagComb_unpackRightProd_map_fst ctx (τ₂ :: τs) tl)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private def dagComb_slotListOk {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (m : SlotValMap ctx) :
    List BackSlotKey → List (Σ τ : SymTy, ctx.carrier τ) → Prop
  | [], [] => True
  | k :: ks, ⟨τ, a⟩ :: ps => m.getTyped? k τ = some a ∧ dagComb_slotListOk ctx m ks ps
  | _, _ => False

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_slotListOk_read_iff {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {m : SlotValMap ctx} :
    ∀ (ks : List BackSlotKey) (τs : List SymTy) (a : rightProdType (τs.map ctx.carrier)),
      ks.length = τs.length → (readSlotKeysRightProd? ctx m ks τs = some a ↔ dagComb_slotListOk ctx m ks (unpackRightProd ctx τs a))
  | [], [], (), _ => by simp [readSlotKeysRightProd?, unpackRightProd, dagComb_slotListOk]
  | [k], [τ], a, _ => by simp [readSlotKeysRightProd?, unpackRightProd, dagComb_slotListOk]
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, (a₁, tl), hlen => by
    have ih := dagComb_slotListOk_read_iff (m := m) (k₂ :: ks) (τ₂ :: τs) tl (Nat.succ.inj hlen)
    simp only [readSlotKeysRightProd?, bind, Option.bind, unpackRightProd, dagComb_slotListOk]
    constructor
    · intro h; cases hg1 : m.getTyped? k₁ τ₁ with | none => rw [hg1] at h; cases h | some v₁ =>
        rw [hg1] at h; dsimp only at h; cases hr : readSlotKeysRightProd? ctx m (k₂ :: ks) (τ₂ :: τs) with
        | none => rw [hr] at h; cases h | some tl' => rw [hr] at h; cases h; exact ⟨rfl, ih.mp hr⟩
    · rintro ⟨hg1, htl⟩; rw [hg1]; dsimp only; rw [ih.mpr htl]; rfl
  | [], _ :: _, _, hlen | _ :: _, [], _, hlen | [_], _ :: _ :: _, _, hlen | _ :: _ :: _, [_], _, hlen => by simp at hlen

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_slotListOk_write {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} :
    ∀ (ks : List BackSlotKey) (τs : List SymTy) (m m' : SlotValMap ctx) (a : rightProdType (τs.map ctx.carrier)),
      ks.Nodup → ks.length = τs.length → writeSlotKeysRightProd ctx m ks τs a = some m' →
      dagComb_slotListOk ctx m' ks (unpackRightProd ctx τs a)
  | [], [], _, _, (), _, _, _ => trivial
  | [k], [τ], m, m', a, _, _, hw => by
    simp only [writeSlotKeysRightProd, Option.some.injEq] at hw; subst hw
    simp [unpackRightProd, dagComb_slotListOk, SlotValMap.getTyped?_insert_self]
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, m, m', (a₁, tl), hnd, hlen, hw => by
    rw [List.nodup_cons] at hnd; rw [writeSlotKeysRightProd] at hw
    refine ⟨?_, dagComb_slotListOk_write (k₂ :: ks) (τ₂ :: τs) (m.insert k₁ τ₁ a₁) m' tl hnd.2 (Nat.succ.inj hlen) hw⟩
    rw [SlotValMap.getTyped?_congr (writeSlotKeysRightProd_eq_of_not_mem (k₂ :: ks) (τ₂ :: τs) (m.insert k₁ τ₁ a₁) m' tl k₁ hnd.1 hw)]
    exact SlotValMap.getTyped?_insert_self m k₁ τ₁ a₁
  | [], _ :: _, _, _, _, _, hlen, _ | _ :: _, [], _, _, _, _, hlen, _ | [_], _ :: _ :: _, _, _, _, _, hlen, _ | _ :: _ :: _, [_], _, _, _, _, hlen, _ => by simp at hlen

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_slotListOk_take {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {m : SlotValMap ctx} :
    ∀ {ks : List BackSlotKey} {ps : List (Σ τ : SymTy, ctx.carrier τ)} (n : Nat),
      dagComb_slotListOk ctx m ks ps → dagComb_slotListOk ctx m (ks.take n) (ps.take n)
  | _, _, 0, _ | [], [], _ + 1, _ => by simp [dagComb_slotListOk]
  | k :: _, ⟨_, _⟩ :: _, n + 1, h => ⟨h.1, dagComb_slotListOk_take n h.2⟩
  | [], _ :: _, _ + 1, h | _ :: _, [], _ + 1, h => False.elim h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_slotListOk_drop {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {m : SlotValMap ctx} :
    ∀ {ks : List BackSlotKey} {ps : List (Σ τ : SymTy, ctx.carrier τ)} (n : Nat),
      dagComb_slotListOk ctx m ks ps → dagComb_slotListOk ctx m (ks.drop n) (ps.drop n)
  | _, _, 0, h | [], [], _ + 1, h => h
  | _ :: _, ⟨_, _⟩ :: _, n + 1, h => dagComb_slotListOk_drop n h.2
  | [], _ :: _, _ + 1, h | _ :: _, [], _ + 1, h => False.elim h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_repack_unpack {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
    ∀ (ps : List (Σ τ : SymTy, ctx.carrier τ)),
      ∃ a : rightProdType ((ps.map Sigma.fst).map ctx.carrier), unpackRightProd ctx (ps.map Sigma.fst) a = ps
  | [] => ⟨(), rfl⟩
  | [⟨_, a⟩] => ⟨a, rfl⟩
  | ⟨_, a₁⟩ :: p₂ :: ps => by
    obtain ⟨tl, htl⟩ := dagComb_repack_unpack ctx (p₂ :: ps)
    exact ⟨(a₁, tl), by
      have hstep : unpackRightProd ctx (List.map Sigma.fst (⟨_, a₁⟩ :: p₂ :: ps)) (a₁, tl) =
          ⟨_, a₁⟩ :: unpackRightProd ctx (List.map Sigma.fst (p₂ :: ps)) tl := rfl
      rw [hstep, htl]⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Extract any contiguous slice `(off, len)` written by `writeSlotKeysRightProd` directly back
    via `readSlotKeysRightProd?`, preserving the exact `unpackRightProd` slice. -/
theorem readSlotKeysRightProd?_of_write_slice {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {m m' : SlotValMap ctx}
    {ks : List BackSlotKey} {τs : List SymTy} {a : rightProdType (τs.map ctx.carrier)}
    (hnd : ks.Nodup) (hlen : ks.length = τs.length)
    (hw : writeSlotKeysRightProd ctx m ks τs a = some m') (off len : Nat) :
    ∃ a_sub : rightProdType (((τs.drop off).take len).map ctx.carrier),
      readSlotKeysRightProd? ctx m' ((ks.drop off).take len) ((τs.drop off).take len) = some a_sub ∧
      unpackRightProd ctx ((τs.drop off).take len) a_sub = ((unpackRightProd ctx τs a).drop off).take len := by
  have hok := dagComb_slotListOk_take len (dagComb_slotListOk_drop off (dagComb_slotListOk_write ks τs m m' a hnd hlen hw))
  let ps_sub := ((unpackRightProd ctx τs a).drop off).take len
  have hmap : ps_sub.map Sigma.fst = (τs.drop off).take len := by
    simp only [ps_sub, List.map_take, List.map_drop, dagComb_unpackRightProd_map_fst]
  obtain ⟨a_raw, ha_raw⟩ := dagComb_repack_unpack ctx ps_sub
  have ha_sub : ∃ a_sub : rightProdType (((τs.drop off).take len).map ctx.carrier),
      unpackRightProd ctx ((τs.drop off).take len) a_sub = ps_sub := by rw [← hmap]; exact ⟨a_raw, ha_raw⟩
  obtain ⟨a_sub, ha_eq⟩ := ha_sub
  refine ⟨a_sub, (dagComb_slotListOk_read_iff _ _ a_sub (by simp [hlen])).mpr (ha_eq.symm ▸ hok), ha_eq⟩

omit [LLBCBaseGS GF] in
/-- Lift a slice `wirePred` tuple written by `writeSlotKeysRightProd` directly into `dagCallEdgePred`. -/
theorem dagCallEdgePred_of_write_slice {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {m m' : SlotValMap ctx}
    {ks : List BackSlotKey} {τs : List SymTy} {a : rightProdType (τs.map ctx.carrier)}
    (hnd : ks.Nodup) (hlen : ks.length = τs.length)
    (hw : writeSlotKeysRightProd ctx m ks τs a = some m')
    (prodId consId : AbsId) (off : Nat) (slotTys : List SymTy)
    (wirePred : Nat → (τ : SymTy) → ctx.carrier τ → IProp GF)
    (hks_slice : (ks.drop off).take slotTys.length = (List.range slotTys.length).map (BackSlotKey.edge prodId consId))
    (hτs_slice : (τs.drop off).take slotTys.length = slotTys) :
    ([∗list] k ↦ p ∈ ((unpackRightProd ctx τs a).drop off).take slotTys.length, wirePred k p.1 p.2) ⊢@{IProp GF}
      dagCallEdgePred ctx prodId consId slotTys wirePred m' := by
  obtain ⟨a_sub, hread, hunp⟩ := readSlotKeysRightProd?_of_write_slice hnd hlen hw off slotTys.length
  revert a_sub hread hunp; rw [hks_slice, hτs_slice]; intro a_sub hread hunp
  unfold dagCallEdgePred; iintro Hw; iexists a_sub; isplitr; · ipureintro; exact hread
  rw [hunp]; iexact Hw

/-- Unified `Call` closure bridge (`MainBackClosureSpec` / `PipeBackClosureSpec` via
    `makeCallBack`), consuming `inRes` via `readSlotKeysRightProd?`, threading `held_post`
    + `NaPool` + `|={⊤}=>` into `hout_unpack`, and producing `m_out` via `writeSlotKeysRightProd`. -/
theorem OwnAbsDagEntry_of_makeCallBack {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (A : RegionAbs) (fs : List AbsEntryFrac) (inKeys outKeys : List BackSlotKey) (inSlots outSlots : List SymTy)
    (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts inSlots outSlots ctx.adtMap)
    (InTuple : rightProdType (inSlots.map ctx.carrier) → IProp GF)
    (OutTuple : rightProdType (outSlots.map ctx.carrier) → IProp GF) (held held_post : IProp GF)
    (hlen : A.entries.length = fs.length) (hlen_out : outKeys.length = outSlots.length)
    (hsub_out : ∀ k, (∀ p c i, k ≠ .edge p c i) → k ∈ outKeys →
      k ∈ (absOutKeys A ++ ectx.outWiresOf A.id).map Prod.fst)
    (hedge_out : ∀ p c i, .edge p c i ∈ outKeys → p = A.id)
    (hback : env_exec.backs A.id = makeCallBack ctx inKeys outKeys inSlots outSlots cl)
    (hin_pack : ∀ m_in, InterpAbsInEntries env ctx bridge L γt slotRes U m_in A.entries -∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) m_in -∗
      ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id m_in) -∗
      ([∗list] p ∈ edgesExtraIn edges A.id, p.2 m_in) -∗
      ∃ a_in : rightProdType (inSlots.map ctx.carrier),
        ⌜readSlotKeysRightProd? ctx m_in inKeys inSlots = some a_in⌝ ∗ InTuple a_in)
    (hout_unpack : ∀ a_out m_out,
      ⌜writeSlotKeysRightProd ctx (SlotValMap.empty ctx) outKeys outSlots a_out = some m_out⌝ -∗
      held_post -∗ NaPool γt (↑unsyncN) -∗ OutTuple a_out -∗
      |={⊤}=>
        NaPool γt (↑unsyncN) ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ∗
        WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) m_out ∗
        ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ∗
        ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out))
    (hcl : ∀ (TermPost : TerminationInfo → IProp GF) (a_in : rightProdType (inSlots.map ctx.carrier))
        (Ψ_cl : rightProdType (outSlots.map ctx.carrier) → IProp GF),
      held -∗ NaPool γt (↑unsyncN) -∗ InTuple a_in -∗ _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (cl a_in) Ψ_cl -∗
      |={⊤}=> ∃ a_out : rightProdType (outSlots.map ctx.carrier), NaPool γt (↑unsyncN) ∗ held_post ∗ OutTuple a_out ∗ Ψ_cl a_out) :
    held -∗ OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  iintro Hheld
  ihave Hentry := OwnAbsDagEntry_of_pure_relay env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx env_exec edges A fs held hlen $$ Hheld
  iapply Hentry
  iintro %m_in %TermPost %Ψ Hh Hpool Hin Hwin Hpar HexIn Hwp
  icases hin_pack m_in $$ Hin Hwin Hpar HexIn with ⟨%a_in, %hread, HinTup⟩
  irevert Hwp; rw [hback]; unfold makeCallBack; rw [hread, _root_.Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
  ihave Hcl := hcl TermPost a_in (fun a_out => _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost
    (match writeSlotKeysRightProd ctx (SlotValMap.empty ctx) outKeys outSlots a_out with
     | none => _root_.Aeneas.ITree.ub "call backward output arity mismatch" | some m_out => pure m_out) Ψ)
    $$ Hh Hpool HinTup Hwp
  imod Hcl with ⟨%a_out, Hpool', Hheld_post, HoutTup, Hwp_cont⟩
  obtain ⟨m_out, hm_out⟩ := writeSlotKeysRightProd_some_of_length_eq outKeys outSlots (SlotValMap.empty ctx) a_out hlen_out
  irevert Hwp_cont; rw [hm_out]; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp_cont
  imod Hwp_cont with Hψ
  have hdom : OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out := by
    refine ⟨fun p c i hs => ?_, fun k hk hs => ?_⟩
    · by_cases hm : .edge p c i ∈ outKeys; · exact hedge_out p c i hm
      · rw [writeSlotKeysRightProd_eq_of_not_mem outKeys outSlots (SlotValMap.empty ctx) m_out a_out (.edge p c i) hm hm_out] at hs
        simp [SlotValMap.empty] at hs
    · by_cases hm : k ∈ outKeys; · exact List.mem_append_left _ (hsub_out k hk hm)
      · rw [writeSlotKeysRightProd_eq_of_not_mem outKeys outSlots (SlotValMap.empty ctx) m_out a_out k hm hm_out] at hs
        simp [SlotValMap.empty] at hs
  have h_pure_out : ⊢@{IProp GF} ⌜writeSlotKeysRightProd ctx (SlotValMap.empty ctx) outKeys outSlots a_out = some m_out⌝ := by
    ipureintro; exact hm_out
  ihave Hpure_out := h_pure_out
  ihave Hunpack := hout_unpack a_out m_out $$ Hpure_out Hheld_post Hpool' HoutTup
  imod Hunpack with ⟨Hpool'', HoutA, Hwout, Hcons, HexOut⟩
  imodintro; iexists m_out; isplitr; · ipureintro; exact hdom
  iframe Hpool'' HoutA Hwout Hcons HexOut Hψ

end BuildersAndCall

/-! ## Section 2: Partial Application & Pre/Post Map Adapters -/

section PartialApplyAndMap

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem dagComb_preMap_held {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env_exec env' : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A A' : RegionAbs} {fs fs' : List AbsEntryFrac}
    (P_pre : IProp GF) (f : SlotValMap ctx → SlotValMap ctx)
    (hid : A'.id = A.id) (hpar : A'.parents = A.parents) (hlen' : A'.entries.length = fs'.length)
    (hback' : env'.backs A.id = fun m => env_exec.backs A.id (f m))
    (hscoped_c : EdgeResScoped ectx)
    (hwf_e : HandoffEdgesWF { abs := [] } edges ∨ ∀ e ∈ edges, e.consId = A.id → HandoffEdgeScoped e)
    (hpres_edge : ∀ m_in p c i, (f m_in) (.edge p c i) = m_in (.edge p c i))
    (htrans_in : ∀ m_in : SlotValMap ctx, P_pre -∗
      InterpAbsInEntries env ctx bridge L γt slotRes U m_in A'.entries -∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A'.id) m_in -∗
      InterpAbsInEntries env ctx bridge L γt slotRes U (f m_in) A.entries ∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) (f m_in))
    (hout_dom : ∀ m_out : SlotValMap ctx,
      OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out →
      OutputKeyDom A' (ectx.outWiresOf A'.id) (ectx.retiredWires A'.id) m_out)
    (htrans_out : ∀ m_out : SlotValMap ctx,
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ⊢@{IProp GF}
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A'.entries fs') :
    P_pre -∗ OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env' edges A' fs' := by
  iintro HP Hentry
  iapply (OwnAbsDagEntry_frame_held (ectx' := ectx) (env_exec' := env')
    (edges' := edges) (A' := A') (fs' := fs') P_pre) $$ HP Hentry
  intro held; unfold InterpAbsDagWand
  iintro ⟨_, Hwand⟩
  isplitr; · ipureintro; exact hlen'
  iintro %m_in %TermPost %Ψ ⟨HP', Hh⟩ Hpool Hin Hwin Hpar HexIn Hwp
  icases htrans_in m_in $$ HP' Hin Hwin with ⟨Hin', Hwin'⟩
  irevert Hpar; rw [hid, hpar]; iintro Hpar
  ihave Hpar' := (dagComb_bigSepL_mono_mem (xs := A.parents) fun pid _ =>
    (hscoped_c.equiv_of_eq (fun idx => hpres_edge m_in pid A.id idx)).2) $$ Hpar
  ihave HexIn' := (dagComb_bigSepL_mono_mem (xs := edgesExtraIn edges A.id)
    (Ψ := fun q => q.2 (f m_in)) fun q hq => by
    simp only [edgesExtraIn, List.mem_map, List.mem_filter, beq_iff_eq] at hq
    rcases hq with ⟨e, ⟨he, hce⟩, rfl⟩
    have hs := match hwf_e with | Or.inl hw => (hw e he).1 | Or.inr hw => hw e he hce
    exact (hs.equiv_of_eq (fun idx => hpres_edge m_in e.prodId e.consId idx)).2) $$ HexIn
  irevert Hwp; rw [hback']; iintro Hwp
  imod Hwand $$ %(f m_in) %TermPost %Ψ Hh Hpool Hin' Hwin' Hpar' HexIn' Hwp with
    ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hψ⟩
  imodintro; iexists m_out
  isplitr; · ipureintro; have h := hout_dom m_out hdom; rw [hid] at h; exact h
  iframe Hpool' Hwout Hcons HexOut Hψ
  iapply htrans_out; iexact Hout

/-- General partial-application adapter for `env_exec.partialApplyKey A.id k τ a`, absorbing
    `P_key` into `held`, updating `(A, fs) ↦ (A', fs')`, and preserving `ectx.edgeRes` / `edges`
    automatically via `EdgeResScoped` & `HandoffEdgeScoped`. -/
theorem OwnAbsDagEntry_partialApplyKey {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A A' : RegionAbs} {fs fs' : List AbsEntryFrac}
    (k : BackSlotKey) (τ : SymTy) (a : ctx.carrier τ) (P_key : IProp GF)
    (hid : A'.id = A.id) (hpar : A'.parents = A.parents) (hlen' : A'.entries.length = fs'.length)
    (hscoped_c : EdgeResScoped ectx)
    (hwf_e : HandoffEdgesWF { abs := [] } edges ∨ ∀ e ∈ edges, e.consId = A.id → HandoffEdgeScoped e)
    (hnot_edge : ∀ p c i, k ≠ .edge p c i)
    (hnot_wireIn : ∀ p ∈ ectx.inWiresOf A.id, p.1 ≠ k)
    (htrans_in : ∀ m_in, P_key -∗ InterpAbsInEntries env ctx bridge L γt slotRes U m_in A'.entries -∗
      InterpAbsInEntries env ctx bridge L γt slotRes U (m_in.insert k τ a) A.entries)
    (hout_dom : ∀ m_out : SlotValMap ctx, OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out →
      OutputKeyDom A' (ectx.outWiresOf A'.id) (ectx.retiredWires A'.id) m_out)
    (htrans_out : ∀ m_out : SlotValMap ctx,
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ⊢@{IProp GF}
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A'.entries fs') :
    P_key -∗ OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx (env_exec.partialApplyKey A.id k τ a) edges A' fs' :=
  dagComb_preMap_held P_key (fun m => m.insert k τ a) hid hpar hlen'
    (by simp [SymExecEnv.partialApplyKey, SymExecEnv.insertBack]) hscoped_c hwf_e
    (fun _ p c i => by simp [SlotValMap.insert, beq_false_of_ne (hnot_edge p c i).symm])
    (fun m_in => by
      iintro HP Hin Hwin; isplitl [HP Hin]; · ihave Hin' := htrans_in m_in $$ HP Hin; iexact Hin'
      · irevert Hwin; rw [hid]; iintro Hwin
        iapply (WireSlotBag_congr_map (ks := ectx.inWiresOf A.id)
          (m₁ := m_in) (m₂ := m_in.insert k τ a) fun p hp => by simp [SlotValMap.insert, beq_false_of_ne (hnot_wireIn p hp)]).1
        iexact Hwin) hout_dom htrans_out

/-- Specialized `OwnAbsDagEntry_partialApplyKey` removing a single `.loanMut ℓ τ` entry
    at `A.entries = pre ++ [.loanMut ℓ τ] ++ suf` (`endMutLoanAbs`, `splitPendingMutBorrow{,Multi}`). -/
theorem OwnAbsDagEntry_partialApplyKey_loan {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs : List AbsEntryFrac} (pre suf : List AbsProjEntry) (ℓ : LLBC.Loan) (τ : SymTy) (a : ctx.carrier τ)
    (hes : A.entries = pre ++ [.loanMut ℓ τ] ++ suf) (hscoped_c : EdgeResScoped ectx)
    (hscoped_e : ∀ e ∈ edges, e.consId = A.id → HandoffEdgeScoped e)
    (hnot_wireIn : ∀ p ∈ ectx.inWiresOf A.id, p.1 ≠ .loan ℓ)
    (hnot_in_rest : ∀ p ∈ (pre ++ suf).flatMap absInKeysOfEntry, p.1 ≠ .loan ℓ) :
    let A' := { A with entries := pre ++ suf }
    let fs' := fs.take pre.length ++ fs.drop (pre.length + 1)
    ⌜SlotCarrierBridgeRel env ctx bridge τ a⌝ -∗ LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) τ a -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx (env_exec.partialApplyKey A.id (.loan ℓ) τ a) edges A' fs' := by
  intro A' fs'
  iintro %hrel Hpay Hentry
  have hlen_ent : OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs ⊢@{IProp GF}
      ⌜A.entries.length = fs.length⌝ ∗
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
    unfold OwnAbsDagEntry InterpAbsDagWand
    iintro ⟨%held, Hheld, %hlen, Hwand⟩
    isplitr; · ipureintro; exact hlen
    iexists held; isplitl [Hheld]; · iexact Hheld
    isplitr; · ipureintro; exact hlen
    iexact Hwand
  icases hlen_ent $$ Hentry with ⟨%hlen, Hentry'⟩
  have hlen' : A'.entries.length = fs'.length := by
    dsimp only [A', fs']; rw [hes] at hlen; simp only [List.length_append, List.length_singleton] at hlen ⊢
    simp [List.length_take, List.length_drop, ← hlen]; omega
  let P_key : IProp GF := iprop(⌜SlotCarrierBridgeRel env ctx bridge τ a⌝ ∗
    LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) τ a)
  have h_mk_pk : SlotCarrierBridgeRel env ctx bridge τ a →
      LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) τ a ⊢@{IProp GF} P_key := fun hr => by
    dsimp only [P_key]; iintro Hp; isplitr; · { ipureintro; exact hr }; · iexact Hp
  ihave Hpk := h_mk_pk hrel $$ Hpay
  ihave Hfin := OwnAbsDagEntry_partialApplyKey (A := A) (A' := A') (fs := fs) (fs' := fs')
    (.loan ℓ) τ a P_key rfl rfl hlen' hscoped_c (Or.inr hscoped_e)
    (fun _ _ _ h => by cases h) hnot_wireIn
    (fun m_in => by
      iintro ⟨%hrel', Hpay'⟩ Hin'
      iapply (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (m_in.insert (.loan ℓ) τ a) A.entries).2
      rw [hes, List.append_assoc]
      simp only [List.flatMap_append, List.flatMap_cons, absInKeysOfEntry, List.singleton_append]
      have hperm : (pre.flatMap absInKeysOfEntry ++ (BackSlotKey.loan ℓ, τ) :: suf.flatMap absInKeysOfEntry).Perm
          ((BackSlotKey.loan ℓ, τ) :: (pre ++ suf).flatMap absInKeysOfEntry) := by
        simpa only [List.flatMap_append] using (List.perm_middle (a := (BackSlotKey.loan ℓ, τ)))
      iapply (dagComb_wireSlotBag_perm env ctx bridge L γt slotRes hperm.symm (m_in.insert (.loan ℓ) τ a))
      iapply (WireSlotBag_cons env ctx bridge L γt slotRes (.loan ℓ, τ) _ _).mpr
      isplitl [Hpay']
      · unfold SlotResEntry; iexists a
        isplitr; · ipureintro; exact ⟨SlotValMap.getTyped?_insert_self _ (.loan ℓ) τ a, hrel'⟩
        · iexact Hpay'
      · iapply (WireSlotBag_congr_map (ks := (pre ++ suf).flatMap absInKeysOfEntry)
          (m₁ := m_in) (m₂ := m_in.insert (.loan ℓ) τ a) fun p hp => by
          simp [SlotValMap.insert, beq_false_of_ne (hnot_in_rest p hp)]).1
        iapply (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m_in (pre ++ suf)).1
        iexact Hin')
    (fun m_out hdom => by
      refine OutputKeyDom_mono (A := A) (A' := A') (w₁ := ectx.outWiresOf A.id) (w₂ := ectx.outWiresOf A'.id)
        (ret₁ := ectx.retiredWires A.id) (ret₂ := ectx.retiredWires A'.id) rfl (fun q hq => ?_) hdom
      dsimp only [absOutKeys] at hq; rw [hes, List.append_assoc] at hq
      simp only [List.flatMap_append, List.flatMap_cons, absOutKeysOfEntry_loanMut, List.flatMap_nil,
        List.append_nil, List.nil_append] at hq
      rw [List.mem_append] at hq ⊢
      rcases hq with hq | hret
      · refine Or.inl ?_
        rw [List.map_append, List.mem_append, List.mem_map, List.mem_map] at hq ⊢
        rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
        · exact Or.inl ⟨p, by dsimp only [A', absOutKeys]; rwa [List.flatMap_append], rfl⟩
        · exact Or.inr ⟨p, hp, rfl⟩
      · exact Or.inr hret)
    (fun m_out => by
      refine (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes
        m_out A.entries fs hlen).1.trans (.trans ?_ (InterpAbsOutEntries_equiv_wireSlotBag
          env ctx bridge L Γ Γ_symB S γt slotRes m_out A'.entries fs' hlen').2)
      rw [hes]; dsimp only [A']
      simp only [List.flatMap_append, List.flatMap_cons, absOutKeysOfEntry_loanMut, List.flatMap_nil,
        List.append_nil]; exact .rfl) $$ Hpk Hentry'
  iexact Hfin

/-- General partial-application adapter for `env_exec.partialApplyMap A.id m_fix`, absorbing
    `P_fix` into `held`, updating `(A, fs) ↦ (A', fs')`, and preserving `.edge` predicates
    automatically via `EdgeResScoped` & `HandoffEdgeScoped` when `m_fix` omits `.edge` keys. -/
theorem OwnAbsDagEntry_partialApplyMap {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A A' : RegionAbs} {fs fs' : List AbsEntryFrac} (m_fix : SlotValMap ctx) (P_fix : IProp GF)
    (hid : A'.id = A.id) (hpar : A'.parents = A.parents) (hlen' : A'.entries.length = fs'.length)
    (hscoped_c : EdgeResScoped ectx)
    (hwf_e : HandoffEdgesWF { abs := [] } edges ∨ ∀ e ∈ edges, e.consId = A.id → HandoffEdgeScoped e)
    (hm_fix_edge : ∀ p c i, m_fix (.edge p c i) = none)
    (htrans_in : ∀ m_in : SlotValMap ctx, P_fix -∗ InterpAbsInEntries env ctx bridge L γt slotRes U m_in A'.entries -∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A'.id) m_in -∗
      InterpAbsInEntries env ctx bridge L γt slotRes U (m_fix.union m_in) A.entries ∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) (m_fix.union m_in))
    (hout_dom : ∀ m_out : SlotValMap ctx, OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out →
      OutputKeyDom A' (ectx.outWiresOf A'.id) (ectx.retiredWires A'.id) m_out)
    (htrans_out : ∀ m_out : SlotValMap ctx,
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ⊢@{IProp GF}
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A'.entries fs') :
    P_fix -∗ OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx (env_exec.partialApplyMap A.id m_fix) edges A' fs' :=
  dagComb_preMap_held P_fix (m_fix.union) hid hpar hlen'
    (by simp [SymExecEnv.partialApplyMap, SymExecEnv.insertBack]) hscoped_c hwf_e
    (fun _ p c i => SlotValMap.union_eq_right (hm_fix_edge p c i)) htrans_in hout_dom htrans_out

/-- Specialized `OwnAbsDagEntry_partialApplyMap` absorbing a linear `WireSlotBag` for
    `removedKeys` (e.g. `projLinks` partial application in `endAbsFlat` / `endAbsDag`). -/
theorem OwnAbsDagEntry_partialApplyMap_of_wireBag {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A A' : RegionAbs} {fs fs' : List AbsEntryFrac} (removedKeys : List (BackSlotKey × SymTy)) (m_fix : SlotValMap ctx)
    (hid : A'.id = A.id) (hpar : A'.parents = A.parents) (hlen' : A'.entries.length = fs'.length)
    (hscoped_c : EdgeResScoped ectx)
    (hwf_e : HandoffEdgesWF { abs := [] } edges ∨ ∀ e ∈ edges, e.consId = A.id → HandoffEdgeScoped e)
    (hm_fix_edge : ∀ p c i, m_fix (.edge p c i) = none)
    (hm_fix_wireIn : ∀ p ∈ ectx.inWiresOf A.id, m_fix p.1 = none)
    (hm_fix_keep : ∀ p ∈ absInKeys A', m_fix p.1 = none) (hperm_in : (removedKeys ++ absInKeys A').Perm (absInKeys A))
    (hout_dom : ∀ m_out : SlotValMap ctx, OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out →
      OutputKeyDom A' (ectx.outWiresOf A'.id) (ectx.retiredWires A'.id) m_out)
    (htrans_out : ∀ m_out : SlotValMap ctx,
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ⊢@{IProp GF}
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A'.entries fs') :
    WireSlotBag env ctx bridge L γt slotRes U removedKeys m_fix -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx (env_exec.partialApplyMap A.id m_fix) edges A' fs' := by
  iintro Hfix Hentry
  ihave Hres := OwnAbsDagEntry_partialApplyMap (A := A) (A' := A') (fs := fs) (fs' := fs')
    m_fix (WireSlotBag env ctx bridge L γt slotRes U removedKeys m_fix)
    hid hpar hlen' hscoped_c hwf_e hm_fix_edge
    (fun m_in => by
      iintro Hrem Hin' Hwin'
      ihave Hrem_u := (WireSlotBag_union_left (ks := removedKeys) (m₁ := m_fix) (m₂ := m_in)) $$ Hrem
      ihave Hin_bag := (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m_in A'.entries).1 $$ Hin'
      have h_absIn' : A'.entries.flatMap absInKeysOfEntry = absInKeys A' := rfl
      irevert Hin_bag; rw [h_absIn']; iintro Hin_bag
      ihave Hin_u := (WireSlotBag_union_right (ks := absInKeys A') (m₁ := m_fix) (m₂ := m_in) hm_fix_keep) $$ Hin_bag
      ihave Hcomb := (WireSlotBag_append env ctx bridge L γt slotRes removedKeys (absInKeys A') (m_fix.union m_in)).2 $$
        [Hrem_u Hin_u]
      · isplitl [Hrem_u]
        · iexact Hrem_u
        · iexact Hin_u
      ihave Hperm_bag := (dagComb_wireSlotBag_perm env ctx bridge L γt slotRes hperm_in (m_fix.union m_in)) $$ Hcomb
      have h_absIn : absInKeys A = A.entries.flatMap absInKeysOfEntry := rfl
      irevert Hperm_bag; rw [h_absIn]; iintro Hperm_bag
      isplitl [Hperm_bag]
      · iapply (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (m_fix.union m_in) A.entries).2
        iexact Hperm_bag
      · irevert Hwin'; rw [hid]; iintro Hwin'
        iapply (WireSlotBag_union_right (ks := ectx.inWiresOf A.id) (m₁ := m_fix) (m₂ := m_in) hm_fix_wireIn)
        iexact Hwin')
    hout_dom htrans_out $$ Hfix Hentry
  iexact Hres

/-- General pre-map adapter for `env_exec.preMapBack A.id f`, directly discharging
    `prePackBoxBacks`, `prePackTupleBacks`, `prePackAdtBacks`, and `.projLoans`
    in `splitProjAdtBackWrap` when `f` preserves `.edge` keys. -/
theorem OwnAbsDagEntry_preMap {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A A' : RegionAbs} {fs fs' : List AbsEntryFrac} (f : SlotValMap ctx → SlotValMap ctx)
    (hid : A'.id = A.id) (hpar : A'.parents = A.parents) (hlen' : A'.entries.length = fs'.length)
    (hscoped_c : EdgeResScoped ectx)
    (hwf_e : HandoffEdgesWF { abs := [] } edges ∨ ∀ e ∈ edges, e.consId = A.id → HandoffEdgeScoped e)
    (hpres_edge : ∀ m_in p c i, (f m_in) (.edge p c i) = m_in (.edge p c i))
    (htrans_in : ∀ m_in : SlotValMap ctx, InterpAbsInEntries env ctx bridge L γt slotRes U m_in A'.entries -∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A'.id) m_in -∗
      InterpAbsInEntries env ctx bridge L γt slotRes U (f m_in) A.entries ∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) (f m_in))
    (hout_dom : ∀ m_out : SlotValMap ctx, OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out →
      OutputKeyDom A' (ectx.outWiresOf A'.id) (ectx.retiredWires A'.id) m_out)
    (htrans_out : ∀ m_out : SlotValMap ctx,
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ⊢@{IProp GF}
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A'.entries fs') :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx (env_exec.preMapBack A.id f) edges A' fs' := by
  iintro Hentry
  iapply (dagComb_preMap_held (MSpecs := MSpecs) (env_exec := env_exec) (env' := env_exec.preMapBack A.id f)
    iprop(emp) f hid hpar hlen'
    (by simp [SymExecEnv.preMapBack, SymExecEnv.insertBack]) hscoped_c hwf_e hpres_edge
    (fun m_in => by iintro _ Hin Hwin; ihave Hw := htrans_in m_in $$ Hin Hwin; iexact Hw)
    hout_dom htrans_out)
  · itrivial
  · iexact Hentry

/-- Generalized post-map adapter for `env_exec.postMapBack A.id g` permitting `ectx ↦ ectx'`
    wire updates (`splitPendingPostMap` consuming `.loanInner` out-wires as well as
    `splitProjAdtBackWrap`). -/
theorem OwnAbsDagEntry_postMap_ectx {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx ectx' : EdgeResCtx ctx GF} {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A A' : RegionAbs} {fs fs' : List AbsEntryFrac} (g : SlotValMap ctx → SlotValMap ctx)
    (hid : A'.id = A.id) (hpar : A'.parents = A.parents) (hlen' : A'.entries.length = fs'.length)
    (hscoped_c : EdgeResScoped ectx)
    (hwf_e : HandoffEdgesWF { abs := [] } edges ∨ ∀ e ∈ edges, e.prodId = A.id → HandoffEdgeScoped e)
    (hpres_edge : ∀ m_out p c i, (g m_out) (.edge p c i) = m_out (.edge p c i))
    (hwin_eq : ectx'.inWiresOf A'.id = ectx.inWiresOf A.id)
    (hcons_eq : ectx.consumers A.id = ectx'.consumers A'.id)
    (hpar_eq : ∀ pid ∈ A.parents, ∀ m, ectx'.edgeRes pid A'.id m ⊢@{IProp GF} ectx.edgeRes pid A.id m)
    (hcres_eq : ∀ cid ∈ ectx.consumers A.id, ∀ m, ectx.edgeRes A.id cid m ⊢@{IProp GF} ectx'.edgeRes A'.id cid m)
    (hin_trans : ∀ m_in : SlotValMap ctx, InterpAbsInEntries env ctx bridge L γt slotRes U m_in A'.entries ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U m_in A.entries)
    (hout_dom : ∀ m_out : SlotValMap ctx, OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out →
      OutputKeyDom A' (ectx'.outWiresOf A'.id) (ectx'.retiredWires A'.id) (g m_out))
    (htrans_out : ∀ m_out : SlotValMap ctx,
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs -∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) m_out -∗
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U (g m_out) A'.entries fs' ∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx'.outWiresOf A'.id) (g m_out)) :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' (env_exec.postMapBack A.id g) edges A' fs' := by
  iintro Hentry
  have hEmp : ⊢@{IProp GF} iprop(emp) := by itrivial
  ihave HEmp := hEmp
  iapply (OwnAbsDagEntry_frame_held (ectx' := ectx') (env_exec' := env_exec.postMapBack A.id g)
    (edges' := edges) (A' := A') (fs' := fs') iprop(emp)) $$ HEmp Hentry
  intro held; unfold InterpAbsDagWand
  iintro ⟨_, Hwand⟩
  isplitr; · ipureintro; exact hlen'
  iintro %m_in %TermPost %Ψ ⟨_, Hh⟩ Hpool Hin Hwin Hpar HexIn Hwp
  ihave Hin' := hin_trans m_in $$ Hin
  irevert Hwin; rw [hwin_eq]; iintro Hwin
  irevert Hpar; rw [hpar]; iintro Hpar
  ihave Hpar' := (dagComb_bigSepL_mono_mem (xs := A.parents) fun pid hp => hpar_eq pid hp m_in) $$ Hpar
  irevert HexIn; rw [hid]; iintro HexIn
  have hback_id : (env_exec.postMapBack A.id g).backs A.id =
      (fun m => do let m_out ← env_exec.backs A.id m; Pure.pure (g m_out)) := by
    simp [SymExecEnv.postMapBack, SymExecEnv.insertBack]
  irevert Hwp; rw [hback_id, _root_.Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
  imod Hwand $$ %m_in %TermPost %(fun m_out =>
    _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (Pure.pure (g m_out)) Ψ)
    Hh Hpool Hin' Hwin Hpar' HexIn Hwp with
    ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hwp_pure⟩
  irevert Hwp_pure; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp_pure
  imod Hwp_pure with Hψ
  icases htrans_out m_out $$ Hout Hwout with ⟨Hout', Hwout'⟩
  ihave Hcons_tr := (dagComb_bigSepL_mono_mem (xs := ectx.consumers A.id)
    (Ψ := fun cid => ectx.edgeRes A.id cid (g m_out)) fun cid _ =>
      (hscoped_c.equiv_of_eq (fun idx => (hpres_edge m_out A.id cid idx).symm)).1) $$ Hcons
  ihave Hcons' := (dagComb_bigSepL_mono_mem (xs := ectx.consumers A.id)
    (Ψ := fun cid => ectx'.edgeRes A'.id cid (g m_out)) fun cid hc =>
      hcres_eq cid hc (g m_out)) $$ Hcons_tr
  irevert Hcons'; rw [hcons_eq, hid]; iintro Hcons'
  ihave HexOut' := (dagComb_bigSepL_mono_mem (xs := edgesExtraOut edges A.id)
    (Ψ := fun q => q.2 (g m_out)) fun q hq => by
    simp only [edgesExtraOut, List.mem_map, List.mem_filter, beq_iff_eq] at hq
    rcases hq with ⟨e, ⟨he, hpe⟩, rfl⟩
    have hs := match hwf_e with | Or.inl hw => (hw e he).1 | Or.inr hw => hw e he hpe
    exact (hs.equiv_of_eq (fun idx => hpres_edge m_out e.prodId e.consId idx)).2) $$ HexOut
  imodintro; iexists (g m_out)
  isplitr; · ipureintro; have h := hout_dom m_out hdom; rw [hid] at h; exact h
  iframe Hpool' Hout' Hwout' Hcons' HexOut' Hψ

/-- Same-`ectx` post-map adapter for `env_exec.postMapBack A.id g` (`splitProjAdtBackWrap`,
    `splitPendingPostMap`). -/
theorem OwnAbsDagEntry_postMap {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A A' : RegionAbs} {fs fs' : List AbsEntryFrac} (g : SlotValMap ctx → SlotValMap ctx)
    (hid : A'.id = A.id) (hpar : A'.parents = A.parents) (hlen' : A'.entries.length = fs'.length)
    (hscoped_c : EdgeResScoped ectx)
    (hwf_e : HandoffEdgesWF { abs := [] } edges ∨ ∀ e ∈ edges, e.prodId = A.id → HandoffEdgeScoped e)
    (hpres_edge : ∀ m_out p c i, (g m_out) (.edge p c i) = m_out (.edge p c i))
    (hin_trans : ∀ m_in : SlotValMap ctx, InterpAbsInEntries env ctx bridge L γt slotRes U m_in A'.entries ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U m_in A.entries)
    (hout_dom : ∀ m_out : SlotValMap ctx, OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out →
      OutputKeyDom A' (ectx.outWiresOf A'.id) (ectx.retiredWires A'.id) (g m_out))
    (htrans_out : ∀ m_out : SlotValMap ctx,
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs -∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) m_out -∗
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U (g m_out) A'.entries fs' ∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A'.id) (g m_out)) :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx (env_exec.postMapBack A.id g) edges A' fs' :=
  OwnAbsDagEntry_postMap_ectx g hid hpar hlen' hscoped_c hwf_e hpres_edge
    (by rw [hid]) (by rw [hid]) (fun _ _ _ => by rw [hid]) (fun _ _ _ => by rw [hid])
    hin_trans hout_dom htrans_out

end PartialApplyAndMap

/-! ## Section 3: Renaming (`substLoan` / `substSymB`) & Inner-Loan Aliasing -/

section RenameAndAlias

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_map_attach_eq {f : SymVal → SymVal} (fs : List SymVal) :
    (fs.attach.map fun ⟨x, _⟩ => f x) = fs.map f := by
  induction fs with | nil => rfl | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]; exact congrArg (_ :: ·) ih

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_any_attach_eq {α : Type} (xs : List α) (p : α → Bool) :
    (xs.attach.any fun x => p x.val) = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.attach_cons, List.any_cons, List.any_map, Function.comp_def, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_substLoan_self_abs (ℓ : LLBC.Loan) (A : RegionAbs) :
    A.substLoan ℓ ℓ = A := by
  have hv : ∀ v : SymVal, v.substLoan ℓ ℓ = v := fun v => by
    induction v using SymVal.ind with
    | loanMut ℓ' _ | borrowShr ℓ' _ | borrowRes ℓ' _ => by_cases h : ℓ' = ℓ <;> simp [SymVal.substLoan, h]
    | borrowMut ℓ' _ ih | loanShr ℓ' _ ih => by_cases h : ℓ' = ℓ <;> simp [SymVal.substLoan, h, ih]
    | box _ ih => simp [SymVal.substLoan, ih]
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.substLoan, dagComb_map_attach_eq]; congr 1
      induction fs with | nil => rfl | cons f gs ihg => simp [ih f (.head _), ihg (fun g hg => ih g (.tail _ hg))]
    | _ => simp [SymVal.substLoan]
  rcases A with ⟨id, regs, pars, es, ce⟩
  simp only [RegionAbs.substLoan, RegionAbs.mk.injEq, true_and]
  have hid : ∀ e : AbsProjEntry, e.substLoan ℓ ℓ = e := fun e => by
    cases e with
    | loanMut ℓ' _ | borrowShr ℓ' _ => by_cases h : ℓ' = ℓ <;> simp [AbsProjEntry.substLoan, h]
    | borrowMut ℓ' v | loanShr ℓ' v => by_cases h : ℓ' = ℓ <;> simp [AbsProjEntry.substLoan, h, hv]
    | _ => rfl
  simp [List.map_congr_left fun e _ => hid e]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_substSymB_self_abs (σ : SymId) (A : RegionAbs) :
    A.substSymB σ σ = A := by
  have hv : ∀ v : SymVal, v.substSymB σ σ = v := fun v => by
    induction v using SymVal.ind with
    | symB σ' _ => by_cases h : σ' = σ <;> simp [SymVal.substSymB, h]
    | borrowMut _ _ ih | loanShr _ _ ih | box _ ih => simp [SymVal.substSymB, ih]
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.substSymB, dagComb_map_attach_eq]; congr 1
      induction fs with | nil => rfl | cons f gs ihg => simp [ih f (.head _), ihg (fun g hg => ih g (.tail _ hg))]
    | _ => simp [SymVal.substSymB]
  rcases A with ⟨id, regs, pars, es, ce⟩
  simp only [RegionAbs.substSymB, RegionAbs.mk.injEq, true_and]
  have hid : ∀ e : AbsProjEntry, e.substSymB σ σ = e := fun e => by
    cases e with
    | projLoans σ' _ _ | projBorrows σ' _ _ | symProj σ' _ _ _ =>
      by_cases h : σ' = σ <;> simp [AbsProjEntry.substSymB, h]
    | borrowMut _ v | loanShr _ v => simp [AbsProjEntry.substSymB, hv]
    | _ => rfl
  simp [List.map_congr_left fun e _ => hid e]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_ty?_tuple_step (f : SymVal) (fs : List SymVal) :
    (SymVal.tuple (f :: fs)).ty? =
      Option.bind f.ty? (fun t => match (SymVal.tuple fs).ty? with
        | some (.tuple ts) => some (.tuple (t :: ts)) | _ => none) := by
  have h_opt : ∀ (t : SymTy) (o : Option (List SymTy)),
      Option.map SymTy.tuple (do let ts ← o; Pure.pure (t :: ts)) =
        match Option.map SymTy.tuple o with | some (.tuple ts) => some (.tuple (t :: ts)) | _ => none :=
    fun t o => by cases o <;> rfl
  conv => lhs; rw [SymVal.ty?.eq_def]; dsimp only; arg 2; whnf
  cases hf : f.ty? with
  | none => dsimp only; rw [hf]; rfl
  | some t =>
    dsimp only; rw [hf]; dsimp only
    conv => rhs; rw [Option.bind_some, SymVal.ty?.eq_def]; dsimp only
    exact h_opt t _

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_ty?_subst_tuple (g : SymVal → SymVal) :
    ∀ fs : List SymVal, (∀ f ∈ fs, (g f).ty? = f.ty?) →
      (SymVal.tuple (fs.map g)).ty? = (SymVal.tuple fs).ty?
  | [], _ => rfl
  | f :: fs, hf => by
    simp only [List.map_cons, dagComb_ty?_tuple_step, hf f (.head _),
      dagComb_ty?_subst_tuple g fs (fun z hz => hf z (.tail _ hz))]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_absBorrowMutPointeeTy?_subst (g : SymVal → SymVal)
    (hg_ig : ∀ t, g (.ignored t) = .ignored t)
    (hg_ne : ∀ v, (∀ t, v ≠ .ignored t) → ∀ t, g v ≠ .ignored t)
    (hg_ty : ∀ v, (g v).ty? = v.ty?) (v : SymVal) :
    (g v).absBorrowMutPointeeTy? = v.absBorrowMutPointeeTy? := by
  by_cases hig : ∃ t, v = .ignored t
  · rcases hig with ⟨t, rfl⟩; simp [hg_ig, SymVal.absBorrowMutPointeeTy?]
  · have hne : ∀ t, v ≠ .ignored t := fun t h => hig ⟨t, h⟩
    have h1 : ∀ w : SymVal, (∀ t, w ≠ .ignored t) → w.absBorrowMutPointeeTy? = w.ty? := fun w hw => by
      cases w with | ignored t => exact absurd rfl (hw t) | _ => rfl
    rw [h1 _ (hg_ne v hne), h1 _ hne, hg_ty]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_absBorrowMutPointeeTy?_substLoan (ℓ_new ℓ_old : LLBC.Loan)
    (v : SymVal) : (v.substLoan ℓ_new ℓ_old).absBorrowMutPointeeTy? = v.absBorrowMutPointeeTy? := by
  refine dagComb_absBorrowMutPointeeTy?_subst (SymVal.substLoan ℓ_new ℓ_old)
    (fun _ => by simp [SymVal.substLoan]) (fun w hw t h => by cases w <;> simp [SymVal.substLoan] at h; exact hw t (congrArg SymVal.ignored h))
    (fun w => by
      induction w using SymVal.ind with
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [SymVal.substLoan, SymVal.ty?, ih]
      | array _ _ _ | slice _ _ _ => simp [SymVal.substLoan, SymVal.ty?]
      | tuple fs ih => simp only [SymVal.substLoan, dagComb_map_attach_eq]; exact dagComb_ty?_subst_tuple _ fs ih
      | _ => simp [SymVal.substLoan, SymVal.ty?]) v

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_absBorrowMutPointeeTy?_substSymB (σ_new σ_old : SymId)
    (v : SymVal) : (v.substSymB σ_new σ_old).absBorrowMutPointeeTy? = v.absBorrowMutPointeeTy? := by
  refine dagComb_absBorrowMutPointeeTy?_subst (SymVal.substSymB σ_new σ_old)
    (fun _ => by simp [SymVal.substSymB]) (fun w hw t h => by cases w <;> simp [SymVal.substSymB] at h; exact hw t (congrArg SymVal.ignored h))
    (fun w => by
      induction w using SymVal.ind with
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [SymVal.substSymB, SymVal.ty?, ih]
      | array _ _ _ | slice _ _ _ => simp [SymVal.substSymB, SymVal.ty?]
      | tuple fs ih => simp only [SymVal.substSymB, dagComb_map_attach_eq]; exact dagComb_ty?_subst_tuple _ fs ih
      | _ => simp [SymVal.substSymB, SymVal.ty?]) v

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_absKeys_substLoan (ℓ_new ℓ_old : LLBC.Loan) (A : RegionAbs)
    (hfr : A.containsLoan ℓ_new = false) :
    (absInKeys (A.substLoan ℓ_new ℓ_old) = (absInKeys A).map (fun (k, τ) => (k.swapLoan ℓ_new ℓ_old, τ)) ∧
     absOutKeys (A.substLoan ℓ_new ℓ_old) = (absOutKeys A).map (fun (k, τ) => (k.swapLoan ℓ_new ℓ_old, τ))) ∧
    (absInKeys (A.substLoan ℓ_new ℓ_old) = (absInKeys A).map (fun (k, τ) => (k.swapLoanKeepInner ℓ_new ℓ_old, τ)) ∧
     absOutKeys (A.substLoan ℓ_new ℓ_old) = (absOutKeys A).map (fun (k, τ) => (k.swapLoanKeepInner ℓ_new ℓ_old, τ))) := by
  have hent : ∀ e, e.containsLoan ℓ_new = false →
      (absInKeysOfEntry (e.substLoan ℓ_new ℓ_old) = (absInKeysOfEntry e).map (fun (k, τ) => (k.swapLoan ℓ_new ℓ_old, τ)) ∧
       absOutKeysOfEntry (e.substLoan ℓ_new ℓ_old) = (absOutKeysOfEntry e).map (fun (k, τ) => (k.swapLoan ℓ_new ℓ_old, τ))) ∧
      (absInKeysOfEntry (e.substLoan ℓ_new ℓ_old) = (absInKeysOfEntry e).map (fun (k, τ) => (k.swapLoanKeepInner ℓ_new ℓ_old, τ)) ∧
       absOutKeysOfEntry (e.substLoan ℓ_new ℓ_old) = (absOutKeysOfEntry e).map (fun (k, τ) => (k.swapLoanKeepInner ℓ_new ℓ_old, τ))) := by
    intro e hne_e; cases e with
    | loanMut ℓ τ =>
      simp only [AbsProjEntry.containsLoan, beq_eq_false_iff_ne] at hne_e
      simp [AbsProjEntry.substLoan, absInKeysOfEntry, absOutKeysOfEntry, BackSlotKey.swapLoan,
        BackSlotKey.swapLoanKeepInner, hne_e.symm]
    | borrowMut ℓ v =>
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hne_e
      simp [AbsProjEntry.substLoan, absInKeysOfEntry, absOutKeysOfEntry,
        dagComb_absBorrowMutPointeeTy?_substLoan, List.map_map, Function.comp_def,
        BackSlotKey.swapLoan, BackSlotKey.swapLoanKeepInner, hne_e.1.symm]
    | projLoans σ τ rs | projBorrows σ τ rs =>
      simp [AbsProjEntry.substLoan, absInKeysOfEntry, absOutKeysOfEntry, List.map_filterMap,
        Function.comp_def, BackSlotKey.swapLoan, BackSlotKey.swapLoanKeepInner]
    | symProj σ τ rs isLoan =>
      cases isLoan <;> simp [AbsProjEntry.substLoan, absInKeysOfEntry, absOutKeysOfEntry,
        List.map_filterMap, Function.comp_def, BackSlotKey.swapLoan, BackSlotKey.swapLoanKeepInner]
    | loanShr _ _ | borrowShr _ _ => simp [AbsProjEntry.substLoan, absInKeysOfEntry, absOutKeysOfEntry]
  have hall : ∀ es : List AbsProjEntry, (∀ e ∈ es, e.containsLoan ℓ_new = false) →
      ((es.map (AbsProjEntry.substLoan ℓ_new ℓ_old)).flatMap absInKeysOfEntry =
         (es.flatMap absInKeysOfEntry).map (fun (k, τ) => (k.swapLoan ℓ_new ℓ_old, τ)) ∧
       (es.map (AbsProjEntry.substLoan ℓ_new ℓ_old)).flatMap absOutKeysOfEntry =
         (es.flatMap absOutKeysOfEntry).map (fun (k, τ) => (k.swapLoan ℓ_new ℓ_old, τ))) ∧
      ((es.map (AbsProjEntry.substLoan ℓ_new ℓ_old)).flatMap absInKeysOfEntry =
         (es.flatMap absInKeysOfEntry).map (fun (k, τ) => (k.swapLoanKeepInner ℓ_new ℓ_old, τ)) ∧
       (es.map (AbsProjEntry.substLoan ℓ_new ℓ_old)).flatMap absOutKeysOfEntry =
         (es.flatMap absOutKeysOfEntry).map (fun (k, τ) => (k.swapLoanKeepInner ℓ_new ℓ_old, τ))) := by
    intro es hes; induction es with | nil => simp | cons e es ih =>
      have h1 := hent e (hes e (.head _)); have h2 := ih (fun z hz => hes z (.tail _ hz))
      simp only [List.map_cons, List.flatMap_cons, List.map_append]
      exact ⟨⟨by rw [h1.1.1, h2.1.1], by rw [h1.1.2, h2.1.2]⟩, ⟨by rw [h1.2.1, h2.2.1], by rw [h1.2.2, h2.2.2]⟩⟩
  exact hall A.entries fun e he => by
    cases hc : e.containsLoan ℓ_new
    · rfl
    · exfalso; have := List.any_eq_true.mpr ⟨e, he, hc⟩; rw [← RegionAbs.containsLoan, hfr] at this; cases this

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_absKeys_substSymB (σ_new σ_old : SymId) (A : RegionAbs)
    (hfr : A.containsSym σ_new = false) :
    absInKeys (A.substSymB σ_new σ_old) = (absInKeys A).map (fun (k, τ) => (k.swapSym σ_new σ_old, τ)) ∧
    absOutKeys (A.substSymB σ_new σ_old) = (absOutKeys A).map (fun (k, τ) => (k.swapSym σ_new σ_old, τ)) := by
  have hent : ∀ e, e.containsSym σ_new = false →
      absInKeysOfEntry (e.substSymB σ_new σ_old) = (absInKeysOfEntry e).map (fun (k, τ) => (k.swapSym σ_new σ_old, τ)) ∧
      absOutKeysOfEntry (e.substSymB σ_new σ_old) = (absOutKeysOfEntry e).map (fun (k, τ) => (k.swapSym σ_new σ_old, τ)) := by
    intro e hne_e; cases e with
    | projLoans σ τ rs | projBorrows σ τ rs =>
      simp only [AbsProjEntry.containsSym, beq_eq_false_iff_ne] at hne_e
      simp [AbsProjEntry.substSymB, absInKeysOfEntry, absOutKeysOfEntry, List.map_filterMap,
        Function.comp_def, BackSlotKey.swapSym, hne_e.symm]
    | symProj σ τ rs isLoan =>
      simp only [AbsProjEntry.containsSym, beq_eq_false_iff_ne] at hne_e
      cases isLoan <;> simp [AbsProjEntry.substSymB, absInKeysOfEntry, absOutKeysOfEntry,
        List.map_filterMap, Function.comp_def, BackSlotKey.swapSym, hne_e.symm]
    | borrowMut ℓ v =>
      simp [AbsProjEntry.substSymB, absInKeysOfEntry, absOutKeysOfEntry,
        dagComb_absBorrowMutPointeeTy?_substSymB, List.map_map, Function.comp_def, BackSlotKey.swapSym]
    | loanMut _ _ => simp [AbsProjEntry.substSymB, absInKeysOfEntry, absOutKeysOfEntry, BackSlotKey.swapSym]
    | loanShr _ _ | borrowShr _ _ => simp [AbsProjEntry.substSymB, absInKeysOfEntry, absOutKeysOfEntry]
  have hall : ∀ es : List AbsProjEntry, (∀ e ∈ es, e.containsSym σ_new = false) →
      (es.map (AbsProjEntry.substSymB σ_new σ_old)).flatMap absInKeysOfEntry =
        (es.flatMap absInKeysOfEntry).map (fun (k, τ) => (k.swapSym σ_new σ_old, τ)) ∧
      (es.map (AbsProjEntry.substSymB σ_new σ_old)).flatMap absOutKeysOfEntry =
        (es.flatMap absOutKeysOfEntry).map (fun (k, τ) => (k.swapSym σ_new σ_old, τ)) := by
    intro es hes; induction es with | nil => simp | cons e es ih =>
      have h1 := hent e (hes e (.head _)); have h2 := ih (fun z hz => hes z (.tail _ hz))
      simp only [List.map_cons, List.flatMap_cons, List.map_append]
      exact ⟨by rw [h1.1, h2.1], by rw [h1.2, h2.2]⟩
  exact hall A.entries fun e he => by
    cases hc : e.containsSym σ_new
    · rfl
    · exfalso; have := List.any_eq_true.mpr ⟨e, he, hc⟩; rw [← RegionAbs.containsSym, hfr] at this; cases this

private theorem dagComb_wireSlotBag_swap {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U₁ U₂ : LLBC.Loan → Option Nat}
    (swapK : BackSlotKey → BackSlotKey) (swapM : SlotValMap ctx → SlotValMap ctx)
    (hslot : ∀ k τ m, SlotResEntry env ctx bridge L₁ γt slotRes U₁ k τ (swapM m) =
      SlotResEntry env ctx bridge L₂ γt (slotRes.precomp swapK) U₂ (swapK k) τ m)
    (ks : List (BackSlotKey × SymTy)) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L₁ γt slotRes U₁ ks (swapM m) ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L₂ γt (slotRes.precomp swapK) U₂ (ks.map (fun (k, τ) => (swapK k, τ))) m := by
  induction ks with
  | nil => simp only [List.map_nil, WireSlotBag_nil]; exact .rfl
  | cons p ks ih =>
    refine (WireSlotBag_cons env ctx bridge L₁ γt slotRes p ks (swapM m)).trans
      (.trans ?_ (WireSlotBag_cons env ctx bridge L₂ γt (slotRes.precomp swapK) (swapK p.1, p.2) _ m).symm)
    rw [hslot p.1 p.2 m]; exact BI.sep_congr .rfl ih

private theorem dagComb_ownAbsDagEntry_swap {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U₁ U₂ : LLBC.Loan → Option Nat} {ectx ectx' : EdgeResCtx ctx GF}
    {env_exec env' : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A A' : RegionAbs} {fs : List AbsEntryFrac}
    (swapK : BackSlotKey → BackSlotKey) (swapM : SlotValMap ctx → SlotValMap ctx)
    (h_edge_m : ∀ m p c i, swapM m (.edge p c i) = m (.edge p c i))
    (h_non_k : ∀ k, (∀ p c i, k ≠ .edge p c i) → ∀ p c i, swapK k ≠ .edge p c i)
    (h_apply_m : ∀ (m : SlotValMap ctx) k, swapM m k = m (swapK k))
    (hinvol_k : ∀ k, swapK (swapK k) = k)
    (hslot : ∀ k τ m, SlotResEntry env ctx bridge L₁ γt slotRes U₁ k τ (swapM m) =
      SlotResEntry env ctx bridge L₂ γt (slotRes.precomp swapK) U₂ (swapK k) τ m)
    (hid : A'.id = A.id) (hpar : A'.parents = A.parents) (hlen_e : A'.entries.length = A.entries.length)
    (hin_keys : absInKeys A' = (absInKeys A).map (fun (k, τ) => (swapK k, τ)))
    (hout_keys : absOutKeys A' = (absOutKeys A).map (fun (k, τ) => (swapK k, τ)))
    (hwin_eq : ectx'.inWiresOf A'.id = (ectx.inWiresOf A.id).map (fun (k, τ) => (swapK k, τ)))
    (hwout_eq : ectx'.outWiresOf A'.id = (ectx.outWiresOf A.id).map (fun (k, τ) => (swapK k, τ)))
    (hret_eq : ectx'.retiredWires A'.id = (ectx.retiredWires A.id).map swapK)
    (hcons_eq : ectx'.consumers A'.id = ectx.consumers A.id)
    (hscoped_c : EdgeResScoped ectx)
    (hpar_eq : ∀ pid ∈ A.parents, ∀ m, ectx'.edgeRes pid A.id m ⊣⊢@{IProp GF} ectx.edgeRes pid A.id m)
    (hcres_eq : ∀ cid ∈ ectx.consumers A.id, ∀ m, ectx.edgeRes A.id cid m ⊣⊢@{IProp GF} ectx'.edgeRes A.id cid m)
    (hwf_e : HandoffEdgesWF { abs := [] } edges ∨
      ∀ e ∈ edges, (e.consId = A.id ∨ e.prodId = A.id) → HandoffEdgeScoped e)
    (hback_eq : env'.backs A'.id = fun m => do let m' ← env_exec.backs A.id (swapM m); Pure.pure (swapM m')) :
    OwnAbsDagEntry env ctx bridge MSpecs L₁ Γ Γ_symB S γt slotRes U₁ ectx env_exec edges A fs ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L₂ Γ Γ_symB S γt (slotRes.precomp swapK) U₂ ectx' env' edges A' fs := by
  unfold OwnAbsDagEntry InterpAbsDagWand
  iintro ⟨%held, Hheld, %hlen, Hwand⟩
  iexists held; isplitl [Hheld]; · iexact Hheld
  isplitr; · ipureintro; exact hlen_e.trans hlen
  iintro %m_in %TermPost %Ψ Hh Hpool Hin Hwin Hpar HexIn Hwp
  ihave Hin_bag := (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L₂ γt (slotRes.precomp swapK) m_in A'.entries).1 $$ Hin
  have h_in_A' : A'.entries.flatMap absInKeysOfEntry = absInKeys A' := rfl
  irevert Hin_bag; rw [h_in_A', hin_keys]; iintro Hin_bag
  ihave Hin_sw := (dagComb_wireSlotBag_swap swapK swapM hslot (absInKeys A) m_in).2 $$ Hin_bag
  have h_in_A : absInKeys A = A.entries.flatMap absInKeysOfEntry := rfl
  irevert Hin_sw; rw [h_in_A]; iintro Hin_sw
  ihave Hin_A := (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L₁ γt slotRes (swapM m_in) A.entries).2 $$ Hin_sw
  irevert Hwin; rw [hwin_eq]; iintro Hwin
  ihave Hwin_A := (dagComb_wireSlotBag_swap swapK swapM hslot (ectx.inWiresOf A.id) m_in).2 $$ Hwin
  irevert Hpar; rw [hid, hpar]; iintro Hpar
  ihave Hpar_tr := (dagComb_bigSepL_mono_mem (xs := A.parents) fun pid hp => (hpar_eq pid hp m_in).1) $$ Hpar
  ihave Hpar_A := (dagComb_bigSepL_mono_mem (xs := A.parents) fun pid _ =>
    (hscoped_c.equiv_of_eq (fun idx => (h_edge_m m_in pid A.id idx).symm)).1) $$ Hpar_tr
  ihave HexIn_A := (dagComb_bigSepL_mono_mem (xs := edgesExtraIn edges A.id)
    (Ψ := fun q => q.2 (swapM m_in)) fun q hq => by
    simp only [edgesExtraIn, List.mem_map, List.mem_filter, beq_iff_eq] at hq
    rcases hq with ⟨e, ⟨he, hce⟩, rfl⟩
    have hs := match hwf_e with | Or.inl hw => (hw e he).1 | Or.inr hw => hw e he (Or.inl hce)
    exact (hs.equiv_of_eq (fun idx => (h_edge_m m_in e.prodId e.consId idx).symm)).1) $$ HexIn
  have hback_eq' : env'.backs A.id = _ := hid ▸ hback_eq
  irevert Hwp; rw [hback_eq', _root_.Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
  imod Hwand $$ %(swapM m_in) %TermPost %(fun m_out =>
    _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (Pure.pure (swapM m_out)) Ψ)
    Hh Hpool Hin_A Hwin_A Hpar_A HexIn_A Hwp with
    ⟨%m_out, %hdom, Hpool', Hout_A, Hwout_A, Hcons_A, HexOut_A, Hwp_pure⟩
  irevert Hwp_pure; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp_pure
  imod Hwp_pure with Hψ
  have hdom' : OutputKeyDom A' (ectx'.outWiresOf A'.id) (ectx'.retiredWires A'.id) (swapM m_out) := by
    refine ⟨fun p c i hs => ?_, fun k hk hs => ?_⟩
    · rw [h_edge_m m_out p c i] at hs; exact hid ▸ hdom.1 p c i hs
    · rw [h_apply_m m_out k] at hs
      have hm := hdom.2 (swapK k) (h_non_k k hk) hs
      rcases List.mem_append.mp hm with hm_out | hm_ret
      · rw [List.mem_map] at hm_out; rcases hm_out with ⟨q, hq, hqeq⟩
        refine List.mem_append_left _ (List.mem_map.mpr ⟨(swapK q.1, q.2), ?_, by simp [hqeq, hinvol_k]⟩)
        rw [List.mem_append, hout_keys, hwout_eq]
        rcases List.mem_append.mp hq with hq1 | hq2
        · exact Or.inl (List.mem_map.mpr ⟨q, hq1, rfl⟩)
        · exact Or.inr (List.mem_map.mpr ⟨q, hq2, rfl⟩)
      · exact List.mem_append_right _ (hret_eq ▸ List.mem_map.mpr ⟨swapK k, hm_ret, hinvol_k k⟩)
  have hm_invol : ∀ k, swapM (swapM m_out) k = m_out k := fun k => by rw [h_apply_m, h_apply_m, hinvol_k]
  ihave Hout_bag := (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L₁ Γ Γ_symB S γt slotRes
    m_out A.entries fs hlen).1 $$ Hout_A
  have h_out_A : A.entries.flatMap absOutKeysOfEntry = absOutKeys A := rfl
  irevert Hout_bag; rw [h_out_A]; iintro Hout_bag
  ihave Hout_bag' := (WireSlotBag_congr_map (ks := absOutKeys A)
    (m₁ := m_out) (m₂ := swapM (swapM m_out)) fun p _ => (hm_invol p.1).symm).1 $$ Hout_bag
  ihave Hout_sw := (dagComb_wireSlotBag_swap swapK swapM hslot (absOutKeys A) (swapM m_out)).1 $$ Hout_bag'
  have h_out_A' : absOutKeys A' = A'.entries.flatMap absOutKeysOfEntry := rfl
  irevert Hout_sw; rw [← hout_keys, h_out_A']; iintro Hout_sw
  ihave Hout' := (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L₂ Γ Γ_symB S γt (slotRes.precomp swapK)
    (swapM m_out) A'.entries fs (hlen_e.trans hlen)).2 $$ Hout_sw
  ihave Hwout_A' := (WireSlotBag_congr_map (ks := ectx.outWiresOf A.id)
    (m₁ := m_out) (m₂ := swapM (swapM m_out)) fun p _ => (hm_invol p.1).symm).1 $$ Hwout_A
  ihave Hwout' := (dagComb_wireSlotBag_swap swapK swapM hslot (ectx.outWiresOf A.id) (swapM m_out)).1 $$ Hwout_A'
  irevert Hwout'; rw [← hwout_eq]; iintro Hwout'
  ihave Hcons_tr := (dagComb_bigSepL_mono_mem (xs := ectx.consumers A.id)
    (Ψ := fun cid => ectx.edgeRes A.id cid (swapM m_out)) fun cid _ =>
      (hscoped_c.equiv_of_eq (fun idx => (h_edge_m m_out A.id cid idx).symm)).1) $$ Hcons_A
  ihave Hcons' := (dagComb_bigSepL_mono_mem (xs := ectx.consumers A.id)
    (Ψ := fun cid => ectx'.edgeRes A.id cid (swapM m_out)) fun cid hc =>
      (hcres_eq cid hc (swapM m_out)).1) $$ Hcons_tr
  irevert Hcons'; rw [← hcons_eq]; iintro Hcons'
  ihave HexOut' := (dagComb_bigSepL_mono_mem (xs := edgesExtraOut edges A.id)
    (Ψ := fun q => q.2 (swapM m_out)) fun q hq => by
    simp only [edgesExtraOut, List.mem_map, List.mem_filter, beq_iff_eq] at hq
    rcases hq with ⟨e, ⟨he, hpe⟩, rfl⟩
    have hs := match hwf_e with | Or.inl hw => (hw e he).1 | Or.inr hw => hw e he (Or.inr hpe)
    exact (hs.equiv_of_eq (fun idx => (h_edge_m m_out e.prodId e.consId idx).symm)).1) $$ HexOut_A
  imodintro; iexists (swapM m_out)
  isplitr; · ipureintro; rw [← hid]; exact hdom'
  irevert Hwout'; rw [hid]; iintro Hwout'
  iframe Hpool' Hout' Hwout' Hcons' HexOut' Hψ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_foldl_max_le : ∀ (xs : List Nat) (init x : Nat),
    (init ≤ xs.foldl max init) ∧ (x ∈ xs → x ≤ xs.foldl max init)
  | [], init, x => ⟨Nat.le_refl _, fun h => by cases h⟩
  | y :: ys, init, x => by
    have ih := dagComb_foldl_max_le ys (max init y) x
    refine ⟨Nat.le_trans (Nat.le_max_left init y) ih.1, fun h => ?_⟩
    rcases List.mem_cons.mp h with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right init x) ih.1
    · exact ih.2 htl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_edgeResCtxWF_swap {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω Ω' : SymState} {ectx ectx' : EdgeResCtx ctx GF}
    (swapK : BackSlotKey → BackSlotKey) (hinvol : ∀ k, swapK (swapK k) = k)
    (habs_map : ∃ f : RegionAbs → RegionAbs, Ω'.abs = Ω.abs.map f ∧
      ∀ A ∈ Ω.abs, (f A).id = A.id ∧ (f A).parents = A.parents)
    (hcons_eq : ∀ id, ectx'.consumers id = ectx.consumers id)
    (heres_eq : ectx'.edgeRes = ectx.edgeRes)
    (hwin_eq : ∀ A ∈ Ω.abs, ectx'.inWiresOf A.id = (ectx.inWiresOf A.id).map (fun (k, τ) => (swapK k, τ)))
    (hwout_eq : ∀ A ∈ Ω.abs, ectx'.outWiresOf A.id = (ectx.outWiresOf A.id).map (fun (k, τ) => (swapK k, τ)))
    (hret_eq : ∀ A ∈ Ω.abs, ectx'.retiredWires A.id = (ectx.retiredWires A.id).map swapK)
    (hret_key : ∀ k, (∃ o r, k = .loanInner o r ∨ k = .outerToPipe o r) →
      ∃ o' r', swapK k = .loanInner o' r' ∨ swapK k = .outerToPipe o' r')
    (hclr_eq : ∀ aid, ectx.isClearedAt aid → ectx'.isClearedAt aid)
    (hwf : EdgeResCtxWF Ω ectx) : EdgeResCtxWF Ω' ectx' := by
  rcases habs_map with ⟨f, hΩ', hf_id⟩
  have hinj : Function.Injective swapK := fun a b h => by rw [← hinvol a, ← hinvol b, h]
  have hids : Ω'.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id := by
    rw [hΩ', List.map_map]; exact List.map_congr_left fun A hA => (hf_id A hA).1
  have hnd_wires : ∀ (w w' : AbsId → List (BackSlotKey × SymTy)),
      (∀ A ∈ Ω.abs, w' A.id = (w A.id).map (fun (k, τ) => (swapK k, τ))) →
      ((Ω.abs.flatMap fun A => w A.id).map Prod.fst).Nodup →
      ((Ω'.abs.flatMap fun A => w' A.id).map Prod.fst).Nodup := by
    intro w w' hw hnd
    have hnd_map : ∀ xs : List BackSlotKey, xs.Nodup → (xs.map swapK).Nodup := fun xs hxs => by
      induction xs with | nil => exact .nil | cons x xs ih =>
        simp only [List.map_cons, List.nodup_cons] at hxs ⊢
        exact ⟨fun hm => by rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hyx⟩; exact hxs.1 (hinj hyx ▸ hy), ih hxs.2⟩
    have hcongr : ∀ xs : List RegionAbs, (∀ A ∈ xs, A ∈ Ω.abs) →
        xs.flatMap (fun A => (w' (f A).id).map Prod.fst) = xs.flatMap (fun A => ((w A.id).map Prod.fst).map swapK) := by
      intro xs hxs; induction xs with | nil => rfl | cons A As ih =>
        simp only [List.flatMap_cons, (hf_id A (hxs A (.head _))).1, hw A (hxs A (.head _)), List.map_map,
          ih (fun B hB => hxs B (.tail _ hB))]; rfl
    have hflat : (Ω'.abs.flatMap fun A => w' A.id).map Prod.fst = ((Ω.abs.flatMap fun A => w A.id).map Prod.fst).map swapK := by
      rw [hΩ', List.flatMap_map, List.map_flatMap, List.map_flatMap, List.map_flatMap]; exact hcongr Ω.abs (fun _ h => h)
    rw [hflat]; exact hnd_map _ hnd
  refine ⟨by rw [hids]; exact hwf.1, ?_, fun P hP => ?_, fun P hP k' hk' => ?_,
    hnd_wires _ _ hwin_eq hwf.2.2.2.2.1, hnd_wires _ _ hwout_eq hwf.2.2.2.2.2.1, ?_, ?_⟩
  · intro p c m₁ m₂ h; rw [heres_eq]; exact hwf.2.1 p c m₁ m₂ h
  · rw [hΩ', List.mem_map] at hP; rcases hP with ⟨P₀, hP₀, rfl⟩
    have ⟨hnd, hiff⟩ := hwf.2.2.1 P₀ hP₀
    rw [hcons_eq, (hf_id P₀ hP₀).1]
    refine ⟨hnd, fun cid => (hiff cid).trans ⟨fun ⟨C, hC, hid, hm⟩ =>
      ⟨f C, hΩ' ▸ List.mem_map.mpr ⟨C, hC, rfl⟩, (hf_id C hC).1.trans hid, (hf_id C hC).2 ▸ hm⟩,
      fun ⟨C', hC', hid, hm⟩ => by
        rw [hΩ', List.mem_map] at hC'; rcases hC' with ⟨C, hC, rfl⟩
        exact ⟨C, hC, (hf_id C hC).1.symm.trans hid, (hf_id C hC).2 ▸ hm⟩⟩⟩
  · rw [hΩ', List.mem_map] at hP; rcases hP with ⟨P₀, hP₀, rfl⟩
    rw [(hf_id P₀ hP₀).1, hret_eq P₀ hP₀, List.mem_map] at hk'
    rcases hk' with ⟨k, hk, rfl⟩
    have ⟨hk_t, hk_disj_in, hk_disj_out⟩ := hwf.2.2.2.1 P₀ hP₀ k hk
    refine ⟨hret_key k hk_t, fun B hB p' hp' => ?_, fun B hB p' hp' => ?_⟩
    · rw [hΩ', List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
      rw [(hf_id B₀ hB₀).1, hwin_eq B₀ hB₀, List.mem_map] at hp'
      rcases hp' with ⟨p, hp, rfl⟩
      exact fun heq => hk_disj_in B₀ hB₀ p hp (hinj heq)
    · rw [hΩ', List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
      rw [(hf_id B₀ hB₀).1, hwout_eq B₀ hB₀, List.mem_map] at hp'
      rcases hp' with ⟨p, hp, rfl⟩
      exact fun heq => hk_disj_out B₀ hB₀ p hp (hinj heq)
  · intro A' hA' B' hB' p₁' hp₁' p₂' hp₂' heq
    rw [hΩ', List.mem_map] at hA' hB'
    rcases hA' with ⟨A₀, hA₀, rfl⟩; rcases hB' with ⟨B₀, hB₀, rfl⟩
    rw [(hf_id A₀ hA₀).1, hwin_eq A₀ hA₀, List.mem_map] at hp₁'
    rw [(hf_id B₀ hB₀).1, hwout_eq B₀ hB₀, List.mem_map] at hp₂'
    rcases hp₁' with ⟨p₁, hp₁, rfl⟩; rcases hp₂' with ⟨p₂, hp₂, rfl⟩
    exact hwf.2.2.2.2.2.2.1 A₀ hA₀ B₀ hB₀ p₁ hp₁ p₂ hp₂ (hinj heq)
  · intro aid haid
    have haid₀ : Ω.AbsIdFresh aid := fun ⟨A, hA, hid⟩ =>
      haid ⟨f A, hΩ' ▸ List.mem_map.mpr ⟨A, hA, rfl⟩, (hf_id A hA).1.trans hid⟩
    exact hclr_eq aid (hwf.2.2.2.2.2.2.2 aid haid₀)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_allLoans_substLoan (ℓ_new ℓ_old : LLBC.Loan) (Ω : SymState)
    (hfresh : Ω.LoanFresh ℓ_new) (ℓ : LLBC.Loan) :
    ℓ ∈ (Ω.substLoan ℓ_new ℓ_old).allLoans →
      (ℓ = ℓ_new ∧ ℓ_old ∈ Ω.allLoans) ∨
      (ℓ ≠ ℓ_new ∧ ℓ ∈ Ω.allLoans ∧ (ℓ = ℓ_old → ∃ ty, Ω.getStaticLoan? ℓ_old = some ty)) := by
  have hv : ∀ v : SymVal, v.containsLoan ℓ_new = false → (v.substLoan ℓ_new ℓ_old).containsLoan ℓ = true →
      (ℓ = ℓ_new ∧ v.containsLoan ℓ_old = true) ∨ (ℓ ≠ ℓ_new ∧ ℓ ≠ ℓ_old ∧ v.containsLoan ℓ = true) := by
    intro v hv_f hv_s
    induction v using SymVal.ind with
    | loanMut ℓ₀ _ | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
      simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hv_f
      simp only [SymVal.substLoan, SymVal.containsLoan, beq_iff_eq] at hv_s
      by_cases h0 : ℓ₀ = ℓ_old
      · subst ℓ₀; simp only [↓reduceIte] at hv_s; subst hv_s; exact Or.inl ⟨rfl, by simp [SymVal.containsLoan]⟩
      · simp only [h0, ↓reduceIte] at hv_s; subst hv_s
        exact Or.inr ⟨Ne.symm hv_f, h0, by simp [SymVal.containsLoan]⟩
    | borrowMut ℓ₀ inner ih | loanShr ℓ₀ inner ih =>
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv_f
      simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_true, beq_iff_eq] at hv_s
      rcases hv_s with htop | hin
      · by_cases h0 : ℓ₀ = ℓ_old
        · subst ℓ₀; simp only [↓reduceIte] at htop; subst htop
          exact Or.inl ⟨rfl, by simp [SymVal.containsLoan]⟩
        · simp only [h0, ↓reduceIte] at htop; subst htop
          exact Or.inr ⟨Ne.symm hv_f.1, h0, by simp [SymVal.containsLoan]⟩
      · rcases ih hv_f.2 hin with ⟨rfl, hi⟩ | ⟨h1, h2, hi⟩
        · exact Or.inl ⟨rfl, by simp [SymVal.containsLoan, hi]⟩
        · exact Or.inr ⟨h1, h2, by simp [SymVal.containsLoan, hi]⟩
    | box inner ih =>
      simp only [SymVal.containsLoan] at hv_f ⊢
      simp only [SymVal.substLoan, SymVal.containsLoan] at hv_s
      exact ih hv_f hv_s
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.containsLoan, dagComb_any_attach_eq] at hv_f
      simp only [SymVal.substLoan, dagComb_map_attach_eq, SymVal.containsLoan,
        dagComb_any_attach_eq, List.any_eq_true, List.mem_map] at hv_s
      rcases hv_s with ⟨_, ⟨f, hf, rfl⟩, hfs⟩
      have hff : f.containsLoan ℓ_new = false := by
        cases hc : f.containsLoan ℓ_new
        · rfl
        · have ht := List.any_eq_true.mpr ⟨f, hf, hc⟩; rw [hv_f] at ht; cases ht
      rcases ih f hf hff hfs with ⟨rfl, hi⟩ | ⟨h1, h2, hi⟩
      · exact Or.inl ⟨rfl, by simp only [SymVal.containsLoan, dagComb_any_attach_eq, List.any_eq_true]; exact ⟨f, hf, hi⟩⟩
      · exact Or.inr ⟨h1, h2, by simp only [SymVal.containsLoan, dagComb_any_attach_eq, List.any_eq_true]; exact ⟨f, hf, hi⟩⟩
    | _ => simp [SymVal.substLoan, SymVal.containsLoan] at hv_s
  intro hℓ
  rw [mem_allLoans_iff_containsLoan] at hℓ
  have hall := fun ℓ' => mem_allLoans_iff_containsLoan Ω ℓ'
  rcases hℓ with ⟨x, s, hx, hs⟩ | ⟨u, w, hu, hw⟩ | hst | ⟨A, hA, hAc⟩
  · simp only [SymState.substLoan_getLocal?, Option.map_eq_some_iff] at hx
    rcases hx with ⟨slot, hslot, heq⟩; cases slot with
    | dead _ => simp [LocalSlot.substLoan] at heq
    | live v =>
      simp only [LocalSlot.substLoan, LocalSlot.live.injEq] at heq; subst heq
      have hfrv : v.containsLoan ℓ_new = false := by
        cases hc : v.containsLoan ℓ_new
        · rfl
        · exact absurd (Or.inl ⟨x, v, hslot, hc⟩) hfresh
      rcases hv v hfrv hs with ⟨rfl, hlo⟩ | ⟨h1, h2, hlo⟩
      · exact Or.inl ⟨rfl, (hall ℓ_old).mpr (Or.inl ⟨x, v, hslot, hlo⟩)⟩
      · exact Or.inr ⟨h1, (hall ℓ).mpr (Or.inl ⟨x, v, hslot, hlo⟩), fun h0 => absurd h0 h2⟩
  · simp only [SymState.substLoan_getAnon?, Option.map_eq_some_iff] at hu
    rcases hu with ⟨v, hv_eq, rfl⟩
    have hfrv : v.containsLoan ℓ_new = false := by
      cases hc : v.containsLoan ℓ_new
      · rfl
      · exact absurd (Or.inr (Or.inl ⟨u, v, hv_eq, hc⟩)) hfresh
    rcases hv v hfrv hw with ⟨rfl, hlo⟩ | ⟨h1, h2, hlo⟩
    · exact Or.inl ⟨rfl, (hall ℓ_old).mpr (Or.inr (Or.inl ⟨u, v, hv_eq, hlo⟩))⟩
    · exact Or.inr ⟨h1, (hall ℓ).mpr (Or.inr (Or.inl ⟨u, v, hv_eq, hlo⟩)), fun h0 => absurd h0 h2⟩
  · simp only [SymState.substLoan_getStaticLoan?] at hst
    obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hst
    exact Or.inr ⟨fun h => hfresh (h ▸ Or.inr (Or.inr (Or.inl hst))),
      (hall ℓ).mpr (Or.inr (Or.inr (Or.inl hst))), fun h0 => ⟨ty, h0 ▸ hty⟩⟩
  · simp only [SymState.substLoan, List.mem_map] at hA; rcases hA with ⟨A₀, hA₀, rfl⟩
    simp only [RegionAbs.containsLoan, RegionAbs.substLoan, List.any_eq_true, List.mem_map] at hAc
    rcases hAc with ⟨e', ⟨e, he, rfl⟩, he'⟩
    have hfre : e.containsLoan ℓ_new = false := by
      cases hc : e.containsLoan ℓ_new
      · rfl
      · exact absurd (Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨e, he, hc⟩⟩))) hfresh
    have hmemA : ∀ ℓ', e.containsLoan ℓ' = true → ℓ' ∈ Ω.allLoans := fun ℓ' hce =>
      (hall ℓ').mpr (Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨e, he, hce⟩⟩)))
    cases e with
    | loanMut ℓ₀ _ | borrowShr ℓ₀ _ =>
      simp only [AbsProjEntry.containsLoan, beq_eq_false_iff_ne] at hfre
      simp only [AbsProjEntry.substLoan, AbsProjEntry.containsLoan, beq_iff_eq] at he'
      by_cases h0 : ℓ₀ = ℓ_old
      · subst ℓ₀; simp only [↓reduceIte] at he'; subst ℓ
        exact Or.inl ⟨rfl, hmemA ℓ_old (by simp [AbsProjEntry.containsLoan])⟩
      · simp only [h0, ↓reduceIte] at he'; subst ℓ
        exact Or.inr ⟨Ne.symm hfre, hmemA ℓ₀ (by simp [AbsProjEntry.containsLoan]), fun heq => absurd heq h0⟩
    | borrowMut ℓ₀ s | loanShr ℓ₀ s =>
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfre
      simp only [AbsProjEntry.substLoan, AbsProjEntry.containsLoan, Bool.or_eq_true, beq_iff_eq] at he'
      rcases he' with htop | hs
      · by_cases h0 : ℓ₀ = ℓ_old
        · subst ℓ₀; simp only [↓reduceIte] at htop; subst ℓ
          exact Or.inl ⟨rfl, hmemA ℓ_old (by simp [AbsProjEntry.containsLoan])⟩
        · simp only [h0, ↓reduceIte] at htop; subst ℓ
          exact Or.inr ⟨Ne.symm hfre.1, hmemA ℓ₀ (by simp [AbsProjEntry.containsLoan]), fun heq => absurd heq h0⟩
      · rcases hv s hfre.2 hs with ⟨rfl, hlo⟩ | ⟨h1, h2, hlo⟩
        · exact Or.inl ⟨rfl, hmemA ℓ_old (by simp [AbsProjEntry.containsLoan, hlo])⟩
        · exact Or.inr ⟨h1, hmemA ℓ (by simp [AbsProjEntry.containsLoan, hlo]), fun heq => absurd heq h2⟩
    | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => simp [AbsProjEntry.substLoan, AbsProjEntry.containsLoan] at he'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_allLoans_substSymB (σ_new σ_old : SymId) (Ω : SymState) (ℓ : LLBC.Loan) :
    ℓ ∈ (Ω.substSymB σ_new σ_old).allLoans → ℓ ∈ Ω.allLoans := by
  have hv : ∀ v : SymVal, (v.substSymB σ_new σ_old).containsLoan ℓ = v.containsLoan ℓ := fun v => by
    induction v using SymVal.ind with
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [SymVal.substSymB, SymVal.containsLoan, ih]
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.substSymB, SymVal.containsLoan, dagComb_map_attach_eq, dagComb_any_attach_eq]
      induction fs with | nil => rfl | cons f gs ihg =>
        simp only [List.map_cons, List.any_cons, ih f (.head _)]
        congr 1; exact ihg (fun g hg => ih g (.tail _ hg))
    | _ => simp [SymVal.substSymB, SymVal.containsLoan]
  intro hℓ; rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
  rcases hℓ with ⟨x, s, hx, hs⟩ | ⟨u, w, hu, hw⟩ | hst | ⟨A, hA, hAc⟩
  · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx
    rcases hx with ⟨slot, hslot, heq⟩; cases slot with
    | dead _ => simp [LocalSlot.substSymB] at heq
    | live v =>
      simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq
      exact Or.inl ⟨x, v, hslot, by simpa [hv] using hs⟩
  · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu
    rcases hu with ⟨v, hv_eq, rfl⟩; exact Or.inr (Or.inl ⟨u, v, hv_eq, by simpa [hv] using hw⟩)
  · exact Or.inr (Or.inr (Or.inl hst))
  · simp only [SymState.substSymB, List.mem_map] at hA; rcases hA with ⟨A₀, hA₀, rfl⟩
    simp only [RegionAbs.containsLoan, RegionAbs.substSymB, List.any_eq_true, List.mem_map] at hAc
    rcases hAc with ⟨e', ⟨e, he, rfl⟩, he'⟩
    refine Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩))
    cases e <;> simp [AbsProjEntry.substSymB, AbsProjEntry.containsLoan, hv] at he' ⊢ <;> exact he'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_projSlotTyCoherent_substLoan (ℓ_new ℓ_old : LLBC.Loan) {Ω : SymState}
    (hcoh : ProjSlotTyCoherent Ω) : ProjSlotTyCoherent (Ω.substLoan ℓ_new ℓ_old) := by
  have hv : ∀ v : SymVal, ∀ σ τ, symValContainsSymBTy σ τ (v.substLoan ℓ_new ℓ_old) → symValContainsSymBTy σ τ v := by
    intro v σ τ h
    induction v using SymVal.ind with
    | box _ ih => simp only [SymVal.substLoan] at h; cases h with | box h' => exact .box (ih h')
    | borrowMut _ _ ih => simp only [SymVal.substLoan] at h; cases h with | borrowMut h' => exact .borrowMut (ih h')
    | loanShr _ _ ih => simp only [SymVal.substLoan] at h; cases h with | loanShr h' => exact .loanShr (ih h')
    | tuple fs ih =>
      simp only [SymVal.substLoan, dagComb_map_attach_eq] at h
      cases h with | tuple hm hsub =>
        rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; exact .tuple hf (ih f hf hsub)
    | variant _ _ _ fs ih =>
      simp only [SymVal.substLoan, dagComb_map_attach_eq] at h
      cases h with | variant hm hsub =>
        rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; exact .variant hf (ih f hf hsub)
    | array _ fs ih =>
      simp only [SymVal.substLoan, dagComb_map_attach_eq] at h
      cases h with | array hm hsub =>
        rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; exact .array hf (ih f hf hsub)
    | slice _ fs ih =>
      simp only [SymVal.substLoan, dagComb_map_attach_eq] at h
      cases h with | slice hm hsub =>
        rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; exact .slice hf (ih f hf hsub)
    | symB _ _ => simp only [SymVal.substLoan] at h; exact h
    | _ => simp only [SymVal.substLoan] at h; cases h
  have hproj : ∀ σ r τ, SymStateProjTyAt (Ω.substLoan ℓ_new ℓ_old) σ r τ → SymStateProjTyAt Ω σ r τ := by
    intro σ r τ hp
    rcases hp with ⟨A', hA', e', he', hm⟩ | ⟨hb, hreg⟩
    · simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      simp only [RegionAbs.substLoan, List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
      refine Or.inl ⟨A, hA, e, he, ?_⟩
      cases e with
      | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => exact hm
      | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
        dsimp only [AbsProjEntry.substLoan] at hm
        change False at hm; cases hm
    · refine Or.inr ⟨?_, hreg⟩
      rcases hb with ⟨x, s, hx, hs⟩ | ⟨u, w, hu, hw⟩ | ⟨A', hA', e', he', hsub⟩
      · simp only [SymState.substLoan_getLocal?, Option.map_eq_some_iff] at hx
        rcases hx with ⟨slot, hslot, heq⟩; cases slot with
        | dead _ => simp [LocalSlot.substLoan] at heq
        | live v =>
          simp only [LocalSlot.substLoan, LocalSlot.live.injEq] at heq; subst heq
          exact Or.inl ⟨x, v, hslot, hv v σ τ hs⟩
      · simp only [SymState.substLoan_getAnon?, Option.map_eq_some_iff] at hu
        rcases hu with ⟨v, hv_eq, rfl⟩; exact Or.inr (Or.inl ⟨u, v, hv_eq, hv v σ τ hw⟩)
      · simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
        simp only [RegionAbs.substLoan, List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
        refine Or.inr (Or.inr ⟨A, hA, e, he, ?_⟩)
        rcases hsub with ⟨ℓ', s', h1, hs'⟩ | ⟨ℓ', s', h1, hs'⟩
        · cases e <;> simp [AbsProjEntry.substLoan] at h1
          rcases h1 with ⟨rfl, rfl⟩; exact Or.inl ⟨_, _, rfl, hv _ σ τ hs'⟩
        · cases e <;> simp [AbsProjEntry.substLoan] at h1
          rcases h1 with ⟨rfl, rfl⟩; exact Or.inr ⟨_, _, rfl, hv _ σ τ hs'⟩
  intro σ r τ₁ τ₂ h1 h2; exact hcoh σ r τ₁ τ₂ (hproj σ r τ₁ h1) (hproj σ r τ₂ h2)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_hasNoLoansOrBorrows_substLoan (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).hasNoLoansOrBorrows = true → v.hasNoLoansOrBorrows = true := by
  have hl : ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).hasLoans = v.hasLoans := fun v => by
    induction v using SymVal.ind with
    | box _ ih | borrowMut _ _ ih => simp [SymVal.substLoan, SymVal.hasLoans, ih]
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.substLoan, SymVal.hasLoans, dagComb_map_attach_eq, dagComb_any_attach_eq]
      induction fs with | nil => rfl | cons f gs ihg =>
        simp only [List.map_cons, List.any_cons, ih f (.head _)]
        congr 1; exact ihg (fun g hg => ih g (.tail _ hg))
    | _ => simp [SymVal.substLoan, SymVal.hasLoans]
  have hb : ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).hasBorrows = v.hasBorrows := fun v => by
    induction v using SymVal.ind with
    | box _ ih | loanShr _ _ ih => simp [SymVal.substLoan, SymVal.hasBorrows, ih]
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.substLoan, SymVal.hasBorrows, dagComb_map_attach_eq, dagComb_any_attach_eq]
      induction fs with | nil => rfl | cons f gs ihg =>
        simp only [List.map_cons, List.any_cons, ih f (.head _)]
        congr 1; exact ihg (fun g hg => ih g (.tail _ hg))
    | _ => simp [SymVal.substLoan, SymVal.hasBorrows]
  intro v h; simp only [SymVal.hasNoLoansOrBorrows, hl, hb] at h ⊢; exact h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_valListLoanMutCompat_eq_all (ℓ : LLBC.Loan) (ty : SymTy) (fs : List SymVal) :
    valListLoanMutCompat ℓ ty fs = fs.all (valLoanMutCompat ℓ ty) := by
  induction fs with | nil => rfl | cons f fs ih => simp only [valListLoanMutCompat, List.all_cons, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_substLoan_beq {ℓ₀ ℓ₁ ℓ_new ℓ_old : LLBC.Loan}
    (h0n : ℓ₀ ≠ ℓ_new) (h1n : ℓ₁ ≠ ℓ_new) :
    ((if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) == (if ℓ₁ == ℓ_old then ℓ_new else ℓ₁)) = (ℓ₀ == ℓ₁) := by
  by_cases c0 : ℓ₀ = ℓ_old <;> by_cases c1 : ℓ₁ = ℓ_old
  · simp only [c0, c1, beq_self_eq_true, ↓reduceIte]
  · simp only [c0, beq_self_eq_true, ↓reduceIte, beq_false_of_ne c1, Bool.false_eq_true,
      beq_false_of_ne h1n.symm, beq_false_of_ne (Ne.symm c1)]
  · simp only [c1, beq_self_eq_true, ↓reduceIte, beq_false_of_ne c0, Bool.false_eq_true,
      beq_false_of_ne h0n]
  · simp only [beq_false_of_ne c0, beq_false_of_ne c1, Bool.false_eq_true, ↓reduceIte]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_substLoan_eq_iff {ℓ₀ ℓ₁ ℓ_new ℓ_old : LLBC.Loan}
    (h0n : ℓ₀ ≠ ℓ_new) (h1n : ℓ₁ ≠ ℓ_new) :
    (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) = (if ℓ₁ == ℓ_old then ℓ_new else ℓ₁) ↔ ℓ₀ = ℓ₁ := by
  have h := congrArg (· = true) (dagComb_substLoan_beq (ℓ_old := ℓ_old) h0n h1n)
  simp only [beq_iff_eq] at h ⊢
  exact iff_of_eq h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_valLoanMutCompat_substLoan (ℓ ℓ₁ ℓ_new ℓ_old : LLBC.Loan) (τ₂ : SymTy)
    (hℓ : ℓ = if ℓ₁ == ℓ_old then ℓ_new else ℓ₁) (hne1 : ℓ₁ ≠ ℓ_new) :
    ∀ v : SymVal, v.containsLoan ℓ_new = false →
      valLoanMutCompat ℓ τ₂ (v.substLoan ℓ_new ℓ_old) = valLoanMutCompat ℓ₁ τ₂ v := by
  have hall_eq : ∀ {α : Type} (xs : List α) (p q : α → Bool), (∀ x ∈ xs, p x = q x) → xs.all p = xs.all q := by
    intro α xs p q hpq; induction xs with | nil => rfl | cons x xs ih =>
      simp only [List.all_cons, hpq x (.head _), ih (fun z hz => hpq z (.tail _ hz))]
  intro v hv_f
  induction v using SymVal.ind with
  | loanMut ℓ₀ τ_l =>
    simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hv_f
    simp only [SymVal.substLoan, valLoanMutCompat]
    subst hℓ; rw [dagComb_substLoan_beq hv_f.symm hne1]
  | box _ ih =>
    simp only [SymVal.containsLoan] at hv_f
    simp only [SymVal.substLoan, valLoanMutCompat]; exact ih hv_f
  | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hv_f
    simp only [SymVal.substLoan, valLoanMutCompat]; exact ih hv_f.2
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsLoan, dagComb_any_attach_eq, List.any_eq_false] at hv_f
    simp only [SymVal.substLoan, dagComb_map_attach_eq, valLoanMutCompat,
      dagComb_valListLoanMutCompat_eq_all, List.all_map]
    exact hall_eq fs _ _ fun f hf => ih f hf (by
      cases hc : f.containsLoan ℓ_new
      · rfl
      · exact False.elim (hv_f f hf hc))
  | _ => simp [SymVal.substLoan, valLoanMutCompat]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_valHasLoanMutAt_substLoan (ℓ ℓ₁ ℓ_new ℓ_old : LLBC.Loan) (ty : SymTy)
    (hℓ : ℓ = if ℓ₁ == ℓ_old then ℓ_new else ℓ₁) (hne1 : ℓ₁ ≠ ℓ_new) :
    ∀ v : SymVal, v.containsLoan ℓ_new = false →
      SymValHasLoanMutAt ℓ ty (v.substLoan ℓ_new ℓ_old) → SymValHasLoanMutAt ℓ₁ ty v := by
  intro v hv_f h
  induction v using SymVal.ind with
  | loanMut ℓ₀ τ_l =>
    simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hv_f
    simp only [SymVal.substLoan] at h
    cases h with
    | loanMut =>
      have heq := (dagComb_substLoan_eq_iff hv_f.symm hne1).mp hℓ
      subst heq; exact .loanMut
  | borrowMut _ _ ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hv_f
    simp only [SymVal.substLoan] at h; cases h with | borrowMut h' => exact .borrowMut (ih hv_f.2 h')
  | loanShr _ _ ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hv_f
    simp only [SymVal.substLoan] at h; cases h with | loanShr h' => exact .loanShr (ih hv_f.2 h')
  | box _ ih =>
    simp only [SymVal.containsLoan] at hv_f
    simp only [SymVal.substLoan] at h; cases h with | box h' => exact .box (ih hv_f h')
  | tuple fs ih =>
    simp only [SymVal.containsLoan, dagComb_any_attach_eq, List.any_eq_false] at hv_f
    simp only [SymVal.substLoan, dagComb_map_attach_eq] at h; cases h with | tuple hm h' =>
      rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; exact .tuple hf (ih f hf (by cases hc : f.containsLoan ℓ_new <;> simp_all) h')
  | variant _ _ _ fs ih =>
    simp only [SymVal.containsLoan, dagComb_any_attach_eq, List.any_eq_false] at hv_f
    simp only [SymVal.substLoan, dagComb_map_attach_eq] at h; cases h with | variant hm h' =>
      rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; exact .variant hf (ih f hf (by cases hc : f.containsLoan ℓ_new <;> simp_all) h')
  | array _ fs ih =>
    simp only [SymVal.containsLoan, dagComb_any_attach_eq, List.any_eq_false] at hv_f
    simp only [SymVal.substLoan, dagComb_map_attach_eq] at h; cases h with | array hm h' =>
      rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; exact .array hf (ih f hf (by cases hc : f.containsLoan ℓ_new <;> simp_all) h')
  | slice _ fs ih =>
    simp only [SymVal.containsLoan, dagComb_any_attach_eq, List.any_eq_false] at hv_f
    simp only [SymVal.substLoan, dagComb_map_attach_eq] at h; cases h with | slice hm h' =>
      rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; exact .slice hf (ih f hf (by cases hc : f.containsLoan ℓ_new <;> simp_all) h')
  | _ => simp only [SymVal.substLoan] at h; cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_hasLoanMutAt_substLoan {Ω : SymState} (ℓ ℓ₁ ℓ_new ℓ_old : LLBC.Loan) (ty : SymTy)
    (hfresh : Ω.LoanFresh ℓ_new) (hℓ : ℓ = if ℓ₁ == ℓ_old then ℓ_new else ℓ₁) (hne1 : ℓ₁ ≠ ℓ_new) :
    hasLoanMutAt (Ω.substLoan ℓ_new ℓ_old) ℓ ty → hasLoanMutAt Ω ℓ₁ ty := by
  intro hl
  rcases hl with ⟨x, s, hx, hs⟩ | ⟨u, w, hu, hw⟩ | ⟨A', hA', e', he', hsub⟩
  · simp only [SymState.substLoan_getLocal?, Option.map_eq_some_iff] at hx
    rcases hx with ⟨slot, hslot, heq⟩; cases slot with
    | dead _ => simp [LocalSlot.substLoan] at heq
    | live v =>
      simp only [LocalSlot.substLoan, LocalSlot.live.injEq] at heq; subst heq
      have hfrv : v.containsLoan ℓ_new = false := by
        cases hc : v.containsLoan ℓ_new with
        | false => rfl
        | true => exact absurd (Or.inl ⟨x, v, hslot, hc⟩) hfresh
      exact Or.inl ⟨x, v, hslot, dagComb_valHasLoanMutAt_substLoan ℓ ℓ₁ ℓ_new ℓ_old ty hℓ hne1 v hfrv hs⟩
  · simp only [SymState.substLoan_getAnon?, Option.map_eq_some_iff] at hu
    rcases hu with ⟨v, hv_eq, rfl⟩
    have hfrv : v.containsLoan ℓ_new = false := by
      cases hc : v.containsLoan ℓ_new with
      | false => rfl
      | true => exact absurd (Or.inr (Or.inl ⟨u, v, hv_eq, hc⟩)) hfresh
    exact Or.inr (Or.inl ⟨u, v, hv_eq, dagComb_valHasLoanMutAt_substLoan ℓ ℓ₁ ℓ_new ℓ_old ty hℓ hne1 v hfrv hw⟩)
  · simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
    simp only [RegionAbs.substLoan, List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
    have hfre : e.containsLoan ℓ_new = false := by
      cases hc : e.containsLoan ℓ_new
      · rfl
      · exact absurd (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩))) hfresh
    refine Or.inr (Or.inr ⟨A, hA, e, he, ?_⟩)
    rcases hsub with hl_eq | ⟨ℓ', w, hb_eq, hw⟩ | ⟨ℓ', w, hs_eq, hw⟩
    · cases e with
      | loanMut ℓ₂ ty₂ =>
        simp only [AbsProjEntry.substLoan, AbsProjEntry.loanMut.injEq] at hl_eq
        simp only [AbsProjEntry.containsLoan, beq_eq_false_iff_ne] at hfre
        rcases hl_eq with ⟨hl2, rfl⟩
        have heq := (dagComb_substLoan_eq_iff hfre.symm hne1).mp (hl2.trans hℓ)
        subst heq; exact Or.inl rfl
      | _ => simp [AbsProjEntry.substLoan] at hl_eq
    · cases e with
      | borrowMut ℓ₂ v₂ =>
        simp only [AbsProjEntry.substLoan, AbsProjEntry.borrowMut.injEq] at hb_eq
        simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at hfre
        rcases hb_eq with ⟨_, rfl⟩
        exact Or.inr (Or.inl ⟨ℓ₂, v₂, rfl, dagComb_valHasLoanMutAt_substLoan ℓ ℓ₁ ℓ_new ℓ_old ty hℓ hne1 v₂ hfre.2 hw⟩)
      | _ => simp [AbsProjEntry.substLoan] at hb_eq
    · cases e with
      | loanShr ℓ₂ v₂ =>
        simp only [AbsProjEntry.substLoan, AbsProjEntry.loanShr.injEq] at hs_eq
        simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at hfre
        rcases hs_eq with ⟨_, rfl⟩
        exact Or.inr (Or.inr ⟨ℓ₂, v₂, rfl, dagComb_valHasLoanMutAt_substLoan ℓ ℓ₁ ℓ_new ℓ_old ty hℓ hne1 v₂ hfre.2 hw⟩)
      | _ => simp [AbsProjEntry.substLoan] at hs_eq

private theorem dagComb_mutLoanSlotTyCoherent_substLoan {env : HiTypeEnv T GF Eff pc}
    {L L' : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    (ℓ_new ℓ_old : LLBC.Loan) {Ω : SymState}
    (hfresh : Ω.LoanFresh ℓ_new) (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hmut : MutLoanSlotTyCoherent env L U Ω) :
    MutLoanSlotTyCoherent env L' U (Ω.substLoan ℓ_new ℓ_old) := by
  intro A₁' hA₁' e₁' he₁' ℓ v' he1 hv'
  simp only [SymState.substLoan, List.mem_map] at hA₁'; rcases hA₁' with ⟨A₁, hA₁, rfl⟩
  simp only [RegionAbs.substLoan, List.mem_map] at he₁'; rcases he₁' with ⟨e₁, he₁, rfl⟩
  cases e₁ with
  | borrowMut ℓ₁ v₁ =>
    simp only [AbsProjEntry.substLoan, AbsProjEntry.borrowMut.injEq] at he1; rcases he1 with ⟨hℓ, rfl⟩
    have hv1 := dagComb_hasNoLoansOrBorrows_substLoan ℓ_new ℓ_old v₁ hv'
    have hne1 : ℓ₁ ≠ ℓ_new := fun h => hfresh (Or.inr (Or.inr (Or.inr ⟨A₁, hA₁,
      List.any_eq_true.mpr ⟨_, he₁, by simp [AbsProjEntry.containsLoan, h]⟩⟩)))
    have hL_eq : L' ℓ = L ℓ₁ := by
      by_cases h1 : ℓ₁ = ℓ_old
      · subst hℓ; simp [h1, hL_new]
      · subst hℓ; simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]; exact hL_ne ℓ₁ hne1
    obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut A₁ hA₁ (.borrowMut ℓ₁ v₁) he₁ ℓ₁ v₁ rfl hv1
    refine ⟨τ₂, by rw [dagComb_absBorrowMutPointeeTy?_substLoan]; exact hpt, ?_, ?_, ?_⟩
    · unfold loanMutEraseTyCompat at hcomp ⊢
      simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro ⟨x, slot⟩ hx
        rw [← SymState.getLocal?_eq_some_iff_mem_toList, SymState.substLoan_getLocal?, Option.map_eq_some_iff] at hx
        rcases hx with ⟨slot₀, hslot₀, rfl⟩
        have hmem₀ := (Ω.getLocal?_eq_some_iff_mem_toList x slot₀).mp hslot₀
        have hloc₀ := hcomp.1.1 (x, slot₀) hmem₀
        cases slot₀ with
        | dead _ => rfl
        | live v₀ =>
          have hfrv : v₀.containsLoan ℓ_new = false := by
            cases hc : v₀.containsLoan ℓ_new with
            | false => rfl
            | true => exact absurd (Or.inl ⟨x, v₀, hslot₀, hc⟩) hfresh
          dsimp only [LocalSlot.substLoan]
          rw [dagComb_valLoanMutCompat_substLoan ℓ ℓ₁ ℓ_new ℓ_old τ₂ hℓ.symm hne1 v₀ hfrv]
          exact hloc₀
      · intro ⟨u, w⟩ hu
        rw [← SymState.getAnon?_eq_some_iff_mem_toList, SymState.substLoan_getAnon?, Option.map_eq_some_iff] at hu
        rcases hu with ⟨v₀, hv₀, rfl⟩
        have hmem₀ := (Ω.getAnon?_eq_some_iff_mem_toList u v₀).mp hv₀
        have hanon₀ := hcomp.1.2 (u, v₀) hmem₀
        have hfrv : v₀.containsLoan ℓ_new = false := by
          cases hc : v₀.containsLoan ℓ_new with
          | false => rfl
          | true => exact absurd (Or.inr (Or.inl ⟨u, v₀, hv₀, hc⟩)) hfresh
        rw [dagComb_valLoanMutCompat_substLoan ℓ ℓ₁ ℓ_new ℓ_old τ₂ hℓ.symm hne1 v₀ hfrv]
        exact hanon₀
      · intro A₂' hA₂' e₂' he₂'
        simp only [SymState.substLoan, List.mem_map] at hA₂'; rcases hA₂' with ⟨A₂, hA₂, rfl⟩
        simp only [RegionAbs.substLoan, List.mem_map] at he₂'; rcases he₂' with ⟨e₂, he₂, rfl⟩
        have habs₀ := hcomp.2 A₂ hA₂ e₂ he₂
        have hfre : e₂.containsLoan ℓ_new = false := by
          cases hc : e₂.containsLoan ℓ_new
          · rfl
          · exact absurd (Or.inr (Or.inr (Or.inr ⟨A₂, hA₂, List.any_eq_true.mpr ⟨e₂, he₂, hc⟩⟩))) hfresh
        cases e₂ with
        | loanMut ℓ₂ ty₂ =>
          simp only [AbsProjEntry.containsLoan, beq_eq_false_iff_ne] at hfre
          simp only [AbsProjEntry.substLoan] at habs₀ ⊢
          rw [← hℓ, dagComb_substLoan_beq hfre.symm hne1]; exact habs₀
        | borrowMut ℓ₂ v₂ | loanShr ℓ₂ v₂ =>
          simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at hfre
          dsimp only [AbsProjEntry.substLoan]
          rw [dagComb_valLoanMutCompat_substLoan ℓ ℓ₁ ℓ_new ℓ_old τ₂ hℓ.symm hne1 v₂ hfre.2]
          exact habs₀
        | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ | borrowShr _ _ => rfl
    · intro e_sl hsl; simpa only [hL_eq] using hwf_sl e_sl hsl
    · intro ty hty
      simpa only [hL_eq] using hmatch ty (dagComb_hasLoanMutAt_substLoan ℓ ℓ₁ ℓ_new ℓ_old ty hfresh hℓ.symm hne1 hty)
  | _ => simp [AbsProjEntry.substLoan] at he1

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_projSlotTyCoherent_substSymB (σ_new σ_old : SymId) {Ω : SymState}
    (hfresh : Ω.SymFresh σ_new) (hcoh : ProjSlotTyCoherent Ω) :
    ProjSlotTyCoherent (Ω.substSymB σ_new σ_old) := by
  have hv : ∀ v : SymVal, v.containsSym σ_new = false → ∀ σ τ,
      symValContainsSymBTy σ τ (v.substSymB σ_new σ_old) →
      (σ = σ_new ∧ symValContainsSymBTy σ_old τ v) ∨ (σ ≠ σ_new ∧ symValContainsSymBTy σ τ v) := by
    intro v hv_f σ τ h
    induction v using SymVal.ind with
    | symB σ' τ' =>
      simp only [SymVal.containsSym, beq_eq_false_iff_ne] at hv_f
      simp only [SymVal.substSymB] at h; split at h
      · rename_i hs; cases h; have hso : σ' = σ_old := beq_iff_eq.mp hs; subst hso; exact Or.inl ⟨rfl, .symB⟩
      · cases h; exact Or.inr ⟨Ne.symm hv_f, .symB⟩
    | box _ ih => simp only [SymVal.containsSym] at hv_f; simp only [SymVal.substSymB] at h; cases h with | box h' =>
        rcases ih hv_f h' with ⟨rfl, h''⟩ | ⟨hn, h''⟩; exact Or.inl ⟨rfl, .box h''⟩; exact Or.inr ⟨hn, .box h''⟩
    | borrowMut _ _ ih => simp only [SymVal.containsSym] at hv_f; simp only [SymVal.substSymB] at h; cases h with | borrowMut h' =>
        rcases ih hv_f h' with ⟨rfl, h''⟩ | ⟨hn, h''⟩; exact Or.inl ⟨rfl, .borrowMut h''⟩; exact Or.inr ⟨hn, .borrowMut h''⟩
    | loanShr _ _ ih => simp only [SymVal.containsSym] at hv_f; simp only [SymVal.substSymB] at h; cases h with | loanShr h' =>
        rcases ih hv_f h' with ⟨rfl, h''⟩ | ⟨hn, h''⟩; exact Or.inl ⟨rfl, .loanShr h''⟩; exact Or.inr ⟨hn, .loanShr h''⟩
    | tuple fs ih =>
      simp only [SymVal.containsSym, dagComb_any_attach_eq] at hv_f; simp only [SymVal.substSymB, dagComb_map_attach_eq] at h
      cases h with | tuple hm hsub =>
        rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
        have hff : f.containsSym σ_new = false := by cases hc : f.containsSym σ_new; rfl; have ht := List.any_eq_true.mpr ⟨f, hf, hc⟩; rw [hv_f] at ht; cases ht
        rcases ih f hf hff hsub with ⟨rfl, h''⟩ | ⟨hn, h''⟩; exact Or.inl ⟨rfl, .tuple hf h''⟩; exact Or.inr ⟨hn, .tuple hf h''⟩
    | variant _ _ _ fs ih =>
      simp only [SymVal.containsSym, dagComb_any_attach_eq] at hv_f; simp only [SymVal.substSymB, dagComb_map_attach_eq] at h
      cases h with | variant hm hsub =>
        rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
        have hff : f.containsSym σ_new = false := by cases hc : f.containsSym σ_new; rfl; have ht := List.any_eq_true.mpr ⟨f, hf, hc⟩; rw [hv_f] at ht; cases ht
        rcases ih f hf hff hsub with ⟨rfl, h''⟩ | ⟨hn, h''⟩; exact Or.inl ⟨rfl, .variant hf h''⟩; exact Or.inr ⟨hn, .variant hf h''⟩
    | array _ fs ih =>
      simp only [SymVal.containsSym, dagComb_any_attach_eq] at hv_f; simp only [SymVal.substSymB, dagComb_map_attach_eq] at h
      cases h with | array hm hsub =>
        rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
        have hff : f.containsSym σ_new = false := by cases hc : f.containsSym σ_new; rfl; have ht := List.any_eq_true.mpr ⟨f, hf, hc⟩; rw [hv_f] at ht; cases ht
        rcases ih f hf hff hsub with ⟨rfl, h''⟩ | ⟨hn, h''⟩; exact Or.inl ⟨rfl, .array hf h''⟩; exact Or.inr ⟨hn, .array hf h''⟩
    | slice _ fs ih =>
      simp only [SymVal.containsSym, dagComb_any_attach_eq] at hv_f; simp only [SymVal.substSymB, dagComb_map_attach_eq] at h
      cases h with | slice hm hsub =>
        rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
        have hff : f.containsSym σ_new = false := by cases hc : f.containsSym σ_new; rfl; have ht := List.any_eq_true.mpr ⟨f, hf, hc⟩; rw [hv_f] at ht; cases ht
        rcases ih f hf hff hsub with ⟨rfl, h''⟩ | ⟨hn, h''⟩; exact Or.inl ⟨rfl, .slice hf h''⟩; exact Or.inr ⟨hn, .slice hf h''⟩
    | _ => simp only [SymVal.substSymB] at h; cases h
  have hproj : ∀ σ r τ, SymStateProjTyAt (Ω.substSymB σ_new σ_old) σ r τ →
      (σ = σ_new ∧ SymStateProjTyAt Ω σ_old r τ) ∨ (σ ≠ σ_new ∧ SymStateProjTyAt Ω σ r τ) := by
    intro σ r τ hp
    rcases hp with ⟨A', hA', e', he', hm⟩ | ⟨hb, hreg⟩
    · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      simp only [RegionAbs.substSymB, List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
      have hfre : e.containsSym σ_new = false := by
        cases hc : e.containsSym σ_new
        · rfl
        · exact absurd (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)) hfresh
      cases e with
      | projLoans σ₀ τ₀ rs | projBorrows σ₀ τ₀ rs | symProj σ₀ τ₀ rs _ =>
        simp only [AbsProjEntry.containsSym, beq_eq_false_iff_ne] at hfre
        dsimp only [AbsProjEntry.substSymB] at hm
        by_cases h0 : σ₀ = σ_old
        · subst σ₀; simp only [beq_self_eq_true, ↓reduceIte] at hm
          change σ_new = σ ∧ r ∈ rs ∧ τ₀ = τ at hm; rcases hm with ⟨rfl, hr, rfl⟩
          exact Or.inl ⟨rfl, Or.inl ⟨A, hA, _, he, show σ_old = σ_old ∧ r ∈ rs ∧ τ₀ = τ₀ from ⟨rfl, hr, rfl⟩⟩⟩
        · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hm
          change σ₀ = σ ∧ r ∈ rs ∧ τ₀ = τ at hm; rcases hm with ⟨rfl, hr, rfl⟩
          exact Or.inr ⟨Ne.symm hfre, Or.inl ⟨A, hA, _, he, show σ₀ = σ₀ ∧ r ∈ rs ∧ τ₀ = τ₀ from ⟨rfl, hr, rfl⟩⟩⟩
      | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
        dsimp only [AbsProjEntry.substSymB] at hm; change False at hm; cases hm
    · rcases hb with ⟨x, s, hx, hs⟩ | ⟨u, w, hu, hw⟩ | ⟨A', hA', e', he', hsub⟩
      · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx
        rcases hx with ⟨slot, hslot, heq⟩; cases slot with
        | dead _ => simp [LocalSlot.substSymB] at heq
        | live v =>
          simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq
          have hfrv : v.containsSym σ_new = false := by
            cases hc : v.containsSym σ_new
            · rfl
            · exact absurd (Or.inl ⟨x, v, hslot, hc⟩) hfresh
          rcases hv v hfrv σ τ hs with ⟨rfl, h''⟩ | ⟨hn, h''⟩
          · exact Or.inl ⟨rfl, Or.inr ⟨Or.inl ⟨x, v, hslot, h''⟩, hreg⟩⟩
          · exact Or.inr ⟨hn, Or.inr ⟨Or.inl ⟨x, v, hslot, h''⟩, hreg⟩⟩
      · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu
        rcases hu with ⟨v, hv_eq, rfl⟩
        have hfrv : v.containsSym σ_new = false := by
          cases hc : v.containsSym σ_new
          · rfl
          · exact absurd (Or.inr (Or.inl ⟨u, v, hv_eq, hc⟩)) hfresh
        rcases hv v hfrv σ τ hw with ⟨rfl, h''⟩ | ⟨hn, h''⟩
        · exact Or.inl ⟨rfl, Or.inr ⟨Or.inr (Or.inl ⟨u, v, hv_eq, h''⟩), hreg⟩⟩
        · exact Or.inr ⟨hn, Or.inr ⟨Or.inr (Or.inl ⟨u, v, hv_eq, h''⟩), hreg⟩⟩
      · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
        simp only [RegionAbs.substSymB, List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
        have hfre : e.containsSym σ_new = false := by
          cases hc : e.containsSym σ_new
          · rfl
          · exact absurd (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)) hfresh
        rcases hsub with ⟨ℓ', s', h1, hs'⟩ | ⟨ℓ', s', h1, hs'⟩
        · cases e <;> simp [AbsProjEntry.substSymB] at h1; rcases h1 with ⟨rfl, rfl⟩
          rcases hv _ hfre σ τ hs' with ⟨rfl, h''⟩ | ⟨hn, h''⟩
          · exact Or.inl ⟨rfl, Or.inr ⟨Or.inr (Or.inr ⟨A, hA, _, he, Or.inl ⟨_, _, rfl, h''⟩⟩), hreg⟩⟩
          · exact Or.inr ⟨hn, Or.inr ⟨Or.inr (Or.inr ⟨A, hA, _, he, Or.inl ⟨_, _, rfl, h''⟩⟩), hreg⟩⟩
        · cases e <;> simp [AbsProjEntry.substSymB] at h1; rcases h1 with ⟨rfl, rfl⟩
          rcases hv _ hfre σ τ hs' with ⟨rfl, h''⟩ | ⟨hn, h''⟩
          · exact Or.inl ⟨rfl, Or.inr ⟨Or.inr (Or.inr ⟨A, hA, _, he, Or.inr ⟨_, _, rfl, h''⟩⟩), hreg⟩⟩
          · exact Or.inr ⟨hn, Or.inr ⟨Or.inr (Or.inr ⟨A, hA, _, he, Or.inr ⟨_, _, rfl, h''⟩⟩), hreg⟩⟩
  intro σ r τ₁ τ₂ h1 h2
  rcases hproj σ r τ₁ h1 with ⟨rfl, h1'⟩ | ⟨hn1, h1'⟩ <;> rcases hproj _ r τ₂ h2 with ⟨h2eq, h2'⟩ | ⟨hn2, h2'⟩
  · exact hcoh σ_old r τ₁ τ₂ h1' h2'
  · exact absurd rfl hn2
  · exact absurd h2eq hn1
  · exact hcoh σ r τ₁ τ₂ h1' h2'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_valLoanMutCompat_substSymB (ℓ : LLBC.Loan) (τ₂ : SymTy) (σ_new σ_old : SymId) :
    ∀ v : SymVal, valLoanMutCompat ℓ τ₂ (v.substSymB σ_new σ_old) = valLoanMutCompat ℓ τ₂ v := by
  have hall_eq : ∀ {α : Type} (xs : List α) (p q : α → Bool), (∀ x ∈ xs, p x = q x) → xs.all p = xs.all q := by
    intro α xs p q hpq; induction xs with | nil => rfl | cons x xs ih =>
      simp only [List.all_cons, hpq x (.head _), ih (fun z hz => hpq z (.tail _ hz))]
  intro v
  induction v using SymVal.ind with
  | symB _ _ => rw [SymVal.substSymB]; split <;> rfl
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih =>
    simp only [SymVal.substSymB, valLoanMutCompat]; exact ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.substSymB, dagComb_map_attach_eq, valLoanMutCompat,
      dagComb_valListLoanMutCompat_eq_all, List.all_map]
    exact hall_eq fs _ _ fun f hf => ih f hf
  | _ => simp [SymVal.substSymB, valLoanMutCompat]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_valHasLoanMutAt_substSymB (ℓ : LLBC.Loan) (ty : SymTy) (σ_new σ_old : SymId) :
    ∀ v : SymVal, SymValHasLoanMutAt ℓ ty (v.substSymB σ_new σ_old) → SymValHasLoanMutAt ℓ ty v := by
  intro v h
  induction v using SymVal.ind with
  | symB _ _ => rw [SymVal.substSymB] at h; split at h <;> cases h
  | loanMut _ _ => simp only [SymVal.substSymB] at h; cases h; exact .loanMut
  | borrowMut _ _ ih => simp only [SymVal.substSymB] at h; cases h with | borrowMut h' => exact .borrowMut (ih h')
  | loanShr _ _ ih => simp only [SymVal.substSymB] at h; cases h with | loanShr h' => exact .loanShr (ih h')
  | box _ ih => simp only [SymVal.substSymB] at h; cases h with | box h' => exact .box (ih h')
  | tuple fs ih =>
    simp only [SymVal.substSymB, dagComb_map_attach_eq] at h; cases h with | tuple hm h' =>
      rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; exact .tuple hf (ih f hf h')
  | variant _ _ _ fs ih =>
    simp only [SymVal.substSymB, dagComb_map_attach_eq] at h; cases h with | variant hm h' =>
      rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; exact .variant hf (ih f hf h')
  | array _ fs ih =>
    simp only [SymVal.substSymB, dagComb_map_attach_eq] at h; cases h with | array hm h' =>
      rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; exact .array hf (ih f hf h')
  | slice _ fs ih =>
    simp only [SymVal.substSymB, dagComb_map_attach_eq] at h; cases h with | slice hm h' =>
      rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; exact .slice hf (ih f hf h')
  | _ => simp only [SymVal.substSymB] at h; cases h

private theorem dagComb_mutLoanSlotTyCoherent_substSymB {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    (σ_new σ_old : SymId) {Ω : SymState}
    (hmut : MutLoanSlotTyCoherent env L U Ω) : MutLoanSlotTyCoherent env L U (Ω.substSymB σ_new σ_old) := by
  have hl : ∀ v : SymVal, (v.substSymB σ_new σ_old).hasLoans = v.hasLoans := fun v => by
    induction v using SymVal.ind with
    | symB _ _ => rw [SymVal.substSymB]; split <;> simp [SymVal.hasLoans]
    | box _ ih | borrowMut _ _ ih => simp [SymVal.substSymB, SymVal.hasLoans, ih]
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.substSymB, SymVal.hasLoans, dagComb_map_attach_eq, dagComb_any_attach_eq]
      induction fs with | nil => rfl | cons f gs ihg => simp only [List.map_cons, List.any_cons, ih f (.head _), ihg (fun g hg => ih g (.tail _ hg))]
    | _ => simp [SymVal.substSymB, SymVal.hasLoans]
  have hb : ∀ v : SymVal, (v.substSymB σ_new σ_old).hasBorrows = v.hasBorrows := fun v => by
    induction v using SymVal.ind with
    | symB _ _ => rw [SymVal.substSymB]; split <;> simp [SymVal.hasBorrows]
    | box _ ih | loanShr _ _ ih => simp [SymVal.substSymB, SymVal.hasBorrows, ih]
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.substSymB, SymVal.hasBorrows, dagComb_map_attach_eq, dagComb_any_attach_eq]
      induction fs with | nil => rfl | cons f gs ihg => simp only [List.map_cons, List.any_cons, ih f (.head _), ihg (fun g hg => ih g (.tail _ hg))]
    | _ => simp [SymVal.substSymB, SymVal.hasBorrows]
  have hhas : ∀ ℓ ty, hasLoanMutAt (Ω.substSymB σ_new σ_old) ℓ ty → hasLoanMutAt Ω ℓ ty := fun ℓ ty h => by
    rcases h with ⟨x, s, hx, hs⟩ | ⟨u, w, hu, hw⟩ | ⟨A', hA', e', he', hsub⟩
    · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx
      rcases hx with ⟨slot, hslot, heq⟩; cases slot with
      | dead _ => simp [LocalSlot.substSymB] at heq
      | live v =>
        simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at heq; subst heq
        exact Or.inl ⟨x, v, hslot, dagComb_valHasLoanMutAt_substSymB ℓ ty σ_new σ_old v hs⟩
    · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu
      rcases hu with ⟨v, hv_eq, rfl⟩
      exact Or.inr (Or.inl ⟨u, v, hv_eq, dagComb_valHasLoanMutAt_substSymB ℓ ty σ_new σ_old v hw⟩)
    · simp only [SymState.substSymB, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      simp only [RegionAbs.substSymB, List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
      refine Or.inr (Or.inr ⟨A, hA, e, he, ?_⟩)
      rcases hsub with hl_eq | ⟨ℓ', w, hb_eq, hw⟩ | ⟨ℓ', w, hs_eq, hw⟩
      · cases e with
        | loanMut _ _ => cases hl_eq; exact Or.inl rfl
        | _ => simp [AbsProjEntry.substSymB] at hl_eq
      · cases e with
        | borrowMut _ v₂ =>
          simp only [AbsProjEntry.substSymB, AbsProjEntry.borrowMut.injEq] at hb_eq; rcases hb_eq with ⟨rfl, rfl⟩
          exact Or.inr (Or.inl ⟨_, v₂, rfl, dagComb_valHasLoanMutAt_substSymB ℓ ty σ_new σ_old v₂ hw⟩)
        | _ => simp [AbsProjEntry.substSymB] at hb_eq
      · cases e with
        | loanShr _ v₂ =>
          simp only [AbsProjEntry.substSymB, AbsProjEntry.loanShr.injEq] at hs_eq; rcases hs_eq with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr ⟨_, v₂, rfl, dagComb_valHasLoanMutAt_substSymB ℓ ty σ_new σ_old v₂ hw⟩)
        | _ => simp [AbsProjEntry.substSymB] at hs_eq
  intro A₁' hA₁' e₁' he₁' ℓ v' he1 hv'
  simp only [SymState.substSymB, List.mem_map] at hA₁'; rcases hA₁' with ⟨A₁, hA₁, rfl⟩
  simp only [RegionAbs.substSymB, List.mem_map] at he₁'; rcases he₁' with ⟨e₁, he₁, rfl⟩
  cases e₁ with
  | borrowMut ℓ₁ v₁ =>
    simp only [AbsProjEntry.substSymB, AbsProjEntry.borrowMut.injEq] at he1; rcases he1 with ⟨rfl, rfl⟩
    have hv1 : v₁.hasNoLoansOrBorrows = true := by simpa only [SymVal.hasNoLoansOrBorrows, hl, hb] using hv'
    obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut A₁ hA₁ (.borrowMut ℓ₁ v₁) he₁ ℓ₁ v₁ rfl hv1
    refine ⟨τ₂, by rw [dagComb_absBorrowMutPointeeTy?_substSymB]; exact hpt, ?_, hwf_sl, fun ty hty => hmatch ty (hhas ℓ₁ ty hty)⟩
    unfold loanMutEraseTyCompat at hcomp ⊢
    simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
    refine ⟨⟨fun ⟨x, slot⟩ hx => ?_, fun ⟨u, w⟩ hu => ?_⟩, fun A₂' hA₂' e₂' he₂' => ?_⟩
    · rw [← SymState.getLocal?_eq_some_iff_mem_toList, SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx
      rcases hx with ⟨slot₀, hslot₀, rfl⟩
      have hloc₀ := hcomp.1.1 (x, slot₀) ((Ω.getLocal?_eq_some_iff_mem_toList x slot₀).mp hslot₀)
      cases slot₀ with | dead _ => rfl | live v₀ =>
        dsimp only [LocalSlot.substSymB]; rw [dagComb_valLoanMutCompat_substSymB]; exact hloc₀
    · rw [← SymState.getAnon?_eq_some_iff_mem_toList, SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu
      rcases hu with ⟨v₀, hv₀, rfl⟩
      rw [dagComb_valLoanMutCompat_substSymB]; exact hcomp.1.2 (u, v₀) ((Ω.getAnon?_eq_some_iff_mem_toList u v₀).mp hv₀)
    · simp only [SymState.substSymB, List.mem_map] at hA₂'; rcases hA₂' with ⟨A₂, hA₂, rfl⟩
      simp only [RegionAbs.substSymB, List.mem_map] at he₂'; rcases he₂' with ⟨e₂, he₂, rfl⟩
      have habs₀ := hcomp.2 A₂ hA₂ e₂ he₂
      cases e₂ with
      | borrowMut _ v₂ | loanShr _ v₂ =>
        dsimp only [AbsProjEntry.substSymB]; rw [dagComb_valLoanMutCompat_substSymB]; exact habs₀
      | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ | borrowShr _ _ => exact habs₀
  | _ => simp [AbsProjEntry.substSymB] at he1

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagComb_absKeys_swapLoanInnerAndOuterPipeOnly (ℓ₁ ℓ₂ : LLBC.Loan) (A : RegionAbs) :
    absInKeys A = (absInKeys A).map (fun (k, τ) => (k.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂, τ)) ∧
    absOutKeys A = (absOutKeys A).map (fun (k, τ) => (k.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂, τ)) := by
  have hall : ∀ es : List AbsProjEntry,
      es.flatMap absInKeysOfEntry = (es.flatMap absInKeysOfEntry).map (fun (k, τ) => (k.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂, τ)) ∧
      es.flatMap absOutKeysOfEntry = (es.flatMap absOutKeysOfEntry).map (fun (k, τ) => (k.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂, τ)) := by
    intro es; induction es with | nil => simp | cons e es ih =>
      simp only [List.flatMap_cons, List.map_append]
      have he : absInKeysOfEntry e = (absInKeysOfEntry e).map (fun (k, τ) => (k.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂, τ)) ∧
          absOutKeysOfEntry e = (absOutKeysOfEntry e).map (fun (k, τ) => (k.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂, τ)) := by
        cases e with
        | loanMut _ _ | borrowMut _ _ | projLoans _ _ _ | projBorrows _ _ _ =>
          simp [absInKeysOfEntry, absOutKeysOfEntry, List.map_filterMap, List.map_map, Function.comp_def,
            BackSlotKey.swapLoanInnerAndOuterPipeOnly]
        | symProj _ _ _ isLoan =>
          cases isLoan <;> simp [absInKeysOfEntry, absOutKeysOfEntry, List.map_filterMap,
            Function.comp_def, BackSlotKey.swapLoanInnerAndOuterPipeOnly]
        | loanShr _ _ | borrowShr _ _ => simp [absInKeysOfEntry, absOutKeysOfEntry]
      exact ⟨by rw [← he.1, ← ih.1], by rw [← he.2, ← ih.2]⟩
  exact hall A.entries

/-- Transport `InterpAbsDag` across `env_exec.mintFreshLoan liveLoans ℓ_fresh`:
    - When `collides = false`, only extends `usedOrigins` (`slotRes' = slotRes`, `ectx' = ectx`).
    - When `collides = true`, remaps `.loanInner` / `.outerToPipe` on `ℓ_fresh ↔ o_new` via
      `SlotResEntry_swapLoanInnerAndOuterPipeOnly` (`L`, `U`, `.loan`/`.proj`/`.edge` of `slotRes` unchanged),
      and exposes full `M55` evacuation / `innerOrigin` / `slotRes'` postconditions. -/
theorem InterpAbsDag_mintFreshLoan {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ∃ (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF),
        ⌜(∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ)) ∧
         (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧
         (∀ p c i, slotRes' (.edge p c i) = slotRes (.edge p c i)) ∧
         (let env' := env_exec.mintFreshLoan liveLoans ℓ_fresh
          env'.innerOrigin ℓ_fresh = ℓ_fresh ∧ ℓ_fresh ∈ env'.usedOrigins ∧
          (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
          (∀ x ∈ liveLoans, x ≠ ℓ_fresh → env'.innerOrigin x ≠ ℓ_fresh) ∧
          (∀ x, x ≠ ℓ_fresh → env_exec.innerOrigin x ≠ ℓ_fresh → env'.innerOrigin x = env_exec.innerOrigin x)) ∧
         (∀ A ∈ Ω.abs,
           (∀ r τ, (ℓ_fresh, r, τ) ∉ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id) ∧
           (∀ r, .loanInner ℓ_fresh r ∉ ectx'.retiredWires A.id) ∧ (∀ r, .outerToPipe ℓ_fresh r ∉ ectx'.retiredWires A.id) ∧
           (∀ o ∈ env_exec.usedOrigins, o ≠ ℓ_fresh →
             ((∀ r τ, (o, r, τ) ∉ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id) →
               ∀ r τ, (o, r, τ) ∉ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id) ∧
             ((∀ r, .loanInner o r ∉ ectx.retiredWires A.id) → ∀ r, .loanInner o r ∉ ectx'.retiredWires A.id) ∧
             ((∀ r, .outerToPipe o r ∉ ectx.retiredWires A.id) → ∀ r, .outerToPipe o r ∉ ectx'.retiredWires A.id))) ∧
         (∃ sw : LLBC.Loan → LLBC.Loan, Function.Injective sw ∧
           (∀ x ∈ Ω.allLoans, x ≠ ℓ_fresh → sw (env_exec.innerOrigin x) = (env_exec.mintFreshLoan liveLoans ℓ_fresh).innerOrigin x) ∧
           (∀ o r, slotRes' (.loanInner (sw o) r) = slotRes (.loanInner o r) ∧
             slotRes' (.outerToPipe (sw o) r) = slotRes (.outerToPipe o r)) ∧
           (∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))))⌝ ∗
        InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' edges F_abs Ω
          (env_exec.mintFreshLoan liveLoans ℓ_fresh) := by
  let xsMax := ℓ_fresh :: (liveLoans ++ liveLoans.map env_exec.innerOrigin ++ env_exec.usedOrigins)
  let o_new := 1 + xsMax.foldl max 0
  unfold InterpAbsDag
  iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
  by_cases hcol :
      ((env_exec.innerOrigin ℓ_fresh != ℓ_fresh) = false ∧
       env_exec.usedOrigins.contains ℓ_fresh = false ∧
       (liveLoans.any (fun x => env_exec.innerOrigin x == ℓ_fresh)) = false)
  · iexists slotRes, ectx
    have hnot_mem : ℓ_fresh ∉ env_exec.usedOrigins := fun h => by
      have hc := hcol.2.1; simp at hc; exact hc h
    have hio_f : env_exec.innerOrigin ℓ_fresh = ℓ_fresh := by have hc := hcol.1; simpa using hc
    have hlive_ne : ∀ x ∈ liveLoans, env_exec.innerOrigin x ≠ ℓ_fresh := fun x hx heq => by
      have hc := hcol.2.2; rw [Bool.eq_false_iff] at hc; exact hc (List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr heq⟩)
    have hm : env_exec.mintFreshLoan liveLoans ℓ_fresh = { env_exec with usedOrigins := ℓ_fresh :: env_exec.usedOrigins } := by
      simp [SymExecEnv.mintFreshLoan, hcol.1, hnot_mem, hcol.2.2]
    rw [hm]
    isplitr
    · ipureintro
      refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
        ⟨hio_f, .head _, fun _ ho => .tail _ ho, fun x hx _ => hlive_ne x hx, fun _ _ _ => rfl⟩,
        fun A hA => ⟨fun r τ hm => hnot_mem (hwire_u A hA ℓ_fresh r τ hm),
          fun r hk => hnot_mem (hret_u A hA _ hk ℓ_fresh r (Or.inl rfl)),
          fun r hk => hnot_mem (hret_u A hA _ hk ℓ_fresh r (Or.inr rfl)),
          fun _ _ _ => ⟨fun h => h, fun h => h, fun h => h⟩⟩,
        ⟨id, fun _ _ h => h, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => by simp⟩⟩
    isplitr
    · ipureintro
      refine ⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr,
        fun ℓ hℓ => List.mem_cons_of_mem _ (hio ℓ hℓ),
        fun A hA o r τ hm => List.mem_cons_of_mem _ (hwire_u A hA o r τ hm),
        fun A hA k hk o r hko => List.mem_cons_of_mem _ (hret_u A hA k hk o r hko)⟩
    · have hstep : ∀ A ∈ Ω.abs,
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs A.id) ⊢@{IProp GF}
            OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx
              { env_exec with usedOrigins := ℓ_fresh :: env_exec.usedOrigins } edges A (F_abs A.id) :=
        fun _ _ => OwnAbsDagEntry_congr_back (ectx := ectx) rfl
      iapply (dagComb_bigSepL_mono_mem hstep); iexact Hlist
  · let sw := fun x => if x == ℓ_fresh then o_new else if x == o_new then ℓ_fresh else x
    let swapK := BackSlotKey.swapLoanInnerAndOuterPipeOnly ℓ_fresh o_new
    let swapM : SlotValMap ctx → SlotValMap ctx := SlotValMap.swapLoanInnerAndOuterPipeOnly (ctx := ctx) ℓ_fresh o_new
    let ectx' : EdgeResCtx ctx GF :=
      { ectx with
        innerIn := fun id => (ectx.innerIn id).map fun (o, r, τ) => (sw o, r, τ)
        innerOut := fun id => (ectx.innerOut id).map fun (o, r, τ) => (sw o, r, τ)
        outerPipeIn := fun id => (ectx.outerPipeIn id).map fun (o, r, τ) => (sw o, r, τ)
        outerPipeOut := fun id => (ectx.outerPipeOut id).map fun (o, r, τ) => (sw o, r, τ)
        retiredWires := fun id => (ectx.retiredWires id).map swapK }
    have hlt_o : ∀ x ∈ xsMax, x ≠ o_new := fun x hx =>
      Nat.ne_of_lt (Nat.lt_of_le_of_lt ((dagComb_foldl_max_le xsMax 0 x).2 hx) (Nat.lt_add_of_pos_left Nat.zero_lt_one))
    have hsw_used_eq : ∀ o₀ ∈ env_exec.usedOrigins, ∀ tgt ∈ env_exec.usedOrigins, sw o₀ = tgt → o₀ = tgt := fun o₀ ho₀ tgt ht heq => by
      have hne0 : o₀ ≠ o_new := hlt_o _ (List.mem_cons_of_mem _ (List.mem_append_right _ ho₀))
      have hnet : tgt ≠ o_new := hlt_o _ (List.mem_cons_of_mem _ (List.mem_append_right _ ht))
      by_cases hf : o₀ = ℓ_fresh
      · exfalso; simp [sw, hf] at heq; exact hnet heq.symm
      · simpa [sw, hf, hne0] using heq
    have hsw_ne_f : ∀ o₀ ∈ env_exec.usedOrigins, sw o₀ ≠ ℓ_fresh := fun o₀ ho₀ heq => by
      have hne0 : o₀ ≠ o_new := hlt_o _ (List.mem_cons_of_mem _ (List.mem_append_right _ ho₀))
      have hnef : ℓ_fresh ≠ o_new := hlt_o _ (.head _)
      by_cases hf : o₀ = ℓ_fresh <;> simp [sw, hf, hne0] at heq; exact hnef heq.symm
    have hret_li : ∀ (A : RegionAbs) (o : LLBC.Loan) (r : RegionVar),
        .loanInner o r ∈ ectx'.retiredWires A.id → ∃ o₀, .loanInner o₀ r ∈ ectx.retiredWires A.id ∧ sw o₀ = o := fun A o r hk => by
      dsimp only [ectx'] at hk; rw [List.mem_map] at hk; rcases hk with ⟨k₀, hk₀, heq⟩
      cases k₀ with
      | loanInner ℓ₀ r₀ => dsimp only [swapK, BackSlotKey.swapLoanInnerAndOuterPipeOnly] at heq; rcases BackSlotKey.loanInner.inj heq with ⟨hl, rfl⟩; exact ⟨ℓ₀, hk₀, hl⟩
      | _ => simp [swapK, BackSlotKey.swapLoanInnerAndOuterPipeOnly] at heq
    have hret_op : ∀ (A : RegionAbs) (o : LLBC.Loan) (r : RegionVar),
        .outerToPipe o r ∈ ectx'.retiredWires A.id → ∃ o₀, .outerToPipe o₀ r ∈ ectx.retiredWires A.id ∧ sw o₀ = o := fun A o r hk => by
      dsimp only [ectx'] at hk; rw [List.mem_map] at hk; rcases hk with ⟨k₀, hk₀, heq⟩
      cases k₀ with
      | outerToPipe ℓ₀ r₀ => dsimp only [swapK, BackSlotKey.swapLoanInnerAndOuterPipeOnly] at heq; rcases BackSlotKey.outerToPipe.inj heq with ⟨hl, rfl⟩; exact ⟨ℓ₀, hk₀, hl⟩
      | _ => simp [swapK, BackSlotKey.swapLoanInnerAndOuterPipeOnly] at heq
    have hm : env_exec.mintFreshLoan liveLoans ℓ_fresh =
        { env_exec with
          backs := fun id m => do let m' ← env_exec.backs id (swapM m); Pure.pure (swapM m')
          innerOrigin := fun ℓ =>
            if ℓ == ℓ_fresh then ℓ_fresh
            else let o := env_exec.innerOrigin ℓ; if o == ℓ_fresh then o_new else o
          usedOrigins := ℓ_fresh :: o_new :: env_exec.usedOrigins } := by
      dsimp only [SymExecEnv.mintFreshLoan]
      cases h1 : (env_exec.innerOrigin ℓ_fresh != ℓ_fresh) <;>
        cases h2 : env_exec.usedOrigins.contains ℓ_fresh <;>
        cases h3 : liveLoans.any (fun x => env_exec.innerOrigin x == ℓ_fresh)
      · exact absurd ⟨h1, h2, h3⟩ hcol
      all_goals rfl
    have hsw_invol : ∀ x, sw (sw x) = x := fun x => by
      have h := BackSlotKey.swapLoanInnerAndOuterPipeOnly_invol ℓ_fresh o_new (.loanInner x .erased)
      have hf := congrArg (fun k : BackSlotKey => match k with | .loanInner o _ => o | _ => 0) h
      simpa [BackSlotKey.swapLoanInnerAndOuterPipeOnly, sw] using hf
    iexists slotRes.precomp swapK, ectx'
    rw [hm]
    isplitr
    · ipureintro
      refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
        ⟨by simp, .head _, fun _ ho => .tail _ (.tail _ ho), ?_, ?_⟩, fun A hA => ?_,
        ⟨sw, fun a b h => by rw [← hsw_invol a, ← hsw_invol b, h], fun x hx hne => ?_,
          fun o r => ⟨by funext τ a; dsimp only [SlotResMap.precomp, swapK, BackSlotKey.swapLoanInnerAndOuterPipeOnly]; exact congrArg (fun x => slotRes (.loanInner x r) τ a) (hsw_invol o),
            by funext τ a; dsimp only [SlotResMap.precomp, swapK, BackSlotKey.swapLoanInnerAndOuterPipeOnly]; exact congrArg (fun x => slotRes (.outerToPipe x r) τ a) (hsw_invol o)⟩,
          fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩⟩
      · intro x _ hx; simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte]
        by_cases ho : env_exec.innerOrigin x = ℓ_fresh
        · simp only [ho, beq_self_eq_true, ↓reduceIte]; exact (hlt_o ℓ_fresh (.head _)).symm
        · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte]; exact ho
      · intro x hx hio_x; simp [hx, hio_x]
      · refine ⟨fun r τ hm' => ?_, fun r hk => ?_, fun r hk => ?_, fun o ho _ => ⟨fun hnot r τ hm' => ?_, fun hnot r hk => ?_, fun hnot r hk => ?_⟩⟩
        · dsimp only [ectx'] at hm'; simp only [← List.map_append, List.mem_map] at hm'
          rcases hm' with ⟨⟨o₀, r₀, τ₀⟩, hm₀, heq⟩; dsimp only at heq
          rcases Prod.mk.inj heq with ⟨heq_o, heq_rt⟩; rcases Prod.mk.inj heq_rt with ⟨heq_r, heq_τ⟩
          rw [heq_r, heq_τ] at hm₀; exact hsw_ne_f o₀ (hwire_u A hA o₀ r τ hm₀) heq_o
        · obtain ⟨o₀, hk₀, heq⟩ := hret_li A ℓ_fresh r hk; exact hsw_ne_f o₀ (hret_u A hA _ hk₀ _ _ (Or.inl rfl)) heq
        · obtain ⟨o₀, hk₀, heq⟩ := hret_op A ℓ_fresh r hk; exact hsw_ne_f o₀ (hret_u A hA _ hk₀ _ _ (Or.inr rfl)) heq
        · dsimp only [ectx'] at hm'; simp only [← List.map_append, List.mem_map] at hm'
          rcases hm' with ⟨⟨o₀, r₀, τ₀⟩, hm₀, heq⟩; dsimp only at heq
          rcases Prod.mk.inj heq with ⟨heq_o, heq_rt⟩; rcases Prod.mk.inj heq_rt with ⟨heq_r, heq_τ⟩
          rw [heq_r, heq_τ] at hm₀; exact hnot r τ (hsw_used_eq o₀ (hwire_u A hA o₀ r τ hm₀) o ho heq_o ▸ hm₀)
        · obtain ⟨o₀, hk₀, heq⟩ := hret_li A o r hk; exact hnot r (hsw_used_eq o₀ (hret_u A hA _ hk₀ _ _ (Or.inl rfl)) o ho heq ▸ hk₀)
        · obtain ⟨o₀, hk₀, heq⟩ := hret_op A o r hk; exact hnot r (hsw_used_eq o₀ (hret_u A hA _ hk₀ _ _ (Or.inr rfl)) o ho heq ▸ hk₀)
      · have ho_ne : env_exec.innerOrigin x ≠ o_new := hlt_o _ (List.mem_cons_of_mem _ (List.mem_append_right _ (hio x hx)))
        simp only [sw, beq_false_of_ne hne, beq_false_of_ne ho_ne, Bool.false_eq_true, ↓reduceIte]
    have hwf_c' : EdgeResCtxWF Ω ectx' := dagComb_edgeResCtxWF_swap (ectx := ectx) (ectx' := ectx') swapK
      (BackSlotKey.swapLoanInnerAndOuterPipeOnly_invol ℓ_fresh o_new)
      ⟨id, (List.map_id (l := Ω.abs)).symm, fun _ _ => ⟨rfl, rfl⟩⟩ (fun _ => rfl) rfl
      (fun A _ => by dsimp only [EdgeResCtx.inWiresOf, ectx']; simp only [List.map_append, List.map_map]; rfl)
      (fun A _ => by dsimp only [EdgeResCtx.outWiresOf, ectx']; simp only [List.map_append, List.map_map]; rfl)
      (fun _ _ => rfl)
      (fun k hk => by rcases hk with ⟨o, r, rfl | rfl⟩ <;> exact ⟨sw o, r, by simp [swapK, BackSlotKey.swapLoanInnerAndOuterPipeOnly, sw]⟩)
      (fun aid hc => by
        simp only [EdgeResCtx.isClearedAt, ectx']
        exact ⟨hc.1, by simp [hc.2.1], by simp [hc.2.2.1], by simp [hc.2.2.2.1], by simp [hc.2.2.2.2.1], by simp [hc.2.2.2.2.2]⟩)
      hwf_c
    have hfr' : ∀ aid, Ω.AbsIdFresh aid → (fun id m => do
        let m' ← env_exec.backs id (swapM m); Pure.pure (swapM m')) aid = fun _ => pure (SlotValMap.empty ctx) :=
      fun aid haid => by
        funext m; dsimp only; rw [hfr aid haid]; simp only [pure_bind]
        congr 1; funext k; cases k <;> rfl
    have hio' : ∀ ℓ ∈ Ω.allLoans,
        (if ℓ == ℓ_fresh then ℓ_fresh else let o := env_exec.innerOrigin ℓ; if o == ℓ_fresh then o_new else o) ∈
          ℓ_fresh :: o_new :: env_exec.usedOrigins := fun ℓ hℓ => by
      by_cases hf : ℓ = ℓ_fresh
      · subst ℓ; simp only [beq_self_eq_true, ↓reduceIte]; exact .head _
      · simp only [beq_false_of_ne hf, Bool.false_eq_true, ↓reduceIte]
        by_cases ho : env_exec.innerOrigin ℓ = ℓ_fresh
        · simp only [ho, beq_self_eq_true, ↓reduceIte]; exact .tail _ (.head _)
        · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte]; exact .tail _ (.tail _ (hio ℓ hℓ))
    have hsw_used : ∀ o ∈ env_exec.usedOrigins, sw o ∈ ℓ_fresh :: o_new :: env_exec.usedOrigins := fun o ho => by
      by_cases hf : o = ℓ_fresh
      · subst hf; simp [sw]
      · by_cases hno : o = o_new
        · subst hno; simp [sw, hf]
        · simp [sw, hf, hno, ho]
    have hwire_u' : ∀ A ∈ Ω.abs, ∀ o r τ,
        (o, r, τ) ∈ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id →
        o ∈ ℓ_fresh :: o_new :: env_exec.usedOrigins := fun A hA o r τ hm => by
      dsimp only [ectx'] at hm; simp only [← List.map_append, List.mem_map] at hm
      rcases hm with ⟨⟨o₀, r₀, τ₀⟩, hm₀, heq⟩; cases heq
      exact hsw_used o₀ (hwire_u A hA o₀ r₀ τ₀ hm₀)
    have hret_u' : ∀ A ∈ Ω.abs, ∀ k ∈ ectx'.retiredWires A.id, ∀ o r,
        (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ ℓ_fresh :: o_new :: env_exec.usedOrigins := fun A hA k hk o r hko => by
      rcases hko with rfl | rfl
      · obtain ⟨_, hk₀, rfl⟩ := hret_li A _ r hk; exact hsw_used _ (hret_u A hA _ hk₀ _ _ (Or.inl rfl))
      · obtain ⟨_, hk₀, rfl⟩ := hret_op A _ r hk; exact hsw_used _ (hret_u A hA _ hk₀ _ _ (Or.inr rfl))
    have hsr' : SlotResEraseCoherent ctx (slotRes.precomp swapK) L U (· ∈ Ω.allLoans) :=
      hsr.precomp swapK (fun ℓ hℓ => ⟨ℓ, hℓ, rfl, rfl⟩)
        (fun k ℓ' hk => by cases k <;> simp [swapK, BackSlotKey.swapLoanInnerAndOuterPipeOnly] at hk; exact ⟨_, rfl⟩)
    isplitr
    · ipureintro; exact ⟨hwf_c', hwf_e, hEnv, hcoh, hmut, hsr', hfr', hio', hwire_u', hret_u'⟩
    have hstep : ∀ A ∈ Ω.abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs A.id) ⊢@{IProp GF}
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt (slotRes.precomp swapK) U ectx'
            { env_exec with
              backs := fun id m => do let m' ← env_exec.backs id (swapM m); Pure.pure (swapM m')
              innerOrigin := fun ℓ => if ℓ == ℓ_fresh then ℓ_fresh else let o := env_exec.innerOrigin ℓ; if o == ℓ_fresh then o_new else o
              usedOrigins := ℓ_fresh :: o_new :: env_exec.usedOrigins } edges A (F_abs A.id) := fun A _ => by
      have hkeys := dagComb_absKeys_swapLoanInnerAndOuterPipeOnly ℓ_fresh o_new A
      exact dagComb_ownAbsDagEntry_swap (ectx := ectx) (ectx' := ectx') (env_exec := env_exec)
        (A := A) (A' := A) swapK swapM (fun _ _ _ _ => rfl)
        (fun k hk p c i heq => by cases k <;> simp [swapK, BackSlotKey.swapLoanInnerAndOuterPipeOnly] at heq; rcases heq with ⟨rfl, rfl, rfl⟩; exact hk _ _ _ rfl)
        (SlotValMap.swapLoanInnerAndOuterPipeOnly_apply ℓ_fresh o_new)
        (BackSlotKey.swapLoanInnerAndOuterPipeOnly_invol ℓ_fresh o_new)
        (fun k τ m => SlotResEntry_swapLoanInnerAndOuterPipeOnly ℓ_fresh o_new k τ m)
        rfl rfl rfl hkeys.1 hkeys.2
        (by dsimp only [EdgeResCtx.inWiresOf, ectx']; simp only [List.map_append, List.map_map]; rfl)
        (by dsimp only [EdgeResCtx.outWiresOf, ectx']; simp only [List.map_append, List.map_map]; rfl)
        rfl rfl hwf_c.2.1 (fun _ _ _ => .rfl) (fun _ _ _ => .rfl)
        (Or.inr fun e he _ => (hwf_e e he).1) rfl
    iapply (dagComb_bigSepL_mono_mem hstep); iexact Hlist

/-- 3-branch loan rename `ℓ_old ↦ ℓ_new` across `InterpAbsDag` matching
    `env_exec.renameLoanKey liveLoans ℓ_new ℓ_old`:
    1. `ℓ_new = ℓ_old`: identity.
    2. `env_exec.innerOrigin ℓ_old = ℓ_new` ("returning home"): `swapLoanKeepInner` with `ectx' := ectx`
       and zero `ℓ_new ∉ usedOrigins` assumption.
    3. Otherwise: composes `InterpAbsDag_mintFreshLoan liveLoans ℓ_new` with `swapLoan ℓ_new ℓ_old`. -/
theorem InterpAbsDag_renameLoanKey {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L L' : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx} (liveLoans : List LLBC.Loan) (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new) (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hnot_static : Ω.getStaticLoan? ℓ_old = none) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ∃ (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF) (sw_tot : LLBC.Loan → LLBC.Loan),
        ⌜let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
         Function.Injective sw_tot ∧
         (∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan (ren ℓ)) = slotRes (.loan ℓ)) ∧
         (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧
         (∀ p c i, slotRes' (.edge p c i) = slotRes (.edge p c i)) ∧
         (∀ o r, slotRes' (.loanInner (sw_tot o) r) = slotRes (.loanInner o r) ∧
           slotRes' (.outerToPipe (sw_tot o) r) = slotRes (.outerToPipe o r)) ∧
         (∀ x ∈ Ω.allLoans, sw_tot (env_exec.innerOrigin x) =
           (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old).innerOrigin (ren x)) ∧
         (∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
           ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
           ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
           ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw_tot o, r, τ)))⌝ ∗
        InterpAbsDag env ctx bridge MSpecs L' Γ Γ_symB S γt slotRes' U ectx' edges F_abs
          (Ω.substLoan ℓ_new ℓ_old) (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old) := by
  by_cases hself : ℓ_new = ℓ_old
  · subst hself; unfold InterpAbsDag
    iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
    iexists slotRes, ectx, id
    have hLL' : L' = L := funext fun x => if hx : x = ℓ_new then hx ▸ hL_new else hL_ne x hx
    have hΩ : Ω.substLoan ℓ_new ℓ_new = { Ω with
        locals := Ω.locals.map (fun _ slot => slot.substLoan ℓ_new ℓ_new)
        anons := Ω.anons.map (fun _ val => val.substLoan ℓ_new ℓ_new) } := by
      rcases Ω with ⟨locs, anons, stats, abs⟩; simp only [SymState.substLoan, SymState.mk.injEq, _root_.true_and]
      simpa using List.map_congr_left fun A _ => dagComb_substLoan_self_abs ℓ_new A
    have henv : env_exec.renameLoanKey liveLoans ℓ_new ℓ_new = env_exec := by simp [SymExecEnv.renameLoanKey]
    isplitr
    · ipureintro; intro ren; refine ⟨fun _ _ h => h, fun _ hne => by simp [ren, hne], fun _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ => ⟨rfl, rfl⟩, fun x _ => by rw [henv]; by_cases h : x = ℓ_new <;> simp [ren, h], fun _ => by simp⟩
    rw [henv, hLL']
    have hcoh' : ProjSlotTyCoherent (Ω.substLoan ℓ_new ℓ_new) := dagComb_projSlotTyCoherent_substLoan ℓ_new ℓ_new hcoh
    have hmut' : MutLoanSlotTyCoherent env L U (Ω.substLoan ℓ_new ℓ_new) :=
      dagComb_mutLoanSlotTyCoherent_substLoan ℓ_new ℓ_new hfresh rfl (fun _ _ => rfl) hmut
    have hloans' : ∀ ℓ ∈ (Ω.substLoan ℓ_new ℓ_new).allLoans, ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
      rcases dagComb_allLoans_substLoan ℓ_new ℓ_new Ω hfresh ℓ hℓ with ⟨rfl, hm⟩ | ⟨_, hm, _⟩ <;> exact hm
    rw [hΩ] at hcoh' hmut' hloans' ⊢
    isplitr
    · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh', hmut', SlotResEraseCoherent.mono_active hloans' hsr, hfr, fun ℓ hℓ => hio ℓ (hloans' ℓ hℓ), hwire_u, hret_u⟩
    · iexact Hlist
  · have hb : (ℓ_new == ℓ_old) = false := beq_false_of_ne hself
    let sw := fun x => if x == ℓ_new then ℓ_old else if x == ℓ_old then ℓ_new else x
    have hsw_invol : ∀ x, sw (sw x) = x := fun x => by
      have h := BackSlotKey.swapLoan_invol ℓ_new ℓ_old (.loan x)
      have hf := congrArg (fun k : BackSlotKey => match k with | .loan o => o | _ => 0) h
      simpa [BackSlotKey.swapLoan, sw] using hf
    have hwf_e' : ∀ Ω_e : SymState, HandoffEdgesWF Ω_e edges →
        HandoffEdgesWF (Ω_e.substLoan ℓ_new ℓ_old) edges := fun _ hwe e he => by
      obtain ⟨hs, ⟨P, hP, hp⟩, ⟨C, hC, hc, hmem⟩⟩ := hwe e he
      exact ⟨hs, ⟨P.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨P, hP, rfl⟩, hp⟩,
        ⟨C.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨C, hC, rfl⟩, hc, hmem⟩⟩
    have hL_sw_eq_L' : ∀ A ∈ Ω.abs,
          (∀ ℓ ty, AbsProjEntry.loanMut ℓ ty ∈ (A.substLoan ℓ_new ℓ_old).entries → L (sw ℓ) = L' ℓ) ∧
          (∀ ℓ v, AbsProjEntry.borrowMut ℓ v ∈ (A.substLoan ℓ_new ℓ_old).entries → L (sw ℓ) = L' ℓ) := fun A hA => by
      refine ⟨fun ℓ ty hm => ?_, fun ℓ v hm => ?_⟩
      · simp only [RegionAbs.substLoan, List.mem_map] at hm; rcases hm with ⟨e, he, heq⟩
        cases e with
        | loanMut ℓ₀ _ =>
          simp only [AbsProjEntry.substLoan, AbsProjEntry.loanMut.injEq] at heq; rcases heq with ⟨rfl, _⟩
          by_cases h0 : ℓ₀ = ℓ_old
          · subst h0; simp [sw, hL_new]
          · have hne_n : ℓ₀ ≠ ℓ_new := fun h => hfresh (h ▸ Or.inr (Or.inr (Or.inr ⟨A, hA,
              List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
            simp [sw, h0, hne_n, hL_ne ℓ₀ hne_n]
        | _ => simp [AbsProjEntry.substLoan] at heq
      · simp only [RegionAbs.substLoan, List.mem_map] at hm; rcases hm with ⟨e, he, heq⟩
        cases e with
        | borrowMut ℓ₀ _ =>
          simp only [AbsProjEntry.substLoan, AbsProjEntry.borrowMut.injEq] at heq; rcases heq with ⟨rfl, _⟩
          by_cases h0 : ℓ₀ = ℓ_old
          · subst h0; simp [sw, hL_new]
          · have hne_n : ℓ₀ ≠ ℓ_new := fun h => hfresh (h ▸ Or.inr (Or.inr (Or.inr ⟨A, hA,
              List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
            simp [sw, h0, hne_n, hL_ne ℓ₀ hne_n]
        | _ => simp [AbsProjEntry.substLoan] at heq
    by_cases hhome : env_exec.innerOrigin ℓ_old = ℓ_new
    · have hbh : (env_exec.innerOrigin ℓ_old == ℓ_new) = true := beq_iff_eq.mpr hhome
      unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
      iexists slotRes.precomp (BackSlotKey.swapLoanKeepInner ℓ_new ℓ_old), ectx, id
      isplitr
      · ipureintro; intro ren; refine ⟨fun _ _ h => h, ?_, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, ?_, fun _ => by simp⟩
        · intro ℓ hne; funext τ a; dsimp only [SlotResMap.precomp, ren, BackSlotKey.swapLoanKeepInner]
          by_cases h0 : ℓ = ℓ_old
          · subst h0; simp
          · simp [h0, hne]
        · intro x hx
          have hne_x : x ≠ ℓ_new := fun h => hfresh (h ▸ (mem_allLoans_iff_containsLoan Ω x).mp hx)
          simp only [id_eq, SymExecEnv.renameLoanKey, hb, hbh, Bool.false_eq_true, ↓reduceIte, ren]
          by_cases h0 : x = ℓ_old
          · subst h0; simpa using hhome
          · simp [h0, hne_x]
      have hwf_c' : EdgeResCtxWF (Ω.substLoan ℓ_new ℓ_old) ectx :=
        dagComb_edgeResCtxWF_swap id (fun _ => rfl)
          ⟨RegionAbs.substLoan ℓ_new ℓ_old, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
          (fun _ => rfl) rfl (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
          (fun k hk => hk) (fun _ h => h) hwf_c
      have hfr' : ∀ aid, (Ω.substLoan ℓ_new ℓ_old).AbsIdFresh aid →
          (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old).backs aid = fun _ => pure (SlotValMap.empty ctx) := by
        intro aid haid
        have haid₀ : Ω.AbsIdFresh aid := fun ⟨A, hA, hid⟩ => haid ⟨A.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨A, hA, rfl⟩, hid⟩
        simp only [SymExecEnv.renameLoanKey, hb, hbh, Bool.false_eq_true, ↓reduceIte]
        funext m; rw [hfr aid haid₀]; simp only [pure_bind]; congr 1; funext k; cases k <;> rfl
      have hio_full : ∀ ℓ ∈ (Ω.substLoan ℓ_new ℓ_old).allLoans,
          (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old).innerOrigin ℓ ∈
            (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old).usedOrigins := fun ℓ hℓ => by
        simp only [SymExecEnv.renameLoanKey, hb, hbh, Bool.false_eq_true, ↓reduceIte]
        rcases dagComb_allLoans_substLoan ℓ_new ℓ_old Ω hfresh ℓ hℓ with ⟨rfl, hℓ_old⟩ | ⟨hne_n, hℓ_Ω, hstat⟩
        · simp only [beq_self_eq_true, ↓reduceIte]; exact hhome ▸ hio ℓ_old hℓ_old
        · have hne_o : ℓ ≠ ℓ_old := fun h => by
            obtain ⟨ty, hty⟩ := hstat h; rw [hnot_static] at hty; cases hty
          simp only [beq_false_of_ne hne_n, beq_false_of_ne hne_o, Bool.false_eq_true, ↓reduceIte]
          exact hio ℓ hℓ_Ω
      have hwire_u' : ∀ A ∈ (Ω.substLoan ℓ_new ℓ_old).abs, ∀ o r τ,
          (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id →
          o ∈ (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old).usedOrigins := fun A hA o r τ hm => by
        simp only [SymState.substLoan, List.mem_map] at hA; rcases hA with ⟨A₀, hA₀, rfl⟩
        simp only [SymExecEnv.renameLoanKey, hb, hbh, Bool.false_eq_true, ↓reduceIte]
        exact hwire_u A₀ hA₀ o r τ hm
      have hret_u' : ∀ A ∈ (Ω.substLoan ℓ_new ℓ_old).abs, ∀ k ∈ ectx.retiredWires A.id, ∀ o r,
          (k = .loanInner o r ∨ k = .outerToPipe o r) →
          o ∈ (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old).usedOrigins := fun A hA k hk o r hko => by
        simp only [SymState.substLoan, List.mem_map] at hA; rcases hA with ⟨A₀, hA₀, rfl⟩
        simp only [SymExecEnv.renameLoanKey, hb, hbh, Bool.false_eq_true, ↓reduceIte]
        exact hret_u A₀ hA₀ k hk o r hko
      have hsr' : SlotResEraseCoherent ctx (slotRes.precomp (BackSlotKey.swapLoanKeepInner ℓ_new ℓ_old))
          L' U (· ∈ (Ω.substLoan ℓ_new ℓ_old).allLoans) := by
        refine hsr.precomp (BackSlotKey.swapLoanKeepInner ℓ_new ℓ_old) (fun ℓ hℓ => ?_)
          (fun k ℓ' hk => by cases k <;> simp [BackSlotKey.swapLoanKeepInner] at hk; exact ⟨_, rfl⟩)
        rcases dagComb_allLoans_substLoan ℓ_new ℓ_old Ω hfresh ℓ hℓ with ⟨rfl, hℓ_old⟩ | ⟨hne_n, hℓ_Ω, hstat⟩
        · exact ⟨ℓ_old, hℓ_old, by simp [BackSlotKey.swapLoanKeepInner], hL_new.symm⟩
        · have hne_o : ℓ ≠ ℓ_old := fun h => by obtain ⟨ty, hty⟩ := hstat h; rw [hnot_static] at hty; cases hty
          exact ⟨ℓ, hℓ_Ω, by simp [BackSlotKey.swapLoanKeepInner, hne_n, hne_o], (hL_ne ℓ hne_n).symm⟩
      isplitr
      · ipureintro; exact ⟨hwf_c', hwf_e' Ω hwf_e, hEnv, dagComb_projSlotTyCoherent_substLoan ℓ_new ℓ_old hcoh,
          dagComb_mutLoanSlotTyCoherent_substLoan ℓ_new ℓ_old hfresh hL_new hL_ne hmut,
          hsr', hfr', hio_full, hwire_u', hret_u'⟩
      dsimp only [SymState.substLoan]; rw [BigSepL.bigSepL_map]
      have hstep : ∀ A ∈ Ω.abs,
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs A.id) ⊢@{IProp GF}
            OwnAbsDagEntry env ctx bridge MSpecs L' Γ Γ_symB S γt
              (slotRes.precomp (BackSlotKey.swapLoanKeepInner ℓ_new ℓ_old)) U ectx
              (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old) edges (A.substLoan ℓ_new ℓ_old)
              (F_abs (A.substLoan ℓ_new ℓ_old).id) := fun A hA => by
        have hfrA : A.containsLoan ℓ_new = false := by
          cases hc : A.containsLoan ℓ_new
          · rfl
          · exact absurd (Or.inr (Or.inr (Or.inr ⟨A, hA, hc⟩))) hfresh
        have hkeep : ∀ xs : List (BackSlotKey × SymTy), (∀ p ∈ xs, ∀ ℓ', p.1 ≠ .loan ℓ') →
            xs = xs.map (fun (k, τ) => (BackSlotKey.swapLoanKeepInner ℓ_new ℓ_old k, τ)) := fun xs hxs => by
          conv => lhs; rw [← List.map_id (l := xs)]
          exact (List.map_congr_left fun ⟨k, τ⟩ hp => by cases k with | loan _ => exact absurd rfl (hxs _ hp _) | _ => rfl).symm
        have hwire_in : ectx.inWiresOf (A.substLoan ℓ_new ℓ_old).id = (ectx.inWiresOf A.id).map (fun (k, τ) => (BackSlotKey.swapLoanKeepInner ℓ_new ℓ_old k, τ)) := by
          rw [RegionAbs.substLoan_id]; apply hkeep; intro p hp ℓ' hk; simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp
          rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hk
        have hwire_out : ectx.outWiresOf (A.substLoan ℓ_new ℓ_old).id = (ectx.outWiresOf A.id).map (fun (k, τ) => (BackSlotKey.swapLoanKeepInner ℓ_new ℓ_old k, τ)) := by
          rw [RegionAbs.substLoan_id]; apply hkeep; intro p hp ℓ' hk; simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp
          rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hk
        have hret_eq : ectx.retiredWires (A.substLoan ℓ_new ℓ_old).id = (ectx.retiredWires A.id).map (BackSlotKey.swapLoanKeepInner ℓ_new ℓ_old) := by
          rw [RegionAbs.substLoan_id]; conv => lhs; rw [← List.map_id (l := ectx.retiredWires A.id)]
          exact (List.map_congr_left fun k hk => by rcases (hwf_c.2.2.2.1 A hA k hk).1 with ⟨o, r, rfl | rfl⟩ <;> rfl).symm
        let L_sw := fun ℓ => L (sw ℓ)
        have hL_sw : ∀ ℓ, L_sw (sw ℓ) = L ℓ := fun ℓ => by dsimp only [L_sw]; rw [hsw_invol]
        exact (dagComb_ownAbsDagEntry_swap (ectx := ectx) (ectx' := ectx)
          (env_exec := env_exec) (env' := env_exec.renameLoanKey liveLoans ℓ_new ℓ_old)
          (A := A) (A' := A.substLoan ℓ_new ℓ_old)
          (BackSlotKey.swapLoanKeepInner ℓ_new ℓ_old) (SlotValMap.swapLoanKeepInner ℓ_new ℓ_old)
          (fun _ _ _ _ => rfl)
          (fun k hk p c i heq => by cases k <;> simp [BackSlotKey.swapLoanKeepInner] at heq; rcases heq with ⟨rfl, rfl, rfl⟩; exact hk _ _ _ rfl)
          (SlotValMap.swapLoanKeepInner_apply ℓ_new ℓ_old) (BackSlotKey.swapLoanKeepInner_invol ℓ_new ℓ_old)
          (fun k τ m => SlotResEntry_swapLoanKeepInner ℓ_new ℓ_old hL_sw k τ m)
          rfl rfl (by simp [RegionAbs.substLoan])
          (dagComb_absKeys_substLoan ℓ_new ℓ_old A hfrA).2.1
          (dagComb_absKeys_substLoan ℓ_new ℓ_old A hfrA).2.2
          hwire_in hwire_out hret_eq rfl hwf_c.2.1 (fun _ _ _ => .rfl) (fun _ _ _ => .rfl)
          (Or.inr fun e he _ => (hwf_e e he).1)
          (by simp only [SymExecEnv.renameLoanKey, hb, hbh, Bool.false_eq_true, ↓reduceIte, RegionAbs.substLoan_id])).trans
          (OwnAbsDagEntry_congr_loan (hL_sw_eq_L' A hA).1 (hL_sw_eq_L' A hA).2).1
      iapply (dagComb_bigSepL_mono_mem hstep); iexact Hlist
    · have hbh : (env_exec.innerOrigin ℓ_old == ℓ_new) = false := beq_false_of_ne hhome
      refine (InterpAbsDag_mintFreshLoan liveLoans ℓ_new).trans ?_
      iintro ⟨%slotRes₀, %ectx₀, %hpost₀, Hdag₀⟩
      obtain ⟨hslot0_loan, hslot0_proj, hslot0_edge, _, _, sw₀, hsw0_inj, hsw0_io, hslot0_wire, hectx0_eq⟩ := hpost₀
      irevert Hdag₀; unfold InterpAbsDag; iintro ⟨%⟨hwf_c₀, hwf_e₀, hEnv₀, hcoh₀, hmut₀, hsr₀, hfr₀, hio₀, hwire_u₀, hret_u₀⟩, Hlist₀⟩
      let env₀ := env_exec.mintFreshLoan liveLoans ℓ_new
      let ectx' : EdgeResCtx ctx GF :=
        { ectx₀ with
          innerIn := fun id => (ectx₀.innerIn id).map fun (o, r, τ) => (sw o, r, τ)
          innerOut := fun id => (ectx₀.innerOut id).map fun (o, r, τ) => (sw o, r, τ)
          outerPipeIn := fun id => (ectx₀.outerPipeIn id).map fun (o, r, τ) => (sw o, r, τ)
          outerPipeOut := fun id => (ectx₀.outerPipeOut id).map fun (o, r, τ) => (sw o, r, τ)
          retiredWires := fun id => (ectx₀.retiredWires id).map (BackSlotKey.swapLoan ℓ_new ℓ_old) }
      have hren_eq : env_exec.renameLoanKey liveLoans ℓ_new ℓ_old =
          { env₀ with
            backs := fun id m => do let m' ← env₀.backs id (m.swapLoan ℓ_new ℓ_old); Pure.pure (m'.swapLoan ℓ_new ℓ_old)
            innerOrigin := fun ℓ => sw (env₀.innerOrigin (sw ℓ))
            usedOrigins := env₀.usedOrigins.map sw } := by
        simp [SymExecEnv.renameLoanKey, hb, hbh, env₀, sw]
      iexists slotRes₀.precomp (BackSlotKey.swapLoan ℓ_new ℓ_old), ectx', (fun o => sw (sw₀ o))
      isplitr
      · ipureintro; intro ren
        refine ⟨fun a b h => hsw0_inj (by dsimp only at h; rw [← hsw_invol (sw₀ a), ← hsw_invol (sw₀ b), h]),
          fun ℓ hne => by
            funext τ a; dsimp only [SlotResMap.precomp, ren, BackSlotKey.swapLoan]
            by_cases h0 : ℓ = ℓ_old
            · simp only [h0, beq_self_eq_true, ↓reduceIte]
              exact congrFun (congrFun (hslot0_loan ℓ_old) τ) a
            · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hne]
              exact congrFun (congrFun (hslot0_loan ℓ) τ) a,
          hslot0_proj, hslot0_edge,
          fun o r => ⟨by funext τ a; dsimp only [SlotResMap.precomp, BackSlotKey.swapLoan]; exact (congrArg (fun x => slotRes₀ (.loanInner x r) τ a) (hsw_invol (sw₀ o))).trans (congrFun (congrFun (hslot0_wire o r).1 τ) a),
            by funext τ a; dsimp only [SlotResMap.precomp, BackSlotKey.swapLoan]; exact (congrArg (fun x => slotRes₀ (.outerToPipe x r) τ a) (hsw_invol (sw₀ o))).trans (congrFun (congrFun (hslot0_wire o r).2 τ) a)⟩,
          fun x hx => by
            have hne_x : x ≠ ℓ_new := fun h => hfresh (h ▸ (mem_allLoans_iff_containsLoan Ω x).mp hx)
            have hsw_ren : sw (ren x) = x := by by_cases h0 : x = ℓ_old <;> simp [ren, sw, h0, hne_x]
            rw [hren_eq]; dsimp only; rw [hsw0_io x hx hne_x, hsw_ren],
          fun id => by
            dsimp only [ectx']; rw [(hectx0_eq id).1, (hectx0_eq id).2.1, (hectx0_eq id).2.2.1, (hectx0_eq id).2.2.2]
            simp [List.map_map, Function.comp_def]⟩
      have hwf_c' : EdgeResCtxWF (Ω.substLoan ℓ_new ℓ_old) ectx' :=
        dagComb_edgeResCtxWF_swap (ectx := ectx₀) (ectx' := ectx')
          (BackSlotKey.swapLoan ℓ_new ℓ_old) (BackSlotKey.swapLoan_invol ℓ_new ℓ_old)
          ⟨RegionAbs.substLoan ℓ_new ℓ_old, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
          (fun _ => rfl) rfl
          (fun _ _ => by dsimp only [EdgeResCtx.inWiresOf, ectx']; simp only [List.map_append, List.map_map]; rfl)
          (fun _ _ => by dsimp only [EdgeResCtx.outWiresOf, ectx']; simp only [List.map_append, List.map_map]; rfl)
          (fun _ _ => rfl)
          (fun k hk => by rcases hk with ⟨o, r, rfl | rfl⟩ <;> exact ⟨sw o, r, by simp [BackSlotKey.swapLoan, sw]⟩)
          (fun aid hc => by
            simp only [EdgeResCtx.isClearedAt, ectx']
            exact ⟨hc.1, by simp [hc.2.1], by simp [hc.2.2.1], by simp [hc.2.2.2.1], by simp [hc.2.2.2.2.1], by simp [hc.2.2.2.2.2]⟩)
          hwf_c₀
      have hfr' : ∀ aid, (Ω.substLoan ℓ_new ℓ_old).AbsIdFresh aid →
          (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old).backs aid = fun _ => pure (SlotValMap.empty ctx) := by
        intro aid haid
        have haid₀ : Ω.AbsIdFresh aid := fun ⟨A, hA, hid⟩ => haid ⟨A.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨A, hA, rfl⟩, hid⟩
        rw [hren_eq]; funext m; dsimp only; rw [hfr₀ aid haid₀]; simp only [pure_bind]
        congr 1; funext k; cases k <;> rfl
      have hio_full : ∀ ℓ ∈ (Ω.substLoan ℓ_new ℓ_old).allLoans,
          (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old).innerOrigin ℓ ∈
            (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old).usedOrigins := fun ℓ hℓ => by
        rw [hren_eq]; dsimp only
        rcases dagComb_allLoans_substLoan ℓ_new ℓ_old Ω hfresh ℓ hℓ with ⟨h_eq, hℓ_old⟩ | ⟨hne_n, hℓ_Ω, hstat⟩
        · have hsw_n : sw ℓ_new = ℓ_old := by simp [sw]
          rw [h_eq, hsw_n]; exact List.mem_map_of_mem (hio₀ ℓ_old hℓ_old)
        · by_cases h0 : ℓ = ℓ_old
          · subst ℓ
            have hsw_o : sw ℓ_old = ℓ_new := by simp [sw]
            rw [hsw_o]
            have hio_n : env₀.innerOrigin ℓ_new ∈ env₀.usedOrigins := by
              dsimp only [env₀, SymExecEnv.mintFreshLoan]
              cases h1 : (env_exec.innerOrigin ℓ_new != ℓ_new) <;>
                cases h2 : env_exec.usedOrigins.contains ℓ_new <;>
                cases h3 : liveLoans.any (fun x => env_exec.innerOrigin x == ℓ_new)
              · have heq : env_exec.innerOrigin ℓ_new = ℓ_new := by simpa [bne_iff_ne] using h1
                simp [heq]
              all_goals simp
            exact List.mem_map_of_mem hio_n
          · have hsw_ℓ : sw ℓ = ℓ := by simp [sw, hne_n, h0]
            rw [hsw_ℓ]; exact List.mem_map_of_mem (hio₀ ℓ hℓ_Ω)
      have hwire_u' : ∀ A ∈ (Ω.substLoan ℓ_new ℓ_old).abs, ∀ o r τ,
          (o, r, τ) ∈ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id →
          o ∈ (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old).usedOrigins := fun A hA o r τ hm => by
        simp only [SymState.substLoan, List.mem_map] at hA; rcases hA with ⟨A₀, hA₀, rfl⟩
        dsimp only [ectx'] at hm; simp only [RegionAbs.substLoan_id, ← List.map_append, List.mem_map] at hm
        rcases hm with ⟨⟨o₀, r₀, τ₀⟩, hm₀, heq⟩; cases heq
        rw [hren_eq]; exact List.mem_map_of_mem (hwire_u₀ A₀ hA₀ o₀ r₀ τ₀ hm₀)
      have hret_u' : ∀ A ∈ (Ω.substLoan ℓ_new ℓ_old).abs, ∀ k ∈ ectx'.retiredWires A.id, ∀ o r,
          (k = .loanInner o r ∨ k = .outerToPipe o r) →
          o ∈ (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old).usedOrigins := fun A hA k hk o r hko => by
        simp only [SymState.substLoan, List.mem_map] at hA; rcases hA with ⟨A₀, hA₀, rfl⟩
        dsimp only [ectx'] at hk; rw [RegionAbs.substLoan_id, List.mem_map] at hk
        rcases hk with ⟨k₀, hk₀, rfl⟩
        rw [hren_eq]; rcases hko with h1 | h2
        · cases k₀ with | loanInner o₀ r₀ => dsimp only [BackSlotKey.swapLoan] at h1; cases h1; exact List.mem_map_of_mem (hret_u₀ A₀ hA₀ _ hk₀ _ _ (Or.inl rfl)) | _ => simp [BackSlotKey.swapLoan] at h1
        · cases k₀ with | outerToPipe o₀ r₀ => dsimp only [BackSlotKey.swapLoan] at h2; cases h2; exact List.mem_map_of_mem (hret_u₀ A₀ hA₀ _ hk₀ _ _ (Or.inr rfl)) | _ => simp [BackSlotKey.swapLoan] at h2
      have hsr' : SlotResEraseCoherent ctx (slotRes₀.precomp (BackSlotKey.swapLoan ℓ_new ℓ_old))
          L' U (· ∈ (Ω.substLoan ℓ_new ℓ_old).allLoans) := by
        refine hsr₀.precomp (BackSlotKey.swapLoan ℓ_new ℓ_old) (fun ℓ hℓ => ?_)
          (fun k ℓ' hk => by cases k <;> simp [BackSlotKey.swapLoan] at hk; exact ⟨_, rfl⟩)
        rcases dagComb_allLoans_substLoan ℓ_new ℓ_old Ω hfresh ℓ hℓ with ⟨rfl, hℓ_old⟩ | ⟨hne_n, hℓ_Ω, hstat⟩
        · exact ⟨ℓ_old, hℓ_old, by simp [BackSlotKey.swapLoan], hL_new.symm⟩
        · have hne_o : ℓ ≠ ℓ_old := fun h => by obtain ⟨ty, hty⟩ := hstat h; rw [hnot_static] at hty; cases hty
          exact ⟨ℓ, hℓ_Ω, by simp [BackSlotKey.swapLoan, hne_n, hne_o], (hL_ne ℓ hne_n).symm⟩
      isplitr
      · ipureintro; exact ⟨hwf_c', hwf_e' Ω hwf_e₀, hEnv₀, dagComb_projSlotTyCoherent_substLoan ℓ_new ℓ_old hcoh₀,
          dagComb_mutLoanSlotTyCoherent_substLoan ℓ_new ℓ_old hfresh hL_new hL_ne hmut₀,
          hsr', hfr', hio_full, hwire_u', hret_u'⟩
      dsimp only [SymState.substLoan]; rw [BigSepL.bigSepL_map]
      have hstep : ∀ A ∈ Ω.abs,
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₀ U ectx₀ env₀ edges A (F_abs A.id) ⊢@{IProp GF}
            OwnAbsDagEntry env ctx bridge MSpecs L' Γ Γ_symB S γt
              (slotRes₀.precomp (BackSlotKey.swapLoan ℓ_new ℓ_old)) U ectx'
              (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old) edges (A.substLoan ℓ_new ℓ_old)
              (F_abs (A.substLoan ℓ_new ℓ_old).id) := fun A hA => by
        have hfrA : A.containsLoan ℓ_new = false := by
          cases hc : A.containsLoan ℓ_new with | false => rfl | true => exact absurd (Or.inr (Or.inr (Or.inr ⟨A, hA, hc⟩))) hfresh
        let L_sw := fun ℓ => L (sw ℓ)
        have hL_sw : ∀ ℓ, L_sw (sw ℓ) = L ℓ := fun ℓ => by dsimp only [L_sw]; rw [hsw_invol]
        exact (dagComb_ownAbsDagEntry_swap (ectx := ectx₀) (ectx' := ectx')
          (env_exec := env₀) (env' := env_exec.renameLoanKey liveLoans ℓ_new ℓ_old)
          (A := A) (A' := A.substLoan ℓ_new ℓ_old)
          (BackSlotKey.swapLoan ℓ_new ℓ_old) (SlotValMap.swapLoan ℓ_new ℓ_old)
          (fun _ _ _ _ => rfl)
          (fun k hk p c i heq => by cases k <;> simp [BackSlotKey.swapLoan] at heq; rcases heq with ⟨rfl, rfl, rfl⟩; exact hk _ _ _ rfl)
          (SlotValMap.swapLoan_apply ℓ_new ℓ_old) (BackSlotKey.swapLoan_invol ℓ_new ℓ_old)
          (fun k τ m => SlotResEntry_swapLoan ℓ_new ℓ_old hL_sw k τ m)
          rfl rfl (by simp [RegionAbs.substLoan])
          (dagComb_absKeys_substLoan ℓ_new ℓ_old A hfrA).1.1
          (dagComb_absKeys_substLoan ℓ_new ℓ_old A hfrA).1.2
          (by dsimp only [EdgeResCtx.inWiresOf, ectx']; simp only [List.map_append, List.map_map, RegionAbs.substLoan_id]; rfl)
          (by dsimp only [EdgeResCtx.outWiresOf, ectx']; simp only [List.map_append, List.map_map, RegionAbs.substLoan_id]; rfl)
          (by dsimp only [ectx']; rw [RegionAbs.substLoan_id]) rfl hwf_c₀.2.1 (fun _ _ _ => .rfl) (fun _ _ _ => .rfl)
          (Or.inr fun e he _ => (hwf_e₀ e he).1)
          (by rw [hren_eq, RegionAbs.substLoan_id])).trans
          (OwnAbsDagEntry_congr_loan (hL_sw_eq_L' A hA).1 (hL_sw_eq_L' A hA).2).1
      iapply (dagComb_bigSepL_mono_mem hstep); iexact Hlist₀

/-- Rename symbolic projector `σ_old ↦ σ_new` across `InterpAbsDag` via
    `slotRes.precomp (BackSlotKey.swapSym σ_new σ_old)`. -/
theorem InterpAbsDag_renameSymBKey {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx} (σ_new σ_old : SymId)
    (hfresh : Ω.SymFresh σ_new) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt
        (slotRes.precomp (BackSlotKey.swapSym σ_new σ_old)) U ectx edges F_abs
        (Ω.substSymB σ_new σ_old) (env_exec.renameSymBKey σ_new σ_old) := by
  by_cases hself : σ_new = σ_old
  · subst hself
    have hpre : slotRes.precomp (BackSlotKey.swapSym σ_new σ_new) = slotRes := by
      funext k τ a; cases k with | proj σ r => by_cases h : σ = σ_new <;> simp [SlotResMap.precomp, BackSlotKey.swapSym, h] | _ => rfl
    have henv : env_exec.renameSymBKey σ_new σ_new = env_exec := by simp [SymExecEnv.renameSymBKey]
    have hΩ : Ω.substSymB σ_new σ_new = { Ω with
        locals := Ω.locals.map (fun _ slot => slot.substSymB σ_new σ_new)
        anons := Ω.anons.map (fun _ val => val.substSymB σ_new σ_new) } := by
      rcases Ω with ⟨locs, anons, stats, abs⟩; simp only [SymState.substSymB, SymState.mk.injEq, _root_.true_and]
      simpa using List.map_congr_left fun A _ => dagComb_substSymB_self_abs σ_new A
    rw [hpre, henv]; unfold InterpAbsDag
    iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
    have hcoh' := dagComb_projSlotTyCoherent_substSymB σ_new σ_new hfresh hcoh
    have hmut' := dagComb_mutLoanSlotTyCoherent_substSymB σ_new σ_new hmut
    have hloans' : ∀ ℓ ∈ (Ω.substSymB σ_new σ_new).allLoans, ℓ ∈ Ω.allLoans := dagComb_allLoans_substSymB σ_new σ_new Ω
    rw [hΩ] at hcoh' hmut' hloans' ⊢
    isplitr
    · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh', hmut', SlotResEraseCoherent.mono_active hloans' hsr, hfr, fun ℓ hℓ => hio ℓ (hloans' ℓ hℓ), hwire_u, hret_u⟩
    · iexact Hlist
  · have hb : (σ_new == σ_old) = false := beq_false_of_ne hself
    unfold InterpAbsDag
    iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
    have hret_map : ∀ A ∈ Ω.abs, (ectx.retiredWires A.id).map (BackSlotKey.swapSym σ_new σ_old) = ectx.retiredWires A.id :=
      fun A hA => by
        conv => rhs; rw [← List.map_id (l := ectx.retiredWires A.id)]
        exact List.map_congr_left fun k hk => by
          rcases (hwf_c.2.2.2.1 A hA k hk).1 with ⟨o, r, rfl | rfl⟩ <;> rfl
    have hwf_c' : EdgeResCtxWF (Ω.substSymB σ_new σ_old) ectx :=
      dagComb_edgeResCtxWF_swap (ectx := ectx) (ectx' := ectx)
        (BackSlotKey.swapSym σ_new σ_old) (BackSlotKey.swapSym_invol σ_new σ_old)
        ⟨RegionAbs.substSymB σ_new σ_old, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
        (fun _ => rfl) rfl
        (fun A _ => by
          conv => lhs; rw [← List.map_id (l := ectx.inWiresOf A.id)]
          exact (List.map_congr_left fun p hp => by
            simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp
            rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> rfl).symm)
        (fun A _ => by
          conv => lhs; rw [← List.map_id (l := ectx.outWiresOf A.id)]
          exact (List.map_congr_left fun p hp => by
            simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp
            rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> rfl).symm)
        (fun A hA => (hret_map A hA).symm)
        (fun k hk => by rcases hk with ⟨o, r, rfl | rfl⟩ <;> exact ⟨o, r, by simp [BackSlotKey.swapSym]⟩)
        (fun _ h => h) hwf_c
    have hwf_e' : HandoffEdgesWF (Ω.substSymB σ_new σ_old) edges := fun e he => by
      obtain ⟨hs, ⟨P, hP, hp⟩, ⟨C, hC, hc, hmem⟩⟩ := hwf_e e he
      exact ⟨hs, ⟨P.substSymB σ_new σ_old, List.mem_map.mpr ⟨P, hP, rfl⟩, hp⟩,
        ⟨C.substSymB σ_new σ_old, List.mem_map.mpr ⟨C, hC, rfl⟩, hc, hmem⟩⟩
    have hfr' : ∀ aid, (Ω.substSymB σ_new σ_old).AbsIdFresh aid →
        (env_exec.renameSymBKey σ_new σ_old).backs aid = fun _ => pure (SlotValMap.empty ctx) := by
      intro aid haid
      have haid₀ : Ω.AbsIdFresh aid := fun ⟨A, hA, hid⟩ => haid ⟨A.substSymB σ_new σ_old, List.mem_map.mpr ⟨A, hA, rfl⟩, hid⟩
      simp only [SymExecEnv.renameSymBKey, hb, Bool.false_eq_true, ↓reduceIte]
      funext m; rw [hfr aid haid₀]; simp only [pure_bind]; congr 1; funext k
      rw [SlotValMap.swapSym_apply]; rfl
    have hio' : ∀ ℓ ∈ (Ω.substSymB σ_new σ_old).allLoans,
        (env_exec.renameSymBKey σ_new σ_old).innerOrigin ℓ ∈ (env_exec.renameSymBKey σ_new σ_old).usedOrigins :=
      fun ℓ hℓ => by simp only [SymExecEnv.renameSymBKey, hb, Bool.false_eq_true, ↓reduceIte]; exact hio ℓ (dagComb_allLoans_substSymB σ_new σ_old Ω ℓ hℓ)
    have hwire_u' : ∀ A ∈ (Ω.substSymB σ_new σ_old).abs, ∀ o r τ,
        (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id →
        o ∈ (env_exec.renameSymBKey σ_new σ_old).usedOrigins := fun A hA o r τ hm => by
      simp only [SymState.substSymB, List.mem_map] at hA; rcases hA with ⟨A₀, hA₀, rfl⟩
      simp only [SymExecEnv.renameSymBKey, hb, Bool.false_eq_true, ↓reduceIte]; exact hwire_u A₀ hA₀ o r τ hm
    have hret_u' : ∀ A ∈ (Ω.substSymB σ_new σ_old).abs, ∀ k ∈ ectx.retiredWires A.id, ∀ o r,
        (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ (env_exec.renameSymBKey σ_new σ_old).usedOrigins := fun A hA k hk o r hko => by
      simp only [SymState.substSymB, List.mem_map] at hA; rcases hA with ⟨A₀, hA₀, rfl⟩
      simp only [SymExecEnv.renameSymBKey, hb, Bool.false_eq_true, ↓reduceIte]; exact hret_u A₀ hA₀ k hk o r hko
    have hsr' : SlotResEraseCoherent ctx (slotRes.precomp (BackSlotKey.swapSym σ_new σ_old))
        L U (· ∈ (Ω.substSymB σ_new σ_old).allLoans) :=
      hsr.precomp _ (fun ℓ hℓ => ⟨ℓ, dagComb_allLoans_substSymB σ_new σ_old Ω ℓ hℓ, rfl, rfl⟩)
        (fun k ℓ' hk => by cases k <;> simp [BackSlotKey.swapSym] at hk; exact ⟨_, rfl⟩)
    isplitr; · ipureintro; exact ⟨hwf_c', hwf_e', hEnv, dagComb_projSlotTyCoherent_substSymB σ_new σ_old hfresh hcoh,
        dagComb_mutLoanSlotTyCoherent_substSymB σ_new σ_old hmut, hsr', hfr', hio', hwire_u', hret_u'⟩
    dsimp only [SymState.substSymB]; rw [BigSepL.bigSepL_map]
    have hstep : ∀ A ∈ Ω.abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs A.id) ⊢@{IProp GF}
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt (slotRes.precomp (BackSlotKey.swapSym σ_new σ_old))
            U ectx (env_exec.renameSymBKey σ_new σ_old) edges (A.substSymB σ_new σ_old)
            (F_abs (A.substSymB σ_new σ_old).id) := fun A hA => by
      have hfrA : A.containsSym σ_new = false := by
        cases hc : A.containsSym σ_new
        · rfl
        · exact absurd (Or.inr (Or.inr ⟨A, hA, hc⟩)) hfresh
      have ⟨hin_k, hout_k⟩ := dagComb_absKeys_substSymB σ_new σ_old A hfrA
      exact dagComb_ownAbsDagEntry_swap (env_exec := env_exec) (env' := env_exec.renameSymBKey σ_new σ_old)
        (A := A) (A' := A.substSymB σ_new σ_old)
        (BackSlotKey.swapSym σ_new σ_old) (SlotValMap.swapSym σ_new σ_old)
        (fun _ _ _ _ => rfl)
        (fun k hk p c i heq => by cases k <;> simp [BackSlotKey.swapSym] at heq; rcases heq with ⟨rfl, rfl, rfl⟩; exact hk _ _ _ rfl)
        (SlotValMap.swapSym_apply σ_new σ_old) (BackSlotKey.swapSym_invol σ_new σ_old)
        (fun k τ m => SlotResEntry_swapSym σ_new σ_old k τ m) rfl rfl (by simp [RegionAbs.substSymB]) hin_k hout_k
        (by rw [RegionAbs.substSymB_id]; conv => lhs; rw [← List.map_id (l := ectx.inWiresOf A.id)]
            exact (List.map_congr_left fun p hp => by
              simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp
              rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> rfl).symm)
        (by rw [RegionAbs.substSymB_id]; conv => lhs; rw [← List.map_id (l := ectx.outWiresOf A.id)]
            exact (List.map_congr_left fun p hp => by
              simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp
              rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> rfl).symm)
        (by rw [RegionAbs.substSymB_id]; exact (hret_map A hA).symm)
        rfl hwf_c.2.1 (fun _ _ _ => .rfl) (fun _ _ _ => .rfl)
        (Or.inr fun e he _ => (hwf_e e he).1)
        (by simp only [SymExecEnv.renameSymBKey, hb, Bool.false_eq_true, ↓reduceIte, RegionAbs.substSymB_id])
    iapply (dagComb_bigSepL_mono_mem hstep); iexact Hlist

/-- Update `env_exec.innerOrigin` via `env_exec.aliasInnerLoan ℓ_new ℓ₀` (`reborrowMut{Bor,Loan}Abs`),
    requiring zero `ectx.innerIn`/`ectx.innerOut` disjointness assumptions (`[P1-5]`) and leaving
    every `OwnAbsDagEntry` completely untouched via `OwnAbsDagEntry_congr_back`. -/
theorem InterpAbsDag_aliasInnerLoan {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx} (ℓ_new ℓ₀ : LLBC.Loan) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω
        (env_exec.aliasInnerLoan ℓ_new ℓ₀) := by
  unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
  isplitr
  · ipureintro
    refine ⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, fun ℓ hℓ => ?_,
      fun A hA o r τ hm => .tail _ (hwire_u A hA o r τ hm),
      fun A hA k hk o r hko => .tail _ (hret_u A hA k hk o r hko)⟩
    dsimp only [SymExecEnv.aliasInnerLoan]
    by_cases h : ℓ = ℓ_new
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact .head _
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]; exact .tail _ (hio ℓ hℓ)
  · have hstep : ∀ A ∈ Ω.abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs A.id) ⊢@{IProp GF}
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx
            (env_exec.aliasInnerLoan ℓ_new ℓ₀) edges A (F_abs A.id) := fun _ _ =>
      OwnAbsDagEntry_congr_back (ectx := ectx) rfl
    iapply (dagComb_bigSepL_mono_mem hstep); iexact Hlist

end RenameAndAlias

/-! ## Section 4: Silent Kernel Sanity Canaries -/

section SilentCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
  (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
  (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
  (U : LLBC.Loan → Option Nat) (ectx : EdgeResCtx ctx GF) (edges : List (HandoffEdge ctx GF))

private example (env_exec : SymExecEnv ctx) (A : RegionAbs) (fs : List AbsEntryFrac)
    (hlen : A.entries.length = fs.length) (hnoOut : absOutKeys A = [])
    (hwo : ectx.outWiresOf A.id = []) (hcons : ∀ cid ∈ ectx.consumers A.id, ∀ m, ⊢@{IProp GF} ectx.edgeRes A.id cid m)
    (hexOut : edgesExtraOut edges A.id = []) (hback : env_exec.backs A.id = fun _ => pure (SlotValMap.empty ctx)) :
    ⊢@{IProp GF} OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs :=
  OwnAbsDagEntry_empty env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx env_exec edges A fs hlen hnoOut hwo hcons hexOut hback

private example (F_abs : AbsId → List AbsEntryFrac) (Ω : SymState) (env_exec : SymExecEnv ctx)
    (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ∃ (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF),
        InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' edges F_abs Ω
          (env_exec.mintFreshLoan liveLoans ℓ_fresh) :=
  (InterpAbsDag_mintFreshLoan liveLoans ℓ_fresh).trans (by
    iintro ⟨%sr, %ec, %_, H⟩; iexists sr, ec; iexact H)

private example (L' : LLBC.Loan → LLBC.Loan) (F_abs : AbsId → List AbsEntryFrac) (Ω : SymState)
    (env_exec : SymExecEnv ctx) (liveLoans : List LLBC.Loan) (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new) (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hnot_static : Ω.getStaticLoan? ℓ_old = none) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ∃ (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF), InterpAbsDag env ctx bridge MSpecs L' Γ Γ_symB S γt
        slotRes' U ectx' edges F_abs (Ω.substLoan ℓ_new ℓ_old) (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old) :=
  (InterpAbsDag_renameLoanKey liveLoans ℓ_new ℓ_old hfresh hL_new hL_ne hnot_static).trans (by
    iintro ⟨%sr, %ec, %_, %_, H⟩; iexists sr, ec; iexact H)

private example (F_abs : AbsId → List AbsEntryFrac) (Ω : SymState) (env_exec : SymExecEnv ctx)
    (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt (slotRes.precomp (BackSlotKey.swapSym σ_new σ_old))
        U ectx edges F_abs (Ω.substSymB σ_new σ_old) (env_exec.renameSymBKey σ_new σ_old) :=
  InterpAbsDag_renameSymBKey σ_new σ_old hfresh

private example (F_abs : AbsId → List AbsEntryFrac) (Ω : SymState) (env_exec : SymExecEnv ctx)
    (ℓ_new ℓ₀ : LLBC.Loan) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω (env_exec.aliasInnerLoan ℓ_new ℓ₀) :=
  InterpAbsDag_aliasInnerLoan ℓ_new ℓ₀

end SilentCanaries

end Aeneas.IrisWP

