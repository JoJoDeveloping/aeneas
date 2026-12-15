/-
  Wave-3C Flat Function Call Return Injection (`Aeneas.IrisWP.StmtSoundCallFlatRet`, Milestone `M62` Part 2b, Phase 2).

  Implements Stage 6 (`projOutputDag_bind_ownCallRet`) building on `StmtSoundCallFlatEvacPre`:
  - `CallRetMutMatch`, `CallStage6FreshInv`,
  - `projOutputDag_bind_step`, `projOutputDag_bind_list_step`, & `projOutputDag_bind_ownCallRet`
    (materializing `CallRetPlaceWand`, `PendingRetAbsShr`, and `CallRetMutMatch`, using
     5-arg `ShrLoanPinEntry.hi ... (some b_ret.q)` and updating `vals_symB` via `syncAndInsert`).
-/
import Proofs.Aeneas.IrisWP.StmtSoundCallFlatEvacPre

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open _root_.MiniRust.LLBC.Reg
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 3c: Stage 6 (`projOutputDag_bind_ownCallRet`) -/

section Stage6CallRet

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Pure positional compatibility tying `A_out` `.loanMut` slot keys to popped `MutPlaceBind`s
    and `CallRetPlaceBridge` (`Stage 6 → Stage 7`). -/
def CallRetMutMatch (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (p : BackSlotKey × SymTy) (b : MutPlaceBind T GF Eff pc) : Prop :=
  ∃ ℓ : LLBC.Loan, p.1 = .loan ℓ ∧ L ℓ = b.loan ∧
    b.innerTy.eraseSlotTy = p.2.eraseSlotTy ∧
    b.innerTy.hasBorrows = false ∧ p.2.hasBorrows = false ∧ b.place.aligned = true ∧
    isUnsizedTarget env p.2 = false ∧
    (∀ e_sl, ovsStripPatternsCore p.2 ≠ .slice e_sl) ∧
    env.resolve? p.2 = some b.H_in

/-- Bundled Stage-6 invariants tracking allocated physical loans `usedPhys`, Phase-2 `Γ_symB` /
    `vals_symB` / `callShrBag` / `dynStatRes` coherence, and `ledSnaps` / `extShrRetired` freshness. -/
structure CallStage6FreshInv {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    {γt : LLBCThreadId} (sc : CharonStateCtx T GF Eff pc krate fd) (Ω : SymState)
    {env : SymExecEnv sc.ctx} (wc : CharonStateWitCore sc γt Ω env) (usedPhys : List LLBC.Loan) : Prop where
  hL_used   : ∀ ℓ ∈ Ω.allLoans, wc.L ℓ ∈ usedPhys
  hret_used : ∀ r ∈ wc.extShrRetired, r.2.1 ∈ usedPhys
  hbag_used : (∀ w ∈ wc.callShrBag.wands,
      (∀ p ∈ w.retLoans, wc.L p.1 ∈ usedPhys) ∧
      (∀ p ∈ w.retCollected, wc.L p.1 ∈ usedPhys) ∧
      (∀ p ∈ w.parkedIn, wc.L p.ℓ_in ∈ usedPhys)) ∧
    (∀ r ∈ wc.callShrBag.relays, r.ℓ_phys ∈ usedPhys)
  hdyn_old  : ∀ p e, ⟨p, e⟩ ∈ wc.dynStatRes.entries → p.1 ∈ Ω.allLoans
  hsb_old   : ∀ σ entry, (σ ∈ Ω.allSyms ∨ σ ∈ wc.complSyms) → wc.Γ_symB.get? σ = some entry →
    ∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) →
      ℓ ∈ Ω.allLoans ∧ wc.L ℓ ∈ usedPhys
  hled_old  : ∀ sn ∈ wc.ledSnaps, ∀ ℓ,
    (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) →
    ℓ ∈ Ω.allLoans ∧ wc.L ℓ ∈ usedPhys

private theorem call_retPlaceWand_congr {sc : CharonStateCtx T GF Eff pc krate fd}
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {S₁ S₂ : ShrLoanPin T GF Eff pc} (Γ_symB : SymBValEnv) (γt : LLBCThreadId)
    (F_ret : BorShrFracMap) (v_ret : SymVal) (τ : SymTy) (rv : MrValue) (ty_ret : _root_.MiniRust.Ty)
    (hL : ∀ ℓ, v_ret.containsLoan ℓ = true → L₂ ℓ = L₁ ℓ)
    (hΓ : ∀ σ, v_ret.containsSym σ = true → Γ₂.get? σ = Γ₁.get? σ)
    (hS : ∀ ℓ, (v_ret.containsLoanShr ℓ = true ∨ v_ret.containsBorrowShrRes ℓ = true) →
      S₂.get? (L₂ ℓ) = S₁.get? (L₁ ℓ))
    (hS_ret : ∀ ℓ ∈ callRetShrLoans v_ret, L₂ ℓ = L₁ ℓ ∧ S₂.get? (L₁ ℓ) = S₁.get? (L₁ ℓ))
    (hno_symB : v_ret.hasNoSymB = true) :
    CallRetPlaceWand sc.env sc.ctx L₁ Γ₁ Γ_symB S₁ γt F_ret v_ret τ rv ty_ret ⊢@{IProp GF}
      CallRetPlaceWand sc.env sc.ctx L₂ Γ₂ Γ_symB S₂ γt F_ret v_ret τ rv ty_ret := by
  unfold CallRetPlaceWand
  iintro Hw %p_dest %destApp %hres #Hinb Hpts Htoks
  ihave Hw1 := Hw $$ %p_dest %destApp %hres Hinb Hpts
  irevert Htoks Hw1
  conv => rhs; change iprop(([∗list] ℓ ∈ callRetShrLoans v_ret, match S₂.get? (L₂ ℓ) with | some pin => pin.tokOf γt 1 (L₂ ℓ) | none => iprop(⌜False⌝)) -∗
    (([∗list] ℓ ∈ callRetShrLoans v_ret, match S₁.get? (L₁ ℓ) with | some pin => pin.tokOf γt 1 (L₁ ℓ) | none => iprop(⌜False⌝)) ={⊤}=∗
      ∃ v_llbc : LLBCVal, OwnValAppPlace sc.env L₁ Γ₁ Γ_symB S₁ γt F_ret p_dest v_ret τ destApp v_llbc) ={⊤}=∗
    ∃ v_llbc : LLBCVal, OwnValAppPlace sc.env L₂ Γ₂ Γ_symB S₂ γt F_ret p_dest v_ret τ destApp v_llbc)
  iintro Htoks Hw1
  have htok_ent :
      ([∗list] ℓ ∈ callRetShrLoans v_ret, match S₂.get? (L₂ ℓ) with | some pin => pin.tokOf γt 1 (L₂ ℓ) | none => iprop(⌜False⌝)) ⊢@{IProp GF}
      ([∗list] ℓ ∈ callRetShrLoans v_ret, match S₁.get? (L₁ ℓ) with | some pin => pin.tokOf γt 1 (L₁ ℓ) | none => iprop(⌜False⌝)) :=
    BigSepL.bigSepL_mono fun {_} {ℓ} hℓ => by
      have ⟨hl, hs⟩ := hS_ret ℓ (List.mem_of_getElem? hℓ); rw [hl, hs]
  ihave Htoks1 : ([∗list] ℓ ∈ callRetShrLoans v_ret, match S₁.get? (L₁ ℓ) with | some pin => pin.tokOf γt 1 (L₁ ℓ) | none => iprop(⌜False⌝)) $$ [Htoks]
  · iapply htok_ent; iexact Htoks
  imod Hw1 $$ Htoks1 with ⟨%v_llbc, Hpl⟩
  imodintro; iexists v_llbc
  unfold OwnValAppPlace
  icases Hpl with ⟨Hfrac, Hown⟩
  isplitl [Hfrac]
  · iapply (OwnValLoanFrac_congr_ctx sc.env γt (fun ℓ hl => (hL ℓ hl).symm)
      (fun σ hs => (hΓ σ hs).symm) (fun _ _ => rfl)
      (fun σ _ hs =>
        have hfalse : ∀ (v : SymVal), v.hasNoSymB = true → v.containsSymB σ = true → False := by
          intro v hno' hs'
          induction v using SymVal.ind with
          | symB => simp [SymVal.hasNoSymB] at hno'
          | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
            exact ih (by simpa [SymVal.hasNoSymB] using hno') (by simpa [SymVal.containsSymB] using hs')
          | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
            rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hno'
            have hno : ∀ u ∈ fs, u.hasNoSymB = true := fun u hu => by
              have h := hno' ⟨u, hu⟩ (List.mem_attach _ _); simpa using h
            simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hs'
            rcases hs' with ⟨f, hf, hcf⟩; exact ih f hf (hno f hf) hcf
          | _ => simp [SymVal.containsSymB] at hs'
        False.elim (hfalse v_ret hno_symB hs))
      (fun ℓ hlr => by rw [← hS ℓ hlr]) (fun _ _ => rfl)).1
    iexact Hfrac
  · iexact Hown

private theorem call_popCallShrBind_eq_none_or_some {T : Type} [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (cur : CallBindCursor T GF Eff pc) (ρ : RegionVar) :
    (cur.shrBinds ρ = [] ∧ popCallShrBind cur ρ = (none, cur)) ∨
    (∃ b rest, cur.shrBinds ρ = b :: rest ∧
      popCallShrBind cur ρ = (some b, { cur with shrBinds := fun r => if r == ρ then rest else cur.shrBinds r })) := by
  dsimp only [popCallShrBind]
  cases hs : cur.shrBinds ρ with
  | nil => left; exact ⟨rfl, rfl⟩
  | cons b rest => right; exact ⟨b, rest, rfl, rfl⟩

private theorem call_popCallMutBind_eq_none_or_some {T : Type} [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (cur : CallBindCursor T GF Eff pc) (ρ : RegionVar) :
    (cur.mutBinds ρ = [] ∧ popCallMutBind false cur ρ = (none, cur)) ∨
    (∃ b rest, cur.mutBinds ρ = b :: rest ∧
      popCallMutBind false cur ρ = (some b, { cur with mutBinds := fun r => if r == ρ then rest else cur.mutBinds r })) := by
  dsimp only [popCallMutBind]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hm : cur.mutBinds ρ with
  | nil => left; exact ⟨rfl, rfl⟩
  | cons b rest => right; exact ⟨b, rest, rfl, rfl⟩

private theorem call_ownCallValListCore_nil_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (as_ret : List (Σ t : SymTy, ctx.carrier t))
    (mrs : List (MrValue × _root_.MiniRust.Ty)) (cur : CallBindCursor T GF Eff pc) :
    ownCallValListCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false [] as_ret mrs cur ⊢@{IProp GF}
      ⌜as_ret = [] ∧ mrs = []⌝ := by
  cases as_ret <;> cases mrs
  · iintro _; ipureintro; exact ⟨rfl, rfl⟩
  · rw [ownCallValListCore.eq_def]; iintro %hf; cases hf
  · rw [ownCallValListCore.eq_def]; iintro %hf; cases hf
  · rw [ownCallValListCore.eq_def]; iintro %hf; cases hf

private theorem call_ownBorrowFree_list_to_ownCallValListCore
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) :
    ∀ (τs : List SymTy) (as_l1 : List (Σ t : SymTy, ctx.carrier t))
      (mrs : List (MrValue × _root_.MiniRust.Ty)) (cur : CallBindCursor T GF Eff pc),
      (∀ t ∈ τs, t.hasBorrows = false) → (as_l1.map Sigma.fst = τs) → as_l1.length = mrs.length →
      ([∗list] p ∈ as_l1.zip mrs, OwnBorrowFreeArg env ctx bridge γt p.1.1 p.1.2 p.2.1 p.2.2) ⊢@{IProp GF}
        ⌜popCallValListBindsVal ctx OpaqueBorrowAdtSpec.empty γt false τs as_l1 cur = (true, cur)⌝ ∗
        ownCallValListCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false τs as_l1 mrs cur := by
  intro τs; induction τs with
  | nil =>
    intro as_l1 mrs cur _ hf hlen
    cases as_l1 with | cons _ _ => simp at hf | nil =>
      cases mrs with | cons _ _ => simp at hlen | nil =>
        iintro _; isplitr; · ipureintro; exact popCallValListBindsVal_nil ctx OpaqueBorrowAdtSpec.empty γt false cur
        · rw [ownCallValListCore.eq_def]; itrivial
  | cons τ τs ih =>
    intro as_l1 mrs cur hnb hf hlen
    cases as_l1 with | nil => simp at hf | cons hd as' =>
      rcases hd with ⟨τ', a_hd⟩; simp only [List.map_cons, List.cons.injEq] at hf; rcases hf with ⟨rfl, hf_tl⟩
      cases mrs with | nil => simp at hlen | cons m_hd mrs' =>
        rcases m_hd with ⟨mv_hd, ty_hd⟩; simp only [List.length_cons, Nat.succ.injEq] at hlen; simp only [List.zip_cons_cons]
        iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hhd, Htl⟩
        icases ih as' mrs' cur (fun t ht => hnb t (.tail _ ht)) hf_tl hlen $$ Htl with ⟨%hpop_tl, Hcore_tl⟩
        have hpop_hd := popCallValBindsVal_borrowFree ctx OpaqueBorrowAdtSpec.empty γt false τ' a_hd cur (hnb τ' (.head _))
        isplitr; · ipureintro; rw [popCallValListBindsVal_cons, hpop_hd]; dsimp only; rw [hpop_tl]
        · rw [callArgs_ownCallValListCore_cons, hpop_hd]; isplitl [Hhd]
          · rw [callArgs_ownCallValCore_borrowFree env ctx bridge γt τ' a_hd mv_hd ty_hd cur (hnb τ' (.head _))]; iexact Hhd
          · iexact Hcore_tl

private theorem call_directMutKeysAt_sym (ρ : RegionVar) (σ : SymId) (τ₀ : SymTy) :
    ∀ (τ : SymTy), callDirectMutKeysAt ρ τ (.sym σ τ₀) = []
  | .pattern base _ => by rw [callDirectMutKeysAt.eq_def]; exact call_directMutKeysAt_sym ρ σ τ₀ base
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _ | .box _
  | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => by
    rw [callDirectMutKeysAt.eq_def]
  | .ref _ _ rk => by cases rk <;> rw [callDirectMutKeysAt.eq_def]

private theorem call_projMutKeysAt_sym (ρ : RegionVar) (σ : SymId) (τ₀ : SymTy) :
    ∀ (τ : SymTy), callProjMutKeysAt ρ τ (.sym σ τ₀) = []
  | .pattern base _ => by rw [callProjMutKeysAt.eq_def]; exact call_projMutKeysAt_sym ρ σ τ₀ base
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _ | .box _
  | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => by
    rw [callProjMutKeysAt.eq_def]

mutual
  theorem call_projOutputDag_inKeys_props {Ω : SymState} {env : HiTypeEnv T GF Eff pc}
      (hook : ProjRetCompoundHook T GF env Ω) :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
        hook.allowed τ →
        ProjOutputDag Ω τ v A P S → S = [] →
        (∀ ρ, ((A ρ).flatMap absInKeysOfEntry).map Prod.fst = callDirectMutKeysAt ρ τ v) ∧
        (∀ ρ, callProjMutKeysAt ρ τ v = []) ∧
        (∀ ρ, P ρ = []) ∧
        (∀ ρ e, e ∈ A ρ → (∃ ℓ ty, e = .loanMut ℓ ty ∧ ty.hasBorrows = false) ∨ (∃ ℓ σ τ_s, e = .loanShr ℓ (.sym σ τ_s)))
    | τ₀, _, _, _, _, _, .symbolic (σ := σ₀) _ _, _ =>
      ⟨fun ρ => by simp [call_directMutKeysAt_sym ρ σ₀ τ₀ τ₀],
       fun ρ => call_projMutKeysAt_sym ρ σ₀ τ₀ τ₀,
       fun _ => rfl, fun _ _ h => by cases h⟩
    | _, _, _, _, _, _, .sharedStatic _ _, hS => by cases hS
    | .ref ρ₀ _ .Shared, _, _, _, _, _, .shared _ _ _ _, _ =>
      ⟨fun ρ => by
        by_cases h : ρ = ρ₀
        · subst h; simp [callDirectMutKeysAt, absInKeysOfEntry]
        · simp [beq_false_of_ne h, callDirectMutKeysAt],
       fun ρ => by rw [callProjMutKeysAt.eq_def],
       fun _ => rfl,
       fun ρ e he => by
        by_cases h : ρ = ρ₀
        · subst h; simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton] at he; subst he; right; exact ⟨_, _, _, rfl⟩
        · simp [beq_false_of_ne h] at he⟩
    | .ref ρ₀ _ .Mut, _, _, _, _, _, .«mut» _ hnb _ _, _ =>
      ⟨fun ρ => by
        by_cases h : ρ = ρ₀
        · subst h; simp [callDirectMutKeysAt, absInKeysOfEntry]
        · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h), callDirectMutKeysAt],
       fun ρ => by rw [callProjMutKeysAt.eq_def],
       fun _ => rfl,
       fun ρ e he => by
        by_cases h : ρ = ρ₀
        · subst h; simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton] at he; subst he; left; exact ⟨_, _, rfl, hnb⟩
        · simp [beq_false_of_ne h] at he⟩
    | _, _, _, _, _, ha, .box _ hi, hS => by
      have ih := call_projOutputDag_inKeys_props hook (hook.allowed_box ha) hi hS
      exact ⟨fun ρ => by rw [callDirectMutKeysAt.eq_def]; exact ih.1 ρ,
        fun ρ => by rw [callProjMutKeysAt.eq_def]; exact ih.2.1 ρ, ih.2.2⟩
    | _, _, _, _, _, ha, .pattern _ hi, hS => by
      have ih := call_projOutputDag_inKeys_props hook (hook.allowed_pattern ha) hi hS
      exact ⟨fun ρ => by rw [callDirectMutKeysAt.eq_def]; exact ih.1 ρ,
        fun ρ => by rw [callProjMutKeysAt.eq_def]; exact ih.2.1 ρ, ih.2.2⟩
    | _, _, _, _, _, ha, .tuple hl, hS => by
      have ih := call_projOutputDagList_inKeys_props hook (hook.allowed_tuple ha) hl hS
      exact ⟨fun ρ => by rw [callDirectMutKeysAt.eq_def]; exact ih.1 ρ,
        fun ρ => by rw [callProjMutKeysAt.eq_def]; exact ih.2.1 ρ, ih.2.2⟩
    | _, _, _, _, _, ha, .sharedUnfold hne hbor _ _ _ _, _ => False.elim (hook.onSharedUnfold hne hbor ha)
    | _, _, _, _, _, ha, .refMutNested hne hbor _ _ _ _ _ _, _ => False.elim (hook.onRefMutNested hne hbor ha)
    | _, _, _, _, _, ha, .symProj hbor hflat _ hhead _, _ => False.elim (hook.onSymProj hbor hflat hhead ha)
  termination_by τ _ _ _ _ _ _ _ => (sizeOf τ, 0)

  theorem call_projOutputDagList_inKeys_props {Ω : SymState} {env : HiTypeEnv T GF Eff pc}
      (hook : ProjRetCompoundHook T GF env Ω) :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
        (∀ t ∈ τs, hook.allowed t) →
        ProjOutputDagList Ω τs vs A P S → S = [] →
        (∀ ρ, ((A ρ).flatMap absInKeysOfEntry).map Prod.fst = callDirectMutKeysAtList ρ τs vs) ∧
        (∀ ρ, callProjMutKeysAtList ρ τs vs = []) ∧
        (∀ ρ, P ρ = []) ∧
        (∀ ρ e, e ∈ A ρ → (∃ ℓ ty, e = .loanMut ℓ ty ∧ ty.hasBorrows = false) ∨ (∃ ℓ σ τ_s, e = .loanShr ℓ (.sym σ τ_s)))
    | _, _, _, _, _, _, .nil, _ =>
      ⟨fun _ => by rw [callDirectMutKeysAtList.eq_def]; rfl, fun _ => by rw [callProjMutKeysAtList.eq_def], fun _ => rfl, fun _ _ h => by cases h⟩
    | _, _, _, _, _, ha, .cons hhd htl _ _, hS => by
      have hsp := List.append_eq_nil_iff.mp hS
      have ih1 := call_projOutputDag_inKeys_props hook (ha _ (.head _)) hhd hsp.1
      have ih2 := call_projOutputDagList_inKeys_props hook (fun t ht => ha t (.tail _ ht)) htl hsp.2
      exact ⟨fun ρ => by simp [List.flatMap_append, List.map_append, callDirectMutKeysAtList, ih1.1 ρ, ih2.1 ρ],
        fun ρ => by simp [callProjMutKeysAtList, ih1.2.1 ρ, ih2.2.1 ρ],
        fun ρ => by simp [ih1.2.2.1 ρ, ih2.2.2.1 ρ],
        fun ρ e he => (List.mem_append.mp he).elim (ih1.2.2.2 ρ e) (ih2.2.2.2 ρ e)⟩
  termination_by τs _ _ _ _ _ _ _ => (sizeOf τs, 1)
  decreasing_by all_goals simp_wf; try omega
end

private theorem call_coreBody_extract_stage6
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env : SymExecEnv sc.ctx) (wc : CharonStateWitCore sc γt Ω env) :
    CharonStateCoreBody (sc := sc) γt γf fr Ω env wc ⊢@{IProp GF}
      ⌜SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
          Ω wc.Γ wc.Γ_symB wc.S wc.L env wc.vals_symB wc.extShrLoans ∧
        SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wc.Γ wc.Γ_symB wc.vals_symB env⌝ ∗
      ⌜SlotResEraseCoherent sc.ctx wc.slotRes wc.L wc.U (· ∈ Ω.allLoans)⌝ ∗
      LoanPlaceBounds T wc.loanTy? ∗ CharonStateCoreBody (sc := sc) γt γf fr Ω env wc := by
  unfold CharonStateCoreBody InterpAbsDag
  iintro ⟨%hcoh0, %hinj0, %⟨h1, h2, h3, h4, h5, h6⟩, #Hs, Hl, Ha, Hp, Ham, #Hb, ⟨%hd, Hdl⟩, Hsd, Hbg, Hst, Hdyn, Hcm, #Hlb, Hrt⟩
  isplitr; · ipureintro; exact ⟨hcoh0, h4⟩
  isplitr; · ipureintro; exact hd.2.2.2.2.2.1
  isplitr; · iexact Hlb
  isplitr; · ipureintro; exact hcoh0
  isplitr; · ipureintro; exact hinj0
  isplitr; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6⟩
  iframe Hs Hl Ha Hp Ham Hb Hsd Hbg Hst Hdyn Hcm Hlb Hrt
  isplitr; · ipureintro; exact hd
  iexact Hdl

/-- Pure tuple-resolution coherence: every non-empty `.tuple elems` resolved by `env.resolve?`
    factors through `tupleHiTyRel` with fieldwise `FieldHiListResolved`. -/
def HiEnvTupleCoherent {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) : Prop :=
  ∀ (elems : List SymTy) (H : HiTyRel T GF Eff pc),
    elems ≠ [] → env.resolve? (.tuple elems) = some H →
    ∃ (fs : FieldHiList T GF Eff pc) (sizedFields : List (Offset × _root_.MiniRust.Ty))
      (head : TupleHeadLayout)
      (hwf : (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog)
      (htys : sizedFields.map (·.2) = fs.tys)
      (hnp : NonPackedTy T (.Tuple sizedFields head none) = true),
      FieldHiListResolved env elems fs ∧
      H = tupleHiTyRel fs sizedFields head hwf htys hnp

/-- Pure reference-pointee coherence: any `SymTyAppCompat` witness for `&'ρ (mut) inner` where
    `env.resolve? inner = some H_in` resolves in MiniRust to `.Ptr (.Ref ... H_in.semInterp.resolvedTy.pointee)`. -/
def HiEnvRefAppCoherent {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) : Prop :=
  ∀ (ρ : RegionVar) (τ_in : SymTy) (k : RefKind) (app : TyApp)
    (H_in : HiTyRel T GF Eff pc) (rty : ResolvedTy),
    SymTyAppCompat env (.ref ρ τ_in k) app →
    env.resolve? τ_in = some H_in →
    TyApp.resolve? T pc env.hκ.toInstCtx app false 64 = .ok rty →
    rty.ty = .Ptr (.Ref (match k with | .Mut => .Mutable | .Shared => .Immutable) H_in.semInterp.resolvedTy.pointee)

private theorem callRet_refPtrTy_wf {T : Type} [Target T] {prog : Program}
    (ht : LLBC.Poly.TargetBasicWf T = true) (mutbl : Mutability) {pt : PointeeInfo}
    (hpt : pt.checkWf T prog = .ok ()) :
    (_root_.MiniRust.Ty.Ptr (.Ref mutbl pt)).Wf T prog := by
  unfold _root_.LLBC.Poly.TargetBasicWf at ht
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hvptr⟩, hvptr2⟩, hmod⟩ := ht
  have hmod2 : ((Target.ptrSize T).mulNat 2).bytes % (Target.ptrAlign T).bytes = 0 := by
    have hm : ((Target.ptrSize T).mulNat 2).bytes = (Target.ptrSize T).bytes * 2 := by
      simp [Size.mulNat, Size.bytes, Int.natCast_mul]
    rw [hm, Int.mul_emod, hmod]; simp
  rw [_root_.MiniRust.Ty.Wf]
  have hchk : (_root_.MiniRust.Ty.Ptr (.Ref mutbl pt)).checkWf T prog = .ok () := by
    unfold _root_.MiniRust.Ty.checkWf _root_.MiniRust.PtrType.checkWf
    dsimp only; rw [hpt]
    show (do
      let some layout := (_root_.MiniRust.Ty.Ptr (.Ref mutbl pt)).layout? T | throwWf "Type: invalid layout"
      layout.checkWf T prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == (_root_.MiniRust.Ty.Ptr (.Ref mutbl pt)).metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
    by_cases hmk : pt.layout.metaKind = PointerMetaKind.None
    · have hmk_b : (pt.layout.metaKind == PointerMetaKind.None) = true := beq_iff_eq.mpr hmk
      have hlay_ptr : (_root_.MiniRust.Ty.Ptr (.Ref mutbl pt)).layout? T =
          some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
        simp [_root_.MiniRust.Ty.layout?, _root_.MiniRust.PtrType.metaKind, hmk_b]
      rw [hlay_ptr]
      simp [_root_.MiniRust.Ty.metaKind, _root_.MiniRust.LayoutStrategy.metaKind,
        _root_.MiniRust.LayoutStrategy.checkWf, _root_.MiniRust.LayoutStrategy.checkAligned,
        _root_.MiniRust.ensureWfPure, hvptr, hmod]
      rfl
    · have hmk_b : (pt.layout.metaKind == PointerMetaKind.None) = false := beq_false_of_ne hmk
      have hlay_ptr : (_root_.MiniRust.Ty.Ptr (.Ref mutbl pt)).layout? T =
          some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by
        simp [_root_.MiniRust.Ty.layout?, _root_.MiniRust.PtrType.metaKind, hmk_b]
      rw [hlay_ptr]
      simp [_root_.MiniRust.Ty.metaKind, _root_.MiniRust.LayoutStrategy.metaKind,
        _root_.MiniRust.LayoutStrategy.checkWf, _root_.MiniRust.LayoutStrategy.checkAligned,
        _root_.MiniRust.ensureWfPure, hvptr2, hmod2]
      rfl
  simp [hchk, Except.isOk, Except.toBool]

private theorem ovsStripPatternsCore_hasBorrows_false :
    ∀ (τ : SymTy), τ.hasBorrows = false → (ovsStripPatternsCore τ).hasBorrows = false
  | .pattern b _, hb => ovsStripPatternsCore_hasBorrows_false b (by simpa [SymTy.hasBorrows] using hb)
  | .scalar _, hb | .tuple _, hb | .array _ _, hb | .slice _, hb | .adt _ _ _ _ _, hb
  | .box _, hb | .ref _ _ _, hb | .rawPtr _ _, hb | .fnDef _ _, hb | .fnPtr _ _, hb
  | .typeVar _, hb | .traitType _ _, hb | .never, hb => by
    simpa [ovsStripPatternsCore] using hb

private theorem callRet_ownCallValCore_strip_ref_ty {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {Ω : SymState} (hook : ProjRetCompoundHook T GF sc.env Ω) :
    ∀ (τ_b : SymTy) {v_in : SymVal} {A_b P_b : RegionVar → List AbsProjEntry}
      {S_b : List (LLBC.Loan × SymTy)}
      {ρ₀ : RegionVar} {t₀ : SymTy} {k₀ : RefKind}
      (a : sc.ctx.carrier τ_b) (mv_in : MrValue) (ty_in : _root_.MiniRust.Ty)
      (cur : CallBindCursor T GF Eff pc),
      hook.allowed τ_b →
      ProjOutputDag Ω τ_b v_in A_b P_b S_b → S_b = [] →
      ovsStripPatternsCore τ_b = .ref ρ₀ t₀ k₀ →
      ownCallValCore sc.env sc.ctx sc.bridge OpaqueBorrowAdtSpec.empty γt 32 false τ_b a mv_in ty_in cur none ⊢@{IProp GF}
        ⌜∃ H_in : HiTyRel T GF Eff pc, sc.env.resolve? t₀ = some H_in ∧
          ty_in = .Ptr (.Ref (match k₀ with | .Mut => .Mutable | .Shared => .Immutable)
            H_in.semInterp.resolvedTy.pointee)⌝ ∗
        ownCallValCore sc.env sc.ctx sc.bridge OpaqueBorrowAdtSpec.empty γt 32 false τ_b a mv_in ty_in cur none := by
  intro τ_b
  induction τ_b with
  | pattern base pat ih =>
    intro v_in A_b P_b S_b ρ₀ t₀ k₀ a mv_in ty_in cur hallow hdag hS hstrip
    cases hdag with
    | @pattern _ _ _ _ _ _ hbor hinner =>
      rw [callArgs_ownCallValCore_pattern sc.env sc.ctx sc.bridge γt base pat a mv_in ty_in cur hbor]
      exact ih (cast (sc.ctx.carrier_pattern base pat) a) mv_in ty_in cur
        (hook.allowed_pattern hallow) hinner hS (by simpa [ovsStripPatternsCore] using hstrip)
    | @symbolic _ σ hnoBor _ =>
      have hnb_pat : (SymTy.pattern base pat).hasBorrows = false := by
        simpa [SymTy.hasBorrows] using hnoBor
      exfalso
      have hb_base : base.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb_pat
      have hst' : (ovsStripPatternsCore (.pattern base pat)).hasBorrows = false := by
        simpa [ovsStripPatternsCore] using ovsStripPatternsCore_hasBorrows_false base hb_base
      rw [hstrip] at hst'; cases k₀ <;> simp [SymTy.hasBorrows] at hst'
    | @symProj τp _ hb_p hfl _ hh _ =>
      exact False.elim (hook.onSymProj hb_p hfl hh hallow)
  | ref ρ τ kd =>
    intro v_in A_b P_b S_b ρ₀ t₀ k₀ a mv_in ty_in cur hallow hdag hS hstrip
    simp only [ovsStripPatternsCore, SymTy.ref.injEq] at hstrip
    rcases hstrip with ⟨hρ_eq, ht_eq, hk_eq⟩
    subst hρ_eq; subst ht_eq; subst hk_eq
    have hne_er : ρ ≠ .erased := by
      cases hdag with
      | sharedStatic => cases hS
      | shared hne | sharedUnfold hne | «mut» hne | refMutNested hne => exact hne
      | @symProj τp _ hb_p hfl _ hh _ => exact False.elim (hook.onSymProj hb_p hfl hh hallow)
      | symbolic hnb => cases kd <;> simp [SymTy.hasBorrows] at hnb
    have hnb₀ : τ.hasBorrows = false := by
      by_cases hb : τ.hasBorrows = true
      · cases kd with
        | Mut => exact False.elim (hook.onRefMutNested hne_er hb hallow)
        | Shared => exact False.elim (hook.onSharedUnfold hne_er hb hallow)
      · exact Bool.eq_false_iff.mpr hb
    cases kd with
    | Mut =>
      rw [callArgs_ownCallValCore_ref_mut sc.env sc.ctx sc.bridge γt ρ τ a mv_in ty_in cur hne_er hnb₀]
      split
      · iintro %hf; cases hf
      · rename_i b _
        split
        · iintro %hf; cases hf
        · rename_i H_in hres
          iintro ⟨%v_i, %a_hi, %hpure, Ha, Hhi, #Hinb⟩
          isplitr; · ipureintro; exact ⟨H_in, hres, hpure.2.1⟩
          iexists v_i, a_hi; isplitr; (· ipureintro; exact hpure); iframe Ha Hhi Hinb
    | Shared =>
      rw [callArgs_ownCallValCore_ref_shr sc.env sc.ctx sc.bridge γt ρ τ a mv_in ty_in cur hnb₀]
      split
      · iintro %hf; cases hf
      · rename_i b _
        split
        · iintro %hf; cases hf
        · rename_i H_in hres
          iintro ⟨%hH, %hpure, Ha, Hsh, #Hinb⟩
          isplitr; · ipureintro; exact ⟨H_in, hres, hpure.2.1⟩
          iexists hH; isplitr; (· ipureintro; exact hpure); iframe Ha Hsh Hinb
  | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | box _ | rawPtr _ _
  | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstrip
    simp [ovsStripPatternsCore] at hstrip

private theorem callRet_symTyAppCompat_of_strip_ref
    {env : HiTypeEnv T GF Eff pc} {ρ₀ : RegionVar} {t₀ : SymTy} {k₀ : RefKind} :
    ∀ {τ_b : SymTy} {innerApp : TyApp},
      ovsStripPatternsCore τ_b = .ref ρ₀ t₀ k₀ →
      SymTyAppCompat env τ_b innerApp →
      SymTyAppCompat env (.ref ρ₀ t₀ k₀) innerApp
  | .pattern base _, innerApp, hstrip, hcomp =>
    callRet_symTyAppCompat_of_strip_ref (by simpa [ovsStripPatternsCore] using hstrip)
      (SymTyAppCompat_of_pattern hcomp)
  | .ref ρ τ kd, _, hstrip, hcomp => by
    simp only [ovsStripPatternsCore, SymTy.ref.injEq] at hstrip
    rcases hstrip with ⟨rfl, rfl, rfl⟩; exact hcomp
  | .scalar _, _, hstrip, _ | .tuple _, _, hstrip, _ | .array _ _, _, hstrip, _
  | .slice _, _, hstrip, _ | .adt _ _ _ _ _, _, hstrip, _ | .box _, _, hstrip, _
  | .rawPtr _ _, _, hstrip, _ | .fnDef _ _, _, hstrip, _ | .fnPtr _ _, _, hstrip, _
  | .typeVar _, _, hstrip, _ | .traitType _ _, _, hstrip, _ | .never, _, hstrip, _ => by
    simp [ovsStripPatternsCore] at hstrip

private theorem callRet_box_innerTy_compat
    {env : HiTypeEnv T GF Eff pc} (href_coh : HiEnvRefAppCoherent env)
    {τ_b : SymTy} {ρ₀ : RegionVar} {t₀ : SymTy} {k₀ : RefKind}
    {H_in : HiTyRel T GF Eff pc} {ty_in : _root_.MiniRust.Ty}
    (ht : LLBC.Poly.TargetBasicWf T = true)
    (hstrip : ovsStripPatternsCore τ_b = .ref ρ₀ t₀ k₀)
    (hres_t0 : env.resolve? t₀ = some H_in)
    (hty_eq : ty_in = .Ptr (.Ref (match k₀ with | .Mut => .Mutable | .Shared => .Immutable)
      H_in.semInterp.resolvedTy.pointee)) :
    ∀ innerApp irty,
      SymTyAppCompat env τ_b innerApp →
      TyApp.resolve? T pc env.hκ.toInstCtx innerApp false 64 = .ok irty →
      irty.ty = ty_in ∧ (∀ el, ty_in ≠ .Slice el) ∧ ty_in.Wf T pc.env.prog := by
  intro innerApp irty hcomp hres_in
  have hcompat_ref : SymTyAppCompat env (.ref ρ₀ t₀ k₀) innerApp :=
    callRet_symTyAppCompat_of_strip_ref hstrip hcomp
  cases k₀ with
  | Mut =>
    refine ⟨(href_coh ρ₀ t₀ .Mut innerApp H_in irty hcompat_ref hres_t0 hres_in).trans hty_eq.symm, ?_, ?_⟩
    · rw [hty_eq]; intro _ h; cases h
    · rw [hty_eq]; exact callRet_refPtrTy_wf ht _ H_in.semInterp.tyWf.pointee_wf
  | Shared =>
    refine ⟨(href_coh ρ₀ t₀ .Shared innerApp H_in irty hcompat_ref hres_t0 hres_in).trans hty_eq.symm, ?_, ?_⟩
    · rw [hty_eq]; intro _ h; cases h
    · rw [hty_eq]; exact callRet_refPtrTy_wf ht _ H_in.semInterp.tyWf.pointee_wf

private theorem callRet_leaf_insert_coherences {γt : LLBCThreadId}
    (sc : CharonStateCtx T GF Eff pc krate fd) {Ω : SymState}
    (env : SymExecEnv sc.ctx) (wc : CharonStateWitCore sc γt Ω env) (usedPhys : List LLBC.Loan)
    (σ : SymId) (τ₀ : SymTy) (a₀ : sc.ctx.carrier τ₀) (H₀ : HiTyRel T GF Eff pc) (a_hi₀ : H₀.HiTy)
    (L' : LLBC.Loan → LLBC.Loan) (S' : ShrLoanPin T GF Eff pc)
    (hcoh_pre : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wc.Γ wc.Γ_symB wc.S wc.L env wc.vals_symB wc.extShrLoans)
    (hsb_pre : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wc.Γ wc.Γ_symB wc.vals_symB env)
    (hsb_old : ∀ s entry, (s ∈ Ω.allSyms ∨ s ∈ wc.complSyms) → wc.Γ_symB.get? s = some entry →
      ∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) →
        ℓ ∈ Ω.allLoans ∧ wc.L ℓ ∈ usedPhys)
    (hfr_sym : Ω.SymFresh σ)
    (hL_sg : ∀ eg ∈ sc.sglob.entries, L' eg.staticLoan = wc.L eg.staticLoan)
    (hL_old : ∀ ℓ ∈ Ω.allLoans, L' ℓ = wc.L ℓ)
    (hS_pin_old : ∀ ℓ ∈ Ω.allLoans, ∀ H a w u, S'.Pins (L' ℓ) H a w u → wc.S.Pins (wc.L ℓ) H a w u)
    (hS_get_old : ∀ ℓ ∈ Ω.allLoans, wc.L ℓ ∈ usedPhys → S'.get? (L' ℓ) = wc.S.get? (wc.L ℓ))
    (hevac_σ : ∀ σ₀ e, wc.Γ_symB.get? σ₀ = some e →
      e.valSym.containsSym σ = false ∧ ∀ τ₁, ¬ e.inner.ContainsPlainSymTy σ τ₁) :
    let Γ' := wc.Γ.insert σ H₀ a_hi₀
    let env' := env.insertVal σ τ₀ a₀
    let vals_symB' := wc.vals_symB.syncAndInsert env.vals σ τ₀ a₀
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω Γ' wc.Γ_symB S' L' env' vals_symB' wc.extShrLoans ∧
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω Γ' wc.Γ_symB vals_symB' env' ∧
      (∀ σ' ∈ Ω.allSyms, Γ'.get? σ' = wc.Γ.get? σ') ∧
      (∀ σ' ∈ Ω.allSyms, ∀ τ', env'.vals σ' τ' = env.vals σ' τ') ∧
      (∀ {s : SymId} (τ₁ : SymTy), s ≠ σ → vals_symB' s τ₁ = wc.vals_symB s τ₁) ∧
      (∀ σ' ∈ Ω.allSyms, ∀ τ', vals_symB' σ' τ' = wc.vals_symB σ' τ') ∧
      (∀ P : SymId → Prop, (∀ s, P s → s ∈ Ω.allSyms ∨ s ∈ wc.complSyms) →
        ∀ σ' entry, P σ' → wc.Γ_symB.get? σ' = some entry →
        (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) → wc.L ℓ = L' ℓ) ∧
        (∀ σ'', (entry.valSym.containsSym σ'' = true ∨ entry.inner.containsPlainSym σ'' = true) →
          wc.Γ.get? σ'' = Γ'.get? σ'') ∧
        (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true ∨
            entry.inner.containsLoanShr ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) →
          wc.S.get? (wc.L ℓ) = S'.get? (L' ℓ))) := by
  intro Γ' env' vals_symB'
  have hΓ_old : ∀ σ' ∈ Ω.allSyms, Γ'.get? σ' = wc.Γ.get? σ' := fun σ' hσ' =>
    SymValTypedEnv.get?_insert_ne wc.Γ (fun h => hfr_sym ((mem_allSyms_iff_containsSym Ω σ).mp (by rw [← h]; exact hσ'))) H₀ a_hi₀
  have hv_old : ∀ σ' ∈ Ω.allSyms, ∀ τ', env'.vals σ' τ' = env.vals σ' τ' := fun σ' hσ' τ' =>
    SymValEnv.insert_ne env.vals τ₀ τ' a₀ (Or.inl fun h => hfr_sym ((mem_allSyms_iff_containsSym Ω σ).mp (by rw [← h]; exact hσ')))
  have hsync_ne : ∀ {s : SymId} (τ₁ : SymTy), s ≠ σ → vals_symB' s τ₁ = wc.vals_symB s τ₁ := fun {s} τ₁ hne => by
    change (({ wc.vals_symB with sym := fun s' τ1 => if s' == σ then env.vals s' τ1 else wc.vals_symB s' τ1 }).insert σ τ₀ a₀) s τ₁ = wc.vals_symB s τ₁
    rw [SymValEnv.insert_ne _ τ₀ τ₁ a₀ (Or.inl hne)]
    change (if s == σ then env.vals s τ₁ else wc.vals_symB s τ₁) = wc.vals_symB s τ₁
    simp [beq_false_of_ne hne]
  have hvsb_old : ∀ σ' ∈ Ω.allSyms, ∀ τ', vals_symB' σ' τ' = wc.vals_symB σ' τ' := fun σ' hσ' τ' =>
    hsync_ne τ' (fun h => hfr_sym ((mem_allSyms_iff_containsSym Ω σ).mp (by rw [← h]; exact hσ')))
  have hcoh' := call_symEnvCoherence_ext hcoh_pre hL_sg hΓ_old hv_old (fun _ _ => rfl)
    hvsb_old (fun _ _ => rfl) hS_pin_old (fun s e _ hg =>
      let he := hevac_σ s e hg
      ⟨fun s' hs' τ' => hsync_ne τ' (fun h => by subst h; rw [he.1] at hs'; cases hs'),
       fun s' _ hs' =>
         have hne : s' ≠ σ := fun h => by subst h; rw [call_symValContainsSymTy_containsSym hs'] at he; cases he.1
         ⟨SymValTypedEnv.get?_insert_ne wc.Γ hne H₀ a_hi₀, fun τ' => hsync_ne τ' hne⟩,
       fun s' τ₁ hs' =>
         have hne : s' ≠ σ := fun h => by subst h; exact he.2 τ₁ hs'
         ⟨SymValTypedEnv.get?_insert_ne wc.Γ hne H₀ a_hi₀, fun τ' => hsync_ne τ' hne⟩⟩)
  have hsb_step : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wc.Γ wc.Γ_symB vals_symB' env' :=
    SymBLeafCoherent_syncAndInsert_evacuated hsb_pre (fun _ h => h)
      (fun σ₀ e _ hg => hevac_σ σ₀ e hg) (fun _ h => Or.inr h)
  have hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω Γ' wc.Γ_symB vals_symB' env' :=
    ⟨hsb_step.1, hsb_step.2.1, fun σ₀ e hσ₀ hg => by
      have h0 := hsb_step.2.2 σ₀ e hσ₀ hg; have he := hevac_σ σ₀ e hg
      have hbc : ∀ {s τ₁}, s ≠ σ → SymBindingCoherent sc.env sc.ctx sc.bridge wc.Γ vals_symB' s τ₁ →
          SymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' s τ₁ := fun {s τ₁} hne h => by
        rcases h with ⟨H1, hr1, ahi1, al1, hb1, hv1, hrl1⟩ | ⟨el, len, H1, hr1, ahi1, asl1, aarr1, rfl, hb1, hsl1, harr1, hl1, hc1, hrl1⟩
        · exact Or.inl ⟨H1, hr1, ahi1, al1, by simpa only [Γ', SymValTypedEnv.Binds, SymValTypedEnv.get?_insert_ne wc.Γ hne H₀ a_hi₀] using hb1, hv1, hrl1⟩
        · exact Or.inr ⟨el, len, H1, hr1, ahi1, asl1, aarr1, rfl, by simpa only [Γ', SymValTypedEnv.Binds, SymValTypedEnv.get?_insert_ne wc.Γ hne H₀ a_hi₀] using hb1, hsl1, harr1, hl1, hc1, hrl1⟩
      exact ⟨fun s τ₁ hs => hbc (fun h => by subst h; rw [call_symValContainsSymTy_containsSym hs] at he; cases he.1) (h0.1 s τ₁ hs),
        fun s τ₁ hs => hbc (fun h => by subst h; exact he.2 τ₁ hs) (h0.2 s τ₁ hs)⟩⟩
  have hsb_ext : ∀ P : SymId → Prop, (∀ s, P s → s ∈ Ω.allSyms ∨ s ∈ wc.complSyms) →
      ∀ σ' entry, P σ' → wc.Γ_symB.get? σ' = some entry →
      (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) → wc.L ℓ = L' ℓ) ∧
      (∀ σ'', (entry.valSym.containsSym σ'' = true ∨ entry.inner.containsPlainSym σ'' = true) →
        wc.Γ.get? σ'' = Γ'.get? σ'') ∧
      (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true ∨
          entry.inner.containsLoanShr ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) →
        wc.S.get? (wc.L ℓ) = S'.get? (L' ℓ)) := fun P hP σ' entry hp hg =>
    let hs := hsb_old σ' entry (hP σ' hp) hg
    let he := hevac_σ σ' entry hg
    ⟨fun ℓ hℓ => (hL_old ℓ (hs ℓ hℓ).1).symm,
     fun σ'' hσ'' => by
       have hne : σ'' ≠ σ := fun h => by
         subst h; rcases hσ'' with h1 | h2
         · rw [he.1] at h1; cases h1
         · obtain ⟨τ₁, hty⟩ := call_inner_containsPlainSym_iff_exists.mp h2; exact he.2 τ₁ hty
       exact (SymValTypedEnv.get?_insert_ne wc.Γ hne H₀ a_hi₀).symm,
     fun ℓ hlr => by
       have hcl : entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true :=
         hlr.elim (fun h => Or.inl (SymVal.containsLoan_of_containsLoanShr h))
           (fun h => h.elim (fun h => Or.inl (SymVal.containsLoan_of_containsBorrowShrRes h))
             (fun h => h.elim (fun h => Or.inr (SymBInnerSnap.containsLoan_of_containsLoanShr h))
               (fun h => Or.inr (SymBInnerSnap.containsLoan_of_containsBorrowShrRes h))))
       have hm := hs ℓ hcl
       rw [hS_get_old ℓ hm.1 hm.2]⟩
  exact ⟨hcoh', hsbLeaf', hΓ_old, hv_old, fun {s} τ₁ hne => hsync_ne τ₁ hne, hvsb_old, hsb_ext⟩

private theorem callRet_hbag_used_transport {γt : LLBCThreadId}
    {sc : CharonStateCtx T GF Eff pc krate fd} {Ω : SymState} {env env' : SymExecEnv sc.ctx}
    {wc : CharonStateWitCore sc γt Ω env} {wc' : CharonStateWitCore sc γt Ω env'}
    {usedPhys usedPhys' : List LLBC.Loan} {L' : LLBC.Loan → LLBC.Loan}
    (hL' : wc'.L = L') (hsub : ∀ x ∈ usedPhys, x ∈ usedPhys')
    (hbw' : wc'.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
      wc.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)))
    (hbr' : wc'.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
      wc.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)))
    (hbag_used' : (∀ w ∈ wc.callShrBag.wands,
        (∀ p ∈ w.retLoans, L' p.1 = wc.L p.1 ∧ wc.L p.1 ∈ usedPhys) ∧
        (∀ p ∈ w.retCollected, L' p.1 = wc.L p.1 ∧ wc.L p.1 ∈ usedPhys) ∧
        (∀ p ∈ w.parkedIn, L' p.ℓ_in = wc.L p.ℓ_in ∧ wc.L p.ℓ_in ∈ usedPhys)) ∧
      (∀ r ∈ wc.callShrBag.relays, L' r.ℓ_root = wc.L r.ℓ_root ∧ r.ℓ_phys ∈ usedPhys)) :
    (∀ w' ∈ wc'.callShrBag.wands,
      (∀ p ∈ w'.retLoans, wc'.L p.1 ∈ usedPhys') ∧
      (∀ p ∈ w'.retCollected, wc'.L p.1 ∈ usedPhys') ∧
      (∀ p ∈ w'.parkedIn, wc'.L p.ℓ_in ∈ usedPhys')) ∧
    (∀ r' ∈ wc'.callShrBag.relays, r'.ℓ_phys ∈ usedPhys') :=
  ⟨fun w' hw' => by
    have hmem : (w'.ownerAid, w'.retLoans, w'.retCollected, w'.parkedIn) ∈
        wc.callShrBag.wands.map fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn) :=
      hbw' ▸ List.mem_map_of_mem hw'
    rcases List.mem_map.mp hmem with ⟨w, hw, heq_w⟩
    simp only [Prod.mk.injEq] at heq_w; rcases heq_w with ⟨_, hw1, hw2, hw3⟩
    refine ⟨fun p hp => hsub _ (by have hx := (hbag_used'.1 w hw).1 p (hw1 ▸ hp); rw [hL', hx.1]; exact hx.2),
      fun p hp => hsub _ (by have hx := (hbag_used'.1 w hw).2.1 p (hw2 ▸ hp); rw [hL', hx.1]; exact hx.2),
      fun p hp => hsub _ (by have hx := (hbag_used'.1 w hw).2.2 p (hw3 ▸ hp); rw [hL', hx.1]; exact hx.2)⟩,
   fun r' hr' => by
    have hmem : (r'.ℓ_root, r'.ℓ_phys, r'.pin, r'.q_ret, r'.q_tot) ∈
        wc.callShrBag.relays.map fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot) :=
      hbr' ▸ List.mem_map_of_mem hr'
    rcases List.mem_map.mp hmem with ⟨r, hr, heq_r⟩
    simp only [Prod.mk.injEq] at heq_r
    exact hsub _ (heq_r.2.1 ▸ (hbag_used'.2 r hr).2)⟩

omit [LLBCBaseGS GF] in
private theorem callRet_hsr_transport {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
    {sr : SlotResMap ctx GF} {L L' : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    (hsr_pre : SlotResEraseCoherent ctx sr L U (· ∈ Ω.allLoans))
    (hL_old : ∀ ℓ ∈ Ω.allLoans, L' ℓ = L ℓ) :
    SlotResEraseCoherent ctx sr L' U (· ∈ Ω.allLoans) :=
  ⟨hsr_pre.1, fun ℓ e₁ e₂ len hact h1 h2 h3 h4 h5 hlen hcast =>
    hsr_pre.2 ℓ e₁ e₂ len hact h1 h2 h3 h4 (by rw [← hL_old ℓ hact]; exact h5) hlen hcast⟩

private theorem callRet_bigSepL_RetWand_const1 {env : HiTypeEnv T GF Eff pc}
    {ctx : PolyTyCtx Eff krate fd}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} (γt : LLBCThreadId)
    {vs : List SymVal} {τs : List SymTy} {mrs : List (MrValue × _root_.MiniRust.Ty)} :
    ([∗list] p ∈ vs.zip (τs.zip mrs), CallRetPlaceWand env ctx L Γ Γ_symB S γt (BorShrFracMap.const 1) p.1 p.2.1 p.2.2.1 p.2.2.2) ⊢@{IProp GF}
      ([∗list] i ↦ p ∈ vs.zip (τs.zip mrs),
        ∀ (p_i : MrPlace) (pt_i : TyApp),
          ⌜CallRetAppCompat env p.2.1 p.2.2.2 p_i pt_i⌝ -∗
          PlaceInboundsForTy T p.2.2.2 p_i -∗
          live_place_pts T pc.env p_i (.own 1) p.2.2.1 p.2.2.2 -∗
          ([∗list] ℓ ∈ callRetShrLoans p.1,
            match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
          |={⊤}=> ∃ v_llbc_i : LLBCVal,
            OwnValAppPlace env L Γ Γ_symB S γt ((BorShrFracMap.const 1).atIdx i) p_i p.1 p.2.1 pt_i v_llbc_i) :=
  BigSepL.bigSepL_mono fun {i _} _ => by
    have hFi : (BorShrFracMap.const 1).atIdx i = BorShrFracMap.const 1 := rfl
    conv => lhs; unfold CallRetPlaceWand
    rw [hFi]; exact .rfl

private structure CallStage6WCFrame (sc : CharonStateCtx T GF Eff pc krate fd) (Ω : SymState)
    {γt : LLBCThreadId} {env env' : SymExecEnv sc.ctx}
    (wc : CharonStateWitCore sc γt Ω env) (wc' : CharonStateWitCore sc γt Ω env') : Prop where
  han : wc'.anonTy? = wc.anonTy?
  happ : wc'.anonApp? = wc.anonApp?
  hΓB : wc'.Γ_symB = wc.Γ_symB
  hsb_f : wc'.Γ_symB_free = wc.Γ_symB_free
  hfl : wc'.F_loc = wc.F_loc
  hfa : wc'.F_anon = wc.F_anon
  hfabs : wc'.F_abs = wc.F_abs
  hfabsf : wc'.F_abs_free = wc.F_abs_free
  hcs : wc'.complSyms = wc.complSyms
  hll : wc'.llbcLoc = wc.llbcLoc
  hla : wc'.llbcAnon = wc.llbcAnon
  hU : wc'.U = wc.U
  hsr : wc'.slotRes = wc.slotRes
  hec : wc'.ectx = wc.ectx
  hed : wc'.edges = wc.edges
  hsrq : wc'.shrReqs = wc.shrReqs
  hls : wc'.ledSnaps = wc.ledSnaps
  hret : wc'.extShrRetired = wc.extShrRetired
  hlsd : wc'.localShrSide = wc.localShrSide
  hasd : wc'.absShrSide = wc.absShrSide
  hpp : wc'.placePin = wc.placePin
  hextl : wc'.extShrLoans = wc.extShrLoans
  hbw : wc'.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
    wc.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn))
  hbr : wc'.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
    wc.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot))
  hbc : ∀ ℓ, wc'.callShrBag.cancelledFracSym ℓ = wc.callShrBag.cancelledFracSym ℓ
  hba : wc'.callShrBag.addrPins = wc.callShrBag.addrPins
  hdyn : ∀ x ∈ wc'.dynStatRes.entries, x.1.1 ∈ Ω.allLoans

private theorem CallStage6WCFrame.refl {sc : CharonStateCtx T GF Eff pc krate fd} {Ω : SymState}
    {γt : LLBCThreadId} {env : SymExecEnv sc.ctx} {wc : CharonStateWitCore sc γt Ω env}
    (hdyn : ∀ x ∈ wc.dynStatRes.entries, x.1.1 ∈ Ω.allLoans) :
    CallStage6WCFrame sc Ω wc wc :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, fun _ => rfl, rfl, hdyn⟩

private theorem CallStage6WCFrame.trans {sc : CharonStateCtx T GF Eff pc krate fd} {Ω : SymState}
    {γt : LLBCThreadId} {env env₁ env₂ : SymExecEnv sc.ctx}
    {wc : CharonStateWitCore sc γt Ω env} {wc₁ : CharonStateWitCore sc γt Ω env₁}
    {wc₂ : CharonStateWitCore sc γt Ω env₂}
    (h1 : CallStage6WCFrame sc Ω wc wc₁) (h2 : CallStage6WCFrame sc Ω wc₁ wc₂) :
    CallStage6WCFrame sc Ω wc wc₂ :=
  ⟨h2.han.trans h1.han, h2.happ.trans h1.happ, h2.hΓB.trans h1.hΓB, h2.hsb_f.trans h1.hsb_f,
   h2.hfl.trans h1.hfl, h2.hfa.trans h1.hfa, h2.hfabs.trans h1.hfabs, h2.hfabsf.trans h1.hfabsf,
   h2.hcs.trans h1.hcs, h2.hll.trans h1.hll, h2.hla.trans h1.hla, h2.hU.trans h1.hU,
   h2.hsr.trans h1.hsr, h2.hec.trans h1.hec, h2.hed.trans h1.hed, h2.hsrq.trans h1.hsrq,
   h2.hls.trans h1.hls, h2.hret.trans h1.hret, h2.hlsd.trans h1.hlsd, h2.hasd.trans h1.hasd,
   h2.hpp.trans h1.hpp, h2.hextl.trans h1.hextl, h2.hbw.trans h1.hbw, h2.hbr.trans h1.hbr,
   fun ℓ => (h2.hbc ℓ).trans (h1.hbc ℓ), h2.hba.trans h1.hba, h2.hdyn⟩

private structure CallStage6StepPure
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (Ω : SymState)
    (env : SymExecEnv sc.ctx) (wc : CharonStateWitCore sc γt Ω env) (usedPhys : List LLBC.Loan)
    (cur : CallBindCursor T GF Eff pc) (τ : SymTy) (v_ret : SymVal)
    (A_sub : RegionVar → List AbsProjEntry) (a_ret : sc.ctx.carrier τ)
    (bind_vals : SymValEnv sc.ctx) (env_out : SymExecEnv sc.ctx)
    (wc' : CharonStateWitCore sc γt Ω env_out)
    (usedPhys' : List LLBC.Loan) (pending : List (PendingRetAbsShr T GF Eff pc wc'.L wc'.S γt))
    (shrPopped : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (mutPopped : RegionVar → List (MutPlaceBind T GF Eff pc)) : Prop where
  hpop_ok : (popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τ a_ret cur).1 = true
  hcur_sp : ∀ ρ, cur.shrBinds ρ = shrPopped ρ ++ (popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τ a_ret cur).2.shrBinds ρ
  hcur_mp : ∀ ρ, cur.mutBinds ρ = mutPopped ρ ++ (popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τ a_ret cur).2.mutBinds ρ
  hcur_rest : ∀ ρ, (popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τ a_ret cur).2.nestedMutBinds ρ = cur.nestedMutBinds ρ ∧
    (popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τ a_ret cur).2.compoundShrBinds ρ = cur.compoundShrBinds ρ ∧
    (popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τ a_ret cur).2.projMutBinds ρ = cur.projMutBinds ρ ∧
    (popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τ a_ret cur).2.nestedProjMutBinds ρ = cur.nestedProjMutBinds ρ
  hmut_m : ∀ ρ, List.Forall₂ (CallRetMutMatch sc.env wc'.L) ((A_sub ρ).flatMap absInKeysOfEntry) (mutPopped ρ)
  hsub_u : ∀ x ∈ usedPhys, x ∈ usedPhys'
  hf_inv' : CallStage6FreshInv sc Ω wc' usedPhys'
  hframe : CallStage6WCFrame sc Ω wc wc'
  hL_fr : ∀ ℓ, v_ret.containsLoan ℓ = false → (∀ ρ e, e ∈ A_sub ρ → e.containsLoan ℓ = false) → wc'.L ℓ = wc.L ℓ
  hΓ_fr : ∀ σ, v_ret.containsSym σ = false → (∀ ρ e, e ∈ A_sub ρ → e.containsSym σ = false) → wc'.Γ.get? σ = wc.Γ.get? σ
  hvsb_fr : ∀ s, v_ret.containsSym s = false → (∀ ρ e, e ∈ A_sub ρ → e.containsSym s = false) → ∀ τ₀, wc'.vals_symB s τ₀ = wc.vals_symB s τ₀
  hS_fr : ∀ ℓp ∈ usedPhys, wc'.S.get? ℓp = wc.S.get? ℓp
  hp_mem : ∀ x ∈ pending, .loanShr x.ℓ_root x.snap ∈ A_sub x.ρ
  hp_cov : ∀ ρ ℓ sn, .loanShr ℓ sn ∈ A_sub ρ → ∃ x ∈ pending, x.ρ = ρ ∧ x.ℓ_root = ℓ
  hp_cnt : ∀ ρ, (pending.filter (·.ρ == ρ)).length = (A_sub ρ).countP (fun | .loanShr _ _ => true | _ => false)
  hp_ndr : (pending.map (·.ℓ_root)).Nodup
  hp_ndp : (pending.map (·.ℓ_phys)).Nodup
  hp_fr : ∀ x ∈ pending, x.ℓ_phys ∉ usedPhys ∧ ∀ eg ∈ sc.sglob.entries, x.ℓ_phys ≠ eg.staticLoan
  hbind : ∀ σ τ', SymValContainsSymTy σ τ' v_ret →
    ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ' = some H) (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier τ'),
      wc'.Γ.Binds σ H a_hi ∧ bind_vals σ τ' = some a_l1 ∧
      wc'.vals_symB σ τ' = some a_l1 ∧ sc.bridge.rel τ' H hres a_l1 a_hi
  hS_pin : ∀ ρ ℓ sn, .loanShr ℓ sn ∈ A_sub ρ → wc'.L ℓ ∈ usedPhys' ∧ ∃ pin, wc'.S.get? (wc'.L ℓ) = some pin ∧ pin.ownsSnap = true ∧ pin.isScaledHi = true ∧ pin.isCallRetHi = true
  hΓ_A : ∀ ρ ℓ σ τ', .loanShr ℓ (.sym σ τ') ∈ A_sub ρ →
    ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ' = some H) (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier τ'),
      wc'.Γ.Binds σ H a_hi ∧ bind_vals σ τ' = some a_l1 ∧
      wc'.vals_symB σ τ' = some a_l1 ∧ sc.bridge.rel τ' H hres a_l1 a_hi ∧
      ∀ τ₀, wc'.vals_symB σ τ₀ = bind_vals σ τ₀
  hvsb_A : ∀ σ τ', (∃ ρ, .loanShr 0 (.sym σ τ') ∈ A_sub ρ ∨ ∃ ℓ, .loanShr ℓ (.sym σ τ') ∈ A_sub ρ) →
    ∀ a_l1, bind_vals σ τ' = some a_l1 → wc'.vals_symB σ τ' = some a_l1
  hnsb : v_ret.hasNoSymB = true

private noncomputable def CallStage6StepPost
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState)
    (mainPairs : List (RegionVar × AbsId)) (A_top : RegionVar → List AbsProjEntry)
    (regs : List RegionVar) (env : SymExecEnv sc.ctx) (wc : CharonStateWitCore sc γt Ω env)
    (usedPhys : List LLBC.Loan) (cur : CallBindCursor T GF Eff pc)
    (τ : SymTy) (v_ret : SymVal) (A_sub : RegionVar → List AbsProjEntry)
    (a_ret : sc.ctx.carrier τ) (rv : MrValue) (ty_ret : _root_.MiniRust.Ty) : IProp GF :=
  iprop(∃ (wc' : CharonStateWitCore sc γt Ω (env.withVals (bindProjOutput sc.ctx mainPairs A_top τ v_ret a_ret)))
      (usedPhys' : List LLBC.Loan) (pending : List (PendingRetAbsShr T GF Eff pc wc'.L wc'.S γt))
      (shrPopped : RegionVar → List (ShrPlaceBind T GF Eff pc)) (mutPopped : RegionVar → List (MutPlaceBind T GF Eff pc)),
    ⌜CallStage6StepPure sc γt Ω env wc usedPhys cur τ v_ret A_sub a_ret
      (bindProjOutput sc.ctx mainPairs A_top τ v_ret a_ret env.vals)
      (env.withVals (bindProjOutput sc.ctx mainPairs A_top τ v_ret a_ret))
      wc' usedPhys' pending shrPopped mutPopped⌝ ∗
    CharonStateCoreBody (sc := sc) γt γf fr Ω (env.withVals (bindProjOutput sc.ctx mainPairs A_top τ v_ret a_ret)) wc' ∗
    PendingRetAbsShrToks pending ∗
    ([∗list] ρ ∈ regs, ⌜ρ ≠ .erased⌝ -∗
      ([∗list] x ∈ pending.filter (·.ρ == ρ), x.pin.tokOf γt 1 x.ℓ_phys) -∗
      ([∗list] b ∈ shrPopped ρ, (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u)) ∗
    ([∗list] _ρ ∈ ([] : List RegionVar), emp) ∗
    □ (∀ ρ : RegionVar, [∗list] b ∈ mutPopped ρ, (b.loan ↦addr b.place) ∗ PlaceInboundsFor b.H_in b.place) ∗
    CallRetPlaceWand sc.env sc.ctx wc'.L wc'.Γ wc'.Γ_symB wc'.S γt (BorShrFracMap.const 1) v_ret τ rv ty_ret)

private structure CallStage6ListStepPure
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (Ω : SymState)
    (env : SymExecEnv sc.ctx) (wc : CharonStateWitCore sc γt Ω env) (usedPhys : List LLBC.Loan)
    (cur : CallBindCursor T GF Eff pc) (τs : List SymTy) (vs : List SymVal)
    (A_sub : RegionVar → List AbsProjEntry) (as_ret : List (Σ t : SymTy, sc.ctx.carrier t))
    (bind_vals : SymValEnv sc.ctx) (env_out : SymExecEnv sc.ctx)
    (wc' : CharonStateWitCore sc γt Ω env_out)
    (usedPhys' : List LLBC.Loan) (pending : List (PendingRetAbsShr T GF Eff pc wc'.L wc'.S γt))
    (shrPopped : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (mutPopped : RegionVar → List (MutPlaceBind T GF Eff pc)) : Prop where
  hpop_ok : (popCallValListBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τs as_ret cur).1 = true
  hcur_sp : ∀ ρ, cur.shrBinds ρ = shrPopped ρ ++ (popCallValListBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τs as_ret cur).2.shrBinds ρ
  hcur_mp : ∀ ρ, cur.mutBinds ρ = mutPopped ρ ++ (popCallValListBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τs as_ret cur).2.mutBinds ρ
  hcur_rest : ∀ ρ, (popCallValListBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τs as_ret cur).2.nestedMutBinds ρ = cur.nestedMutBinds ρ ∧
    (popCallValListBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τs as_ret cur).2.compoundShrBinds ρ = cur.compoundShrBinds ρ ∧
    (popCallValListBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τs as_ret cur).2.projMutBinds ρ = cur.projMutBinds ρ ∧
    (popCallValListBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τs as_ret cur).2.nestedProjMutBinds ρ = cur.nestedProjMutBinds ρ
  hmut_m : ∀ ρ, List.Forall₂ (CallRetMutMatch sc.env wc'.L) ((A_sub ρ).flatMap absInKeysOfEntry) (mutPopped ρ)
  hsub_u : ∀ x ∈ usedPhys, x ∈ usedPhys'
  hf_inv' : CallStage6FreshInv sc Ω wc' usedPhys'
  hframe : CallStage6WCFrame sc Ω wc wc'
  hL_fr : ∀ ℓ, (∀ v ∈ vs, v.containsLoan ℓ = false) → (∀ ρ e, e ∈ A_sub ρ → e.containsLoan ℓ = false) → wc'.L ℓ = wc.L ℓ
  hΓ_fr : ∀ σ, (∀ v ∈ vs, v.containsSym σ = false) → (∀ ρ e, e ∈ A_sub ρ → e.containsSym σ = false) → wc'.Γ.get? σ = wc.Γ.get? σ
  hvsb_fr : ∀ s, (∀ v ∈ vs, v.containsSym s = false) → (∀ ρ e, e ∈ A_sub ρ → e.containsSym s = false) → ∀ τ₀, wc'.vals_symB s τ₀ = wc.vals_symB s τ₀
  hS_fr : ∀ ℓp ∈ usedPhys, wc'.S.get? ℓp = wc.S.get? ℓp
  hp_mem : ∀ x ∈ pending, .loanShr x.ℓ_root x.snap ∈ A_sub x.ρ
  hp_cov : ∀ ρ ℓ sn, .loanShr ℓ sn ∈ A_sub ρ → ∃ x ∈ pending, x.ρ = ρ ∧ x.ℓ_root = ℓ
  hp_cnt : ∀ ρ, (pending.filter (·.ρ == ρ)).length = (A_sub ρ).countP (fun | .loanShr _ _ => true | _ => false)
  hp_ndr : (pending.map (·.ℓ_root)).Nodup
  hp_ndp : (pending.map (·.ℓ_phys)).Nodup
  hp_fr : ∀ x ∈ pending, x.ℓ_phys ∉ usedPhys ∧ ∀ eg ∈ sc.sglob.entries, x.ℓ_phys ≠ eg.staticLoan
  hbind : ∀ v ∈ vs, ∀ σ τ', SymValContainsSymTy σ τ' v →
    ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ' = some H) (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier τ'),
      wc'.Γ.Binds σ H a_hi ∧ bind_vals σ τ' = some a_l1 ∧
      wc'.vals_symB σ τ' = some a_l1 ∧ sc.bridge.rel τ' H hres a_l1 a_hi
  hS_pin : ∀ ρ ℓ sn, .loanShr ℓ sn ∈ A_sub ρ → wc'.L ℓ ∈ usedPhys' ∧ ∃ pin, wc'.S.get? (wc'.L ℓ) = some pin ∧ pin.ownsSnap = true ∧ pin.isScaledHi = true ∧ pin.isCallRetHi = true
  hΓ_A : ∀ ρ ℓ σ τ', .loanShr ℓ (.sym σ τ') ∈ A_sub ρ →
    ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ' = some H) (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier τ'),
      wc'.Γ.Binds σ H a_hi ∧ bind_vals σ τ' = some a_l1 ∧
      wc'.vals_symB σ τ' = some a_l1 ∧ sc.bridge.rel τ' H hres a_l1 a_hi ∧
      ∀ τ₀, wc'.vals_symB σ τ₀ = bind_vals σ τ₀
  hvsb_A : ∀ σ τ', (∃ ρ, .loanShr 0 (.sym σ τ') ∈ A_sub ρ ∨ ∃ ℓ, .loanShr ℓ (.sym σ τ') ∈ A_sub ρ) →
    ∀ a_l1, bind_vals σ τ' = some a_l1 → wc'.vals_symB σ τ' = some a_l1
  hnsb : ∀ v ∈ vs, v.hasNoSymB = true

private noncomputable def CallStage6ListStepPost
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState)
    (mainPairs : List (RegionVar × AbsId)) (A_top : RegionVar → List AbsProjEntry)
    (regs : List RegionVar) (env : SymExecEnv sc.ctx) (wc : CharonStateWitCore sc γt Ω env)
    (usedPhys : List LLBC.Loan) (cur : CallBindCursor T GF Eff pc)
    (τs : List SymTy) (vs : List SymVal) (A_sub : RegionVar → List AbsProjEntry)
    (as_ret : List (Σ t : SymTy, sc.ctx.carrier t)) (mrs : List (MrValue × _root_.MiniRust.Ty)) : IProp GF :=
  iprop(∃ (wc' : CharonStateWitCore sc γt Ω (env.withVals (bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top τs vs as_ret)))
      (usedPhys' : List LLBC.Loan) (pending : List (PendingRetAbsShr T GF Eff pc wc'.L wc'.S γt))
      (shrPopped : RegionVar → List (ShrPlaceBind T GF Eff pc)) (mutPopped : RegionVar → List (MutPlaceBind T GF Eff pc)),
    ⌜CallStage6ListStepPure sc γt Ω env wc usedPhys cur τs vs A_sub as_ret
      (bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top τs vs as_ret env.vals)
      (env.withVals (bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top τs vs as_ret))
      wc' usedPhys' pending shrPopped mutPopped⌝ ∗
    CharonStateCoreBody (sc := sc) γt γf fr Ω (env.withVals (bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top τs vs as_ret)) wc' ∗
    PendingRetAbsShrToks pending ∗
    ([∗list] ρ ∈ regs, ⌜ρ ≠ .erased⌝ -∗
      ([∗list] x ∈ pending.filter (·.ρ == ρ), x.pin.tokOf γt 1 x.ℓ_phys) -∗
      ([∗list] b ∈ shrPopped ρ, (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u)) ∗
    □ (∀ ρ : RegionVar, [∗list] b ∈ mutPopped ρ, (b.loan ↦addr b.place) ∗ PlaceInboundsFor b.H_in b.place) ∗
    ([∗list] p ∈ vs.zip (τs.zip mrs),
      CallRetPlaceWand sc.env sc.ctx wc'.L wc'.Γ wc'.Γ_symB wc'.S γt (BorShrFracMap.const 1) p.1 p.2.1 p.2.2.1 p.2.2.2))

private theorem projOutputDag_bind_symbolic
    (sc : CharonStateCtx T GF Eff pc krate fd) (retBridge : CallRetPlaceBridge GF sc.env)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω : SymState} (mainPairs : List (RegionVar × AbsId)) (A_top : RegionVar → List AbsProjEntry)
    (regs : List RegionVar) (env : SymExecEnv sc.ctx) (wc : CharonStateWitCore sc γt Ω env)
    (usedPhys : List LLBC.Loan) (hf_inv : CallStage6FreshInv sc Ω wc usedPhys)
    (cur : CallBindCursor T GF Eff pc)
    {τ : SymTy} {σ : SymId} (hnoBor : τ.hasBorrows = false) (hfreshSym : Ω.SymFresh σ)
    (hsb_sym_evac : ∀ σ₀ e, wc.Γ_symB.get? σ₀ = some e →
      ∀ s, ((SymVal.sym σ τ).containsSym s = true ∨ ∃ (_ : RegionVar), ∃ a_e ∈ ([] : List AbsProjEntry), a_e.containsSym s = true) →
      e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀)
    (a_ret : sc.ctx.carrier τ) (rv : MrValue) (ty_ret : _root_.MiniRust.Ty) :
    CharonStateCoreBody (sc := sc) γt γf fr Ω env wc -∗
    ownCallValCore sc.env sc.ctx sc.bridge OpaqueBorrowAdtSpec.empty γt 32 false τ a_ret rv ty_ret cur -∗
    |={⊤}=> CallStage6StepPost sc γt γf fr Ω mainPairs A_top regs env wc usedPhys cur τ (.sym σ τ) (fun _ => []) a_ret rv ty_ret := by
  unfold CallStage6StepPost
  iintro Hbody Hown; irevert Hown
  rw [callArgs_ownCallValCore_borrowFree sc.env sc.ctx sc.bridge γt τ a_ret rv ty_ret cur hnoBor]
  dsimp only [OwnBorrowFreeArg]; split
  · iintro %hf; cases hf
  · rename_i H hres; iintro Hown
    icases Hown with ⟨%a_hi, %⟨rfl, hrel⟩, Hhi⟩
    let Γ' := wc.Γ.insert σ H a_hi; let env' := env.insertVal σ τ a_ret
    let vals_symB' := wc.vals_symB.syncAndInsert env.vals σ τ a_ret
    have hevac_σ : ∀ σ₀ e, wc.Γ_symB.get? σ₀ = some e →
        e.valSym.containsSym σ = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy σ τ₀ := fun σ₀ e hg =>
      hsb_sym_evac σ₀ e hg σ (Or.inl (by simp [SymVal.containsSym]))
    have henv_eq : env.withVals (bindProjOutput sc.ctx mainPairs A_top τ (.sym σ τ) a_ret) = env' := by
      simp only [env', bindProjOutput, SymExecEnv.insertVal, SymExecEnv.withVals]
    rw [henv_eq]
    icases call_coreBody_extract_stage6 sc γt γf fr Ω env wc $$ Hbody with ⟨%⟨hcoh_pre, hsb_pre⟩, %hsr_pre, #Hlb, Hbody0⟩
    have ⟨hcoh', hsbLeaf', hΓ_old, hv_old, hsync_ne, hvsb_old, hsb_ext⟩ :=
      callRet_leaf_insert_coherences sc env wc usedPhys σ τ a_ret H a_hi wc.L wc.S hcoh_pre hsb_pre
        hf_inv.hsb_old hfreshSym (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ h => h) (fun _ _ _ => rfl) hevac_σ
    have hbag_tr0 : (∀ w ∈ wc.callShrBag.wands, (∀ p ∈ w.retLoans, wc.L p.1 = wc.L p.1 ∧ wc.L p.1 ∈ usedPhys) ∧
        (∀ p ∈ w.retCollected, wc.L p.1 = wc.L p.1 ∧ wc.L p.1 ∈ usedPhys) ∧
        (∀ p ∈ w.parkedIn, wc.L p.ℓ_in = wc.L p.ℓ_in ∧ wc.L p.ℓ_in ∈ usedPhys)) ∧
        (∀ r ∈ wc.callShrBag.relays, wc.L r.ℓ_root = wc.L r.ℓ_root ∧ r.ℓ_phys ∈ usedPhys) :=
      ⟨fun w hw => ⟨fun p hp => ⟨rfl, (hf_inv.hbag_used.1 w hw).1 p hp⟩,
        fun p hp => ⟨rfl, (hf_inv.hbag_used.1 w hw).2.1 p hp⟩, fun p hp => ⟨rfl, (hf_inv.hbag_used.1 w hw).2.2 p hp⟩⟩,
       fun r hr => ⟨rfl, hf_inv.hbag_used.2 r hr⟩⟩
    icases call_transport_charonStateCoreBody sc γt γf fr Ω env env' wc usedPhys wc.L Γ' vals_symB' wc.S wc.loanTy?
        hcoh' hsbLeaf' rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hΓ_old
        hv_old (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hf_inv.hL_used (fun _ _ _ _ _ _ h => h)
        hbag_tr0 hsr_pre hsb_ext (fun _ _ _ _ => ⟨rfl, rfl⟩) hf_inv.hdyn_old (fun _ _ => rfl) $$ Hbody0 Hlb with
      ⟨%wc', %⟨hL', hΓ', hΓB', hvsb', hS', han', happ', hfl', hfa', hfabs', hfabsf', hsb_f', hcs', hll', hla',
        hU', hsr', hec', hed', hsrq', hlt', hls', hret', hlsd', hasd', hpp', hextl', hbw', hbr', hbc', hba', hdyn'⟩, Hbody'⟩
    have hpop := popCallValBindsVal_borrowFree sc.ctx OpaqueBorrowAdtSpec.empty γt false τ a_ret cur hnoBor
    have hinv' : CallStage6FreshInv sc Ω wc' usedPhys :=
      { hL_used := fun ℓ hℓ => hL' ▸ hf_inv.hL_used ℓ hℓ, hret_used := fun r hr => hf_inv.hret_used r (hret' ▸ hr)
        hbag_used := callRet_hbag_used_transport hL' (fun _ hx => hx) hbw' hbr' hbag_tr0
        hdyn_old := fun p e hm => hdyn' ⟨p, e⟩ hm
        hsb_old := fun s e hs hg ℓ hℓ => let hh := hf_inv.hsb_old s e (hcs' ▸ hs) (hΓB' ▸ hg) ℓ hℓ; ⟨hh.1, hL' ▸ hh.2⟩
        hled_old := fun sn hsn ℓ hc => let hh := hf_inv.hled_old sn (hls' ▸ hsn) ℓ hc; ⟨hh.1, hL' ▸ hh.2⟩ }
    imodintro; iexists wc', usedPhys, [], (fun _ => []), (fun _ => [])
    isplitr
    · ipureintro
      refine ⟨by rw [hpop], fun _ => by rw [hpop]; rfl, fun _ => by rw [hpop]; rfl,
        fun _ => by rw [hpop]; exact ⟨rfl, rfl, rfl, rfl⟩,
        fun _ => .nil, fun _ hx => hx, hinv',
        ⟨han', happ', hΓB', hsb_f', hfl', hfa', hfabs', hfabsf', hcs', hll', hla', hU', hsr', hec', hed',
          hsrq', hls', hret', hlsd', hasd', hpp', hextl', hbw', hbr', hbc', hba', hdyn'⟩,
        fun _ _ _ => congrFun hL' _, fun σ₀ hv _ => by
          have hne : σ₀ ≠ σ := fun he => by subst he; simp [SymVal.containsSym] at hv
          rw [hΓ']; exact SymValTypedEnv.get?_insert_ne wc.Γ hne H a_hi,
        fun s hs _ τ₀ => by
          have hne : s ≠ σ := fun he => by subst he; simp [SymVal.containsSym] at hs
          rw [hvsb']; exact hsync_ne τ₀ hne,
        fun _ _ => (by rw [hS']), fun _ hx => (by cases hx), fun _ _ _ h => (by cases h),
        fun _ => rfl, List.nodup_nil, List.nodup_nil, fun _ hx => (by cases hx),
        fun σ' τ' hs => (by cases hs with | sym =>
          refine ⟨H, hres, a_hi, a_ret, hΓ' ▸ SymValTypedEnv.binds_insert_self wc.Γ σ H a_hi,
            by simp [bindProjOutput, SymValEnv.insert_self], by rw [hvsb']; exact SymValEnv.insert_self _ σ τ a_ret, hrel⟩),
        fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h),
        fun _ _ ⟨_, h⟩ => (by rcases h with h | ⟨_, h⟩ <;> cases h), by simp [SymVal.hasNoSymB]⟩
    isplitl [Hbody']; · iexact Hbody'
    isplitr; · unfold PendingRetAbsShrToks; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    isplitr; · iapply (call_bigSepL_of_mem fun _ _ => by iintro %_ _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
    isplitr; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    isplitr; · imodintro; iintro %_ρ; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · unfold CallRetPlaceWand; iintro %p_dest %destApp %hdst #Hinb Hpts _
      have hbn : wc'.Γ.Binds σ H a_hi := hΓ' ▸ SymValTypedEnv.binds_insert_self wc.Γ σ H a_hi
      iapply (retBridge.storeBorrowFree wc'.L wc'.Γ wc'.Γ_symB wc'.S γt (BorShrFracMap.const 1)
        p_dest σ τ destApp hres a_ret a_hi rv hdst hbn hrel) $$ Hinb Hpts Hhi

private theorem projOutputDag_bind_shared
    (sc : CharonStateCtx T GF Eff pc krate fd) (retBridge : CallRetPlaceBridge GF sc.env)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω : SymState} (hook : ProjRetCompoundHook T GF sc.env Ω)
    (mainPairs : List (RegionVar × AbsId)) (A_top : RegionVar → List AbsProjEntry)
    (regs : List RegionVar) (hregs_nd : regs.Nodup) (env : SymExecEnv sc.ctx) (wc : CharonStateWitCore sc γt Ω env)
    (usedPhys : List LLBC.Loan) (hf_inv : CallStage6FreshInv sc Ω wc usedPhys)
    (cur : CallBindCursor T GF Eff pc)
    {ρ : RegionVar} {τ_in : SymTy} {σ : SymId} {ℓ_r : LLBC.Loan}
    (hallow : hook.allowed (.ref ρ τ_in .Shared)) (hne : ρ ≠ .erased) (hnoBor : τ_in.hasBorrows = false)
    (hfr_sym : Ω.SymFresh σ) (hfr_loan : Ω.LoanFresh ℓ_r)
    (hA_match : ∀ r ℓ sn, .loanShr ℓ sn ∈ (if r == ρ then [AbsProjEntry.loanShr ℓ_r (.sym σ τ_in)] else []) →
      (A_top r).findSome? (fun | .loanShr ℓ' s => if ℓ' == ℓ then some s else none | _ => none) = some sn)
    (hns_v : ∀ ℓ, (SymVal.borrowShr ℓ_r τ_in).containsLoan ℓ = true → ∀ eg ∈ sc.sglob.entries, ℓ ≠ eg.staticLoan)
    (hns_A : ∀ r e, e ∈ (if r == ρ then [AbsProjEntry.loanShr ℓ_r (.sym σ τ_in)] else []) → ∀ ℓ, e.containsLoan ℓ = true →
      (Ω.LoanFresh ℓ ∧ ∀ eg ∈ sc.sglob.entries, ℓ ≠ eg.staticLoan))
    (hns_root : ∀ cfg, sc.dropRoot? = some cfg → ∀ ℓ, (SymVal.borrowShr ℓ_r τ_in).containsLoan ℓ = true → ℓ ≠ cfg.ptrLoan)
    (hsb_sym_evac : ∀ σ₀ e, wc.Γ_symB.get? σ₀ = some e →
      ∀ s, ((SymVal.borrowShr ℓ_r τ_in).containsSym s = true ∨
        ∃ r a_e, a_e ∈ (if r == ρ then [AbsProjEntry.loanShr ℓ_r (.sym σ τ_in)] else []) ∧ a_e.containsSym s = true) →
      e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀)
    (hbag_loan_evac : ∀ ℓ, ((SymVal.borrowShr ℓ_r τ_in).containsLoan ℓ = true ∨
        ∃ r a_e, a_e ∈ (if r == ρ then [AbsProjEntry.loanShr ℓ_r (.sym σ τ_in)] else []) ∧ a_e.containsLoan ℓ = true) →
      (∀ w ∈ wc.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ) ∧
        (∀ p ∈ w.retCollected, p.1 ≠ ℓ) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ)) ∧
      (∀ r ∈ wc.callShrBag.relays, r.ℓ_root ≠ ℓ))
    (a_ret : sc.ctx.carrier (.ref ρ τ_in .Shared)) (rv : MrValue) (ty_ret : _root_.MiniRust.Ty) :
    CharonStateCoreBody (sc := sc) γt γf fr Ω env wc -∗
    ownCallValCore sc.env sc.ctx sc.bridge OpaqueBorrowAdtSpec.empty γt 32 false (.ref ρ τ_in .Shared) a_ret rv ty_ret cur -∗
    |={⊤}=> CallStage6StepPost sc γt γf fr Ω mainPairs A_top regs env wc usedPhys cur
        (.ref ρ τ_in .Shared) (.borrowShr ℓ_r τ_in) (fun r => if r == ρ then [AbsProjEntry.loanShr ℓ_r (.sym σ τ_in)] else []) a_ret rv ty_ret := by
  unfold CallStage6StepPost
  iintro Hbody Hown; irevert Hown
  rw [callArgs_ownCallValCore_ref_shr sc.env sc.ctx sc.bridge γt ρ τ_in a_ret rv ty_ret cur hnoBor]
  split
  · iintro %hf; cases hf
  · rename_i b_ret hpop; split
    · iintro %hf; cases hf
    · rename_i H_in hres; iintro Hown
      icases Hown with ⟨%hH, %⟨rfl, rfl, hal, _, _, hrel⟩, #Haddr_ret, Hshr_ret, #Hinb_ret⟩
      by_cases huns : isUnsizedTarget sc.env τ_in = true
      · exact False.elim (hook.onUnsizedRefRet hnoBor huns (Or.inr hallow))
      · have huns_f : isUnsizedTarget sc.env τ_in = false := Bool.eq_false_iff.mpr huns
        imod (alloc_fresh_phys_root_loan sc.sglob usedPhys b_ret.place ⊤) with
          ⟨%ℓ_phys, %⟨hnot_used, hnot_sg⟩, #Haddr_phys⟩
        let pin : ShrLoanPinEntry T GF Eff pc := .hi b_ret.H_in b_ret.a_hi b_ret.w b_ret.u (some b_ret.q)
        let L' : LLBC.Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ_r then ℓ_phys else wc.L ℓ'
        let Γ' : SymValTypedEnv T GF Eff pc := wc.Γ.insert σ H_in (hH ▸ b_ret.a_hi)
        let S' : ShrLoanPin T GF Eff pc := wc.S.insertEntry ℓ_phys pin
        let loanTy?' : LLBC.Loan → Option _root_.MiniRust.Ty := fun ℓ' =>
          if ℓ' == ℓ_phys then some H_in.semInterp.resolvedTy.ty else wc.loanTy? ℓ'
        let a_in_τ : sc.ctx.carrier τ_in := cast (sc.ctx.carrier_ref ρ τ_in .Shared) a_ret
        let env' := env.insertVal σ τ_in a_in_τ
        let vals_symB' := wc.vals_symB.syncAndInsert env.vals σ τ_in a_in_τ
        have hA_find := hA_match ρ ℓ_r (.sym σ τ_in) (by simp)
        have hbind_eq : bindProjOutput sc.ctx mainPairs A_top (.ref ρ τ_in .Shared) (.borrowShr ℓ_r τ_in) a_ret =
            bindProjOutput sc.ctx mainPairs A_top τ_in (.sym σ τ_in) a_in_τ :=
          funext fun Γ₀ => call_bindProjOutput_refShr hne hA_find a_ret Γ₀
        have henv_eq : env.withVals (bindProjOutput sc.ctx mainPairs A_top (.ref ρ τ_in .Shared) (.borrowShr ℓ_r τ_in) a_ret) = env' := by
          rw [hbind_eq]; simp only [env', bindProjOutput, SymExecEnv.insertVal, SymExecEnv.withVals]
        rw [henv_eq]
        have hL_old : ∀ ℓ ∈ Ω.allLoans, L' ℓ = wc.L ℓ := fun ℓ hℓ => by
          have hne_l : ℓ ≠ ℓ_r := fun h => hfr_loan ((mem_allLoans_iff_containsLoan Ω ℓ_r).mp (h ▸ hℓ))
          simp [L', hne_l]
        have hL_sg : ∀ eg ∈ sc.sglob.entries, L' eg.staticLoan = wc.L eg.staticLoan := fun eg heg => by
          have hne_l : eg.staticLoan ≠ ℓ_r := fun h => hns_v ℓ_r (by simp [SymVal.containsLoan]) eg heg h.symm
          simp [L', hne_l]
        have hL_root : ∀ cfg, sc.dropRoot? = some cfg → L' cfg.ptrLoan = wc.L cfg.ptrLoan := fun cfg hcfg => by
          have hne_l : cfg.ptrLoan ≠ ℓ_r := fun h => hns_root cfg hcfg ℓ_r (by simp [SymVal.containsLoan]) h.symm
          simp [L', hne_l]
        have hS_used_ne : ∀ ℓp ∈ usedPhys, S'.get? ℓp = wc.S.get? ℓp := fun ℓp hℓp =>
          ShrLoanPin.get?_insertEntry_ne wc.S (fun (h : ℓp = ℓ_phys) => hnot_used (h ▸ hℓp)) pin
        have hS_sg : ∀ eg ∈ sc.sglob.entries, S'.get? eg.staticLoan = wc.S.get? eg.staticLoan := fun eg heg =>
          ShrLoanPin.get?_insertEntry_ne wc.S (hnot_sg eg heg).symm pin
        have hS_pin_old : ∀ ℓ ∈ Ω.allLoans, ∀ H a w u, S'.Pins (L' ℓ) H a w u → wc.S.Pins (wc.L ℓ) H a w u := fun ℓ hℓ H a w u hp => by
          unfold ShrLoanPin.Pins at hp ⊢
          rw [hL_old ℓ hℓ, hS_used_ne (wc.L ℓ) (hf_inv.hL_used ℓ hℓ)] at hp; exact hp
        have hevac_σ : ∀ σ₀ e, wc.Γ_symB.get? σ₀ = some e →
            e.valSym.containsSym σ = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy σ τ₀ := fun σ₀ e hg =>
          hsb_sym_evac σ₀ e hg σ (Or.inr ⟨ρ, .loanShr ℓ_r (.sym σ τ_in), by simp, by simp [AbsProjEntry.containsSym, SymVal.containsSym]⟩)
        have hbag_ℓr := hbag_loan_evac ℓ_r (Or.inl (by simp [SymVal.containsLoan]))
        have hbag_used' : (∀ w ∈ wc.callShrBag.wands,
              (∀ p ∈ w.retLoans, L' p.1 = wc.L p.1 ∧ wc.L p.1 ∈ usedPhys) ∧
              (∀ p ∈ w.retCollected, L' p.1 = wc.L p.1 ∧ wc.L p.1 ∈ usedPhys) ∧
              (∀ p ∈ w.parkedIn, L' p.ℓ_in = wc.L p.ℓ_in ∧ wc.L p.ℓ_in ∈ usedPhys)) ∧
            (∀ r ∈ wc.callShrBag.relays, L' r.ℓ_root = wc.L r.ℓ_root ∧ r.ℓ_phys ∈ usedPhys) :=
          ⟨fun w hw => ⟨fun p hp => ⟨by simp [L', (hbag_ℓr.1 w hw).1 p hp], (hf_inv.hbag_used.1 w hw).1 p hp⟩,
            fun p hp => ⟨by simp [L', (hbag_ℓr.1 w hw).2.1 p hp], (hf_inv.hbag_used.1 w hw).2.1 p hp⟩,
            fun p hp => ⟨by simp [L', (hbag_ℓr.1 w hw).2.2 p hp], (hf_inv.hbag_used.1 w hw).2.2 p hp⟩⟩,
           fun r hr => ⟨by simp [L', hbag_ℓr.2 r hr], hf_inv.hbag_used.2 r hr⟩⟩
        icases call_coreBody_extract_stage6 sc γt γf fr Ω env wc $$ Hbody with ⟨%⟨hcoh_pre, hsb_pre⟩, %hsr_pre, #Hlb, Hbody0⟩
        have ⟨hcoh', hsbLeaf', hΓ_old, hv_old, hsync_ne, hvsb_old, hsb_ext⟩ :=
          callRet_leaf_insert_coherences sc env wc usedPhys σ τ_in a_in_τ H_in (hH ▸ b_ret.a_hi) L' S' hcoh_pre hsb_pre
            hf_inv.hsb_old hfr_sym hL_sg hL_old hS_pin_old (fun ℓ hℓ hu => by rw [hL_old ℓ hℓ, hS_used_ne _ hu]) hevac_σ
        have hled_S : ∀ sn ∈ wc.ledSnaps, ∀ ℓ, (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) →
            L' ℓ = wc.L ℓ ∧ S'.get? (L' ℓ) = wc.S.get? (wc.L ℓ) := fun sn hsn ℓ hlr => by
          have hm := hf_inv.hled_old sn hsn ℓ hlr
          exact ⟨hL_old ℓ hm.1, by rw [hL_old ℓ hm.1, hS_used_ne (wc.L ℓ) hm.2]⟩
        have h_inb_eq : PlaceInboundsFor b_ret.H_in b_ret.place = PlaceInboundsForTy T H_in.semInterp.resolvedTy.ty b_ret.place := by
          unfold PlaceInboundsFor; rw [hH]
        irevert Hinb_ret; rw [h_inb_eq]; iintro #Hinb_ret
        ihave #Hlb' := LoanPlaceBounds.insert ℓ_phys H_in.semInterp.resolvedTy.ty b_ret.place hal $$ Hlb Haddr_phys Hinb_ret
        icases call_transport_charonStateCoreBody sc γt γf fr Ω env env' wc usedPhys L' Γ' vals_symB' S' loanTy?'
            hcoh' hsbLeaf' rfl rfl rfl hL_old hL_sg hL_root hΓ_old hv_old (fun _ _ => rfl)
            hS_used_ne hS_sg hf_inv.hL_used hS_pin_old hbag_used' (callRet_hsr_transport hsr_pre hL_old)
            hsb_ext hled_S hf_inv.hdyn_old (fun r hr => hS_used_ne r.2.1 (hf_inv.hret_used r hr)) $$ Hbody0 Hlb' with
          ⟨%wc', %⟨hL', hΓ', hΓB', hvsb', hS', han', happ', hfl', hfa', hfabs', hfabsf', hsb_f', hcs', hll', hla',
            hU', hsr', hec', hed', hsrq', hlt', hls', hret', hlsd', hasd', hpp', hextl', hbw', hbr', hbc', hba', hdyn'⟩, Hbody'⟩
        have hL_r : wc'.L ℓ_r = ℓ_phys := by rw [hL']; simp [L']
        have hS_p : wc'.S.get? ℓ_phys = some pin := by rw [hS']; exact ShrLoanPin.get?_insertEntry_self wc.S ℓ_phys pin
        let pend : PendingRetAbsShr T GF Eff pc wc'.L wc'.S γt :=
          { ρ := ρ, ℓ_root := ℓ_r, ℓ_phys := ℓ_phys, snap := .sym σ τ_in, τ_snap := τ_in
            pin := pin, hval := by simp [valToAbsEntries?], hL := hL_r, hS := hS_p }
        ihave Htok1 := hiLoanShrTok_of_shrHiPlace b_ret.H_in γt b_ret.q ℓ_phys b_ret.place b_ret.a_hi b_ret.w b_ret.u $$ Haddr_phys Hshr_ret
        have htok_eq : hiLoanShrTok b_ret.H_in γt b_ret.q ℓ_phys b_ret.a_hi b_ret.w b_ret.u = pend.pin.tokOf γt 1 pend.ℓ_phys := by
          dsimp only [pend, pin]; rw [ShrLoanPinEntry.tokOf_hi_scaled, optScaleQp, Qp.one_mul]
        have hpop_eq : popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false (.ref ρ τ_in .Shared) a_ret cur =
            (true, (popCallShrBind cur ρ).2) := by
          rw [popCallValBindsVal_ref_shr_borrowFree sc.ctx OpaqueBorrowAdtSpec.empty γt false ρ τ_in a_ret cur hnoBor]; simp [hpop]
        have hcur_sp : ∃ rest, cur.shrBinds ρ = b_ret :: rest ∧
            (popCallShrBind cur ρ).2 = { cur with shrBinds := fun r => if r == ρ then rest else cur.shrBinds r } := by
          rcases call_popCallShrBind_eq_none_or_some cur ρ with ⟨_, hn⟩ | ⟨b', rest, hbs, hs⟩
          · rw [hn] at hpop; cases hpop
          · rw [hs] at hpop; injection hpop with hbeq; subst hbeq; exact ⟨rest, hbs, congrArg Prod.snd hs⟩
        rcases hcur_sp with ⟨rest, hcur_ρ, hcur_next⟩
        let shrPop : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun r => if r == ρ then [b_ret] else []
        let usedPhys' := ℓ_phys :: usedPhys
        have hinv' : CallStage6FreshInv sc Ω wc' usedPhys' :=
          { hL_used := fun ℓ hℓ => .tail _ (by rw [hL', hL_old ℓ hℓ]; exact hf_inv.hL_used ℓ hℓ)
            hret_used := fun r hr => .tail _ (hf_inv.hret_used r (hret' ▸ hr))
            hbag_used := callRet_hbag_used_transport hL' (fun _ hx => .tail _ hx) hbw' hbr' hbag_used'
            hdyn_old := fun p e hm => hdyn' ⟨p, e⟩ hm
            hsb_old := fun s e hs hg ℓ hℓ => let hh := hf_inv.hsb_old s e (hcs' ▸ hs) (hΓB' ▸ hg) ℓ hℓ; ⟨hh.1, .tail _ (by rw [hL', hL_old ℓ hh.1]; exact hh.2)⟩
            hled_old := fun sn hsn ℓ hc => let hh := hf_inv.hled_old sn (hls' ▸ hsn) ℓ hc; ⟨hh.1, .tail _ (by rw [hL', hL_old ℓ hh.1]; exact hh.2)⟩ }
        imodintro; iexists wc', usedPhys', [pend], shrPop, (fun _ => [])
        isplitr
        · ipureintro
          refine ⟨by rw [hpop_eq], fun r => by dsimp only [shrPop]; rw [hpop_eq, hcur_next]; by_cases hrr : r = ρ <;> simp [hrr, hcur_ρ],
            fun r => by rw [hpop_eq, hcur_next]; rfl,
            fun r => by rw [hpop_eq, hcur_next]; exact ⟨rfl, rfl, rfl, rfl⟩,
            fun r => by by_cases hrr : r = ρ <;> simp [hrr, absInKeysOfEntry],
            fun _ hx => .tail _ hx, hinv',
            ⟨han', happ', hΓB', hsb_f', hfl', hfa', hfabs', hfabsf', hcs', hll', hla', hU', hsr', hec', hed',
              hsrq', hls', hret', hlsd', hasd', hpp', hextl', hbw', hbr', hbc', hba', hdyn'⟩,
            fun ℓ hv _ => by have hne_l : ℓ ≠ ℓ_r := fun h => by subst h; simp [SymVal.containsLoan] at hv
                             rw [hL']; simp [L', hne_l],
            fun σ₀ _ hA => by
              have hne_s : σ₀ ≠ σ := fun h => by subst h; have hc := hA ρ (.loanShr ℓ_r (.sym σ₀ τ_in)) (by simp); simp [AbsProjEntry.containsSym, SymVal.containsSym] at hc
              rw [hΓ']; exact SymValTypedEnv.get?_insert_ne wc.Γ hne_s H_in (hH ▸ b_ret.a_hi),
            fun s _ hA τ₀ => by
              have hne_s : s ≠ σ := fun h => by subst h; have hc := hA ρ (.loanShr ℓ_r (.sym s τ_in)) (by simp); simp [AbsProjEntry.containsSym, SymVal.containsSym] at hc
              rw [hvsb']; exact hsync_ne τ₀ hne_s,
            fun ℓp hℓp => hS' ▸ hS_used_ne ℓp hℓp,
            fun x hx => by simp only [List.mem_singleton] at hx; subst hx; dsimp only [pend]; simp,
            fun r ℓ sn hm => (by
              by_cases hrr : r = ρ
              · subst hrr; simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton, AbsProjEntry.loanShr.injEq] at hm
                rw [hm.1]; exact ⟨pend, .head _, rfl, rfl⟩
              · simp only [beq_false_of_ne hrr, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hm),
            fun r => by
              by_cases hrr : r = ρ
              · subst hrr; simp [pend]
              · simp [hrr, beq_false_of_ne (Ne.symm hrr), pend],
            by simp, by simp,
            fun x hx => (by simp only [List.mem_singleton] at hx; subst hx; exact ⟨hnot_used, hnot_sg⟩),
            fun _ _ hs => (by cases hs),
            fun r ℓ sn hm => (by
              by_cases hrr : r = ρ
              · subst hrr; simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton, AbsProjEntry.loanShr.injEq] at hm
                rw [hm.1, hL_r, hS_p]; exact ⟨.head _, pin, rfl, rfl, rfl, rfl⟩
              · simp only [beq_false_of_ne hrr, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hm),
            fun r ℓ σ₀ τ' he => (by
              by_cases hrr : r = ρ
              · subst hrr; simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton, AbsProjEntry.loanShr.injEq, SymVal.sym.injEq] at he
                rcases he with ⟨_, rfl, rfl⟩
                refine ⟨H_in, hres, hH ▸ b_ret.a_hi, a_in_τ, hΓ' ▸ SymValTypedEnv.binds_insert_self wc.Γ σ₀ H_in (hH ▸ b_ret.a_hi),
                  ?_, ?_, hrel, fun τ₀ => ?_⟩
                · rw [hbind_eq, bindProjOutput.eq_def]; exact SymValEnv.insert_self _ σ₀ τ' a_in_τ
                · rw [hvsb']; exact SymValEnv.insert_self _ σ₀ τ' a_in_τ
                · rw [hbind_eq, hvsb', bindProjOutput.eq_def]
                  by_cases hτ : τ₀ = τ'
                  · subst hτ; simp only [vals_symB', SymValEnv.syncAndInsert, SymValEnv.insert_self]
                  · have h_eq_lhs : (({ wc.vals_symB with sym := fun s' τ1 => if s' == σ₀ then env.vals s' τ1 else wc.vals_symB s' τ1 }).insert σ₀ τ' a_in_τ) σ₀ τ₀ =
                        (env.vals.insert σ₀ τ' a_in_τ) σ₀ τ₀ := by
                      rw [SymValEnv.insert_ne _ τ' τ₀ a_in_τ (Or.inr hτ), SymValEnv.insert_ne _ τ' τ₀ a_in_τ (Or.inr hτ)]; simp
                    exact h_eq_lhs
              · simp only [beq_false_of_ne hrr, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at he),
            fun σ' τ' h a_l1 hb => (by
              rcases h with ⟨r, hr⟩
              by_cases hrr : r = ρ
              · subst hrr; simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton, AbsProjEntry.loanShr.injEq, SymVal.sym.injEq] at hr
                rcases hr with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
                · rw [hbind_eq] at hb; rw [bindProjOutput.eq_def] at hb; simp only [SymValEnv.insert_self, Option.some.injEq] at hb
                  subst hb; rw [hvsb']; exact SymValEnv.insert_self _ σ' τ' a_in_τ
                · rw [hbind_eq] at hb; rw [bindProjOutput.eq_def] at hb; simp only [SymValEnv.insert_self, Option.some.injEq] at hb
                  subst hb; rw [hvsb']; exact SymValEnv.insert_self _ σ' τ' a_in_τ
              · simp only [beq_false_of_ne hrr, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, exists_false, _root_.or_self] at hr),
            by simp [SymVal.hasNoSymB]⟩
        isplitl [Hbody']; · iexact Hbody'
        isplitl [Htok1]; · unfold PendingRetAbsShrToks; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; rw [← htok_eq]; iexact Htok1
        isplitr
        · iapply (call_bigSepL_single_elem ρ iprop((b_ret.loan ↦addr b_ret.place) ∗ (ℓ_phys ↦addr b_ret.place)) _
            (by iintro ⟨#Ha_ret, #Ha_phys⟩ %_ Htoks
                irevert Htoks; simp only [shrPop, pend, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil]; iintro Htoks
                icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).mp $$ Htoks with Htk
                irevert Htk; rw [← htok_eq]; iintro Htk
                iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; isplitr; · iexact Ha_ret
                icases hiLoanShrTok_addr_agree b_ret.H_in γt b_ret.q ℓ_phys b_ret.place b_ret.a_hi b_ret.w b_ret.u $$ Ha_phys Htk with ⟨_, Hshr_out⟩
                iexact Hshr_out)
            (fun r hne_r => by
              iintro %_ _; simp only [shrPop, beq_false_of_ne hne_r, Bool.false_eq_true, ↓reduceIte]
              iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
            regs hregs_nd)
          iframe Haddr_ret Haddr_phys
        isplitr; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
        isplitr; · imodintro; iintro %_r; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
        · unfold CallRetPlaceWand; iintro %p_dest %destApp %hdst #Hinb Hpts Htok_ret
          have hS_get : wc'.S.get? (wc'.L ℓ_r) = some pin := by rw [hL_r, hS_p]
          have hF_get : (BorShrFracMap.const 1).get? [] ℓ_r = some 1 := rfl
          irevert Htok_ret; dsimp only [callRetShrLoans]; iintro Htok_ret
          icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).mp $$ Htok_ret with Htok_1
          irevert Htok_1; rw [hS_get]; iintro Htok_1
          iapply (retBridge.storeRefShr wc'.L wc'.Γ wc'.Γ_symB wc'.S γt (BorShrFracMap.const 1)
            p_dest b_ret.place ℓ_r ρ τ_in destApp (e_pin := pin) (q := 1) hdst hS_get hF_get huns_f) $$ Hinb Hpts [Haddr_phys] Htok_1
          rw [hL_r]; iexact Haddr_phys

private theorem projOutputDag_bind_mut
    (sc : CharonStateCtx T GF Eff pc krate fd) (retBridge : CallRetPlaceBridge GF sc.env)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω : SymState} (hook : ProjRetCompoundHook T GF sc.env Ω)
    (mainPairs : List (RegionVar × AbsId)) (A_top : RegionVar → List AbsProjEntry)
    (regs : List RegionVar) (env : SymExecEnv sc.ctx) (wc : CharonStateWitCore sc γt Ω env)
    (usedPhys : List LLBC.Loan) (hf_inv : CallStage6FreshInv sc Ω wc usedPhys)
    (cur : CallBindCursor T GF Eff pc)
    {ρ : RegionVar} {τ_in : SymTy} {σ : SymId} {ℓ_r : LLBC.Loan}
    (hallow : hook.allowed (.ref ρ τ_in .Mut)) (hne : ρ ≠ .erased) (hnoBor : τ_in.hasBorrows = false)
    (hfr_sym : Ω.SymFresh σ) (hfr_loan : Ω.LoanFresh ℓ_r)
    (hns_v : ∀ ℓ, (SymVal.borrowMut ℓ_r (.sym σ τ_in)).containsLoan ℓ = true → ∀ eg ∈ sc.sglob.entries, ℓ ≠ eg.staticLoan)
    (hns_root : ∀ cfg, sc.dropRoot? = some cfg → ∀ ℓ, (SymVal.borrowMut ℓ_r (.sym σ τ_in)).containsLoan ℓ = true → ℓ ≠ cfg.ptrLoan)
    (hsb_sym_evac : ∀ σ₀ e, wc.Γ_symB.get? σ₀ = some e →
      ∀ s, ((SymVal.borrowMut ℓ_r (.sym σ τ_in)).containsSym s = true ∨
        ∃ r a_e, a_e ∈ (if r == ρ then [AbsProjEntry.loanMut ℓ_r τ_in] else []) ∧ a_e.containsSym s = true) →
      e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀)
    (hbag_loan_evac : ∀ ℓ, ((SymVal.borrowMut ℓ_r (.sym σ τ_in)).containsLoan ℓ = true ∨
        ∃ r a_e, a_e ∈ (if r == ρ then [AbsProjEntry.loanMut ℓ_r τ_in] else []) ∧ a_e.containsLoan ℓ = true) →
      (∀ w ∈ wc.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ) ∧
        (∀ p ∈ w.retCollected, p.1 ≠ ℓ) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ)) ∧
      (∀ r ∈ wc.callShrBag.relays, r.ℓ_root ≠ ℓ))
    (a_ret : sc.ctx.carrier (.ref ρ τ_in .Mut)) (rv : MrValue) (ty_ret : _root_.MiniRust.Ty) :
    CharonStateCoreBody (sc := sc) γt γf fr Ω env wc -∗
    ownCallValCore sc.env sc.ctx sc.bridge OpaqueBorrowAdtSpec.empty γt 32 false (.ref ρ τ_in .Mut) a_ret rv ty_ret cur -∗
    |={⊤}=> CallStage6StepPost sc γt γf fr Ω mainPairs A_top regs env wc usedPhys cur
        (.ref ρ τ_in .Mut) (.borrowMut ℓ_r (.sym σ τ_in)) (fun r => if r == ρ then [AbsProjEntry.loanMut ℓ_r τ_in] else []) a_ret rv ty_ret := by
  unfold CallStage6StepPost
  iintro Hbody Hown; irevert Hown
  rw [callArgs_ownCallValCore_ref_mut sc.env sc.ctx sc.bridge γt ρ τ_in a_ret rv ty_ret cur hne hnoBor]
  split
  · iintro %hf; cases hf
  · rename_i b_ret hpop; split
    · iintro %hf; cases hf
    · rename_i H_in hres; iintro Hown
      icases Hown with ⟨%v_in_llbc, %a_hi, %⟨rfl, rfl, hal, hber, hnb_b, hH, hrel⟩, #Haddr_ret, Hhi_ret, #Hinb_ret⟩
      by_cases huns : isUnsizedTarget sc.env τ_in = true
      · exact False.elim (hook.onUnsizedRefRet hnoBor huns (Or.inl hallow))
      · have huns_f : isUnsizedTarget sc.env τ_in = false := Bool.eq_false_iff.mpr huns
        have hnsl_in : ∀ e_sl, ovsStripPatternsCore τ_in ≠ .slice e_sl := fun e_sl hsl => hook.onSliceRefRet hnoBor hsl hallow
        let L' : LLBC.Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ_r then b_ret.loan else wc.L ℓ'
        let Γ' : SymValTypedEnv T GF Eff pc := wc.Γ.insert σ H_in a_hi
        let a_in_τ : sc.ctx.carrier τ_in := cast (sc.ctx.carrier_ref ρ τ_in .Mut) a_ret
        let env' := env.insertVal σ τ_in a_in_τ
        let vals_symB' := wc.vals_symB.syncAndInsert env.vals σ τ_in a_in_τ
        have hbind_eq : bindProjOutput sc.ctx mainPairs A_top (.ref ρ τ_in .Mut) (.borrowMut ℓ_r (.sym σ τ_in)) a_ret =
            bindProjOutput sc.ctx mainPairs A_top τ_in (.sym σ τ_in) a_in_τ := funext fun Γ₀ => by
          rw [bindProjOutput.eq_def]
        have henv_eq : env.withVals (bindProjOutput sc.ctx mainPairs A_top (.ref ρ τ_in .Mut) (.borrowMut ℓ_r (.sym σ τ_in)) a_ret) = env' := by
          rw [hbind_eq]; simp only [env', bindProjOutput, SymExecEnv.insertVal, SymExecEnv.withVals]
        rw [henv_eq]
        have hL_old : ∀ ℓ ∈ Ω.allLoans, L' ℓ = wc.L ℓ := fun ℓ hℓ => by
          have hne_l : ℓ ≠ ℓ_r := fun h => hfr_loan ((mem_allLoans_iff_containsLoan Ω ℓ_r).mp (h ▸ hℓ))
          simp [L', hne_l]
        have hL_sg : ∀ eg ∈ sc.sglob.entries, L' eg.staticLoan = wc.L eg.staticLoan := fun eg heg => by
          have hne_l : eg.staticLoan ≠ ℓ_r := fun h => hns_v ℓ_r (by simp [SymVal.containsLoan]) eg heg h.symm
          simp [L', hne_l]
        have hL_root : ∀ cfg, sc.dropRoot? = some cfg → L' cfg.ptrLoan = wc.L cfg.ptrLoan := fun cfg hcfg => by
          have hne_l : cfg.ptrLoan ≠ ℓ_r := fun h => hns_root cfg hcfg ℓ_r (by simp [SymVal.containsLoan]) h.symm
          simp [L', hne_l]
        have hevac_σ : ∀ σ₀ e, wc.Γ_symB.get? σ₀ = some e →
            e.valSym.containsSym σ = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy σ τ₀ := fun σ₀ e hg =>
          hsb_sym_evac σ₀ e hg σ (Or.inl (by simp [SymVal.containsSym]))
        have hbag_ℓr := hbag_loan_evac ℓ_r (Or.inl (by simp [SymVal.containsLoan]))
        have hbag_used' : (∀ w ∈ wc.callShrBag.wands,
              (∀ p ∈ w.retLoans, L' p.1 = wc.L p.1 ∧ wc.L p.1 ∈ usedPhys) ∧
              (∀ p ∈ w.retCollected, L' p.1 = wc.L p.1 ∧ wc.L p.1 ∈ usedPhys) ∧
              (∀ p ∈ w.parkedIn, L' p.ℓ_in = wc.L p.ℓ_in ∧ wc.L p.ℓ_in ∈ usedPhys)) ∧
            (∀ r ∈ wc.callShrBag.relays, L' r.ℓ_root = wc.L r.ℓ_root ∧ r.ℓ_phys ∈ usedPhys) :=
          ⟨fun w hw => ⟨fun p hp => ⟨by simp [L', (hbag_ℓr.1 w hw).1 p hp], (hf_inv.hbag_used.1 w hw).1 p hp⟩,
            fun p hp => ⟨by simp [L', (hbag_ℓr.1 w hw).2.1 p hp], (hf_inv.hbag_used.1 w hw).2.1 p hp⟩,
            fun p hp => ⟨by simp [L', (hbag_ℓr.1 w hw).2.2 p hp], (hf_inv.hbag_used.1 w hw).2.2 p hp⟩⟩,
           fun r hr => ⟨by simp [L', hbag_ℓr.2 r hr], hf_inv.hbag_used.2 r hr⟩⟩
        icases call_coreBody_extract_stage6 sc γt γf fr Ω env wc $$ Hbody with ⟨%⟨hcoh_pre, hsb_pre⟩, %hsr_pre, #Hlb, Hbody0⟩
        have ⟨hcoh', hsbLeaf', hΓ_old, hv_old, hsync_ne, hvsb_old, hsb_ext⟩ :=
          callRet_leaf_insert_coherences sc env wc usedPhys σ τ_in a_in_τ H_in a_hi L' wc.S hcoh_pre hsb_pre
            hf_inv.hsb_old hfr_sym hL_sg hL_old (fun ℓ hℓ H a w u hp => by unfold ShrLoanPin.Pins at hp ⊢; rwa [hL_old ℓ hℓ] at hp)
            (fun ℓ hℓ _ => by rw [hL_old ℓ hℓ]) hevac_σ
        have hled_S : ∀ sn ∈ wc.ledSnaps, ∀ ℓ, (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) →
            L' ℓ = wc.L ℓ ∧ wc.S.get? (L' ℓ) = wc.S.get? (wc.L ℓ) := fun sn hsn ℓ hlr => by
          have hm := hf_inv.hled_old sn hsn ℓ hlr; exact ⟨hL_old ℓ hm.1, by rw [hL_old ℓ hm.1]⟩
        icases call_transport_charonStateCoreBody sc γt γf fr Ω env env' wc usedPhys L' Γ' vals_symB' wc.S wc.loanTy?
            hcoh' hsbLeaf' rfl rfl rfl hL_old hL_sg hL_root hΓ_old hv_old (fun _ _ => rfl)
            (fun _ _ => rfl) (fun _ _ => rfl) hf_inv.hL_used
            (fun ℓ hℓ H a w u hp => by unfold ShrLoanPin.Pins at hp ⊢; rwa [hL_old ℓ hℓ] at hp)
            hbag_used' (callRet_hsr_transport hsr_pre hL_old) hsb_ext hled_S hf_inv.hdyn_old (fun _ _ => rfl) $$ Hbody0 Hlb with
          ⟨%wc', %⟨hL', hΓ', hΓB', hvsb', hS', han', happ', hfl', hfa', hfabs', hfabsf', hsb_f', hcs', hll', hla',
            hU', hsr', hec', hed', hsrq', hlt', hls', hret', hlsd', hasd', hpp', hextl', hbw', hbr', hbc', hba', hdyn'⟩, Hbody'⟩
        have hpop_eq : popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false (.ref ρ τ_in .Mut) a_ret cur =
            (true, (popCallMutBind false cur ρ).2) := by
          rw [popCallValBindsVal_ref_mut_borrowFree sc.ctx OpaqueBorrowAdtSpec.empty γt false ρ τ_in a_ret cur hne hnoBor]; simp [hpop]
        have hcur_sp : ∃ rest, cur.mutBinds ρ = b_ret :: rest ∧
            (popCallMutBind false cur ρ).2 = { cur with mutBinds := fun r => if r == ρ then rest else cur.mutBinds r } := by
          rcases call_popCallMutBind_eq_none_or_some cur ρ with ⟨_, hn⟩ | ⟨b', rest, hbs, hs⟩
          · rw [hn] at hpop; cases hpop
          · rw [hs] at hpop; injection hpop with hbeq; subst hbeq; exact ⟨rest, hbs, congrArg Prod.snd hs⟩
        rcases hcur_sp with ⟨rest, hcur_ρ, hcur_next⟩
        let mutPop : RegionVar → List (MutPlaceBind T GF Eff pc) := fun r => if r == ρ then [b_ret] else []
        have hL_r : wc'.L ℓ_r = b_ret.loan := by rw [hL']; simp [L']
        have hinv' : CallStage6FreshInv sc Ω wc' usedPhys :=
          { hL_used := fun ℓ hℓ => by rw [hL', hL_old ℓ hℓ]; exact hf_inv.hL_used ℓ hℓ
            hret_used := fun r hr => hf_inv.hret_used r (hret' ▸ hr)
            hbag_used := callRet_hbag_used_transport hL' (fun _ hx => hx) hbw' hbr' hbag_used'
            hdyn_old := fun p e hm => hdyn' ⟨p, e⟩ hm
            hsb_old := fun s e hs hg ℓ hℓ => let hh := hf_inv.hsb_old s e (hcs' ▸ hs) (hΓB' ▸ hg) ℓ hℓ; ⟨hh.1, by rw [hL', hL_old ℓ hh.1]; exact hh.2⟩
            hled_old := fun sn hsn ℓ hc => let hh := hf_inv.hled_old sn (hls' ▸ hsn) ℓ hc; ⟨hh.1, by rw [hL', hL_old ℓ hh.1]; exact hh.2⟩ }
        imodintro; iexists wc', usedPhys, [], (fun _ => []), mutPop
        isplitr
        · ipureintro
          refine ⟨by rw [hpop_eq], fun r => by rw [hpop_eq, hcur_next]; rfl,
            fun r => by dsimp only [mutPop]; rw [hpop_eq, hcur_next]; by_cases hrr : r = ρ <;> simp [hrr, hcur_ρ],
            fun r => by rw [hpop_eq, hcur_next]; exact ⟨rfl, rfl, rfl, rfl⟩,
            fun r => by dsimp only [mutPop]; by_cases hrr : r = ρ
                        · subst hrr; simp only [beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, absInKeysOfEntry]
                          exact .cons ⟨ℓ_r, rfl, hL_r, hber, hnb_b, hnoBor, hal, huns_f, hnsl_in, hH ▸ hres⟩ .nil
                        · simp [beq_false_of_ne hrr],
            fun _ hx => hx, hinv',
            ⟨han', happ', hΓB', hsb_f', hfl', hfa', hfabs', hfabsf', hcs', hll', hla', hU', hsr', hec', hed',
              hsrq', hls', hret', hlsd', hasd', hpp', hextl', hbw', hbr', hbc', hba', hdyn'⟩,
            fun ℓ hv _ => by have hne_l : ℓ ≠ ℓ_r := fun h => by subst h; simp [SymVal.containsLoan] at hv
                             rw [hL']; simp [L', hne_l],
            fun σ₀ hv _ => by have hne_s : σ₀ ≠ σ := fun h => by subst h; simp [SymVal.containsSym] at hv
                              rw [hΓ']; exact SymValTypedEnv.get?_insert_ne wc.Γ hne_s H_in a_hi,
            fun s hs _ τ₀ => by have hne_s : s ≠ σ := fun h => by subst h; simp [SymVal.containsSym] at hs
                                rw [hvsb']; exact hsync_ne τ₀ hne_s,
            fun _ _ => (by rw [hS']), fun _ hx => (by cases hx),
            fun r _ _ h => (by by_cases hrr : r = ρ <;> simp [hrr] at h),
            fun r => (by by_cases hrr : r = ρ <;> simp [hrr]), List.nodup_nil, List.nodup_nil, fun _ hx => (by cases hx),
            fun σ' τ' hs => (by cases hs with | borrowMut hs' => cases hs' with | sym =>
              exact ⟨H_in, hres, a_hi, a_in_τ, hΓ' ▸ SymValTypedEnv.binds_insert_self wc.Γ σ H_in a_hi,
                by rw [hbind_eq]; simp only [bindProjOutput]; exact SymValEnv.insert_self _ σ τ_in a_in_τ,
                by rw [hvsb']; exact SymValEnv.insert_self _ σ τ_in a_in_τ, hrel⟩),
            fun r _ _ h => (by by_cases hrr : r = ρ <;> simp [hrr] at h),
            fun r _ _ _ h => (by by_cases hrr : r = ρ <;> simp [hrr] at h),
            fun _ _ ⟨r, h⟩ => (by by_cases hrr : r = ρ <;> simp [hrr] at h), by simp [SymVal.hasNoSymB]⟩
        isplitl [Hbody']; · iexact Hbody'
        isplitr; · unfold PendingRetAbsShrToks; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
        isplitr; · iapply (call_bigSepL_of_mem fun _ _ => by iintro %_ _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
        isplitr; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
        isplitr
        · imodintro; iintro %r; dsimp only [mutPop]; by_cases hrr : r = ρ
          · subst hrr; simp only [beq_self_eq_true, ↓reduceIte]
            iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
            have h_inb_eq : PlaceInboundsFor b_ret.H_in b_ret.place = PlaceInboundsFor H_in b_ret.place := by rw [hH]
            irevert Hinb_ret; rw [h_inb_eq]; iintro #Hinb_ret
            iframe Haddr_ret Hinb_ret
          · simp only [beq_false_of_ne hrr, Bool.false_eq_true, ↓reduceIte]
            iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
        · unfold CallRetPlaceWand; iintro %p_dest %destApp %hdst #Hinb Hpts _
          have hbn : wc'.Γ.Binds σ H_in a_hi := hΓ' ▸ SymValTypedEnv.binds_insert_self wc.Γ σ H_in a_hi
          dsimp only [callRetShrLoans]
          iapply (retBridge.storeRefMut wc'.L wc'.Γ wc'.Γ_symB wc'.S γt (BorShrFracMap.const 1)
            p_dest b_ret.place ℓ_r σ ρ τ_in destApp a_hi v_in_llbc hdst hres hbn huns_f) $$ Hinb Hpts [Haddr_ret] Hhi_ret Hinb_ret
          rw [hL_r]; iexact Haddr_ret

private theorem projOutputDag_bind_cons_combine
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω : SymState} (hook : ProjRetCompoundHook T GF sc.env Ω)
    (mainPairs : List (RegionVar × AbsId)) (A_top : RegionVar → List AbsProjEntry)
    (regs : List RegionVar) (env : SymExecEnv sc.ctx) (wc : CharonStateWitCore sc γt Ω env)
    (usedPhys : List LLBC.Loan) (cur : CallBindCursor T GF Eff pc)
    {τ' : SymTy} {τs : List SymTy} {v : SymVal} {vs_tl : List SymVal}
    {Ah Ph At Pt : RegionVar → List AbsProjEntry} {S_hd S_tl : List (LLBC.Loan × SymTy)}
    (hallow : ∀ t ∈ τ' :: τs, hook.allowed t)
    (hhd : ProjOutputDag Ω τ' v Ah Ph S_hd) (htl : ProjOutputDagList Ω τs vs_tl At Pt S_tl)
    (hdisj : DisjProjOutputDagList v Ah Ph vs_tl At Pt) (hS_sp : S_hd = [] ∧ S_tl = [])
    (hAm_tl : ∀ ρ ℓ sn, .loanShr ℓ sn ∈ At ρ →
      (A_top ρ).findSome? (fun | .loanShr ℓ' s => if ℓ' == ℓ then some s else none | _ => none) = some sn)
    (a_hd : sc.ctx.carrier τ') (as' : List (Σ t : SymTy, sc.ctx.carrier t))
    (mv_hd : MrValue) (ty_hd : _root_.MiniRust.Ty) (mrs' : List (MrValue × _root_.MiniRust.Ty))
    (wc₁ : CharonStateWitCore sc γt Ω (env.withVals (bindProjOutput sc.ctx mainPairs A_top τ' v a_hd)))
    (usedPhys₁ : List LLBC.Loan) (pend₁ : List (PendingRetAbsShr T GF Eff pc wc₁.L wc₁.S γt))
    (shrPop₁ : RegionVar → List (ShrPlaceBind T GF Eff pc)) (mutPop₁ : RegionVar → List (MutPlaceBind T GF Eff pc))
    (hm1 : CallStage6StepPure sc γt Ω env wc usedPhys cur τ' v Ah a_hd
      (bindProjOutput sc.ctx mainPairs A_top τ' v a_hd env.vals)
      (env.withVals (bindProjOutput sc.ctx mainPairs A_top τ' v a_hd))
      wc₁ usedPhys₁ pend₁ shrPop₁ mutPop₁)
    (wc₂ : CharonStateWitCore sc γt Ω ((env.withVals (bindProjOutput sc.ctx mainPairs A_top τ' v a_hd)).withVals
      (bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top τs vs_tl as')))
    (usedPhys₂ : List LLBC.Loan) (pend₂ : List (PendingRetAbsShr T GF Eff pc wc₂.L wc₂.S γt))
    (shrPop₂ : RegionVar → List (ShrPlaceBind T GF Eff pc)) (mutPop₂ : RegionVar → List (MutPlaceBind T GF Eff pc))
    (hm2 : CallStage6ListStepPure sc γt Ω (env.withVals (bindProjOutput sc.ctx mainPairs A_top τ' v a_hd)) wc₁ usedPhys₁
      (popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τ' a_hd cur).2 τs vs_tl At as'
      (bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top τs vs_tl as'
        (env.withVals (bindProjOutput sc.ctx mainPairs A_top τ' v a_hd)).vals)
      ((env.withVals (bindProjOutput sc.ctx mainPairs A_top τ' v a_hd)).withVals
        (bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top τs vs_tl as'))
      wc₂ usedPhys₂ pend₂ shrPop₂ mutPop₂) :
    CharonStateCoreBody (sc := sc) γt γf fr Ω ((env.withVals (bindProjOutput sc.ctx mainPairs A_top τ' v a_hd)).withVals
      (bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top τs vs_tl as')) wc₂ -∗
    PendingRetAbsShrToks pend₁ -∗ PendingRetAbsShrToks pend₂ -∗
    ([∗list] ρ ∈ regs, ⌜ρ ≠ .erased⌝ -∗
      ([∗list] x ∈ pend₁.filter (·.ρ == ρ), x.pin.tokOf γt 1 x.ℓ_phys) -∗
      ([∗list] b ∈ shrPop₁ ρ, (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u)) -∗
    ([∗list] ρ ∈ regs, ⌜ρ ≠ .erased⌝ -∗
      ([∗list] x ∈ pend₂.filter (·.ρ == ρ), x.pin.tokOf γt 1 x.ℓ_phys) -∗
      ([∗list] b ∈ shrPop₂ ρ, (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u)) -∗
    □ (∀ ρ : RegionVar, [∗list] b ∈ mutPop₁ ρ, (b.loan ↦addr b.place) ∗ PlaceInboundsFor b.H_in b.place) -∗
    □ (∀ ρ : RegionVar, [∗list] b ∈ mutPop₂ ρ, (b.loan ↦addr b.place) ∗ PlaceInboundsFor b.H_in b.place) -∗
    CallRetPlaceWand sc.env sc.ctx wc₁.L wc₁.Γ wc₁.Γ_symB wc₁.S γt (BorShrFracMap.const 1) v τ' mv_hd ty_hd -∗
    ([∗list] p ∈ vs_tl.zip (τs.zip mrs'),
      CallRetPlaceWand sc.env sc.ctx wc₂.L wc₂.Γ wc₂.Γ_symB wc₂.S γt (BorShrFracMap.const 1) p.1 p.2.1 p.2.2.1 p.2.2.2) -∗
    |={⊤}=> CallStage6ListStepPost sc γt γf fr Ω mainPairs A_top regs env wc usedPhys cur
        (τ' :: τs) (v :: vs_tl) (fun ρ => Ah ρ ++ At ρ) (⟨τ', a_hd⟩ :: as') ((mv_hd, ty_hd) :: mrs') := by
  unfold CallStage6ListStepPost
  iintro Hbody2 Htoks1 Htoks2 HshrW1 HshrW2 #HmutM1 #HmutM2 Hwand1 Hwands_tl
  let cur₁ := (popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τ' a_hd cur).2
  let env₁ := env.withVals (bindProjOutput sc.ctx mainPairs A_top τ' v a_hd)
  have henv_vals_eq : bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top (τ' :: τs) (v :: vs_tl) (⟨τ', a_hd⟩ :: as') env.vals =
      bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top τs vs_tl as' env₁.vals := by
    simp only [bindProjOutput.bindProjOutputList, ↓reduceDIte, env₁, SymExecEnv.withVals]; rfl
  have henv_list : env.withVals (bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top (τ' :: τs) (v :: vs_tl) (⟨τ', a_hd⟩ :: as')) =
      env₁.withVals (bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top τs vs_tl as') := by
    dsimp only [env₁, bindProjOutput.bindProjOutputList, SymExecEnv.withVals]; simp
  rw [henv_vals_eq, henv_list]
  have hp1_trL : ∀ x ∈ pend₁, wc₂.L x.ℓ_root = x.ℓ_phys := fun x hx => by
    have hsn := hm1.hp_mem x hx
    have hdisj_l := hdisj.2 x.ℓ_root (Or.inr (Or.inl ⟨x.ρ, .loanShr x.ℓ_root x.snap, hsn, by simp [AbsProjEntry.containsLoan]⟩))
    have hnv : ∀ u ∈ vs_tl, u.containsLoan x.ℓ_root = false := fun u hu => by
      have hf := hdisj_l.1; rw [List.any_eq_false] at hf; exact Bool.eq_false_iff.mpr fun ht => hf u hu ht
    have hnA : ∀ ρ e, e ∈ At ρ → e.containsLoan x.ℓ_root = false := fun ρ e he =>
      Bool.eq_false_iff.mpr fun ht => hdisj_l.2.1 ⟨ρ, e, he, ht⟩
    exact (hm2.hL_fr x.ℓ_root hnv hnA).trans x.hL
  have hp1_trS : ∀ x ∈ pend₁, wc₂.S.get? x.ℓ_phys = some x.pin := fun x hx => by
    have hsn := hm1.hp_mem x hx
    exact (hm2.hS_fr x.ℓ_phys (x.hL ▸ (hm1.hS_pin x.ρ x.ℓ_root x.snap hsn).1)).trans x.hS
  let pend₁_tr := pend₁.attach.map fun p => p.1.transport (hp1_trL p.1 p.2) (hp1_trS p.1 p.2)
  let pending := pend₁_tr ++ pend₂
  have htr_info := call_pending_filter_eq_append pend₁ hp1_trL hp1_trS
  have hL12_v : ∀ ℓ, v.containsLoan ℓ = true → wc₂.L ℓ = wc₁.L ℓ := fun ℓ hℓ => by
    have hdisj_l := hdisj.2 ℓ (Or.inl hℓ)
    exact hm2.hL_fr ℓ (fun u hu => by have hf := hdisj_l.1; rw [List.any_eq_false] at hf; exact Bool.eq_false_iff.mpr fun ht => hf u hu ht)
      (fun ρ e he => Bool.eq_false_iff.mpr fun ht => hdisj_l.2.1 ⟨ρ, e, he, ht⟩)
  have hΓ12_v : ∀ σ, v.containsSym σ = true → wc₂.Γ.get? σ = wc₁.Γ.get? σ := fun σ hσ => by
    have hdisj_s := hdisj.1 σ (Or.inl hσ)
    exact hm2.hΓ_fr σ (fun u hu => by have hf := hdisj_s.1; rw [List.any_eq_false] at hf; exact Bool.eq_false_iff.mpr fun ht => hf u hu ht)
      (fun ρ e he => Bool.eq_false_iff.mpr fun ht => hdisj_s.2.1 ⟨ρ, e, he, ht⟩)
  have hvsb12_v : ∀ s, v.containsSym s = true → ∀ τ₀, wc₂.vals_symB s τ₀ = wc₁.vals_symB s τ₀ := fun s hs τ₀ => by
    have hdisj_s := hdisj.1 s (Or.inl hs)
    exact hm2.hvsb_fr s (fun u hu => by have hf := hdisj_s.1; rw [List.any_eq_false] at hf; exact Bool.eq_false_iff.mpr fun ht => hf u hu ht)
      (fun ρ e he => Bool.eq_false_iff.mpr fun ht => hdisj_s.2.1 ⟨ρ, e, he, ht⟩) τ₀
  have hS12_ret : ∀ ℓ ∈ callRetShrLoans v, wc₂.L ℓ = wc₁.L ℓ ∧ wc₂.S.get? (wc₁.L ℓ) = wc₁.S.get? (wc₁.L ℓ) := by
    intro ℓ hℓ
    have hcv := mem_callRetShrLoans_containsLoan hℓ
    refine ⟨hL12_v ℓ hcv, ?_⟩
    obtain ⟨ρ, sn, hsn⟩ := call_projOutputDag_retShrLoans_in_A hook (hallow _ (.head _)) hhd hS_sp.1 ℓ hℓ
    exact hm2.hS_fr (wc₁.L ℓ) (hm1.hS_pin ρ ℓ sn hsn).1
  have hS12_v : ∀ ℓ, (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) →
      wc₂.S.get? (wc₂.L ℓ) = wc₁.S.get? (wc₁.L ℓ) := fun ℓ hlr => by
    rcases hlr with h1 | h2
    · rw [call_projOutputDag_no_loanShr hhd ℓ] at h1; cases h1
    · have hm := call_projOutputDag_borrowShrRes_mem_callRetShrLoans hhd hS_sp.1 ℓ h2
      have ⟨hL_eq, hS_eq⟩ := hS12_ret ℓ hm
      rw [hL_eq, hS_eq]
  let shrPop : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun r => shrPop₁ r ++ shrPop₂ r
  let mutPop : RegionVar → List (MutPlaceBind T GF Eff pc) := fun r => mutPop₁ r ++ mutPop₂ r
  have hmut1_m2 : ∀ ρ, List.Forall₂ (CallRetMutMatch sc.env wc₂.L) ((Ah ρ).flatMap absInKeysOfEntry) (mutPop₁ ρ) := by
    intro ρ
    suffices haux : ∀ (xs : List (BackSlotKey × SymTy)) (ys : List (MutPlaceBind T GF Eff pc)),
        (∀ p ∈ xs, p ∈ (Ah ρ).flatMap absInKeysOfEntry) →
        List.Forall₂ (CallRetMutMatch sc.env wc₁.L) xs ys →
        List.Forall₂ (CallRetMutMatch sc.env wc₂.L) xs ys from
      haux _ _ (fun _ h => h) (hm1.hmut_m ρ)
    intro xs ys hsub hf
    induction hf with
    | nil => exact .nil
    | @cons x y xs' ys' hxy _ ih =>
      refine .cons ?_ (ih fun z hz => hsub z (.tail _ hz))
      rcases hxy with ⟨ℓ, h1, h2, h3, h4, h4b, h5, h6, h7, h8⟩
      have hm_in := hsub x (.head _)
      rw [List.mem_flatMap] at hm_in; rcases hm_in with ⟨e, he, hp_in⟩
      have he_cl : e.containsLoan ℓ = true := by
        rcases (call_projOutputDag_inKeys_props hook (hallow _ (.head _)) hhd hS_sp.1).2.2.2 ρ e he with
          ⟨ℓ', ty', rfl, _⟩ | ⟨ℓ', σ', τ', rfl⟩
        · simp only [absInKeysOfEntry, List.mem_singleton] at hp_in; subst hp_in
          simp only [BackSlotKey.loan.injEq] at h1; subst h1; simp [AbsProjEntry.containsLoan]
        · simp [absInKeysOfEntry] at hp_in
      have hdisj_l := hdisj.2 ℓ (Or.inr (Or.inl ⟨ρ, e, he, he_cl⟩))
      have hL_eq : wc₂.L ℓ = wc₁.L ℓ :=
        hm2.hL_fr ℓ (fun u hu => by have hf := hdisj_l.1; rw [List.any_eq_false] at hf; exact Bool.eq_false_iff.mpr fun ht => hf u hu ht)
          (fun r e' he' => Bool.eq_false_iff.mpr fun ht => hdisj_l.2.1 ⟨r, e', he', ht⟩)
      exact ⟨ℓ, h1, hL_eq.trans h2, h3, h4, h4b, h5, h6, h7, h8⟩
  have hA_disj_shr : ∀ x ∈ pend₁, ∀ y ∈ pend₂, x.ℓ_root ≠ y.ℓ_root := fun x hx y hy heq => by
    have hsn1 := hm1.hp_mem x hx; have hsn2 := hm2.hp_mem y hy
    have hdl := hdisj.2 x.ℓ_root (Or.inr (Or.inl ⟨x.ρ, .loanShr x.ℓ_root x.snap, hsn1, by simp [AbsProjEntry.containsLoan]⟩))
    exact hdl.2.1 ⟨y.ρ, .loanShr y.ℓ_root y.snap, hsn2, by simp [heq, AbsProjEntry.containsLoan]⟩
  have hp_nd_r : (pending.map (·.ℓ_root)).Nodup := by
    dsimp only [pending]; rw [List.map_append, htr_info.1]
    refine List.nodup_append.mpr ⟨hm1.hp_ndr, hm2.hp_ndr, fun ℓ₁ h1 ℓ₂ h2 heq => ?_⟩
    rw [List.mem_map] at h1 h2; rcases h1 with ⟨x, hx, rfl⟩; rcases h2 with ⟨y, hy, rfl⟩
    exact hA_disj_shr x hx y hy heq
  have hp_nd_p : (pending.map (·.ℓ_phys)).Nodup := by
    dsimp only [pending]; rw [List.map_append, htr_info.2.1]
    refine List.nodup_append.mpr ⟨hm1.hp_ndp, hm2.hp_ndp, fun ℓp1 h1 ℓp2 h2 heq => ?_⟩
    rw [List.mem_map] at h1 h2; rcases h1 with ⟨x, hx, rfl⟩; rcases h2 with ⟨y, hy, rfl⟩
    have hu1 : x.ℓ_phys ∈ usedPhys₁ := by
      have hsn := hm1.hp_mem x hx; exact x.hL ▸ (hm1.hS_pin x.ρ x.ℓ_root x.snap hsn).1
    exact (hm2.hp_fr y hy).1 (heq ▸ hu1)
  have hbind_hd_congr : ∀ σ τ₁, SymValContainsSymTy σ τ₁ v →
      ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ₁ = some H)
        (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier τ₁),
        wc₂.Γ.Binds σ H a_hi ∧ (env₁.withVals (bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top τs vs_tl as')).vals σ τ₁ = some a_l1 ∧
        wc₂.vals_symB σ τ₁ = some a_l1 ∧
        sc.bridge.rel τ₁ H hres a_l1 a_hi := by
    intro σ τ₁ hs
    obtain ⟨H, hres, a_hi, a_l1, hbn, hv_eq, hvsb_eq, hrel⟩ := hm1.hbind σ τ₁ hs
    have hcs := call_symValContainsSymTy_containsSym hs
    have hdisj_s := hdisj.1 σ (Or.inl hcs)
    have hnv : ∀ u ∈ vs_tl, u.containsSym σ = false := fun u hu => by
      have hf := hdisj_s.1; rw [List.any_eq_false] at hf; exact Bool.eq_false_iff.mpr fun ht => hf u hu ht
    have hnA : ∀ r e, e ∈ At r → e.containsSym σ = false := fun r e he =>
      Bool.eq_false_iff.mpr fun ht => hdisj_s.2.1 ⟨r, e, he, ht⟩
    refine ⟨H, hres, a_hi, a_l1, ?_, ?_, ?_, hrel⟩
    · unfold SymValTypedEnv.Binds at hbn ⊢; rw [hm2.hΓ_fr σ hnv hnA]; exact hbn
    · simpa [env₁, SymExecEnv.withVals, call_bindProjOutputList_ne_preserves hook σ (fun t ht => hallow t (.tail _ ht)) htl hS_sp.2 hAm_tl hnv hnA] using hv_eq
    · rw [hm2.hvsb_fr σ hnv hnA τ₁]; exact hvsb_eq
  have hsym_Ah_congr : ∀ r ℓ σ τ₁, .loanShr ℓ (.sym σ τ₁) ∈ Ah r →
      ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ₁ = some H)
        (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier τ₁),
        wc₂.Γ.Binds σ H a_hi ∧ (env₁.withVals (bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top τs vs_tl as')).vals σ τ₁ = some a_l1 ∧
        wc₂.vals_symB σ τ₁ = some a_l1 ∧
        sc.bridge.rel τ₁ H hres a_l1 a_hi ∧
        ∀ τ₀, wc₂.vals_symB σ τ₀ = (env₁.withVals (bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top τs vs_tl as')).vals σ τ₀ := by
    intro r ℓ σ τ₁ hmem
    obtain ⟨H, hres, a_hi, a_l1, hbn, hb1, hvsb1, hrl, heq_all⟩ := hm1.hΓ_A r ℓ σ τ₁ hmem
    have hcs : AbsProjEntry.containsSym σ (.loanShr ℓ (.sym σ τ₁)) = true := by simp [AbsProjEntry.containsSym, SymVal.containsSym]
    have hdisj_s := hdisj.1 σ (Or.inr (Or.inl ⟨r, .loanShr ℓ (.sym σ τ₁), hmem, hcs⟩))
    have hnv : ∀ u ∈ vs_tl, u.containsSym σ = false := fun u hu => by
      have hf := hdisj_s.1; rw [List.any_eq_false] at hf; exact Bool.eq_false_iff.mpr fun ht => hf u hu ht
    have hnA : ∀ r' e', e' ∈ At r' → e'.containsSym σ = false := fun r' e' he' =>
      Bool.eq_false_iff.mpr fun ht => hdisj_s.2.1 ⟨r', e', he', ht⟩
    refine ⟨H, hres, a_hi, a_l1, by unfold SymValTypedEnv.Binds at hbn ⊢; rw [hm2.hΓ_fr σ hnv hnA]; exact hbn,
      ?_, by rw [hm2.hvsb_fr σ hnv hnA τ₁]; exact hvsb1, hrl, fun τ₀ => ?_⟩
    · simpa [env₁, SymExecEnv.withVals, call_bindProjOutputList_ne_preserves hook σ (fun t ht => hallow t (.tail _ ht)) htl hS_sp.2 hAm_tl hnv hnA] using hb1
    · rw [hm2.hvsb_fr σ hnv hnA τ₀, heq_all τ₀]
      exact (call_bindProjOutputList_ne_preserves hook σ (fun t ht => hallow t (.tail _ ht)) htl hS_sp.2 hAm_tl hnv hnA _ _ _).symm
  have hvsb_Ah_congr : ∀ σ τ₁, (∃ r, .loanShr 0 (.sym σ τ₁) ∈ Ah r ∨ ∃ ℓ, .loanShr ℓ (.sym σ τ₁) ∈ Ah r) →
      ∀ a_l1, (env₁.withVals (bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top τs vs_tl as')).vals σ τ₁ = some a_l1 →
      wc₂.vals_symB σ τ₁ = some a_l1 := by
    intro σ τ₁ ⟨r, hr⟩ a_l1 hb
    have hmem_e : ∃ ℓ, .loanShr ℓ (.sym σ τ₁) ∈ Ah r := hr.elim (fun h => ⟨0, h⟩) id
    obtain ⟨ℓ, he_in⟩ := hmem_e
    have hcs : AbsProjEntry.containsSym σ (.loanShr ℓ (.sym σ τ₁)) = true := by simp [AbsProjEntry.containsSym, SymVal.containsSym]
    have hdisj_s := hdisj.1 σ (Or.inr (Or.inl ⟨r, .loanShr ℓ (.sym σ τ₁), he_in, hcs⟩))
    have hnv : ∀ u ∈ vs_tl, u.containsSym σ = false := fun u hu => by
      have hf := hdisj_s.1; rw [List.any_eq_false] at hf; exact Bool.eq_false_iff.mpr fun ht => hf u hu ht
    have hnA : ∀ r' e', e' ∈ At r' → e'.containsSym σ = false := fun r' e' he' =>
      Bool.eq_false_iff.mpr fun ht => hdisj_s.2.1 ⟨r', e', he', ht⟩
    have hb1 : env₁.vals σ τ₁ = some a_l1 := by
      simpa [SymExecEnv.withVals, call_bindProjOutputList_ne_preserves hook σ (fun t ht => hallow t (.tail _ ht)) htl hS_sp.2 hAm_tl hnv hnA] using hb
    rw [hm2.hvsb_fr σ hnv hnA τ₁]; exact hm1.hvsb_A σ τ₁ ⟨r, hr⟩ a_l1 hb1
  imodintro
  iexists wc₂, usedPhys₂, pending, shrPop, mutPop
  isplitr
  · ipureintro
    refine ⟨by
        rw [popCallValListBindsVal_cons]
        rcases h1 : popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τ' a_hd cur with ⟨ok1, c1⟩
        have hok1 : ok1 = true := by simpa [h1] using hm1.hpop_ok
        subst hok1
        change (popCallValListBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τs as' c1).1 = true
        have hc1 : c1 = cur₁ := by dsimp only [cur₁]; rw [h1]
        rw [hc1]; exact hm2.hpop_ok,
      fun ρ => by dsimp only [shrPop]; rw [popCallValListBindsVal_cons, hm1.hcur_sp ρ, hm2.hcur_sp ρ, List.append_assoc],
      fun ρ => by dsimp only [mutPop]; rw [popCallValListBindsVal_cons, hm1.hcur_mp ρ, hm2.hcur_mp ρ, List.append_assoc],
      fun ρ => by
        rw [popCallValListBindsVal_cons]; dsimp only
        have ⟨a1, a2, a3, a4⟩ := hm2.hcur_rest ρ; have ⟨b1, b2, b3, b4⟩ := hm1.hcur_rest ρ
        exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩,
      fun ρ => by simp only [mutPop, List.flatMap_append]; exact (hmut1_m2 ρ).append (hm2.hmut_m ρ),
      fun x hx => hm2.hsub_u x (hm1.hsub_u x hx), hm2.hf_inv', hm1.hframe.trans hm2.hframe,
      fun ℓ hv hA =>
        have hv_hd : v.containsLoan ℓ = false := hv v (.head _)
        have hA_hd : ∀ r e, e ∈ Ah r → e.containsLoan ℓ = false := fun r e he => hA r e (by simp [he])
        have hv_tl : ∀ u ∈ vs_tl, u.containsLoan ℓ = false := fun u hu => hv u (.tail _ hu)
        have hA_tl : ∀ r e, e ∈ At r → e.containsLoan ℓ = false := fun r e he => hA r e (by simp [he])
        (hm2.hL_fr ℓ hv_tl hA_tl).trans (hm1.hL_fr ℓ hv_hd hA_hd),
      fun σ hv hA =>
        have hv_hd : v.containsSym σ = false := hv v (.head _)
        have hA_hd : ∀ r e, e ∈ Ah r → e.containsSym σ = false := fun r e he => hA r e (by simp [he])
        have hv_tl : ∀ u ∈ vs_tl, u.containsSym σ = false := fun u hu => hv u (.tail _ hu)
        have hA_tl : ∀ r e, e ∈ At r → e.containsSym σ = false := fun r e he => hA r e (by simp [he])
        (hm2.hΓ_fr σ hv_tl hA_tl).trans (hm1.hΓ_fr σ hv_hd hA_hd),
      fun s hv hA τ₀ =>
        have hv_hd : v.containsSym s = false := hv v (.head _)
        have hA_hd : ∀ r e, e ∈ Ah r → e.containsSym s = false := fun r e he => hA r e (by simp [he])
        have hv_tl : ∀ u ∈ vs_tl, u.containsSym s = false := fun u hu => hv u (.tail _ hu)
        have hA_tl : ∀ r e, e ∈ At r → e.containsSym s = false := fun r e he => hA r e (by simp [he])
        (hm2.hvsb_fr s hv_tl hA_tl τ₀).trans (hm1.hvsb_fr s hv_hd hA_hd τ₀),
      fun ℓp hℓp => (hm2.hS_fr ℓp (hm1.hsub_u ℓp hℓp)).trans (hm1.hS_fr ℓp hℓp),
      fun x hx => by
        simp only [pending, List.mem_append] at hx
        rcases hx with h1 | h2
        · obtain ⟨y, hy, hpy_ρ, hpy_r, _, hpy_sn⟩ := call_pending_tr_mem_iff pend₁ hp1_trL hp1_trS x h1
          have hsn := hm1.hp_mem y hy; rw [hpy_ρ, hpy_r, hpy_sn]; exact List.mem_append.mpr (Or.inl hsn)
        · exact List.mem_append.mpr (Or.inr (hm2.hp_mem x h2)),
      fun ρ ℓ sn hm => by
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · obtain ⟨y, hy, hρ, hl⟩ := hm1.hp_cov ρ ℓ sn h1
          refine ⟨y.transport (hp1_trL y hy) (hp1_trS y hy),
            List.mem_append_left _ (List.mem_map.mpr ⟨⟨y, hy⟩, List.mem_attach _ _, rfl⟩), hρ, hl⟩
        · obtain ⟨y, hy, r1, r2⟩ := hm2.hp_cov ρ ℓ sn h2
          exact ⟨y, List.mem_append_right _ hy, r1, r2⟩,
      fun ρ => by
        simp only [pending, List.filter_append, List.length_append, List.countP_append]
        rw [call_pending_tr_filter_count pend₁ hp1_trL hp1_trS ρ, hm1.hp_cnt ρ, hm2.hp_cnt ρ],
      hp_nd_r, hp_nd_p,
      fun x hx => by
        simp only [pending, List.mem_append] at hx
        rcases hx with h1 | h2
        · obtain ⟨y, hy, _, _, hpy, _⟩ := call_pending_tr_mem_iff pend₁ hp1_trL hp1_trS x h1
          rw [hpy]; exact hm1.hp_fr y hy
        · exact ⟨fun hu => (hm2.hp_fr x h2).1 (hm1.hsub_u x.ℓ_phys hu), (hm2.hp_fr x h2).2⟩,
      fun u hu σ τ₁ hs => by
        rcases List.mem_cons.mp hu with rfl | hus
        · exact hbind_hd_congr σ τ₁ hs
        · exact hm2.hbind u hus σ τ₁ hs,
      fun ρ ℓ sn hm => by
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · obtain ⟨y, hy, hρ, hl⟩ := hm1.hp_cov ρ ℓ sn h1
          obtain ⟨hu1, pin, hpin1, hos1, hsc1, hcr1⟩ := hm1.hS_pin y.ρ y.ℓ_root sn (hρ ▸ hl ▸ h1)
          have hL_y : wc₂.L y.ℓ_root = y.ℓ_phys := hp1_trL y hy
          have hS_y : wc₂.S.get? y.ℓ_phys = some y.pin := hp1_trS y hy
          refine ⟨hl ▸ hL_y ▸ (hm2.hsub_u y.ℓ_phys (y.hL ▸ hu1)), pin, ?_, hos1, hsc1, hcr1⟩
          rw [← hl, hL_y, hS_y]; rw [y.hL, y.hS] at hpin1; exact hpin1
        · exact hm2.hS_pin ρ ℓ sn h2,
      fun r ℓ σ τ₁ hm => by
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact hsym_Ah_congr r ℓ σ τ₁ h1
        · exact hm2.hΓ_A r ℓ σ τ₁ h2,
      fun σ τ₁ ⟨r, hr⟩ a_l1 hb => by
        rcases hr with h0 | ⟨ℓ, hℓ⟩
        · rcases List.mem_append.mp h0 with h1 | h2
          · exact hvsb_Ah_congr σ τ₁ ⟨r, Or.inl h1⟩ a_l1 hb
          · exact hm2.hvsb_A σ τ₁ ⟨r, Or.inl h2⟩ a_l1 hb
        · rcases List.mem_append.mp hℓ with h1 | h2
          · exact hvsb_Ah_congr σ τ₁ ⟨r, Or.inr ⟨ℓ, h1⟩⟩ a_l1 hb
          · exact hm2.hvsb_A σ τ₁ ⟨r, Or.inr ⟨ℓ, h2⟩⟩ a_l1 hb,
      fun u hu => (List.mem_cons.mp hu).elim (· ▸ hm1.hnsb) (hm2.hnsb u)⟩
  isplitl [Hbody2]; · iexact Hbody2
  isplitl [Htoks1 Htoks2]
  · unfold PendingRetAbsShrToks
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Htoks1]
    · have h_tr1 : ([∗list] x ∈ pend₁, x.pin.tokOf γt 1 x.ℓ_phys) ⊢@{IProp GF}
          ([∗list] x ∈ pend₁_tr, x.pin.tokOf γt 1 x.ℓ_phys) := htr_info.2.2.1
      iapply h_tr1; iexact Htoks1
    · iexact Htoks2
  isplitl [HshrW1 HshrW2]
  · iapply (call_bigSepL_zip_combine _ _ _ (fun ρ => by
      iintro H1 H2 %hne Htoks
      irevert Htoks; dsimp only [shrPop, pending]; rw [List.filter_append]; iintro Htoks
      icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Htoks with ⟨Ht1, Ht2⟩
      ihave Ht1' := (call_pending_tr_toks_filter pend₁ hp1_trL hp1_trS ρ).1 $$ Ht1
      ihave Hs1 := H1 $$ %hne Ht1'
      ihave Hs2 := H2 $$ %hne Ht2
      iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hs1 Hs2) regs) $$ HshrW1 HshrW2
  isplitr
  · imodintro; iintro %ρ; dsimp only [mutPop]
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitr; · iapply HmutM1
    · iapply HmutM2
  · simp only [List.zip_cons_cons]
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hwand1]
    · irevert Hwand1; rw [← hm2.hframe.hΓB]; iintro Hwand1
      iapply (call_retPlaceWand_congr (sc := sc) wc₂.Γ_symB γt (BorShrFracMap.const 1) v τ' mv_hd ty_hd
        (fun ℓ hℓ => hL12_v ℓ hℓ) (fun σ hσ => hΓ12_v σ hσ)
        (fun ℓ hlr => hS12_v ℓ hlr) hS12_ret hm1.hnsb)
      iexact Hwand1
    · iexact Hwands_tl

mutual
  theorem projOutputDag_bind_step
      (sc : CharonStateCtx T GF Eff pc krate fd)
      (retBridge : CallRetPlaceBridge GF sc.env)
      (href_coh : HiEnvRefAppCoherent sc.env)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      {Ω : SymState} (hook : ProjRetCompoundHook T GF sc.env Ω)
      (mainPairs : List (RegionVar × AbsId)) (A_top : RegionVar → List AbsProjEntry)
      (regs : List RegionVar) (hregs_nd : regs.Nodup) :
      ∀ (env : SymExecEnv sc.ctx) (wc : CharonStateWitCore sc γt Ω env) (usedPhys : List LLBC.Loan),
        CallStage6FreshInv sc Ω wc usedPhys →
        ∀ (cur : CallBindCursor T GF Eff pc)
          {τ : SymTy} {v_ret : SymVal} {A_sub P_sub : RegionVar → List AbsProjEntry}
          {S_ret : List (LLBC.Loan × SymTy)},
          hook.allowed τ →
          ProjOutputDag Ω τ v_ret A_sub P_sub S_ret →
          S_ret = [] →
          (∀ ρ, A_sub ρ ≠ [] → ρ ∈ regs) →
          (∀ ρ ℓ sn, .loanShr ℓ sn ∈ A_sub ρ →
            (A_top ρ).findSome? (fun | .loanShr ℓ' s => if ℓ' == ℓ then some s else none | _ => none) = some sn) →
          (∀ ℓ, v_ret.containsLoan ℓ = true → ∀ eg ∈ sc.sglob.entries, ℓ ≠ eg.staticLoan) →
          (∀ ρ e, e ∈ A_sub ρ → ∀ ℓ, e.containsLoan ℓ = true →
            (Ω.LoanFresh ℓ ∧ ∀ eg ∈ sc.sglob.entries, ℓ ≠ eg.staticLoan)) →
          (∀ cfg, sc.dropRoot? = some cfg →
            (∀ ℓ, v_ret.containsLoan ℓ = true → ℓ ≠ cfg.ptrLoan) ∧
            (∀ ρ e, e ∈ A_sub ρ → ∀ ℓ, e.containsLoan ℓ = true → ℓ ≠ cfg.ptrLoan)) →
          (∀ ρ e, e ∈ A_sub ρ → ∀ σ, e.containsSym σ = true → Ω.SymFresh σ) →
          (∀ σ, v_ret.containsSym σ = true → Ω.SymFresh σ) →
          (∀ ℓ, v_ret.containsLoan ℓ = true → Ω.LoanFresh ℓ) →
          (∀ σ₀ e, wc.Γ_symB.get? σ₀ = some e →
            ∀ s, (v_ret.containsSym s = true ∨ ∃ ρ a_e, a_e ∈ A_sub ρ ∧ a_e.containsSym s = true) →
            e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀) →
          (∀ ℓ, (v_ret.containsLoan ℓ = true ∨ ∃ ρ a_e, a_e ∈ A_sub ρ ∧ a_e.containsLoan ℓ = true) →
            (∀ w ∈ wc.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ) ∧
              (∀ p ∈ w.retCollected, p.1 ≠ ℓ) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ)) ∧
            (∀ r ∈ wc.callShrBag.relays, r.ℓ_root ≠ ℓ)) →
          ∀ (a_ret : sc.ctx.carrier τ) (rv : MrValue) (ty_ret : _root_.MiniRust.Ty),
            CharonStateCoreBody (sc := sc) γt γf fr Ω env wc -∗
            ownCallValCore sc.env sc.ctx sc.bridge OpaqueBorrowAdtSpec.empty γt 32 false τ a_ret rv ty_ret cur -∗
            |={⊤}=> CallStage6StepPost sc γt γf fr Ω mainPairs A_top regs env wc usedPhys cur τ v_ret A_sub a_ret rv ty_ret := by
    intro env wc usedPhys hf_inv cur τ v_ret A_sub P_sub S_ret hallow hret
      hS_nil hregs_sub hA_match hns_v hns_A hns_root hsym_fresh hv_sym_fresh hv_loan_fresh
      hsb_sym_evac hbag_loan_evac a_ret rv ty_ret
    generalize h_τ_eq : τ = τ_scr at hallow hret hsb_sym_evac a_ret ⊢
    cases hret with
    | @symbolic _ σ hnoBor hfreshSym =>
      exact projOutputDag_bind_symbolic sc retBridge γt γf fr mainPairs A_top regs env wc usedPhys hf_inv cur
        hnoBor hfreshSym hsb_sym_evac a_ret rv ty_ret
    | @shared ρ τ_in σ ℓ_r hne hnoBor hfr_sym hfr_loan =>
      exact projOutputDag_bind_shared sc retBridge γt γf fr hook mainPairs A_top regs hregs_nd env wc usedPhys hf_inv cur
        hallow hne hnoBor hfr_sym hfr_loan hA_match hns_v hns_A
        (fun cfg hcfg => (hns_root cfg hcfg).1) hsb_sym_evac hbag_loan_evac a_ret rv ty_ret
    | @«mut» ρ τ_in σ ℓ_r hne hnoBor hfr_sym hfr_loan =>
      exact projOutputDag_bind_mut sc retBridge γt γf fr hook mainPairs A_top regs env wc usedPhys hf_inv cur
        hallow hne hnoBor hfr_sym hfr_loan hns_v (fun cfg hcfg => (hns_root cfg hcfg).1)
        hsb_sym_evac hbag_loan_evac a_ret rv ty_ret
    | @pattern τ_b pat _ _ _ _ hbor hinner =>
      unfold CallStage6StepPost
      iintro Hbody Hown
      irevert Hown
      rw [callArgs_ownCallValCore_pattern sc.env sc.ctx sc.bridge γt τ_b pat a_ret rv ty_ret cur hbor]
      iintro Hown
      have hbp : (SymTy.pattern τ_b pat).hasBorrows = true := by simpa [SymTy.hasBorrows] using hbor
      have ⟨hnsym, hnsymB, hnls⟩ := call_projOutputDag_nonSym hook hbor (hook.allowed_pattern hallow) hinner
      have henv_eq : bindProjOutput sc.ctx mainPairs A_top (.pattern τ_b pat) v_ret a_ret =
          bindProjOutput sc.ctx mainPairs A_top τ_b v_ret (cast (sc.ctx.carrier_pattern τ_b pat) a_ret) := by
        cases v_ret <;> first | exact False.elim (hnsym _ _ rfl) | exact False.elim (hnsymB _ _ rfl) | rfl
      have hpop_eq : popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false (.pattern τ_b pat) a_ret cur =
          popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τ_b (cast (sc.ctx.carrier_pattern τ_b pat) a_ret) cur := by
        rw [popCallValBindsVal.eq_def]
        simp only [hbp, Bool.not_true, Bool.false_eq_true, Option.isSome_none, Bool.false_and, ↓reduceIte]
      have Hstep := projOutputDag_bind_step sc retBridge href_coh γt γf fr hook mainPairs A_top regs hregs_nd env wc usedPhys hf_inv cur
          (hook.allowed_pattern hallow) hinner hS_nil hregs_sub hA_match hns_v hns_A hns_root hsym_fresh hv_sym_fresh hv_loan_fresh
          hsb_sym_evac hbag_loan_evac (cast (sc.ctx.carrier_pattern τ_b pat) a_ret) rv ty_ret
      unfold CallStage6StepPost at Hstep
      imod Hstep $$ Hbody Hown with
        ⟨%wc', %usedPhys', %pending, %shrPop, %mutPop, %hm, Hbody', Htoks, HshrW, _, #HmutM, Hwand⟩
      imodintro; rw [henv_eq]
      iexists wc', usedPhys', pending, shrPop, mutPop
      isplitr
      · ipureintro; exact ⟨by rw [hpop_eq]; exact hm.hpop_ok, fun r => by rw [hpop_eq]; exact hm.hcur_sp r,
          fun r => by rw [hpop_eq]; exact hm.hcur_mp r, fun r => by rw [hpop_eq]; exact hm.hcur_rest r,
          hm.hmut_m, hm.hsub_u, hm.hf_inv', hm.hframe, hm.hL_fr, hm.hΓ_fr, hm.hvsb_fr, hm.hS_fr,
          hm.hp_mem, hm.hp_cov, hm.hp_cnt, hm.hp_ndr, hm.hp_ndp, hm.hp_fr, hm.hbind, hm.hS_pin, hm.hΓ_A, hm.hvsb_A, hm.hnsb⟩
      isplitl [Hbody']; · iexact Hbody'
      isplitl [Htoks]; · iexact Htoks
      isplitl [HshrW]; · iexact HshrW
      isplitr; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      isplitr; · iexact HmutM
      · unfold CallRetPlaceWand
        iintro %p_dest %destApp %hdst #Hinb Hpts Htok_ret
        have hdst_b : CallRetAppCompat sc.env τ_b ty_ret p_dest destApp := hdst.of_pattern
        imod Hwand $$ %p_dest %destApp %hdst_b Hinb Hpts Htok_ret with ⟨%v_llbc, Hpl⟩
        imodintro; iexists v_llbc
        iapply (OwnValAppPlace_pattern_of_nonSym sc.env wc'.L wc'.Γ wc'.Γ_symB wc'.S γt
          (BorShrFracMap.const 1) p_dest v_ret τ_b pat destApp v_llbc hnsym hnsymB hnls)
        iexact Hpl
    | @box τ_b v_in _ _ _ hbor hinner =>
      unfold CallStage6StepPost
      iintro Hbody Hown
      irevert Hown
      rw [callArgs_ownCallValCore_box sc.env sc.ctx sc.bridge γt τ_b a_ret rv ty_ret cur hbor]
      iintro ⟨%p_heap, %bid, %mv_in, %ty_in, %hp, Hbox_pts, Hown_in⟩
      have href_strip : ∃ ρ₀ t₀ k₀, ovsStripPatternsCore τ_b = .ref ρ₀ t₀ k₀ := by
        cases hsp : ovsStripPatternsCore τ_b with
        | ref ρ₀ t₀ k₀ => exact ⟨ρ₀, t₀, k₀, rfl⟩
        | _ => exact False.elim (hook.onCompoundBoxRet hbor (by simp [hsp]) hallow)
      rcases href_strip with ⟨ρ₀, t₀, k₀, hstrip_b⟩
      icases callRet_ownCallValCore_strip_ref_ty sc γt hook τ_b (cast (sc.ctx.carrier_box τ_b) a_ret) mv_in ty_in cur
          (hook.allowed_box hallow) hinner hS_nil hstrip_b $$ Hown_in with
        ⟨%⟨H_box_in, hres_box_in, hty_box_in⟩, Hown_in⟩
      have hty_in_compat : ∀ innerApp irty,
          SymTyAppCompat sc.env τ_b innerApp →
          TyApp.resolve? T pc sc.env.hκ.toInstCtx innerApp false 64 = .ok irty →
          irty.ty = ty_in ∧ (∀ el, ty_in ≠ .Slice el) ∧ ty_in.Wf T pc.env.prog := by
        cases k₀
        · exact callRet_box_innerTy_compat href_coh pc.polyTysWf.target_wf hstrip_b hres_box_in (by simpa using hty_box_in)
        · exact callRet_box_innerTy_compat href_coh pc.polyTysWf.target_wf hstrip_b hres_box_in (by simpa using hty_box_in)
      have hbb : (SymTy.box τ_b).hasBorrows = true := by simpa [SymTy.hasBorrows] using hbor
      have henv_eq : bindProjOutput sc.ctx mainPairs A_top (.box τ_b) (.box v_in) a_ret =
          bindProjOutput sc.ctx mainPairs A_top τ_b v_in (cast (sc.ctx.carrier_box τ_b) a_ret) := rfl
      have hpop_eq : popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false (.box τ_b) a_ret cur =
          popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τ_b (cast (sc.ctx.carrier_box τ_b) a_ret) cur := by
        rw [popCallValBindsVal.eq_def]
        simp only [hbb, Bool.not_true, Bool.false_eq_true, Option.isSome_none, Bool.false_and, ↓reduceIte]
      have hns_v' : ∀ ℓ, v_in.containsLoan ℓ = true → ∀ eg ∈ sc.sglob.entries, ℓ ≠ eg.staticLoan := fun ℓ h =>
        hns_v ℓ (by simpa [SymVal.containsLoan] using h)
      have hns_r' : ∀ cfg, sc.dropRoot? = some cfg →
          (∀ ℓ, v_in.containsLoan ℓ = true → ℓ ≠ cfg.ptrLoan) ∧
          (∀ ρ e, e ∈ A_sub ρ → ∀ ℓ, e.containsLoan ℓ = true → ℓ ≠ cfg.ptrLoan) := fun cfg hcfg =>
        ⟨fun ℓ h => (hns_root cfg hcfg).1 ℓ (by simpa [SymVal.containsLoan] using h), (hns_root cfg hcfg).2⟩
      have hvsf' : ∀ σ, v_in.containsSym σ = true → Ω.SymFresh σ := fun σ h =>
        hv_sym_fresh σ (by simpa [SymVal.containsSym] using h)
      have hvlf' : ∀ ℓ, v_in.containsLoan ℓ = true → Ω.LoanFresh ℓ := fun ℓ h =>
        hv_loan_fresh ℓ (by simpa [SymVal.containsLoan] using h)
      have hsb_sym' : ∀ σ₀ e, wc.Γ_symB.get? σ₀ = some e →
          ∀ s, (v_in.containsSym s = true ∨ ∃ ρ a_e, a_e ∈ A_sub ρ ∧ a_e.containsSym s = true) →
          e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀ := fun σ₀ e hg s hs =>
        hsb_sym_evac σ₀ e hg s (hs.imp (fun h => by simpa [SymVal.containsSym] using h) id)
      have hbag_loan' : ∀ ℓ, (v_in.containsLoan ℓ = true ∨ ∃ ρ a_e, a_e ∈ A_sub ρ ∧ a_e.containsLoan ℓ = true) →
          (∀ w ∈ wc.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ) ∧
            (∀ p ∈ w.retCollected, p.1 ≠ ℓ) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ)) ∧
          (∀ r ∈ wc.callShrBag.relays, r.ℓ_root ≠ ℓ) := fun ℓ hl =>
        hbag_loan_evac ℓ (hl.imp (fun h => by simpa [SymVal.containsLoan] using h) id)
      have Hstep := projOutputDag_bind_step sc retBridge href_coh γt γf fr hook mainPairs A_top regs hregs_nd env wc usedPhys hf_inv cur
          (hook.allowed_box hallow) hinner hS_nil hregs_sub hA_match hns_v' hns_A hns_r' hsym_fresh hvsf' hvlf'
          hsb_sym' hbag_loan' (cast (sc.ctx.carrier_box τ_b) a_ret) mv_in ty_in
      unfold CallStage6StepPost at Hstep
      imod Hstep $$ Hbody Hown_in with
        ⟨%wc', %usedPhys', %pending, %shrPop, %mutPop, %hm, Hbody', Htoks, HshrW, _, #HmutM, Hwand⟩
      imodintro; rw [henv_eq]
      iexists wc', usedPhys', pending, shrPop, mutPop
      isplitr
      · ipureintro
        exact ⟨by rw [hpop_eq]; exact hm.hpop_ok, fun r => by rw [hpop_eq]; exact hm.hcur_sp r,
          fun r => by rw [hpop_eq]; exact hm.hcur_mp r, fun r => by rw [hpop_eq]; exact hm.hcur_rest r,
          hm.hmut_m, hm.hsub_u, hm.hf_inv', hm.hframe,
          fun ℓ hl => hm.hL_fr ℓ (by simpa [SymVal.containsLoan] using hl),
          fun σ hs => hm.hΓ_fr σ (by simpa [SymVal.containsSym] using hs),
          fun s hs => hm.hvsb_fr s (by simpa [SymVal.containsSym] using hs),
          hm.hS_fr, hm.hp_mem, hm.hp_cov, hm.hp_cnt, hm.hp_ndr, hm.hp_ndp, hm.hp_fr,
          fun σ τ' hs => hm.hbind σ τ' (by cases hs; assumption),
          hm.hS_pin, hm.hΓ_A, hm.hvsb_A, by simpa [SymVal.hasNoSymB] using hm.hnsb⟩
      isplitl [Hbody']; · iexact Hbody'
      isplitl [Htoks]; · iexact Htoks
      isplitl [HshrW]; · iexact HshrW
      isplitr; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      isplitr; · iexact HmutM
      · unfold CallRetPlaceWand
        iintro %p_dest %destApp %hdst #Hinb Hpts Htok_ret
        have hrw : rv = .Ptr p_heap.ptr := hp
        subst hrw
        have hbox_shr : callRetShrLoans (.box v_in) = callRetShrLoans v_in := rfl
        irevert Htok_ret; rw [hbox_shr]; iintro Htok_ret
        iapply (retBridge.storeBox wc'.L wc'.Γ wc'.Γ_symB wc'.S γt (BorShrFracMap.const 1)
          p_dest p_heap bid mv_in ty_in ty_ret v_in τ_b destApp hdst hty_in_compat) $$
          Hinb Hpts Hbox_pts [Hwand] Htok_ret
        iintro %innerApp %hinner_ty #Hinb_in Hpts_in' Htok_in
        have hF_in : (BorShrFracMap.const 1).atInner = BorShrFracMap.const 1 := rfl
        rw [hF_in]
        iapply Hwand $$ %p_heap %innerApp %hinner_ty Hinb_in Hpts_in' Htok_in
    | @tuple τs vs _ _ _ hlist =>
      have hsb_sym_l : ∀ σ₀ e, wc.Γ_symB.get? σ₀ = some e →
          ∀ s, ((∃ u ∈ vs, u.containsSym s = true) ∨ ∃ ρ a_e, a_e ∈ A_sub ρ ∧ a_e.containsSym s = true) →
          e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀ := fun σ₀ e hg s hs =>
        hsb_sym_evac σ₀ e hg s (hs.imp (fun ⟨u, hu, hcu⟩ => by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨u, hu, hcu⟩) id)
      have hbag_loan_l : ∀ ℓ, ((∃ u ∈ vs, u.containsLoan ℓ = true) ∨ ∃ ρ a_e, a_e ∈ A_sub ρ ∧ a_e.containsLoan ℓ = true) →
          (∀ w ∈ wc.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ) ∧
            (∀ p ∈ w.retCollected, p.1 ≠ ℓ) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ)) ∧
          (∀ r ∈ wc.callShrBag.relays, r.ℓ_root ≠ ℓ) := fun ℓ hl =>
        hbag_loan_evac ℓ (hl.imp (fun ⟨u, hu, hcu⟩ => by
          simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨u, hu, hcu⟩) id)
      by_cases hbt : (SymTy.tuple τs).hasBorrows = true
      · unfold CallStage6StepPost
        iintro Hbody Hown
        irevert Hown
        rw [callArgs_ownCallValCore_tuple sc.env sc.ctx sc.bridge γt τs a_ret rv ty_ret cur hbt]
        cases hmr : mrTupleParts? rv ty_ret with
        | none => iintro %hf; cases hf
        | some mrParts =>
          dsimp only
          split
          · rename_i hlen_mr; iintro Hown
            have hbt_tup : (SymTy.tuple τs).hasBorrows = true := hbt
            have henv_eq : bindProjOutput sc.ctx mainPairs A_top (.tuple τs) (.tuple vs) a_ret =
                bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top τs vs
                  (unpackRightProd sc.ctx τs (cast (sc.ctx.carrier_tuple τs) a_ret)) := rfl
            have hpop_eq : popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false (.tuple τs) a_ret cur =
                popCallValListBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τs
                  (unpackRightProd sc.ctx τs (cast (sc.ctx.carrier_tuple τs) a_ret)) cur := by
              rw [popCallValBindsVal.eq_def]
              simp only [hbt_tup, Bool.not_true, Bool.false_eq_true, Option.isSome_none, Bool.false_and, ↓reduceIte]
            have Hstep := projOutputDag_bind_list_step sc retBridge href_coh γt γf fr hook mainPairs A_top regs hregs_nd env wc usedPhys hf_inv cur
                (hook.allowed_tuple hallow) hlist hS_nil hregs_sub hA_match
                (fun u hu ℓ hℓ => hns_v ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨u, hu, hℓ⟩))
                hns_A
                (fun cfg hcfg => ⟨fun u hu ℓ hℓ => (hns_root cfg hcfg).1 ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨u, hu, hℓ⟩), (hns_root cfg hcfg).2⟩)
                hsym_fresh
                (fun u hu σ hσ => hv_sym_fresh σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨u, hu, hσ⟩))
                (fun u hu ℓ hℓ => hv_loan_fresh ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨u, hu, hℓ⟩))
                hsb_sym_l hbag_loan_l (unpackRightProd sc.ctx τs (cast (sc.ctx.carrier_tuple τs) a_ret)) mrParts
            unfold CallStage6ListStepPost at Hstep
            imod Hstep $$ Hbody Hown with
              ⟨%wc', %usedPhys', %pending, %shrPop, %mutPop, %hm, Hbody', Htoks, HshrW, #HmutM, Hwands⟩
            imodintro; rw [henv_eq]
            iexists wc', usedPhys', pending, shrPop, mutPop
            isplitr
            · ipureintro
              exact ⟨by rw [hpop_eq]; exact hm.hpop_ok, fun r => by rw [hpop_eq]; exact hm.hcur_sp r,
                fun r => by rw [hpop_eq]; exact hm.hcur_mp r, fun r => by rw [hpop_eq]; exact hm.hcur_rest r,
                hm.hmut_m, hm.hsub_u, hm.hf_inv', hm.hframe,
                fun ℓ hl => hm.hL_fr ℓ (fun u hu => by
                  simp only [SymVal.containsLoan, List.any_eq_false, List.mem_attach, true_implies, Subtype.forall] at hl
                  exact Bool.eq_false_iff.mpr (hl u hu)),
                fun σ hs => hm.hΓ_fr σ (fun u hu => by
                  simp only [SymVal.containsSym, List.any_eq_false, List.mem_attach, true_implies, Subtype.forall] at hs
                  exact Bool.eq_false_iff.mpr (hs u hu)),
                fun s hs => hm.hvsb_fr s (fun u hu => by
                  simp only [SymVal.containsSym, List.any_eq_false, List.mem_attach, true_implies, Subtype.forall] at hs
                  exact Bool.eq_false_iff.mpr (hs u hu)),
                hm.hS_fr, hm.hp_mem, hm.hp_cov, hm.hp_cnt, hm.hp_ndr, hm.hp_ndp, hm.hp_fr,
                fun σ τ' hs => by cases hs with | tuple hu hsub => exact hm.hbind _ hu σ τ' hsub,
                hm.hS_pin, hm.hΓ_A, hm.hvsb_A, by
                  simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies, Subtype.forall]
                  intro u hu; simp [hm.hnsb u hu]⟩
            isplitl [Hbody']; · iexact Hbody'
            isplitl [Htoks]; · iexact Htoks
            isplitl [HshrW]; · iexact HshrW
            isplitr; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
            isplitr; · iexact HmutM
            · unfold CallRetPlaceWand
              iintro %p_dest %destApp %hdst #Hinb Hpts Htok_ret
              have hlen_vs : vs.length = τs.length := hlist.length_eq
              have htok_eq : callRetShrLoans (.tuple vs) = callRetShrLoansList vs := rfl
              irevert Htok_ret; rw [htok_eq]; iintro Htok_ret
              iapply (retBridge.storeTuple wc'.L wc'.Γ wc'.Γ_symB wc'.S γt (BorShrFracMap.const 1)
                p_dest rv _ vs τs mrParts destApp hdst hmr hlen_vs hlen_mr) $$ Hinb Hpts [Hwands] Htok_ret
              iclear HmutM Hinb; irevert Hwands; istop
              refine BI.wand_intro (BI.emp_sep.1.trans (callRet_bigSepL_RetWand_const1 (ctx := sc.ctx) γt))
          · iintro %hf; cases hf
      · have hnb : (SymTy.tuple τs).hasBorrows = false := Bool.eq_false_iff.mpr hbt
        have hnb_list := callArgs_hasBorrows_list_false hnb
        unfold CallStage6StepPost
        iintro Hbody Hown
        irevert Hown
        rw [callArgs_ownCallValCore_borrowFree sc.env sc.ctx sc.bridge γt (.tuple τs) a_ret rv ty_ret cur hnb]
        dsimp only [OwnBorrowFreeArg]
        split
        · iintro %hf; cases hf
        · rename_i H_tup hres
          iintro ⟨%a_hi, %⟨rfl, hrel⟩, Hhi⟩
          cases hlist with
          | nil =>
            have hpop := popCallValBindsVal_borrowFree sc.ctx OpaqueBorrowAdtSpec.empty γt false (.tuple []) a_ret cur hnb
            have henv_eq : bindProjOutput sc.ctx mainPairs A_top (.tuple []) (.tuple []) a_ret = _root_.id := by
              funext Γ₀; rfl
            rw [henv_eq]; dsimp only [_root_.id]
            have hwith_id : env.withVals id = env := by cases env; rfl
            rw [hwith_id]; imodintro
            iexists wc, usedPhys, [], (fun _ => []), (fun _ => [])
            isplitr
            · ipureintro
              refine ⟨by rw [hpop], fun _ => by rw [hpop]; rfl, fun _ => by rw [hpop]; rfl,
                fun _ => by rw [hpop]; exact ⟨rfl, rfl, rfl, rfl⟩,
                fun _ => .nil, fun _ hx => hx, hf_inv, CallStage6WCFrame.refl (fun x hx => hf_inv.hdyn_old x.1 x.2 hx),
                fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
                fun _ hx => (by cases hx), fun _ _ _ h => (by cases h), fun _ => rfl, List.nodup_nil, List.nodup_nil,
                fun _ hx => (by cases hx), fun _ _ hs => (by cases hs with | tuple hm _ => cases hm),
                fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h),
                fun _ _ h => (by rcases h with ⟨_, h⟩; rcases h with h | ⟨_, h⟩ <;> cases h), by simp [SymVal.hasNoSymB]⟩
            isplitl [Hbody]; · iexact Hbody
            isplitr; · unfold PendingRetAbsShrToks; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
            isplitr; · iapply (call_bigSepL_of_mem fun _ _ => by iintro %_ _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
            isplitr; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
            isplitr; · imodintro; iintro %_r; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
            · unfold CallRetPlaceWand
              iintro %p_dest %destApp %hdst #Hinb Hpts _
              iapply (retBridge.storeBorrowFreeNilTuple wc.L wc.Γ wc.Γ_symB wc.S γt (BorShrFracMap.const 1)
                p_dest destApp a_hi rv hres hdst) $$ Hinb Hpts Hhi
          | @cons t ts v vs_tl Ah Ph At Pt S_hd S_tl hhd htl hdisj hdisjS =>
            icases retBridge.unpackBorrowFreeTuple γt (t :: ts) hres a_ret a_hi rv hrel $$ Hhi with
              ⟨%mrParts, %⟨hmr, hlen_mr⟩, Hbfs⟩
            have hunp_map : ∀ (xs : List SymTy) (u : rightProdType (xs.map sc.ctx.carrier)),
                (unpackRightProd sc.ctx xs u).map Sigma.fst = xs := by
              intro xs; induction xs with | nil => intro _; rfl | cons y ys ihy =>
                intro u; cases ys with | nil => rfl | cons z zs => cases u with | mk u1 u2 => simp only [unpackRightProd, List.map_cons]; exact congrArg (y :: ·) (ihy u2)
            have hunp_eq := hunp_map (t :: ts) (cast (sc.ctx.carrier_tuple (t :: ts)) a_ret)
            have hlen_unp : (unpackRightProd sc.ctx (t :: ts) (cast (sc.ctx.carrier_tuple (t :: ts)) a_ret)).length = mrParts.length := by
              rw [← List.length_map Sigma.fst, hunp_eq]; exact hlen_mr
            icases call_ownBorrowFree_list_to_ownCallValListCore sc.env sc.ctx sc.bridge γt (t :: ts)
                (unpackRightProd sc.ctx (t :: ts) (cast (sc.ctx.carrier_tuple (t :: ts)) a_ret)) mrParts cur
                hnb_list hunp_eq hlen_unp $$ Hbfs with ⟨%hpop_list, Hcore_list⟩
            have hpop := popCallValBindsVal_borrowFree sc.ctx OpaqueBorrowAdtSpec.empty γt false (.tuple (t :: ts)) a_ret cur hnb
            have henv_eq : bindProjOutput sc.ctx mainPairs A_top (.tuple (t :: ts)) (.tuple (v :: vs_tl)) a_ret =
                bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top (t :: ts) (v :: vs_tl)
                  (unpackRightProd sc.ctx (t :: ts) (cast (sc.ctx.carrier_tuple (t :: ts)) a_ret)) := rfl
            have Hstep := projOutputDag_bind_list_step sc retBridge href_coh γt γf fr hook mainPairs A_top regs hregs_nd env wc usedPhys hf_inv cur
                (hook.allowed_tuple hallow) (.cons hhd htl hdisj hdisjS) hS_nil hregs_sub hA_match
                (fun u hu ℓ hℓ => hns_v ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨u, hu, hℓ⟩))
                hns_A
                (fun cfg hcfg => ⟨fun u hu ℓ hℓ => (hns_root cfg hcfg).1 ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨u, hu, hℓ⟩), (hns_root cfg hcfg).2⟩)
                hsym_fresh
                (fun u hu σ hσ => hv_sym_fresh σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨u, hu, hσ⟩))
                (fun u hu ℓ hℓ => hv_loan_fresh ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨u, hu, hℓ⟩))
                hsb_sym_l hbag_loan_l (unpackRightProd sc.ctx (t :: ts) (cast (sc.ctx.carrier_tuple (t :: ts)) a_ret)) mrParts
            unfold CallStage6ListStepPost at Hstep
            imod Hstep $$ Hbody Hcore_list with
              ⟨%wc', %usedPhys', %pending, %shrPop, %mutPop, %hm, Hbody', Htoks, HshrW, #HmutM, Hwands⟩
            imodintro; rw [henv_eq]
            iexists wc', usedPhys', pending, shrPop, mutPop
            isplitr
            · ipureintro
              exact ⟨by rw [hpop],
                fun r => by rw [hpop]; have h2 := hm.hcur_sp r; rw [hpop_list] at h2; exact h2,
                fun r => by rw [hpop]; have h3 := hm.hcur_mp r; rw [hpop_list] at h3; exact h3,
                fun r => by rw [hpop]; have h3b := hm.hcur_rest r; rw [hpop_list] at h3b; exact h3b,
                hm.hmut_m, hm.hsub_u, hm.hf_inv', hm.hframe,
                fun ℓ hl => hm.hL_fr ℓ (fun u hu => by
                  simp only [SymVal.containsLoan, List.any_eq_false, List.mem_attach, true_implies, Subtype.forall] at hl
                  exact Bool.eq_false_iff.mpr (hl u hu)),
                fun σ hs => hm.hΓ_fr σ (fun u hu => by
                  simp only [SymVal.containsSym, List.any_eq_false, List.mem_attach, true_implies, Subtype.forall] at hs
                  exact Bool.eq_false_iff.mpr (hs u hu)),
                fun s hs => hm.hvsb_fr s (fun u hu => by
                  simp only [SymVal.containsSym, List.any_eq_false, List.mem_attach, true_implies, Subtype.forall] at hs
                  exact Bool.eq_false_iff.mpr (hs u hu)),
                hm.hS_fr, hm.hp_mem, hm.hp_cov, hm.hp_cnt, hm.hp_ndr, hm.hp_ndp, hm.hp_fr,
                fun σ τ' hs => by cases hs with | tuple hu hsub => exact hm.hbind _ hu σ τ' hsub,
                hm.hS_pin, hm.hΓ_A, hm.hvsb_A, by
                  simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies, Subtype.forall]
                  intro u hu; simp [hm.hnsb u hu]⟩
            isplitl [Hbody']; · iexact Hbody'
            isplitl [Htoks]; · iexact Htoks
            isplitl [HshrW]; · iexact HshrW
            isplitr; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
            isplitr; · iexact HmutM
            · unfold CallRetPlaceWand
              iintro %p_dest %destApp %hdst #Hinb Hpts Htok_ret
              have hlen_vs : (v :: vs_tl).length = (t :: ts).length := (ProjOutputDagList.cons hhd htl hdisj hdisjS).length_eq
              have htok_eq : callRetShrLoans (.tuple (v :: vs_tl)) = callRetShrLoansList (v :: vs_tl) := rfl
              irevert Htok_ret; rw [htok_eq]; iintro Htok_ret
              iapply (retBridge.storeTuple wc'.L wc'.Γ wc'.Γ_symB wc'.S γt (BorShrFracMap.const 1)
                p_dest rv _ (v :: vs_tl) (t :: ts) mrParts destApp hdst hmr hlen_vs hlen_mr) $$ Hinb Hpts [Hwands] Htok_ret
              iclear HmutM Hinb; irevert Hwands; istop
              refine BI.wand_intro (BI.emp_sep.1.trans (callRet_bigSepL_RetWand_const1 (ctx := sc.ctx) γt))
    | sharedStatic hnoBor hfr_loan => cases hS_nil
    | sharedUnfold hne hbor _ _ _ _ => exact False.elim (hook.onSharedUnfold hne hbor hallow)
    | refMutNested hne hbor _ _ _ _ _ _ => exact False.elim (hook.onRefMutNested hne hbor hallow)
    | @symProj τ_p σ_p hbor hflat _ hhead _ => exact False.elim (hook.onSymProj hbor hflat hhead hallow)
  termination_by _ _ _ _ _ τ => (sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals try rw [h_τ_eq]
    all_goals simp; omega

  theorem projOutputDag_bind_list_step
      (sc : CharonStateCtx T GF Eff pc krate fd)
      (retBridge : CallRetPlaceBridge GF sc.env)
      (href_coh : HiEnvRefAppCoherent sc.env)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      {Ω : SymState} (hook : ProjRetCompoundHook T GF sc.env Ω)
      (mainPairs : List (RegionVar × AbsId)) (A_top : RegionVar → List AbsProjEntry)
      (regs : List RegionVar) (hregs_nd : regs.Nodup) :
      ∀ (env : SymExecEnv sc.ctx) (wc : CharonStateWitCore sc γt Ω env) (usedPhys : List LLBC.Loan),
        CallStage6FreshInv sc Ω wc usedPhys →
        ∀ (cur : CallBindCursor T GF Eff pc)
          {τs : List SymTy} {vs : List SymVal} {A_sub P_sub : RegionVar → List AbsProjEntry}
          {S_ret : List (LLBC.Loan × SymTy)},
          (∀ t ∈ τs, hook.allowed t) →
          ProjOutputDagList Ω τs vs A_sub P_sub S_ret →
          S_ret = [] →
          (∀ ρ, A_sub ρ ≠ [] → ρ ∈ regs) →
          (∀ ρ ℓ sn, .loanShr ℓ sn ∈ A_sub ρ →
            (A_top ρ).findSome? (fun | .loanShr ℓ' s => if ℓ' == ℓ then some s else none | _ => none) = some sn) →
          (∀ v ∈ vs, ∀ ℓ, v.containsLoan ℓ = true → ∀ eg ∈ sc.sglob.entries, ℓ ≠ eg.staticLoan) →
          (∀ ρ e, e ∈ A_sub ρ → ∀ ℓ, e.containsLoan ℓ = true →
            (Ω.LoanFresh ℓ ∧ ∀ eg ∈ sc.sglob.entries, ℓ ≠ eg.staticLoan)) →
          (∀ cfg, sc.dropRoot? = some cfg →
            (∀ v ∈ vs, ∀ ℓ, v.containsLoan ℓ = true → ℓ ≠ cfg.ptrLoan) ∧
            (∀ ρ e, e ∈ A_sub ρ → ∀ ℓ, e.containsLoan ℓ = true → ℓ ≠ cfg.ptrLoan)) →
          (∀ ρ e, e ∈ A_sub ρ → ∀ σ, e.containsSym σ = true → Ω.SymFresh σ) →
          (∀ v ∈ vs, ∀ σ, v.containsSym σ = true → Ω.SymFresh σ) →
          (∀ v ∈ vs, ∀ ℓ, v.containsLoan ℓ = true → Ω.LoanFresh ℓ) →
          (∀ σ₀ e, wc.Γ_symB.get? σ₀ = some e →
            ∀ s, ((∃ u ∈ vs, u.containsSym s = true) ∨ ∃ ρ a_e, a_e ∈ A_sub ρ ∧ a_e.containsSym s = true) →
            e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀) →
          (∀ ℓ, ((∃ u ∈ vs, u.containsLoan ℓ = true) ∨ ∃ ρ a_e, a_e ∈ A_sub ρ ∧ a_e.containsLoan ℓ = true) →
            (∀ w ∈ wc.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ) ∧
              (∀ p ∈ w.retCollected, p.1 ≠ ℓ) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ)) ∧
            (∀ r ∈ wc.callShrBag.relays, r.ℓ_root ≠ ℓ)) →
          ∀ (as_ret : List (Σ t : SymTy, sc.ctx.carrier t)) (mrs : List (MrValue × _root_.MiniRust.Ty)),
            CharonStateCoreBody (sc := sc) γt γf fr Ω env wc -∗
            ownCallValListCore sc.env sc.ctx sc.bridge OpaqueBorrowAdtSpec.empty γt 32 false τs as_ret mrs cur -∗
            |={⊤}=> CallStage6ListStepPost sc γt γf fr Ω mainPairs A_top regs env wc usedPhys cur τs vs A_sub as_ret mrs := by
    intro env wc usedPhys hf_inv cur τs vs A_sub P_sub S_ret hallow hret
      hS_nil hregs_sub hA_match hns_v hns_A hns_root hsym_fresh hv_sym_fresh hv_loan_fresh
      hsb_sym_evac hbag_loan_evac as_ret mrs
    generalize h_τs_eq : τs = τs_scr at hallow hret ⊢
    cases hret with
    | nil =>
      unfold CallStage6ListStepPost
      iintro Hbody Hown
      icases call_ownCallValListCore_nil_elim sc.env sc.ctx sc.bridge γt as_ret mrs cur $$ Hown with %⟨rfl, rfl⟩
      have hpop := popCallValListBindsVal_nil sc.ctx OpaqueBorrowAdtSpec.empty γt false cur
      have henv_eq : env.withVals (bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top [] [] []) = env := by
        cases env; rfl
      rw [henv_eq]; imodintro
      iexists wc, usedPhys, [], (fun _ => []), (fun _ => [])
      isplitr
      · ipureintro
        refine ⟨by rw [hpop], fun _ => by rw [hpop]; rfl, fun _ => by rw [hpop]; rfl,
          fun _ => by rw [hpop]; exact ⟨rfl, rfl, rfl, rfl⟩,
          fun _ => .nil, fun _ hx => hx, hf_inv, CallStage6WCFrame.refl (fun x hx => hf_inv.hdyn_old x.1 x.2 hx),
          fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
          fun _ hx => (by cases hx), fun _ _ _ h => (by cases h), fun _ => rfl, List.nodup_nil, List.nodup_nil,
          fun _ hx => (by cases hx), fun _ hv => (by cases hv), fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h),
          fun _ _ h => (by rcases h with ⟨_, h⟩; rcases h with h | ⟨_, h⟩ <;> cases h), fun _ hv => (by cases hv)⟩
      isplitl [Hbody]; · iexact Hbody
      isplitr; · unfold PendingRetAbsShrToks; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      isplitr; · iapply (call_bigSepL_of_mem fun _ _ => by iintro %_ _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
      isplitr; · imodintro; iintro %r; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · simp only [List.zip_nil_left]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | @cons τ τs v vs_tl Ah Ph At Pt S_hd S_tl hhd htl hdisj hdisjS =>
      cases as_ret with
      | nil => iintro _ Hown; irevert Hown; rw [ownCallValListCore.eq_def]; iintro %hf; cases hf
      | cons p_hd as' =>
        rcases p_hd with ⟨τ', a_hd⟩
        cases mrs with
        | nil => iintro _ Hown; irevert Hown; rw [ownCallValListCore.eq_def]; iintro %hf; cases hf
        | cons m_hd mrs' =>
          rcases m_hd with ⟨mv_hd, ty_hd⟩
          iintro Hbody Hown
          irevert Hown; rw [ownCallValListCore.eq_def]; dsimp only
          split
          · rename_i hτ
            subst hτ
            iintro ⟨Hhd, Htl⟩
            have hS_sp := List.append_eq_nil_iff.mp hS_nil
            have hAm_hd : ∀ ρ ℓ sn, .loanShr ℓ sn ∈ Ah ρ →
                (A_top ρ).findSome? (fun | .loanShr ℓ' s => if ℓ' == ℓ then some s else none | _ => none) = some sn :=
              fun ρ ℓ sn hm => hA_match ρ ℓ sn (by simp [hm])
            have hAm_tl : ∀ ρ ℓ sn, .loanShr ℓ sn ∈ At ρ →
                (A_top ρ).findSome? (fun | .loanShr ℓ' s => if ℓ' == ℓ then some s else none | _ => none) = some sn :=
              fun ρ ℓ sn hm => hA_match ρ ℓ sn (by simp [hm])
            have hns_A_hd : ∀ ρ e, e ∈ Ah ρ → ∀ ℓ, e.containsLoan ℓ = true →
                (Ω.LoanFresh ℓ ∧ ∀ eg ∈ sc.sglob.entries, ℓ ≠ eg.staticLoan) :=
              fun ρ e he => hns_A ρ e (by simp [he])
            have hns_A_tl : ∀ ρ e, e ∈ At ρ → ∀ ℓ, e.containsLoan ℓ = true →
                (Ω.LoanFresh ℓ ∧ ∀ eg ∈ sc.sglob.entries, ℓ ≠ eg.staticLoan) :=
              fun ρ e he => hns_A ρ e (by simp [he])
            have hns_r_hd : ∀ cfg, sc.dropRoot? = some cfg →
                (∀ ℓ, v.containsLoan ℓ = true → ℓ ≠ cfg.ptrLoan) ∧
                (∀ ρ e, e ∈ Ah ρ → ∀ ℓ, e.containsLoan ℓ = true → ℓ ≠ cfg.ptrLoan) := fun cfg hcfg =>
              ⟨(hns_root cfg hcfg).1 v (.head _), fun ρ e he => (hns_root cfg hcfg).2 ρ e (by simp [he])⟩
            have hns_r_tl : ∀ cfg, sc.dropRoot? = some cfg →
                (∀ u ∈ vs_tl, ∀ ℓ, u.containsLoan ℓ = true → ℓ ≠ cfg.ptrLoan) ∧
                (∀ ρ e, e ∈ At ρ → ∀ ℓ, e.containsLoan ℓ = true → ℓ ≠ cfg.ptrLoan) := fun cfg hcfg =>
              ⟨fun u hu => (hns_root cfg hcfg).1 u (.tail _ hu), fun ρ e he => (hns_root cfg hcfg).2 ρ e (by simp [he])⟩
            have hsub_hd : ∀ ρ, Ah ρ ≠ [] → ρ ∈ regs := fun ρ h =>
              hregs_sub ρ (fun he => h (List.append_eq_nil_iff.mp he).1)
            have hsub_tl : ∀ ρ, At ρ ≠ [] → ρ ∈ regs := fun ρ h =>
              hregs_sub ρ (fun he => h (List.append_eq_nil_iff.mp he).2)
            have hsb_sym_hd : ∀ σ₀ e, wc.Γ_symB.get? σ₀ = some e →
                ∀ s, (v.containsSym s = true ∨ ∃ ρ a_e, a_e ∈ Ah ρ ∧ a_e.containsSym s = true) →
                e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀ := fun σ₀ e hg s hs =>
              hsb_sym_evac σ₀ e hg s (hs.imp (fun h => ⟨v, .head _, h⟩) (fun ⟨ρ, a_e, ha, hc⟩ => ⟨ρ, a_e, by simp [ha], hc⟩))
            have hbag_loan_hd : ∀ ℓ, (v.containsLoan ℓ = true ∨ ∃ ρ a_e, a_e ∈ Ah ρ ∧ a_e.containsLoan ℓ = true) →
                (∀ w ∈ wc.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ) ∧
                  (∀ p ∈ w.retCollected, p.1 ≠ ℓ) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ)) ∧
                (∀ r ∈ wc.callShrBag.relays, r.ℓ_root ≠ ℓ) := fun ℓ hl =>
              hbag_loan_evac ℓ (hl.imp (fun h => ⟨v, .head _, h⟩) (fun ⟨ρ, a_e, ha, hc⟩ => ⟨ρ, a_e, by simp [ha], hc⟩))
            irevert Hhd; simp only [cast_eq]; iintro Hhd
            have Hstep1 := projOutputDag_bind_step sc retBridge href_coh γt γf fr hook mainPairs A_top regs hregs_nd env wc usedPhys hf_inv cur
                (hallow _ (.head _)) hhd hS_sp.1 hsub_hd hAm_hd (hns_v v (.head _)) hns_A_hd hns_r_hd
                (fun ρ e he => hsym_fresh ρ e (by simp [he]))
                (hv_sym_fresh v (.head _)) (hv_loan_fresh v (.head _)) hsb_sym_hd hbag_loan_hd a_hd mv_hd ty_hd
            unfold CallStage6StepPost at Hstep1
            imod Hstep1 $$ Hbody Hhd with
              ⟨%wc₁, %usedPhys₁, %pend₁, %shrPop₁, %mutPop₁, %hm1, Hbody1, Htoks1, HshrW1, _, #HmutM1, Hwand1⟩
            let cur₁ := (popCallValBindsVal sc.ctx OpaqueBorrowAdtSpec.empty γt false τ' a_hd cur).2
            let env₁ := env.withVals (bindProjOutput sc.ctx mainPairs A_top τ' v a_hd)
            have hsb_sym_tl : ∀ σ₀ e, wc₁.Γ_symB.get? σ₀ = some e →
                ∀ s, ((∃ u ∈ vs_tl, u.containsSym s = true) ∨ ∃ ρ a_e, a_e ∈ At ρ ∧ a_e.containsSym s = true) →
                e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀ := fun σ₀ e hg s hs =>
              hsb_sym_evac σ₀ e (hm1.hframe.hΓB ▸ hg) s (hs.imp (fun ⟨u, hu, hcu⟩ => ⟨u, .tail _ hu, hcu⟩) (fun ⟨ρ, a_e, ha, hc⟩ => ⟨ρ, a_e, by simp [ha], hc⟩))
            have hbag_loan_tl : ∀ ℓ, ((∃ u ∈ vs_tl, u.containsLoan ℓ = true) ∨ ∃ ρ a_e, a_e ∈ At ρ ∧ a_e.containsLoan ℓ = true) →
                (∀ w ∈ wc₁.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ) ∧
                  (∀ p ∈ w.retCollected, p.1 ≠ ℓ) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ)) ∧
                (∀ r ∈ wc₁.callShrBag.relays, r.ℓ_root ≠ ℓ) := fun ℓ hl =>
              let h0 := hbag_loan_evac ℓ (hl.imp (fun ⟨u, hu, hcu⟩ => ⟨u, .tail _ hu, hcu⟩) (fun ⟨ρ, a_e, ha, hc⟩ => ⟨ρ, a_e, by simp [ha], hc⟩))
              ⟨fun w' hw' => by
                have hmem : (w'.ownerAid, w'.retLoans, w'.retCollected, w'.parkedIn) ∈
                    wc.callShrBag.wands.map fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn) :=
                  hm1.hframe.hbw ▸ List.mem_map_of_mem hw'
                rcases List.mem_map.mp hmem with ⟨w, hw, heq_w⟩
                simp only [Prod.mk.injEq] at heq_w
                rcases heq_w with ⟨_, hw1, hw2, hw3⟩
                exact ⟨hw1 ▸ (h0.1 w hw).1, hw2 ▸ (h0.1 w hw).2.1, hw3 ▸ (h0.1 w hw).2.2⟩,
               fun r' hr' => by
                have hmem : (r'.ℓ_root, r'.ℓ_phys, r'.pin, r'.q_ret, r'.q_tot) ∈
                    wc.callShrBag.relays.map fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot) :=
                  hm1.hframe.hbr ▸ List.mem_map_of_mem hr'
                rcases List.mem_map.mp hmem with ⟨r, hr, heq_r⟩; injection heq_r with hr1
                exact hr1 ▸ h0.2 r hr⟩
            have Hstep2 := projOutputDag_bind_list_step sc retBridge href_coh γt γf fr hook mainPairs A_top regs hregs_nd env₁ wc₁ usedPhys₁ hm1.hf_inv' cur₁
                (fun t ht => hallow t (.tail _ ht)) htl hS_sp.2 hsub_tl hAm_tl (fun u hu => hns_v u (.tail _ hu)) hns_A_tl hns_r_tl
                (fun ρ e he => hsym_fresh ρ e (by simp [he]))
                (fun u hu => hv_sym_fresh u (.tail _ hu)) (fun u hu => hv_loan_fresh u (.tail _ hu))
                hsb_sym_tl hbag_loan_tl as' mrs'
            unfold CallStage6ListStepPost at Hstep2
            imod Hstep2 $$ Hbody1 Htl with
              ⟨%wc₂, %usedPhys₂, %pend₂, %shrPop₂, %mutPop₂, %hm2, Hbody2, Htoks2, HshrW2, #HmutM2, Hwands_tl⟩
            iapply (projOutputDag_bind_cons_combine sc γt γf fr hook mainPairs A_top regs env wc usedPhys cur
              hallow hhd htl hdisj hS_sp hAm_tl a_hd as' mv_hd ty_hd mrs'
              wc₁ usedPhys₁ pend₁ shrPop₁ mutPop₁ hm1 wc₂ usedPhys₂ pend₂ shrPop₂ mutPop₂ hm2)
              $$ Hbody2 Htoks1 Htoks2 HshrW1 HshrW2 HmutM1 HmutM2 Hwand1 Hwands_tl
          · iintro %hf; cases hf
  termination_by _ _ _ _ _ τs => (sizeOf τs, 1)
  decreasing_by
    all_goals simp_wf
    all_goals try rw [h_τs_eq]
    all_goals simp; omega
end

mutual
  private theorem callRet_projOutputDag_opaque_eq_empty
      {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) {Ω : SymState}
      (hook : ProjRetCompoundHook T GF env Ω) :
      ∀ {τ : SymTy} {v_ret : SymVal} {A_sub P_sub : RegionVar → List AbsProjEntry}
        {S_ret : List (LLBC.Loan × SymTy)},
        hook.allowed τ → ProjOutputDag Ω τ v_ret A_sub P_sub S_ret → S_ret = [] →
        ∀ (a_ret : ctx.carrier τ) (rv : MrValue) (ty_ret : _root_.MiniRust.Ty) (cur : CallBindCursor T GF Eff pc),
          popCallValBindsVal ctx opaqueSpec γt false τ a_ret cur =
            popCallValBindsVal ctx OpaqueBorrowAdtSpec.empty γt false τ a_ret cur ∧
          ownCallValCore env ctx bridge opaqueSpec γt 32 false τ a_ret rv ty_ret cur none =
            ownCallValCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false τ a_ret rv ty_ret cur none
    | _, _, _, _, _, _, .symbolic hnb _, _, a, rv, ty, cur =>
      ⟨(popCallValBindsVal_borrowFree ctx opaqueSpec γt false _ a cur hnb).trans
        (popCallValBindsVal_borrowFree ctx OpaqueBorrowAdtSpec.empty γt false _ a cur hnb).symm,
       by rw [ownCallValCore.eq_def, ownCallValCore.eq_def]; simp [hnb]⟩
    | _, _, _, _, _, _, .sharedStatic _ _, hS, _, _, _, _ => by cases hS
    | .ref ρ τ_in .Shared, _, _, _, _, _, .shared _ hnb _ _, _, a, rv, ty, cur =>
      ⟨(popCallValBindsVal_ref_shr_borrowFree ctx opaqueSpec γt false ρ τ_in a cur hnb).trans
        (popCallValBindsVal_ref_shr_borrowFree ctx OpaqueBorrowAdtSpec.empty γt false ρ τ_in a cur hnb).symm,
       by have hb : (SymTy.ref ρ τ_in .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
          rw [ownCallValCore.eq_def, ownCallValCore.eq_def]; simp [hb, hnb]⟩
    | .ref ρ τ_in .Mut, _, _, _, _, _, .«mut» hne hnb _ _, _, a, rv, ty, cur =>
      ⟨(popCallValBindsVal_ref_mut_borrowFree ctx opaqueSpec γt false ρ τ_in a cur hne hnb).trans
        (popCallValBindsVal_ref_mut_borrowFree ctx OpaqueBorrowAdtSpec.empty γt false ρ τ_in a cur hne hnb).symm,
       by have hb : (SymTy.ref ρ τ_in .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
          rw [ownCallValCore.eq_def, ownCallValCore.eq_def]; simp [hb, beq_false_of_ne hne, hnb]⟩
    | .box τ_in, _, _, _, _, ha, .box hbor hi, hS, a, rv, ty, cur => by
      have ih := callRet_projOutputDag_opaque_eq_empty env ctx bridge opaqueSpec γt hook
        (hook.allowed_box ha) hi hS (cast (ctx.carrier_box τ_in) a)
      have hbb : (SymTy.box τ_in).hasBorrows = true := by simpa [SymTy.hasBorrows] using hbor
      refine ⟨?_, ?_⟩
      · rw [popCallValBindsVal.eq_def, popCallValBindsVal.eq_def]
        simp only [hbb, Bool.not_true, Bool.false_eq_true, Option.isSome_none, Bool.false_and, ↓reduceIte]
        exact (ih rv ty cur).1
      · rw [ownCallValCore.eq_def, ownCallValCore.eq_def]
        simp only [hbb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        apply congrArg; funext p_heap; apply congrArg; funext bid
        apply congrArg; funext mv_in; apply congrArg; funext ty_in
        exact congrArg _ (congrArg _ (ih mv_in ty_in cur).2)
    | .pattern τ_b pat, _, _, _, _, ha, .pattern hbor hi, hS, a, rv, ty, cur => by
      have ih := callRet_projOutputDag_opaque_eq_empty env ctx bridge opaqueSpec γt hook
        (hook.allowed_pattern ha) hi hS (cast (ctx.carrier_pattern τ_b pat) a) rv ty cur
      have hbp : (SymTy.pattern τ_b pat).hasBorrows = true := by simpa [SymTy.hasBorrows] using hbor
      refine ⟨?_, ?_⟩
      · rw [popCallValBindsVal.eq_def, popCallValBindsVal.eq_def]
        simp only [hbp, Bool.not_true, Bool.false_eq_true, Option.isSome_none, Bool.false_and, ↓reduceIte]
        exact ih.1
      · rw [ownCallValCore.eq_def, ownCallValCore.eq_def]
        simp only [hbp, Bool.not_true]; exact ih.2
    | .tuple τs, _, _, _, _, ha, .tuple hl, hS, a, rv, ty, cur => by
      by_cases hbt : (SymTy.tuple τs).hasBorrows = true
      · have ih := callRet_projOutputDagList_opaque_eq_empty env ctx bridge opaqueSpec γt hook
          (hook.allowed_tuple ha) hl hS (unpackRightProd ctx τs (cast (ctx.carrier_tuple τs) a))
        refine ⟨?_, ?_⟩
        · rw [popCallValBindsVal.eq_def, popCallValBindsVal.eq_def]
          simp only [hbt, Bool.not_true, Bool.false_eq_true, Option.isSome_none, Bool.false_and, ↓reduceIte]
          exact (ih [] cur).1
        · rw [ownCallValCore.eq_def, ownCallValCore.eq_def]
          simp only [hbt, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          cases mrTupleParts? rv ty with | none => rfl | some mrs => dsimp only; split; exact (ih mrs cur).2; rfl
      · have hnb := Bool.eq_false_iff.mpr hbt
        exact ⟨(popCallValBindsVal_borrowFree ctx opaqueSpec γt false _ a cur hnb).trans
          (popCallValBindsVal_borrowFree ctx OpaqueBorrowAdtSpec.empty γt false _ a cur hnb).symm,
         by rw [ownCallValCore.eq_def, ownCallValCore.eq_def]; simp [hnb]⟩
    | _, _, _, _, _, ha, .sharedUnfold hne hb _ _ _ _, _, _, _, _, _ => False.elim (hook.onSharedUnfold hne hb ha)
    | _, _, _, _, _, ha, .refMutNested hne hb _ _ _ _ _ _, _, _, _, _, _ => False.elim (hook.onRefMutNested hne hb ha)
    | _, _, _, _, _, ha, .symProj hb hf _ hh _, _, _, _, _, _ => False.elim (hook.onSymProj hb hf hh ha)

  private theorem callRet_projOutputDagList_opaque_eq_empty
      {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) {Ω : SymState}
      (hook : ProjRetCompoundHook T GF env Ω) :
      ∀ {τs : List SymTy} {vs : List SymVal} {A_sub P_sub : RegionVar → List AbsProjEntry}
        {S_ret : List (LLBC.Loan × SymTy)},
        (∀ t ∈ τs, hook.allowed t) → ProjOutputDagList Ω τs vs A_sub P_sub S_ret → S_ret = [] →
        ∀ (as_ret : List (Σ t : SymTy, ctx.carrier t)) (mrs : List (MrValue × _root_.MiniRust.Ty)) (cur : CallBindCursor T GF Eff pc),
          popCallValListBindsVal ctx opaqueSpec γt false τs as_ret cur =
            popCallValListBindsVal ctx OpaqueBorrowAdtSpec.empty γt false τs as_ret cur ∧
          ownCallValListCore env ctx bridge opaqueSpec γt 32 false τs as_ret mrs cur none =
            ownCallValListCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false τs as_ret mrs cur none
    | _, _, _, _, _, _, .nil, _, as_ret, mrs, cur => by
      cases as_ret with
      | nil => cases mrs <;> (rw [popCallValListBindsVal.eq_def, popCallValListBindsVal.eq_def, ownCallValListCore.eq_def, ownCallValListCore.eq_def]; exact ⟨rfl, rfl⟩)
      | cons _ _ => rw [popCallValListBindsVal.eq_def, popCallValListBindsVal.eq_def, ownCallValListCore.eq_def, ownCallValListCore.eq_def]; exact ⟨rfl, rfl⟩
    | τ :: τs, _ :: _, _, _, _, ha, .cons hhd htl _ _, hS, as_ret, mrs, cur => by
      have hsp := List.append_eq_nil_iff.mp hS
      cases as_ret with
      | nil => rw [popCallValListBindsVal.eq_def, popCallValListBindsVal.eq_def, ownCallValListCore.eq_def, ownCallValListCore.eq_def]; exact ⟨rfl, rfl⟩
      | cons hd as' =>
        rcases hd with ⟨τ', a_hd⟩
        have ih_hd := fun (rv : MrValue) (ty : _root_.MiniRust.Ty) =>
          callRet_projOutputDag_opaque_eq_empty env ctx bridge opaqueSpec γt hook
          (ha _ (.head _)) hhd hsp.1
        have ih_tl := callRet_projOutputDagList_opaque_eq_empty env ctx bridge opaqueSpec γt hook
          (fun t ht => ha t (.tail _ ht)) htl hsp.2 as'
        refine ⟨?_, ?_⟩
        · rw [popCallValListBindsVal.eq_def, popCallValListBindsVal.eq_def]; dsimp only
          split
          · rename_i hτ; subst hτ; simp only [cast_eq]
            rw [(ih_hd (.Tuple []) (.Bool) a_hd (.Tuple []) (.Bool) cur).1]
            cases popCallValBindsVal ctx OpaqueBorrowAdtSpec.empty γt false τ' a_hd cur with | mk ok₁ c₁ =>
            dsimp only; rw [(ih_tl [] c₁).1]
          · rfl
        · cases mrs with
          | nil => rw [ownCallValListCore.eq_def, ownCallValListCore.eq_def]
          | cons m_hd mrs' =>
            rcases m_hd with ⟨mv_hd, ty_hd⟩
            rw [ownCallValListCore.eq_def, ownCallValListCore.eq_def]; dsimp only
            split
            · rename_i hτ; subst hτ; simp only [cast_eq]
              have hh := ih_hd mv_hd ty_hd a_hd mv_hd ty_hd cur
              rw [hh.1, hh.2, (ih_tl mrs' (popCallValBindsVal ctx OpaqueBorrowAdtSpec.empty γt false τ' a_hd cur).2).2]
            · rfl
end

/-- Top-level Stage 6 wrapper consuming `OwnCallRet` + `ProjOutputDag` (`S_ret = []`)
    into `CallRetPlaceWand`, `PendingRetAbsShr`, and `CallRetMutMatch` for Stage 7. -/
theorem projOutputDag_bind_ownCallRet
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (retBridge : CallRetPlaceBridge GF sc.env)
    (href_coh : HiEnvRefAppCoherent sc.env)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω : SymState} (hook : ProjRetCompoundHook T GF sc.env Ω)
    (mainPairs : List (RegionVar × AbsId)) (A_top : RegionVar → List AbsProjEntry)
    (env : SymExecEnv sc.ctx) (wc : CharonStateWitCore sc γt Ω env) (usedPhys : List LLBC.Loan)
    (hf_inv : CallStage6FreshInv sc Ω wc usedPhys)
    (info : InferredSigSlots) (retCur : CallBindCursor T GF Eff pc)
    {v_ret : SymVal} {A_out P_out : RegionVar → List AbsProjEntry}
    {S_ret : List (LLBC.Loan × SymTy)}
    (hallow : hook.allowed info.sig.output)
    (hret : ProjOutputDag Ω info.sig.output v_ret A_out P_out S_ret)
    (hS_nil : S_ret = [])
    (hregs_nd : info.outlivesDagOrder.Nodup)
    (hregs_sub : ∀ ρ, A_out ρ ≠ [] → ρ ∈ info.outlivesDagOrder)
    (hA_match : ∀ ρ ℓ sn, .loanShr ℓ sn ∈ A_out ρ →
      (A_top ρ).findSome? (fun | .loanShr ℓ' s => if ℓ' == ℓ then some s else none | _ => none) = some sn)
    (hns_v : ∀ ℓ, v_ret.containsLoan ℓ = true → ∀ eg ∈ sc.sglob.entries, ℓ ≠ eg.staticLoan)
    (hns_A : ∀ ρ e, e ∈ A_out ρ → ∀ ℓ, e.containsLoan ℓ = true →
      (Ω.LoanFresh ℓ ∧ ∀ eg ∈ sc.sglob.entries, ℓ ≠ eg.staticLoan))
    (hns_root : ∀ cfg, sc.dropRoot? = some cfg →
      (∀ ℓ, v_ret.containsLoan ℓ = true → ℓ ≠ cfg.ptrLoan) ∧
      (∀ ρ e, e ∈ A_out ρ → ∀ ℓ, e.containsLoan ℓ = true → ℓ ≠ cfg.ptrLoan))
    (hsym_fresh : ∀ ρ e, e ∈ A_out ρ → ∀ σ, e.containsSym σ = true → Ω.SymFresh σ)
    (hv_sym_fresh : ∀ σ, v_ret.containsSym σ = true → Ω.SymFresh σ)
    (hv_loan_fresh : ∀ ℓ, v_ret.containsLoan ℓ = true → Ω.LoanFresh ℓ)
    (hsb_sym_evac : ∀ σ₀ e, wc.Γ_symB.get? σ₀ = some e →
      ∀ s, (v_ret.containsSym s = true ∨ ∃ ρ a_e, a_e ∈ A_out ρ ∧ a_e.containsSym s = true) →
      e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀)
    (hbag_loan_evac : ∀ ℓ, (v_ret.containsLoan ℓ = true ∨ ∃ ρ a_e, a_e ∈ A_out ρ ∧ a_e.containsLoan ℓ = true) →
      (∀ w ∈ wc.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ) ∧
        (∀ p ∈ w.retCollected, p.1 ≠ ℓ) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ)) ∧
      (∀ r ∈ wc.callShrBag.relays, r.ℓ_root ≠ ℓ))
    (a_ret : sc.ctx.carrier info.sig.output) (rv : MrValue)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    CharonStateCoreBody (sc := sc) γt γf fr Ω env wc -∗
    OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec retCur γt a_ret rv -∗
    |={⊤}=> ∃ (wc' : CharonStateWitCore sc γt Ω (env.withVals (bindProjOutput sc.ctx mainPairs A_top info.sig.output v_ret a_ret)))
        (usedPhys' : List LLBC.Loan)
        (pending : List (PendingRetAbsShr T GF Eff pc wc'.L wc'.S γt))
        (ty_ret : _root_.MiniRust.Ty),
      ⌜(∀ ρ, List.Forall₂ (CallRetMutMatch sc.env wc'.L) ((A_out ρ).flatMap absInKeysOfEntry) (retCur.mutBinds ρ)) ∧
       (∀ ρ, retCur.nestedMutBinds ρ = [] ∧ retCur.compoundShrBinds ρ = [] ∧
         retCur.projMutBinds ρ = [] ∧ retCur.nestedProjMutBinds ρ = []) ∧
       (∀ ρ, ((A_out ρ).flatMap absInKeysOfEntry).map Prod.fst = callDirectMutKeysAt ρ info.sig.output v_ret) ∧
       (∀ ρ, callProjMutKeysAt ρ info.sig.output v_ret = []) ∧
       (∀ ρ, P_out ρ = []) ∧
       (∀ ρ e, e ∈ A_out ρ → (∃ ℓ ty, e = .loanMut ℓ ty ∧ ty.hasBorrows = false) ∨ (∃ ℓ σ τ_s, e = .loanShr ℓ (.sym σ τ_s))) ∧
       (∀ x ∈ usedPhys, x ∈ usedPhys') ∧
       CallStage6FreshInv sc Ω wc' usedPhys' ∧
       wc'.anonTy? = wc.anonTy? ∧ wc'.anonApp? = wc.anonApp? ∧
       wc'.Γ_symB = wc.Γ_symB ∧ wc'.Γ_symB_free = wc.Γ_symB_free ∧
       wc'.F_loc = wc.F_loc ∧ wc'.F_anon = wc.F_anon ∧
       wc'.F_abs = wc.F_abs ∧ wc'.F_abs_free = wc.F_abs_free ∧
       wc'.complSyms = wc.complSyms ∧ wc'.llbcLoc = wc.llbcLoc ∧ wc'.llbcAnon = wc.llbcAnon ∧
       wc'.U = wc.U ∧ wc'.slotRes = wc.slotRes ∧ wc'.ectx = wc.ectx ∧
       wc'.edges = wc.edges ∧ wc'.shrReqs = wc.shrReqs ∧ wc'.ledSnaps = wc.ledSnaps ∧
       wc'.extShrRetired = wc.extShrRetired ∧ wc'.localShrSide = wc.localShrSide ∧
       wc'.absShrSide = wc.absShrSide ∧ wc'.placePin = wc.placePin ∧ wc'.extShrLoans = wc.extShrLoans ∧
       (wc'.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
         wc.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn))) ∧
       wc'.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
         wc.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) ∧
       (∀ ℓ, wc'.callShrBag.cancelledFracSym ℓ = wc.callShrBag.cancelledFracSym ℓ) ∧
       wc'.callShrBag.addrPins = wc.callShrBag.addrPins ∧
       (∀ x ∈ wc'.dynStatRes.entries, x.1.1 ∈ Ω.allLoans) ∧
       (∀ ℓ, v_ret.containsLoan ℓ = false → (∀ ρ e, e ∈ A_out ρ → e.containsLoan ℓ = false) → wc'.L ℓ = wc.L ℓ) ∧
       (∀ σ, v_ret.containsSym σ = false → (∀ ρ e, e ∈ A_out ρ → e.containsSym σ = false) → wc'.Γ.get? σ = wc.Γ.get? σ) ∧
       (∀ s, v_ret.containsSym s = false → (∀ ρ e, e ∈ A_out ρ → e.containsSym s = false) → ∀ τ₀, wc'.vals_symB s τ₀ = wc.vals_symB s τ₀) ∧
       (∀ ℓp ∈ usedPhys, wc'.S.get? ℓp = wc.S.get? ℓp) ∧
       (∀ x ∈ pending, .loanShr x.ℓ_root x.snap ∈ A_out x.ρ) ∧
       (∀ ρ ℓ sn, .loanShr ℓ sn ∈ A_out ρ → ∃ x ∈ pending, x.ρ = ρ ∧ x.ℓ_root = ℓ) ∧
       (∀ ρ, (pending.filter (·.ρ == ρ)).length = (A_out ρ).countP (fun | .loanShr _ _ => true | _ => false)) ∧
       (pending.map (·.ℓ_root)).Nodup ∧ (pending.map (·.ℓ_phys)).Nodup ∧
       (∀ x ∈ pending, x.ℓ_phys ∉ usedPhys ∧ ∀ eg ∈ sc.sglob.entries, x.ℓ_phys ≠ eg.staticLoan) ∧
       (∀ σ τ', SymValContainsSymTy σ τ' v_ret →
         ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ' = some H)
           (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier τ'),
           wc'.Γ.Binds σ H a_hi ∧ (bindProjOutput sc.ctx mainPairs A_top info.sig.output v_ret a_ret env.vals) σ τ' = some a_l1 ∧
           wc'.vals_symB σ τ' = some a_l1 ∧
           sc.bridge.rel τ' H hres a_l1 a_hi) ∧
       (∀ ρ ℓ sn, .loanShr ℓ sn ∈ A_out ρ → wc'.L ℓ ∈ usedPhys' ∧ ∃ pin, wc'.S.get? (wc'.L ℓ) = some pin ∧ pin.ownsSnap = true ∧ pin.isScaledHi = true ∧ pin.isCallRetHi = true) ∧
       (∀ ρ ℓ σ τ', .loanShr ℓ (.sym σ τ') ∈ A_out ρ →
         ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ' = some H)
           (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier τ'),
           wc'.Γ.Binds σ H a_hi ∧ (bindProjOutput sc.ctx mainPairs A_top info.sig.output v_ret a_ret env.vals) σ τ' = some a_l1 ∧
           wc'.vals_symB σ τ' = some a_l1 ∧
           sc.bridge.rel τ' H hres a_l1 a_hi ∧
           ∀ τ₀, wc'.vals_symB σ τ₀ = (bindProjOutput sc.ctx mainPairs A_top info.sig.output v_ret a_ret env.vals) σ τ₀) ∧
       (∀ σ τ', (∃ ρ, .loanShr 0 (.sym σ τ') ∈ A_out ρ ∨ ∃ ℓ, .loanShr ℓ (.sym σ τ') ∈ A_out ρ) →
         ∀ a_l1, (bindProjOutput sc.ctx mainPairs A_top info.sig.output v_ret a_ret env.vals) σ τ' = some a_l1 →
           wc'.vals_symB σ τ' = some a_l1) ∧
       v_ret.hasNoSymB = true⌝ ∗
      CharonStateCoreBody (sc := sc) γt γf fr Ω (env.withVals (bindProjOutput sc.ctx mainPairs A_top info.sig.output v_ret a_ret)) wc' ∗
      PendingRetAbsShrToks pending ∗
      ([∗list] ρ ∈ info.outlivesDagOrder, ⌜ρ ≠ .erased⌝ -∗
        ([∗list] x ∈ pending.filter (·.ρ == ρ), x.pin.tokOf γt 1 x.ℓ_phys) -∗
        ([∗list] b ∈ retCur.shrBinds ρ, (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u)) ∗
      □ (∀ ρ : RegionVar, [∗list] b ∈ retCur.mutBinds ρ, (b.loan ↦addr b.place) ∗ PlaceInboundsFor b.H_in b.place) ∗
      CallRetPlaceWand sc.env sc.ctx wc'.L wc'.Γ wc'.Γ_symB wc'.S γt (BorShrFracMap.const 1) v_ret info.sig.output rv ty_ret := by
  iintro Hbody Hown
  unfold OwnCallRet
  have hpop_eq := fun (cur : CallBindCursor T GF Eff pc) =>
    (callRet_projOutputDag_opaque_eq_empty sc.env sc.ctx sc.bridge opaqueSpec γt hook hallow hret hS_nil a_ret rv (.Bool) cur).1
  have hval_eq := fun (ty : _root_.MiniRust.Ty) =>
    (callRet_projOutputDag_opaque_eq_empty sc.env sc.ctx sc.bridge opaqueSpec γt hook hallow hret hS_nil a_ret rv ty retCur).2
  irevert Hown; simp only [hpop_eq retCur, hval_eq]
  iintro ⟨%ty_ret, %⟨_, hrem_nil⟩, Hcore⟩
  have Hstep := projOutputDag_bind_step sc retBridge href_coh γt γf fr hook mainPairs A_top info.outlivesDagOrder hregs_nd env wc usedPhys hf_inv retCur
      hallow hret hS_nil hregs_sub hA_match hns_v hns_A hns_root hsym_fresh hv_sym_fresh hv_loan_fresh hsb_sym_evac hbag_loan_evac a_ret rv ty_ret
  unfold CallStage6StepPost at Hstep
  imod Hstep $$ Hbody Hcore with
    ⟨%wc', %usedPhys', %pending, %shrPop, %mutPop, %hm, Hbody', Htoks, HshrW, _, #HmutM, Hwand⟩
  have hshr_eq : ∀ ρ, retCur.shrBinds ρ = shrPop ρ := fun ρ => by
    have h := hm.hcur_sp ρ; rw [(hrem_nil ρ).2.2.1, List.append_nil] at h; exact h
  have hmut_eq : ∀ ρ, retCur.mutBinds ρ = mutPop ρ := fun ρ => by
    have h := hm.hcur_mp ρ; rw [(hrem_nil ρ).1, List.append_nil] at h; exact h
  have hret_rest_nil : ∀ ρ, retCur.nestedMutBinds ρ = [] ∧ retCur.compoundShrBinds ρ = [] ∧
      retCur.projMutBinds ρ = [] ∧ retCur.nestedProjMutBinds ρ = [] := fun ρ => by
    have ⟨h1, h2, h3, h4⟩ := hm.hcur_rest ρ
    have hr := hrem_nil ρ
    exact ⟨h1.symm.trans hr.2.1, h2.symm.trans hr.2.2.2.1, h3.symm.trans hr.2.2.2.2.1, h4.symm.trans hr.2.2.2.2.2⟩
  have hkp := call_projOutputDag_inKeys_props hook hallow hret hS_nil
  imodintro
  iexists wc', usedPhys', pending, ty_ret
  isplitr
  · ipureintro
    refine ⟨fun ρ => by rw [hmut_eq ρ]; exact hm.hmut_m ρ, hret_rest_nil, hkp.1, hkp.2.1, hkp.2.2.1, hkp.2.2.2,
      hm.hsub_u, hm.hf_inv', hm.hframe.han, hm.hframe.happ, hm.hframe.hΓB, hm.hframe.hsb_f,
      hm.hframe.hfl, hm.hframe.hfa, hm.hframe.hfabs, hm.hframe.hfabsf, hm.hframe.hcs, hm.hframe.hll, hm.hframe.hla,
      hm.hframe.hU, hm.hframe.hsr, hm.hframe.hec, hm.hframe.hed, hm.hframe.hsrq, hm.hframe.hls, hm.hframe.hret,
      hm.hframe.hlsd, hm.hframe.hasd, hm.hframe.hpp, hm.hframe.hextl, hm.hframe.hbw, hm.hframe.hbr, hm.hframe.hbc,
      hm.hframe.hba, hm.hframe.hdyn,
      hm.hL_fr, hm.hΓ_fr, hm.hvsb_fr, hm.hS_fr, hm.hp_mem, hm.hp_cov, hm.hp_cnt, hm.hp_ndr, hm.hp_ndp, hm.hp_fr,
      hm.hbind, hm.hS_pin, hm.hΓ_A, hm.hvsb_A, hm.hnsb⟩
  isplitl [Hbody']; · iexact Hbody'
  isplitl [Htoks]; · iexact Htoks
  isplitl [HshrW]
  · have hshr_mono :
        ([∗list] ρ ∈ info.outlivesDagOrder, ⌜ρ ≠ .erased⌝ -∗
          ([∗list] x ∈ pending.filter (·.ρ == ρ), x.pin.tokOf γt 1 x.ℓ_phys) -∗
          ([∗list] b ∈ shrPop ρ, (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u)) ⊢@{IProp GF}
        ([∗list] ρ ∈ info.outlivesDagOrder, ⌜ρ ≠ .erased⌝ -∗
          ([∗list] x ∈ pending.filter (·.ρ == ρ), x.pin.tokOf γt 1 x.ℓ_phys) -∗
          ([∗list] b ∈ retCur.shrBinds ρ, (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u)) :=
      BigSepL.bigSepL_mono fun {_} {ρ} _ => by
        iintro H %hne Htoks; rw [hshr_eq ρ]; iapply H $$ %hne Htoks
    iapply hshr_mono
    iexact HshrW
  isplitr
  · imodintro; iintro %ρ; rw [hmut_eq ρ]; iapply HmutM
  · iexact Hwand

private theorem callRet_live_place_pts_isSized
    {H : HiTyRel T GF Eff pc} (p : MrPlace) (rv : MrValue) :
    live_place_pts T pc.env p (.own 1) rv H.semInterp.resolvedTy.ty ⊢@{IProp GF}
      ⌜H.semInterp.resolvedTy.pointee.layout.isSized = true⌝ ∗
      live_place_pts T pc.env p (.own 1) rv H.semInterp.resolvedTy.ty := by
  iintro Hpts
  unfold live_place_pts live_place_pts_raw
  icases Hpts with ⟨%bs, %hdec, ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hal, Hsl⟩, #Hval⟩
  have hlay_pt := H.semInterp.tyWf.layout_eq
  rw [hp.2.2.2.1] at hlay_pt; injection hlay_pt with hpt_eq
  isplitr; · ipureintro; rw [← hpt_eq]; rfl
  iexists bs; isplitr; · ipureintro; exact hdec
  isplitr [Hval]
  · iexists id, kind, ba, asz, aal, off, sz, al
    isplitr; · ipureintro; exact hp
    iframe Hal Hsl
  · iexact Hval

private theorem mkCallRetPlaceBridge_storeBorrowFree
    {env : HiTypeEnv T GF Eff pc} (hcoh : HiEnvPolyCoherent env)
    {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (p_dest : MrPlace) (σ : SymId) (τ : SymTy) (destApp : TyApp)
    {H : HiTyRel T GF Eff pc} (hres : env.resolve? τ = some H)
    (a_l1 : ctx.carrier τ) (a_hi : H.HiTy) (rv : MrValue)
    (hcomp : CallRetAppCompat env τ H.semInterp.resolvedTy.ty p_dest destApp)
    (hb : Γ.Binds σ H a_hi) (_hrel : bridge.rel τ H hres a_l1 a_hi) :
    PlaceInboundsForTy T H.semInterp.resolvedTy.ty p_dest -∗
    live_place_pts T pc.env p_dest (.own 1) rv H.semInterp.resolvedTy.ty -∗
    H.hiOwnVal γt a_hi rv -∗
    |={⊤}=> ∃ v_llbc : LLBCVal,
      OwnValAppPlace env L Γ Γ_symB S γt F p_dest (.sym σ τ) τ destApp v_llbc := by
  iintro _ Hpts Hhi
  icases callRet_live_place_pts_isSized p_dest rv $$ Hpts with ⟨%hsz, Hpts⟩
  imod H.hi_store_val γt p_dest a_hi rv ⊤ hsz CoPset.subseteq_top $$ [Hpts Hhi] with ⟨%v', HownRel, HsemPl⟩
  · iframe Hpts Hhi
  imodintro; iexists v'; unfold OwnValAppPlace
  isplitl [HownRel]
  · iapply (OwnValLoanFrac_sym_iff env L Γ Γ_symB S γt F σ τ τ v' a_hi hres hb).mpr
    iexact HownRel
  · iapply (hcomp.1.ownPlace_to_hiSem hcoh hres γt p_dest v').mpr
    iexact HsemPl

private theorem mkCallRetPlaceBridge_storeBorrowFreeNilTuple
    {env : HiTypeEnv T GF Eff pc} (hcoh : HiEnvPolyCoherent env)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (p_dest : MrPlace) (destApp : TyApp)
    {H : HiTyRel T GF Eff pc} (a_hi : H.HiTy) (rv : MrValue)
    (hres : env.resolve? (.tuple []) = some H)
    (hcomp : CallRetAppCompat env (.tuple []) H.semInterp.resolvedTy.ty p_dest destApp) :
    PlaceInboundsForTy T H.semInterp.resolvedTy.ty p_dest -∗
    live_place_pts T pc.env p_dest (.own 1) rv H.semInterp.resolvedTy.ty -∗
    H.hiOwnVal γt a_hi rv -∗
    |={⊤}=> ∃ v_llbc : LLBCVal,
      OwnValAppPlace env L Γ Γ_symB S γt F p_dest (.tuple []) (.tuple []) destApp v_llbc := by
  iintro _ Hpts Hhi
  have hH : H = unitHiTyRel pc := by
    dsimp only [HiTypeEnv.resolve?] at hres
    rw [resolveSymHiTyRel?_unit] at hres; cases hres; rfl
  subst hH
  icases callRet_live_place_pts_isSized p_dest rv $$ Hpts with ⟨%hsz, Hpts⟩
  imod (unitHiTyRel (GF := GF) (Eff := Eff) pc).hi_store_val γt p_dest a_hi rv ⊤ hsz CoPset.subseteq_top $$
      [Hpts Hhi] with ⟨%v', HownRel, HsemPl⟩
  · iframe Hpts Hhi
  imodintro; iexists v'; unfold OwnValAppPlace
  isplitl [HownRel]
  · have hown_eq := unitHiTyRel_ownRel (GF := GF) (Eff := Eff) pc γt a_hi v'
    irevert HownRel; rw [hown_eq]
    iintro %hv; subst hv; dsimp only [LLBCVal.unit]
    iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F [] [] []).mpr
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    iapply (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F 0).mpr; itrivial
  · iapply (hcomp.1.ownPlace_to_hiSem hcoh hres γt p_dest v').mpr
    iexact HsemPl

private theorem callRet_unpack_fieldHiList
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) :
    ∀ (elems : List SymTy) (fs : FieldHiList T GF Eff pc)
      (sfs : List (Offset × _root_.MiniRust.Ty)) (mvs : List MrValue)
      (hres : FieldHiListResolved env elems fs)
      (_ : sfs.map (·.2) = fs.tys)
      (a_u : rightProdType (elems.map ctx.carrier)) (a_hi : fs.HiTy),
      FieldHiListCarrierRel env ctx bridge.rel elems fs hres a_u a_hi →
      fs.hiOwnValList γt a_hi mvs ⊢@{IProp GF}
        ⌜mvs.length = sfs.length ∧ elems.length = mvs.length⌝ ∗
        ([∗list] p ∈ (unpackRightProd ctx elems a_u).zip (mvs.zip (sfs.map (·.2))),
          OwnBorrowFreeArg env ctx bridge γt p.1.1 p.1.2 p.2.1 p.2.2)
  | [], .nil, sfs, mvs, _, htys, _, _, _ => by
    have hs : sfs = [] := by
      cases sfs with
      | nil => rfl
      | cons _ _ => simp [FieldHiList.tys, FieldHiList.semInterps] at htys
    subst hs
    cases mvs with
    | nil =>
      iintro _; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      simp only [List.zip_nil_left, List.zip_nil_right]
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons _ _ =>
      dsimp only [FieldHiList.hiOwnValList]; iintro %hf; cases hf
  | [τ], .cons H .nil, sfs, mvs, hres, htys, a_u, a_hi, hfc => by
    cases sfs with
    | nil => simp [FieldHiList.tys, FieldHiList.semInterps] at htys
    | cons f rest_s =>
      cases rest_s with
      | cons _ _ => simp [FieldHiList.tys, FieldHiList.semInterps] at htys
      | nil =>
        cases mvs with
        | nil => dsimp only [FieldHiList.hiOwnValList]; iintro %hf; cases hf
        | cons mv rest_m =>
          cases rest_m with
          | cons _ _ => dsimp only [FieldHiList.hiOwnValList]; iintro ⟨_, %hf⟩; cases hf
          | nil =>
            simp only [FieldHiList.tys, FieldHiList.semInterps, List.map_cons, List.map_nil, List.cons.injEq] at htys
            rcases a_hi with ⟨a_1, a_rest_u⟩
            dsimp only [FieldHiList.hiOwnValList]
            iintro ⟨Hhi, _⟩
            isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            simp only [unpackRightProd, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right]
            iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
            dsimp only [OwnBorrowFreeArg]
            split
            · rename_i hnone; rw [hres.1] at hnone; cases hnone
            · rename_i H' hsome
              have heqH : H' = H := by rw [hres.1] at hsome; cases hsome; rfl
              subst heqH
              iexists a_1
              isplitr; · ipureintro; exact ⟨htys.1, hfc⟩
              iexact Hhi
  | τ₁ :: τ₂ :: τs, .cons H₁ (.cons H₂ rest), sfs, mvs, hres, htys, (a₁, a_rest), (b₁, b_rest), hfc => by
    cases sfs with
    | nil => simp [FieldHiList.tys, FieldHiList.semInterps] at htys
    | cons f sfs' =>
      cases mvs with
      | nil => dsimp only [FieldHiList.hiOwnValList]; iintro %hf; cases hf
      | cons mv mvs' =>
        simp only [FieldHiList.tys, FieldHiList.semInterps, List.map_cons, List.cons.injEq] at htys
        dsimp only [FieldHiList.hiOwnValList]
        iintro ⟨Hhi, Htl⟩
        icases callRet_unpack_fieldHiList env ctx bridge γt (τ₂ :: τs) (.cons H₂ rest) sfs' mvs'
            hres.2 htys.2 a_rest b_rest hfc.2 $$ Htl with ⟨%⟨hl1, hl2⟩, Hres_tl⟩
        isplitr; · ipureintro; exact ⟨by simp [hl1], by simp [hl2]⟩
        simp only [unpackRightProd, List.map_cons, List.zip_cons_cons]
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [Hhi]
        · dsimp only [OwnBorrowFreeArg]
          split
          · rename_i hnone; rw [hres.1] at hnone; cases hnone
          · rename_i H' hsome
            have heqH : H' = H₁ := by rw [hres.1] at hsome; cases hsome; rfl
            subst heqH
            iexists b₁
            isplitr; · ipureintro; exact ⟨htys.1, hfc.1⟩
            iexact Hhi
        · iexact Hres_tl
  | [], .cons _ _, _, _, hres, _, _, _, _ | _ :: _, .nil, _, _, hres, _, _, _, _
  | [_], .cons _ (.cons _ _), _, _, hres, _, _, _, _ | _ :: _ :: _, .cons _ .nil, _, _, hres, _, _, _, _ => by
    simp [FieldHiListResolved] at hres

private theorem mkCallRetPlaceBridge_unpackBorrowFreeTuple
    {env : HiTypeEnv T GF Eff pc} (htup : HiEnvTupleCoherent env)
    {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    (γt : LLBCThreadId) (τs : List SymTy) {H : HiTyRel T GF Eff pc}
    (hres : env.resolve? (.tuple τs) = some H)
    (a_l1 : ctx.carrier (.tuple τs)) (a_hi : H.HiTy) (rv : MrValue)
    (hrel : bridge.rel (.tuple τs) H hres a_l1 a_hi) :
    H.hiOwnVal γt a_hi rv -∗
    ∃ mrParts : List (MrValue × _root_.MiniRust.Ty),
      ⌜mrTupleParts? rv H.semInterp.resolvedTy.ty = some mrParts ∧ τs.length = mrParts.length⌝ ∗
      ([∗list] p ∈ (unpackRightProd ctx τs (cast (ctx.carrier_tuple τs) a_l1)).zip mrParts,
        OwnBorrowFreeArg env ctx bridge γt p.1.1 p.1.2 p.2.1 p.2.2) := by
  cases τs with
  | nil =>
    have hH : H = unitHiTyRel pc := by
      dsimp only [HiTypeEnv.resolve?] at hres
      rw [resolveSymHiTyRel?_unit] at hres; cases hres; rfl
    subst hH
    iintro Hhi
    icases (unitHiTyRel_hiOwnVal_iff pc γt a_hi rv).mp $$ Hhi with %hrv; subst hrv
    iexists []
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    rw [List.zip_nil_right]
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons t ts =>
    obtain ⟨fs, sizedFields, head, hwf, htys, hnp, hres_fs, rfl⟩ := htup (t :: ts) H (by simp) hres
    have hfc := bridge.rel_tuple (t :: ts) fs sizedFields head hwf htys hnp hres_fs hres a_l1 a_hi hrel
    cases rv with
    | Tuple mvs =>
      iintro Hhi; irevert Hhi; dsimp only [tupleHiTyRel, tupleHiTyRelWithSem]; iintro Hhi
      icases callRet_unpack_fieldHiList env ctx bridge γt (t :: ts) fs sizedFields mvs hres_fs htys
          (cast (ctx.carrier_tuple (t :: ts)) a_l1) a_hi hfc $$ Hhi with ⟨%⟨hmv_len, hts_len⟩, Hlist⟩
      iexists (mvs.zip (sizedFields.map (·.2)))
      isplitr
      · ipureintro; refine ⟨?_, ?_⟩
        · dsimp only [tupleSemTyInterp, tupleResolvedTy]; simp [mrTupleParts?, hmv_len]
        · simp [hts_len, hmv_len]
      · iexact Hlist
    | _ =>
      iintro Hhi; irevert Hhi; dsimp only [tupleHiTyRel, tupleHiTyRelWithSem]
      iintro %hf; cases hf

private theorem callRet_symTyAppCompat_refMut
    {env : HiTypeEnv T GF Eff pc} (hcoh : HiEnvPolyCoherent env)
    {τ_top : SymTy} {destApp : TyApp} (hcomp : SymTyAppCompat env τ_top destApp) :
    ∀ {γt : LLBCThreadId} {ρ : RegionVar} {τ_in : SymTy} {H_in : HiTyRel T GF Eff pc}
      {rty_top : ResolvedTy} {p_dest p_in : MrPlace} {ℓ : LLBC.Loan} {v_in : LLBCVal},
      τ_top = .ref ρ τ_in .Mut →
      env.resolve? τ_in = some H_in →
      TyApp.resolve? T pc env.hκ.toInstCtx destApp false 64 = .ok rty_top →
      live_place_pts T pc.env p_dest (.own 1) (.Ptr p_in.ptr) rty_top.ty ∗
        (ℓ ↦addr p_in) ∗ H_in.semInterp.ownPlace γt p_in v_in ⊢@{IProp GF}
        (evalTyAppPreds env.hκ.toInstCtx destApp).ownPlace γt p_dest (.borrowMut ℓ v_in) := by
  induction hcomp with
  | typeVar hres hrl htrs hgp hget hres_a hsized _ ih =>
    intro γt ρ τ_in H_in rty_top p_dest p_in ℓ v_in hτ hres_in hres_top
    rw [hres] at hres_top; injection hres_top with he; subst he
    refine .trans (ih hτ hres_in hres_a) ?_
    exact (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx
      hres hrl htrs hgp hget hres_a hsized γt p_dest (.borrowMut ℓ v_in)).2
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid hfOwn _ _ _ ih =>
    intro γt ρ τ_in H_in rty_top p_dest p_in ℓ v_in hτ hres_in hres_top
    rw [hres] at hres_top; injection hres_top with he; subst he
    rw [evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx
      hres hrl htrs hgp hadt hkind hct hres_mid γt p_dest (.borrowMut ℓ v_in)]
    exact (ih hτ hres_in hres_mid).trans (hfOwn γt p_dest (.borrowMut ℓ v_in)).2
  | patternPoly hres hrl htrs hgp hres_b hty hfOwn _ _ _ ih =>
    intro γt ρ τ_in H_in rty_top p_dest p_in ℓ v_in hτ hres_in hres_top
    rw [hres] at hres_top; injection hres_top with he; subst he
    refine .trans ?_ (hfOwn γt p_dest (.borrowMut ℓ v_in)).2
    rw [← hty]; exact ih hτ hres_in hres_b
  | @refMut _ _ id tyApps cArgs trArgs _ _ _ inner _ _ hres hrl htrs hgp _ hcomp_in =>
    intro γt ρ τ_in H_in rty_top p_dest p_in ℓ v_in hτ hres_in hres_top
    injection hτ with _ hti _; subst hti
    rw [hres] at hres_top; injection hres_top with he; subst he
    rw [evalTyAppPreds_poly_ownPlace_refMut env.hκ.toInstCtx hres hrl htrs hgp γt p_dest ℓ v_in]
    iintro ⟨Hpts, #Haddr, Hpl⟩; iexists p_in
    isplitl [Hpts]; · iexact Hpts
    isplitr; · iexact Haddr
    iapply (hcomp_in.ownPlace_to_hiSem hcoh hres_in γt p_in v_in).mpr; iexact Hpl
  | hiResolved hleaf hshape =>
    intro _ _ _ _ _ _ _ _ _ hτ _ _; subst hτ
    exact False.elim (SymTyIsLeafOrOpaque.of_regionShapeEq hleaf hshape)
  | patternSym _ _ _ | structTuple | structAdt | enumAdt | array | box | adtBox
  | refShr | rawPtr | fnPtr | never | slice | unsafeCell =>
    intro _ _ _ _ _ _ _ _ _ hτ; cases hτ

private theorem mkCallRetPlaceBridge_storeRefMut
    {env : HiTypeEnv T GF Eff pc} (hcoh : HiEnvPolyCoherent env)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (p_dest p_in : MrPlace) (ℓ : LLBC.Loan) (σ : SymId) (ρ : RegionVar) (τ_in : SymTy)
    (destApp : TyApp) {H_in : HiTyRel T GF Eff pc} (a_hi : H_in.HiTy) (v_in : LLBCVal)
    (hcomp : CallRetAppCompat env (.ref ρ τ_in .Mut) (.Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee)) p_dest destApp)
    (hres : env.resolve? τ_in = some H_in) (hb : Γ.Binds σ H_in a_hi)
    (huns : isUnsizedTarget env τ_in = false) :
    PlaceInboundsForTy T (.Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee)) p_dest -∗
    live_place_pts T pc.env p_dest (.own 1) (.Ptr p_in.ptr)
      (.Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee)) -∗
    (L ℓ ↦addr p_in) -∗ H_in.ownHiPlace γt p_in a_hi v_in -∗ PlaceInboundsFor H_in p_in -∗
    |={⊤}=> ∃ v_llbc : LLBCVal,
      OwnValAppPlace env L Γ Γ_symB S γt F p_dest (.borrowMut ℓ (.sym σ τ_in)) (.ref ρ τ_in .Mut) destApp v_llbc := by
  iintro _ Hpts #Haddr Hhi _
  unfold HiTyRel.ownHiPlace
  icases Hhi with ⟨HownRel, HsemPl⟩
  obtain ⟨rty_top, hr_top, hrty_eq, _⟩ := hcomp.2.2
  irevert Hpts; rw [← hrty_eq]; iintro Hpts
  imodintro; iexists (.borrowMut (L ℓ) v_in); unfold OwnValAppPlace
  isplitl [HownRel]
  · iapply (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ (.sym σ τ_in) ρ τ_in (.borrowMut (L ℓ) v_in) huns).mpr
    iexists v_in; isplitr; · ipureintro; rfl
    iapply (OwnValLoanFrac_sym_iff env L Γ Γ_symB S γt F.atInner σ τ_in τ_in v_in a_hi hres hb).mpr
    iexact HownRel
  · iapply (callRet_symTyAppCompat_refMut hcoh hcomp.1 rfl hres hr_top)
    iframe Hpts Haddr HsemPl

private theorem callRet_symTyAppCompat_refShr
    {env : HiTypeEnv T GF Eff pc}
    {τ_top : SymTy} {destApp : TyApp} (hcomp : SymTyAppCompat env τ_top destApp) :
    ∀ {γt : LLBCThreadId} {ρ : RegionVar} {τ_in : SymTy}
      {rty_top : ResolvedTy} {p_dest p_in : MrPlace} {ℓ : LLBC.Loan},
      τ_top = .ref ρ τ_in .Shared →
      TyApp.resolve? T pc env.hκ.toInstCtx destApp false 64 = .ok rty_top →
      live_place_pts T pc.env p_dest (.own 1) (.Ptr p_in.ptr) rty_top.ty ∗
        (ℓ ↦addr p_in) ⊢@{IProp GF}
        (evalTyAppPreds env.hκ.toInstCtx destApp).ownPlace γt p_dest (.borrowShr ℓ) := by
  induction hcomp with
  | typeVar hres hrl htrs hgp hget hres_a hsized _ ih =>
    intro γt ρ τ_in rty_top p_dest p_in ℓ hτ hres_top
    rw [hres] at hres_top; injection hres_top with he; subst he
    refine .trans (ih (γt := γt) hτ hres_a) ?_
    exact (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx
      hres hrl htrs hgp hget hres_a hsized γt p_dest (.borrowShr ℓ)).2
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid hfOwn _ _ _ ih =>
    intro γt ρ τ_in rty_top p_dest p_in ℓ hτ hres_top
    rw [hres] at hres_top; injection hres_top with he; subst he
    rw [evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx
      hres hrl htrs hgp hadt hkind hct hres_mid γt p_dest (.borrowShr ℓ)]
    exact (ih (γt := γt) hτ hres_mid).trans (hfOwn γt p_dest (.borrowShr ℓ)).2
  | patternPoly hres hrl htrs hgp hres_b hty hfOwn _ _ _ ih =>
    intro γt ρ τ_in rty_top p_dest p_in ℓ hτ hres_top
    rw [hres] at hres_top; injection hres_top with he; subst he
    refine .trans ?_ (hfOwn γt p_dest (.borrowShr ℓ)).2
    rw [← hty]; exact ih (γt := γt) hτ hres_b
  | refShr hres hrl htrs hgp _ _ =>
    intro γt ρ τ_in rty_top p_dest p_in ℓ hτ hres_top
    rw [hres] at hres_top; injection hres_top with he; subst he
    rw [evalTyAppPreds_poly_ownPlace_refShr env.hκ.toInstCtx hres hrl htrs hgp γt p_dest (by simp) rfl]
    iintro ⟨Hpts, #Haddr⟩; iexists ℓ, p_in; isplitr; (· ipureintro; rfl); iframe Hpts Haddr
  | @hiResolved τ₀ _ _ _ _ _ hshape hres_none =>
    intro _ _ _ _ _ _ _ hτ _ _; subst hτ
    cases τ₀ <;> unfold RegionShapeEq at hshape <;>
      first | (rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at hshape; cases hshape) |
        (dsimp only [HiTypeEnv.resolve?] at hres_none; rw [resolveSymHiTyRel?.eq_def] at hres_none; cases hres_none)
  | patternSym _ _ _ | structTuple | structAdt | enumAdt | array | refMut | box | adtBox
  | rawPtr | fnPtr | never | slice | unsafeCell =>
    intro _ _ _ _ _ _ _ hτ _; cases hτ

private theorem mkCallRetPlaceBridge_storeRefShr
    {env : HiTypeEnv T GF Eff pc}
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (p_dest p_in : MrPlace) (ℓ : LLBC.Loan) (ρ : RegionVar) (τ_in : SymTy)
    (destApp : TyApp) {H_in : HiTyRel T GF Eff pc} {e_pin : ShrLoanPinEntry T GF Eff pc} {q : Qp}
    (hcomp : CallRetAppCompat env (.ref ρ τ_in .Shared) (.Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee)) p_dest destApp)
    (hS : S.get? (L ℓ) = some e_pin) (hF : F.get? [] ℓ = some q)
    (_huns : isUnsizedTarget env τ_in = false) :
    PlaceInboundsForTy T (.Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee)) p_dest -∗
    live_place_pts T pc.env p_dest (.own 1) (.Ptr p_in.ptr)
      (.Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee)) -∗
    (L ℓ ↦addr p_in) -∗ e_pin.tokOf γt q (L ℓ) -∗
    |={⊤}=> ∃ v_llbc : LLBCVal,
      OwnValAppPlace env L Γ Γ_symB S γt F p_dest (.borrowShr ℓ τ_in) (.ref ρ τ_in .Shared) destApp v_llbc := by
  iintro _ Hpts #Haddr Htok
  obtain ⟨rty_top, hr_top, hrty_eq, _⟩ := hcomp.2.2
  irevert Hpts; rw [← hrty_eq]; iintro Hpts
  imodintro; iexists (.borrowShr (L ℓ)); unfold OwnValAppPlace
  isplitl [Htok]
  · iapply (OwnValLoanFrac_borrowShr_of_native env L Γ Γ_symB S γt F ℓ τ_in ρ τ_in hF hS)
    iexact Htok
  · iapply (callRet_symTyAppCompat_refShr hcomp.1 rfl hr_top)
    iframe Hpts Haddr

private theorem callRet_box_place_eq {p' : MrPlace} {bid : AllocId}
    (hprov : p'.ptr.thin_pointer.provenance = some (bid, ()))
    (hmeta : p'.ptr.metadata = none)
    (halg : p'.aligned = true) :
    ({ ptr := ({ addr := p'.ptr.thin_pointer.addr, provenance := some (bid, ()) } :
        ThinPointer (BasicProvenance Unit)).widen none,
       aligned := true } : MrPlace) = p' := by
  rcases p' with ⟨⟨⟨addr, prov⟩, meta_p⟩, alg⟩
  dsimp only at hprov hmeta halg
  subst hprov; subst hmeta; subst halg; rfl

omit [LLBCBaseGS GF] in
private theorem callRet_boxHeapPointeeRes_of_ne_slice (p_heap : MrPlace) (bid : AllocId)
    (mv_in : MrValue) {ty_in : _root_.MiniRust.Ty} (hnsl : ∀ el, ty_in ≠ .Slice el) :
    boxHeapPointeeRes pc p_heap bid mv_in ty_in ⊢@{IProp GF}
      ∃ (sz_in : Size) (al_in : Align),
        ⌜p_heap.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧
          0 < p_heap.ptr.thin_pointer.addr ∧
          al_in.isAligned p_heap.ptr.thin_pointer.addr = true ∧
          SpecInt.inBounds (p_heap.ptr.thin_pointer.addr + sz_in.bytes) .Unsigned (Target.ptrSize T) = true ∧
          ty_in.layout? T = some (.Sized sz_in al_in)⌝ ∗
        stackSlotTok T bid .Heap p_heap.ptr.thin_pointer.addr sz_in al_in ∗
        live_place_pts T pc.env p_heap (.own 1) mv_in ty_in := by
  unfold boxHeapPointeeRes
  cases ty_in with
  | Slice el => exact False.elim (hnsl el rfl)
  | _ => exact .rfl

private theorem callRet_symTyAppCompat_box
    {env : HiTypeEnv T GF Eff pc}
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    {τ_top : SymTy} {destApp : TyApp} (hcomp : SymTyAppCompat env τ_top destApp) :
    ∀ {τ_in : SymTy} {rty_top : ResolvedTy} {p_dest p_heap : MrPlace} {bid : AllocId}
      {mv_in : MrValue} {ty_in : _root_.MiniRust.Ty} {v_in : SymVal},
      τ_top = .box τ_in →
      TyApp.resolve? T pc env.hκ.toInstCtx destApp false 64 = .ok rty_top →
      (∀ innerApp irty,
        SymTyAppCompat env τ_in innerApp →
        TyApp.resolve? T pc env.hκ.toInstCtx innerApp false 64 = .ok irty →
        irty.ty = ty_in ∧ (∀ el, ty_in ≠ .Slice el) ∧ ty_in.Wf T pc.env.prog) →
      live_place_pts T pc.env p_dest (.own 1) (.Ptr p_heap.ptr) rty_top.ty -∗
      boxHeapPointeeRes pc p_heap bid mv_in ty_in -∗
      (∀ (innerApp : TyApp),
        ⌜CallRetAppCompat env τ_in ty_in p_heap innerApp⌝ -∗
        PlaceInboundsForTy T ty_in p_heap -∗
        live_place_pts T pc.env p_heap (.own 1) mv_in ty_in -∗
        ([∗list] ℓ ∈ callRetShrLoans v_in,
          match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
        |={⊤}=> ∃ v_llbc_in : LLBCVal,
          OwnValAppPlace env L Γ Γ_symB S γt F.atInner p_heap v_in τ_in innerApp v_llbc_in) -∗
      ([∗list] ℓ ∈ callRetShrLoans v_in,
        match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
      |={⊤}=> ∃ v_llbc_in : LLBCVal,
        (evalTyAppPreds env.hκ.toInstCtx destApp).ownPlace γt p_dest (.box p_heap v_llbc_in) ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.atInner v_in τ_in v_llbc_in := by
  induction hcomp with
  | typeVar hres hrl htrs hgp hget hres_a hsized _ ih =>
    intro τ_in rty_top p_dest p_heap bid mv_in ty_in v_in hτ hres_top hty_in
    rw [hres] at hres_top; injection hres_top with he; subst he
    iintro Hpts Hbox Hw Htoks
    imod (ih hτ hres_a hty_in) $$ Hpts Hbox Hw Htoks with ⟨%v_in_l, Hpl, Hfr⟩
    imodintro; iexists v_in_l; isplitl [Hpl]
    · iapply (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx
        hres hrl htrs hgp hget hres_a hsized γt p_dest (.box p_heap v_in_l)).mpr
      iexact Hpl
    · iexact Hfr
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid hfOwn _ _ _ ih =>
    intro τ_in rty_top p_dest p_heap bid mv_in ty_in v_in hτ hres_top hty_in
    rw [hres] at hres_top; injection hres_top with he; subst he
    iintro Hpts Hbox Hw Htoks
    imod (ih hτ hres_mid hty_in) $$ Hpts Hbox Hw Htoks with ⟨%v_in_l, Hpl, Hfr⟩
    imodintro; iexists v_in_l; isplitl [Hpl]
    · rw [evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx
        hres hrl htrs hgp hadt hkind hct hres_mid γt p_dest (.box p_heap v_in_l)]
      iapply (hfOwn γt p_dest (.box p_heap v_in_l)).mpr; iexact Hpl
    · iexact Hfr
  | patternPoly hres hrl htrs hgp hres_b hty hfOwn _ _ _ ih =>
    intro τ_in rty_top p_dest p_heap bid mv_in ty_in v_in hτ hres_top hty_in
    rw [hres] at hres_top; injection hres_top with he; subst he
    iintro Hpts Hbox Hw Htoks
    irevert Hpts; rw [← hty]; iintro Hpts
    imod (ih hτ hres_b hty_in) $$ Hpts Hbox Hw Htoks with ⟨%v_in_l, Hpl, Hfr⟩
    imodintro; iexists v_in_l; isplitl [Hpl]
    · iapply (hfOwn γt p_dest (.box p_heap v_in_l)).mpr; iexact Hpl
    · iexact Hfr
  | @box _ id tyApps cArgs trArgs _ _ _ inner _ _ _ hres hrl htrs hgp _ hcomp_in =>
    intro τ_in rty_top p_dest p_heap bid mv_in ty_in v_in hτ hres_top hty_in
    injection hτ with hti; subst hti
    rw [hres] at hres_top; injection hres_top with he; subst he
    obtain ⟨irty, hres_in⟩ := hcomp_in.resolve?_ok
    obtain ⟨hirty_eq, hnotSlice, hty_wf⟩ := hty_in (.poly inner tyApps cArgs trArgs) irty hcomp_in hres_in
    iintro Hpts Hbox Hw Htoks
    icases callRet_boxHeapPointeeRes_of_ne_slice p_heap bid mv_in hnotSlice $$ Hbox with
      ⟨%sz_in, %al_in, %hp_b, Hstok, Hpts_in⟩
    icases stackSlotTok_to_live_place_inbounds bid .Heap p_heap.ptr.thin_pointer.addr sz_in al_in $$ Hstok with
      ⟨Hstok, #Hlive⟩
    have hcompat_in : CallRetAppCompat env _ ty_in p_heap (.poly inner tyApps cArgs trArgs) :=
      ⟨hcomp_in, hp_b.2.2.1, ⟨irty, hres_in, hirty_eq, hty_wf⟩⟩
    irevert Hlive; rw [callRet_box_place_eq hp_b.1 hp_b.2.1 hp_b.2.2.1]; iintro #Hlive
    ihave Hinb_in : PlaceInboundsForTy T ty_in p_heap $$ []
    · unfold PlaceInboundsForTy; rw [hp_b.2.2.2.2.2.2]
      isplitr; · ipureintro; exact ⟨hp_b.2.2.2.1, hp_b.2.2.2.2.1, hp_b.2.2.2.2.2.1⟩
      iexact Hlive
    imod Hw $$ %(.poly inner tyApps cArgs trArgs) %hcompat_in Hinb_in Hpts_in Htoks with ⟨%v_in_l, Hown_in⟩
    irevert Hown_in; unfold OwnValAppPlace; iintro ⟨Hfr_in, Hpl_in⟩
    imodintro; iexists v_in_l
    isplitl [Hpts Hstok Hpl_in]
    · rw [evalTyAppPreds_poly_ownPlace_box env.hκ.toInstCtx hres hrl htrs hgp γt p_dest p_heap v_in_l]
      iexists bid, sz_in, al_in
      isplitr
      · ipureintro; refine ⟨hp_b.1, hp_b.2.1, hp_b.2.2.1, hp_b.2.2.2.1, hp_b.2.2.2.2.1, ?_⟩
        rw [hres_in]; dsimp only; rw [hirty_eq]; exact hp_b.2.2.2.2.2.2
      iframe Hpts Hstok Hpl_in
    · iexact Hfr_in
  | @adtBox _ id tyApps cArgs trArgs _ _ _ declId tArgs cArgs' trArgs' adt mConsts' rTraits' inner _ _
      hres hrl htrs hgp hadt hna hct hnone hbox ht0 _ hcomp_in =>
    intro τ_in rty_top p_dest p_heap bid mv_in ty_in v_in hτ hres_top hty_in
    injection hτ with hti; subst hti
    rw [hres] at hres_top; injection hres_top with he; subst he
    obtain ⟨irty, hres_in⟩ := hcomp_in.resolve?_ok
    obtain ⟨hirty_eq, hnotSlice, hty_wf⟩ := hty_in (.poly inner tyApps cArgs trArgs) irty hcomp_in hres_in
    iintro Hpts Hbox Hw Htoks
    icases callRet_boxHeapPointeeRes_of_ne_slice p_heap bid mv_in hnotSlice $$ Hbox with
      ⟨%sz_in, %al_in, %hp_b, Hstok, Hpts_in⟩
    icases stackSlotTok_to_live_place_inbounds bid .Heap p_heap.ptr.thin_pointer.addr sz_in al_in $$ Hstok with
      ⟨Hstok, #Hlive⟩
    have hcompat_in : CallRetAppCompat env _ ty_in p_heap (.poly inner tyApps cArgs trArgs) :=
      ⟨hcomp_in, hp_b.2.2.1, ⟨irty, hres_in, hirty_eq, hty_wf⟩⟩
    irevert Hlive; rw [callRet_box_place_eq hp_b.1 hp_b.2.1 hp_b.2.2.1]; iintro #Hlive
    ihave Hinb_in : PlaceInboundsForTy T ty_in p_heap $$ []
    · unfold PlaceInboundsForTy; rw [hp_b.2.2.2.2.2.2]
      isplitr; · ipureintro; exact ⟨hp_b.2.2.2.1, hp_b.2.2.2.2.1, hp_b.2.2.2.2.2.1⟩
      iexact Hlive
    imod Hw $$ %(.poly inner tyApps cArgs trArgs) %hcompat_in Hinb_in Hpts_in Htoks with ⟨%v_in_l, Hown_in⟩
    irevert Hown_in; unfold OwnValAppPlace; iintro ⟨Hfr_in, Hpl_in⟩
    imodintro; iexists v_in_l
    isplitl [Hpts Hstok Hpl_in]
    · rw [evalTyAppPreds_poly_ownPlace_adtBox env.hκ.toInstCtx hres hrl htrs hgp hadt hna hct hnone hbox ht0
        γt p_dest p_heap v_in_l]
      iexists bid, sz_in, al_in
      isplitr
      · ipureintro; refine ⟨hp_b.1, hp_b.2.1, hp_b.2.2.1, hp_b.2.2.2.1, hp_b.2.2.2.2.1, ?_⟩
        rw [hres_in]; dsimp only; rw [hirty_eq]; exact hp_b.2.2.2.2.2.2
      iframe Hpts Hstok Hpl_in
    · iexact Hfr_in
  | hiResolved hleaf hshape =>
    intro _ _ _ _ _ _ _ _ hτ _ _; subst hτ
    exact False.elim (SymTyIsLeafOrOpaque.of_regionShapeEq hleaf hshape)
  | patternSym _ _ _ | structTuple | structAdt | enumAdt | array | refMut
  | refShr | rawPtr | fnPtr | never | slice | unsafeCell =>
    intro _ _ _ _ _ _ _ _ hτ _ _; cases hτ

private theorem mkCallRetPlaceBridge_storeBox
    {env : HiTypeEnv T GF Eff pc}
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (p_dest p_heap : MrPlace) (bid : AllocId)
    (mv_in : MrValue) (ty_in ty_box : _root_.MiniRust.Ty)
    (v_in : SymVal) (τ_in : SymTy) (destApp : TyApp)
    (hcomp : CallRetAppCompat env (.box τ_in) ty_box p_dest destApp)
    (hty_in : ∀ innerApp irty,
      SymTyAppCompat env τ_in innerApp →
      TyApp.resolve? T pc env.hκ.toInstCtx innerApp false 64 = .ok irty →
      irty.ty = ty_in ∧ (∀ el, ty_in ≠ .Slice el) ∧ ty_in.Wf T pc.env.prog) :
    PlaceInboundsForTy T ty_box p_dest -∗
    live_place_pts T pc.env p_dest (.own 1) (.Ptr p_heap.ptr) ty_box -∗
    boxHeapPointeeRes pc p_heap bid mv_in ty_in -∗
    (∀ (innerApp : TyApp),
      ⌜CallRetAppCompat env τ_in ty_in p_heap innerApp⌝ -∗
      PlaceInboundsForTy T ty_in p_heap -∗
      live_place_pts T pc.env p_heap (.own 1) mv_in ty_in -∗
      ([∗list] ℓ ∈ callRetShrLoans v_in,
        match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
      |={⊤}=> ∃ v_llbc_in : LLBCVal,
        OwnValAppPlace env L Γ Γ_symB S γt F.atInner p_heap v_in τ_in innerApp v_llbc_in) -∗
    ([∗list] ℓ ∈ callRetShrLoans v_in,
      match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
    |={⊤}=> ∃ v_llbc : LLBCVal,
      OwnValAppPlace env L Γ Γ_symB S γt F p_dest (.box v_in) (.box τ_in) destApp v_llbc := by
  iintro _ Hpts Hbox Hw Htoks
  obtain ⟨rty_top, hr_top, hrty_eq, _⟩ := hcomp.2.2
  irevert Hpts; rw [← hrty_eq]; iintro Hpts
  imod (callRet_symTyAppCompat_box L Γ Γ_symB S γt F hcomp.1 rfl hr_top hty_in) $$
      Hpts Hbox Hw Htoks with ⟨%v_in_l, Hpl, Hfr⟩
  imodintro; iexists (.box p_heap v_in_l); unfold OwnValAppPlace
  isplitl [Hfr]
  · iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F v_in τ_in p_heap v_in_l).mpr
    iexact Hfr
  · iexact Hpl

omit [LLBCBaseGS GF] in
private theorem callRet_placeInbounds_offset
    {ty_p ty_c : _root_.MiniRust.Ty} {sz subSz : Size} {al subAl : Align}
    {p_root : MrPlace} {off : Offset}
    (hlay_p : ty_p.layout? T = some (.Sized sz al))
    (hlay_c : ty_c.layout? T = some (.Sized subSz subAl))
    (hfit : off.raw + subSz.raw ≤ sz.raw)
    (hal_sub : subAl.isAligned (p_root.ptr.thin_pointer.addr + off.bytes) = true) :
    PlaceInboundsForTy (GF := GF) T ty_p p_root ⊢@{IProp GF}
      PlaceInboundsForTy (GF := GF) T ty_c (placeOffset p_root off) := by
  have hfit_b : off.bytes + subSz.bytes ≤ sz.bytes := by
    simp only [Size.bytes, Int.ofNat_eq_natCast]; exact_mod_cast hfit
  unfold PlaceInboundsForTy; rw [hlay_p, hlay_c]
  iintro ⟨%hb_p, #Hlive_p⟩
  isplitr; · ipureintro; exact hb_p.sub_place hfit_b hal_sub
  · iapply (live_place_inbounds_offset p_root sz off subSz hfit) $$ Hlive_p

private theorem callRet_ownValLoanFracList_len
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {F : BorShrFracMap} :
    ∀ (k : Nat) (vs : List SymVal) (τs : List SymTy) (vs_llbc : List LLBCVal),
      OwnValLoanFracList env L Γ Γ_symB S γt F k vs τs vs_llbc ⊢@{IProp GF}
        ⌜vs_llbc.length = vs.length⌝
  | k, [], _, [] => by iintro _; ipureintro; rfl
  | k, v :: vs, τ :: τs, v_l :: vs_l => by
    iintro H
    icases (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k v vs τ τs v_l vs_l).mp $$ H with ⟨_, Htl⟩
    icases callRet_ownValLoanFracList_len (k + 1) vs τs vs_l $$ Htl with %hl
    ipureintro; simp [hl]
  | k, [], [], v_l :: vs_l => by
    iintro H; iexfalso
    iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] [] (v_l :: vs_l) (by simp)).1
    iexact H
  | k, [], t :: ts, vs_l => by
    iintro H; iexfalso
    iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] (t :: ts) vs_l (by simp)).1
    iexact H
  | k, v :: vs, [], vs_l => by
    iintro H; iexfalso
    iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (v :: vs) [] vs_l (by simp)).1
    iexact H
  | k, v :: vs, t :: ts, [] => by
    iintro H; iexfalso
    iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (v :: vs) (t :: ts) [] (by simp)).1
    iexact H

private theorem callRet_storeTuple_fields_bupd
    {env : HiTypeEnv T GF Eff pc} (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (p_dest : MrPlace) (hal_dest : p_dest.aligned = true)
    (sz_tup : Size) (al_tup : Align) (ty_tup : _root_.MiniRust.Ty)
    (hlay_tup : ty_tup.layout? T = some (.Sized sz_tup al_tup)) :
    ∀ (k : Nat) (vs : List SymVal) (τs : List SymTy) (fieldApps : List TyApp)
      (sfs : List (Offset × _root_.MiniRust.Ty)) (mvs : List MrValue)
      (_ : vs.length = τs.length) (h2 : τs.length = fieldApps.length)
      (h3 : fieldApps.length = sfs.length) (_ : sfs.length = mvs.length),
      (∀ i (hi : i < fieldApps.length), ∃ rty_i subSz subAl,
        TyApp.resolve? T pc env.hκ.toInstCtx fieldApps[i] false 64 = .ok rty_i ∧
        rty_i.ty = (sfs[i]'(h3 ▸ hi)).2 ∧
        (sfs[i]'(h3 ▸ hi)).2.layout? T = some (.Sized subSz subAl) ∧
        (sfs[i]'(h3 ▸ hi)).2.Wf T pc.env.prog ∧
        (sfs[i]'(h3 ▸ hi)).1.raw + subSz.raw ≤ sz_tup.raw ∧
        subAl.isAligned (p_dest.ptr.thin_pointer.addr + (sfs[i]'(h3 ▸ hi)).1.bytes) = true ∧
        SymTyAppCompat env (τs[i]'(h2 ▸ hi)) fieldApps[i]) →
      PlaceInboundsForTy T ty_tup p_dest -∗
      ([∗list] f; mv ∈ sfs; mvs, live_place_pts T pc.env (placeOffset p_dest f.1) (.own 1) mv f.2) -∗
      ([∗list] j ↦ p ∈ vs.zip (τs.zip (mvs.zip (sfs.map (·.2)))),
        ∀ (p_i : MrPlace) (pt_i : TyApp),
          ⌜CallRetAppCompat env p.2.1 p.2.2.2 p_i pt_i⌝ -∗
          PlaceInboundsForTy T p.2.2.2 p_i -∗
          live_place_pts T pc.env p_i (.own 1) p.2.2.1 p.2.2.2 -∗
          ([∗list] ℓ ∈ callRetShrLoans p.1,
            match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
          |={⊤}=> ∃ v_llbc_i : LLBCVal,
            OwnValAppPlace env L Γ Γ_symB S γt (F.atIdx (k + j)) p_i p.1 p.2.1 pt_i v_llbc_i) -∗
      ([∗list] ℓ ∈ callRetShrLoansList vs,
        match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
      |={⊤}=> ∃ vs_llbc : List LLBCVal,
        OwnValLoanFracList env L Γ Γ_symB S γt F k vs τs vs_llbc ∗
        evalOwnPlaceFieldList env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx)
          fieldApps p_dest sfs γt vs_llbc 64
  | k, [], [], [], [], [], _, _, _, _, _ => by
    iintro _ _ _ _
    imodintro; iexists []
    isplitr
    · iapply (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F k).mpr; itrivial
    · unfold evalOwnPlaceFieldList; itrivial
  | k, v :: vs', τ :: τs', ti :: tis', ⟨off, fty⟩ :: sfs', mv :: mvs',
      h1, h2, h3, h4, hfields => by
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2 h3 h4
    obtain ⟨rty_0, subSz_0, subAl_0, hres_0, hty_0, hlay_0, hwf_0, hfit_0, hal_0, hcomp_0⟩ := hfields 0 (by simp)
    simp only [List.getElem_cons_zero] at hres_0 hty_0 hlay_0 hwf_0 hfit_0 hal_0 hcomp_0
    iintro #Hinb_tup Hpts_list Hwands Htoks
    icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mp $$ Hpts_list with ⟨Hpts_hd, Hpts_tl⟩
    irevert Hwands; simp only [List.map_cons, List.zip_cons_cons]; iintro Hwands
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hwands with ⟨Hw_hd, Hw_tl⟩
    irevert Htoks; dsimp only [callRetShrLoansList]; iintro Htoks
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Htoks with ⟨Htok_hd, Htok_tl⟩
    have hcompat_0 : CallRetAppCompat env τ fty (placeOffset p_dest off) ti :=
      ⟨hcomp_0, by simpa [placeOffset] using hal_dest, ⟨rty_0, hres_0, hty_0, hwf_0⟩⟩
    ihave #Hinb_0 := callRet_placeInbounds_offset hlay_tup hlay_0 hfit_0 hal_0 $$ Hinb_tup
    imod Hw_hd $$ %(placeOffset p_dest off) %ti %hcompat_0 Hinb_0 Hpts_hd Htok_hd with ⟨%v_0, Hown_0⟩
    irevert Hown_0; unfold OwnValAppPlace; iintro ⟨Hfr_0, Hpl_0⟩
    have hfields' : ∀ i (hi : i < tis'.length), ∃ rty_i subSz subAl,
        TyApp.resolve? T pc env.hκ.toInstCtx tis'[i] false 64 = .ok rty_i ∧
        rty_i.ty = sfs'[i].2 ∧
        sfs'[i].2.layout? T = some (.Sized subSz subAl) ∧
        sfs'[i].2.Wf T pc.env.prog ∧
        sfs'[i].1.raw + subSz.raw ≤ sz_tup.raw ∧
        subAl.isAligned (p_dest.ptr.thin_pointer.addr + sfs'[i].1.bytes) = true ∧
        SymTyAppCompat env τs'[i] tis'[i] := fun i hi => by
      have hm := hfields (i + 1) (by simp; omega)
      simpa using hm
    have Hw_tl_ent :
        ([∗list] j ↦ p ∈ vs'.zip (τs'.zip (mvs'.zip (sfs'.map (·.2)))),
          ∀ (p_i : MrPlace) (pt_i : TyApp),
            ⌜CallRetAppCompat env p.2.1 p.2.2.2 p_i pt_i⌝ -∗
            PlaceInboundsForTy T p.2.2.2 p_i -∗
            live_place_pts T pc.env p_i (.own 1) p.2.2.1 p.2.2.2 -∗
            ([∗list] ℓ ∈ callRetShrLoans p.1,
              match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
            |={⊤}=> ∃ v_llbc_i : LLBCVal,
              OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx (k + (j + 1))) p.1 p.2.1 v_llbc_i ∗
              (evalTyAppPreds env.hκ.toInstCtx pt_i).ownPlace γt p_i v_llbc_i) ⊢@{IProp GF}
        ([∗list] j ↦ p ∈ vs'.zip (τs'.zip (mvs'.zip (sfs'.map (·.2)))),
          ∀ (p_i : MrPlace) (pt_i : TyApp),
            ⌜CallRetAppCompat env p.2.1 p.2.2.2 p_i pt_i⌝ -∗
            PlaceInboundsForTy T p.2.2.2 p_i -∗
            live_place_pts T pc.env p_i (.own 1) p.2.2.1 p.2.2.2 -∗
            ([∗list] ℓ ∈ callRetShrLoans p.1,
              match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
            |={⊤}=> ∃ v_llbc_i : LLBCVal,
              OwnValAppPlace env L Γ Γ_symB S γt (F.atIdx (k + 1 + j)) p_i p.1 p.2.1 pt_i v_llbc_i) :=
      BigSepL.bigSepL_mono fun {j _} _ => by
        have hj : F.atIdx (k + (j + 1)) = F.atIdx (k + 1 + j) := by congr 1; omega
        unfold OwnValAppPlace; simp only [hj]; exact .rfl
    ihave Hw_tl_s :
        ([∗list] j ↦ p ∈ vs'.zip (τs'.zip (mvs'.zip (sfs'.map (·.2)))),
          ∀ (p_i : MrPlace) (pt_i : TyApp),
            ⌜CallRetAppCompat env p.2.1 p.2.2.2 p_i pt_i⌝ -∗
            PlaceInboundsForTy T p.2.2.2 p_i -∗
            live_place_pts T pc.env p_i (.own 1) p.2.2.1 p.2.2.2 -∗
            ([∗list] ℓ ∈ callRetShrLoans p.1,
              match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
            |={⊤}=> ∃ v_llbc_i : LLBCVal,
              OwnValAppPlace env L Γ Γ_symB S γt (F.atIdx (k + 1 + j)) p_i p.1 p.2.1 pt_i v_llbc_i) $$ [Hw_tl]
    · iapply Hw_tl_ent; iexact Hw_tl
    imod (callRet_storeTuple_fields_bupd L Γ Γ_symB S γt F p_dest hal_dest sz_tup al_tup ty_tup hlay_tup
        (k + 1) vs' τs' tis' sfs' mvs' h1 h2 h3 h4 hfields') $$
        Hinb_tup Hpts_tl Hw_tl_s Htok_tl with ⟨%vs_tl, Hfr_tl, Hpl_tl⟩
    imodintro; iexists (v_0 :: vs_tl)
    isplitl [Hfr_0 Hfr_tl]
    · iapply (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k v vs' τ τs' v_0 vs_tl).mpr
      irevert Hfr_0; rw [Nat.add_zero]; iintro Hfr_0; iframe Hfr_0 Hfr_tl
    · rw [show evalOwnPlaceFieldList env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx) (ti :: tis') p_dest ((off, fty) :: sfs') γt (v_0 :: vs_tl) 64 =
        iprop(evalOwnPlace env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx) ti γt (placeOffset p_dest off) v_0 64 ∗
          evalOwnPlaceFieldList env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx) tis' p_dest sfs' γt vs_tl 64) from by simp only [evalOwnPlaceFieldList]]
      rw [← evalTyAppPreds_ownPlace env.hκ.toInstCtx ti γt (placeOffset p_dest off) v_0]
      iframe Hpl_0 Hpl_tl

private theorem callRet_structTuple_fields_prop
    {env : HiTypeEnv T GF Eff pc} {p_dest : MrPlace} {sz_tup : Size}
    {τs : List SymTy} {fieldApps : List TyApp}
    {sizedFields : List (Offset × _root_.MiniRust.Ty)}
    (h1 : τs.length = fieldApps.length) (h2 : fieldApps.length = sizedFields.length)
    (hwf_fields : ∀ f ∈ sizedFields, f.2.Wf T pc.env.prog)
    (hal_fields : tupleFieldsAligned T p_dest sizedFields = true)
    (hlay_fields : ∀ (i : Nat) (ti : TyApp) (off : Offset) (fty : _root_.MiniRust.Ty),
      fieldApps[i]? = some ti → sizedFields[i]? = some (off, fty) →
      ∃ rty_i subSz subAl,
        TyApp.resolve? T pc env.hκ.toInstCtx ti false 64 = .ok rty_i ∧
        rty_i.ty = fty ∧ fty.layout? T = some (.Sized subSz subAl) ∧
        off.raw + subSz.raw ≤ sz_tup.raw)
    (hcompat_fields : ∀ (i : Nat) (τ_i : SymTy) (ti : TyApp),
      τs[i]? = some τ_i → fieldApps[i]? = some ti → SymTyAppCompat env τ_i ti) :
    ∀ i (hi : i < fieldApps.length), ∃ rty_i subSz subAl,
      TyApp.resolve? T pc env.hκ.toInstCtx fieldApps[i] false 64 = .ok rty_i ∧
      rty_i.ty = (sizedFields[i]'(h2 ▸ hi)).2 ∧
      (sizedFields[i]'(h2 ▸ hi)).2.layout? T = some (.Sized subSz subAl) ∧
      (sizedFields[i]'(h2 ▸ hi)).2.Wf T pc.env.prog ∧
      (sizedFields[i]'(h2 ▸ hi)).1.raw + subSz.raw ≤ sz_tup.raw ∧
      subAl.isAligned (p_dest.ptr.thin_pointer.addr + (sizedFields[i]'(h2 ▸ hi)).1.bytes) = true ∧
      SymTyAppCompat env (τs[i]'(h1 ▸ hi)) fieldApps[i] := fun i hi => by
  have hti : fieldApps[i]? = some fieldApps[i] := List.getElem?_eq_getElem hi
  have hsfi : sizedFields[i]? = some (sizedFields[i]'(h2 ▸ hi)) := List.getElem?_eq_getElem (h2 ▸ hi)
  have hτi : τs[i]? = some (τs[i]'(h1 ▸ hi)) := List.getElem?_eq_getElem (h1 ▸ hi)
  obtain ⟨rty_i, subSz, subAl, hr_i, hty_i, hlay_i, hfit⟩ :=
    hlay_fields i fieldApps[i] (sizedFields[i]'(h2 ▸ hi)).1 (sizedFields[i]'(h2 ▸ hi)).2 hti hsfi
  have hwf_i : (sizedFields[i]'(h2 ▸ hi)).2.Wf T pc.env.prog := hwf_fields _ (List.getElem_mem _)
  have h_all := List.all_eq_true.mp hal_fields (sizedFields[i]'(h2 ▸ hi)) (List.getElem_mem _)
  rw [hlay_i] at h_all
  exact ⟨rty_i, subSz, subAl, hr_i, hty_i, hlay_i, hwf_i, hfit, h_all, hcompat_fields i _ fieldApps[i] hτi hti⟩

private theorem callRet_symTyAppCompat_tuple
    {env : HiTypeEnv T GF Eff pc} (hcoh : HiEnvPolyCoherent env)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    {τ_top : SymTy} {destApp : TyApp} (hcomp : SymTyAppCompat env τ_top destApp) :
    ∀ {p_dest : MrPlace} {rv : MrValue} {ty_tup : _root_.MiniRust.Ty}
      {vs : List SymVal} {τs : List SymTy} {mrParts : List (MrValue × _root_.MiniRust.Ty)}
      {rty_top : ResolvedTy},
      τ_top = .tuple τs →
      p_dest.aligned = true →
      TyApp.resolve? T pc env.hκ.toInstCtx destApp false 64 = .ok rty_top →
      rty_top.ty = ty_tup →
      ty_tup.Wf T pc.env.prog →
      mrTupleParts? rv ty_tup = some mrParts →
      vs.length = τs.length → τs.length = mrParts.length →
      PlaceInboundsForTy T ty_tup p_dest -∗
      live_place_pts T pc.env p_dest (.own 1) rv ty_tup -∗
      ([∗list] i ↦ p ∈ vs.zip (τs.zip mrParts),
        ∀ (p_i : MrPlace) (pt_i : TyApp),
          ⌜CallRetAppCompat env p.2.1 p.2.2.2 p_i pt_i⌝ -∗
          PlaceInboundsForTy T p.2.2.2 p_i -∗
          live_place_pts T pc.env p_i (.own 1) p.2.2.1 p.2.2.2 -∗
          ([∗list] ℓ ∈ callRetShrLoans p.1,
            match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
          |={⊤}=> ∃ v_llbc_i : LLBCVal,
            OwnValAppPlace env L Γ Γ_symB S γt (F.atIdx i) p_i p.1 p.2.1 pt_i v_llbc_i) -∗
      ([∗list] ℓ ∈ callRetShrLoansList vs,
        match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
      |={⊤}=> ∃ v_llbc : LLBCVal,
        OwnValAppPlace env L Γ Γ_symB S γt F p_dest (.tuple vs) (.tuple τs) destApp v_llbc := by
  induction hcomp with
  | typeVar hres hrl htrs hgp hget hres_a hsized _ ih =>
    intro p_dest rv ty_tup vs τs mrParts rty_top hτ hal hres_top hrty hwf hmr hlen1 hlen2
    rw [hres] at hres_top; injection hres_top with he; subst he
    iintro Hinb Hpts Hw Htoks
    imod (ih hτ hal hres_a hrty hwf hmr hlen1 hlen2) $$ Hinb Hpts Hw Htoks with ⟨%v_l, Hown⟩
    irevert Hown; unfold OwnValAppPlace; iintro ⟨Hfr, Hpl⟩
    imodintro; iexists v_l; isplitl [Hfr]; · iexact Hfr
    iapply (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx
      hres hrl htrs hgp hget hres_a hsized γt p_dest v_l).mpr; iexact Hpl
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid hfOwn _ _ _ ih =>
    intro p_dest rv ty_tup vs τs mrParts rty_top hτ hal hres_top hrty hwf hmr hlen1 hlen2
    rw [hres] at hres_top; injection hres_top with he; subst he
    iintro Hinb Hpts Hw Htoks
    imod (ih hτ hal hres_mid hrty hwf hmr hlen1 hlen2) $$ Hinb Hpts Hw Htoks with ⟨%v_l, Hown⟩
    irevert Hown; unfold OwnValAppPlace; iintro ⟨Hfr, Hpl⟩
    imodintro; iexists v_l; isplitl [Hfr]; · iexact Hfr
    rw [evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx
      hres hrl htrs hgp hadt hkind hct hres_mid γt p_dest v_l]
    iapply (hfOwn γt p_dest v_l).mpr; iexact Hpl
  | patternPoly hres hrl htrs hgp hres_b hty hfOwn _ _ _ ih =>
    intro p_dest rv ty_tup vs τs mrParts rty_top hτ hal hres_top hrty hwf hmr hlen1 hlen2
    rw [hres] at hres_top; injection hres_top with he; subst he
    iintro Hinb Hpts Hw Htoks
    imod (ih hτ hal hres_b (hty.trans hrty) hwf hmr hlen1 hlen2) $$ Hinb Hpts Hw Htoks with ⟨%v_l, Hown⟩
    irevert Hown; unfold OwnValAppPlace; iintro ⟨Hfr, Hpl⟩
    imodintro; iexists v_l; isplitl [Hfr]; · iexact Hfr
    iapply (hfOwn γt p_dest v_l).mpr; iexact Hpl
  | @hiResolved τ₀ _ _ H_u rty_u _ _ _ _ hres_u hrty_u _ _ _ _ =>
    intro p_dest rv ty_tup vs τs mrParts rty_top hτ hal hres_top hrty hwf hmr hlen1 hlen2
    subst hτ
    have hnil : τs = [] := by
      have hleaf := SymTyIsLeafOrOpaque.of_regionShapeEq ‹SymTyIsLeafOrOpaque env.krate τ₀› ‹RegionShapeEq τ₀ (.tuple τs)›
      cases τs with | nil => rfl | cons _ _ => exact False.elim hleaf
    subst hnil
    have hvs : vs = [] := List.length_eq_zero_iff.mp hlen1
    have hmr_nil : mrParts = [] := List.length_eq_zero_iff.mp hlen2.symm
    subst hvs; subst hmr_nil
    have hres_unit : env.resolve? (.tuple []) = some (unitHiTyRel pc) := by
      dsimp only [HiTypeEnv.resolve?]; exact resolveSymHiTyRel?_unit env
    have hH : H_u = unitHiTyRel pc := by
      have hleaf0 : τ₀ = .tuple [] := by
        have ht0 := ‹SymTyIsLeafOrOpaque env.krate τ₀›
        have hsh0 := ‹RegionShapeEq τ₀ (.tuple [])›
        cases τ₀ with
        | tuple es =>
          cases es with | nil => rfl | cons _ _ => exact False.elim ht0
        | _ => unfold RegionShapeEq at hsh0; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at hsh0; cases hsh0
      subst hleaf0
      have hru := ‹env.resolve? (.tuple []) = some H_u›
      rw [hres_unit] at hru; cases hru; rfl
    subst hH
    rw [hres_u] at hres_top; injection hres_top with he; subst he
    have hrv : rv = .Tuple [] := by
      rw [← hrty, hrty_u] at hmr
      cases rv with
      | Tuple mvs =>
        cases mvs with
        | nil => rfl
        | cons _ _ => simp [unitHiTyRel_resolvedTy, unitResolvedTy, MiniRust.Poly.unitTy, mrTupleParts?] at hmr
      | _ => simp [mrTupleParts?] at hmr
    subst hrv
    iintro #Hinb Hpts _ _
    irevert Hinb Hpts; rw [← hrty, hrty_u]; iintro #Hinb Hpts
    have Hhi_thm : ⊢@{IProp GF} (unitHiTyRel (GF := GF) (Eff := Eff) pc).hiOwnVal γt () (.Tuple []) := by
      iapply (unitHiTyRel_hiOwnVal_iff pc γt () (.Tuple [])).mpr; ipureintro; rfl
    ihave Hhi := Hhi_thm
    have hcomp_u : CallRetAppCompat env (.tuple []) (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.resolvedTy.ty p_dest _ :=
      ⟨.hiResolved (by simp [SymTyIsLeafOrOpaque]) (.refl _) hres_unit ‹_› hres_u hrty_u ‹_› ‹_› ‹_› ‹_›,
        hal, ⟨rty_u, hres_u, hrty_u, by rw [← hrty_u, hrty]; exact hwf⟩⟩
    iapply (mkCallRetPlaceBridge_storeBorrowFreeNilTuple hcoh L Γ Γ_symB S γt F p_dest _ () (.Tuple []) hres_unit hcomp_u) $$ Hinb Hpts Hhi
  | @structTuple τs₀ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt fields
      mConsts' rTraits' sizedFields head hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup hnp
      hlen1 hlen2 hlay_fields hcompat_fields =>
    intro p_dest rv ty_tup vs τs mrParts rty_top hτ hal hres_top hrty hwf hmr hlen1_v _
    injection hτ with hτs
    rw [hτs] at hlen1 hlen2 hcompat_fields
    rw [hres] at hres_top; injection hres_top with he; subst he
    rw [← hrty] at hwf hmr
    rw [htup] at hwf hmr
    have hrv_tup : ∃ mvs, rv = .Tuple mvs ∧ mvs.length = sizedFields.length ∧
        mrParts = mvs.zip (sizedFields.map (·.2)) := by
      cases rv with
      | Tuple mvs =>
        simp only [mrTupleParts?] at hmr
        split at hmr
        · rename_i hl_eq; injection hmr with hm_eq
          exact ⟨mvs, rfl, by simpa using hl_eq, hm_eq.symm⟩
        · cases hmr
      | _ => simp [mrTupleParts?] at hmr
    rcases hrv_tup with ⟨mvs, rfl, hmvs_len, rfl⟩
    let fieldApps := fields.map (fun fid => TyApp.poly fid
      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
    have hfa_len : fieldApps.length = sizedFields.length := by
      simp [fieldApps, ← hlen2, hlen1]
    have hlay_tup : (_root_.MiniRust.Ty.Tuple sizedFields head none).layout? T =
        some (.Sized head.headSizeAndAlign.1 head.align) := rfl
    have hwf_fields := (Ty.wf_tuple_none T pc.env.prog sizedFields head hwf).1
    iintro #Hinb Hpts Hwands Htoks
    irevert Hinb Hpts; rw [← hrty, htup]; iintro #Hinb Hpts
    rw [htup] at hnp
    icases live_place_pts_tuple_aligned pc.env p_dest (.own 1) (.Tuple mvs) sizedFields head $$ Hpts with %hal_head
    have hal_fields := tupleFieldsAligned_of_nonPacked T p_dest sizedFields head hnp hal_head
    have haligned := sa_tupleFieldsAligned_to_forall T p_dest sizedFields hal_fields
    icases (live_place_pts_tuple_split pc.env p_dest (.own 1) mvs sizedFields head hwf haligned).mp $$ Hpts with
      ⟨%id_m, %off_m, #Hm_m, _, Hpts_list, Hgaps⟩
    have hfields_prop := callRet_structTuple_fields_prop (env := env) (p_dest := p_dest)
      (sz_tup := head.headSizeAndAlign.1) (τs := τs) (fieldApps := fieldApps)
      (sizedFields := sizedFields) (hlen1.trans hfa_len.symm)
      hfa_len (fun f hf => (hwf_fields f hf).1) hal_fields hlay_fields hcompat_fields
    have Hwands_mono :
        ([∗list] j ↦ p ∈ vs.zip (τs.zip (mvs.zip (sizedFields.map (·.2)))),
          ∀ (p_i : MrPlace) (pt_i : TyApp),
            ⌜CallRetAppCompat env p.2.1 p.2.2.2 p_i pt_i⌝ -∗
            PlaceInboundsForTy T p.2.2.2 p_i -∗
            live_place_pts T pc.env p_i (.own 1) p.2.2.1 p.2.2.2 -∗
            ([∗list] ℓ ∈ callRetShrLoans p.1,
              match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
            |={⊤}=> ∃ v_llbc_i : LLBCVal,
              OwnValAppPlace env L Γ Γ_symB S γt (F.atIdx j) p_i p.1 p.2.1 pt_i v_llbc_i) ⊢@{IProp GF}
        ([∗list] j ↦ p ∈ vs.zip (τs.zip (mvs.zip (sizedFields.map (·.2)))),
          ∀ (p_i : MrPlace) (pt_i : TyApp),
            ⌜CallRetAppCompat env p.2.1 p.2.2.2 p_i pt_i⌝ -∗
            PlaceInboundsForTy T p.2.2.2 p_i -∗
            live_place_pts T pc.env p_i (.own 1) p.2.2.1 p.2.2.2 -∗
            ([∗list] ℓ ∈ callRetShrLoans p.1,
              match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
            |={⊤}=> ∃ v_llbc_i : LLBCVal,
              OwnValAppPlace env L Γ Γ_symB S γt (F.atIdx (0 + j)) p_i p.1 p.2.1 pt_i v_llbc_i) :=
      BigSepL.bigSepL_mono fun {j} _ _ => by simp only [Nat.zero_add]; exact .rfl
    ihave Hwands0 : ([∗list] j ↦ p ∈ vs.zip (τs.zip (mvs.zip (sizedFields.map (·.2)))),
        ∀ (p_i : MrPlace) (pt_i : TyApp),
          ⌜CallRetAppCompat env p.2.1 p.2.2.2 p_i pt_i⌝ -∗
          PlaceInboundsForTy T p.2.2.2 p_i -∗
          live_place_pts T pc.env p_i (.own 1) p.2.2.1 p.2.2.2 -∗
          ([∗list] ℓ ∈ callRetShrLoans p.1,
            match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
          |={⊤}=> ∃ v_llbc_i : LLBCVal,
            OwnValAppPlace env L Γ Γ_symB S γt (F.atIdx (0 + j)) p_i p.1 p.2.1 pt_i v_llbc_i) $$ [Hwands]
    · iapply Hwands_mono; iexact Hwands
    imod (callRet_storeTuple_fields_bupd L Γ Γ_symB S γt F p_dest hal head.headSizeAndAlign.1 head.align
        (.Tuple sizedFields head none) hlay_tup 0 vs τs fieldApps sizedFields mvs
        hlen1_v (hlen1.trans hfa_len.symm) hfa_len hmvs_len.symm hfields_prop) $$
        Hinb Hpts_list Hwands0 Htoks with ⟨%vs_llbc, Hfr_list, Hpl_list⟩
    icases callRet_ownValLoanFracList_len 0 vs τs vs_llbc $$ Hfr_list with %hvs_len
    have hlen_p : vs_llbc.length = sizedFields.length ∧ vs_llbc.length = fields.length :=
      ⟨hvs_len.trans (hlen1_v.trans hlen1), hvs_len.trans (hlen1_v.trans hlen2)⟩
    imodintro; iexists (.tuple vs_llbc); unfold OwnValAppPlace
    isplitl [Hfr_list]
    · iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F vs τs vs_llbc).mpr
      isplitr; · ipureintro; exact ⟨hlen1_v, hvs_len⟩
      iexact Hfr_list
    · rw [evalTyAppPreds_poly_ownPlace_struct_aligned env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
        hnone hnotBox hnotUC htup γt p_dest vs_llbc hlen_p hal_fields]
      iexists id_m, off_m
      isplitr; · rw [← htup]; iexact Hm_m
      iframe Hpl_list Hgaps
  | patternSym _ _ _ | structAdt | enumAdt | array | refMut | box | adtBox
  | refShr | rawPtr | fnPtr | never | slice | unsafeCell =>
    intro _ _ _ _ _ _ _ hτ; cases hτ

private theorem mkCallRetPlaceBridge_storeTuple
    {env : HiTypeEnv T GF Eff pc} (hcoh : HiEnvPolyCoherent env)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (p_dest : MrPlace) (rv : MrValue) (ty_tup : _root_.MiniRust.Ty)
    (vs : List SymVal) (τs : List SymTy) (mrParts : List (MrValue × _root_.MiniRust.Ty))
    (destApp : TyApp)
    (hcomp : CallRetAppCompat env (.tuple τs) ty_tup p_dest destApp)
    (hmr : mrTupleParts? rv ty_tup = some mrParts)
    (hlen1 : vs.length = τs.length) (hlen2 : τs.length = mrParts.length) :
    PlaceInboundsForTy T ty_tup p_dest -∗
    live_place_pts T pc.env p_dest (.own 1) rv ty_tup -∗
    ([∗list] i ↦ p ∈ vs.zip (τs.zip mrParts),
      ∀ (p_i : MrPlace) (pt_i : TyApp),
        ⌜CallRetAppCompat env p.2.1 p.2.2.2 p_i pt_i⌝ -∗
        PlaceInboundsForTy T p.2.2.2 p_i -∗
        live_place_pts T pc.env p_i (.own 1) p.2.2.1 p.2.2.2 -∗
        ([∗list] ℓ ∈ callRetShrLoans p.1,
          match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
        |={⊤}=> ∃ v_llbc_i : LLBCVal,
          OwnValAppPlace env L Γ Γ_symB S γt (F.atIdx i) p_i p.1 p.2.1 pt_i v_llbc_i) -∗
    ([∗list] ℓ ∈ callRetShrLoansList vs,
      match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
    |={⊤}=> ∃ v_llbc : LLBCVal,
      OwnValAppPlace env L Γ Γ_symB S γt F p_dest (.tuple vs) (.tuple τs) destApp v_llbc := by
  obtain ⟨rty_top, hr_top, hrty_eq, hwf⟩ := hcomp.2.2
  exact callRet_symTyAppCompat_tuple hcoh L Γ Γ_symB S γt F hcomp.1 rfl hcomp.2.1 hr_top hrty_eq hwf hmr hlen1 hlen2

/-- Concrete realizable `CallRetPlaceBridge` under `HiEnvPolyCoherent` and `HiEnvTupleCoherent`. -/
noncomputable def mkCallRetPlaceBridge
    (env : HiTypeEnv T GF Eff pc)
    (hcoh : HiEnvPolyCoherent env)
    (htup : HiEnvTupleCoherent env) : CallRetPlaceBridge GF env where
  storeBorrowFree {_} {_} {_} {_} L Γ Γ_symB S γt F p_dest σ τ destApp {_} hres a_l1 a_hi rv hcomp hb hrel :=
    mkCallRetPlaceBridge_storeBorrowFree hcoh L Γ Γ_symB S γt F p_dest σ τ destApp hres a_l1 a_hi rv hcomp hb hrel
  storeBorrowFreeNilTuple L Γ Γ_symB S γt F p_dest destApp {_} a_hi rv hres hcomp :=
    mkCallRetPlaceBridge_storeBorrowFreeNilTuple hcoh L Γ Γ_symB S γt F p_dest destApp a_hi rv hres hcomp
  unpackBorrowFreeTuple {_} {_} {_} {_} γt τs {_} hres a_l1 a_hi rv hrel :=
    mkCallRetPlaceBridge_unpackBorrowFreeTuple htup γt τs hres a_l1 a_hi rv hrel
  storeRefMut L Γ Γ_symB S γt F p_dest p_in ℓ σ ρ τ_in destApp {_} a_hi v_in hcomp hres hb huns :=
    mkCallRetPlaceBridge_storeRefMut hcoh L Γ Γ_symB S γt F p_dest p_in ℓ σ ρ τ_in destApp a_hi v_in hcomp hres hb huns
  storeRefShr L Γ Γ_symB S γt F p_dest p_in ℓ ρ τ_in destApp {_} {_} {_} hcomp hS hF huns :=
    mkCallRetPlaceBridge_storeRefShr L Γ Γ_symB S γt F p_dest p_in ℓ ρ τ_in destApp hcomp hS hF huns
  storeBox L Γ Γ_symB S γt F p_dest p_heap bid mv_in ty_in ty_box v_in τ_in destApp hcomp hty_in :=
    mkCallRetPlaceBridge_storeBox L Γ Γ_symB S γt F p_dest p_heap bid mv_in ty_in ty_box v_in τ_in destApp hcomp hty_in
  storeTuple L Γ Γ_symB S γt F p_dest rv ty_tup vs τs mrParts destApp hcomp hmr hlen1 hlen2 :=
    mkCallRetPlaceBridge_storeTuple hcoh L Γ Γ_symB S γt F p_dest rv ty_tup vs τs mrParts destApp hcomp hmr hlen1 hlen2

end Stage6CallRet

end Aeneas.IrisWP
