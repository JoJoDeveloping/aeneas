/-
  Wave-3D Concrete $N$-Variant Borrow-Bearing (`.symB`) Enum Switch Soundness & Assemblers
  (`Proofs.Aeneas.IrisWP.BodySoundEnumSwitchSymB`, Milestone `M63a` Companion 2b).

  Completes unconditional $N$-variant symbolic enum switch soundness across both borrow-free
  (`.sym`, `Option<u32>`, `Option<T>`, `Result<T, E>`, `Option<Box<Tree>>`) and borrow-bearing
  (`.symB`, `M80` `opt_mut_sum_zero(opt: Option<&'a mut u64>)`) enum switches:
  1. `CharonStateInterp_expandSymEnum_step_symB`: full 20-conjunct `CharonStateInterp` ghost step
     for $N$-variant `ExpandSymEnum.expandSymB` (`t = .symHole h_scrut`), preserving `InterpAbsDag`
     across `expandEnumAbs` + `prePackAdtBacks` and re-binding variant field symbols via
     `bindSymPairsTyped?`.
  2. `mkCharonEnumSwitchSymBStep`: concrete discharge of `CharonEnumSwitchSymBStep` (preserving
     `wit` on `CharonStateInterpBody` for `CharonSimInvFocused`).
  3. `mkCharonEnumSwitchSymInv` & `mkCharonEnumSwitchSymInv_of_funEnumSwitchesNoBorrows`:
     unconditional $N$-variant `CharonEnumSwitchSymInv` constructors.
  4. `mkBodySoundLinkInputs_enumSwitchFull`, `mkBodySoundLinkInputs_allCopyEnums_enumSwitchFull`,
     `mkBodySoundLinkInputs_borrowFreeEnumSwitches`, and
     `mkBodySoundLinkInputs_allCopyEnums_borrowFreeEnumSwitches`.
-/
import Proofs.Aeneas.IrisWP.BodySoundEnumSwitchSymBCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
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

section ConcreteEnumSwitchStepSymB

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem bsb_peek_sbLeaf
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  isplitr; · ipureintro; exact hsbLeaf
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact ⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hextPin⟩
  iframe Hsglob Hloc Han Hpoly HanonMut Hbdp Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret

private theorem bsb_symBindingCoherent_congr {ctx : PolyTyCtx Eff krate fd}
    {env : HiTypeEnv T GF Eff pc} {bridge : HiCarrierBridge env ctx}
    {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc} {vals₁ vals₂ : SymValEnv ctx} {s : SymId} {τ₀ : SymTy}
    (hΓ : Γ₂.get? s = Γ₁.get? s) (hv : ∀ τ, vals₂ s τ = vals₁ s τ)
    (h : SymBindingCoherent env ctx bridge Γ₁ vals₁ s τ₀) :
    SymBindingCoherent env ctx bridge Γ₂ vals₂ s τ₀ := by
  have hbg : ∀ {H : HiTyRel T GF Eff pc} {a : H.HiTy}, Γ₁.Binds s H a → Γ₂.Binds s H a :=
    fun ⟨b, hg, hH, hv_b⟩ => ⟨b, hΓ.trans hg, hH, hv_b⟩
  rcases h with ⟨H, hr, ah, al, hb, h1, hrel⟩ | ⟨el, len, H, hr, ah, asl, aar, hτ_eq, hb, hsl, harr, hl, hc, hrel⟩
  · exact Or.inl ⟨H, hr, ah, al, hbg hb, (hv τ₀).trans h1, hrel⟩
  · exact Or.inr ⟨el, len, H, hr, ah, asl, aar, hτ_eq, hbg hb, (hv (.slice el)).trans hsl, (hv (.array el len)).trans harr, hl, hc, hrel⟩

private theorem bsb_ownSymBInnerList_replicate_none (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (fs : List SymVal) (τs : List SymTy), fs.length = τs.length →
      iprop(emp) ⊢@{IProp GF} OwnSymBInnerList env L Γ Γ_symB S γt (List.replicate τs.length .none) fs τs
  | [], [], _ => (OwnSymBInnerList_nil_iff env L Γ Γ_symB S γt).2
  | f :: fs, t :: ts, hl => by
    simp only [List.length_cons, List.replicate_succ]
    iintro _
    iapply (OwnSymBInnerList_cons_iff env L Γ Γ_symB S γt .none (List.replicate ts.length .none) f fs t ts).2
    isplitl []
    · iapply (OwnSymBInner_none_iff env L Γ Γ_symB S γt f t).2; itrivial
    · iapply (bsb_ownSymBInnerList_replicate_none env L Γ Γ_symB S γt fs ts (Nat.succ.inj hl)); itrivial
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem bsb_ownSymBInnerList_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc} (γt : LLBCThreadId) :
    ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
      (∀ s ∈ ss, ∀ ℓ, s.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
      (∀ s ∈ ss, ∀ σ, s.containsPlainSym σ = true → Γ₁.get? σ = Γ₂.get? σ) →
      (∀ s ∈ ss, ∀ ℓ, (s.containsLoanShr ℓ = true ∨ s.containsBorrowShrRes ℓ = true) → S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) →
      OwnSymBInnerList env L₁ Γ₁ Γ_symB₁ S₁ γt ss fs τs ⊣⊢@{IProp GF} OwnSymBInnerList env L₂ Γ₂ Γ_symB₂ S₂ γt ss fs τs
  | [], [], [], _, _, _ =>
    (OwnSymBInnerList_nil_iff env L₁ Γ₁ Γ_symB₁ S₁ γt).trans (OwnSymBInnerList_nil_iff env L₂ Γ₂ Γ_symB₂ S₂ γt).symm
  | s :: ss, f :: fs, t :: ts, hL, hΓ, hS =>
    (OwnSymBInnerList_cons_iff env L₁ Γ₁ Γ_symB₁ S₁ γt s ss f fs t ts).trans
      (.trans (BI.sep_congr (OwnSymBInner_congr_ctx env γt s f t (hL s (.head _)) (hΓ s (.head _)) (hS s (.head _)))
          (bsb_ownSymBInnerList_congr_ctx env γt ss fs ts (fun g hg => hL g (.tail _ hg)) (fun g hg => hΓ g (.tail _ hg)) (fun g hg => hS g (.tail _ hg))))
        (OwnSymBInnerList_cons_iff env L₂ Γ₂ Γ_symB₂ S₂ γt s ss f fs t ts).symm)
  | [], _ :: _, _, _, _, _ | [], [], _ :: _, _, _, _ | _ :: _, [], _, _, _, _ | _ :: _, _ :: _, [], _, _, _ => by
    unfold OwnSymBInnerList; rw [ownSymBInnerListCore.eq_def, ownSymBInnerListCore.eq_def]; exact .rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_symBInnerCoherentList_replicate_none {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals : SymValEnv ctx} :
    ∀ (fs : List SymVal) (τs : List SymTy), fs.length = τs.length →
      SymBInnerCoherentList opaqueAdts ctx sglobSig Ω vals (List.replicate τs.length .none) fs τs
  | [], [], _ => by rw [SymBInnerCoherentList.eq_def]; trivial
  | _ :: fs, _ :: ts, h => by
    simp only [List.length_cons, List.replicate_succ]
    rw [SymBInnerCoherentList.eq_def]; dsimp only; rw [SymBInnerCoherent.eq_def]
    exact ⟨trivial, bsb_symBInnerCoherentList_replicate_none fs ts (Nat.succ.inj h)⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_symBInnerCoherentList_getElem {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals : SymValEnv ctx} :
    ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy) (i : Nat)
      (h1 : i < ss.length) (h2 : i < fs.length) (h3 : i < τs.length),
      SymBInnerCoherentList opaqueAdts ctx sglobSig Ω vals ss fs τs →
      SymBInnerCoherent opaqueAdts ctx sglobSig Ω vals ss[i] fs[i] τs[i] := by
  intro ss; induction ss with
  | nil => intro _ _ _ h1; cases h1
  | cons s ss ih =>
    intro fs τs i h1 h2 h3 h
    cases fs with | nil => cases h2 | cons f fs =>
      cases τs with | nil => cases h3 | cons t ts =>
        rw [SymBInnerCoherentList.eq_def] at h
        cases i with
        | zero => exact h.1
        | succ j =>
          simp only [List.length_cons] at h1 h2 h3
          exact ih fs ts j (by omega) (by omega) (by omega) h.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_symBInnerSnap_containsBorrowShrRes_fields_mem {s₀ : SymBInnerSnap} {ss : List SymBInnerSnap}
    {ℓ : LLBC.Loan} (hm : s₀ ∈ ss) (h : s₀.containsBorrowShrRes ℓ = true) :
    (SymBInnerSnap.fields ss).containsBorrowShrRes ℓ = true := by
  rw [SymBInnerSnap.containsBorrowShrRes.eq_def, List.any_eq_true]
  exact ⟨⟨s₀, hm⟩, List.mem_attach _ _, h⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_symB_list_inner_rel {e0 : SymBValEntry} {subTys : List SymTy} {σs : List SymId}
    (hinn : e0.inner = .none ∨ ∃ ss_in : List SymBInnerSnap, e0.inner = .fields ss_in ∧ ss_in.length = subTys.length ∧
      ∀ p ∈ ss_in.zip subTys, p.2.hasBorrows = false → SymBInnerSnap.isAllNone p.1 = true)
    (hfr : ∀ s ∈ σs, e0.inner.containsPlainSym s = false) :
    let ss_in := match e0.inner with | .fields ss => ss | _ => List.replicate subTys.length .none
    ((e0.inner = .none ∧ ss_in = List.replicate subTys.length .none) ∨ (e0.inner = .fields ss_in ∧ ss_in.length = subTys.length)) ∧
    (∀ p ∈ ss_in.zip subTys, p.2.hasBorrows = false → SymBInnerSnap.isAllNone p.1 = true) ∧
    (∀ s₀ ∈ ss_in, ∀ s ∈ σs, s₀.containsPlainSym s = false) := by
  intro ss_in; rcases hinn with hnone | ⟨ss, hfs, hlen_ss, hnb⟩
  · dsimp only [ss_in]; rw [hnone]; dsimp only
    refine ⟨Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · intro p hp _
      have hnone' : p.1 = .none := (List.mem_replicate.mp (bsb_of_mem_zip hp).1).2
      rw [hnone', SymBInnerSnap.isAllNone.eq_def]
    · intro s₀ hs₀ _ _
      rw [(List.mem_replicate.mp hs₀).2, SymBInnerSnap.containsPlainSym.eq_def]
  · dsimp only [ss_in]; rw [hfs]; dsimp only
    refine ⟨Or.inr ⟨rfl, hlen_ss⟩, hnb, fun s₀ hs₀ s hm => ?_⟩
    have h := hfs ▸ hfr s hm
    rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_false] at h
    exact Bool.eq_false_iff.mpr fun ht => h ⟨s₀, hs₀⟩ (List.mem_attach _ _) ht

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_mem_zip_of_getElem? {α β : Type} {xs : List α} {ys : List β} {i : Nat} {a : α} {b : β}
    (hx : xs[i]? = some a) (hy : ys[i]? = some b) : (a, b) ∈ xs.zip ys := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons x xs ih => cases ys with | nil => simp at hy | cons y ys => cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy; subst hx hy; exact .head _
    | succ j => exact .tail _ (ih hx hy)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_getElem?_zip_eq_some {α β : Type} :
    ∀ (xs : List α) (ys : List β) (i : Nat) {p : α × β},
      (xs.zip ys)[i]? = some p → xs[i]? = some p.1 ∧ ys[i]? = some p.2
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, 0, _, h => by simp only [List.zip_cons_cons, List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | _ :: xs, _ :: ys, i + 1, _, h => by simp only [List.zip_cons_cons, List.getElem?_cons_succ] at h; exact bsb_getElem?_zip_eq_some xs ys i h

private theorem bsb_symBInnerCoherent_replaceWithVal_inShr_pres
    {sc : CharonStateCtx T GF Eff pc krate fd} (up : UpstreamExpandAdtSymBTheorems sc)
    {Ω Ω' : SymState} {vals₁ vals₂ : SymValEnv sc.ctx} {v_old w : SymVal}
    (hstat_eq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
    (hfind : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      ∃ (t' : SymReadTarget) (snap' : SymVal),
        findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap') ∧
        (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug v_old ∧ snap' = C_sub.plug w ∧
          ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms))
    (hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ, snap.containsSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀)
    (h_hole_new : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' vals₂ v_old τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' vals₂ w τ_sub a_sub)
    (hstat_vals : ∀ ℓ τ₀, vals₂.stat ℓ τ₀ = vals₁.stat ℓ τ₀) :
    ∀ (s : SymBInnerSnap) (v : SymVal) (τ : SymTy),
      (∀ σ₀, s.containsPlainSym σ₀ = true → ∀ τ₀, vals₂ σ₀ τ₀ = vals₁ σ₀ τ₀) →
      SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₁ s v τ →
      SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig Ω' vals₂ s v τ := by
  have hlist : ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
      (∀ x ∈ ss, ∀ v₀ τ₀, (∀ σ₀, x.containsPlainSym σ₀ = true → ∀ t₀, vals₂ σ₀ t₀ = vals₁ σ₀ t₀) →
        SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₁ x v₀ τ₀ →
        SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig Ω' vals₂ x v₀ τ₀) →
      (∀ x ∈ ss, ∀ σ₀, x.containsPlainSym σ₀ = true → ∀ t₀, vals₂ σ₀ t₀ = vals₁ σ₀ t₀) →
      SymBInnerCoherentList sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₁ ss fs τs →
      SymBInnerCoherentList sc.opaqueAdts sc.ctx sc.sglobSig Ω' vals₂ ss fs τs := by
    intro ss; induction ss with
    | nil => intros fs τs _ _ h; cases fs <;> cases τs <;> rw [SymBInnerCoherentList.eq_def] at h ⊢ <;> exact h
    | cons x xs ih =>
      intro fs τs hih hfr h; cases fs with | nil => rw [SymBInnerCoherentList.eq_def]; trivial | cons f fs =>
        cases τs with | nil => rw [SymBInnerCoherentList.eq_def]; trivial | cons t ts =>
          rw [SymBInnerCoherentList.eq_def] at h ⊢
          exact ⟨hih x (.head _) f t (hfr x (.head _)) h.1,
            ih fs ts (fun y hy => hih y (.tail _ hy)) (fun y hy => hfr y (.tail _ hy)) h.2⟩
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro _ _ _ h; rw [SymBInnerCoherent.eq_def] at h ⊢; exact h
  | shr v_in _ sub _ _ _ ih =>
    intro _ τ hfr h; rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢
    have hfr' : ∀ σ₀, (v_in.containsSym σ₀ || sub.containsPlainSym σ₀) = true → ∀ τ₀, vals₂ σ₀ τ₀ = vals₁ σ₀ τ₀ :=
      fun σ₀ hs => hfr σ₀ (by rw [SymBInnerSnap.containsPlainSym.eq_def]; exact hs)
    cases hst : ovsStripPatternsCore τ <;> simp only [hst] at h ⊢ <;> try trivial
    rename_i _ innerTy kd
    cases kd with
    | Mut => trivial
    | Shared =>
      refine ⟨?_, ih v_in innerTy (fun σ₀ hs => hfr' σ₀ (by simp [hs])) h.2⟩
      obtain ⟨a_in, ha⟩ := h.1
      exact ⟨a_in, up.evalSymVal_replaceWithVal_inShr_pres hstat_eq hfind hsn h_hole_new ha
        (fun σ₀ hs => hfr' σ₀ (by simp [hs])) hstat_vals⟩
  | fields ss ih =>
    intro v τ hfr h; rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢
    have hfr_mem : ∀ x ∈ ss, ∀ σ₀, x.containsPlainSym σ₀ = true → ∀ t₀, vals₂ σ₀ t₀ = vals₁ σ₀ t₀ :=
      fun x hx σ₀ hs => hfr σ₀ (by rw [SymBInnerSnap.containsPlainSym.eq_def]; exact List.any_eq_true.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, hs⟩)
    cases v with
    | box inner =>
      cases hst : ovsStripPatternsCore τ <;> simp only [hst] at h ⊢ <;> try trivial
      rename_i innerTy
      cases ss with
      | nil => trivial
      | cons x xs =>
        cases xs with
        | nil => exact ih x (.head _) inner innerTy (hfr_mem x (.head _)) h
        | cons _ _ => trivial
    | borrowMut _ inner =>
      cases hst : ovsStripPatternsCore τ <;> simp only [hst] at h ⊢ <;> try trivial
      rename_i _ innerTy kd
      cases kd with
      | Shared => trivial
      | Mut =>
        cases ss with
        | nil => trivial
        | cons x xs =>
          cases xs with
          | nil => exact ih x (.head _) inner innerTy (hfr_mem x (.head _)) h
          | cons _ _ => trivial
    | tuple fs =>
      cases hst : ovsStripPatternsCore τ <;> simp only [hst] at h ⊢ <;> try trivial
      · rename_i τs
        split
        · rename_i hc; simp only [hc, ↓reduceIte] at h; exact hlist ss fs τs ih hfr_mem h
        · trivial
      · rename_i id' rs' ts' cs' trs'
        cases hs_f : structFieldSymTys? krate id' rs' ts' cs' trs' with
        | none => simp
        | some fTys =>
          simp only [hs_f] at h ⊢
          split
          · rename_i hc; simp only [hc, ↓reduceIte] at h; exact hlist ss fs fTys ih hfr_mem h
          · trivial
    | variant tyId vid disc fs =>
      cases hst : ovsStripPatternsCore τ <;> simp only [hst] at h ⊢ <;> try trivial
      rename_i id' rs' ts' cs' trs'
      split
      · rename_i heq_id; simp only [heq_id, ↓reduceIte] at h
        cases he_f : enumVariantFieldSymTys? krate tyId vid disc rs' ts' cs' trs' with
        | none => simp
        | some vTys =>
          simp only [he_f] at h ⊢
          split
          · rename_i hc; simp only [hc, ↓reduceIte] at h; exact hlist ss fs vTys ih hfr_mem h
          · trivial
      · trivial
    | array _ es =>
      cases hst : ovsStripPatternsCore τ <;> simp only [hst] at h ⊢ <;> try trivial
      rename_i elemTy' _
      split
      · rename_i hc; simp only [hc, ↓reduceIte] at h
        exact hlist ss es (List.replicate es.length elemTy') ih hfr_mem h
      · trivial
    | slice _ es =>
      cases hst : ovsStripPatternsCore τ <;> simp only [hst] at h ⊢ <;> try trivial
      · rename_i elemTy' _
        split
        · rename_i hc; simp only [hc, ↓reduceIte] at h
          exact hlist ss es (List.replicate es.length elemTy') ih hfr_mem h
        · trivial
      · rename_i elemTy'
        split
        · rename_i hc; simp only [hc, ↓reduceIte] at h
          exact hlist ss es (List.replicate es.length elemTy') ih hfr_mem h
        · trivial
    | _ => trivial

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_symReadTarget_read?_containsSym {Ω : SymState} {t_l : SymReadTarget} {v : SymVal} {s : SymId}
    (hr : t_l.read? Ω = some v) (hs : v.containsSym s = true) : Ω.containsSym s := by
  have hplug : ∀ C : SymValCtx, (C.plug v).containsSym s = true := fun C => by
    induction C with
    | hole => exact hs
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, SymVal.containsSym] using ih
    | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
      simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨C.plug v, by simp, ih⟩
  have hex_mem : ∀ {C : SymValCtx} {v₀ : SymVal}, C.extract? v₀ = some v → v₀.containsSym s = true := fun {C v₀} hex => by
    have heq := SymValCtx.extract?_eq_some_iff.mp hex
    rw [heq]; exact hplug C
  cases t_l with
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.read?] at hr
  | symHole h₀ => cases h₀ with
    | localHole x C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hx : Ω.getLocal? x <;> simp [hx] at hr; rename_i sl; cases sl <;> simp at hr
      exact Or.inl ⟨x, _, hx, hex_mem hr⟩
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp [hu] at hr
      exact Or.inr (Or.inl ⟨u, _, hu, hex_mem hr⟩)
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid <;> simp [hfa] at hr; rename_i A
    cases he : A.entries[idx]? <;> simp [he] at hr; rename_i e
    obtain ⟨vr, hvr, hex⟩ := Option.bind_eq_some_iff.mp hr
    have hxm := hex_mem hex
    refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
    cases e <;> simp [AbsProjEntry.val?] at hvr <;> subst hvr <;>
      (try rw [SymVal.containsSym.eq_def] at hxm) <;> simpa [AbsProjEntry.containsSym] using hxm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_noBorrowMut_of_isPlain :
    ∀ {v : SymVal}, v.isPlain = true → ∀ ℓ, v.containsBorrowMut ℓ = false := by
  intro v hv ℓ
  induction v using SymVal.ind with
  | borrowMut _ _ _ => simp [SymVal.isPlain] at hv
  | box inner ih =>
    rw [SymVal.isPlain.eq_def] at hv
    simpa [SymVal.containsBorrowMut] using ih hv
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.isPlain.eq_def] at hv
    simp only [List.all_eq_true, List.mem_attach, _root_.true_implies] at hv
    rw [SymVal.containsBorrowMut.eq_def]
    simp only [List.any_eq_false, List.mem_attach, _root_.true_implies]
    intro ⟨f, hf⟩; simp [ih f hf (hv ⟨f, hf⟩)]
  | loanShr _ _ _ => simp [SymVal.isPlain] at hv
  | _ => rw [SymVal.containsBorrowMut.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_eqUpToRegions_stripPatterns :
    ∀ {τ₁ τ₂ : SymTy}, EqUpToRegions τ₁ τ₂ →
      EqUpToRegions (ovsStripPatternsCore τ₁) (ovsStripPatternsCore τ₂) := by
  intro τ₁; induction τ₁ with
  | pattern b₁ _ ih =>
    intro τ₂ h; cases τ₂ with
    | pattern b₂ _ =>
      simp only [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion, SymTy.pattern.injEq] at h
      exact @ih b₂ h.1
    | _ => simp [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at h
  | _ =>
    intro τ₂ h; cases τ₂ with
    | pattern _ _ => simp [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at h
    | _ => exact h

private theorem bsb_ownValLoanFracListCore_false_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc} (γt : LLBCThreadId) (F : BorShrFracMap) :
    ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
      (∀ f ∈ fs, ∀ ℓ, f.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
      (∀ f ∈ fs, ∀ σ, f.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ) →
      (∀ f ∈ fs, ∀ σ, f.containsSymB σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ) →
      (∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB₁.get? σ = some e →
        (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
        (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ₁.get? σ' = Γ₂.get? σ') ∧
        (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
          e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ))) →
      (∀ f ∈ fs, ∀ ℓ, (f.containsLoanShr ℓ = true ∨ f.containsBorrowShrRes ℓ = true) → S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) →
      ownValLoanFracListCore env L₁ Γ₁ Γ_symB₁ S₁ γt false F k fs τs vs ⊣⊢@{IProp GF}
        ownValLoanFracListCore env L₂ Γ₂ Γ_symB₂ S₂ γt false F k fs τs vs
  | _, [], [], [], _, _, _, _, _ => by rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
  | k, f :: fs, t :: ts, v :: vs, hL, hΓ, hΓB, hExt, hS => by
    rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
    exact BI.sep_congr
      (ownValLoanFracCore_congr_ctx env γt false (hL f (.head _)) (hΓ f (.head _)) (hΓB f (.head _))
        (hExt f (.head _)) (hS f (.head _)) (fun _ _ => rfl))
      (bsb_ownValLoanFracListCore_false_congr_ctx env γt F (k + 1) fs ts vs
        (fun g hg => hL g (.tail _ hg)) (fun g hg => hΓ g (.tail _ hg)) (fun g hg => hΓB g (.tail _ hg))
        (fun g hg => hExt g (.tail _ hg)) (fun g hg => hS g (.tail _ hg)))
  | _, [], _ :: _, _, _, _, _, _, _ | _, [], [], _ :: _, _, _, _, _, _
  | _, _ :: _, [], _, _, _, _, _, _ | _, _ :: _, _ :: _, [], _, _, _, _, _ => by
    rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl

private theorem bsb_expandSymB_step1 {sc : CharonStateCtx T GF Eff pc krate fd}
    (up : UpstreamExpandAdtSymBTheorems sc) (hbcoh : ExpandSymBEnvCoherent sc)
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω_eval : SymState} {env_exec : SymExecEnv sc.ctx} {vals_symB₀ : SymValEnv sc.ctx}
    {extShr₀ : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {Γ₀ : SymValTypedEnv T GF Eff pc} {Γ_symB₀ : SymBValEnv}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω Γ₀ Γ_symB₀ S L env_exec vals_symB₀ extShr₀)
    (allσs : List SymId) (F_orig F' : BorShrFracMap) (σ : SymId) (ty ty₂ : SymTy) (f : SymVal) (s_in : SymBInnerSnap)
    (v : LLBCVal) (a : sc.ctx.carrier ty)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (hpres_o : ∀ s ∉ allσs, Γ.get? s = Γ₀.get? s ∧ Γ_symB.get? s = Γ_symB₀.get? s)
    (hmσ : σ ∈ allσs) (_hnb : Γ_symB.get? σ = none) (hnsb : f.hasNoSymB = true) (hnl : f.hasLoans = false) (hcm : f.canMove = true)
    (hfr : ∀ s ∈ allσs, f.containsSym s = false)
    (hBind_f : ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ f → SymBindingCoherent sc.env sc.ctx sc.bridge Γ₀ vals_symB₀ σ₀ τ₀)
    (hpl : ty.hasBorrows = false → f.isPlain = true ∧ boxDerefPtrPlacesInVal f = [] ∧ (sc.env.resolve? ty).isSome = true)
    (heq_ty : ty₂.eqUpToErasedRegions ty = true)
    (hev : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_eval vals_symB₀ f ty a) :
    ownValLoanFracCore sc.env L Γ Γ_symB S γt false F_orig f ty₂ v ∗
    OwnSymBInner sc.env L Γ Γ_symB S γt s_in f ty ⊢@{IProp GF}
      ∃ (Γ₁ : SymValTypedEnv T GF Eff pc) (Γ_symB₁ : SymBValEnv),
        ⌜(∀ s, s ≠ σ → Γ₁.get? s = Γ.get? s ∧ Γ_symB₁.get? s = Γ_symB.get? s) ∧
         (ty.hasBorrows = true → Γ₁ = Γ ∧ ∃ e₀, Γ_symB₁.get? σ = some e₀ ∧ e₀.valSym = f ∧ e₀.origTy = ty ∧ e₀.fracMap = F_orig ∧ e₀.inner = s_in) ∧
         (ty.hasBorrows = false → Γ_symB₁ = Γ_symB ∧ ∃ H hres a_hi, Γ₁.Binds σ H a_hi ∧ sc.bridge.rel ty H hres a a_hi)⌝ ∗
        OwnValLoanFrac sc.env L Γ₁ Γ_symB₁ S γt F' (SymVal.mkSym σ ty) ty₂ v := by
  cases hb : ty.hasBorrows with
  | true =>
    let e₀ : SymBValEntry := ⟨f, ty, F_orig, hnsb, hnl, hcm, s_in⟩
    let Γ_symB₁ := Γ_symB.insert σ e₀
    iintro ⟨H, Hin⟩; iexists Γ, Γ_symB₁; isplitr; · ipureintro; refine ⟨fun s hne => ⟨rfl, SymBValEnv.get?_insert_ne Γ_symB hne e₀⟩,
      fun _ => ⟨rfl, e₀, SymBValEnv.get?_insert_self Γ_symB σ e₀, rfl, rfl, rfl, rfl⟩, fun h => by cases h⟩
    simp only [SymVal.mkSym, hb, ↓reduceIte]
    iapply (OwnValLoanFrac_symB_of_get?_iff sc.env L Γ Γ_symB₁ S γt F' σ ty ty₂ v (SymBValEnv.get?_insert_self Γ_symB σ e₀)).mpr
    dsimp only [e₀]; isplitl [H]
    · iapply (ownValLoanFracCore_congr_ctx sc.env (L₁ := L) (L₂ := L) (Γ₁ := Γ) (Γ₂ := Γ)
        (Γ_symB₁ := Γ_symB) (Γ_symB₂ := Γ_symB₁) (S₁ := S) (S₂ := S) γt false (fun _ _ => rfl) (fun _ _ => rfl)
        (fun s hs => by rw [up.sb_hasNoSymB_imp_containsSymB_false hnsb s] at hs; cases hs)
        (fun s _ hs => by rw [up.sb_hasNoSymB_imp_containsSymB_false hnsb s] at hs; cases hs)
        (fun _ _ => rfl) (fun _ _ => rfl)).1; iexact H
    · iapply (OwnSymBInner_congr_ctx sc.env γt s_in f ty (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).1; iexact Hin
  | false =>
    obtain ⟨hp1, hp2, hp_res⟩ := hpl hb
    obtain ⟨H, hres⟩ := Option.isSome_iff_exists.mp hp_res
    iintro ⟨H0_false, _⟩
    ihave H0 : OwnValLoanFrac sc.env L Γ Γ_symB S γt F_orig f ty₂ v $$ [H0_false]
    · iapply (ownValLoanFracCore_false_iff_of_noBorrowMut sc.env L Γ Γ_symB S γt F_orig f ty₂ v hnsb (bsb_noBorrowMut_of_isPlain hp1)).mp
      iexact H0_false
    ihave H0' : OwnValLoanFrac sc.env L Γ₀ Γ_symB₀ S γt F_orig f ty₂ v $$ [H0]
    · iapply (OwnValLoanFrac_congr_ctx sc.env (L₁ := L) (L₂ := L) (Γ₁ := Γ) (Γ₂ := Γ₀)
        (Γ_symB₁ := Γ_symB) (Γ_symB₂ := Γ_symB₀) (S₁ := S) (S₂ := S) γt (fun _ _ => rfl)
        (fun s hs => (hpres_o s fun hm => by rw [hfr s hm] at hs; cases hs).1)
        (fun s hs => (hpres_o s fun hm => by have hc := bsb_val_containsSym_of_containsSymB f hs; rw [hfr s hm] at hc; cases hc).2)
        (fun s _ hs => by rw [up.sb_hasNoSymB_imp_containsSymB_false hnsb s] at hs; cases hs)
        (fun _ _ => rfl) (fun _ _ => rfl)).1; iexact H0
    have heq_ty_symm : ty.eqUpToErasedRegions ty₂ = true :=
      (eqUpToErasedRegions_iff ty ty₂).mpr ((eqUpToErasedRegions_iff ty₂ ty).mp heq_ty).symm
    have heq_strip : (ovsStripPatternsCore ty).eqUpToErasedRegions (ovsStripPatternsCore ty₂) = true :=
      (eqUpToErasedRegions_iff _ _).mpr (bsb_eqUpToRegions_stripPatterns ((eqUpToErasedRegions_iff ty₂ ty).mp heq_ty).symm)
    icases (up.ownValLoanFrac_plain_evalSymVal_to_hiOwnRel_of_coh hbcoh hcoh hBind_f hres hev hp1 hp2 heq_strip (Or.inr heq_ty_symm)) $$ H0' with
      ⟨%a_hi, %hrel, Hown⟩
    let Γ₁ := Γ.insert σ H a_hi
    have _ := hmσ
    iexists Γ₁, Γ_symB; isplitr
    · ipureintro; refine ⟨fun s hne => ⟨SymValTypedEnv.get?_insert_ne Γ hne H a_hi, rfl⟩, ?_, ?_⟩
      · intro h; cases h
      · intro _; exact ⟨rfl, H, hres, a_hi, SymValTypedEnv.binds_insert_self Γ σ H a_hi, hrel⟩
    · simp only [SymVal.mkSym, hb, Bool.false_eq_true, ↓reduceIte]
      have hres_₂ : sc.env.resolve? ty₂ = some H := (hbcoh.hEraseRes heq_ty).trans hres
      iapply (OwnValLoanFrac_sym_iff sc.env L Γ₁ Γ_symB S γt F' σ ty ty₂ v a_hi hres_₂ (SymValTypedEnv.binds_insert_self Γ σ H a_hi)).mpr
      iexact Hown

private theorem bsb_insertMkSymListBridge {sc : CharonStateCtx T GF Eff pc krate fd}
    (up : UpstreamExpandAdtSymBTheorems sc) (hbcoh : ExpandSymBEnvCoherent sc)
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω_eval : SymState} {env_exec : SymExecEnv sc.ctx} {vals_symB₀ : SymValEnv sc.ctx}
    {extShr₀ : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {F' : BorShrFracMap}
    {Γ₀ : SymValTypedEnv T GF Eff pc} {Γ_symB₀ : SymBValEnv}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω Γ₀ Γ_symB₀ S L env_exec vals_symB₀ extShr₀)
    (F_orig : BorShrFracMap) (allσs : List SymId) :
    ∀ (k : Nat) (σs : List SymId) (tys tys₂ : List SymTy) (fs : List SymVal) (ss_in : List SymBInnerSnap) (vs : List LLBCVal)
      (tup : rightProdType (tys.map sc.ctx.carrier))
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (Γ_l1 : SymValEnv sc.ctx),
      σs.Nodup → σs.length = tys.length → fs.length = tys.length → ss_in.length = tys.length → tys₂.length = tys.length → vs.length = fs.length →
      (∀ i (h1 : i < tys₂.length) (h2 : i < tys.length), tys₂[i].eqUpToErasedRegions tys[i] = true) →
      (∀ s ∈ σs, s ∈ allσs) → (∀ s ∉ allσs, Γ.get? s = Γ₀.get? s ∧ Γ_symB.get? s = Γ_symB₀.get? s) →
      (∀ s ∈ σs, Γ_symB.get? s = none) →
      (∀ f ∈ fs, f.hasNoSymB = true ∧ f.hasLoans = false ∧ f.canMove = true) →
      (∀ f ∈ fs, ∀ s ∈ allσs, f.containsSym s = false) →
      (∀ s₀ ∈ ss_in, ∀ s ∈ allσs, s₀.containsPlainSym s = false) →
      (∀ f ∈ fs, ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ f → SymBindingCoherent sc.env sc.ctx sc.bridge Γ₀ vals_symB₀ σ₀ τ₀) →
      (∀ p ∈ fs.zip tys, p.2.hasBorrows = false → p.1.isPlain = true ∧ boxDerefPtrPlacesInVal p.1 = [] ∧
        (sc.env.resolve? p.2).isSome = true) →
      EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_eval vals_symB₀ fs tys tup →
      ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F_orig k fs tys₂ vs ∗
      OwnSymBInnerList sc.env L Γ Γ_symB S γt ss_in fs tys ⊢@{IProp GF}
        ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (Γ_l1' : SymValEnv sc.ctx),
          ⌜bindSymsRightProd? sc.ctx σs tys tup Γ_l1 = some Γ_l1' ∧
           (∀ s τ, s ∉ σs → Γ'.get? s = Γ.get? s ∧ Γ_symB'.get? s = Γ_symB.get? s ∧ Γ_l1' s τ = Γ_l1 s τ) ∧
           (∀ i σᵢ tyᵢ fᵢ sᵢ, σs[i]? = some σᵢ → tys[i]? = some tyᵢ → fs[i]? = some fᵢ → ss_in[i]? = some sᵢ →
             (tyᵢ.hasBorrows = true → ∃ eᵢ, Γ_symB'.get? σᵢ = some eᵢ ∧ eᵢ.valSym = fᵢ ∧ eᵢ.origTy = tyᵢ ∧
               eᵢ.fracMap = F_orig.atIdx (k + i) ∧ eᵢ.inner = sᵢ ∧ ∃ aᵢ_l1, Γ_l1' σᵢ tyᵢ = some aᵢ_l1) ∧
             (tyᵢ.hasBorrows = false → Γ_symB'.get? σᵢ = none ∧
               ∃ Hᵢ hresᵢ aᵢ aᵢ_l1, Γ'.Binds σᵢ Hᵢ aᵢ ∧ Γ_l1' σᵢ tyᵢ = some aᵢ_l1 ∧ sc.bridge.rel tyᵢ Hᵢ hresᵢ aᵢ_l1 aᵢ))⌝ ∗
          OwnValLoanFracList sc.env L Γ' Γ_symB' S γt F' k ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty) tys₂ vs := by
  intro k σs tys
  induction tys generalizing k σs with
  | nil =>
    intro tys₂ fs ss_in vs _ Γ Γ_symB Γ_l1 _ h1 h2 hs_l h2' h3 _ _ _ _ _ _ _ _ _ _
    cases σs <;> cases tys₂ <;> cases fs <;> cases ss_in <;> cases vs <;> simp at h1 h2 hs_l h2' h3
    iintro _; iexists Γ, Γ_symB, Γ_l1; isplitr
    · ipureintro; exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ _ _ hs => by simp at hs⟩
    · simp only [List.zip_nil_left, List.map_nil]; iapply (OwnValLoanFracList_nil_iff sc.env L Γ Γ_symB S γt F' k).mpr; itrivial
  | cons ty₁ restTys ih =>
    cases restTys with
    | nil =>
      intro tys₂ fs ss_in vs tup Γ Γ_symB Γ_l1 _ h1 h2 hs_l h2' h3 heq_t hsub hpres_o hfb hwf hfr _ hBind hpl hev
      cases σs with | nil => simp at h1 | cons σ ss => cases ss with | cons _ _ => simp at h1 | nil =>
      cases tys₂ with | nil => simp at h2' | cons ty₂ ts₂ => cases ts₂ with | cons _ _ => simp at h2' | nil =>
      cases fs with | nil => simp at h2 | cons f fs' => cases fs' with | cons _ _ => simp at h2 | nil =>
      cases ss_in with | nil => simp at hs_l | cons s_in ss' => cases ss' with | cons _ _ => simp at hs_l | nil =>
      cases vs with | nil => simp at h3 | cons v vs' => cases vs' with | cons _ _ => simp at h3 | nil =>
      cases hev with | single ha =>
        rw [ownValLoanFracListCore.eq_def]
        iintro ⟨⟨Hhd, _⟩, Hin_list⟩
        icases (OwnSymBInnerList_cons_iff sc.env L Γ Γ_symB S γt s_in [] f [] ty₁ []).1 $$ Hin_list with ⟨Hin_hd, _⟩
        icases (bsb_expandSymB_step1 up hbcoh hcoh allσs (F_orig.atIdx k) (F'.atIdx k) σ ty₁ ty₂ f s_in v tup Γ Γ_symB hpres_o (hsub σ (.head _)) (hfb σ (.head _))
          (hwf f (.head _)).1 (hwf f (.head _)).2.1 (hwf f (.head _)).2.2 (hfr f (.head _)) (hBind f (.head _)) (fun hb => hpl (f, ty₁) (.head _) hb)
          (heq_t 0 (by simp) (by simp)) ha) $$ [Hhd Hin_hd] with
          ⟨%Γ₁, %Γ_symB₁, %⟨hpres1, hbt, hbf⟩, Hhd'⟩
        · iframe Hhd Hin_hd
        iexists Γ₁, Γ_symB₁, (Γ_l1.insert σ ty₁ tup); isplitr
        · ipureintro; refine ⟨by simp [bindSymsRightProd?], fun s τ hs => by
            have hne : s ≠ σ := fun he => hs (he ▸ .head _); exact ⟨(hpres1 s hne).1, (hpres1 s hne).2, SymValEnv.insert_ne Γ_l1 ty₁ τ tup (Or.inl hne)⟩,
            fun i σᵢ tyᵢ fᵢ sᵢ hs ht hf hsi => ?_⟩
          cases i with | succ _ => simp at hs | zero =>
            simp at hs ht hf hsi; subst hs ht hf hsi; refine ⟨fun h => ?_, fun h => ?_⟩
            · obtain ⟨_, e₀, hg0, hvs, hot, hfm, his⟩ := hbt h; exact ⟨e₀, hg0, hvs, hot, hfm, his, tup, SymValEnv.insert_self Γ_l1 σ ty₁ tup⟩
            · obtain ⟨heB, H, hres, a_hi, hb, hrel⟩ := hbf h; exact ⟨heB ▸ hfb σ (.head _), H, hres, a_hi, tup, hb, SymValEnv.insert_self Γ_l1 σ ty₁ tup, hrel⟩
        · simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
          iapply (OwnValLoanFracList_cons_iff sc.env L Γ₁ Γ_symB₁ S γt F' k (SymVal.mkSym σ ty₁) [] ty₂ [] v []).mpr
          isplitl [Hhd']; · iexact Hhd'
          iapply (OwnValLoanFracList_nil_iff sc.env L Γ₁ Γ_symB₁ S γt F' (k + 1)).mpr; itrivial
    | cons ty₂ tys =>
      intro tys₂ fs ss_in vs tup Γ Γ_symB Γ_l1 hnd h1 h2 hs_l h2' h3 heq_t hsub hpres_o hfb hwf hfr hfr_in hBind hpl hev
      cases σs with | nil => simp at h1 | cons σ₁ ss => cases ss with | nil => simp at h1 | cons σ₂ σs =>
      cases tys₂ with | nil => simp at h2' | cons ty₁₂ ts₂ => cases ts₂ with | nil => simp at h2' | cons ty₂₂ tys₂ =>
      cases fs with | nil => simp at h2 | cons f₁ fs' => cases fs' with | nil => simp at h2 | cons f₂ fs =>
      cases ss_in with | nil => simp at hs_l | cons s₁ ss' => cases ss' with | nil => simp at hs_l | cons s₂ ss_in =>
      cases vs with | nil => simp at h3 | cons v₁ vs' => cases vs' with | nil => simp at h3 | cons v₂ vs =>
      rw [List.nodup_cons] at hnd; simp only [List.length_cons, Nat.succ.injEq] at h1 h2 hs_l h2' h3
      rcases tup with ⟨a₁, atl⟩
      cases hev with | cons ha htl_ev =>
        rw [ownValLoanFracListCore.eq_def, List.zip_cons_cons, List.map_cons]
        iintro ⟨⟨Hhd, Htl⟩, Hin_list⟩
        icases (OwnSymBInnerList_cons_iff sc.env L Γ Γ_symB S γt s₁ (s₂ :: ss_in) f₁ (f₂ :: fs) ty₁ (ty₂ :: tys)).1 $$ Hin_list with ⟨Hin_hd, Hin_tl⟩
        icases (bsb_expandSymB_step1 up hbcoh hcoh allσs (F_orig.atIdx k) (F'.atIdx k) σ₁ ty₁ ty₁₂ f₁ s₁ v₁ a₁ Γ Γ_symB hpres_o (hsub σ₁ (.head _)) (hfb σ₁ (.head _))
          (hwf f₁ (.head _)).1 (hwf f₁ (.head _)).2.1 (hwf f₁ (.head _)).2.2 (hfr f₁ (.head _)) (hBind f₁ (.head _)) (fun hb => hpl (f₁, ty₁) (.head _) hb)
          (heq_t 0 (by simp) (by simp)) ha) $$ [Hhd Hin_hd] with
          ⟨%Γ₁, %Γ_symB₁, %⟨hpres1, hbt, hbf⟩, Hhd'⟩
        · iframe Hhd Hin_hd
        ihave Htl1 : ownValLoanFracListCore sc.env L Γ₁ Γ_symB₁ S γt false F_orig (k + 1) (f₂ :: fs) (ty₂₂ :: tys₂) (v₂ :: vs) $$ [Htl]
        · iapply (bsb_ownValLoanFracListCore_false_congr_ctx sc.env (L₁ := L) (L₂ := L) (Γ₁ := Γ) (Γ₂ := Γ₁)
            (Γ_symB₁ := Γ_symB) (Γ_symB₂ := Γ_symB₁) (S₁ := S) (S₂ := S) γt F_orig (k + 1) (f₂ :: fs) (ty₂₂ :: tys₂) (v₂ :: vs)
            (fun _ _ _ _ => rfl)
            (fun g hg s hs => (hpres1 s fun he => by subst he; rw [hfr g (.tail _ hg) s (hsub _ (.head _))] at hs; cases hs).1.symm)
            (fun g hg s hs => (hpres1 s fun he => by subst he; have hc := bsb_val_containsSym_of_containsSymB g hs; rw [hfr g (.tail _ hg) s (hsub _ (.head _))] at hc; cases hc).2.symm)
            (fun g hg s _ hs => by rw [up.sb_hasNoSymB_imp_containsSymB_false (hwf g (.tail _ hg)).1 s] at hs; cases hs)
            (fun _ _ _ _ => rfl)).1; iexact Htl
        ihave Hin_tl1 : OwnSymBInnerList sc.env L Γ₁ Γ_symB₁ S γt (s₂ :: ss_in) (f₂ :: fs) (ty₂ :: tys) $$ [Hin_tl]
        · iapply (bsb_ownSymBInnerList_congr_ctx sc.env γt (s₂ :: ss_in) (f₂ :: fs) (ty₂ :: tys)
            (fun _ _ _ _ => rfl)
            (fun x hx s hs => (hpres1 s fun he => by subst he; rw [hfr_in x (.tail _ hx) s (hsub _ (.head _))] at hs; cases hs).1.symm)
            (fun _ _ _ _ => rfl)).1; iexact Hin_tl
        icases (ih (k + 1) (σ₂ :: σs) (ty₂₂ :: tys₂) (f₂ :: fs) (s₂ :: ss_in) (v₂ :: vs) atl Γ₁ Γ_symB₁ (Γ_l1.insert σ₁ ty₁ a₁)
          hnd.2 (congrArg Nat.succ h1) (congrArg Nat.succ h2) (congrArg Nat.succ hs_l) (congrArg Nat.succ h2') (congrArg Nat.succ h3)
          (fun i ha hb => heq_t (i + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb))
          (fun s hs => hsub s (.tail _ hs))
          (fun s hns => ⟨(hpres1 s fun he => hns (he ▸ hsub σ₁ (.head _))).1.trans (hpres_o s hns).1,
            (hpres1 s fun he => hns (he ▸ hsub σ₁ (.head _))).2.trans (hpres_o s hns).2⟩)
          (fun s hs => (hpres1 s fun he => hnd.1 (he ▸ hs)).2.trans (hfb s (.tail _ hs)))
          (fun g hg => hwf g (.tail _ hg)) (fun g hg => hfr g (.tail _ hg)) (fun x hx => hfr_in x (.tail _ hx))
          (fun g hg => hBind g (.tail _ hg)) (fun p hp => hpl p (.tail _ hp)) htl_ev) $$ [Htl1 Hin_tl1] with
          ⟨%Γ', %Γ_symB', %Γ_l1', %⟨hbind, hpres', hget'⟩, Htl'⟩
        · iframe Htl1 Hin_tl1
        iexists Γ', Γ_symB', Γ_l1'; isplitr
        · ipureintro; refine ⟨by simpa [bindSymsRightProd?] using hbind, fun s τ hs => ?_, fun i σᵢ tyᵢ fᵢ sᵢ hs ht hf hsi => ?_⟩
          · have hne : s ≠ σ₁ := fun he => hs (he ▸ .head _); have hnt : s ∉ σ₂ :: σs := fun hm => hs (.tail _ hm)
            have h2p := hpres' s τ hnt; exact ⟨h2p.1.trans (hpres1 s hne).1, h2p.2.1.trans (hpres1 s hne).2, h2p.2.2.trans (SymValEnv.insert_ne Γ_l1 ty₁ τ a₁ (Or.inl hne))⟩
          · cases i with
            | zero =>
              simp at hs ht hf hsi; subst hs ht hf hsi; have h1p := hpres' σ₁ ty₁ hnd.1; refine ⟨fun h => ?_, fun h => ?_⟩
              · obtain ⟨_, e₀, hg0, hvs, hot, hfm, his⟩ := hbt h
                exact ⟨e₀, h1p.2.1.trans hg0, hvs, hot, by simpa using hfm, his, a₁, h1p.2.2.trans (SymValEnv.insert_self Γ_l1 σ₁ ty₁ a₁)⟩
              · obtain ⟨heB, H, hres, a_hi, hb, hrel⟩ := hbf h; refine ⟨h1p.2.1.trans (heB ▸ hfb σ₁ (.head _)), H, hres, a_hi, a₁, ?_, h1p.2.2.trans (SymValEnv.insert_self Γ_l1 σ₁ ty₁ a₁), hrel⟩
                obtain ⟨b₀, hg0, hH, hv0⟩ := hb; exact ⟨b₀, h1p.1.trans hg0, hH, hv0⟩
            | succ j => have := hget' j σᵢ tyᵢ fᵢ sᵢ hs ht hf hsi; simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
        · iapply (OwnValLoanFracList_cons_iff sc.env L Γ' Γ_symB' S γt F' k (SymVal.mkSym σ₁ ty₁)
            (((σ₂ :: σs).zip (ty₂ :: tys)).map fun (σ', ty) => SymVal.mkSym σ' ty) ty₁₂ (ty₂₂ :: tys₂) v₁ (v₂ :: vs)).mpr
          isplitl [Hhd']
          · iapply (OwnValLoanFrac_congr_ctx sc.env (L₁ := L) (L₂ := L) (Γ₁ := Γ₁) (Γ₂ := Γ')
              (Γ_symB₁ := Γ_symB₁) (Γ_symB₂ := Γ_symB') (S₁ := S) (S₂ := S) γt (fun _ _ => rfl)
              (fun s hs => by
                have hse : s = σ₁ := by cases htb : ty₁.hasBorrows <;> simp [SymVal.mkSym, htb, SymVal.containsSym] at hs <;> exact hs
                subst hse; exact (hpres' s ty₁ hnd.1).1.symm)
              (fun s hs => by
                have hse : s = σ₁ := by cases htb : ty₁.hasBorrows <;> simp [SymVal.mkSym, htb, SymVal.containsSymB] at hs <;> exact hs
                subst hse; exact (hpres' s ty₁ hnd.1).2.1.symm)
              (fun s e hs hg => by
                have htb_true : ty₁.hasBorrows = true := by
                  cases htb : ty₁.hasBorrows <;> simp [SymVal.mkSym, htb, SymVal.containsSymB] at hs; rfl
                have hse : s = σ₁ := by simp [SymVal.mkSym, htb_true, SymVal.containsSymB] at hs; exact hs
                subst hse
                obtain ⟨_, e₀, hg0, hvs0, _, _, his0⟩ := hbt htb_true
                rw [hg0] at hg; injection hg with hgeq; subst hgeq
                refine ⟨fun _ _ => rfl, fun s' hs' => (hpres' s' ty₁ fun hm => ?_).1.symm, fun _ _ => rfl⟩
                rcases hs' with h1' | h2'
                · rw [hvs0, hfr f₁ (.head _) s' (hsub s' (.tail _ hm))] at h1'; cases h1'
                · rw [his0, hfr_in s₁ (.head _) s' (hsub s' (.tail _ hm))] at h2'; cases h2')
              (fun _ _ => rfl) (fun _ _ => rfl)).1; iexact Hhd'
          · iexact Htl'

private theorem bsb_expandSymB_list_hval_step
    (sc : CharonStateCtx T GF Eff pc krate fd) (up : UpstreamExpandAdtSymBTheorems sc)
    (hbcoh : ExpandSymBEnvCoherent sc)
    {γt : LLBCThreadId}
    {Ω Ω' : SymState} {env_exec env' : SymExecEnv sc.ctx} (wit : CharonStateWit sc γt Ω env_exec)
    {σ : SymId} {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {vid : VariantId} {disc : Int} {subTys : List SymTy} {σs : List SymId}
    {e0 : SymBValEntry} {fs : List SymVal} {ss_in : List SymBInnerSnap}
    {origTup : rightProdType (subTys.map sc.ctx.carrier)} {Γ_l1' : SymValEnv sc.ctx}
    (hfresh : ∀ s ∈ σs, Ω.SymFresh s) (hnot_comp : ∀ s ∈ σs, s ∉ wit.complSyms ∧ wit.Γ_symB.get? s = none)
    (hnodup : σs.Nodup) (hlen : σs.length = subTys.length) (hflen : fs.length = subTys.length)
    (hσ_symB : Ω.containsSymB σ) (hg_wit : wit.Γ_symB.get? σ = some e0)
    (he_val : e0.valSym = .variant id vid disc fs)
    (hinn_e0 : (e0.inner = .none ∧ ss_in = List.replicate subTys.length .none) ∨ (e0.inner = .fields ss_in ∧ ss_in.length = subTys.length))
    (hinn_nb : ∀ p ∈ ss_in.zip subTys, p.2.hasBorrows = false → SymBInnerSnap.isAllNone p.1 = true)
    (hfr_in : ∀ s₀ ∈ ss_in, ∀ s ∈ σs, s₀.containsPlainSym s = false)
    (hfr_fs : ∀ f ∈ fs, ∀ s ∈ σs, f.containsSym s = false)
    (hpl_in : ∀ p ∈ fs.zip subTys, p.2.hasBorrows = false →
      p.1.isPlain = true ∧ boxDerefPtrPlacesInVal p.1 = [] ∧ (sc.env.resolve? p.2).isSome = true)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hpin_w : AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (hcoh_in : SymBInnerCoherentList sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB ss_in fs subTys)
    (hev_tup : EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB fs subTys origTup)
    (hbind' : bindSymsRightProd? sc.ctx σs subTys origTup env_exec.vals = some Γ_l1')
    (hfold_vals : env'.vals = Γ_l1')
    (hstat_eq_v : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
    (hfind_v : ∀ {ℓ : LLBC.Loan} {t_r : SymReadTarget} {snap : SymVal}, t_r.isHoleTarget = true → t_r.read? Ω = some (.loanShr ℓ snap) →
      ∃ (t' : SymReadTarget) (snap' : SymVal), findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap') ∧
        (snap' = snap ∨ ∃ C_sub : SymValCtx,
          snap = C_sub.plug (.symB σ (.adt id rs ts cs trs)) ∧
          snap' = C_sub.plug (.variant id vid disc ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) ∧
          ∀ s ∈ symsInCtx C_sub, s ∈ Ω.allSyms))
    (h_hole_ghost : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans)
        { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ } (.symB σ (.adt id rs ts cs trs)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans)
        { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ }
        (.variant id vid disc ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) τ_sub a_sub)
    (hcb_back : ∀ s, Ω'.containsSymB s → s ∈ σs ∨ (s ∉ σs ∧ Ω.containsSymB s))
    (F_h : BorShrFracMap) (tys₂ : List SymTy) (vs : List LLBCVal) (ht2 : tys₂.length = subTys.length) (hv2 : vs.length = fs.length)
    (heq_t : ∀ i (h1 : i < tys₂.length) (h2 : i < subTys.length), tys₂[i].eqUpToErasedRegions subTys[i] = true) :
    let w := SymVal.variant id vid disc ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty)
    let vals_symB' : SymValEnv sc.ctx := { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ }
    ownValLoanFracListCore sc.env wit.L wit.Γ wit.Γ_symB wit.S γt false e0.fracMap 0 fs tys₂ vs ∗
    OwnSymBInnerList sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ss_in fs subTys ⊢@{IProp GF}
      ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
        ⌜(∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) ∧
         (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → SymBindingCoherent sc.env sc.ctx sc.bridge Γ' env'.vals s₀ τ₀) ∧
         (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w →
           ∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier τ_b) (heq : sc.ctx.carrier e.origTy = sc.ctx.carrier τ_b),
             Γ_symB'.get? σ₀ = some e ∧ e.origTy = τ_b ∧ env'.vals σ₀ τ_b = some a_l1 ∧
             EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' e.valSym e.origTy (cast heq.symm a_l1)) ∧
         (∀ σ_b e σ₀ τ₀, σ_b ∈ σs → Ω'.containsSymB σ_b → Γ_symB'.get? σ_b = some e →
           (SymValContainsSymTy σ₀ τ₀ e.valSym ∨ SymBInnerContainsSymTy σ₀ τ₀ e.inner) →
           SymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' σ₀ τ₀) ∧
         (∀ σ_b e, σ_b ∈ σs → Ω'.containsSymB σ_b → Γ_symB'.get? σ_b = some e →
           SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' e.inner e.valSym e.origTy) ∧
         (∀ o L' ℓ_p, valSymBShrFracSum o Γ_symB' L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p (.symB σ (.adt id rs ts cs trs))) ∧
         (∀ s e, (Ω'.containsSymB s ∨ s ∈ wit.complSyms) → Γ_symB'.get? s = some e →
           (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
           (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true))⌝ ∗
        OwnValLoanFracList sc.env wit.L Γ' Γ_symB' wit.S γt F_h 0 ((σs.zip subTys).map fun (σ', ty) => SymVal.mkSym σ' ty) tys₂ vs := by
  intro w vals_symB'
  have he_nsb := e0.noSymB; have he_nl := e0.noLoans; have he_cm := e0.canMove
  have hfs_wf : ∀ f ∈ fs, f.hasNoSymB = true ∧ f.hasLoans = false ∧ f.canMove = true := fun f hf => by
    rw [he_val] at he_nsb he_nl he_cm
    rw [SymVal.hasNoSymB.eq_def, Bool.not_eq_true', List.any_eq_false] at he_nsb
    rw [SymVal.hasLoans.eq_def, List.any_eq_false] at he_nl
    rw [SymVal.canMove.eq_def, List.all_eq_true] at he_cm
    exact ⟨Bool.not_eq_false _ |>.mp (by have h := he_nsb ⟨f, hf⟩ (List.mem_attach _ _); simpa using h),
      Bool.eq_false_iff.mpr (he_nl ⟨f, hf⟩ (List.mem_attach _ _)),
      he_cm ⟨f, hf⟩ (List.mem_attach _ _)⟩
  have hsl_eq : ss_in.length = subTys.length := by
    rcases hinn_e0 with ⟨_, rfl⟩ | ⟨_, h⟩
    · exact List.length_replicate
    · exact h
  have hBind_fs : ∀ f ∈ fs, ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ f →
      SymBindingCoherent sc.env sc.ctx sc.bridge wit.Γ wit.vals_symB σ₀ τ₀ := fun f hf σ₀ τ₀ hc =>
    hcoh.symBPlainSymCoherent σ e0 σ₀ τ₀ hσ_symB hg_wit (Or.inl (by rw [he_val]; exact .variant hf (bsb_symValContainsSymTy_to_upper hc)))
  refine (bsb_insertMkSymListBridge up hbcoh (F' := F_h) hcoh e0.fracMap σs 0 σs subTys tys₂ fs ss_in vs origTup wit.Γ wit.Γ_symB env_exec.vals
    hnodup hlen hflen hsl_eq ht2 hv2 heq_t (fun _ h => h) (fun _ _ => ⟨rfl, rfl⟩) (fun s hs => (hnot_comp s hs).2)
    hfs_wf hfr_fs hfr_in hBind_fs hpl_in hev_tup).trans ?_
  iintro ⟨%Γ', %Γ_symB', %Γ_l1_w, %hmeta, Hlist'⟩
  have hΓeq : Γ_l1_w = Γ_l1' := Option.some.inj (hmeta.1.symm.trans hbind'); subst hΓeq
  have hvals_ns : ∀ s ∉ σs, ∀ τ₀, vals_symB' s τ₀ = wit.vals_symB s τ₀ := fun s hs τ₀ => by simp [vals_symB', hs]
  have hstat_gh : ∀ ℓ, (Ω'.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ = (Ω.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ :=
    fun ℓ => by
      cases h0 : Ω.getStaticLoan? ℓ with
      | some ty =>
        rw [SymState.withGhostStaticLoans_getStaticLoan?_preserved Ω wit.extShrLoans h0,
          SymState.withGhostStaticLoans_getStaticLoan?_preserved Ω' wit.extShrLoans ((hstat_eq_v ℓ).trans h0)]
      | none =>
        cases hext : wit.extShrLoans[ℓ]? with
        | none =>
          rw [SymState.withGhostStaticLoans_getStaticLoan?_none Ω wit.extShrLoans h0 hext,
            SymState.withGhostStaticLoans_getStaticLoan?_none Ω' wit.extShrLoans ((hstat_eq_v ℓ).trans h0) hext]
        | some ty =>
          rw [SymState.withGhostStaticLoans_getStaticLoan?_of_mem Ω wit.extShrLoans h0 hext,
            SymState.withGhostStaticLoans_getStaticLoan?_of_mem Ω' wit.extShrLoans ((hstat_eq_v ℓ).trans h0) hext]
  have hfind_gh : ∀ {ℓ : LLBC.Loan} {t_l : SymReadTarget} {snap : SymVal}, t_l.isHoleTarget = true →
      t_l.read? (Ω.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap) →
      ∃ (t' : SymReadTarget) (snap' : SymVal),
        findLoanShr? (Ω'.withGhostStaticLoans wit.extShrLoans) ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? (Ω'.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap') ∧
        (snap' = snap ∨ ∃ C_sub : SymValCtx, snap = C_sub.plug (.symB σ (.adt id rs ts cs trs)) ∧ snap' = C_sub.plug w ∧
          ∀ s ∈ symsInCtx C_sub, s ∈ (Ω.withGhostStaticLoans wit.extShrLoans).allSyms) := fun {ℓ _ _} ht_l hr_l => by
    rw [SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht_l] at hr_l
    obtain ⟨t', snap', hf', ht', hr', hor⟩ := hfind_v ht_l hr_l
    exact ⟨t', snap', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω' wit.extShrLoans ℓ ht').mpr hf', ht',
      (SymState.withGhostStaticLoans_readTarget_read? Ω' wit.extShrLoans ht').trans hr',
      hor.imp (fun h => h) fun ⟨C_s, h1, h2, h3⟩ => ⟨C_s, h1, h2, fun s hs => by simpa [SymState.allSyms, SymState.withGhostStaticLoans] using h3 s hs⟩⟩
  have hpres : ∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs => ⟨(hmeta.2.1 s .never hs).1, (hmeta.2.1 s .never hs).2.1⟩
  iexists Γ', Γ_symB'; isplitr
  · ipureintro; refine ⟨hpres, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s₀ τ₀ hs
      dsimp only [w] at hs; cases hs with | variant hg hcg =>
      obtain ⟨⟨sᵢ, tyᵢ⟩, hmz, rfl⟩ := List.mem_map.mp hg
      obtain ⟨i, hg_mem⟩ := List.mem_iff_getElem?.mp hmz
      have hgi := bsb_getElem?_zip_eq_some σs subTys i hg_mem
      dsimp only at hgi
      have hfi_len : i < fs.length := by have h1 := (List.getElem?_eq_some_iff.mp hgi.2).1; omega
      have hsi_len : i < ss_in.length := by have h1 := (List.getElem?_eq_some_iff.mp hgi.2).1; omega
      cases htb : tyᵢ.hasBorrows
      · simp only [SymVal.mkSym, htb, Bool.false_eq_true, ↓reduceIte] at hcg
        cases hcg
        obtain ⟨_, Hᵢ, hresᵢ, aᵢ, aᵢ_l1, hbᵢ, hevᵢ, hrelᵢ⟩ :=
          (hmeta.2.2 i s₀ τ₀ fs[i] ss_in[i] hgi.1 hgi.2 (List.getElem?_eq_getElem hfi_len) (List.getElem?_eq_getElem hsi_len)).2 htb
        exact Or.inl ⟨Hᵢ, hresᵢ, aᵢ, aᵢ_l1, hbᵢ, by rw [hfold_vals]; exact hevᵢ, hrelᵢ⟩
      · simp only [SymVal.mkSym, htb, ↓reduceIte] at hcg
        cases hcg
    · intro σ₀ τ_b hs
      dsimp only [w] at hs; cases hs with | variant hg hcg =>
      obtain ⟨⟨sᵢ, tyᵢ⟩, hmz, rfl⟩ := List.mem_map.mp hg
      obtain ⟨i, hg_mem⟩ := List.mem_iff_getElem?.mp hmz
      have hgi := bsb_getElem?_zip_eq_some σs subTys i hg_mem
      dsimp only at hgi
      have hfi_len : i < fs.length := by have h1 := (List.getElem?_eq_some_iff.mp hgi.2).1; omega
      have hsi_len : i < ss_in.length := by have h1 := (List.getElem?_eq_some_iff.mp hgi.2).1; omega
      cases htb : tyᵢ.hasBorrows
      · simp only [SymVal.mkSym, htb, Bool.false_eq_true, ↓reduceIte] at hcg
        cases hcg
      · simp only [SymVal.mkSym, htb, ↓reduceIte] at hcg
        cases hcg
        obtain ⟨eᵢ, hgᵢ, hvᵢ, hoᵢ, _, _, aᵢ_l1, hevᵢ⟩ :=
          (hmeta.2.2 i σ₀ τ_b fs[i] ss_in[i] hgi.1 hgi.2 (List.getElem?_eq_getElem hfi_len) (List.getElem?_eq_getElem hsi_len)).1 htb
        have hev_f : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB fs[i] τ_b aᵢ_l1 := by
          clear hmeta
          have hev_at : ∀ (k : Nat) {vs₀ : List SymVal} {τs₀ : List SymTy} {tp₀ : rightProdType (τs₀.map sc.ctx.carrier)},
              EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB vs₀ τs₀ tp₀ →
              ∀ (hk_f : k < vs₀.length) (hk_t : k < τs₀.length) (τ_k : SymTy) (a_k : sc.ctx.carrier τ_k),
                τs₀[k]? = some τ_k →
                (∀ {ss₀ : List SymId} {V₀ V₁ : SymValEnv sc.ctx} {s_k : SymId},
                  ss₀[k]? = some s_k → ss₀.Nodup → ss₀.length = τs₀.length →
                  bindSymsRightProd? sc.ctx ss₀ τs₀ tp₀ V₀ = some V₁ →
                  V₁ s_k τ_k = some a_k →
                  EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB vs₀[k] τ_k a_k) := by
            intro k; induction k with
            | zero =>
              intro vs₀ τs₀ tp₀ htup hk_f _ τ_k a_k htk ss₀ V₀ V₁ s_k hsk hnd_s hlen_s hbd hvk
              cases htup with
              | nil => cases hk_f
              | single hf_s =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at htk; subst htk
                cases ss₀ with | nil => simp at hsk | cons s₁ sr => cases sr with | cons _ _ => simp at hlen_s | nil =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hsk; subst hsk
                simp only [bindSymsRightProd?, Option.some.injEq] at hbd; subst hbd
                rw [SymValEnv.insert_self] at hvk; injection hvk with h_ak; subst h_ak; simpa using hf_s
              | @cons v₁ v₂ vs' t₁ t₂ ts' a₁ atl' hhd _ =>
                cases ss₀ with | nil => simp at hlen_s | cons s₁ sr => cases sr with | nil => simp at hlen_s | cons s₂ sr' =>
                rw [List.nodup_cons] at hnd_s
                simp only [List.getElem?_cons_zero, Option.some.injEq] at htk hsk; subst htk hsk
                dsimp only [bindSymsRightProd?] at hbd
                have hpres_s1 : ∀ (l₁ : List SymId) (l₂ : List SymTy) (tp : rightProdType (l₂.map sc.ctx.carrier)) (W₀ W₁ : SymValEnv sc.ctx),
                    s₁ ∉ l₁ → bindSymsRightProd? sc.ctx l₁ l₂ tp W₀ = some W₁ → W₁ s₁ t₁ = W₀ s₁ t₁ := by
                  intro l₁; induction l₁ with
                  | nil => intro l₂ _ _ _ _ hm; cases l₂ <;> simp [bindSymsRightProd?] at hm; subst hm; rfl
                  | cons u us ihu =>
                    intro l₂ tp W₀ W₁ hnu hm; cases l₂ with | nil => simp [bindSymsRightProd?] at hm | cons t ts'' =>
                      cases us with
                      | nil => cases ts'' <;> simp [bindSymsRightProd?] at hm; subst hm
                               exact SymValEnv.insert_ne W₀ t t₁ tp (Or.inl fun he => hnu (he ▸ .head _))
                      | cons u₂ us' => cases ts'' with | nil => simp [bindSymsRightProd?] at hm | cons t₂' ts''' =>
                        rcases tp with ⟨b₁, btl⟩
                        exact (ihu (t₂' :: ts''') btl (W₀.insert u t b₁) W₁ (fun hm' => hnu (.tail _ hm')) hm).trans
                          (SymValEnv.insert_ne W₀ t t₁ b₁ (Or.inl fun he => hnu (he ▸ .head _)))
                rw [hpres_s1 (s₂ :: sr') (t₂ :: ts') atl' (V₀.insert s₁ t₁ a₁) V₁ hnd_s.1 hbd, SymValEnv.insert_self] at hvk
                injection hvk with h_ak; subst h_ak; simpa using hhd
            | succ j ih =>
              intro vs₀ τs₀ tp₀ htup hk_f hk_t τ_k a_k htk ss₀ V₀ V₁ s_k hsk hnd_s hlen_s hbd hvk
              cases htup with
              | nil => cases hk_f
              | single _ => simp at htk
              | @cons v₁ v₂ vs' t₁ t₂ ts' a₁ atl' _ htl_t =>
                cases ss₀ with | nil => simp at hlen_s | cons s₁ sr => cases sr with | nil => simp at hlen_s | cons s₂ sr' =>
                rw [List.nodup_cons] at hnd_s
                exact ih htl_t (by simp at hk_f; omega) (by simp at hk_t; omega) τ_k a_k (by simpa using htk)
                  (by simpa using hsk) hnd_s.2 (Nat.succ.inj hlen_s) hbd hvk
          exact hev_at i hev_tup hfi_len ((List.getElem?_eq_some_iff.mp hgi.2).1) τ_b aᵢ_l1 hgi.2 hgi.1 hnodup hlen hbind' hevᵢ
        have hev_new := up.evalSymVal_replaceWithVal_inShr_pres hstat_gh hfind_gh
          (fun snap ⟨ℓ_s, t_l, ht_l, hr⟩ s hs τ₀ => hvals_ns s (fun hm => hfresh s hm (by
            rw [SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht_l] at hr
            have hs_l : (SymVal.loanShr ℓ_s snap).containsSym s = true := by rw [SymVal.containsSym.eq_def]; exact hs
            exact bsb_symReadTarget_read?_containsSym hr hs_l)) τ₀)
          h_hole_ghost hev_f
          (fun s hs' τ₀ => hvals_ns s (fun hm => by have := hfr_fs fs[i] (List.getElem_mem hfi_len) s hm; rw [this] at hs'; cases hs') τ₀)
          (fun _ _ => rfl)
        exact ⟨eᵢ, aᵢ_l1, congrArg sc.ctx.carrier hoᵢ, hgᵢ, hoᵢ, by rw [hfold_vals]; exact hevᵢ, by cases hoᵢ; simpa [hvᵢ] using hev_new⟩
    · intro σ_b e σ₀ τ₀ hm _ hg hor
      obtain ⟨i, hsi⟩ := List.mem_iff_getElem?.mp hm
      have hti : i < subTys.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
      have hfi : i < fs.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
      have hssi : i < ss_in.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
      cases hbi : subTys[i].hasBorrows with
      | false =>
        obtain ⟨heB, _⟩ := (hmeta.2.2 i σ_b subTys[i] fs[i] ss_in[i] hsi (List.getElem?_eq_getElem hti) (List.getElem?_eq_getElem hfi) (List.getElem?_eq_getElem hssi)).2 hbi
        rw [heB] at hg; cases hg
      | true =>
        obtain ⟨eᵢ, hgᵢ, hvᵢ, _, _, hisᵢ, _⟩ :=
          (hmeta.2.2 i σ_b subTys[i] fs[i] ss_in[i] hsi (List.getElem?_eq_getElem hti) (List.getElem?_eq_getElem hfi) (List.getElem?_eq_getElem hssi)).1 hbi
        rw [hgᵢ] at hg; cases hg
        have hco0 : SymBindingCoherent sc.env sc.ctx sc.bridge wit.Γ wit.vals_symB σ₀ τ₀ := by
          rcases hor with hv_or | hi_or
          · exact hcoh.symBPlainSymCoherent σ e0 σ₀ τ₀ hσ_symB hg_wit (Or.inl (by rw [he_val]; exact .variant (List.getElem_mem hfi) (hvᵢ ▸ hv_or)))
          · refine hcoh.symBPlainSymCoherent σ e0 σ₀ τ₀ hσ_symB hg_wit (Or.inr ?_)
            rcases hinn_e0 with ⟨_, hsrep⟩ | ⟨hfields, _⟩
            · have hnone : ss_in[i] = .none := by simp [hsrep]
              rw [hisᵢ, hnone] at hi_or; simp [SymBInnerContainsSymTy] at hi_or
            · rw [hfields, SymBInnerContainsSymTy.eq_def]
              exact ⟨ss_in[i], List.getElem_mem hssi, hisᵢ ▸ hi_or⟩
        have hns_σ0 : σ₀ ∉ σs := fun hm' => by
          rcases hor with hv_or | hi_or
          · have hupper_to_lower : ∀ {v : SymVal}, SymValContainsSymTy σ₀ τ₀ v → symValContainsSymTy σ₀ τ₀ v := by
              intro v hv0; induction hv0 with
              | sym => exact .sym | box _ ih => exact .box ih | borrowMut _ ih => exact .borrowMut ih | loanShr _ ih => exact .loanShr ih
              | tuple hf _ ih => exact .tuple hf ih | variant hf _ ih => exact .variant hf ih | array hf _ ih => exact .array hf ih | slice hf _ ih => exact .slice hf ih
            have h1 := up.sb_containsSymTy_containsSym (hupper_to_lower hv_or)
            rw [hvᵢ, hfr_fs fs[i] (List.getElem_mem hfi) σ₀ hm'] at h1; cases h1
          · have h1 := SymBInnerContainsSymTy.containsPlainSym hi_or
            rw [hisᵢ, hfr_in ss_in[i] (List.getElem_mem hssi) σ₀ hm'] at h1; cases h1
        exact bsb_symBindingCoherent_congr (hpres σ₀ hns_σ0).1 (fun τ_x => hvals_ns σ₀ hns_σ0 τ_x) hco0
    · intro σ_b e hm _ hg
      obtain ⟨i, hsi⟩ := List.mem_iff_getElem?.mp hm
      have hti : i < subTys.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
      have hfi : i < fs.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
      have hssi : i < ss_in.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
      cases hbi : subTys[i].hasBorrows with
      | false =>
        obtain ⟨heB, _⟩ := (hmeta.2.2 i σ_b subTys[i] fs[i] ss_in[i] hsi (List.getElem?_eq_getElem hti) (List.getElem?_eq_getElem hfi) (List.getElem?_eq_getElem hssi)).2 hbi
        rw [heB] at hg; cases hg
      | true =>
        obtain ⟨eᵢ, hgᵢ, hvᵢ, hoᵢ, _, hisᵢ, _⟩ :=
          (hmeta.2.2 i σ_b subTys[i] fs[i] ss_in[i] hsi (List.getElem?_eq_getElem hti) (List.getElem?_eq_getElem hfi) (List.getElem?_eq_getElem hssi)).1 hbi
        rw [hgᵢ] at hg; cases hg
        have hc_old := bsb_symBInnerCoherentList_getElem ss_in fs subTys i hssi hfi hti hcoh_in
        rw [hvᵢ, hoᵢ, hisᵢ]
        exact bsb_symBInnerCoherent_replaceWithVal_inShr_pres up hstat_gh hfind_gh
          (fun snap ⟨ℓ_s, t_l, ht_l, hr⟩ s hs τ₀ => hvals_ns s (fun hm => hfresh s hm (by
            rw [SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht_l] at hr
            have hs_l : (SymVal.loanShr ℓ_s snap).containsSym s = true := by rw [SymVal.containsSym.eq_def]; exact hs
            exact bsb_symReadTarget_read?_containsSym hr hs_l)) τ₀)
          h_hole_ghost (fun _ _ => rfl) ss_in[i] fs[i] subTys[i]
          (fun u hu τ₀ => hvals_ns u (fun hm'' => by have := hfr_in ss_in[i] (List.getElem_mem hssi) u hm''; rw [this] at hu; cases hu) τ₀)
          hc_old
    · intro o L' ℓ_p
      dsimp only [w]; rw [valSymBShrFracSum.eq_def]
      refine up.valSymBShrFracSum_expandSymBList_eq o L' ℓ_p wit.Γ_symB Γ_symB' σ (.adt id rs ts cs trs) σs subTys hg_wit
        (Or.inr ⟨id, vid, disc, he_val⟩) hinn_e0 hlen hflen
        fun i σᵢ tyᵢ fᵢ sᵢ hs ht hf hsn => ⟨fun hbt => ?_, fun hbf => ?_⟩
      · obtain ⟨eᵢ, hg, hv, _, hfm, his, _⟩ := (hmeta.2.2 i σᵢ tyᵢ fᵢ sᵢ hs ht hf hsn).1 hbt
        exact ⟨eᵢ, hg, hv, by simpa using hfm, his⟩
      · have hpl' := hpl_in (fᵢ, tyᵢ) (bsb_mem_zip_of_getElem? hf ht) hbf
        have hsn_all := hinn_nb (sᵢ, tyᵢ) (bsb_mem_zip_of_getElem? hsn ht) hbf
        exact ⟨bsb_hasNoLoansOrBorrows_of_isPlain hpl'.1, up.symBInnerSnap_isAllNone_props sᵢ hsn_all o L' ℓ_p⟩
    · intro s e hc hg; rcases hc with hΩ' | hcm
      · rcases hcb_back s hΩ' with hm | ⟨hns, hΩ⟩
        · obtain ⟨i, hsi⟩ := List.mem_iff_getElem?.mp hm
          have hti : i < subTys.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
          have hfi : i < fs.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
          have hssi : i < ss_in.length := by have h1 := (List.getElem?_eq_some_iff.mp hsi).1; omega
          cases hbi : subTys[i].hasBorrows with
          | false =>
            obtain ⟨heB, _⟩ := (hmeta.2.2 i s subTys[i] fs[i] ss_in[i] hsi (List.getElem?_eq_getElem hti) (List.getElem?_eq_getElem hfi) (List.getElem?_eq_getElem hssi)).2 hbi
            rw [heB] at hg; cases hg
          | true =>
            obtain ⟨eᵢ, hgᵢ, hvᵢ, _, _, hisᵢ, _⟩ :=
              (hmeta.2.2 i s subTys[i] fs[i] ss_in[i] hsi (List.getElem?_eq_getElem hti) (List.getElem?_eq_getElem hfi) (List.getElem?_eq_getElem hssi)).1 hbi
            rw [hgᵢ] at hg; cases hg
            refine ⟨fun ℓ hl => (hpin_w.2.2.2.1 σ e0 (Or.inl hσ_symB) hg_wit).1 ℓ ?_, fun ℓ hl => ?_⟩
            · rw [he_val, SymVal.containsBorrowShrRes, List.any_eq_true]
              exact ⟨⟨fs[i], List.getElem_mem hfi⟩, List.mem_attach _ _, hvᵢ ▸ hl⟩
            · apply (hpin_w.2.2.2.1 σ e0 (Or.inl hσ_symB) hg_wit).2 ℓ
              have hcl_imp : ∀ v_x : SymVal, v_x.containsLoanShr ℓ = true → v_x.hasLoans = true := by
                intro v_x; induction v_x using SymVal.ind with
                | loanShr _ _ _ => intro _; rw [SymVal.hasLoans.eq_def]
                | box _ ih | borrowMut _ _ ih =>
                  intro h; rw [SymVal.hasLoans.eq_def]; exact ih (by rw [SymVal.containsLoanShr.eq_def] at h; exact h)
                | tuple xs ih | variant _ _ _ xs ih | array _ xs ih | slice _ xs ih =>
                  intro h
                  rw [SymVal.containsLoanShr.eq_def, List.any_eq_true] at h
                  obtain ⟨⟨y, hy⟩, _, hcy⟩ := h
                  rw [SymVal.hasLoans.eq_def, List.any_eq_true]
                  exact ⟨⟨y, hy⟩, List.mem_attach _ _, ih y hy hcy⟩
                | _ => intro h; rw [SymVal.containsLoanShr.eq_def] at h; cases h
              have hls_false : ∀ sn : SymBInnerSnap, sn.containsLoanShr ℓ = false := by
                intro sn; induction sn using SymBInnerSnap.ind with
                | none => rw [SymBInnerSnap.containsLoanShr.eq_def]
                | shr v_in _ _ _ hnl_in _ _ =>
                  rw [SymBInnerSnap.containsLoanShr.eq_def]; dsimp only
                  have hv0 : v_in.containsLoanShr ℓ = false :=
                    Bool.eq_false_iff.mpr fun ht => by rw [hcl_imp v_in ht] at hnl_in; cases hnl_in
                  simp [hv0]
                | fields xs ih =>
                  rw [SymBInnerSnap.containsLoanShr.eq_def, List.any_eq_false]
                  intro ⟨x, hx⟩ _; exact Bool.eq_false_iff.mp (ih x hx)
              rcases hinn_e0 with ⟨_, hsrep⟩ | ⟨hfields, _⟩
              · have hnone : ss_in[i] = .none := by simp [hsrep]
                rw [hisᵢ, hnone] at hl
                rcases hl with h1 | h1
                · rw [hls_false] at h1; cases h1
                · rw [SymBInnerSnap.containsBorrowShrRes.eq_def] at h1; cases h1
              · rw [hfields]
                rcases hl with h1 | h1
                · rw [hls_false] at h1; cases h1
                · exact Or.inr (bsb_symBInnerSnap_containsBorrowShrRes_fields_mem (List.getElem_mem hssi) (hisᵢ ▸ h1))
        · rw [(hpres s hns).2] at hg; exact hpin_w.2.2.2.1 s e (Or.inl hΩ) hg
      · exact hpin_w.2.2.2.1 s e (Or.inr hcm) ((hpres s (fun hm => (hnot_comp s hm).1 hcm)).2.symm.trans hg)
  · iexact Hlist'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_mkSym_variant_facts (id : TypeDeclId) (vid : VariantId) (disc : Int)
    (σs : List SymId) (tys : List SymTy) (hlen : σs.length = tys.length) (hnodup : σs.Nodup) :
    let w := SymVal.variant id vid disc ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty)
    w.hasLoans = false ∧
    (∀ ℓ, w.containsBorrowShrRes ℓ = false) ∧
    (∀ ℓ, w.containsBorrowMut ℓ = false) ∧
    boxDerefPtrPlacesInVal w = [] ∧
    (∀ τ, w ≠ .ignored τ) ∧
    (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → s₀ ∈ σs) ∧
    (∀ s₀ τ₀, symValContainsSymBTy s₀ τ₀ w → s₀ ∈ σs) ∧
    (∀ s₀ τ₁ τ₂, symValContainsSymBTy s₀ τ₁ w → symValContainsSymBTy s₀ τ₂ w → τ₁ = τ₂) ∧
    (∀ s, w.containsSym s = true → s ∈ σs) := by
  intro w
  have _ := hlen
  refine ⟨?_, ?_, ?_, ?_, (fun _ h => SymVal.noConfusion h), ?_, ?_, ?_, ?_⟩
  · rw [SymVal.hasLoans.eq_def]; simp only [w, List.any_eq_false, List.mem_attach, _root_.true_implies]
    rintro ⟨f, hf⟩; obtain ⟨⟨_, t⟩, _, rfl⟩ := List.mem_map.mp hf; cases ht : t.hasBorrows <;> simp [SymVal.mkSym, ht, SymVal.hasLoans]
  · intro ℓ; rw [SymVal.containsBorrowShrRes.eq_def]; simp only [w, List.any_eq_false, List.mem_attach, _root_.true_implies]
    rintro ⟨f, hf⟩; obtain ⟨⟨_, t⟩, _, rfl⟩ := List.mem_map.mp hf; cases ht : t.hasBorrows <;> simp [SymVal.mkSym, ht, SymVal.containsBorrowShrRes]
  · intro ℓ; rw [SymVal.containsBorrowMut.eq_def]; simp only [w, List.any_eq_false, List.mem_attach, _root_.true_implies]
    rintro ⟨f, hf⟩; obtain ⟨⟨_, t⟩, _, rfl⟩ := List.mem_map.mp hf; cases ht : t.hasBorrows <;> simp [SymVal.mkSym, ht, SymVal.containsBorrowMut]
  · rw [boxDerefPtrPlacesInVal.eq_def]; simp only [w, List.flatMap_eq_nil_iff, List.mem_attach, _root_.true_implies]
    rintro ⟨f, hf⟩; obtain ⟨⟨_, t⟩, _, rfl⟩ := List.mem_map.mp hf; cases ht : t.hasBorrows <;> simp [SymVal.mkSym, ht, boxDerefPtrPlacesInVal]
  · intro s₀ τ₀ hc; dsimp only [w] at hc; cases hc with | variant hf hcf =>
    obtain ⟨⟨s, t⟩, hmz, rfl⟩ := List.mem_map.mp hf
    cases ht : t.hasBorrows with
    | false =>
      simp only [SymVal.mkSym, ht, Bool.false_eq_true, ↓reduceIte] at hcf
      cases hcf; exact (bsb_of_mem_zip hmz).1
    | true =>
      simp only [SymVal.mkSym, ht, ↓reduceIte] at hcf; cases hcf
  · intro s₀ τ₀ hc; dsimp only [w] at hc; cases hc with | variant hf hcf =>
    obtain ⟨⟨s, t⟩, hmz, rfl⟩ := List.mem_map.mp hf
    cases ht : t.hasBorrows with
    | false =>
      simp only [SymVal.mkSym, ht, Bool.false_eq_true, ↓reduceIte] at hcf; cases hcf
    | true =>
      simp only [SymVal.mkSym, ht, ↓reduceIte] at hcf
      cases hcf; exact (bsb_of_mem_zip hmz).1
  · intro s₀ τ₁ τ₂ h1 h2
    dsimp only [w] at h1 h2
    cases h1 with | variant hf1 hc1 => cases h2 with | variant hf2 hc2 =>
    obtain ⟨⟨s1, t1⟩, hmz1, rfl⟩ := List.mem_map.mp hf1
    obtain ⟨⟨s2, t2⟩, hmz2, rfl⟩ := List.mem_map.mp hf2
    cases ht1 : t1.hasBorrows with
    | false => simp only [SymVal.mkSym, ht1, Bool.false_eq_true, ↓reduceIte] at hc1; cases hc1
    | true =>
      simp only [SymVal.mkSym, ht1, ↓reduceIte] at hc1; cases hc1
      cases ht2 : t2.hasBorrows with
      | false => simp only [SymVal.mkSym, ht2, Bool.false_eq_true, ↓reduceIte] at hc2; cases hc2
      | true =>
        simp only [SymVal.mkSym, ht2, ↓reduceIte] at hc2; cases hc2
        obtain ⟨i1, hg1⟩ := List.mem_iff_getElem?.mp hmz1
        obtain ⟨i2, hg2⟩ := List.mem_iff_getElem?.mp hmz2
        have p1 := bsb_getElem?_zip_eq_some σs tys i1 hg1
        have p2 := bsb_getElem?_zip_eq_some σs tys i2 hg2
        dsimp only at p1 p2
        have hnd_inj : ∀ {xs : List SymId} {j1 j2 : Nat} {v : SymId},
            xs.Nodup → xs[j1]? = some v → xs[j2]? = some v → j1 = j2 := by
          intro xs; induction xs with
          | nil => intro _ _ _ _ h1'; simp at h1'
          | cons x xr ih =>
            intro j1 j2 v hnd' h1' h2'
            rw [List.nodup_cons] at hnd'
            cases j1 with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at h1'; subst h1'
              cases j2 with
              | zero => rfl
              | succ k2 =>
                simp only [List.getElem?_cons_succ] at h2'
                exact False.elim (hnd'.1 (List.mem_of_getElem? h2'))
            | succ k1 =>
              simp only [List.getElem?_cons_succ] at h1'
              cases j2 with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at h2'; subst h2'
                exact False.elim (hnd'.1 (List.mem_of_getElem? h1'))
              | succ k2 =>
                simp only [List.getElem?_cons_succ] at h2'
                exact congrArg Nat.succ (ih hnd'.2 h1' h2')
        have hi_eq : i1 = i2 := hnd_inj hnodup p1.1 p2.1
        subst hi_eq; exact Option.some.inj (p1.2.symm.trans p2.2)
  · intro s hc; rw [SymVal.containsSym.eq_def] at hc
    simp only [w, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    obtain ⟨f, hf, hcf⟩ := hc; obtain ⟨⟨sᵢ, tᵢ⟩, hmz, rfl⟩ := List.mem_map.mp hf
    cases ht : tᵢ.hasBorrows <;> simp [SymVal.mkSym, ht, SymVal.containsSym] at hcf
    all_goals (subst hcf; exact (bsb_of_mem_zip hmz).1)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bsb_projSlotTyCoherent_expandProj_symHole
    {Ω Ω₁ : SymState} {h_scrut : SymHole} {v_old w : SymVal} {σs : List SymId}
    (hfresh : ∀ s ∈ σs, Ω.SymFresh s)
    (hread : h_scrut.read? Ω = some v_old)
    (hupd : (SymLoanTarget.symHole h_scrut).replaceWithVal? Ω w = some Ω₁)
    (hw_fun : ∀ s₀ τ₁ τ₂, symValContainsSymBTy s₀ τ₁ w → symValContainsSymBTy s₀ τ₂ w → τ₁ = τ₂)
    (hw_mem : ∀ s₀ τ₀, symValContainsSymBTy s₀ τ₀ w → s₀ ∈ σs)
    (hproj₁ : ProjSlotTyCoherent Ω₁)
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs ∧ σ ∈ σs ∧ symValContainsSymBTy σ τ w) :
    ProjSlotTyCoherent { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } := by
  let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
  have habs_eq : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq (h := h_scrut) hupd
  have hmem_plug : ∀ (C : SymValCtx) (v : SymVal) s₀ τ₀,
      symValContainsSymBTy s₀ τ₀ (C.plug v) → symValContainsSymBTy s₀ τ₀ v ∨ symValContainsSymBTy s₀ τ₀ (C.plug v_old) := fun C v s₀ τ₀ hm => by
    induction C with
    | hole => exact Or.inl hm | box _ ih => cases hm with | box hcf => exact (ih hcf).imp id fun h => .box h
    | borrowMut _ _ ih => cases hm with | borrowMut hcf => exact (ih hcf).imp id fun h => .borrowMut h
    | loanShr _ _ ih => cases hm with | loanShr hcf => exact (ih hcf).imp id fun h => .loanShr h
    | tuple pre C post ih => cases hm with | tuple hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.tuple (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .tuple (by simp) h
      · exact Or.inr (.tuple (by simp [h2]) hcf)
    | variant _ _ _ pre C post ih => cases hm with | variant hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.variant (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .variant (by simp) h
      · exact Or.inr (.variant (by simp [h2]) hcf)
    | array _ pre C post ih => cases hm with | array hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.array (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .array (by simp) h
      · exact Or.inr (.array (by simp [h2]) hcf)
    | slice _ pre C post ih => cases hm with | slice hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.slice (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .slice (by simp) h
      · exact Or.inr (.slice (by simp [h2]) hcf)
  have hhas_b : ∀ s₀ τ₀, SymStateHasSymBTy Ω' s₀ τ₀ → (s₀ ∈ σs ∧ symValContainsSymBTy s₀ τ₀ w) ∨ (s₀ ∉ σs ∧ SymStateHasSymBTy Ω₁ s₀ τ₀) := by
    intro s₀ τ₀ hs
    have hs1 : SymStateHasSymBTy Ω₁ s₀ τ₀ := by
      rcases hs with h1 | h2 | ⟨A', hA', e', he', hsub⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'; obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he'
        cases hp : pred e₀ with
        | false => simp [hp] at hm; exact Or.inr (Or.inr ⟨A₁, hA₁, e', hm ▸ he₀, hsub⟩)
        | true => simp [hp] at hm; obtain ⟨_, _, _, rfl, _⟩ := hrep e₀ hp e' hm; rcases hsub with ⟨_, _, hno, _⟩ | ⟨_, _, hno, _⟩ <;> cases hno
    have hb_in : symValContainsSymBTy s₀ τ₀ w ∨ SymStateHasSymBTy Ω s₀ τ₀ := by
      cases h_scrut with
      | localHole x₂ C₂ =>
        simp only [SymHole.read?, SymLoanTarget.replaceWithVal?, SymHole.write?] at hread hupd
        cases hx : Ω.getLocal? x₂ <;> simp [hx] at hread hupd; rename_i sl; cases sl <;> simp at hread hupd; rename_i v₀
        rcases hupd with ⟨_, hset_eq⟩; subst hset_eq
        have hrt := SymValCtx.extract?_eq_some_iff.mp hread
        rcases hs1 with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A, hA, e, he, hsub⟩
        · by_cases hxy : x = x₂
          · subst hxy; simp [SymState.getLocal?_setLocal_self] at hx'; subst hx'
            exact (hmem_plug C₂ w s₀ τ₀ hm).imp id fun h2 => Or.inl ⟨x, v₀, hx, hrt ▸ h2⟩
          · exact Or.inr (Or.inl ⟨x, v', by simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hm⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨A, hA, e, he, hsub⟩))
      | anonHole u₂ C₂ =>
        simp only [SymHole.read?, SymLoanTarget.replaceWithVal?, SymHole.write?] at hread hupd
        cases hu : Ω.getAnon? u₂ <;> simp [hu] at hread hupd; rename_i v₀
        rcases hupd with ⟨_, hset_eq⟩; subst hset_eq
        have hrt := SymValCtx.extract?_eq_some_iff.mp hread
        rcases hs1 with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A, hA, e, he, hsub⟩
        · exact Or.inr (Or.inl ⟨x, v', hx', hm⟩)
        · by_cases huv : u = u₂
          · subst huv; simp [SymState.getAnon?_setAnon_self] at hu'; subst hu'
            exact (hmem_plug C₂ w s₀ τ₀ hm).imp id fun h2 => Or.inr (Or.inl ⟨u, v₀, hu, hrt ▸ h2⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨u, v', by simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hm⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨A, hA, e, he, hsub⟩))
    rcases hb_in with hw | h0
    · exact Or.inl ⟨hw_mem s₀ τ₀ hw, hw⟩
    · refine Or.inr ⟨fun hm => hfresh s₀ hm ?_, hs1⟩
      rcases h0 with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
      · exact Or.inl ⟨x, v, hx, bsb_val_containsSym_of_containsSymB v (bsb_containsSymB_of_symValContains hv)⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, bsb_val_containsSym_of_containsSymB v (bsb_containsSymB_of_symValContains hv)⟩)
      · refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
        rcases hsub with ⟨_, _, rfl, hv⟩ | ⟨_, _, rfl, hs_b⟩
        · exact bsb_val_containsSym_of_containsSymB _ (bsb_containsSymB_of_symValContains hv)
        · exact bsb_val_containsSym_of_containsSymB _ (bsb_containsSymB_of_symValContains hs_b)
  have hstep : ∀ s₀ r τ₀, SymStateProjTyAt Ω' s₀ r τ₀ →
      (s₀ ∈ σs ∧ symValContainsSymBTy s₀ τ₀ w) ∨ (s₀ ∉ σs ∧ SymStateProjTyAt Ω₁ s₀ r τ₀) := fun s₀ r τ₀ hp => by
    rcases hp with ⟨A', hA', e', he', hm⟩ | ⟨hb, hreg⟩
    · obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨e₀, he₀, hmf⟩ := List.mem_flatMap.mp he'
      cases hpe : pred e₀ with
      | true =>
        simp [hpe] at hmf
        obtain ⟨σᵢ, tᵢ, Rᵢ, rfl, hmσ, hbw⟩ := hrep e₀ hpe e' hmf
        rcases hm with ⟨rfl, _, rfl⟩
        exact Or.inl ⟨hmσ, hbw⟩
      | false =>
        simp [hpe] at hmf; subst hmf
        refine Or.inr ⟨fun hms => hfresh s₀ hms ?_, Or.inl ⟨A₁, hA₁, e', he₀, hm⟩⟩
        rw [habs_eq] at hA₁
        refine Or.inr (Or.inr ⟨A₁, hA₁, List.any_eq_true.mpr ⟨e', he₀, ?_⟩⟩)
        cases e' <;> rcases hm with ⟨rfl, _, rfl⟩ <;> simp [AbsProjEntry.containsSym]
    · rcases hhas_b s₀ τ₀ hb with ⟨hm, hw⟩ | ⟨hns, hb1⟩
      · exact Or.inl ⟨hm, hw⟩
      · exact Or.inr ⟨hns, Or.inr ⟨hb1, hreg⟩⟩
  intro s₀ r τ₁ τ₂ h1 h2 heq
  rcases hstep s₀ r τ₁ h1 with ⟨hm1, hw1⟩ | ⟨hns1, hp1⟩ <;> rcases hstep s₀ r τ₂ h2 with ⟨hm2, hw2⟩ | ⟨hns2, hp2⟩
  · rw [hw_fun s₀ τ₁ τ₂ hw1 hw2]
  · exact absurd hm1 hns2
  · exact absurd hm2 hns1
  · exact hproj₁ s₀ r τ₁ τ₂ hp1 hp2 heq

/-- Concrete $N$-variant `.symB` branch transition theorem for `ExpandSymEnum.expandSymB`:
    given `h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs))` and
    `enumBranches.find? (·.disc == disc) = some br`, binds `br.fields` to `unpackRightProd fieldTys tup`
    and updates `CharonStateInterp` from `(Ω₁, env₁)` to `(br.state, env₁'.withVals (fun _ => Γ_br))`
    under `|={⊤}=>`. -/
theorem CharonStateInterp_expandSymEnum_step_symB
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (up : UpstreamExpandAdtSymBTheorems sc)
    (hbcoh : ExpandSymBEnvCoherent sc)
    (hadtWf : CharonAdtStaticWf sc)
    (deltaEnum : EnumSwitchSymBDelta sc)
    {extHook : CharonExtPinHook T GF sc}
    (hstabB : CharonExtPinEnumSymBStable sc extHook)
    (hbndCrate : checkCrateEnumFieldRegionsBounded krate = true)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω₁ : SymState) (h_scrut : SymHole) (tyId : TypeDeclId)
    (σ : SymId) (rs : List RegionVar) (ts : List SymTy)
    (cs : List Int) (trs : List SymTraitRef)
    (enumBranches : List ExpandEnumBranch) (env₁ : SymExecEnv sc.ctx)
    (a_enum : sc.ctx.carrier (.adt tyId rs ts cs trs))
    (vid : VariantId) (disc : Int) (fieldTys : List SymTy)
    (tup : rightProdType (fieldTys.map sc.ctx.carrier)) (br : ExpandEnumBranch)
    (hnd_krate : ∀ td k_vs, (krate.typeDecls[tyId]?).join = some td → td.kind = .Enum k_vs →
      (k_vs.map (·.discriminant.value)).Nodup)
    (h_symB : h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)))
    (hex : ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches)
    (ha : env₁.vals σ (.adt tyId rs ts cs trs) = some a_enum)
    (hunp : sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = some (vid, disc, ⟨fieldTys, tup⟩))
    (hfind : enumBranches.find? (fun b => b.disc == disc) = some br)
    (hvid_eq : br.variantId = vid)
    (hflds_eq : br.fields.map Prod.snd = fieldTys) :
    let env₁' := prePackAdtBacks sc.ctx Ω₁.abs σ tyId rs ts cs trs
      (some br.variantId) fieldTys tup br.fields env₁
    ∃ Γ_br : SymValEnv sc.ctx,
      bindSymPairsTyped? sc.ctx br.fields (unpackRightProd sc.ctx fieldTys tup) env₁'.vals = some Γ_br ∧
      (CharonStateInterp sc γt γf fr Ω₁ env₁ extHook ⊢@{IProp GF}
        |={⊤}=> CharonStateInterp sc γt γf fr br.state (env₁'.withVals (fun _ => Γ_br)) extHook) := by
  intro env₁'
  obtain ⟨td, k_vs, vd, Ω_mid, hbr_mem, _, _, hbr_disc, _, hnd_σs, hfresh_p, halignA, hen16, hen_fuel, hrep_mid, hst_br⟩ :=
    expandSymEnum_symB_branch_inv up hadtWf.aliasFuel_le h_symB hex hfind
  subst hvid_eq
  rw [hflds_eq] at hen16 hen_fuel
  let σs : List SymId := br.fields.map Prod.fst
  have hlen_σs : σs.length = fieldTys.length := by simp [σs, ← hflds_eq]
  have hfresh : ∀ s ∈ σs, Ω₁.SymFresh s := by
    intro s hs; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact hfresh_p p hp
  have hzip_eq : σs.zip fieldTys = br.fields := by
    rw [← hflds_eq]; exact bsb_zip_fst_snd_eq br.fields
  have hpack_comm := prePackAdtBacks_vals_and_commute Ω₁.abs σ tyId rs ts cs trs (some br.variantId)
    fieldTys tup br.fields env₁
  have hbind_some : ∃ Γ_br : SymValEnv sc.ctx,
      bindSymsRightProd? sc.ctx σs fieldTys tup env₁.vals = some Γ_br := by
    clear hpack_comm
    have hgo : ∀ (ss : List SymId) (ts_f : List SymTy) (tp : rightProdType (ts_f.map sc.ctx.carrier)) (V : SymValEnv sc.ctx),
        ss.length = ts_f.length → ∃ V', bindSymsRightProd? sc.ctx ss ts_f tp V = some V' := by
      intro ss; induction ss with
      | nil => intro ts_f _ V hl; cases ts_f <;> simp at hl; exact ⟨V, rfl⟩
      | cons s₁ ss ih =>
        intro ts_f tp V hl; cases ts_f with | nil => simp at hl | cons t₁ ts_f =>
          cases ss with
          | nil => cases ts_f <;> simp at hl; exact ⟨V.insert s₁ t₁ tp, rfl⟩
          | cons s₂ ss => cases ts_f with | nil => simp at hl | cons t₂ ts_f =>
            exact ih (t₂ :: ts_f) tp.2 (V.insert s₁ t₁ tp.1) (Nat.succ.inj hl)
    exact hgo σs fieldTys tup env₁.vals hlen_σs
  obtain ⟨Γ_br, hbind_rp⟩ := hbind_some
  have hbp_eq : ∀ (ss : List SymId) (ts_f : List SymTy) (tp : rightProdType (ts_f.map sc.ctx.carrier)) (V : SymValEnv sc.ctx),
      ss.length = ts_f.length →
      bindSymPairsTyped? sc.ctx (ss.zip ts_f) (unpackRightProd sc.ctx ts_f tp) V = bindSymsRightProd? sc.ctx ss ts_f tp V := by
    intro ss; induction ss with
    | nil => intro ts_f _ _ hl; cases ts_f <;> simp at hl; rfl
    | cons s₁ ss ih =>
      intro ts_f tp V hl; cases ts_f with | nil => simp at hl | cons t₁ ts_f =>
        cases ss with
        | nil => cases ts_f <;> simp [unpackRightProd, bindSymPairsTyped?, bindSymsRightProd?] at hl ⊢
        | cons s₂ ss => cases ts_f with | nil => simp at hl | cons t₂ ts_f =>
          rcases tp with ⟨a₁, atl⟩
          simp only [List.zip_cons_cons, unpackRightProd, bindSymPairsTyped?, bindSymsRightProd?]
          exact ih (t₂ :: ts_f) atl (V.insert s₁ t₁ a₁) (Nat.succ.inj hl)
  have hbind_pairs : bindSymPairsTyped? sc.ctx br.fields (unpackRightProd sc.ctx fieldTys tup) env₁'.vals = some Γ_br := by
    rw [(hpack_comm Γ_br).1, ← hzip_eq, hbp_eq σs fieldTys tup env₁.vals hlen_σs]; exact hbind_rp
  refine ⟨Γ_br, hbind_pairs, ?_⟩
  let mkFs : List SymVal := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
  let w : SymVal := .variant tyId br.variantId disc mkFs
  have hupd : (SymLoanTarget.symHole h_scrut).replaceWithVal? Ω₁ w = some Ω_mid := by
    simpa [w, mkFs, hzip_eq] using hrep_mid
  have habs_mid : Ω_mid.abs = Ω₁.abs := SymHole.write?_abs_eq (h := h_scrut) hupd
  let env' := env₁'.withVals (fun _ => Γ_br)
  have henv'_eq : env' = prePackAdtBacks sc.ctx Ω_mid.abs σ tyId rs ts cs trs (some br.variantId)
      fieldTys tup (σs.zip fieldTys) (env₁.withVals (fun _ => Γ_br)) := by
    dsimp only [env', env₁']
    rw [habs_mid, hzip_eq]
    exact (hpack_comm Γ_br).2.1
  have hfold_vals : env'.vals = Γ_br := rfl
  have hnot_σs : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env₁.vals s τ := by
    have hpres : ∀ (ss : List SymId) (ts_f : List SymTy) (tp : rightProdType (ts_f.map sc.ctx.carrier))
        (V₀ V₁ : SymValEnv sc.ctx) (s : SymId),
        s ∉ ss → bindSymsRightProd? sc.ctx ss ts_f tp V₀ = some V₁ → ∀ τ, V₁ s τ = V₀ s τ := by
      intro ss; induction ss with
      | nil => intro ts_f _ _ _ _ _ hb; cases ts_f <;> simp [bindSymsRightProd?] at hb; subst hb; exact fun _ => rfl
      | cons s₁ ss ih =>
        intro ts_f tp V₀ V₁ s hns hb; cases ts_f with | nil => simp [bindSymsRightProd?] at hb | cons t₁ ts_f =>
          cases ss with
          | nil => cases ts_f <;> simp [bindSymsRightProd?] at hb; subst hb
                   exact fun τ => SymValEnv.insert_ne V₀ t₁ τ tp (Or.inl fun he => hns (he ▸ .head _))
          | cons s₂ ss => cases ts_f with | nil => simp [bindSymsRightProd?] at hb | cons t₂ ts_f =>
            rcases tp with ⟨a₁, atl⟩
            intro τ; exact (ih (t₂ :: ts_f) atl (V₀.insert s₁ t₁ a₁) V₁ s (fun hm => hns (.tail _ hm)) hb τ).trans
              (SymValEnv.insert_ne V₀ t₁ τ a₁ (Or.inl fun he => hns (he ▸ .head _)))
    intro s hs τ; exact hpres σs fieldTys tup env₁.vals Γ_br s hs hbind_rp τ
  have hstat_eq_v : ∀ ℓ τ₀, env'.vals.stat ℓ τ₀ = env₁.vals.stat ℓ τ₀ := by
    have hst : ∀ (ss : List SymId) (ts_f : List SymTy) (tp : rightProdType (ts_f.map sc.ctx.carrier))
        (V₀ V₁ : SymValEnv sc.ctx),
        bindSymsRightProd? sc.ctx ss ts_f tp V₀ = some V₁ → V₁.stat = V₀.stat := by
      intro ss; induction ss with
      | nil => intro ts_f _ _ _ hb; cases ts_f <;> simp [bindSymsRightProd?] at hb; subst hb; rfl
      | cons s₁ ss ih =>
        intro ts_f tp V₀ V₁ hb; cases ts_f with | nil => simp [bindSymsRightProd?] at hb | cons t₁ ts_f =>
          cases ss with
          | nil => cases ts_f <;> simp [bindSymsRightProd?] at hb; subst hb; rfl
          | cons s₂ ss => cases ts_f with | nil => simp [bindSymsRightProd?] at hb | cons t₂ ts_f =>
            exact ih (t₂ :: ts_f) tp.2 (V₀.insert s₁ t₁ tp.1) V₁ hb
    intro ℓ τ₀; rw [hfold_vals, hst σs fieldTys tup env₁.vals Γ_br hbind_rp]
  have hlook : (SymLoanTarget.symHole h_scrut).read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)) := h_symB
  have huniq : ∀ aid, (SymLoanTarget.symHole h_scrut).absId? = some aid → Ω₁.UniqueAbsAt aid := fun _ h => by cases h
  have hnonHole : ∀ aid idx C, (SymLoanTarget.symHole h_scrut) = .absHole aid idx C → C ≠ .hole := fun _ _ _ h => by cases h
  let pred : AbsProjEntry → Bool := fun | .projLoans σ₀ (.adt _ _ _ _ _) _ => σ₀ == σ | _ => false
  let rep : AbsProjEntry → List AbsProjEntry := fun e => (σs.zip fieldTys).filterMap fun (σᵢ, tᵢ) =>
    let Rᵢ := e.regions.filter (tᵢ.containsRegion ·)
    if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
  have halign_mid : ∀ A ∈ Ω_mid.abs, ∀ e ∈ A.entries, e.symId? = some σ →
      e.kind = .projLoans ∧ e.ty?.any (·.eqUpToErasedRegions (.adt tyId rs ts cs trs)) = true := by
    intro A hA e he hs; rw [habs_mid] at hA; exact ⟨(halignA A hA e he hs).1, (halignA A hA e he hs).2.1⟩
  have hΩ_struct : br.state = { Ω_mid with abs := Ω_mid.abs.map fun A => { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } } := by
    rw [hst_br]; unfold expandEnumAbs; congr 1
    apply List.map_congr_left; intro A hA; congr 1
    exact (expandEnumAbsEntries_eq_expandSymStructInEntries rfl hflds_eq (halign_mid A hA)).1
  have hΩ_flat : br.state = { Ω_mid with abs := Ω_mid.abs.map fun A : RegionAbs =>
      { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } := by
    rw [hΩ_struct]; congr 1; apply List.map_congr_left; intro A hA; congr 1
    exact (expandEnumAbsEntries_eq_expandSymStructInEntries rfl hflds_eq (halign_mid A hA)).2
  have hpred_p : ∀ e, pred e = true → ∃ σ₀ τ rs, e = .projLoans σ₀ τ rs := fun e hp => by
    cases e with | projLoans _ _ _ => exact ⟨_, _, _, rfl⟩ | _ => cases hp
  have hrep_p : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ₀ τ rs, e' = .projLoans σ₀ τ rs := fun e _ e' hm => by
    obtain ⟨⟨σᵢ, tᵢ⟩, _, hs⟩ := List.mem_filterMap.mp hm
    dsimp only at hs
    by_cases hc : (tᵢ.hasBorrows && !(e.regions.filter (tᵢ.containsRegion ·)).isEmpty) = true
    · simp only [hc, ↓reduceIte] at hs; injection hs with h'; subst h'; exact ⟨_, _, _, rfl⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
  have hrep_b : ∀ e s, pred e = true → ∀ e' ∈ rep e, e'.containsSymB s = true → s ∈ σs := fun e s _ e' hm hc => by
    obtain ⟨⟨σᵢ, tᵢ⟩, hmz, hs⟩ := List.mem_filterMap.mp hm
    dsimp only at hs
    by_cases hcond : (tᵢ.hasBorrows && !(e.regions.filter (tᵢ.containsRegion ·)).isEmpty) = true
    · simp only [hcond, ↓reduceIte] at hs; injection hs with h'; subst h'
      simp only [AbsProjEntry.containsSymB, beq_iff_eq] at hc; subst hc; exact (bsb_of_mem_zip hmz).1
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
  have halign_b : ExpandSymBAligned Ω₁ (.symHole h_scrut) enumBranches :=
    expandSymEnum_symB_aligned up hbndCrate h_symB hex
  iintro Hst
  icases (CharonStateInterp_unfold sc γt γf fr Ω₁ env₁ extHook).1 $$ Hst with ⟨%wit0, Hbody0⟩
  icases (up.evacuateForExpand γt γf fr Ω₁ env₁ wit0 hfresh extHook) $$ Hbody0 with
    ⟨%wit, %⟨hnot_comp, hnot_valSym⟩, Hbody⟩
  icases (up.peek_pure γt γf fr Ω₁ env₁ wit extHook) $$ Hbody with
    ⟨%⟨hwf₁, hcoh, hproj, hpin_w, hfr_backs_orig⟩, Hbody⟩
  icases (bsb_peek_sbLeaf sc γt γf fr Ω₁ env₁ wit extHook) $$ Hbody with ⟨%hsbLeaf, Hbody⟩
  obtain ⟨hσ_mem, hσ_symB⟩ := up.inshr_symB_contains_of_read? hnonHole hlook
  obtain ⟨e0, a_adt_l1, _, hg_wit, hev_adt', heval0⟩ :=
    bsb_evalSymVal_symB_of_coh sc wit hcoh hlook (fun _ h => by cases h)
  have ha_eq : a_adt_l1 = a_enum := Option.some.inj (hev_adt'.symm.trans ha); subst a_adt_l1
  have hready_b := deltaEnum.symB_variant_entry_ready γt Ω₁ env₁ (.symHole h_scrut) σ tyId rs ts cs trs
    br.variantId disc vd fieldTys σs a_enum tup hnd_krate hwf₁ hlook hen_fuel hlen_σs hfresh ha hunp wit hcoh hsbLeaf
  obtain ⟨horig_e0, ⟨fs, he_val, hflen, hpl_in⟩, hinn_e0⟩ := hready_b.2 e0 hg_wit
  have hev_ok : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω₁.withGhostStaticLoans wit.extShrLoans)
      wit.vals_symB (.variant tyId br.variantId disc fs) (.adt tyId rs ts cs trs) a_enum := by
    have hval_eq := he_val
    rcases e0 with ⟨val_e0, orig_e0, fm_e0, nsb_e0, nl_e0, cm_e0, in_e0⟩
    dsimp only at horig_e0 hval_eq heval0
    subst horig_e0 hval_eq
    simpa using heval0
  have hev_tup_fields : EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig
      (Ω₁.withGhostStaticLoans wit.extShrLoans) wit.vals_symB fs fieldTys tup :=
    evalSymVal_variant_symB_inv hen_fuel hunp hev_ok
  icases (deltaEnum.slotRes_variant_ready γt γf fr Ω₁ Ω_mid env₁ extHook (.symHole h_scrut) σ tyId rs ts cs trs
    br.variantId disc vd fieldTys σs a_enum tup halignA hlook hen_fuel hlen_σs hnd_σs hfresh hupd ha hunp wit)
    $$ Hbody with ⟨%slotRes', %⟨hslot_pres, hsr_erase', hready_pack⟩, Hbody⟩
  have hwf' : StateWF krate sc.opaqueAdts sc.ext br.state :=
    hwf₁.expandSymEnum hex halign_b br hbr_mem
  have hnotin : σ ∉ σs := fun hm => hfresh σ hm ((mem_allSyms_iff_containsSym Ω₁ σ).mp hσ_mem)
  have hw_f := bsb_mkSym_variant_facts tyId br.variantId disc σs fieldTys hlen_σs hnd_σs
  have hcb_back := up.replaceWithVal?_containsSymB_back_any (Or.inr ⟨σ, .adt tyId rs ts cs trs, rfl⟩) hfresh
    hw_f.2.2.2.2.2.2.1 hlook huniq hnonHole hupd pred rep hpred_p hrep_p hrep_b
  have hpure := up.symExpand_replaceWithVal?_pure_any pred rep hpred_p hrep_p
    (Or.inr ⟨σ, .adt tyId rs ts cs trs, rfl⟩) (by rw [SymVal.hasLoans.eq_def])
    (fun _ => by rw [SymVal.containsBorrowShrRes.eq_def]) (fun _ => by rw [SymVal.containsBorrowMut.eq_def])
    hlook huniq hnonHole hw_f.1 hw_f.2.1 hw_f.2.2.1 hupd
  rw [← hΩ_flat] at hcb_back hpure
  have hpure_mid0 := up.symExpand_replaceWithVal?_pure_any (fun _ => false) (fun e => [e])
    (fun _ h => by cases h) (fun _ h => by cases h)
    (Or.inr ⟨σ, .adt tyId rs ts cs trs, rfl⟩) (by rw [SymVal.hasLoans.eq_def])
    (fun _ => by rw [SymVal.containsBorrowShrRes.eq_def]) (fun _ => by rw [SymVal.containsBorrowMut.eq_def])
    hlook huniq hnonHole hw_f.1 hw_f.2.1 hw_f.2.2.1 hupd
  have hΩ_mid_id : { Ω_mid with abs := Ω_mid.abs.map fun A : RegionAbs =>
      { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } } = Ω_mid := by
    have hfl : ∀ es : List AbsProjEntry, (es.flatMap fun e => if (false : Bool) then [e] else [e]) = es := by
      intro es; induction es with | nil => rfl | cons e tl ih => exact congrArg (e :: ·) ih
    have hmapA : ∀ absL : List RegionAbs,
        (absL.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] }) = absL := by
      intro absL; induction absL with
      | nil => rfl
      | cons A tl ih =>
        rw [List.map_cons]
        have hA : ({ A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } : RegionAbs) = A := by
          cases A; dsimp only; rw [hfl]
        rw [hA, ih]
    cases Ω_mid; dsimp only; rw [hmapA]
  have hpure_mid : Ω_mid.staticLoans = Ω₁.staticLoans ∧
      (∀ ℓ, SymHoleHostedLoanShr Ω_mid ℓ ↔ SymHoleHostedLoanShr Ω₁ ℓ) ∧
      (∀ ℓ, SymHoleHostedLoanMut Ω_mid ℓ ↔ SymHoleHostedLoanMut Ω₁ ℓ) ∧
      (∀ ℓ, ExtMutInState sc.ext Ω_mid ℓ → ExtMutInState sc.ext Ω₁ ℓ) ∧
      (∀ ℓ, AbsHostedLoanShr Ω_mid ℓ → AbsHostedLoanShr Ω₁ ℓ) ∧
      (∀ ℓ ty, hasLoanMutAt Ω_mid ℓ ty → hasLoanMutAt Ω₁ ℓ ty) ∧
      (∀ ℓ τ₂, loanMutEraseTyCompat Ω₁ ℓ τ₂ = true → loanMutEraseTyCompat Ω_mid ℓ τ₂ = true) := by
    dsimp only at hpure_mid0
    rw [hΩ_mid_id] at hpure_mid0
    exact ⟨hpure_mid0.1, hpure_mid0.2.1, hpure_mid0.2.2.1, hpure_mid0.2.2.2.1,
      hpure_mid0.2.2.2.2.1, hpure_mid0.2.2.2.2.2.1, hpure_mid0.2.2.2.2.2.2.1⟩
  have hmut_c : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω₁ →
      MutLoanSlotTyCoherent sc.env wit.L wit.U { Ω_mid with abs := Ω_mid.abs.map fun A : RegionAbs =>
        { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } := fun hmut => by
    rw [← hΩ_flat]
    intro A₁ hA₁ e₁ he₁ ℓ v heq hnl
    rw [hΩ_flat] at hA₁
    obtain ⟨A₁_base, hA₁_base, rfl⟩ := List.mem_map.mp hA₁
    have he₁_base : e₁ ∈ A₁_base.entries := by
      obtain ⟨e₀, he₀_b, hm⟩ := List.mem_flatMap.mp he₁
      cases hp : pred e₀ with
      | false => simp [hp] at hm; exact hm ▸ he₀_b
      | true => simp [hp] at hm; obtain ⟨_, _, _, hno⟩ := hrep_p e₀ hp e₁ hm; subst heq; cases hno
    rw [habs_mid] at hA₁_base
    obtain ⟨τ₂, hpt₂, hcomp, hwf_sl, hmatch⟩ := hmut A₁_base hA₁_base e₁ he₁_base ℓ v heq hnl
    exact ⟨τ₂, hpt₂, hpure.2.2.2.2.2.2.1 ℓ τ₂ hcomp, hwf_sl, fun ty hty => hmatch ty (hpure.2.2.2.2.2.1 ℓ ty hty)⟩
  have hmut₁_c : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω₁ → MutLoanSlotTyCoherent sc.env wit.L wit.U Ω_mid := fun hmut => by
    intro A₁ hA₁ e₁ he₁ ℓ v heq hnl
    rw [habs_mid] at hA₁
    obtain ⟨τ₂, hpt₂, hcomp, hwf_sl, hmatch⟩ := hmut A₁ hA₁ e₁ he₁ ℓ v heq hnl
    exact ⟨τ₂, hpt₂, hpure_mid.2.2.2.2.2.2 ℓ τ₂ hcomp, hwf_sl, fun ty hty => hmatch ty (hpure_mid.2.2.2.2.2.1 ℓ ty hty)⟩
  have hbind_env : EnvBindsRightProd env'.vals σs fieldTys tup := by
    rw [hfold_vals]; exact EnvBindsRightProd_of_bindSymsRightProd hnd_σs hbind_rp
  have h_hole_new : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω_mid with abs := Ω_mid.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
        env'.vals (.symB σ (.adt tyId rs ts cs trs)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω_mid with abs := Ω_mid.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
        env'.vals w τ_sub a_sub :=
    evalSymVal_symB_enum_hole up hadtWf.adtCodecEraseCoh hen_fuel hlen_σs
      ((hnot_σs σ hnotin (.adt tyId rs ts cs trs)).trans ha) hunp hbind_env
  have h_hole_old : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals (.symB σ (.adt tyId rs ts cs trs)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        { Ω_mid with abs := Ω_mid.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
        env'.vals w τ_sub a_sub :=
    evalSymVal_symB_enum_hole up hadtWf.adtCodecEraseCoh hen_fuel hlen_σs ha hunp hbind_env
  have h_hole_ghost : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (br.state.withGhostStaticLoans wit.extShrLoans)
        { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ }
        (.symB σ (.adt tyId rs ts cs trs)) τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (br.state.withGhostStaticLoans wit.extShrLoans)
        { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ } w τ_sub a_sub := by
    have hbind_ghost : EnvBindsRightProd
        { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ }
        σs fieldTys tup := by
      have hcg : ∀ (ss : List SymId) (ts_f : List SymTy) (tp : rightProdType (ts_f.map sc.ctx.carrier))
          (V₁ V₂ : SymValEnv sc.ctx),
          (∀ s ∈ ss, ∀ τ, V₂ s τ = V₁ s τ) → EnvBindsRightProd V₁ ss ts_f tp → EnvBindsRightProd V₂ ss ts_f tp := by
        intro ss; induction ss with
        | nil => intro ts_f _ _ _ _ hb; cases ts_f <;> exact hb
        | cons s₁ ss ih =>
          intro ts_f tp V₁ V₂ heq hb; cases ts_f with
          | nil => cases ss <;> cases hb
          | cons t₁ ts_f =>
            cases ss with
            | nil => cases ts_f with
              | nil => exact (heq s₁ (.head _) t₁).trans hb
              | cons _ _ => cases hb
            | cons s₂ ss => cases ts_f with
              | nil => cases hb
              | cons t₂ ts_f =>
                rcases tp with ⟨a₁, atl⟩
                exact ⟨(heq s₁ (.head _) t₁).trans hb.1, ih (t₂ :: ts_f) atl V₁ V₂ (fun s hs => heq s (.tail _ hs)) hb.2⟩
      exact hcg σs fieldTys tup env'.vals _ (fun s hs _ => by simp [hs]) hbind_env
    exact evalSymVal_symB_enum_hole up hadtWf.adtCodecEraseCoh hen_fuel hlen_σs
      (by simp [hnotin]; exact (hsbLeaf.1 σ hσ_mem (.adt tyId rs ts cs trs)).trans ha) hunp hbind_ghost
  have hbr3 : up.AnonBranch3WandTransportAny wit.L γt wit.slotRes slotRes' wit.U Ω₁ env₁ env'
      (.symB σ (.adt tyId rs ts cs trs)) w :=
    anonBranch3_wand_replace_of_symB_enum sc up hbcoh wit.L γt wit.slotRes slotRes' wit.U
      hfresh hnd_σs hlen_σs hnot_σs hen16 fun a_old hget => by
        have ha_eq : a_old = a_enum := Option.some.inj (hget.symm.trans ha); subst ha_eq
        exact ⟨tup, hunp, hbind_env⟩
  have hfr_fs : ∀ f ∈ fs, ∀ s ∈ σs, f.containsSym s = false := fun f hf s hs => by
    have h := (hnot_valSym σ e0 (Or.inl hσ_symB) hg_wit s hs).1
    rw [he_val, SymVal.containsSym, List.any_eq_false] at h
    exact Bool.eq_false_iff.mpr fun hc => h ⟨f, hf⟩ (List.mem_attach _ _) hc
  have hfr_inn_full : ∀ s ∈ σs, e0.inner.containsPlainSym s = false :=
    fun s hs => (hnot_valSym σ e0 (Or.inl hσ_symB) hg_wit s hs).2
  let ss_in : List SymBInnerSnap := match e0.inner with | .fields ss => ss | _ => List.replicate fieldTys.length .none
  have hs_rel := bsb_symB_list_inner_rel hinn_e0 hfr_inn_full
  have hen0_krate : enumVariantFieldSymTys? krate tyId br.variantId disc rs ts cs trs = some fieldTys :=
    bsb_enumVariantFieldSymTys?_of_enumAdtVariantFields? hen16
  have hen0 : enumVariantFieldSymTys? sc.env.krate tyId br.variantId disc rs ts cs trs = some fieldTys := by
    rw [sc.henv_krate]; exact hen0_krate
  have hcoh_in : SymBInnerCoherentList sc.opaqueAdts sc.ctx sc.sglobSig (Ω₁.withGhostStaticLoans wit.extShrLoans)
      wit.vals_symB ss_in fs fieldTys := by
    rcases hs_rel.1 with ⟨_, hss_eq⟩ | ⟨hfs, hlen_ss⟩
    · change ss_in = List.replicate fieldTys.length .none at hss_eq
      rw [hss_eq]; exact bsb_symBInnerCoherentList_replicate_none fs fieldTys hflen
    · have hc0 := hcoh.symBInnerCoherent σ e0 hσ_symB hg_wit
      rw [hfs, he_val, horig_e0, SymBInnerCoherent.eq_def] at hc0
      simpa [ovsStripPatternsCore, hen0_krate, hlen_ss, hflen] using hc0
  have hval : (SymVal.symB σ (.adt tyId rs ts cs trs)).hasNoSymB = false →
      ∀ F_h τ_h v_sub, (ovsStripPatternsCore τ_h).eqUpToErasedRegions (ovsStripPatternsCore (.adt tyId rs ts cs trs)) = true →
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h (.symB σ (.adt tyId rs ts cs trs)) τ_h v_sub ⊢@{IProp GF}
        ∃ Γ' Γ_symB',
          ⌜(∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) ∧
           (∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → SymBindingCoherent sc.env sc.ctx sc.bridge Γ' env'.vals s₀ τ₀) ∧
           (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b w →
             ∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier τ_b) (heq : sc.ctx.carrier e.origTy = sc.ctx.carrier τ_b),
               Γ_symB'.get? σ₀ = some e ∧ e.origTy = τ_b ∧ env'.vals σ₀ τ_b = some a_l1 ∧
               EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
                 (({ Ω_mid with abs := Ω_mid.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }).withGhostStaticLoans wit.extShrLoans)
                 { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ }
                 e.valSym e.origTy (cast heq.symm a_l1)) ∧
           (∀ σ_b e σ₀ τ₀, σ_b ∈ σs →
             ({ Ω_mid with abs := Ω_mid.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }).containsSymB σ_b →
             Γ_symB'.get? σ_b = some e →
             (SymValContainsSymTy σ₀ τ₀ e.valSym ∨ SymBInnerContainsSymTy σ₀ τ₀ e.inner) →
             SymBindingCoherent sc.env sc.ctx sc.bridge Γ'
               { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ } σ₀ τ₀) ∧
           (∀ σ_b e, σ_b ∈ σs →
             ({ Ω_mid with abs := Ω_mid.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }).containsSymB σ_b →
             Γ_symB'.get? σ_b = some e →
             SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig
               (({ Ω_mid with abs := Ω_mid.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }).withGhostStaticLoans wit.extShrLoans)
               { wit.vals_symB with sym := fun s τ => if s ∈ σs then env'.vals s τ else wit.vals_symB s τ }
               e.inner e.valSym e.origTy) ∧
           (∀ o L' ℓ_p, valSymBShrFracSum o Γ_symB' L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p (.symB σ (.adt tyId rs ts cs trs))) ∧
           (∀ s e, (({ Ω_mid with abs := Ω_mid.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }).containsSymB s ∨ s ∈ wit.complSyms) →
             Γ_symB'.get? s = some e →
             (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
             (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true))⌝ ∗
          OwnValLoanFrac sc.env wit.L Γ' Γ_symB' wit.S γt F_h w τ_h v_sub := fun _ F_h τ_h v_sub heq_ty => by
    obtain ⟨rs', ts', trs', hstrip, heq_adt⟩ := bsb_eqUpToErasedRegions_adt_right heq_ty
    refine (OwnValLoanFrac_symB_of_get?_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h σ (.adt tyId rs ts cs trs) τ_h v_sub hg_wit).1.trans ?_
    rw [horig_e0]; iintro ⟨Hfrac, Hin⟩
    have heq_adt_sym : (SymTy.adt tyId rs ts cs trs).eqUpToErasedRegions (.adt tyId rs' ts' cs trs') = true :=
      (eqUpToErasedRegions_iff _ _).mpr ((eqUpToErasedRegions_iff _ _).mp heq_adt).symm
    have hen_eq := up.enumVariantFieldSymTys?_eqUpToErasedRegions (vid := br.variantId) (disc := disc) heq_adt_sym
    rw [hen0] at hen_eq
    cases hen : enumVariantFieldSymTys? sc.env.krate tyId br.variantId disc rs' ts' cs trs' with
    | none => simp [hen] at hen_eq
    | some vTys₂ =>
      rw [hen] at hen_eq; obtain ⟨hlen₂, heq_v⟩ := hen_eq
      have heq_v_sym : ∀ i (h1 : i < vTys₂.length) (h2 : i < fieldTys.length),
          vTys₂[i].eqUpToErasedRegions fieldTys[i] = true := fun i h1 h2 =>
        (eqUpToErasedRegions_iff _ _).mpr ((eqUpToErasedRegions_iff _ _).mp (heq_v i h2 h1)).symm
      ihave Hfrac' : ownValLoanFracCore sc.env wit.L wit.Γ wit.Γ_symB wit.S γt false e0.fracMap
          (.variant tyId br.variantId disc fs) (.adt tyId rs' ts' cs trs') v_sub $$ [Hfrac]
      · rw [he_val, bsb_ownValLoanFracCore_false_stripPatterns, hstrip]; iexact Hfrac
      ihave Hin_s : OwnSymBInnerList sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ss_in fs fieldTys $$ [Hin]
      · rcases hs_rel.1 with ⟨_, hss_eq⟩ | ⟨hfields, _⟩
        · change ss_in = List.replicate fieldTys.length .none at hss_eq
          rw [hss_eq]; iapply (bsb_ownSymBInnerList_replicate_none sc.env wit.L wit.Γ wit.Γ_symB wit.S γt fs fieldTys hflen); itrivial
        · rw [hfields, he_val]; icases (OwnSymBInner_fields_variant_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ss_in tyId br.variantId disc fs rs ts cs trs hen0).1 $$ Hin with ⟨_, Hin'⟩; iexact Hin'
      cases v_sub with
      | variant d' vs =>
        by_cases hd' : disc = d'
        · subst hd'
          by_cases hlen_cond : (fs.length == vTys₂.length && vs.length == fs.length) = true
          · ihave Hfrac_l : ownValLoanFracListCore sc.env wit.L wit.Γ wit.Γ_symB wit.S γt false e0.fracMap 0 fs vTys₂ vs $$ [Hfrac']
            · irevert Hfrac'; rw [ownValLoanFracCore.eq_def]
              simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte, hen, hlen_cond]; iintro H; iexact H
            have hl_pair : fs.length = vTys₂.length ∧ vs.length = fs.length := by
              simpa [Bool.and_eq_true, beq_iff_eq] using hlen_cond
            icases (bsb_expandSymB_list_hval_step sc up hbcoh (Ω' := br.state) wit hfresh hnot_comp hnd_σs hlen_σs hflen hσ_symB hg_wit he_val
              hs_rel.1 hs_rel.2.1 hs_rel.2.2 hfr_fs hpl_in hcoh hpin_w hcoh_in hev_tup_fields hbind_rp hfold_vals
              (fun ℓ => by simp [SymState.getStaticLoan?, hpure.1]) (fun ht hr => hpure.2.2.2.2.2.2.2.2.2 hwf' ht hr)
              h_hole_ghost hcb_back F_h vTys₂ vs hlen₂.symm hl_pair.2 heq_v_sym) $$ [Hfrac_l Hin_s] with
              ⟨%Γ', %Γ_symB', %hmeta', Hlist'⟩
            · iframe Hfrac_l Hin_s
            iexists Γ', Γ_symB'; isplitr; · ipureintro; simpa [← hΩ_flat] using hmeta'
            iapply (up.ownValLoanFrac_stripPatterns_mpr w
              ⟨fun _ _ => ⟨fun h => SymVal.noConfusion h, fun h => SymVal.noConfusion h⟩,
                fun _ _ h => SymVal.noConfusion h, fun _ h => SymVal.noConfusion h,
                fun _ h => SymVal.noConfusion h, fun _ _ h => SymVal.noConfusion h⟩ τ_h (.variant disc vs))
            rw [hstrip]; iapply (OwnValLoanFrac_variant_iff sc.env wit.L Γ' Γ_symB' wit.S γt F_h tyId br.variantId disc mkFs rs' ts' cs trs' vs hen).2
            isplitr; · { ipureintro; exact ⟨by simp [mkFs, hlen_σs, ← hlen₂], by simpa [mkFs, hlen_σs, hflen] using hl_pair.2⟩ }; iexact Hlist'
          · irevert Hfrac'; rw [ownValLoanFracCore.eq_def]
            simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte, hen, hlen_cond, Bool.false_eq_true]
            iintro %hf; cases hf
        · have hf0 : (tyId == tyId && disc == d') = false := by simp [beq_false_of_ne hd']
          irevert Hfrac'; rw [ownValLoanFracCore.eq_def]; simp only [hf0, Bool.false_eq_true, ↓reduceIte]
          iintro %hf; cases hf
      | _ => irevert Hfrac'; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  have hdag_lift : ∀ Γ' Γ_symB',
      let F_abs' : AbsId → List AbsEntryFrac := fun aid => match Ω_mid.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (wit.F_abs aid) | none => wit.F_abs aid
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω_mid (env₁.withVals (fun _ => env'.vals)) ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt slotRes' wit.U wit.ectx wit.edges F_abs'
          { Ω_mid with abs := Ω_mid.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } env' := fun Γ' Γ_symB' => by
    have hfresh_abs : ∀ A ∈ Ω_mid.abs, ∀ p ∈ absInKeys A ++ absOutKeys A, ∀ s ∈ σs, ∀ r, p.1 ≠ .proj s r := by
      intro A hA p hp s hs r heq
      rw [habs_mid] at hA
      have ⟨e, he, hke⟩ : ∃ e ∈ A.entries, p ∈ absInKeysOfEntry e ∨ p ∈ absOutKeysOfEntry e := by
        rcases List.mem_append.mp hp with h1 | h2
        · obtain ⟨e, he, hk⟩ := List.mem_flatMap.mp h1; exact ⟨e, he, Or.inl hk⟩
        · obtain ⟨e, he, hk⟩ := List.mem_flatMap.mp h2; exact ⟨e, he, Or.inr hk⟩
      refine hfresh s hs (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩))
      cases e with
      | loanMut _ _ =>
        rcases hke with hke | hke <;> simp [absInKeysOfEntry, absOutKeysOfEntry] at hke
        rw [hke] at heq; cases heq
      | borrowMut _ _ =>
        rcases hke with hke | hke <;> simp [absInKeysOfEntry, absOutKeysOfEntry] at hke
        obtain ⟨_, _, hk⟩ := hke; rw [← hk] at heq; cases heq
      | loanShr _ _ | borrowShr _ _ =>
        rcases hke with hke | hke <;> simp [absInKeysOfEntry, absOutKeysOfEntry] at hke
      | projLoans _ _ _ | projBorrows _ _ _ =>
        rcases hke with hke | hke <;> simp [absInKeysOfEntry, absOutKeysOfEntry, AbsProjEntry.containsSym] at hke ⊢
        all_goals (obtain ⟨_, _, _, _, hk⟩ := hke; rw [← hk] at heq; cases heq; rfl)
      | symProj _ _ _ isL =>
        cases isL <;> (rcases hke with hke | hke <;> simp [absInKeysOfEntry, absOutKeysOfEntry, AbsProjEntry.containsSym] at hke ⊢)
        all_goals (obtain ⟨_, _, _, _, hk⟩ := hke; rw [← hk] at heq; cases heq; rfl)
    have hwire_ne : ∀ {aid : AbsId} {p : BackSlotKey × SymTy},
        (p ∈ wit.ectx.inWiresOf aid ∨ p ∈ wit.ectx.outWiresOf aid) → ∀ s r, p.1 ≠ .proj s r := by
      intro aid p hp s r he
      rcases hp with h | h <;>
        simp only [EdgeResCtx.inWiresOf, EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at h <;>
        (rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases he)
    have hslot_A : ∀ A ∈ Ω_mid.abs, ∀ p ∈ absInKeys A ++ wit.ectx.inWiresOf A.id ++ absOutKeys A ++ wit.ectx.outWiresOf A.id,
        ∀ a : sc.ctx.carrier p.2, (wit.slotRes p.1 p.2 a ⊢@{IProp GF} slotRes' p.1 p.2 a) ∧
          (slotRes' p.1 p.2 a ⊢@{IProp GF} wit.slotRes p.1 p.2 a) := fun A hA p hp a => by
      have hne_σs : ∀ s ∈ σs, ∀ r, p.1 ≠ .proj s r := fun s hs r => by
        rcases List.mem_append.mp hp with h1 | h2
        · rcases List.mem_append.mp h1 with h11 | h12
          · rcases List.mem_append.mp h11 with h111 | h112
            · exact hfresh_abs A hA p (List.mem_append_left _ h111) s hs r
            · exact hwire_ne (Or.inl h112) s r
          · exact hfresh_abs A hA p (List.mem_append_right _ h12) s hs r
        · exact hwire_ne (Or.inr h2) s r
      rw [hslot_pres p.1 p.2 a hne_σs]; exact ⟨.rfl, .rfl⟩
    have hproj_after : ProjSlotTyCoherent { Ω_mid with abs := Ω_mid.abs.map fun A => { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } } := by
      rw [← hΩ_struct, hΩ_flat]
      exact bsb_projSlotTyCoherent_expandProj_symHole hfresh h_symB hupd
        hw_f.2.2.2.2.2.2.2.1 hw_f.2.2.2.2.2.2.1
        (up.projSlotTyCoherent_replaceTarget_any hfresh (Or.inr ⟨σ, .adt tyId rs ts cs trs, rfl⟩)
          hw_f.2.2.2.2.2.2.1 hw_f.2.2.2.2.2.2.2.1 hlook huniq hnonHole hupd hproj)
        pred rep fun e _ e' hm => by
          obtain ⟨⟨σᵢ, tᵢ⟩, hmz, hs⟩ := List.mem_filterMap.mp hm
          dsimp only at hs
          by_cases hc : (tᵢ.hasBorrows && !(e.regions.filter (tᵢ.containsRegion ·)).isEmpty) = true
          · simp only [hc, ↓reduceIte] at hs; injection hs with h'; subst h'
            have hbt : tᵢ.hasBorrows = true := (Bool.and_eq_true _ _).mp hc |>.1
            exact ⟨σᵢ, tᵢ, _, rfl, (bsb_of_mem_zip hmz).1,
              .variant (List.mem_map.mpr ⟨(σᵢ, tᵢ), hmz, rfl⟩) (by simp [SymVal.mkSym, hbt]; exact .symB)⟩
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
    have halign_adt : ∀ A ∈ Ω_mid.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        ∃ id' rs' ts' cs' trs' R, e = .projLoans σ (.adt id' rs' ts' cs' trs') R := by
      intro A hA e he hs _
      obtain ⟨hkind, hty_eq⟩ := halign_mid A hA e he hs
      cases e with
      | projLoans σ₀ bt R =>
        simp [AbsProjEntry.symId?] at hs; subst hs
        simp only [AbsProjEntry.ty?, Option.any_some] at hty_eq
        obtain ⟨rs', ts', trs', rfl, _⟩ := bsb_eqUpToErasedRegions_adt_right hty_eq
        exact ⟨tyId, rs', ts', cs, trs', R, rfl⟩
      | _ => simp [AbsProjEntry.kind] at hkind
    have hmain := up.expandAdt_prePackAdtBacks (L := wit.L) (Γ := Γ') (Γ_symB := Γ_symB') (S := wit.S)
      (γt := γt) (slotRes₁ := wit.slotRes) (slotRes₂ := slotRes') (U := wit.U)
      (ectx := wit.ectx) (edges := wit.edges) (F_abs := wit.F_abs) (Ω₁ := Ω_mid)
      (env_exec := env₁.withVals (fun _ => env'.vals)) σ tyId rs ts cs trs (some br.variantId) fieldTys tup σs
      hnotin (fun _ => hsr_erase') hslot_A halign_adt hready_pack hproj_after
    dsimp only at hmain
    rw [← hΩ_struct, hΩ_flat, hfold_vals, ← henv'_eq] at hmain
    exact hmain
  have hfr_backs : ∀ aid, Ω_mid.AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty sc.ctx) := by
    intro aid hfr_a
    rw [henv'_eq]
    have hpack_mid := prePackAdtBacks_vals_and_commute Ω_mid.abs σ tyId rs ts cs trs (some br.variantId)
      fieldTys tup (σs.zip fieldTys) env₁ Γ_br
    refine hpack_mid.2.2 (fun aid₀ hne₀ => hfr_backs_orig aid₀ fun ⟨A₀, hA₀, hid₀⟩ => ?_) aid
      (fun A hA hid => hfr_a ⟨A, hA, hid⟩)
    rw [← habs_mid] at hA₀; exact hne₀ A₀ hA₀ hid₀
  have hsum0_w : ∀ o L' ℓ_p F₀, valShrFracSum o L' F₀ ℓ_p w = 0 ∧ valResFracSum o L' F₀ ℓ_p w = 0 := fun o L' ℓ_p F₀ => by
    have hs1 : ∀ (k : Nat) (xs : List (SymId × SymTy)),
        valShrFracSumList o L' F₀ ℓ_p k (xs.map fun (σ', ty) => SymVal.mkSym σ' ty) = 0 := by
      intro k xs; induction xs generalizing k with
      | nil => rw [valShrFracSumList.eq_def]; rfl
      | cons p ps ih =>
        rw [List.map_cons, valShrFracSumList.eq_def]; dsimp only
        rw [ih (k + 1)]
        have hmk : SymVal.mkSym p.1 p.2 = if p.2.hasBorrows then .symB p.1 p.2 else .sym p.1 p.2 := rfl
        rw [hmk]; cases p.2.hasBorrows <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [valShrFracSum.eq_def]; dsimp only; exact Rat.add_zero 0)
    have hr1 : ∀ (k : Nat) (xs : List (SymId × SymTy)),
        valResFracSumList o L' F₀ ℓ_p k (xs.map fun (σ', ty) => SymVal.mkSym σ' ty) = 0 := by
      intro k xs; induction xs generalizing k with
      | nil => rw [valResFracSumList.eq_def]; rfl
      | cons p ps ih =>
        rw [List.map_cons, valResFracSumList.eq_def]; dsimp only
        rw [ih (k + 1)]
        have hmk : SymVal.mkSym p.1 p.2 = if p.2.hasBorrows then .symB p.1 p.2 else .sym p.1 p.2 := rfl
        rw [hmk]; cases p.2.hasBorrows <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [valResFracSum.eq_def]; dsimp only; exact Rat.add_zero 0)
    exact ⟨by rw [valShrFracSum.eq_def]; exact hs1 0 (σs.zip fieldTys),
      by rw [valResFracSum.eq_def]; exact hr1 0 (σs.zip fieldTys)⟩
  have hstat_mid : Ω_mid.staticLoans = Ω₁.staticLoans := hpure_mid.1
  have henv_io : env'.innerOrigin = env₁.innerOrigin ∧ env'.usedOrigins = env₁.usedOrigins := by
    rw [henv'_eq]
    have hgo : ∀ (xs : List RegionAbs) (e₀ : SymExecEnv sc.ctx),
        (prePackAdtBacks sc.ctx xs σ tyId rs ts cs trs (some br.variantId) fieldTys tup (σs.zip fieldTys) e₀).innerOrigin = e₀.innerOrigin ∧
        (prePackAdtBacks sc.ctx xs σ tyId rs ts cs trs (some br.variantId) fieldTys tup (σs.zip fieldTys) e₀).usedOrigins = e₀.usedOrigins := by
      intro xs; unfold prePackAdtBacks; induction xs with
      | nil => intro _; exact ⟨rfl, rfl⟩
      | cons A xs ih =>
        intro e₀; simp only [List.foldl_cons]
        split
        · exact ih e₀
        · exact ih (e₀.preMapBack A.id _)
    exact hgo Ω_mid.abs (env₁.withVals (fun _ => Γ_br))
  icases (up.replaceTarget_any γt γf fr Ω₁ Ω_mid env₁ env' wit pred rep hpred_p hrep_p hrep_b
    hfresh hnot_comp (Or.inr ⟨σ, rfl⟩) (Or.inr (Or.inr ⟨tyId, rs, ts, cs, trs, rfl⟩))
    (by rw [SymVal.hasLoans.eq_def])
    (fun _ => by rw [SymVal.containsBorrowShrRes.eq_def])
    (fun _ => by rw [SymVal.containsBorrowMut.eq_def])
    hw_f.1 hw_f.2.1 hw_f.2.2.1 hw_f.2.2.2.2.1 (fun _ _ h => SymVal.noConfusion h)
    hw_f.2.2.2.2.2.2.1 hw_f.2.2.2.2.2.2.2.1 hw_f.2.2.2.2.2.2.2.2 hw_f.2.2.2.1
    (fun o L' ℓ_p => ⟨by rw [valShrFracSum.eq_def], fun F₀ => ⟨by rw [valShrFracSum.eq_def], by rw [valResFracSum.eq_def]⟩⟩)
    hsum0_w hlook huniq hnonHole (AbsTargetPointeePreserved.of_symHole Ω₁ h_scrut w)
    (fun s₀ e₀ hc hg s hs => hnot_valSym s₀ e₀ (Or.inl hc) hg s hs)
    hupd slotRes' (fun ℓ τ a => hslot_pres (.loan ℓ) τ a fun _ _ _ h => BackSlotKey.noConfusion h)
    ⟨henv_io.1, henv_io.2, hfr_backs, hnot_σs, hstat_eq_v⟩
    (hΩ_flat ▸ hwf') hmut_c hmut₁_c h_hole_new h_hole_old hbr3 (fun _ h => by cases h)
    (fun h => by simp [SymVal.hasNoSymB] at h) hval hdag_lift
    extHook extHook (fun h =>
      hstabB hfresh habs_mid hstat_mid hpred_p hrep_p
        wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
        slotRes' hslot_pres h)) $$ Hbody with ⟨%wit', Hbody'⟩
  imodintro
  rw [hΩ_flat]
  iapply (CharonStateInterp_unfold sc γt γf fr _ env' extHook).2
  iexists wit'
  iexact Hbody'

end ConcreteEnumSwitchStepSymB

/-! ## Section 2: Concrete `mkCharonEnumSwitchSymBStep`, `mkCharonEnumSwitchSymInv`, & `BodySoundLinkInputs` Assemblers -/

section ConcreteEnumSwitchSymBAssemblers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Concrete discharge of `CharonEnumSwitchSymBStep` from `ExpandSymBEnvCoherent` +
    `ExpandAdtUpstreamDelta` + `EnumSwitchSymBDelta` for all $N$-variant borrow-bearing `.symB`
    enum switches (`Option<&mut u64>`, `Result<&mut T, E>`, etc.), preserving `wit` on
    `CharonStateInterpBody` (`CharonSimInvFocused`). -/
theorem mkCharonEnumSwitchSymBStep_of_bcoh {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (hbcoh : ExpandSymBEnvCoherent sc)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (deltaEnum : EnumSwitchSymBDelta sc)
    {extHook : CharonExtPinHook T GF sc}
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hstabB : CharonExtPinEnumSymBStable sc extHook)
    (hbndCrate : checkCrateEnumFieldRegionsBounded krate = true) :
    CharonEnumSwitchSymBStep sc extHook stmtWf := by
  let up := mkUpstreamExpandAdtSymBTheorems sc hbcoh delta
  intro γt γf fr Ω₁ _pl _sp h_scrut tyId σ rs ts cs trs enumBranches env₁
    a_enum vid disc fieldTys tup br _hsw _henum _hpl_ast _hmatch _hbounds _hres
    _hbor hnd_krate h_symB hex ha hunp hfind hvid_eq hflds_eq _wit
  have halign_b : ExpandSymBAligned Ω₁ (.symHole h_scrut) enumBranches :=
    expandSymEnum_symB_aligned up hbndCrate h_symB hex
  have hstep_b := CharonStateInterp_expandSymEnum_step_symB up hbcoh hadtWf deltaEnum
    hstabB hbndCrate γt γf fr Ω₁ h_scrut tyId σ rs ts cs trs enumBranches env₁
    a_enum vid disc fieldTys tup br hnd_krate h_symB hex ha hunp hfind hvid_eq hflds_eq
  iintro Hbody
  isplitr
  · ipureintro; exact ⟨halign_b, hstep_b⟩
  · iexact Hbody

/-- Concrete discharge of `CharonEnumSwitchSymBStep` from `CharonFunStaticWf` + `CharonAdtStaticWf`
    (deriving `ExpandSymBEnvCoherent` automatically via `mkExpandSymBEnvCoherent`). -/
theorem mkCharonEnumSwitchSymBStep {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (deltaEnum : EnumSwitchSymBDelta sc)
    {extHook : CharonExtPinHook T GF sc}
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hstabB : CharonExtPinEnumSymBStable sc extHook)
    (hbndCrate : checkCrateEnumFieldRegionsBounded krate = true) :
    CharonEnumSwitchSymBStep sc extHook stmtWf :=
  mkCharonEnumSwitchSymBStep_of_bcoh (mkExpandSymBEnvCoherent hwf hadtWf)
    hadtWf delta deltaEnum hstabB hbndCrate

/-- Unconditional $N$-variant `CharonEnumSwitchSymInv` closing **all** symbolic enum switches —
    both borrow-free (`.sym`: `Option<u32>`, `Option<T>`, `Result<T, E>`, `Option<Box<Tree>>`) and
    borrow-bearing (`.symB`: `Option<&'a mut u64>`, `Result<&'a mut T, E>`). -/
theorem mkCharonEnumSwitchSymInv {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (deltaEnum : EnumSwitchSymBDelta sc)
    (hvarCoh : EnumVariantUnpackCoh sc)
    {extHook : CharonExtPinHook T GF sc}
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hstab : CharonExtPinExprStable sc extHook)
    (hstabB : CharonExtPinEnumSymBStable sc extHook)
    (hbndCrate : checkCrateEnumFieldRegionsBounded krate = true) :
    CharonEnumSwitchSymInv sc extHook stmtWf :=
  mkCharonEnumSwitchSymInv_of_symBStep hwf hadtWf delta hvarCoh hstab
    (mkCharonEnumSwitchSymBStep hwf hadtWf delta deltaEnum hstabB hbndCrate)

/-- Function-level specialization of `mkCharonEnumSwitchSymInv` when
    `checkFunEnumSwitchesNoBorrows krate sc.ctx.aliasFuel fd = true` holds `by decide`
    (generic borrow-free enum switches `Option<u32>`, `Option<T>`, `Result<T, E>`,
    `Option<Box<Tree>>` in `M80..M90`). -/
theorem mkCharonEnumSwitchSymInv_of_funEnumSwitchesNoBorrows {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (deltaEnum : EnumSwitchSymBDelta sc)
    (hvarCoh : EnumVariantUnpackCoh sc)
    {extHook : CharonExtPinHook T GF sc}
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hstab : CharonExtPinExprStable sc extHook)
    (hstabB : CharonExtPinEnumSymBStable sc extHook)
    (hbndCrate : checkCrateEnumFieldRegionsBounded krate = true)
    (_hnoBorrows : checkFunEnumSwitchesNoBorrows krate sc.ctx.aliasFuel fd = true) :
    CharonEnumSwitchSymInv sc extHook stmtWf :=
  mkCharonEnumSwitchSymInv hwf hadtWf delta deltaEnum hvarCoh hstab hstabB hbndCrate

/-- Full $N$-variant `BodySoundLinkInputs` assembler supporting arbitrary borrow-free (`.sym`) and
    borrow-bearing (`.symB`, e.g. `Option<&mut u64>`) symbolic enum switches! -/
noncomputable def mkBodySoundLinkInputs_enumSwitchFull
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hwf : CharonFunStaticWf sc ac)
    (hrwf : CharonRvalStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (deltaEnum : EnumSwitchSymBDelta sc)
    (hvarCoh : EnumVariantUnpackCoh sc)
    (hsc_env : sc.env = hvalid.env)
    (hsc_bridge : HEq sc.bridge hvalid.bridge)
    (hinst : fnEnv.instValid hvalid)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (hstab : CharonExtPinExprStable sc extHook)
    (hstabB : CharonExtPinEnumSymBStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook)
    (halign : checkCrateBundleEnumsAlign krate pc.bundle = true)
    (hbndCrate : checkCrateEnumFieldRegionsBounded krate = true)
    (hfunAst : checkFunBodyAstWf krate pc.bundle sc.ctx.aliasFuel fd = true)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hdropLoanExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (reorgLeaves : ReorgFreezeLeafHandlers sc extHook)
    (relLeaves : StateRelLeafHandlers sc extHook)
    (dropOps : DropPlaceOps sc ac ci TermPost .empty extHook := mkDropPlaceOps hwf ci TermPost .empty hstab)
    (dropAlign : DropLoweringAlignHyp sc ac tbl TermPost hvalid fnEnv callees hcallees)
    (hnbox_oracle : NotShallowBoxDropOracleHyp hvalid callees)
    (exec_call_core : ExecCallCoreHyp sc ac ci TermPost tbl fnEnv hvalid callees hcallees extHook)
    (hswitchTyped : CharonSwitchEnumPlaceTyped sc ac ci TermPost extHook
      (stmtBodyAstWfInFun krate pc.bundle sc.ctx.aliasFuel fd)) :
    BodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
      (stmtBodyAstWfInFun krate pc.bundle sc.ctx.aliasFuel fd) :=
  mkBodySoundLinkInputs_concreteEnumSym sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
    hwf hrwf hadtWf delta hvarCoh hsc_env hsc_bridge hinst hNoUb hstab hunsizeStab halign hfunAst
    hDeinit hdropLoanExt hdropArg reorgLeaves relLeaves dropOps dropAlign hnbox_oracle exec_call_core
    (mkCharonEnumSwitchSymBStep hwf hadtWf delta deltaEnum hstabB hbndCrate)
    hswitchTyped

/-- Full $N$-variant `BodySoundLinkInputs` assembler when
    `checkAllCopySwitchesAreEnumsFun krate fd = true` holds `by decide` (eliminating both
    `CharonSwitchEnumPlaceTyped` and `CharonEnumSwitchSymInv` hooks!). -/
noncomputable def mkBodySoundLinkInputs_allCopyEnums_enumSwitchFull
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hwf : CharonFunStaticWf sc ac)
    (hrwf : CharonRvalStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (deltaEnum : EnumSwitchSymBDelta sc)
    (hvarCoh : EnumVariantUnpackCoh sc)
    (hsc_env : sc.env = hvalid.env)
    (hsc_bridge : HEq sc.bridge hvalid.bridge)
    (hinst : fnEnv.instValid hvalid)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (hstab : CharonExtPinExprStable sc extHook)
    (hstabB : CharonExtPinEnumSymBStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook)
    (halign : checkCrateBundleEnumsAlign krate pc.bundle = true)
    (hbndCrate : checkCrateEnumFieldRegionsBounded krate = true)
    (hfunAst : checkFunBodyAstWf krate pc.bundle sc.ctx.aliasFuel fd = true)
    (hallCopyEnums : checkAllCopySwitchesAreEnumsFun krate fd = true)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hdropLoanExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (reorgLeaves : ReorgFreezeLeafHandlers sc extHook)
    (relLeaves : StateRelLeafHandlers sc extHook)
    (dropOps : DropPlaceOps sc ac ci TermPost .empty extHook := mkDropPlaceOps hwf ci TermPost .empty hstab)
    (dropAlign : DropLoweringAlignHyp sc ac tbl TermPost hvalid fnEnv callees hcallees)
    (hnbox_oracle : NotShallowBoxDropOracleHyp hvalid callees)
    (exec_call_core : ExecCallCoreHyp sc ac ci TermPost tbl fnEnv hvalid callees hcallees extHook) :
    BodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
      (stmtBodyAstWfAllCopyEnums krate pc.bundle fd sc.ctx.aliasFuel) :=
  mkBodySoundLinkInputs_allCopyEnums_concreteEnumSym sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
    hwf hrwf hadtWf delta hvarCoh hsc_env hsc_bridge hinst hNoUb hstab hunsizeStab halign hfunAst hallCopyEnums
    hDeinit hdropLoanExt hdropArg reorgLeaves relLeaves dropOps dropAlign hnbox_oracle exec_call_core
    (mkCharonEnumSwitchSymBStep hwf hadtWf delta deltaEnum hstabB hbndCrate)

/-- Function-level borrow-free enum switch `BodySoundLinkInputs` assembler when
    `checkFunEnumSwitchesNoBorrows krate sc.ctx.aliasFuel fd = true` holds `by decide` (`[P2-1]`). -/
noncomputable def mkBodySoundLinkInputs_borrowFreeEnumSwitches
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hwf : CharonFunStaticWf sc ac)
    (hrwf : CharonRvalStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (deltaEnum : EnumSwitchSymBDelta sc)
    (hvarCoh : EnumVariantUnpackCoh sc)
    (hsc_env : sc.env = hvalid.env)
    (hsc_bridge : HEq sc.bridge hvalid.bridge)
    (hinst : fnEnv.instValid hvalid)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (hstab : CharonExtPinExprStable sc extHook)
    (hstabB : CharonExtPinEnumSymBStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook)
    (halign : checkCrateBundleEnumsAlign krate pc.bundle = true)
    (hbndCrate : checkCrateEnumFieldRegionsBounded krate = true)
    (hfunAst : checkFunBodyAstWf krate pc.bundle sc.ctx.aliasFuel fd = true)
    (_hnoBorrows : checkFunEnumSwitchesNoBorrows krate sc.ctx.aliasFuel fd = true)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hdropLoanExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (reorgLeaves : ReorgFreezeLeafHandlers sc extHook)
    (relLeaves : StateRelLeafHandlers sc extHook)
    (dropOps : DropPlaceOps sc ac ci TermPost .empty extHook := mkDropPlaceOps hwf ci TermPost .empty hstab)
    (dropAlign : DropLoweringAlignHyp sc ac tbl TermPost hvalid fnEnv callees hcallees)
    (hnbox_oracle : NotShallowBoxDropOracleHyp hvalid callees)
    (exec_call_core : ExecCallCoreHyp sc ac ci TermPost tbl fnEnv hvalid callees hcallees extHook)
    (hswitchTyped : CharonSwitchEnumPlaceTyped sc ac ci TermPost extHook
      (stmtBodyAstWfInFun krate pc.bundle sc.ctx.aliasFuel fd)) :
    BodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
      (stmtBodyAstWfInFun krate pc.bundle sc.ctx.aliasFuel fd) :=
  mkBodySoundLinkInputs_enumSwitchFull sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
    hwf hrwf hadtWf delta deltaEnum hvarCoh hsc_env hsc_bridge hinst hNoUb hstab hstabB hunsizeStab
    halign hbndCrate hfunAst hDeinit hdropLoanExt hdropArg reorgLeaves relLeaves dropOps dropAlign
    hnbox_oracle exec_call_core hswitchTyped

/-- Function-level borrow-free enum switch `BodySoundLinkInputs` assembler when both
    `checkAllCopySwitchesAreEnumsFun krate fd = true` and
    `checkFunEnumSwitchesNoBorrows krate sc.ctx.aliasFuel fd = true` hold `by decide` (`[P2-1]`). -/
noncomputable def mkBodySoundLinkInputs_allCopyEnums_borrowFreeEnumSwitches
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hwf : CharonFunStaticWf sc ac)
    (hrwf : CharonRvalStaticWf sc ac)
    (hadtWf : CharonAdtStaticWf sc)
    (delta : ExpandAdtUpstreamDelta sc)
    (deltaEnum : EnumSwitchSymBDelta sc)
    (hvarCoh : EnumVariantUnpackCoh sc)
    (hsc_env : sc.env = hvalid.env)
    (hsc_bridge : HEq sc.bridge hvalid.bridge)
    (hinst : fnEnv.instValid hvalid)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (hstab : CharonExtPinExprStable sc extHook)
    (hstabB : CharonExtPinEnumSymBStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook)
    (halign : checkCrateBundleEnumsAlign krate pc.bundle = true)
    (hbndCrate : checkCrateEnumFieldRegionsBounded krate = true)
    (hfunAst : checkFunBodyAstWf krate pc.bundle sc.ctx.aliasFuel fd = true)
    (hallCopyEnums : checkAllCopySwitchesAreEnumsFun krate fd = true)
    (_hnoBorrows : checkFunEnumSwitchesNoBorrows krate sc.ctx.aliasFuel fd = true)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hdropLoanExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (reorgLeaves : ReorgFreezeLeafHandlers sc extHook)
    (relLeaves : StateRelLeafHandlers sc extHook)
    (dropOps : DropPlaceOps sc ac ci TermPost .empty extHook := mkDropPlaceOps hwf ci TermPost .empty hstab)
    (dropAlign : DropLoweringAlignHyp sc ac tbl TermPost hvalid fnEnv callees hcallees)
    (hnbox_oracle : NotShallowBoxDropOracleHyp hvalid callees)
    (exec_call_core : ExecCallCoreHyp sc ac ci TermPost tbl fnEnv hvalid callees hcallees extHook) :
    BodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
      (stmtBodyAstWfAllCopyEnums krate pc.bundle fd sc.ctx.aliasFuel) :=
  mkBodySoundLinkInputs_allCopyEnums_enumSwitchFull sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
    hwf hrwf hadtWf delta deltaEnum hvarCoh hsc_env hsc_bridge hinst hNoUb hstab hstabB hunsizeStab
    halign hbndCrate hfunAst hallCopyEnums hDeinit hdropLoanExt hdropArg reorgLeaves relLeaves
    dropOps dropAlign hnbox_oracle exec_call_core

end ConcreteEnumSwitchSymBAssemblers

/-! ## Section 3: Silent Kernel Sanity Canaries (`private noncomputable example`) -/

section BodySoundEnumSwitchSymBCanaries

private noncomputable example : @CharonStateInterp_expandSymEnum_step_symB = @CharonStateInterp_expandSymEnum_step_symB := rfl
private noncomputable example : @mkCharonEnumSwitchSymBStep_of_bcoh = @mkCharonEnumSwitchSymBStep_of_bcoh := rfl
private noncomputable example : @mkCharonEnumSwitchSymBStep = @mkCharonEnumSwitchSymBStep := rfl
private noncomputable example : @mkCharonEnumSwitchSymInv = @mkCharonEnumSwitchSymInv := rfl
private noncomputable example : @mkCharonEnumSwitchSymInv_of_funEnumSwitchesNoBorrows = @mkCharonEnumSwitchSymInv_of_funEnumSwitchesNoBorrows := rfl
private noncomputable example : @mkBodySoundLinkInputs_enumSwitchFull = @mkBodySoundLinkInputs_enumSwitchFull := rfl
private noncomputable example : @mkBodySoundLinkInputs_allCopyEnums_enumSwitchFull = @mkBodySoundLinkInputs_allCopyEnums_enumSwitchFull := rfl
private noncomputable example : @mkBodySoundLinkInputs_borrowFreeEnumSwitches = @mkBodySoundLinkInputs_borrowFreeEnumSwitches := rfl
private noncomputable example : @mkBodySoundLinkInputs_allCopyEnums_borrowFreeEnumSwitches = @mkBodySoundLinkInputs_allCopyEnums_borrowFreeEnumSwitches := rfl

end BodySoundEnumSwitchSymBCanaries

end Aeneas.IrisWP
