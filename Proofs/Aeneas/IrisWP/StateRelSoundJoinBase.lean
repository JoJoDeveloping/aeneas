/-
  Phase-2 Base Conservation & Ledger Helpers for Cleanup, Move, & Join State-Relation Soundness
  (`Aeneas.IrisWP.StateRelSoundJoinBase`, Milestone `M56` Part 1a).

  Upstream companion split from `StateRelSoundJoinCore`, importing `Proofs.Aeneas.IrisWP.OwnStateLedger`,
  `Proofs.Aeneas.Sym.SemanticsITreeStmts`, and `Proofs.Aeneas.Sym.StateWF.StateRelWF`, upgraded to
  the full Phase-2 20-conjunct `CharonStateInterpBody` + 9-field `{extPin}` contract:
  - Dead `.borrowShr` ledger deposit (`LocalShrLoanLedger_deposit`, `AbsShrLoanLedger_deposit`,
    `StaticShrLoanReserve_deposit`) and dead `.symB` parking (`ComplSymsTokBag_park_symB`),
  - `LLBCVal.hasNoLoans` extraction (`srj_hasNoLoans_of_ownValLoanFrac`) and `OwnValCtxShape`
    extraction (`srj_ownValCtxShape_of_noBorShr`),
  - Pure `Rat` fraction conservation laws, `AnonValMutPayloads` no-`borrowMut` / split helpers,
  - `BoxDerefPtrCoherence` transport (`eraseAnon` & `.bot` writes), `findLoanShr?` uniqueness,
    `EvalSymVal` / `SymBInnerCoherent` monotonicity, and unified 20-conjunct
    `srj_no_slots_update_withExtPin`.
-/
import Proofs.Aeneas.IrisWP.OwnStateLedger
import Proofs.Aeneas.Sym.SemanticsITreeStmts
import Proofs.Aeneas.Sym.StateWF.StateRelWF

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl TraitRef VariantDecl FieldDecl)
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

attribute [local simp] Rat.zero_add Rat.add_zero

/-! ## Section 1: Dead-Borrow Deposit, `.symB` Parking, `SymValCtx` Focus, & Conservation Helpers -/

section JoinAndConservationHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-! ### 1.1 Dead `.borrowShr ℓ` Deposit & Dead `.symB σ` Parking Combinators -/

private theorem srj_attach_map_eq {α β γ : Type _} (g : γ → β) (xs : List α)
    (tx : ∀ a ∈ xs, γ) (f : α → β) (heq : ∀ a ha, g (tx a ha) = f a) :
    (xs.attach.map fun p => tx p.1 p.2).map g = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, heq x (.head _)]
    exact congrArg (f x :: ·) (by
      simpa only [List.map_map, Function.comp_def] using
        ih (fun z hz => tx z (.tail _ hz)) (fun z hz => heq z (.tail _ hz)))

omit [LLBCBaseGS GF] in
private theorem srj_bigSepL_attach_map {α γ : Type _} (tok : γ → IProp GF) (tok₀ : α → IProp GF)
    (xs : List α) (tx : ∀ a ∈ xs, γ) (hr : ∀ a ha, tok (tx a ha) = tok₀ a) :
    ([∗list] a ∈ xs, tok₀ a) ⊢@{IProp GF} ([∗list] c ∈ xs.attach.map fun p => tx p.1 p.2, tok c) := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hx, Hxs⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    isplitl [Hx]; · rw [hr x (.head _)]; iexact Hx
    · iapply (ih (fun z hz => tx z (.tail _ hz)) (fun z hz => hr z (.tail _ hz))); iexact Hxs

/-- Deposit a dead `.borrowShr` fraction `q_add` back into a `LocalShrLoanLedgerEntry`. -/
private theorem srj_localShrLoanLedgerEntry_deposit
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω Ω' : SymState}
    {F_loc F_loc' : LocalId → BorShrFracMap} {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {complSyms complSyms' : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (q_add : Qp) (hhost' : ∃ h : SymHole, h.read? Ω' = some (.loanShr e.ℓ_root e.snap))
    (hsum' : optQpVal (some (match e.q_ret with | some q => q + q_add | none => q_add)) +
        stateShrFracSumPhys S.ownsSnapFn env.krate Ω' Γ_symB' L F_loc' F_anon' F_abs' e.ℓ_phys complSyms' = 1)
    (hshadow' : RootShrShadowed env.krate S.ownsSnapFn Ω' Γ_symB' L F_loc' F_anon' F_abs' e.ℓ_root e.ℓ_phys complSyms')
    (hsnap' : ∀ v', e.ownSnapRel v' ⊢@{IProp GF} OwnValLoanFrac env L Γ' Γ_symB' S γt e.F_snap e.snap e.τ_snap v') :
    let e' : LocalShrLoanLedgerEntry T GF Eff pc env L Γ' Γ_symB' S γt Ω' F_loc' F_anon' F_abs' complSyms' :=
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy,
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin,
        q_ret := some (match e.q_ret with | some q => q + q_add | none => q_add),
        F_snap := e.F_snap, ownSnapRel := e.ownSnapRel, hosted := hhost', hL := e.hL,
        hS := e.hS, hsum := hsum', hshadow := hshadow', unshareWand := e.unshareWand,
        ownSnapToFrac := hsnap' }
    e.retTok ∗ e.pin.tokOf γt q_add e.ℓ_phys ⊢@{IProp GF} e'.retTok := by
  dsimp only [LocalShrLoanLedgerEntry.retTok]
  cases hqr : e.q_ret with
  | none => iintro ⟨_, Htok⟩; iexact Htok
  | some q =>
    iintro ⟨H1, H2⟩
    iapply ((e.pin.instFractionalTokOf γt e.ℓ_phys).fractional q q_add).2
    iframe H1 H2

/-- List-level dead `.borrowShr ℓ_root` token deposit into `LocalShrLoanLedger`. -/
theorem LocalShrLoanLedger_deposit {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω Ω' : SymState}
    {F_loc F_loc' : LocalId → BorShrFracMap} {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {complSyms complSyms' : List SymId}
    (l : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    {ℓ_target : LLBC.Loan} (q_add : Qp) (pin₀ : ShrLoanPinEntry T GF Eff pc) (ℓ_phys₀ : LLBC.Loan)
    (htgt : ∃ e₀ ∈ l.entries, e₀.ℓ_root = ℓ_target ∧ e₀.pin = pin₀ ∧ e₀.ℓ_phys = ℓ_phys₀)
    (hcov : ∀ ℓ_r, SymHoleHostedLoanShr Ω' ℓ_r → SymHoleHostedLoanShr Ω ℓ_r)
    (hhost : ∀ e ∈ l.entries, ∃ h : SymHole, h.read? Ω' = some (.loanShr e.ℓ_root e.snap))
    (hsum_tgt : ∀ e ∈ l.entries, e.ℓ_root = ℓ_target →
      optQpVal (some (match e.q_ret with | some q => q + q_add | none => q_add)) +
        stateShrFracSumPhys S.ownsSnapFn env.krate Ω' Γ_symB' L F_loc' F_anon' F_abs' e.ℓ_phys complSyms' = 1)
    (hsum_ne : ∀ e ∈ l.entries, e.ℓ_root ≠ ℓ_target →
      stateShrFracSumPhys S.ownsSnapFn env.krate Ω' Γ_symB' L F_loc' F_anon' F_abs' e.ℓ_phys complSyms' =
      stateShrFracSumPhys S.ownsSnapFn env.krate Ω Γ_symB L F_loc F_anon F_abs e.ℓ_phys complSyms)
    (hsh : ∀ e ∈ l.entries, RootShrShadowed env.krate S.ownsSnapFn Ω' Γ_symB' L F_loc' F_anon' F_abs' e.ℓ_root e.ℓ_phys complSyms')
    (hΓB_snap : ∀ e ∈ l.entries, ∀ σ, e.snap.containsSymB σ = true → Γ_symB'.get? σ = Γ_symB.get? σ) :
    l.inv ∗ pin₀.tokOf γt q_add ℓ_phys₀ ⊢@{IProp GF}
      ∃ l' : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB' S γt Ω' F_loc' F_anon' F_abs' complSyms',
        ⌜l'.entries.map (·.snap) = l.entries.map (·.snap)⌝ ∗ l'.inv := by
  obtain ⟨e₀, hmem₀, rfl, rfl, rfl⟩ := htgt
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem₀
  have hnd_all := l.nodupRoot; rw [hsplit, List.map_append, List.map_cons] at hnd_all
  have hnd_rem := List.nodup_cons.mp ((List.perm_middle (a := e₀.ℓ_root)).nodup_iff.mp hnd_all)
  have hne_rem : ∀ x ∈ pre ++ post, x.ℓ_root ≠ e₀.ℓ_root := fun x hx heq =>
    hnd_rem.1 (by rw [← heq, ← List.map_append]; exact List.mem_map_of_mem hx)
  let trRest : ∀ e ∈ pre ++ post, LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB' S γt Ω' F_loc' F_anon' F_abs' complSyms' := fun e he =>
    have hm : e ∈ l.entries := by
      rw [hsplit]; exact List.mem_append.mp he |>.elim (List.mem_append_left _) (List.mem_append_right _ ∘ .tail _)
    { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy,
      place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret,
      F_snap := e.F_snap, ownSnapRel := e.ownSnapRel, hosted := hhost e hm, hL := e.hL, hS := e.hS,
      hsum := by rw [hsum_ne e hm (hne_rem e he)]; exact e.hsum,
      hshadow := hsh e hm, unshareWand := e.unshareWand,
      ownSnapToFrac := fun v' => (e.ownSnapToFrac v').trans
        (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl) (hΓB_snap e hm)
          (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
          (fun _ _ => rfl) (fun _ _ => rfl)).2 }
  let e₀' : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB' S γt Ω' F_loc' F_anon' F_abs' complSyms' :=
    { ℓ_root := e₀.ℓ_root, snap := e₀.snap, τ_snap := e₀.τ_snap, polyTy := e₀.polyTy,
      place := e₀.place, ℓ_phys := e₀.ℓ_phys, pin := e₀.pin,
      q_ret := some (match e₀.q_ret with | some q => q + q_add | none => q_add),
      F_snap := e₀.F_snap, ownSnapRel := e₀.ownSnapRel, hosted := hhost e₀ hmem₀,
      hL := e₀.hL, hS := e₀.hS, hsum := hsum_tgt e₀ hmem₀ rfl,
      hshadow := hsh e₀ hmem₀, unshareWand := e₀.unshareWand,
      ownSnapToFrac := fun v' => (e₀.ownSnapToFrac v').trans
        (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl) (hΓB_snap e₀ hmem₀)
          (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
          (fun _ _ => rfl) (fun _ _ => rfl)).2 }
  let pre' := pre.attach.map fun p => trRest p.1 (List.mem_append_left _ p.2)
  let post' := post.attach.map fun p => trRest p.1 (List.mem_append_right _ p.2)
  let l' : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB' S γt Ω' F_loc' F_anon' F_abs' complSyms' :=
    { entries := pre' ++ e₀' :: post'
      nodupRoot := by
        dsimp only [pre', post', e₀']
        rw [List.map_append, List.map_cons,
          srj_attach_map_eq (·.ℓ_root) pre (fun a ha => trRest a (List.mem_append_left _ ha)) (·.ℓ_root) (fun _ _ => rfl),
          srj_attach_map_eq (·.ℓ_root) post (fun a ha => trRest a (List.mem_append_right _ ha)) (·.ℓ_root) (fun _ _ => rfl)]
        exact hnd_all
      covers := fun ℓ_r hr => by
        obtain ⟨e, he, rfl⟩ := l.covers ℓ_r (hcov ℓ_r hr)
        rw [hsplit, List.mem_append, List.mem_cons] at he
        rcases he with hp | rfl | hq
        · exact ⟨trRest e (List.mem_append_left _ hp), List.mem_append_left _ (List.mem_map.mpr ⟨⟨e, hp⟩, List.mem_attach _ _, rfl⟩), rfl⟩
        · exact ⟨e₀', List.mem_append_right _ (.head _), rfl⟩
        · exact ⟨trRest e (List.mem_append_right _ hq), List.mem_append_right _ (.tail _ (List.mem_map.mpr ⟨⟨e, hq⟩, List.mem_attach _ _, rfl⟩)), rfl⟩ }
  iintro ⟨Hinv, Htok⟩; irevert Hinv; unfold LocalShrLoanLedger.inv; rw [hsplit]; iintro Hinv
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hinv with ⟨Hpre, Hcons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hcons with ⟨He0, Hpost⟩
  ihave He0' := (srj_localShrLoanLedgerEntry_deposit e₀ q_add (hhost e₀ hmem₀) (hsum_tgt e₀ hmem₀ rfl) (hsh e₀ hmem₀)
    (fun v' => (e₀.ownSnapToFrac v').trans
      (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl) (hΓB_snap e₀ hmem₀)
        (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
        (fun _ _ => rfl) (fun _ _ => rfl)).2))
    $$ [He0 Htok]; · iframe He0 Htok
  iexists l'; isplitr
  · ipureintro
    dsimp only [l', pre', post', e₀']
    rw [List.map_append, List.map_cons, List.map_append, List.map_cons,
      srj_attach_map_eq (·.snap) pre (fun a ha => trRest a (List.mem_append_left _ ha)) (·.snap) (fun _ _ => rfl),
      srj_attach_map_eq (·.snap) post (fun a ha => trRest a (List.mem_append_right _ ha)) (·.snap) (fun _ _ => rfl)]
  dsimp only [LocalShrLoanLedger.inv, l', pre', post']
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
  isplitl [Hpre]
  · iapply (srj_bigSepL_attach_map LocalShrLoanLedgerEntry.retTok LocalShrLoanLedgerEntry.retTok pre
      (fun a ha => trRest a (List.mem_append_left _ ha)) (fun _ _ => rfl))
    iexact Hpre
  iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
  isplitl [He0']; · iexact He0'
  iapply (srj_bigSepL_attach_map LocalShrLoanLedgerEntry.retTok LocalShrLoanLedgerEntry.retTok post
    (fun a ha => trRest a (List.mem_append_right _ ha)) (fun _ _ => rfl))
  iexact Hpost

/-- List-level dead `.borrowShr ℓ_target` token deposit into Phase-2 `AbsShrLoanLedger`. -/
theorem AbsShrLoanLedger_deposit {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB Γ_symB' : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)} {complSyms complSyms' : List SymId}
    {cancelledSym cancelledSym' : LLBC.Loan → Rat}
    (l : AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)
    {ℓ_target : LLBC.Loan} (q_add : Qp) (pin₀ : ShrLoanPinEntry T GF Eff pc) (ℓ_phys₀ : LLBC.Loan)
    (htgt : ∃ e₀ ∈ l.entries, e₀.ℓ_root = ℓ_target ∧ e₀.pin = pin₀ ∧ e₀.ℓ_phys = ℓ_phys₀)
    (hcov : ∀ ℓ_r, AbsHostedLoanShr Ω' ℓ_r → AbsHostedLoanShr Ω ℓ_r)
    (hhost : ∀ e ∈ l.entries, ∃ A ∈ Ω'.abs, A.id = e.aid ∧ ∃ snap : SymVal, .loanShr e.ℓ_root snap ∈ A.entries)
    (hqt : ∀ e ∈ l.entries, ∀ A ∈ Ω'.abs, A.id = e.aid → A.canEnd = true →
      ∀ q, shrReqsLookup (shrReqs' e.aid) e.ℓ_root = some q → q = e.q_tot)
    (hsum_tgt : ∀ e ∈ l.entries, e.ℓ_root = ℓ_target →
      optQpVal (some (match e.q_ret with | some q => q + q_add | none => q_add)) +
        stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω' Γ_symB' F_loc' F_anon' F_abs' e.ℓ_root complSyms' +
        cancelledSym' e.ℓ_root = e.q_tot.val)
    (hsum_ne : ∀ e ∈ l.entries, e.ℓ_root ≠ ℓ_target →
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω' Γ_symB' F_loc' F_anon' F_abs' e.ℓ_root complSyms' +
        cancelledSym' e.ℓ_root =
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω Γ_symB F_loc F_anon F_abs e.ℓ_root complSyms +
        cancelledSym e.ℓ_root) :
    l.inv ∗ pin₀.tokOf γt q_add ℓ_phys₀ ⊢@{IProp GF}
      ∃ l' : AbsShrLoanLedger T GF Eff pc env L Γ_symB' S γt Ω' F_loc' F_anon' F_abs' shrReqs' complSyms' cancelledSym',
        l'.inv := by
  obtain ⟨e₀, hmem₀, rfl, rfl, rfl⟩ := htgt
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem₀
  have hnd_all := l.nodupRoot; rw [hsplit, List.map_append, List.map_cons] at hnd_all
  have hnd_rem := List.nodup_cons.mp ((List.perm_middle (a := e₀.ℓ_root)).nodup_iff.mp hnd_all)
  have hne_rem : ∀ x ∈ pre ++ post, x.ℓ_root ≠ e₀.ℓ_root := fun x hx heq =>
    hnd_rem.1 (by rw [← heq, ← List.map_append]; exact List.mem_map_of_mem hx)
  let trRest : ∀ e ∈ pre ++ post,
      AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB' S γt Ω' F_loc' F_anon' F_abs' shrReqs' complSyms' cancelledSym' := fun e he =>
    have hm : e ∈ l.entries := by
      rw [hsplit]; exact List.mem_append.mp he |>.elim (List.mem_append_left _) (List.mem_append_right _ ∘ .tail _)
    { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, q_tot := e.q_tot,
      hosted := hhost e hm, hL := e.hL, hS := e.hS, hq_tot := hqt e hm, hscaledQtot := e.hscaledQtot,
      hsum := by rw [Rat.add_assoc, hsum_ne e hm (hne_rem e he), ← Rat.add_assoc]; exact e.hsum }
  let e₀' : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB' S γt Ω' F_loc' F_anon' F_abs' shrReqs' complSyms' cancelledSym' :=
    { aid := e₀.aid, ℓ_root := e₀.ℓ_root, ℓ_phys := e₀.ℓ_phys, pin := e₀.pin,
      q_ret := some (match e₀.q_ret with | some q => q + q_add | none => q_add), q_tot := e₀.q_tot,
      hosted := hhost e₀ hmem₀, hL := e₀.hL, hS := e₀.hS, hq_tot := hqt e₀ hmem₀,
      hscaledQtot := e₀.hscaledQtot, hsum := hsum_tgt e₀ hmem₀ rfl }
  let pre' := pre.attach.map fun p => trRest p.1 (List.mem_append_left _ p.2)
  let post' := post.attach.map fun p => trRest p.1 (List.mem_append_right _ p.2)
  let l' : AbsShrLoanLedger T GF Eff pc env L Γ_symB' S γt Ω' F_loc' F_anon' F_abs' shrReqs' complSyms' cancelledSym' :=
    { entries := pre' ++ e₀' :: post'
      nodupRoot := by
        dsimp only [pre', post', e₀']
        rw [List.map_append, List.map_cons,
          srj_attach_map_eq (·.ℓ_root) pre (fun a ha => trRest a (List.mem_append_left _ ha)) (·.ℓ_root) (fun _ _ => rfl),
          srj_attach_map_eq (·.ℓ_root) post (fun a ha => trRest a (List.mem_append_right _ ha)) (·.ℓ_root) (fun _ _ => rfl)]
        exact hnd_all
      covers := fun ℓ_r hr => by
        obtain ⟨e, he, rfl⟩ := l.covers ℓ_r (hcov ℓ_r hr)
        rw [hsplit, List.mem_append, List.mem_cons] at he
        rcases he with hp | rfl | hq
        · exact ⟨trRest e (List.mem_append_left _ hp), List.mem_append_left _ (List.mem_map.mpr ⟨⟨e, hp⟩, List.mem_attach _ _, rfl⟩), rfl⟩
        · exact ⟨e₀', List.mem_append_right _ (.head _), rfl⟩
        · exact ⟨trRest e (List.mem_append_right _ hq), List.mem_append_right _ (.tail _ (List.mem_map.mpr ⟨⟨e, hq⟩, List.mem_attach _ _, rfl⟩)), rfl⟩ }
  iintro ⟨Hinv, Htok⟩; irevert Hinv; unfold AbsShrLoanLedger.inv; rw [hsplit]; iintro Hinv
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hinv with ⟨Hpre, Hcons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hcons with ⟨He0, Hpost⟩
  ihave He0' : e₀'.retTok $$ [He0 Htok]
  · irevert He0 Htok
    dsimp only [AbsShrLoanLedgerEntry.retTok, e₀']
    cases e₀.q_ret with
    | none => iintro _ Htok; iexact Htok
    | some q =>
      iintro H1 H2
      iapply ((e₀.pin.instFractionalTokOf γt e₀.ℓ_phys).fractional q q_add).2
      iframe H1 H2
  iexists l'; dsimp only [AbsShrLoanLedger.inv, l', pre', post']
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
  isplitl [Hpre]
  · iapply (srj_bigSepL_attach_map AbsShrLoanLedgerEntry.retTok AbsShrLoanLedgerEntry.retTok pre
      (fun a ha => trRest a (List.mem_append_left _ ha)) (fun _ _ => rfl))
    iexact Hpre
  iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
  isplitl [He0']; · iexact He0'
  iapply (srj_bigSepL_attach_map AbsShrLoanLedgerEntry.retTok AbsShrLoanLedgerEntry.retTok post
    (fun a ha => trRest a (List.mem_append_right _ ha)) (fun _ _ => rfl))
  iexact Hpost

/-- Deposit a dead fractional `'static` token back into a `StaticShrLoanReserveEntry` and `StaticShrLoanReserve`. -/
theorem StaticShrLoanReserveEntry.deposit {sglob : StaticGlobalEnv T GF Eff pc}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {ℓ : LLBC.Loan} {symTy : SymTy}
    {eg : StaticGlobalEntry T GF Eff pc} (hmem : eg ∈ sglob.entries) (hloan : eg.staticLoan = ℓ)
    (hsym : eg.symTy = symTy) (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_res q_add : Qp)
    (hpin : S.Pins ℓ eg.H eg.hiVal w_pin u_pin) :
    let e₀ : StaticShrLoanReserveEntry T GF Eff pc sglob S γt ℓ symTy := .pinned eg hmem hloan hsym w_pin u_pin q_res hpin
    let e₁ : StaticShrLoanReserveEntry T GF Eff pc sglob S γt ℓ symTy := .pinned eg hmem hloan hsym w_pin u_pin (q_res + q_add) hpin
    e₀.resTok ∗ hiLoanShrTok eg.H γt q_add ℓ eg.hiVal w_pin u_pin ⊢@{IProp GF} e₁.resTok := by
  dsimp only [StaticShrLoanReserveEntry.resTok]; iintro ⟨H1, H2⟩
  iapply (hiLoanShrTok_split eg.H γt q_res q_add ℓ eg.hiVal w_pin u_pin).2; iframe H1 H2

theorem StaticShrLoanReserve_deposit {sglob : StaticGlobalEnv T GF Eff pc}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {Ω : SymState}
    (res : StaticShrLoanReserve T GF Eff pc sglob S L γt Ω) {ℓ : LLBC.Loan} {symTy : SymTy}
    (hstat : Ω.getStaticLoan? ℓ = some symTy) {eg : StaticGlobalEntry T GF Eff pc}
    {w_pin : eg.H.ShrWit} {u_pin : LLBCVal} (q_add : Qp)
    (hpin : S.Pins ℓ eg.H eg.hiVal w_pin u_pin) (_hloan : eg.staticLoan = ℓ) :
    res.inv ∗ hiLoanShrTok eg.H γt q_add ℓ eg.hiVal w_pin u_pin ⊢@{IProp GF}
      ∃ res' : StaticShrLoanReserve T GF Eff pc sglob S L γt Ω, res'.inv := by
  obtain ⟨x, hmem, hx⟩ := res.covers ℓ symTy hstat; obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  rcases x with ⟨⟨ℓ₀, τ₀⟩, entry⟩; dsimp only at hx; cases hx; cases entry with
  | unmaterialized _ _ _ _ hunpin => rw [ShrLoanPin.Pins] at hpin; rw [hpin] at hunpin; cases hunpin
  | pinned eg₀ hmem₀ hloan₀ hsym₀ w₀ u₀ q_res hpin₀ =>
    have htok_eq : hiLoanShrTok eg.H γt q_add ℓ eg.hiVal w_pin u_pin =
        hiLoanShrTok eg₀.H γt q_add ℓ eg₀.hiVal w₀ u₀ :=
      congrArg (fun p : ShrLoanPinEntry T GF Eff pc => p.tokOf γt q_add ℓ)
        (Option.some.inj (hpin.symm.trans hpin₀))
    let x' : Σ p : LLBC.Loan × SymTy, StaticShrLoanReserveEntry T GF Eff pc sglob S γt p.1 p.2 :=
      ⟨(ℓ, symTy), .pinned eg₀ hmem₀ hloan₀ hsym₀ w₀ u₀ (q_res + q_add) hpin₀⟩
    let res' : StaticShrLoanReserve T GF Eff pc sglob S L γt Ω :=
      { entries := pre ++ x' :: post
        nodupLoans := by simpa [hsplit, x'] using res.nodupLoans
        staticL := fun y hy => by
          rw [List.mem_append, List.mem_cons] at hy
          rcases hy with hp | rfl | hq
          · exact res.staticL y (by rw [hsplit]; exact List.mem_append_left _ hp)
          · exact res.staticL ⟨(ℓ, symTy), .pinned eg₀ hmem₀ hloan₀ hsym₀ w₀ u₀ q_res hpin₀⟩
              (by rw [hsplit]; exact List.mem_append_right _ (.head _))
          · exact res.staticL y (by rw [hsplit]; exact List.mem_append_right _ (.tail _ hq))
        inView := fun y hy => by
          rw [List.mem_append, List.mem_cons] at hy
          rcases hy with hp | rfl | hq
          · exact res.inView y (by rw [hsplit]; exact List.mem_append_left _ hp)
          · exact res.inView ⟨(ℓ, symTy), .pinned eg₀ hmem₀ hloan₀ hsym₀ w₀ u₀ q_res hpin₀⟩
              (by rw [hsplit]; exact List.mem_append_right _ (.head _))
          · exact res.inView y (by rw [hsplit]; exact List.mem_append_right _ (.tail _ hq))
        covers := fun ℓ' τ' hs' => by
          obtain ⟨y, hym, hy⟩ := res.covers ℓ' τ' hs'
          rw [hsplit, List.mem_append, List.mem_cons] at hym
          rcases hym with hp | rfl | hq
          · exact ⟨y, List.mem_append_left _ hp, hy⟩
          · exact ⟨x', List.mem_append_right _ (.head _), hy⟩
          · exact ⟨y, List.mem_append_right _ (.tail _ hq), hy⟩ }
    rw [htok_eq]
    iintro ⟨Hinv, Htok⟩; irevert Hinv; unfold StaticShrLoanReserve.inv; rw [hsplit]; iintro Hinv
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hinv with ⟨Hpre, Hcons⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hcons with ⟨Hx, Hpost⟩
    ihave Hx' := (StaticShrLoanReserveEntry.deposit hmem₀ hloan₀ hsym₀ w₀ u₀ q_res q_add hpin₀) $$ [Hx Htok]
    · iframe Hx Htok
    iexists res'; dsimp only [StaticShrLoanReserve.inv, res', x']
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2; isplitl [Hpre]; · iexact Hpre
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2; iframe Hx' Hpost

/-- Park a dead `.symB σ τ` value into `σ :: complSyms` inside `ComplSymsTokBag`. -/
theorem ComplSymsTokBag_park_symB (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (complSyms : List SymId) (σ : SymId) (τ : SymTy) (v_llbc : LLBCVal) {e : SymBValEntry}
    (hget : Γ_symB.get? σ = some e) (horig : e.origTy = τ) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ τ) τ v_llbc ∗
      ComplSymsTokBag env.krate L Γ_symB S γt complSyms ⊢@{IProp GF}
      ComplSymsTokBag env.krate L Γ_symB S γt (σ :: complSyms) := by
  iintro ⟨Hfrac, Hcomp⟩; iapply (ComplSymsTokBag_cons env.krate L Γ_symB S γt σ complSyms).2
  isplitr [Hcomp]
  · unfold ComplSymTokEntry; rw [hget]; dsimp only
    icases (OwnValLoanFrac_symB_of_get?_iff env L Γ Γ_symB S γt F σ τ τ v_llbc hget).1 $$ Hfrac with ⟨Hval, Hinner⟩
    isplitl [Hval]
    · rw [horig]; iapply (ownValLoanFracCore_to_typedValShrTokBag env L Γ Γ_symB S γt false [.erased]); iexact Hval
    · iapply (OwnSymBInner_to_symBInnerTokBag env L Γ Γ_symB S γt [.erased] e); iexact Hinner
  · iexact Hcomp

/-! ### 1.2 `LLBCVal.hasNoLoans` Extraction & No-Borrow/No-Shr `OwnValCtxShape` -/

private theorem srj_hasNoLoans_list_of_all {fs : List SymVal}
    (h : (fs.attach.any fun ⟨f, _⟩ => f.hasLoans) = false) :
    ∀ f ∈ fs, f.hasNoLoans = true := by
  rw [List.any_eq_false] at h; intro f hf
  simp only [SymVal.hasNoLoans, Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩) ht

private theorem srj_hasNoIgn_list_of_all {fs : List SymVal}
    (h : (fs.attach.any fun ⟨f, _⟩ => f.hasIgnored) = false) :
    ∀ f ∈ fs, f.hasIgnored = false := by
  rw [List.any_eq_false] at h; intro f hf
  exact Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩) ht

theorem srj_hasIgnored_false_of_canMove {v : SymVal} (h : v.canMove = true) :
    v.hasIgnored = false := by
  induction v using SymVal.ind with
  | ignored _ | loanShr _ _ _ => simp [SymVal.canMove] at h
  | box _ ih | borrowMut _ _ ih =>
    simp only [SymVal.canMove] at h; simpa [SymVal.hasIgnored] using ih h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.canMove, List.all_eq_true, List.mem_attach, true_implies] at h
    simp only [SymVal.hasIgnored, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨f, hf⟩; exact ih f hf (h ⟨f, hf⟩)
  | _ => simp [SymVal.hasIgnored]

theorem srj_hasIgnored_false_of_valWF {allowRes : Bool} {v : SymVal}
    (hwf : ValWF krate false v allowRes) : v.hasIgnored = false := by
  induction v using SymVal.ind with
  | ignored _ => simp at hwf
  | box _ ih | borrowMut _ _ ih =>
    simp only [ValWF.box_iff, ValWF.borrowMut_iff] at hwf; simpa [SymVal.hasIgnored] using ih hwf
  | loanShr _ _ ih =>
    simp only [ValWF.loanShr_iff] at hwf; simpa [SymVal.hasIgnored] using ih hwf.2
  | tuple fs ih | array _ fs ih | slice _ fs ih =>
    simp only [ValWF.tuple_iff, ValWF.array_iff, ValWF.slice_iff] at hwf
    simp only [SymVal.hasIgnored, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨f, hf⟩; exact ih f hf (hwf f hf)
  | variant _ _ _ fs ih =>
    simp only [ValWF.variant_iff] at hwf
    simp only [SymVal.hasIgnored, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨f, hf⟩; exact ih f hf (hwf.2 f hf)
  | _ => simp [SymVal.hasIgnored]

private theorem srj_ownRel_hasNoLoans_true {H : HiTyRel T GF Eff pc}
    {γt : LLBCThreadId} {a : H.HiTy} {v : LLBCVal} :
    H.ownRel γt a v ⊢@{IProp GF} ⌜v.hasNoLoans = true⌝ := by
  iintro Hown; icases H.ownRel_wf γt a v $$ Hown with %hwf; ipureintro; exact hwf.2.1

mutual
  private theorem srj_hasNoLoans_of_core (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (allowSymB : Bool) (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        v_sym.hasNoLoans = true → v_sym.hasIgnored = false →
        ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F v_sym τ v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝
    | _, _, .bot _, _, _, _, _ => by
      rw [ownValLoanFracCore.eq_def]; iintro %hb; subst hb; ipureintro; rfl
    | _, _, .ignored _, _, _, _, hign => by simp [SymVal.hasIgnored] at hign
    | _, _, .loanMut _ _, _, _, h, _ | _, _, .loanShr _ _, _, _, h, _ => by
      simp [SymVal.hasNoLoans, SymVal.hasLoans] at h
    | _, _, .sym σ _, τ, v_llbc, _, _ => by
      rw [ownValLoanFracCore.eq_def]; dsimp only
      cases env.resolve? τ with
      | none => dsimp only; iintro %hf; cases hf
      | some _ => dsimp only; iintro ⟨%_, _, Hown⟩; iapply srj_ownRel_hasNoLoans_true; iexact Hown
    | allowSymB, _, .symB σ _, τ, v_llbc, _, _ => by
      rw [ownValLoanFracCore.eq_def]; dsimp only
      cases allowSymB with
      | false => simp only [Bool.false_eq_true, ↓reduceDIte]; iintro %hf; cases hf
      | true =>
        simp only [↓reduceDIte]
        cases hget : Γ_symB.get? σ with
        | none => dsimp only; iintro %hf; cases hf
        | some e =>
          dsimp only; iintro ⟨Hv, _⟩
          iapply (srj_hasNoLoans_of_core env L Γ Γ_symB S γt false e.fracMap e.valSym τ v_llbc
            (by simp [SymVal.hasNoLoans, e.noLoans])
            (srj_hasIgnored_false_of_canMove e.canMove)) $$ Hv
    | allowSymB, F, .bool b, τ, v_llbc, _, _ => by
      cases τ with
      | pattern base _ =>
        rw [ownValLoanFracCore.eq_def]
        exact srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB F (.bool b) base v_llbc
          (by simp [SymVal.hasNoLoans, SymVal.hasLoans]) (by simp [SymVal.hasIgnored])
      | scalar s =>
        cases s with
        | Bool => rw [ownValLoanFracCore.eq_def]; iintro %h; subst h; ipureintro; rfl
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .int it n, τ, v_llbc, _, _ => by
      cases τ with
      | pattern base _ =>
        rw [ownValLoanFracCore.eq_def]
        exact srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB F (.int it n) base v_llbc
          (by simp [SymVal.hasNoLoans, SymVal.hasLoans]) (by simp [SymVal.hasIgnored])
      | scalar s =>
        cases s with
        | Integer _ => rw [ownValLoanFracCore.eq_def]; iintro %⟨_, h⟩; subst h; ipureintro; rfl
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .char c, τ, v_llbc, _, _ => by
      cases τ with
      | pattern base _ =>
        rw [ownValLoanFracCore.eq_def]
        exact srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB F (.char c) base v_llbc
          (by simp [SymVal.hasNoLoans, SymVal.hasLoans]) (by simp [SymVal.hasIgnored])
      | scalar s =>
        cases s with
        | Char => rw [ownValLoanFracCore.eq_def]; iintro %h; subst h; ipureintro; rfl
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .fnDef fp, τ, v_llbc, _, _ => by
      cases τ with
      | pattern base _ =>
        rw [ownValLoanFracCore.eq_def]
        exact srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB F (.fnDef fp) base v_llbc
          (by simp [SymVal.hasNoLoans, SymVal.hasLoans]) (by simp [SymVal.hasIgnored])
      | fnDef _ _ => rw [ownValLoanFracCore.eq_def]; iintro %h; subst h; ipureintro; rfl
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .boxDerefPtr bp it, τ, v_llbc, _, _ => by
      cases τ with
      | pattern base _ =>
        rw [ownValLoanFracCore.eq_def]
        exact srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB F (.boxDerefPtr bp it) base v_llbc
          (by simp [SymVal.hasNoLoans, SymVal.hasLoans]) (by simp [SymVal.hasIgnored])
      | rawPtr _ _ => rw [ownValLoanFracCore.eq_def]; iintro ⟨%_, %⟨h, _⟩⟩; subst h; ipureintro; rfl
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .borrowShr ℓ tb, τ, v_llbc, _, _ => by
      cases τ with
      | pattern base _ =>
        rw [ownValLoanFracCore.eq_def]
        exact srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB F (.borrowShr ℓ tb) base v_llbc
          (by simp [SymVal.hasNoLoans, SymVal.hasLoans]) (by simp [SymVal.hasIgnored])
      | ref _ innerTy rk =>
        cases rk with
        | Mut => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | Shared =>
          rw [ownValLoanFracCore.eq_def]; dsimp only
          cases S.get? (L ℓ) with
          | none => dsimp only; iintro %hf; cases hf
          | some _ =>
            cases isUnsizedTarget env innerTy
            · simp only [Bool.false_eq_true, ↓reduceIte]; iintro ⟨%_, %⟨hv, _⟩, _⟩; subst hv; ipureintro; rfl
            · simp only [↓reduceIte]; iintro ⟨%_, %_, %⟨hv, _⟩, _⟩; subst hv; ipureintro; rfl
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .borrowRes ℓ tb, τ, v_llbc, _, _ => by
      cases τ with
      | pattern base _ =>
        rw [ownValLoanFracCore.eq_def]
        exact srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB F (.borrowRes ℓ tb) base v_llbc
          (by simp [SymVal.hasNoLoans, SymVal.hasLoans]) (by simp [SymVal.hasIgnored])
      | ref _ innerTy rk =>
        cases rk with
        | Shared => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | Mut =>
          rw [ownValLoanFracCore.eq_def]; dsimp only
          cases S.get? (L ℓ) with
          | none => dsimp only; iintro %hf; cases hf
          | some _ =>
            cases isUnsizedTarget env innerTy
            · simp only [Bool.false_eq_true, ↓reduceIte]; iintro ⟨%_, %⟨hv, _⟩, _⟩; subst hv; ipureintro; rfl
            · simp only [↓reduceIte]; iintro ⟨%_, %_, %⟨hv, _⟩, _⟩; subst hv; ipureintro; rfl
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .borrowFake tb, τ, v_llbc, _, _ => by
      cases τ with
      | pattern base _ =>
        rw [ownValLoanFracCore.eq_def]
        exact srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB F (.borrowFake tb) base v_llbc
          (by simp [SymVal.hasNoLoans, SymVal.hasLoans]) (by simp [SymVal.hasIgnored])
      | ref _ _ _ => rw [ownValLoanFracCore.eq_def]; iintro ⟨%_, %_, %hv, _⟩; subst hv; ipureintro; rfl
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .box inner, τ, v_llbc, hno, hign => by
      have hno' : inner.hasNoLoans = true := by simpa [SymVal.hasNoLoans, SymVal.hasLoans] using hno
      have hign' : inner.hasIgnored = false := by simpa [SymVal.hasIgnored] using hign
      cases τ with
      | pattern base _ =>
        rw [ownValLoanFracCore.eq_def]
        exact srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB F (.box inner) base v_llbc hno hign
      | box innerTy =>
        rw [ownValLoanFracCore.eq_def]
        cases v_llbc with
        | box _ inner_v =>
          exact (srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB F.atInner inner innerTy inner_v hno' hign').trans
            (by iintro %hn; ipureintro; simpa [LLBCVal.hasNoLoans_box] using hn)
        | _ => iintro %hf; cases hf
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .borrowMut ℓ inner, τ, v_llbc, hno, hign => by
      have hno' : inner.hasNoLoans = true := by simpa [SymVal.hasNoLoans, SymVal.hasLoans] using hno
      have hign' : inner.hasIgnored = false := by simpa [SymVal.hasIgnored] using hign
      cases τ with
      | pattern base _ =>
        rw [ownValLoanFracCore.eq_def]
        exact srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB F (.borrowMut ℓ inner) base v_llbc hno hign
      | ref _ innerTy rk =>
        cases rk with
        | Shared => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | Mut =>
          rw [ownValLoanFracCore.eq_def]; dsimp only
          cases isUnsizedTarget env innerTy
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases v_llbc with
            | borrowMut _ v_in =>
              iintro ⟨_, Hin⟩; icases srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB F.atInner inner innerTy v_in hno' hign' $$ Hin with %hn
              ipureintro; simpa [LLBCVal.hasNoLoans_borrowMut] using hn
            | borrowRes _ => iintro _; ipureintro; rfl
            | _ => iintro %hf; cases hf
          · simp only [↓reduceIte]
            cases env.resolveSem? innerTy with
            | none => dsimp only; iintro %hf; cases hf
            | some _ => dsimp only; iintro ⟨%_, %_, %_, %hv, _⟩; subst hv; ipureintro; rfl
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .tuple fs, τ, v_llbc, hno, hign => by
      have hm := srj_hasNoLoans_list_of_all (by simpa [SymVal.hasNoLoans, SymVal.hasLoans] using hno)
      have hi := srj_hasNoIgn_list_of_all (by simpa [SymVal.hasIgnored] using hign)
      cases τ with
      | pattern base _ =>
        rw [ownValLoanFracCore.eq_def]
        exact srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB F (.tuple fs) base v_llbc hno hign
      | tuple τs =>
        rw [ownValLoanFracCore.eq_def]; cases v_llbc with
        | tuple vs =>
          dsimp only; split
          · exact (srj_hasNoLoans_list_of_core env L Γ Γ_symB S γt allowSymB F 0 fs τs vs hm hi).trans
              (by iintro %ha; ipureintro; simpa [LLBCVal.hasNoLoans_tuple] using ha)
          · iintro %hf; cases hf
        | _ => iintro %hf; cases hf
      | adt id rs ts cs trs =>
        rw [ownValLoanFracCore.eq_def]; cases v_llbc with
        | tuple vs =>
          dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with
          | none => iintro %hf; cases hf
          | some fTys =>
            dsimp only; split
            · exact (srj_hasNoLoans_list_of_core env L Γ Γ_symB S γt allowSymB F 0 fs fTys vs hm hi).trans
                (by iintro %ha; ipureintro; simpa [LLBCVal.hasNoLoans_tuple] using ha)
            · iintro %hf; cases hf
        | _ => iintro %hf; cases hf
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .variant tid vid disc fs, τ, v_llbc, hno, hign => by
      have hm := srj_hasNoLoans_list_of_all (by simpa [SymVal.hasNoLoans, SymVal.hasLoans] using hno)
      have hi := srj_hasNoIgn_list_of_all (by simpa [SymVal.hasIgnored] using hign)
      cases τ with
      | pattern base _ =>
        rw [ownValLoanFracCore.eq_def]
        exact srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB F (.variant tid vid disc fs) base v_llbc hno hign
      | adt _ rs ts cs trs =>
        rw [ownValLoanFracCore.eq_def]; cases v_llbc with
        | variant _ vs =>
          dsimp only; split
          · cases enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
            | none => iintro %hf; cases hf
            | some vTys =>
              dsimp only; split
              · exact (srj_hasNoLoans_list_of_core env L Γ Γ_symB S γt allowSymB F 0 fs vTys vs hm hi).trans
                  (by iintro %ha; ipureintro; simpa [LLBCVal.hasNoLoans_variant] using ha)
              · iintro %hf; cases hf
          · iintro %hf; cases hf
        | _ => iintro %hf; cases hf
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .array et es, τ, v_llbc, hno, hign => by
      have hm := srj_hasNoLoans_list_of_all (by simpa [SymVal.hasNoLoans, SymVal.hasLoans] using hno)
      have hi := srj_hasNoIgn_list_of_all (by simpa [SymVal.hasIgnored] using hign)
      cases τ with
      | pattern base _ =>
        rw [ownValLoanFracCore.eq_def]
        exact srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB F (.array et es) base v_llbc hno hign
      | array _ _ =>
        rw [ownValLoanFracCore.eq_def]; cases v_llbc with
        | array vs =>
          dsimp only; split
          · exact (srj_hasNoLoans_list_of_core env L Γ Γ_symB S γt allowSymB F 0 es _ vs hm hi).trans
              (by iintro %ha; ipureintro; simpa [LLBCVal.hasNoLoans_array] using ha)
          · iintro %hf; cases hf
        | _ => iintro %hf; cases hf
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, .slice et es, τ, v_llbc, hno, hign => by
      have hm := srj_hasNoLoans_list_of_all (by simpa [SymVal.hasNoLoans, SymVal.hasLoans] using hno)
      have hi := srj_hasNoIgn_list_of_all (by simpa [SymVal.hasIgnored] using hign)
      cases τ with
      | pattern base _ =>
        rw [ownValLoanFracCore.eq_def]
        exact srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB F (.slice et es) base v_llbc hno hign
      | slice _ =>
        rw [ownValLoanFracCore.eq_def]; cases v_llbc with
        | slice vs =>
          dsimp only; split
          · exact (srj_hasNoLoans_list_of_core env L Γ Γ_symB S γt allowSymB F 0 es _ vs hm hi).trans
              (by iintro %ha; ipureintro; simpa [LLBCVal.hasNoLoans_slice] using ha)
          · iintro %hf; cases hf
        | _ => iintro %hf; cases hf
      | array _ _ =>
        rw [ownValLoanFracCore.eq_def]; cases v_llbc with
        | array vs =>
          dsimp only; split
          · exact (srj_hasNoLoans_list_of_core env L Γ Γ_symB S γt allowSymB F 0 es _ vs hm hi).trans
              (by iintro %ha; ipureintro; simpa [LLBCVal.hasNoLoans_array] using ha)
          · iintro %hf; cases hf
        | _ => iintro %hf; cases hf
      | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  termination_by allowSymB _ v_sym τ _ => (if allowSymB then 1 else 0, sizeOf v_sym, sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem srj_hasNoLoans_list_of_core (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (allowSymB : Bool) (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.hasNoLoans = true) → (∀ f ∈ fs, f.hasIgnored = false) →
        ownValLoanFracListCore env L Γ Γ_symB S γt allowSymB F k fs τs vs ⊢@{IProp GF} ⌜vs.all LLBCVal.hasNoLoans = true⌝
    | _, _, _, [], τs, vs, _, _ => by
      cases τs <;> cases vs <;> rw [ownValLoanFracListCore.eq_def] <;>
        first | (iintro _; ipureintro; rfl) | (iintro %hf; cases hf)
    | _, _, _, _ :: _, [], _, _, _ => by rw [ownValLoanFracListCore.eq_def]; iintro %hf; cases hf
    | _, _, _, _ :: _, _ :: _, [], _, _ => by rw [ownValLoanFracListCore.eq_def]; iintro %hf; cases hf
    | allowSymB, F, k, f :: fs, t :: ts, v :: vs, hm, hi => by
      rw [ownValLoanFracListCore.eq_def]; iintro ⟨Hh, Ht⟩
      icases srj_hasNoLoans_of_core env L Γ Γ_symB S γt allowSymB (F.atIdx k) f t v (hm f (.head _)) (hi f (.head _)) $$ Hh with %hh
      icases srj_hasNoLoans_list_of_core env L Γ Γ_symB S γt allowSymB F (k + 1) fs ts vs (fun g hg => hm g (.tail _ hg)) (fun g hg => hi g (.tail _ hg)) $$ Ht with %ht
      ipureintro; simp [hh, ht]
  termination_by allowSymB _ _ fs τs _ => (if allowSymB then 1 else 0, sizeOf fs, sizeOf τs, 1)
  decreasing_by all_goals simp_wf; apply Prod.Lex.right; apply Prod.Lex.left; omega
end

/-- Under `OwnValLoanFrac`, `v_sym.hasNoLoans = true` and `v_sym.hasIgnored = false` force `v_llbc.hasNoLoans = true`. -/
theorem srj_hasNoLoans_of_ownValLoanFrac (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hno : v_sym.hasNoLoans = true) (hnoIgn : v_sym.hasIgnored = false) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
  unfold OwnValLoanFrac
  exact srj_hasNoLoans_of_core env L Γ Γ_symB S γt true F v_sym τ v_llbc hno hnoIgn

private theorem srj_split_list_at {α : Type} {xs : List α} {i : Nat} (hlt : i < xs.length) :
    ∃ pre mid post, xs = pre ++ mid :: post ∧ pre.length = i ∧ post.length = xs.length - i - 1 := by
  obtain ⟨⟨pre, mid, post⟩, hsp⟩ := Option.isSome_iff_exists.mp (ovs_splitListAt?_isSome_of_lt xs i hlt)
  obtain ⟨rfl, hpre⟩ := splitListAt?_eq_some_iff.mp hsp
  refine ⟨pre, mid, post, rfl, hpre, by simp [List.length_append, List.length_cons]; omega⟩

private theorem srj_plug_not_outer_of_noBorShr {C : SymValCtx} {v_hole : SymVal}
    (hne : C ≠ .hole) (hns : C.insideLoanShr = false) :
    ∀ t ℓ σ snap, C.plug v_hole ≠ .bot t ∧ C.plug v_hole ≠ .loanMut ℓ t ∧
      C.plug v_hole ≠ .ignored t ∧ C.plug v_hole ≠ .sym σ t ∧
      C.plug v_hole ≠ .symB σ t ∧ C.plug v_hole ≠ .loanShr ℓ snap := by
  intro t ℓ σ snap; cases C with
  | hole => exact absurd rfl hne
  | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
  | _ => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; cases h)

/-- Unplaced-anon 1-hole context shape extending `OwnValCtxShape` with `.sliceAtArray`
    (for `.slice` values typed at `.array elemTy' len` under `OwnValLoanFrac_slice_at_array_iff`). -/
inductive SrjAnonCtxShape (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) :
    SymValCtx → SymTy → LLBCVal → SymTy → LLBCVal → (LLBCVal → LLBCVal) → Prop where
  | ofShape {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (h : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl) :
      SrjAnonCtxShape env L S C τ v_llbc τ_sub v_sub repl
  | pattern {C : SymValCtx} {base : SymTy} {pat : TypePattern} {v_llbc : LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hne_hole : C ≠ .hole) (hne_loanShr : ∀ ℓ C', C ≠ .loanShr ℓ C')
      (hinner : SrjAnonCtxShape env L S C base v_llbc τ_sub v_sub repl) :
      SrjAnonCtxShape env L S C (.pattern base pat) v_llbc τ_sub v_sub repl
  | tuple {pre post : List SymVal} {C : SymValCtx}
      {τ_pre : List SymTy} {τ_mid : SymTy} {τ_post : List SymTy}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hτ_pre : τ_pre.length = pre.length) (hτ_post : τ_post.length = post.length)
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : SrjAnonCtxShape env L S C τ_mid v_mid τ_sub v_sub repl) :
      SrjAnonCtxShape env L S (.tuple pre C post) (.tuple (τ_pre ++ τ_mid :: τ_post))
        (.tuple (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .tuple (vs_pre ++ repl u :: vs_post))
  | struct {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
      {trs : List SymTraitRef} {pre post : List SymVal} {C : SymValCtx}
      {τ_pre : List SymTy} {τ_mid : SymTy} {τ_post : List SymTy}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hstruct : structFieldSymTys? env.krate id rs ts cs trs = some (τ_pre ++ τ_mid :: τ_post))
      (hτ_pre : τ_pre.length = pre.length) (hτ_post : τ_post.length = post.length)
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : SrjAnonCtxShape env L S C τ_mid v_mid τ_sub v_sub repl) :
      SrjAnonCtxShape env L S (.tuple pre C post) (.adt id rs ts cs trs)
        (.tuple (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .tuple (vs_pre ++ repl u :: vs_post))
  | variant {tyId : TypeDeclId} {vid : VariantId} {disc : Int}
      {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {pre post : List SymVal} {C : SymValCtx}
      {τ_pre : List SymTy} {τ_mid : SymTy} {τ_post : List SymTy}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (henum : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs = some (τ_pre ++ τ_mid :: τ_post))
      (hτ_pre : τ_pre.length = pre.length) (hτ_post : τ_post.length = post.length)
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : SrjAnonCtxShape env L S C τ_mid v_mid τ_sub v_sub repl) :
      SrjAnonCtxShape env L S (.variant tyId vid disc pre C post) (.adt tyId rs ts cs trs)
        (.variant disc (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .variant disc (vs_pre ++ repl u :: vs_post))
  | array {elemTy elemTy' : SymTy} {pre post : List SymVal} {C : SymValCtx}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : SrjAnonCtxShape env L S C elemTy' v_mid τ_sub v_sub repl) :
      SrjAnonCtxShape env L S (.array elemTy pre C post)
        (.array elemTy' (pre.length + 1 + post.length))
        (.array (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .array (vs_pre ++ repl u :: vs_post))
  | slice {elemTy elemTy' : SymTy} {pre post : List SymVal} {C : SymValCtx}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : SrjAnonCtxShape env L S C elemTy' v_mid τ_sub v_sub repl) :
      SrjAnonCtxShape env L S (.slice elemTy pre C post) (.slice elemTy')
        (.slice (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .slice (vs_pre ++ repl u :: vs_post))
  | sliceAtArray {elemTy elemTy' : SymTy} {pre post : List SymVal} {C : SymValCtx}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : SrjAnonCtxShape env L S C elemTy' v_mid τ_sub v_sub repl) :
      SrjAnonCtxShape env L S (.slice elemTy pre C post)
        (.array elemTy' (pre.length + 1 + post.length))
        (.array (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .array (vs_pre ++ repl u :: vs_post))
  | box {C : SymValCtx} {innerTy : SymTy} {p_heap : MrPlace} {inner_v : LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hinner : SrjAnonCtxShape env L S C innerTy inner_v τ_sub v_sub repl) :
      SrjAnonCtxShape env L S (.box C) (.box innerTy) (.box p_heap inner_v) τ_sub v_sub
        (fun u => .box p_heap (repl u))

theorem SrjAnonCtxShape.toOwnValCtxShape {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal}
    {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (h : SrjAnonCtxShape env L S C τ v_llbc τ_sub v_sub repl)
    (hnsl : C.hasNoSlice = true) :
    OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl := by
  induction h with
  | ofShape h0 => exact h0
  | pattern hne hnoLS _ ih => exact .pattern hne hnoLS (ih hnsl)
  | tuple h1 h2 h3 h4 _ ih => exact .tuple h1 h2 h3 h4 (ih (by simpa [SymValCtx.hasNoSlice] using hnsl))
  | struct hst h1 h2 h3 h4 _ ih => exact .struct hst h1 h2 h3 h4 (ih (by simpa [SymValCtx.hasNoSlice] using hnsl))
  | variant hen h1 h2 h3 h4 _ ih => exact .variant hen h1 h2 h3 h4 (ih (by simpa [SymValCtx.hasNoSlice] using hnsl))
  | array h1 h2 _ ih => exact .array h1 h2 (ih (by simpa [SymValCtx.hasNoSlice] using hnsl))
  | slice => simp [SymValCtx.hasNoSlice] at hnsl
  | sliceAtArray => simp [SymValCtx.hasNoSlice] at hnsl
  | box _ ih => exact .box (ih (by simpa [SymValCtx.hasNoSlice] using hnsl))

theorem srj_symValCtxLLBC?_eq_of_anonCtxShape {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal}
    {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (h : SrjAnonCtxShape env L S C τ v_llbc τ_sub v_sub repl) :
    ∀ {w : LLBCVal}, symValCtxLLBC? C v_llbc = some w → w = v_sub := by
  have hget : ∀ (xs ys : List LLBCVal) (m : LLBCVal) (n : Nat),
      xs.length = n → (xs ++ m :: ys)[n]? = some m := fun xs ys m n hlen => by
    subst hlen; simp
  induction h with
  | ofShape h0 => intro w hw; exact Option.some.inj (hw.symm.trans (symValCtxLLBC?_of_ownValCtxShape h0).1)
  | pattern _ _ _ ih => intro w hw; exact ih hw
  | box _ ih => intro w hw; exact ih (by simpa only [symValCtxLLBC?] using hw)
  | @tuple pre _ _ _ _ _ vs_pre _ vs_post _ _ _ _ _ hvp _ _ ih
  | @struct _ _ _ _ _ pre _ _ _ _ _ vs_pre _ vs_post _ _ _ _ _ _ hvp _ _ ih
  | @array _ _ pre _ _ vs_pre _ vs_post _ _ _ hvp _ _ ih
  | @slice _ _ pre _ _ vs_pre _ vs_post _ _ _ hvp _ _ ih =>
    intro w hw; dsimp only [symValCtxLLBC?] at hw
    rw [hget vs_pre vs_post _ pre.length hvp, Option.bind_some] at hw; exact ih hw
  | @sliceAtArray => intro w hw; simp [symValCtxLLBC?] at hw
  | @variant _ _ _ _ _ _ _ pre _ _ _ _ _ vs_pre _ vs_post _ _ _ _ _ _ hvp _ _ ih =>
    intro w hw; dsimp only [symValCtxLLBC?] at hw; simp only [beq_self_eq_true, ↓reduceIte] at hw
    rw [hget vs_pre vs_post _ pre.length hvp, Option.bind_some] at hw; exact ih hw

theorem srj_anonCtxShape_ne_bot_of_ne_hole {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hne : C ≠ .hole) (hns : C.insideLoanShr = false)
    (hsh : SrjAnonCtxShape env L S C τ .bot τ_sub v_sub repl) : False := by
  have hown : ∀ {C₀ τ₀ v₀ τ_s v_s r₀}, OwnValCtxShape env L S C₀ τ₀ v₀ τ_s v_s r₀ →
      C₀ ≠ .hole → C₀.insideLoanShr = false → v₀ = .bot → False := by
    intro C₀ τ₀ v₀ τ_s v_s r₀ h0
    induction h0 with
    | hole => intro hne₀ _ _; exact hne₀ rfl
    | loanShrUnpinned => intro _ hns₀ _; simp [SymValCtx.insideLoanShr] at hns₀
    | pattern hne' _ _ ih => intro _ hns₀ hv; exact ih hne' hns₀ hv
    | box | borrowMut | tuple | struct | variant | array | slice => intro _ _ hv; cases hv
  have haux : ∀ {C₀ τ₀ v₀ τ_s v_s r₀}, SrjAnonCtxShape env L S C₀ τ₀ v₀ τ_s v_s r₀ →
      C₀ ≠ .hole → C₀.insideLoanShr = false → v₀ = .bot → False := by
    intro C₀ τ₀ v₀ τ_s v_s r₀ hsh₀
    induction hsh₀ with
    | ofShape h0 => intro hne₀ hns₀ hv; exact hown h0 hne₀ hns₀ hv
    | pattern hne' _ _ ih => intro _ hns₀ hv; exact ih hne' hns₀ hv
    | box | tuple | struct | variant | array | slice | sliceAtArray => intro _ _ hv; cases hv
  exact haux hsh hne hns rfl

theorem srj_anonCtxShape_focus_ctx_same {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal}
    {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hshape : SrjAnonCtxShape env L S C τ v_llbc τ_sub v_sub repl)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
      (∀ (v_hole' : SymVal) (v_sub' : LLBCVal),
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole' τ_sub v_sub' -∗
        OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole') τ (repl v_sub')) := by
  induction hshape generalizing F with
  | ofShape h0 => exact OwnValLoanFrac_focus_ctx_same h0 Γ Γ_symB γt F v_hole
  | @pattern C_p base pat v_llbc τ_sub v_sub repl hne hnoLS _ ih =>
    have hnot : ∀ (w : SymVal) t ℓ σ snap, C_p.plug w ≠ .bot t ∧ C_p.plug w ≠ .loanMut ℓ t ∧
        C_p.plug w ≠ .ignored t ∧ C_p.plug w ≠ .sym σ t ∧
        C_p.plug w ≠ .symB σ t ∧ C_p.plug w ≠ .loanShr ℓ snap := fun w t ℓ σ snap => by
      cases C_p with
      | hole => exact absurd rfl hne
      | loanShr ℓ' C' => exact absurd rfl (hnoLS ℓ' C')
      | _ => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; cases h)
    iintro H
    ihave Hb := (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C_p.plug v_hole) base pat v_llbc (hnot v_hole)).1 $$ H
    icases (ih F) $$ Hb with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %v_hole' %v_sub' Hsub'
    iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C_p.plug v_hole') base pat (repl v_sub') (hnot v_hole')).2
    iapply Hwand; iexact Hsub'
  | @box C_i innerTy p_heap inner_v _ _ _ _ ih =>
    dsimp only [SymValCtx.plug]; rw [BorShrFracMap.atCtx_box]
    iintro H
    ihave Hin := (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).1 $$ H
    icases (ih F.atInner) $$ Hin with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %v_hole' %v_sub' Hsub'
    iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole') innerTy p_heap _).2
    iapply Hwand; iexact Hsub'
  | @tuple pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hτp hτq hvp hvq _ ih =>
    have hat : F.atCtx (.tuple pre C_i post) = (F.atIdx pre.length).atCtx C_i := by cases F; rfl
    dsimp only [SymValCtx.plug]; rw [hat]; iintro H
    icases (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) _ _).1 $$ H with ⟨_, Hlist⟩
    icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvp).1 $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
    icases (ih (F.atIdx pre.length)) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %v_hole' %v_sub' Hsub'
    ihave Hmid' := Hwand $$ %v_hole' %v_sub' Hsub'
    iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole' :: post) _ _).2
    isplitr; · { ipureintro; simp [hτp, hτq, hvp, hvq] }
    iapply (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole') post τ_pre τ_mid τ_post vs_pre (repl_i v_sub') vs_post hτp hvp).2
    iframe Hmid' Hpre Hpost
  | @struct id rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hst hτp hτq hvp hvq _ ih =>
    have hat : F.atCtx (.tuple pre C_i post) = (F.atIdx pre.length).atCtx C_i := by cases F; rfl
    dsimp only [SymValCtx.plug]; rw [hat]; iintro H
    icases (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) id rs ts cs trs _ hst).1 $$ H with ⟨_, Hlist⟩
    icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvp).1 $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
    icases (ih (F.atIdx pre.length)) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %v_hole' %v_sub' Hsub'
    ihave Hmid' := Hwand $$ %v_hole' %v_sub' Hsub'
    iapply (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole' :: post) id rs ts cs trs _ hst).2
    isplitr; · { ipureintro; simp [hτp, hτq, hvp, hvq] }
    iapply (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole') post τ_pre τ_mid τ_post vs_pre (repl_i v_sub') vs_post hτp hvp).2
    iframe Hmid' Hpre Hpost
  | @variant tid vid disc rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hen hτp hτq hvp hvq _ ih =>
    have hat : F.atCtx (.variant tid vid disc pre C_i post) = (F.atIdx pre.length).atCtx C_i := by cases F; rfl
    dsimp only [SymValCtx.plug]; rw [hat]; iintro H
    icases (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc (pre ++ C_i.plug v_hole :: post) rs ts cs trs _ hen).1 $$ H with ⟨_, Hlist⟩
    icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvp).1 $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
    icases (ih (F.atIdx pre.length)) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %v_hole' %v_sub' Hsub'
    ihave Hmid' := Hwand $$ %v_hole' %v_sub' Hsub'
    iapply (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc (pre ++ C_i.plug v_hole' :: post) rs ts cs trs _ hen).2
    isplitr; · { ipureintro; simp [hτp, hτq, hvp, hvq] }
    iapply (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole') post τ_pre τ_mid τ_post vs_pre (repl_i v_sub') vs_post hτp hvp).2
    iframe Hmid' Hpre Hpost
  | @array et elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvp hvq _ ih =>
    have hat : F.atCtx (.array et pre C_i post) = (F.atIdx pre.length).atCtx C_i := by cases F; rfl
    have hlen_in : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp only [List.length_append, List.length_cons]; omega
    dsimp only [SymValCtx.plug]; rw [hat]; iintro H
    icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C_i.plug v_hole :: post) _ _).1 $$ H with ⟨_, Hlist⟩
    irevert Hlist; rw [hlen_in, ovs_replicate_split elemTy' pre.length post.length]; iintro Hlist
    icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy') vs_pre v_mid vs_post (by simp) hvp).1 $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
    icases (ih (F.atIdx pre.length)) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %v_hole' %v_sub' Hsub'
    have hlen_out : (pre ++ C_i.plug v_hole' :: post).length = pre.length + 1 + post.length := by simp only [List.length_append, List.length_cons]; omega
    ihave Hmid' := Hwand $$ %v_hole' %v_sub' Hsub'
    iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C_i.plug v_hole' :: post) _ _).2
    isplitr; · { ipureintro; exact ⟨hlen_out, by simp only [List.length_append, List.length_cons, hvp, hvq]⟩ }
    rw [hlen_out, ovs_replicate_split elemTy' pre.length post.length]
    iapply (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole') post (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy') vs_pre (repl_i v_sub') vs_post (by simp) hvp).2
    iframe Hmid' Hpre Hpost
  | @slice et elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvp hvq _ ih =>
    have hat : F.atCtx (.slice et pre C_i post) = (F.atIdx pre.length).atCtx C_i := by cases F; rfl
    have hlen_in : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp only [List.length_append, List.length_cons]; omega
    dsimp only [SymValCtx.plug]; rw [hat]; iintro H
    icases (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C_i.plug v_hole :: post) _).1 $$ H with ⟨_, Hlist⟩
    irevert Hlist; rw [hlen_in, ovs_replicate_split elemTy' pre.length post.length]; iintro Hlist
    icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy') vs_pre v_mid vs_post (by simp) hvp).1 $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
    icases (ih (F.atIdx pre.length)) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %v_hole' %v_sub' Hsub'
    have hlen_out : (pre ++ C_i.plug v_hole' :: post).length = pre.length + 1 + post.length := by simp only [List.length_append, List.length_cons]; omega
    ihave Hmid' := Hwand $$ %v_hole' %v_sub' Hsub'
    iapply (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C_i.plug v_hole' :: post) _).2
    isplitr; · { ipureintro; simp [hvp, hvq] }
    rw [hlen_out, ovs_replicate_split elemTy' pre.length post.length]
    iapply (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole') post (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy') vs_pre (repl_i v_sub') vs_post (by simp) hvp).2
    iframe Hmid' Hpre Hpost
  | @sliceAtArray et elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvp hvq _ ih =>
    have hat : F.atCtx (.slice et pre C_i post) = (F.atIdx pre.length).atCtx C_i := by cases F; rfl
    have hlen_in : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp only [List.length_append, List.length_cons]; omega
    dsimp only [SymValCtx.plug]; rw [hat]; iintro H
    icases (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C_i.plug v_hole :: post) _ _).1 $$ H with ⟨_, Hlist⟩
    irevert Hlist; rw [hlen_in, ovs_replicate_split elemTy' pre.length post.length]; iintro Hlist
    icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy') vs_pre v_mid vs_post (by simp) hvp).1 $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
    icases (ih (F.atIdx pre.length)) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %v_hole' %v_sub' Hsub'
    have hlen_out : (pre ++ C_i.plug v_hole' :: post).length = pre.length + 1 + post.length := by simp only [List.length_append, List.length_cons]; omega
    ihave Hmid' := Hwand $$ %v_hole' %v_sub' Hsub'
    iapply (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C_i.plug v_hole' :: post) _ _).2
    isplitr; · { ipureintro; exact ⟨hlen_out, by simp only [List.length_append, List.length_cons, hvp, hvq]⟩ }
    rw [hlen_out, ovs_replicate_split elemTy' pre.length post.length]
    iapply (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole') post (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy') vs_pre (repl_i v_sub') vs_post (by simp) hvp).2
    iframe Hmid' Hpre Hpost

private theorem srj_anonCtxShape_pattern (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C : SymValCtx} {v_hole : SymVal} {F : BorShrFracMap} {base : SymTy} {pat : TypePattern} {v_llbc : LLBCVal}
    (hne : C ≠ .hole) (hnoLS : ∀ ℓ C', C ≠ .loanShr ℓ C')
    (hnot : ∀ t ℓ σ snap, C.plug v_hole ≠ .bot t ∧ C.plug v_hole ≠ .loanMut ℓ t ∧
      C.plug v_hole ≠ .ignored t ∧ C.plug v_hole ≠ .sym σ t ∧
      C.plug v_hole ≠ .symB σ t ∧ C.plug v_hole ≠ .loanShr ℓ snap)
    (hrec : OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) base v_llbc ⊢@{IProp GF}
      (∃ τ_sub v_sub repl, ⌜SrjAnonCtxShape env L S C base v_llbc τ_sub v_sub repl⌝) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) base v_llbc) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) (.pattern base pat) v_llbc ⊢@{IProp GF}
      (∃ τ_sub v_sub repl, ⌜SrjAnonCtxShape env L S C (.pattern base pat) v_llbc τ_sub v_sub repl⌝) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) (.pattern base pat) v_llbc := by
  iintro Hfrac
  ihave Hb := (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ base pat v_llbc hnot).1 $$ Hfrac
  icases hrec $$ Hb with ⟨⟨%τs, %vs, %repl, %hsh⟩, Hb'⟩
  isplitr; · { ipureintro; exact ⟨τs, vs, repl, .pattern hne hnoLS hsh⟩ }
  iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ base pat v_llbc hnot).2; iexact Hb'

private theorem srj_anonCtxShape_list_focus (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C_i : SymValCtx} {v_hole : SymVal} {F : BorShrFracMap} {pre post : List SymVal}
    {τs : List SymTy} {vs : List LLBCVal}
    (hτlen : τs.length = (pre ++ C_i.plug v_hole :: post).length)
    (hvlen : vs.length = (pre ++ C_i.plug v_hole :: post).length)
    (hrec : ∀ τ_mid v_mid,
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) (C_i.plug v_hole) τ_mid v_mid ⊢@{IProp GF}
        (∃ τs' vs' repl', ⌜SrjAnonCtxShape env L S C_i τ_mid v_mid τs' vs' repl'⌝) ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) (C_i.plug v_hole) τ_mid v_mid) :
    OwnValLoanFracList env L Γ Γ_symB S γt F 0 (pre ++ C_i.plug v_hole :: post) τs vs ⊢@{IProp GF}
      (∃ (τ_pre : List SymTy) (τ_mid : SymTy) (τ_post : List SymTy)
        (vs_pre : List LLBCVal) (v_mid : LLBCVal) (vs_post : List LLBCVal)
        (τs' : SymTy) (vs' : LLBCVal) (repl' : LLBCVal → LLBCVal),
        ⌜τs = τ_pre ++ τ_mid :: τ_post ∧ vs = vs_pre ++ v_mid :: vs_post ∧
          τ_pre.length = pre.length ∧ τ_post.length = post.length ∧
          vs_pre.length = pre.length ∧ vs_post.length = post.length ∧
          SrjAnonCtxShape env L S C_i τ_mid v_mid τs' vs' repl'⌝) ∗
      OwnValLoanFracList env L Γ Γ_symB S γt F 0 (pre ++ C_i.plug v_hole :: post) τs vs := by
  obtain ⟨τ_pre, τ_mid, τ_post, rfl, hτp, _⟩ := srj_split_list_at (show pre.length < τs.length by rw [hτlen]; simp)
  obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := srj_split_list_at (show pre.length < vs.length by rw [hvlen]; simp)
  have hτpost : τ_post.length = post.length := by simp only [List.length_append, List.length_cons] at hτlen; omega
  have hvpost : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hvlen; omega
  iintro Hlist
  icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
    τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvp).1 $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
  icases (hrec τ_mid v_mid) $$ Hmid with ⟨⟨%τs', %vs', %repl', %hsh⟩, Hmid'⟩
  isplitr; · { ipureintro; exact ⟨τ_pre, τ_mid, τ_post, vs_pre, v_mid, vs_post, τs', vs', repl', rfl, rfl, hτp, hτpost, hvp, hvpost, hsh⟩ }
  iapply (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
    τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvp).2
  iframe Hmid' Hpre Hpost

/-- Extract `SrjAnonCtxShape` for any context `C` with `C.insideBorrowMut = false ∧ C.insideLoanShr = false`
    (including `.slice` at both `.slice` and `.array`). -/
theorem srj_anonCtxShape_of_noBorShr (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (C : SymValCtx) (τ : SymTy) (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal),
      C.insideBorrowMut = false → C.insideLoanShr = false →
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
        (∃ (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
          ⌜SrjAnonCtxShape env L S C τ v_llbc τ_sub v_sub repl⌝) ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc
  | .hole, τ, _, _, v_llbc, _, _ => by
    iintro H; isplitr; · { ipureintro; exact ⟨τ, v_llbc, id, .ofShape (.hole τ v_llbc)⟩ }; iexact H
  | .borrowMut _ _, _, _, _, _, hnb, _ => by simp [SymValCtx.insideBorrowMut] at hnb
  | .loanShr _ _, _, _, _, _, _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .box C_i, τ, F, v_hole, v_llbc, hnb, hns => by
    have ⟨hnb_i, hns_i⟩ : C_i.insideBorrowMut = false ∧ C_i.insideLoanShr = false :=
      ⟨by simpa [SymValCtx.insideBorrowMut] using hnb, by simpa [SymValCtx.insideLoanShr] using hns⟩
    have ⟨hne, hnoLS⟩ : SymValCtx.box C_i ≠ .hole ∧ ∀ ℓ C', SymValCtx.box C_i ≠ .loanShr ℓ C' := ⟨by simp, fun _ _ h => by cases h⟩
    induction τ with
    | pattern base pat ih => exact srj_anonCtxShape_pattern env L Γ Γ_symB S γt hne hnoLS (srj_plug_not_outer_of_noBorShr hne hns) ih
    | box innerTy =>
      cases v_llbc with
      | box p_heap inner_v =>
        dsimp only [SymValCtx.plug]; iintro Hfrac
        ihave Hin := (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).1 $$ Hfrac
        icases (srj_anonCtxShape_of_noBorShr env L Γ Γ_symB S γt C_i innerTy F.atInner v_hole inner_v hnb_i hns_i) $$ Hin with ⟨⟨%τs, %vs, %repl, %hsh⟩, Hin'⟩
        isplitr; · { ipureintro; exact ⟨τs, vs, (fun u => .box p_heap (repl u)), .box hsh⟩ }
        iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).2; iexact Hin'
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .tuple pre C_i post, τ, F, v_hole, v_llbc, hnb, hns => by
    have ⟨hnb_i, hns_i⟩ : C_i.insideBorrowMut = false ∧ C_i.insideLoanShr = false :=
      ⟨by simpa [SymValCtx.insideBorrowMut] using hnb, by simpa [SymValCtx.insideLoanShr] using hns⟩
    have ⟨hne, hnoLS⟩ : SymValCtx.tuple pre C_i post ≠ .hole ∧ ∀ ℓ C', SymValCtx.tuple pre C_i post ≠ .loanShr ℓ C' := ⟨by simp, fun _ _ h => by cases h⟩
    induction τ with
    | pattern base pat ih => exact srj_anonCtxShape_pattern env L Γ Γ_symB S γt hne hnoLS (srj_plug_not_outer_of_noBorShr hne hns) ih
    | tuple τs =>
      cases v_llbc with
      | tuple vs =>
        dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) τs vs).1 $$ Hfrac with ⟨%⟨hτlen, hvlen⟩, Hlist⟩
        icases (srj_anonCtxShape_list_focus env L Γ Γ_symB S γt hτlen.symm hvlen (fun τ_m v_m =>
          srj_anonCtxShape_of_noBorShr env L Γ Γ_symB S γt C_i τ_m (F.atIdx pre.length) v_hole v_m hnb_i hns_i)) $$ Hlist with
          ⟨⟨%τ_pre, %τ_mid, %τ_post, %vs_pre, %v_mid, %vs_post, %τs', %vs', %repl', %hEqs⟩, Hlist'⟩
        rcases hEqs with ⟨rfl, rfl, hτp, hτpost, hvp, hvpost, hsh⟩
        isplitr; · { ipureintro; exact ⟨τs', vs', (fun u => .tuple (vs_pre ++ repl' u :: vs_post)), .tuple hτp hτpost hvp hvpost hsh⟩ }
        iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post)).2
        isplitr; · { ipureintro; exact ⟨hτlen, hvlen⟩ }; iexact Hlist'
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | adt id rs ts cs trs =>
      cases v_llbc with
      | tuple vs =>
        cases hst : structFieldSymTys? env.krate id rs ts cs trs with
        | none => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hst]; iintro %hf; cases hf
        | some fTys =>
          dsimp only [SymValCtx.plug]; iintro Hfrac
          icases (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) id rs ts cs trs vs hst).1 $$ Hfrac with ⟨%⟨hflen, hvlen⟩, Hlist⟩
          icases (srj_anonCtxShape_list_focus env L Γ Γ_symB S γt hflen.symm hvlen (fun τ_m v_m =>
            srj_anonCtxShape_of_noBorShr env L Γ Γ_symB S γt C_i τ_m (F.atIdx pre.length) v_hole v_m hnb_i hns_i)) $$ Hlist with
            ⟨⟨%τ_pre, %τ_mid, %τ_post, %vs_pre, %v_mid, %vs_post, %τs', %vs', %repl', %hEqs⟩, Hlist'⟩
          rcases hEqs with ⟨rfl, rfl, hτp, hτpost, hvp, hvpost, hsh⟩
          isplitr; · { ipureintro; exact ⟨τs', vs', (fun u => .tuple (vs_pre ++ repl' u :: vs_post)), .struct hst hτp hτpost hvp hvpost hsh⟩ }
          iapply (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) id rs ts cs trs (vs_pre ++ v_mid :: vs_post) hst).2
          isplitr; · { ipureintro; exact ⟨hflen, hvlen⟩ }; iexact Hlist'
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .variant tid vid disc pre C_i post, τ, F, v_hole, v_llbc, hnb, hns => by
    have ⟨hnb_i, hns_i⟩ : C_i.insideBorrowMut = false ∧ C_i.insideLoanShr = false :=
      ⟨by simpa [SymValCtx.insideBorrowMut] using hnb, by simpa [SymValCtx.insideLoanShr] using hns⟩
    have ⟨hne, hnoLS⟩ : SymValCtx.variant tid vid disc pre C_i post ≠ .hole ∧ ∀ ℓ C', SymValCtx.variant tid vid disc pre C_i post ≠ .loanShr ℓ C' := ⟨by simp, fun _ _ h => by cases h⟩
    induction τ with
    | pattern base pat ih => exact srj_anonCtxShape_pattern env L Γ Γ_symB S γt hne hnoLS (srj_plug_not_outer_of_noBorShr hne hns) ih
    | adt id rs ts cs trs =>
      cases v_llbc with
      | variant d' vs =>
        by_cases htd : tid = id ∧ disc = d'
        · rcases htd with ⟨rfl, rfl⟩
          cases hen : enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
          | none =>
            dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hen]; iintro %hf; cases hf
          | some vTys =>
            dsimp only [SymValCtx.plug]; iintro Hfrac
            icases (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc (pre ++ C_i.plug v_hole :: post) rs ts cs trs vs hen).1 $$ Hfrac with ⟨%⟨hvlen, hvslen⟩, Hlist⟩
            icases (srj_anonCtxShape_list_focus env L Γ Γ_symB S γt hvlen.symm hvslen (fun τ_m v_m =>
              srj_anonCtxShape_of_noBorShr env L Γ Γ_symB S γt C_i τ_m (F.atIdx pre.length) v_hole v_m hnb_i hns_i)) $$ Hlist with
              ⟨⟨%τ_pre, %τ_mid, %τ_post, %vs_pre, %v_mid, %vs_post, %τs', %vs', %repl', %hEqs⟩, Hlist'⟩
            rcases hEqs with ⟨rfl, rfl, hτp, hτpost, hvp, hvpost, hsh⟩
            isplitr; · { ipureintro; exact ⟨τs', vs', (fun u => .variant disc (vs_pre ++ repl' u :: vs_post)), .variant hen hτp hτpost hvp hvpost hsh⟩ }
            iapply (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc (pre ++ C_i.plug v_hole :: post) rs ts cs trs (vs_pre ++ v_mid :: vs_post) hen).2
            isplitr; · { ipureintro; exact ⟨hvlen, hvslen⟩ }; iexact Hlist'
        · dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
          have hbf : (tid == id && disc == d') = false := by cases h1 : (tid == id) <;> cases h2 : (disc == d') <;> simp_all
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .array et pre C_i post, τ, F, v_hole, v_llbc, hnb, hns => by
    have ⟨hnb_i, hns_i⟩ : C_i.insideBorrowMut = false ∧ C_i.insideLoanShr = false :=
      ⟨by simpa [SymValCtx.insideBorrowMut] using hnb, by simpa [SymValCtx.insideLoanShr] using hns⟩
    have ⟨hne, hnoLS⟩ : SymValCtx.array et pre C_i post ≠ .hole ∧ ∀ ℓ C', SymValCtx.array et pre C_i post ≠ .loanShr ℓ C' := ⟨by simp, fun _ _ h => by cases h⟩
    induction τ with
    | pattern base pat ih => exact srj_anonCtxShape_pattern env L Γ Γ_symB S γt hne hnoLS (srj_plug_not_outer_of_noBorShr hne hns) ih
    | array elemTy' len =>
      cases v_llbc with
      | array vs =>
        dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C_i.plug v_hole :: post) len vs).1 $$ Hfrac with ⟨%⟨hlen_eq, hvlen⟩, Hlist⟩
        have hlen_p : pre.length + 1 + post.length = len := by simp only [List.length_append, List.length_cons] at hlen_eq; omega
        subst hlen_p
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := srj_split_list_at (show pre.length < vs.length by rw [hvlen]; simp)
        have hvpost : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hvlen; omega
        irevert Hlist; rw [hlen_eq, ovs_replicate_split elemTy' pre.length post.length]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy') vs_pre v_mid vs_post (by simp) hvp).1 $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        icases (srj_anonCtxShape_of_noBorShr env L Γ Γ_symB S γt C_i elemTy' (F.atIdx pre.length) v_hole v_mid hnb_i hns_i) $$ Hmid with ⟨⟨%τs', %vs', %repl', %hsh⟩, Hmid'⟩
        isplitr; · { ipureintro; exact ⟨τs', vs', (fun u => .array (vs_pre ++ repl' u :: vs_post)), .array hvp hvpost hsh⟩ }
        iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C_i.plug v_hole :: post) (pre.length + 1 + post.length) (vs_pre ++ v_mid :: vs_post)).2
        isplitr; · { ipureintro; exact ⟨hlen_eq, hvlen⟩ }; rw [hlen_eq, ovs_replicate_split elemTy' pre.length post.length]
        iapply (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy') vs_pre v_mid vs_post (by simp) hvp).2; iframe Hmid' Hpre Hpost
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .slice et pre C_i post, τ, F, v_hole, v_llbc, hnb, hns => by
    have ⟨hnb_i, hns_i⟩ : C_i.insideBorrowMut = false ∧ C_i.insideLoanShr = false :=
      ⟨by simpa [SymValCtx.insideBorrowMut] using hnb, by simpa [SymValCtx.insideLoanShr] using hns⟩
    have ⟨hne, hnoLS⟩ : SymValCtx.slice et pre C_i post ≠ .hole ∧ ∀ ℓ C', SymValCtx.slice et pre C_i post ≠ .loanShr ℓ C' := ⟨by simp, fun _ _ h => by cases h⟩
    induction τ with
    | pattern base pat ih => exact srj_anonCtxShape_pattern env L Γ Γ_symB S γt hne hnoLS (srj_plug_not_outer_of_noBorShr hne hns) ih
    | slice elemTy' =>
      cases v_llbc with
      | slice vs =>
        dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C_i.plug v_hole :: post) vs).1 $$ Hfrac with ⟨%hvlen, Hlist⟩
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := srj_split_list_at (show pre.length < vs.length by rw [hvlen]; simp)
        have hvpost : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hvlen; omega
        have hlen_rep : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp only [List.length_append, List.length_cons]; omega
        irevert Hlist; rw [hlen_rep, ovs_replicate_split elemTy' pre.length post.length]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy') vs_pre v_mid vs_post (by simp) hvp).1 $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        icases (srj_anonCtxShape_of_noBorShr env L Γ Γ_symB S γt C_i elemTy' (F.atIdx pre.length) v_hole v_mid hnb_i hns_i) $$ Hmid with ⟨⟨%τs', %vs', %repl', %hsh⟩, Hmid'⟩
        isplitr; · { ipureintro; exact ⟨τs', vs', (fun u => .slice (vs_pre ++ repl' u :: vs_post)), .slice hvp hvpost hsh⟩ }
        iapply (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C_i.plug v_hole :: post) (vs_pre ++ v_mid :: vs_post)).2
        isplitr; · { ipureintro; exact hvlen }; rw [hlen_rep, ovs_replicate_split elemTy' pre.length post.length]
        iapply (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy') vs_pre v_mid vs_post (by simp) hvp).2; iframe Hmid' Hpre Hpost
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | array elemTy' len =>
      cases v_llbc with
      | array vs =>
        dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C_i.plug v_hole :: post) len vs).1 $$ Hfrac with ⟨%⟨hlen_eq, hvlen⟩, Hlist⟩
        have hlen_p : pre.length + 1 + post.length = len := by simp only [List.length_append, List.length_cons] at hlen_eq; omega
        subst hlen_p
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := srj_split_list_at (show pre.length < vs.length by rw [hvlen]; simp)
        have hvpost : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hvlen; omega
        irevert Hlist; rw [hlen_eq, ovs_replicate_split elemTy' pre.length post.length]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy') vs_pre v_mid vs_post (by simp) hvp).1 $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        icases (srj_anonCtxShape_of_noBorShr env L Γ Γ_symB S γt C_i elemTy' (F.atIdx pre.length) v_hole v_mid hnb_i hns_i) $$ Hmid with ⟨⟨%τs', %vs', %repl', %hsh⟩, Hmid'⟩
        isplitr; · { ipureintro; exact ⟨τs', vs', (fun u => .array (vs_pre ++ repl' u :: vs_post)), .sliceAtArray hvp hvpost hsh⟩ }
        iapply (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C_i.plug v_hole :: post) (pre.length + 1 + post.length) (vs_pre ++ v_mid :: vs_post)).2
        isplitr; · { ipureintro; exact ⟨hlen_eq, hvlen⟩ }; rw [hlen_eq, ovs_replicate_split elemTy' pre.length post.length]
        iapply (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy') vs_pre v_mid vs_post (by simp) hvp).2; iframe Hmid' Hpre Hpost
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
termination_by C _ _ _ _ => sizeOf C

/-- Extract `OwnValCtxShape` when `C.insideBorrowMut = false ∧ C.insideLoanShr = false ∧ C.hasNoSlice = true`. -/
theorem srj_ownValCtxShape_of_noBorShr (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (C : SymValCtx) (τ : SymTy) (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal)
    (hnb : C.insideBorrowMut = false) (hns : C.insideLoanShr = false) (hnsl : C.hasNoSlice = true) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
      (∃ (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl⌝) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc := by
  iintro H
  icases (srj_anonCtxShape_of_noBorShr env L Γ Γ_symB S γt C τ F v_hole v_llbc hnb hns) $$ H with ⟨⟨%τs, %vs, %repl, %hsh⟩, H'⟩
  isplitr; · { ipureintro; exact ⟨τs, vs, repl, hsh.toOwnValCtxShape hnsl⟩ }
  iexact H'

/-! ### 1.3 Pure `Rat` Fraction Plug & Split Conservation Laws -/

theorem srj_plug_valShrFracSum_split (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (v : SymVal) (ty : SymTy) :
    ∀ (C : SymValCtx) (F : BorShrFracMap), C.insideLoanShr = false →
      valShrFracSum ownsSnap L F ℓ_phys (C.plug v) =
      valShrFracSum ownsSnap L F ℓ_phys (C.plug (.bot ty)) + valShrFracSum ownsSnap L (F.atCtx C) ℓ_phys v
  | .hole, F, _ => by
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole]
    rw [(show valShrFracSum ownsSnap L F ℓ_phys (.bot ty) = 0 from by rw [valShrFracSum.eq_def]), Rat.zero_add]
  | .loanShr _ _, _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .box C_i, F, hns | .borrowMut _ C_i, F, hns => by
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_box, BorShrFracMap.atCtx_borrowMut]
    rw [valShrFracSum.eq_def]; conv => rhs; lhs; rw [valShrFracSum.eq_def]
    exact srj_plug_valShrFracSum_split ownsSnap L ℓ_phys v ty C_i F.atInner (by simpa [SymValCtx.insideLoanShr] using hns)
  | .tuple pre C_i post, F, hns | .variant _ _ _ pre C_i post, F, hns
  | .array _ pre C_i post, F, hns | .slice _ pre C_i post, F, hns => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    have h_at : F.atPath (pre.length :: symValCtxPath C_i) = (F.atIdx pre.length).atCtx C_i := by cases F; rfl
    simp only [SymValCtx.plug, BorShrFracMap.atCtx, symValCtxPath]; rw [h_at]
    rw [valShrFracSum.eq_def]; conv => rhs; lhs; rw [valShrFracSum.eq_def]
    dsimp only
    have hlist : ∀ (k : Nat) (p : List SymVal),
        valShrFracSumList ownsSnap L F ℓ_phys k (p ++ C_i.plug v :: post) =
        valShrFracSumList ownsSnap L F ℓ_phys k (p ++ C_i.plug (.bot ty) :: post) +
          valShrFracSum ownsSnap L ((F.atIdx (k + p.length)).atCtx C_i) ℓ_phys v := fun k p => by
      induction p generalizing k with
      | nil =>
        simp only [List.nil_append, List.length_nil, Nat.add_zero]
        rw [valShrFracSumList.eq_def]; conv => rhs; lhs; rw [valShrFracSumList.eq_def]
        dsimp only; rw [srj_plug_valShrFracSum_split ownsSnap L ℓ_phys v ty C_i (F.atIdx k) hns_i]; grind
      | cons g gs ih =>
        simp only [List.cons_append, List.length_cons]
        rw [valShrFracSumList.eq_def]; conv => rhs; lhs; rw [valShrFracSumList.eq_def]
        dsimp only
        have ih' := ih (k + 1); rw [(show k + 1 + gs.length = k + (gs.length + 1) by omega)] at ih'; rw [ih']; grind
    simpa [Nat.zero_add] using hlist 0 pre

theorem srj_plug_valResFracSum_split (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (v : SymVal) (ty : SymTy) :
    ∀ (C : SymValCtx) (F : BorShrFracMap), C.insideLoanShr = false →
      valResFracSum ownsSnap L F ℓ_phys (C.plug v) =
      valResFracSum ownsSnap L F ℓ_phys (C.plug (.bot ty)) + valResFracSum ownsSnap L (F.atCtx C) ℓ_phys v
  | .hole, F, _ => by
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole]
    rw [(show valResFracSum ownsSnap L F ℓ_phys (.bot ty) = 0 from by rw [valResFracSum.eq_def]), Rat.zero_add]
  | .loanShr _ _, _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .box C_i, F, hns | .borrowMut _ C_i, F, hns => by
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_box, BorShrFracMap.atCtx_borrowMut]
    rw [valResFracSum.eq_def]; conv => rhs; lhs; rw [valResFracSum.eq_def]
    exact srj_plug_valResFracSum_split ownsSnap L ℓ_phys v ty C_i F.atInner (by simpa [SymValCtx.insideLoanShr] using hns)
  | .tuple pre C_i post, F, hns | .variant _ _ _ pre C_i post, F, hns
  | .array _ pre C_i post, F, hns | .slice _ pre C_i post, F, hns => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    have h_at : F.atPath (pre.length :: symValCtxPath C_i) = (F.atIdx pre.length).atCtx C_i := by cases F; rfl
    simp only [SymValCtx.plug, BorShrFracMap.atCtx, symValCtxPath]; rw [h_at]
    rw [valResFracSum.eq_def]; conv => rhs; lhs; rw [valResFracSum.eq_def]
    dsimp only
    have hlist : ∀ (k : Nat) (p : List SymVal),
        valResFracSumList ownsSnap L F ℓ_phys k (p ++ C_i.plug v :: post) =
        valResFracSumList ownsSnap L F ℓ_phys k (p ++ C_i.plug (.bot ty) :: post) +
          valResFracSum ownsSnap L ((F.atIdx (k + p.length)).atCtx C_i) ℓ_phys v := fun k p => by
      induction p generalizing k with
      | nil =>
        simp only [List.nil_append, List.length_nil, Nat.add_zero]
        rw [valResFracSumList.eq_def]; conv => rhs; lhs; rw [valResFracSumList.eq_def]
        dsimp only; rw [srj_plug_valResFracSum_split ownsSnap L ℓ_phys v ty C_i (F.atIdx k) hns_i]; grind
      | cons g gs ih =>
        simp only [List.cons_append, List.length_cons]
        rw [valResFracSumList.eq_def]; conv => rhs; lhs; rw [valResFracSumList.eq_def]
        dsimp only
        have ih' := ih (k + 1); rw [(show k + 1 + gs.length = k + (gs.length + 1) by omega)] at ih'; rw [ih']; grind
    simpa [Nat.zero_add] using hlist 0 pre

theorem srj_plug_valSymBShrFracSum_split (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (v : SymVal) (ty : SymTy) :
    ∀ (C : SymValCtx), C.insideLoanShr = false →
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (C.plug v) =
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (C.plug (.bot ty)) + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v
  | .hole, _ => by
    simp only [SymValCtx.plug]
    rw [(show valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (.bot ty) = 0 from by rw [valSymBShrFracSum.eq_def]), Rat.zero_add]
  | .loanShr _ _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .box C_i, hns | .borrowMut _ C_i, hns => by
    simp only [SymValCtx.plug]
    rw [valSymBShrFracSum.eq_def]; conv => rhs; lhs; rw [valSymBShrFracSum.eq_def]
    exact srj_plug_valSymBShrFracSum_split ownsSnap Γ_symB L ℓ_phys v ty C_i (by simpa [SymValCtx.insideLoanShr] using hns)
  | .tuple pre C_i post, hns | .variant _ _ _ pre C_i post, hns
  | .array _ pre C_i post, hns | .slice _ pre C_i post, hns => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    simp only [SymValCtx.plug]
    rw [valSymBShrFracSum.eq_def]; conv => rhs; lhs; rw [valSymBShrFracSum.eq_def]
    dsimp only
    have hlist : ∀ (p : List SymVal),
        valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys (p ++ C_i.plug v :: post) =
        valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys (p ++ C_i.plug (.bot ty) :: post) +
          valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v := fun p => by
      induction p with
      | nil =>
        simp only [List.nil_append]
        rw [valSymBShrFracSumList.eq_def]; conv => rhs; lhs; rw [valSymBShrFracSumList.eq_def]
        dsimp only; rw [srj_plug_valSymBShrFracSum_split ownsSnap Γ_symB L ℓ_phys v ty C_i hns_i]; grind
      | cons _ _ ih =>
        simp only [List.cons_append]
        rw [valSymBShrFracSumList.eq_def]; conv => rhs; lhs; rw [valSymBShrFracSumList.eq_def]
        dsimp only; rw [ih]; grind
    exact hlist pre

theorem srj_valShrFracSum_zero_of_noLB (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) :
    ∀ v : SymVal, v.hasNoLoansOrBorrows = true → valShrFracSum ownsSnap L F ℓ_phys v = 0 := by
  intro v; induction v using SymVal.ind generalizing F with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ =>
    intro _; rw [valShrFracSum.eq_def]
  | loanMut _ _ | loanShr _ _ _ | borrowMut _ _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | symB _ _ =>
    intro h; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at h
  | box inner ih =>
    intro h; rw [valShrFracSum.eq_def]
    exact ih F.atInner (by simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h
    simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    rw [valShrFracSum.eq_def]; dsimp only
    suffices ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ F' : BorShrFracMap, valShrFracSum ownsSnap L F' ℓ_phys g = 0) →
        valShrFracSumList ownsSnap L F ℓ_phys k gs = 0 from
      this 0 fs fun f hf F' => ih f hf F' (by
        simp [SymVal.hasNoLoansOrBorrows, Bool.eq_false_iff.mpr (h.1 ⟨f, hf⟩ (List.mem_attach _ _)),
          Bool.eq_false_iff.mpr (h.2 ⟨f, hf⟩ (List.mem_attach _ _))])
    intro k gs; induction gs generalizing k with
    | nil => intro _; rw [valShrFracSumList.eq_def]
    | cons g gs ihg =>
      intro hgs; rw [valShrFracSumList.eq_def]; dsimp only
      rw [hgs g (.head _) (F.atIdx k), ihg (k + 1) (fun z hz => hgs z (.tail _ hz)), Rat.add_zero]

theorem srj_valResFracSum_zero_of_noLB (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) :
    ∀ v : SymVal, v.hasNoLoansOrBorrows = true → valResFracSum ownsSnap L F ℓ_phys v = 0 := by
  intro v; induction v using SymVal.ind generalizing F with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ =>
    intro _; rw [valResFracSum.eq_def]
  | loanMut _ _ | loanShr _ _ _ | borrowMut _ _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | symB _ _ =>
    intro h; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at h
  | box inner ih =>
    intro h; rw [valResFracSum.eq_def]
    exact ih F.atInner (by simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h
    simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    rw [valResFracSum.eq_def]; dsimp only
    suffices ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ F' : BorShrFracMap, valResFracSum ownsSnap L F' ℓ_phys g = 0) →
        valResFracSumList ownsSnap L F ℓ_phys k gs = 0 from
      this 0 fs fun f hf F' => ih f hf F' (by
        simp [SymVal.hasNoLoansOrBorrows, Bool.eq_false_iff.mpr (h.1 ⟨f, hf⟩ (List.mem_attach _ _)),
          Bool.eq_false_iff.mpr (h.2 ⟨f, hf⟩ (List.mem_attach _ _))])
    intro k gs; induction gs generalizing k with
    | nil => intro _; rw [valResFracSumList.eq_def]
    | cons g gs ihg =>
      intro hgs; rw [valResFracSumList.eq_def]; dsimp only
      rw [hgs g (.head _) (F.atIdx k), ihg (k + 1) (fun z hz => hgs z (.tail _ hz)), Rat.add_zero]

theorem srj_valSymBShrFracSum_zero_of_noSymB (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ v : SymVal, v.hasNoSymB = true → valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v = 0 := by
  intro v; induction v using SymVal.ind with
  | symB _ _ => intro h; rw [SymVal.hasNoSymB] at h; cases h
  | box _ ih | borrowMut _ _ ih =>
    intro h; rw [valSymBShrFracSum.eq_def]; dsimp only
    exact ih (by rw [SymVal.hasNoSymB] at h; exact h)
  | loanShr _ _ ih =>
    intro h; rw [valSymBShrFracSum.eq_def]; dsimp only
    split
    · rfl
    · exact ih (by rw [SymVal.hasNoSymB] at h; exact h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; rw [SymVal.hasNoSymB] at h
    rw [Bool.not_eq_true', List.any_eq_false] at h
    rw [valSymBShrFracSum.eq_def]; dsimp only
    suffices ∀ gs : List SymVal, (∀ g ∈ gs, valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys g = 0) →
        valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys gs = 0 from
      this fs fun f hf => ih f hf (by
        have hf0 := h ⟨f, hf⟩ (List.mem_attach _ _)
        dsimp only at hf0
        cases hfn : f.hasNoSymB <;> simp [hfn] at hf0 ⊢)
    intro gs; induction gs with
    | nil => intro _; rw [valSymBShrFracSumList.eq_def]
    | cons g gs ihg =>
      intro hgs; rw [valSymBShrFracSumList.eq_def]; dsimp only
      rw [hgs g (.head _), ihg (fun z hz => hgs z (.tail _ hz)), Rat.add_zero]
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
  | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | borrowFake _ | sym _ _ | ignored _ => intro _; rw [valSymBShrFracSum.eq_def]

/-! ### 1.4 `AnonValMutPayloads` No-`borrowMut` & Context-Split Helpers -/

theorem srj_anonValMutPayloads_emp_of_noBorrowMut
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace) :
    ∀ (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
      (∀ ℓ, v.containsBorrowMut ℓ = false) →
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc ⊣⊢@{IProp GF} iprop(emp) := by
  have hlist_emp : ∀ (gs : List SymVal),
      (∀ g ∈ gs, ∀ τ₀ v₀, (∀ ℓ, g.containsBorrowMut ℓ = false) →
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin g τ₀ v₀ ⊣⊢@{IProp GF} iprop(emp)) →
      (∀ g ∈ gs, ∀ ℓ, g.containsBorrowMut ℓ = false) →
      ∀ (τs : List SymTy) (ls : List LLBCVal),
        AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin gs τs ls ⊣⊢@{IProp GF} iprop(emp) := by
    intro gs; induction gs with
    | nil => intro _ _ τs ls; cases τs <;> (rw [AnonValMutPayloadsList.eq_def]; exact .rfl)
    | cons g gs ihg =>
      intro hih hno' τs ls; cases τs with
      | nil => rw [AnonValMutPayloadsList.eq_def]; exact .rfl
      | cons t ts =>
        rw [AnonValMutPayloadsList.eq_def]
        exact (BI.sep_congr (hih g (.head _) t (ls.headD .unit) (hno' g (.head _)))
          (ihg (fun x hx => hih x (.tail _ hx)) (fun x hx => hno' x (.tail _ hx)) ts ls.tail)).trans BI.emp_sep
  intro v τ v_llbc hno
  induction v using SymVal.ind generalizing τ v_llbc with
  | borrowMut ℓ _ =>
    exfalso; have := hno ℓ; simp [SymVal.containsBorrowMut] at this
  | loanShr _ _ _ | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    rw [AnonValMutPayloads_emp_of_leaf env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin trivial τ v_llbc]
    exact .rfl
  | box w ih =>
    have hno' : ∀ ℓ, w.containsBorrowMut ℓ = false := fun ℓ => by simpa [SymVal.containsBorrowMut] using hno ℓ
    induction τ with
    | pattern base _ ihp => rw [AnonValMutPayloads.eq_def]; exact ihp
    | box innerTy => rw [AnonValMutPayloads.eq_def]; exact ih innerTy _ hno'
    | ref _ _ kd => cases kd <;> (rw [AnonValMutPayloads.eq_def]; exact .rfl)
    | _ => rw [AnonValMutPayloads.eq_def]; exact .rfl
  | tuple fs ih =>
    have hno' : ∀ f ∈ fs, ∀ ℓ, f.containsBorrowMut ℓ = false := fun f hf ℓ => Bool.eq_false_iff.mpr fun ht => by
      have hf0 := hno ℓ; simp only [SymVal.containsBorrowMut, List.any_eq_false] at hf0
      exact hf0 ⟨f, hf⟩ (List.mem_attach _ _) ht
    induction τ with
    | pattern base _ ihp => rw [AnonValMutPayloads.eq_def]; exact ihp
    | tuple τs => rw [AnonValMutPayloads.eq_def]; exact hlist_emp fs ih hno' τs _
    | adt id rs ts cs trs =>
      rw [AnonValMutPayloads.eq_def]; dsimp only
      cases structFieldSymTys? krate id rs ts cs trs with
      | none => exact .rfl
      | some fTys => exact hlist_emp fs ih hno' fTys _
    | ref _ _ kd => cases kd <;> (rw [AnonValMutPayloads.eq_def]; exact .rfl)
    | _ => rw [AnonValMutPayloads.eq_def]; exact .rfl
  | variant tyId vid disc fs ih =>
    have hno' : ∀ f ∈ fs, ∀ ℓ, f.containsBorrowMut ℓ = false := fun f hf ℓ => Bool.eq_false_iff.mpr fun ht => by
      have hf0 := hno ℓ; simp only [SymVal.containsBorrowMut, List.any_eq_false] at hf0
      exact hf0 ⟨f, hf⟩ (List.mem_attach _ _) ht
    induction τ with
    | pattern base _ ihp => rw [AnonValMutPayloads.eq_def]; exact ihp
    | adt id rs ts cs trs =>
      rw [AnonValMutPayloads.eq_def]; dsimp only
      split
      · cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
        | none => exact .rfl
        | some vTys => exact hlist_emp fs ih hno' vTys _
      · exact .rfl
    | ref _ _ kd => cases kd <;> (rw [AnonValMutPayloads.eq_def]; exact .rfl)
    | _ => rw [AnonValMutPayloads.eq_def]; exact .rfl
  | array et es ih | slice et es ih =>
    have hno' : ∀ f ∈ es, ∀ ℓ, f.containsBorrowMut ℓ = false := fun f hf ℓ => Bool.eq_false_iff.mpr fun ht => by
      have hf0 := hno ℓ; simp only [SymVal.containsBorrowMut, List.any_eq_false] at hf0
      exact hf0 ⟨f, hf⟩ (List.mem_attach _ _) ht
    induction τ with
    | pattern base _ ihp => rw [AnonValMutPayloads.eq_def]; exact ihp
    | array elemTy _ | slice elemTy =>
      rw [AnonValMutPayloads.eq_def]; exact hlist_emp es ih hno' (es.map fun _ => elemTy) _
    | ref _ _ kd => cases kd <;> (rw [AnonValMutPayloads.eq_def]; exact .rfl)
    | _ => rw [AnonValMutPayloads.eq_def]; exact .rfl

theorem srj_anonValMutPayloads_split_ctx
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (hkrate : env.krate = krate)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    {S : ShrLoanPin T GF Eff pc} (ty : SymTy) :
    ∀ {C : SymValCtx} {τ : SymTy} {v_llbc τ_sub v_sub : _} {repl : LLBCVal → LLBCVal} (v_hole : SymVal),
      OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl →
      C.insideBorrowMut = false → C.insideLoanShr = false →
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin (C.plug (.bot ty)) τ (repl .bot) ∗
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_hole τ_sub v_sub := by
  have hlist_split : ∀ (vs_pre : List LLBCVal) (v_mid : LLBCVal) (vs_post : List LLBCVal)
      (pre post : List SymVal) (C_i : SymValCtx) (τ_pre : List SymTy) (τ_mid : SymTy) (τ_post : List SymTy)
      {τ_sub : SymTy} {v_sub : LLBCVal} {v_hole : SymVal} (repl_i : LLBCVal → LLBCVal),
      τ_pre.length = pre.length → τ_post.length = post.length →
      vs_pre.length = pre.length → vs_post.length = post.length →
      (AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin (C_i.plug v_hole) τ_mid v_mid ⊢@{IProp GF}
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin (C_i.plug (.bot ty)) τ_mid (repl_i .bot) ∗
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_hole τ_sub v_sub) →
      AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
          (pre ++ C_i.plug v_hole :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post) ⊢@{IProp GF}
        AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
          (pre ++ C_i.plug (.bot ty) :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ repl_i .bot :: vs_post) ∗
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_hole τ_sub v_sub := by
    intro vs_pre v_mid vs_post pre post C_i τ_pre τ_mid τ_post τ_sub v_sub v_hole repl_i h1 h2 h3 h4 hstep
    induction pre generalizing vs_pre τ_pre with
    | nil =>
      cases τ_pre with | cons _ _ => simp at h1 | nil => cases vs_pre with | cons _ _ => simp at h3 | nil =>
        simp only [List.nil_append]
        rw [AnonValMutPayloadsList.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloadsList.eq_def]
        dsimp only [List.headD_cons, List.tail_cons]
        iintro ⟨Hmid, Hpost⟩; icases hstep $$ Hmid with ⟨Hbot, Hhole⟩
        isplitr [Hhole]
        · iframe Hbot Hpost
        · iexact Hhole
    | cons p ps ih =>
      cases τ_pre with | nil => simp at h1 | cons t ts => cases vs_pre with | nil => simp at h3 | cons vp vps =>
        simp only [List.cons_append]
        rw [AnonValMutPayloadsList.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloadsList.eq_def]
        dsimp only [List.headD_cons, List.tail_cons]
        iintro ⟨Hp, Hrest⟩
        icases ih vps ts (by simpa using h1) (by simpa using h3) $$ Hrest with ⟨Hrest', Hhole⟩
        isplitr [Hhole]
        · iframe Hp Hrest'
        · iexact Hhole
  intro C τ v_llbc τ_sub v_sub repl v_hole hsh hnb hns
  induction hsh with
  | hole =>
    dsimp only [SymValCtx.plug, id]
    iintro H
    rw [AnonValMutPayloads_emp_of_leaf env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin (v := .bot ty) trivial _ .bot]
    isplitr [H]
    · itrivial
    · iexact H
  | loanShrUnpinned => simp [SymValCtx.insideLoanShr] at hns
  | borrowMut => simp [SymValCtx.insideBorrowMut] at hnb
  | pattern _ _ _ ih =>
    rw [AnonValMutPayloads.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloads.eq_def]
    exact ih hnb hns
  | box _ ih =>
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloads.eq_def]
    exact ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns)
  | @tuple pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post τ_s v_s repl_i h1 h2 h3 h4 _ ih =>
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloads.eq_def]
    exact hlist_split vs_pre v_mid vs_post pre post C_i τ_pre τ_mid τ_post repl_i h1 h2 h3 h4
      (ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns))
  | @struct id rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post τ_s v_s repl_i hst h1 h2 h3 h4 _ ih =>
    have hst' : structFieldSymTys? krate id rs ts cs trs = some (τ_pre ++ τ_mid :: τ_post) := hkrate ▸ hst
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloads.eq_def]
    dsimp only; simp only [hst']
    exact hlist_split vs_pre v_mid vs_post pre post C_i τ_pre τ_mid τ_post repl_i h1 h2 h3 h4
      (ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns))
  | @variant tid vid disc rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post τ_s v_s repl_i hen h1 h2 h3 h4 _ ih =>
    have hent : enumVariantFieldSymTys? krate tid vid disc rs ts cs trs = some (τ_pre ++ τ_mid :: τ_post) := hkrate ▸ hen
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloads.eq_def]
    dsimp only; simp only [beq_self_eq_true, ↓reduceIte, hent]
    exact hlist_split vs_pre v_mid vs_post pre post C_i τ_pre τ_mid τ_post repl_i h1 h2 h3 h4
      (ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns))
  | @array et elemTy' pre post C_i vs_pre v_mid vs_post τ_s v_s repl_i hvp hvpost _ ih =>
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloads.eq_def]
    dsimp only
    have hmap1 : (pre ++ C_i.plug v_hole :: post).map (fun _ => elemTy') =
        List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' := by
      simp [List.map_append, List.map_const']
    have hmap2 : (pre ++ C_i.plug (.bot ty) :: post).map (fun _ => elemTy') =
        List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' := by
      simp [List.map_append, List.map_const']
    rw [hmap1, hmap2]
    exact hlist_split vs_pre v_mid vs_post pre post C_i (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      repl_i (by simp) (by simp) hvp hvpost
      (ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns))
  | @slice et elemTy' pre post C_i vs_pre v_mid vs_post τ_s v_s repl_i hvp hvpost _ ih =>
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloads.eq_def]
    dsimp only
    have hmap1 : (pre ++ C_i.plug v_hole :: post).map (fun _ => elemTy') =
        List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' := by
      simp [List.map_append, List.map_const']
    have hmap2 : (pre ++ C_i.plug (.bot ty) :: post).map (fun _ => elemTy') =
        List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' := by
      simp [List.map_append, List.map_const']
    rw [hmap1, hmap2]
    exact hlist_split vs_pre v_mid vs_post pre post C_i (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      repl_i (by simp) (by simp) hvp hvpost
      (ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns))

theorem srj_anonValMutPayloads_split_anonCtx
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (hkrate : env.krate = krate)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    {S : ShrLoanPin T GF Eff pc} (ty : SymTy) :
    ∀ {C : SymValCtx} {τ : SymTy} {v_llbc τ_sub v_sub : _} {repl : LLBCVal → LLBCVal} (v_hole : SymVal),
      SrjAnonCtxShape env L S C τ v_llbc τ_sub v_sub repl →
      C.insideBorrowMut = false → C.insideLoanShr = false →
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin (C.plug (.bot ty)) τ (repl .bot) ∗
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_hole τ_sub v_sub := by
  have hlist_split : ∀ (vs_pre : List LLBCVal) (v_mid : LLBCVal) (vs_post : List LLBCVal)
      (pre post : List SymVal) (C_i : SymValCtx) (τ_pre : List SymTy) (τ_mid : SymTy) (τ_post : List SymTy)
      {τ_sub : SymTy} {v_sub : LLBCVal} {v_hole : SymVal} (repl_i : LLBCVal → LLBCVal),
      τ_pre.length = pre.length → τ_post.length = post.length →
      vs_pre.length = pre.length → vs_post.length = post.length →
      (AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin (C_i.plug v_hole) τ_mid v_mid ⊢@{IProp GF}
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin (C_i.plug (.bot ty)) τ_mid (repl_i .bot) ∗
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_hole τ_sub v_sub) →
      AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
          (pre ++ C_i.plug v_hole :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post) ⊢@{IProp GF}
        AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
          (pre ++ C_i.plug (.bot ty) :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ repl_i .bot :: vs_post) ∗
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_hole τ_sub v_sub := by
    intro vs_pre v_mid vs_post pre post C_i τ_pre τ_mid τ_post τ_sub v_sub v_hole repl_i h1 _ h3 _ hstep
    induction pre generalizing vs_pre τ_pre with
    | nil =>
      cases τ_pre with | cons _ _ => simp at h1 | nil => cases vs_pre with | cons _ _ => simp at h3 | nil =>
        simp only [List.nil_append]
        rw [AnonValMutPayloadsList.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloadsList.eq_def]
        dsimp only [List.headD_cons, List.tail_cons]
        iintro ⟨Hmid, Hpost⟩; icases hstep $$ Hmid with ⟨Hbot, Hhole⟩
        isplitr [Hhole]
        · iframe Hbot Hpost
        · iexact Hhole
    | cons p ps ih =>
      cases τ_pre with | nil => simp at h1 | cons t ts => cases vs_pre with | nil => simp at h3 | cons vp vps =>
        simp only [List.cons_append]
        rw [AnonValMutPayloadsList.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloadsList.eq_def]
        dsimp only [List.headD_cons, List.tail_cons]
        iintro ⟨Hp, Hrest⟩
        icases ih vps ts (by simpa using h1) (by simpa using h3) $$ Hrest with ⟨Hrest', Hhole⟩
        isplitr [Hhole]
        · iframe Hp Hrest'
        · iexact Hhole
  intro C τ v_llbc τ_sub v_sub repl v_hole hsh hnb hns
  induction hsh with
  | ofShape h0 =>
    exact srj_anonValMutPayloads_split_ctx env ctx bridge hkrate L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin ty v_hole h0 hnb hns
  | pattern _ _ _ ih =>
    rw [AnonValMutPayloads.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloads.eq_def]
    exact ih hnb hns
  | box _ ih =>
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloads.eq_def]
    exact ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns)
  | @tuple pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i h1 h2 h3 h4 _ ih =>
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloads.eq_def]
    exact hlist_split vs_pre v_mid vs_post pre post C_i τ_pre τ_mid τ_post repl_i h1 h2 h3 h4
      (ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns))
  | @struct id rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hst h1 h2 h3 h4 _ ih =>
    have hst' : structFieldSymTys? krate id rs ts cs trs = some (τ_pre ++ τ_mid :: τ_post) := hkrate ▸ hst
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloads.eq_def]
    dsimp only; simp only [hst']
    exact hlist_split vs_pre v_mid vs_post pre post C_i τ_pre τ_mid τ_post repl_i h1 h2 h3 h4
      (ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns))
  | @variant tid vid disc rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hen h1 h2 h3 h4 _ ih =>
    have hent : enumVariantFieldSymTys? krate tid vid disc rs ts cs trs = some (τ_pre ++ τ_mid :: τ_post) := hkrate ▸ hen
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloads.eq_def]
    dsimp only; simp only [beq_self_eq_true, ↓reduceIte, hent]
    exact hlist_split vs_pre v_mid vs_post pre post C_i τ_pre τ_mid τ_post repl_i h1 h2 h3 h4
      (ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns))
  | @array et elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvp hvpost _ ih
  | @slice et elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvp hvpost _ ih
  | @sliceAtArray et elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvp hvpost _ ih =>
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def]; conv => rhs; lhs; rw [AnonValMutPayloads.eq_def]
    dsimp only
    have hmap1 : (pre ++ C_i.plug v_hole :: post).map (fun _ => elemTy') =
        List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' := by
      simp [List.map_append, List.map_const']
    have hmap2 : (pre ++ C_i.plug (.bot ty) :: post).map (fun _ => elemTy') =
        List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' := by
      simp [List.map_append, List.map_const']
    rw [hmap1, hmap2]
    exact hlist_split vs_pre v_mid vs_post pre post C_i (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      repl_i (by simp) (by simp) hvp hvpost
      (ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns))

/-! ### 1.5 `SymHole.write?` & `BoxDerefPtrCoherence` Transport -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_list_append_cons_split {pre₁ post₁ pre₂ post₂ : List SymVal} {a b : SymVal}
    (heq : pre₁ ++ a :: post₁ = pre₂ ++ b :: post₂) (hlt : pre₂.length < pre₁.length) :
    ∃ post₁' : List SymVal, pre₁ = pre₂ ++ b :: post₁' ∧ ∀ a', pre₁ ++ a' :: post₁ = pre₂ ++ b :: (post₁' ++ a' :: post₁) := by
  have htake := congrArg (List.take pre₁.length) heq
  rw [List.take_left' rfl, List.take_append, List.take_of_length_le (Nat.le_of_lt hlt),
    (show pre₁.length - pre₂.length = (pre₁.length - pre₂.length - 1) + 1 by omega), List.take_succ_cons] at htake
  refine ⟨post₂.take (pre₁.length - pre₂.length - 1), htake, fun a' => ?_⟩
  conv => lhs; rw [htake]
  simp only [List.append_assoc, List.cons_append]

/-- Preserving `BoxDerefPtrCoherence` when overwriting a hole `h` with `.bot ty`. -/
theorem srj_boxDerefPtrCoherence_write_bot (env : HiTypeEnv T GF Eff pc)
    (fr : StackFrame (BasicMem T)) (localPty? : LocalId → Option PolyTyId)
    {llbcLoc llbcLoc' : LocalId → LLBCVal} {llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal}
    {Ω Ω₁ Ω' : SymState} {h_upd : SymHole} {ty : SymTy}
    (hwrite : h_upd.write? Ω (.bot ty) = some Ω₁) (halive' : Ω'.boxDerefPtrsAlive)
    (hsub_all : ∀ bp ∈ Ω'.allBoxDerefPtrPlaces, bp ∈ Ω₁.allBoxDerefPtrPlaces)
    (hread_src_pres : ∀ (h_src : SymHole) (bp : SymPlace) (it : SymTy),
      h_src.read? Ω' = some (.boxDerefPtr bp it) → h_src.read? Ω = some (.boxDerefPtr bp it))
    (hres_pres : ∀ (bp : SymPlace) (hb : SymHole) (inner : SymVal),
      ResolvePlace Ω bp hb → hb.read? Ω = some (.box inner) → bp ∈ Ω'.allBoxDerefPtrPlaces →
      ∃ inner', ResolvePlace Ω' bp hb ∧ hb.read? Ω' = some (.box inner'))
    (hll_hb : ∀ (bp : SymPlace) (hb : SymHole) (inner : SymVal) (p_heap : MrPlace) (inner_v : LLBCVal),
      ResolvePlace Ω bp hb → hb.read? Ω = some (.box inner) →
      holeLLBCVal? llbcLoc llbcAnon hb = some (.box p_heap inner_v) →
      ∃ inner_v', holeLLBCVal? llbcLoc' llbcAnon' hb = some (.box p_heap inner_v'))
    (hll_src : ∀ (h_src : SymHole) (bp : SymPlace) (it : SymTy) (p_heap : MrPlace),
      h_src.read? Ω' = some (.boxDerefPtr bp it) →
      holeLLBCVal? llbcLoc llbcAnon h_src = some (.rawPtr p_heap.ptr) →
      holeLLBCVal? llbcLoc' llbcAnon' h_src = some (.rawPtr p_heap.ptr))
    (han : ∀ (u : LLBC.Unnamed) (C : SymValCtx) {inner : SymVal},
      (SymHole.anonHole u C).read? Ω = some (.box inner) → (Ω'.getAnon? u).isSome) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc' llbcAnon' Ω' :=
  BoxDerefPtrCoherence_of_preserve env (fr := fr) (fr' := fr) localPty? halive'
    (fun bp hm => by
      rcases allBoxDerefPtrPlaces_write?_sub hwrite bp (hsub_all bp hm) with hw | hold
      · simp [boxDerefPtrPlacesInVal] at hw
      · exact hold)
    (fun bp hb inner p_heap inner_v hm hres hread hll hraw => by
      obtain ⟨inner', hres', hread'⟩ := hres_pres bp hb inner hres hread hm
      obtain ⟨inner_v', hll'⟩ := hll_hb bp hb inner p_heap inner_v hres hread hll
      exact ⟨inner', inner_v', hres', hread', hll',
        fun h_src it hs' => hll_src h_src bp it p_heap hs' (hraw h_src it (hread_src_pres h_src bp it hs')),
        fun _ _ _ => ⟨rfl, rfl⟩, fun u C hhb => han u C (hhb ▸ hread)⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_symValCtxLLBC?_comp (C₁ C₂ : SymValCtx) (v : LLBCVal) :
    symValCtxLLBC? (C₁.comp C₂) v = (symValCtxLLBC? C₁ v).bind (symValCtxLLBC? C₂) := by
  induction C₁ generalizing v with
  | hole => rfl
  | box _ ih =>
    cases v with | box _ w => exact ih w | _ => rfl
  | borrowMut _ _ ih =>
    cases v with | borrowMut _ w => exact ih w | _ => rfl
  | loanShr _ _ ih =>
    cases v with | loanShr _ w => exact ih w | _ => rfl
  | tuple pre _ _ ih =>
    cases v with | tuple vs => simp only [SymValCtx.comp, symValCtxLLBC?]; cases vs[pre.length]? <;> simp [ih] | _ => rfl
  | array _ pre _ _ ih =>
    cases v with | array vs | slice vs => (simp only [SymValCtx.comp, symValCtxLLBC?]; cases vs[pre.length]? <;> simp [ih]) | _ => rfl
  | slice _ pre _ _ ih =>
    cases v with | array vs | slice vs => (simp only [SymValCtx.comp, symValCtxLLBC?]; cases vs[pre.length]? <;> simp [ih]) | _ => rfl
  | variant _ _ disc pre _ _ ih =>
    cases v with
    | variant disc' vs => simp only [SymValCtx.comp, symValCtxLLBC?]; split; { cases vs[pre.length]? <;> simp [ih] }; rfl
    | _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_boxDerefPtrPlacesInVal_plug_mem (C : SymValCtx) (w : SymVal) (bp : SymPlace)
    (hbp : bp ∈ boxDerefPtrPlacesInVal w) : bp ∈ boxDerefPtrPlacesInVal (C.plug w) := by
  induction C with
  | hole => exact hbp
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, boxDerefPtrPlacesInVal] using ih
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    simp only [SymValCtx.plug, boxDerefPtrPlacesInVal, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    exact ⟨_, by simp, ih⟩

theorem srj_resolvePlace_of_local_read {Ω Ω' : SymState}
    (hrd : ∀ (h₀ : SymHole) (w : SymVal), h₀.isLocal = true → h₀.read? Ω = some w → h₀.read? Ω' = some w) :
    ∀ {bp hb}, ResolvePlace Ω bp hb → ResolvePlace Ω' bp hb
  | _, _, .loc (x := x) (v := v) hx => .loc (by
    have h := hrd (.localHole x .hole) v rfl (by simp [SymHole.read?, SymValCtx.extract?_hole, hx])
    simp only [SymHole.read?, SymValCtx.extract?_hole] at h
    cases hx' : Ω'.getLocal? x with
    | none => simp [hx'] at h
    | some s =>
      cases s with
      | dead _ => simp [hx'] at h
      | live w => simp only [hx', Option.some.injEq] at h; subst h; rfl)
  | _, _, .fieldTuple hbp h1 h2 => .fieldTuple (srj_resolvePlace_of_local_read hrd hbp) (hrd _ _ hbp.isLocal h1) h2
  | _, _, .fieldVariant hbp h1 h2 => .fieldVariant (srj_resolvePlace_of_local_read hrd hbp) (hrd _ _ hbp.isLocal h1) h2
  | _, _, .indexArray hbp h1 h2 => .indexArray (srj_resolvePlace_of_local_read hrd hbp) (hrd _ _ hbp.isLocal h1) h2
  | _, _, .indexSlice hbp h1 h2 => .indexSlice (srj_resolvePlace_of_local_read hrd hbp) (hrd _ _ hbp.isLocal h1) h2
  | _, _, .derefMut hbp h1 => .derefMut (srj_resolvePlace_of_local_read hrd hbp) (hrd _ _ hbp.isLocal h1)
  | _, _, .derefBox hbp h1 => .derefBox (srj_resolvePlace_of_local_read hrd hbp) (hrd _ _ hbp.isLocal h1)
  | _, _, .derefBoxPtr hbp h1 hbox h2 =>
    .derefBoxPtr (srj_resolvePlace_of_local_read hrd hbp) (hrd _ _ hbp.isLocal h1)
      (srj_resolvePlace_of_local_read hrd hbox) (hrd _ _ hbox.isLocal h2)

/-- `BoxDerefPtrCoherence` preservation across `eraseAnon u`. -/
theorem srj_boxDerefPtrCoherence_eraseAnon (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId) (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    {Ω : SymState} {u : LLBC.Unnamed} {v : SymVal} (_hlook : Ω.getAnon? u = some v) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon (Ω.eraseAnon u) := by
  have hsub : ∀ bp ∈ (Ω.eraseAnon u).allBoxDerefPtrPlaces, bp ∈ Ω.allBoxDerefPtrPlaces := fun bp hm => by
    simp only [SymState.allBoxDerefPtrPlaces, SymState.eraseAnon, List.mem_append, List.mem_flatMap] at hm ⊢
    rcases hm with h1 | ⟨⟨u', w⟩, hu', hbp⟩
    · exact Or.inl h1
    · have hu0 := ((Ω.eraseAnon u).getAnon?_eq_some_iff_mem_toList u' w).mpr hu'
      simp only [SymState.eraseAnon, SymState.getAnon?] at hu0
      by_cases huu : u' = u
      · subst huu; simp at hu0
      · have hne : compare u u' ≠ .eq := fun h => huu (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
        rw [Std.ExtTreeMap.getElem?_erase] at hu0; simp only [hne, ↓reduceIte] at hu0
        exact Or.inr ⟨(u', w), (Ω.getAnon?_eq_some_iff_mem_toList u' w).mp hu0, hbp⟩
  have hres_er := @srj_resolvePlace_of_local_read Ω (Ω.eraseAnon u) fun h₀ w hl hw => by
    cases h₀; { exact hw }; simp [SymHole.isLocal] at hl
  have hread_src : ∀ (h_src : SymHole) (bp : SymPlace) (it : SymTy),
      h_src.read? (Ω.eraseAnon u) = some (.boxDerefPtr bp it) →
      h_src.read? Ω = some (.boxDerefPtr bp it) := fun h_src bp it hs => by
    cases h_src with
    | localHole _ _ => exact hs
    | anonHole u' _ =>
      simp only [SymHole.read?, SymState.getAnon?, SymState.eraseAnon] at hs ⊢
      by_cases huu : u' = u
      · subst huu; simp at hs
      · have hne : compare u u' ≠ .eq := fun h => huu (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
        rw [Std.ExtTreeMap.getElem?_erase] at hs; simp only [hne, ↓reduceIte] at hs; exact hs
  change iprop(⌜Ω.boxDerefPtrsAlive⌝ ∗
      [∗list] bp ∈ Ω.allBoxDerefPtrPlaces, BoxDerefPtrTargetCoh env fr localPty? llbcLoc llbcAnon Ω bp) ⊢@{IProp GF}
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon (Ω.eraseAnon u)
  iintro ⟨%halive, #Hlist⟩
  have halive' : (Ω.eraseAnon u).boxDerefPtrsAlive := fun bp hm => by
    obtain ⟨hb, inner, hres, hrb⟩ := halive bp (hsub bp hm); have hloc : hb.isLocal = true := hres.isLocal
    exact ⟨hb, inner, hres_er hres, by cases hb; { exact hrb }; simp [SymHole.isLocal] at hloc⟩
  iapply (BoxDerefPtrCoherence_of_preserve env (fr := fr) (fr' := fr) localPty?
    (llbcLoc := llbcLoc) (llbcAnon := llbcAnon) (llbcLoc' := llbcLoc) (llbcAnon' := llbcAnon)
    halive' hsub (fun bp hb inner p_heap inner_v _ hres hread hll hraw => by
      have hloc : hb.isLocal = true := hres.isLocal
      exact ⟨inner, inner_v, hres_er hres, (by cases hb; { exact hread }; simp [SymHole.isLocal] at hloc), hll,
        fun h_src it hs => hraw h_src it (hread_src h_src bp it hs), fun _ _ _ => ⟨rfl, rfl⟩,
        fun _ _ hhb => by subst hhb; simp [SymHole.isLocal] at hloc⟩))
  unfold BoxDerefPtrCoherence
  isplitr; · { ipureintro; exact halive }
  iexact Hlist

/-! ### 1.6 `findLoanShr?` Uniqueness, `EvalSymVal` / `SymBInnerCoherent` Monotonicity, & Unified 20-Conjunct Transport -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem srj_findLoanShrInList?_isSome :
    ∀ (pre post : List SymVal) (mid : SymVal) (ℓ : LLBC.Loan),
      (findLoanShrInVal? ℓ mid).isSome = true → (findLoanShrInList? ℓ (pre ++ mid :: post)).isSome = true
  | [], _, mid, ℓ, hm => by rw [findLoanShrInList?.eq_def]; cases h : findLoanShrInVal? ℓ mid <;> simp [h] at hm ⊢
  | x :: xs, post, mid, ℓ, hm => by
    rw [findLoanShrInList?.eq_def]; dsimp only; cases h : findLoanShrInVal? ℓ x <;> simp [h]
    have h2 := srj_findLoanShrInList?_isSome xs post mid ℓ hm
    cases hf : findLoanShrInList? ℓ (xs ++ mid :: post) <;> simp [hf] at h2 ⊢

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem srj_findLoanShrInVal?_isSome_of_extract? :
    ∀ (C : SymValCtx) (v : SymVal) {ℓ : LLBC.Loan} {snap : SymVal},
      C.extract? v = some (.loanShr ℓ snap) → (findLoanShrInVal? ℓ v).isSome = true
  | .hole, v, _, _, h => by
    simp only [SymValCtx.extract?_hole, Option.some.injEq] at h; subst h; rw [findLoanShrInVal?.eq_def]; simp
  | .box C, v, _, _, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    rw [findLoanShrInVal?.eq_def]; simp only [Option.isSome_map]
    exact srj_findLoanShrInVal?_isSome_of_extract? C _ h
  | .borrowMut _ C, v, _, _, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    rw [findLoanShrInVal?.eq_def]; simp only [Option.isSome_map]
    exact srj_findLoanShrInVal?_isSome_of_extract? C _ h
  | .loanShr _ C, v, ℓ, _, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    rename_i ℓ₀ _
    split at h <;> try contradiction
    rw [findLoanShrInVal?.eq_def]; dsimp only
    cases hb : (ℓ₀ == ℓ)
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_map]
      exact srj_findLoanShrInVal?_isSome_of_extract? C _ h
    · simp
  | .tuple pre C post, v, ℓ, _, h => by
    cases v <;> simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h <;> try contradiction
    rcases h with ⟨mid, rfl, hm⟩
    rw [findLoanShrInVal?.eq_def]; simp only [Option.isSome_map]
    exact srj_findLoanShrInList?_isSome pre post mid ℓ (srj_findLoanShrInVal?_isSome_of_extract? C mid hm)
  | .variant _ _ _ pre C post, v, ℓ, _, h | .array _ pre C post, v, ℓ, _, h | .slice _ pre C post, v, ℓ, _, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid, rfl, hm⟩
    rw [findLoanShrInVal?.eq_def]; simp only [Option.isSome_map]
    exact srj_findLoanShrInList?_isSome pre post mid ℓ (srj_findLoanShrInVal?_isSome_of_extract? C mid hm)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_count_shrLoansInVal_extract?_eq_succ {ℓ : LLBC.Loan} {snap : SymVal}
    (C : SymValCtx) (v : SymVal) (hex : C.extract? v = some (.loanShr ℓ snap)) :
    1 ≤ (shrLoansInVal v).count ℓ := by
  rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex; rw [count_shrLoansInVal_plug]
  have h1 : (shrLoansInVal (.loanShr ℓ snap)).count ℓ = 1 + (shrLoansInVal snap).count ℓ := by
    simp [shrLoansInVal, collectInVal_loanShr]; omega
  omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem srj_sum_list_append_cons_ge {α : Type} (f : α → Nat)
    (pre₁ pre₂ post₁ post₂ : List α) (m₁ m₂ : α)
    (heq : pre₁ ++ m₁ :: post₁ = pre₂ ++ m₂ :: post₂) (hlt : pre₁.length < pre₂.length) :
    f m₁ + f m₂ ≤ ((pre₂ ++ m₂ :: post₂).map f).sum := by
  have hget := congrArg (·[pre₁.length]?) heq
  simp only [List.getElem?_append_left hlt, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero] at hget
  obtain ⟨a, b, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hget.symm)
  simp only [List.append_assoc, List.cons_append, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem srj_extract?_list_unique {ℓ : LLBC.Loan} {fs : List SymVal}
    (hc : (shrLoansInVal (.tuple fs)).count ℓ ≤ 1)
    {pre₁ pre₂ post₁ post₂ : List SymVal} {mid₁ mid₂ snap₁ snap₂ : SymVal} {C₁ C₂ : SymValCtx}
    (heq : pre₁ ++ mid₁ :: post₁ = pre₂ ++ mid₂ :: post₂) (hfs : fs = pre₁ ++ mid₁ :: post₁)
    (h1 : C₁.extract? mid₁ = some (.loanShr ℓ snap₁)) (h2 : C₂.extract? mid₂ = some (.loanShr ℓ snap₂)) :
    mid₁ = mid₂ ∧ (shrLoansInVal mid₁).count ℓ ≤ 1 := by
  subst hfs
  have hsum : ((pre₁ ++ mid₁ :: post₁).map fun f => (shrLoansInVal f).count ℓ).sum ≤ 1 := by
    simpa [shrLoansInVal, collectInVal_tuple, count_flatMap_eq_sum, List.map_attach_eq_pmap, List.pmap_eq_map] using hc
  have hm1 := srj_count_shrLoansInVal_extract?_eq_succ C₁ mid₁ h1
  have hm2 := srj_count_shrLoansInVal_extract?_eq_succ C₂ mid₂ h2
  have hlen : pre₁.length = pre₂.length := by
    by_cases hlt : pre₁.length < pre₂.length
    · have := srj_sum_list_append_cons_ge (fun f => (shrLoansInVal f).count ℓ) pre₁ pre₂ post₁ post₂ mid₁ mid₂ heq hlt
      rw [← heq] at this; omega
    · by_cases hgt : pre₂.length < pre₁.length
      · have := srj_sum_list_append_cons_ge (fun f => (shrLoansInVal f).count ℓ) pre₂ pre₁ post₂ post₁ mid₂ mid₁ heq.symm hgt
        omega
      · omega
  obtain ⟨_, rfl, _⟩ := append_cons_inj_of_length_eq hlen heq
  exact ⟨rfl, by simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum; omega⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem srj_extract?_loanShr_unique {ℓ : LLBC.Loan} :
    ∀ (C₁ C₂ : SymValCtx) (v snap₁ snap₂ : SymVal),
      (shrLoansInVal v).count ℓ ≤ 1 → C₁.extract? v = some (.loanShr ℓ snap₁) →
      C₂.extract? v = some (.loanShr ℓ snap₂) → snap₁ = snap₂
  | .hole, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    simp only [SymValCtx.extract?_hole, Option.some.injEq] at h1; subst h1
    cases C₂ with
    | hole => simp only [SymValCtx.extract?_hole, Option.some.injEq, SymVal.loanShr.injEq] at h2; exact h2.2
    | loanShr _ C₂' =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      have hp := srj_count_shrLoansInVal_extract?_eq_succ C₂' snap₁ h2
      have hcnt : (shrLoansInVal (.loanShr ℓ snap₁)).count ℓ = 1 + (shrLoansInVal snap₁).count ℓ := by
        simp [shrLoansInVal, collectInVal_loanShr]; omega
      omega
    | _ => simp [SymValCtx.extract?] at h2
  | .box C₁', C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    cases C₂ with
    | box C₂' => exact srj_extract?_loanShr_unique C₁' C₂' _ snap₁ snap₂ (by simpa [shrLoansInVal, collectInVal_box] using hc) h1 h2
    | _ => simp [SymValCtx.extract?] at h2
  | .borrowMut _ C₁', C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    split at h1 <;> try contradiction
    cases C₂ with
    | borrowMut _ C₂' =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      exact srj_extract?_loanShr_unique C₁' C₂' _ snap₁ snap₂ (by simpa [shrLoansInVal, collectInVal_borrowMut] using hc) h1 h2
    | _ => simp [SymValCtx.extract?] at h2
  | .loanShr ℓ₁ C₁', C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i ℓ₀ snap; split at h1 <;> try contradiction
    rename_i hEq; simp only [beq_iff_eq] at hEq; subst hEq
    have hp := srj_count_shrLoansInVal_extract?_eq_succ C₁' snap h1
    have hcnt : (shrLoansInVal (.loanShr ℓ₁ snap)).count ℓ = (if ℓ₁ = ℓ then 1 else 0) + (shrLoansInVal snap).count ℓ := by
      have hplug := count_shrLoansInVal_plug (.loanShr ℓ₁ .hole) snap ℓ
      have hctx : (shrLoansInCtx (.loanShr ℓ₁ .hole)).count ℓ = if ℓ₁ = ℓ then 1 else 0 := by
        change ([ℓ₁]).count ℓ = _; simp only [List.count_cons, List.count_nil, beq_iff_eq]; split <;> omega
      rw [SymValCtx.plug, SymValCtx.plug_hole] at hplug; omega
    have hne : ℓ₁ ≠ ℓ := fun h0 => by subst h0; simp only [↓reduceIte] at hcnt; omega
    cases C₂ with
    | hole => simp only [SymValCtx.extract?_hole, Option.some.injEq, SymVal.loanShr.injEq] at h2; exact absurd h2.1 hne
    | loanShr _ C₂' =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      exact srj_extract?_loanShr_unique C₁' C₂' snap snap₁ snap₂ (by omega) h1 h2
    | _ => simp [SymValCtx.extract?] at h2
  | .tuple pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1 <;> try contradiction
    rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | tuple _ C₂' _ =>
      simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2; rcases h2 with ⟨mid₂, heq, h2'⟩
      obtain ⟨hm, hc'⟩ := srj_extract?_list_unique hc heq rfl h1' h2'; subst hm; exact srj_extract?_loanShr_unique C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2
  | .variant _ _ _ pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    split at h1 <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1; rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | variant _ _ _ _ C₂' _ =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2; rcases h2 with ⟨mid₂, heq, h2'⟩
      obtain ⟨hm, hc'⟩ := srj_extract?_list_unique (by simpa [shrLoansInVal, collectInVal_variant, collectInVal_tuple] using hc) heq rfl h1' h2'
      subst hm; exact srj_extract?_loanShr_unique C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2
  | .array _ pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    split at h1 <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1; rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | array _ _ C₂' _ =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2; rcases h2 with ⟨mid₂, heq, h2'⟩
      obtain ⟨hm, hc'⟩ := srj_extract?_list_unique (by simpa [shrLoansInVal, collectInVal_array, collectInVal_tuple] using hc) heq rfl h1' h2'
      subst hm; exact srj_extract?_loanShr_unique C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2
  | .slice _ pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    split at h1 <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1; rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | slice _ _ C₂' _ =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2; rcases h2 with ⟨mid₂, heq, h2'⟩
      obtain ⟨hm, hc'⟩ := srj_extract?_list_unique (by simpa [shrLoansInVal, collectInVal_slice, collectInVal_tuple] using hc) heq rfl h1' h2'
      subst hm; exact srj_extract?_loanShr_unique C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem srj_extTreeMap_two_keys_sum {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) (cnt : β → Nat) {k₁ k₂ : α} {v₁ v₂ : β}
    (hne : k₁ ≠ k₂) (h1 : m[k₁]? = some v₁) (h2 : m[k₂]? = some v₂) :
    cnt v₁ + cnt v₂ ≤ (m.toList.map fun p => cnt p.2).sum := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem ((Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr h1)
  have hmem2 := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr h2
  rw [hsplit, List.mem_append, List.mem_cons] at hmem2
  rcases hmem2 with hp | heq | hq
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem hp
    rw [hsplit]; simp [List.map_append, List.sum_append]; omega
  · exact absurd (congrArg Prod.fst heq).symm hne
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem hq
    rw [hsplit]; simp [List.map_append, List.sum_append]; omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem srj_uniqueLoanShr_readTarget {Ω : SymState} {ℓ : LLBC.Loan}
    (huniq : Ω.UniqueLoanDefs) {t₁ t₂ : SymReadTarget} {snap₁ snap₂ : SymVal}
    (ht₁ : t₁.isHoleTarget = true) (ht₂ : t₂.isHoleTarget = true)
    (hr₁ : t₁.read? Ω = some (.loanShr ℓ snap₁)) (hr₂ : t₂.read? Ω = some (.loanShr ℓ snap₂)) :
    snap₁ = snap₂ := by
  have h1 := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp huniq ℓ
  rw [SymState.AtMostOneLoanDef, SymState.count_allLoanDefs_eq] at h1
  simp only [count_flatMap_eq_sum] at h1
  have habs_val : ∀ (e : AbsProjEntry) (v : SymVal), e.val? = some v →
      (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := by
    intro e v hv; cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv
    · simp [shrLoansInAbsEntry]
    · simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal_loanShr]
  have habs_idx : ∀ (es : List AbsProjEntry) (idx : Nat) (e : AbsProjEntry), es[idx]? = some e →
      (shrLoansInAbsEntry e).count ℓ ≤ (es.flatMap shrLoansInAbsEntry).count ℓ := by
    intro es idx e he; obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_getElem? he)
    rw [hsp, List.flatMap_append, List.flatMap_cons]; simp [List.count_append]; omega
  cases t₁ with
  | symHole sh₁ =>
    cases sh₁ with
    | localHole x₁ C₁ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr₁
      cases hx₁ : Ω.getLocal? x₁ <;> simp only [hx₁] at hr₁ <;> try contradiction
      rename_i s₁; cases s₁ <;> simp only at hr₁ <;> try contradiction
      rename_i v₁; have hp₁ := srj_count_shrLoansInVal_extract?_eq_succ C₁ v₁ hr₁
      have hloc_le : (shrLoansInVal v₁).count ℓ ≤ (Ω.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum := by
        obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getLocal?_eq_some_iff_mem_toList x₁ _).mp hx₁)
        rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        have hcv : (LocalSlot.live v₁).shrLoans.count ℓ = (shrLoansInVal v₁).count ℓ := rfl
        dsimp only; rw [hcv]; omega
      cases t₂ with
      | symHole sh₂ =>
        cases sh₂ with
        | localHole x₂ C₂ =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₂
          cases hx₂ : Ω.getLocal? x₂ <;> simp only [hx₂] at hr₂ <;> try contradiction
          rename_i s₂; cases s₂ <;> simp only at hr₂ <;> try contradiction
          rename_i v₂; have hp₂ := srj_count_shrLoansInVal_extract?_eq_succ C₂ v₂ hr₂
          by_cases hxx : x₁ = x₂
          · subst hxx; rw [hx₁] at hx₂; injection hx₂ with hs; injection hs with hv; subst hv
            exact srj_extract?_loanShr_unique C₁ C₂ v₁ snap₁ snap₂ (by omega) hr₁ hr₂
          · have h2 := srj_extTreeMap_two_keys_sum Ω.locals (fun s => s.shrLoans.count ℓ) hxx hx₁ hx₂
            have hcv₁ : (LocalSlot.live v₁).shrLoans.count ℓ = (shrLoansInVal v₁).count ℓ := rfl
            have hcv₂ : (LocalSlot.live v₂).shrLoans.count ℓ = (shrLoansInVal v₂).count ℓ := rfl
            rw [hcv₁, hcv₂] at h2; omega
        | anonHole u₂ C₂ =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₂
          cases hu₂ : Ω.getAnon? u₂ <;> simp only [hu₂] at hr₂ <;> try contradiction
          rename_i v₂; have hp₂ := srj_count_shrLoansInVal_extract?_eq_succ C₂ v₂ hr₂
          obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getAnon?_eq_some_iff_mem_toList u₂ _).mp hu₂)
          rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1; omega
      | absHole aid₂ idx₂ C₂ =>
        simp only [SymReadTarget.read?] at hr₂
        cases hfa : Ω.findAbs? aid₂ <;> simp only [hfa] at hr₂ <;> try contradiction
        rename_i A₂; cases he₂ : A₂.entries[idx₂]? <;> simp only [he₂] at hr₂ <;> try contradiction
        rename_i e₂; simp only [Option.bind_eq_some_iff] at hr₂; rcases hr₂ with ⟨v₂, hv₂, hr₂'⟩
        have hp₂ := Nat.le_trans (Nat.le_trans (srj_count_shrLoansInVal_extract?_eq_succ C₂ v₂ hr₂') (habs_val e₂ v₂ hv₂))
          (habs_idx A₂.entries idx₂ e₂ he₂)
        obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa)
        rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1
        dsimp only [shrLoansInAbs] at h1; omega
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₂
    | anonHole u₁ C₁ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr₁
      cases hu₁ : Ω.getAnon? u₁ <;> simp only [hu₁] at hr₁ <;> try contradiction
      rename_i v₁; have hp₁ := srj_count_shrLoansInVal_extract?_eq_succ C₁ v₁ hr₁
      have han_le : (shrLoansInVal v₁).count ℓ ≤ (Ω.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum := by
        obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getAnon?_eq_some_iff_mem_toList u₁ _).mp hu₁)
        rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; dsimp only; omega
      cases t₂ with
      | symHole sh₂ =>
        cases sh₂ with
        | localHole x₂ C₂ =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₂
          cases hx₂ : Ω.getLocal? x₂ <;> simp only [hx₂] at hr₂ <;> try contradiction
          rename_i s₂; cases s₂ <;> simp only at hr₂ <;> try contradiction
          rename_i v₂; have hp₂ := srj_count_shrLoansInVal_extract?_eq_succ C₂ v₂ hr₂
          obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getLocal?_eq_some_iff_mem_toList x₂ _).mp hx₂)
          rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1
          have hcv₂ : (LocalSlot.live v₂).shrLoans.count ℓ = (shrLoansInVal v₂).count ℓ := rfl
          rw [hcv₂] at h1; omega
        | anonHole u₂ C₂ =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₂
          cases hu₂ : Ω.getAnon? u₂ <;> simp only [hu₂] at hr₂ <;> try contradiction
          rename_i v₂; have hp₂ := srj_count_shrLoansInVal_extract?_eq_succ C₂ v₂ hr₂
          by_cases huu : u₁ = u₂
          · subst huu; rw [hu₁] at hu₂; cases hu₂
            exact srj_extract?_loanShr_unique C₁ C₂ v₁ snap₁ snap₂ (by omega) hr₁ hr₂
          · have h2 := srj_extTreeMap_two_keys_sum Ω.anons (fun v => (shrLoansInVal v).count ℓ) huu hu₁ hu₂
            omega
      | absHole aid₂ idx₂ C₂ =>
        simp only [SymReadTarget.read?] at hr₂
        cases hfa : Ω.findAbs? aid₂ <;> simp only [hfa] at hr₂ <;> try contradiction
        rename_i A₂; cases he₂ : A₂.entries[idx₂]? <;> simp only [he₂] at hr₂ <;> try contradiction
        rename_i e₂; simp only [Option.bind_eq_some_iff] at hr₂; rcases hr₂ with ⟨v₂, hv₂, hr₂'⟩
        have hp₂ := Nat.le_trans (Nat.le_trans (srj_count_shrLoansInVal_extract?_eq_succ C₂ v₂ hr₂') (habs_val e₂ v₂ hv₂))
          (habs_idx A₂.entries idx₂ e₂ he₂)
        obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa)
        rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1
        dsimp only [shrLoansInAbs] at h1; omega
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₂
  | absHole aid₁ idx₁ C₁ =>
    simp only [SymReadTarget.read?] at hr₁
    cases hfa₁ : Ω.findAbs? aid₁ <;> simp only [hfa₁] at hr₁ <;> try contradiction
    rename_i A₁; cases he₁ : A₁.entries[idx₁]? <;> simp only [he₁] at hr₁ <;> try contradiction
    rename_i e₁; simp only [Option.bind_eq_some_iff] at hr₁; rcases hr₁ with ⟨v₁, hv₁, hr₁'⟩
    have he1_pos : 1 ≤ (shrLoansInAbsEntry e₁).count ℓ :=
      Nat.le_trans (srj_count_shrLoansInVal_extract?_eq_succ C₁ v₁ hr₁') (habs_val e₁ v₁ hv₁)
    have hp₁ := Nat.le_trans he1_pos (habs_idx A₁.entries idx₁ e₁ he₁)
    have habs_le : (shrLoansInAbs A₁).count ℓ ≤ (Ω.abs.map fun A => (shrLoansInAbs A).count ℓ).sum := by
      obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa₁)
      rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
    rw [shrLoansInAbs] at habs_le
    cases t₂ with
    | symHole sh₂ =>
      cases sh₂ with
      | localHole x₂ C₂ =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr₂
        cases hx₂ : Ω.getLocal? x₂ <;> simp only [hx₂] at hr₂ <;> try contradiction
        rename_i s₂; cases s₂ <;> simp only at hr₂ <;> try contradiction
        rename_i v₂; have hp₂ := srj_count_shrLoansInVal_extract?_eq_succ C₂ v₂ hr₂
        obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getLocal?_eq_some_iff_mem_toList x₂ _).mp hx₂)
        rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1
        have hcv₂ : (LocalSlot.live v₂).shrLoans.count ℓ = (shrLoansInVal v₂).count ℓ := rfl
        rw [hcv₂] at h1; omega
      | anonHole u₂ C₂ =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr₂
        cases hu₂ : Ω.getAnon? u₂ <;> simp only [hu₂] at hr₂ <;> try contradiction
        rename_i v₂; have hp₂ := srj_count_shrLoansInVal_extract?_eq_succ C₂ v₂ hr₂
        obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getAnon?_eq_some_iff_mem_toList u₂ _).mp hu₂)
        rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1; omega
    | absHole aid₂ idx₂ C₂ =>
      simp only [SymReadTarget.read?] at hr₂
      cases hfa₂ : Ω.findAbs? aid₂ <;> simp only [hfa₂] at hr₂ <;> try contradiction
      rename_i A₂; cases he₂ : A₂.entries[idx₂]? <;> simp only [he₂] at hr₂ <;> try contradiction
      rename_i e₂; simp only [Option.bind_eq_some_iff] at hr₂; rcases hr₂ with ⟨v₂, hv₂, hr₂'⟩
      have he2_pos : 1 ≤ (shrLoansInAbsEntry e₂).count ℓ :=
        Nat.le_trans (srj_count_shrLoansInVal_extract?_eq_succ C₂ v₂ hr₂') (habs_val e₂ v₂ hv₂)
      have hp₂ := Nat.le_trans he2_pos (habs_idx A₂.entries idx₂ e₂ he₂)
      by_cases haid : aid₁ = aid₂
      · subst haid; rw [hfa₁] at hfa₂; injection hfa₂ with hA; subst hA
        have hc_abs : (A₁.entries.flatMap shrLoansInAbsEntry).count ℓ ≤ 1 := by omega
        by_cases hidx : idx₁ = idx₂
        · subst hidx; rw [he₁] at he₂; injection he₂ with heq; subst heq
          rw [hv₁] at hv₂; injection hv₂ with hv; subst hv
          exact srj_extract?_loanShr_unique C₁ C₂ v₁ snap₁ snap₂
            (Nat.le_trans (Nat.le_trans (habs_val e₁ v₁ hv₁) (habs_idx A₁.entries idx₁ e₁ he₁)) hc_abs) hr₁' hr₂'
        · have aux : ∀ (es : List AbsProjEntry) (i j : Nat) (x y : AbsProjEntry), i < j →
              es[i]? = some x → es[j]? = some y → (shrLoansInAbsEntry x).count ℓ + (shrLoansInAbsEntry y).count ℓ ≤ (es.flatMap shrLoansInAbsEntry).count ℓ := by
            intro es i j x y hlt hxi hxj
            induction es generalizing i j with
            | nil => simp at hxi
            | cons e es ih =>
              cases i with
              | zero =>
                cases j with
                | zero => omega
                | succ j' =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hxi; subst hxi
                  have := habs_idx es j' y hxj; simp only [List.flatMap_cons, List.count_append]; omega
              | succ i' =>
                cases j with
                | zero => omega
                | succ j' =>
                  have := ih i' j' (by omega) hxi hxj; simp only [List.flatMap_cons, List.count_append]; omega
          by_cases hlt : idx₁ < idx₂
          · have := aux A₁.entries idx₁ idx₂ e₁ e₂ hlt he₁ he₂; omega
          · have := aux A₁.entries idx₂ idx₁ e₂ e₁ (by omega) he₂ he₁; omega
      · obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa₁)
        have hmem₂ := List.mem_of_find?_eq_some hfa₂
        have hid₁ : (A₁.id == aid₁) = true := (List.find?_eq_some_iff_append.mp hfa₁).1
        have hid₂ : (A₂.id == aid₂) = true := (List.find?_eq_some_iff_append.mp hfa₂).1
        have hneA : A₁ ≠ A₂ := fun heq => by subst heq; simp only [beq_iff_eq] at hid₁ hid₂; exact haid (hid₁.symm.trans hid₂)
        rw [hsp, List.mem_append, List.mem_cons] at hmem₂; simp only [shrLoansInAbs] at h1 habs_le
        rcases hmem₂ with hp | heq | hq
        · obtain ⟨c, d, rfl⟩ := List.append_of_mem hp; rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1; omega
        · exact absurd heq.symm hneA
        · obtain ⟨c, d, rfl⟩ := List.append_of_mem hq; rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1; omega
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₂
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₁

theorem srj_findLoanShr?_of_hole_read {krate : Crate} {Ω : SymState}
    (hwf : PartialStateWF krate Ω) {ℓ : LLBC.Loan} {t₀ : SymReadTarget} {snap : SymVal}
    (ht₀ : t₀.isHoleTarget = true) (hread₀ : t₀.read? Ω = some (.loanShr ℓ snap)) :
    ∃ t_res, findLoanShr? Ω ℓ = some t_res ∧ t_res.isHoleTarget = true ∧
      t_res.read? Ω = some (.loanShr ℓ snap) := by
  have hmem_findSome : ∀ {α β : Type} {xs : List α} {f : α → Option β} {y : β},
      xs.findSome? f = some y → ∃ x ∈ xs, f x = some y := by
    intro α β xs f y h; induction xs with
    | nil => simp at h
    | cons x xs ih =>
      simp only [List.findSome?_cons] at h; cases fx : f x with
      | some z => simp [fx] at h; subst h; exact ⟨x, .head _, fx⟩
      | none => simp [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩
  have hfound : ∃ t_res, findLoanShr? Ω ℓ = some t_res ∧ t_res.isHoleTarget = true := by
    unfold findLoanShr?
    split
    · rename_i t₁ heq₁
      obtain ⟨⟨x, _⟩, _, hfx⟩ := hmem_findSome heq₁
      cases hx : Ω.getLocal? x <;> simp only [hx] at hfx <;> try contradiction
      rename_i sl; cases sl <;> simp only [Option.map_eq_some_iff] at hfx <;> try contradiction
      rcases hfx with ⟨_, _, rfl⟩; exact ⟨_, rfl, rfl⟩
    · rename_i heq₁
      split
      · rename_i t₂ heq₂
        obtain ⟨⟨u, _⟩, _, hfu⟩ := hmem_findSome heq₂
        cases hu : Ω.getAnon? u <;> simp only [hu] at hfu <;> try contradiction
        simp only [Option.map_eq_some_iff] at hfu; rcases hfu with ⟨_, _, rfl⟩
        exact ⟨_, rfl, rfl⟩
      · rename_i heq₂
        split
        · rename_i t₃ heq₃
          obtain ⟨A, _, hfA⟩ := hmem_findSome heq₃
          cases hfa : Ω.findAbs? A.id <;> simp only [hfa] at hfA <;> try contradiction
          simp only [Option.map_eq_some_iff] at hfA; rcases hfA with ⟨⟨_, _⟩, _, rfl⟩
          exact ⟨_, rfl, rfl⟩
        · rename_i heq₃
          exfalso
          cases t₀ with
          | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₀
          | symHole h =>
            cases h with
            | localHole x C =>
              simp only [SymReadTarget.read?, SymHole.read?] at hread₀
              cases hx : Ω.getLocal? x <;> simp only [hx] at hread₀ <;> try contradiction
              rename_i sl; cases sl <;> simp only at hread₀ <;> try contradiction
              rename_i v'
              obtain ⟨C', hC'⟩ := Option.isSome_iff_exists.mp (srj_findLoanShrInVal?_isSome_of_extract? C v' hread₀)
              have hf := List.findSome?_eq_none_iff.mp heq₁ (x, .live v') ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v')).mp hx)
              simp [hx, hC'] at hf
            | anonHole u C =>
              simp only [SymReadTarget.read?, SymHole.read?] at hread₀
              cases hu : Ω.getAnon? u <;> simp only [hu] at hread₀ <;> try contradiction
              rename_i v'
              obtain ⟨C', hC'⟩ := Option.isSome_iff_exists.mp (srj_findLoanShrInVal?_isSome_of_extract? C v' hread₀)
              have hf := List.findSome?_eq_none_iff.mp heq₂ (u, v') ((Ω.getAnon?_eq_some_iff_mem_toList u v').mp hu)
              simp [hu, hC'] at hf
          | absHole aid idx C =>
            simp only [SymReadTarget.read?] at hread₀
            cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hread₀ <;> try contradiction
            rename_i A
            have hid : A.id = aid := by simpa [beq_iff_eq] using (List.find?_eq_some_iff_append.mp hfa).1
            have hfa_self : Ω.findAbs? A.id = some A := hid ▸ hfa
            have hnone_sub := List.findSome?_eq_none_iff.mp heq₃ A (List.mem_of_find?_eq_some hfa)
            rw [hfa_self, Option.map_eq_none_iff] at hnone_sub
            clear ht₀
            generalize A.entries = es at hnone_sub hread₀
            generalize (0 : Nat) = k₀ at hnone_sub
            induction es generalizing k₀ idx with
            | nil => cases idx <;> simp at hread₀
            | cons e es ih =>
              cases idx with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.bind_eq_some_iff] at hread₀
                rcases hread₀ with ⟨v, hv, hex⟩
                have his := srj_findLoanShrInVal?_isSome_of_extract? C v hex
                conv at hnone_sub => lhs; whnf
                rw [hv, Option.bind_some] at hnone_sub
                cases hfv : findLoanShrInVal? ℓ v <;> simp [hfv] at his hnone_sub
              | succ j =>
                simp only [List.getElem?_cons_succ] at hread₀
                conv at hnone_sub => lhs; whnf
                cases hv : e.val? with
                | none => rw [hv, Option.bind_none] at hnone_sub; exact ih (k₀ := k₀ + 1) (idx := j) hread₀ hnone_sub
                | some v =>
                  rw [hv, Option.bind_some] at hnone_sub
                  cases hfv : findLoanShrInVal? ℓ v with
                  | none => exact ih (k₀ := k₀ + 1) (idx := j) hread₀ (by simpa [hfv] using hnone_sub)
                  | some _ => simp [hfv] at hnone_sub
  obtain ⟨t_res, hfind, ht_res⟩ := hfound
  rcases findLoanShr?_sound hfind with ⟨_, snap', hread'⟩ | ⟨_, _, heq⟩
  · exact ⟨t_res, hfind, ht_res, (srj_uniqueLoanShr_readTarget hwf.uniqueLoanDefs ht_res ht₀ hread' hread₀) ▸ hread'⟩
  · subst heq; simp [SymReadTarget.isHoleTarget] at ht_res

mutual
  theorem srj_evalSymVal_mono_findLoanShr? {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ_l1 : SymValEnv ctx}
      (hstat : Ω'.staticLoans = Ω.staticLoans)
      (hfind_tr : ∀ ℓ t_loan snap, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
        t_loan.read? Ω = some (.loanShr ℓ snap) →
        ∃ t_loan', findLoanShr? Ω' ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧
          t_loan'.read? Ω' = some (.loanShr ℓ snap)) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ_l1 v τ a →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ_l1 v τ a
    | _, _, _, .bool b => .bool b | _, _, _, .uint uty n u hu => .uint uty n u hu
    | _, _, _, .sint ity n i hi => .sint ity n i hi | _, _, _, .char c => .char c
    | _, _, _, .fnDef hfp heq => .fnDef hfp heq | _, _, _, .boxDerefPtr heqTy heq => .boxDerefPtr heqTy heq
    | _, _, _, .sym hget heqTy heq => .sym hget heqTy heq
    | _, _, _, .symB hget heqTy heq => .symB hget heqTy heq
    | _, _, _, .symSliceAsArray hget heqTy heq => .symSliceAsArray hget heqTy heq
    | _, _, _, .symBSliceAsArray hget heqTy heq => .symBSliceAsArray hget heqTy heq
    | _, _, _, .box h => .box (srj_evalSymVal_mono_findLoanShr? hstat hfind_tr h)
    | _, _, _, .borrowMut h => .borrowMut (srj_evalSymVal_mono_findLoanShr? hstat hfind_tr h)
    | _, _, _, .borrowShrLocal hfind ht hread hsnap =>
      let ⟨_, hf', ht', hr'⟩ := hfind_tr _ _ _ hfind ht hread
      .borrowShrLocal hf' ht' hr' (srj_evalSymVal_mono_findLoanShr? hstat hfind_tr hsnap)
    | _, _, _, .borrowRes hfind ht hread hsnap =>
      let ⟨_, hf', ht', hr'⟩ := hfind_tr _ _ _ hfind ht hread
      .borrowRes hf' ht' hr' (srj_evalSymVal_mono_findLoanShr? hstat hfind_tr hsnap)
    | _, _, _, .borrowShrStatic hsglob hloan heqTy heq => .borrowShrStatic hsglob hloan heqTy heq
    | _, _, _, .borrowShrDynStatic hst hnot hget heqTy heq =>
      .borrowShrDynStatic (by simpa [SymState.getStaticLoan?, hstat] using hst) hnot hget heqTy heq
    | _, _, _, .loanShr h => .loanShr (srj_evalSymVal_mono_findLoanShr? hstat hfind_tr h)
    | _, _, _, .array heq hlen h => .array heq hlen (srj_evalSymValList_mono_findLoanShr? hstat hfind_tr h)
    | _, _, _, .slice heq h => .slice heq (srj_evalSymValList_mono_findLoanShr? hstat hfind_tr h)
    | _, _, _, .arrayAsSlice heq h => .arrayAsSlice heq (srj_evalSymValList_mono_findLoanShr? hstat hfind_tr h)
    | _, _, _, .sliceAsArray heq hlen h => .sliceAsArray heq hlen (srj_evalSymValList_mono_findLoanShr? hstat hfind_tr h)
    | _, _, _, .tuple htup heq ha => .tuple (srj_evalSymValTuple_mono_findLoanShr? hstat hfind_tr htup) heq ha
    | _, _, _, .pattern hb heq => .pattern (srj_evalSymVal_mono_findLoanShr? hstat hfind_tr hb) heq
    | _, _, _, .structAdt hfields htup hpack => .structAdt hfields (srj_evalSymValTuple_mono_findLoanShr? hstat hfind_tr htup) hpack
    | _, _, _, .enumAdt hfields htup hpack => .enumAdt hfields (srj_evalSymValTuple_mono_findLoanShr? hstat hfind_tr htup) hpack

  theorem srj_evalSymValList_mono_findLoanShr? {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ_l1 : SymValEnv ctx}
      (hstat : Ω'.staticLoans = Ω.staticLoans)
      (hfind_tr : ∀ ℓ t_loan snap, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
        t_loan.read? Ω = some (.loanShr ℓ snap) →
        ∃ t_loan', findLoanShr? Ω' ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧
          t_loan'.read? Ω' = some (.loanShr ℓ snap)) :
      ∀ {es : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
        EvalSymValList krate opaqueAdts ctx sglobSig Ω Γ_l1 es elemTy as' →
        EvalSymValList krate opaqueAdts ctx sglobSig Ω' Γ_l1 es elemTy as'
    | _, _, _, .nil elemTy => .nil elemTy
    | _, _, _, .cons hhd htl =>
      .cons (srj_evalSymVal_mono_findLoanShr? hstat hfind_tr hhd)
        (srj_evalSymValList_mono_findLoanShr? hstat hfind_tr htl)

  theorem srj_evalSymValTuple_mono_findLoanShr? {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ_l1 : SymValEnv ctx}
      (hstat : Ω'.staticLoans = Ω.staticLoans)
      (hfind_tr : ∀ ℓ t_loan snap, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
        t_loan.read? Ω = some (.loanShr ℓ snap) →
        ∃ t_loan', findLoanShr? Ω' ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧
          t_loan'.read? Ω' = some (.loanShr ℓ snap)) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω Γ_l1 vs τs tup →
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω' Γ_l1 vs τs tup
    | _, _, _, .nil => .nil
    | _, _, _, .single ha => .single (srj_evalSymVal_mono_findLoanShr? hstat hfind_tr ha)
    | _, _, _, .cons hhd htl =>
      .cons (srj_evalSymVal_mono_findLoanShr? hstat hfind_tr hhd)
        (srj_evalSymValTuple_mono_findLoanShr? hstat hfind_tr htl)
end

theorem srj_symBInnerCoherent_mono_findLoanShr? {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {Γ_l1 : SymValEnv ctx}
    (hstat : Ω'.staticLoans = Ω.staticLoans)
    (hfind_tr : ∀ ℓ t_loan snap, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω = some (.loanShr ℓ snap) →
      ∃ t_loan', findLoanShr? Ω' ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧
        t_loan'.read? Ω' = some (.loanShr ℓ snap)) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      SymBInnerCoherent opaqueAdts ctx sglobSig Ω Γ_l1 snap v_sym τ →
      SymBInnerCoherent opaqueAdts ctx sglobSig Ω' Γ_l1 snap v_sym τ := by
  intro snap v_sym τ hc
  induction snap using SymBInnerSnap.ind generalizing v_sym τ with
  | none => rw [SymBInnerCoherent.eq_def]; trivial
  | shr v_in _ sub _ _ _ ih =>
    rw [SymBInnerCoherent.eq_def] at hc ⊢; dsimp only at hc ⊢
    cases hstr : ovsStripPatternsCore τ <;> simp only [hstr] at hc <;> try trivial
    rename_i _ innerTy kd
    cases kd with
    | Mut => trivial
    | Shared =>
      exact ⟨let ⟨a_in, hev⟩ := hc.1; ⟨a_in, srj_evalSymVal_mono_findLoanShr? hstat hfind_tr hev⟩,
        ih v_in innerTy hc.2⟩
  | fields ss ih =>
    have hl : ∀ ss' fs' τs',
        (∀ s ∈ ss', ∀ vs t, SymBInnerCoherent opaqueAdts ctx sglobSig Ω Γ_l1 s vs t →
          SymBInnerCoherent opaqueAdts ctx sglobSig Ω' Γ_l1 s vs t) →
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω Γ_l1 ss' fs' τs' →
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω' Γ_l1 ss' fs' τs' := fun ss' fs' τs' hm hc' => by
      induction ss' generalizing fs' τs' with
      | nil => cases fs' <;> cases τs' <;> (rw [SymBInnerCoherentList.eq_def]; trivial)
      | cons s ss' ixs =>
        cases fs' with
        | nil => rw [SymBInnerCoherentList.eq_def]; trivial
        | cons f fs' =>
          cases τs' with
          | nil => rw [SymBInnerCoherentList.eq_def]; trivial
          | cons t τs' =>
            rw [SymBInnerCoherentList.eq_def] at hc' ⊢
            exact ⟨hm s (.head _) f t hc'.1, ixs fs' τs' (fun z hz => hm z (.tail _ hz)) hc'.2⟩
    rw [SymBInnerCoherent.eq_def] at hc ⊢
    cases v_sym <;> cases hstr : ovsStripPatternsCore τ <;> simp only [hstr] at hc ⊢ <;> try trivial
    case box.box inner innerTy =>
      cases ss with
      | nil => trivial
      | cons s ss' => cases ss' with | nil => exact ih s (.head _) inner innerTy hc | cons _ _ => trivial
    case borrowMut.ref ℓ inner ρ innerTy k =>
      cases k with
      | Shared => trivial
      | Mut =>
        cases ss with
        | nil => trivial
        | cons s ss' => cases ss' with | nil => exact ih s (.head _) inner innerTy hc | cons _ _ => trivial
    case tuple.tuple fs τs =>
      by_cases hif : (ss.length == fs.length && fs.length == τs.length) = true
      · simp only [hif, ↓reduceIte] at hc ⊢; exact hl ss _ _ ih hc
      · simp only [Bool.not_eq_true] at hif; simp [hif]
    case tuple.adt fs id rs ts cs trs =>
      cases hst : structFieldSymTys? krate id rs ts cs trs with
      | none => trivial
      | some fTys =>
        rw [hst] at hc; dsimp only at hc ⊢
        by_cases hif : (ss.length == fs.length && fs.length == fTys.length) = true
        · simp only [hif, ↓reduceIte] at hc ⊢; exact hl ss _ _ ih hc
        · simp only [Bool.not_eq_true] at hif; simp [hif]
    case variant.adt tyId vid disc fs tyId' rs ts cs trs =>
      by_cases htid : (tyId == tyId') = true
      · simp only [htid, ↓reduceIte] at hc ⊢
        cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => trivial
        | some vTys =>
          rw [hen] at hc; dsimp only at hc ⊢
          by_cases hif : (ss.length == fs.length && fs.length == vTys.length) = true
          · simp only [hif, ↓reduceIte] at hc ⊢; exact hl ss _ _ ih hc
          · simp only [Bool.not_eq_true] at hif; simp [hif]
      · simp only [Bool.not_eq_true] at htid; simp [htid]
    case array.array _ es elemTy' _ =>
      by_cases hif : (ss.length == es.length) = true
      · simp only [hif, ↓reduceIte] at hc ⊢; exact hl ss _ _ ih hc
      · simp only [Bool.not_eq_true] at hif; simp [hif]
    case slice.slice _ es elemTy' =>
      by_cases hif : (ss.length == es.length) = true
      · simp only [hif, ↓reduceIte] at hc ⊢; exact hl ss _ _ ih hc
      · simp only [Bool.not_eq_true] at hif; simp [hif]
    case slice.array _ es elemTy' _ =>
      by_cases hif : (ss.length == es.length) = true
      · simp only [hif, ↓reduceIte] at hc ⊢; exact hl ss _ _ ih hc
      · simp only [Bool.not_eq_true] at hif; simp [hif]

theorem srj_lupd_of_pool_fupd (κ : InstCtx T GF pc SemCtx.empty) (γt : LLBCThreadId) (γf : GName)
    (E F : CoPset) {P : IProp GF} :
    (NaPool γt F -∗ |={E}=> NaPool γt F ∗ P) ⊢@{IProp GF} LUpd1 κ γt γf E F P := by
  unfold LUpd1 LUpd; iintro H Hframe Hpool; imod H $$ Hpool with ⟨Hpool', HP⟩; imodintro; iframe Hframe Hpool' HP

/-- Phase-2 `CharonStateInterpBody` conjuncts except `(OwnLocalSlots, OwnAnonSlots, OwnAnonPolyVals, AnonMutPayloads)`. -/
noncomputable def CharonStateRestNoSlotsP2 (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  iprop(⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ ∗
    ⌜SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans⌝ ∗
    ⌜ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L⌝ ∗
    ⌜CharonWireCoherent Ω env_exec.innerOrigin wit.ectx ∧
      AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω ∧
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec ∧
      (∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true) ∧
      wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins) ∧
      wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit.callShrBag.addrPins) ∧
      CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag ∧
      CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag ∧
      CharonPass6Coh sc γt Ω env_exec wit ∧
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired⌝ ∗
    sc.sglob.inv ∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω ∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ∗
    wit.callShrBag.inv ∗
    wit.ledger.inv ∗
    wit.absLedger.inv ∗
    wit.statRes.inv ∗
    wit.dynStatRes.inv ∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms ∗
    LoanPlaceBounds T wit.loanTy? ∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx wit.opaqueSymBBag)

theorem srj_body_split_slots (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
      OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ∗
      CharonStateRestNoSlotsP2 sc γt fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody CharonStateRestNoSlotsP2
  iintro ⟨%hwf, %hcoh, %hinj, %hex, #Hsglob, Hloc, Han, Hpoly, HanMut, #Hbdp, Hrest⟩
  isplitl [Hloc]; · iexact Hloc
  isplitl [Han]; · iexact Han
  isplitl [Hpoly]; · iexact Hpoly
  isplitl [HanMut]; · iexact HanMut
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact hex
  iframe Hsglob Hbdp Hrest

theorem srj_body_peek_wf (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ ∗ CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody; iintro ⟨%hwf, Hr⟩
  isplitr; · ipureintro; exact hwf
  isplitr; · { ipureintro; exact hwf }
  iexact Hr

private theorem srj_wandListWf_of_abs_eq {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω₁ Ω₂ : SymState} (habs : Ω₂.abs = Ω₁.abs)
    {relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)} :
    ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt),
      CallShrWandsBag.WandListWf Ω₁ ws relays → CallShrWandsBag.WandListWf Ω₂ ws relays
  | [], _ => trivial
  | w :: ws, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    ⟨h1, h2, h3, h4, fun p hp hc => by simpa [habs] using h5 p hp hc,
     h6, h7, fun p hp hnc => by simpa [habs] using h8 p hp hnc, srj_wandListWf_of_abs_eq habs ws h9⟩

/-- Universal 20-conjunct `{extPin}`-preserving `CharonStateRestNoSlotsP2` transport for local/anon
    slot modifications (`eraseAnon`, `weakenToBot`, `moveToAnon`). -/
theorem srj_no_slots_update_withExtPin (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (anonTy?' : LLBC.Unnamed → Option SymTy) (anonApp?' : LLBC.Unnamed → Option TyApp)
    (F_loc' : LocalId → BorShrFracMap) (F_anon' : LLBC.Unnamed → BorShrFracMap)
    (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext Ω')
    (hstat : Ω'.staticLoans = Ω.staticLoans) (habs : Ω'.abs = Ω.abs)
    (hsym_sub : ∀ σ τ, SymStateContainsEnvSymTy Ω' σ τ → SymStateContainsEnvSymTy Ω σ τ)
    (hsymb_sub : ∀ σ τ, SymStateContainsEnvSymBTy Ω' σ τ → SymStateContainsEnvSymBTy Ω σ τ)
    (_hshr_leaf_sub : ∀ ℓ,
      ((∃ x v, Ω'.getLocal? x = some (.live v) ∧ symValContainsBorrowShrLeaf ℓ v) ∨
       (∃ u v, Ω'.getAnon? u = some v ∧ symValContainsBorrowShrLeaf ℓ v)) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrLeaf ℓ v) ∨
      (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrLeaf ℓ v))
    (hshr_ty_sub : ∀ ℓ ty_b,
      ((∃ x v, Ω'.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
       (∃ u v, Ω'.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v)) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
      (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v))
    (hres_ty_sub : ∀ ℓ ty_b,
      ((∃ x v, Ω'.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty_b v) ∨
       (∃ u v, Ω'.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty_b v)) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty_b v) ∨
      (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty_b v))
    (hhost_shr_iff : ∀ ℓ sn, (∃ h : SymHole, h.read? Ω' = some (.loanShr ℓ sn)) ↔ ∃ h : SymHole, h.read? Ω = some (.loanShr ℓ sn))
    (hhost_mut_sub : ∀ ℓ, SymHoleHostedLoanMut Ω' ℓ → SymHoleHostedLoanMut Ω ℓ)
    (hshr_iff : ∀ ℓ_r, SymStateContainsBorrowShr Ω' ℓ_r ↔ SymStateContainsBorrowShr Ω ℓ_r)
    (hsb_has_sub : ∀ σ τ, SymStateHasSymBTy Ω' σ τ → SymStateHasSymBTy Ω σ τ)
    (hsb_Ω_sub : ∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ)
    (hsym_mem_sub : ∀ s ∈ Ω'.allSyms, s ∈ Ω.allSyms)
    (hlmut_sub : ∀ ℓ ty, hasLoanMutAt Ω' ℓ ty → hasLoanMutAt Ω ℓ ty)
    (hall_loans_sub : ∀ ℓ ∈ Ω'.allLoans, ℓ ∈ Ω.allLoans)
    (hext_mut_sub : ∀ ℓ, ExtMutInState sc.ext Ω' ℓ → ExtMutInState sc.ext Ω ℓ)
    (hval_lmut_loc : ∀ ℓ τ₂ x v, loanMutEraseTyCompat Ω ℓ τ₂ = true → Ω'.getLocal? x = some (.live v) → valLoanMutCompat ℓ τ₂ v = true)
    (hval_lmut_an : ∀ ℓ τ₂ u v, loanMutEraseTyCompat Ω ℓ τ₂ = true → Ω'.getAnon? u = some v → valLoanMutCompat ℓ τ₂ v = true)
    (hpin_sub : ∀ ℓ,
      ((∃ x v, Ω'.getLocal? x = some (.live v) ∧ (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true)) ∨
       (∃ u v, Ω'.getAnon? u = some v ∧ (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true))) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true)) ∨
      (∃ u v, Ω.getAnon? u = some v ∧ (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true)))
    (hsb_le : ∀ o L₀ ℓ_p,
      (∀ x v, Ω'.getLocal? x = some (.live v) → valSymBShrFracSum o wit.Γ_symB L₀ ℓ_p v = 0 ∨
        (∃ x₀ v₀, Ω.getLocal? x₀ = some (.live v₀) ∧ valSymBShrFracSum o wit.Γ_symB L₀ ℓ_p v ≤ valSymBShrFracSum o wit.Γ_symB L₀ ℓ_p v₀) ∨
        (∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ valSymBShrFracSum o wit.Γ_symB L₀ ℓ_p v ≤ valSymBShrFracSum o wit.Γ_symB L₀ ℓ_p v₀)) ∧
      (∀ u v, Ω'.getAnon? u = some v → valSymBShrFracSum o wit.Γ_symB L₀ ℓ_p v = 0 ∨
        (∃ x₀ v₀, Ω.getLocal? x₀ = some (.live v₀) ∧ valSymBShrFracSum o wit.Γ_symB L₀ ℓ_p v ≤ valSymBShrFracSum o wit.Γ_symB L₀ ℓ_p v₀) ∨
        (∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ valSymBShrFracSum o wit.Γ_symB L₀ ℓ_p v ≤ valSymBShrFracSum o wit.Γ_symB L₀ ℓ_p v₀)))
    (hsum_eq : ∀ o L₀ ℓ_p,
      stateShrFracSumPhys o sc.env.krate Ω' wit.Γ_symB L₀ F_loc' F_anon' wit.F_abs ℓ_p wit.complSyms =
      stateShrFracSumPhys o sc.env.krate Ω wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms)
    (hres_eq : ∀ o L₀ ℓ_p,
      stateResOnlyFracSum o Ω' L₀ F_loc' F_anon' wit.F_abs ℓ_p =
      stateResOnlyFracSum o Ω L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p)
    (hbdp_upd : BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω')
    (hopaque_pres : ∀ σ τ,
      (∀ h₀ : SymHole, h₀.read? Ω = some (.symB σ τ) → ∃ h' : SymHole, h'.read? Ω' = some (.symB σ τ)) ∧
      (∀ h' : SymHole, h'.read? Ω' = some (.symB σ τ) →
        ∃ h₀ : SymHole, h₀.read? Ω = some (.symB σ τ) ∧
          ∀ v_ll, holeLLBCVal? wit.llbcLoc wit.llbcAnon h₀ = some v_ll →
            holeLLBCVal? llbcLoc' llbcAnon' h' = some v_ll))
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hExtPin :
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    CharonStateRestNoSlotsP2 sc γt fr Ω env_exec wit extPin ⊢@{IProp GF}
      ((OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω' ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt anonTy?' F_anon' llbcAnon' Ω' ∗
        OwnAnonPolyVals sc.env γt anonTy?' anonApp?' llbcAnon' Ω' ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig anonTy?' wit.placePin Ω' env_exec anonApp?' llbcAnon') -∗
        ∃ wit' : CharonStateWit sc γt Ω' env_exec, CharonStateInterpBody sc γt γf fr Ω' env_exec wit' extPin) := by
  iintro Hrest; unfold CharonStateRestNoSlotsP2
  icases Hrest with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
    #Hsglob, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have hfind_tr : ∀ ℓ t_loan snap, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true → t_loan.read? Ω = some (.loanShr ℓ snap) →
      ∃ t_loan', findLoanShr? Ω' ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧ t_loan'.read? Ω' = some (.loanShr ℓ snap) := fun ℓ t_loan snap _ ht hr => by
    obtain ⟨t₀, ht₀, hr₀⟩ : ∃ t₀ : SymReadTarget, t₀.isHoleTarget = true ∧ t₀.read? Ω' = some (.loanShr ℓ snap) := by
      cases t_loan with
      | symHole h => obtain ⟨h', hr'⟩ := (hhost_shr_iff ℓ snap).mpr ⟨h, hr⟩; exact ⟨SymReadTarget.symHole h', rfl, hr'⟩
      | absHole aid idx C => exact ⟨SymReadTarget.absHole aid idx C, rfl, by simpa only [SymReadTarget.read?, SymState.findAbs?, habs] using hr⟩
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
    exact srj_findLoanShr?_of_hole_read hwf'.partialWF ht₀ hr₀
  have hfind_tr_ghost : ∀ ℓ t_loan snap,
      findLoanShr? (Ω.withGhostStaticLoans wit.extShrLoans) ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? (Ω.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap) →
      ∃ t_loan', findLoanShr? (Ω'.withGhostStaticLoans wit.extShrLoans) ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧
        t_loan'.read? (Ω'.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap) := fun ℓ t_loan snap hf ht hr => by
    have hf₀ := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω wit.extShrLoans ℓ ht).mp hf
    have hr₀ : t_loan.read? Ω = some (.loanShr ℓ snap) := (SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht).symm.trans hr
    obtain ⟨t', hf', ht', hr'⟩ := hfind_tr ℓ t_loan snap hf₀ ht hr₀
    exact ⟨t', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω' wit.extShrLoans ℓ ht').mpr hf', ht',
      (SymState.withGhostStaticLoans_readTarget_read? Ω' wit.extShrLoans ht').trans hr'⟩
  have hstat_ghost : (Ω'.withGhostStaticLoans wit.extShrLoans).staticLoans = (Ω.withGhostStaticLoans wit.extShrLoans).staticLoans := by
    simp [SymState.withGhostStaticLoans, hstat]
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω' wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans :=
    { staticSigValid := fun g e hs => by simpa only [SymState.getStaticLoan?, hstat] using hcoh.staticSigValid g e hs
      staticLoansWf := by simpa only [hstat] using hcoh.staticLoansWf
      symCoherent := fun σ τ hc => hcoh.symCoherent σ τ (hsym_sub σ τ hc)
      symBCoherent := fun σ τ hc =>
        match hcoh.symBCoherent σ τ (hsymb_sub σ τ hc) with
        | .inl ⟨e, a, heq, hg, horig, hv, hev⟩ =>
          .inl ⟨e, a, heq, hg, horig, hv, srj_evalSymVal_mono_findLoanShr? hstat_ghost hfind_tr_ghost hev⟩
        | .inr ⟨el, len, e, a_sl, a_arr, heq, hτ, horig, hg, hsl, harr, hlen, hcast, hev⟩ =>
          .inr ⟨el, len, e, a_sl, a_arr, heq, hτ, horig, hg, hsl, harr, hlen, hcast,
            srj_evalSymVal_mono_findLoanShr? hstat_ghost hfind_tr_ghost hev⟩
      symBPlainSymCoherent := fun σ_b e σ τ₀ hσ hg hsym =>
        hcoh.symBPlainSymCoherent σ_b e σ τ₀ (hsb_Ω_sub σ_b hσ) hg hsym
      symBInnerCoherent := fun σ_b e hσ hg =>
        srj_symBInnerCoherent_mono_findLoanShr? hstat_ghost hfind_tr_ghost e.inner e.valSym e.origTy
          (hcoh.symBInnerCoherent σ_b e (hsb_Ω_sub σ_b hσ) hg)
      pinCoherent := fun ℓ_r sn H a w u hr hp =>
        let ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ_r sn H a w u ((hhost_shr_iff ℓ_r sn).mp hr) hp
        ⟨τ_s, hres, a_l1, hrel, srj_evalSymVal_mono_findLoanShr? hstat hfind_tr hev⟩
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ ty_b τ hc heq_r hcar => by
        have hc' : (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
            (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
            (∃ A ∈ Ω.abs, (.borrowShr ℓ ty_b ∈ A.entries) ∨
              (∃ ℓ' v, .loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
              (∃ ℓ' v, .borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)) :=
          hc.elim (fun h1 => (hshr_ty_sub ℓ ty_b (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl))
            fun hr => hr.elim (fun h2 => (hshr_ty_sub ℓ ty_b (Or.inr h2)).elim Or.inl (Or.inr ∘ Or.inl))
              (fun h3 => Or.inr (Or.inr (habs ▸ h3)))
        rcases hcoh.shrLoanSnapEval ℓ ty_b τ hc' heq_r hcar with ⟨t_loan, snap, hf, ht, hr, a, hev⟩ | hglob | hst
        · let ⟨t', hf', ht', hr'⟩ := hfind_tr ℓ t_loan snap hf ht hr
          exact Or.inl ⟨t', snap, hf', ht', hr', a, srj_evalSymVal_mono_findLoanShr? hstat hfind_tr hev⟩
        · exact Or.inr (Or.inl hglob)
        · exact Or.inr (Or.inr (by simpa only [SymState.getStaticLoan?, hstat] using hst))
      resLoanSnapEval := fun ℓ ty_b τ hc heq_r hcar =>
        let ⟨t_loan, snap, hf, ht, hr, a, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ (hres_ty_sub ℓ ty_b hc) heq_r hcar
        let ⟨t', hf', ht', hr'⟩ := hfind_tr ℓ t_loan snap hf ht hr
        ⟨t', snap, hf', ht', hr', a, srj_evalSymVal_mono_findLoanShr? hstat hfind_tr hev⟩ }
  have hinj' : ExtRootLoanMapInj sc.ext Ω' sc.sglob wit.L :=
    os_extRootLoanMapInj_of_sub hinj
      (fun e _ ty h => by simpa [SymState.getStaticLoan?, hstat] using h)
      (fun ℓ h => by
        rcases h with ⟨h, s, hr⟩ | ⟨e, he, hid, hst⟩ | hm | hex
        · obtain ⟨h₀, hr₀⟩ := (hhost_shr_iff ℓ s).mp ⟨h, hr⟩; exact Or.inl ⟨h₀, s, hr₀⟩
        · exact Or.inr (Or.inl ⟨e, he, hid, by simpa [SymState.getStaticLoan?, hstat] using hst⟩)
        · exact Or.inr (Or.inr (Or.inl (hhost_mut_sub ℓ hm)))
        · exact Or.inr (Or.inr (Or.inr (hext_mut_sub ℓ hex))))
      (fun ℓ h => by
        rcases h with ⟨h, s, hr⟩ | hm | hex
        · obtain ⟨h₀, hr₀⟩ := (hhost_shr_iff ℓ s).mp ⟨h, hr⟩; exact Or.inl ⟨h₀, s, hr₀⟩
        · exact Or.inr (Or.inl (hhost_mut_sub ℓ hm))
        · exact Or.inr (Or.inr (hext_mut_sub ℓ hex)))
      (fun ℓ ⟨h, s, hr⟩ => let ⟨h₀, hr₀⟩ := (hhost_shr_iff ℓ s).mp ⟨h, hr⟩; ⟨h₀, s, hr₀⟩)
      (fun ℓ hm => by simpa [AbsHostedLoanShr, habs] using hm)
  have hwire' : CharonWireCoherent Ω' env_exec.innerOrigin wit.ectx :=
    ⟨fun C hC x hx => let ⟨P, hP, h1, h2⟩ := hwire.outerPipeIn_backed C (habs ▸ hC) x hx; ⟨P, habs ▸ hP, h1, h2⟩,
     fun C hC o r τ hm =>
       let ⟨hr, hne, hbk⟩ := hwire.innerIn_backed C (habs ▸ hC) o r τ hm
       ⟨hr, hne, hbk.elim (fun ⟨P, hP, hrest⟩ => Or.inl ⟨P, habs ▸ hP, hrest⟩) (fun ⟨M, hM, hrest⟩ => Or.inr ⟨M, habs ▸ hM, hrest⟩)⟩,
     fun P hP o r τ hm =>
       let ⟨hr, hne, hbk⟩ := hwire.innerOut_backed P (habs ▸ hP) o r τ hm
       ⟨hr, hne, hbk.elim (fun ⟨A, hA, hrest⟩ => Or.inl ⟨A, habs ▸ hA, hrest⟩) (fun ⟨M, hM, hrest⟩ => Or.inr ⟨M, habs ▸ hM, hrest⟩)⟩,
     fun A₁ hA₁ ℓ₁ ty₁ hm1 A₂ hA₂ => hwire.loanMut_origin_ty_compat A₁ (habs ▸ hA₁) ℓ₁ ty₁ hm1 A₂ (habs ▸ hA₂),
     fun A hA => hwire.borrowMut_origin_inj A (habs ▸ hA),
     fun A_o hAo ℓ ty_in hm htb r τ hne hcr hgb ⟨P₀, hP₀, hp, hr⟩ => by
       obtain ⟨P_t, hPt, hp_t, hr_t, hin_t, hex_t⟩ :=
         hwire.innerOut_unsplit_complete_exact A_o (habs ▸ hAo) ℓ ty_in hm htb r τ hne hcr hgb ⟨P₀, habs ▸ hP₀, hp, hr⟩
       exact ⟨P_t, habs ▸ hPt, hp_t, hr_t, hin_t, hex_t⟩,
     fun P hP hcP ℓ v₀ ty₀ hm hpt htb r τ hne hcr hgb ⟨C₀, hC₀, hp, hr⟩ => by
       obtain ⟨C_t, hCt, hp_t, hr_t, hin_t, hex_t⟩ :=
         hwire.innerIn_unreleased_complete_exact P (habs ▸ hP) hcP ℓ v₀ ty₀ hm hpt htb r τ hne hcr hgb ⟨C₀, habs ▸ hC₀, hp, hr⟩
       exact ⟨C_t, habs ▸ hCt, hp_t, hr_t, hin_t, hex_t⟩⟩
  have hsh_tr : ∀ ℓ_r ℓ_p,
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω' wit.Γ_symB wit.L F_loc' F_anon' wit.F_abs ℓ_r ℓ_p wit.complSyms := fun ℓ_r ℓ_p ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩ => by
    have hzero : ∀ v, ((∃ x₀ v₀, Ω.getLocal? x₀ = some (.live v₀) ∧ valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v ≤ valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v₀) ∨
        (∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v ≤ valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v₀)) →
        ¬ SymStateContainsBorrowShr Ω ℓ_r → valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v = 0 := fun v h hshr => by
      have := valSymBShrFracSum_nonneg wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v
      rcases h with ⟨x₀, v₀, hx0, hle⟩ | ⟨u₀, v₀, hu0, hle⟩
      · have hz0 := (hl x₀ v₀ hx0).resolve_right hshr; grind
      · have hz0 := (ha u₀ v₀ hu0).resolve_right hshr; grind
    refine ⟨⟨fun x v hx => by
        by_cases hshr : SymStateContainsBorrowShr Ω ℓ_r
        · exact Or.inr ((hshr_iff ℓ_r).mpr hshr)
        · exact ((hsb_le wit.S.ownsSnapFn wit.L ℓ_p).1 x v hx).elim Or.inl fun h => Or.inl (hzero v h hshr),
      fun u v hu => by
        by_cases hshr : SymStateContainsBorrowShr Ω ℓ_r
        · exact Or.inr ((hshr_iff ℓ_r).mpr hshr)
        · exact ((hsb_le wit.S.ownsSnapFn wit.L ℓ_p).2 u v hu).elim Or.inl fun h => Or.inl (hzero v h hshr),
      fun A hA => (hab A (habs ▸ hA)).imp id (hshr_iff ℓ_r).mpr, hcp.imp id (hshr_iff ℓ_r).mpr⟩,
      ⟨fun ℓ_v hne hL => by
        rw [(show stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω' wit.Γ_symB F_loc' F_anon' wit.F_abs ℓ_v wit.complSyms =
          stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms from hsum_eq _ id ℓ_v)]
        exact (hs ℓ_v hne hL).imp id (hshr_iff ℓ_r).mpr,
       fun ℓ_v hne hL => by rw [hres_eq _ id ℓ_v]; exact hr ℓ_v hne hL⟩⟩
  obtain ⟨ledger', hLed, hsn_led, hled_ent⟩ := os_localLedger_transport_full
    (L₂ := wit.L) (Γ₂ := wit.Γ) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω')
    (F_loc₂ := F_loc') (F_anon₂ := F_anon') (F_abs₂ := wit.F_abs) (cs₂ := wit.complSyms) wit.ledger
    (fun e _ =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy,
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap,
        ownSnapRel := e.ownSnapRel,
        hosted := (hhost_shr_iff e.ℓ_root e.snap).mpr e.hosted,
        hL := e.hL, hS := e.hS, hsum := by rw [hsum_eq]; exact e.hsum,
        hshadow := hsh_tr e.ℓ_root e.ℓ_phys e.hshadow, unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac })
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ ⟨h, sn, hr⟩ => let ⟨h₀, hr₀⟩ := (hhost_shr_iff _ sn).mp ⟨h, hr⟩; ⟨h₀, sn, hr₀⟩)
  obtain ⟨absLedger', hAbsLed, habs_ent⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω')
    (F_loc₂ := F_loc') (F_anon₂ := F_anon') (F_abs₂ := wit.F_abs)
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms) (cancelledSym₂ := wit.callShrBag.cancelledFracSym)
    (fun _ ⟨A, hA, sn, hs⟩ => ⟨A, habs ▸ hA, sn, hs⟩)
    (fun e _ => e.hL) (fun e _ => e.hS)
    (fun e _ _ => let ⟨A, hA, hid, sn, hs⟩ := e.hosted; ⟨A, habs ▸ hA, hid, sn, hs⟩)
    (fun e _ A hA hid hc q hqt => e.hq_tot A (habs ▸ hA) hid hc q hqt)
    (fun e _ => by
      have hsym_eq : stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω' wit.Γ_symB F_loc' F_anon' wit.F_abs e.ℓ_root wit.complSyms =
          stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs e.ℓ_root wit.complSyms :=
        hsum_eq _ id e.ℓ_root
      rw [hsym_eq])
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => by simpa only [SymState.crateStaticView, SymState.getStaticLoan?, hstat] using wit.statRes.inView x hx
      covers := fun ℓ τ hs => wit.statRes.covers ℓ τ (by simpa only [SymState.crateStaticView, SymState.getStaticLoan?, hstat] using hs) }
  obtain ⟨dynStatRes', hDyn⟩ := wit.dynStatRes.transport_congr
    (S₂ := wit.S) (L₂ := wit.L) (vals₂ := env_exec.vals) (Ω₂ := Ω')
    (fun _ _ hs _ => by simpa [SymState.getStaticLoan?, hstat] using hs)
    (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => e.hstat) wit.dynStatRes.statUniq
  have hpin_all' : AllShrRefLoansPinned Ω' wit.Γ_symB wit.S wit.L (ledger'.entries.map (·.snap)) wit.complSyms :=
    ⟨fun x v hx ℓ hlr => (hpin_sub ℓ (Or.inl ⟨x, v, hx, hlr⟩)).elim (fun ⟨x₀, v₀, hx0, hl0⟩ => hpin_all.1 x₀ v₀ hx0 ℓ hl0) (fun ⟨u₀, v₀, hu0, hl0⟩ => hpin_all.2.1 u₀ v₀ hu0 ℓ hl0),
     fun u v hu ℓ hlr => (hpin_sub ℓ (Or.inr ⟨u, v, hu, hlr⟩)).elim (fun ⟨x₀, v₀, hx0, hl0⟩ => hpin_all.1 x₀ v₀ hx0 ℓ hl0) (fun ⟨u₀, v₀, hu0, hl0⟩ => hpin_all.2.1 u₀ v₀ hu0 ℓ hl0),
     fun A hA => hpin_all.2.2.1 A (habs ▸ hA),
     fun σ e hc => hpin_all.2.2.2.1 σ e (hc.imp_left (hsb_Ω_sub σ)),
     hsn_led ▸ hpin_all.2.2.2.2⟩
  have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω' :=
    ⟨fun ℓ e₁ e₂ len ⟨hact, ℓ_a, e_a, l_a, ha_a, hLa⟩ =>
       huns.1 ℓ e₁ e₂ len ⟨hall_loans_sub ℓ hact, ℓ_a, e_a, l_a, hlmut_sub _ _ ha_a, hLa⟩,
     fun ℓ₀ e₀ len₀ hm₀ hU A hA => huns.2.1 ℓ₀ e₀ len₀ (hlmut_sub _ _ hm₀) hU A (habs ▸ hA),
     fun ℓ e₀ len₀ n hm₀ => huns.2.2.1 ℓ e₀ len₀ n (hlmut_sub _ _ hm₀),
     fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 => huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ (hlmut_sub _ _ h1) (hlmut_sub _ _ h2)⟩
  have hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω' wit.Γ wit.Γ_symB wit.vals_symB env_exec :=
    ⟨fun s hs => hsbLeaf.1 s (hsym_mem_sub s hs),
     fun ℓ ty hst => hsbLeaf.2.1 ℓ ty (by simpa [SymState.getStaticLoan?, hstat] using hst),
     fun σ e hσ hg => hsbLeaf.2.2 σ e (hsb_Ω_sub σ hσ) hg⟩
  have hqret' : ∀ e' ∈ ledger'.entries, e'.q_ret.isSome = true := fun e' he' => by
    obtain ⟨e, he, rfl⟩ := hled_ent e' he'; exact hqret e he
  have hlocSide' : wit.localShrSide.Covers ledger' (some wit.callShrBag.addrPins) :=
    hlocSide.transport_ledger fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hled_ent e' he'
      exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) :=
    ⟨fun p' hp' => by
      simp only [List.mem_map] at hp'; rcases hp' with ⟨e', he', rfl⟩
      obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_ent e' he'
      obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide.lookup (List.mem_map_of_mem he)
      exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩,
     habsSide.2⟩
  have hfAbsFree' : CallShrWandsBag.fAbsFreeCoherent Ω' wit.F_abs wit.F_abs_free wit.callShrBag :=
    ⟨fun w hw p hp hnc => let ⟨A, hA, rest⟩ := hfAbsFree.1 w hw p hp hnc; ⟨A, habs ▸ hA, rest⟩,
     ⟨hfAbsFree.2.1.1, fun r hr =>
       ⟨fun hc => (hfAbsFree.2.1.2 r hr).1 ((mem_allLoans_iff_containsLoan Ω r.ℓ_root).mp
          (hall_loans_sub r.ℓ_root ((mem_allLoans_iff_containsLoan Ω' r.ℓ_root).mpr hc))),
        (hfAbsFree.2.1.2 r hr).2⟩⟩,
     habs ▸ hfAbsFree.2.2.1, srj_wandListWf_of_abs_eq habs wit.callShrBag.wands hfAbsFree.2.2.2⟩
  irevert Hdag; unfold InterpAbsDag
  iintro ⟨%⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
  have hdag_pred' : EdgeResCtxWF Ω' wit.ectx ∧ HandoffEdgesWF Ω' wit.edges ∧ HiEnvEraseCoherent sc.env sc.ctx sc.bridge ∧
      ProjSlotTyCoherent Ω' ∧ MutLoanSlotTyCoherent sc.env wit.L wit.U Ω' ∧
      SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ Ω'.allLoans) ∧
      (∀ aid, Ω'.AbsIdFresh aid → env_exec.backs aid = fun _ => pure (SlotValMap.empty sc.ctx)) ∧
      (∀ ℓ ∈ Ω'.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) ∧
      (∀ A ∈ Ω'.abs, ∀ o r τ, (o, r, τ) ∈ wit.ectx.innerIn A.id ++ wit.ectx.innerOut A.id ++ wit.ectx.outerPipeIn A.id ++ wit.ectx.outerPipeOut A.id → o ∈ env_exec.usedOrigins) ∧
      (∀ A ∈ Ω'.abs, ∀ k ∈ wit.ectx.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env_exec.usedOrigins) :=
    ⟨⟨habs ▸ hwc_d.1, hwc_d.2.1, fun P hP => let ⟨hn, hf⟩ := hwc_d.2.2.1 P (habs ▸ hP); ⟨hn, fun cid => (hf cid).trans ⟨fun ⟨C, hC, hr⟩ => ⟨C, habs ▸ hC, hr⟩, fun ⟨C, hC, hr⟩ => ⟨C, habs ▸ hC, hr⟩⟩⟩,
      fun P hP k hk => let ⟨h1, h2, h3⟩ := hwc_d.2.2.2.1 P (habs ▸ hP) k hk; ⟨h1, fun B hB => h2 B (habs ▸ hB), fun B hB => h3 B (habs ▸ hB)⟩,
      habs ▸ hwc_d.2.2.2.2.1, habs ▸ hwc_d.2.2.2.2.2.1,
      fun A hA B hB => hwc_d.2.2.2.2.2.2.1 A (habs ▸ hA) B (habs ▸ hB),
      fun aid ha => hwc_d.2.2.2.2.2.2.2 aid (fun ⟨B, hB, hid⟩ => ha ⟨B, habs ▸ hB, hid⟩)⟩,
     fun e he => let ⟨h1, ⟨P, hP, hp⟩, ⟨C, hC, hc⟩⟩ := hwe_d e he; ⟨h1, ⟨P, habs ▸ hP, hp⟩, ⟨C, habs ▸ hC, hc⟩⟩, hEnv_d,
     fun σ r τ₁ τ₂ h1 h2 =>
       have hsub_p : ∀ τ, SymStateProjTyAt Ω' σ r τ → SymStateProjTyAt Ω σ r τ := fun τ hp =>
         hp.elim (fun ⟨A, hA, e, he, hm⟩ => Or.inl ⟨A, habs ▸ hA, e, he, hm⟩) (fun ⟨hb, hr⟩ => Or.inr ⟨hsb_has_sub σ τ hb, hr⟩)
       hcoh_d σ r τ₁ τ₂ (hsub_p τ₁ h1) (hsub_p τ₂ h2),
     fun A₁ hA₁ e₁ he₁ ℓ v he hv =>
       let ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut_d A₁ (habs ▸ hA₁) e₁ he₁ ℓ v he hv
       ⟨τ₂, hpt, by
         have hcomp₀ := hcomp
         unfold loanMutEraseTyCompat at hcomp ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
         refine ⟨⟨fun ⟨x, sl⟩ hm => by cases sl with | dead _ => rfl | live w => exact hval_lmut_loc ℓ τ₂ x w hcomp₀ ((Ω'.getLocal?_eq_some_iff_mem_toList x (.live w)).mpr hm),
           fun ⟨u, w⟩ hm => hval_lmut_an ℓ τ₂ u w hcomp₀ ((Ω'.getAnon?_eq_some_iff_mem_toList u w).mpr hm)⟩, habs ▸ hcomp.2⟩,
        hwf_sl, fun ty hty => hmatch ty (hlmut_sub ℓ ty hty)⟩,
     ⟨fun k τ₁ τ₂ hact => hsr_d.1 k τ₁ τ₂ (fun ℓ hk => hall_loans_sub ℓ (hact ℓ hk)),
      fun ℓ e₁ e₂ len hact => hsr_d.2 ℓ e₁ e₂ len (hall_loans_sub ℓ hact)⟩,
     fun aid ha => hfr_d aid (fun ⟨B, hB, hid⟩ => ha ⟨B, habs ▸ hB, hid⟩),
     fun ℓ hℓ => hio_d ℓ (hall_loans_sub ℓ hℓ), habs ▸ hwu_d, habs ▸ hru_d⟩
  let wit' : CharonStateWit sc γt Ω' env_exec :=
    { wit with
      anonTy? := anonTy?'
      anonApp? := anonApp?'
      F_loc := F_loc'
      F_anon := F_anon'
      llbcLoc := llbcLoc'
      llbcAnon := llbcAnon'
      ledger := ledger'
      absLedger := absLedger'
      statRes := statRes'
      dynStatRes := dynStatRes'
      slotResWit := wit.slotResWit }
  have hp6' : CharonPass6Coh sc γt Ω' env_exec wit' :=
    { slotResWitSome := hp6.slotResWitSome
      ledgerPolyCompat := fun e' he' => by obtain ⟨e, he, rfl⟩ := hled_ent e' he'; exact hp6.ledgerPolyCompat e he
      absShrAligned := fun B hB ℓ sn hsn => hp6.absShrAligned B (habs ▸ hB) ℓ sn hsn
      endableFlatMut := fun B hB hce ℓ v₀ ty₀ hm => hp6.endableFlatMut B (habs ▸ hB) hce ℓ v₀ ty₀ hm
      opaqueBagCoh := ⟨hp6.opaqueBagCoh.1, fun e he =>
        let ⟨hid, ⟨h₀, hr₀⟩, hu⟩ := hp6.opaqueBagCoh.2 e he
        ⟨hid, (hopaque_pres e.σ _).1 h₀ hr₀, fun h' τ' hr' =>
          let ⟨h₁, hr₁, hll_tr⟩ := (hopaque_pres e.σ τ').2 h' hr'
          let ⟨hτ, hll₁⟩ := hu h₁ τ' hr₁
          ⟨hτ, hll_tr e.v_llbc hll₁⟩⟩⟩ }
  iintro ⟨Hloc', Han', Hpoly', HanMut'⟩; iexists wit'; unfold CharonStateInterpBody
  isplitr; · { ipureintro; exact hwf' }
  isplitr; · { ipureintro; exact hcoh' }
  isplitr; · { ipureintro; exact hinj' }
  isplitr; · { ipureintro; exact ⟨hwire', hpin_all', huns', hsbLeaf', hqret', hlocSide', habsSide', hsymBFree, hfAbsFree', hp6', hExtPin hextPin⟩ }
  isplitr; · iexact Hsglob
  isplitl [Hloc']; · iexact Hloc'
  isplitl [Han']; · iexact Han'
  isplitl [Hpoly']; · iexact Hpoly'
  isplitl [HanMut']; · iexact HanMut'
  isplitr; · iapply hbdp_upd; iexact Hbdp
  isplitl [HdagL]; · unfold InterpAbsDag; isplitr; · { ipureintro; exact hdag_pred' }; rw [habs]; iexact HdagL
  isplitl [HshrDag]
  · irevert HshrDag; unfold InterpAbsShrDagEager
    iintro ⟨%⟨hnd_r, hmem_r, hfr_r⟩, Hl⟩
    isplitr; · { ipureintro; exact ⟨habs ▸ hnd_r, habs ▸ hmem_r, fun aid ha => hfr_r aid (fun ⟨B, hB, hid⟩ => ha ⟨B, habs ▸ hB, hid⟩)⟩ }
    rw [habs]; iexact Hl
  isplitl [Hbag]; · iexact Hbag
  isplitl [Hled]; · iapply hLed; iexact Hled
  isplitl [HabsLed]; · iapply hAbsLed; iexact HabsLed
  isplitl [Hstat]; · dsimp only [StaticShrLoanReserve.inv, wit', statRes']; iexact Hstat
  isplitl [Hdyn]; · iapply hDyn; iexact Hdyn
  iframe Hcomp Hlb Hret

end JoinAndConservationHelpers

end Aeneas.IrisWP
