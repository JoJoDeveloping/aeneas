/-
  Phase-2 Mid-Layer Preservation & Deposit Helpers for `ReorgOneWithEnv.endAbsFlat` (`M51` Part 2a,
  `Aeneas.IrisWP.ReorgSoundEndAbsFlatStep`).

  Imports `ReorgSoundEndAbsFlatCore` and `OwnStateLedger`. Exported cleanly into
  `ReorgSoundEndAbsFlat` so every file stays `≤ 3,450` LoC (`0` banned tokens):
  - **Section 1**: `reaf_ledger_deposit_list` & `reaf_absLedger_deposit_list`.
  - **Section 2**: `reaf_symEnvCoherence_pres`, `reaf_extract_outSyms_hi`,
      `reaf_finalize_outSyms_ownVal`, `reaf_newAnons_interp_and_sums_modeA`,
      `reaf_alloc_newAnons_ownAnonSlots`, `reaf_extRootLoanMapInj_pres`,
      `reaf_wireCoherent_pres`, `reaf_interpAbsShrDagEager_removeAbs`,
      `reaf_interpAbsShrDagEager_endAbs_step`.
  - **Section 3**: `reaf_interpAbsEntriesF_to_ownAbsShrEntryEager_nil`,
      `reaf_allShrRefLoansPinned_pres`, `reaf_symBLeafCoherent_pres`, `reaf_rootShrShadowed_pres`,
      `reaf_ownAnonPolyVals_alloc_newAnons`, `reaf_absLedger_pbSum_deposit`,
      `reaf_alloc_newAnons_anonMutPayloads`, `reaf_unsizeReadyInv_pres`,
      `reaf_boxDerefPtrCoherence_pres`, `reaf_dynStaticShrLoanReserve_pres`,
      `reaf_symBInner_containsPlainSymTy_of_containsPlainSym`, `reaf_ownLocalSlots_pres`.
  - **Section 4**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.ReorgSoundEndAbsFlatCore
import Proofs.Aeneas.IrisWP.OwnStateLedger

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl TraitRef VariantDecl FieldDecl)
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `LocalShrLoanLedger` & `AbsShrLoanLedger` Token Deposit Helpers -/

section LedgerDeposits

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem reaf_ledger_deposit_list
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω Ω' : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    (f : LLBC.Loan → Rat) (hf_nn : ∀ ℓ_p, 0 ≤ f ℓ_p)
    (hcons : ∀ ℓ_phys,
      stateShrFracSumPhys S.ownsSnapFn env.krate Ω' Γ_symB L F_loc F_anon' F_abs' ℓ_phys complSyms + f ℓ_phys =
      stateShrFracSumPhys S.ownsSnapFn env.krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms)
    (hsh_pres : ∀ ℓ_r ℓ_p,
      RootShrShadowed env.krate S.ownsSnapFn Ω Γ_symB L F_loc F_anon F_abs ℓ_r ℓ_p complSyms →
      RootShrShadowed env.krate S.ownsSnapFn Ω' Γ_symB L F_loc F_anon' F_abs' ℓ_r ℓ_p complSyms)
    (hhost_pres : ∀ ℓ_r snap, (∃ h : SymHole, h.read? Ω = some (.loanShr ℓ_r snap)) →
      ∃ h' : SymHole, h'.read? Ω' = some (.loanShr ℓ_r snap))
    (hsnB : ∀ σ eb, Γ_symB.get? σ = some eb →
      ∀ σ', (eb.valSym.containsSym σ' = true ∨ eb.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') :
    ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)),
      (∀ e ∈ xs, ∀ σ, e.snap.containsSym σ = true → Γ'.get? σ = Γ.get? σ) →
      ([∗list] ℓ_p ∈ (xs.map (·.ℓ_phys)).filter (fun ℓ_p => decide (0 < f ℓ_p)),
          reafOptPinTok S γt ℓ_p (f ℓ_p)) -∗
      ([∗list] e ∈ xs, e.retTok) -∗
      ∃ xs' : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ' Γ_symB S γt Ω' F_loc F_anon' F_abs' complSyms),
        ⌜xs'.map (·.ℓ_root) = xs.map (·.ℓ_root) ∧ xs'.map (·.snap) = xs.map (·.snap) ∧
          (∀ e' ∈ xs', ∃ e ∈ xs,
            e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
            e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧
            e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v) ∧
            (e.q_ret.isSome = true → e'.q_ret.isSome = true))⌝ ∗
        ([∗list] e' ∈ xs', e'.retTok)
  | [], _ => by
    iintro _ _; iexists []; isplitr; · ipureintro; exact ⟨rfl, rfl, fun _ h => by cases h⟩
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
  | e :: xs, hsn => by
    iintro Htoks Hrets; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hrets with ⟨He, Htl⟩
    have hown_snap : ∀ v', e.ownSnapRel v' ⊢@{IProp GF} OwnValLoanFrac env L Γ' Γ_symB S γt e.F_snap e.snap e.τ_snap v' := fun v' =>
      (e.ownSnapToFrac v').trans (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun σ hs => (hsn e (.head _) σ hs).symm)
        (fun _ _ => rfl) (fun σ eb _ hgb => ⟨fun _ _ => rfl, fun σ' h' => (hsnB σ eb hgb σ' h').symm, fun _ _ => rfl⟩)
        (fun _ _ => rfl) (fun _ _ => rfl)).1
    by_cases hpos : 0 < f e.ℓ_phys
    · irevert Htoks; simp only [List.map_cons, reaf_pos_filter_cons, hpos, ↓reduceIte]; iintro Htoks
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Htoks with ⟨Hpin_tok, Htoks_tl⟩
      icases reaf_ledger_deposit_list f hf_nn hcons hsh_pres hhost_pres hsnB xs (fun x hx => hsn x (.tail _ hx)) $$ Htoks_tl Htl with ⟨%xs', %⟨hmr, hms, hcov⟩, Hxs'⟩
      let q_add : Qp := ⟨f e.ℓ_phys, hpos⟩
      have hpin_eq : reafOptPinTok S γt e.ℓ_phys (f e.ℓ_phys) = e.pin.tokOf γt q_add e.ℓ_phys := by
        simp [reafOptPinTok, hpos, e.hS]; rfl
      let e' : LocalShrLoanLedgerEntry T GF Eff pc env L Γ' Γ_symB S γt Ω' F_loc F_anon' F_abs' complSyms :=
        { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy, place := e.place, ℓ_phys := e.ℓ_phys
          pin := e.pin, q_ret := some (match e.q_ret with | some q => q + q_add | none => q_add), F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
          hosted := hhost_pres e.ℓ_root e.snap e.hosted, hL := e.hL, hS := e.hS
          hsum := by have hs := e.hsum; have hc := hcons e.ℓ_phys; cases hqr : e.q_ret <;> simp [hqr, optQpVal, q_add] at hs ⊢ <;> grind
          hshadow := hsh_pres e.ℓ_root e.ℓ_phys e.hshadow, unshareWand := e.unshareWand, ownSnapToFrac := hown_snap }
      iexists (e' :: xs'); isplitr
      · ipureintro; refine ⟨congrArg (e.ℓ_root :: ·) hmr, congrArg (e.snap :: ·) hms, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htl'; exact ⟨e, .head _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), fun _ => rfl⟩
        exact let ⟨y, hy, h⟩ := hcov x htl'; ⟨y, .tail _ hy, h⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitr [Hxs']
      · irevert Hpin_tok He; unfold LocalShrLoanLedgerEntry.retTok; dsimp only [e']; rw [hpin_eq]; iintro Hpin_tok He
        cases hqr : e.q_ret with | none => iexact Hpin_tok | some q =>
          dsimp only; iapply ((e.pin.instFractionalTokOf γt e.ℓ_phys).fractional q q_add).2; iframe He Hpin_tok
      · iexact Hxs'
    · irevert Htoks; simp only [List.map_cons, reaf_pos_filter_cons, hpos, ↓reduceIte]; iintro Htoks
      have hf0 : f e.ℓ_phys = 0 := reaf_optPinTok_nonneg_of_not_pos (hf_nn e.ℓ_phys) hpos
      icases reaf_ledger_deposit_list f hf_nn hcons hsh_pres hhost_pres hsnB xs (fun x hx => hsn x (.tail _ hx)) $$ Htoks Htl with ⟨%xs', %⟨hmr, hms, hcov⟩, Hxs'⟩
      let e' : LocalShrLoanLedgerEntry T GF Eff pc env L Γ' Γ_symB S γt Ω' F_loc F_anon' F_abs' complSyms :=
        { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy, place := e.place, ℓ_phys := e.ℓ_phys
          pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
          hosted := hhost_pres e.ℓ_root e.snap e.hosted, hL := e.hL, hS := e.hS
          hsum := by have hs := e.hsum; have hc := hcons e.ℓ_phys; rw [hf0, Rat.add_zero] at hc; rw [hc]; exact hs
          hshadow := hsh_pres e.ℓ_root e.ℓ_phys e.hshadow, unshareWand := e.unshareWand, ownSnapToFrac := hown_snap }
      iexists (e' :: xs'); isplitr
      · ipureintro; refine ⟨congrArg (e.ℓ_root :: ·) hmr, congrArg (e.snap :: ·) hms, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htl'; exact ⟨e, .head _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), fun h => h⟩
        exact let ⟨y, hy, h⟩ := hcov x htl'; ⟨y, .tail _ hy, h⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [He]
      · irevert He; unfold LocalShrLoanLedgerEntry.retTok; dsimp only [e']; iintro He; iexact He
      · iexact Hxs'

theorem reaf_absLedger_deposit_list
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω Ω' : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)}
    {complSyms : List SymId} {cancelledSym cancelledSym' : LLBC.Loan → Rat}
    (f_sym : LLBC.Loan → Rat) (hf_nn : ∀ ℓ_r, 0 ≤ f_sym ℓ_r)
    (hcanc : ∀ ℓ_r, AbsHostedLoanShr Ω ℓ_r → cancelledSym' ℓ_r = cancelledSym ℓ_r)
    (hcons : ∀ ℓ_root,
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω' Γ_symB F_loc F_anon' F_abs' ℓ_root complSyms +
        f_sym ℓ_root =
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω Γ_symB F_loc F_anon F_abs ℓ_root complSyms)
    (hhost : ∀ e_aid ℓ_r, (∃ A ∈ Ω.abs, A.id = e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ A.entries) →
      ∃ A' ∈ Ω'.abs, A'.id = e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ A'.entries)
    (hqt : ∀ e_aid ℓ_r q_tot,
      (∀ A ∈ Ω.abs, A.id = e_aid → A.canEnd = true → ∀ q, shrReqsLookup (shrReqs e_aid) ℓ_r = some q → q = q_tot) →
      ∀ A ∈ Ω'.abs, A.id = e_aid → A.canEnd = true → ∀ q, shrReqsLookup (shrReqs' e_aid) ℓ_r = some q → q = q_tot) :
    ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)),
      ([∗list] p ∈ (xs.map fun e => (e.ℓ_root, e.ℓ_phys)).filter (fun p => decide (0 < f_sym p.1)),
          reafOptPinTok S γt p.2 (f_sym p.1)) -∗
      ([∗list] e ∈ xs, e.retTok) -∗
      ∃ xs' : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω' F_loc F_anon' F_abs' shrReqs' complSyms cancelledSym'),
        ⌜xs'.map (·.ℓ_root) = xs.map (·.ℓ_root) ∧
          (∀ e' ∈ xs', ∃ e ∈ xs, e'.aid = e.aid ∧ e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin)⌝ ∗
        ([∗list] e' ∈ xs', e'.retTok)
  | [] => by
    iintro _ _; iexists []; isplitr; · ipureintro; exact ⟨rfl, fun _ h => by cases h⟩
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: xs => by
    iintro Htoks Hrets; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hrets with ⟨He, Htl⟩
    by_cases hpos : 0 < f_sym e.ℓ_root
    · have hfil : (((e :: xs).map fun e => (e.ℓ_root, e.ℓ_phys)).filter (fun p => decide (0 < f_sym p.1))) =
          (e.ℓ_root, e.ℓ_phys) :: ((xs.map fun e => (e.ℓ_root, e.ℓ_phys)).filter (fun p => decide (0 < f_sym p.1))) := by simp [List.map_cons, hpos]
      irevert Htoks; rw [hfil]; iintro Htoks; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Htoks with ⟨Hpin_tok, Htoks_tl⟩
      icases reaf_absLedger_deposit_list f_sym hf_nn hcanc hcons hhost hqt xs $$ Htoks_tl Htl with ⟨%xs', %⟨hmr, hcov⟩, Hxs'⟩
      let q_add : Qp := ⟨f_sym e.ℓ_root, hpos⟩
      have hpin_eq : reafOptPinTok S γt e.ℓ_phys (f_sym e.ℓ_root) = e.pin.tokOf γt q_add e.ℓ_phys := by
        simp [reafOptPinTok, hpos, e.hS]; rfl
      let e' : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω' F_loc F_anon' F_abs' shrReqs' complSyms cancelledSym' :=
        { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
          q_ret := some (match e.q_ret with | some q => q + q_add | none => q_add), q_tot := e.q_tot
          hosted := hhost e.aid e.ℓ_root e.hosted, hL := e.hL, hS := e.hS, hq_tot := hqt e.aid e.ℓ_root e.q_tot e.hq_tot, hscaledQtot := e.hscaledQtot
          hsum := by have hs := e.hsum; have hc := hcons e.ℓ_root; rw [hcanc e.ℓ_root (let ⟨A, hA, _, sn, hsn⟩ := e.hosted; ⟨A, hA, sn, hsn⟩)]
                     cases hqr : e.q_ret <;> simp [hqr, optQpVal, q_add] at hs ⊢ <;> grind }
      iexists (e' :: xs'); isplitr
      · ipureintro; refine ⟨congrArg (e.ℓ_root :: ·) hmr, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htl'; exact ⟨e, .head _, rfl, rfl, rfl, rfl⟩; exact let ⟨y, hy, h⟩ := hcov x htl'; ⟨y, .tail _ hy, h⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitr [Hxs']
      · irevert Hpin_tok He; unfold AbsShrLoanLedgerEntry.retTok; dsimp only [e']; rw [hpin_eq]; iintro Hpin_tok He
        cases hqr : e.q_ret with | none => iexact Hpin_tok | some q =>
          dsimp only; iapply ((e.pin.instFractionalTokOf γt e.ℓ_phys).fractional q q_add).2; iframe He Hpin_tok
      · iexact Hxs'
    · have hfil : (((e :: xs).map fun e => (e.ℓ_root, e.ℓ_phys)).filter (fun p => decide (0 < f_sym p.1))) =
          ((xs.map fun e => (e.ℓ_root, e.ℓ_phys)).filter (fun p => decide (0 < f_sym p.1))) := by simp [List.map_cons, hpos]
      irevert Htoks; rw [hfil]; iintro Htoks
      have hf0 : f_sym e.ℓ_root = 0 := reaf_optPinTok_nonneg_of_not_pos (hf_nn e.ℓ_root) hpos
      icases reaf_absLedger_deposit_list f_sym hf_nn hcanc hcons hhost hqt xs $$ Htoks Htl with ⟨%xs', %⟨hmr, hcov⟩, Hxs'⟩
      let e' : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω' F_loc F_anon' F_abs' shrReqs' complSyms cancelledSym' :=
        { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, q_tot := e.q_tot
          hosted := hhost e.aid e.ℓ_root e.hosted, hL := e.hL, hS := e.hS, hq_tot := hqt e.aid e.ℓ_root e.q_tot e.hq_tot, hscaledQtot := e.hscaledQtot
          hsum := by have hs := e.hsum; have hc := hcons e.ℓ_root; rw [hf0, Rat.add_zero] at hc
                     rw [hc, hcanc e.ℓ_root (let ⟨A, hA, _, sn, hsn⟩ := e.hosted; ⟨A, hA, sn, hsn⟩)]; exact hs }
      iexists (e' :: xs'); isplitr
      · ipureintro; refine ⟨congrArg (e.ℓ_root :: ·) hmr, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htl'; exact ⟨e, .head _, rfl, rfl, rfl, rfl⟩; exact let ⟨y, hy, h⟩ := hcov x htl'; ⟨y, .tail _ hy, h⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [He]
      · irevert He; unfold AbsShrLoanLedgerEntry.retTok; dsimp only [e']; iintro He; iexact He
      · iexact Hxs'

end LedgerDeposits

/-! ## Section 2: Mid-Layer Coherence, `outSyms`, `newAnons`, & Wire Preservation -/

section EndAbsFlatFireStep

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem reaf_symValContainsSymTy_of_hasNoSymB_containsSym {σ : SymId} :
    ∀ {v : SymVal}, v.hasNoSymB = true → v.containsSym σ = true → ∃ τ₀, symValContainsSymTy σ τ₀ v
  | .sym σ' τ', _, hc => by
    simp only [SymVal.containsSym, beq_iff_eq] at hc; subst hc; exact ⟨τ', .sym⟩
  | .symB _ _, hnb, _ => by simp [SymVal.hasNoSymB] at hnb
  | .box inner, hnb, hc =>
    let ⟨τ₀, h⟩ := reaf_symValContainsSymTy_of_hasNoSymB_containsSym (by simpa [SymVal.hasNoSymB] using hnb) (by simpa [SymVal.containsSym] using hc)
    ⟨τ₀, .box h⟩
  | .borrowMut _ inner, hnb, hc =>
    let ⟨τ₀, h⟩ := reaf_symValContainsSymTy_of_hasNoSymB_containsSym (by simpa [SymVal.hasNoSymB] using hnb) (by simpa [SymVal.containsSym] using hc)
    ⟨τ₀, .borrowMut h⟩
  | .loanShr _ inner, hnb, hc =>
    let ⟨τ₀, h⟩ := reaf_symValContainsSymTy_of_hasNoSymB_containsSym (by simpa [SymVal.hasNoSymB] using hnb) (by simpa [SymVal.containsSym] using hc)
    ⟨τ₀, .loanShr h⟩
  | .tuple fs, hnb, hc => by
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb
    rw [SymVal.containsSym, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    have hf_nb : f.hasNoSymB = true := (Bool.not_eq_false _).mp fun hb =>
      hnb ⟨f, hf⟩ (List.mem_attach _ _) (by simp [hb])
    exact let ⟨τ₀, h⟩ := reaf_symValContainsSymTy_of_hasNoSymB_containsSym hf_nb hcf; ⟨τ₀, .tuple hf h⟩
  | .variant _ _ _ fs, hnb, hc => by
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb
    rw [SymVal.containsSym, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    have hf_nb : f.hasNoSymB = true := (Bool.not_eq_false _).mp fun hb =>
      hnb ⟨f, hf⟩ (List.mem_attach _ _) (by simp [hb])
    exact let ⟨τ₀, h⟩ := reaf_symValContainsSymTy_of_hasNoSymB_containsSym hf_nb hcf; ⟨τ₀, .variant hf h⟩
  | .array _ es, hnb, hc => by
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb
    rw [SymVal.containsSym, List.any_eq_true] at hc; rcases hc with ⟨⟨e, he⟩, _, hce⟩
    have he_nb : e.hasNoSymB = true := (Bool.not_eq_false _).mp fun hb =>
      hnb ⟨e, he⟩ (List.mem_attach _ _) (by simp [hb])
    exact let ⟨τ₀, h⟩ := reaf_symValContainsSymTy_of_hasNoSymB_containsSym he_nb hce; ⟨τ₀, .array he h⟩
  | .slice _ es, hnb, hc => by
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb
    rw [SymVal.containsSym, List.any_eq_true] at hc; rcases hc with ⟨⟨e, he⟩, _, hce⟩
    have he_nb : e.hasNoSymB = true := (Bool.not_eq_false _).mp fun hb =>
      hnb ⟨e, he⟩ (List.mem_attach _ _) (by simp [hb])
    exact let ⟨τ₀, h⟩ := reaf_symValContainsSymTy_of_hasNoSymB_containsSym he_nb hce; ⟨τ₀, .slice he h⟩
  | .bool _, _, hc | .int _ _, _, hc | .char _, _, hc | .fnDef _, _, hc | .boxDerefPtr _ _, _, hc
  | .bot _, _, hc | .loanMut _ _, _, hc | .borrowShr _ _, _, hc | .borrowRes _ _, _, hc
  | .borrowFake _, _, hc | .ignored _, _, hc => by simp [SymVal.containsSym] at hc

theorem reaf_symB_orig {Ω Ω' : SymState} {aid : AbsId}
    (hloc : Ω'.locals = Ω.locals)
    (habs_rel : ∀ B ∈ Ω'.abs, ∃ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id ∧ B.regions = B₀.regions ∧
      B.parents = B₀.parents ∧ B.canEnd = B₀.canEnd ∧ (∀ e ∈ B.entries, e ∈ B₀.entries) ∧
      (∀ ℓ ty, .loanMut ℓ ty ∈ B.entries ↔ .loanMut ℓ ty ∈ B₀.entries) ∧
      (∀ ℓ snap, .loanShr ℓ snap ∈ B.entries ↔ .loanShr ℓ snap ∈ B₀.entries) ∧
      (∀ ℓ v, .borrowMut ℓ v ∈ B.entries ↔ .borrowMut ℓ v ∈ B₀.entries))
    {newAnons : List (LLBC.Unnamed × ReafAnonKind)}
    (hperm_na : Ω'.anons.toList.Perm ((newAnons.map fun p => (p.1, p.2.val)) ++ Ω.anons.toList)) :
    ∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ := fun σ h => by
  rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hc⟩
  · exact Or.inl ⟨x, v, by rwa [SymState.getLocal?, ← hloc], hv⟩
  · rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
    · rw [List.mem_map] at hna; rcases hna with ⟨⟨u₀, k₀⟩, _, heq⟩; cases heq
      cases k₀ <;> simp [ReafAnonKind.val, SymVal.containsSymB] at hv
    · exact Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold, hv⟩)
  · obtain ⟨B₀, hB₀, _, _, _, _, hsub, _⟩ := habs_rel B hB
    rw [RegionAbs.containsSymB, List.any_eq_true] at hc; rcases hc with ⟨e, he, hce⟩
    exact Or.inr (Or.inr ⟨B₀, (List.mem_filter.mp hB₀).1, List.any_eq_true.mpr ⟨e, hsub e he, hce⟩⟩)

mutual
  private theorem reaf_symBInnerCoherent_pres {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {vals_symB vals_symB' : SymValEnv ctx}
      (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
      (hstat_Ω : Ω'.staticLoans = Ω.staticLoans)
      (hvalsB_stat : vals_symB'.stat = vals_symB.stat)
      (hfind_pres : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal},
        t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
      (hsn_clean : ∀ snap : SymVal, (∃ (ℓ : LLBC.Loan) (t : SymReadTarget),
          t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
        ∀ σ τ, snap.containsSym σ = true → vals_symB' σ τ = vals_symB σ τ) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        SymBInnerCoherent opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB snap v_sym τ →
        (∀ σ τ₁, snap.ContainsPlainSymTy σ τ₁ → ∀ τ₀, vals_symB' σ τ₀ = vals_symB σ τ₀) →
        SymBInnerCoherent opaqueAdts ctx sglobSig (Ω'.withGhostStaticLoans extShrLoans) vals_symB' snap v_sym τ
    | .none, _, _, _, _ => by simp [SymBInnerCoherent.eq_def]
    | .shr v_in _ sub hnb _ _, _, τ, hcoh, hfr => by
      rw [SymBInnerCoherent.eq_def] at hcoh ⊢; dsimp only at hcoh ⊢
      cases hτ : ovsStripPatternsCore τ with
      | ref _ innerTy rk =>
        rw [hτ] at hcoh
        cases rk with
        | Mut => trivial
        | Shared =>
          dsimp only at hcoh ⊢
          obtain ⟨⟨a_in, hev⟩, hsub⟩ := hcoh
          refine ⟨⟨a_in, reaf_evalSymVal_pres_clean_withGhostStaticLoans extShrLoans hstat_Ω hvalsB_stat
            hfind_pres hsn_clean hev fun σ hcs τ₀ => by
              obtain ⟨τ₁, hty⟩ := reaf_symValContainsSymTy_of_hasNoSymB_containsSym hnb hcs
              exact hfr σ τ₁ (by rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy]; exact Or.inl hty) τ₀⟩,
            reaf_symBInnerCoherent_pres extShrLoans hstat_Ω hvalsB_stat hfind_pres hsn_clean
              sub v_in innerTy hsub fun σ τ₁ hty τ₀ =>
              hfr σ τ₁ (by rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy]; exact Or.inr hty) τ₀⟩
      | _ => trivial
    | .fields ss, v_sym, τ, hcoh, hfr => by
      have hfr_ss : ∀ s ∈ ss, ∀ σ τ₁, s.ContainsPlainSymTy σ τ₁ → ∀ τ₀, vals_symB' σ τ₀ = vals_symB σ τ₀ :=
        fun s hs σ τ₁ hty τ₀ => hfr σ τ₁ (by rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy]; exact ⟨s, hs, hty⟩) τ₀
      rw [SymBInnerCoherent.eq_def] at hcoh ⊢; dsimp only at hcoh ⊢
      cases v_sym <;> cases hτ : ovsStripPatternsCore τ <;> rw [hτ] at hcoh <;> (try dsimp only at hcoh ⊢) <;> try trivial
      · split
        · rename_i hcond; simp only [hcond, ↓reduceIte] at hcoh
          exact reaf_symBInnerCoherentList_pres extShrLoans hstat_Ω hvalsB_stat hfind_pres hsn_clean ss _ _ hcoh hfr_ss
        · trivial
      · rename_i fs id rs ts cs trs
        cases hst : structFieldSymTys? krate id rs ts cs trs with
        | none => trivial
        | some fTys =>
          rw [hst] at hcoh; dsimp only at hcoh ⊢; split
          · rename_i hcond; simp only [hcond, ↓reduceIte] at hcoh
            exact reaf_symBInnerCoherentList_pres extShrLoans hstat_Ω hvalsB_stat hfind_pres hsn_clean ss fs fTys hcoh hfr_ss
          · trivial
      · rename_i tyId vid disc fs tyId' rs ts cs trs
        split
        · rename_i hcond0; simp only [hcond0, ↓reduceIte] at hcoh
          cases hev : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => trivial
          | some vTys =>
            rw [hev] at hcoh; dsimp only at hcoh ⊢; split
            · rename_i hcond; simp only [hcond, ↓reduceIte] at hcoh
              exact reaf_symBInnerCoherentList_pres extShrLoans hstat_Ω hvalsB_stat hfind_pres hsn_clean ss fs vTys hcoh hfr_ss
            · trivial
        · trivial
      · split
        · rename_i hcond; simp only [hcond, ↓reduceIte] at hcoh
          exact reaf_symBInnerCoherentList_pres extShrLoans hstat_Ω hvalsB_stat hfind_pres hsn_clean ss _ _ hcoh hfr_ss
        · trivial
      · split
        · rename_i hcond; simp only [hcond, ↓reduceIte] at hcoh
          exact reaf_symBInnerCoherentList_pres extShrLoans hstat_Ω hvalsB_stat hfind_pres hsn_clean ss _ _ hcoh hfr_ss
        · trivial
      · split
        · rename_i hcond; simp only [hcond, ↓reduceIte] at hcoh
          exact reaf_symBInnerCoherentList_pres extShrLoans hstat_Ω hvalsB_stat hfind_pres hsn_clean ss _ _ hcoh hfr_ss
        · trivial
      · rename_i inner innerTy
        cases hss : ss with | nil => trivial | cons s ss' => cases hss' : ss' with
        | nil =>
          rw [hss, hss'] at hcoh; dsimp only at hcoh ⊢
          have hL := reaf_symBInnerCoherentList_pres extShrLoans hstat_Ω hvalsB_stat hfind_pres hsn_clean
            ss [inner] [innerTy] (by rw [hss, hss', SymBInnerCoherentList.eq_def]; exact ⟨hcoh, by rw [SymBInnerCoherentList.eq_def]; trivial⟩) hfr_ss
          rw [hss, hss', SymBInnerCoherentList.eq_def] at hL; exact hL.1
        | cons _ _ => trivial
      · rename_i _ inner _ innerTy rk
        cases rk with | Shared => trivial | Mut =>
        dsimp only at hcoh ⊢
        cases hss : ss with | nil => trivial | cons s ss' => cases hss' : ss' with
        | nil =>
          rw [hss, hss'] at hcoh; dsimp only at hcoh ⊢
          have hL := reaf_symBInnerCoherentList_pres extShrLoans hstat_Ω hvalsB_stat hfind_pres hsn_clean
            ss [inner] [innerTy] (by rw [hss, hss', SymBInnerCoherentList.eq_def]; exact ⟨hcoh, by rw [SymBInnerCoherentList.eq_def]; trivial⟩) hfr_ss
          rw [hss, hss', SymBInnerCoherentList.eq_def] at hL; exact hL.1
        | cons _ _ => trivial
  termination_by snap _ _ => sizeOf snap
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem reaf_symBInnerCoherentList_pres {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {vals_symB vals_symB' : SymValEnv ctx}
      (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
      (hstat_Ω : Ω'.staticLoans = Ω.staticLoans)
      (hvalsB_stat : vals_symB'.stat = vals_symB.stat)
      (hfind_pres : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal},
        t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
      (hsn_clean : ∀ snap : SymVal, (∃ (ℓ : LLBC.Loan) (t : SymReadTarget),
          t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
        ∀ σ τ, snap.containsSym σ = true → vals_symB' σ τ = vals_symB σ τ) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        SymBInnerCoherentList opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB ss fs τs →
        (∀ s ∈ ss, ∀ σ τ₁, s.ContainsPlainSymTy σ τ₁ → ∀ τ₀, vals_symB' σ τ₀ = vals_symB σ τ₀) →
        SymBInnerCoherentList opaqueAdts ctx sglobSig (Ω'.withGhostStaticLoans extShrLoans) vals_symB' ss fs τs
    | [], [], [], _, _ => by simp [SymBInnerCoherentList.eq_def]
    | s :: ss, f :: fs, t :: ts, hcoh, hfr => by
      rw [SymBInnerCoherentList.eq_def] at hcoh ⊢
      exact ⟨reaf_symBInnerCoherent_pres extShrLoans hstat_Ω hvalsB_stat hfind_pres hsn_clean s f t hcoh.1 (hfr s (.head _)),
        reaf_symBInnerCoherentList_pres extShrLoans hstat_Ω hvalsB_stat hfind_pres hsn_clean ss fs ts hcoh.2 (fun z hz => hfr z (.tail _ hz))⟩
    | [], _ :: _, _, _, _ | [], [], _ :: _, _, _
    | _ :: _, [], _, _, _ | _ :: _, _ :: _, [], _, _ => by
      rw [SymBInnerCoherentList.eq_def]; trivial
  termination_by ss _ _ => sizeOf ss
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem reaf_sn_clean_mem {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hwf : PartialStateWF krate Ω) (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hnl : ∀ e ∈ A.entries, e.isActiveLoan = false)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hnoSym_abs : ∀ B ∈ Ω'.abs, ∀ e ∈ B.entries, ∀ os ∈ outSyms, e.containsSym os.2.1 = false) :
    ∀ snap : SymVal, (∃ (ℓ : LLBC.Loan) (t : SymReadTarget),
      t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ, snap.containsSym σ = true → ∀ p ∈ outSyms, p.2.1 ≠ σ := by
  obtain ⟨hloc, _, _, _, _, hcl_es, hno_loc, hno_an, hid_map, habs_rel, _⟩ := reaf_release_spec hrel
  dsimp only [SymState.removeAbs] at hloc hno_loc hno_an hid_map habs_rel
  have hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup :=
    (List.nodup_cons.mp ((cntPerm_cons_removeAbs_of_findAbs? hA huniq).map RegionAbs.id |>.nodup_iff.mp hwf.allUniqueAbs)).2
  intro snap ⟨ℓ, t, ht, hr⟩ σ hcs p hp heq; subst heq
  cases t with
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
  | symHole h =>
    cases h with
    | localHole x C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
      rename_i slot; cases slot <;> simp only at hr <;> try contradiction
      rename_i v
      have hcv : v.containsSym p.2.1 = true := by
        rw [SymValCtx.extract?_eq_some_iff.mp hr]
        exact (mem_symsInVal_iff _ _).mp ((mem_symsInVal_plug C (.loanShr ℓ snap) p.2.1).mpr
          (Or.inr ((mem_symsInVal_iff _ _).mpr (by simpa [SymVal.containsSym] using hcs))))
      exact hno_loc p hp ⟨x, v, hx, hcv⟩
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      rename_i v
      have hcv : v.containsSym p.2.1 = true := by
        rw [SymValCtx.extract?_eq_some_iff.mp hr]
        exact (mem_symsInVal_iff _ _).mp ((mem_symsInVal_plug C (.loanShr ℓ snap) p.2.1).mpr
          (Or.inr ((mem_symsInVal_iff _ _).mpr (by simpa [SymVal.containsSym] using hcs))))
      exact hno_an p hp ⟨u, v, hu, hcv⟩
  | absHole aid₀ idx C =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid₀ <;> simp only [hfa] at hr <;> try contradiction
    rename_i A₀; cases he : A₀.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
    have hA₀_mem := dagEnd_findAbs?_mem hfa; have he_mem : e ∈ A₀.entries := List.mem_of_getElem? he
    have hne_aid : A₀.id ≠ aid := fun heq => by
      have hEq := hwf.abs_eq_of_findAbs? hA hA₀_mem heq; subst hEq
      cases e with
      | loanShr _ _ => exact absurd (hnl _ he_mem) (by simp [AbsProjEntry.isActiveLoan])
      | borrowMut _ v_b =>
        simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
        have hc_ls := reaf_containsLoanShr_of_extract C _ snap hex
        rw [SymVal.containsLoanShr, reaf_containsLoanShr_false_of_hasLoans_false (hcl_es _ _ he_mem).1 ℓ] at hc_ls; cases hc_ls
      | _ => simp [AbsProjEntry.val?] at hv
    have hA₀_rem : A₀ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hA₀_mem, bne_iff_ne.mpr hne_aid⟩
    have hm : A₀.id ∈ Ω'.abs.map RegionAbs.id := by rw [hid_map]; exact List.mem_map_of_mem hA₀_rem
    rw [List.mem_map] at hm; rcases hm with ⟨B, hB, hidB⟩
    obtain ⟨B₀, hB₀, hid₀, _, _, _, _, _, hls₀, hbm₀⟩ := habs_rel B hB
    have hB₀_eq : B₀ = A₀ := dagEnd_abs_eq_of_id_eq hnd_rem hB₀ hA₀_rem (hid₀.symm.trans hidB)
    subst hB₀_eq
    have heB : e ∈ B.entries := by
      cases e with | loanShr _ _ => exact (hls₀ _ _).mpr he_mem | borrowMut _ _ => exact (hbm₀ _ _).mpr he_mem | _ => simp [AbsProjEntry.val?] at hv
    have hcv : v.containsSym p.2.1 = true := by
      rw [SymValCtx.extract?_eq_some_iff.mp hex]
      exact (mem_symsInVal_iff _ _).mp ((mem_symsInVal_plug C (.loanShr ℓ snap) p.2.1).mpr
        (Or.inr ((mem_symsInVal_iff _ _).mpr (by simpa [SymVal.containsSym] using hcs))))
    have hce : e.containsSym p.2.1 = true := by
      cases e <;> simp only [AbsProjEntry.val?, Option.some.injEq] at hv <;> try contradiction
      all_goals (subst hv; simpa [AbsProjEntry.containsSym, SymVal.containsSym] using hcv)
    exact absurd (hnoSym_abs B hB e heB p hp) (by rw [hce]; simp)

theorem reaf_symEnvCoherence_pres
    {opaqueAdts : List TypeDeclId} {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {sglob : StaticGlobalEnv T GF Eff pc}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {Γ Γ_fin : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec env' : SymExecEnv ctx} {Γ' vals_symB vals_symB' : SymValEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {aid : AbsId} {A : RegionAbs} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hwf : PartialStateWF krate Ω) (hwf' : PartialStateWF krate Ω')
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hnl : ∀ e ∈ A.entries, e.isActiveLoan = false)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (henv_vals : env'.vals = Γ')
    (hstat_Γ : Γ'.stat = env_exec.vals.stat)
    (hΓ'_other : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = env_exec.vals σ τ)
    (hΓ_fin_other : ∀ σ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ_fin.get? σ = Γ.get? σ)
    (hΓ_fin_out : ∀ p ∈ outSyms, ∃ (H : HiTyRel T GF Eff pc) (hres : env.resolve? p.2.2 = some H)
      (a_hi : H.HiTy) (a_l1 : ctx.carrier p.2.2),
      Γ_fin.Binds p.2.1 H a_hi ∧ Γ' p.2.1 p.2.2 = some a_l1 ∧ bridge.rel p.2.2 H hres a_l1 a_hi)
    (hnoSym_abs : ∀ B ∈ Ω'.abs, ∀ e ∈ B.entries, ∀ os ∈ outSyms, e.containsSym os.2.1 = false)
    (hfresh_retired_syms : ∀ p ∈ outSyms,
      ∀ σ₀ e, Γ_symB.get? σ₀ = some e →
        e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀)
    (hvalsB_stat : vals_symB'.stat = vals_symB.stat)
    (hvalsB_other : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → vals_symB' σ τ = vals_symB σ τ)
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω' Γ_fin Γ_symB S L env' vals_symB' extShrLoans := by
  have hA_mem : A ∈ Ω.abs := dagEnd_findAbs?_mem hA
  obtain ⟨hloc, hstat, _, _, _, _, hno_loc, hno_an, _, habs_rel, newAnons, _, _, hperm_na, hmem_na, _⟩ := reaf_release_spec hrel
  dsimp only [SymState.removeAbs] at hloc hstat hno_loc hno_an habs_rel hperm_na
  have hsn_clean_mem := reaf_sn_clean_mem hwf hA huniq hnl hrel hnoSym_abs
  have hsn_clean : ∀ snap : SymVal, (∃ (ℓ : LLBC.Loan) (t : SymReadTarget),
      t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ τ, snap.containsSym σ = true → Γ' σ τ = env_exec.vals σ τ := fun snap hex σ τ hcs =>
    hΓ'_other σ τ (hsn_clean_mem snap hex σ hcs)
  have hsn_clean_valsB : ∀ snap : SymVal, (∃ (ℓ : LLBC.Loan) (t : SymReadTarget),
      t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ τ, snap.containsSym σ = true → vals_symB' σ τ = vals_symB σ τ := fun snap hex σ τ hcs =>
    hvalsB_other σ τ (hsn_clean_mem snap hex σ hcs)
  have hfind_pres : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal},
      t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap) :=
    fun ht hr => reaf_findLoanShr_pres hwf hwf' hA hnl hrel ht hr
  have hsymB_orig := reaf_symB_orig hloc habs_rel hperm_na
  have hsym_no_out_local : ∀ x v σ τ₀, Ω.getLocal? x = some (.live v) → symValContainsSymTy σ τ₀ v →
      ∀ p ∈ outSyms, p.2.1 ≠ σ := fun x v σ τ₀ hx hs p hp heq => by
    subst heq; exact hno_loc p hp ⟨x, v, hx, reaf_containsSym_symValContainsSymTy hs⟩
  have hsym_no_out_anon : ∀ u v σ τ₀, Ω.getAnon? u = some v → symValContainsSymTy σ τ₀ v →
      ∀ p ∈ outSyms, p.2.1 ≠ σ := fun u v σ τ₀ hu hs p hp heq => by
    subst heq; exact hno_an p hp ⟨u, v, hu, reaf_containsSym_symValContainsSymTy hs⟩
  have hBinds_congr : ∀ {σ : SymId} (hget : Γ_fin.get? σ = Γ.get? σ) {H : HiTyRel T GF Eff pc} {a_hi : H.HiTy},
      Γ.Binds σ H a_hi → Γ_fin.Binds σ H a_hi := by
    intro σ hget H a_hi hb; unfold SymValTypedEnv.Binds at hb ⊢
    rcases hb with ⟨b, hb', hH, hv⟩; exact ⟨b, hget ▸ hb', hH, hv⟩
  have hsym_step : ∀ {σ τ'}, SymStateContainsEnvSymTy Ω σ τ' → (∀ p ∈ outSyms, p.2.1 ≠ σ) →
      (∃ (H : HiTyRel T GF Eff pc) (hres : env.resolve? τ' = some H) (a_hi : H.HiTy) (a_l1 : ctx.carrier τ'),
        Γ_fin.Binds σ H a_hi ∧ env'.vals σ τ' = some a_l1 ∧ bridge.rel τ' H hres a_l1 a_hi) ∨
      (∃ (elemTy' : SymTy) (len : Nat) (H : HiTyRel T GF Eff pc) (hres : env.resolve? (.array elemTy' len) = some H)
        (a_hi : H.HiTy) (a_sl : ctx.carrier (.slice elemTy')) (a_arr : ctx.carrier (.array elemTy' len)),
        τ' = .slice elemTy' ∧ Γ_fin.Binds σ H a_hi ∧ env'.vals σ (.slice elemTy') = some a_sl ∧
        env'.vals σ (.array elemTy' len) = some a_arr ∧ (cast (ctx.carrier_slice elemTy') a_sl).length = len ∧
        cast (ctx.carrier_array elemTy' len) a_arr = cast (ctx.carrier_slice elemTy') a_sl ∧
        bridge.rel (.array elemTy' len) H hres a_arr a_hi) := fun hc₀ hne => by
    rcases hcoh.symCoherent _ _ hc₀ with ⟨H, hres, a_hi, a_l1, hb, hg, hrel⟩ | ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, h1, h2, hlen, hca, hrel⟩
    · exact Or.inl ⟨H, hres, a_hi, a_l1, hBinds_congr (hΓ_fin_other _ hne) hb, by rw [henv_vals, hΓ'_other _ _ hne]; exact hg, hrel⟩
    · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hBinds_congr (hΓ_fin_other _ hne) hb,
        by rw [henv_vals, hΓ'_other _ _ hne]; exact h1, by rw [henv_vals, hΓ'_other _ _ hne]; exact h2, hlen, hca, hrel⟩
  refine ⟨by simpa [StaticGlobalSigValid, SymState.getStaticLoan?, hstat] using hcoh.staticSigValid,
    by simpa [hstat] using hcoh.staticLoansWf, fun σ τ' hc => ?_, fun σ τ' hc => ?_, fun σ_b e σ τ₀ _ hget hcs => ?_,
    fun σ_b e hΩ' hget => ?_, fun ℓ_root snap H a_hi w u ⟨h, hr'⟩ hpin => ?_, hcoh.sglobCoherent,
    fun ℓ ty_b τ hc heq_τ hcar_τ => ?_, fun ℓ ty_b τ hc heq_τ hcar_τ => ?_⟩
  · rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩ | ⟨B, hB, habs⟩
    · have hx₀ : Ω.getLocal? x = some (.live v) := by simpa [SymState.getLocal?, hloc] using hx
      exact hsym_step (Or.inl ⟨x, v, by simpa using hx₀, hs⟩) (hsym_no_out_local x v σ τ' hx₀ hs)
    · rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp (by simpa using hu))) with hna | hold
      · rcases List.mem_map.mp hna with ⟨⟨u₀, k₀⟩, hq, heq⟩; cases heq; have hm := hmem_na (u₀, k₀) hq
        cases hk : k₀ with | borShr _ _ => rw [hk] at hs; simp [ReafAnonKind.val] at hs; cases hs | borMut ℓ₀ σ₀ ty₀ =>
          rw [hk] at hs hm; simp only [ReafAnonKind.val] at hs
          cases hs with | borrowMut hs' => cases hs' with | sym =>
            obtain ⟨H, hres, a_hi, a_l1, hb, hg, hrel⟩ := hΓ_fin_out (ℓ₀, σ, τ') hm.1
            exact Or.inl ⟨H, hres, a_hi, a_l1, hb, by rw [henv_vals]; exact hg, hrel⟩
      · have hu₀ := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold
        exact hsym_step (Or.inr (Or.inl ⟨u, v, by simpa using hu₀, hs⟩)) (hsym_no_out_anon u v σ τ' hu₀ hs)
    · obtain ⟨B₀, hB₀, _, _, _, _, _, _, hls₀, hbm₀⟩ := habs_rel B hB
      have hne : ∀ p ∈ outSyms, p.2.1 ≠ σ := fun p hp heq => by
        subst heq; rcases habs with ⟨ℓ, v_b, hbm, hs⟩ | ⟨ℓ, sn, hsn, hs⟩
        · exact absurd (hnoSym_abs B hB (.borrowMut ℓ v_b) hbm p hp) (by simp [AbsProjEntry.containsSym, reaf_containsSym_symValContainsSymTy hs])
        · exact absurd (hnoSym_abs B hB (.loanShr ℓ sn) hsn p hp) (by simp [AbsProjEntry.containsSym, reaf_containsSym_symValContainsSymTy hs])
      exact hsym_step (by
        rcases habs with ⟨ℓ, v_b, hbm, hs⟩ | ⟨ℓ, sn, hsn, hs⟩
        · exact Or.inr (Or.inr ⟨B₀, (List.mem_filter.mp hB₀).1, Or.inl ⟨ℓ, v_b, (hbm₀ ℓ v_b).mp hbm, hs⟩⟩)
        · exact Or.inr (Or.inr ⟨B₀, (List.mem_filter.mp hB₀).1, Or.inr ⟨ℓ, sn, (hls₀ ℓ sn).mp hsn, hs⟩⟩)) hne
  · have hc₀ : SymStateContainsEnvSymBTy Ω σ τ' := by
      rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩ | ⟨B, hB, habs⟩
      · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hs⟩
      · rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp (by simpa using hu))) with hna | hold
        · rcases List.mem_map.mp hna with ⟨⟨u₀, k₀⟩, _, heq⟩; cases heq
          cases k₀ with
          | borShr _ _ => simp [ReafAnonKind.val] at hs; cases hs
          | borMut _ _ _ => simp [ReafAnonKind.val] at hs; cases hs with | borrowMut hs' => cases hs'
        · exact Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold, hs⟩)
      · obtain ⟨B₀, hB₀, _, _, _, _, _, _, hls₀, hbm₀⟩ := habs_rel B hB
        rcases habs with ⟨ℓ, v_b, hbm, hs⟩ | ⟨ℓ, sn, hsn, hs⟩
        · exact Or.inr (Or.inr ⟨B₀, (List.mem_filter.mp hB₀).1, Or.inl ⟨ℓ, v_b, (hbm₀ ℓ v_b).mp hbm, hs⟩⟩)
        · exact Or.inr (Or.inr ⟨B₀, (List.mem_filter.mp hB₀).1, Or.inr ⟨ℓ, sn, (hls₀ ℓ sn).mp hsn, hs⟩⟩)
    have hne_σ : ∀ p ∈ outSyms, p.2.1 ≠ σ := fun p hp heq => by
      subst heq; rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩ | ⟨B, hB, habs⟩
      · exact hno_loc p hp ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, reaf_containsSym_symValContainsSymBTy hs⟩
      · rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp (by simpa using hu))) with hna | hold
        · rcases List.mem_map.mp hna with ⟨⟨u₀, k₀⟩, _, heq⟩; cases heq
          cases k₀ with
          | borShr _ _ => simp [ReafAnonKind.val] at hs; cases hs
          | borMut _ _ _ => simp [ReafAnonKind.val] at hs; cases hs with | borrowMut hs' => cases hs'
        · exact hno_an p hp ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold, reaf_containsSym_symValContainsSymBTy hs⟩
      · rcases habs with ⟨ℓ, v_b, hbm, hs⟩ | ⟨ℓ, sn, hsn, hs⟩
        · exact absurd (hnoSym_abs B hB (.borrowMut ℓ v_b) hbm p hp) (by simp [AbsProjEntry.containsSym, reaf_containsSym_symValContainsSymBTy hs])
        · exact absurd (hnoSym_abs B hB (.loanShr ℓ sn) hsn p hp) (by simp [AbsProjEntry.containsSym, reaf_containsSym_symValContainsSymBTy hs])
    rcases hcoh.symBCoherent σ τ' hc₀ with ⟨e, a_l1, heq, hget, heq_orig, hval, hev⟩ | ⟨elemTy', len, e, a_sl, a_arr, heq, rfl, heq_orig, hget, hsl, harr, hlen, hca, hev⟩
    · refine Or.inl ⟨e, a_l1, heq, hget, heq_orig, by rw [henv_vals, hΓ'_other σ τ' hne_σ]; exact hval,
        reaf_evalSymVal_pres_clean_withGhostStaticLoans extShrLoans hstat hvalsB_stat hfind_pres hsn_clean_valsB hev fun σ' hcs' τ₀ =>
          hvalsB_other σ' τ₀ fun p hp heq' => by subst heq'; exact absurd (hfresh_retired_syms p hp σ e hget).1 (by rw [hcs']; simp)⟩
    · refine Or.inr ⟨elemTy', len, e, a_sl, a_arr, heq, rfl, heq_orig, hget,
        by rw [henv_vals, hΓ'_other σ (.slice elemTy') hne_σ]; exact hsl,
        by rw [henv_vals, hΓ'_other σ (.array elemTy' len) hne_σ]; exact harr, hlen, hca,
        reaf_evalSymVal_pres_clean_withGhostStaticLoans extShrLoans hstat hvalsB_stat hfind_pres hsn_clean_valsB hev fun σ' hcs' τ₀ =>
          hvalsB_other σ' τ₀ fun p hp heq' => by subst heq'; exact absurd (hfresh_retired_syms p hp σ e hget).1 (by rw [hcs']; simp)⟩
  · have hne : ∀ p ∈ outSyms, p.2.1 ≠ σ := fun p hp heq => by
      subst heq; rcases hcs with hcs1 | hcs2
      · exact absurd (hfresh_retired_syms p hp σ_b e hget).1 (by rw [reaf_containsSym_symValContainsSymTy hcs1]; simp)
      · exact absurd hcs2 ((hfresh_retired_syms p hp σ_b e hget).2 τ₀)
    rcases hcoh.symBPlainSymCoherent σ_b e σ τ₀ (hsymB_orig σ_b ‹_›) hget hcs with ⟨H, hres, a_hi, a_l1, hb, hval, hrel_b⟩ | ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, h1, h2, hlen, hca, hrel_b⟩
    · exact Or.inl ⟨H, hres, a_hi, a_l1, hBinds_congr (hΓ_fin_other σ hne) hb, by rw [hvalsB_other σ τ₀ hne]; exact hval, hrel_b⟩
    · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hBinds_congr (hΓ_fin_other σ hne) hb,
        by rw [hvalsB_other σ (.slice el) hne]; exact h1, by rw [hvalsB_other σ (.array el len) hne]; exact h2, hlen, hca, hrel_b⟩
  · exact reaf_symBInnerCoherent_pres extShrLoans hstat hvalsB_stat hfind_pres hsn_clean_valsB e.inner e.valSym e.origTy
      (hcoh.symBInnerCoherent σ_b e (hsymB_orig σ_b ‹_›) hget) fun σ' τ₁ hcs' τ₀ =>
        hvalsB_other σ' τ₀ fun p hp heq' => by subst heq'; exact absurd hcs' ((hfresh_retired_syms p hp σ_b e hget).2 τ₁)
  · have hr₀ : h.read? Ω = some (.loanShr ℓ_root snap) := by
      cases h with
      | localHole x C => simpa [SymHole.read?, SymState.getLocal?, hloc] using hr'
      | anonHole u₀ C =>
        simp only [SymHole.read?] at hr'; cases hu : Ω'.getAnon? u₀ <;> simp only [hu] at hr' <;> try contradiction
        rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u₀ _).mp hu)) with hna | hold
        · rcases List.mem_map.mp hna with ⟨⟨_, k₀⟩, _, heq⟩; cases heq
          have hc := reaf_containsLoanShr_of_extract C k₀.val snap hr'; rw [reaf_val_containsLoanShr_bor] at hc; cases hc
        · simpa [SymHole.read?, (Ω.getAnon?_eq_some_iff_mem_toList u₀ _).mpr hold] using hr'
    obtain ⟨τ_s, hres, a_l1, hrel_s, hev⟩ := hcoh.pinCoherent ℓ_root snap H a_hi w u ⟨h, hr₀⟩ hpin
    exact ⟨τ_s, hres, a_l1, hrel_s, by
      rw [henv_vals]
      exact reaf_evalSymVal_pres_clean hstat hstat_Γ hfind_pres hsn_clean hev fun σ hcs τ₀ =>
        hsn_clean snap ⟨ℓ_root, .symHole h, rfl, hr₀⟩ σ τ₀ hcs⟩
  · have hc₀ :
        (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
        (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
        (∃ B₀ ∈ Ω.abs, .borrowShr ℓ ty_b ∈ B₀.entries ∨
          (∃ ℓ' v, .loanShr ℓ' v ∈ B₀.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
          (∃ ℓ' v, .borrowMut ℓ' v ∈ B₀.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)) := by
      rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, habs⟩
      · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
      · rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp (by simpa using hu))) with hna | hold
        · rcases List.mem_map.mp hna with ⟨⟨u₀, k₀⟩, hq, heq⟩; cases heq; have hm := hmem_na (u₀, k₀) hq
          cases hk : k₀ with
          | borMut _ _ _ => rw [hk] at hv; (cases hv with | borrowMut hv' => cases hv')
          | borShr _ _ =>
            rw [hk] at hv hm; cases hv; exact Or.inr (Or.inr ⟨A, hA_mem, Or.inl hm⟩)
        · exact Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold, hv⟩)
      · rcases habs with hbm | ⟨ℓ', v, hsn, hv⟩ | ⟨ℓ', v, hbm, hv⟩
        · obtain ⟨B₀, hB₀, _, hbs₀⟩ := reaf_release_abs_borrowShr_iff hrel B hB
          exact Or.inr (Or.inr ⟨B₀, (List.mem_filter.mp hB₀).1, Or.inl ((hbs₀ ℓ ty_b).mp hbm)⟩)
        · obtain ⟨B₀, hB₀, _, _, _, _, _, _, hls₀, _⟩ := habs_rel B hB
          exact Or.inr (Or.inr ⟨B₀, (List.mem_filter.mp hB₀).1, Or.inr (Or.inl ⟨ℓ', v, (hls₀ ℓ' v).mp hsn, hv⟩)⟩)
        · obtain ⟨B₀, hB₀, _, _, _, _, _, _, _, hbm₀⟩ := habs_rel B hB
          exact Or.inr (Or.inr ⟨B₀, (List.mem_filter.mp hB₀).1, Or.inr (Or.inr ⟨ℓ', v, (hbm₀ ℓ' v).mp hbm, hv⟩)⟩)
    rcases hcoh.shrLoanSnapEval ℓ ty_b τ hc₀ heq_τ hcar_τ with
      ⟨t_l, sn, _, ht, hr, a_sn, hev⟩ | hst | ⟨ty_s, a_st, hst, hng, hget, heqT, hcarT⟩
    · obtain ⟨t', hf', ht', hr'⟩ := hfind_pres ht hr
      exact Or.inl ⟨t', sn, hf', ht', hr', a_sn, by
        rw [henv_vals]
        exact reaf_evalSymVal_pres_clean hstat hstat_Γ hfind_pres hsn_clean hev fun σ hcs τ₀ =>
          hsn_clean sn ⟨ℓ, t_l, ht, hr⟩ σ τ₀ hcs⟩
    · exact Or.inr (Or.inl hst)
    · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, hstat] using hst, hng,
        by rw [henv_vals, hstat_Γ]; exact hget, heqT, hcarT⟩)
  · have hc₀ : (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty_b v) ∨
        (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty_b v) := by
      rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩
      · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
      · rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp (by simpa using hu))) with hna | hold
        · rcases List.mem_map.mp hna with ⟨⟨_, k₀⟩, _, heq⟩; cases heq
          cases k₀ with
          | borShr _ _ => simp only [ReafAnonKind.val] at hv; cases hv
          | borMut _ _ _ => simp only [ReafAnonKind.val] at hv; cases hv with | borrowMut hv' => cases hv'
        · exact Or.inr ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold, hv⟩
    obtain ⟨t_l, sn, _, ht, hr, a_sn, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ hc₀ heq_τ hcar_τ
    obtain ⟨t', hf', ht', hr'⟩ := hfind_pres ht hr
    exact ⟨t', sn, hf', ht', hr', a_sn, by rw [henv_vals]; exact reaf_evalSymVal_pres_clean hstat hstat_Γ hfind_pres hsn_clean hev fun σ hcs τ₀ => hsn_clean sn ⟨ℓ, t_l, ht, hr⟩ σ τ₀ hcs⟩

theorem reaf_extract_outSyms_hi
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (Γ' : SymValEnv ctx) :
    ∀ (outSyms : List (LLBC.Loan × SymId × SymTy)) (Γ_acc : SymValTypedEnv T GF Eff pc),
      (outSyms.map (fun p => p.2.1)).Nodup →
      (∀ p ∈ outSyms, Nonempty (ctx.carrier p.2.2) →
        (∃ H : HiTyRel T GF Eff pc, env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget env p.2.2 = true)) →
      ([∗list] p ∈ outSyms, ∃ a_l1 : ctx.carrier p.2.2,
        ⌜Γ' p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel env ctx bridge p.2.2 a_l1⌝ ∗
        LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan p.1) p.2.2 a_l1) -∗
      ∃ (Γ_fin : SymValTypedEnv T GF Eff pc),
        ⌜(∀ σ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ_fin.get? σ = Γ_acc.get? σ) ∧
         (∀ p ∈ outSyms, ∃ (H : HiTyRel T GF Eff pc) (hres : env.resolve? p.2.2 = some H)
            (a_hi : H.HiTy) (a_l1 : ctx.carrier p.2.2),
            Γ_fin.Binds p.2.1 H a_hi ∧ Γ' p.2.1 p.2.2 = some a_l1 ∧
            bridge.rel p.2.2 H hres a_l1 a_hi ∧
            SlotCarrierBridgeRel env ctx bridge p.2.2 a_l1)⌝ ∗
        ([∗list] p ∈ outSyms,
          ∃ (H : HiTyRel T GF Eff pc) (_hres : env.resolve? p.2.2 = some H)
            (a_hi : H.HiTy) (v_in : LLBCVal),
            ⌜Γ_fin.Binds p.2.1 H a_hi⌝ ∗
            H.ownRel γt a_hi v_in ∗
            ((∃ p_loc : MrPlace, (L p.1 ↦addr p_loc) ∗ H.semInterp.ownPlace γt p_loc v_in) ∨
             (∃ (ℓ_w : LLBC.Loan) (p_thin p_wide : MrPlace) (N : Nat)
                (arrMiniTy : _root_.MiniRust.Ty) (id : AllocId) (off : Offset),
                ⌜(∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) ∧ U (L p.1) = some N⌝ ∗
                ((L p.1) ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗ place_meta T p_thin arrMiniTy id off ∗
                ⌜p_thin.ptr.metadata = none ∧
                  p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                  p_wide.aligned = p_thin.aligned ∧
                  (∀ elemMiniTy, H.semInterp.resolvedTy.ty = .Slice elemMiniTy →
                    arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝ ∗
                H.semInterp.ownPlace γt p_wide v_in)))
  | [], Γ_acc, _, _ => by
    iintro _
    iexists Γ_acc
    isplitr; · ipureintro; exact ⟨(fun _ _ => rfl), (fun _ h => by cases h)⟩
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | (ℓ, σ, ty) :: rest, Γ_acc, hnd, hres_out => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hnd_hd : ∀ p ∈ rest, p.2.1 ≠ σ := fun p hp heq => hnd.1 (by simpa [heq] using List.mem_map_of_mem (f := fun q => q.2.1) hp)
    iintro Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hlist with ⟨Hhd, Htl⟩
    icases Hhd with ⟨%a_l1, %⟨hΓ'0, hbr0⟩, Hpay⟩
    obtain ⟨⟨H, hres⟩, _⟩ := hres_out (ℓ, σ, ty) (.head _) ⟨a_l1⟩
    have hpay_eq :
        LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty a_l1 =
          iprop(∃ a_hi : H.HiTy,
            ⌜bridge.rel ty H hres a_l1 a_hi⌝ ∗
            ((⌜(match ovsStripPatternsCore ty with | .slice _ => U (L ℓ) = none | _ => True)⌝ ∗
                hiLoanMutTok H γt (L ℓ) a_hi) ∨
              ∃ (ℓ_w : LLBC.Loan) (p_thin p_wide : MrPlace) (N : Nat)
                (arrMiniTy : _root_.MiniRust.Ty) (id : AllocId) (off : Offset),
                ⌜(∃ e_sl, ovsStripPatternsCore ty = .slice e_sl) ∧ U (L ℓ) = some N⌝ ∗
                ((L ℓ) ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗ place_meta T p_thin arrMiniTy id off ∗
                ⌜p_thin.ptr.metadata = none ∧
                  p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                  p_wide.aligned = p_thin.aligned ∧
                  (∀ elemMiniTy, H.semInterp.resolvedTy.ty = .Slice elemMiniTy →
                    arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝ ∗
                hiLoanMutTok H γt ℓ_w a_hi)) := by
      unfold LoanMutSlotPayload; dsimp only
      split <;> rename_i hres'
      · rw [hres] at hres'; cases hres'; rfl
      · rw [hres] at hres'; cases hres'
    irevert Hpay; rw [hpay_eq]; iintro ⟨%a_hi, %hrel, Hdisj⟩
    let Γ_mid := Γ_acc.insert σ H a_hi
    icases reaf_extract_outSyms_hi env ctx bridge L γt slotRes U Γ' rest Γ_mid hnd.2
      (fun p hp => hres_out p (.tail _ hp)) $$ Htl with ⟨%Γ_fin, %⟨hΓ_eq, hΓ_rest⟩, Htl'⟩
    have hbinds_hd : Γ_fin.Binds σ H a_hi := by
      have heq_s := hΓ_eq σ hnd_hd
      change Γ_fin.get? σ = Γ_mid.get? σ at heq_s
      rw [SymValTypedEnv.get?_insert_self] at heq_s
      exact ⟨⟨H, a_hi⟩, heq_s, rfl, rfl⟩
    iexists Γ_fin
    isplitr
    · ipureintro
      refine ⟨fun σ₀ hne => ?_, fun p hp => ?_⟩
      · have hne1 : σ ≠ σ₀ := hne (ℓ, σ, ty) (.head _)
        exact (hΓ_eq σ₀ fun p hp => hne p (.tail _ hp)).trans (SymValTypedEnv.get?_insert_ne Γ_acc hne1.symm H a_hi)
      · rcases List.mem_cons.mp hp with rfl | htl
        · exact ⟨H, hres, a_hi, a_l1, hbinds_hd, hΓ'0, hrel, hbr0⟩
        · exact hΓ_rest p htl
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitr [Htl']
    · icases Hdisj with ⟨H1 | H2⟩
      · unfold hiLoanMutTok HiTyRel.ownHiPlace
        icases H1 with ⟨_, Htok⟩
        icases Htok with ⟨%p_loc, %v_in, #Haddr, HownR, Hpl⟩
        iexists H, hres, a_hi, v_in
        isplitr; · ipureintro; exact hbinds_hd
        isplitl [HownR]; · iexact HownR
        ileft; iexists p_loc; iframe Haddr Hpl
      · unfold hiLoanMutTok HiTyRel.ownHiPlace
        icases H2 with ⟨%ℓ_w, %p_thin, %p_wide, %N, %arrMiniTy, %id, %off, %hU, #Ht, #Hw, #Hpm, %hw_meta, Htok⟩
        icases Htok with ⟨%p_w, %v_in, #Haddr_w, HownR, Hpl⟩
        icases loanAddrTok_agree_wand $$ Hw Haddr_w with %hpw
        subst p_w
        iexists H, hres, a_hi, v_in
        isplitr; · ipureintro; exact hbinds_hd
        isplitl [HownR]; · iexact HownR
        iright; iexists ℓ_w, p_thin, p_wide, N, arrMiniTy, id, off
        isplitr; · ipureintro; exact hU
        isplitr; · iexact Ht
        isplitr; · iexact Hw
        isplitr; · iexact Hpm
        isplitr; · ipureintro; exact hw_meta
        iexact Hpl
    · iexact Htl'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem reaf_nestedInnerAddrPins_sym_eq_emp (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (ℓ : LLBC.Loan) (σ : SymId) (ty_s : SymTy) :
    ∀ τ : SymTy,
      NestedInnerAddrPins (GF := GF) krate L io placePin ℓ (fun _ => 0) (.sym σ ty_s) τ = iprop(emp) := by
  intro τ; unfold NestedInnerAddrPins
  induction τ with
  | pattern base _ ih => rw [NestedInnerAddrPinsStep.eq_def]; exact ih
  | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def]
  | _ => rw [NestedInnerAddrPinsStep.eq_def]

private theorem reaf_anonValMutPayloads_borMut_sym
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω' : SymState) (env' : SymExecEnv sc.ctx) (placePin : BackSlotKey → List MrPlace)
    (ℓ : LLBC.Loan) (σ : SymId) (ty : SymTy) (v_mut : LLBCVal)
    (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? ty = some H)
    (a_l1 : sc.ctx.carrier ty) (hget : env'.vals σ ty = some a_l1)
    (hbr : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty a_l1) :
    (if isUnsizedTarget sc.env ty then iprop(emp)
     else ∃ (p_loc : MrPlace) (v_in : LLBCVal),
       ⌜v_mut = .borrowMut (L ℓ) v_in⌝ ∗ ((L ℓ) ↦addr p_loc) ∗ H.semInterp.ownPlace γt p_loc v_in) ⊢@{IProp GF}
      AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
        Ω' env' placePin (.borrowMut ℓ (.sym σ ty)) (.ref .erased ty .Mut) v_mut := by
  rw [AnonValMutPayloads.eq_def]; dsimp only
  have hev : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals (.sym σ ty) ty a_l1 :=
    cast (by rfl) (EvalSymVal.sym hget (by simp [SymTy.eqUpToErasedRegions]) (rfl : sc.ctx.carrier ty = sc.ctx.carrier ty))
  have hpins := reaf_nestedInnerAddrPins_sym_eq_emp (GF := GF) krate L env'.innerOrigin placePin ℓ σ ty ty
  cases hu : isUnsizedTarget sc.env ty with
  | true =>
    simp only [↓reduceIte]; iintro _
    iexists a_l1; isplitr; · ipureintro; exact ⟨hev, hbr⟩
    rw [hpins]; itrivial
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hres]
    iintro ⟨%p_loc, %v_in, %hv, #Haddr, Hpl⟩
    iexists a_l1, p_loc
    isplitr; · ipureintro; exact ⟨hev, hbr⟩
    isplitr; · iexact Haddr
    subst hv; dsimp only
    isplitl [Hpl]; · iexact Hpl
    rw [hpins]; itrivial

theorem reaf_finalize_outSyms_ownVal
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan)
    (Γ_fin : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω' : SymState) (env' : SymExecEnv sc.ctx) (placePin : BackSlotKey → List MrPlace) :
    ∀ outSyms : List (LLBC.Loan × SymId × SymTy),
      (∀ p ∈ outSyms, Nonempty (sc.ctx.carrier p.2.2) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true)) →
      (∀ p ∈ outSyms, ∃ a_l1 : sc.ctx.carrier p.2.2,
        env'.vals p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p.2.2 a_l1) →
      ([∗list] p ∈ outSyms,
        ∃ (H : HiTyRel T GF Eff pc) (_hres : sc.env.resolve? p.2.2 = some H)
          (a_hi : H.HiTy) (v_in : LLBCVal),
          ⌜Γ_fin.Binds p.2.1 H a_hi⌝ ∗
          H.ownRel γt a_hi v_in ∗
          ((∃ p_loc : MrPlace, (L p.1 ↦addr p_loc) ∗ H.semInterp.ownPlace γt p_loc v_in) ∨
           (∃ (ℓ_w : LLBC.Loan) (p_thin p_wide : MrPlace) (N : Nat)
              (arrMiniTy : _root_.MiniRust.Ty) (id : AllocId) (off : Offset),
              ⌜(∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) ∧ U (L p.1) = some N⌝ ∗
              ((L p.1) ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗ place_meta T p_thin arrMiniTy id off ∗
              ⌜p_thin.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p_thin.aligned ∧
                (∀ elemMiniTy, H.semInterp.resolvedTy.ty = .Slice elemMiniTy →
                  arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝ ∗
              H.semInterp.ownPlace γt p_wide v_in))) -∗
      ([∗list] p ∈ outSyms, ∃ v_mut : LLBCVal,
        OwnValLoanFrac sc.env L Γ_fin Γ_symB S γt BorShrFracMap.empty
          (.borrowMut p.1 (.sym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut ∗
        AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
          Ω' env' placePin (.borrowMut p.1 (.sym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut)
  | [], _, _ => by
    iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | (ℓ, σ, ty) :: rest, hres_out, hbr_flat => by
    iintro Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hlist with ⟨Hhd, Htl⟩
    icases reaf_finalize_outSyms_ownVal sc L Γ_fin Γ_symB S γt slotRes U Ω' env' placePin rest
      (fun p hp => hres_out p (.tail _ hp)) (fun p hp => hbr_flat p (.tail _ hp)) $$ Htl with Htl_res
    obtain ⟨a_l1, hget_l1, hbr_l1⟩ := hbr_flat (ℓ, σ, ty) (.head _)
    have hhd_step :
        (∃ (H : HiTyRel T GF Eff pc) (_hres : sc.env.resolve? ty = some H)
          (a_hi : H.HiTy) (v_in : LLBCVal),
          ⌜Γ_fin.Binds σ H a_hi⌝ ∗
          H.ownRel γt a_hi v_in ∗
          ((∃ p_loc : MrPlace, (L ℓ ↦addr p_loc) ∗ H.semInterp.ownPlace γt p_loc v_in) ∨
           (∃ (ℓ_w : LLBC.Loan) (p_thin p_wide : MrPlace) (N : Nat)
              (arrMiniTy : _root_.MiniRust.Ty) (id : AllocId) (off : Offset),
              ⌜(∃ e_sl, ovsStripPatternsCore ty = .slice e_sl) ∧ U (L ℓ) = some N⌝ ∗
              ((L ℓ) ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗ place_meta T p_thin arrMiniTy id off ∗
              ⌜p_thin.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p_thin.aligned ∧
                (∀ elemMiniTy, H.semInterp.resolvedTy.ty = .Slice elemMiniTy →
                  arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝ ∗
              H.semInterp.ownPlace γt p_wide v_in))) ⊢@{IProp GF}
        ∃ v_mut : LLBCVal,
          OwnValLoanFrac sc.env L Γ_fin Γ_symB S γt BorShrFracMap.empty
            (.borrowMut ℓ (.sym σ ty)) (.ref .erased ty .Mut) v_mut ∗
          AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
            Ω' env' placePin (.borrowMut ℓ (.sym σ ty)) (.ref .erased ty .Mut) v_mut := by
      iintro ⟨%H, %hres, %a_hi, %v_in, %hb, HownR, Hdisj⟩
      ihave Hsym := (OwnValLoanFrac_sym_iff (env := sc.env) (L := L) (Γ := Γ_fin) (Γ_symB := Γ_symB)
        (S := S) (γt := γt) (F := BorShrFracMap.empty.atInner) σ ty ty v_in a_hi hres hb).2 $$ HownR
      have hsem : sc.env.resolveSem? ty = some H.semInterp := by simp [HiTypeEnv.resolveSem?, hres]
      icases Hdisj with ⟨Hd1 | Hd2⟩
      · icases Hd1 with ⟨%p_loc, #Haddr, Hpl⟩
        cases hsz : isUnsizedTarget sc.env ty with
        | false =>
          iexists (.borrowMut (L ℓ) v_in)
          isplitl [Hsym]
          · iapply (OwnValLoanFrac_borrowMut_sized_iff (env := sc.env) (L := L) (Γ := Γ_fin)
              (Γ_symB := Γ_symB) (S := S) (γt := γt) (F := BorShrFracMap.empty)
              ℓ (.sym σ ty) .erased ty (.borrowMut (L ℓ) v_in) hsz).2
            iexists v_in; isplitr; { ipureintro; rfl }; iexact Hsym
          · iapply (reaf_anonValMutPayloads_borMut_sym sc L γt slotRes U Ω' env' placePin ℓ σ ty
              (.borrowMut (L ℓ) v_in) H hres a_l1 hget_l1 hbr_l1)
            simp only [hsz, Bool.false_eq_true, ↓reduceIte]
            iexists p_loc, v_in; isplitr; { ipureintro; rfl }; iframe Haddr Hpl
        | true =>
          have hunsized : H.semInterp.resolvedTy.pointee.layout.isSized = false := by
            simp [isUnsizedTarget, hsem] at hsz; exact hsz
          iexists (.borrowRes (L ℓ))
          isplitl [Hpl Hsym]
          · iapply (OwnValLoanFrac_borrowMut_unsized_of_native (env := sc.env) (L := L) (Γ := Γ_fin)
              (Γ_symB := Γ_symB) (S := S) (γt := γt) (F := BorShrFracMap.empty)
              ℓ (.sym σ ty) .erased ty p_loc v_in hsem hunsized)
            iframe Haddr Hpl Hsym
          · iapply (reaf_anonValMutPayloads_borMut_sym sc L γt slotRes U Ω' env' placePin ℓ σ ty
              (.borrowRes (L ℓ)) H hres a_l1 hget_l1 hbr_l1)
            simp only [hsz, ↓reduceIte]; itrivial
      · icases Hd2 with ⟨%ℓ_w, %p_thin, %p_wide, %N, %arrMiniTy, %id, %off, %h_sl_u, #Ht, #Hw, #Hpm, %hw_meta, Hpl⟩
        have huns_ty := (hres_out (ℓ, σ, ty) (.head _) ⟨a_l1⟩).2 h_sl_u.1
        have hunsized : H.semInterp.resolvedTy.pointee.layout.isSized = false := by
          simp [isUnsizedTarget, hsem] at huns_ty; exact huns_ty
        iexists (.borrowRes ℓ_w)
        isplitl [Hpl Hsym]
        · iapply (OwnValLoanFrac_borrowMut_unsized_of_wide sc.env L Γ_fin Γ_symB S γt BorShrFracMap.empty
            ℓ ℓ_w (.sym σ ty) .erased ty p_thin p_wide N arrMiniTy id off v_in hsem hunsized
            hw_meta.1 hw_meta.2.1 hw_meta.2.2.1 trivial hw_meta.2.2.2)
          iframe Hw Ht Hpm Hpl Hsym
        · iapply (reaf_anonValMutPayloads_borMut_sym sc L γt slotRes U Ω' env' placePin ℓ σ ty
            (.borrowRes ℓ_w) H hres a_l1 hget_l1 hbr_l1)
          simp only [huns_ty, ↓reduceIte]; itrivial
    ihave Hhd_res := hhd_step $$ Hhd
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    iframe Hhd_res Htl_res

theorem reaf_newAnons_interp_and_sums_modeA
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {opaqueAdts : List TypeDeclId} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω' : SymState} {env' : SymExecEnv ctx} {placePin : BackSlotKey → List MrPlace} :
    ∀ (newAnons : List (LLBC.Unnamed × ReafAnonKind))
      (shrPairs : List (AbsProjEntry × AbsEntryFrac))
      (outSyms : List (LLBC.Loan × SymId × SymTy)),
      (newAnons.map Prod.fst).Nodup →
      (∀ p ∈ shrPairs, ∃ ℓ ty, p.1 = .borrowShr ℓ ty) →
      (∀ p ∈ shrPairs, p.2 ≠ .parked) →
      (newAnons.filterMap (fun p => match p.2 with | .borMut ℓ σ ty => some (ℓ, σ, ty) | .borShr _ _ => none) = outSyms) →
      (newAnons.filterMap (fun p => match p.2 with | .borShr ℓ ty => some (ℓ, ty) | .borMut _ _ _ => none) =
        shrPairs.filterMap (fun p => match p.1 with | .borrowShr ℓ ty => some (ℓ, ty) | _ => none)) →
      ([∗list] p ∈ shrPairs, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) -∗
      ([∗list] p ∈ outSyms, ∃ v_mut : LLBCVal,
        OwnValLoanFrac env L Γ Γ_symB S γt BorShrFracMap.empty
          (.borrowMut p.1 (.sym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut ∗
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig
          Ω' env' placePin (.borrowMut p.1 (.sym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut) -∗
      ∃ (F_na : LLBC.Unnamed → BorShrFracMap) (llbc_na : LLBC.Unnamed → LLBCVal),
        ⌜(∀ (owns₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan),
          (newAnons.map fun p => valShrFracSum owns₀ L₀ (F_na p.1) ℓ_phys p.2.val).sum =
            (shrPairs.map (fun p => match p.1, p.2 with
              | .borrowShr ℓ _, .shr q => if L₀ ℓ == ℓ_phys then q.val else 0
              | _, _ => 0)).sum) ∧
         (∀ (owns₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan),
          (newAnons.map fun p => valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_phys p.2.val).sum = 0 ∧
          (newAnons.map fun p => valResFracSum owns₀ L₀ (F_na p.1) ℓ_phys p.2.val).sum = 0)⌝ ∗
        ([∗list] p ∈ newAnons,
          OwnValLoanFrac env L Γ Γ_symB S γt (F_na p.1) p.2.val p.2.ty (llbc_na p.1) ∗
          AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig
            Ω' env' placePin p.2.val p.2.ty (llbc_na p.1))
  | [], shrPairs, outSyms, _, hsp, _, hfm, hfs => by
    iintro Hsp Hout
    cases outSyms with
    | cons _ _ => simp at hfm
    | nil =>
      cases shrPairs with
      | cons p _ => obtain ⟨ℓ, ty, h1⟩ := hsp p (.head _); simp only [List.filterMap_cons, h1] at hfs; simp at hfs
      | nil =>
        iexists (fun _ => BorShrFracMap.empty), (fun _ => .unit)
        isplitr; · ipureintro; exact ⟨fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
        · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | (u, kind) :: rest, shrPairs, outSyms, hnd, hsp, hnp, hfm, hfs => by
    rw [List.map_cons, List.nodup_cons] at hnd
    cases kind with
    | borShr ℓ ty =>
      simp only [List.filterMap_cons] at hfm hfs
      cases shrPairs with
      | nil => simp at hfs
      | cons sp shrRest =>
        obtain ⟨ℓ₀, ty₀, hsp0⟩ := hsp sp (.head _)
        simp only [List.filterMap_cons, hsp0, List.cons.injEq, Prod.mk.injEq] at hfs
        rcases hfs with ⟨⟨rfl, rfl⟩, hfs'⟩
        iintro Hsp Hout
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hsp with ⟨Hsp_hd, Hsp_tl⟩
        icases reaf_newAnons_interp_and_sums_modeA rest shrRest outSyms hnd.2
          (fun p hp => hsp p (.tail _ hp)) (fun p hp => hnp p (.tail _ hp))
          hfm hfs' $$ Hsp_tl Hout with
          ⟨%F_tl, %ll_tl, %⟨hsum_tl, hzero_tl⟩, Hna_tl⟩
        irevert Hsp_hd; rw [hsp0]; unfold InterpAbsEntryF; dsimp only
        cases hp : S.get? (L ℓ) with
        | none => iintro %hf; cases hf
        | some pin =>
          cases hsp2 : sp.2 with
          | none | sub _ => iintro %hf; cases hf
          | parked => exact absurd hsp2 (hnp sp (.head _))
          | shr q =>
            iintro Htok
            let F_na : LLBC.Unnamed → BorShrFracMap := fun w => if w = u then BorShrFracMap.singleton ℓ q else F_tl w
            let llbc_na : LLBC.Unnamed → LLBCVal := fun w => if w = u then .borrowShr (L ℓ) else ll_tl w
            have hF_tl : ∀ p ∈ rest, F_na p.1 = F_tl p.1 := fun p hp' => by
              have hne : p.1 ≠ u := fun he => hnd.1 (by simpa [he] using List.mem_map_of_mem (f := Prod.fst) hp')
              simp [F_na, hne]
            have hll_tl : ∀ p ∈ rest, llbc_na p.1 = ll_tl p.1 := fun p hp' => by
              have hne : p.1 ≠ u := fun he => hnd.1 (by simpa [he] using List.mem_map_of_mem (f := Prod.fst) hp')
              simp [llbc_na, hne]
            iexists F_na, llbc_na; isplitr
            · ipureintro; refine ⟨fun owns₀ L₀ ℓ_phys => ?_, fun owns₀ L₀ ℓ_phys => ?_⟩
              · simp only [List.map_cons, List.sum_cons]
                rw [reaf_rat_sum_eq rest _ _ (fun p hp' => by rw [hF_tl p hp']), hsum_tl owns₀ L₀ ℓ_phys, hsp0, hsp2]
                have hhd : valShrFracSum owns₀ L₀ (F_na u) ℓ_phys (ReafAnonKind.borShr ℓ ty).val = if L₀ ℓ == ℓ_phys then q.val else 0 := by
                  dsimp only [ReafAnonKind.val]; rw [valShrFracSum.eq_def]; simp [F_na]
                rw [hhd]
              · simp only [List.map_cons, List.sum_cons]
                have hm2 := reaf_rat_sum_eq rest (fun p => valResFracSum owns₀ L₀ (F_na p.1) ℓ_phys p.2.val)
                  (fun p => valResFracSum owns₀ L₀ (F_tl p.1) ℓ_phys p.2.val) fun p hp' => by rw [hF_tl p hp']
                have hz1 : valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_phys (ReafAnonKind.borShr ℓ ty).val = 0 := by
                  dsimp only [ReafAnonKind.val]; rw [valSymBShrFracSum.eq_def]
                have hz2 : valResFracSum owns₀ L₀ (F_na u) ℓ_phys (ReafAnonKind.borShr ℓ ty).val = 0 := by
                  dsimp only [ReafAnonKind.val]; rw [valResFracSum.eq_def]
                rw [(hzero_tl owns₀ L₀ ℓ_phys).1, hm2, (hzero_tl owns₀ L₀ ℓ_phys).2, hz1, hz2, Rat.zero_add]; exact ⟨rfl, rfl⟩
            · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2; isplitl [Htok]
              · simp only [ReafAnonKind.val, ReafAnonKind.ty, F_na, llbc_na, ↓reduceIte]; isplitl [Htok]
                · iapply (OwnValLoanFrac_borrowShr_of_native (env := env) (L := L) (Γ := Γ) (Γ_symB := Γ_symB)
                    (S := S) (γt := γt) (F := BorShrFracMap.singleton ℓ q) ℓ ty .erased ty
                    (BorShrFracMap.get?_singleton_self ℓ q) hp); iexact Htok
                · rw [AnonValMutPayloads.eq_def]; itrivial
              · iapply (BigSepL.bigSepL_mono fun {_} {p} hm => by
                  have hm' := List.mem_of_getElem? hm; rw [hF_tl p hm', hll_tl p hm']) $$ Hna_tl
    | borMut ℓ σ ty =>
      simp only [List.filterMap_cons] at hfm hfs
      cases outSyms with
      | nil => simp at hfm
      | cons os outRest =>
        simp only [List.cons.injEq] at hfm; rcases hfm with ⟨rfl, hfm'⟩
        iintro Hsp Hout; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hout with ⟨Hout_hd, Hout_tl⟩
        icases reaf_newAnons_interp_and_sums_modeA rest shrPairs outRest hnd.2 hsp hnp hfm' hfs
          $$ Hsp Hout_tl with ⟨%F_tl, %ll_tl, %⟨hsum_tl, hzero_tl⟩, Hna_tl⟩
        icases Hout_hd with ⟨%v_mut, Hmut_tok, Hmut_pay⟩
        let F_na : LLBC.Unnamed → BorShrFracMap := fun w => if w = u then BorShrFracMap.empty else F_tl w
        let llbc_na : LLBC.Unnamed → LLBCVal := fun w => if w = u then v_mut else ll_tl w
        have hF_tl : ∀ p ∈ rest, F_na p.1 = F_tl p.1 := fun p hp' => by
          have hne : p.1 ≠ u := fun he => hnd.1 (by simpa [he] using List.mem_map_of_mem (f := Prod.fst) hp')
          simp [F_na, hne]
        have hll_tl : ∀ p ∈ rest, llbc_na p.1 = ll_tl p.1 := fun p hp' => by
          have hne : p.1 ≠ u := fun he => hnd.1 (by simpa [he] using List.mem_map_of_mem (f := Prod.fst) hp')
          simp [llbc_na, hne]
        iexists F_na, llbc_na; isplitr
        · ipureintro; refine ⟨fun owns₀ L₀ ℓ_phys => ?_, fun owns₀ L₀ ℓ_phys => ?_⟩
          · simp only [List.map_cons, List.sum_cons]
            rw [reaf_rat_sum_eq rest _ _ (fun p hp' => by rw [hF_tl p hp']), hsum_tl owns₀ L₀ ℓ_phys]
            have hz : valShrFracSum owns₀ L₀ (F_na u) ℓ_phys (ReafAnonKind.borMut ℓ σ ty).val = 0 := by
              dsimp only [ReafAnonKind.val]; rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSum.eq_def]
            rw [hz, Rat.zero_add]
          · simp only [List.map_cons, List.sum_cons]
            have hm2 := reaf_rat_sum_eq rest (fun p => valResFracSum owns₀ L₀ (F_na p.1) ℓ_phys p.2.val)
              (fun p => valResFracSum owns₀ L₀ (F_tl p.1) ℓ_phys p.2.val) fun p hp' => by rw [hF_tl p hp']
            have hz1 : valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_phys (ReafAnonKind.borMut ℓ σ ty).val = 0 := by
              dsimp only [ReafAnonKind.val]; rw [valSymBShrFracSum.eq_def]; dsimp only; rw [valSymBShrFracSum.eq_def]
            have hz2 : valResFracSum owns₀ L₀ (F_na u) ℓ_phys (ReafAnonKind.borMut ℓ σ ty).val = 0 := by
              dsimp only [ReafAnonKind.val]; rw [valResFracSum.eq_def]; dsimp only; rw [valResFracSum.eq_def]
            rw [(hzero_tl owns₀ L₀ ℓ_phys).1, hm2, (hzero_tl owns₀ L₀ ℓ_phys).2, hz1, hz2, Rat.zero_add]; exact ⟨rfl, rfl⟩
        · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2; isplitl [Hmut_tok Hmut_pay]
          · simp only [ReafAnonKind.val, ReafAnonKind.ty, F_na, llbc_na, ↓reduceIte]; iframe Hmut_tok Hmut_pay
          · iapply (BigSepL.bigSepL_mono fun {_} {p} hm => by
              have hm' := List.mem_of_getElem? hm; rw [hF_tl p hm', hll_tl p hm']) $$ Hna_tl

theorem reaf_alloc_newAnons_ownAnonSlots
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F_na : LLBC.Unnamed → BorShrFracMap) (llbc_na : LLBC.Unnamed → LLBCVal) :
    ∀ (newAnons : List (LLBC.Unnamed × ReafAnonKind))
      (Ω_base Ω_target : SymState)
      (anonTy₀? : LLBC.Unnamed → Option SymTy)
      (F_anon₀ : LLBC.Unnamed → BorShrFracMap)
      (llbcAnon₀ : LLBC.Unnamed → LLBCVal),
      (newAnons.map Prod.fst).Nodup →
      (∀ p ∈ newAnons, Ω_base.getAnon? p.1 = none) →
      Ω_target.locals = Ω_base.locals →
      Ω_target.staticLoans = Ω_base.staticLoans →
      Ω_target.anons.toList.Perm ((newAnons.map fun p => (p.1, p.2.val)) ++ Ω_base.anons.toList) →
      ([∗list] p ∈ newAnons,
        OwnValLoanFrac env L Γ Γ_symB S γt (F_na p.1) p.2.val p.2.ty (llbc_na p.1)) -∗
      OwnAnonSlots env L Γ Γ_symB S γt anonTy₀? F_anon₀ llbcAnon₀ Ω_base -∗
      ∃ (anonTy'? : LLBC.Unnamed → Option SymTy)
        (F_anon' : LLBC.Unnamed → BorShrFracMap)
        (llbcAnon' : LLBC.Unnamed → LLBCVal),
        ⌜(∀ u, Ω_base.getAnon? u = none → (∀ p ∈ newAnons, p.1 ≠ u) →
            anonTy'? u = anonTy₀? u ∧ F_anon' u = F_anon₀ u ∧ llbcAnon' u = llbcAnon₀ u) ∧
         (∀ u v, Ω_base.getAnon? u = some v →
            anonTy'? u = anonTy₀? u ∧ F_anon' u = F_anon₀ u ∧ llbcAnon' u = llbcAnon₀ u) ∧
         (∀ p ∈ newAnons, anonTy'? p.1 = some p.2.ty ∧ F_anon' p.1 = F_na p.1 ∧ llbcAnon' p.1 = llbc_na p.1)⌝ ∗
        OwnAnonSlots env L Γ Γ_symB S γt anonTy'? F_anon' llbcAnon' Ω_target
  | [], Ω_base, Ω_target, anonTy₀?, F_anon₀, llbcAnon₀, _, _, _, _, hperm => by
    iintro _ Han
    iexists anonTy₀?, F_anon₀, llbcAnon₀
    isplitr
    · ipureintro; exact ⟨fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ h => by cases h⟩
    unfold OwnAnonSlots
    simp only [List.map_nil, List.nil_append] at hperm
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm.symm).1
    iexact Han
  | (u, kind) :: rest, Ω_base, Ω_target, anonTy₀?, F_anon₀, llbcAnon₀, hnd, hnone, hloc, hstat, hperm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hnone_u : Ω_base.getAnon? u = none := hnone (u, kind) (.head _)
    let anonTy₁? : LLBC.Unnamed → Option SymTy := fun w => if w = u then some kind.ty else anonTy₀? w
    let F_anon₁ : LLBC.Unnamed → BorShrFracMap := fun w => if w = u then F_na u else F_anon₀ w
    let llbcAnon₁ : LLBC.Unnamed → LLBCVal := fun w => if w = u then llbc_na u else llbcAnon₀ w
    let Ω₁ : SymState := Ω_base.setAnon u kind.val
    have hperm_set := reaf_setAnon_anons_perm Ω_base u kind.val hnone_u
    have hperm' : Ω_target.anons.toList.Perm ((rest.map fun p => (p.1, p.2.val)) ++ Ω₁.anons.toList) := by
      refine hperm.trans ?_
      have hm := List.perm_middle (a := (u, kind.val)) (l₁ := rest.map fun p => (p.1, p.2.val)) (l₂ := Ω_base.anons.toList)
      exact hm.symm.trans (hperm_set.symm.append_left _)
    have hnone' : ∀ p ∈ rest, Ω₁.getAnon? p.1 = none := fun p hp => by
      have hne : p.1 ≠ u := fun he => hnd.1 (by simpa [he] using List.mem_map_of_mem (f := Prod.fst) hp)
      rw [SymState.getAnon?_setAnon_ne _ _ hne.symm]
      exact hnone p (.tail _ hp)
    iintro Hlist Han
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hlist with ⟨Hhd, Htl⟩
    ihave Han₁ := OwnAnonSlots_alloc_ext env L Γ Γ_symB S γt anonTy₀? F_anon₀ llbcAnon₀
      Ω_base kind.val kind.ty (F_na u) (llbc_na u) hnone_u $$ Hhd Han
    icases reaf_alloc_newAnons_ownAnonSlots env L Γ Γ_symB S γt F_na llbc_na
      rest Ω₁ Ω_target anonTy₁? F_anon₁ llbcAnon₁
      hnd.2 hnone' hloc hstat hperm' $$ Htl Han₁ with ⟨%anonTy'?, %F_anon', %llbcAnon', %⟨heq1, heq2, heq3⟩, Hfin⟩
    iexists anonTy'?, F_anon', llbcAnon'
    isplitr
    · ipureintro
      refine ⟨fun w hw hne => ?_, fun w v hw => ?_, fun p hp => ?_⟩
      · have hne_u : w ≠ u := (hne (u, kind) (.head _)).symm
        have hw1 : Ω₁.getAnon? w = none := by rw [SymState.getAnon?_setAnon_ne _ _ hne_u.symm]; exact hw
        obtain ⟨ha, hb, hc⟩ := heq1 w hw1 (fun p hp => hne p (.tail _ hp))
        simp only [anonTy₁?, F_anon₁, llbcAnon₁, hne_u, ↓reduceIte] at ha hb hc
        exact ⟨ha, hb, hc⟩
      · have hne_u : w ≠ u := fun he => by subst he; rw [hnone_u] at hw; cases hw
        have hw1 : Ω₁.getAnon? w = some v := by rw [SymState.getAnon?_setAnon_ne _ _ hne_u.symm]; exact hw
        obtain ⟨ha, hb, hc⟩ := heq2 w v hw1
        simp only [anonTy₁?, F_anon₁, llbcAnon₁, hne_u, ↓reduceIte] at ha hb hc
        exact ⟨ha, hb, hc⟩
      · rcases List.mem_cons.mp hp with rfl | htl
        · obtain ⟨ha, hb, hc⟩ := heq2 u kind.val (SymState.getAnon?_setAnon_self Ω_base u kind.val)
          simp only [anonTy₁?, F_anon₁, llbcAnon₁, ↓reduceIte] at ha hb hc
          exact ⟨ha, hb, hc⟩
        · exact heq3 p htl
    · iexact Hfin

theorem reaf_allLoans_subset_endAbs {aid : AbsId} {Ω Ω' : SymState} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hA_mem : A ∈ Ω.abs)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω') :
    ∀ ℓ ∈ Ω'.allLoans, ℓ ∈ Ω.allLoans := by
  have hsub_rem : ∀ ℓ₀ ∈ (Ω.removeAbs aid).allLoans, ℓ₀ ∈ Ω.allLoans := fun ℓ₀ hℓ₀ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ₀ ⊢
    rcases hℓ₀ with h | h | h | ⟨B, hB, hBc⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨B, (List.mem_filter.mp hB).1, hBc⟩))
  have hes_mem : ∀ e ∈ A.entries, ∀ ℓ₀, e.containsLoan ℓ₀ = true → ℓ₀ ∈ Ω.allLoans :=
    fun e he ℓ₀ hce => (mem_allLoans_iff_containsLoan Ω ℓ₀).mpr
      (Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, he, hce⟩⟩)))
  exact dagEnd_allLoans_subset_release hrel hsub_rem hes_mem

theorem reaf_extRootLoanMapInj_pres {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {aid : AbsId} {A : RegionAbs} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hA_mem : A ∈ Ω.abs)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hinj : ExtRootLoanMapInj ext Ω sglob L) :
    ExtRootLoanMapInj ext Ω' sglob L := by
  have ⟨hloc, hstat, _, _, _, _, _, _, _, habs_rel, newAnons, _, _, hperm_na, hmem_na, _⟩ :=
    reaf_release_spec hrel
  dsimp only [SymState.removeAbs] at hloc hstat habs_rel hperm_na
  have hborrowMut_in_A : ∀ p ∈ outSyms, ∃ v₀, .borrowMut p.1 v₀ ∈ A.entries := by
    have aux : ∀ {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry} {os_l : List (LLBC.Loan × SymId × SymTy)}
        {pls : List (AbsId × SymId × List RegionVar)},
        ReleaseAbsEntriesSyms false aid Ω₀ es os_l pls Ω₁ →
        ∀ p ∈ os_l, ∃ v₀, .borrowMut p.1 v₀ ∈ es := by
      intro Ω₀ Ω₁ es os_l pls hr
      induction hr with
      | nil _ => intro _ h; cases h
      | borrowShr _ _ ih => intro p hp; obtain ⟨v₀, hm⟩ := ih p hp; exact ⟨v₀, .tail _ hm⟩
      | borrowMut _ _ _ _ _ _ _ _ ih =>
        intro p hp; rcases List.mem_cons.mp hp with rfl | htl
        · exact ⟨_, .head _⟩
        · obtain ⟨v₀, hm⟩ := ih p htl; exact ⟨v₀, .tail _ hm⟩
      | projBorrows _ _ _ _ _ _ _ ih | symProjBorrow _ _ _ _ _ _ _ ih =>
        intro p hp; obtain ⟨v₀, hm⟩ := ih p hp; exact ⟨v₀, .tail _ hm⟩
    exact aux hrel
  have hsh_sub : ∀ ℓ, SymHoleHostedLoanShr Ω' ℓ → SymHoleHostedLoanShr Ω ℓ := fun ℓ ⟨h, sn, hr⟩ => by
    cases h with
    | localHole x C => exact ⟨.localHole x C, sn, by simpa [SymHole.read?, SymState.getLocal?, hloc] using hr⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hr
      cases hu : Ω'.getAnon? u with
      | none => rw [hu] at hr; cases hr
      | some v =>
        rw [hu] at hr
        rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
        · rw [List.mem_map] at hna; rcases hna with ⟨⟨_, k₀⟩, _, heq⟩; cases heq
          have hc := reaf_containsLoanShr_of_extract C k₀.val sn hr
          rw [reaf_val_containsLoanShr_bor] at hc; cases hc
        · exact ⟨.anonHole u C, sn, by simpa [SymHole.read?, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold] using hr⟩
  have habs_sh_sub : ∀ ℓ, AbsHostedLoanShr Ω' ℓ → AbsHostedLoanShr Ω ℓ := fun ℓ ⟨B, hB, sn, hsn⟩ => by
    obtain ⟨B₀, hB₀, _, _, _, _, hsub, _⟩ := habs_rel B hB
    exact ⟨B₀, (List.mem_filter.mp hB₀).1, sn, hsub _ hsn⟩
  have hmut_sub : ∀ ℓ, SymHoleHostedLoanMut Ω' ℓ → SymHoleHostedLoanMut Ω ℓ := fun ℓ ⟨h, ty, hr⟩ => by
    cases h with
    | localHole x C => exact ⟨.localHole x C, ty, by simpa [SymHole.read?, SymState.getLocal?, hloc] using hr⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hr
      cases hu : Ω'.getAnon? u with
      | none => rw [hu] at hr; cases hr
      | some v =>
        rw [hu] at hr
        rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
        · rw [List.mem_map] at hna; rcases hna with ⟨⟨_, k₀⟩, _, heq⟩; cases heq
          exfalso
          cases k₀ with
          | borShr _ _ => cases C <;> simp [ReafAnonKind.val, SymValCtx.extract?] at hr
          | borMut _ _ _ =>
            cases C with
            | hole => simp [ReafAnonKind.val, SymValCtx.extract?] at hr
            | borrowMut _ C' =>
              simp only [ReafAnonKind.val, SymValCtx.extract?] at hr
              split at hr <;> try cases hr
              cases C' <;> simp [SymValCtx.extract?] at hr
            | _ => simp [ReafAnonKind.val, SymValCtx.extract?] at hr
        · exact ⟨.anonHole u C, ty, by simpa [SymHole.read?, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold] using hr⟩
  have hext_sub : ∀ ℓ, ExtMutInState ext Ω' ℓ → ExtMutInState ext Ω ℓ := fun ℓ ⟨hmem, hbm⟩ => by
    refine ⟨hmem, ?_⟩
    rcases hbm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hBc⟩
    · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
    · rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
      · rw [List.mem_map] at hna; rcases hna with ⟨⟨u₀, k₀⟩, hq, heq⟩; cases heq
        have hm := hmem_na (u₀, k₀) hq
        cases hk : k₀ with
        | borShr _ _ => rw [hk] at hv; simp [ReafAnonKind.val, SymVal.containsBorrowMut] at hv
        | borMut ℓ₀ σ₀ ty₀ =>
          rw [hk] at hv hm
          simp only [ReafAnonKind.val, SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at hv
          rcases hv with rfl | hc
          · obtain ⟨v₀, hv₀⟩ := hborrowMut_in_A _ hm.1
            exact Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨.borrowMut ℓ v₀, hv₀, by simp [AbsProjEntry.containsBorrowMut]⟩⟩)
          · cases hc
      · exact Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold, hv⟩)
    · obtain ⟨B₀, hB₀, _, _, _, _, hsub, _⟩ := habs_rel B hB
      rw [RegionAbs.containsBorrowMut, List.any_eq_true] at hBc
      rcases hBc with ⟨e, he, hce⟩
      exact Or.inr (Or.inr ⟨B₀, (List.mem_filter.mp hB₀).1, List.any_eq_true.mpr ⟨e, hsub e he, hce⟩⟩)
  exact hinj.mono
    (fun e _ ty h => by simpa [SymState.getStaticLoan?, hstat] using h)
    (fun ℓ h => by
      rcases h with h1 | ⟨e, he, rfl, hst⟩ | h3 | h4
      · exact Or.inl (hsh_sub ℓ h1)
      · exact Or.inr (Or.inl ⟨e, he, rfl, by simpa [SymState.getStaticLoan?, hstat] using hst⟩)
      · exact Or.inr (Or.inr (Or.inl (hmut_sub ℓ h3)))
      · exact Or.inr (Or.inr (Or.inr (hext_sub ℓ h4))))
    (fun ℓ h => by
      rcases h with h1 | h2 | h3
      · exact Or.inl (hsh_sub ℓ h1)
      · exact Or.inr (Or.inl (hmut_sub ℓ h2))
      · exact Or.inr (Or.inr (hext_sub ℓ h3)))
    hsh_sub
    habs_sh_sub

omit [LLBCBaseGS GF] in
theorem reaf_wireCoherent_pres
    {ctx : PolyTyCtx Eff krate fd} {ectx : EdgeResCtx ctx GF}
    {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {innerOrigin : LLBC.Loan → LLBC.Loan}
    (hwf : PartialStateWF krate Ω) (_hwf' : PartialStateWF krate Ω')
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents) (hparA : A.parents = [])
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hwire : CharonWireCoherent Ω innerOrigin ectx) :
    CharonWireCoherent Ω' innerOrigin (ectx.clearAbs aid) := by
  have ⟨_, _, _, _, _, _, _, _, hid_map, habs_rel, _⟩ := reaf_release_spec hrel
  have hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup :=
    (List.nodup_cons.mp ((cntPerm_cons_removeAbs_of_findAbs? hA huniq).map RegionAbs.id |>.nodup_iff.mp hwf.allUniqueAbs)).2
  have hfwd : ∀ P₀ ∈ Ω.abs, P₀.id ≠ aid →
      ∃ P ∈ Ω'.abs, P.id = P₀.id ∧ P.regions = P₀.regions ∧ P.parents = P₀.parents ∧ P.canEnd = P₀.canEnd ∧
        (∀ ℓ ty, .loanMut ℓ ty ∈ P.entries ↔ .loanMut ℓ ty ∈ P₀.entries) ∧
        (∀ ℓ v, .borrowMut ℓ v ∈ P.entries ↔ .borrowMut ℓ v ∈ P₀.entries) := fun P₀ hP₀ hne => by
    have hrem : P₀ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hP₀, bne_iff_ne.mpr hne⟩
    rcases List.mem_map.mp (hid_map ▸ List.mem_map_of_mem hrem) with ⟨P, hP, hid⟩
    obtain ⟨B₀, hB₀, hid₀, hreg₀, hpar₀, hcan₀, _, hlm₀, _, hbm₀⟩ := habs_rel P hP
    have hB₀_eq := dagEnd_abs_eq_of_id_eq hnd_rem hB₀ hrem (hid₀.symm.trans hid)
    subst hB₀_eq
    exact ⟨P, hP, hid, hreg₀, hpar₀, hcan₀, hlm₀, hbm₀⟩
  have hrev : ∀ B ∈ Ω'.abs, ∃ B₀ ∈ Ω.abs, B.id ≠ aid ∧ B.id = B₀.id ∧ B.regions = B₀.regions ∧
      B.parents = B₀.parents ∧ B.canEnd = B₀.canEnd ∧
      (∀ ℓ ty, .loanMut ℓ ty ∈ B.entries ↔ .loanMut ℓ ty ∈ B₀.entries) ∧
      (∀ ℓ v, .borrowMut ℓ v ∈ B.entries ↔ .borrowMut ℓ v ∈ B₀.entries) := fun B hB =>
    let ⟨B₀, hB₀, hid, hreg, hpar, hcan, _, hlm, _, hbm⟩ := habs_rel B hB
    ⟨B₀, (List.mem_filter.mp hB₀).1, hid ▸ bne_iff_ne.mp (List.mem_filter.mp hB₀).2, hid, hreg, hpar, hcan, hlm, hbm⟩
  refine ⟨fun C hC x hx => ?_, fun C hC o r τ hm => ?_, fun P hP o r τ hm => ?_,
    fun A₁ hA₁ ℓ₁ ty₁ hlm1 A₂ hA₂ ℓ₂ ty₂ hlm2 heq => ?_,
    fun A₁ hA₁ hc₁ ℓ₁ v₁ ty₁ hbm1 hpt1 htb1 ℓ₂ v₂ ty₂ hbm2 hpt2 htb2 hne => ?_,
    fun A_o hAo ℓ ty_in hlm htb r τ hne hcr hgb ⟨P₀, hP₀, hp, hr⟩ => ?_,
    fun P hP hcP ℓ v₀ ty₀ hbm hpt htb r τ hne hcr hgb ⟨C₀, hC₀, hp, hr⟩ => ?_⟩
  · obtain ⟨C₀, hC₀, hneC, hidC, _, hparC, _, _, _⟩ := hrev C hC
    simp only [EdgeResCtx.clearAbs, beq_false_of_ne hneC, Bool.false_eq_true, ↓reduceIte] at hx
    obtain ⟨P₀, hP₀, hp1, hp2⟩ := hwire.outerPipeIn_backed C₀ hC₀ x (hidC ▸ hx)
    have hneP : P₀.id ≠ aid := fun h => hnoWaiter C₀ hC₀ (h ▸ hp1)
    obtain ⟨P, hP, hidP, _⟩ := hfwd P₀ hP₀ hneP
    exact ⟨P, hP, hparC.symm ▸ hidP.symm ▸ hp1, by dsimp only [EdgeResCtx.clearAbs]; rw [hidP]; simp [beq_false_of_ne hneP, hp2]⟩
  · obtain ⟨C₀, hC₀, hneC, hidC, hregC, hparC, _, _, _⟩ := hrev C hC
    simp only [EdgeResCtx.clearAbs, beq_false_of_ne hneC, Bool.false_eq_true, ↓reduceIte] at hm
    obtain ⟨hr, hne, hdisj⟩ := hwire.innerIn_backed C₀ hC₀ o r τ (hidC ▸ hm)
    refine ⟨hregC.symm ▸ hr, hne, ?_⟩
    rcases hdisj with ⟨P₀, hP₀, hp1, ℓ₀, v₀, ty₀, hbm₀, hpt, htb, horig, hgb⟩ | ⟨M₀, hM₀, hmpar, hcanM⟩
    · obtain ⟨P, hP, hidP, _, _, _, _, hbmP⟩ := hfwd P₀ hP₀ (fun h => hnoWaiter C₀ hC₀ (h ▸ hp1))
      exact Or.inl ⟨P, hP, hparC.symm ▸ hidP.symm ▸ hp1, ℓ₀, v₀, ty₀, (hbmP ℓ₀ v₀).mpr hbm₀, hpt, htb, horig, hgb⟩
    · obtain ⟨M, hM, hidM, _, _, hcanM', _, _⟩ := hfwd M₀ hM₀ (fun h => hnoWaiter C₀ hC₀ (h ▸ hmpar))
      exact Or.inr ⟨M, hM, hparC.symm ▸ hidM.symm ▸ hmpar, hcanM'.symm ▸ hcanM⟩
  · obtain ⟨P₀, hP₀, hneP, hidP, hregP, hparP, _, _, _⟩ := hrev P hP
    simp only [EdgeResCtx.clearAbs, beq_false_of_ne hneP, Bool.false_eq_true, ↓reduceIte] at hm
    obtain ⟨hr, hne_r, hdisj⟩ := hwire.innerOut_backed P₀ hP₀ o r τ (hidP ▸ hm)
    refine ⟨hregP.symm ▸ hr, hne_r, ?_⟩
    rcases hdisj with ⟨Al₀, hAl₀, hpa, ℓ, ty_in, hlm₀, htb, horig, hgb⟩ | ⟨M₀, hM₀, hmpar, hcanM⟩
    · obtain ⟨Al, hAl, hidAl, _, _, _, hlmAl, _⟩ := hfwd Al₀ hAl₀ (fun h => hnoWaiter P₀ hP₀ (h ▸ hpa))
      exact Or.inl ⟨Al, hAl, hparP.symm ▸ hidAl.symm ▸ hpa, ℓ, ty_in, (hlmAl ℓ ty_in).mpr hlm₀, htb, horig, hgb⟩
    · obtain ⟨M, hM, hidM, _, _, hcanM', _, _⟩ := hfwd M₀ hM₀ (fun h => hnoWaiter P₀ hP₀ (h ▸ hmpar))
      exact Or.inr ⟨M, hM, hparP.symm ▸ hidM.symm ▸ hmpar, hcanM'.symm ▸ hcanM⟩
  · obtain ⟨A₁₀, hA₁₀, _, _, _, _, _, hlm1_iff, _⟩ := hrev A₁ hA₁; obtain ⟨A₂₀, hA₂₀, _, _, _, _, _, hlm2_iff, _⟩ := hrev A₂ hA₂
    exact hwire.loanMut_origin_ty_compat A₁₀ hA₁₀ ℓ₁ ty₁ ((hlm1_iff ℓ₁ ty₁).mp hlm1) A₂₀ hA₂₀ ℓ₂ ty₂ ((hlm2_iff ℓ₂ ty₂).mp hlm2) heq
  · obtain ⟨A₁₀, hA₁₀, _, _, _, _, hc1_eq, _, hbm1_iff⟩ := hrev A₁ hA₁
    exact hwire.borrowMut_origin_inj A₁₀ hA₁₀ (hc1_eq.symm ▸ hc₁) ℓ₁ v₁ ty₁ ((hbm1_iff ℓ₁ v₁).mp hbm1) hpt1 htb1
      ℓ₂ v₂ ty₂ ((hbm1_iff ℓ₂ v₂).mp hbm2) hpt2 htb2 hne
  · obtain ⟨A_o0, hAo0, hneAo, hidAo, _, _, _, hlm_iff, _⟩ := hrev A_o hAo
    obtain ⟨P₀0, hP₀0, _, hidP0, hregP0, hparP0, _, _, _⟩ := hrev P₀ hP₀
    obtain ⟨P_t0, hPt0, hp_t0, hr_t0, hin_t0, hex_t0⟩ := hwire.innerOut_unsplit_complete_exact A_o0 hAo0 ℓ ty_in
      ((hlm_iff ℓ ty_in).mp hlm) htb r τ hne hcr hgb ⟨P₀0, hP₀0, hidAo.symm ▸ (hparP0 ▸ hp), hregP0 ▸ hr⟩
    have hnePt : P_t0.id ≠ aid := fun he => by rw [hwf.abs_eq_of_findAbs? hA hPt0 he, hparA] at hp_t0; cases hp_t0
    obtain ⟨P_t, hPt, hidPt, hregPt, hparPt, _, _, _⟩ := hfwd P_t0 hPt0 hnePt
    exact ⟨P_t, hPt, hidAo ▸ hparPt.symm ▸ hp_t0, hregPt.symm ▸ hr_t0,
      by dsimp only [EdgeResCtx.clearAbs]; rw [hidPt]; simp [beq_false_of_ne hnePt, hin_t0],
      fun τ₀ hτ₀ => by dsimp only [EdgeResCtx.clearAbs] at hτ₀; rw [hidPt] at hτ₀; simp only [beq_false_of_ne hnePt, Bool.false_eq_true, ↓reduceIte] at hτ₀; exact hex_t0 τ₀ hτ₀⟩
  · obtain ⟨P₀, hP₀, _, hidP, _, _, hcP0, _, hbm_iff⟩ := hrev P hP
    obtain ⟨C₀0, hC₀0, _, hidC0, hregC0, hparC0, _, _, _⟩ := hrev C₀ hC₀
    obtain ⟨C_t0, hCt0, hp_t0, hr_t0, hin_t0, hex_t0⟩ := hwire.innerIn_unreleased_complete_exact P₀ hP₀ (hcP0.symm ▸ hcP)
      ℓ v₀ ty₀ ((hbm_iff ℓ v₀).mp hbm) hpt htb r τ hne hcr hgb ⟨C₀0, hC₀0, hidP.symm ▸ (hparC0 ▸ hp), hregC0 ▸ hr⟩
    have hneCt : C_t0.id ≠ aid := fun he => by rw [hwf.abs_eq_of_findAbs? hA hCt0 he, hparA] at hp_t0; cases hp_t0
    obtain ⟨C_t, hCt, hidCt, hregCt, hparCt, _, _, _⟩ := hfwd C_t0 hCt0 hneCt
    exact ⟨C_t, hCt, hidP ▸ hparCt.symm ▸ hp_t0, hregCt.symm ▸ hr_t0,
      by dsimp only [EdgeResCtx.clearAbs]; rw [hidCt]; simp [beq_false_of_ne hneCt, hin_t0],
      fun τ₀ hτ₀ => by dsimp only [EdgeResCtx.clearAbs] at hτ₀; rw [hidCt] at hτ₀; simp only [beq_false_of_ne hneCt, Bool.false_eq_true, ↓reduceIte] at hτ₀; exact hex_t0 τ₀ hτ₀⟩

theorem reaf_interpAbsShrDagEager_removeAbs
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hreq : shrReqs aid = []) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt A.entries (F_abs aid) ∗
      InterpAbsShrDagEager env L Γ Γ_symB S γt (fun id => if id == aid then [] else shrReqs id) F_abs (Ω.removeAbs aid) := by
  have hAid : A.id = aid := dagEnd_findAbs?_id hA
  have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id => if id == aid then [] else shrReqs id
  unfold InterpAbsShrDagEager
  iintro ⟨%⟨hnd_r, hmem_r, hfr_r⟩, Hlist⟩
  ihave Hcons := (BigSepL.bigSepL_perm (PROP := IProp GF) hpermΩ).1 $$ Hlist
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hcons with ⟨HA, Hrest⟩
  irevert HA; rw [hAid, hreq]
  have hto_ent := (OwnAbsShrEntryEager.to_OwnAbsShrEntry env L Γ Γ_symB S γt [] A (F_abs aid))
  rw [OwnAbsShrEntry_nil] at hto_ent
  iintro HA; ihave HA' := hto_ent $$ HA; isplitl [HA']; · iexact HA'
  have hne_rem : ∀ B ∈ (Ω.removeAbs aid).abs, B.id ≠ aid := fun B hB he => by
    have hb := (List.mem_filter.mp hB).2; simp [he] at hb
  have hfm_eq : ((Ω.removeAbs aid).abs.flatMap fun B => shrReqs' B.id) =
      (Ω.removeAbs aid).abs.flatMap fun B => shrReqs B.id := by
    have haux_fm : ∀ Bs : List RegionAbs, (∀ B ∈ Bs, B.id ≠ aid) →
        (Bs.flatMap fun B => shrReqs' B.id) = Bs.flatMap fun B => shrReqs B.id := by
      intro Bs hneB; induction Bs with
      | nil => rfl
      | cons B Bs ih =>
        have hhd : shrReqs' B.id = shrReqs B.id := by
          dsimp only [shrReqs']; rw [beq_false_of_ne (hneB B (.head _))]; rfl
        simp only [List.flatMap_cons, hhd, ih (fun X hX => hneB X (.tail _ hX))]
    exact haux_fm _ hne_rem
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · rw [hfm_eq]
      have hperm_fm : (Ω.abs.flatMap fun B => shrReqs B.id).Perm
          (shrReqs A.id ++ ((Ω.removeAbs aid).abs.flatMap fun B => shrReqs B.id)) := by
        have haux : ∀ {xs ys : List RegionAbs}, xs.Perm ys →
            (xs.flatMap fun B => shrReqs B.id).Perm (ys.flatMap fun B => shrReqs B.id) := fun {xs ys} hp => by
          induction hp with
          | nil => exact .nil
          | cons _ _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
          | swap _ _ _ => simp only [List.flatMap_cons, ← List.append_assoc]; exact .append_right _ List.perm_append_comm
          | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
        simpa only [List.flatMap_cons] using haux hpermΩ
      have hnd_all := (hperm_fm.map Prod.fst).nodup_iff.mp hnd_r
      simp only [List.map_append] at hnd_all
      exact (List.nodup_append.mp hnd_all).2.1
    · intro B hB p hp
      have hne := hne_rem B hB
      have hp' : p ∈ shrReqs B.id := by dsimp only [shrReqs'] at hp; simpa [beq_false_of_ne hne] using hp
      exact hmem_r B (List.mem_filter.mp hB).1 p hp'
    · intro bid hfb
      by_cases hba : bid = aid
      · simp [hba]
      · simp only [beq_false_of_ne hba, Bool.false_eq_true, ↓reduceIte]
        exact hfr_r bid fun ⟨B, hB, hid⟩ => hfb ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr (hid ▸ hba)⟩, hid⟩
  · iapply (BigSepL.bigSepL_mono fun {_} {B} hm => ?_) $$ Hrest
    have hB := List.mem_of_getElem? hm
    simp only [beq_false_of_ne (hne_rem B hB), Bool.false_eq_true, ↓reduceIte]; exact .rfl

theorem reaf_interpAbsShrDagEager_endAbs_step
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {Ω_rem Ω_after : SymState}
    (hid_map : Ω_after.abs.map RegionAbs.id = Ω_rem.abs.map RegionAbs.id)
    (hlen_rem : ∀ B₀ ∈ Ω_rem.abs, B₀.entries.length = (F_abs B₀.id).length)
    (hlen_after : ∀ B ∈ Ω_after.abs, B.entries.length = (F_abs' B.id).length)
    (hzip_non : ∀ B ∈ Ω_after.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan))
    (hzip_shr : ∀ B ∈ Ω_after.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr))
    (hzip_act : ∀ B ∈ Ω_after.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
        p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω_rem ⊢@{IProp GF}
      InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs' Ω_after := by
  have hmem_match : ∀ B ∈ Ω_after.abs, ∃ B₀ ∈ Ω_rem.abs, B.id = B₀.id := fun B hB => by
    have hm : B.id ∈ Ω_rem.abs.map RegionAbs.id := by rw [← hid_map]; exact List.mem_map_of_mem hB
    rw [List.mem_map] at hm; rcases hm with ⟨B₀, hB₀, hid⟩; exact ⟨B₀, hB₀, hid.symm⟩
  have hstep_nl : ∀ (B B₀ : RegionAbs) (fs fs₀ : List AbsEntryFrac),
      (B.entries.zip fs).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip fs₀).filter (fun (e, _) => !e.isActiveLoan) →
      (∀ p ∈ B.entries.zip fs, p.1.isActiveLoan = true → p ∈ B₀.entries.zip fs₀ ∨ p.2 = .none) →
      ([∗list] p ∈ (B₀.entries.zip fs₀).filter (fun p => !p.1.isLoanShr),
        InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
      ([∗list] p ∈ (B.entries.zip fs).filter (fun p => !p.1.isLoanShr),
        InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) := by
    intro B B₀ fs fs₀ hnon hact
    have hperm_nl : ∀ xs : List (AbsProjEntry × AbsEntryFrac),
        (xs.filter (fun p => !p.1.isLoanShr)).Perm
          (xs.filter (fun p => !p.1.isActiveLoan) ++ xs.filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr)) := by
      intro xs
      have h1 := reaf_perm_filter (fun p : AbsProjEntry × AbsEntryFrac => !p.1.isActiveLoan) (xs.filter fun p => !p.1.isLoanShr)
      have hf1 : (xs.filter (fun p => !p.1.isLoanShr)).filter (fun p => !p.1.isActiveLoan) =
          xs.filter (fun p => !p.1.isActiveLoan) := by
        rw [List.filter_filter]; refine List.filter_congr fun p _ => by
          cases p.1 <;> simp [AbsProjEntry.isLoanShr, AbsProjEntry.isActiveLoan]
      have hf2 : (xs.filter (fun p => !p.1.isLoanShr)).filter (fun p => !(!p.1.isActiveLoan)) =
          xs.filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr) := by
        rw [List.filter_filter]; refine List.filter_congr fun p _ => by cases p.1.isActiveLoan <;> cases p.1.isLoanShr <;> rfl
      rwa [hf1, hf2] at h1
    have hnone_eq : ∀ {e : AbsProjEntry} {f : AbsEntryFrac},
        e.isActiveLoan = true → e.isLoanShr = false →
        (InterpAbsEntryF env L Γ Γ_symB S γt e f ⊣⊢@{IProp GF} ⌜f = .none⌝) := by
      intro e f ha hns
      cases e with
      | projBorrows _ _ _ | borrowMut _ _ | borrowShr _ _ => simp [AbsProjEntry.isActiveLoan] at ha
      | loanShr _ _ => simp [AbsProjEntry.isLoanShr] at hns
      | projLoans _ _ _ | loanMut _ _ | symProj _ _ _ _ =>
        unfold InterpAbsEntryF InterpAbsEntry; dsimp only
        isplit
        · iintro ⟨%hf, _⟩; ipureintro; exact hf
        · iintro %hf; isplitr; · { ipureintro; exact hf }; itrivial
    have hother_ext : ∀ ps : List (AbsProjEntry × AbsEntryFrac),
        (∀ p ∈ ps, p.1.isActiveLoan = true ∧ p.1.isLoanShr = false) →
        ([∗list] p ∈ ps, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
          ⌜∀ p ∈ ps, p.2 = .none⌝ := by
      intro ps hall; induction ps with
      | nil => iintro _; ipureintro; intro _ h; cases h
      | cons p ps ih =>
        refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans ?_
        iintro ⟨Hhd, Htl⟩
        ihave %hf := (hnone_eq (hall p (.head _)).1 (hall p (.head _)).2).1 $$ Hhd
        ihave %hfs := ih (fun q hq => hall q (.tail _ hq)) $$ Htl
        ipureintro; intro q hq; rcases List.mem_cons.mp hq with rfl | htl; exact hf; exact hfs q htl
    have hother_bld : ∀ ps : List (AbsProjEntry × AbsEntryFrac),
        (∀ p ∈ ps, p.1.isActiveLoan = true ∧ p.1.isLoanShr = false ∧ p.2 = .none) →
        iprop(emp) ⊢@{IProp GF} ([∗list] p ∈ ps, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) := by
      intro ps hall; induction ps with
      | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
      | cons p ps ih =>
        refine .trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2
        iintro _; isplitl []
        · iapply (hnone_eq (hall p (.head _)).1 (hall p (.head _)).2.1).2
          ipureintro; exact (hall p (.head _)).2.2
        · iapply (ih fun q hq => hall q (.tail _ hq)); itrivial
    iintro H0
    ihave Hp0 : ([∗list] p ∈ (B₀.entries.zip fs₀).filter (fun p => !p.1.isActiveLoan) ++
        (B₀.entries.zip fs₀).filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr),
        InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) $$ [H0]
    · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) (hperm_nl (B₀.entries.zip fs₀))).1; iexact H0
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hp0 with ⟨Hnon0, Hoth0⟩
    ihave %h0 : iprop(⌜∀ p ∈ (B₀.entries.zip fs₀).filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr), p.2 = .none⌝) $$ [Hoth0]
    · iapply (hother_ext ((B₀.entries.zip fs₀).filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr))
        (fun p hp => by simpa only [Bool.and_eq_true, Bool.not_eq_true'] using (List.mem_filter.mp hp).2)); iexact Hoth0
    ihave Hoth : ([∗list] p ∈ (B.entries.zip fs).filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr),
        InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) $$ []
    · iapply (hother_bld ((B.entries.zip fs).filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr)) (fun p hp => by
        have hm := List.mem_filter.mp hp
        have hm2 : p.1.isActiveLoan = true ∧ p.1.isLoanShr = false := by
          simpa only [Bool.and_eq_true, Bool.not_eq_true'] using hm.2
        refine ⟨hm2.1, hm2.2, ?_⟩
        rcases hact p hm.1 hm2.1 with hp₀ | hp_n
        · exact h0 p (List.mem_filter.mpr ⟨hp₀, hm.2⟩)
        · exact hp_n)); itrivial
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) (hperm_nl (B.entries.zip fs)).symm).1
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
    rw [hnon]; iframe Hnon0 Hoth
  have hlist_step :
      ∀ (xs ys : List RegionAbs),
        xs.map RegionAbs.id = ys.map RegionAbs.id →
        (∀ B ∈ xs, B ∈ Ω_after.abs) → (∀ B₀ ∈ ys, B₀ ∈ Ω_rem.abs) →
        ([∗list] B₀ ∈ ys, OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs B₀.id) B₀ (F_abs B₀.id)) ⊢@{IProp GF}
        ([∗list] B ∈ xs, OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs B.id) B (F_abs' B.id)) := by
    intro xs; induction xs with
    | nil =>
      intro ys hmap _ _
      cases ys with
      | nil => exact .rfl
      | cons _ _ => simp at hmap
    | cons B Bs ih =>
      intro ys hmap hxs hys
      cases ys with | nil => simp at hmap | cons B₀ B₀s =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        rcases hmap with ⟨hid, htl⟩
        refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans
          (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
        refine BI.sep_mono ?_ (ih B₀s htl (fun X hX => hxs X (.tail _ hX)) (fun X hX => hys X (.tail _ hX)))
        have hB := hxs B (.head _); have hB₀ := hys B₀ (.head _)
        have hnl_ent := hstep_nl B B₀ (F_abs' B.id) (F_abs B₀.id) (hzip_non B hB B₀ hB₀ hid) (hzip_act B hB B₀ hB₀ hid)
        have hshr_eq := hzip_shr B hB B₀ hB₀ hid
        unfold OwnAbsShrEntryEager
        cases hr : shrReqs B.id with
        | nil =>
          rw [show shrReqs B₀.id = [] from hid ▸ hr]; dsimp only
          iintro ⟨_, Hl, Hnl⟩; isplitr; · ipureintro; exact hlen_after B hB
          isplitl [Hl]; · rw [hshr_eq]; iexact Hl
          iapply hnl_ent; iexact Hnl
        | cons q reqs =>
          rw [show shrReqs B₀.id = q :: reqs from hid ▸ hr]; dsimp only
          iintro ⟨_, Hl, Hw⟩; isplitr; · ipureintro; exact hlen_after B hB
          isplitl [Hl]; · rw [hshr_eq]; iexact Hl
          iintro Hpool Hreqs; imod Hw $$ Hpool Hreqs with ⟨Hpool', H0⟩
          imodintro; isplitl [Hpool']; · iexact Hpool'
          iapply hnl_ent; iexact H0
  unfold InterpAbsShrDagEager
  iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩; isplitr
  · ipureintro; refine ⟨?_, ?_, ?_⟩
    · have hfm_eq : (Ω_after.abs.flatMap fun A => shrReqs A.id) = Ω_rem.abs.flatMap fun A => shrReqs A.id := by
        suffices haux : ∀ (xs ys : List RegionAbs), xs.map RegionAbs.id = ys.map RegionAbs.id →
            (xs.flatMap fun A => shrReqs A.id) = ys.flatMap fun A => shrReqs A.id from
          haux Ω_after.abs Ω_rem.abs hid_map
        intro xs; induction xs with | nil => intro ys hm; cases ys <;> simp at hm ⊢ | cons x xs ih =>
          intro ys hm; cases ys with | nil => simp at hm | cons y ys =>
            simp only [List.map_cons, List.cons.injEq] at hm
            simp only [List.flatMap_cons, hm.1, ih ys hm.2]
      rw [hfm_eq]; exact hnd
    · intro B hB p hp
      obtain ⟨B₀, hB₀, hid⟩ := hmem_match B hB; obtain ⟨snap, hsn⟩ := hmem B₀ hB₀ p (hid ▸ hp)
      have hzip_mem : ∃ f, (.loanShr p.1 snap, f) ∈ B₀.entries.zip (F_abs B₀.id) := by
        suffices haux : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
            es.length = fs.length → .loanShr p.1 snap ∈ es → ∃ f, (.loanShr p.1 snap, f) ∈ es.zip fs from
          haux B₀.entries (F_abs B₀.id) (hlen_rem B₀ hB₀) hsn
        intro es; induction es with | nil => intro _ _ hm; cases hm | cons e es ih =>
          intro fs hl hm; cases fs with
          | nil => simp at hl | cons f fs =>
            simp only [List.length_cons, Nat.succ.injEq] at hl
            rcases List.mem_cons.mp hm with rfl | htl; exact ⟨f, by simp⟩; exact let ⟨y, hy⟩ := ih fs hl htl; ⟨y, by simp [hy]⟩
      obtain ⟨f, hf⟩ := hzip_mem
      have hfm : (.loanShr p.1 snap, f) ∈ (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr) := List.mem_filter.mpr ⟨hf, rfl⟩
      rw [← hzip_shr B hB B₀ hB₀ hid] at hfm
      exact ⟨snap, (List.of_mem_zip (List.mem_filter.mp hfm).1).1⟩
    · intro aid haid; apply hfr aid; intro ⟨B₀, hB₀, hid₀⟩
      have hm : aid ∈ Ω_after.abs.map RegionAbs.id := by rw [hid_map]; exact List.mem_map.mpr ⟨B₀, hB₀, hid₀⟩
      rw [List.mem_map] at hm; rcases hm with ⟨B, hB, hid⟩; exact haid ⟨B, hB, hid⟩
  · iapply (hlist_step Ω_after.abs Ω_rem.abs hid_map (fun _ h => h) (fun _ h => h)); iexact Hlist

end EndAbsFlatFireStep

/-! ## Section 3: Bundled Phase-2 State-Invariant Preservation Helpers -/

section EndAbsFlatPhase2StepHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem reaf_interpAbsEntriesF_to_ownAbsShrEntryEager_nil
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (A : RegionAbs) (fs : List AbsEntryFrac) :
    InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs ⊢@{IProp GF}
      OwnAbsShrEntryEager env L Γ Γ_symB S γt [] A fs := by
  have hp := reaf_perm_filter (fun p : AbsProjEntry × AbsEntryFrac => p.1.isLoanShr) (A.entries.zip fs)
  unfold InterpAbsEntriesF OwnAbsShrEntryEager
  iintro ⟨%hl, Hz⟩; isplitr; · ipureintro; exact hl
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).1
  iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hp).1; iexact Hz

theorem reaf_allShrRefLoansPinned_pres
    {Ω Ω' : SymState} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {snaps snaps' : List SymVal} {complSyms : List SymId}
    {aid : AbsId} {A : RegionAbs} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hA_mem : A ∈ Ω.abs)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hsn_eq : snaps' = snaps)
    (hpin_all : AllShrRefLoansPinned Ω Γ_symB S L snaps complSyms) :
    AllShrRefLoansPinned Ω' Γ_symB S L snaps' complSyms := by
  obtain ⟨hloc, hstat, _, _, _, _, _, _, _, habs_rel, newAnons, _, _, hperm_na, hmem_na, _⟩ :=
    reaf_release_spec hrel
  dsimp only [SymState.removeAbs] at hloc hstat habs_rel hperm_na
  have hsymB_orig := reaf_symB_orig hloc habs_rel hperm_na
  refine ⟨fun x v hx ℓ hlr => hpin_all.1 x v (by rwa [SymState.getLocal?, ← hloc]) ℓ hlr,
    fun u v hu ℓ hlr => ?_, fun B hB e he ℓ hlr => ?_,
    fun σ e hc hg => hpin_all.2.2.2.1 σ e (hc.imp (hsymB_orig σ) id) hg,
    fun sn hsn ℓ hlr => hpin_all.2.2.2.2 sn (hsn_eq ▸ hsn) ℓ hlr⟩
  · rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
    · rw [List.mem_map] at hna; rcases hna with ⟨⟨u₀, k₀⟩, q_mem, heq⟩; cases heq
      have hm := hmem_na (u₀, k₀) q_mem
      cases hk : k₀ with
      | borMut _ _ _ =>
        rw [hk] at hlr; simp only [ReafAnonKind.val, SymVal.containsLoanShr, SymVal.containsBorrowShrRes] at hlr
        rcases hlr with h1 | h1 <;> cases h1
      | borShr _ ty₀ =>
        rw [hk] at hlr hm; simp only [ReafAnonKind.val, SymVal.containsLoanShr, SymVal.containsBorrowShrRes, beq_iff_eq] at hlr
        rcases hlr with h1 | rfl
        · cases h1
        · exact hpin_all.2.2.1 A hA_mem (.borrowShr ℓ ty₀) hm ℓ (Or.inr (by simp [AbsProjEntry.containsBorrowShrRes]))
    · exact hpin_all.2.1 u v ((Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold) ℓ hlr
  · obtain ⟨B₀, hB₀, _, _, _, _, hsub, _⟩ := habs_rel B hB
    exact hpin_all.2.2.1 B₀ (List.mem_filter.mp hB₀).1 e (hsub e he) ℓ hlr

theorem reaf_symBLeafCoherent_pres
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {Ω Ω' : SymState} {Γ Γ_fin : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {vals_symB vals_symB' : SymValEnv ctx} {env_exec env' : SymExecEnv ctx}
    {Γ' : SymValEnv ctx}
    {aid : AbsId} {A : RegionAbs} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (henv_vals : env'.vals = Γ')
    (hstat_Γ : Γ'.stat = env_exec.vals.stat)
    (hΓ'_other : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = env_exec.vals σ τ)
    (hΓ_fin_other : ∀ σ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ_fin.get? σ = Γ.get? σ)
    (hvalsB_stat : vals_symB'.stat = vals_symB.stat)
    (hvalsB_other : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → vals_symB' σ τ = vals_symB σ τ)
    (hvalsB_out : ∀ s τ, outSyms.any (fun p => p.2.1 == s) = true → vals_symB' s τ = Γ' s τ)
    (hfresh_retired_syms : ∀ p ∈ outSyms,
      ∀ σ₀ e, Γ_symB.get? σ₀ = some e →
        e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀)
    (hsbLeaf : SymBLeafCoherent env ctx bridge Ω Γ Γ_symB vals_symB env_exec) :
    SymBLeafCoherent env ctx bridge Ω' Γ_fin Γ_symB vals_symB' env' := by
  obtain ⟨hloc, hstat, _, _, _, _, _, _, _, habs_rel, newAnons, _, _, hperm_na, hmem_na, _⟩ :=
    reaf_release_spec hrel
  dsimp only [SymState.removeAbs] at hloc hstat habs_rel hperm_na
  have hsymB_orig := reaf_symB_orig hloc habs_rel hperm_na
  refine ⟨fun s hs τ => ?_, ?_, fun σ e hσ hg => ?_⟩
  · by_cases hhit : outSyms.any (fun p => p.2.1 == s) = true
    · rw [hvalsB_out s τ hhit, henv_vals]
    · have hne : ∀ p ∈ outSyms, p.2.1 ≠ s := fun p hp heq =>
        hhit (List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr heq⟩)
      have hsΩ : s ∈ Ω.allSyms := by
        rw [mem_allSyms_iff_containsSym] at hs ⊢
        rcases hs with ⟨x, v, hx, hcv⟩ | ⟨u, v, hu, hcv⟩ | ⟨B, hB, hBc⟩
        · exact Or.inl ⟨x, v, by rwa [SymState.getLocal?, ← hloc], hcv⟩
        · rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
          · rw [List.mem_map] at hna; rcases hna with ⟨⟨u₀, k₀⟩, hq, heq⟩; cases heq
            have hm := hmem_na (u₀, k₀) hq
            cases hk : k₀ with
            | borShr _ _ => rw [hk] at hcv; simp [ReafAnonKind.val, SymVal.containsSym] at hcv
            | borMut ℓ₀ σ₀ ty₀ =>
              rw [hk] at hcv hm; simp [ReafAnonKind.val, SymVal.containsSym] at hcv
              exact absurd hcv (hne _ hm.1).symm
          · exact Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold, hcv⟩)
        · obtain ⟨B₀, hB₀, _, _, _, _, hsub, _⟩ := habs_rel B hB
          rw [RegionAbs.containsSym, List.any_eq_true] at hBc; rcases hBc with ⟨e, he, hce⟩
          exact Or.inr (Or.inr ⟨B₀, (List.mem_filter.mp hB₀).1, List.any_eq_true.mpr ⟨e, hsub e he, hce⟩⟩)
      rw [hvalsB_other s τ hne, hsbLeaf.1 s hsΩ τ, henv_vals, hΓ'_other s τ hne]
  · intro ℓ ty hst
    rw [hvalsB_stat, hsbLeaf.2.1 ℓ ty (by simpa [SymState.getStaticLoan?, hstat] using hst), henv_vals, hstat_Γ]
  · have hb0 := hsbLeaf.2.2 σ e (hsymB_orig σ hσ) hg
    have hupd_bind : ∀ s τ₀, (∀ p ∈ outSyms, p.2.1 ≠ s) →
        SymBindingCoherent env ctx bridge Γ vals_symB s τ₀ →
        SymBindingCoherent env ctx bridge Γ_fin vals_symB' s τ₀ := fun s τ₀ hne hbc => by
      have hbc_g : ∀ {H : HiTyRel T GF Eff pc} {a_hi : H.HiTy}, Γ.Binds s H a_hi → Γ_fin.Binds s H a_hi :=
        fun ⟨b, hb_g, hH, hv⟩ => ⟨b, (hΓ_fin_other s hne).trans hb_g, hH, hv⟩
      rcases hbc with ⟨H, hres, a_hi, a_l1, hb, hv, hrel_b⟩ |
          ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, hsl, harr, hlen, hcast, hrel_b⟩
      · exact Or.inl ⟨H, hres, a_hi, a_l1, hbc_g hb, (hvalsB_other s τ₀ hne).trans hv, hrel_b⟩
      · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hbc_g hb,
          (hvalsB_other s (.slice el) hne).trans hsl, (hvalsB_other s (.array el len) hne).trans harr, hlen, hcast, hrel_b⟩
    refine ⟨fun s τ₀ hs => hupd_bind s τ₀ (fun p hp heq => by
        subst heq; exact absurd (hfresh_retired_syms p hp σ e hg).1
          (by rw [reaf_containsSym_symValContainsSymTy hs]; simp)) (hb0.1 s τ₀ hs),
      fun s τ₀ hs => hupd_bind s τ₀ (fun p hp heq => by
        subst heq; exact absurd hs ((hfresh_retired_syms p hp σ e hg).2 τ₀)) (hb0.2 s τ₀ hs)⟩

theorem reaf_rootShrShadowed_pres
    {env : HiTypeEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {F_loc : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {complSyms : List SymId} {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)} {projLinks : List (AbsId × SymId × List RegionVar)}
    (hwf : PartialStateWF krate Ω)
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hnl : ∀ e ∈ A.entries, e.isActiveLoan = false)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hid_map : Ω'.abs.map RegionAbs.id = (Ω.removeAbs aid).abs.map RegionAbs.id)
    (hF_rem : ∀ B₀ ∈ (Ω.removeAbs aid).abs, B₀.entries.length = (F_abs B₀.id).length)
    (hF'_len : ∀ B ∈ Ω'.abs, B.entries.length = (F_abs' B.id).length)
    (hzip_non : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan))
    (hzip_shr : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr))
    (hcons_sym : ∀ ℓ_v,
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω' Γ_symB F_loc F_anon' F_abs' ℓ_v complSyms +
        absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_v A.entries =
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω Γ_symB F_loc F_anon F_abs ℓ_v complSyms)
    (hres_sym : ∀ ℓ_v,
      stateResOnlyFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) Ω' id F_loc F_anon' F_abs' ℓ_v =
      stateResOnlyFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) Ω id F_loc F_anon F_abs ℓ_v)
    (newAnons : List (LLBC.Unnamed × ReafAnonKind))
    (hperm_na : Ω'.anons.toList.Perm ((newAnons.map fun p => (p.1, p.2.val)) ++ Ω.anons.toList)) :
    ∀ ℓ_r ℓ_p,
      RootShrShadowed env.krate S.ownsSnapFn Ω Γ_symB L F_loc F_anon F_abs ℓ_r ℓ_p complSyms →
      RootShrShadowed env.krate S.ownsSnapFn Ω' Γ_symB L F_loc F_anon' F_abs' ℓ_r ℓ_p complSyms := by
  have hA_mem : A ∈ Ω.abs := dagEnd_findAbs?_mem hA
  obtain ⟨hloc, _, han_pres, _, _, hcl_es, _, _, _, habs_rel, _, _, _, _, _, _⟩ := reaf_release_spec hrel
  dsimp only [SymState.removeAbs] at hloc habs_rel
  have hshr_mono : ∀ ℓ_r, SymStateContainsBorrowShr Ω ℓ_r → SymStateContainsBorrowShr Ω' ℓ_r := fun ℓ_r h => by
    have hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup :=
      (List.nodup_cons.mp ((cntPerm_cons_removeAbs_of_findAbs? hA huniq).map RegionAbs.id |>.nodup_iff.mp hwf.allUniqueAbs)).2
    rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B₀, hB₀, e, he, hm⟩
    · exact Or.inl ⟨x, v, by rwa [SymState.getLocal?, hloc], hv⟩
    · exact Or.inr (Or.inl ⟨u, v, han_pres u v hu, hv⟩)
    · by_cases heq : B₀.id = aid
      · have hEq := hwf.abs_eq_of_findAbs? hA hB₀ heq; subst hEq
        cases e with
        | loanShr _ _ => exact absurd (hnl _ he) (by simp [AbsProjEntry.isActiveLoan])
        | borrowMut ℓ' v' =>
          have hcl := hcl_es ℓ' v' he
          have aux : ∀ {w : SymVal}, symValContainsBorrowShrLeaf ℓ_r w → w.hasBorrows = true := by
            intro w hw; induction hw with
            | borrowShr => simp [SymVal.hasBorrows]
            | box _ ih | borrowMut _ ih | loanShr _ ih => simp [SymVal.hasBorrows, ih]
            | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
              simp only [SymVal.hasBorrows, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
              exact ⟨_, hm, ih⟩
          have hvb := aux hm; rw [hcl.2] at hvb; cases hvb
        | borrowShr ℓ' ty' =>
          dsimp only at hm; subst hm
          obtain ⟨u, hu⟩ := reaf_release_borrowShr_es hrel ℓ_r ty' he
          exact Or.inr (Or.inl ⟨u, .borrowShr ℓ_r ty', hu, .borrowShr⟩)
        | _ => exact False.elim hm
      · have hB₀_rem : B₀ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hB₀, bne_iff_ne.mpr heq⟩
        have hm_id : B₀.id ∈ Ω'.abs.map RegionAbs.id := by rw [hid_map]; exact List.mem_map_of_mem hB₀_rem
        rw [List.mem_map] at hm_id; rcases hm_id with ⟨B, hB, hidB⟩
        obtain ⟨B₁, hB₁, hid₁, _, _, _, _, _, hls₁, hbm₁⟩ := habs_rel B hB
        have hB₁_eq : B₁ = B₀ := dagEnd_abs_eq_of_id_eq hnd_rem hB₁ hB₀_rem (hid₁.symm.trans hidB)
        rw [hB₁_eq] at hls₁ hbm₁
        obtain ⟨B₂, hB₂, hid₂, hbs₂⟩ := reaf_release_abs_borrowShr_iff hrel B hB
        have hB₂_eq : B₂ = B₀ := dagEnd_abs_eq_of_id_eq hnd_rem hB₂ hB₀_rem (hid₂.symm.trans hidB)
        rw [hB₂_eq] at hbs₂
        cases e with
        | borrowShr ℓ' ty' => exact Or.inr (Or.inr ⟨B, hB, .borrowShr ℓ' ty', (hbs₂ ℓ' ty').mpr he, hm⟩)
        | borrowMut ℓ' v' => exact Or.inr (Or.inr ⟨B, hB, .borrowMut ℓ' v', (hbm₁ ℓ' v').mpr he, hm⟩)
        | loanShr ℓ' sn' => exact Or.inr (Or.inr ⟨B, hB, .loanShr ℓ' sn', (hls₁ ℓ' sn').mpr he, hm⟩)
        | _ => exact False.elim hm
  intro ℓ_r ℓ_p ⟨⟨hl, ha, hab, hcp⟩, ⟨hal_s, hal_r⟩⟩
  have hpb_nn : ∀ ℓ_v : LLBC.Loan, 0 ≤ absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_v A.entries := by
    intro ℓ_v; unfold absProjBorrowsShrFracSum; refine reaf_rat_sum_nonneg _ _ fun e _ => ?_
    cases e with
    | projBorrows σ _ R =>
      dsimp only
      cases Γ_symB.get? σ with
      | none => exact Rat.le_refl
      | some entry =>
        exact Rat.add_nonneg (typedValShrFracSum_nonneg env.krate id R ℓ_v _ _ _) (symBInnerFracSum_nonneg env.krate id R ℓ_v entry)
    | _ => exact Rat.le_refl
  refine ⟨⟨fun x v hx => (hl x v (by rwa [SymState.getLocal?, ← hloc])).imp id (hshr_mono ℓ_r),
    fun u v hu => ?_, fun B hB => ?_, hcp.imp id (hshr_mono ℓ_r)⟩,
    ⟨fun ℓ_v hne hL => ?_, fun ℓ_v hne hL => ?_⟩⟩
  · rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
    · rw [List.mem_map] at hna; rcases hna with ⟨⟨u₀, k₀⟩, _, heq⟩; cases heq
      left; cases k₀ <;> dsimp only [ReafAnonKind.val] <;> rw [valSymBShrFracSum.eq_def]
      dsimp only; rw [valSymBShrFracSum.eq_def]
    · exact (ha u v ((Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold)).imp id (hshr_mono ℓ_r)
  · have hm_id : B.id ∈ (Ω.removeAbs aid).abs.map RegionAbs.id := by rw [← hid_map]; exact List.mem_map_of_mem hB
    rw [List.mem_map] at hm_id; rcases hm_id with ⟨B₀', hB₀', hid'⟩
    have he := reaf_abs_sums_eq_of_zip_filter S.ownsSnapFn env.krate Γ_symB L ℓ_p
      (hF'_len B hB) (hF_rem B₀' hB₀') (hzip_non B hB B₀' hB₀' hid'.symm) (hzip_shr B hB B₀' hB₀' hid'.symm)
    rw [he.2.1, he.2.2.1]
    exact (hab B₀' (List.mem_filter.mp hB₀').1).imp id (hshr_mono ℓ_r)
  · rcases hal_s ℓ_v hne hL with h0 | hshr
    · left
      have hc := hcons_sym ℓ_v
      rw [h0] at hc
      have h1 : 0 ≤ stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω' Γ_symB
          F_loc F_anon' F_abs' ℓ_v complSyms := stateShrFracSumSym_nonneg _ _ _ _ _ _ _ _ _
      have h2 := hpb_nn ℓ_v; grind
    · exact Or.inr (hshr_mono ℓ_r hshr)
  · rw [hres_sym ℓ_v]; exact hal_r ℓ_v hne hL

theorem reaf_ownAnonPolyVals_alloc_newAnons
    (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    {newAnons : List (LLBC.Unnamed × ReafAnonKind)} {Ω Ω' : SymState}
    {anonTy₀? anonTy'? : LLBC.Unnamed → Option SymTy}
    {anonApp₀? anonApp'? : LLBC.Unnamed → Option TyApp}
    {llbcAnon₀ llbcAnon' : LLBC.Unnamed → LLBCVal}
    (hperm : Ω'.anons.toList.Perm ((newAnons.map fun p => (p.1, p.2.val)) ++ Ω.anons.toList))
    (ht_old : ∀ u v, Ω.getAnon? u = some v →
      anonTy'? u = anonTy₀? u ∧ anonApp'? u = anonApp₀? u ∧ llbcAnon' u = llbcAnon₀ u)
    (ht_new : ∀ p ∈ newAnons, anonTy'? p.1 = some p.2.ty ∧ anonApp'? p.1 = none) :
    OwnAnonPolyVals env γt anonTy₀? anonApp₀? llbcAnon₀ Ω ⊢@{IProp GF}
      OwnAnonPolyVals env γt anonTy'? anonApp'? llbcAnon' Ω' := by
  have hnew_emp : iprop(emp) ⊢@{IProp GF}
      ([∗list] p ∈ newAnons.map (fun p => (p.1, p.2.val)),
        OwnAnonPolySlot env γt anonTy'? anonApp'? llbcAnon' p.1 p.2) := by
    clear hperm ht_old
    induction newAnons with
    | nil => simp only [List.map_nil]; iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
    | cons p ps ih =>
      simp only [List.map_cons]
      iintro _
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
      isplitl []
      · obtain ⟨hτ, ht⟩ := ht_new p (.head _)
        rw [OwnAnonPolySlot_eq_emp_of_anonApp_none env γt llbcAnon' hτ ht p.2.val]
        itrivial
      · iapply (ih fun q hq => ht_new q (.tail _ hq)); itrivial
  iintro Hpoly
  ihave Hpoly' : OwnAnonPolyVals env γt anonTy'? anonApp'? llbcAnon' Ω $$ [Hpoly]
  · iapply (OwnAnonPolyVals_congr_ctx env γt Ω
      (fun u v hu => (ht_old u v hu).1) (fun u v hu => (ht_old u v hu).2.1)
      (fun u v hu => (ht_old u v hu).2.2)).2; iexact Hpoly
  irevert Hpoly'; unfold OwnAnonPolyVals; iintro Hpoly'
  iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).2
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
  isplitr [Hpoly']
  · iapply hnew_emp; itrivial
  · iexact Hpoly'

theorem reaf_absLedger_pbSum_deposit
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)}
    {complSyms : List SymId} {cancelledSym cancelledSym' : LLBC.Loan → Rat}
    (es_A : List AbsProjEntry)
    (absLedger : AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)
    (posAbs : List LLBC.Loan)
    (hnd_pos : posAbs.Nodup)
    (hcov_pos : ∀ e ∈ absLedger.entries,
      0 < absProjBorrowsShrFracSum env.krate Γ_symB id e.ℓ_root es_A → e.ℓ_phys ∈ posAbs)
    (hcanc : ∀ ℓ_r, AbsHostedLoanShr Ω ℓ_r → cancelledSym' ℓ_r = cancelledSym ℓ_r)
    (hcons : ∀ ℓ_root,
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω' Γ_symB F_loc F_anon' F_abs' ℓ_root complSyms +
        absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_root es_A =
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω Γ_symB F_loc F_anon F_abs ℓ_root complSyms)
    (hhost : ∀ e_aid ℓ_r, (∃ A ∈ Ω.abs, A.id = e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ A.entries) →
      ∃ A' ∈ Ω'.abs, A'.id = e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ A'.entries)
    (hqt : ∀ e_aid ℓ_r q_tot,
      (∀ A ∈ Ω.abs, A.id = e_aid → A.canEnd = true → ∀ q, shrReqsLookup (shrReqs e_aid) ℓ_r = some q → q = q_tot) →
      ∀ A ∈ Ω'.abs, A.id = e_aid → A.canEnd = true → ∀ q, shrReqsLookup (shrReqs' e_aid) ℓ_r = some q → q = q_tot)
    (hcov_rev : ∀ ℓ_r, AbsHostedLoanShr Ω' ℓ_r → AbsHostedLoanShr Ω ℓ_r) :
    ([∗list] ℓ_p ∈ posAbs, reafOptPinTok S γt ℓ_p (absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p es_A)) -∗
    absLedger.inv -∗
    ∃ absLedger' : AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt Ω' F_loc F_anon' F_abs' shrReqs' complSyms cancelledSym',
      ⌜(∀ e' ∈ absLedger'.entries, ∃ e ∈ absLedger.entries,
        e'.aid = e.aid ∧ e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin)⌝ ∗
      absLedger'.inv := by
  let pbSym : LLBC.Loan → Rat := fun ℓ_r => absProjBorrowsShrFracSum env.krate Γ_symB id ℓ_r es_A
  have hpb_nn : ∀ L₀ ℓ_v, 0 ≤ absProjBorrowsShrFracSum env.krate Γ_symB L₀ ℓ_v es_A := by
    intro L₀ ℓ_v; unfold absProjBorrowsShrFracSum; refine reaf_rat_sum_nonneg _ _ fun e _ => ?_
    cases e with
    | projBorrows σ _ R =>
      dsimp only
      cases Γ_symB.get? σ with
      | none => exact Rat.le_refl
      | some entry =>
        exact Rat.add_nonneg (typedValShrFracSum_nonneg env.krate L₀ R ℓ_v _ _ _) (symBInnerFracSum_nonneg env.krate L₀ R ℓ_v entry)
    | _ => exact Rat.le_refl
  let ps := absLedger.entries.map fun e => (e.ℓ_root, e.ℓ_phys)
  have hnd_ps : (ps.map Prod.fst).Nodup := by
    dsimp only [ps]; rw [List.map_map]; exact absLedger.nodupRoot
  have hL_ps : ∀ p ∈ ps, L p.1 = p.2 := fun p hp => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp; exact e.hL
  have hcov_ps : ∀ p ∈ ps, 0 < pbSym p.1 → p.2 ∈ posAbs := fun p hp hpos => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp; exact hcov_pos e he hpos
  iintro Hpins Habs
  ihave Hsplit := reaf_split_pbSum_absLedger env.krate Γ_symB L S γt es_A ps posAbs
    hnd_ps hL_ps hcov_ps hnd_pos (fun ℓ_r => hpb_nn id ℓ_r) (fun ℓ_p => hpb_nn L ℓ_p) $$ Hpins
  iunfold AbsShrLoanLedger.inv at Habs
  icases reaf_absLedger_deposit_list pbSym (fun ℓ_r => hpb_nn id ℓ_r) hcanc hcons hhost hqt
      absLedger.entries $$ Hsplit Habs with ⟨%xs_abs, %⟨hmr_abs, hcov_abs⟩, Habs'⟩
  let absLedger' : AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt Ω'
      F_loc F_anon' F_abs' shrReqs' complSyms cancelledSym' :=
    { entries := xs_abs
      nodupRoot := hmr_abs ▸ absLedger.nodupRoot
      covers := fun ℓ_r hr => by
        obtain ⟨e, he, rfl⟩ := absLedger.covers ℓ_r (hcov_rev ℓ_r hr)
        exact List.mem_map.mp (hmr_abs ▸ List.mem_map_of_mem he) }
  iexists absLedger'
  isplitr; · ipureintro; exact hcov_abs
  · unfold AbsShrLoanLedger.inv; dsimp only [absLedger']; iexact Habs'

private theorem reaf_anonValMutPayloads_release_old_mono
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {env_exec env' : SymExecEnv ctx} (placePin : BackSlotKey → List MrPlace)
    (hwf : PartialStateWF krate Ω) (hwf' : PartialStateWF krate Ω')
    (hA : Ω.findAbs? aid = some A) (hnl : ∀ e ∈ A.entries, e.isActiveLoan = false)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hio : env'.innerOrigin = env_exec.innerOrigin)
    (hvals : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → env'.vals σ τ = env_exec.vals σ τ)
    (hvals_stat : env'.vals.stat = env_exec.vals.stat)
    (hsn_clean : ∀ snap : SymVal, (∃ (ℓ : LLBC.Loan) (t : SymReadTarget),
        t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ τ, snap.containsSym σ = true → env'.vals σ τ = env_exec.vals σ τ) :
    ∀ (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
      (∀ σ, v.containsSym σ = true → σ ∈ Ω.allSyms ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ) →
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc ⊢@{IProp GF}
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env' placePin v τ v_llbc := by
  have hstat_Ω : Ω'.staticLoans = Ω.staticLoans := (reaf_release_spec hrel).2.1
  have hfind_pres : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal},
      t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap) :=
    fun ht hr => reaf_findLoanShr_pres hwf hwf' hA hnl hrel ht hr
  intro v τ v_llbc hclean
  refine AnonValMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig τ v_llbc
    (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
    (fun w τ_in a_in hsym _ _ hev => reaf_evalSymVal_pres_clean hstat_Ω hvals_stat hfind_pres hsn_clean hev
      (fun σ hs τ₀ => hvals σ τ₀ (hclean σ (hsym σ hs)).2))
    (fun s τ₀ hs => hvals s τ₀ (hclean s hs).2)
    (fun σ₀ τ_b a_b hb hget => by
      rwa [hvals σ₀ τ_b (hclean σ₀ (reaf_containsSym_symValContainsSymBTy hb)).2] at hget)
    (fun ℓ w τ_in _ _ => by rw [hio])

theorem reaf_alloc_newAnons_anonMutPayloads
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {newAnons : List (LLBC.Unnamed × ReafAnonKind)}
    {env_exec env' : SymExecEnv ctx} (placePin : BackSlotKey → List MrPlace)
    {anonTy₀? anonTy'? : LLBC.Unnamed → Option SymTy}
    {anonApp₀? anonApp'? : LLBC.Unnamed → Option TyApp}
    {llbcAnon₀ llbcAnon' : LLBC.Unnamed → LLBCVal}
    {llbc_na : LLBC.Unnamed → LLBCVal}
    (hwf : PartialStateWF krate Ω) (hwf' : PartialStateWF krate Ω')
    (hA : Ω.findAbs? aid = some A) (hnl : ∀ e ∈ A.entries, e.isActiveLoan = false)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hio : env'.innerOrigin = env_exec.innerOrigin)
    (hvals : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → env'.vals σ τ = env_exec.vals σ τ)
    (hvals_stat : env'.vals.stat = env_exec.vals.stat)
    (hno_an : ∀ p ∈ outSyms, ¬ ∃ u v, Ω.getAnon? u = some v ∧ v.containsSym p.2.1 = true)
    (hsn_clean : ∀ snap : SymVal, (∃ (ℓ : LLBC.Loan) (t : SymReadTarget),
        t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ τ, snap.containsSym σ = true → env'.vals σ τ = env_exec.vals σ τ)
    (hperm : Ω'.anons.toList.Perm ((newAnons.map fun p => (p.1, p.2.val)) ++ Ω.anons.toList))
    (ht_old : ∀ u v, Ω.getAnon? u = some v →
      anonTy'? u = anonTy₀? u ∧ anonApp'? u = anonApp₀? u ∧ llbcAnon' u = llbcAnon₀ u)
    (ht_new : ∀ p ∈ newAnons, anonTy'? p.1 = some p.2.ty ∧ anonApp'? p.1 = none ∧ llbcAnon' p.1 = llbc_na p.1) :
    ([∗list] p ∈ newAnons,
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig
        Ω' env' placePin p.2.val p.2.ty (llbc_na p.1)) -∗
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig
      anonTy₀? placePin Ω env_exec anonApp₀? llbcAnon₀ -∗
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig
      anonTy'? placePin Ω' env' anonApp'? llbcAnon' := by
  iintro Hnew Hold
  ihave Hold' :
      ([∗list] p ∈ Ω.anons.toList,
        AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig
          anonTy'? placePin Ω' env' anonApp'? p.1 p.2 (llbcAnon' p.1)) $$ [Hold]
  · unfold AnonMutPayloads
    iapply (BigSepL.bigSepL_mono fun {_} {q} hmem => ?_) $$ Hold
    rcases q with ⟨u, v⟩
    have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem)
    obtain ⟨hτ, ht, hll⟩ := ht_old u v hu
    unfold AnonMutSlot; rw [hτ, ht, hll]
    cases anonTy₀? u <;> cases anonApp₀? u <;> try exact .rfl
    exact reaf_anonValMutPayloads_release_old_mono env ctx bridge L γt slotRes U opaqueAdts sglobSig
      placePin hwf hwf' hA hnl hrel hio hvals hvals_stat hsn_clean v _ (llbcAnon₀ u)
      fun σ hcs => ⟨(mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inl ⟨u, v, hu, hcs⟩)),
        fun p hp heq => hno_an p hp ⟨u, v, hu, heq ▸ hcs⟩⟩
  have hnew_ent : ∀ ps : List (LLBC.Unnamed × ReafAnonKind),
      (∀ p ∈ ps, anonTy'? p.1 = some p.2.ty ∧ anonApp'? p.1 = none ∧ llbcAnon' p.1 = llbc_na p.1) →
      ([∗list] p ∈ ps,
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig
          Ω' env' placePin p.2.val p.2.ty (llbc_na p.1)) ⊢@{IProp GF}
      ([∗list] p ∈ ps.map (fun p => (p.1, p.2.val)),
        AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig
          anonTy'? placePin Ω' env' anonApp'? p.1 p.2 (llbcAnon' p.1)) := by
    intro ps hps; induction ps with
    | nil => simp only [List.map_nil]; iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
    | cons p ps ih =>
      simp only [List.map_cons]
      iintro Hps; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hps with ⟨Hhd, Htl⟩
      obtain ⟨hτ, ht, hll⟩ := hps p (.head _)
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
      isplitl [Hhd]
      · unfold AnonMutSlot; rw [hτ, ht, hll]; dsimp only; iexact Hhd
      · iapply (ih fun q hq => hps q (.tail _ hq)); iexact Htl
  ihave Hnew' :
      ([∗list] p ∈ newAnons.map (fun p => (p.1, p.2.val)),
        AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig
          anonTy'? placePin Ω' env' anonApp'? p.1 p.2 (llbcAnon' p.1)) $$ [Hnew]
  · iapply (hnew_ent newAnons ht_new); iexact Hnew
  unfold AnonMutPayloads
  iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).2
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
  iframe Hnew' Hold'

private theorem reaf_symValHasLoanMutAt_bor_false {ℓ : LLBC.Loan} {ty : SymTy} :
    ∀ {k : ReafAnonKind}, ¬ SymValHasLoanMutAt ℓ ty k.val
  | .borShr _ _, h => by cases h
  | .borMut _ _ _, h => by cases h with | borrowMut h' => cases h'

private theorem reaf_hasLoanMutAt_rev
    {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    {ℓ : LLBC.Loan} {ty : SymTy} :
    hasLoanMutAt Ω' ℓ ty → hasLoanMutAt Ω ℓ ty := by
  obtain ⟨hloc, _, _, _, _, _, _, _, _, habs_rel, newAnons, _, _, hperm_na, _, _⟩ := reaf_release_spec hrel
  dsimp only [SymState.removeAbs] at hloc habs_rel hperm_na
  rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, e, he, hcase⟩)
  · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
  · rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
    · rw [List.mem_map] at hna; rcases hna with ⟨⟨_, k₀⟩, _, heq⟩; cases heq
      exact False.elim (reaf_symValHasLoanMutAt_bor_false hv)
    · exact Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold, hv⟩)
  · obtain ⟨B₀, hB₀, _, _, _, _, hsub, _⟩ := habs_rel B hB
    exact Or.inr (Or.inr ⟨B₀, (List.mem_filter.mp hB₀).1, e, hsub e he, hcase⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem reaf_unsizeReadyInv_pres
    {ctx : PolyTyCtx Eff krate fd} {slotRes : SlotResMap ctx GF}
    {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hA_mem : A ∈ Ω.abs)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (huns : UnsizeReadyInv ctx slotRes L U Ω) :
    UnsizeReadyInv ctx slotRes L U Ω' := by
  have habs_rel := (reaf_release_spec hrel).2.2.2.2.2.2.2.2.2.1
  dsimp only [SymState.removeAbs] at habs_rel
  refine ⟨fun ℓ e₁ e₂ len ⟨hmem, ℓ_arr, e_arr, len_arr, hm, hL⟩ hU heq her a₁ a₂ hlen hcast => ?_,
    fun ℓ_arr e_arr len_arr hm hU B hB => ?_,
    fun ℓ e_arr len_arr n hm hU => huns.2.2.1 ℓ e_arr len_arr n (reaf_hasLoanMutAt_rev hrel hm) hU,
    fun ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ h1 h2 hL =>
      huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ (reaf_hasLoanMutAt_rev hrel h1) (reaf_hasLoanMutAt_rev hrel h2) hL⟩
  · exact huns.1 ℓ e₁ e₂ len ⟨reaf_allLoans_subset_endAbs hA_mem hrel ℓ hmem,
      ℓ_arr, e_arr, len_arr, reaf_hasLoanMutAt_rev hrel hm, hL⟩ hU heq her a₁ a₂ hlen hcast
  · obtain ⟨B₀, hB₀, _, _, _, _, hsub, _⟩ := habs_rel B hB
    have ⟨hlm, hbm⟩ := huns.2.1 ℓ_arr e_arr len_arr (reaf_hasLoanMutAt_rev hrel hm) hU B₀ (List.mem_filter.mp hB₀).1
    exact ⟨fun ℓ' ty e_sl hl => hlm ℓ' ty e_sl (hsub _ hl),
      fun ℓ' v τ e_sl hb => hbm ℓ' v τ e_sl (hsub _ hb)⟩

private theorem reaf_boxDerefPtrPlacesInVal_bor_nil :
    ∀ {k : ReafAnonKind}, boxDerefPtrPlacesInVal k.val = []
  | .borShr _ _ => by simp [ReafAnonKind.val, boxDerefPtrPlacesInVal]
  | .borMut _ _ _ => by simp [ReafAnonKind.val, boxDerefPtrPlacesInVal]

private theorem reaf_resolvePlace_mono {Ω Ω' : SymState}
    (hloc : Ω'.locals = Ω.locals)
    (han : ∀ u v, Ω.getAnon? u = some v → Ω'.getAnon? u = some v) :
    ∀ {p : SymPlace} {hb : SymHole}, ResolvePlace Ω p hb → ResolvePlace Ω' p hb := by
  have hread_mono : ∀ {h : SymHole} {v : SymVal}, h.read? Ω = some v → h.read? Ω' = some v := by
    intro h v hr
    cases h with
    | localHole x C => simpa [SymHole.read?, SymState.getLocal?, hloc] using hr
    | anonHole u C =>
      simp only [SymHole.read?] at hr ⊢
      cases hu : Ω.getAnon? u with
      | none => rw [hu] at hr; cases hr
      | some w => rw [hu] at hr; rw [han u w hu]; exact hr
  intro p hb hr
  induction hr with
  | loc hlook => exact .loc (by simpa [SymState.getLocal?, hloc] using hlook)
  | fieldTuple _ hr hfid ih => exact .fieldTuple ih (hread_mono hr) hfid
  | fieldVariant _ hr hfid ih => exact .fieldVariant ih (hread_mono hr) hfid
  | indexArray _ hr hidx ih => exact .indexArray ih (hread_mono hr) hidx
  | indexSlice _ hr hidx ih => exact .indexSlice ih (hread_mono hr) hidx
  | derefMut _ hr ih => exact .derefMut ih (hread_mono hr)
  | derefBox _ hr ih => exact .derefBox ih (hread_mono hr)
  | derefBoxPtr _ hr _ hrb ihp ihb => exact .derefBoxPtr ihp (hread_mono hr) ihb (hread_mono hrb)

theorem reaf_boxDerefPtrCoherence_pres
    (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) {llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal}
    {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hll_old : ∀ u v, Ω.getAnon? u = some v → llbcAnon' u = llbcAnon u) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon' Ω' := by
  obtain ⟨hloc, _, han_pres, _, _, _, _, _, _, _, newAnons, _, _, hperm_na, _, _⟩ := reaf_release_spec hrel
  dsimp only [SymState.removeAbs] at hloc han_pres hperm_na
  have hread_rev_bdp : ∀ (h_src : SymHole) (bp : SymPlace) (it : SymTy),
      h_src.read? Ω' = some (.boxDerefPtr bp it) →
      h_src.read? Ω = some (.boxDerefPtr bp it) ∧ (∀ u C, h_src = .anonHole u C → llbcAnon' u = llbcAnon u) := by
    intro h_src bp it hr'; cases h_src with
    | localHole x C => exact ⟨by simpa [SymHole.read?, SymState.getLocal?, hloc] using hr', fun _ _ h => by cases h⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hr'; cases hu' : Ω'.getAnon? u <;> simp only [hu'] at hr' <;> try contradiction
      rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u _).mp hu')) with hna | hold
      · rcases List.mem_map.mp hna with ⟨⟨u₀, k₀⟩, _, heq⟩; cases heq; exfalso
        have aux : ∀ (C' : SymValCtx) (v' : SymVal), bp ∈ boxDerefPtrPlacesInVal v' → bp ∈ boxDerefPtrPlacesInVal (C'.plug v') := fun C' v' hv' => by
          induction C' with
          | hole => exact hv'
          | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
            simp only [SymValCtx.plug, boxDerefPtrPlacesInVal, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
            exact ⟨_, by simp, ih⟩
          | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp only [SymValCtx.plug, boxDerefPtrPlacesInVal]; exact ih
        have hmem := aux C (.boxDerefPtr bp it) (by simp [boxDerefPtrPlacesInVal])
        rw [← SymValCtx.extract?_eq_some_iff.mp hr', reaf_boxDerefPtrPlacesInVal_bor_nil] at hmem; cases hmem
      · have hu := (Ω.getAnon?_eq_some_iff_mem_toList u _).mpr hold
        exact ⟨by simpa [SymHole.read?, hu] using hr', fun u₀ C₀ heq => by cases heq; exact hll_old u _ hu⟩
  have hbdp_sub : ∀ bp ∈ Ω'.allBoxDerefPtrPlaces, bp ∈ Ω.allBoxDerefPtrPlaces := fun bp hbp => by
    simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap] at hbp ⊢
    rcases hbp with ⟨p, hp, hbm⟩ | ⟨⟨u, v⟩, hu, hbm⟩
    · exact Or.inl ⟨p, by rwa [← hloc], hbm⟩
    · rcases List.mem_append.mp (hperm_na.subset hu) with hna | hold
      · rcases List.mem_map.mp hna with ⟨⟨_, k₀⟩, _, heq⟩; cases heq; rw [reaf_boxDerefPtrPlacesInVal_bor_nil] at hbm; cases hbm
      · exact Or.inr ⟨(u, v), hold, hbm⟩
  iintro Hbdp
  ihave %halive : iprop(⌜Ω.boxDerefPtrsAlive⌝) $$ [Hbdp]
  · unfold BoxDerefPtrCoherence; icases Hbdp with ⟨%ha, _⟩; ipureintro; exact ha
  have hread_fwd : ∀ {hb : SymHole} {w : SymVal}, hb.read? Ω = some w → hb.read? Ω' = some w := by
    intro hb w hhb; cases hb with
    | localHole x C => simpa [SymHole.read?, SymState.getLocal?, hloc] using hhb
    | anonHole u C => simp only [SymHole.read?] at hhb ⊢; cases hu : Ω.getAnon? u <;> simp only [hu] at hhb ⊢ <;> try contradiction
                      rw [han_pres u _ hu]; exact hhb
  have halive' : Ω'.boxDerefPtrsAlive := fun bp hbp =>
    let ⟨hb, inner, hres, hhb⟩ := halive bp (hbdp_sub bp hbp)
    ⟨hb, inner, reaf_resolvePlace_mono hloc han_pres hres, hread_fwd hhb⟩
  iapply (BoxDerefPtrCoherence_of_preserve env localPty? halive' hbdp_sub ?_) $$ Hbdp
  intro bp hb inner p_heap inner_v _ hres hhb hll_hb hraw
  refine ⟨inner, inner_v, reaf_resolvePlace_mono hloc han_pres hres, hread_fwd hhb, ?_, ?_, fun _ _ _ => ⟨rfl, rfl⟩, fun u C heq => ?_⟩
  · cases hb with | localHole _ _ => exact hll_hb | anonHole u C =>
      simp only [SymHole.read?] at hhb; cases hu : Ω.getAnon? u <;> simp only [hu] at hhb <;> try contradiction
      simp only [holeLLBCVal?] at hll_hb ⊢; rw [hll_old u _ hu]; exact hll_hb
  · intro h_src it hr_src'; obtain ⟨hr_src, hll_src⟩ := hread_rev_bdp h_src bp it hr_src'
    have h0 := hraw h_src it hr_src
    cases h_src with | localHole _ _ => exact h0 | anonHole u C => simp only [holeLLBCVal?] at h0 ⊢; rw [hll_src u C rfl]; exact h0
  · cases heq; simp only [SymHole.read?] at hhb
    cases hu : Ω.getAnon? u with
    | none => simp [hu] at hhb
    | some w => exact Option.isSome_iff_exists.mpr ⟨w, han_pres u w hu⟩

theorem reaf_dynStaticShrLoanReserve_pres
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {env_exec env' : SymExecEnv ctx}
    (res : DynStaticShrLoanReserve T GF env ctx bridge sglobSig S L γt env_exec.vals Ω)
    (hstat_Ω : Ω'.staticLoans = Ω.staticLoans)
    (hstat_Γ : env'.vals.stat = env_exec.vals.stat) :
    ∃ res' : DynStaticShrLoanReserve T GF env ctx bridge sglobSig S L γt env'.vals Ω',
      res.inv ⊢@{IProp GF} res'.inv :=
  res.transport_congr (fun ℓ _ h _ => by simpa [SymState.getStaticLoan?, hstat_Ω] using h)
    (fun _ _ _ => rfl) (fun _ e _ => e.hpin)
    (fun _ e _ => by rw [hstat_Γ]; exact e.hstat)

theorem reaf_symBInner_containsPlainSymTy_of_containsPlainSym {σ : SymId} :
    ∀ {s : SymBInnerSnap}, s.containsPlainSym σ = true → ∃ τ₀, s.ContainsPlainSymTy σ τ₀ := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro h; simp at h
  | shr v_in _ sub hnb _ _ ih =>
    intro h; rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_true] at h
    rcases h with hv | hs
    · obtain ⟨τ₀, hty⟩ := reaf_symValContainsSymTy_of_hasNoSymB_containsSym hnb hv
      exact ⟨τ₀, by rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy]; exact Or.inl hty⟩
    · obtain ⟨τ₀, hty⟩ := ih hs
      exact ⟨τ₀, by rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy]; exact Or.inr hty⟩
  | fields ss ih =>
    intro h; rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_true] at h
    rcases h with ⟨⟨f, hf⟩, _, hcf⟩
    obtain ⟨τ₀, hty⟩ := ih f hf hcf
    exact ⟨τ₀, by rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy]; exact ⟨f, hf, hty⟩⟩

theorem reaf_ownLocalSlots_pres
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    {Γ Γ_fin : SymValTypedEnv T GF Eff pc} (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal)
    {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hΓ_other : ∀ σ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ_fin.get? σ = Γ.get? σ)
    (hfresh_retired_syms : ∀ p ∈ outSyms,
      ∀ σ₀ e, Γ_symB.get? σ₀ = some e →
        e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
      OwnLocalSlots env L Γ_fin Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω' := by
  have ⟨hloc, _, _, _, _, _, hno_loc, _⟩ := reaf_release_spec hrel
  dsimp only [SymState.removeAbs] at hloc hno_loc
  have hlocs_eq : OwnLocalSlots env L Γ_fin Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω' =
      OwnLocalSlots env L Γ_fin Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω := by
    unfold OwnLocalSlots; rw [hloc]
  rw [hlocs_eq]
  refine (OwnLocalSlots_congr_ctx env γt γf fr localTy? localPty? argCount dropRoot? llbcLoc Ω
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun x s hx σ hs => ?_)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ σ e _ hgB => ?_)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1
  · apply (hΓ_other σ ?_).symm
    intro p hp heq; subst heq
    cases s with
    | dead _ => simp [LocalSlot.containsSym] at hs
    | live v => exact hno_loc p hp ⟨x, v, hx, hs⟩
  · refine ⟨fun _ _ => rfl, fun σ' hcs' => ?_, fun _ _ => rfl⟩
    apply (hΓ_other σ' ?_).symm
    intro p hp heq; subst heq
    rcases hcs' with h1 | h2
    · exact absurd h1 (by rw [(hfresh_retired_syms p hp σ e hgB).1]; simp)
    · obtain ⟨τ₀, hty⟩ := reaf_symBInner_containsPlainSymTy_of_containsPlainSym h2
      exact absurd hty ((hfresh_retired_syms p hp σ e hgB).2 τ₀)

end EndAbsFlatPhase2StepHelpers

/-! ## Section 4: Silent Kernel Sanity Canaries -/

section SilentCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private noncomputable example : @reaf_ledger_deposit_list = @reaf_ledger_deposit_list := rfl
private noncomputable example : @reaf_absLedger_deposit_list = @reaf_absLedger_deposit_list := rfl
private noncomputable example : @reaf_symEnvCoherence_pres = @reaf_symEnvCoherence_pres := rfl
private noncomputable example : @reaf_extRootLoanMapInj_pres = @reaf_extRootLoanMapInj_pres := rfl
private noncomputable example : @reaf_wireCoherent_pres = @reaf_wireCoherent_pres := rfl
private noncomputable example : @reaf_interpAbsShrDagEager_removeAbs = @reaf_interpAbsShrDagEager_removeAbs := rfl
private noncomputable example : @reaf_interpAbsShrDagEager_endAbs_step = @reaf_interpAbsShrDagEager_endAbs_step := rfl
private noncomputable example : @reaf_allShrRefLoansPinned_pres = @reaf_allShrRefLoansPinned_pres := rfl
private noncomputable example : @reaf_symBLeafCoherent_pres = @reaf_symBLeafCoherent_pres := rfl
private noncomputable example : @reaf_rootShrShadowed_pres = @reaf_rootShrShadowed_pres := rfl
private noncomputable example : @reaf_ownAnonPolyVals_alloc_newAnons = @reaf_ownAnonPolyVals_alloc_newAnons := rfl
private noncomputable example : @reaf_absLedger_pbSum_deposit = @reaf_absLedger_pbSum_deposit := rfl

end SilentCanaries

end Aeneas.IrisWP
