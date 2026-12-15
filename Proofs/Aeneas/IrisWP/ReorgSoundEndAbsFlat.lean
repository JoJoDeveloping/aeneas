/-
  Zero-Unfold Soundness of `ReorgOneWithEnv.endAbsFlat` (`M51` Part 2):
  `CharonStateInterpBody_endAbsFlat_fire` & `CharonStateInterp_endAbsFlat_fire`
  (`Aeneas.IrisWP.ReorgSoundEndAbsFlat`).

  Imports `ReorgSoundEndAbsFlatCore` and `OwnStateLedger`:
  1. `LocalShrLoanLedger` & `AbsShrLoanLedger` `.projBorrows` token deposit helpers.
  2. `SymEnvCoherence`, `outSyms`, `OwnAnonSlots`, `RootLoanMapInj`, `CharonWireCoherent`,
     `UnsizeReadyInv`, `BoxDerefPtrCoherence` preservation, `CharonStateInterpBody_endAbsFlat_fire`,
     and `CharonStateInterp_endAbsFlat_fire`.
  3. Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.ReorgSoundEndAbsFlatCore
import Proofs.Aeneas.IrisWP.OwnStateLedger

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `LocalShrLoanLedger` & `AbsShrLoanLedger` Token Deposit Helpers -/

section LedgerDeposits

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem reaf_ledger_deposit_list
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
    (hhost_pres : ∀ ℓ_r, SymHoleHostedLoanShr Ω ℓ_r → SymHoleHostedLoanShr Ω' ℓ_r) :
    ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)),
      (∀ e ∈ xs, ∀ σ, e.snap.containsSym σ = true → Γ'.get? σ = Γ.get? σ) →
      ([∗list] ℓ_p ∈ (xs.map (·.ℓ_phys)).filter (fun ℓ_p => decide (0 < f ℓ_p)),
          reafOptPinTok S γt ℓ_p (f ℓ_p)) -∗
      ([∗list] e ∈ xs, e.retTok) -∗
      ∃ xs' : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ' Γ_symB S γt Ω' F_loc F_anon' F_abs' complSyms),
        ⌜xs'.map (·.ℓ_root) = xs.map (·.ℓ_root) ∧ xs'.map (·.snap) = xs.map (·.snap)⌝ ∗
        ([∗list] e' ∈ xs', e'.retTok)
  | [], _ => by
    iintro _ _
    iexists []
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: xs, hsn => by
    iintro Htoks Hrets
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hrets with ⟨He, Htl⟩
    by_cases hpos : 0 < f e.ℓ_phys
    · irevert Htoks; simp only [List.map_cons, reaf_pos_filter_cons, hpos, ↓reduceIte]; iintro Htoks
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Htoks with ⟨Hpin_tok, Htoks_tl⟩
      icases reaf_ledger_deposit_list f hf_nn hcons hsh_pres hhost_pres xs
        (fun x hx => hsn x (.tail _ hx)) $$ Htoks_tl Htl with ⟨%xs', %⟨hmr, hms⟩, Hxs'⟩
      let q_add : Qp := ⟨f e.ℓ_phys, hpos⟩
      have hpin_eq : reafOptPinTok S γt e.ℓ_phys (f e.ℓ_phys) = e.pin.tokOf γt q_add e.ℓ_phys := by
        unfold reafOptPinTok
        split
        · simp [e.hS]; rfl
        · contradiction
      let e' : LocalShrLoanLedgerEntry T GF Eff pc env L Γ' Γ_symB S γt Ω' F_loc F_anon' F_abs' complSyms :=
        { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
          place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin
          q_ret := some (match e.q_ret with | some q => q + q_add | none => q_add)
          F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
          hosted := hhost_pres e.ℓ_root e.hosted, hL := e.hL, hS := e.hS
          hsum := by
            have hs := e.hsum
            have hc := hcons e.ℓ_phys
            cases hqr : e.q_ret <;> simp [hqr, optQpVal, q_add] at hs ⊢ <;> grind
          hshadow := hsh_pres e.ℓ_root e.ℓ_phys e.hshadow
          unshareWand := e.unshareWand
          ownSnapToFrac := fun L₁' Γ₁' Γ_symB₁' S₁' hL1 hΓ1 =>
            e.ownSnapToFrac L₁' Γ₁' Γ_symB₁' S₁' hL1 (fun σ hs => (hΓ1 σ hs).trans (hsn e (.head _) σ hs)) }
      iexists (e' :: xs')
      isplitr; · ipureintro; exact ⟨congrArg (e.ℓ_root :: ·) hmr, congrArg (e.snap :: ·) hms⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr [Hxs']
      · irevert Hpin_tok He
        unfold LocalShrLoanLedgerEntry.retTok; dsimp only [e']
        rw [hpin_eq]
        iintro Hpin_tok He
        cases hqr : e.q_ret with
        | none => iexact Hpin_tok
        | some q =>
          dsimp only
          iapply ((e.pin.instFractionalTokOf γt e.ℓ_phys).fractional q q_add).2
          iframe He Hpin_tok
      · iexact Hxs'
    · irevert Htoks; simp only [List.map_cons, reaf_pos_filter_cons, hpos, ↓reduceIte]; iintro Htoks
      have hf0 : f e.ℓ_phys = 0 := reaf_optPinTok_nonneg_of_not_pos (hf_nn e.ℓ_phys) hpos
      icases reaf_ledger_deposit_list f hf_nn hcons hsh_pres hhost_pres xs
        (fun x hx => hsn x (.tail _ hx)) $$ Htoks Htl with ⟨%xs', %⟨hmr, hms⟩, Hxs'⟩
      let e' : LocalShrLoanLedgerEntry T GF Eff pc env L Γ' Γ_symB S γt Ω' F_loc F_anon' F_abs' complSyms :=
        { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
          place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
          F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
          hosted := hhost_pres e.ℓ_root e.hosted, hL := e.hL, hS := e.hS
          hsum := by have hs := e.hsum; have hc := hcons e.ℓ_phys; rw [hf0, Rat.add_zero] at hc; rw [hc]; exact hs
          hshadow := hsh_pres e.ℓ_root e.ℓ_phys e.hshadow
          unshareWand := e.unshareWand
          ownSnapToFrac := fun L₁' Γ₁' Γ_symB₁' S₁' hL1 hΓ1 =>
            e.ownSnapToFrac L₁' Γ₁' Γ_symB₁' S₁' hL1 (fun σ hs => (hΓ1 σ hs).trans (hsn e (.head _) σ hs)) }
      iexists (e' :: xs')
      isplitr; · ipureintro; exact ⟨congrArg (e.ℓ_root :: ·) hmr, congrArg (e.snap :: ·) hms⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [He]; · irevert He; unfold LocalShrLoanLedgerEntry.retTok; dsimp only [e']; iintro He; iexact He
      · iexact Hxs'

private theorem reaf_absLedger_deposit_list
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω Ω' : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)}
    {complSyms : List SymId}
    (f : LLBC.Loan → Rat) (hf_nn : ∀ ℓ_p, 0 ≤ f ℓ_p)
    (hcons : ∀ ℓ_phys,
      stateShrFracSumPhys S.ownsSnapFn env.krate Ω' Γ_symB L F_loc F_anon' F_abs' ℓ_phys complSyms + f ℓ_phys =
      stateShrFracSumPhys S.ownsSnapFn env.krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms)
    (hsh_pres : ∀ ℓ_r ℓ_p,
      RootShrShadowed env.krate S.ownsSnapFn Ω Γ_symB L F_loc F_anon F_abs ℓ_r ℓ_p complSyms →
      RootShrShadowed env.krate S.ownsSnapFn Ω' Γ_symB L F_loc F_anon' F_abs' ℓ_r ℓ_p complSyms)
    (hhost : ∀ e_aid ℓ_r, (∃ A ∈ Ω.abs, A.id = e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ A.entries) →
      ∃ A' ∈ Ω'.abs, A'.id = e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ A'.entries)
    (hqt : ∀ e_aid ℓ_r q_tot,
      ((∀ A ∈ Ω.abs, A.id = e_aid → A.canEnd = false → q_tot = some 1) ∧
       (∀ A ∈ Ω.abs, A.id = e_aid → A.canEnd = true → q_tot = shrReqsLookup (shrReqs e_aid) ℓ_r)) →
      (∀ A ∈ Ω'.abs, A.id = e_aid → A.canEnd = false → q_tot = some 1) ∧
      (∀ A ∈ Ω'.abs, A.id = e_aid → A.canEnd = true → q_tot = shrReqsLookup (shrReqs' e_aid) ℓ_r)) :
    ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms)),
      ([∗list] ℓ_p ∈ (xs.map (·.ℓ_phys)).filter (fun ℓ_p => decide (0 < f ℓ_p)),
          reafOptPinTok S γt ℓ_p (f ℓ_p)) -∗
      ([∗list] e ∈ xs, e.retTok) -∗
      ∃ xs' : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω' F_loc F_anon' F_abs' shrReqs' complSyms),
        ⌜xs'.map (·.ℓ_root) = xs.map (·.ℓ_root)⌝ ∗
        ([∗list] e' ∈ xs', e'.retTok)
  | [] => by
    iintro _ _
    iexists []
    isplitr; · ipureintro; rfl
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: xs => by
    iintro Htoks Hrets
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hrets with ⟨He, Htl⟩
    by_cases hpos : 0 < f e.ℓ_phys
    · irevert Htoks; simp only [List.map_cons, reaf_pos_filter_cons, hpos, ↓reduceIte]; iintro Htoks
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Htoks with ⟨Hpin_tok, Htoks_tl⟩
      icases reaf_absLedger_deposit_list f hf_nn hcons hsh_pres hhost hqt xs $$ Htoks_tl Htl with
        ⟨%xs', %hmr, Hxs'⟩
      let q_add : Qp := ⟨f e.ℓ_phys, hpos⟩
      have hpin_eq : reafOptPinTok S γt e.ℓ_phys (f e.ℓ_phys) = e.pin.tokOf γt q_add e.ℓ_phys := by
        unfold reafOptPinTok
        split
        · simp [e.hS]; rfl
        · contradiction
      let e' : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω' F_loc F_anon' F_abs' shrReqs' complSyms :=
        { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
          q_ret := some (match e.q_ret with | some q => q + q_add | none => q_add)
          q_tot := e.q_tot, hosted := hhost e.aid e.ℓ_root e.hosted, hL := e.hL, hS := e.hS
          hq_tot := hqt e.aid e.ℓ_root e.q_tot e.hq_tot
          hsum := by
            have hs := e.hsum
            have hc := hcons e.ℓ_phys
            cases hqr : e.q_ret <;> simp [hqr, optQpVal, q_add] at hs ⊢ <;> grind
          hshadow := hsh_pres e.ℓ_root e.ℓ_phys e.hshadow }
      iexists (e' :: xs')
      isplitr; · ipureintro; exact congrArg (e.ℓ_root :: ·) hmr
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr [Hxs']
      · irevert Hpin_tok He
        unfold AbsShrLoanLedgerEntry.retTok; dsimp only [e']
        rw [hpin_eq]
        iintro Hpin_tok He
        cases hqr : e.q_ret with
        | none => iexact Hpin_tok
        | some q =>
          dsimp only
          iapply ((e.pin.instFractionalTokOf γt e.ℓ_phys).fractional q q_add).2
          iframe He Hpin_tok
      · iexact Hxs'
    · irevert Htoks; simp only [List.map_cons, reaf_pos_filter_cons, hpos, ↓reduceIte]; iintro Htoks
      have hf0 : f e.ℓ_phys = 0 := reaf_optPinTok_nonneg_of_not_pos (hf_nn e.ℓ_phys) hpos
      icases reaf_absLedger_deposit_list f hf_nn hcons hsh_pres hhost hqt xs $$ Htoks Htl with
        ⟨%xs', %hmr, Hxs'⟩
      let e' : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω' F_loc F_anon' F_abs' shrReqs' complSyms :=
        { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
          q_ret := e.q_ret, q_tot := e.q_tot
          hosted := hhost e.aid e.ℓ_root e.hosted, hL := e.hL, hS := e.hS
          hq_tot := hqt e.aid e.ℓ_root e.q_tot e.hq_tot
          hsum := by have hs := e.hsum; have hc := hcons e.ℓ_phys; rw [hf0, Rat.add_zero] at hc; rw [hc]; exact hs
          hshadow := hsh_pres e.ℓ_root e.ℓ_phys e.hshadow }
      iexists (e' :: xs')
      isplitr; · ipureintro; exact congrArg (e.ℓ_root :: ·) hmr
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [He]; · irevert He; unfold AbsShrLoanLedgerEntry.retTok; dsimp only [e']; iintro He; iexact He
      · iexact Hxs'



end LedgerDeposits

/-! ## Section 2: Flat Abstraction Ending Soundness (`CharonStateInterpBody_endAbsFlat_fire` & `CharonStateInterp_endAbsFlat_fire`) -/

section EndAbsFlatFire

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem reaf_symEnvCoherence_pres
    {opaqueAdts : List TypeDeclId} {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {sglob : StaticGlobalEnv T GF Eff pc}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {Γ Γ_fin : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec env' : SymExecEnv ctx} {Γ' : SymValEnv ctx}
    {aid : AbsId} {A : RegionAbs} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)} {complSyms : List SymId}
    (hwf : PartialStateWF krate Ω) (hwf' : PartialStateWF krate Ω')
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hnl : ∀ e ∈ A.entries, e.isActiveLoan = false)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (henv_vals : env'.vals = Γ')
    (hΓ'_other : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = env_exec.vals σ τ)
    (hΓ_fin_other : ∀ σ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ_fin.get? σ = Γ.get? σ)
    (hΓ_fin_out : ∀ p ∈ outSyms, ∃ (H : HiTyRel T GF Eff pc) (hres : env.resolve? p.2.2 = some H)
      (a_hi : H.HiTy) (a_l1 : ctx.carrier p.2.2),
      Γ_fin.Binds p.2.1 H a_hi ∧ Γ' p.2.1 p.2.2 = some a_l1 ∧ bridge.rel p.2.2 H hres a_l1 a_hi)
    (hnoSym_abs : ∀ B ∈ Ω'.abs, ∀ e ∈ B.entries, ∀ os ∈ outSyms, e.containsSym os.2.1 = false)
    (hfresh_retired_syms : ∀ p ∈ outSyms,
      (∀ σ₀ e, (Ω.containsSymB σ₀ ∨ σ₀ ∈ complSyms) → Γ_symB.get? σ₀ = some e →
        e.valSym.containsSym p.2.1 = false))
    (hshr_abs : ∀ ℓ ty_b, .borrowShr ℓ ty_b ∈ A.entries →
      ∀ τ : SymTy,
        (∃ t_loan snap, findLoanShr? Ω ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
          t_loan.read? Ω = some (.loanShr ℓ snap) ∧
          ∃ a_snap, EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals snap τ a_snap) ∨
        (∃ gid entry, sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
          entry.symTy.eqUpToRegions τ = true ∧ ctx.carrier entry.symTy = ctx.carrier τ))
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig (Ω.crateStaticView sglob) Γ Γ_symB S L env_exec) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig (Ω'.crateStaticView sglob) Γ_fin Γ_symB S L env' := by
  obtain ⟨hloc, hstat, _, _, _, hcl_es, hno_loc, hno_an, hid_map, habs_rel,
    newAnons, _, _, hperm_na, hmem_na, _⟩ := reaf_release_spec hrel
  dsimp only [SymState.removeAbs] at hloc hstat hno_loc hno_an hid_map habs_rel hperm_na
  have hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup :=
    (List.nodup_cons.mp ((cntPerm_cons_removeAbs_of_findAbs? hA huniq).map RegionAbs.id |>.nodup_iff.mp hwf.allUniqueAbs)).2
  have hsn_clean : ∀ snap : SymVal, (∃ (ℓ : LLBC.Loan) (t : SymReadTarget),
      t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ τ, snap.containsSym σ = true → Γ' σ τ = env_exec.vals σ τ := fun snap ⟨ℓ, t, ht, hr⟩ σ τ hcs => by
    apply hΓ'_other σ τ
    intro p hp heq; subst heq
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
          have hs := SymValCtx.extract?_eq_some_iff.mp hr
          rw [hs]
          exact (mem_symsInVal_iff _ _).mp ((mem_symsInVal_plug C (.loanShr ℓ snap) p.2.1).mpr
            (Or.inr ((mem_symsInVal_iff _ _).mpr (by simpa [SymVal.containsSym] using hcs))))
        exact hno_loc p hp ⟨x, v, hx, hcv⟩
      | anonHole u C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr
        cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
        rename_i v
        have hcv : v.containsSym p.2.1 = true := by
          have hs := SymValCtx.extract?_eq_some_iff.mp hr
          rw [hs]
          exact (mem_symsInVal_iff _ _).mp ((mem_symsInVal_plug C (.loanShr ℓ snap) p.2.1).mpr
            (Or.inr ((mem_symsInVal_iff _ _).mpr (by simpa [SymVal.containsSym] using hcs))))
        exact hno_an p hp ⟨u, v, hu, hcv⟩
    | absHole aid₀ idx C =>
      simp only [SymReadTarget.read?] at hr
      cases hfa : Ω.findAbs? aid₀ <;> simp only [hfa] at hr <;> try contradiction
      rename_i A₀; cases he : A₀.entries[idx]? <;> simp only [he] at hr <;> try contradiction
      rename_i e; simp only [Option.bind_eq_some_iff] at hr
      rcases hr with ⟨v, hv, hex⟩
      have hA₀_mem := dagEnd_findAbs?_mem hfa
      have he_mem : e ∈ A₀.entries := List.mem_of_getElem? he
      have hne_aid : A₀.id ≠ aid := fun heq => by
        have hEq := hwf.abs_eq_of_findAbs? hA hA₀_mem heq
        subst hEq
        cases e with
        | loanShr _ _ => exact absurd (hnl _ he_mem) (by simp [AbsProjEntry.isActiveLoan])
        | borrowMut _ v_b =>
          simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
          have hc_ls := reaf_containsLoanShr_of_extract C _ snap hex
          have hcl := hcl_es _ _ he_mem
          rw [SymVal.containsLoanShr, reaf_containsLoanShr_false_of_hasLoans_false hcl.1 ℓ] at hc_ls
          cases hc_ls
        | _ => simp [AbsProjEntry.val?] at hv
      have hA₀_rem : A₀ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hA₀_mem, bne_iff_ne.mpr hne_aid⟩
      have hm : A₀.id ∈ Ω'.abs.map RegionAbs.id := by rw [hid_map]; exact List.mem_map_of_mem hA₀_rem
      rw [List.mem_map] at hm; rcases hm with ⟨B, hB, hidB⟩
      obtain ⟨B₀, hB₀, hid₀, _, _, _, _, _, hls₀, hbm₀⟩ := habs_rel B hB
      have hB₀_eq : B₀ = A₀ := dagEnd_abs_eq_of_id_eq hnd_rem hB₀ hA₀_rem (hid₀.symm.trans hidB)
      subst hB₀_eq
      have heB : e ∈ B.entries := by
        cases e with
        | loanShr _ _ => exact (hls₀ _ _).mpr he_mem
        | borrowMut _ _ => exact (hbm₀ _ _).mpr he_mem
        | _ => simp [AbsProjEntry.val?] at hv
      have hcv : v.containsSym p.2.1 = true := by
        have hs := SymValCtx.extract?_eq_some_iff.mp hex
        rw [hs]
        exact (mem_symsInVal_iff _ _).mp ((mem_symsInVal_plug C (.loanShr ℓ snap) p.2.1).mpr
          (Or.inr ((mem_symsInVal_iff _ _).mpr (by simpa [SymVal.containsSym] using hcs))))
      have hce : e.containsSym p.2.1 = true := by
        cases e <;> simp only [AbsProjEntry.val?, Option.some.injEq] at hv <;> try contradiction
        all_goals (subst hv; simpa [AbsProjEntry.containsSym, SymVal.containsSym] using hcv)
      exact absurd (hnoSym_abs B hB e heB p hp) (by rw [hce]; simp)
  have hfind_pres : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal},
      t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap) :=
    reaf_findLoanShr_pres hwf hwf' hA hnl hrel
  have hsymB_orig : ∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ := fun σ h => by
    rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hc⟩
    · exact Or.inl ⟨x, v, by rwa [SymState.getLocal?, ← hloc], hv⟩
    · rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
      · rw [List.mem_map] at hna; rcases hna with ⟨⟨u₀, k₀⟩, _, heq⟩; cases heq
        cases k₀ <;> simp [ReafAnonKind.val, SymVal.containsSymB] at hv
      · exact Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold, hv⟩)
    · obtain ⟨B₀, hB₀, _, _, _, _, hsub, _⟩ := habs_rel B hB
      rw [RegionAbs.containsSymB, List.any_eq_true] at hc
      rcases hc with ⟨e, he, hce⟩
      exact Or.inr (Or.inr ⟨B₀, (List.mem_filter.mp hB₀).1, List.any_eq_true.mpr ⟨e, hsub e he, hce⟩⟩)
  have hsym_no_out_local : ∀ x v σ τ₀, Ω.getLocal? x = some (.live v) → SymValContainsSymTy σ τ₀ v →
      ∀ p ∈ outSyms, p.2.1 ≠ σ := fun x v σ τ₀ hx hs p hp heq => by
    subst heq; exact hno_loc p hp ⟨x, v, hx, reaf_containsSym_symValContainsSymTy hs⟩
  have hsym_no_out_anon : ∀ u v σ τ₀, Ω.getAnon? u = some v → SymValContainsSymTy σ τ₀ v →
      ∀ p ∈ outSyms, p.2.1 ≠ σ := fun u v σ τ₀ hu hs p hp heq => by
    subst heq; exact hno_an p hp ⟨u, v, hu, reaf_containsSym_symValContainsSymTy hs⟩
  have hBinds_congr : ∀ {σ : SymId} (hget : Γ_fin.get? σ = Γ.get? σ) {H : HiTyRel T GF Eff pc} {a_hi : H.HiTy},
      Γ.Binds σ H a_hi → Γ_fin.Binds σ H a_hi := by
    intro σ hget H a_hi hb
    unfold SymValTypedEnv.Binds at hb ⊢
    rcases hb with ⟨b, hb', hH, hv⟩
    exact ⟨b, hget ▸ hb', hH, hv⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hst_eq : (Ω'.crateStaticView sglob).staticLoans = (Ω.crateStaticView sglob).staticLoans := by
      dsimp only [SymState.crateStaticView]; rw [hstat]
    simpa [StaticGlobalSigValid, SymState.getStaticLoan?, hst_eq] using hcoh.staticSigValid
  · have hst_eq : (Ω'.crateStaticView sglob).staticLoans = (Ω.crateStaticView sglob).staticLoans := by
      dsimp only [SymState.crateStaticView]; rw [hstat]
    simpa [hst_eq] using hcoh.staticLoansWf
  · intro σ τ' hc
    rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩
    · have hx₀ : Ω.getLocal? x = some (.live v) := by simpa [SymState.getLocal?, hloc] using hx
      have hne := hsym_no_out_local x v σ τ' hx₀ hs
      rcases hcoh.symCoherent σ τ' (Or.inl ⟨x, v, by simpa using hx₀, hs⟩) with
        ⟨H, hres, a_hi, a_l1, hb, hg, hrel⟩ | ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, h1, h2, hlen, hca, hrel⟩
      · left; exact ⟨H, hres, a_hi, a_l1, hBinds_congr (hΓ_fin_other σ hne) hb,
          by rw [henv_vals, hΓ'_other σ τ' hne]; exact hg, hrel⟩
      · right; exact ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl,
          hBinds_congr (hΓ_fin_other σ hne) hb,
          by rw [henv_vals, hΓ'_other σ _ hne]; exact h1,
          by rw [henv_vals, hΓ'_other σ _ hne]; exact h2, hlen, hca, hrel⟩
    · have hu' : Ω'.getAnon? u = some v := by simpa using hu
      rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu')) with hna | hold
      · rw [List.mem_map] at hna; rcases hna with ⟨⟨u₀, k₀⟩, hq, heq⟩; cases heq
        have hm := hmem_na (u₀, k₀) hq
        cases hk : k₀ with
        | borShr _ _ => rw [hk] at hs; simp [ReafAnonKind.val] at hs; cases hs
        | borMut ℓ₀ σ₀ ty₀ =>
          rw [hk] at hs hm; simp only [ReafAnonKind.val] at hs
          cases hs with | borrowMut hs' => cases hs' with | sym =>
            obtain ⟨H, hres, a_hi, a_l1, hb, hg, hrel⟩ := hΓ_fin_out (ℓ₀, σ, τ') hm.1
            left; exact ⟨H, hres, a_hi, a_l1, hb, by rw [henv_vals]; exact hg, hrel⟩
      · have hu₀ : Ω.getAnon? u = some v := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold
        have hne := hsym_no_out_anon u v σ τ' hu₀ hs
        rcases hcoh.symCoherent σ τ' (Or.inr ⟨u, v, by simpa using hu₀, hs⟩) with
          ⟨H, hres, a_hi, a_l1, hb, hg, hrel⟩ | ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, h1, h2, hlen, hca, hrel⟩
        · left; exact ⟨H, hres, a_hi, a_l1, hBinds_congr (hΓ_fin_other σ hne) hb,
            by rw [henv_vals, hΓ'_other σ τ' hne]; exact hg, hrel⟩
        · right; exact ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl,
            hBinds_congr (hΓ_fin_other σ hne) hb,
            by rw [henv_vals, hΓ'_other σ _ hne]; exact h1,
            by rw [henv_vals, hΓ'_other σ _ hne]; exact h2, hlen, hca, hrel⟩
  · intro σ τ' hc
    have hc₀ : SymStateContainsEnvSymBTy Ω σ τ' := by
      rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩
      · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hs⟩
      · have hu' : Ω'.getAnon? u = some v := by simpa using hu
        rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu')) with hna | hold
        · rw [List.mem_map] at hna; rcases hna with ⟨⟨u₀, k₀⟩, _, heq⟩; cases heq
          cases k₀ <;> simp [ReafAnonKind.val] at hs
          · cases hs
          · cases hs with | borrowMut hs' => cases hs'
        · exact Or.inr ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold, hs⟩
    have hc₀_cv : SymStateContainsEnvSymBTy (Ω.crateStaticView sglob) σ τ' := by
      simpa [SymStateContainsEnvSymBTy] using hc₀
    have hσΩ : Ω.containsSymB σ := by
      rcases hc₀ with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩
      · exact Or.inl ⟨x, v, hx, os_containsSymB_of_symValContains hs⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, os_containsSymB_of_symValContains hs⟩)
    have hne_σ : ∀ p ∈ outSyms, p.2.1 ≠ σ := fun p hp heq => by
      subst heq
      rcases hc₀ with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩
      · exact hno_loc p hp ⟨x, v, hx, reaf_containsSym_symValContainsSymBTy hs⟩
      · exact hno_an p hp ⟨u, v, hu, reaf_containsSym_symValContainsSymBTy hs⟩
    obtain ⟨e, a_l1, heq, hget, hval, hev⟩ := hcoh.symBCoherent σ τ' hc₀_cv
    refine ⟨e, a_l1, heq, hget, by rw [henv_vals, hΓ'_other σ τ' hne_σ]; exact hval, ?_⟩
    rw [henv_vals]
    have hev0 := os_evalSymVal_congr_same_holes (Ω₁ := Ω.crateStaticView sglob) (Ω₂ := Ω) rfl rfl rfl hev
    have hev' := reaf_evalSymVal_pres_clean hfind_pres hsn_clean hev0 fun σ' hcs' τ₀ => by
      apply hΓ'_other σ' τ₀; intro p hp heq'
      subst heq'; exact absurd (hfresh_retired_syms p hp σ e (Or.inl hσΩ) hget) (by rw [hcs']; simp)
    exact os_evalSymVal_congr_same_holes (Ω₁ := Ω') (Ω₂ := Ω'.crateStaticView sglob) rfl rfl rfl hev'
  · intro ℓ_root snap H a_hi w u ⟨h, hr⟩ hpin
    have hr' : h.read? Ω' = some (.loanShr ℓ_root snap) := by
      cases h <;> simpa [SymHole.read?] using hr
    have hr₀ : h.read? Ω = some (.loanShr ℓ_root snap) := by
      cases h with
      | localHole x C => simpa [SymHole.read?, SymState.getLocal?, hloc] using hr'
      | anonHole u₀ C =>
        simp only [SymHole.read?] at hr'
        cases hu : Ω'.getAnon? u₀ with
        | none => rw [hu] at hr'; cases hr'
        | some v =>
          rw [hu] at hr'
          rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u₀ v).mp hu)) with hna | hold
          · rw [List.mem_map] at hna; rcases hna with ⟨⟨_, k₀⟩, _, heq⟩; cases heq
            have hc := reaf_containsLoanShr_of_extract C k₀.val snap hr'
            rw [reaf_val_containsLoanShr_bor] at hc; cases hc
          · have hu0 := (Ω.getAnon?_eq_some_iff_mem_toList u₀ v).mpr hold
            simpa [SymHole.read?, hu0] using hr'
    have hr₀_cv : h.read? (Ω.crateStaticView sglob) = some (.loanShr ℓ_root snap) := by
      cases h <;> simpa [SymHole.read?] using hr₀
    obtain ⟨τ_s, hres, a_l1, hrel_s, hev⟩ := hcoh.pinCoherent ℓ_root snap H a_hi w u ⟨h, hr₀_cv⟩ hpin
    refine ⟨τ_s, hres, a_l1, hrel_s, ?_⟩
    rw [henv_vals]
    have hev0 := os_evalSymVal_congr_same_holes (Ω₁ := Ω.crateStaticView sglob) (Ω₂ := Ω) rfl rfl rfl hev
    have hev' := reaf_evalSymVal_pres_clean hfind_pres hsn_clean hev0 fun σ hcs τ₀ => ?_
    · exact os_evalSymVal_congr_same_holes (Ω₁ := Ω') (Ω₂ := Ω'.crateStaticView sglob) rfl rfl rfl hev'
    apply hΓ'_other σ τ₀; intro p hp heq; subst heq
    cases h with
    | localHole x C =>
      simp only [SymHole.read?] at hr₀
      cases hx : Ω.getLocal? x <;> simp only [hx] at hr₀ <;> try contradiction
      rename_i slot; cases slot <;> simp only at hr₀ <;> try contradiction
      rename_i v
      have hcv : v.containsSym p.2.1 = true := by
        have hs := SymValCtx.extract?_eq_some_iff.mp hr₀
        rw [hs]
        exact (mem_symsInVal_iff _ _).mp ((mem_symsInVal_plug C (.loanShr ℓ_root snap) p.2.1).mpr
          (Or.inr ((mem_symsInVal_iff _ _).mpr (by simpa [SymVal.containsSym] using hcs))))
      exact hno_loc p hp ⟨x, v, hx, hcv⟩
    | anonHole u₀ C =>
      simp only [SymHole.read?] at hr₀
      cases hu : Ω.getAnon? u₀ <;> simp only [hu] at hr₀ <;> try contradiction
      rename_i v
      have hcv : v.containsSym p.2.1 = true := by
        have hs := SymValCtx.extract?_eq_some_iff.mp hr₀
        rw [hs]
        exact (mem_symsInVal_iff _ _).mp ((mem_symsInVal_plug C (.loanShr ℓ_root snap) p.2.1).mpr
          (Or.inr ((mem_symsInVal_iff _ _).mpr (by simpa [SymVal.containsSym] using hcs))))
      exact hno_an p hp ⟨u₀, v, hu, hcv⟩
  · exact hcoh.sglobCoherent
  · intro ℓ τ hc
    have htrans : (∃ t_loan snap, findLoanShr? Ω ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
          t_loan.read? Ω = some (.loanShr ℓ snap) ∧
          ∃ a_snap, EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals snap τ a_snap) ∨
        (∃ gid entry, sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
          entry.symTy.eqUpToRegions τ = true ∧ ctx.carrier entry.symTy = ctx.carrier τ) →
        (∃ t_loan snap, findLoanShr? (Ω'.crateStaticView sglob) ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
          t_loan.read? (Ω'.crateStaticView sglob) = some (.loanShr ℓ snap) ∧
          ∃ a_snap, EvalSymVal krate opaqueAdts ctx sglobSig (Ω'.crateStaticView sglob) env'.vals snap τ a_snap) ∨
        (∃ gid entry, sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
          entry.symTy.eqUpToRegions τ = true ∧ ctx.carrier entry.symTy = ctx.carrier τ) := fun h => by
      rcases h with ⟨t_l, sn, _, ht, hr, a_sn, hev⟩ | hst
      · obtain ⟨t', hf', ht', hr'⟩ := hfind_pres ht hr
        left; refine ⟨t', sn, os_findLoanShr?_hole_congr_same (Ω₁ := Ω') (Ω₂ := Ω'.crateStaticView sglob) rfl rfl rfl ht' hf', ht', ?_, a_sn, ?_⟩
        · cases t' with
          | symHole sh => cases sh <;> simpa [SymReadTarget.read?, SymHole.read?] using hr'
          | absHole _ _ _ => simpa [SymReadTarget.read?] using hr'
          | _ => simp [SymReadTarget.isHoleTarget] at ht'
        · rw [henv_vals]
          have hev' := reaf_evalSymVal_pres_clean hfind_pres hsn_clean hev (fun σ hcs τ₀ => hsn_clean sn ⟨ℓ, t_l, ht, hr⟩ σ τ₀ hcs)
          exact os_evalSymVal_congr_same_holes (Ω₁ := Ω') (Ω₂ := Ω'.crateStaticView sglob) rfl rfl rfl hev'
      · right; exact hst
    have hfrom_cv : (∃ t_loan snap, findLoanShr? (Ω.crateStaticView sglob) ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
          t_loan.read? (Ω.crateStaticView sglob) = some (.loanShr ℓ snap) ∧
          ∃ a_snap, EvalSymVal krate opaqueAdts ctx sglobSig (Ω.crateStaticView sglob) env_exec.vals snap τ a_snap) ∨
        (∃ gid entry, sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
          entry.symTy.eqUpToRegions τ = true ∧ ctx.carrier entry.symTy = ctx.carrier τ) →
        (∃ t_loan snap, findLoanShr? Ω ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
          t_loan.read? Ω = some (.loanShr ℓ snap) ∧
          ∃ a_snap, EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals snap τ a_snap) ∨
        (∃ gid entry, sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
          entry.symTy.eqUpToRegions τ = true ∧ ctx.carrier entry.symTy = ctx.carrier τ) := fun h => by
      rcases h with ⟨t_l, sn, hf, ht, hr, a_sn, hev⟩ | hst
      · left; refine ⟨t_l, sn, os_findLoanShr?_hole_congr_same (Ω₁ := Ω.crateStaticView sglob) (Ω₂ := Ω) rfl rfl rfl ht hf, ht, ?_, a_sn,
          os_evalSymVal_congr_same_holes (Ω₁ := Ω.crateStaticView sglob) (Ω₂ := Ω) rfl rfl rfl hev⟩
        cases t_l with
        | symHole sh => cases sh <;> simpa [SymReadTarget.read?, SymHole.read?] using hr
        | absHole _ _ _ => simpa [SymReadTarget.read?] using hr
        | _ => simp [SymReadTarget.isHoleTarget] at ht
      · right; exact hst
    rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩
    · exact htrans (hfrom_cv (hcoh.shrLoanSnapEval ℓ τ (Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩)))
    · have hu' : Ω'.getAnon? u = some v := by simpa using hu
      rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu')) with hna | hold
      · rw [List.mem_map] at hna; rcases hna with ⟨⟨u₀, k₀⟩, hq, heq⟩; cases heq
        have hm := hmem_na (u₀, k₀) hq
        cases hk : k₀ with
        | borMut ℓ₀ σ₀ ty₀ =>
          rw [hk] at hv; simp only [ReafAnonKind.val] at hv
          cases hv with | borrowMut hv' => cases hv'
        | borShr ℓ₀ ty₀ =>
          rw [hk] at hv hm; simp only [ReafAnonKind.val] at hv
          cases hv
          exact htrans (hshr_abs ℓ ty₀ hm τ)
      · exact htrans (hfrom_cv (hcoh.shrLoanSnapEval ℓ τ (Or.inr ⟨u, v, by simpa using (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold, hv⟩)))
  · intro ℓ τ hc
    have hc₀ : (∃ x v, (Ω.crateStaticView sglob).getLocal? x = some (.live v) ∧ v.containsBorrowRes ℓ = true) ∨
        (∃ u v, (Ω.crateStaticView sglob).getAnon? u = some v ∧ v.containsBorrowRes ℓ = true) := by
      rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩
      · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
      · have hu' : Ω'.getAnon? u = some v := by simpa using hu
        rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu')) with hna | hold
        · rw [List.mem_map] at hna; rcases hna with ⟨⟨_, k₀⟩, _, heq⟩; cases heq
          rw [reaf_val_containsBorrowRes_bor] at hv; cases hv
        · exact Or.inr ⟨u, v, by simpa using (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold, hv⟩
    obtain ⟨t_l, sn, hf_cv, ht, hr_cv, a_sn, hev_cv⟩ := hcoh.resLoanSnapEval ℓ τ hc₀
    have hr : t_l.read? Ω = some (.loanShr ℓ sn) := by
      cases t_l with
      | symHole sh => cases sh <;> simpa [SymReadTarget.read?, SymHole.read?] using hr_cv
      | absHole _ _ _ => simpa [SymReadTarget.read?] using hr_cv
      | _ => simp [SymReadTarget.isHoleTarget] at ht
    obtain ⟨t', hf', ht', hr'⟩ := hfind_pres ht hr
    refine ⟨t', sn, os_findLoanShr?_hole_congr_same (Ω₁ := Ω') (Ω₂ := Ω'.crateStaticView sglob) rfl rfl rfl ht' hf', ht', ?_, a_sn, ?_⟩
    · cases t' with
      | symHole sh => cases sh <;> simpa [SymReadTarget.read?, SymHole.read?] using hr'
      | absHole _ _ _ => simpa [SymReadTarget.read?] using hr'
      | _ => simp [SymReadTarget.isHoleTarget] at ht'
    · rw [henv_vals]
      have hev := os_evalSymVal_congr_same_holes (Ω₁ := Ω.crateStaticView sglob) (Ω₂ := Ω) rfl rfl rfl hev_cv
      have hev' := reaf_evalSymVal_pres_clean hfind_pres hsn_clean hev (fun σ hcs τ₀ => hsn_clean sn ⟨ℓ, t_l, ht, hr⟩ σ τ₀ hcs)
      exact os_evalSymVal_congr_same_holes (Ω₁ := Ω') (Ω₂ := Ω'.crateStaticView sglob) rfl rfl rfl hev'

private theorem reaf_extract_outSyms_hi
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (Γ' : SymValEnv ctx) :
    ∀ (outSyms : List (LLBC.Loan × SymId × SymTy)) (Γ_acc : SymValTypedEnv T GF Eff pc),
      (outSyms.map (fun p => p.2.1)).Nodup →
      (∀ p ∈ outSyms, (∃ H : HiTyRel T GF Eff pc, env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget env p.2.2 = true)) →
      ([∗list] p ∈ outSyms, ∃ a_l1 : ctx.carrier p.2.2,
        ⌜Γ' p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel env ctx bridge p.2.2 a_l1⌝ ∗
        LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan p.1) p.2.2 a_l1) -∗
      ∃ (Γ_fin : SymValTypedEnv T GF Eff pc),
        ⌜(∀ σ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ_fin.get? σ = Γ_acc.get? σ) ∧
         (∀ p ∈ outSyms, ∃ (H : HiTyRel T GF Eff pc) (hres : env.resolve? p.2.2 = some H)
            (a_hi : H.HiTy) (a_l1 : ctx.carrier p.2.2),
            Γ_fin.Binds p.2.1 H a_hi ∧ Γ' p.2.1 p.2.2 = some a_l1 ∧
            bridge.rel p.2.2 H hres a_l1 a_hi)⌝ ∗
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
    obtain ⟨⟨H, hres⟩, _⟩ := hres_out (ℓ, σ, ty) (.head _)
    iintro Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hlist with ⟨Hhd, Htl⟩
    icases Hhd with ⟨%a_l1, %⟨hΓ'0, _⟩, Hpay⟩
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
        · exact ⟨H, hres, a_hi, a_l1, hbinds_hd, hΓ'0, hrel⟩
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

private theorem reaf_finalize_outSyms_ownVal
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_fin : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (U : LLBC.Loan → Option Nat) :
    ∀ outSyms : List (LLBC.Loan × SymId × SymTy),
      (∀ p ∈ outSyms, (∃ H : HiTyRel T GF Eff pc, env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget env p.2.2 = true)) →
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
              H.semInterp.ownPlace γt p_wide v_in))) -∗
      ([∗list] p ∈ outSyms, ∃ v_mut : LLBCVal,
        OwnValLoanFrac env L Γ_fin Γ_symB S γt BorShrFracMap.empty
          (.borrowMut p.1 (.sym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut)
  | [], _ => by
    iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | (ℓ, σ, ty) :: rest, hres_out => by
    iintro Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hlist with ⟨Hhd, Htl⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hhd]
    · icases Hhd with ⟨%H, %hres, %a_hi, %v_in, %hb, HownR, Hdisj⟩
      ihave Hsym := (OwnValLoanFrac_sym_iff env L Γ_fin Γ_symB S γt BorShrFracMap.empty.atInner σ ty ty v_in a_hi hres hb).2 $$ HownR
      have hsem : env.resolveSem? ty = some H.semInterp := by
        simp [HiTypeEnv.resolveSem?, hres]
      icases Hdisj with ⟨Hd1 | Hd2⟩
      · icases Hd1 with ⟨%p_loc, #Haddr, Hpl⟩
        cases hsz : isUnsizedTarget env ty with
        | false =>
          iexists (.borrowMut (L ℓ) v_in)
          iapply (OwnValLoanFrac_borrowMut_sized_iff env L Γ_fin Γ_symB S γt BorShrFracMap.empty
            ℓ (.sym σ ty) .erased ty (.borrowMut (L ℓ) v_in) hsz).2
          iexists v_in; isplitr; · ipureintro; rfl
          iexact Hsym
        | true =>
          have hunsized : H.semInterp.resolvedTy.pointee.layout.isSized = false := by
            simp [isUnsizedTarget, hsem] at hsz; exact hsz
          iexists (.borrowRes (L ℓ))
          iapply (OwnValLoanFrac_borrowMut_unsized_of_native env L Γ_fin Γ_symB S γt BorShrFracMap.empty
            ℓ (.sym σ ty) .erased ty p_loc v_in hsem hunsized)
          iframe Haddr Hpl Hsym
      · icases Hd2 with ⟨%ℓ_w, %p_thin, %p_wide, %N, %arrMiniTy, %id, %off, %h_sl_u, #Ht, #Hw, #Hpm, %hw_meta, Hpl⟩
        have huns_ty := (hres_out (ℓ, σ, ty) (.head _)).2 h_sl_u.1
        have hunsized : H.semInterp.resolvedTy.pointee.layout.isSized = false := by
          simp [isUnsizedTarget, hsem] at huns_ty; exact huns_ty
        iexists (.borrowRes ℓ_w)
        iapply (OwnValLoanFrac_borrowMut_unsized_of_wide env L Γ_fin Γ_symB S γt BorShrFracMap.empty
          ℓ ℓ_w (.sym σ ty) .erased ty p_thin p_wide N arrMiniTy id off v_in hsem hunsized
          hw_meta.1 hw_meta.2.1 hw_meta.2.2.1 trivial hw_meta.2.2.2)
        iframe Hw Ht Hpm Hpl Hsym
    · iapply (reaf_finalize_outSyms_ownVal env L Γ_fin Γ_symB S γt U rest (fun p hp => hres_out p (.tail _ hp)))
      iexact Htl

private theorem reaf_alloc_newAnons_ownAnonSlots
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

private theorem reaf_allLoans_subset_endAbs {aid : AbsId} {Ω Ω' : SymState} {A : RegionAbs}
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

private theorem reaf_rootLoanMapInj_pres {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {aid : AbsId} {A : RegionAbs} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hinj : RootLoanMapInj ext (Ω.crateStaticView sglob) sglob L) :
    RootLoanMapInj ext (Ω'.crateStaticView sglob) sglob L := by
  have ⟨hloc, hstat, _, _, _, _, _, _, _, habs_rel, newAnons, _, _, hperm_na, _, _⟩ :=
    reaf_release_spec hrel
  dsimp only [SymState.removeAbs] at hloc hstat habs_rel hperm_na
  have hsh_sub : ∀ ℓ, SymHoleHostedLoanShr Ω' ℓ → SymHoleHostedLoanShr Ω ℓ := fun ℓ ⟨h, sn, hr⟩ => by
    cases h with
    | localHole x C =>
      simp only [SymHole.read?, SymState.getLocal?, hloc] at hr
      exact ⟨.localHole x C, sn, hr⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hr
      cases hu : Ω'.getAnon? u with
      | none => rw [hu] at hr; cases hr
      | some v =>
        rw [hu] at hr
        rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
        · rw [List.mem_map] at hna; rcases hna with ⟨⟨u₀, k₀⟩, _, heq⟩
          cases heq
          have hc := reaf_containsLoanShr_of_extract C k₀.val sn hr
          rw [reaf_val_containsLoanShr_bor] at hc; cases hc
        · have hu0 := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold
          exact ⟨.anonHole u C, sn, by simpa [SymHole.read?, hu0] using hr⟩
  have hmut_sub : ∀ ℓ, SymHoleHostedLoanMut Ω' ℓ → SymHoleHostedLoanMut Ω ℓ := fun ℓ ⟨h, ty, hr⟩ => by
    cases h with
    | localHole x C =>
      simp only [SymHole.read?, SymState.getLocal?, hloc] at hr
      exact ⟨.localHole x C, ty, hr⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hr
      cases hu : Ω'.getAnon? u with
      | none => rw [hu] at hr; cases hr
      | some v =>
        rw [hu] at hr
        rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
        · rw [List.mem_map] at hna; rcases hna with ⟨⟨u₀, k₀⟩, _, heq⟩
          cases heq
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
        · have hu0 := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold
          exact ⟨.anonHole u C, ty, by simpa [SymHole.read?, hu0] using hr⟩
  have hext_sub : ∀ ℓ, ExtMutInNonEndAbs ext Ω' ℓ → ExtMutInNonEndAbs ext Ω ℓ := fun ℓ ⟨hmem, B, hB, hcan, hc⟩ => by
    obtain ⟨B₀, hB₀, _, _, _, hcan₀, hsub, _⟩ := habs_rel B hB
    refine ⟨hmem, B₀, (List.mem_filter.mp hB₀).1, hcan₀ ▸ hcan, ?_⟩
    rw [RegionAbs.containsBorrowMut, List.any_eq_true] at hc ⊢
    rcases hc with ⟨e, he, hce⟩
    exact ⟨e, hsub e he, hce⟩
  have hst_cv : (Ω'.crateStaticView sglob).staticLoans = (Ω.crateStaticView sglob).staticLoans := by
    dsimp only [SymState.crateStaticView]; rw [hstat]
  exact os_rootLoanMapInj_of_sub hinj
    (fun ℓ ty h => by simpa [SymState.getStaticLoan?, hst_cv] using h)
    (fun ℓ h => by
      rcases h with ⟨sh, sn, hr⟩ | h2 | ⟨sh, ty, hr⟩ | h4
      · have hr' : sh.read? Ω' = some (.loanShr ℓ sn) := by cases sh <;> simpa [SymHole.read?] using hr
        obtain ⟨sh', sn', hr0⟩ := hsh_sub ℓ ⟨sh, sn, hr'⟩
        exact Or.inl ⟨sh', sn', by cases sh' <;> simpa [SymHole.read?] using hr0⟩
      · exact Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hst_cv] using h2))
      · have hr' : sh.read? Ω' = some (.loanMut ℓ ty) := by cases sh <;> simpa [SymHole.read?] using hr
        obtain ⟨sh', ty', hr0⟩ := hmut_sub ℓ ⟨sh, ty, hr'⟩
        exact Or.inr (Or.inr (Or.inl ⟨sh', ty', by cases sh' <;> simpa [SymHole.read?] using hr0⟩))
      · exact Or.inr (Or.inr (Or.inr (hext_sub ℓ h4))))
    (fun ℓ h => by
      rcases h with ⟨sh, sn, hr⟩ | ⟨sh, ty, hr⟩ | h3
      · have hr' : sh.read? Ω' = some (.loanShr ℓ sn) := by cases sh <;> simpa [SymHole.read?] using hr
        obtain ⟨sh', sn', hr0⟩ := hsh_sub ℓ ⟨sh, sn, hr'⟩
        exact Or.inl ⟨sh', sn', by cases sh' <;> simpa [SymHole.read?] using hr0⟩
      · have hr' : sh.read? Ω' = some (.loanMut ℓ ty) := by cases sh <;> simpa [SymHole.read?] using hr
        obtain ⟨sh', ty', hr0⟩ := hmut_sub ℓ ⟨sh, ty, hr'⟩
        exact Or.inr (Or.inl ⟨sh', ty', by cases sh' <;> simpa [SymHole.read?] using hr0⟩)
      · exact Or.inr (Or.inr (hext_sub ℓ h3)))

omit [LLBCBaseGS GF] in
private theorem reaf_wireCoherent_pres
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
    have hm : P₀.id ∈ Ω'.abs.map RegionAbs.id := by rw [hid_map]; exact List.mem_map_of_mem hrem
    rw [List.mem_map] at hm; rcases hm with ⟨P, hP, hid⟩
    obtain ⟨B₀, hB₀, hid₀, hreg₀, hpar₀, hcan₀, _, hlm₀, _, hbm₀⟩ := habs_rel P hP
    have hB₀_eq : B₀ = P₀ := dagEnd_abs_eq_of_id_eq hnd_rem hB₀ hrem (hid₀.symm.trans hid)
    subst hB₀_eq
    exact ⟨P, hP, hid, hreg₀, hpar₀, hcan₀, hlm₀, hbm₀⟩
  have hrev : ∀ B ∈ Ω'.abs, ∃ B₀ ∈ Ω.abs, B.id ≠ aid ∧ B.id = B₀.id ∧ B.regions = B₀.regions ∧
      B.parents = B₀.parents ∧ B.canEnd = B₀.canEnd ∧
      (∀ ℓ ty, .loanMut ℓ ty ∈ B.entries ↔ .loanMut ℓ ty ∈ B₀.entries) ∧
      (∀ ℓ v, .borrowMut ℓ v ∈ B.entries ↔ .borrowMut ℓ v ∈ B₀.entries) := fun B hB => by
    obtain ⟨B₀, hB₀, hid, hreg, hpar, hcan, _, hlm, _, hbm⟩ := habs_rel B hB
    have hB₀_mem := (List.mem_filter.mp hB₀).1
    have hne : B₀.id ≠ aid := bne_iff_ne.mp (List.mem_filter.mp hB₀).2
    exact ⟨B₀, hB₀_mem, hid ▸ hne, hid, hreg, hpar, hcan, hlm, hbm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC x hx
    obtain ⟨C₀, hC₀, hneC, hidC, _, hparC, _, _, _⟩ := hrev C hC
    dsimp only [EdgeResCtx.clearAbs] at hx
    simp only [beq_false_of_ne hneC, Bool.false_eq_true, ↓reduceIte] at hx
    obtain ⟨P₀, hP₀, hp1, hp2⟩ := hwire.outerPipeIn_backed C₀ hC₀ x (hidC ▸ hx)
    have hneP : P₀.id ≠ aid := fun h => hnoWaiter C₀ hC₀ (h ▸ hp1)
    obtain ⟨P, hP, hidP, _⟩ := hfwd P₀ hP₀ hneP
    exact ⟨P, hP, hparC.symm ▸ hidP.symm ▸ hp1, by
      dsimp only [EdgeResCtx.clearAbs]; rw [hidP]; simp [beq_false_of_ne hneP, hp2]⟩
  · intro C hC o r τ hm
    obtain ⟨C₀, hC₀, hneC, hidC, hregC, hparC, _, _, _⟩ := hrev C hC
    dsimp only [EdgeResCtx.clearAbs] at hm
    simp only [beq_false_of_ne hneC, Bool.false_eq_true, ↓reduceIte] at hm
    obtain ⟨hr, hne, hdisj⟩ := hwire.innerIn_backed C₀ hC₀ o r τ (hidC ▸ hm)
    refine ⟨hregC.symm ▸ hr, hne, ?_⟩
    rcases hdisj with ⟨P₀, hP₀, hp1, ℓ₀, v₀, ty₀, hbm₀, hpt, htb, horig, τ', hgb, hcon⟩ |
        ⟨M₀, hM₀, hmpar, hsub⟩
    · have hneP : P₀.id ≠ aid := fun h => hnoWaiter C₀ hC₀ (h ▸ hp1)
      obtain ⟨P, hP, hidP, _, _, _, _, hbmP⟩ := hfwd P₀ hP₀ hneP
      exact Or.inl ⟨P, hP, hparC.symm ▸ hidP.symm ▸ hp1, ℓ₀, v₀, ty₀, (hbmP ℓ₀ v₀).mpr hbm₀,
        hpt, htb, horig, τ', hgb, hcon⟩
    · have hneM : M₀.id ≠ aid := fun h => hnoWaiter C₀ hC₀ (h ▸ hmpar)
      obtain ⟨M, hM, hidM, _, _, hcanM, _, _⟩ := hfwd M₀ hM₀ hneM
      refine Or.inr ⟨M, hM, hparC.symm ▸ hidM.symm ▸ hmpar, ?_⟩
      rcases hsub with hcM | ⟨Po₀, hPo₀, τ_out, hpopar, hio, hcon⟩
      · exact Or.inl (hcanM ▸ hcM)
      · have hnePo : Po₀.id ≠ aid := fun h => by
          have hEq := hwf.abs_eq_of_findAbs? hA hPo₀ h; subst hEq; rw [hparA] at hpopar; cases hpopar
        obtain ⟨Po, hPo, hidPo, _, hparPo, _⟩ := hfwd Po₀ hPo₀ hnePo
        refine Or.inr ⟨Po, hPo, τ_out, hparPo.symm ▸ hidM.symm ▸ hpopar, ?_, hcon⟩
        dsimp only [EdgeResCtx.clearAbs]; rw [beq_false_of_ne (hidPo ▸ hnePo)]
        simp [hidPo, hio]
  · intro P hP o r τ hm
    obtain ⟨P₀, hP₀, hneP, hidP, hregP, hparP, _, _, _⟩ := hrev P hP
    dsimp only [EdgeResCtx.clearAbs] at hm
    simp only [beq_false_of_ne hneP, Bool.false_eq_true, ↓reduceIte] at hm
    obtain ⟨hr, hne_r, hdisj⟩ := hwire.innerOut_backed P₀ hP₀ o r τ (hidP ▸ hm)
    refine ⟨hregP.symm ▸ hr, hne_r, ?_⟩
    rcases hdisj with ⟨Al₀, hAl₀, hpa, ℓ, ty_in, hlm₀, htb, horig, τ', hgb, hcon⟩ |
        ⟨M₀, hM₀, hmpar, hsub⟩
    · have hneAl : Al₀.id ≠ aid := fun h => hnoWaiter P₀ hP₀ (h ▸ hpa)
      obtain ⟨Al, hAl, hidAl, _, _, _, hlmAl, _⟩ := hfwd Al₀ hAl₀ hneAl
      exact Or.inl ⟨Al, hAl, hparP.symm ▸ hidAl.symm ▸ hpa, ℓ, ty_in, (hlmAl ℓ ty_in).mpr hlm₀,
        htb, horig, τ', hgb, hcon⟩
    · have hneM : M₀.id ≠ aid := fun h => hnoWaiter P₀ hP₀ (h ▸ hmpar)
      obtain ⟨M, hM, hidM, _, _, hcanM, _, _⟩ := hfwd M₀ hM₀ hneM
      refine Or.inr ⟨M, hM, hparP.symm ▸ hidM.symm ▸ hmpar, ?_⟩
      rcases hsub with hcM | ⟨Ci₀, hCi₀, τ_in, hcpar, hii, hcon⟩
      · exact Or.inl (hcanM ▸ hcM)
      · have hneCi : Ci₀.id ≠ aid := fun h => by
          have hEq := hwf.abs_eq_of_findAbs? hA hCi₀ h; subst hEq; rw [hparA] at hcpar; cases hcpar
        obtain ⟨Ci, hCi, hidCi, _, hparCi, _⟩ := hfwd Ci₀ hCi₀ hneCi
        refine Or.inr ⟨Ci, hCi, τ_in, hparCi.symm ▸ hidM.symm ▸ hcpar, ?_, hcon⟩
        dsimp only [EdgeResCtx.clearAbs]; rw [beq_false_of_ne (hidCi ▸ hneCi)]
        simp [hidCi, hii]
  · intro A₁ hA₁ ℓ₁ ty₁ hlm1 A₂ hA₂ ℓ₂ ty₂ hlm2 heq
    obtain ⟨A₁₀, hA₁₀, _, _, _, _, _, hlm1_iff, _⟩ := hrev A₁ hA₁
    obtain ⟨A₂₀, hA₂₀, _, _, _, _, _, hlm2_iff, _⟩ := hrev A₂ hA₂
    exact hwire.loanMut_origin_ty_compat A₁₀ hA₁₀ ℓ₁ ty₁ ((hlm1_iff ℓ₁ ty₁).mp hlm1)
      A₂₀ hA₂₀ ℓ₂ ty₂ ((hlm2_iff ℓ₂ ty₂).mp hlm2) heq

omit [LLBCBaseGS GF] in
private theorem reaf_unsizeReadyInv_pres
    {ctx : PolyTyCtx Eff krate fd} {slotRes : SlotResMap ctx GF}
    {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hA_mem : A ∈ Ω.abs)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (huns : UnsizeReadyInv ctx slotRes L U Ω) :
    UnsizeReadyInv ctx slotRes L U Ω' := by
  have ⟨hloc, _, _, _, _, _, _, _, _, habs_rel, newAnons, _, _, hperm_na, hmem_na, _⟩ :=
    reaf_release_spec hrel
  dsimp only [SymState.removeAbs] at hloc habs_rel hperm_na
  have hmut_sub : ∀ ℓ ty, hasLoanMutAt Ω' ℓ ty → hasLoanMutAt Ω ℓ ty := fun ℓ ty hm => by
    rcases hm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, e, he, hs⟩
    · exact Or.inl ⟨x, v, by rwa [SymState.getLocal?, ← hloc], hv⟩
    · rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
      · rw [List.mem_map] at hna; rcases hna with ⟨⟨u₀, k₀⟩, _, heq⟩
        cases heq; exfalso
        cases k₀ with
        | borShr _ _ => cases hv
        | borMut _ _ _ => cases hv with | borrowMut h' => cases h'
      · exact Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold, hv⟩)
    · obtain ⟨B₀, hB₀, _, _, _, _, hsub, _⟩ := habs_rel B hB
      exact Or.inr (Or.inr ⟨B₀, (List.mem_filter.mp hB₀).1, e, hsub e he, hs⟩)
  refine ⟨fun ℓ e₁ e₂ len ⟨hℓ, ℓ_arr, e_arr, len_arr, hm_arr, hL⟩ => huns.1 ℓ e₁ e₂ len
      ⟨reaf_allLoans_subset_endAbs hA_mem hrel ℓ hℓ, ℓ_arr, e_arr, len_arr,
        hmut_sub _ _ hm_arr, hL⟩,
    fun ℓ_arr e_arr len_arr hm hU B hB => ?_,
    fun ℓ e_arr len_arr n hm => huns.2.2.1 ℓ e_arr len_arr n (hmut_sub ℓ (.array e_arr len_arr) hm),
    fun ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ h1 h2 => huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ (hmut_sub _ _ h1) (hmut_sub _ _ h2)⟩
  obtain ⟨B₀, hB₀, _, _, _, _, _, hlm₀, _, hbm₀⟩ := habs_rel B hB
  have h0 := huns.2.1 ℓ_arr e_arr len_arr (hmut_sub ℓ_arr (.array e_arr len_arr) hm) hU B₀ (List.mem_filter.mp hB₀).1
  exact ⟨fun ℓ' ty e_sl hm_e => h0.1 ℓ' ty e_sl ((hlm₀ ℓ' ty).mp hm_e),
         fun ℓ' v τ e_sl hm_e => h0.2 ℓ' v τ e_sl ((hbm₀ ℓ' v).mp hm_e)⟩

private theorem reaf_resolvePlace_congr_locals {Ω Ω' : SymState}
    (hloc : Ω'.locals = Ω.locals) :
    ∀ {p : SymPlace} {hb : SymHole}, ResolvePlace Ω p hb → ResolvePlace Ω' p hb := by
  have hread_local : ∀ h : SymHole, h.isLocal = true → h.read? Ω' = h.read? Ω := fun h hl => by
    cases h with
    | anonHole _ _ => simp [SymHole.isLocal] at hl
    | localHole x C => simp [SymHole.read?, SymState.getLocal?, hloc]
  intro p hb hres
  induction hres with
  | loc hl => exact .loc (by simpa [SymState.getLocal?, hloc] using hl)
  | fieldTuple hp hr hf ih => exact .fieldTuple ih ((hread_local _ hp.isLocal).symm ▸ hr) hf
  | fieldVariant hp hr hf ih => exact .fieldVariant ih ((hread_local _ hp.isLocal).symm ▸ hr) hf
  | indexArray hp hr hi ih => exact .indexArray ih ((hread_local _ hp.isLocal).symm ▸ hr) hi
  | indexSlice hp hr hi ih => exact .indexSlice ih ((hread_local _ hp.isLocal).symm ▸ hr) hi
  | derefMut hp hr ih => exact .derefMut ih ((hread_local _ hp.isLocal).symm ▸ hr)
  | derefBox hp hr ih => exact .derefBox ih ((hread_local _ hp.isLocal).symm ▸ hr)
  | derefBoxPtr hp hr hb hrb ihp ihb =>
    exact .derefBoxPtr ihp ((hread_local _ hp.isLocal).symm ▸ hr) ihb ((hread_local _ hb.isLocal).symm ▸ hrb)

private theorem reaf_boxDerefPtrCoherence_pres
    (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId)
    {llbcLoc : LocalId → LLBCVal} {llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal}
    {Ω Ω' : SymState} {newAnons : List (LLBC.Unnamed × ReafAnonKind)}
    (hloc : Ω'.locals = Ω.locals)
    (hperm_na : Ω'.anons.toList.Perm ((newAnons.map fun p => (p.1, p.2.val)) ++ Ω.anons.toList))
    (hll_old : ∀ u v, Ω.getAnon? u = some v → llbcAnon' u = llbcAnon u) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon' Ω' := by
  have hsub : ∀ bp ∈ Ω'.allBoxDerefPtrPlaces, bp ∈ Ω.allBoxDerefPtrPlaces := fun bp hbp => by
    simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap] at hbp ⊢
    rcases hbp with ⟨⟨x, s⟩, hx, hbp⟩ | ⟨⟨u, v⟩, hu, hbp⟩
    · exact Or.inl ⟨(x, s), by simpa [hloc] using hx, hbp⟩
    · rcases List.mem_append.mp (hperm_na.subset hu) with hna | hold
      · rw [List.mem_map] at hna; rcases hna with ⟨⟨_, k₀⟩, _, heq⟩; cases heq
        cases k₀ <;> simp [ReafAnonKind.val, boxDerefPtrPlacesInVal] at hbp
      · exact Or.inr ⟨(u, v), hold, hbp⟩
  have hread_local : ∀ h : SymHole, h.isLocal = true → h.read? Ω' = h.read? Ω := fun h hl => by
    cases h with
    | anonHole _ _ => simp [SymHole.isLocal] at hl
    | localHole x C => simp [SymHole.read?, SymState.getLocal?, hloc]
  have hll_local : ∀ h : SymHole, h.isLocal = true →
      holeLLBCVal? llbcLoc llbcAnon' h = holeLLBCVal? llbcLoc llbcAnon h := fun h hl => by
    cases h with
    | anonHole _ _ => simp [SymHole.isLocal] at hl
    | localHole x C => rfl
  iintro #Hbdp
  icases BoxDerefPtrCoherence_alive env fr localPty? llbcLoc llbcAnon Ω $$ Hbdp with %halive
  have halive' : Ω'.boxDerefPtrsAlive := fun bp hbp => by
    obtain ⟨hb, inner, hres, hread⟩ := halive bp (hsub bp hbp)
    exact ⟨hb, inner, reaf_resolvePlace_congr_locals hloc hres, (hread_local hb hres.isLocal).symm ▸ hread⟩
  iapply (BoxDerefPtrCoherence_of_preserve env localPty? halive' hsub ?_)
  · intro bp hb inner p_heap inner_v _ hres hread hll_hb hraw
    have hloc_hb := hres.isLocal
    refine ⟨inner, inner_v, reaf_resolvePlace_congr_locals hloc hres,
      (hread_local hb hloc_hb).symm ▸ hread,
      (hll_local hb hloc_hb).trans hll_hb, ?_, (fun _ _ _ => ⟨rfl, rfl⟩), fun u C heq => by
        subst heq; simp [SymHole.isLocal] at hloc_hb⟩
    intro h_src it hread_src
    cases h_src with
    | localHole x C =>
      exact hraw (.localHole x C) it (by simpa [SymHole.read?, SymState.getLocal?, hloc] using hread_src)
    | anonHole u C =>
      simp only [SymHole.read?] at hread_src
      cases hu : Ω'.getAnon? u with
      | none => rw [hu] at hread_src; cases hread_src
      | some v =>
        rw [hu] at hread_src
        rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
        · rw [List.mem_map] at hna; rcases hna with ⟨⟨_, k₀⟩, _, heq⟩; cases heq
          exfalso
          cases k₀ with
          | borShr _ _ => cases C <;> simp [ReafAnonKind.val, SymValCtx.extract?] at hread_src
          | borMut _ _ _ =>
            cases C with
            | hole => simp [ReafAnonKind.val, SymValCtx.extract?] at hread_src
            | borrowMut _ C' =>
              simp only [ReafAnonKind.val, SymValCtx.extract?] at hread_src
              split at hread_src <;> try cases hread_src
              cases C' <;> simp [SymValCtx.extract?] at hread_src
            | _ => simp [ReafAnonKind.val, SymValCtx.extract?] at hread_src
        · have hu0 := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold
          have hll0 := hraw (.anonHole u C) it (by simpa [SymHole.read?, hu0] using hread_src)
          simpa [holeLLBCVal?, hll_old u v hu0] using hll0
  · iexact Hbdp

/-- Bundled `CharonStateInterpBody` soundness for flat abstraction ending (`ReorgOneWithEnv.endAbsFlat`):
    frees all linear tokens hosted in `A.entries` (`[∗list]` `.borrowMut` & `.borrowShr` moved to
    anonymous slots; `.projBorrows` fractions deposited into `wit.ledger` / `wit.absLedger`),
    updates `env_exec` via `execEndAbsBack`, extends `wit.Γ`, `wit.anonTy?`, `wit.F_anon`, `wit.llbcAnon`,
    and preserves all 14 `CharonStateInterpBody` conjuncts with zero `sorry`s. -/
theorem CharonStateInterpBody_endAbsFlat_fire
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {TermPost : TerminationInfo → IProp GF}
    {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hres_out : ∀ p ∈ outSyms,
      (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
      ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true))
    (hshr_abs : ∀ ℓ ty_b, .borrowShr ℓ ty_b ∈ A.entries →
      ∀ τ : SymTy,
        (∃ t_loan snap, findLoanShr? Ω ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
          t_loan.read? Ω = some (.loanShr ℓ snap) ∧
          ∃ a_snap, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals snap τ a_snap) ∨
        (∃ gid entry, sc.sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
          entry.symTy.eqUpToRegions τ = true ∧
          sc.ctx.carrier entry.symTy = sc.ctx.carrier τ))
    (hproj_disj : ∀ ℓ_phys : LLBC.Loan,
      0 < absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_phys A.entries →
      (∀ e₁ ∈ wit.ledger.entries, ∀ e₂ ∈ wit.absLedger.entries, e₁.ℓ_phys = ℓ_phys → e₂.ℓ_phys ≠ ℓ_phys) ∧
      (∀ e₁ ∈ wit.absLedger.entries, ∀ e₂ ∈ wit.absLedger.entries, e₁.ℓ_phys = ℓ_phys → e₂.ℓ_phys = ℓ_phys → e₁.ℓ_root = e₂.ℓ_root))
    (hfresh_retired_syms : ∀ p ∈ outSyms,
      (∀ σ₀ e, (Ω.containsSymB σ₀ ∨ σ₀ ∈ wit.complSyms) → wit.Γ_symB.get? σ₀ = some e →
        e.valSym.containsSym p.2.1 = false) ∧
      (∀ e ∈ wit.ledger.entries, e.snap.containsSym p.2.1 = false)) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (execEndAbsBack sc.ctx aid outSyms projLinks [] env_exec) Ψ -∗
    |={⊤}=> ∃ (env' : SymExecEnv sc.ctx) (wit' : CharonStateWit sc γt Ω' env'),
      NaPool γt (↑unsyncN) ∗
      CharonStateInterpBody sc γt γf fr Ω' env' wit' ∗
      Ψ env' := by
  have hAid : A.id = aid := dagEnd_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := dagEnd_findAbs?_mem hA
  have hcan := (RegionAbs.canEndNow_iff A).mp hcanEnd
  have hnl : ∀ e ∈ A.entries, e.isActiveLoan = false := (RegionAbs.hasNoLoans_iff A).mp hcan.2.1
  obtain ⟨hloc, hstat, han_pres, hnd_sym, hnoB, hcl_es, hno_loc, hno_an, hid_map_rel, habs_rel,
    _, _, _, _, _, _⟩ := reaf_release_spec hrel
  obtain ⟨newAnons, hnd_na, hnone_na, hperm_na, hmem_na, hfilt_mut, hfilt_shr⟩ :=
    reaf_release_borShr_filterMap hrel
  dsimp only [SymState.removeAbs] at hloc hstat han_pres hno_loc hno_an hid_map_rel habs_rel hnone_na hperm_na
  iintro Hbody Hpool Hwp
  iunfold CharonStateInterpBody at Hbody
  icases Hbody with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns⟩, #Hsglob, Hloc, Han, #Hbdp, Hdag, HshrDag, Hled, HabsLed, Hstat, Hcomp, #Hlb, Hret⟩
  have hR'_nd' := reaf_absEntries_mask_nodup_of_stateWF hwf (aid := aid)
  have hproj_key_disj' := reaf_absEntries_proj_key_disj_of_stateWF hwf (aid := aid)
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' :=
    hwf.reorgOne (.endAbsFlat hA huniq hcanEnd hnoWaiter hrel.to_release)
  have hnoInWires : wit.ectx.inWiresOf aid = [] :=
    hAid ▸ hwire.inWiresOf_nil_of_canEnd_parents_nil hA_mem hcan.1 hcan.2.2
  icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF_len, Hdag⟩
  have hF_rem : ∀ B₀ ∈ (Ω.removeAbs aid).abs, B₀.entries.length = (wit.F_abs B₀.id).length :=
    fun B₀ hB₀ => hF_len B₀ (List.mem_filter.mp hB₀).1
  -- Step 1: Fire `InterpAbsDag_endAbsFlat_fire`
  imod (InterpAbsDag_endAbsFlat_fire hA huniq hcanEnd hnoWaiter hrel hnd_sym hnoInWires
      (fun _ => hR'_nd') (fun _ => hproj_key_disj')) $$ Hdag Hpool Hwp with
    ⟨%Γ', %env', %F_abs', %⟨henv_vals, henv_io, henv_uo, hΓ'_other, hid_map, hF'_len, hzip_non, hzip_shr, hzip_act, hnoSym_abs⟩, Hpool', Hdag', HoutSyms, Hψ⟩
  -- Step 2: Split `InterpAbsShrDag` at `aid`, check `shrReqs aid = []`, and transport `HshrDag_rem`
  have hshr_extract :
      InterpAbsShrDag sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.shrReqs wit.F_abs Ω ⊢@{IProp GF}
        ⌜(∀ A ∈ Ω.abs, ∀ p ∈ wit.shrReqs A.id, ∃ snap, .loanShr p.1 snap ∈ A.entries)⌝ ∗
        InterpAbsShrDag sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.shrReqs wit.F_abs Ω := by
    unfold InterpAbsShrDag
    iintro ⟨#%hp, H⟩
    isplitr; · ipureintro; exact hp.2.1
    isplitr; · ipureintro; exact hp
    iexact H
  icases hshr_extract $$ HshrDag with ⟨%hmem_sr, HshrDag⟩
  have hshr_req_nil : wit.shrReqs aid = [] := by
    by_cases heq : wit.shrReqs aid = []
    · exact heq
    · exfalso
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ heq
      obtain ⟨snap, hsn⟩ := hmem_sr A hA_mem p (hAid ▸ hp)
      exact absurd (hnl _ hsn) (by simp [AbsProjEntry.isActiveLoan])
  icases (InterpAbsShrDag_removeAbs hA huniq) $$ HshrDag with ⟨HA_shr, HshrDag_rem⟩
  irevert HA_shr; rw [hshr_req_nil, OwnAbsShrEntry_nil]; iintro HA_shr
  let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id => if id == aid then [] else wit.shrReqs id
  ihave HshrDag_step := InterpAbsShrDag_endAbs_step hid_map hF_rem hF'_len hzip_non hzip_shr hzip_act $$ HshrDag_rem
  -- Step 3: Build `Γ_fin` and extract raw `.borrowMut` payloads from `HoutSyms`
  icases reaf_extract_outSyms_hi sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U Γ'
      outSyms wit.Γ hnd_sym hres_out $$ HoutSyms with
    ⟨%Γ_fin, %⟨hΓ_fin_other, hΓ_fin_out⟩, Hout_hi⟩
  -- Step 4: Extract `A`'s `.projBorrows` pin tokens and `.borrowShr` tokens from `HA_shr`
  let pbSum : LLBC.Loan → Rat := fun ℓ_p => absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p A.entries
  let posLoc : List LLBC.Loan := (wit.ledger.entries.map (·.ℓ_phys)).filter (fun ℓ_p => decide (0 < pbSum ℓ_p))
  let posAbs : List LLBC.Loan := (wit.absLedger.entries.map (·.ℓ_phys)).filter (fun ℓ_p => decide (0 < pbSum ℓ_p))
  have hnd_posLoc : posLoc.Nodup := by
    dsimp only [posLoc]
    have hnd_all : (wit.ledger.entries.map (·.ℓ_phys)).Nodup := by
      have hroot := wit.ledger.nodupRoot
      have hinj_e : ∀ e₁ ∈ wit.ledger.entries, ∀ e₂ ∈ wit.ledger.entries, e₁.ℓ_phys = e₂.ℓ_phys → e₁ = e₂ := by
        intro e₁ he1 e₂ he2 heq
        have hreq : e₁.ℓ_root = e₂.ℓ_root := hinj.rootInj e₁.ℓ_root e₂.ℓ_root
          (Or.inl e₁.hosted) (Or.inl e₂.hosted) (e₁.hL.trans (heq.trans e₂.hL.symm))
        have haux : ∀ xs : List (LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
            Ω wit.F_loc wit.F_anon wit.F_abs wit.complSyms),
            (xs.map (·.ℓ_root)).Nodup → e₁ ∈ xs → e₂ ∈ xs → e₁.ℓ_root = e₂.ℓ_root → e₁ = e₂ := by
          intro xs; induction xs with
          | nil => intro _ h1; cases h1
          | cons x xs ih =>
            intro hr h1 h2 hreq'
            rw [List.map_cons, List.nodup_cons] at hr
            rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
            · rfl
            · exfalso; exact hr.1 (hreq' ▸ List.mem_map_of_mem h2')
            · exfalso; exact hr.1 (hreq'.symm ▸ List.mem_map_of_mem h1')
            · exact ih hr.2 h1' h2' hreq'
        exact haux wit.ledger.entries hroot he1 he2 hreq
      have hnd_gen : ∀ xs : List (LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
          Ω wit.F_loc wit.F_anon wit.F_abs wit.complSyms),
          (∀ e₁ ∈ xs, ∀ e₂ ∈ xs, e₁.ℓ_phys = e₂.ℓ_phys → e₁ = e₂) →
          (xs.map (·.ℓ_root)).Nodup → (xs.map (·.ℓ_phys)).Nodup := by
        intro xs; induction xs with
        | nil => intro _ _; exact .nil
        | cons x xs ih =>
          intro hi hr
          rw [List.map_cons, List.nodup_cons] at hr ⊢
          refine ⟨fun hm => ?_, ih (fun a ha b hb => hi a (.tail _ ha) b (.tail _ hb)) hr.2⟩
          rw [List.mem_map] at hm; rcases hm with ⟨y, hy, heq⟩
          have hxy := hi x (.head _) y (.tail _ hy) heq.symm
          subst hxy; exact hr.1 (List.mem_map_of_mem hy)
      exact hnd_gen wit.ledger.entries hinj_e hroot
    exact hnd_all.filter _
  have hnd_posAbs : posAbs.Nodup := by
    dsimp only [posAbs]
    have hnd_r := wit.absLedger.nodupRoot
    have hinj_e : ∀ e₁ ∈ wit.absLedger.entries, ∀ e₂ ∈ wit.absLedger.entries,
        0 < pbSum e₁.ℓ_phys → 0 < pbSum e₂.ℓ_phys → e₁.ℓ_phys = e₂.ℓ_phys → e₁ = e₂ := by
      intro e₁ he1 e₂ he2 hp1 _ heq
      have hreq := (hproj_disj e₁.ℓ_phys hp1).2 e₁ he1 e₂ he2 rfl heq.symm
      have haux_eq : ∀ xs : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt
          Ω wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms),
          (xs.map (·.ℓ_root)).Nodup → e₁ ∈ xs → e₂ ∈ xs → e₁.ℓ_root = e₂.ℓ_root → e₁ = e₂ := by
        intro xs; induction xs with
        | nil => intro _ h1; cases h1
        | cons x xs ih =>
          intro hr h1 h2 hreq'
          rw [List.map_cons, List.nodup_cons] at hr
          rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
          · rfl
          · exfalso; exact hr.1 (hreq' ▸ List.mem_map_of_mem h2')
          · exfalso; exact hr.1 (hreq'.symm ▸ List.mem_map_of_mem h1')
          · exact ih hr.2 h1' h2' hreq'
      exact haux_eq wit.absLedger.entries hnd_r he1 he2 hreq
    have haux : ∀ xs : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt
        Ω wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms),
        (xs.map (·.ℓ_root)).Nodup →
        (∀ e₁ ∈ xs, ∀ e₂ ∈ xs, 0 < pbSum e₁.ℓ_phys → 0 < pbSum e₂.ℓ_phys → e₁.ℓ_phys = e₂.ℓ_phys → e₁ = e₂) →
        ((xs.map (·.ℓ_phys)).filter (fun ℓ_p => decide (0 < pbSum ℓ_p))).Nodup := by
      intro xs; induction xs with
      | nil => intro _ _; exact .nil
      | cons x xs ih =>
        intro hr hi
        rw [List.map_cons, List.nodup_cons] at hr
        simp only [List.map_cons, reaf_pos_filter_cons]
        have iht := ih hr.2 fun a ha b hb => hi a (.tail _ ha) b (.tail _ hb)
        split
        · rename_i hpos
          rw [List.nodup_cons]; refine ⟨fun hm => ?_, iht⟩
          rw [List.mem_filter, List.mem_map] at hm
          rcases hm with ⟨⟨y, hy, heq⟩, hp⟩
          have hxy := hi x (.head _) y (.tail _ hy) hpos (of_decide_eq_true (heq ▸ hp)) heq.symm
          subst hxy; exact hr.1 (List.mem_map_of_mem hy)
        · exact iht
    exact haux wit.absLedger.entries hnd_r hinj_e
  have hdisj_pos : ∀ ℓ₁ ∈ posLoc, ∀ ℓ₂ ∈ posAbs, ℓ₁ ≠ ℓ₂ := fun ℓ₁ h1 ℓ₂ h2 heq_l => by
    subst heq_l
    simp only [posLoc, posAbs, List.mem_filter, List.mem_map] at h1 h2
    rcases h1 with ⟨⟨e₁, he1, rfl⟩, hp⟩
    rcases h2 with ⟨⟨e₂, he2, heq⟩, _⟩
    exact (hproj_disj e₁.ℓ_phys (of_decide_eq_true hp)).1 e₁ he1 e₂ he2 rfl heq
  have hnd_pos : (posLoc ++ posAbs).Nodup := List.nodup_append.mpr ⟨hnd_posLoc, hnd_posAbs, hdisj_pos⟩
  icases reaf_absEntries_sums_A_flat sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
      A.entries (wit.F_abs aid) hnl hcl_es $$ HA_shr with ⟨%hA_sums, HA_shr'⟩
  icases reaf_absProjBorrows_extract_optPinToks sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
      (posLoc ++ posAbs) hnd_pos A.entries (wit.F_abs aid) $$ HA_shr' with ⟨Hpins_all, HborShrs⟩
  -- Step 5: Upgrade `InterpAbsEntryF` on `.borrowShr` from `wit.Γ` to `Γ_fin` (`InterpAbsEntryF` at `.borrowShr` does not depend on `Γ`),
  -- finalize `.borrowMut` tokens with `Γ_fin`, allocate `newAnons` into `OwnAnonSlots`!
  have hA_len : A.entries.length = (wit.F_abs aid).length := hAid ▸ hF_len A hA_mem
  have hborShr_congr :
      ([∗list] p ∈ (A.entries.zip (wit.F_abs aid)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
          InterpAbsEntryF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt p.1 p.2) ⊢@{IProp GF}
      ([∗list] p ∈ (A.entries.zip (wit.F_abs aid)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
          InterpAbsEntryF sc.env wit.L Γ_fin wit.Γ_symB wit.S γt p.1 p.2) := by
    apply BigSepL.bigSepL_mono
    intro _ ⟨e, f⟩ hm
    have hmf := (List.mem_filter.mp (List.mem_of_getElem? hm)).2
    cases e <;> simp at hmf ⊢
    exact .rfl
  ihave HborShrs' := hborShr_congr $$ HborShrs
  ihave Hout_vals := reaf_finalize_outSyms_ownVal sc.env wit.L Γ_fin wit.Γ_symB wit.S γt wit.U outSyms hres_out $$ Hout_hi
  have hzip_sp : ∀ p ∈ (A.entries.zip (wit.F_abs aid)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
      ∃ ℓ ty, p.1 = .borrowShr ℓ ty := fun ⟨e, f⟩ hp => by
    have hm := (List.mem_filter.mp hp).2
    cases e <;> simp at hm
    exact ⟨_, _, rfl⟩
  have hzip_fm :
      newAnons.filterMap (fun p => match p.2 with | .borShr ℓ ty => some (ℓ, ty) | .borMut _ _ _ => none) =
      ((A.entries.zip (wit.F_abs aid)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false)).filterMap
        (fun p => match p.1 with | .borrowShr ℓ ty => some (ℓ, ty) | _ => none) := by
    refine hfilt_shr.trans ?_
    have aux : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac), es.length = fs.length →
        es.filterMap (fun e => match e with | .borrowShr ℓ ty => some (ℓ, ty) | _ => none) =
        ((es.zip fs).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false)).filterMap
          (fun p => match p.1 with | .borrowShr ℓ ty => some (ℓ, ty) | _ => none) := fun es => by
      induction es with
      | nil => intro fs _; simp
      | cons e es ih =>
        intro fs hl
        cases fs with
        | nil => simp at hl
        | cons f fs =>
          simp only [List.length_cons, Nat.succ.injEq] at hl
          cases e <;> simp [List.zip_cons_cons, ih fs hl]
    exact aux A.entries (wit.F_abs aid) hA_len
  icases reaf_newAnons_interp_and_sums_aux newAnons _ outSyms hnd_na hzip_sp hfilt_mut hzip_fm
      $$ HborShrs' Hout_vals with ⟨%F_na, %llbc_na, %⟨hna_shr_sum, hna_zero⟩, Hna_vals⟩
  -- Step 6: Transport `Han`, `Hloc`, `Hdag'`, `HshrDag_step` from `wit.Γ` to `Γ_fin`
  have hsymB_orig : ∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ := fun σ h => by
    rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hc⟩
    · exact Or.inl ⟨x, v, by rwa [SymState.getLocal?, ← hloc], hv⟩
    · rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
      · rw [List.mem_map] at hna; rcases hna with ⟨⟨u₀, k₀⟩, _, heq⟩; cases heq
        cases k₀ <;> simp [ReafAnonKind.val, SymVal.containsSymB] at hv
      · exact Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold, hv⟩)
    · obtain ⟨B₀, hB₀, _, _, _, _, hsub, _⟩ := habs_rel B hB
      rw [RegionAbs.containsSymB, List.any_eq_true] at hc
      rcases hc with ⟨e, he, hce⟩
      exact Or.inr (Or.inr ⟨B₀, (List.mem_filter.mp hB₀).1, List.any_eq_true.mpr ⟨e, hsub e he, hce⟩⟩)
  have hΓ_loc : ∀ x s, Ω.getLocal? x = some s → ∀ σ, s.containsSym σ = true → wit.Γ.get? σ = Γ_fin.get? σ :=
    fun x s hx σ hs => (hΓ_fin_other σ fun p hp heq => by
      subst heq
      cases s with
      | dead _ => simp [LocalSlot.containsSym] at hs
      | live v => exact hno_loc p hp ⟨x, v, hx, by simpa [LocalSlot.containsSym] using hs⟩).symm
  have hΓ_symB_loc : ∀ x v, Ω.getLocal? x = some (.live v) →
      ∀ σ e, v.containsSymB σ = true → wit.Γ_symB.get? σ = some e →
      ∀ σ', e.valSym.containsSym σ' = true → wit.Γ.get? σ' = Γ_fin.get? σ' :=
    fun x v hx σ e hv hget σ' hcs => (hΓ_fin_other σ' fun p hp heq => by
      subst heq; exact absurd ((hfresh_retired_syms p hp).1 σ e (Or.inl (Or.inl ⟨x, v, hx, hv⟩)) hget)
        (by rw [hcs]; simp)).symm
  have hΓ_an : ∀ u v, Ω.getAnon? u = some v → ∀ σ, v.containsSym σ = true → wit.Γ.get? σ = Γ_fin.get? σ :=
    fun u v hu σ hs => (hΓ_fin_other σ fun p hp heq => by
      subst heq; exact hno_an p hp ⟨u, v, hu, hs⟩).symm
  have hΓ_symB_an : ∀ u v, Ω.getAnon? u = some v →
      ∀ σ e, v.containsSymB σ = true → wit.Γ_symB.get? σ = some e →
      ∀ σ', e.valSym.containsSym σ' = true → wit.Γ.get? σ' = Γ_fin.get? σ' :=
    fun u v hu σ e hv hget σ' hcs => (hΓ_fin_other σ' fun p hp heq => by
      subst heq; exact absurd ((hfresh_retired_syms p hp).1 σ e (Or.inl (Or.inr (Or.inl ⟨u, v, hu, hv⟩))) hget)
        (by rw [hcs]; simp)).symm
  ihave Han_Γ := (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon Ω (fun _ _ => rfl)
    (fun _ _ _ _ _ => rfl) hΓ_an (fun _ _ _ _ _ => rfl)
    (fun u v hu σ e hs hget => ⟨fun _ _ => rfl, hΓ_symB_an u v hu σ e hs hget, fun _ _ => rfl⟩)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1 $$ Han
  icases reaf_alloc_newAnons_ownAnonSlots sc.env wit.L Γ_fin wit.Γ_symB wit.S γt F_na llbc_na
      newAnons Ω Ω' wit.anonTy? wit.F_anon wit.llbcAnon hnd_na hnone_na hloc hstat hperm_na
      $$ Hna_vals Han_Γ with ⟨%anonTy'?, %F_anon', %llbcAnon', %⟨hna_none, hna_old, hna_new⟩, Han'⟩
  -- Step 7: Establish exact `Rat` conservation across `Ω` and `Ω'`, plus `RootShrShadowed` preservation
  have hcons_gen : ∀ (owns₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ₀ : LLBC.Loan),
      stateShrFracSumPhys owns₀ sc.env.krate Ω' wit.Γ_symB L₀ wit.F_loc F_anon' F_abs' ℓ₀ wit.complSyms +
        absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ₀ A.entries =
      stateShrFracSumPhys owns₀ sc.env.krate Ω wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ₀ wit.complSyms := by
    intro owns₀ L₀ ℓ₀
    have hperm_abs : Ω.abs.Perm (A :: (Ω.removeAbs aid).abs) := cntPerm_cons_removeAbs_of_findAbs? hA huniq
    have hloc_eq :
        (Ω'.locals.toList.map fun ⟨x, s⟩ =>
          match s with
          | .dead _ => (0 : Rat)
          | .live v => valShrFracSum owns₀ L₀ (wit.F_loc x) ℓ₀ v +
              valSymBShrFracSum owns₀ wit.Γ_symB L₀ ℓ₀ v).sum =
        (Ω.locals.toList.map fun ⟨x, s⟩ =>
          match s with
          | .dead _ => (0 : Rat)
          | .live v => valShrFracSum owns₀ L₀ (wit.F_loc x) ℓ₀ v +
              valSymBShrFracSum owns₀ wit.Γ_symB L₀ ℓ₀ v).sum := by
      rw [hloc]
    have han_eq :
        (Ω'.anons.toList.map fun ⟨u, v⟩ =>
          valShrFracSum owns₀ L₀ (F_anon' u) ℓ₀ v +
            valSymBShrFracSum owns₀ wit.Γ_symB L₀ ℓ₀ v).sum =
        (Ω.anons.toList.map fun ⟨u, v⟩ =>
          valShrFracSum owns₀ L₀ (wit.F_anon u) ℓ₀ v +
            valSymBShrFracSum owns₀ wit.Γ_symB L₀ ℓ₀ v).sum +
        absEntriesShrFracSum owns₀ L₀ A.entries (wit.F_abs aid) ℓ₀ := by
      have hp := reaf_perm_sum_eq (fun ⟨u, v⟩ =>
        valShrFracSum owns₀ L₀ (F_anon' u) ℓ₀ v +
          valSymBShrFracSum owns₀ wit.Γ_symB L₀ ℓ₀ v) hperm_na
      have hna_sum :
          (newAnons.map fun p =>
            valShrFracSum owns₀ L₀ (F_anon' p.1) ℓ₀ p.2.val +
              valSymBShrFracSum owns₀ wit.Γ_symB L₀ ℓ₀ p.2.val).sum =
          absEntriesShrFracSum owns₀ L₀ A.entries (wit.F_abs aid) ℓ₀ := by
        have h1 : (newAnons.map fun p =>
            valShrFracSum owns₀ L₀ (F_anon' p.1) ℓ₀ p.2.val +
              valSymBShrFracSum owns₀ wit.Γ_symB L₀ ℓ₀ p.2.val).sum =
            (newAnons.map fun p => valShrFracSum owns₀ L₀ (F_na p.1) ℓ₀ p.2.val).sum +
              (newAnons.map fun p => valSymBShrFracSum owns₀ wit.Γ_symB L₀ ℓ₀ p.2.val).sum := by
          have haux : ∀ (xs : List (LLBC.Unnamed × ReafAnonKind)),
              (∀ p ∈ xs, F_anon' p.1 = F_na p.1) →
              (xs.map fun p =>
                valShrFracSum owns₀ L₀ (F_anon' p.1) ℓ₀ p.2.val +
                  valSymBShrFracSum owns₀ wit.Γ_symB L₀ ℓ₀ p.2.val).sum =
              (xs.map fun p => valShrFracSum owns₀ L₀ (F_na p.1) ℓ₀ p.2.val).sum +
                (xs.map fun p => valSymBShrFracSum owns₀ wit.Γ_symB L₀ ℓ₀ p.2.val).sum := by
            intro xs hxs; induction xs with
            | nil => simp [Rat.add_zero]
            | cons q qs ih =>
              simp only [List.map_cons, List.sum_cons, hxs q (.head _), ih fun x hx => hxs x (.tail _ hx)]
              grind
          exact haux newAnons fun p hp => (hna_new p hp).2.1
        rw [h1, (hna_zero owns₀ L₀ ℓ₀).1, Rat.add_zero, hna_shr_sum owns₀ L₀ ℓ₀, (hA_sums owns₀ L₀ ℓ₀).2.2]
        rfl
      have hold_sum :
          (Ω.anons.toList.map fun ⟨u, v⟩ =>
            valShrFracSum owns₀ L₀ (F_anon' u) ℓ₀ v +
              valSymBShrFracSum owns₀ wit.Γ_symB L₀ ℓ₀ v).sum =
          (Ω.anons.toList.map fun ⟨u, v⟩ =>
            valShrFracSum owns₀ L₀ (wit.F_anon u) ℓ₀ v +
              valSymBShrFracSum owns₀ wit.Γ_symB L₀ ℓ₀ v).sum :=
        reaf_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => by
          have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
          dsimp only; rw [(hna_old u v hu).2.1]
      rw [hp, List.map_append, List.sum_append, List.map_map]
      dsimp only [Function.comp_def]
      rw [hna_sum, hold_sum, Rat.add_comm]
    have habs_eq :
        (Ω'.abs.map fun B =>
          absEntriesShrFracSum owns₀ L₀ B.entries (F_abs' B.id) ℓ₀ +
            absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ₀ B.entries +
            absEntriesSymBShrFracSum owns₀ wit.Γ_symB L₀ B.entries (F_abs' B.id) ℓ₀).sum +
        (absEntriesShrFracSum owns₀ L₀ A.entries (wit.F_abs aid) ℓ₀ +
          absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ₀ A.entries) =
        (Ω.abs.map fun B =>
          absEntriesShrFracSum owns₀ L₀ B.entries (wit.F_abs B.id) ℓ₀ +
            absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ₀ B.entries +
            absEntriesSymBShrFracSum owns₀ wit.Γ_symB L₀ B.entries (wit.F_abs B.id) ℓ₀).sum := by
      let g' : RegionAbs → Rat := fun B =>
        absEntriesShrFracSum owns₀ L₀ B.entries (F_abs' B.id) ℓ₀ +
          absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ₀ B.entries +
          absEntriesSymBShrFracSum owns₀ wit.Γ_symB L₀ B.entries (F_abs' B.id) ℓ₀
      let g : RegionAbs → Rat := fun B =>
        absEntriesShrFracSum owns₀ L₀ B.entries (wit.F_abs B.id) ℓ₀ +
          absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ₀ B.entries +
          absEntriesSymBShrFracSum owns₀ wit.Γ_symB L₀ B.entries (wit.F_abs B.id) ℓ₀
      have hrem_sum : (Ω'.abs.map g').sum = ((Ω.removeAbs aid).abs.map g).sum := by
        have haux : ∀ (xs ys : List RegionAbs),
            xs.map RegionAbs.id = ys.map RegionAbs.id →
            (∀ B ∈ xs, B ∈ Ω'.abs) → (∀ B₀ ∈ ys, B₀ ∈ (Ω.removeAbs aid).abs) →
            (xs.map g').sum = (ys.map g).sum := by
          intro xs; induction xs with
          | nil => intro ys h; cases ys <;> simp at h ⊢
          | cons B Bs ih =>
            intro ys h hxs hys
            cases ys with | nil => simp at h | cons B₀ B₀s =>
              simp only [List.map_cons, List.cons.injEq, List.sum_cons] at h ⊢
              have hB := hxs B (.head _); have hB₀ := hys B₀ (.head _)
              have he := reaf_abs_sums_eq_of_zip_filter owns₀ sc.env.krate wit.Γ_symB L₀ ℓ₀
                (hF'_len B hB) (hF_rem B₀ hB₀) (hzip_non B hB B₀ hB₀ h.1) (hzip_shr B hB B₀ hB₀ h.1)
              have hg : g' B = g B₀ := by dsimp only [g', g]; rw [he.1, he.2.1, he.2.2.1]
              rw [hg, ih B₀s h.2 (fun X hX => hxs X (.tail _ hX)) (fun X hX => hys X (.tail _ hX))]
        exact haux Ω'.abs (Ω.removeAbs aid).abs hid_map (fun _ h => h) (fun _ h => h)
      have hperm_sum := reaf_perm_sum_eq g hperm_abs
      simp only [List.map_cons, List.sum_cons] at hperm_sum
      have hgA : g A = absEntriesShrFracSum owns₀ L₀ A.entries (wit.F_abs aid) ℓ₀ +
          absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ₀ A.entries := by
        dsimp only [g]; rw [hAid, (hA_sums owns₀ L₀ ℓ₀).1, Rat.add_zero]
      rw [hrem_sum, hperm_sum, hgA]; grind
    unfold stateShrFracSumPhys; rw [hloc, han_eq]; grind
  have hcons_all : ∀ ℓ_phys,
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω' wit.Γ_symB wit.L wit.F_loc F_anon' F_abs' ℓ_phys wit.complSyms +
        pbSum ℓ_phys =
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms :=
    fun ℓ_phys => hcons_gen wit.S.ownsSnapFn wit.L ℓ_phys
  have hres_gen : ∀ (owns₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ₀ : LLBC.Loan),
      stateResOnlyFracSum owns₀ Ω' L₀ wit.F_loc F_anon' F_abs' ℓ₀ =
      stateResOnlyFracSum owns₀ Ω L₀ wit.F_loc wit.F_anon wit.F_abs ℓ₀ := by
    intro owns₀ L₀ ℓ₀
    have hperm_abs : Ω.abs.Perm (A :: (Ω.removeAbs aid).abs) := cntPerm_cons_removeAbs_of_findAbs? hA huniq
    have hloc_eq :
        (Ω'.locals.toList.map fun ⟨x, s⟩ =>
          match s with
          | .dead _ => (0 : Rat)
          | .live v => valResFracSum owns₀ L₀ (wit.F_loc x) ℓ₀ v).sum =
        (Ω.locals.toList.map fun ⟨x, s⟩ =>
          match s with
          | .dead _ => (0 : Rat)
          | .live v => valResFracSum owns₀ L₀ (wit.F_loc x) ℓ₀ v).sum := by rw [hloc]
    have han_eq :
        (Ω'.anons.toList.map fun ⟨u, v⟩ => valResFracSum owns₀ L₀ (F_anon' u) ℓ₀ v).sum =
        (Ω.anons.toList.map fun ⟨u, v⟩ => valResFracSum owns₀ L₀ (wit.F_anon u) ℓ₀ v).sum := by
      have hp := reaf_perm_sum_eq (fun ⟨u, v⟩ => valResFracSum owns₀ L₀ (F_anon' u) ℓ₀ v) hperm_na
      have hna0 : (newAnons.map fun p => valResFracSum owns₀ L₀ (F_anon' p.1) ℓ₀ p.2.val).sum = 0 := by
        have h1 : (newAnons.map fun p => valResFracSum owns₀ L₀ (F_anon' p.1) ℓ₀ p.2.val).sum =
            (newAnons.map fun p => valResFracSum owns₀ L₀ (F_na p.1) ℓ₀ p.2.val).sum :=
          reaf_rat_sum_eq newAnons _ _ fun q hq => by rw [(hna_new q hq).2.1]
        rw [h1, (hna_zero owns₀ L₀ ℓ₀).2]
      have hold : (Ω.anons.toList.map fun ⟨u, v⟩ => valResFracSum owns₀ L₀ (F_anon' u) ℓ₀ v).sum =
          (Ω.anons.toList.map fun ⟨u, v⟩ => valResFracSum owns₀ L₀ (wit.F_anon u) ℓ₀ v).sum :=
        reaf_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => by
          have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
          dsimp only; rw [(hna_old u v hu).2.1]
      rw [hp, List.map_append, List.sum_append, List.map_map]
      dsimp only [Function.comp_def]
      rw [hna0, hold, Rat.zero_add]
    have habs_eq :
        (Ω'.abs.map fun B => absEntriesResFracSum owns₀ L₀ B.entries (F_abs' B.id) ℓ₀).sum =
        (Ω.abs.map fun B => absEntriesResFracSum owns₀ L₀ B.entries (wit.F_abs B.id) ℓ₀).sum := by
      have hrem_sum :
          (Ω'.abs.map fun B => absEntriesResFracSum owns₀ L₀ B.entries (F_abs' B.id) ℓ₀).sum =
          ((Ω.removeAbs aid).abs.map fun B => absEntriesResFracSum owns₀ L₀ B.entries (wit.F_abs B.id) ℓ₀).sum := by
        have haux : ∀ (xs ys : List RegionAbs),
            xs.map RegionAbs.id = ys.map RegionAbs.id →
            (∀ B ∈ xs, B ∈ Ω'.abs) → (∀ B₀ ∈ ys, B₀ ∈ (Ω.removeAbs aid).abs) →
            (xs.map fun B => absEntriesResFracSum owns₀ L₀ B.entries (F_abs' B.id) ℓ₀).sum =
            (ys.map fun B => absEntriesResFracSum owns₀ L₀ B.entries (wit.F_abs B.id) ℓ₀).sum := by
          intro xs; induction xs with
          | nil => intro ys h; cases ys <;> simp at h ⊢
          | cons B Bs ih =>
            intro ys h hxs hys
            cases ys with | nil => simp at h | cons B₀ B₀s =>
              simp only [List.map_cons, List.cons.injEq, List.sum_cons] at h ⊢
              have hB := hxs B (.head _); have hB₀ := hys B₀ (.head _)
              have he := reaf_abs_sums_eq_of_zip_filter owns₀ sc.env.krate wit.Γ_symB L₀ ℓ₀
                (hF'_len B hB) (hF_rem B₀ hB₀) (hzip_non B hB B₀ hB₀ h.1) (hzip_shr B hB B₀ hB₀ h.1)
              rw [he.2.2.2, ih B₀s h.2 (fun X hX => hxs X (.tail _ hX)) (fun X hX => hys X (.tail _ hX))]
        exact haux Ω'.abs (Ω.removeAbs aid).abs hid_map (fun _ h => h) (fun _ h => h)
      have hperm_sum := reaf_perm_sum_eq (fun B => absEntriesResFracSum owns₀ L₀ B.entries (wit.F_abs B.id) ℓ₀) hperm_abs
      simp only [List.map_cons, List.sum_cons] at hperm_sum
      rw [hrem_sum, hperm_sum, hAid, (hA_sums owns₀ L₀ ℓ₀).2.1, Rat.zero_add]
    unfold stateResOnlyFracSum; rw [hloc, han_eq, habs_eq]
  have hshr_mono : ∀ ℓ_r, SymStateContainsBorrowShr Ω ℓ_r → SymStateContainsBorrowShr Ω' ℓ_r := fun ℓ_r h => by
    have hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup :=
      (List.nodup_cons.mp ((cntPerm_cons_removeAbs_of_findAbs? hA huniq).map RegionAbs.id |>.nodup_iff.mp hwf.partialWF.allUniqueAbs)).2
    rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B₀, hB₀, e, he, hm⟩
    · exact Or.inl ⟨x, v, by rwa [SymState.getLocal?, hloc], hv⟩
    · exact Or.inr (Or.inl ⟨u, v, han_pres u v hu, hv⟩)
    · by_cases heq : B₀.id = aid
      · have hEq := hwf.partialWF.abs_eq_of_findAbs? hA hB₀ heq; subst hEq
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
          have hc := aux hm
          rw [hcl.2] at hc; cases hc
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
        | borrowShr ℓ' ty' =>
          exact Or.inr (Or.inr ⟨B, hB, .borrowShr ℓ' ty', (hbs₂ ℓ' ty').mpr he, hm⟩)
        | borrowMut ℓ' v' =>
          exact Or.inr (Or.inr ⟨B, hB, .borrowMut ℓ' v', (hbm₁ ℓ' v').mpr he, hm⟩)
        | loanShr ℓ' sn' =>
          exact Or.inr (Or.inr ⟨B, hB, .loanShr ℓ' sn', (hls₁ ℓ' sn').mpr he, hm⟩)
        | _ => exact False.elim hm
  have hsh_pres : ∀ ℓ_r ℓ_p,
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω' wit.Γ_symB wit.L wit.F_loc F_anon' F_abs' ℓ_r ℓ_p wit.complSyms := by
    intro ℓ_r ℓ_p ⟨⟨hl, ha, hab, hcp⟩, ⟨hal_s, hal_r⟩⟩
    have hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup :=
      (List.nodup_cons.mp ((cntPerm_cons_removeAbs_of_findAbs? hA huniq).map RegionAbs.id |>.nodup_iff.mp hwf.partialWF.allUniqueAbs)).2
    have hpb_nn : ∀ (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_v : LLBC.Loan),
        0 ≤ absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_v A.entries := fun L₀ ℓ_v => by
      unfold absProjBorrowsShrFracSum
      refine reaf_rat_sum_nonneg _ _ fun e _ => ?_
      cases e with
      | projBorrows σ _ R =>
        dsimp only
        cases wit.Γ_symB.get? σ with
        | none => exact Rat.le_refl
        | some _ =>
          exact Rat.add_nonneg (typedValShrFracSum_nonneg sc.env.krate L₀ R ℓ_v _ _ _)
            (symBInnerFracSum_nonneg sc.env.krate L₀ R ℓ_v _)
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
      have he := reaf_abs_sums_eq_of_zip_filter wit.S.ownsSnapFn sc.env.krate wit.Γ_symB wit.L ℓ_p
        (hF'_len B hB) (hF_rem B₀' hB₀') (hzip_non B hB B₀' hB₀' hid'.symm) (hzip_shr B hB B₀' hB₀' hid'.symm)
      rw [he.2.1, he.2.2.1]
      exact (hab B₀' (List.mem_filter.mp hB₀').1).imp id (hshr_mono ℓ_r)
    · rcases hal_s ℓ_v hne hL with h0 | hshr
      · left
        have hc := hcons_gen (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id ℓ_v
        unfold stateShrFracSumSym at h0
        rw [h0] at hc
        have h1 : 0 ≤ stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω' wit.Γ_symB
            wit.F_loc F_anon' F_abs' ℓ_v wit.complSyms :=
          stateShrFracSumSym_nonneg _ _ _ _ _ _ _ _ _
        have h2 := hpb_nn id ℓ_v
        unfold stateShrFracSumSym at h1 ⊢
        grind
      · exact Or.inr (hshr_mono ℓ_r hshr)
    · rw [hres_gen (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id ℓ_v]
      exact hal_r ℓ_v hne hL
  -- Step 8: Deposit `A`'s `.projBorrows` pin tokens into `wit.ledger` and `wit.absLedger`
  have hpb_nn : ∀ ℓ_p, 0 ≤ pbSum ℓ_p := fun ℓ_p => by
    dsimp only [pbSum]; unfold absProjBorrowsShrFracSum
    refine reaf_rat_sum_nonneg _ _ fun e _ => ?_
    cases e with
    | projBorrows σ _ R =>
      dsimp only
      cases wit.Γ_symB.get? σ with
      | none => exact Rat.le_refl
      | some _ =>
        exact Rat.add_nonneg (typedValShrFracSum_nonneg sc.env.krate wit.L R ℓ_p _ _ _)
          (symBInnerFracSum_nonneg sc.env.krate wit.L R ℓ_p _)
    | _ => exact Rat.le_refl
  have hΓ_led : ∀ e ∈ wit.ledger.entries, ∀ σ, e.snap.containsSym σ = true → Γ_fin.get? σ = wit.Γ.get? σ :=
    fun e he σ hcs => hΓ_fin_other σ fun p hp heq => by
      subst heq; exact absurd ((hfresh_retired_syms p hp).2 e he) (by rw [hcs]; simp)
  have hhost_led : ∀ ℓ_r, SymHoleHostedLoanShr Ω ℓ_r → SymHoleHostedLoanShr Ω' ℓ_r := fun ℓ_r ⟨h, sn, hr⟩ => by
    cases h with
    | localHole x C => exact ⟨.localHole x C, sn, by simpa [SymHole.read?, SymState.getLocal?, hloc] using hr⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hr
      cases hu : Ω.getAnon? u with
      | none => rw [hu] at hr; cases hr
      | some v => rw [hu] at hr; exact ⟨.anonHole u C, sn, by simp only [SymHole.read?, han_pres u v hu]; exact hr⟩
  have hhost_led_rev : ∀ ℓ_r, SymHoleHostedLoanShr Ω' ℓ_r → SymHoleHostedLoanShr Ω ℓ_r := fun ℓ_r ⟨h, sn, hr⟩ => by
    cases h with
    | localHole x C => exact ⟨.localHole x C, sn, by simpa [SymHole.read?, SymState.getLocal?, ← hloc] using hr⟩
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
        · exact ⟨.anonHole u C, sn, by simp only [SymHole.read?, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold]; exact hr⟩
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hpins_all with ⟨Hpins_loc, Hpins_abs⟩
  iunfold LocalShrLoanLedger.inv at Hled
  icases reaf_ledger_deposit_list pbSum hpb_nn hcons_all hsh_pres hhost_led wit.ledger.entries hΓ_led
      $$ Hpins_loc Hled with ⟨%xs_led, %⟨hmr_led, hms_led⟩, Hled'⟩
  let ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L Γ_fin wit.Γ_symB wit.S γt Ω'
      wit.F_loc F_anon' F_abs' wit.complSyms :=
    { entries := xs_led
      nodupRoot := hmr_led ▸ wit.ledger.nodupRoot
      covers := fun ℓ_r hr => by
        obtain ⟨e, he, rfl⟩ := wit.ledger.covers ℓ_r (hhost_led_rev ℓ_r hr)
        have hm : e.ℓ_root ∈ xs_led.map (·.ℓ_root) := hmr_led ▸ List.mem_map_of_mem he
        rw [List.mem_map] at hm; exact hm }
  have hhost_abs : ∀ e_aid ℓ_r, (∃ B₀ ∈ Ω.abs, B₀.id = e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ B₀.entries) →
      ∃ B' ∈ Ω'.abs, B'.id = e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ B'.entries := by
    intro e_aid ℓ_r ⟨B₀, hB₀, hid0, sn, hsn⟩
    have hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup :=
      (List.nodup_cons.mp ((cntPerm_cons_removeAbs_of_findAbs? hA huniq).map RegionAbs.id |>.nodup_iff.mp hwf.partialWF.allUniqueAbs)).2
    have hne : B₀.id ≠ aid := fun he => by
      have hEq := hwf.partialWF.abs_eq_of_findAbs? hA hB₀ he; subst hEq
      exact absurd (hnl _ hsn) (by simp [AbsProjEntry.isActiveLoan])
    have hB₀_rem : B₀ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hB₀, bne_iff_ne.mpr hne⟩
    have hm_id : B₀.id ∈ Ω'.abs.map RegionAbs.id := by rw [hid_map]; exact List.mem_map_of_mem hB₀_rem
    rw [List.mem_map] at hm_id; rcases hm_id with ⟨B', hB', hidB'⟩
    obtain ⟨B₁, hB₁, hid₁, _, _, _, _, _, hls₁, _⟩ := habs_rel B' hB'
    have hB₁_eq : B₁ = B₀ := dagEnd_abs_eq_of_id_eq hnd_rem hB₁ hB₀_rem (hid₁.symm.trans hidB')
    subst hB₁_eq
    exact ⟨B', hB', hidB'.trans hid0, sn, (hls₁ ℓ_r sn).mpr hsn⟩
  have hqt_abs : ∀ e_aid ℓ_r q_tot,
      ((∀ B ∈ Ω.abs, B.id = e_aid → B.canEnd = false → q_tot = some 1) ∧
       (∀ B ∈ Ω.abs, B.id = e_aid → B.canEnd = true → q_tot = shrReqsLookup (wit.shrReqs e_aid) ℓ_r)) →
      (∀ B ∈ Ω'.abs, B.id = e_aid → B.canEnd = false → q_tot = some 1) ∧
      (∀ B ∈ Ω'.abs, B.id = e_aid → B.canEnd = true → q_tot = shrReqsLookup (shrReqs' e_aid) ℓ_r) := by
    intro e_aid ℓ_r q_tot ⟨hf, ht⟩
    refine ⟨fun B hB hid hc => ?_, fun B hB hid hc => ?_⟩
    · obtain ⟨B₀, hB₀, hid₀, _, _, hcan₀, _, _, _, _⟩ := habs_rel B hB
      exact hf B₀ (List.mem_filter.mp hB₀).1 (hid₀.symm.trans hid) (hcan₀ ▸ hc)
    · obtain ⟨B₀, hB₀, hid₀, _, _, hcan₀, _, _, _, _⟩ := habs_rel B hB
      have hne : e_aid ≠ aid := by
        have hb := (List.mem_filter.mp hB₀).2
        simpa [hid₀.symm.trans hid, bne_iff_ne] using hb
      dsimp only [shrReqs']; rw [beq_false_of_ne hne]
      exact ht B₀ (List.mem_filter.mp hB₀).1 (hid₀.symm.trans hid) (hcan₀ ▸ hc)
  iunfold AbsShrLoanLedger.inv at HabsLed
  icases reaf_absLedger_deposit_list pbSum hpb_nn hcons_all hsh_pres hhost_abs hqt_abs wit.absLedger.entries
      $$ Hpins_abs HabsLed with ⟨%xs_abs, %hmr_abs, HabsLed'⟩
  let absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω'
      wit.F_loc F_anon' F_abs' shrReqs' wit.complSyms :=
    { entries := xs_abs
      nodupRoot := hmr_abs ▸ wit.absLedger.nodupRoot
      covers := fun ℓ_r ⟨B', hB', sn, hsn⟩ => by
        obtain ⟨B₀, hB₀, _, _, _, _, hsub, _, _, _⟩ := habs_rel B' hB'
        obtain ⟨e, he, rfl⟩ := wit.absLedger.covers ℓ_r ⟨B₀, (List.mem_filter.mp hB₀).1, sn, hsub _ hsn⟩
        have hm : e.ℓ_root ∈ xs_abs.map (·.ℓ_root) := hmr_abs ▸ List.mem_map_of_mem he
        rw [List.mem_map] at hm; exact hm }
  -- Step 9: Transport remaining conjuncts (`Hloc`, `Hdag'`, `HshrDag_step`, `Hbdp`, `statRes`) and repack `wit'`
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      (Ω'.crateStaticView sc.sglob) Γ_fin wit.Γ_symB wit.S wit.L env' :=
    reaf_symEnvCoherence_pres hwf.partialWF hwf'.partialWF hA huniq hnl hrel
      henv_vals hΓ'_other hΓ_fin_other hΓ_fin_out hnoSym_abs
      (fun p hp => (hfresh_retired_syms p hp).1) hshr_abs hcoh
  have hinj' : RootLoanMapInj sc.ext (Ω'.crateStaticView sc.sglob) sc.sglob wit.L :=
    reaf_rootLoanMapInj_pres hrel hinj
  have hwire' : CharonWireCoherent Ω' env'.innerOrigin (wit.ectx.clearAbs aid) := by
    rw [henv_io]; exact reaf_wireCoherent_pres hwf.partialWF hwf'.partialWF hA huniq hnoWaiter hcan.2.2 hrel hwire
  have hpin_all' : AllShrRefLoansPinned Ω' wit.Γ_symB wit.S wit.L (ledger'.entries.map (·.snap)) wit.complSyms := by
    refine ⟨fun x v hx ℓ hlr => hpin_all.1 x v (by rwa [SymState.getLocal?, ← hloc]) ℓ hlr,
      fun u v hu ℓ hlr => ?_, fun B hB e he ℓ hlr => ?_,
      fun σ e hc hg => hpin_all.2.2.2.1 σ e (hc.imp (hsymB_orig σ) id) hg,
      fun sn hsn ℓ hlr => hpin_all.2.2.2.2 sn (hms_led ▸ hsn) ℓ hlr⟩
    · rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
      · rw [List.mem_map] at hna; rcases hna with ⟨⟨u₀, k₀⟩, hq, heq⟩; cases heq
        have hm := hmem_na (u₀, k₀) hq
        cases hk : k₀ with
        | borMut ℓ₀ σ₀ ty₀ =>
          rw [hk] at hlr; simp only [ReafAnonKind.val, SymVal.containsLoanShr, SymVal.containsBorrowShrRes] at hlr
          rcases hlr with h1 | h1 <;> cases h1
        | borShr ℓ₀ ty₀ =>
          rw [hk] at hlr hm; simp only [ReafAnonKind.val, SymVal.containsLoanShr, SymVal.containsBorrowShrRes, beq_iff_eq] at hlr
          rcases hlr with h1 | rfl
          · cases h1
          · exact hpin_all.2.2.1 A hA_mem (.borrowShr ℓ ty₀) hm ℓ (Or.inr (by simp [AbsProjEntry.containsBorrowShrRes]))
      · exact hpin_all.2.1 u v ((Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold) ℓ hlr
    · obtain ⟨B₀, hB₀, _, _, _, _, hsub, _⟩ := habs_rel B hB
      exact hpin_all.2.2.1 B₀ (List.mem_filter.mp hB₀).1 e (hsub e he) ℓ hlr
  have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω' :=
    reaf_unsizeReadyInv_pres hA_mem hrel huns
  ihave Hloc_Γ := (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount
    sc.dropRoot? wit.llbcLoc Ω (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) hΓ_loc
    (fun _ _ _ _ _ => rfl)
    (fun x v hx σ e hv hget => ⟨fun _ _ => rfl, hΓ_symB_loc x v hx σ e hv hget, fun _ _ => rfl⟩)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1 $$ Hloc
  have hHloc_eq : OwnLocalSlots sc.env wit.L Γ_fin wit.Γ_symB wit.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω =
      OwnLocalSlots sc.env wit.L Γ_fin wit.Γ_symB wit.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω' := by
    unfold OwnLocalSlots; rw [hloc]
  irevert Hloc_Γ; rw [hHloc_eq]; iintro Hloc_Γ
  ihave Hbdp' := reaf_boxDerefPtrCoherence_pres sc.env fr sc.localPty? hloc hperm_na
    (fun u v hu => (hna_old u v hu).2.2) $$ Hbdp
  iunfold InterpAbsDag at Hdag'
  icases Hdag' with ⟨%hdag'_pure, Hdag_list⟩
  have hdag_repack : ([∗list] B ∈ Ω'.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs
        wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U (wit.ectx.clearAbs aid) env' wit.edges B (F_abs' B.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ_fin wit.Γ_symB wit.S γt
        wit.slotRes wit.U (wit.ectx.clearAbs aid) wit.edges F_abs' Ω' env' := by
    iintro Hl
    iapply (InterpAbsDag_congr_ctx wit.Γ Γ_fin wit.Γ_symB wit.Γ_symB wit.S wit.S (fun _ _ => rfl) hdag'_pure.2.2.2.2.2.1)
    unfold InterpAbsDag
    isplitr [Hl]
    · ipureintro; exact hdag'_pure
    · iexact Hl
  ihave Hdag'' := hdag_repack $$ Hdag_list
  have hΓ_abs : ∀ B ∈ Ω'.abs, ∀ e ∈ B.entries, ∀ σ, e.containsSym σ = true → wit.Γ.get? σ = Γ_fin.get? σ :=
    fun B hB e he σ hs => (hΓ_fin_other σ fun p hp heq => by
      subst heq; exact absurd (hnoSym_abs B hB e he p hp) (by rw [hs]; simp)).symm
  have hSymB_ext_abs : ∀ B ∈ Ω'.abs, ∀ e ∈ B.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      wit.Γ_symB.get? σ = some entry →
      (∀ ℓ, entry.valSym.containsLoan ℓ = true → wit.L ℓ = wit.L ℓ) ∧
      (∀ σ', entry.valSym.containsSym σ' = true → wit.Γ.get? σ' = Γ_fin.get? σ') ∧
      (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true) →
        wit.S.get? (wit.L ℓ) = wit.S.get? (wit.L ℓ)) := by
    intro B hB e he σ entry hcs hget
    refine ⟨fun _ _ => rfl, fun σ' hcs' => (hΓ_fin_other σ' fun p hp heq => by
      subst heq
      have hce : e.containsSymB σ = true := by
        cases e <;> simp only [ovsAbsEntryContainsSymB] at hcs <;> try contradiction
        all_goals simpa [AbsProjEntry.containsSymB] using hcs
      have hσΩ : Ω.containsSymB σ := hsymB_orig σ (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, hce⟩⟩))
      exact absurd ((hfresh_retired_syms p hp).1 σ entry (Or.inl hσΩ) hget) (by rw [hcs']; simp)).symm,
      fun _ _ => rfl⟩
  ihave HshrDag' := (InterpAbsShrDag_congr_ctx wit.Γ Γ_fin wit.Γ_symB wit.Γ_symB wit.S wit.S
    (fun _ _ => rfl) hΓ_abs (fun _ _ _ _ _ _ => rfl) hSymB_ext_abs
    (fun _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    (fun _ _ _ _ _ _ => rfl)).1 $$ HshrDag_step
  have hst_cv : (Ω'.crateStaticView sc.sglob).staticLoans = (Ω.crateStaticView sc.sglob).staticLoans := by
    dsimp only [SymState.crateStaticView]; rw [hstat]
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglob) :=
    { entries := wit.statRes.entries
      nodupLoans := wit.statRes.nodupLoans
      staticL := wit.statRes.staticL
      covers := fun ℓ symTy hs => wit.statRes.covers ℓ symTy
        (by simpa [SymState.getStaticLoan?, hst_cv] using hs) }
  let wit' : CharonStateWit sc γt Ω' env' :=
    { wit with
      Γ := Γ_fin, anonTy? := anonTy'?, F_anon := F_anon', F_abs := F_abs'
      llbcAnon := llbcAnon', ectx := wit.ectx.clearAbs aid, shrReqs := shrReqs'
      ledger := ledger', absLedger := absLedger', statRes := statRes' }
  imodintro
  iexists env', wit'
  isplitl [Hpool']; · iexact Hpool'
  isplitr [Hψ]
  · unfold CharonStateInterpBody
    isplitr; · ipureintro; exact hwf'
    isplitr; · ipureintro; exact hcoh'
    isplitr; · ipureintro; exact hinj'
    isplitr; · ipureintro; exact ⟨hwire', hpin_all', huns'⟩
    have hstat_eq : wit'.statRes.inv = wit.statRes.inv := rfl
    dsimp only [wit', LocalShrLoanLedger.inv, AbsShrLoanLedger.inv]
    rw [hstat_eq]
    iframe Hsglob Hloc_Γ Han' Hbdp' Hdag'' HshrDag' Hled' HabsLed' Hstat Hcomp Hlb Hret
  · iexact Hψ

/-- Sealed `CharonStateInterp` soundness for flat abstraction ending (`ReorgOneWithEnv.endAbsFlat`). -/
theorem CharonStateInterp_endAbsFlat_fire
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {TermPost : TerminationInfo → IProp GF}
    {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hres_out : ∀ p ∈ outSyms,
      (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
      ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true))
    (hshr_abs : ∀ ℓ ty_b, .borrowShr ℓ ty_b ∈ A.entries →
      ∀ τ : SymTy,
        (∃ t_loan snap, findLoanShr? Ω ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
          t_loan.read? Ω = some (.loanShr ℓ snap) ∧
          ∃ a_snap, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals snap τ a_snap) ∨
        (∃ gid entry, sc.sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
          entry.symTy.eqUpToRegions τ = true ∧
          sc.ctx.carrier entry.symTy = sc.ctx.carrier τ))
    (hwit_extra : ∀ wit : CharonStateWit sc γt Ω env_exec,
      (∀ ℓ_phys : LLBC.Loan,
        0 < absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_phys A.entries →
        (∀ e₁ ∈ wit.ledger.entries, ∀ e₂ ∈ wit.absLedger.entries, e₁.ℓ_phys = ℓ_phys → e₂.ℓ_phys ≠ ℓ_phys) ∧
        (∀ e₁ ∈ wit.absLedger.entries, ∀ e₂ ∈ wit.absLedger.entries, e₁.ℓ_phys = ℓ_phys → e₂.ℓ_phys = ℓ_phys → e₁.ℓ_root = e₂.ℓ_root)) ∧
      (∀ p ∈ outSyms,
        (∀ σ₀ e, (Ω.containsSymB σ₀ ∨ σ₀ ∈ wit.complSyms) → wit.Γ_symB.get? σ₀ = some e →
          e.valSym.containsSym p.2.1 = false) ∧
        (∀ e ∈ wit.ledger.entries, e.snap.containsSym p.2.1 = false))) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (execEndAbsBack sc.ctx aid outSyms projLinks [] env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
      NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr Ω' env' ∗
      Ψ env' := by
  iintro Hcsi
  irevert Hcsi
  iapply (CharonStateInterp_elim fun wit => ?_)
  iintro Hbody Hpool Hwp
  imod (CharonStateInterpBody_endAbsFlat_fire sc γt γf fr Ω Ω' env_exec wit
      hA huniq hcanEnd hnoWaiter hrel hres_out hshr_abs
      (hwit_extra wit).1 (hwit_extra wit).2) $$ Hbody Hpool Hwp with
    ⟨%env', %wit', Hpool', Hbody', Hψ⟩
  imodintro; iexists env'
  isplitl [Hpool']; · iexact Hpool'
  isplitr [Hψ]; · iapply (CharonStateInterp_intro wit'); iexact Hbody'
  · iexact Hψ

end EndAbsFlatFire

/-! ## Section 4: Silent Kernel Sanity Canaries -/

section SilentCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private noncomputable example : @CharonStateInterpBody_endAbsFlat_fire = @CharonStateInterpBody_endAbsFlat_fire := rfl
private noncomputable example : @CharonStateInterp_endAbsFlat_fire = @CharonStateInterp_endAbsFlat_fire := rfl

end SilentCanaries

end Aeneas.IrisWP