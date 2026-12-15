/-
  Phase-2 Aggregate & Repeat Repack Instantiation (`Aeneas.IrisWP.EvalRvalSoundInstAgg`,
  Milestone `M58` Part 2 / Instantiation Bridge).

  Target module path: `Proofs.Aeneas.IrisWP.EvalRvalSoundInstAgg`
  Discharges the aggregate and repeat fields of `CharonRvalStaticWf sc ctx`:
  - `#5` (`ers_inst_pendingEntry_operandTy_resolves`, via `EvalRvalSoundInstAggTypes`)
  - `#6` (`ers_inst_repeatEntry_operandTy_resolves`, via `EvalRvalSoundInstAggTypes`)
  - `#12` (`ers_inst_aggregateTupleLike_repack_p2`)
  - `#16` (`ers_inst_aggregateEnum_repack_p2`)
  - `#17` (`ers_inst_aggregateArray_repack_p2`)
  - `#18` (`ers_inst_repeatArray_repack_p2`)
-/
import Proofs.Aeneas.IrisWP.EvalRvalSoundInstAggCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 3: Pending Materialization & Aggregate/Repeat Repack (`#12`, `#16`, `#17`, `#18`) -/

section AggregateRepack

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

private def PendingEntryMatchProp
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc SemCtx.empty}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (llbcAnon : LLBC.Unnamed → LLBCVal)
    (u : LLBC.Unnamed) (F_u : BorShrFracMap) (e : PendingEntry T) (P_val : IProp GF) : Prop :=
  e.1.hasLoans = false ∧
  (∀ (τ_dst : SymTy) (t_dst : TyApp) (rty_dst : ResolvedTy),
    e.2.1.eqUpToRegions τ_dst = true →
    SymTyAppCompat sc.env τ_dst t_dst →
    TyApp.resolve? T pc ctx.κ t_dst false 64 = .ok rty_dst →
    e.2.2.2 = rty_dst.ty) ∧
  (P_val ⊢@{IProp GF}
    WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang e.2.2.1 e.2.2.2).run) @>
      langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
      {{ fun () => P_val }}) ∧
  (∀ (p_dst : MrPlace) (τ_dst : SymTy) (t_dst : TyApp) (rty_dst : ResolvedTy),
    e.2.1.eqUpToRegions τ_dst = true →
    SymTyAppCompat sc.env τ_dst t_dst →
    TyApp.TraitRefsWf T pc.env.prog t_dst →
    TyAppNoCycleStubs t_dst →
    TyApp.resolve? T pc ctx.κ t_dst false 64 = .ok rty_dst →
    rty_dst.ty = e.2.2.2 →
    rty_dst.pointee.layout.isSized = true →
    (iprop(live_place_pts T pc.env p_dst (.own 1) e.2.2.1 e.2.2.2 ∗ P_val) ⊢@{IProp GF}
      |={⊤}=> ∃ v_llbc' : LLBCVal,
        ⌜v_llbc' ≠ .bot ∧
          v_llbc'.hasOuterLoan = false ∧
          (∀ C bp it, C.extract? e.1 = some (.boxDerefPtr bp it) →
            symValCtxLLBC? C v_llbc' = symValCtxLLBC? C (llbcAnon u)) ∧
          (∀ p_h v_in, v_llbc' = .box p_h v_in →
            (∃ inner_s, e.1 = .box inner_s) ∨
            (∃ σ ty_b, e.1 = .sym σ ty_b) ∨
            (∃ σ ty_b, e.1 = .symB σ ty_b))⌝ ∗
        (evalTyAppPreds ctx.κ t_dst).ownPlace ci.γt p_dst v_llbc' ∗
        OwnValLoanFrac sc.env L Γ Γ_symB S ci.γt F_u e.1 τ_dst v_llbc'))

private theorem ers_inst_pendingRuntimeMatch_extract
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal) :
    ∀ (Ω : SymState) (triples : List (PendingEntry T)),
      PendingRuntimeMatch sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon Ω triples ⊢@{IProp GF}
        ∃ Ps : List (IProp GF),
          ⌜Ps.length = triples.length ∧
            ∀ (k : Nat) (e : PendingEntry T) (u : LLBC.Unnamed) (P_k : IProp GF),
              triples[k]? = some e →
              (pendingSlotIds Ω (triples.map Prod.fst))[k]? = some u →
              Ps[k]? = some P_k →
              PendingEntryMatchProp sc ci TermPost L Γ Γ_symB S llbcAnon u (F_anon u) e P_k⌝ ∗
          ([∗list] e; P ∈ triples; Ps, val_valid T pc.env e.2.2.1 e.2.2.2 ∗ P)
  | Ω, [] => by
    iintro _; iexists []
    isplitr
    · ipureintro; exact ⟨rfl, fun _ _ _ _ h => by simp at h⟩
    · unfold BigSepL2.bigSepL2; itrivial
  | Ω, (v, τ, mv, ty_mr) :: rest => by
    iintro ⟨Hhd, Htl⟩
    unfold PendingRuntimeOne at Hhd
    icases Hhd with ⟨%τ_i, %t_i, %rty_i, %P_0,
      %⟨_, hτ_i, _, hc_i, _, _, hr_i, hty_i, _, _, _, hv_nl, _, _, _, hwp0, hmat0, _⟩, Hvv0, HP0⟩
    icases ers_inst_pendingRuntimeMatch_extract hwf ci TermPost L Γ Γ_symB S
        anonTy? anonApp? F_anon llbcAnon (pushPendingAnon Ω v) rest $$ Htl with
      ⟨%Ps_tl, %⟨hlen_tl, hprop_tl⟩, Htl_list⟩
    iexists (P_0 :: Ps_tl)
    isplitr
    · ipureintro
      refine ⟨by simp [hlen_tl], fun k e u P_k he hu hP => ?_⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at he hu hP
        subst he; subst hu; subst hP
        refine ⟨hv_nl, fun τ_dst t_dst rty_dst heq_d hc_d hr_d => ?_, hwp0,
          fun p_dst τ_dst t_dst rty_dst heq_d hc_d htr_d hnc_d hr_d hty_d hsz_d => ?_⟩
        · have heq_eq := hwf.exprWf.compat_eqUpToRegions (symTy_eqUpToRegions_trans hτ_i heq_d)
            hc_i hc_d hr_i hr_d
          exact hty_i.symm.trans heq_eq.1
        · exact hmat0 p_dst τ_dst t_dst rty_dst (symTy_eqUpToRegions_trans hτ_i heq_d)
            hc_d htr_d hnc_d hr_d hty_d hsz_d
      | succ k' =>
        simp only [List.map_cons, pendingSlotIds, List.getElem?_cons_succ] at he hu hP
        exact hprop_tl k' e u P_k he hu hP
    · iapply (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mpr
      isplitl [Hvv0 HP0]
      · isplitl [Hvv0]; · iexact Hvv0; · iexact HP0
      · iexact Htl_list

private theorem ers_inst_checkTupleFieldsDerefLang_of_pending
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF) :
    ∀ (sfs : List (Offset × _root_.MiniRust.Ty)) (triples : List (PendingEntry T)) (Ps : List (IProp GF)),
      sfs.length = triples.length → triples.length = Ps.length →
      (∀ k f e, sfs[k]? = some f → triples[k]? = some e → f.2 = e.2.2.2) →
      (∀ k e P_k, triples[k]? = some e → Ps[k]? = some P_k →
        P_k ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang e.2.2.1 e.2.2.2).run) @>
          langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => P_k }}) →
      ([∗list] P ∈ Ps, P) ⊢@{IProp GF}
        WPi (embedLangStep ci.tid (pc.env.checkTupleFieldsDerefLang
          (triples.map fun e => e.2.2.1) sfs).run) @>
          langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
          {{ fun () => [∗list] P ∈ Ps, P }}
  | [], [], [], _, _, _, _ => by
    iintro _; iapply (iwp_checkTupleFieldsDerefLang_nil (threadWP pc.env TermPost) NoErrPost ci.tid pc.env); itrivial
  | f :: sfs, e :: triples, P_0 :: Ps, hlen1, hlen2, hty, hwp => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen1 hlen2
    simp only [List.map_cons]
    refine iwp_checkTupleFieldsDerefLang_cons (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
      e.2.2.1 (triples.map fun x => x.2.2.1) f.1 f.2 sfs
      ([∗list] P ∈ (P_0 :: Ps), P) ([∗list] P ∈ (P_0 :: Ps), P) ([∗list] P ∈ (P_0 :: Ps), P) ?_ ?_
    · rw [(BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq]
      iintro ⟨HP0, HPs⟩
      have hfe : f.2 = e.2.2.2 := hty 0 f e rfl rfl
      have hwp0 := hwp 0 e P_0 rfl rfl
      rw [hfe]; ihave Hstep := hwp0 $$ HP0
      iapply wpi_wand $$ Hstep; iintro %u HP0'; cases u; iframe HP0' HPs
    · rw [(BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq]
      iintro ⟨HP0, HPs⟩
      ihave Htl := ers_inst_checkTupleFieldsDerefLang_of_pending ci TermPost sfs triples Ps hlen1 hlen2
        (fun k f' e' hf he => hty (k + 1) f' e' (by simpa using hf) (by simpa using he))
        (fun k e' P' he hP => hwp (k + 1) e' P' (by simpa using he) (by simpa using hP)) $$ HPs
      iapply wpi_wand $$ Htl; iintro %u HPs'; cases u; iframe HP0 HPs'
  | [], _ :: _, _, h, _, _, _ | _ :: _, [], _, h, _, _, _
  | _, [], _ :: _, _, h, _, _ | _, _ :: _, [], _, h, _, _ => by simp at h

private theorem ers_inst_checkArrayValsDerefLang_of_pending
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF) (elemMr : _root_.MiniRust.Ty) :
    ∀ (triples : List (PendingEntry T)) (Ps : List (IProp GF)),
      triples.length = Ps.length →
      (∀ e ∈ triples, e.2.2.2 = elemMr) →
      (∀ k e P_k, triples[k]? = some e → Ps[k]? = some P_k →
        P_k ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang e.2.2.1 e.2.2.2).run) @>
          langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => P_k }}) →
      ([∗list] P ∈ Ps, P) ⊢@{IProp GF}
        WPi (embedLangStep ci.tid (pc.env.checkArrayValsDerefLang elemMr
          (triples.map fun e => e.2.2.1)).run) @>
          langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
          {{ fun () => [∗list] P ∈ Ps, P }}
  | [], [], _, _, _ => by
    iintro _; iapply (iwp_checkArrayValsDerefLang_nil (threadWP pc.env TermPost) NoErrPost ci.tid pc.env); itrivial
  | e :: triples, P_0 :: Ps, hlen, hty, hwp => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.map_cons]
    refine iwp_checkArrayValsDerefLang_cons (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
      elemMr e.2.2.1 (triples.map fun x => x.2.2.1)
      ([∗list] P ∈ (P_0 :: Ps), P) ([∗list] P ∈ (P_0 :: Ps), P) ([∗list] P ∈ (P_0 :: Ps), P) ?_ ?_
    · rw [(BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq]
      iintro ⟨HP0, HPs⟩
      have he_eq : elemMr = e.2.2.2 := (hty e (.head _)).symm
      have hwp0 := hwp 0 e P_0 rfl rfl
      rw [he_eq]; ihave Hstep := hwp0 $$ HP0
      iapply wpi_wand $$ Hstep; iintro %u HP0'; cases u; iframe HP0' HPs
    · rw [(BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq]
      iintro ⟨HP0, HPs⟩
      ihave Htl := ers_inst_checkArrayValsDerefLang_of_pending ci TermPost elemMr triples Ps hlen
        (fun e' he' => hty e' (.tail _ he'))
        (fun k e' P' he hP => hwp (k + 1) e' P' (by simpa using he) (by simpa using hP)) $$ HPs
      iapply wpi_wand $$ Htl; iintro %u HPs'; cases u; iframe HP0 HPs'
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp at h

private theorem ers_inst_materialize_tupleFields_fupd
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (F_agg : BorShrFracMap) (p_root : MrPlace) :
    ∀ (idx : Nat) (fieldApps : List TyApp) (sfs : List (Offset × _root_.MiniRust.Ty))
      (τs_d : List SymTy) (triples : List (PendingEntry T))
      (us : List LLBC.Unnamed) (Ps : List (IProp GF)),
      fieldApps.length = triples.length → sfs.length = triples.length →
      τs_d.length = triples.length → us.length = triples.length → Ps.length = triples.length →
      (∀ k u, us[k]? = some u → F_agg.atIdx (idx + k) = F_anon u) →
      (∀ k f τ_d ti e u P_k,
        sfs[k]? = some f → τs_d[k]? = some τ_d → fieldApps[k]? = some ti →
        triples[k]? = some e → us[k]? = some u → Ps[k]? = some P_k →
        e.2.1.eqUpToRegions τ_d = true ∧
        SymTyAppCompat sc.env τ_d ti ∧
        f.2 = e.2.2.2 ∧
        ∃ rty_i subSz subAl,
          TyApp.TraitRefsWf T pc.env.prog ti ∧ TyAppNoCycleStubs ti ∧
          TyApp.resolve? T pc ctx.κ ti false 64 = .ok rty_i ∧
          rty_i.ty = f.2 ∧ f.2.layout? T = some (LayoutStrategy.Sized subSz subAl) ∧
          rty_i.pointee.layout.isSized = true ∧
          PendingEntryMatchProp sc ci TermPost L Γ Γ_symB S llbcAnon u (F_anon u) e P_k) →
      (iprop(([∗list] f; e ∈ sfs; triples,
          live_place_pts T pc.env (placeOffset p_root f.1) (.own 1) e.2.2.1 e.2.2.2) ∗
        ([∗list] P ∈ Ps, P)) ⊢@{IProp GF}
        |={⊤}=> ∃ vs_llbc : List LLBCVal,
          ⌜vs_llbc.length = triples.length ∧
            (∀ k w_s v_l u C bp it, (triples.map Prod.fst)[k]? = some w_s → vs_llbc[k]? = some v_l →
              us[k]? = some u → C.extract? w_s = some (.boxDerefPtr bp it) →
              symValCtxLLBC? C v_l = symValCtxLLBC? C (llbcAnon u)) ∧
            (∀ v_l ∈ vs_llbc, v_l ≠ .bot ∧ v_l.hasOuterLoan = false)⌝ ∗
          evalOwnPlaceFieldList ctx.κ (evalTyAppPreds ctx.κ) fieldApps p_root sfs ci.γt vs_llbc 64 ∗
          OwnValLoanFracList sc.env L Γ Γ_symB S ci.γt F_agg idx (triples.map Prod.fst) τs_d vs_llbc)
  | idx, [], [], [], [], [], [], _, _, _, _, _, _, _ => by
    iintro _
    imodintro; iexists []
    isplitr
    · ipureintro; exact ⟨rfl, fun _ _ _ _ _ _ _ h => by simp at h, fun _ h => by cases h⟩
    isplitr; · unfold evalOwnPlaceFieldList; itrivial
    · iapply (OwnValLoanFracList_nil_iff sc.env L Γ Γ_symB S ci.γt F_agg idx).mpr; itrivial
  | idx, ti :: fieldApps, f :: sfs, τ_d :: τs_d, e :: triples, u :: us, P_0 :: Ps,
      hl1, hl2, hl3, hl4, hl5, hF, hstep => by
    simp only [List.length_cons, Nat.succ.injEq] at hl1 hl2 hl3 hl4 hl5
    obtain ⟨heq0, hc0, hf_eq0, rty0, sz0, al0, htr0, hnc0, hr0, hty0, _, hsz0, hmat0⟩ :=
      hstep 0 f τ_d ti e u P_0 rfl rfl rfl rfl rfl rfl
    rw [(BigSepL2.bigSepL2_cons (PROP := IProp GF)).to_eq, (BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq]
    iintro ⟨⟨Hpts0, Hpts_tl⟩, ⟨HP0, HPs_tl⟩⟩
    have hty_eq0 : rty0.ty = e.2.2.2 := hty0.trans hf_eq0
    imod (hmat0.2.2.2 (placeOffset p_root f.1) τ_d ti rty0 heq0 hc0 htr0 hnc0 hr0 hty_eq0 hsz0) $$ [Hpts0 HP0] with
      ⟨%v0, %⟨hv0_nb, hv0_no, hv0_bdp, _⟩, Hown0, Hov0⟩
    · iframe Hpts0 HP0
    have htl_fupd := ers_inst_materialize_tupleFields_fupd ci TermPost L Γ Γ_symB S F_anon llbcAnon F_agg p_root
      (idx + 1) fieldApps sfs τs_d triples us Ps hl1 hl2 hl3 hl4 hl5
      (fun k u' hu' => by
        have h0 := hF (k + 1) u' (by simpa using hu')
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using h0)
      (fun k f' τ' ti' e' u' P' hf' hτ' hti' he' hu' hP' =>
        hstep (k + 1) f' τ' ti' e' u' P' (by simpa using hf') (by simpa using hτ')
          (by simpa using hti') (by simpa using he') (by simpa using hu') (by simpa using hP'))
    imod htl_fupd $$ [Hpts_tl HPs_tl] with ⟨%vs_tl, %⟨htl_len, htl_bdp, htl_vl⟩, Hown_tl, Hov_tl⟩
    · iframe Hpts_tl HPs_tl
    imodintro
    iexists (v0 :: vs_tl)
    isplitr
    · ipureintro
      refine ⟨by simp [htl_len], ?_, ?_⟩
      · intro k w_s v_l u' C bp it hw hv hu hC
        cases k with
        | zero =>
          simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hw hv hu
          subst hw; subst hv; subst hu; exact hv0_bdp C bp it hC
        | succ k' =>
          simp only [List.map_cons, List.getElem?_cons_succ] at hw hv hu
          exact htl_bdp k' w_s v_l u' C bp it hw hv hu hC
      · intro v_l hv_l
        rcases List.mem_cons.mp hv_l with rfl | hmem_tl
        · exact ⟨hv0_nb, hv0_no⟩
        · exact htl_vl v_l hmem_tl
    isplitl [Hown0 Hown_tl]
    · unfold evalOwnPlaceFieldList
      isplitl [Hown0]; · rw [evalTyAppPreds_ownPlace] at Hown0; iexact Hown0
      · iexact Hown_tl
    · rw [List.map_cons]
      iapply (OwnValLoanFracList_cons_iff sc.env L Γ Γ_symB S ci.γt F_agg idx
        e.1 (triples.map Prod.fst) τ_d τs_d v0 vs_tl).mpr
      have hF0 : F_agg.atIdx idx = F_anon u := by simpa using hF 0 u rfl
      isplitl [Hov0]
      · rw [hF0]; iexact Hov0
      · iexact Hov_tl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by intros; exfalso; omega

private theorem ers_inst_materialize_arrayElems_fupd
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (F_agg : BorShrFracMap) (p_root : MrPlace) (elemApp : TyApp) (rty_el : ResolvedTy)
    (elemTy_d : SymTy) (elemMr : _root_.MiniRust.Ty) (elemSz : Size) :
    elemTy_d.eqUpToRegions elemTy_d = true →
    SymTyAppCompat sc.env elemTy_d elemApp →
    TyApp.TraitRefsWf T pc.env.prog elemApp → TyAppNoCycleStubs elemApp →
    TyApp.resolve? T pc ctx.κ elemApp false 64 = .ok rty_el →
    rty_el.ty = elemMr → rty_el.pointee.layout.isSized = true →
    ∀ (idx : Nat) (triples : List (PendingEntry T)) (us : List LLBC.Unnamed) (Ps : List (IProp GF)),
      us.length = triples.length → Ps.length = triples.length →
      (∀ k u, us[k]? = some u → F_agg.atIdx (idx + k) = F_anon u) →
      (∀ k e u P_k, triples[k]? = some e → us[k]? = some u → Ps[k]? = some P_k →
        e.2.1.eqUpToRegions elemTy_d = true ∧ e.2.2.2 = elemMr ∧
        PendingEntryMatchProp sc ci TermPost L Γ Γ_symB S llbcAnon u (F_anon u) e P_k) →
      (iprop(([∗list] k ↦ e ∈ triples,
          live_place_pts T pc.env (placeOffset p_root ⟨(idx + k) * elemSz.raw⟩) (.own 1) e.2.2.1 elemMr) ∗
        ([∗list] P ∈ Ps, P)) ⊢@{IProp GF}
        |={⊤}=> ∃ vs_llbc : List LLBCVal,
          ⌜vs_llbc.length = triples.length ∧
            (∀ k w_s v_l u C bp it, (triples.map Prod.fst)[k]? = some w_s → vs_llbc[k]? = some v_l →
              us[k]? = some u → C.extract? w_s = some (.boxDerefPtr bp it) →
              symValCtxLLBC? C v_l = symValCtxLLBC? C (llbcAnon u)) ∧
            (∀ v_l ∈ vs_llbc, v_l ≠ .bot ∧ v_l.hasOuterLoan = false)⌝ ∗
          evalOwnPlaceArrayElems ctx.κ (evalTyAppPreds ctx.κ) elemApp p_root elemSz idx ci.γt vs_llbc 64 ∗
          OwnValLoanFracList sc.env L Γ Γ_symB S ci.γt F_agg idx
            (triples.map Prod.fst) (List.replicate triples.length elemTy_d) vs_llbc)
  | _, hc_el, htr_el, hnc_el, hr_el, hty_el, hsz_el, idx, [], [], [], _, _, _, _ => by
    iintro _
    imodintro; iexists []
    isplitr
    · ipureintro; exact ⟨rfl, fun _ _ _ _ _ _ _ h => by simp at h, fun _ h => by cases h⟩
    isplitr; · unfold evalOwnPlaceArrayElems; itrivial
    · iapply (OwnValLoanFracList_nil_iff sc.env L Γ Γ_symB S ci.γt F_agg idx).mpr; itrivial
  | _heqr, hc_el, htr_el, hnc_el, hr_el, hty_el, hsz_el, idx, e :: triples, u :: us, P_0 :: Ps,
      hl1, hl2, hF, hstep => by
    simp only [List.length_cons, Nat.succ.injEq] at hl1 hl2
    obtain ⟨heq0, hmr0, hmat0⟩ := hstep 0 e u P_0 rfl rfl rfl
    rw [(BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq, (BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq]
    iintro ⟨⟨Hpts0, Hpts_tl⟩, ⟨HP0, HPs_tl⟩⟩
    have hty_eq0 : rty_el.ty = e.2.2.2 := hty_el.trans hmr0.symm
    have Hpts0' : live_place_pts T pc.env (placeOffset p_root ⟨idx * elemSz.raw⟩) (.own 1) e.2.2.1 e.2.2.2 ⊢@{IProp GF}
        live_place_pts T pc.env (placeOffset p_root ⟨(idx + 0) * elemSz.raw⟩) (.own 1) e.2.2.1 elemMr := by
      rw [hmr0, Nat.add_zero]; exact .rfl
    rw [Nat.add_zero, hmr0] at Hpts0
    imod (hmat0.2.2.2 (placeOffset p_root ⟨idx * elemSz.raw⟩) elemTy_d elemApp rty_el heq0 hc_el htr_el hnc_el hr_el hty_eq0 hsz_el)
        $$ [Hpts0 HP0] with ⟨%v0, %⟨hv0_nb, hv0_no, hv0_bdp, _⟩, Hown0, Hov0⟩
    · iframe Hpts0 HP0
    have htl_fupd := ers_inst_materialize_arrayElems_fupd ci TermPost L Γ Γ_symB S F_anon llbcAnon
      F_agg p_root elemApp rty_el elemTy_d elemMr elemSz _heqr hc_el htr_el hnc_el hr_el hty_el hsz_el
      (idx + 1) triples us Ps hl1 hl2
      (fun k u' hu' => by
        have h0 := hF (k + 1) u' (by simpa using hu')
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using h0)
      (fun k e' u' P' he' hu' hP' =>
        hstep (k + 1) e' u' P' (by simpa using he') (by simpa using hu') (by simpa using hP'))
    have Hpts_tl_shift :
        ([∗list] k ↦ e' ∈ triples,
          live_place_pts T pc.env (placeOffset p_root ⟨(idx + (k + 1)) * elemSz.raw⟩) (.own 1) e'.2.2.1 elemMr) ⊢@{IProp GF}
        ([∗list] k ↦ e' ∈ triples,
          live_place_pts T pc.env (placeOffset p_root ⟨((idx + 1) + k) * elemSz.raw⟩) (.own 1) e'.2.2.1 elemMr) := by
      refine BigSepL.bigSepL_mono fun k e' _ => ?_
      rw [Nat.add_assoc, Nat.add_comm 1 k]; exact .rfl
    ihave Hpts_tl' := Hpts_tl_shift $$ Hpts_tl
    imod htl_fupd $$ [Hpts_tl' HPs_tl] with ⟨%vs_tl, %⟨htl_len, htl_bdp, htl_vl⟩, Hown_tl, Hov_tl⟩
    · iframe Hpts_tl' HPs_tl
    imodintro
    iexists (v0 :: vs_tl)
    isplitr
    · ipureintro
      refine ⟨by simp [htl_len], ?_, ?_⟩
      · intro k w_s v_l u' C bp it hw hv hu hC
        cases k with
        | zero =>
          simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hw hv hu
          subst hw; subst hv; subst hu; exact hv0_bdp C bp it hC
        | succ k' =>
          simp only [List.map_cons, List.getElem?_cons_succ] at hw hv hu
          exact htl_bdp k' w_s v_l u' C bp it hw hv hu hC
      · intro v_l hv_l
        rcases List.mem_cons.mp hv_l with rfl | hmem_tl
        · exact ⟨hv0_nb, hv0_no⟩
        · exact htl_vl v_l hmem_tl
    isplitl [Hown0 Hown_tl]
    · unfold evalOwnPlaceArrayElems
      isplitl [Hown0]; · rw [evalTyAppPreds_ownPlace] at Hown0; iexact Hown0
      · iexact Hown_tl
    · rw [List.map_cons, List.length_cons, List.replicate_succ]
      iapply (OwnValLoanFracList_cons_iff sc.env L Γ Γ_symB S ci.γt F_agg idx
        e.1 (triples.map Prod.fst) elemTy_d (List.replicate triples.length elemTy_d) v0 vs_tl).mpr
      have hF0 : F_agg.atIdx idx = F_anon u := by simpa using hF 0 u rfl
      isplitl [Hov0]
      · rw [hF0]; iexact Hov0
      · iexact Hov_tl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by intros; exfalso; omega

private theorem ers_inst_not_slice_of_sized
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx) :
    ∀ {τ : SymTy} {t : TyApp} {rty : ResolvedTy},
      SymTyAppCompat sc.env τ t →
      TyApp.resolve? T pc ctx.κ t false 64 = .ok rty →
      rty.pointee.layout.isSized = true →
      ∀ s, τ ≠ .slice s := by
  intro τ t rty hcomp
  have hκ := hwf.hκ
  induction hcomp with
  | @typeVar _ _ _ _ _ _ _ rty_w _ _ hr_w _ _ _ _ hr_a _ _ ih =>
    intro hr hsz s
    rw [hκ] at hr_w hr_a; rw [hr_w] at hr; cases hr
    exact ih hr_a hsz s
  | @adtAlias _ _ _ _ _ rty_w _ _ _ _ _ _ _ _ _ _ hr_w _ _ _ _ _ _ hr_a _ _ _ _ ih =>
    intro hr hsz s
    rw [hκ] at hr_w hr_a; rw [hr_w] at hr; cases hr
    exact ih hr_a hsz s
  | @patternPoly _ _ _ _ _ _ _ rty_w rty_b _ _ hr_w _ _ _ hr_b _ hlay_eq _ _ _ ih =>
    intro hr hsz s
    rw [hκ] at hr_w hr_b; rw [hr_w] at hr; cases hr
    exact ih hr_b (by rw [← hlay_eq]; exact hsz) s
  | @slice elemTy id tyApps cArgs trArgs rty_w _ _ elem hr_w _ _ hgp _ _ =>
    intro hr hsz s _
    rw [hκ] at hr_w; rw [hr_w] at hr; cases hr
    have hr_wf := TyApp.resolve?_wf pc ctx.κ
      (by obtain ⟨_, htr, _, hres, _⟩ := hwf.exprWf.compat_resolves_wf _ _
            (.slice (by rw [hκ]; exact hr_w) (by rw [hκ]; exact ‹_›) (by rw [hκ]; exact ‹_›) hgp ‹_› ‹_›);
          rw [hr_w] at hres; exact htr) hr_w
    -- Note: from `getPolyTy? = .Slice` and `resolve? = .ok rty`, `rty.ty = .Slice _` and `rty.pointee.layout = .Unsized _`
    have hsl : ∃ mEl, rty.ty = .Slice mEl := by
      rw [TyApp.resolve?] at hr_w; unfold MiniRust.Poly.resolvePolyApp? at hr_w
      simp [hgp] at hr_w; split at hr_w <;> simp at hr_w
      rcases hr_w with rfl; exact ⟨_, rfl⟩
    rcases hsl with ⟨mEl, hmEl⟩
    have hl := hr_wf.layout_eq
    rw [hmEl] at hl
    have huns : (Ty.Slice mEl).layout? T = some (.Unsized mEl) := rfl
    rw [huns, Option.some.injEq] at hl
    rw [← hl] at hsz; simp [LayoutStrategy.isSized] at hsz
  | @hiResolved τ₀ _ _ H rty_hi hleaf hsh hresH _ hr_hi _ hlay_hi _ _ _ =>
    intro hr hsz s heq; subst heq
    have hsl : ∃ s₀, τ₀ = .slice s₀ := by
      cases τ₀ <;> unfold RegionShapeEq at hsh <;> simp only [ophShapeErase_scalar, ophShapeErase_tuple,
        ophShapeErase_array, ophShapeErase_slice, ophShapeErase_adt, ophShapeErase_box,
        ophShapeErase_ref, ophShapeErase_rawPtr, ophShapeErase_pattern, ophShapeErase_fnDef,
        ophShapeErase_fnPtr, ophShapeErase_typeVar, ophShapeErase_traitType, ophShapeErase_never] at hsh <;>
        try cases hsh
      exact ⟨_, rfl⟩
    rcases hsl with ⟨s₀, rfl⟩
    have huf := resolveSymHiTyRel?_slice_unsized hresH
    rw [hκ] at hr_hi; rw [hr_hi] at hr; cases hr
    rw [← hlay_hi, huf] at hsz; cases hsz
  | _ => intro _ _ s h; cases h

private theorem ers_inst_split_pending_Ps :
    ∀ (triples : List (PendingEntry T)) (Ps : List (IProp GF)),
      Ps.length = triples.length →
      ([∗list] e; P ∈ triples; Ps, val_valid T pc.env e.2.2.1 e.2.2.2 ∗ P) ⊢@{IProp GF}
        ([∗list] P ∈ Ps, P)
  | [], [], _ => by iintro _; unfold BigSepL.bigSepL; itrivial
  | _ :: tl, _ :: Ps_tl, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [(BigSepL2.bigSepL2_cons (PROP := IProp GF)).to_eq, (BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq]
    iintro ⟨⟨_, HP0⟩, Htl⟩
    isplitl [HP0]; · iexact HP0
    · iapply ers_inst_split_pending_Ps tl Ps_tl hlen $$ Htl
  | [], _ :: _, h | _ :: _, [], h => by simp at h

private theorem ers_inst_bigSepL2_fields_of_map
    (p_root : MrPlace) :
    ∀ (sfs : List (Offset × _root_.MiniRust.Ty)) (triples : List (PendingEntry T)),
      sfs.length = triples.length →
      (∀ k f e, sfs[k]? = some f → triples[k]? = some e → f.2 = e.2.2.2) →
      ([∗list] f; mv ∈ sfs; triples.map (fun e => e.2.2.1),
        live_place_pts T pc.env (placeOffset p_root f.1) (.own 1) mv f.2) ⊢@{IProp GF}
        ([∗list] f; e ∈ sfs; triples,
          live_place_pts T pc.env (placeOffset p_root f.1) (.own 1) e.2.2.1 e.2.2.2)
  | [], [], _, _ => by iintro _; unfold BigSepL2.bigSepL2; itrivial
  | f :: sfs, e :: triples, hlen, heq => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.map_cons]
    rw [(BigSepL2.bigSepL2_cons (PROP := IProp GF)).to_eq, (BigSepL2.bigSepL2_cons (PROP := IProp GF)).to_eq]
    iintro ⟨H0, Htl⟩
    have hf0 : f.2 = e.2.2.2 := heq 0 f e rfl rfl
    isplitl [H0]; · rw [← hf0]; iexact H0
    · iapply ers_inst_bigSepL2_fields_of_map p_root sfs triples hlen
        (fun k f' e' hf' he' => heq (k + 1) f' e' (by simpa using hf') (by simpa using he')) $$ Htl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h

private theorem ers_inst_unit_struct_modeB_emp
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {head : TupleHeadLayout}
    (hr : TyApp.resolve? T pc ctx.κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc ctx.κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc ctx.κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Struct [])
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (htup : rty.ty = .Tuple [] head none) :
    ∀ {γt : LLBCThreadId},
      (val_valid T pc.env (.Tuple []) rty.ty ⊢@{IProp GF}
        concretizesApp ctx.κ (.poly id tyApps cArgs trArgs) .unit (.Tuple []) 64) ∧
      ((emp : IProp GF) ⊢@{IProp GF}
        (evalTyAppPreds ctx.κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt .unit) := by
  intro γt
  have hnotUB : adt.isUnsafeCell = false ∧ adt.isUnsafePinned = false :=
    Bool.or_eq_false_iff.mp hnotUC
  have hct' : resolveConstsAndTraits T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits') := by
    simpa only [resolveConstsAndTraitsLocal] using hct
  constructor
  · iintro #Hvv
    rw [concretizesApp.eq_def, concretizesPolyApp.eq_def]
    simp only [TyApp.polyWith_true, hr, hrl, htrs, hgp, hadt, hct', hkind, hnone,
      hnotBox, hnotUB.1, hnotUB.2, htup, Bool.false_eq_true, ↓reduceIte]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · unfold concretizesList; itrivial
    · rw [htup] at Hvv; iexact Hvv
  · iintro _
    rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]
    unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, hr, hrl, htrs, hgp, hadt, hct, hkind, hnone,
      hnotBox, hnotUB.1, hnotUB.2, htup, Bool.false_eq_true, ↓reduceIte]
    isplitr; · ipureintro; rfl
    · unfold evalOwnNoAddrList; itrivial

private theorem ers_inst_enum_variantShapeOk
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {tref : TypeDeclRef} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {vid : VariantId} {vd : VariantDecl} {fieldTys : List SymTy} {len : Nat}
    (hlen : fieldTys.length = len)
    (henum : enumAdtVariantFields? krate sc.opaqueAdts tref.id rs ts cs trs vid none sc.ctx.aliasFuel =
      some (vd, fieldTys)) :
    variantShapeOk krate tref.id vid vd.discriminant.value len = true := by
  dsimp only [enumAdtVariantFields?] at henum
  split at henum; · cases henum
  cases htd : (krate.typeDecls[tref.id]?).join with
  | none => simp [htd] at henum
  | some td =>
    simp only [htd, Option.bind_some, bind] at henum
    split at henum; · cases henum
    split at henum; · cases henum
    cases hkind : td.kind with
    | Enum variants =>
      rw [hkind] at henum; dsimp only at henum
      cases hvd : variants[vid]? with
      | none => simp [hvd] at henum
      | some vd' =>
        simp only [hvd, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at henum
        rcases henum with ⟨rawTys, hrawTys, hveq, rfl⟩; cases hveq
        have hlen2 := symTy_ofLLBCTyList?_length hrawTys
        simp only [List.length_map] at hlen2
        simp only [variantShapeOk, htd, hkind, hvd, beq_self_eq_true, Bool.true_and, beq_iff_eq]
        omega
    | _ => (try rw [hkind] at henum); simp at henum

private theorem pushPendingAnons_getAnon?_at_idx :
    ∀ (Ω : SymState) (vs : List SymVal) (k : Nat) (u : LLBC.Unnamed) (w : SymVal),
      (pendingSlotIds Ω vs)[k]? = some u → vs[k]? = some w →
      (pushPendingAnons Ω vs).getAnon? u = some w
  | _, [], _, _, _, hu, _ => by simp [pendingSlotIds] at hu
  | Ω, v :: vs, 0, u, w, hu, hw => by
    simp only [pendingSlotIds, List.getElem?_cons_zero, Option.some.injEq] at hu hw
    subst hu; subst hw
    rw [pushPendingAnons_cons]
    exact pushPendingAnons_getAnon?_of_isSome (pushPendingAnon Ω v) vs
      (by simp [pushPendingAnon, SymState.getAnon?_setAnon_self])
  | Ω, v :: vs, k + 1, u, w, hu, hw => by
    simp only [pendingSlotIds, List.getElem?_cons_succ] at hu hw
    rw [pushPendingAnons_cons]
    exact pushPendingAnons_getAnon?_at_idx (pushPendingAnon Ω v) vs k u w hu hw

theorem ers_inst_aggregateTupleLike_repack_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (_hcompat : CrateBundleCompat krate sc.opaqueAdts ctx.ptrSize pc.bundle)
    (hno : NoAliasDecls krate)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {s₀ s₁ : SymId} {Ω : SymState} {tref : TypeDeclRef}
    {ops : List MiniRust.LLBC.Operand} {τs : List SymTy}
    {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × rightProdType (τs.map sc.ctx.carrier))}
    {destTy : MiniRust.LLBC.Ty} {vals : List PolyValueExpr}
    (fr : StackFrame (BasicMem T)) (Ω' : SymState) (env' : SymExecEnv sc.ctx)
    (triples : List (PendingEntry T)) (vs : List SymVal) (τ_agg : SymTy)
    (tyId : PolyTyId) (mTy : _root_.MiniRust.Ty)
    (hstab : CharonExtPinExprStable sc extHook)
    (hops : EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω ops vs τs Ω' it_ops)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle (.Aggregate (.Adt tref none none) ops) destTy (.Tuple vals tyId))
    (hty : TyLowers ctx.krate ctx.ptrSize pc.bundle destTy tyId)
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy τ_agg)
    (hmap_v : triples.map Prod.fst = vs) (hmap_τ : triples.map (fun e => e.2.1) = τs)
    (hres : resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId = .ok mTy)
    (hcase : (τ_agg = .tuple τs ∧ ∃ ar, tref.builtin = some (.Tuple ar)) ∨
      ∃ rs ts cs trs, τ_agg = .adt tref.id rs ts cs trs ∧
        tref.builtin = none ∧ sc.opaqueAdts.contains tref.id = false ∧
        (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel (.Adt tref) 0).map (·.substRegion RegionVar.normalizeSig) =
          some (.adt tref.id rs ts cs trs) ∧
        structAdtFields? krate sc.opaqueAdts tref.id rs ts cs trs sc.ctx.aliasFuel = some (none, τs)) :
    CharonSimInvPending sc ci TermPost extPin fr Ω' triples env' extHook -∗
    val_valid T pc.env (.Tuple (triples.map (fun e => e.2.2.1))) mTy -∗
    CharonSimInvPending sc ci TermPost extPin fr Ω'
      [(.tuple vs, τ_agg, .Tuple (triples.map (fun e => e.2.2.1)), mTy)] env' extHook := by
  obtain ⟨τ_dest, rty_dest, heq_agg_dest, hc_dest, htr_dest, hnc_dest, hr_dest, hmty_dest, hwf_dest⟩ :=
    ers_inst_destTy_compat hwf hty hres hdest
  have hvs_len : vs.length = τs.length := by
    have hl1 : triples.length = vs.length := by rw [← hmap_v, List.length_map]
    have hl2 : triples.length = τs.length := by rw [← hmap_τ, List.length_map]
    exact hl1.symm.trans hl2
  iintro ⟨%hNoUb, ⟨%wit, Hbody, Hpend⟩, Hpool, Hext⟩ #Hvv_agg
  icases ers_inst_pendingRuntimeMatch_extract hwf ci TermPost wit.L wit.Γ wit.Γ_symB wit.S
      wit.anonTy? wit.anonApp? wit.F_anon wit.llbcAnon Ω' triples $$ Hpend with
    ⟨%Ps, %⟨hlen_Ps, hprop_Ps⟩, Hpend_items⟩
  have hwf_p0 : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnons Ω' (triples.map Prod.fst)) := by
    unfold CharonStateInterpBodyPending at Hbody
    icases Hbody with ⟨%hwf0, _⟩; exact hwf0
  have hvalsWF : ∀ w ∈ vs, ValWF krate false w := fun w hw => by
    rw [← hmap_v] at hw
    obtain ⟨u_w, hu_w⟩ := (pushPendingAnons_exists_anon_iff Ω' (triples.map Prod.fst) w).mpr (Or.inr hw)
    exact hwf_p0.partialWF.anonsWF u_w w hu_w
  have hwf_next : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnon Ω' (.tuple vs)) := by
    have h0 : StateWFWithPending krate sc.opaqueAdts sc.ext Ω' (triples.map Prod.fst) := hwf_p0
    rw [hmap_v] at h0
    exact h0.repack_tail ((ValWF.tuple_iff false vs).mpr hvalsWF)
      (fun _ => by simp [mutLoansInVal, collectInVal_tuple])
      (fun _ => by simp [mutBorrowsInVal, collectInVal_tuple])
      (fun _ => by simp [shrLoansInVal, collectInVal_tuple])
      (fun _ => by simp [shrBorrowsInVal, collectInVal_tuple])
      (fun _ => by simp [resBorrowsInVal, collectInVal_tuple])
      (fun _ => by simp [symsInVal, collectInVal_tuple])
      (fun σ ρ => symVal_countSymBRegion_tuple vs σ ρ)
  have hall_nl : ∀ w ∈ vs, w.hasLoans = false := fun w hw => by
    rw [← hmap_v] at hw
    obtain ⟨k, hkm⟩ := List.mem_iff_getElem?.mp hw
    have hk_lt : k < triples.length := by simpa using (List.getElem?_eq_some_iff.mp hkm).1
    obtain ⟨e_k, hek⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt, rfl⟩
    obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans (by simp [pendingSlotIds]), rfl⟩
    obtain ⟨P_k, hPk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_Ps.symm, rfl⟩
    have hm := hprop_Ps k e_k u_k P_k hek huk hPk
    have he_w : e_k.1 = w := by simp [List.getElem?_map, hek] at hkm; exact hkm
    exact he_w ▸ hm.1
  have hv_nl : (SymVal.tuple vs).hasLoans = false := by
    rw [SymVal.hasLoans, List.any_eq_false]
    intro ⟨w, hw⟩ _; exact hall_nl w hw
  let us := pendingSlotIds Ω' vs
  let F_agg : BorShrFracMap := borShrFracMapOfList (us.map wit.F_anon)
  have hlen_t : triples.length = vs.length := by rw [← hmap_v, List.length_map]
  have hlen_us : us.length = triples.length := by simp [us, hlen_t]
  have hsum_phys : ∀ owns L ℓ_p,
      valShrFracSum owns L F_agg ℓ_p (.tuple vs) + valSymBShrFracSum owns wit.Γ_symB L ℓ_p (.tuple vs) =
        ((us.zip vs).map fun (u, w) =>
          valShrFracSum owns L (wit.F_anon u) ℓ_p w + valSymBShrFracSum owns wit.Γ_symB L ℓ_p w).sum := by
    intro owns L ℓ_p
    rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    simpa [F_agg] using (ers_inst_pack_frac_sums owns L wit.Γ_symB wit.F_anon us vs (by simp [us])).1 ℓ_p
  have hsum_sym : ∀ owns ℓ_r,
      valShrFracSum owns id F_agg ℓ_r (.tuple vs) + valSymBShrFracSum owns wit.Γ_symB id ℓ_r (.tuple vs) =
        ((us.zip vs).map fun (u, w) =>
          valShrFracSum owns id (wit.F_anon u) ℓ_r w + valSymBShrFracSum owns wit.Γ_symB id ℓ_r w).sum := by
    intro owns ℓ_r
    rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    simpa [F_agg] using (ers_inst_pack_frac_sums owns id wit.Γ_symB wit.F_anon us vs (by simp [us])).1 ℓ_r
  have hsum_res : ∀ owns ℓ_v,
      valResFracSum owns id F_agg ℓ_v (.tuple vs) =
        ((us.zip vs).map fun (u, w) => valResFracSum owns id (wit.F_anon u) ℓ_v w).sum := by
    intro owns ℓ_v
    rw [valResFracSum.eq_def]
    simpa [F_agg] using (ers_inst_pack_frac_sums owns id wit.Γ_symB wit.F_anon us vs (by simp [us])).2.1 ℓ_v
  have hsum_sb : ∀ owns L ℓ_p,
      valSymBShrFracSum owns wit.Γ_symB L ℓ_p (.tuple vs) =
        (vs.map fun w => valSymBShrFracSum owns wit.Γ_symB L ℓ_p w).sum := by
    intro owns L ℓ_p
    rw [valSymBShrFracSum.eq_def]
    exact (ers_inst_pack_frac_sums owns L wit.Γ_symB wit.F_anon us vs (by simp [us])).2.2 ℓ_p
  let v_llbc_agg : LLBCVal := LLBCVal.tuple (us.map wit.llbcAnon)
  have hllbc_ne_bot : v_llbc_agg ≠ .bot := by simp [v_llbc_agg]
  have hllbc_no_outer : v_llbc_agg.hasOuterLoan = false := by simp [v_llbc_agg, LLBCVal.hasOuterLoan]
  have hllbc_bdp : ∀ (C : SymValCtx) (bp : SymPlace) (it : SymTy),
      C.extract? (.tuple vs) = some (.boxDerefPtr bp it) →
      ∃ (u_k : LLBC.Unnamed) (C_k : SymValCtx),
        (SymHole.anonHole u_k C_k).read? (pushPendingAnons Ω' vs) = some (.boxDerefPtr bp it) ∧
        symValCtxLLBC? C v_llbc_agg = symValCtxLLBC? C_k (wit.llbcAnon u_k) := by
    intro C bp it hC
    cases C with
    | hole => simp [SymValCtx.extract?] at hC
    | tuple ls C' rs =>
      simp only [SymValCtx.extract?] at hC
      split at hC; · cases hC
      have hlen_ext : ls ++ C'.plug (.boxDerefPtr bp it) :: rs = vs := by
        have := (SymValCtx.extract?_eq_some_iff (.tuple ls C' rs) (.tuple vs) (.boxDerefPtr bp it)).mp hC
        simp only [SymValCtx.plug, SymVal.tuple.injEq] at this; exact this.2
      have hk_lt : ls.length < vs.length := by rw [← hlen_ext]; simp
      obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans (by simp [us]), rfl⟩
      have hvs_k : vs[ls.length]? = some (C'.plug (.boxDerefPtr bp it)) := by rw [← hlen_ext]; simp
      have hpush_k := (pushPendingAnons_exists_anon_iff Ω' vs (C'.plug (.boxDerefPtr bp it))).mpr
        (Or.inr (List.mem_of_getElem? hvs_k))
      -- Actually use exact positional `u_k := us[ls.length]`!
      have hus_get : (SymHole.anonHole u_k C').read? (pushPendingAnons Ω' vs) = some (.boxDerefPtr bp it) := by
        simp only [SymHole.read?, pushPendingAnons_getAnon?_at_idx Ω' vs ls.length u_k _ huk hvs_k,
          SymValCtx.extract?_plug]
      refine ⟨u_k, C', hus_get, ?_⟩
      simp [v_llbc_agg, symValCtxLLBC?, huk]
    | _ => simp [SymValCtx.extract?] at hC
  have hτ_k_eq : ∀ k (e : PendingEntry T) τ_k, triples[k]? = some e → τs[k]? = some τ_k → e.2.1 = τ_k := by
    intro k e τ_k he hτ
    have hm := congrArg (·[k]?) hmap_τ
    simp only [List.getElem?_map, he, Option.map_some, hτ, Option.some.injEq] at hm
    exact hm
  ihave HPs := ers_inst_split_pending_Ps triples Ps hlen_Ps $$ Hpend_items
  rw [← hmap_v] at Hbody
  -- Helper to finalize once `τ_core`, `t_core`, `rty_core`, `hwp_agg`, `hmat_core`, and `hdmb` are built:
  have hfinish : ∀ (τ_core : SymTy) (t_core : TyApp) (rty_core : ResolvedTy),
      τ_core.eqUpToRegions τ_agg = true →
      SymTyAppCompat sc.env τ_core t_core →
      TyApp.TraitRefsWf T pc.env.prog t_core →
      TyAppNoCycleStubs t_core →
      TyApp.resolve? T pc ctx.κ t_core false 64 = .ok rty_core →
      rty_core.ty = mTy → rty_core.pointee.layout.isSized = true → mTy.Wf T pc.env.prog →
      (let P_agg : IProp GF := iprop([∗list] P ∈ Ps, P)
       (P_agg ⊢@{IProp GF}
         WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang
             (.Tuple (triples.map (fun e => e.2.2.1))) mTy).run) @>
           langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => P_agg }}) →
       (∀ wit_p1 : CharonStateWit sc ci.γt (pushPendingAnon Ω' (.tuple vs)) env',
         wit_p1.L = wit.L → wit_p1.Γ = wit.Γ → wit_p1.Γ_symB = wit.Γ_symB → wit_p1.S = wit.S →
         wit_p1.F_anon Ω'.freshAnon = F_agg → wit_p1.llbcAnon Ω'.freshAnon = v_llbc_agg →
         (∀ (p_dst : MrPlace) (τ_dst : SymTy) (t_dst : TyApp) (rty_dst : ResolvedTy),
           τ_core.eqUpToRegions τ_dst = true →
           SymTyAppCompat sc.env τ_dst t_dst →
           TyApp.TraitRefsWf T pc.env.prog t_dst →
           TyAppNoCycleStubs t_dst →
           TyApp.resolve? T pc ctx.κ t_dst false 64 = .ok rty_dst →
           rty_dst.ty = mTy → rty_dst.pointee.layout.isSized = true →
           (iprop(live_place_pts T pc.env p_dst (.own 1)
               (.Tuple (triples.map (fun e => e.2.2.1))) mTy ∗ P_agg) ⊢@{IProp GF}
             |={⊤}=> ∃ v_llbc' : LLBCVal,
               ⌜v_llbc' ≠ .bot ∧
                 v_llbc'.hasOuterLoan = false ∧
                 (∀ C bp it, C.extract? (.tuple vs) = some (.boxDerefPtr bp it) →
                   symValCtxLLBC? C v_llbc' = symValCtxLLBC? C (wit_p1.llbcAnon Ω'.freshAnon)) ∧
                 (∀ p_h v_in, v_llbc' = .box p_h v_in →
                   (∃ inner_s, SymVal.tuple vs = .box inner_s) ∨
                   (∃ σ ty_b, SymVal.tuple vs = .sym σ ty_b) ∨
                   (∃ σ ty_b, SymVal.tuple vs = .symB σ ty_b))⌝ ∗
               (evalTyAppPreds ctx.κ t_dst).ownPlace ci.γt p_dst v_llbc' ∗
               OwnValLoanFrac sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
                 (wit_p1.F_anon Ω'.freshAnon) (.tuple vs) τ_dst v_llbc')) ∧
         (isDirectModeBPending (.tuple vs) τ_core = true →
           v_llbc_agg.hasNoBot = true ∧
           v_llbc_agg.hasNoOuterUnsafeCell = true ∧
           (rty_core.pointee.freeze = true ∨ v_llbc_agg.hasNoOuterAdt = true) ∧
           ∃ D_deref : IProp GF,
             (iprop(concretizesApp ctx.κ t_core v_llbc_agg (.Tuple (triples.map (fun e => e.2.2.1))) 64 ∗
                 (evalTyAppPreds ctx.κ t_core).ownNoAddr ci.γt v_llbc_agg ∗
                 OwnValLoanFrac sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
                   (wit_p1.F_anon Ω'.freshAnon) (.tuple vs) τ_core v_llbc_agg ∗
                 D_deref) ⊢@{IProp GF}
               WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang
                   (.Tuple (triples.map (fun e => e.2.2.1))) mTy).run) @>
                 langH T (threadWP pc.env TermPost) NoErrPost; ⊤
                 {{ fun () => iprop(concretizesApp ctx.κ t_core v_llbc_agg (.Tuple (triples.map (fun e => e.2.2.1))) 64 ∗
                   (evalTyAppPreds ctx.κ t_core).ownNoAddr ci.γt v_llbc_agg ∗
                   OwnValLoanFrac sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
                     (wit_p1.F_anon Ω'.freshAnon) (.tuple vs) τ_core v_llbc_agg ∗
                   D_deref) }}) ∧
             (val_valid T pc.env (.Tuple (triples.map (fun e => e.2.2.1))) mTy ∗ P_agg ⊢@{IProp GF}
               concretizesApp ctx.κ t_core v_llbc_agg (.Tuple (triples.map (fun e => e.2.2.1))) 64 ∗
               (evalTyAppPreds ctx.κ t_core).ownNoAddr ci.γt v_llbc_agg ∗
               OwnValLoanFrac sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
                 (wit_p1.F_anon Ω'.freshAnon) (.tuple vs) τ_core v_llbc_agg ∗
               D_deref))) →
       CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω' (triples.map Prod.fst) env' wit extHook ∗ P_agg ⊢@{IProp GF}
         CharonSimInvPending sc ci TermPost extPin fr Ω'
           [(.tuple vs, τ_agg, .Tuple (triples.map (fun e => e.2.2.1)), mTy)] env' extHook) := by
    intro τ_core t_core rty_core hτ_core hc_core htr_core hnc_core hr_core hmty_core hsz_core hwf_core
      P_agg hwp_agg hbuild
    iintro ⟨Hbody', HP_agg⟩
    ihave Hpack := ers_inst_pack_pending_bodyPending ci.γt ci.γf fr F_agg wit extHook hstab hall_nl hv_nl hwf_next
      (fun σ => by simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists])
      (fun s hs => by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hs; exact hs)
      (fun σ τ₀ hs => by cases hs with | tuple hm ht => exact ⟨_, hm, ht⟩)
      (fun σ τ₀ hs => by cases hs with | tuple hm ht => exact ⟨_, hm, ht⟩)
      (fun ℓ _ hs => by cases hs with | tuple hm ht => exact ⟨_, hm, ht⟩)
      (fun ℓ _ hs => by cases hs with | tuple hm ht => exact ⟨_, hm, ht⟩)
      (fun ℓ => by simp only [SymVal.containsBorrowShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists])
      (fun ℓ => by simp only [SymVal.containsBorrowRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists])
      (fun ℓ => by simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists])
      (fun bp hbp => by
        rw [boxDerefPtrPlacesInVal.eq_def] at hbp
        simp only [List.mem_flatMap, List.mem_attach, _root_.true_and, Subtype.exists] at hbp; exact hbp)
      hllbc_bdp hsum_phys hsum_sym hsum_res hsum_sb (v_llbc := v_llbc_agg) (τ_agg := τ_core)
      (t_agg := t_core) $$ Hbody'
    icases Hpack with ⟨%wit_p1, %⟨hL_p1, hΓ_p1, hΓsb_p1, hvsb_p1, hS_p1, hτ_p1, ht_p1, hl_p1, hF_p1, _⟩, Hbody_p1⟩
    obtain ⟨hmat_agg, hdmb⟩ := hbuild wit_p1 hL_p1 hΓ_p1 hΓsb_p1 hS_p1 hF_p1 hl_p1
    unfold CharonSimInvPending CharonStateInterpPending
    isplitr; · ipureintro; exact hNoUb
    isplitr [Hpool Hext]
    · simp only [List.map_cons, List.map_nil]
      iexists wit_p1
      isplitl [Hbody_p1]; · iexact Hbody_p1
      unfold PendingRuntimeMatch PendingRuntimeOne
      isplitr [ ]
      · iexists τ_core, t_core, rty_core, iprop(val_valid T pc.env (.Tuple (triples.map (fun e => e.2.2.1))) mTy ∗ P_agg)
        isplitr
        · ipureintro
          refine ⟨hτ_p1, hτ_core, ht_p1, hc_core, htr_core, hnc_core, hr_core, hmty_core, hsz_core,
            hwf.hWidePtrWf, hwf_core, hv_nl, hl_p1 ▸ hllbc_ne_bot, hl_p1 ▸ hllbc_no_outer,
            (fun _ _ h => by rw [hl_p1] at h; cases h), ?_, ?_, ?_⟩
          · iintro ⟨_, HP⟩
            ihave Hw := hwp_agg $$ HP
            iapply wpi_wand $$ Hw; iintro %u HP'; cases u; iframe Hvv_agg HP'
          · intro p_dst τ_dst t_dst rty_dst heq_d hc_d htr_d hnc_d hr_d hty_d hsz_d
            iintro ⟨Hpts, _, HP⟩
            exact hmat_agg p_dst τ_dst t_dst rty_dst heq_d hc_d htr_d hnc_d hr_d hty_d hsz_d $$ [Hpts HP]
          · intro hd; obtain ⟨h1, h2, h3, D_deref, hw_d, hp_d⟩ := hdmb hd
            refine ⟨hl_p1 ▸ h1, hl_p1 ▸ h2, h3.imp id (fun h => hl_p1 ▸ h), D_deref,
              (by simpa only [hl_p1] using hw_d), ?_⟩
            iintro ⟨_, HP⟩; exact hp_d $$ [HP]
        · isplitr; · iexact Hvv_agg
          isplitl; · iexact Hvv_agg
          · iexact HP_agg
      · itrivial
    · iframe Hpool Hext
  rcases hcase with ⟨rfl, _⟩ | ⟨rs, ts, cs, trs, rfl, _, _, _, hst_adt⟩
  · -- Case 1: builtin tuple `.tuple τs`
    cases hvs_nil : vs with
    | nil =>
      have hτ0 : τs = [] := by cases τs with | nil => rfl | cons _ _ => simp at hvs_len
      subst hτ0
      have htri0 : triples = [] := by cases triples with | nil => rfl | cons _ _ => simp at hmap_v
      subst htri0; simp only [List.map_nil] at Hvv_agg ⊢
      have hτ_dest_eq : τ_dest = .tuple [] := by
        have hsh := symTy_eqUpToRegions_iff_regionShapeEq.mp heq_agg_dest
        cases τ_dest <;> unfold RegionShapeEq at hsh <;> simp only [ophShapeErase_scalar, ophShapeErase_tuple,
          ophShapeErase_array, ophShapeErase_slice, ophShapeErase_adt, ophShapeErase_box,
          ophShapeErase_ref, ophShapeErase_rawPtr, ophShapeErase_pattern, ophShapeErase_fnDef,
          ophShapeErase_fnPtr, ophShapeErase_typeVar, ophShapeErase_traitType, ophShapeErase_never] at hsh <;>
          try cases hsh
        rename_i elems; cases elems with | nil => rfl | cons _ _ => simp at hsh
      subst hτ_dest_eq
      rcases ers_inst_unit_tuple_compat hwf hc_dest with
        ⟨id_s, tyApps_s, cArgs_s, trArgs_s, rty_core, rTys_s, rTrs_s, declId_s, tArgs_s, cArgs_s', trArgs_s',
          adt_s, mConsts_s', rTraits_s', head_s, hc_core, htr_core, hnc_core, hr_core, hr_eq_ty,
          hrl_s, htrs_s, hgp_s, hadt_s, hkind_s, hct_s, hnone_s, hnotBox_s, hnotUC_s,
          htup_core, hsz_core, hwf_core, hnp_core⟩ |
        ⟨H_u, hres_u, hsz_u, hty_u⟩
      · have hmty_core : rty_core.ty = mTy := (hr_eq_ty rty_dest hr_dest).trans hmty_dest
        have hwp0 : ([∗list] P ∈ Ps, P) ⊢@{IProp GF}
            WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Tuple []) mTy).run) @>
              langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => [∗list] P ∈ Ps, P }} := by
          iintro HP; rw [← hmty_core, htup_core]
          refine iwp_checkValueDerefLang_tuple (threadWP pc.env TermPost) NoErrPost ci.tid pc.env [] [] head_s _ _ ?_ $$ HP
          exact iwp_checkTupleFieldsDerefLang_nil (threadWP pc.env TermPost) NoErrPost ci.tid pc.env _
        refine hfinish (.tuple []) (TyApp.poly id_s tyApps_s cArgs_s trArgs_s) rty_core
          (symTy_eqUpToRegions_refl _) hc_core htr_core hnc_core hr_core hmty_core hsz_core
          (hmty_core ▸ hwf_core) _ hwp0 ?_ $$ [Hbody HPs]
        · intro wit_p1 hL_p1 hΓ_p1 hΓsb_p1 hS_p1 hF_p1 hl_p1
          refine ⟨?_, ?_⟩
          · intro p_dst τ_dst t_dst rty_dst heq_d hc_d htr_d hnc_d hr_d hty_d hsz_d
            obtain ⟨_, _, hown_eq, _, _, _, hov_eq⟩ :=
              hwf.exprWf.compat_eqUpToRegions heq_d hc_core hc_d hr_core hr_d
            have hτ_dst0 : τ_dst = .tuple [] := by
              have hsh := symTy_eqUpToRegions_iff_regionShapeEq.mp heq_d
              cases τ_dst <;> unfold RegionShapeEq at hsh <;> simp only [ophShapeErase_scalar, ophShapeErase_tuple,
                ophShapeErase_array, ophShapeErase_slice, ophShapeErase_adt, ophShapeErase_box,
                ophShapeErase_ref, ophShapeErase_rawPtr, ophShapeErase_pattern, ophShapeErase_fnDef,
                ophShapeErase_fnPtr, ophShapeErase_typeVar, ophShapeErase_traitType, ophShapeErase_never] at hsh <;>
                try cases hsh
              rename_i elems; cases elems with | nil => rfl | cons _ _ => simp at hsh
            subst hτ_dst0
            iintro ⟨Hpts, _⟩
            rw [← hmty_core, htup_core] at Hpts
            have hsplit_pts := live_place_pts_tuple_split (GF := GF) pc.env p_dst (.own 1) [] [] head_s hwf_core
              (fun _ hf => by cases hf)
            icases hsplit_pts.mp $$ Hpts with ⟨%id_m, %off_m, Hmeta, _, _, Hgaps⟩
            have hal_t : tupleFieldsAligned T p_dst [] = true := rfl
            have hown_core := evalTyAppPreds_poly_ownPlace_struct_aligned ctx.κ hr_core hrl_s htrs_s
              hgp_s hadt_s hkind_s hct_s hnone_s hnotBox_s hnotUC_s htup_core ci.γt p_dst [] ⟨rfl, rfl⟩ hal_t
            imodintro; iexists .unit
            isplitr
            · ipureintro; exact ⟨by simp [LLBCVal.unit], by simp [LLBCVal.unit, LLBCVal.hasOuterLoan],
                (fun C bp it hC => by cases C <;> simp [SymValCtx.extract?] at hC), fun _ _ h => by cases h⟩
            isplitl [Hmeta Hgaps]
            · iapply (hown_eq ci.γt p_dst .unit).mp
              change (evalTyAppPreds ctx.κ (.poly id_s tyApps_s cArgs_s trArgs_s)).ownPlace ci.γt p_dst (.tuple [])
              rw [hown_core]; iexists id_m, off_m; rw [← htup_core] at Hmeta
              isplitl [Hmeta]; · iexact Hmeta
              isplitr; · unfold evalOwnPlaceFieldList; itrivial
              · iexact Hgaps
            · iapply (hov_eq wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
                (wit_p1.F_anon Ω'.freshAnon) (.tuple []) .unit).mp
              iapply (OwnValLoanFrac_tuple_iff sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
                (wit_p1.F_anon Ω'.freshAnon) [] [] []).mpr
              isplitr; · ipureintro; exact ⟨rfl, rfl⟩
              · iapply (OwnValLoanFracList_nil_iff sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
                  (wit_p1.F_anon Ω'.freshAnon) 0).mpr; itrivial
          · intro _
            have hunit_ll : v_llbc_agg = .unit := by simp [v_llbc_agg, us, pendingSlotIds, LLBCVal.unit]
            refine ⟨by rw [hunit_ll]; rfl, by rw [hunit_ll]; rfl, Or.inr (by rw [hunit_ll]; rfl), emp, ?_, ?_⟩
            · iintro ⟨Hc_u, Hna_u, _⟩
              rw [← hmty_core, htup_core]
              refine iwp_checkValueDerefLang_tuple (threadWP pc.env TermPost) NoErrPost ci.tid pc.env [] [] head_s _ _ ?_ $$ [Hc_u Hna_u]
              have hnil_w := iwp_checkTupleFieldsDerefLang_nil (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
                iprop(concretizesApp ctx.κ (TyApp.poly id_s tyApps_s cArgs_s trArgs_s) v_llbc_agg (.Tuple []) 64 ∗
                  (evalTyAppPreds ctx.κ (TyApp.poly id_s tyApps_s cArgs_s trArgs_s)).ownNoAddr ci.γt v_llbc_agg ∗ emp)
              iapply hnil_w; iframe Hc_u Hna_u; itrivial
            · obtain ⟨hc_emp, hna_emp⟩ := ers_inst_unit_struct_modeB_emp hwf hr_core hrl_s htrs_s hgp_s
                hadt_s hkind_s hct_s hnone_s hnotBox_s hnotUC_s htup_core (γt := ci.γt)
              iintro ⟨#Hvv, _⟩; rw [hunit_ll]
              isplitr; · iapply hc_emp; rw [hmty_core]; iexact Hvv
              isplitr; · iapply hna_emp; itrivial
              isplitr
              · iapply (OwnValLoanFrac_tuple_iff sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
                  (wit_p1.F_anon Ω'.freshAnon) [] [] []).mpr
                isplitr; · ipureintro; exact ⟨rfl, rfl⟩
                · iapply (OwnValLoanFracList_nil_iff sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
                    (wit_p1.F_anon Ω'.freshAnon) 0).mpr; itrivial
              · itrivial
        · iframe Hbody HPs
      · have hmty_u : H_u.semInterp.resolvedTy.ty = mTy := (hty_u rty_dest hr_dest).symm.trans hmty_dest
        have hres_eq_u : sc.env.resolve? (.tuple []) = some (unitHiTyRel pc) := by
          change resolveSymHiTyRel? sc.env .unit = some (unitHiTyRel pc); exact resolveSymHiTyRel?_unit
        rw [hres_eq_u, Option.some.injEq] at hres_u; subst hres_u
        obtain ⟨hr_hi, hown_hi, _, hna_hi, hc_hi⟩ := hwf.exprWf.compat_hiSem_eq hc_dest hres_eq_u
        rw [hr_hi] at hr_dest; cases hr_dest
        have hwp0 : ([∗list] P ∈ Ps, P) ⊢@{IProp GF}
            WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Tuple []) mTy).run) @>
              langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => [∗list] P ∈ Ps, P }} := by
          iintro HP; rw [← hmty_u]
          change ([∗list] P ∈ Ps, P) ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Tuple [])
            (.Tuple [] ⟨0, Size.ZERO, Align.ONE⟩ none)).run) @> _ ; _ {{ _ }} at *
          refine iwp_checkValueDerefLang_tuple (threadWP pc.env TermPost) NoErrPost ci.tid pc.env [] [] _ _ _ ?_ $$ HP
          exact iwp_checkTupleFieldsDerefLang_nil (threadWP pc.env TermPost) NoErrPost ci.tid pc.env _
        refine hfinish (.tuple []) (TyApp.ofPoly ctx.κ tyId) rty_dest
          (symTy_eqUpToRegions_refl _) hc_dest htr_dest hnc_dest hr_hi hmty_dest hsz_u hwf_dest _ hwp0 ?_ $$ [Hbody HPs]
        · intro wit_p1 hL_p1 hΓ_p1 hΓsb_p1 hS_p1 hF_p1 hl_p1
          refine ⟨?_, ?_⟩
          · intro p_dst τ_dst t_dst rty_dst heq_d hc_d htr_d hnc_d hr_d hty_d hsz_d
            obtain ⟨_, _, hown_eq, _, _, _, hov_eq⟩ :=
              hwf.exprWf.compat_eqUpToRegions heq_d hc_dest hc_d hr_hi hr_d
            have hτ_dst0 : τ_dst = .tuple [] := by
              have hsh := symTy_eqUpToRegions_iff_regionShapeEq.mp heq_d
              cases τ_dst <;> unfold RegionShapeEq at hsh <;> simp only [ophShapeErase_scalar, ophShapeErase_tuple,
                ophShapeErase_array, ophShapeErase_slice, ophShapeErase_adt, ophShapeErase_box,
                ophShapeErase_ref, ophShapeErase_rawPtr, ophShapeErase_pattern, ophShapeErase_fnDef,
                ophShapeErase_fnPtr, ophShapeErase_typeVar, ophShapeErase_traitType, ophShapeErase_never] at hsh <;>
                try cases hsh
              rename_i elems; cases elems with | nil => rfl | cons _ _ => simp at hsh
            subst hτ_dst0
            iintro ⟨Hpts, _⟩
            imodintro; iexists .unit
            isplitr
            · ipureintro; exact ⟨by simp [LLBCVal.unit], by simp [LLBCVal.unit, LLBCVal.hasOuterLoan],
                (fun C bp it hC => by cases C <;> simp [SymValCtx.extract?] at hC), fun _ _ h => by cases h⟩
            isplitl [Hpts]
            · iapply (hown_eq ci.γt p_dst .unit).mp
              iapply (hown_hi ci.γt p_dst .unit).mpr
              dsimp only [unitHiTyRel, unitHiSpec, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel,
                mkNoSafePtrHiTyRel, mkPrimSemTyInterp, unitHiTyRel_resolvedTy]
              iexists (.Tuple []); rw [hmty_u]
              isplitl [Hpts]; · iexact Hpts
              · ipureintro; exact ⟨⟨rfl, rfl⟩, ⟨.Tuple [], rfl, rfl⟩⟩
            · iapply (hov_eq wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
                (wit_p1.F_anon Ω'.freshAnon) (.tuple []) .unit).mp
              iapply (OwnValLoanFrac_tuple_iff sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
                (wit_p1.F_anon Ω'.freshAnon) [] [] []).mpr
              isplitr; · ipureintro; exact ⟨rfl, rfl⟩
              · iapply (OwnValLoanFracList_nil_iff sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
                  (wit_p1.F_anon Ω'.freshAnon) 0).mpr; itrivial
          · intro _
            have hunit_ll : v_llbc_agg = .unit := by simp [v_llbc_agg, us, pendingSlotIds, LLBCVal.unit]
            refine ⟨by rw [hunit_ll]; rfl, by rw [hunit_ll]; rfl, Or.inr (by rw [hunit_ll]; rfl), emp, ?_, ?_⟩
            · iintro ⟨Hc_u, Hna_u, _⟩
              rw [← hmty_u]
              refine iwp_checkValueDerefLang_tuple (threadWP pc.env TermPost) NoErrPost ci.tid pc.env [] [] _ _ _ ?_ $$ [Hc_u Hna_u]
              have hnil_w := iwp_checkTupleFieldsDerefLang_nil (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
                iprop(concretizesApp ctx.κ (TyApp.ofPoly ctx.κ tyId) v_llbc_agg (.Tuple []) 64 ∗
                  (evalTyAppPreds ctx.κ (TyApp.ofPoly ctx.κ tyId)).ownNoAddr ci.γt v_llbc_agg ∗ emp)
              iapply hnil_w; iframe Hc_u Hna_u; itrivial
            · iintro ⟨_, _⟩; rw [hunit_ll]
              isplitr
              · iapply (hc_hi .unit (.Tuple [])).mpr
                dsimp only [unitHiTyRel, unitHiSpec, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel,
                  mkNoSafePtrHiTyRel, mkPrimSemTyInterp]; ipureintro; exact ⟨rfl, rfl⟩
              isplitr
              · iapply (hna_hi ci.γt .unit).mpr
                dsimp only [unitHiTyRel, unitHiSpec, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel,
                  mkNoSafePtrHiTyRel, mkPrimSemTyInterp]; ipureintro; exact ⟨.Tuple [], rfl, rfl⟩
              isplitr
              · iapply (OwnValLoanFrac_tuple_iff sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
                  (wit_p1.F_anon Ω'.freshAnon) [] [] []).mpr
                isplitr; · ipureintro; exact ⟨rfl, rfl⟩
                · iapply (OwnValLoanFracList_nil_iff sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
                    (wit_p1.F_anon Ω'.freshAnon) 0).mpr; itrivial
              · itrivial
        · iframe Hbody HPs
    | cons _ _ =>
      have hne_τs : τs ≠ [] := fun h => by rw [h] at hvs_len; simp [hvs_nil] at hvs_len
      have hτ_dest_ex : ∃ τs_d, τ_dest = .tuple τs_d ∧ τs_d.length = τs.length ∧ τs_d ≠ [] ∧
          ∀ k τ₁ τ₂, τs[k]? = some τ₁ → τs_d[k]? = some τ₂ → τ₁.eqUpToRegions τ₂ = true := by
        have hsh := symTy_eqUpToRegions_iff_regionShapeEq.mp heq_agg_dest
        cases τ_dest <;> unfold RegionShapeEq at hsh <;> simp only [ophShapeErase_scalar, ophShapeErase_tuple,
          ophShapeErase_array, ophShapeErase_slice, ophShapeErase_adt, ophShapeErase_box,
          ophShapeErase_ref, ophShapeErase_rawPtr, ophShapeErase_pattern, ophShapeErase_fnDef,
          ophShapeErase_fnPtr, ophShapeErase_typeVar, ophShapeErase_traitType, ophShapeErase_never] at hsh <;>
          try cases hsh
        rename_i τs_d
        have hmap : τs.map ophShapeErase = τs_d.map ophShapeErase := by injection hsh
        have hlen_d : τs_d.length = τs.length := by
          have := congrArg List.length hmap; simp only [List.length_map] at this; exact this.symm
        refine ⟨τs_d, rfl, hlen_d, fun h => hne_τs (by rw [h] at hlen_d; exact List.eq_nil_of_length_eq_zero hlen_d.symm),
          fun k τ₁ τ₂ h1 h2 => ?_⟩
        have hm := congrArg (·[k]?) hmap
        simp only [List.getElem?_map, h1, h2, Option.map_some, Option.some.injEq] at hm
        exact symTy_eqUpToRegions_iff_regionShapeEq.mpr hm
      rcases hτ_dest_ex with ⟨τs_d, rfl, hlen_td, hne_d, hτd_eq⟩
      obtain ⟨id_s, tyApps_s, cArgs_s, trArgs_s, rty_core, rTys_s, rTrs_s, declId_s, tArgs_s, cArgs_s', trArgs_s',
          adt_s, fields_s, mConsts_s', rTraits_s', sizedFields, head_s,
          hc_core, htr_core, hnc_core, hr_core, hr_eq_ty, hrl_s, htrs_s, hgp_s, hadt_s, hkind_s, hct_s,
          hnone_s, hnotBox_s, hnotUC_s, htup_core, hsz_core, hwf_core, hnp_core, hlen_sf, hlen_f, hf_comp⟩ :=
        ers_inst_strip_tuple_compat hwf hne_d hc_dest
      have hmty_core : rty_core.ty = mTy := (hr_eq_ty rty_dest hr_dest).trans hmty_dest
      have hlen_sft : sizedFields.length = triples.length := by
        rw [← hlen_sf, hlen_td, ← hmap_τ, List.length_map]
      have hlen_fat : fields_s.length = triples.length := by
        rw [← hlen_f, hlen_td, ← hmap_τ, List.length_map]
      have hlen_τdt : τs_d.length = triples.length := by rw [hlen_td, ← hmap_τ, List.length_map]
      have hfield_ty : ∀ k f e, sizedFields[k]? = some f → triples[k]? = some e → f.2 = e.2.2.2 := by
        intro k f e hf he
        have hk_lt : k < triples.length := (List.getElem?_eq_some_iff.mp he).1
        obtain ⟨τ_d, hτd⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_τdt.symm, rfl⟩
        obtain ⟨τ_k, hτk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans (by rw [← hmap_τ, List.length_map]), rfl⟩
        obtain ⟨fid, hfid⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_fat.symm, rfl⟩
        obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_us.symm, rfl⟩
        obtain ⟨P_k, hPk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_Ps.symm, rfl⟩
        have hfa : (fields_s.map (fun fid => TyApp.poly fid
            (mkAdtSubApps pc.bundle adt_s tArgs_s tyApps_s cArgs_s trArgs_s) mConsts_s'
            (buildTraitArgs pc.bundle tyApps_s cArgs_s trArgs_s trArgs_s' rTraits_s')))[k]? =
            some (TyApp.poly fid (mkAdtSubApps pc.bundle adt_s tArgs_s tyApps_s cArgs_s trArgs_s) mConsts_s'
              (buildTraitArgs pc.bundle tyApps_s cArgs_s trArgs_s trArgs_s' rTraits_s')) := by
          simp [List.getElem?_map, hfid]
        obtain ⟨hc_i, rty_i, _, _, hr_i, hty_i, _⟩ := hf_comp k f τ_d _ hf hτd hfa
        have hm := hprop_Ps k e u_k P_k he (by simpa [us, hmap_v] using huk) hPk
        have heq_e := (hτ_k_eq k e τ_k he hτk) ▸ (hτd_eq k τ_k τ_d hτk hτd)
        exact ((hm.2.1 τ_d _ rty_i heq_e hc_i hr_i).trans hty_i).symm
      have hwp0 : ([∗list] P ∈ Ps, P) ⊢@{IProp GF}
          WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang
              (.Tuple (triples.map (fun e => e.2.2.1))) mTy).run) @>
            langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => [∗list] P ∈ Ps, P }} := by
        rw [← hmty_core, htup_core]
        refine iwp_checkValueDerefLang_tuple (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
          (triples.map (fun e => e.2.2.1)) sizedFields head_s _ _ ?_
        exact ers_inst_checkTupleFieldsDerefLang_of_pending ci TermPost sizedFields triples Ps
          hlen_sft hlen_Ps.symm hfield_ty
          (fun k e P_k he hP =>
            have hk_lt := (List.getElem?_eq_some_iff.mp he).1
            let u_k := us[k]'(hk_lt.trans hlen_us.symm)
            (hprop_Ps k e u_k P_k he (by simp [u_k, us, hmap_v]) hP).2.2.1)
      refine hfinish (.tuple τs_d) (TyApp.poly id_s tyApps_s cArgs_s trArgs_s) rty_core
        (symTy_eqUpToRegions_iff_regionShapeEq.mpr (by
          unfold RegionShapeEq; rw [ophShapeErase_tuple, ophShapeErase_tuple]
          congr 1; apply List.ext_getElem?
          intro k; simp only [List.getElem?_map]
          cases h1 : τs_d[k]? with
          | none =>
            have hk : τs_d.length ≤ k := List.getElem?_eq_none_iff.mp h1
            have h2 : τs[k]? = none := List.getElem?_eq_none (hlen_td ▸ hk)
            simp [h2]
          | some τ_d =>
            have hk : k < τs_d.length := (List.getElem?_eq_some_iff.mp h1).1
            obtain ⟨τ_k, h2⟩ := List.getElem?_eq_some_iff.mpr ⟨hk.trans hlen_td, rfl⟩
            have hsh := symTy_eqUpToRegions_iff_regionShapeEq.mp (hτd_eq k τ_k τ_d h2 h1)
            simp [h2, ← hsh]))
        hc_core htr_core hnc_core hr_core hmty_core hsz_core (hmty_core ▸ hwf_core) _ hwp0 ?_ $$ [Hbody HPs]
      · intro wit_p1 hL_p1 hΓ_p1 hΓsb_p1 hS_p1 hF_p1 hl_p1
        refine ⟨?_, fun h => by rw [hvs_nil] at h; simp [isDirectModeBPending] at h⟩
        intro p_dst τ_dst t_dst rty_dst heq_d hc_d htr_d hnc_d hr_d hty_d hsz_d
        obtain ⟨_, _, hown_eq, _, _, _, hov_eq⟩ :=
          hwf.exprWf.compat_eqUpToRegions heq_d hc_core hc_d hr_core hr_d
        iintro ⟨Hpts, HP⟩
        rw [← hmty_core, htup_core] at Hpts
        ihave %hal_p := live_place_pts_tuple_aligned pc.env p_dst (.own 1)
          (.Tuple (triples.map (fun e => e.2.2.1))) sizedFields head_s $$ Hpts
        have hnp_t : NonPackedTy T (.Tuple sizedFields head_s none) = true := by rw [← htup_core]; exact hnp_core
        have hal_fields := tupleFieldsAligned_of_nonPacked T p_dst sizedFields head_s hnp_t hal_p
        have hal_list : ∀ f ∈ sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
            fal.isAligned (p_dst.ptr.thin_pointer.addr + f.1.bytes) = true :=
          tupleFieldsAligned_implies T p_dst sizedFields hal_fields
        have hwf_tup : (_root_.MiniRust.Ty.Tuple sizedFields head_s none).Wf T pc.env.prog := by
          rw [← htup_core]; exact hwf_core
        have hsplit_pts := live_place_pts_tuple_split (GF := GF) pc.env p_dst (.own 1)
          (triples.map (fun e => e.2.2.1)) sizedFields head_s hwf_tup hal_list
        icases hsplit_pts.mp $$ Hpts with ⟨%id_m, %off_m, Hmeta, _, Helems, Hgaps⟩
        ihave Helems' := ers_inst_bigSepL2_fields_of_map p_dst sizedFields triples hlen_sft hfield_ty $$ Helems
        let fieldApps := fields_s.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt_s tArgs_s tyApps_s cArgs_s trArgs_s) mConsts_s'
          (buildTraitArgs pc.bundle tyApps_s cArgs_s trArgs_s trArgs_s' rTraits_s'))
        have hmat_list := ers_inst_materialize_tupleFields_fupd ci TermPost wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S
          wit.F_anon wit.llbcAnon F_agg p_dst 0 fieldApps sizedFields τs_d triples us Ps
          (by simp [fieldApps, hlen_fat]) hlen_sft hlen_τdt hlen_us hlen_Ps
          (fun k u hu => by
            have hk_lt : k < us.length := (List.getElem?_eq_some_iff.mp hu).1
            have hF := borShrFracMapOfList_atIdx (us.map wit.F_anon) k (by simpa using hk_lt)
            have hu_get : us[k] = u := List.getElem_eq_of_getElem? hu
            simp only [List.getElem_map, hu_get] at hF
            simpa [F_agg] using hF)
          (fun k f τ_d ti e u P_k hf hτd hti he hu hP => by
            have hk_lt := (List.getElem?_eq_some_iff.mp he).1
            obtain ⟨τ_k, hτk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans (by rw [← hmap_τ, List.length_map]), rfl⟩
            obtain ⟨hc_i, rty_i, sz_i, al_i, hr_i, hty_i, hlay_i⟩ := hf_comp k f τ_d ti hf hτd hti
            have hm := hprop_Ps k e u P_k he (by simpa [us, hmap_v] using hu) hP
            have heq_e := (hτ_k_eq k e τ_k he hτk) ▸ (hτd_eq k τ_k τ_d hτk hτd)
            obtain ⟨_, htr_i, hnc_i, hres_i', _⟩ := hwf.exprWf.compat_resolves_wf τ_d ti hc_i
            rw [hr_i] at hres_i'; cases hres_i'
            have rty_i_wf := TyApp.resolve?_wf pc ctx.κ htr_i hr_i
            have hsz_i : rty_i.pointee.layout.isSized = true := by
              have hl := rty_i_wf.layout_eq; rw [hty_i, hlay_i, Option.some.injEq] at hl
              rw [← hl]; simp [LayoutStrategy.isSized]
            refine ⟨heq_e, hc_i, hfield_ty k f e hf he, rty_i, sz_i, al_i, htr_i, hnc_i, hr_i, hty_i, hlay_i, hsz_i, ?_⟩
            simpa only [hL_p1, hΓ_p1, hΓsb_p1, hS_p1] using hm)
        imod hmat_list $$ [Helems' HP] with ⟨%vs_llbc, %⟨hlen_vl, hbdp_vl, _⟩, Hown_el, Hov_el⟩
        · iframe Helems' HP
        have hown_core := evalTyAppPreds_poly_ownPlace_struct_aligned ctx.κ hr_core hrl_s htrs_s
          hgp_s hadt_s hkind_s hct_s hnone_s hnotBox_s hnotUC_s htup_core ci.γt p_dst vs_llbc
          ⟨by rw [hlen_vl, hlen_sft], by rw [hlen_vl, hlen_fat]⟩ hal_fields
        have hbdp_tup : ∀ C bp it, C.extract? (.tuple vs) = some (.boxDerefPtr bp it) →
            symValCtxLLBC? C (.tuple vs_llbc) = symValCtxLLBC? C (wit_p1.llbcAnon Ω'.freshAnon) := by
          intro C bp it hC
          cases C with
          | tuple ls C' rs =>
            simp only [SymValCtx.extract?] at hC
            split at hC; · cases hC
            have hlen_ext : ls ++ C'.plug (.boxDerefPtr bp it) :: rs = vs := by
              have := (SymValCtx.extract?_eq_some_iff (.tuple ls C' rs) (.tuple vs) (.boxDerefPtr bp it)).mp hC
              simp only [SymValCtx.plug, SymVal.tuple.injEq] at this; exact this.2
            have hk_lt : ls.length < triples.length := by rw [hlen_t, ← hlen_ext]; simp
            obtain ⟨e_k, hek⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt, rfl⟩
            obtain ⟨vl_k, hvlk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_vl.symm, rfl⟩
            obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_us.symm, rfl⟩
            have hw_k : (triples.map Prod.fst)[ls.length]? = some e_k.1 := by simp [List.getElem?_map, hek]
            have he1_eq : e_k.1 = C'.plug (.boxDerefPtr bp it) := by
              have h1 := congrArg (·[ls.length]?) hmap_v
              simp only [List.getElem?_map, hek, Option.map_some] at h1
              have h2 : vs[ls.length]? = some (C'.plug (.boxDerefPtr bp it)) := by rw [← hlen_ext]; simp
              rw [h2, Option.some.injEq] at h1; exact h1
            have hctx_k := hbdp_vl ls.length e_k.1 vl_k u_k hw_k hvlk huk
              (by rw [he1_eq, SymValCtx.extract?_plug])
            rw [hl_p1]; dsimp only [v_llbc_agg, symValCtxLLBC?]
            simp only [hvlk, List.getElem?_map, huk, Option.map_some, Option.bind_some]
            exact hctx_k
          | _ => simp [SymValCtx.extract?] at hC
        imodintro; iexists (.tuple vs_llbc)
        isplitr
        · ipureintro; exact ⟨by simp, by simp [LLBCVal.hasOuterLoan], hbdp_tup, fun _ _ h => by cases h⟩
        isplitl [Hmeta Hown_el Hgaps]
        · iapply (hown_eq ci.γt p_dst (.tuple vs_llbc)).mp
          rw [hown_core]; iexists id_m, off_m
          rw [← htup_core] at Hmeta
          isplitl [Hmeta]; · iexact Hmeta
          isplitl [Hown_el]; · iexact Hown_el
          · iexact Hgaps
        · iapply (hov_eq wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
              (wit_p1.F_anon Ω'.freshAnon) (.tuple vs) (.tuple vs_llbc)).mp
          iapply (OwnValLoanFrac_tuple_iff sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
            (wit_p1.F_anon Ω'.freshAnon) vs τs_d vs_llbc).mpr
          isplitr; · ipureintro; exact ⟨by rw [← hvs_len, hlen_td], by rw [hlen_vl, hlen_t]⟩
          · rw [hF_p1, ← hmap_v]; iexact Hov_el
      · iframe Hbody HPs
  · -- Case 2: Named struct `.adt tref.id rs ts cs trs`
    have hst_orig : structFieldSymTys? krate tref.id rs ts cs trs = some τs :=
      ers_inst_structAdtFields_to_structFieldSymTys hno hst_adt
    have hτ_dest_ex : ∃ rs_d ts_d trs_d fTys_d,
        τ_dest = .adt tref.id rs_d ts_d cs trs_d ∧
        structFieldSymTys? krate tref.id rs_d ts_d cs trs_d = some fTys_d ∧
        fTys_d.length = τs.length ∧
        ∀ k τ₁ τ₂, τs[k]? = some τ₁ → fTys_d[k]? = some τ₂ → τ₁.eqUpToRegions τ₂ = true := by
      have hsh := symTy_eqUpToRegions_iff_regionShapeEq.mp heq_agg_dest
      cases τ_dest <;> unfold RegionShapeEq at hsh <;> simp only [ophShapeErase_scalar, ophShapeErase_tuple,
        ophShapeErase_array, ophShapeErase_slice, ophShapeErase_adt, ophShapeErase_box,
        ophShapeErase_ref, ophShapeErase_rawPtr, ophShapeErase_pattern, ophShapeErase_fnDef,
        ophShapeErase_fnPtr, ophShapeErase_typeVar, ophShapeErase_traitType, ophShapeErase_never] at hsh <;>
        try cases hsh
      injection hsh with hid _ hts_m hcs_m htrs_m
      subst hid hcs_m
      rename_i rs_d ts_d trs_d
      obtain ⟨fTys_d, hst_d, hmap_f⟩ := ers_inst_structFieldSymTys_eqUpToRegions hts_m htrs_m hst_orig
      have hlen_fd : fTys_d.length = τs.length := by
        have := congrArg List.length hmap_f; simp only [List.length_map] at this; exact this.symm
      refine ⟨rs_d, ts_d, trs_d, fTys_d, rfl, hst_d, hlen_fd, fun k τ₁ τ₂ h1 h2 => ?_⟩
      have hm := congrArg (·[k]?) hmap_f
      simp only [List.getElem?_map, h1, h2, Option.map_some, Option.some.injEq] at hm
      exact symTy_eqUpToRegions_iff_regionShapeEq.mpr hm
    rcases hτ_dest_ex with ⟨rs_d, ts_d, trs_d, fTys_d, rfl, hst_d, hlen_fd, hf_eq⟩
    obtain ⟨id_s, tyApps_s, cArgs_s, trArgs_s, rty_core, rTys_s, rTrs_s, declId_s, tArgs_s, cArgs_s', trArgs_s',
        adt_s, fields_s, mConsts_s', rTraits_s', sizedFields, head_s,
        hc_core, htr_core, hnc_core, hr_core, hr_eq_ty, hrl_s, htrs_s, hgp_s, hadt_s, hkind_s, hct_s,
        hnone_s, hnotBox_s, hnotUC_s, htup_core, hsz_core, hwf_core, hnp_core, hlen_sf, hlen_f, hf_comp⟩ :=
      ers_inst_strip_struct_compat hwf hst_d hc_dest
    have hmty_core : rty_core.ty = mTy := (hr_eq_ty rty_dest hr_dest).trans hmty_dest
    have hlen_sft : sizedFields.length = triples.length := by
      rw [← hlen_sf, hlen_fd, ← hmap_τ, List.length_map]
    have hlen_fat : fields_s.length = triples.length := by
      rw [← hlen_f, hlen_fd, ← hmap_τ, List.length_map]
    have hlen_fdt : fTys_d.length = triples.length := by rw [hlen_fd, ← hmap_τ, List.length_map]
    have hfield_ty : ∀ k f e, sizedFields[k]? = some f → triples[k]? = some e → f.2 = e.2.2.2 := by
      intro k f e hf he
      have hk_lt : k < triples.length := (List.getElem?_eq_some_iff.mp he).1
      obtain ⟨τ_d, hτd⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_fdt.symm, rfl⟩
      obtain ⟨τ_k, hτk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans (by rw [← hmap_τ, List.length_map]), rfl⟩
      obtain ⟨fid, hfid⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_fat.symm, rfl⟩
      obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_us.symm, rfl⟩
      obtain ⟨P_k, hPk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_Ps.symm, rfl⟩
      have hfa : (fields_s.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt_s tArgs_s tyApps_s cArgs_s trArgs_s) mConsts_s'
          (buildTraitArgs pc.bundle tyApps_s cArgs_s trArgs_s trArgs_s' rTraits_s')))[k]? =
          some (TyApp.poly fid (mkAdtSubApps pc.bundle adt_s tArgs_s tyApps_s cArgs_s trArgs_s) mConsts_s'
            (buildTraitArgs pc.bundle tyApps_s cArgs_s trArgs_s trArgs_s' rTraits_s')) := by
        simp [List.getElem?_map, hfid]
      obtain ⟨hc_i, rty_i, _, _, hr_i, hty_i, _⟩ := hf_comp k f τ_d _ hf hτd hfa
      have hm := hprop_Ps k e u_k P_k he (by simpa [us, hmap_v] using huk) hPk
      have heq_e := (hτ_k_eq k e τ_k he hτk) ▸ (hf_eq k τ_k τ_d hτk hτd)
      exact ((hm.2.1 τ_d _ rty_i heq_e hc_i hr_i).trans hty_i).symm
    have hwp0 : ([∗list] P ∈ Ps, P) ⊢@{IProp GF}
        WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang
            (.Tuple (triples.map (fun e => e.2.2.1))) mTy).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => [∗list] P ∈ Ps, P }} := by
      rw [← hmty_core, htup_core]
      refine iwp_checkValueDerefLang_tuple (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
        (triples.map (fun e => e.2.2.1)) sizedFields head_s _ _ ?_
      exact ers_inst_checkTupleFieldsDerefLang_of_pending ci TermPost sizedFields triples Ps
        hlen_sft hlen_Ps.symm hfield_ty
        (fun k e P_k he hP =>
          have hk_lt := (List.getElem?_eq_some_iff.mp he).1
          let u_k := us[k]'(hk_lt.trans hlen_us.symm)
          (hprop_Ps k e u_k P_k he (by simp [u_k, us, hmap_v]) hP).2.2.1)
    refine hfinish (.adt tref.id rs_d ts_d cs trs_d) (TyApp.poly id_s tyApps_s cArgs_s trArgs_s) rty_core
      (symTy_eqUpToRegions_symm heq_agg_dest) hc_core htr_core hnc_core hr_core hmty_core hsz_core
      (hmty_core ▸ hwf_core) _ hwp0 ?_ $$ [Hbody HPs]
    intro wit_p1 hL_p1 hΓ_p1 hΓsb_p1 hS_p1 hF_p1 hl_p1
    refine ⟨?_, ?_⟩
    · intro p_dst τ_dst t_dst rty_dst heq_d hc_d htr_d hnc_d hr_d hty_d hsz_d
      obtain ⟨_, _, hown_eq, _, _, _, hov_eq⟩ :=
        hwf.exprWf.compat_eqUpToRegions heq_d hc_core hc_d hr_core hr_d
      iintro ⟨Hpts, HP⟩
      rw [← hmty_core, htup_core] at Hpts
      ihave %hal_p := live_place_pts_tuple_aligned pc.env p_dst (.own 1)
        (.Tuple (triples.map (fun e => e.2.2.1))) sizedFields head_s $$ Hpts
      have hnp_t : NonPackedTy T (.Tuple sizedFields head_s none) = true := by rw [← htup_core]; exact hnp_core
      have hal_fields := tupleFieldsAligned_of_nonPacked T p_dst sizedFields head_s hnp_t hal_p
      have hal_list : ∀ f ∈ sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
          fal.isAligned (p_dst.ptr.thin_pointer.addr + f.1.bytes) = true :=
        tupleFieldsAligned_implies T p_dst sizedFields hal_fields
      have hwf_tup : (_root_.MiniRust.Ty.Tuple sizedFields head_s none).Wf T pc.env.prog := by
        rw [← htup_core]; exact hwf_core
      have hsplit_pts := live_place_pts_tuple_split (GF := GF) pc.env p_dst (.own 1)
        (triples.map (fun e => e.2.2.1)) sizedFields head_s hwf_tup hal_list
      icases hsplit_pts.mp $$ Hpts with ⟨%id_m, %off_m, Hmeta, _, Helems, Hgaps⟩
      ihave Helems' := ers_inst_bigSepL2_fields_of_map p_dst sizedFields triples hlen_sft hfield_ty $$ Helems
      let fieldApps := fields_s.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt_s tArgs_s tyApps_s cArgs_s trArgs_s) mConsts_s'
        (buildTraitArgs pc.bundle tyApps_s cArgs_s trArgs_s trArgs_s' rTraits_s'))
      have hmat_list := ers_inst_materialize_tupleFields_fupd ci TermPost wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S
        wit.F_anon wit.llbcAnon F_agg p_dst 0 fieldApps sizedFields fTys_d triples us Ps
        (by simp [fieldApps, hlen_fat]) hlen_sft hlen_fdt hlen_us hlen_Ps
        (fun k u hu => by
          have hk_lt : k < us.length := (List.getElem?_eq_some_iff.mp hu).1
          have hF := borShrFracMapOfList_atIdx (us.map wit.F_anon) k (by simpa using hk_lt)
          have hu_get : us[k] = u := List.getElem_eq_of_getElem? hu
          simp only [List.getElem_map, hu_get] at hF
          simpa [F_agg] using hF)
        (fun k f τ_d ti e u P_k hf hτd hti he hu hP => by
          have hk_lt := (List.getElem?_eq_some_iff.mp he).1
          obtain ⟨τ_k, hτk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans (by rw [← hmap_τ, List.length_map]), rfl⟩
          obtain ⟨hc_i, rty_i, sz_i, al_i, hr_i, hty_i, hlay_i⟩ := hf_comp k f τ_d ti hf hτd hti
          have hm := hprop_Ps k e u P_k he (by simpa [us, hmap_v] using hu) hP
          have heq_e := (hτ_k_eq k e τ_k he hτk) ▸ (hf_eq k τ_k τ_d hτk hτd)
          obtain ⟨_, htr_i, hnc_i, hres_i', _⟩ := hwf.exprWf.compat_resolves_wf τ_d ti hc_i
          rw [hr_i] at hres_i'; cases hres_i'
          have rty_i_wf := TyApp.resolve?_wf pc ctx.κ htr_i hr_i
          have hsz_i : rty_i.pointee.layout.isSized = true := by
            have hl := rty_i_wf.layout_eq; rw [hty_i, hlay_i, Option.some.injEq] at hl
            rw [← hl]; simp [LayoutStrategy.isSized]
          refine ⟨heq_e, hc_i, hfield_ty k f e hf he, rty_i, sz_i, al_i, htr_i, hnc_i, hr_i, hty_i, hlay_i, hsz_i, ?_⟩
          simpa only [hL_p1, hΓ_p1, hΓsb_p1, hS_p1] using hm)
      imod hmat_list $$ [Helems' HP] with ⟨%vs_llbc, %⟨hlen_vl, hbdp_vl, _⟩, Hown_el, Hov_el⟩
      · iframe Helems' HP
      have hown_core := evalTyAppPreds_poly_ownPlace_struct_aligned ctx.κ hr_core hrl_s htrs_s
        hgp_s hadt_s hkind_s hct_s hnone_s hnotBox_s hnotUC_s htup_core ci.γt p_dst vs_llbc
        ⟨by rw [hlen_vl, hlen_sft], by rw [hlen_vl, hlen_fat]⟩ hal_fields
      have hbdp_tup : ∀ C bp it, C.extract? (.tuple vs) = some (.boxDerefPtr bp it) →
          symValCtxLLBC? C (.tuple vs_llbc) = symValCtxLLBC? C (wit_p1.llbcAnon Ω'.freshAnon) := by
        intro C bp it hC
        cases C with
        | tuple ls C' rs =>
          simp only [SymValCtx.extract?] at hC
          split at hC; · cases hC
          have hlen_ext : ls ++ C'.plug (.boxDerefPtr bp it) :: rs = vs := by
            have := (SymValCtx.extract?_eq_some_iff (.tuple ls C' rs) (.tuple vs) (.boxDerefPtr bp it)).mp hC
            simp only [SymValCtx.plug, SymVal.tuple.injEq] at this; exact this.2
          have hk_lt : ls.length < triples.length := by rw [hlen_t, ← hlen_ext]; simp
          obtain ⟨e_k, hek⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt, rfl⟩
          obtain ⟨vl_k, hvlk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_vl.symm, rfl⟩
          obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_us.symm, rfl⟩
          have hw_k : (triples.map Prod.fst)[ls.length]? = some e_k.1 := by simp [List.getElem?_map, hek]
          have he1_eq : e_k.1 = C'.plug (.boxDerefPtr bp it) := by
            have h1 := congrArg (·[ls.length]?) hmap_v
            simp only [List.getElem?_map, hek, Option.map_some] at h1
            have h2 : vs[ls.length]? = some (C'.plug (.boxDerefPtr bp it)) := by rw [← hlen_ext]; simp
            rw [h2, Option.some.injEq] at h1; exact h1
          have hctx_k := hbdp_vl ls.length e_k.1 vl_k u_k hw_k hvlk huk
            (by rw [he1_eq, SymValCtx.extract?_plug])
          rw [hl_p1]; dsimp only [v_llbc_agg, symValCtxLLBC?]
          simp only [hvlk, List.getElem?_map, huk, Option.map_some, Option.bind_some]
          exact hctx_k
        | _ => simp [SymValCtx.extract?] at hC
      imodintro; iexists (.tuple vs_llbc)
      isplitr
      · ipureintro; exact ⟨by simp, by simp [LLBCVal.hasOuterLoan], hbdp_tup, fun _ _ h => by cases h⟩
      isplitl [Hmeta Hown_el Hgaps]
      · iapply (hown_eq ci.γt p_dst (.tuple vs_llbc)).mp
        rw [hown_core]; iexists id_m, off_m
        rw [← htup_core] at Hmeta
        isplitl [Hmeta]; · iexact Hmeta
        isplitl [Hown_el]; · iexact Hown_el
        · iexact Hgaps
      · iapply (hov_eq wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
            (wit_p1.F_anon Ω'.freshAnon) (.tuple vs) (.tuple vs_llbc)).mp
        iapply (OwnValLoanFrac_struct_iff sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
          (wit_p1.F_anon Ω'.freshAnon) vs tref.id rs_d ts_d cs trs_d vs_llbc hst_d).mpr
        isplitr; · ipureintro; exact ⟨by rw [← hvs_len, hlen_fd], by rw [hlen_vl, hlen_t]⟩
        · rw [hF_p1, ← hmap_v]; iexact Hov_el
    · intro hd
      cases hvs_e : vs with
      | cons _ _ => rw [hvs_e] at hd; simp [isDirectModeBPending] at hd
      | nil =>
        have htri0 : triples = [] := by cases triples with | nil => rfl | cons _ _ => simp [hvs_e] at hmap_v
        have hf0 : fields_s = [] := by cases fields_s with | nil => rfl | cons _ _ => rw [htri0] at hlen_fat; simp at hlen_fat
        have hτ0 : fTys_d = [] := by cases fTys_d with | nil => rfl | cons _ _ => rw [htri0] at hlen_fdt; simp at hlen_fdt
        subst htri0; subst hf0; subst hτ0
        have hunit_ll : v_llbc_agg = .unit := by simp [v_llbc_agg, us, pendingSlotIds, hvs_e, LLBCVal.unit]
        have hkind0 : adt_s.kind = .Struct [] := hkind_s
        refine ⟨by rw [hunit_ll]; rfl, by rw [hunit_ll]; rfl, Or.inr (by rw [hunit_ll]; rfl), emp, ?_, ?_⟩
        · iintro ⟨Hc_u, Hna_u, _⟩
          rw [← hmty_core, htup_core]
          refine iwp_checkValueDerefLang_tuple (threadWP pc.env TermPost) NoErrPost ci.tid pc.env [] sizedFields head_s _ _ ?_ $$ [Hc_u Hna_u]
          have hsf0 : sizedFields = [] := by cases sizedFields with | nil => rfl | cons _ _ => simp at hlen_sft
          subst hsf0
          have hnil_w := iwp_checkTupleFieldsDerefLang_nil (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
            iprop(concretizesApp ctx.κ (TyApp.poly id_s tyApps_s cArgs_s trArgs_s) v_llbc_agg (.Tuple []) 64 ∗
              (evalTyAppPreds ctx.κ (TyApp.poly id_s tyApps_s cArgs_s trArgs_s)).ownNoAddr ci.γt v_llbc_agg ∗ emp)
          iapply hnil_w; iframe Hc_u Hna_u; itrivial
        · obtain ⟨hc_emp, hna_emp⟩ := ers_inst_unit_struct_modeB_emp hwf hr_core hrl_s htrs_s hgp_s
            hadt_s hkind0 hct_s hnone_s hnotBox_s hnotUC_s htup_core (γt := ci.γt)
          iintro ⟨#Hvv, _⟩; rw [hunit_ll]
          isplitr; · iapply hc_emp; rw [hmty_core]; iexact Hvv
          isplitr; · iapply hna_emp; itrivial
          isplitr
          · iapply (OwnValLoanFrac_struct_iff sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
              (wit_p1.F_anon Ω'.freshAnon) [] tref.id rs_d ts_d cs trs_d [] hst_d).mpr
            isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            · iapply (OwnValLoanFracList_nil_iff sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
                (wit_p1.F_anon Ω'.freshAnon) 0).mpr; itrivial
          · itrivial

theorem ers_inst_aggregateEnum_repack_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (hcompat : CrateBundleCompat krate sc.opaqueAdts ctx.ptrSize pc.bundle)
    (hno : NoAliasDecls krate)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {s₀ s₁ : SymId} {Ω : SymState} {ops : List MiniRust.LLBC.Operand}
    (vd : VariantDecl) (fieldTys : List SymTy)
    {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × rightProdType (fieldTys.map sc.ctx.carrier))}
    {destTy : MiniRust.LLBC.Ty} {vals : List PolyValueExpr} {tyId1 : PolyTyId}
    (fr : StackFrame (BasicMem T)) (Ω' : SymState) (env' : SymExecEnv sc.ctx)
    (triples : List (PendingEntry T)) (vs : List SymVal)
    (tref : TypeDeclRef) (vid : VariantId)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (tyId2 : PolyTyId) (disc : Int) (mEnumTy : _root_.MiniRust.Ty)
    (hstab : CharonExtPinExprStable sc extHook)
    (htb : tref.builtin = none) (hnop : sc.opaqueAdts.contains tref.id = false)
    (hadt_ty : (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel (.Adt tref) 0).map (·.substRegion RegionVar.normalizeSig) =
      some (.adt tref.id rs ts cs trs))
    (hops : EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω ops vs fieldTys Ω' it_ops)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle (.Aggregate (.Adt tref (some vid) none) ops) destTy
      (.Variant tref.id vid (.Tuple vals tyId1) tyId2))
    (hty : TyLowers ctx.krate ctx.ptrSize pc.bundle destTy tyId2)
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.adt tref.id rs ts cs trs))
    (hmap_v : triples.map Prod.fst = vs) (hmap_τ : triples.map (fun e => e.2.1) = fieldTys)
    (henum : enumAdtVariantFields? krate sc.opaqueAdts tref.id rs ts cs trs vid none sc.ctx.aliasFuel =
      some (vd, fieldTys))
    (hres : resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId2 = .ok mEnumTy)
    (hdisc : variantDiscriminant? pc.bundle tref.id vid = .ok disc) :
    CharonSimInvPending sc ci TermPost extPin fr Ω' triples env' extHook -∗
    val_valid T pc.env (.Variant disc (.Tuple (triples.map (fun e => e.2.2.1)))) mEnumTy -∗
    CharonSimInvPending sc ci TermPost extPin fr Ω'
      [(.variant tref.id vid vd.discriminant.value vs, .adt tref.id rs ts cs trs,
        .Variant disc (.Tuple (triples.map (fun e => e.2.2.1))), mEnumTy)] env' extHook := by
  have hdisc_eq : vd.discriminant.value = disc :=
    ers_inst_enum_disc_eq hwf hcompat henum hdisc hty hres hdest
  have henum_orig : enumVariantFieldSymTys? krate tref.id vid vd.discriminant.value rs ts cs trs = some fieldTys :=
    ers_inst_enumAdtVariantFields_to_enumVariantFieldSymTys hno henum hdisc_eq
  obtain ⟨τ_dest, rty_dest, heq_agg_dest, hc_dest, htr_dest, hnc_dest, hr_dest, hmty_dest, hwf_dest⟩ :=
    ers_inst_destTy_compat hwf hty hres hdest
  have hvs_len : vs.length = fieldTys.length := by
    have hl1 : triples.length = vs.length := by rw [← hmap_v, List.length_map]
    have hl2 : triples.length = fieldTys.length := by rw [← hmap_τ, List.length_map]
    exact hl1.symm.trans hl2
  have hτ_dest_ex : ∃ rs_d ts_d trs_d vTys_d,
      τ_dest = .adt tref.id rs_d ts_d cs trs_d ∧
      enumVariantFieldSymTys? krate tref.id vid vd.discriminant.value rs_d ts_d cs trs_d = some vTys_d ∧
      vTys_d.length = fieldTys.length ∧
      ∀ k τ₁ τ₂, fieldTys[k]? = some τ₁ → vTys_d[k]? = some τ₂ → τ₁.eqUpToRegions τ₂ = true := by
    have hsh := symTy_eqUpToRegions_iff_regionShapeEq.mp heq_agg_dest
    cases τ_dest <;> unfold RegionShapeEq at hsh <;> simp only [ophShapeErase_scalar, ophShapeErase_tuple,
      ophShapeErase_array, ophShapeErase_slice, ophShapeErase_adt, ophShapeErase_box,
      ophShapeErase_ref, ophShapeErase_rawPtr, ophShapeErase_pattern, ophShapeErase_fnDef,
      ophShapeErase_fnPtr, ophShapeErase_typeVar, ophShapeErase_traitType, ophShapeErase_never] at hsh <;>
      try cases hsh
    injection hsh with hid _ hts_m hcs_m htrs_m
    subst hid hcs_m
    rename_i rs_d ts_d trs_d
    obtain ⟨vTys_d, he_d, hmap_f⟩ := ers_inst_enumVariantFieldSymTys_eqUpToRegions hts_m htrs_m henum_orig
    have hlen_vd : vTys_d.length = fieldTys.length := by
      have := congrArg List.length hmap_f; simp only [List.length_map] at this; exact this.symm
    refine ⟨rs_d, ts_d, trs_d, vTys_d, rfl, he_d, hlen_vd, fun k τ₁ τ₂ h1 h2 => ?_⟩
    have hm := congrArg (·[k]?) hmap_f
    simp only [List.getElem?_map, h1, h2, Option.map_some, Option.some.injEq] at hm
    exact symTy_eqUpToRegions_iff_regionShapeEq.mpr hm
  rcases hτ_dest_ex with ⟨rs_d, ts_d, trs_d, vTys_d, rfl, henum_d, hlen_vd, hv_eq⟩
  obtain ⟨id_s, tyApps_s, cArgs_s, trArgs_s, rty_core, rTys_s, rTrs_s, declId_s, tArgs_s, cArgs_s', trArgs_s',
      adt_s, variants_s, mConsts_s', rTraits_s', vmap_s, dt_s, disc_m, size_s, align_s,
      vName_s, vFields_s, var_s, vSized_s, vHead_s,
      hc_core, htr_core, hnc_core, hr_core, hr_eq_ty, hrl_s, htrs_s, hgp_s, hadt_s, hkind_s, hct_s,
      hnone_s, hnotBox_s, hnotUC_s, henum_ty, hsz_core, hwf_core, hnp_core,
      hvf_s, hvm_s, hvty_s, hlen_vsf, hlen_vf, hf_comp⟩ :=
    ers_inst_strip_enum_compat hwf henum_d hc_dest
  have hmty_core : rty_core.ty = mEnumTy := (hr_eq_ty rty_dest hr_dest).trans hmty_dest
  have hwf_enum : (_root_.MiniRust.Ty.Enum vmap_s dt_s disc_m size_s align_s).Wf T pc.env.prog := by
    rw [← henum_ty]; exact hwf_core
  have hvm_disc : vmap_s.get disc = some var_s := hdisc_eq ▸ hvm_s
  have hvf_disc : variants_s.find? (fun (_, vd', _) => vd' == disc) = some (vName_s, disc, vFields_s) :=
    hdisc_eq ▸ hvf_s
  iintro ⟨%hNoUb, ⟨%wit, Hbody, Hpend⟩, Hpool, Hext⟩ #Hvv_agg
  icases ers_inst_pendingRuntimeMatch_extract hwf ci TermPost wit.L wit.Γ wit.Γ_symB wit.S
      wit.anonTy? wit.anonApp? wit.F_anon wit.llbcAnon Ω' triples $$ Hpend with
    ⟨%Ps, %⟨hlen_Ps, hprop_Ps⟩, Hpend_items⟩
  have hlen_t : triples.length = vs.length := by rw [← hmap_v, List.length_map]
  let us := pendingSlotIds Ω' vs
  have hlen_us : us.length = triples.length := by simp [us, hlen_t]
  have hlen_vsft : vSized_s.length = triples.length := by rw [← hlen_vsf, hlen_vd, ← hmap_τ, List.length_map]
  have hlen_vfat : vFields_s.length = triples.length := by rw [← hlen_vf, hlen_vd, ← hmap_τ, List.length_map]
  have hlen_vdt : vTys_d.length = triples.length := by rw [hlen_vd, ← hmap_τ, List.length_map]
  have hwf_p0 : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnons Ω' (triples.map Prod.fst)) := by
    unfold CharonStateInterpBodyPending at Hbody; icases Hbody with ⟨%hwf0, _⟩; exact hwf0
  have hvalsWF : ∀ w ∈ vs, ValWF krate false w := fun w hw => by
    rw [← hmap_v] at hw
    obtain ⟨u_w, hu_w⟩ := (pushPendingAnons_exists_anon_iff Ω' (triples.map Prod.fst) w).mpr (Or.inr hw)
    exact hwf_p0.partialWF.anonsWF u_w w hu_w
  have hshape := ers_inst_enum_variantShapeOk hvs_len.symm henum
  have hwf_next : StateWF krate sc.opaqueAdts sc.ext
      (pushPendingAnon Ω' (.variant tref.id vid vd.discriminant.value vs)) := by
    have h0 : StateWFWithPending krate sc.opaqueAdts sc.ext Ω' (triples.map Prod.fst) := hwf_p0
    rw [hmap_v] at h0
    exact h0.repack_tail ((ValWF.variant_iff tref.id vid vd.discriminant.value vs).mpr ⟨hshape, hvalsWF⟩)
      (fun _ => by simp [mutLoansInVal, collectInVal_variant])
      (fun _ => by simp [mutBorrowsInVal, collectInVal_variant])
      (fun _ => by simp [shrLoansInVal, collectInVal_variant])
      (fun _ => by simp [shrBorrowsInVal, collectInVal_variant])
      (fun _ => by simp [resBorrowsInVal, collectInVal_variant])
      (fun _ => by simp [symsInVal, collectInVal_variant])
      (fun σ ρ => symVal_countSymBRegion_variant tref.id vid vd.discriminant.value vs σ ρ)
  have hall_nl : ∀ w ∈ vs, w.hasLoans = false := fun w hw => by
    rw [← hmap_v] at hw
    obtain ⟨k, hkm⟩ := List.mem_iff_getElem?.mp hw
    have hk_lt : k < triples.length := by simpa using (List.getElem?_eq_some_iff.mp hkm).1
    obtain ⟨e_k, hek⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt, rfl⟩
    obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_us.symm, rfl⟩
    obtain ⟨P_k, hPk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_Ps.symm, rfl⟩
    have hm := hprop_Ps k e_k u_k P_k hek (by simpa [us, hmap_v] using huk) hPk
    have he_w : e_k.1 = w := by simp [List.getElem?_map, hek] at hkm; exact hkm
    exact he_w ▸ hm.1
  have hv_nl : (SymVal.variant tref.id vid vd.discriminant.value vs).hasLoans = false := by
    rw [SymVal.hasLoans, List.any_eq_false]
    intro ⟨w, hw⟩ _; exact hall_nl w hw
  let F_agg : BorShrFracMap := borShrFracMapOfList (us.map wit.F_anon)
  have hsum_phys : ∀ owns L ℓ_p,
      valShrFracSum owns L F_agg ℓ_p (.variant tref.id vid vd.discriminant.value vs) +
        valSymBShrFracSum owns wit.Γ_symB L ℓ_p (.variant tref.id vid vd.discriminant.value vs) =
        ((us.zip vs).map fun (u, w) =>
          valShrFracSum owns L (wit.F_anon u) ℓ_p w + valSymBShrFracSum owns wit.Γ_symB L ℓ_p w).sum := by
    intro owns L ℓ_p
    rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    simpa [F_agg] using (ers_inst_pack_frac_sums owns L wit.Γ_symB wit.F_anon us vs (by simp [us])).1 ℓ_p
  have hsum_sym : ∀ owns ℓ_r,
      valShrFracSum owns id F_agg ℓ_r (.variant tref.id vid vd.discriminant.value vs) +
        valSymBShrFracSum owns wit.Γ_symB id ℓ_r (.variant tref.id vid vd.discriminant.value vs) =
        ((us.zip vs).map fun (u, w) =>
          valShrFracSum owns id (wit.F_anon u) ℓ_r w + valSymBShrFracSum owns wit.Γ_symB id ℓ_r w).sum := by
    intro owns ℓ_r
    rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    simpa [F_agg] using (ers_inst_pack_frac_sums owns id wit.Γ_symB wit.F_anon us vs (by simp [us])).1 ℓ_r
  have hsum_res : ∀ owns ℓ_v,
      valResFracSum owns id F_agg ℓ_v (.variant tref.id vid vd.discriminant.value vs) =
        ((us.zip vs).map fun (u, w) => valResFracSum owns id (wit.F_anon u) ℓ_v w).sum := by
    intro owns ℓ_v
    rw [valResFracSum.eq_def]
    simpa [F_agg] using (ers_inst_pack_frac_sums owns id wit.Γ_symB wit.F_anon us vs (by simp [us])).2.1 ℓ_v
  have hsum_sb : ∀ owns L ℓ_p,
      valSymBShrFracSum owns wit.Γ_symB L ℓ_p (.variant tref.id vid vd.discriminant.value vs) =
        (vs.map fun w => valSymBShrFracSum owns wit.Γ_symB L ℓ_p w).sum := by
    intro owns L ℓ_p
    rw [valSymBShrFracSum.eq_def]
    exact (ers_inst_pack_frac_sums owns L wit.Γ_symB wit.F_anon us vs (by simp [us])).2.2 ℓ_p
  let v_llbc_agg : LLBCVal := LLBCVal.variant disc (us.map wit.llbcAnon)
  have hllbc_ne_bot : v_llbc_agg ≠ .bot := by simp [v_llbc_agg]
  have hllbc_no_outer : v_llbc_agg.hasOuterLoan = false := by simp [v_llbc_agg, LLBCVal.hasOuterLoan]
  have hllbc_bdp : ∀ (C : SymValCtx) (bp : SymPlace) (it : SymTy),
      C.extract? (.variant tref.id vid vd.discriminant.value vs) = some (.boxDerefPtr bp it) →
      ∃ (u_k : LLBC.Unnamed) (C_k : SymValCtx),
        (SymHole.anonHole u_k C_k).read? (pushPendingAnons Ω' vs) = some (.boxDerefPtr bp it) ∧
        symValCtxLLBC? C v_llbc_agg = symValCtxLLBC? C_k (wit.llbcAnon u_k) := by
    intro C bp it hC
    cases C with
    | variant tid_c vid_c disc_c ls C' rs =>
      simp only [SymValCtx.extract?] at hC
      split at hC; · cases hC
      have hlen_ext : ls ++ C'.plug (.boxDerefPtr bp it) :: rs = vs ∧
          tid_c = tref.id ∧ vid_c = vid ∧ disc_c = vd.discriminant.value := by
        have := (SymValCtx.extract?_eq_some_iff (.variant tid_c vid_c disc_c ls C' rs)
          (.variant tref.id vid vd.discriminant.value vs) (.boxDerefPtr bp it)).mp hC
        simp only [SymValCtx.plug, SymVal.variant.injEq] at this
        exact ⟨this.2.2.2, this.1, this.2.1, this.2.2.1⟩
      rcases hlen_ext with ⟨hlen_ext, _, _, hdc⟩
      have hk_lt : ls.length < vs.length := by rw [← hlen_ext]; simp
      obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans (by simp [us]), rfl⟩
      have hvs_k : vs[ls.length]? = some (C'.plug (.boxDerefPtr bp it)) := by rw [← hlen_ext]; simp
      have hus_get : (SymHole.anonHole u_k C').read? (pushPendingAnons Ω' vs) = some (.boxDerefPtr bp it) := by
        simp only [SymHole.read?, pushPendingAnons_getAnon?_at_idx Ω' vs ls.length u_k _ huk hvs_k,
          SymValCtx.extract?_plug]
      refine ⟨u_k, C', hus_get, ?_⟩
      simp [v_llbc_agg, symValCtxLLBC?, hdc, hdisc_eq, huk]
    | _ => simp [SymValCtx.extract?] at hC
  have hτ_k_eq : ∀ k (e : PendingEntry T) τ_k, triples[k]? = some e → fieldTys[k]? = some τ_k → e.2.1 = τ_k := by
    intro k e τ_k he hτ
    have hm := congrArg (·[k]?) hmap_τ
    simp only [List.getElem?_map, he, Option.map_some, hτ, Option.some.injEq] at hm
    exact hm
  have hfield_ty : ∀ k f e, vSized_s[k]? = some f → triples[k]? = some e → f.2 = e.2.2.2 := by
    intro k f e hf he
    have hk_lt : k < triples.length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨τ_d, hτd⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_vdt.symm, rfl⟩
    obtain ⟨τ_k, hτk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans (by rw [← hmap_τ, List.length_map]), rfl⟩
    obtain ⟨fid, hfid⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_vfat.symm, rfl⟩
    obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_us.symm, rfl⟩
    obtain ⟨P_k, hPk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_Ps.symm, rfl⟩
    have hfa : (vFields_s.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt_s tArgs_s tyApps_s cArgs_s trArgs_s) mConsts_s'
        (buildTraitArgs pc.bundle tyApps_s cArgs_s trArgs_s trArgs_s' rTraits_s')))[k]? =
        some (TyApp.poly fid (mkAdtSubApps pc.bundle adt_s tArgs_s tyApps_s cArgs_s trArgs_s) mConsts_s'
          (buildTraitArgs pc.bundle tyApps_s cArgs_s trArgs_s trArgs_s' rTraits_s')) := by
      simp [List.getElem?_map, hfid]
    obtain ⟨hc_i, rty_i, _, _, hr_i, hty_i, _⟩ := hf_comp k f τ_d _ hf hτd hfa
    have hm := hprop_Ps k e u_k P_k he (by simpa [us, hmap_v] using huk) hPk
    have heq_e := (hτ_k_eq k e τ_k he hτk) ▸ (hv_eq k τ_k τ_d hτk hτd)
    exact ((hm.2.1 τ_d _ rty_i heq_e hc_i hr_i).trans hty_i).symm
  ihave HPs := ers_inst_split_pending_Ps triples Ps hlen_Ps $$ Hpend_items
  rw [← hmap_v] at Hbody
  ihave Hpack := ers_inst_pack_pending_bodyPending ci.γt ci.γf fr F_agg wit extHook hstab hall_nl hv_nl hwf_next
    (fun σ => by simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists])
    (fun s hs => by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hs; exact hs)
    (fun σ τ₀ hs => by cases hs with | variant hm ht => exact ⟨_, hm, ht⟩)
    (fun σ τ₀ hs => by cases hs with | variant hm ht => exact ⟨_, hm, ht⟩)
    (fun ℓ _ hs => by cases hs with | variant hm ht => exact ⟨_, hm, ht⟩)
    (fun ℓ _ hs => by cases hs with | variant hm ht => exact ⟨_, hm, ht⟩)
    (fun ℓ => by simp only [SymVal.containsBorrowShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists])
    (fun ℓ => by simp only [SymVal.containsBorrowRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists])
    (fun ℓ => by simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists])
    (fun bp hbp => by
      rw [boxDerefPtrPlacesInVal.eq_def] at hbp
      simp only [List.mem_flatMap, List.mem_attach, _root_.true_and, Subtype.exists] at hbp; exact hbp)
    hllbc_bdp hsum_phys hsum_sym hsum_res hsum_sb (v_llbc := v_llbc_agg)
    (τ_agg := .adt tref.id rs_d ts_d cs trs_d) (t_agg := TyApp.poly id_s tyApps_s cArgs_s trArgs_s) $$ Hbody
  icases Hpack with ⟨%wit_p1, %⟨hL_p1, hΓ_p1, hΓsb_p1, hvsb_p1, hS_p1, hτ_p1, ht_p1, hl_p1, hF_p1, _⟩, Hbody_p1⟩
  let u_agg := Ω'.freshAnon
  let P_agg : IProp GF := iprop([∗list] P ∈ Ps, P)
  have hwp_agg : P_agg ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang
          (.Variant disc (.Tuple (triples.map (fun e => e.2.2.1)))) mEnumTy).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => P_agg }} := by
    rw [← hmty_core, henum_ty]
    refine iwp_checkValueDerefLang_enum (threadWP pc.env TermPost) NoErrPost ci.tid pc.env disc
      (.Tuple (triples.map (fun e => e.2.2.1))) vmap_s dt_s disc_m size_s align_s
      var_s.ty var_s.tagger P_agg _ hvm_disc ?_
    rw [hvty_s]
    refine iwp_checkValueDerefLang_tuple (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
      (triples.map (fun e => e.2.2.1)) vSized_s vHead_s P_agg _ ?_
    exact ers_inst_checkTupleFieldsDerefLang_of_pending ci TermPost vSized_s triples Ps
      hlen_vsft hlen_Ps.symm hfield_ty
      (fun k e P_k he hP =>
        have hk_lt := (List.getElem?_eq_some_iff.mp he).1
        let u_k := us[k]'(hk_lt.trans hlen_us.symm)
        (hprop_Ps k e u_k P_k he (by simp [u_k, us, hmap_v]) hP).2.2.1)
  have hmat_agg : ∀ (p_dst : MrPlace) (τ_dst : SymTy) (t_dst : TyApp) (rty_dst : ResolvedTy),
      (.adt tref.id rs_d ts_d cs trs_d : SymTy).eqUpToRegions τ_dst = true →
      SymTyAppCompat sc.env τ_dst t_dst →
      TyApp.TraitRefsWf T pc.env.prog t_dst →
      TyAppNoCycleStubs t_dst →
      TyApp.resolve? T pc ctx.κ t_dst false 64 = .ok rty_dst →
      rty_dst.ty = mEnumTy →
      rty_dst.pointee.layout.isSized = true →
      (iprop(live_place_pts T pc.env p_dst (.own 1)
          (.Variant disc (.Tuple (triples.map (fun e => e.2.2.1)))) mEnumTy ∗ P_agg) ⊢@{IProp GF}
        |={⊤}=> ∃ v_llbc' : LLBCVal,
          ⌜v_llbc' ≠ .bot ∧
            v_llbc'.hasOuterLoan = false ∧
            (∀ C bp it, C.extract? (.variant tref.id vid vd.discriminant.value vs) = some (.boxDerefPtr bp it) →
              symValCtxLLBC? C v_llbc' = symValCtxLLBC? C (wit_p1.llbcAnon u_agg)) ∧
            (∀ p_h v_in, v_llbc' = .box p_h v_in →
              (∃ inner_s, SymVal.variant tref.id vid vd.discriminant.value vs = .box inner_s) ∨
              (∃ σ ty_b, SymVal.variant tref.id vid vd.discriminant.value vs = .sym σ ty_b) ∨
              (∃ σ ty_b, SymVal.variant tref.id vid vd.discriminant.value vs = .symB σ ty_b))⌝ ∗
          (evalTyAppPreds ctx.κ t_dst).ownPlace ci.γt p_dst v_llbc' ∗
          OwnValLoanFrac sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
            (wit_p1.F_anon u_agg) (.variant tref.id vid vd.discriminant.value vs) τ_dst v_llbc') := by
    intro p_dst τ_dst t_dst rty_dst heq_d hc_d htr_d hnc_d hr_d hty_d hsz_d
    obtain ⟨_, _, hown_eq, _, _, _, hov_eq⟩ :=
      hwf.exprWf.compat_eqUpToRegions heq_d hc_core hc_d hr_core hr_d
    iintro ⟨Hpts, HP⟩
    rw [← hmty_core, henum_ty] at Hpts
    ihave %hal_p := live_place_pts_enum_aligned pc.env p_dst (.own 1)
      (.Variant disc (.Tuple (triples.map (fun e => e.2.2.1)))) vmap_s dt_s disc_m size_s align_s $$ Hpts
    have hnp_e : NonPackedTy T (.Enum vmap_s dt_s disc_m size_s align_s) = true := by
      rw [← henum_ty]; exact hnp_core
    have hspl := enumVariant_splittable_of_nonPacked T p_dst vmap_s dt_s disc_m size_s align_s
      disc var_s vSized_s vHead_s hnp_e hal_p hvm_disc hvty_s
    rw [Bool.and_eq_true] at hspl
    rcases hspl with ⟨hdisj_s, hal_s⟩
    have hsplit_pts := live_place_pts_enum_fields_split (GF := GF) pc.env p_dst disc
      (triples.map (fun e => e.2.2.1)) vmap_s dt_s disc_m size_s align_s var_s vSized_s vHead_s
      hwf_enum hvm_disc hvty_s hdisj_s hal_s
    icases hsplit_pts.mp $$ Hpts with ⟨%id_m, %off_m, Hmeta, _, Helems, Htag, Hgaps⟩
    ihave Helems' := ers_inst_bigSepL2_fields_of_map p_dst vSized_s triples hlen_vsft hfield_ty $$ Helems
    let vFieldApps := vFields_s.map (fun fid => TyApp.poly fid
      (mkAdtSubApps pc.bundle adt_s tArgs_s tyApps_s cArgs_s trArgs_s) mConsts_s'
      (buildTraitArgs pc.bundle tyApps_s cArgs_s trArgs_s trArgs_s' rTraits_s'))
    have hmat_list := ers_inst_materialize_tupleFields_fupd ci TermPost wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S
      wit.F_anon wit.llbcAnon F_agg p_dst 0 vFieldApps vSized_s vTys_d triples us Ps
      (by simp [vFieldApps, hlen_vfat]) hlen_vsft hlen_vdt hlen_us hlen_Ps
      (fun k u hu => by
        have hk_lt : k < us.length := (List.getElem?_eq_some_iff.mp hu).1
        have hF := borShrFracMapOfList_atIdx (us.map wit.F_anon) k (by simpa using hk_lt)
        have hu_get : us[k] = u := List.getElem_eq_of_getElem? hu
        simp only [List.getElem_map, hu_get] at hF
        simpa [F_agg] using hF)
      (fun k f τ_d ti e u P_k hf hτd hti he hu hP => by
        have hk_lt := (List.getElem?_eq_some_iff.mp he).1
        obtain ⟨τ_k, hτk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans (by rw [← hmap_τ, List.length_map]), rfl⟩
        obtain ⟨hc_i, rty_i, sz_i, al_i, hr_i, hty_i, hlay_i⟩ := hf_comp k f τ_d ti hf hτd hti
        have hm := hprop_Ps k e u P_k he (by simpa [us, hmap_v] using hu) hP
        have heq_e := (hτ_k_eq k e τ_k he hτk) ▸ (hv_eq k τ_k τ_d hτk hτd)
        obtain ⟨_, htr_i, hnc_i, hres_i', _⟩ := hwf.exprWf.compat_resolves_wf τ_d ti hc_i
        rw [hr_i] at hres_i'; cases hres_i'
        have rty_i_wf := TyApp.resolve?_wf pc ctx.κ htr_i hr_i
        have hsz_i : rty_i.pointee.layout.isSized = true := by
          have hl := rty_i_wf.layout_eq; rw [hty_i, hlay_i, Option.some.injEq] at hl
          rw [← hl]; simp [LayoutStrategy.isSized]
        refine ⟨heq_e, hc_i, hfield_ty k f e hf he, rty_i, sz_i, al_i, htr_i, hnc_i, hr_i, hty_i, hlay_i, hsz_i, ?_⟩
        simpa only [hL_p1, hΓ_p1, hΓsb_p1, hS_p1] using hm)
    imod hmat_list $$ [Helems' HP] with ⟨%vs_llbc, %⟨hlen_vl, hbdp_vl, _⟩, Hown_el, Hov_el⟩
    · iframe Helems' HP
    have hown_core := evalTyAppPreds_poly_ownPlace_enum_aligned ctx.κ hr_core hrl_s htrs_s
      hgp_s hadt_s hkind_s hct_s hnone_s hnotBox_s hnotUC_s henum_ty hvf_disc hvm_disc hvty_s
      ci.γt p_dst vs_llbc ⟨by rw [hlen_vl, hlen_vsft], by rw [hlen_vl, hlen_vfat]⟩ hdisj_s hal_s
    have hbdp_var : ∀ C bp it,
        C.extract? (.variant tref.id vid vd.discriminant.value vs) = some (.boxDerefPtr bp it) →
        symValCtxLLBC? C (.variant disc vs_llbc) = symValCtxLLBC? C (wit_p1.llbcAnon u_agg) := by
      intro C bp it hC
      cases C with
      | variant tid_c vid_c disc_c ls C' rs =>
        simp only [SymValCtx.extract?] at hC
        split at hC; · cases hC
        have hlen_ext : ls ++ C'.plug (.boxDerefPtr bp it) :: rs = vs ∧
            disc_c = vd.discriminant.value := by
          have := (SymValCtx.extract?_eq_some_iff (.variant tid_c vid_c disc_c ls C' rs)
            (.variant tref.id vid vd.discriminant.value vs) (.boxDerefPtr bp it)).mp hC
          simp only [SymValCtx.plug, SymVal.variant.injEq] at this
          exact ⟨this.2.2.2, this.2.2.1⟩
        rcases hlen_ext with ⟨hlen_ext, hdc⟩
        have hk_lt : ls.length < triples.length := by rw [hlen_t, ← hlen_ext]; simp
        obtain ⟨e_k, hek⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt, rfl⟩
        obtain ⟨vl_k, hvlk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_vl.symm, rfl⟩
        obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_us.symm, rfl⟩
        have hw_k : (triples.map Prod.fst)[ls.length]? = some e_k.1 := by simp [List.getElem?_map, hek]
        have he1_eq : e_k.1 = C'.plug (.boxDerefPtr bp it) := by
          have h1 := congrArg (·[ls.length]?) hmap_v
          simp only [List.getElem?_map, hek, Option.map_some] at h1
          have h2 : vs[ls.length]? = some (C'.plug (.boxDerefPtr bp it)) := by rw [← hlen_ext]; simp
          rw [h2, Option.some.injEq] at h1; exact h1
        have hctx_k := hbdp_vl ls.length e_k.1 vl_k u_k hw_k hvlk huk
          (by rw [he1_eq, SymValCtx.extract?_plug])
        rw [hl_p1]; dsimp only [v_llbc_agg, symValCtxLLBC?]
        simp only [hdc, hdisc_eq, beq_self_eq_true, ↓reduceIte, hvlk, List.getElem?_map, huk,
          Option.map_some, Option.bind_some]
        exact hctx_k
      | _ => simp [SymValCtx.extract?] at hC
    imodintro; iexists (.variant disc vs_llbc)
    isplitr
    · ipureintro; exact ⟨by simp, by simp [LLBCVal.hasOuterLoan], hbdp_var, fun _ _ h => by cases h⟩
    isplitl [Hmeta Hown_el Htag Hgaps]
    · iapply (hown_eq ci.γt p_dst (.variant disc vs_llbc)).mp
      rw [hown_core]; iexists id_m, off_m
      rw [← henum_ty] at Hmeta
      isplitl [Hmeta]; · iexact Hmeta
      isplitl [Hown_el]; · iexact Hown_el
      isplitl [Htag]; · iexact Htag
      · iexact Hgaps
    · iapply (hov_eq wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
          (wit_p1.F_anon u_agg) (.variant tref.id vid vd.discriminant.value vs) (.variant disc vs_llbc)).mp
      rw [hdisc_eq]
      iapply (OwnValLoanFrac_variant_iff sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
        (wit_p1.F_anon u_agg) tref.id vid disc vs rs_d ts_d cs trs_d vs_llbc (hdisc_eq ▸ henum_d)).mpr
      isplitr; · ipureintro; exact ⟨by rw [← hvs_len, hlen_vd], by rw [hlen_vl, hlen_t]⟩
      · rw [hF_p1, ← hmap_v]; exact Hov_el
  unfold CharonSimInvPending CharonStateInterpPending
  isplitr; · ipureintro; exact hNoUb
  isplitr [Hpool Hext]
  · simp only [List.map_cons, List.map_nil]
    iexists wit_p1
    isplitl [Hbody_p1]; · iexact Hbody_p1
    unfold PendingRuntimeMatch PendingRuntimeOne
    isplitr [ ]
    · iexists .adt tref.id rs_d ts_d cs trs_d, TyApp.poly id_s tyApps_s cArgs_s trArgs_s, rty_core, P_agg
      isplitr
      · ipureintro
        refine ⟨hτ_p1, symTy_eqUpToRegions_symm heq_agg_dest, ht_p1, hc_core, htr_core, hnc_core, hr_core,
          hmty_core, hsz_core, hwf.hWidePtrWf, hmty_core ▸ hwf_core, hv_nl,
          hl_p1 ▸ hllbc_ne_bot, hl_p1 ▸ hllbc_no_outer, (fun _ _ h => by rw [hl_p1] at h; cases h),
          hwp_agg, hmat_agg, (fun h => by simp [isDirectModeBPending] at h)⟩
      · iframe Hvv_agg HPs
    · itrivial
  · iframe Hpool Hext

theorem ers_inst_aggregateArray_repack_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {s₀ s₁ : SymId} {Ω : SymState}
    {llbcElem : MiniRust.LLBC.Ty} {lenConst : MiniRust.LLBC.ConstExpr}
    {ops : List MiniRust.LLBC.Operand}
    (elemTy : SymTy) (len : Nat)
    {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × rightProdType ((List.replicate len elemTy).map sc.ctx.carrier))}
    {destTy : MiniRust.LLBC.Ty} {vals : List PolyValueExpr}
    (fr : StackFrame (BasicMem T)) (Ω' : SymState) (env' : SymExecEnv sc.ctx)
    (triples : List (PendingEntry T)) (vs : List SymVal)
    (tyId : PolyTyId) (elemMr : _root_.MiniRust.Ty)
    (hstab : CharonExtPinExprStable sc extHook)
    (hops : EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω ops vs
      (List.replicate len elemTy) Ω' it_ops)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle (.Aggregate (.Array llbcElem lenConst) ops) destTy
      (.Tuple vals tyId))
    (hty : TyLowers ctx.krate ctx.ptrSize pc.bundle destTy tyId)
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.array elemTy len))
    (hmap_v : triples.map Prod.fst = vs)
    (hmap_τ : triples.map (fun e => e.2.1) = List.replicate len elemTy)
    (hlen : vs.length = len)
    (hres : resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId = .ok (.Array elemMr (Int.ofNat len))) :
    CharonSimInvPending sc ci TermPost extPin fr Ω' triples env' extHook -∗
    val_valid T pc.env (.Tuple (triples.map (fun e => e.2.2.1))) (.Array elemMr (Int.ofNat len)) -∗
    CharonSimInvPending sc ci TermPost extPin fr Ω'
      [(.array elemTy vs, .array elemTy len,
        .Tuple (triples.map (fun e => e.2.2.1)), .Array elemMr (Int.ofNat len))]
      env' extHook := by
  obtain ⟨τ_dest, rty_dest, heq_agg_dest, hc_dest, htr_dest, hnc_dest, hr_dest, hmty_dest, hwf_dest⟩ :=
    ers_inst_destTy_compat hwf hty hres hdest
  obtain ⟨elemTy_d, n_d, rfl, hel_eq, hn_eq⟩ : ∃ elemTy_d n_d, τ_dest = .array elemTy_d n_d ∧
      elemTy.eqUpToRegions elemTy_d = true ∧ len = n_d := by
    cases τ_dest with
    | array e' n' =>
      have hsh := symTy_eqUpToRegions_iff_regionShapeEq.mp heq_agg_dest
      unfold RegionShapeEq at hsh
      simp only [ophShapeErase_array, SymTy.ophShape.injEq] at hsh
      exact ⟨e', n', rfl, symTy_eqUpToRegions_iff_regionShapeEq.mpr hsh.1, hsh.2⟩
    | _ =>
      have hsh := symTy_eqUpToRegions_iff_regionShapeEq.mp heq_agg_dest
      unfold RegionShapeEq at hsh
      simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
        ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
        ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
        ophShapeErase_traitType, ophShapeErase_never] at hsh
      cases hsh
  subst hn_eq
  obtain ⟨id_a, tyApps_a, cArgs_a, trArgs_a, rty_core, rty_el, rTys_a, rTrs_a,
      elem_a, count_a, mElem, mCount, arrSz, elemSz, elemAl,
      hc_core, htr_core, hnc_core, hr_core, hr_eq_ty, hrl_a, htrs_a, hgp_a,
      harr_ty, hsz_core, hwf_core, _, hel_lay, _, _, hcnt_eq,
      hr_el, hm_el, hsz_el, htr_el, hnc_el, hc_el⟩ :=
    ers_inst_strip_array_compat hwf hc_dest
  have hmty_core : rty_core.ty = .Array elemMr (Int.ofNat len) :=
    (hr_eq_ty rty_dest hr_dest).trans hmty_dest
  have heq_arr : mElem = elemMr ∧ mCount = Int.ofNat len := by
    rw [harr_ty, _root_.MiniRust.Ty.Array.injEq] at hmty_core; exact hmty_core
  rcases heq_arr with ⟨rfl, rfl⟩
  have hn_nat : len = (Int.ofNat len).toNat := by simp
  iintro ⟨%hNoUb, ⟨%wit, Hbody, Hpend⟩, Hpool, Hext⟩ #Hvv_agg
  icases ers_inst_pendingRuntimeMatch_extract hwf ci TermPost wit.L wit.Γ wit.Γ_symB wit.S
      wit.anonTy? wit.anonApp? wit.F_anon wit.llbcAnon Ω' triples $$ Hpend with
    ⟨%Ps, %⟨hlen_Ps, hprop_Ps⟩, Hpend_items⟩
  have hlen_t : triples.length = len := by rw [← hlen, ← hmap_v, List.length_map]
  let us := pendingSlotIds Ω' vs
  have hlen_us : us.length = triples.length := by simp [us, hlen_t, hlen]
  have hwf_p0 : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnons Ω' (triples.map Prod.fst)) := by
    unfold CharonStateInterpBodyPending at Hbody; icases Hbody with ⟨%hwf0, _⟩; exact hwf0
  have hvalsWF : ∀ w ∈ vs, ValWF krate false w := fun w hw => by
    rw [← hmap_v] at hw
    obtain ⟨u_w, hu_w⟩ := (pushPendingAnons_exists_anon_iff Ω' (triples.map Prod.fst) w).mpr (Or.inr hw)
    exact hwf_p0.partialWF.anonsWF u_w w hu_w
  have hwf_next : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnon Ω' (.array elemTy vs)) := by
    have h0 : StateWFWithPending krate sc.opaqueAdts sc.ext Ω' (triples.map Prod.fst) := hwf_p0
    rw [hmap_v] at h0
    exact h0.repack_tail ((ValWF.array_iff elemTy vs).mpr hvalsWF)
      (fun _ => by simp [mutLoansInVal, collectInVal_array])
      (fun _ => by simp [mutBorrowsInVal, collectInVal_array])
      (fun _ => by simp [shrLoansInVal, collectInVal_array])
      (fun _ => by simp [shrBorrowsInVal, collectInVal_array])
      (fun _ => by simp [resBorrowsInVal, collectInVal_array])
      (fun _ => by simp [symsInVal, collectInVal_array])
      (fun σ ρ => symVal_countSymBRegion_array elemTy vs σ ρ)
  have hall_nl : ∀ w ∈ vs, w.hasLoans = false := fun w hw => by
    rw [← hmap_v] at hw
    obtain ⟨k, hkm⟩ := List.mem_iff_getElem?.mp hw
    have hk_lt : k < triples.length := by simpa using (List.getElem?_eq_some_iff.mp hkm).1
    obtain ⟨e_k, hek⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt, rfl⟩
    obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_us.symm, rfl⟩
    obtain ⟨P_k, hPk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_Ps.symm, rfl⟩
    have hm := hprop_Ps k e_k u_k P_k hek (by simpa [us, hmap_v] using huk) hPk
    have he_w : e_k.1 = w := by simp [List.getElem?_map, hek] at hkm; exact hkm
    exact he_w ▸ hm.1
  have hv_nl : (SymVal.array elemTy vs).hasLoans = false := by
    rw [SymVal.hasLoans, List.any_eq_false]
    intro ⟨w, hw⟩ _; exact hall_nl w hw
  let F_agg : BorShrFracMap := borShrFracMapOfList (us.map wit.F_anon)
  have hsum_phys : ∀ owns L ℓ_p,
      valShrFracSum owns L F_agg ℓ_p (.array elemTy vs) + valSymBShrFracSum owns wit.Γ_symB L ℓ_p (.array elemTy vs) =
        ((us.zip vs).map fun (u, w) =>
          valShrFracSum owns L (wit.F_anon u) ℓ_p w + valSymBShrFracSum owns wit.Γ_symB L ℓ_p w).sum := by
    intro owns L ℓ_p
    rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    simpa [F_agg] using (ers_inst_pack_frac_sums owns L wit.Γ_symB wit.F_anon us vs (by simp [us])).1 ℓ_p
  have hsum_sym : ∀ owns ℓ_r,
      valShrFracSum owns id F_agg ℓ_r (.array elemTy vs) + valSymBShrFracSum owns wit.Γ_symB id ℓ_r (.array elemTy vs) =
        ((us.zip vs).map fun (u, w) =>
          valShrFracSum owns id (wit.F_anon u) ℓ_r w + valSymBShrFracSum owns wit.Γ_symB id ℓ_r w).sum := by
    intro owns ℓ_r
    rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    simpa [F_agg] using (ers_inst_pack_frac_sums owns id wit.Γ_symB wit.F_anon us vs (by simp [us])).1 ℓ_r
  have hsum_res : ∀ owns ℓ_v,
      valResFracSum owns id F_agg ℓ_v (.array elemTy vs) =
        ((us.zip vs).map fun (u, w) => valResFracSum owns id (wit.F_anon u) ℓ_v w).sum := by
    intro owns ℓ_v
    rw [valResFracSum.eq_def]
    simpa [F_agg] using (ers_inst_pack_frac_sums owns id wit.Γ_symB wit.F_anon us vs (by simp [us])).2.1 ℓ_v
  have hsum_sb : ∀ owns L ℓ_p,
      valSymBShrFracSum owns wit.Γ_symB L ℓ_p (.array elemTy vs) =
        (vs.map fun w => valSymBShrFracSum owns wit.Γ_symB L ℓ_p w).sum := by
    intro owns L ℓ_p
    rw [valSymBShrFracSum.eq_def]
    exact (ers_inst_pack_frac_sums owns L wit.Γ_symB wit.F_anon us vs (by simp [us])).2.2 ℓ_p
  let v_llbc_agg : LLBCVal := LLBCVal.array (us.map wit.llbcAnon)
  have hllbc_ne_bot : v_llbc_agg ≠ .bot := by simp [v_llbc_agg]
  have hllbc_no_outer : v_llbc_agg.hasOuterLoan = false := by simp [v_llbc_agg, LLBCVal.hasOuterLoan]
  have hllbc_bdp : ∀ (C : SymValCtx) (bp : SymPlace) (it : SymTy),
      C.extract? (.array elemTy vs) = some (.boxDerefPtr bp it) →
      ∃ (u_k : LLBC.Unnamed) (C_k : SymValCtx),
        (SymHole.anonHole u_k C_k).read? (pushPendingAnons Ω' vs) = some (.boxDerefPtr bp it) ∧
        symValCtxLLBC? C v_llbc_agg = symValCtxLLBC? C_k (wit.llbcAnon u_k) := by
    intro C bp it hC
    cases C with
    | array _ ls C' rs =>
      simp only [SymValCtx.extract?] at hC
      split at hC; · cases hC
      have hlen_ext : ls ++ C'.plug (.boxDerefPtr bp it) :: rs = vs := by
        have := (SymValCtx.extract?_eq_some_iff (.array _ ls C' rs) (.array elemTy vs) (.boxDerefPtr bp it)).mp hC
        simp only [SymValCtx.plug, SymVal.array.injEq] at this; exact this.2
      have hk_lt : ls.length < vs.length := by rw [← hlen_ext]; simp
      obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans (by simp [us]), rfl⟩
      have hvs_k : vs[ls.length]? = some (C'.plug (.boxDerefPtr bp it)) := by rw [← hlen_ext]; simp
      have hus_get : (SymHole.anonHole u_k C').read? (pushPendingAnons Ω' vs) = some (.boxDerefPtr bp it) := by
        simp only [SymHole.read?, pushPendingAnons_getAnon?_at_idx Ω' vs ls.length u_k _ huk hvs_k,
          SymValCtx.extract?_plug]
      refine ⟨u_k, C', hus_get, ?_⟩
      simp [v_llbc_agg, symValCtxLLBC?, huk]
    | _ => simp [SymValCtx.extract?] at hC
  ihave HPs := ers_inst_split_pending_Ps triples Ps hlen_Ps $$ Hpend_items
  rw [← hmap_v] at Hbody
  ihave Hpack := ers_inst_pack_pending_bodyPending ci.γt ci.γf fr F_agg wit extHook hstab hall_nl hv_nl hwf_next
    (fun σ => by simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists])
    (fun s hs => by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hs; exact hs)
    (fun σ τ₀ hs => by cases hs with | array hm ht => exact ⟨_, hm, ht⟩)
    (fun σ τ₀ hs => by cases hs with | array hm ht => exact ⟨_, hm, ht⟩)
    (fun ℓ _ hs => by cases hs with | array hm ht => exact ⟨_, hm, ht⟩)
    (fun ℓ _ hs => by cases hs with | array hm ht => exact ⟨_, hm, ht⟩)
    (fun ℓ => by simp only [SymVal.containsBorrowShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists])
    (fun ℓ => by simp only [SymVal.containsBorrowRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists])
    (fun ℓ => by simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists])
    (fun bp hbp => by
      rw [boxDerefPtrPlacesInVal.eq_def] at hbp
      simp only [List.mem_flatMap, List.mem_attach, _root_.true_and, Subtype.exists] at hbp; exact hbp)
    hllbc_bdp hsum_phys hsum_sym hsum_res hsum_sb (v_llbc := v_llbc_agg) (τ_agg := .array elemTy_d len)
    (t_agg := TyApp.poly id_a tyApps_a cArgs_a trArgs_a) $$ Hbody
  icases Hpack with ⟨%wit_p1, %⟨hL_p1, hΓ_p1, hΓsb_p1, hvsb_p1, hS_p1, hτ_p1, ht_p1, hl_p1, hF_p1, _⟩, Hbody_p1⟩
  have hmatch_all : ∀ k (e : PendingEntry T) (u : LLBC.Unnamed) (P_k : IProp GF),
      triples[k]? = some e → us[k]? = some u → Ps[k]? = some P_k →
      e.2.1.eqUpToRegions elemTy_d = true ∧ e.2.2.2 = elemMr ∧
      PendingEntryMatchProp sc ci TermPost wit.L wit.Γ wit.Γ_symB wit.S wit.llbcAnon u (wit.F_anon u) e P_k := by
    intro k e u P_k he hu hP
    have hmat := hprop_Ps k e u P_k he (by simpa [us, hmap_v] using hu) hP
    have hτ_k : e.2.1 = elemTy := by
      have hm := congrArg (·[k]?) hmap_τ
      simp only [List.getElem?_map, he, Option.map_some, List.getElem?_replicate] at hm
      have hk_lt : k < len := hlen_t ▸ (List.getElem?_eq_some_iff.mp he).1
      simp only [hk_lt, ↓reduceIte, Option.some.injEq] at hm; exact hm
    have hmr_k : e.2.2.2 = elemMr :=
      (hmat.2.1 elemTy_d (TyApp.poly elem_a tyApps_a cArgs_a trArgs_a) rty_el (hτ_k ▸ hel_eq) hc_el hr_el).trans hm_el
    exact ⟨hτ_k ▸ hel_eq, hmr_k, hmat⟩
  let u_agg := Ω'.freshAnon
  let P_agg : IProp GF := iprop([∗list] P ∈ Ps, P)
  have hwf_agg : (_root_.MiniRust.Ty.Array elemMr (Int.ofNat len)).Wf T pc.env.prog := by
    rw [← hmty_core]; exact hwf_core
  have hwp_agg : P_agg ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Tuple (triples.map (fun e => e.2.2.1)))
        (.Array elemMr (Int.ofNat len))).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => P_agg }} := by
    refine iwp_checkValueDerefLang_array (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
      elemMr (triples.map (fun e => e.2.2.1)) (Int.ofNat len) P_agg _ ?_
    exact ers_inst_checkArrayValsDerefLang_of_pending ci TermPost elemMr triples Ps hlen_Ps
      (fun e he => by
        obtain ⟨k, hkm⟩ := List.mem_iff_getElem?.mp he
        have hk_lt : k < triples.length := (List.getElem?_eq_some_iff.mp hkm).1
        obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_us.symm, rfl⟩
        obtain ⟨P_k, hPk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_Ps.symm, rfl⟩
        exact (hmatch_all k e u_k P_k hkm huk hPk).2.1)
      (fun k e P_k he hP => by
        have hk_lt : k < triples.length := (List.getElem?_eq_some_iff.mp he).1
        obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_us.symm, rfl⟩
        exact (hmatch_all k e u_k P_k he huk hP).2.2.2.1)
  have hmat_agg : ∀ (p_dst : MrPlace) (τ_dst : SymTy) (t_dst : TyApp) (rty_dst : ResolvedTy),
      (.array elemTy_d len : SymTy).eqUpToRegions τ_dst = true →
      SymTyAppCompat sc.env τ_dst t_dst →
      TyApp.TraitRefsWf T pc.env.prog t_dst →
      TyAppNoCycleStubs t_dst →
      TyApp.resolve? T pc ctx.κ t_dst false 64 = .ok rty_dst →
      rty_dst.ty = .Array elemMr (Int.ofNat len) →
      rty_dst.pointee.layout.isSized = true →
      (iprop(live_place_pts T pc.env p_dst (.own 1)
          (.Tuple (triples.map (fun e => e.2.2.1))) (.Array elemMr (Int.ofNat len)) ∗ P_agg) ⊢@{IProp GF}
        |={⊤}=> ∃ v_llbc' : LLBCVal,
          ⌜v_llbc' ≠ .bot ∧
            v_llbc'.hasOuterLoan = false ∧
            (∀ C bp it, C.extract? (.array elemTy vs) = some (.boxDerefPtr bp it) →
              symValCtxLLBC? C v_llbc' = symValCtxLLBC? C (wit_p1.llbcAnon u_agg)) ∧
            (∀ p_h v_in, v_llbc' = .box p_h v_in →
              (∃ inner_s, SymVal.array elemTy vs = .box inner_s) ∨
              (∃ σ ty_b, SymVal.array elemTy vs = .sym σ ty_b) ∨
              (∃ σ ty_b, SymVal.array elemTy vs = .symB σ ty_b))⌝ ∗
          (evalTyAppPreds ctx.κ t_dst).ownPlace ci.γt p_dst v_llbc' ∗
          OwnValLoanFrac sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
            (wit_p1.F_anon u_agg) (.array elemTy vs) τ_dst v_llbc') := by
    intro p_dst τ_dst t_dst rty_dst heq_d hc_d htr_d hnc_d hr_d hty_d hsz_d
    obtain ⟨_, _, hown_eq, _, _, _, hov_eq⟩ :=
      hwf.exprWf.compat_eqUpToRegions heq_d hc_core hc_d hr_core hr_d
    have hsplit_pts := live_place_pts_array_split (GF := GF) pc.env p_dst (.own 1)
      (triples.map (fun e => e.2.2.1)) elemMr (Int.ofNat len) elemSz elemAl hwf_agg hel_lay
    have hmat_list := ers_inst_materialize_arrayElems_fupd ci TermPost wit.L wit.Γ wit.Γ_symB wit.S
      wit.F_anon wit.llbcAnon F_agg p_dst (TyApp.poly elem_a tyApps_a cArgs_a trArgs_a)
      rty_el elemTy_d elemMr elemSz (symTy_eqUpToRegions_refl elemTy_d) hc_el htr_el hnc_el hr_el
      hm_el hsz_el 0 triples us Ps hlen_us hlen_Ps
      (fun k u hu => by
        have hk_lt : k < us.length := (List.getElem?_eq_some_iff.mp hu).1
        have hF := borShrFracMapOfList_atIdx (us.map wit.F_anon) k (by simpa using hk_lt)
        have hu_get : us[k] = u := List.getElem_eq_of_getElem? hu
        simp only [List.getElem_map, hu_get] at hF
        simpa [F_agg] using hF)
      (fun k e u P_k he hu hP => hmatch_all k e u P_k he hu hP)
    iintro ⟨Hpts, HP⟩
    icases hsplit_pts.mp $$ Hpts with ⟨%id_m, %off_m, Hmeta, %hlen_mv, Helems⟩
    have Helems' : ([∗list] k ↦ e ∈ triples,
          live_place_pts T pc.env (placeOffset p_dst ⟨(0 + k) * elemSz.raw⟩) (.own 1) e.2.2.1 elemMr) := by
      have h_map_pts : ∀ (j : Nat) (xs : List (PendingEntry T)),
          ([∗list] i ↦ mv ∈ xs.map (fun e => e.2.2.1),
            live_place_pts T pc.env (placeOffset p_dst ⟨(j + i) * elemSz.raw⟩) (.own 1) mv elemMr) ⊢@{IProp GF}
          ([∗list] k ↦ e ∈ xs,
            live_place_pts T pc.env (placeOffset p_dst ⟨(j + k) * elemSz.raw⟩) (.own 1) e.2.2.1 elemMr) := by
        intro j xs; induction xs generalizing j with
        | nil => iintro _; unfold BigSepL.bigSepL; itrivial
        | cons e tl ih =>
          simp only [List.map_cons]
          rw [(BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq, (BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq]
          iintro ⟨H0, Htl⟩
          isplitl [H0]; · iexact H0
          · have hih := ih (j + 1)
            have hsh1 : ([∗list] i ↦ mv ∈ tl.map (fun e => e.2.2.1),
                live_place_pts T pc.env (placeOffset p_dst ⟨(j + (i + 1)) * elemSz.raw⟩) (.own 1) mv elemMr) ⊢@{IProp GF}
                ([∗list] i ↦ mv ∈ tl.map (fun e => e.2.2.1),
                  live_place_pts T pc.env (placeOffset p_dst ⟨((j + 1) + i) * elemSz.raw⟩) (.own 1) mv elemMr) := by
              refine BigSepL.bigSepL_mono fun i _ _ => ?_; rw [Nat.add_assoc, Nat.add_comm 1 i]; exact .rfl
            have hsh2 : ([∗list] k ↦ e ∈ tl,
                live_place_pts T pc.env (placeOffset p_dst ⟨((j + 1) + k) * elemSz.raw⟩) (.own 1) e.2.2.1 elemMr) ⊢@{IProp GF}
                ([∗list] k ↦ e ∈ tl,
                  live_place_pts T pc.env (placeOffset p_dst ⟨(j + (k + 1)) * elemSz.raw⟩) (.own 1) e.2.2.1 elemMr) := by
              refine BigSepL.bigSepL_mono fun k _ _ => ?_; rw [Nat.add_assoc, Nat.add_comm 1 k]; exact .rfl
            exact (hsh1.trans hih).trans hsh2 $$ Htl
      have h0 : ([∗list] i ↦ mv ∈ triples.map (fun e => e.2.2.1),
            live_place_pts T pc.env (placeOffset p_dst ⟨i * elemSz.raw⟩) (.own 1) mv elemMr) ⊢@{IProp GF}
          ([∗list] i ↦ mv ∈ triples.map (fun e => e.2.2.1),
            live_place_pts T pc.env (placeOffset p_dst ⟨(0 + i) * elemSz.raw⟩) (.own 1) mv elemMr) := by
        refine BigSepL.bigSepL_mono fun i _ _ => ?_; rw [Nat.zero_add]; exact .rfl
      exact (h0.trans (h_map_pts 0 triples)) $$ Helems
    imod hmat_list $$ [Helems' HP] with ⟨%vs_llbc, %⟨hlen_vl, hbdp_vl, _⟩, Hown_el, Hov_el⟩
    · iframe Helems' HP
    have hown_core := evalTyAppPreds_poly_ownPlace_array ctx.κ hr_core hrl_a htrs_a hgp_a
      harr_ty hel_lay ci.γt p_dst vs_llbc (by rw [hlen_vl, hlen_t, hn_nat])
    have hbdp_arr : ∀ C bp it, C.extract? (.array elemTy vs) = some (.boxDerefPtr bp it) →
        symValCtxLLBC? C (.array vs_llbc) = symValCtxLLBC? C (wit_p1.llbcAnon u_agg) := by
      intro C bp it hC
      cases C with
      | array _ ls C' rs =>
        simp only [SymValCtx.extract?] at hC
        split at hC; · cases hC
        have hlen_ext : ls ++ C'.plug (.boxDerefPtr bp it) :: rs = vs := by
          have := (SymValCtx.extract?_eq_some_iff (.array _ ls C' rs) (.array elemTy vs) (.boxDerefPtr bp it)).mp hC
          simp only [SymValCtx.plug, SymVal.array.injEq] at this; exact this.2
        have hk_lt : ls.length < triples.length := by rw [hlen_t, hlen, ← hlen_ext]; simp
        obtain ⟨e_k, hek⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt, rfl⟩
        obtain ⟨vl_k, hvlk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_vl.symm, rfl⟩
        obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_us.symm, rfl⟩
        have hw_k : (triples.map Prod.fst)[ls.length]? = some e_k.1 := by simp [List.getElem?_map, hek]
        have he1_eq : e_k.1 = C'.plug (.boxDerefPtr bp it) := by
          have h1 := congrArg (·[ls.length]?) hmap_v
          simp only [List.getElem?_map, hek, Option.map_some] at h1
          have h2 : vs[ls.length]? = some (C'.plug (.boxDerefPtr bp it)) := by rw [← hlen_ext]; simp
          rw [h2, Option.some.injEq] at h1; exact h1
        have hctx_k := hbdp_vl ls.length e_k.1 vl_k u_k hw_k hvlk huk
          (by rw [he1_eq, SymValCtx.extract?_plug])
        rw [hl_p1]; dsimp only [v_llbc_agg, symValCtxLLBC?]
        simp only [hvlk, List.getElem?_map, huk, Option.map_some, Option.bind_some]
        exact hctx_k
      | _ => simp [SymValCtx.extract?] at hC
    imodintro; iexists (.array vs_llbc)
    isplitr
    · ipureintro; exact ⟨by simp, by simp [LLBCVal.hasOuterLoan], hbdp_arr, fun _ _ h => by cases h⟩
    isplitl [Hmeta Hown_el]
    · iapply (hown_eq ci.γt p_dst (.array vs_llbc)).mp
      rw [hown_core]; iexists id_m, off_m
      rw [← hmty_core] at Hmeta
      isplitl [Hmeta]; · iexact Hmeta
      · iexact Hown_el
    · iapply (hov_eq wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
          (wit_p1.F_anon u_agg) (.array elemTy vs) (.array vs_llbc)).mp
      iapply (OwnValLoanFrac_array_iff sc.env wit_p1.L wit_p1.Γ wit_p1.Γ_symB wit_p1.S ci.γt
        (wit_p1.F_anon u_agg) elemTy elemTy_d vs len vs_llbc).mpr
      isplitr; · ipureintro; exact ⟨hlen, by rw [hlen_vl, hlen_t, hlen]⟩
      · rw [hF_p1, ← hmap_v]; rw [hmap_v, hlen_t] at Hov_el; exact Hov_el
  unfold CharonSimInvPending CharonStateInterpPending
  isplitr; · ipureintro; exact hNoUb
  isplitr [Hpool Hext]
  · simp only [List.map_cons, List.map_nil]
    iexists wit_p1
    isplitl [Hbody_p1]; · iexact Hbody_p1
    unfold PendingRuntimeMatch PendingRuntimeOne
    isplitr [ ]
    · iexists .array elemTy_d len, TyApp.poly id_a tyApps_a cArgs_a trArgs_a, rty_core, P_agg
      isplitr
      · ipureintro
        refine ⟨hτ_p1, symTy_eqUpToRegions_symm heq_agg_dest, ht_p1, hc_core, htr_core, hnc_core, hr_core,
          hmty_core, hsz_core, hwf.hWidePtrWf, hwf_agg, hv_nl,
          hl_p1 ▸ hllbc_ne_bot, hl_p1 ▸ hllbc_no_outer, (fun _ _ h => by rw [hl_p1] at h; cases h),
          hwp_agg, hmat_agg, (fun h => by simp [isDirectModeBPending] at h)⟩
      · iframe Hvv_agg HPs
    · itrivial
  · iframe Hpool Hext

theorem ers_inst_repeatArray_repack_p2
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {s₀ s_op s₁ : SymId} {Ω Ω' : SymState}
    {op : MiniRust.LLBC.Operand} {llbcElem : MiniRust.LLBC.Ty} {cnt : MiniRust.LLBC.ConstExpr}
    {v : SymVal} {elemTy : SymTy} {n : Nat}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier elemTy)}
    {destTy : MiniRust.LLBC.Ty} {mRval : PolyValueExpr}
    (fr : StackFrame (BasicMem T)) (env_fin env_out : SymExecEnv sc.ctx)
    (triples : List (PendingEntry T)) (vs : List SymVal)
    (upd : SymValEnv sc.ctx → SymValEnv sc.ctx)
    (tyId : PolyTyId) (elemMr : _root_.MiniRust.Ty)
    (hstab : CharonExtPinExprStable sc extHook)
    (hop : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_op Ω op v elemTy Ω' it_op)
    (hcnt : constNatVal? cnt = some n)
    (hrep : (n = 1 ∧ vs = [v] ∧ upd = id ∧ s_op ≤ s₁) ∨
      (elemTy.isCopyable krate sc.opaqueAdts sc.ctx = true ∧ op.isNonMoving = true ∧
        ∃ newSyms, RefreshCopyValListRange krate sc.ctx Ω' s_op s₁ (List.replicate n v) vs newSyms upd))
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle (.Repeat op llbcElem cnt) destTy mRval)
    (hty : TyLowers ctx.krate ctx.ptrSize pc.bundle destTy tyId)
    (hdest : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.array elemTy n))
    (hmap_v : triples.map Prod.fst = vs)
    (hmap_τ : triples.map (fun e => e.2.1) = List.replicate n elemTy)
    (hlen : vs.length = n)
    (hres : resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId = .ok (.Array elemMr (Int.ofNat n)))
    (hagr : SymEnvValsAgreeOn Ω' env_fin env_out)
    (hexact : ∀ σ τ', (∃ w ∈ vs, w.hasExactSymBinding σ τ' = true) →
      env_out.vals.sym σ τ' = env_fin.vals.sym σ τ')
    (hfin_eq_or : env_out = env_fin ∨
      (∀ w ∈ vs, (∀ σ, w.containsSymB σ = false) ∧
        ((∀ σ, w.containsSym σ = false) ∨ ∃ σ, w = .sym σ elemTy)))
    (hstat : env_out.vals.stat = env_fin.vals.stat)
    (hback : env_out.backs = env_fin.backs)
    (hio : env_out.innerOrigin = env_fin.innerOrigin)
    (huo : env_out.usedOrigins = env_fin.usedOrigins) :
    CharonSimInvPending sc ci TermPost extPin fr Ω' triples env_fin extHook -∗
    val_valid T pc.env (.Tuple (triples.map (fun e => e.2.2.1))) (.Array elemMr (Int.ofNat n)) -∗
    CharonSimInvPending sc ci TermPost extPin fr Ω'
      [(.array elemTy vs, .array elemTy n,
        .Tuple (triples.map (fun e => e.2.2.1)), .Array elemMr (Int.ofNat n))]
      env_out extHook := by
  obtain ⟨τ_dest, rty_dest, heq_agg_dest, hc_dest, htr_dest, hnc_dest, hr_dest, hmty_dest, hwf_dest⟩ :=
    ers_inst_destTy_compat hwf hty hres hdest
  obtain ⟨elemTy_d, n_d, rfl, hel_eq, hn_eq⟩ : ∃ elemTy_d n_d, τ_dest = .array elemTy_d n_d ∧
      elemTy.eqUpToRegions elemTy_d = true ∧ n = n_d := by
    cases τ_dest with
    | array e' n' =>
      have hsh := symTy_eqUpToRegions_iff_regionShapeEq.mp heq_agg_dest
      unfold RegionShapeEq at hsh
      simp only [ophShapeErase_array, SymTy.ophShape.injEq] at hsh
      exact ⟨e', n', rfl, symTy_eqUpToRegions_iff_regionShapeEq.mpr hsh.1, hsh.2⟩
    | _ =>
      have hsh := symTy_eqUpToRegions_iff_regionShapeEq.mp heq_agg_dest
      unfold RegionShapeEq at hsh
      simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
        ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
        ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
        ophShapeErase_traitType, ophShapeErase_never] at hsh
      cases hsh
  subst hn_eq
  obtain ⟨id_a, tyApps_a, cArgs_a, trArgs_a, rty_core, rty_el, rTys_a, rTrs_a,
      elem_a, count_a, mElem, mCount, arrSz, elemSz, elemAl,
      hc_core, htr_core, hnc_core, hr_core, hr_eq_ty, hrl_a, htrs_a, hgp_a,
      harr_ty, hsz_core, hwf_core, _, hel_lay, _, _, hcnt_eq,
      hr_el, hm_el, hsz_el, htr_el, hnc_el, hc_el⟩ :=
    ers_inst_strip_array_compat hwf hc_dest
  have hmty_core : rty_core.ty = .Array elemMr (Int.ofNat n) :=
    (hr_eq_ty rty_dest hr_dest).trans hmty_dest
  have heq_arr : mElem = elemMr ∧ mCount = Int.ofNat n := by
    rw [harr_ty, _root_.MiniRust.Ty.Array.injEq] at hmty_core; exact hmty_core
  rcases heq_arr with ⟨rfl, rfl⟩
  have hn_nat : n = (Int.ofNat n).toNat := by simp
  have hnotSlice : ∀ s, elemTy ≠ .slice s := by
    intro s heq; subst heq
    have hel_d_not := ers_inst_not_slice_of_sized hwf hc_el hr_el hsz_el s
    have hsh_el := symTy_eqUpToRegions_iff_regionShapeEq.mp hel_eq
    unfold RegionShapeEq at hsh_el
    cases elemTy_d with
    | slice _ => exact hel_d_not _ rfl
    | _ =>
      simp only [ophShapeErase_scalar, ophShapeErase_tuple, ophShapeErase_array, ophShapeErase_slice,
        ophShapeErase_adt, ophShapeErase_box, ophShapeErase_ref, ophShapeErase_rawPtr,
        ophShapeErase_pattern, ophShapeErase_fnDef, ophShapeErase_fnPtr, ophShapeErase_typeVar,
        ophShapeErase_traitType, ophShapeErase_never] at hsh_el
      cases hsh_el
  iintro ⟨%hNoUb, ⟨%wit, Hbody, Hpend⟩, Hpool, Hext⟩ #Hvv_agg
  icases ers_inst_pendingRuntimeMatch_extract hwf ci TermPost wit.L wit.Γ wit.Γ_symB wit.S
      wit.anonTy? wit.anonApp? wit.F_anon wit.llbcAnon Ω' triples $$ Hpend with
    ⟨%Ps, %⟨hlen_Ps, hprop_Ps⟩, Hpend_items⟩
  have hlen_t : triples.length = n := by rw [← hlen, ← hmap_v, List.length_map]
  have hlen_us : (pendingSlotIds Ω' vs).length = triples.length := by
    simp [hlen_t, hlen]
  have hwf_p0 : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnons Ω' (triples.map Prod.fst)) := by
    unfold CharonStateInterpBodyPending at Hbody
    icases Hbody with ⟨%hwf0, _⟩; exact hwf0
  have hvalsWF : ∀ w ∈ vs, ValWF krate false w := fun w hw => by
    rw [← hmap_v] at hw
    obtain ⟨u_w, hu_w⟩ := (pushPendingAnons_exists_anon_iff Ω' (triples.map Prod.fst) w).mpr (Or.inr hw)
    exact hwf_p0.partialWF.anonsWF u_w w hu_w
  have hwf_next : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnon Ω' (.array elemTy vs)) := by
    have h0 : StateWFWithPending krate sc.opaqueAdts sc.ext Ω' (triples.map Prod.fst) := hwf_p0
    rw [hmap_v] at h0
    exact h0.repack_tail ((ValWF.array_iff elemTy vs).mpr hvalsWF)
      (fun _ => by simp [mutLoansInVal, collectInVal_array])
      (fun _ => by simp [mutBorrowsInVal, collectInVal_array])
      (fun _ => by simp [shrLoansInVal, collectInVal_array])
      (fun _ => by simp [shrBorrowsInVal, collectInVal_array])
      (fun _ => by simp [resBorrowsInVal, collectInVal_array])
      (fun _ => by simp [symsInVal, collectInVal_array])
      (fun σ ρ => symVal_countSymBRegion_array elemTy vs σ ρ)
  have hall_nl : ∀ w ∈ vs, w.hasLoans = false := fun w hw => by
    rw [← hmap_v] at hw
    obtain ⟨k, hkm⟩ := List.mem_iff_getElem?.mp hw
    have hk_lt : k < triples.length := by simpa using (List.getElem?_eq_some_iff.mp hkm).1
    obtain ⟨e_k, hek⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt, rfl⟩
    obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans (by simp [pendingSlotIds, hlen_t, hlen]), rfl⟩
    obtain ⟨P_k, hPk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_Ps.symm, rfl⟩
    have hm := hprop_Ps k e_k u_k P_k hek (by simpa [hmap_v] using huk) hPk
    have he_w : e_k.1 = w := by simp [List.getElem?_map, hek] at hkm; exact hkm
    exact he_w ▸ hm.1
  have hv_nl : (SymVal.array elemTy vs).hasLoans = false := by
    rw [SymVal.hasLoans, List.any_eq_false]
    intro ⟨w, hw⟩ _; exact hall_nl w hw
  let us := pendingSlotIds Ω' vs
  let F_agg : BorShrFracMap := borShrFracMapOfList (us.map wit.F_anon)
  have hsum_phys : ∀ owns L ℓ_p,
      valShrFracSum owns L F_agg ℓ_p (.array elemTy vs) + valSymBShrFracSum owns wit.Γ_symB L ℓ_p (.array elemTy vs) =
        ((us.zip vs).map fun (u, w) =>
          valShrFracSum owns L (wit.F_anon u) ℓ_p w + valSymBShrFracSum owns wit.Γ_symB L ℓ_p w).sum := by
    intro owns L ℓ_p
    rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    simpa [F_agg] using (ers_inst_pack_frac_sums owns L wit.Γ_symB wit.F_anon us vs (by simp [us])).1 ℓ_p
  have hsum_sym : ∀ owns ℓ_r,
      valShrFracSum owns id F_agg ℓ_r (.array elemTy vs) + valSymBShrFracSum owns wit.Γ_symB id ℓ_r (.array elemTy vs) =
        ((us.zip vs).map fun (u, w) =>
          valShrFracSum owns id (wit.F_anon u) ℓ_r w + valSymBShrFracSum owns wit.Γ_symB id ℓ_r w).sum := by
    intro owns ℓ_r
    rw [valShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    simpa [F_agg] using (ers_inst_pack_frac_sums owns id wit.Γ_symB wit.F_anon us vs (by simp [us])).1 ℓ_r
  have hsum_res : ∀ owns ℓ_v,
      valResFracSum owns id F_agg ℓ_v (.array elemTy vs) =
        ((us.zip vs).map fun (u, w) => valResFracSum owns id (wit.F_anon u) ℓ_v w).sum := by
    intro owns ℓ_v
    rw [valResFracSum.eq_def]
    simpa [F_agg] using (ers_inst_pack_frac_sums owns id wit.Γ_symB wit.F_anon us vs (by simp [us])).2.1 ℓ_v
  have hsum_sb : ∀ owns L ℓ_p,
      valSymBShrFracSum owns wit.Γ_symB L ℓ_p (.array elemTy vs) =
        (vs.map fun w => valSymBShrFracSum owns wit.Γ_symB L ℓ_p w).sum := by
    intro owns L ℓ_p
    rw [valSymBShrFracSum.eq_def]
    exact (ers_inst_pack_frac_sums owns L wit.Γ_symB wit.F_anon us vs (by simp [us])).2.2 ℓ_p
  have hbdp_case : (∀ w ∈ vs, boxDerefPtrPlacesInVal w = []) ∨
      (∃ u₀ v₀, us = [u₀] ∧ vs = [v₀] ∧ boxDerefPtrPlacesInVal v₀ ≠ []) := by
    rcases hrep with ⟨rfl, rfl, _, _⟩ | ⟨_, _, _, hrc⟩
    · cases hbd : boxDerefPtrPlacesInVal v with
      | nil => exact Or.inl fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hbd
      | cons bp rest =>
        exact Or.inr ⟨Ω'.freshAnon, v, by simp [us, pendingSlotIds], rfl, by rw [hbd]; simp⟩
    · exact Or.inl (refreshCopyValListRange_noBoxDerefPtr hrc)
  let v_llbc_agg : LLBCVal := match us with
    | [u₀] => LLBCVal.array [wit.llbcAnon u₀]
    | _ => LLBCVal.array []
  have hllbc_ne_bot : v_llbc_agg ≠ .bot := by dsimp only [v_llbc_agg]; split <;> simp
  have hllbc_no_outer : v_llbc_agg.hasOuterLoan = false := by
    dsimp only [v_llbc_agg]; split <;> simp [LLBCVal.hasOuterLoan]
  have hllbc_bdp : ∀ (C : SymValCtx) (bp : SymPlace) (it : SymTy),
      C.extract? (.array elemTy vs) = some (.boxDerefPtr bp it) →
      ∃ (u_k : LLBC.Unnamed) (C_k : SymValCtx),
        (SymHole.anonHole u_k C_k).read? (pushPendingAnons Ω' vs) = some (.boxDerefPtr bp it) ∧
        symValCtxLLBC? C v_llbc_agg = symValCtxLLBC? C_k (wit.llbcAnon u_k) := by
    intro C bp it hC
    rcases hbdp_case with hnone | ⟨u₀, v₀, hus, hvs, _⟩
    · exfalso
      have hm : bp ∈ boxDerefPtrPlacesInVal (.array elemTy vs) := by
        rw [SymValCtx.extract?_eq_some_iff] at hC; rw [hC]
        clear hC; induction C with
        | hole => simp [SymValCtx.plug, boxDerefPtrPlacesInVal]
        | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, boxDerefPtrPlacesInVal] using ih
        | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
          simp only [SymValCtx.plug, boxDerefPtrPlacesInVal, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
          exact ⟨_, by simp, ih⟩
      rw [boxDerefPtrPlacesInVal.eq_def] at hm
      simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hm
      rcases hm with ⟨w, hw, hbp⟩; rw [hnone w hw] at hbp; cases hbp
    · cases C with
      | array _ ls C' rs =>
        simp only [SymValCtx.extract?] at hC
        split at hC; · cases hC
        have hlen_ext : ls ++ C'.plug (.boxDerefPtr bp it) :: rs = vs := by
          have := (SymValCtx.extract?_eq_some_iff (.array _ ls C' rs) (.array elemTy vs) (.boxDerefPtr bp it)).mp hC
          simp only [SymValCtx.plug, SymVal.array.injEq] at this; exact this.2
        rw [hvs] at hlen_ext
        have hls0 : ls = [] := by cases ls with | nil => rfl | cons _ xs => simp at hlen_ext
        subst hls0; simp only [List.nil_append, List.cons.injEq] at hlen_ext
        have hv0_eq : C'.plug (.boxDerefPtr bp it) = v₀ := hlen_ext.1
        refine ⟨u₀, C', ?_, ?_⟩
        · simp only [SymHole.read?, hvs, pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon,
            SymState.getAnon?_setAnon_self, SymValCtx.extract?_plug, ← hv0_eq]
        · dsimp only [v_llbc_agg]; rw [hus]; simp [symValCtxLLBC?]
      | _ => simp [SymValCtx.extract?] at hC
  have hsplit : ([∗list] e; P ∈ triples; Ps, val_valid T pc.env e.2.2.1 e.2.2.2 ∗ P) ⊢@{IProp GF}
      ([∗list] P ∈ Ps, P) := by
    clear hsum_phys hsum_sym hsum_res hsum_sb
    induction triples generalizing Ps with
    | nil => cases Ps with | nil => iintro _; unfold BigSepL.bigSepL; itrivial | cons _ _ => simp at hlen_Ps
    | cons e tl ih =>
      cases Ps with | nil => simp at hlen_Ps | cons P₀ Ps_tl =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen_Ps
      rw [(BigSepL2.bigSepL2_cons (PROP := IProp GF)).to_eq, (BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq]
      iintro ⟨⟨_, HP0⟩, Htl⟩
      isplitl [HP0]; · iexact HP0
      · iapply ih hlen_Ps $$ Htl
  ihave HPs := hsplit $$ Hpend_items
  rw [← hmap_v] at Hbody
  ihave Hpack := ers_inst_pack_pending_bodyPending ci.γt ci.γf fr F_agg wit extHook hstab hall_nl hv_nl hwf_next
    (fun σ => by simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists])
    (fun s hs => by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hs; exact hs)
    (fun σ τ₀ hs => by cases hs with | array hm ht => exact ⟨_, hm, ht⟩)
    (fun σ τ₀ hs => by cases hs with | array hm ht => exact ⟨_, hm, ht⟩)
    (fun ℓ _ hs => by cases hs with | array hm ht => exact ⟨_, hm, ht⟩)
    (fun ℓ _ hs => by cases hs with | array hm ht => exact ⟨_, hm, ht⟩)
    (fun ℓ => by simp only [SymVal.containsBorrowShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists])
    (fun ℓ => by simp only [SymVal.containsBorrowRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists])
    (fun ℓ => by simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists])
    (fun bp hbp => by
      rw [boxDerefPtrPlacesInVal.eq_def] at hbp
      simp only [List.mem_flatMap, List.mem_attach, _root_.true_and, Subtype.exists] at hbp; exact hbp)
    hllbc_bdp hsum_phys hsum_sym hsum_res hsum_sb (v_llbc := v_llbc_agg) (τ_agg := .array elemTy n)
    (t_agg := TyApp.poly id_a tyApps_a cArgs_a trArgs_a) $$ Hbody
  icases Hpack with ⟨%wit_p1, %⟨hL_p1, hΓ_p1, hΓsb_p1, hvsb_p1, hS_p1, hτ_p1, ht_p1, hl_p1, hF_p1, _⟩, Hbody_p1⟩
  ihave Htr := ers_inst_repeat_transport_env_out ci.γt ci.γf fr wit_p1 extHook hnotSlice hagr hexact
    hfin_eq_or hstat hback hio huo $$ Hbody_p1
  icases Htr with ⟨%wit_out, %⟨hL_o, hS_o, hτ_o, ht_o, hl_o, hF_o, hovl_o⟩, Hbody_out⟩
  have hmatch_all : ∀ k (e : PendingEntry T) (u : LLBC.Unnamed) (P_k : IProp GF),
      triples[k]? = some e → us[k]? = some u → Ps[k]? = some P_k →
      e.2.1.eqUpToRegions elemTy_d = true ∧ e.2.2.2 = elemMr ∧
      PendingEntryMatchProp sc ci TermPost wit.L wit.Γ wit.Γ_symB wit.S wit.llbcAnon u (wit.F_anon u) e P_k := by
    intro k e u P_k he hu hP
    have hmat := hprop_Ps k e u P_k he (by simpa [us, hmap_v] using hu) hP
    have hτ_k : e.2.1 = elemTy := by
      have hm := congrArg (·[k]?) hmap_τ
      simp only [List.getElem?_map, he, Option.map_some, List.getElem?_replicate] at hm
      have hk_lt : k < n := hlen_t ▸ (List.getElem?_eq_some_iff.mp he).1
      simp only [hk_lt, ↓reduceIte, Option.some.injEq] at hm; exact hm
    have hmr_k : e.2.2.2 = elemMr :=
      (hmat.2.1 elemTy_d (TyApp.poly elem_a tyApps_a cArgs_a trArgs_a) rty_el (hτ_k ▸ hel_eq) hc_el hr_el).trans hm_el
    exact ⟨hτ_k ▸ hel_eq, hmr_k, hmat⟩
  let u_agg := Ω'.freshAnon
  let P_agg : IProp GF := iprop([∗list] P ∈ Ps, P)
  have hwf_agg : (_root_.MiniRust.Ty.Array elemMr (Int.ofNat n)).Wf T pc.env.prog := by
    rw [← hmty_core]; exact hwf_core
  have hwp_agg : P_agg ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Tuple (triples.map (fun e => e.2.2.1)))
        (.Array elemMr (Int.ofNat n))).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => P_agg }} := by
    refine iwp_checkValueDerefLang_array (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
      elemMr (triples.map (fun e => e.2.2.1)) (Int.ofNat n) P_agg _ ?_
    exact ers_inst_checkArrayValsDerefLang_of_pending ci TermPost elemMr triples Ps hlen_Ps
      (fun e he => by
        obtain ⟨k, hkm⟩ := List.mem_iff_getElem?.mp he
        have hk_lt : k < triples.length := (List.getElem?_eq_some_iff.mp hkm).1
        obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_us.symm, rfl⟩
        obtain ⟨P_k, hPk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_Ps.symm, rfl⟩
        exact (hmatch_all k e u_k P_k hkm huk hPk).2.1)
      (fun k e P_k he hP => by
        have hk_lt : k < triples.length := (List.getElem?_eq_some_iff.mp he).1
        obtain ⟨u_k, huk⟩ := List.getElem?_eq_some_iff.mpr ⟨hk_lt.trans hlen_us.symm, rfl⟩
        exact (hmatch_all k e u_k P_k he huk hP).2.2.2.1)
  have hmat_agg : ∀ (p_dst : MrPlace) (τ_dst : SymTy) (t_dst : TyApp) (rty_dst : ResolvedTy),
      (.array elemTy n : SymTy).eqUpToRegions τ_dst = true →
      SymTyAppCompat sc.env τ_dst t_dst →
      TyApp.TraitRefsWf T pc.env.prog t_dst →
      TyAppNoCycleStubs t_dst →
      TyApp.resolve? T pc ctx.κ t_dst false 64 = .ok rty_dst →
      rty_dst.ty = .Array elemMr (Int.ofNat n) →
      rty_dst.pointee.layout.isSized = true →
      (iprop(live_place_pts T pc.env p_dst (.own 1)
          (.Tuple (triples.map (fun e => e.2.2.1))) (.Array elemMr (Int.ofNat n)) ∗ P_agg) ⊢@{IProp GF}
        |={⊤}=> ∃ v_llbc' : LLBCVal,
          ⌜v_llbc' ≠ .bot ∧
            v_llbc'.hasOuterLoan = false ∧
            (∀ C bp it, C.extract? (.array elemTy vs) = some (.boxDerefPtr bp it) →
              symValCtxLLBC? C v_llbc' = symValCtxLLBC? C (wit_out.llbcAnon u_agg)) ∧
            (∀ p_h v_in, v_llbc' = .box p_h v_in →
              (∃ inner_s, SymVal.array elemTy vs = .box inner_s) ∨
              (∃ σ ty_b, SymVal.array elemTy vs = .sym σ ty_b) ∨
              (∃ σ ty_b, SymVal.array elemTy vs = .symB σ ty_b))⌝ ∗
          (evalTyAppPreds ctx.κ t_dst).ownPlace ci.γt p_dst v_llbc' ∗
          OwnValLoanFrac sc.env wit_out.L wit_out.Γ wit_out.Γ_symB wit_out.S ci.γt
            (wit_out.F_anon u_agg) (.array elemTy vs) τ_dst v_llbc') := by
    intro p_dst τ_dst t_dst rty_dst heq_d hc_d htr_d hnc_d hr_d hty_d hsz_d
    obtain ⟨_, _, hown_eq, _, _, _, hov_eq⟩ :=
      hwf.exprWf.compat_eqUpToRegions (symTy_eqUpToRegions_trans heq_agg_dest heq_d)
        hc_core hc_d hr_core hr_d
    have hsplit_pts := live_place_pts_array_split (GF := GF) pc.env p_dst (.own 1)
      (triples.map (fun e => e.2.2.1)) elemMr (Int.ofNat n) elemSz elemAl hwf_agg hel_lay
    have hmat_list := ers_inst_materialize_arrayElems_fupd ci TermPost wit.L wit.Γ wit.Γ_symB wit.S
      wit.F_anon wit.llbcAnon F_agg p_dst (TyApp.poly elem_a tyApps_a cArgs_a trArgs_a)
      rty_el elemTy_d elemMr elemSz (symTy_eqUpToRegions_refl elemTy_d) hc_el htr_el hnc_el hr_el
      hm_el hsz_el 0 triples us Ps hlen_us hlen_Ps
      (fun k u hu => by
        have hk_lt : k < us.length := (List.getElem?_eq_some_iff.mp hu).1
        have hF := borShrFracMapOfList_atIdx (us.map wit.F_anon) k (by simpa using hk_lt)
        have hu_get : us[k] = u := List.getElem_eq_of_getElem? hu
        simp only [List.getElem_map, hu_get] at hF
        simpa [F_agg] using hF)
      (fun k e u P_k he hu hP => hmatch_all k e u P_k he hu hP)
    iintro ⟨Hpts, HP⟩
    icases hsplit_pts.mp $$ Hpts with ⟨%id_m, %off_m, Hmeta, %hlen_mv, Helems⟩
    have Helems' : ([∗list] k ↦ e ∈ triples,
          live_place_pts T pc.env (placeOffset p_dst ⟨(0 + k) * elemSz.raw⟩) (.own 1) e.2.2.1 elemMr) := by
      have h_map_pts : ∀ (j : Nat) (xs : List (PendingEntry T)),
          ([∗list] i ↦ mv ∈ xs.map (fun e => e.2.2.1),
            live_place_pts T pc.env (placeOffset p_dst ⟨(j + i) * elemSz.raw⟩) (.own 1) mv elemMr) ⊢@{IProp GF}
          ([∗list] k ↦ e ∈ xs,
            live_place_pts T pc.env (placeOffset p_dst ⟨(j + k) * elemSz.raw⟩) (.own 1) e.2.2.1 elemMr) := by
        intro j xs; induction xs generalizing j with
        | nil => iintro _; unfold BigSepL.bigSepL; itrivial
        | cons e tl ih =>
          simp only [List.map_cons]
          rw [(BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq, (BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq]
          iintro ⟨H0, Htl⟩
          isplitl [H0]; · iexact H0
          · have hih := ih (j + 1)
            have hsh1 : ([∗list] i ↦ mv ∈ tl.map (fun e => e.2.2.1),
                live_place_pts T pc.env (placeOffset p_dst ⟨(j + (i + 1)) * elemSz.raw⟩) (.own 1) mv elemMr) ⊢@{IProp GF}
                ([∗list] i ↦ mv ∈ tl.map (fun e => e.2.2.1),
                  live_place_pts T pc.env (placeOffset p_dst ⟨((j + 1) + i) * elemSz.raw⟩) (.own 1) mv elemMr) := by
              refine BigSepL.bigSepL_mono fun i _ _ => ?_; rw [Nat.add_assoc, Nat.add_comm 1 i]; exact .rfl
            have hsh2 : ([∗list] k ↦ e ∈ tl,
                live_place_pts T pc.env (placeOffset p_dst ⟨((j + 1) + k) * elemSz.raw⟩) (.own 1) e.2.2.1 elemMr) ⊢@{IProp GF}
                ([∗list] k ↦ e ∈ tl,
                  live_place_pts T pc.env (placeOffset p_dst ⟨(j + (k + 1)) * elemSz.raw⟩) (.own 1) e.2.2.1 elemMr) := by
              refine BigSepL.bigSepL_mono fun k _ _ => ?_; rw [Nat.add_assoc, Nat.add_comm 1 k]; exact .rfl
            exact (hsh1.trans hih).trans hsh2 $$ Htl
      have h0 : ([∗list] i ↦ mv ∈ triples.map (fun e => e.2.2.1),
            live_place_pts T pc.env (placeOffset p_dst ⟨i * elemSz.raw⟩) (.own 1) mv elemMr) ⊢@{IProp GF}
          ([∗list] i ↦ mv ∈ triples.map (fun e => e.2.2.1),
            live_place_pts T pc.env (placeOffset p_dst ⟨(0 + i) * elemSz.raw⟩) (.own 1) mv elemMr) := by
        refine BigSepL.bigSepL_mono fun i _ _ => ?_; rw [Nat.zero_add]; exact .rfl
      exact (h0.trans (h_map_pts 0 triples)) $$ Helems
    imod hmat_list $$ [Helems' HP] with ⟨%vs_llbc, %⟨hlen_vl, hbdp_vl, _⟩, Hown_el, Hov_el⟩
    · iframe Helems' HP
    have hown_core := evalTyAppPreds_poly_ownPlace_array ctx.κ hr_core hrl_a htrs_a hgp_a
      harr_ty hel_lay ci.γt p_dst vs_llbc (by rw [hlen_vl, hlen_t, hn_nat])
    have hbdp_arr : ∀ C bp it, C.extract? (.array elemTy vs) = some (.boxDerefPtr bp it) →
        symValCtxLLBC? C (.array vs_llbc) = symValCtxLLBC? C (wit_out.llbcAnon u_agg) := by
      intro C bp it hC
      rcases hbdp_case with hnone | ⟨u₀, v₀, hus, hvs, _⟩
      · exfalso
        have hm : bp ∈ boxDerefPtrPlacesInVal (.array elemTy vs) := by
          rw [SymValCtx.extract?_eq_some_iff] at hC; rw [hC]
          clear hC; induction C with
          | hole => simp [SymValCtx.plug, boxDerefPtrPlacesInVal]
          | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, boxDerefPtrPlacesInVal] using ih
          | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
            simp only [SymValCtx.plug, boxDerefPtrPlacesInVal, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
            exact ⟨_, by simp, ih⟩
        rw [boxDerefPtrPlacesInVal.eq_def, List.mem_flatMap] at hm
        rcases hm with ⟨⟨w, hw⟩, _, hbp⟩; rw [hnone w hw] at hbp; cases hbp
      · cases C with
        | array _ ls C' rs =>
          simp only [SymValCtx.extract?] at hC
          split at hC; · cases hC
          have hlen_ext : ls ++ C'.plug (.boxDerefPtr bp it) :: rs = vs := by
            have := (SymValCtx.extract?_eq_some_iff (.array _ ls C' rs) (.array elemTy vs) (.boxDerefPtr bp it)).mp hC
            simp only [SymValCtx.plug, SymVal.array.injEq] at this; exact this.2
          rw [hvs] at hlen_ext
          have hls0 : ls = [] := by cases ls with | nil => rfl | cons _ xs => simp at hlen_ext
          subst hls0; simp only [List.nil_append, List.cons.injEq] at hlen_ext
          have htr_len1 : triples.length = 1 := by rw [← hlen_t, ← hlen, hvs]; rfl
          cases triples with
          | nil => simp at htr_len1
          | cons e₀ tl =>
            cases tl with
            | cons _ _ => simp at htr_len1
            | nil =>
              cases vs_llbc with
              | nil => simp at hlen_vl
              | cons vl0 vl_tl =>
                cases vl_tl with
                | cons _ _ => simp at hlen_vl
                | nil =>
                  have hw0 : (e₀ :: ([] : List (PendingEntry T))).map Prod.fst = [e₀.1] := rfl
                  have hv0_eq : e₀.1 = C'.plug (.boxDerefPtr bp it) := by
                    have := hw0.symm.trans hmap_v; rw [hvs] at this
                    exact (List.cons.inj this).1.trans hlen_ext.1.symm
                  have hu0_eq : us[0]? = some u₀ := by rw [hus]; rfl
                  have hctx0 := hbdp_vl 0 e₀.1 vl0 u₀ C' bp it (by simp [hw0]) rfl hu0_eq
                    (by rw [hv0_eq, SymValCtx.extract?_plug])
                  have hlo : wit_out.llbcAnon u_agg = v_llbc_agg := hl_o.trans hl_p1
                  rw [hlo]; dsimp only [v_llbc_agg]; rw [hus]; simp [symValCtxLLBC?]
                  exact hctx0
        | _ => simp [SymValCtx.extract?] at hC
    imodintro
    iexists (.array vs_llbc)
    isplitr
    · ipureintro
      exact ⟨by simp, by simp [LLBCVal.hasOuterLoan], hbdp_arr, fun _ _ h => by cases h⟩
    isplitl [Hmeta Hown_el]
    · iapply (hown_eq ci.γt p_dst (.array vs_llbc)).mp
      rw [hown_core]
      iexists id_m, off_m
      rw [← hmty_core] at Hmeta
      isplitl [Hmeta]; · iexact Hmeta
      · iexact Hown_el
    · iapply (hov_eq wit_out.L wit_out.Γ wit_out.Γ_symB wit_out.S ci.γt
        (wit_out.F_anon u_agg) (.array elemTy vs) (.array vs_llbc)).mp
      iapply (OwnValLoanFrac_array_iff sc.env wit_out.L wit_out.Γ wit_out.Γ_symB wit_out.S ci.γt
        (wit_out.F_anon u_agg) elemTy elemTy_d vs n vs_llbc).mpr
      isplitr; · ipureintro; exact ⟨hlen, by rw [hlen_vl, ← hmap_v, List.length_map]⟩
      · have heq_len_vs : (triples.map Prod.fst).length = vs.length := by rw [hmap_v]
        have hF_rw : wit_out.F_anon u_agg = F_agg := hl_o.symm ▸ hF_o.trans hF_p1
        rw [hF_rw, hmap_v]
        rw [hmap_v, hlen_t] at Hov_el
        iapply hovl_o; iexact Hov_el
  unfold CharonSimInvPending CharonStateInterpPending
  isplitr; · ipureintro; exact hNoUb
  isplitr [Hpool Hext]
  · simp only [List.map_cons, List.map_nil]
    iexists wit_out
    isplitl [Hbody_out]; · iexact Hbody_out
    unfold PendingRuntimeMatch PendingRuntimeOne
    isplitr [ ]
    · iexists .array elemTy n, TyApp.poly id_a tyApps_a cArgs_a trArgs_a, rty_core, P_agg
      isplitr
      · ipureintro
        refine ⟨hl_o.symm ▸ hτ_o.trans hτ_p1, symTy_eqUpToRegions_refl _,
          hl_o.symm ▸ ht_o.trans ht_p1, hc_core, htr_core, hnc_core, hr_core, hmty_core,
          hsz_core, hwf.hWidePtrWf, hwf_agg, hv_nl,
          hl_o ▸ hl_p1 ▸ hllbc_ne_bot, hl_o ▸ hl_p1 ▸ hllbc_no_outer,
          (fun _ _ h => by
            have hlo : wit_out.llbcAnon u_agg = v_llbc_agg := hl_o.trans hl_p1
            rw [hlo] at h; dsimp only [v_llbc_agg] at h; split at h <;> cases h),
          hwp_agg, hmat_agg, (fun h => by simp [isDirectModeBPending] at h)⟩
      · iframe Hvv_agg HPs
    · itrivial
  · iframe Hpool Hext

end AggregateRepack

end Aeneas.IrisWP
