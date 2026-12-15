/-
  Phase-2 Lockstep `OwnWireOrigAt` Relay, Concrete `SplitPendingB3aHooks`, & End-to-End
  `M50` `ReorgOneWithEnv_splitPending_sound_ofWf{_ext}`
  (`Aeneas.IrisWP.CharonStateOpsSplitPendingInst`, Milestone `M50` / Phase 2).

  Imports `Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingWireStep` (`≤ 1,200` LoC, `0` `sorry`,
  `0` banned tokens):
  - **Section 1 (`sp_splitPending_relaySingle` & `sp_splitPending_relayMulti`)**:
      Single-target and multi-target `spDetachRelayWithWire` relays built on
      `sph_wireOrigAt_relay_step` and `sph_interpAbsOutEntries_of_pipeLists`.
  - **Section 2 (`splitPending_unfold_native`, `SplitPendingUpstreamDelta`, & `splitPendingB3aHooks_of_wf`)**:
      Concrete `SplitPendingB3aHooks GF sc` (hook-agnostic `[P1-1]`/`[P1-3]`, using
      `CharonExtRetInv` `[Companion-2]` and `slotResWit := some srWit` `[P1-2]`), plus
      `ReorgOneWithEnv_splitPending_sound_ofWf{_ext}`.
  - **Section 3**: Silent kernel sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingWireStep

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Single-Target & Multi-Target `spDetachRelayWithWire` Relays -/

section SplitPendingInstMainSection1

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem sp_mutBorrowsInVal_nodup_of_hole {ext : ExtSigEnv} {Ω : SymState}
    {h_bor : SymHole} {ℓ : LLBC.Loan} {v_inner : SymVal}
    (hc : CountingWF ext Ω) (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner)) :
    (mutBorrowsInVal v_inner).Nodup := by
  rw [List.nodup_iff_count_le_one]; intro ℓ_in
  have h1 := hc.mutCons.countEq ℓ_in; have h2 := hc.mutCons.loanCountLe ℓ_in
  have hle_ctx : (mutBorrowsInVal v_inner).count ℓ_in ≤ (mutBorrowsInVal (h_bor.ctx.plug (.borrowMut ℓ v_inner))).count ℓ_in := by
    rw [count_mutBorrowsInVal_plug]; simp only [mutBorrowsInVal, collectInVal_borrowMut, List.count_cons]; omega
  have hle_hole : (mutBorrowsInVal (h_bor.ctx.plug (.borrowMut ℓ v_inner))).count ℓ_in ≤
      (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => (mutBorrowsInVal v).count ℓ_in).sum +
      (Ω.anons.toList.map fun p => (mutBorrowsInVal p.2).count ℓ_in).sum := by
    rcases cntWrite?_root_replace hbor (SymHole.write?_read?_self hbor) with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · have hle := ProjCoverageWF.cntLe_sum_of_mem
        (f := fun p : LocalId × LocalSlot => match p.2 with | .dead _ => 0 | .live v => (mutBorrowsInVal v).count ℓ_in)
        ((Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx); dsimp only at hle; omega
    · have hle := ProjCoverageWF.cntLe_sum_of_mem
        (f := fun p : LLBC.Unnamed × SymVal => (mutBorrowsInVal p.2).count ℓ_in) ((Ω.getAnon?_eq_some_iff_mem_toList u _).mp hu)
      dsimp only at hle; omega
  have hsum_loc : (Ω.locals.toList.flatMap fun p => p.2.mutBorrows).count ℓ_in =
      (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => (mutBorrowsInVal v).count ℓ_in).sum := by
    induction Ω.locals.toList with | nil => simp | cons p ps ih => cases p.2 <;> simp [LocalSlot.mutBorrows, List.count_append, ih]
  have hsum_an : (Ω.anons.toList.flatMap fun p => mutBorrowsInVal p.2).count ℓ_in =
      (Ω.anons.toList.map fun p => (mutBorrowsInVal p.2).count ℓ_in).sum := by
    induction Ω.anons.toList with | nil => simp | cons p ps ih => simp [List.count_append, ih]
  have htot := SymState.count_allMutBorrows_eq Ω ℓ_in
  dsimp only [mutBorrowCount, mutLoanCount] at h1 h2; rw [htot, hsum_loc, hsum_an] at h1; omega

private theorem sph_nestedInnerWireAgreedPins_dup
    (krateEnv : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (γMap : RegionVar → Option GName) (ℓ_outer : LLBC.Loan) :
    ∀ (v : SymVal) (τ : SymTy) (ni : RegionVar → Nat),
      (NestedInnerWireAgreedPinsStep (GF := GF) krateEnv L io placePin γMap ℓ_outer ni v τ).1 ⊢@{IProp GF}
        (NestedInnerWireAgreedPinsStep (GF := GF) krateEnv L io placePin γMap ℓ_outer ni v τ).1 ∗
        (NestedInnerWireAgreedPinsStep (GF := GF) krateEnv L io placePin γMap ℓ_outer ni v τ).1 := by
  have hlist : ∀ (vs : List SymVal) (τs : List SymTy) (ni : RegionVar → Nat),
      (∀ v ∈ vs, ∀ τ' ni',
        (NestedInnerWireAgreedPinsStep (GF := GF) krateEnv L io placePin γMap ℓ_outer ni' v τ').1 ⊢@{IProp GF}
          (NestedInnerWireAgreedPinsStep (GF := GF) krateEnv L io placePin γMap ℓ_outer ni' v τ').1 ∗
          (NestedInnerWireAgreedPinsStep (GF := GF) krateEnv L io placePin γMap ℓ_outer ni' v τ').1) →
      (NestedInnerWireAgreedPinsList (GF := GF) krateEnv L io placePin γMap ℓ_outer ni vs τs).1 ⊢@{IProp GF}
        (NestedInnerWireAgreedPinsList (GF := GF) krateEnv L io placePin γMap ℓ_outer ni vs τs).1 ∗
        (NestedInnerWireAgreedPinsList (GF := GF) krateEnv L io placePin γMap ℓ_outer ni vs τs).1 := by
    intro vs; induction vs with
    | nil => intro τs ni _; rw [NestedInnerWireAgreedPinsList.eq_def]; iintro _; isplitr <;> itrivial
    | cons v vs ihv =>
      intro τs ni hih; cases τs with
      | nil => rw [NestedInnerWireAgreedPinsList.eq_def]; iintro _; isplitr <;> itrivial
      | cons τ τs =>
        rw [NestedInnerWireAgreedPinsList.eq_def]; dsimp only
        iintro ⟨H1, H2⟩
        icases (hih v (.head _) τ ni) $$ H1 with ⟨H1a, H1b⟩
        icases (ihv τs _ (fun z hz => hih z (.tail _ hz))) $$ H2 with ⟨H2a, H2b⟩
        isplitl [H1a H2a] <;> [iframe H1a H2a; iframe H1b H2b]
  intro v; induction v using SymVal.ind with
  | box w ih =>
    intro τ ni; rw [NestedInnerWireAgreedPinsStep.eq_def]
    cases τ with | box i => exact ih i ni | pattern _ _ => rw [NestedInnerWireAgreedPinsStep.eq_def]; iintro _; isplitr <;> itrivial | _ => iintro _; isplitr <;> itrivial
  | borrowMut ℓ_in w ih =>
    intro τ ni; rw [NestedInnerWireAgreedPinsStep.eq_def]
    cases τ with
    | pattern _ _ => iintro _; isplitr <;> itrivial
    | ref r i rk => cases rk with
      | Shared => iintro _; isplitr <;> itrivial
      | Mut =>
        dsimp only
        have hhere :
            (match (placePin (.loanInner (io ℓ_outer) r))[ni r]? with
             | some p_in => iprop((L ℓ_in) ↦addr p_in)
             | none => iprop(∃ p_in : MrPlace, (L ℓ_in) ↦addr p_in ∗
                 match γMap r with | some γ_w => spWireAgreed (GF := GF) γ_w (ni r) p_in | none => iprop(emp))) ⊢@{IProp GF}
            (match (placePin (.loanInner (io ℓ_outer) r))[ni r]? with
             | some p_in => iprop((L ℓ_in) ↦addr p_in)
             | none => iprop(∃ p_in : MrPlace, (L ℓ_in) ↦addr p_in ∗
                 match γMap r with | some γ_w => spWireAgreed (GF := GF) γ_w (ni r) p_in | none => iprop(emp))) ∗
            (match (placePin (.loanInner (io ℓ_outer) r))[ni r]? with
             | some p_in => iprop((L ℓ_in) ↦addr p_in)
             | none => iprop(∃ p_in : MrPlace, (L ℓ_in) ↦addr p_in ∗
                 match γMap r with | some γ_w => spWireAgreed (GF := GF) γ_w (ni r) p_in | none => iprop(emp))) := by
          cases (placePin (.loanInner (io ℓ_outer) r))[ni r]? with
          | some p_in => iintro #Hp; isplitr <;> iexact Hp
          | none =>
            cases hγ : γMap r with
            | none => iintro ⟨%p_in, #Hp, _⟩; isplitr <;> (iexists p_in; isplitr; iexact Hp; itrivial)
            | some γ_w =>
              iintro ⟨%p_in, #Hp, #Hag⟩
              isplitr <;> (iexists p_in; isplitr; iexact Hp; iexact Hag)
        split
        · iintro ⟨H1, H2⟩
          icases hhere $$ H1 with ⟨H1a, H1b⟩
          icases (ih i _) $$ H2 with ⟨H2a, H2b⟩
          isplitl [H1a H2a] <;> [iframe H1a H2a; iframe H1b H2b]
        · exact hhere
    | _ => iintro _; isplitr <;> itrivial
  | tuple vs ih =>
    intro τ ni; rw [NestedInnerWireAgreedPinsStep.eq_def]
    cases τ with
    | tuple τs => exact hlist vs τs ni fun z hz => ih z hz
    | adt id rs ts cs trs =>
      dsimp only
      cases structFieldSymTys? krateEnv id rs ts cs trs with
      | none => iintro _; isplitr <;> itrivial
      | some fTys => exact hlist vs fTys ni fun z hz => ih z hz
    | _ => iintro _; isplitr <;> itrivial
  | variant id vid disc vs ih =>
    intro τ ni; rw [NestedInnerWireAgreedPinsStep.eq_def]
    cases τ with
    | adt id' rs ts cs trs =>
      dsimp only
      cases enumVariantFieldSymTys? krateEnv id' vid disc rs ts cs trs with
      | none => iintro _; isplitr <;> itrivial
      | some vTys => exact hlist vs vTys ni fun z hz => ih z hz
    | _ => iintro _; isplitr <;> itrivial
  | array _ es ih | slice _ es ih =>
    intro τ ni; rw [NestedInnerWireAgreedPinsStep.eq_def]
    cases τ with
    | array el _ | slice el => exact hlist es (es.map fun _ => el) ni fun z hz => ih z hz
    | _ => iintro _; isplitr <;> itrivial
  | _ =>
    intro τ ni; cases τ <;> rw [NestedInnerWireAgreedPinsStep.eq_def] <;> (iintro _; isplitr <;> itrivial)

private theorem sp_splitPending_relay_pins
    (sc : CharonStateCtx T GF Eff pc krate fd) (hstaticWf : SplitPendingStaticWf sc)
    {γt : LLBCThreadId} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec)
    {srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes}
    (γMap : RegionVar → Option GName)
    (ℓ : LLBC.Loan) (ty_in : SymTy) (v_inner : SymVal)
    (hsrCoh : CharonSlotResWitCoherent sc γt Ω env_exec wit srWit)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hOrig : SymBOrigTyOk sc.env.krate wit.Γ_symB v_inner ty_in)
    (hloan : ∃ outerId idx h_bor,
      (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in) ∧
      h_bor.read? Ω = some (.borrowMut ℓ v_inner) ∧
      ty_in.hasBorrows = true ∧ v_inner.canSplitPendingMut = true)
    (hleaf_γ : ∀ ℓ_in r j ty', SpNestedBorrowMutLeafAt ℓ_in r j ty' v_inner ty_in →
      (srWit.placePin (.loanInner (env_exec.innerOrigin ℓ) r))[j]? = none →
      ∃ γ_w, γMap r = some γ_w ∧
        ∀ j' p_in, srWit.ticketOf (.loanInner (env_exec.innerOrigin ℓ) r) j' p_in ⊢@{IProp GF}
          spWireAgreed (GF := GF) γ_w j' p_in)
    (R_reg : List RegionVar) (isDag : Bool) (fs_pipe : List AbsEntryFrac)
    (R_all : List RegionVar := R_reg)
    (hR_nd : R_reg.Nodup) (hR_ne : .erased ∉ R_reg)
    (hok : (if isDag then splitPendingArgOKDag R_all v_inner ty_in else splitPendingArgOK R_all v_inner ty_in) = true)
    (hnoOv : isDag = true → splitPendingTargetNoOverlap R_reg v_inner ty_in = true)
    (hlen_pipe : (if isDag then (splitPendingByTyDag R_reg v_inner ty_in).2 else (splitPendingByTy R_reg v_inner ty_in).2).length = fs_pipe.length) :
    ∀ m_out : SlotValMap sc.ctx,
      ⊢@{IProp GF}
        (NestedInnerWireAgreedPins sc.env.krate wit.L env_exec.innerOrigin wit.placePin γMap ℓ (fun _ => 0) v_inner ty_in -∗
         WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
           (dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) R_reg ty_in) m_out -∗
         |={⊤}=> InterpAbsOutEntries sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U
           (splitPendingPostMap sc.ctx (env_exec.innerOrigin ℓ) R_reg v_inner ty_in m_out)
           (if isDag then (splitPendingByTyDag R_reg v_inner ty_in).2 else (splitPendingByTy R_reg v_inner ty_in).2) fs_pipe) := by
  obtain ⟨outerId, idx, h_bor, hloan_r, hbor, hborTy, hvalid⟩ := hloan
  have hsplitOK_r : ∃ R, splitPendingArgOK R v_inner ty_in = true ∨ splitPendingArgOKDag R v_inner ty_in = true :=
    ⟨R_all, by cases isDag <;> [left; right] <;> simpa using hok⟩
  have hredex := hsrCoh.splitPending_redex_coh outerId idx h_bor ℓ ty_in v_inner hloan_r hbor hborTy hvalid hsplitOK_r
  rcases hredex with ⟨_, _, hner, hnbs, h5_fn, _, _, _, hnod_shr, _, hwire_fn, _⟩
  have hnd_m : (mutBorrowsInVal v_inner).Nodup := sp_mutBorrowsInVal_nodup_of_hole hwf.countingWF hbor
  have hnd_s : (symBsInVal v_inner).Nodup := hnod_shr.1
  have hno_all : ∀ r ∈ R_reg, splitPendingTargetNoOverlap [r] v_inner ty_in = true := fun r hr => by
    cases isDag
    · have hok_s : splitPendingArgOK R_all v_inner ty_in = true := by simpa using hok
      clear * - hok_s; induction v_inner using SymVal.ind generalizing ty_in with
      | borrowMut _ w ih => cases ty_in with | ref _ i rk => cases rk with | Shared => simp [splitPendingArgOK] at hok_s | Mut =>
        simp only [splitPendingArgOK, Bool.and_eq_true] at hok_s
        simp only [splitPendingTargetNoOverlap, Bool.and_eq_true, ih hok_s.2.2, Bool.and_true]
        simp [sp_hasBorrows_false_imp_not_containsRegion r hok_s.1.2] | _ => simp [splitPendingArgOK] at hok_s
      | box w ih => cases ty_in with | box i => exact ih (by simpa [splitPendingArgOK] using hok_s) | _ => simp [splitPendingArgOK] at hok_s
      | tuple vs ih => obtain ⟨ts, rfl, hlen⟩ := (sp_sc_argOK_container_shape ⟨R_all, Or.inl hok_s⟩).1 vs rfl
        simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at hok_s
        simp only [splitPendingTargetNoOverlap, List.all_eq_true]; intro ⟨⟨vᵢ, hv⟩, tᵢ⟩ hm; exact ih vᵢ hv (hok_s.2 _ hm)
      | array _ es ih => obtain ⟨el, _, rfl, _⟩ := (sp_sc_argOK_container_shape ⟨R_all, Or.inl hok_s⟩).2.2.1 _ es rfl
        simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at hok_s
        simp only [splitPendingTargetNoOverlap, List.all_eq_true]; intro ⟨e, he⟩ _; exact ih e he (hok_s.2 ⟨e, he⟩ (List.mem_attach _ _))
      | slice _ es ih => obtain ⟨el, rfl⟩ := (sp_sc_argOK_container_shape ⟨R_all, Or.inl hok_s⟩).2.2.2 _ es rfl
        simp only [splitPendingArgOK, List.all_eq_true] at hok_s
        simp only [splitPendingTargetNoOverlap, List.all_eq_true]; intro ⟨e, he⟩ _; exact ih e he (hok_s ⟨e, he⟩ (List.mem_attach _ _))
      | _ => simp [splitPendingTargetNoOverlap]
    · have hno' := hnoOv rfl; clear * - hr hno' hok hborTy hsplitOK_r
      have hok_d : splitPendingArgOKDag R_all v_inner ty_in = true := by simpa using hok
      induction v_inner using SymVal.ind generalizing ty_in with
      | borrowMut _ w ih => cases ty_in with | ref ρ i rk => cases rk with | Shared => simp [splitPendingArgOKDag] at hok_d | Mut =>
        simp only [splitPendingArgOKDag, Bool.and_eq_true] at hok_d
        simp only [splitPendingTargetNoOverlap, Bool.and_eq_true, Bool.not_eq_true'] at hno' ⊢
        refine ⟨?_, ih hok_d.2 hno'.2⟩
        by_cases hρ : ρ = r
        · subst hρ; simp only [List.contains, beq_self_eq_true, Bool.true_and, Bool.and_eq_false_iff, Bool.eq_false_iff] at hno' ⊢
          have hcR : R_reg.contains ρ = true := List.contains_iff_mem.mpr hr
          have hnc : i.containsAnyRegion R_reg = false := Bool.eq_false_iff.mpr fun ht => by rw [hcR, ht] at hno'; exact hno'.1 rfl
          intro hc; simp only [SymTy.containsAnyRegion, Bool.or_eq_false_iff, Bool.not_eq_true'] at hc
          simp only [SymTy.containsAnyRegion, List.any_eq_true] at hnc; exact hnc ⟨ρ, hr, hc⟩
        · simp [List.contains, hρ]
      | box w ih => cases ty_in with | box i => exact ih (by simpa [splitPendingArgOKDag] using hok_d) (by simpa [splitPendingTargetNoOverlap] using hno') | _ => simp [splitPendingArgOKDag] at hok_d
      | tuple vs ih => obtain ⟨ts, rfl, hlen⟩ := (sp_sc_argOK_container_shape ⟨R_all, Or.inr hok_d⟩).1 vs rfl
        simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at hok_d
        simp only [splitPendingTargetNoOverlap, List.all_eq_true] at hno' ⊢; intro ⟨⟨vᵢ, hv⟩, tᵢ⟩ hm; exact ih vᵢ hv (hok_d.2 _ hm) (hno' _ hm)
      | array _ es ih => obtain ⟨el, _, rfl, _⟩ := (sp_sc_argOK_container_shape ⟨R_all, Or.inr hok_d⟩).2.2.1 _ es rfl
        simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at hok_d
        simp only [splitPendingTargetNoOverlap, List.all_eq_true] at hno' ⊢; intro ⟨e, he⟩ _; exact ih e he (hok_d.2 ⟨e, he⟩ (List.mem_attach _ _)) (hno' ⟨e, he⟩ (List.mem_attach _ _))
      | slice _ es ih => obtain ⟨el, rfl⟩ := (sp_sc_argOK_container_shape ⟨R_all, Or.inr hok_d⟩).2.2.2 _ es rfl
        simp only [splitPendingArgOKDag, List.all_eq_true] at hok_d
        simp only [splitPendingTargetNoOverlap, List.all_eq_true] at hno' ⊢; intro ⟨e, he⟩ _; exact ih e he (hok_d ⟨e, he⟩ (List.mem_attach _ _)) (hno' ⟨e, he⟩ (List.mem_attach _ _))
      | _ => simp [splitPendingTargetNoOverlap]
  have hsymB_clean : ∀ σ τ_s, SpNestedSymBAt σ τ_s v_inner ty_in → τ_s.hasBorrows = true → spTyHasNoBorrowAdtOrSlice τ_s = true := fun σ τ_s hm hbt => by
    obtain ⟨hcon, _, hor_fn⟩ := sph_nestedSymBAt_props sc.env.krate wit.Γ_symB hm hsplitOK_r hOrig
    have hst := (sp_symStateContains_of_hole_borrowMut hbor).2.1 σ τ_s hcon
    obtain ⟨e, hg, _⟩ := hsrCoh.symB_ok σ hst.1
    obtain ⟨⟨R_e, hok_e⟩, _, _, _, hnbs_e⟩ := h5_fn σ τ_s e hm hbt hg
    have hor := hor_fn e hg; rw [← hor]
    exact sph_spTyHasNoBorrowAdtOrSlice_of_argOK ⟨R_e, Or.inr hok_e⟩ hnbs_e (fun σ' τ' hm' _ => by
      exfalso
      have hcon' := (sph_nestedSymBAt_props sc.env.krate wit.Γ_symB hm' ⟨R_e, Or.inr hok_e⟩
        (sp_hooks_symBOrigTyOk_of_hasNoSymB sc.env.krate wit.Γ_symB e.valSym e.origTy e.noSymB)).1
      have hf := sph_hasNoSymB_false_of_containsSymBTy hcon'; rw [e.noSymB] at hf; cases hf) (hor.symm ▸ hbt)
  intro m_out
  iintro Hpins_in Hbag; imodintro
  let bagEntry : RegionVar → IProp GF := fun r =>
    match ty_in.giveBackSlotTy? [r] with
    | some τ_s => SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loanInner (env_exec.innerOrigin ℓ) r) τ_s m_out
    | none => iprop(emp)
  have hbag_split : WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        (dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) R_reg ty_in) m_out ⊣⊢@{IProp GF}
      ([∗list] r ∈ R_reg, bagEntry r) := by
    unfold WireSlotBag dagSplitPending_wireKeys
    clear h5_fn hnod_shr hwire_fn hno_all hsymB_clean; induction R_reg with
    | nil => simp [bagEntry]
    | cons r rs ih =>
      simp only [List.filterMap_cons, bagEntry]
      cases hg : ty_in.giveBackSlotTy? [r] with
      | none =>
        refine (ih (List.nodup_cons.mp hR_nd).2 fun hr => hR_ne (.tail _ hr)).trans ?_
        exact BI.emp_sep.symm.trans (BigSepL.bigSepL_cons (PROP := IProp GF)).2
      | some τ_s =>
        simp only [Option.map_some, BigSepL.bigSepL_cons]
        exact BI.sep_congr .rfl (ih (List.nodup_cons.mp hR_nd).2 fun hr => hR_ne (.tail _ hr))
  irevert Hbag; rw [hbag_split.1]; iintro Hbag_list
  have hlen_extract : ([∗list] r ∈ R_reg, bagEntry r) ⊢@{IProp GF}
      ⌜∀ r ∈ R_reg, ∀ slotTy a_slot, ty_in.giveBackSlotTy? [r] = some slotTy →
        m_out.getTyped? (.loanInner (env_exec.innerOrigin ℓ) r) slotTy = some a_slot →
        spCarrierArrayLensMatch sc.ctx r ty_in slotTy a_slot⌝ ∗
      ([∗list] r ∈ R_reg, bagEntry r) := by
    have aux : ∀ (rs : List RegionVar), (∀ r ∈ rs, (ty_in.giveBackSlotTy? [r]).isSome = true → symTyFuelSize ty_in ≤ 32) →
        ([∗list] r ∈ rs, bagEntry r) ⊢@{IProp GF}
        ⌜∀ r ∈ rs, ∀ slotTy a_slot, ty_in.giveBackSlotTy? [r] = some slotTy →
          m_out.getTyped? (.loanInner (env_exec.innerOrigin ℓ) r) slotTy = some a_slot →
          spCarrierArrayLensMatch sc.ctx r ty_in slotTy a_slot⌝ ∗
        ([∗list] r ∈ rs, bagEntry r) := by
      intro rs _; induction rs with
      | nil => iintro H; isplitr; ipureintro; intro _ h; cases h; exact H
      | cons r rs ihr =>
        rw [BigSepL.bigSepL_cons]; iintro ⟨Hhd, Htl⟩
        icases ihr $$ Htl with ⟨%htl, Htl'⟩
        cases hg : ty_in.giveBackSlotTy? [r] with
        | none =>
          isplitr; · ipureintro; intro r' hr' s a hg'; rcases List.mem_cons.mp hr' with rfl | h_tl
            · rw [hg] at hg'; cases hg'
            · exact htl r' h_tl s a hg'
          · rw [BigSepL.bigSepL_cons]; iframe Hhd Htl'
        | some slotTy =>
          dsimp only [bagEntry] at Hhd; rw [hg] at Hhd; unfold SlotResEntry at Hhd
          icases Hhd with ⟨%a₀, %⟨hm₀, hbr₀⟩, Hsr₀⟩
          have h32_in : symTyFuelSize ty_in ≤ 32 := (hwire_fn r (by simp [hg])).2.1
          ihave Hw0 := (srWit.wire_equiv (env_exec.innerOrigin ℓ) r slotTy a₀).1 $$ Hsr₀
          ihave Hw_al : (OwnWireOrigAtStep sc.env sc.ctx sc.bridge srWit.opaqueSpec γt
              (srWit.shrPoolOf (.loanInner (env_exec.innerOrigin ℓ) r))
              (srWit.subTicketOf (.loanInner (env_exec.innerOrigin ℓ) r))
              (srWit.ticketOf (.loanInner (env_exec.innerOrigin ℓ) r))
              (srWit.wireOuterLoanOf (.loanInner (env_exec.innerOrigin ℓ) r))
              r 32 ty_in (srWit.placePin (.loanInner (env_exec.innerOrigin ℓ) r)) slotTy.eraseSlotTy _).1 $$ [Hw0] := by
            unfold OwnWireSlotRes OwnWireSlotResBody at Hw0; rw [(hwire_fn r (by simp [hg])).1] at Hw0; exact Hw0
          ihave %hal₀ := sph_ownWireOrigAt_arrayLensMatch srWit.opaqueSpec γt
            (srWit.shrPoolOf (.loanInner (env_exec.innerOrigin ℓ) r))
            (srWit.subTicketOf (.loanInner (env_exec.innerOrigin ℓ) r))
            (srWit.ticketOf (.loanInner (env_exec.innerOrigin ℓ) r))
            (srWit.wireOuterLoanOf (.loanInner (env_exec.innerOrigin ℓ) r)) r 32 0 ty_in
            (srWit.placePin (.loanInner (env_exec.innerOrigin ℓ) r)) slotTy a₀ hg $$ Hw_al
          ihave Hsr_back := (srWit.wire_equiv (env_exec.innerOrigin ℓ) r slotTy a₀).2 $$ Hw_al
          isplitr
          · ipureintro; intro r' hr' s a hg' hm'; rcases List.mem_cons.mp hr' with rfl | h_tl
            · rw [hg] at hg'; cases hg'; rw [hm₀] at hm'; cases hm'; exact hal₀
            · exact htl r' h_tl s a hg' hm'
          · rw [BigSepL.bigSepL_cons]; isplitl [Hsr_back]
            · dsimp only [bagEntry]; rw [hg]; unfold SlotResEntry; iexists a₀; isplitr; ipureintro; exact ⟨hm₀, hbr₀⟩; exact Hsr_back
            · exact Htl'
    exact aux R_reg fun r _ _ => (hwire_fn r (by assumption)).2.1
  icases hlen_extract $$ Hbag_list with ⟨%harr_len, Hbag_list⟩
  have hagree_all := sph_splitPendingPostMap_agrees sc.ctx (env_exec.innerOrigin ℓ) R_reg v_inner ty_in m_out
    hR_nd hR_ne hnd_m hsplitOK_r hnbs harr_len
  iapply (sph_interpAbsOutEntries_of_pipeLists sc wit
    (splitPendingPostMap sc.ctx (env_exec.innerOrigin ℓ) R_reg v_inner ty_in m_out)
    R_reg hR_nd hR_ne (R_all := R_all) (isDag := isDag) hok hnoOv hlen_pipe)
  icases (BigSepL.bigSepL_const_sep_dup R_reg
      (NestedInnerWireAgreedPins sc.env.krate wit.L env_exec.innerOrigin wit.placePin γMap ℓ (fun _ => 0) v_inner ty_in)
      (fun _ _ => sph_nestedInnerWireAgreedPins_dup sc.env.krate wit.L env_exec.innerOrigin wit.placePin γMap ℓ v_inner ty_in (fun _ => 0))) $$ Hpins_in with Hpins_list
  iapply (BigSepL.bigSepL_mono (fun _ r hr => ?_)) $$ [Hpins_list Hbag_list]
  · exact BigSepL.bigSepL_sep.2 ⟨Hpins_list, Hbag_list⟩
  · have hr_m := List.mem_of_getElem? hr
    have hr_ne : r ≠ .erased := fun h => hR_ne (h ▸ hr_m)
    cases hg : ty_in.giveBackSlotTy? [r] with
    | none =>
      have hnil := sph_spPipeLists_nil_of_giveBack_none hsplitOK_r hg
      dsimp only [bagEntry]; rw [hg]; iintro ⟨_, _⟩; rw [hnil.1, hnil.2]; isplitr <;> itrivial
    | some slotTy =>
      dsimp only [bagEntry]; rw [hg]; unfold SlotResEntry; iintro ⟨Hpins_r, %a_slot, %⟨hm_get, _⟩, Hsr⟩
      have hwire_c := hwire_fn r (by simp [hg])
      ihave Hwire := (srWit.wire_equiv (env_exec.innerOrigin ℓ) r slotTy a_slot).1 $$ Hsr
      unfold OwnWireSlotRes OwnWireSlotResBody at Hwire; rw [hwire_c.1] at Hwire; unfold OwnWireOrigAt at Hwire
      have hcl_in : spTyHasNoBorrowAdtOrSlice ty_in = true := sph_spTyHasNoBorrowAdtOrSlice_of_argOK hsplitOK_r hnbs hsymB_clean hborTy
      exact sph_wireOrigAt_relay_step hstaticWf hsrCoh γMap ℓ ty_in v_inner r hr_ne (by simp [hg])
        ⟨hwire_c.2.2.1, fun ℓ_in j ty' hsp hnone => hleaf_γ ℓ_in r j ty' hsp hnone, hwire_c.2.2.2⟩
        32 (symValFuelSize v_inner + symTyFuelSize ty_in + 1) 0 0 (fun _ => 0) v_inner ty_in
        (srWit.placePin (.loanInner (env_exec.innerOrigin ℓ) r)) slotTy a_slot
        (splitPendingPostMap sc.ctx (env_exec.innerOrigin ℓ) R_reg v_inner ty_in m_out)
        hwire_c.2.1 hwire_c.2.1 (Nat.lt_succ_self _) hcl_in hsplitOK_r hnd_m hnd_s hner hnbs (hno_all r hr_m)
        hg (harr_len r hr_m slotTy a_slot hg hm_get) rfl rfl (Or.inr rfl)
        (hagree_all r slotTy a_slot hr_m hg hm_get) (fun _ _ h => h) hsymB_clean (fun _ _ h => h) (fun _ _ _ h => h)
        $$ Hpins_r Hwire

theorem sp_splitPending_relaySingle
    (sc : CharonStateCtx T GF Eff pc krate fd) (hstaticWf : SplitPendingStaticWf sc) :
    ∀ {γt : LLBCThreadId} {Ω : SymState} {env_exec : SymExecEnv sc.ctx} (wit : CharonStateWit sc γt Ω env_exec)
      (ℓ : LLBC.Loan) (ty_in : SymTy) (v_inner : SymVal) (R_reg : List RegionVar)
      (a : sc.ctx.carrier ty_in) (outerEs : List AbsProjEntry) (fs_outer fs_pipe : List AbsEntryFrac),
      R_reg.Nodup → .erased ∉ R_reg → v_inner.canSplitPendingMut = true →
      splitPendingArgOK R_reg v_inner ty_in = true →
      valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_inner ty_in a →
      SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty_in a →
      outerEs.length = fs_outer.length →
      (splitPendingByTy R_reg v_inner ty_in).2.length = fs_pipe.length →
      outerEs.flatMap absOutKeysOfEntry = [] →
      spDetachRelayWithWire sc γt Ω env_exec wit ℓ ty_in v_inner -∗
      (∃ (P_outer P_pipe : IProp GF), P_outer ∗ P_pipe ∗
        ⌜(∀ m_out : SlotValMap sc.ctx, ⊢@{IProp GF} (P_outer -∗ |={⊤}=>
            WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (outerEs.flatMap absOutKeysOfEntry)
              (if (splitPendingByTy R_reg v_inner ty_in).1.hasBorrows then (splitPendingOuterMap sc.ctx R_reg v_inner ty_in a).union m_out else m_out))) ∧
          (∀ m_out : SlotValMap sc.ctx, ⊢@{IProp GF} (P_pipe -∗
            WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) R_reg ty_in) m_out -∗
            |={⊤}=> InterpAbsOutEntries sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U
              (splitPendingPostMap sc.ctx (env_exec.innerOrigin ℓ) R_reg v_inner ty_in m_out) (splitPendingByTy R_reg v_inner ty_in).2 fs_pipe))⌝) := by
  intro γt Ω env_exec wit ℓ ty_in v_inner R_reg a outerEs fs_outer fs_pipe hR_nd hR_ne _ hok _ _ _ _ hlen_p hnil_out
  iintro ⟨%srWit, %γMap, %⟨hsrCoh, _, hwf, _, _, hOrig, hloan, hleaf_γ⟩, Hpins⟩
  iexists iprop(emp), (NestedInnerWireAgreedPins sc.env.krate wit.L env_exec.innerOrigin wit.placePin γMap ℓ (fun _ => 0) v_inner ty_in)
  isplitr; · itrivial
  isplitl [Hpins]; · iexact Hpins
  ipureintro; refine ⟨fun m_out => splitPending_relayOuter_of_outKeys_nil sc wit.L γt wit.slotRes wit.U outerEs _ hnil_out, ?_⟩
  exact sp_splitPending_relay_pins sc hstaticWf wit γMap ℓ ty_in v_inner hsrCoh hwf hOrig hloan hleaf_γ
    R_reg false fs_pipe R_reg hR_nd hR_ne hok (fun h => by cases h) hlen_p

theorem sp_splitPending_relayMulti
    (sc : CharonStateCtx T GF Eff pc krate fd) (hstaticWf : SplitPendingStaticWf sc) :
    ∀ {γt : LLBCThreadId} {Ω : SymState} {env_exec : SymExecEnv sc.ctx} (wit : CharonStateWit sc γt Ω env_exec)
      (ℓ : LLBC.Loan) (ty_in : SymTy) (v_inner : SymVal) (targets : List SplitPendingTarget)
      (a : sc.ctx.carrier ty_in) (outerEs : List AbsProjEntry)
      (fs_outer : List AbsEntryFrac) (fs_t_of : SplitPendingTarget → List AbsEntryFrac),
      targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg) →
      (∀ t ∈ targets, t.R_reg.Nodup ∧ .erased ∉ t.R_reg) →
      v_inner.canSplitPendingMut = true →
      splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true →
      (∀ t ∈ targets, splitPendingTargetNoOverlap t.R_reg v_inner ty_in = true) →
      valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some outerEs →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_inner ty_in a →
      SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty_in a →
      outerEs.length = fs_outer.length →
      (∀ t ∈ targets, (splitPendingByTyDag t.R_reg v_inner ty_in).2.length = (fs_t_of t).length) →
      outerEs.flatMap absOutKeysOfEntry = [] →
      spDetachRelayWithWire sc γt Ω env_exec wit ℓ ty_in v_inner -∗
      (∃ (P_outer : IProp GF) (P_target : SplitPendingTarget → IProp GF), P_outer ∗ ([∗list] t ∈ targets, P_target t) ∗
        ⌜(∀ m_out : SlotValMap sc.ctx, ⊢@{IProp GF} (P_outer -∗ |={⊤}=>
            WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (outerEs.flatMap absOutKeysOfEntry)
              (if (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1.hasBorrows then
                (splitPendingOuterMap sc.ctx (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in a).union m_out
              else m_out))) ∧
          (∀ t ∈ targets, ∀ m_out : SlotValMap sc.ctx, ⊢@{IProp GF} (P_target t -∗
            WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) t.R_reg ty_in) m_out -∗
            |={⊤}=> InterpAbsOutEntries sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U
              (splitPendingPostMap sc.ctx (env_exec.innerOrigin ℓ) t.R_reg v_inner ty_in m_out)
              (splitPendingByTyDag t.R_reg v_inner ty_in).2 (fs_t_of t)))⌝) := by
  intro γt Ω env_exec wit ℓ ty_in v_inner targets a outerEs fs_outer fs_t_of
    _ htargets_reg _ hsplitOK htargetNoOverlap _ _ _ _ hlen_pipes hnil_out
  iintro ⟨%srWit, %γMap, %⟨hsrCoh, _, hwf, _, _, hOrig, hloan, hleaf_γ⟩, Hpins⟩
  let P_all : IProp GF := NestedInnerWireAgreedPins sc.env.krate wit.L env_exec.innerOrigin wit.placePin γMap ℓ (fun _ => 0) v_inner ty_in
  iexists iprop(emp), (fun _ => P_all)
  isplitr; · itrivial
  isplitl [Hpins]
  · exact BigSepL.bigSepL_const_sep_dup targets P_all (fun _ _ => sph_nestedInnerWireAgreedPins_dup sc.env.krate wit.L env_exec.innerOrigin wit.placePin γMap ℓ v_inner ty_in (fun _ => 0)) $$ Hpins
  · ipureintro; refine ⟨fun m_out => splitPending_relayOuter_of_outKeys_nil sc wit.L γt wit.slotRes wit.U outerEs _ hnil_out, fun t ht => ?_⟩
    exact sp_splitPending_relay_pins sc hstaticWf wit γMap ℓ ty_in v_inner hsrCoh hwf hOrig hloan hleaf_γ
      t.R_reg true (fs_t_of t) (targets.flatMap SplitPendingTarget.R_reg) (htargets_reg t ht).1 (htargets_reg t ht).2
      hsplitOK (fun _ => htargetNoOverlap t ht) (hlen_pipes t ht)

end SplitPendingInstMainSection1

/-! ## Section 2: `SplitPendingUpstreamDelta`, Concrete `SplitPendingB3aHooks`, & Soundness -/

section SplitPendingInstMainSection2

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Minimal post-`#48` runtime witness delta for `SplitPending`: each sealed
    `CharonStateInterp` state unpacks into a coherent `CharonSlotResWit` witness. -/
structure SplitPendingUpstreamDelta
    (sc : CharonStateCtx T GF Eff pc krate fd) : Prop where
  slotResWitCoherent :
    ∀ {extPin γt γf fr Ω env_exec},
      CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
        ∃ (wit' : CharonStateWit sc γt Ω env_exec)
          (srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit'.L γt wit'.slotRes),
          ⌜CharonSlotResWitCoherent sc γt Ω env_exec wit' srWit⌝ ∗
          CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin

/-- Unpack sealed `CharonStateInterp` together with `delta.slotResWitCoherent`
    into the exact spatial split expected by `SplitPendingB3aHooks.unfoldB3aSidecar`. -/
theorem splitPending_unfold_native
    (sc : CharonStateCtx T GF Eff pc krate fd) (delta : SplitPendingUpstreamDelta sc)
    (extPin₁ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ ⊢@{IProp GF}
      ∃ (wit : CharonStateWit sc γt Ω env_exec),
        ⌜StateWF krate sc.opaqueAdts sc.ext Ω ∧
          SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
            Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans ∧
          ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L ∧
          CharonWireCoherent Ω env_exec.innerOrigin wit.ectx ∧
          AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
          UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω ∧
          SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec ∧
          (∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true) ∧
          wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins) ∧
          wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
            (some wit.callShrBag.addrPins) ∧
          CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag ∧
          CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag ∧
          extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired⌝ ∗
        sc.sglob.inv ∗
        OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
        OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
          sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ∗
        BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω ∗
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ∗
        InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ∗
        wit.callShrBag.inv ∗
        wit.ledger.inv ∗ wit.absLedger.inv ∗ wit.statRes.inv ∗ wit.dynStatRes.inv ∗
        ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms ∗
        LoanPlaceBounds T wit.loanTy? ∗
        CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx ∗
        ⌜∃ srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes,
          CharonSlotResWitCoherent sc γt Ω env_exec wit srWit⌝ := by
  iintro Hst
  icases delta.slotResWitCoherent $$ Hst with ⟨%wit, %srWit, %hsrCoh, Hbody⟩
  unfold CharonStateInterpBody at Hbody
  icases Hbody with
    ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hls_cov, has_cov, hsb_free, hfa_free, hextPin⟩,
      Hsglob, Hloc, Han, Hpoly, HanPay, Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, Hlb, Hret⟩
  iexists wit
  isplitr
  · ipureintro
    exact ⟨hwf, hcoh, hinj, hwire, hpin_all, huns, hsbLeaf, hqret, hls_cov, has_cov, hsb_free, hfa_free, hextPin⟩
  iframe Hsglob Hloc Han Hpoly HanPay Hbdp Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret
  ipureintro; exact ⟨srWit, hsrCoh⟩

/-- Concrete `SplitPendingB3aHooks GF sc` built directly from `SplitPendingStaticWf sc`
    and `SplitPendingUpstreamDelta sc`. -/
noncomputable def splitPendingB3aHooks_of_wf
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hstaticWf : SplitPendingStaticWf sc)
    (delta : SplitPendingUpstreamDelta sc) :
    SplitPendingB3aHooks GF sc where
  SideWit := fun _ _ _ _ => PUnit
  sideAnonApp? := fun {_ _ _ wit} _ => wit.anonApp?
  sidePlacePin := fun {_ _ _ wit} _ => wit.placePin
  SideRest := fun {γt Ω env_exec wit} _ =>
    iprop(⌜∃ srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes,
      CharonSlotResWitCoherent sc γt Ω env_exec wit srWit⌝)
  DetachRelay := fun {γt Ω env_exec wit} _ => spDetachRelayWithWire sc γt Ω env_exec wit
  unfoldB3aSidecar := fun extPin₁ γt γf fr Ω env_exec => by
    iintro Hst
    icases splitPending_unfold_native sc delta extPin₁ γt γf fr Ω env_exec $$ Hst with
      ⟨%wit, %hpure, Hsglob, Hloc, Han, Hpoly, HanPay, Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, Hlb, Hret, Hsr⟩
    iexists wit, (.unit : PUnit.{3})
    isplitr; · ipureintro; exact hpure
    iframe Hsglob Hloc Han Hpoly HanPay Hbdp Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret Hsr
  detachMutBorrowHole := fun γt γf fr Ω Ω₁ env_exec wit _ outerId idx h_bor ℓ ty_in v_inner ts
      hloan hbor hnotInBor hborTy hvalid hnoBdp hnoBoxDeref htargets_nd htargets_disj htargets_reg
      hsplitOK hupd₁ hwf hcoh hwire huns hmut hcount_pipes hpipe_regs => by
    iintro Hloc Han Hpoly HanPay Hbdp Hbag Hlb HwireInv %⟨srWit, hsrCoh⟩
    unfold LUpd1 LUpd; iintro Hframe Hpool
    imod (sp_splitPending_detachMutBorrowHole sc hstaticWf (γt := γt) (γf := γf) (fr := fr)
        (Ω := Ω) (Ω₁ := Ω₁) (env_exec := env_exec) wit hsrCoh
        outerId idx h_bor ℓ ty_in v_inner ts hloan hbor hnotInBor hborTy hvalid hnoBdp hnoBoxDeref
        htargets_nd htargets_disj htargets_reg hsplitOK hupd₁ hwf hcoh hwire huns hmut hcount_pipes hpipe_regs
        $$ Hloc Han Hpoly HanPay Hbdp Hbag Hlb HwireInv Hframe Hpool) with
      ⟨Hframe', Hpool', %a, %F_bor, %llbcLoc', %llbcAnon', %F_loc', %F_anon', %anonApp?',
        %⟨heval, hrel, horig, hinner, hf1, hf2, hf3, hf4, hanon⟩, Hpay, Hfrac, Hrel, Hloc', Han', Hpoly', HanPay', Hbdp', Hbag', HwireInv'⟩
    imodintro
    iframe Hframe' Hpool'
    iexists a, F_bor, llbcLoc', llbcAnon', F_loc', F_anon', anonApp?'
    isplitr; · ipureintro; exact ⟨heval, hrel, horig, hinner, ⟨hf1, hf2, hf3, hf4⟩, hanon⟩
    isplitl [Hpay]; · iexact Hpay
    isplitl [Hfrac]; · iexact Hfrac
    isplitl [Hrel]; · iexact Hrel
    isplitl [Hloc']; · iexact Hloc'
    isplitl [Han']; · iexact Han'
    isplitl [Hpoly']; · iexact Hpoly'
    isplitl [HanPay']; · iexact HanPay'
    isplitl [Hbdp']; · iexact Hbdp'
    isplitl [Hbag']; · iexact Hbag'
    isplitl [HwireInv']; · iexact HwireInv'
    ipureintro; exact ⟨srWit, hsrCoh⟩
  relaySingle := fun γt Ω env_exec wit _ ℓ ty_in v_inner R_reg a outerEs fs_outer fs_pipe
      hR_nd hR_ne hcan hok hve heval hrel hlen_out hlen_pipe hnil_out =>
    sp_splitPending_relaySingle sc hstaticWf wit ℓ ty_in v_inner R_reg a outerEs fs_outer fs_pipe
      hR_nd hR_ne hcan hok hve heval hrel hlen_out hlen_pipe hnil_out
  relayMulti := fun γt Ω env_exec wit _ ℓ ty_in v_inner targets a outerEs fs_outer fs_t_of
      htargets_disj htargets_reg hcan hsplitOK htargetNoOverlap hve heval hrel hlen_out hlen_pipes hnil_out =>
    sp_splitPending_relayMulti sc hstaticWf wit ℓ ty_in v_inner targets a outerEs fs_outer fs_t_of
      htargets_disj htargets_reg hcan hsplitOK htargetNoOverlap hve heval hrel hlen_out hlen_pipes hnil_out
  finishSplitPending := fun extPin₁ extPin₂ {_ _ _ _ _ _ _ _} wit _
      {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}
      hwf hwf_fin hloc_fin han_fin hstat_fin henv_vals henv_orig hloans_sub hmut_sub
      hbor_Ω hnotInBor hupd₁ hborTy hvalid hnoloan_vin hsb_orig hsplit_coupled hfrac
      hnoPark_out hnoPark_pipes houter_loan hcount_pipes hpipe_regs
      hcover_regs _hvo_no_out hpipes_nd hpipes_ne hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe hF_outer
      hF_pipes hF_other hectxs hanonApp_sub hExtPin => by
    rcases hfrac with ⟨hbor_frac, hbor_frac_sym, _, hsplit_frac, hsplit_frac_sym, hres_frac_sym⟩
    iintro Hout Hpipes Hcompl Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret Hloc Han Hpoly HanPay Hbdp Hsglob %⟨srWit, hsrCoh⟩ Hpure
    exact splitPending_finishSplitPending sc extPin₁ extPin₂ wit hsrCoh hstaticWf hwf hwf_fin hloc_fin han_fin hstat_fin
      henv_vals henv_orig hloans_sub hmut_sub hbor_Ω hnotInBor hupd₁ hborTy hvalid hnoloan_vin hsb_orig
      hsplit_coupled hbor_frac hbor_frac_sym hsplit_frac hsplit_frac_sym hres_frac_sym hnoPark_out hnoPark_pipes
      houter_loan hcount_pipes hpipe_regs hcover_regs hpipes_nd hpipes_ne hΩ_fin_ids hΩ_fin_other hΩ_fin_outer
      hΩ_fin_pipe hF_outer hF_pipes hF_other hectxs hanonApp_sub hExtPin (some srWit)
      $$ Hout Hpipes Hcompl Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret Hloc Han Hpoly HanPay Hbdp Hsglob Hpure
  mutLoanCoherentFin := fun {_ _ _ _} wit {_ _} _ _ _ _ hmut hInnerCoh hent hmut_sub =>
    splitPending_mutLoanCoherentFin sc wit hmut hInnerCoh hent hmut_sub

/-- End-to-end `extPin`-parameterized Phase-2 `ReorgOneWithEnv` soundness theorem for
    `splitPendingMutBorrow` and `splitPendingMutBorrowMulti`, discharged from
    `SplitPendingStaticWf sc` and `SplitPendingUpstreamDelta sc`. -/
theorem ReorgOneWithEnv_splitPending_sound_ofWf_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hstaticWf : SplitPendingStaticWf sc)
    (delta : SplitPendingUpstreamDelta sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hisSplit :
      (∃ Ω₁ Ω₂ outerId pipeId idx h_bor ℓ ty_in v_inner R_reg A_pipe,
        ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in),
        ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.splitPendingMutBorrow (Ω₁ := Ω₁) (Ω₂ := Ω₂) (outerId := outerId) (pipeId := pipeId)
            (idx := idx) (h_bor := h_bor) (ℓ := ℓ) (ty_in := ty_in) (v_inner := v_inner) (R_reg := R_reg) (A_pipe := A_pipe)
            valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20⟩) ∨
      (∃ Ω₁ Ω₂ outerId idx h_bor ℓ ty_in v_inner targets,
        ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in),
        ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.splitPendingMutBorrowMulti (Ω₁ := Ω₁) (Ω₂ := Ω₂) (outerId := outerId)
            (idx := idx) (h_bor := h_bor) (ℓ := ℓ) (ty_in := ty_in) (v_inner := v_inner) (targets := targets)
            valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22⟩))
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet ectx' F_abs',
      StateWF krate sc.opaqueAdts sc.ext Ω →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id →
        ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
      (∃ ℓ ts ty_in?, ectx' = dagSplitPending_ectx_removeInner ectx (env_exec.innerOrigin ℓ) ts ty_in?) →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ Ω' L S slotRes U edges ectx' F_abs' shrReqs extRet) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂)) :=
  ReorgOneWithEnv_splitPending_sound_ext sc (splitPendingB3aHooks_of_wf sc hstaticWf delta)
    extPin₁ extPin₂ γt γf fr env_exec TermPost Ψ hstep hisSplit hExtPin

/-- Default-hook specialization of `ReorgOneWithEnv_splitPending_sound_ofWf_ext`. -/
theorem ReorgOneWithEnv_splitPending_sound_ofWf
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hstaticWf : SplitPendingStaticWf sc)
    (delta : SplitPendingUpstreamDelta sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hisSplit :
      (∃ Ω₁ Ω₂ outerId pipeId idx h_bor ℓ ty_in v_inner R_reg A_pipe,
        ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in),
        ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.splitPendingMutBorrow (Ω₁ := Ω₁) (Ω₂ := Ω₂) (outerId := outerId) (pipeId := pipeId)
            (idx := idx) (h_bor := h_bor) (ℓ := ℓ) (ty_in := ty_in) (v_inner := v_inner) (R_reg := R_reg) (A_pipe := A_pipe)
            valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20⟩) ∨
      (∃ Ω₁ Ω₂ outerId idx h_bor ℓ ty_in v_inner targets,
        ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in),
        ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.splitPendingMutBorrowMulti (Ω₁ := Ω₁) (Ω₂ := Ω₂) (outerId := outerId)
            (idx := idx) (h_bor := h_bor) (ℓ := ℓ) (ty_in := ty_in) (v_inner := v_inner) (targets := targets)
            valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22⟩)) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env')) :=
  ReorgOneWithEnv_splitPending_sound sc (splitPendingB3aHooks_of_wf sc hstaticWf delta)
    γt γf fr env_exec TermPost Ψ hstep hisSplit

end SplitPendingInstMainSection2

/-! ## Section 3: Silent Kernel Sanity Canaries (`private example`) -/

section SplitPendingInstMainCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hstaticWf : SplitPendingStaticWf sc)
    (delta : SplitPendingUpstreamDelta sc) :
    SplitPendingB3aHooks GF sc :=
  splitPendingB3aHooks_of_wf sc hstaticWf delta

private example
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hstaticWf : SplitPendingStaticWf sc)
    (delta : SplitPendingUpstreamDelta sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hisSplit :
      (∃ Ω₁ Ω₂ outerId pipeId idx h_bor ℓ ty_in v_inner R_reg A_pipe,
        ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in),
        ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.splitPendingMutBorrow (Ω₁ := Ω₁) (Ω₂ := Ω₂) (outerId := outerId) (pipeId := pipeId)
            (idx := idx) (h_bor := h_bor) (ℓ := ℓ) (ty_in := ty_in) (v_inner := v_inner) (R_reg := R_reg) (A_pipe := A_pipe)
            valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20⟩) ∨
      (∃ Ω₁ Ω₂ outerId idx h_bor ℓ ty_in v_inner targets,
        ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in),
        ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.splitPendingMutBorrowMulti (Ω₁ := Ω₁) (Ω₂ := Ω₂) (outerId := outerId)
            (idx := idx) (h_bor := h_bor) (ℓ := ℓ) (ty_in := ty_in) (v_inner := v_inner) (targets := targets)
            valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22⟩)) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env')) :=
  ReorgOneWithEnv_splitPending_sound_ofWf sc hstaticWf delta γt γf fr env_exec TermPost Ψ hstep hisSplit

end SplitPendingInstMainCanaries

end Aeneas.IrisWP
