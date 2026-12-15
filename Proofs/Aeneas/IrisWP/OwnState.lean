/-
  Phase-2 Top-Level Symbolic State Interpretation Transitions & Lifecycle
  (`Aeneas.IrisWP.OwnState`, Milestone `M47` Part 2 / Phase 2).
  Imports `OwnStateSubstAndDag`, `OwnStateMerge`, and `OwnStateDagEnd` (`≤ 2,900` LoC, `0` `sorry`s,
  `0` banned tokens), synced to 20-conjunct / 10-pure-header `CharonStateInterpBody` with `shrReqsNil`,
  9-field `CharonExtPinHook`, raw-`Ω` `ExtRootLoanMapInj`, `InterpAbsShrDagEager`, 7-field
  `CharonWireCoherent`, `OwnAnonPolyVals`, `AnonMutPayloads`, `CallShrWandsBag` (`cancelledFracSym`),
  `LocalShrSidecar`, `AbsShrSidecar`, `SymBLeafCoherent`, `DynStaticShrLoanReserve`, `vals_symB`,
  and `extShrLoans`:
  - **Section 1**: `os_callShrWandsBag_dropAbsEntry`, `os_interpAbsShrDagEager_endAbs_step`, &
      `CharonStateInterpBody_endAbs_repack{_withExtPin}`, `os_anonMutPayloads_congr_eval_p2`
  - **Section 2**: `CharonStateInterpBody_clearAbs_fire{_withExtPin}` & `CharonStateInterp_clearAbs_fire{_withExtPin}`
  - **Section 3**: `CharonStateInterpBody_pushAbs{_withExtPin}` & `CharonStateInterp_pushAbs{_withExtPin}`
  - **Section 4**: `CharonStateInterpBody_absEndSharedLoanDrop{_withExtPin}` &
      `CharonStateInterp_absEndSharedLoanDrop{_withExtPin}`
  - **Section 5**: `CharonStateInterp_init_empty{_withExtPin}`, `CharonStateInterp_init_globals{_withExtPin}`,
      & `CharonStateInterp_finalize_extract{_withExtPin}`
  - **Section 6**: Silent `B3aIntegrationCanaries`.
-/
import Proofs.Aeneas.IrisWP.OwnStateSubstAndDag
import Proofs.Aeneas.IrisWP.OwnStateMerge
import Proofs.Aeneas.IrisWP.OwnStateDagEnd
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
section ZeroUnfoldOwnState
variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
attribute [local simp] Rat.zero_add Rat.add_zero
/-! ## Section 1: `CallShrWandsBag` Index Shift, `InterpAbsShrDagEager_endAbs_step`, & `endAbs_repack` -/
private theorem os_list_perm_filter_not_own {α : Type _} (p : α → Bool) :
    ∀ xs : List α, xs.Perm (xs.filter p ++ xs.filter fun x => !p x)
  | [] => .nil
  | x :: xs => by
    have ih := os_list_perm_filter_not_own p xs
    cases hp : p x with
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons x
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons x).trans List.perm_middle.symm
private theorem os_perm_absEntryFrac_not_shr (ps : List (AbsProjEntry × AbsEntryFrac)) :
    (ps.filter (fun p => !p.1.isLoanShr)).Perm
      (ps.filter (fun p => !p.1.isActiveLoan) ++
       ps.filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr)) := by
  have h1 := os_list_perm_filter_not_own (fun p : AbsProjEntry × AbsEntryFrac => !p.1.isActiveLoan)
    (ps.filter (fun p => !p.1.isLoanShr))
  have hf1 : (ps.filter (fun p => !p.1.isLoanShr)).filter (fun p => !p.1.isActiveLoan) =
      ps.filter (fun p => !p.1.isActiveLoan) := by
    rw [List.filter_filter]; refine List.filter_congr fun p _ => ?_
    cases p.1 <;> simp [AbsProjEntry.isActiveLoan, AbsProjEntry.isLoanShr]
  have hf2 : (ps.filter (fun p => !p.1.isLoanShr)).filter (fun p => !(!p.1.isActiveLoan)) =
      ps.filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr) := by
    rw [List.filter_filter]; refine List.filter_congr fun p _ => ?_
    simp
  rw [hf1, hf2] at h1; exact h1
private theorem os_interpAbsEntryF_otherAct_eq
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {e : AbsProjEntry} (f : AbsEntryFrac)
    (hact : e.isActiveLoan = true) (hns : e.isLoanShr = false) :
    InterpAbsEntryF env L Γ Γ_symB S γt e f ⊣⊢@{IProp GF} ⌜f = .none⌝ := by
  cases e with
  | projBorrows _ _ _ | borrowMut _ _ | borrowShr _ _ => simp [AbsProjEntry.isActiveLoan] at hact
  | loanShr _ _ => simp [AbsProjEntry.isLoanShr] at hns
  | projLoans _ _ _ | loanMut _ _ | symProj _ _ _ _ =>
    unfold InterpAbsEntryF InterpAbsEntry; dsimp only
    isplit
    · iintro ⟨%hf, _⟩; ipureintro; exact hf
    · iintro %hf; isplitr; { ipureintro; exact hf }; itrivial
private theorem os_bigSepL_otherAct_extract
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ ps : List (AbsProjEntry × AbsEntryFrac),
      (∀ p ∈ ps, p.1.isActiveLoan = true ∧ p.1.isLoanShr = false) →
      ([∗list] p ∈ ps, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF} ⌜∀ p ∈ ps, p.2 = .none⌝
  | [], _ => by iintro _; ipureintro; intro _ h; cases h
  | p :: ps, hall => by
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans ?_
    iintro ⟨Hhd, Htl⟩
    have hp := hall p (.head _)
    ihave %hf := (os_interpAbsEntryF_otherAct_eq env L Γ Γ_symB S γt p.2 hp.1 hp.2).1 $$ Hhd
    ihave %hfs := os_bigSepL_otherAct_extract env L Γ Γ_symB S γt ps (fun q hq => hall q (.tail _ hq)) $$ Htl
    ipureintro; intro q hq; rcases List.mem_cons.mp hq with rfl | htl
    · exact hf
    · exact hfs q htl
private theorem os_bigSepL_otherAct_build
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ ps : List (AbsProjEntry × AbsEntryFrac),
      (∀ p ∈ ps, p.1.isActiveLoan = true ∧ p.1.isLoanShr = false ∧ p.2 = .none) →
      iprop(emp) ⊢@{IProp GF} ([∗list] p ∈ ps, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2)
  | [], _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
  | p :: ps, hall => by
    refine .trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    iintro _; have hp := hall p (.head _)
    isplitl []
    · iapply (os_interpAbsEntryF_otherAct_eq env L Γ Γ_symB S γt p.2 hp.1 hp.2.1).2; ipureintro; exact hp.2.2
    · iapply (os_bigSepL_otherAct_build env L Γ Γ_symB S γt ps (fun q hq => hall q (.tail _ hq))); itrivial
private theorem os_flatMap_eq_of_map_id {β : Type _} (f : AbsId → List β) :
    ∀ (xs ys : List RegionAbs), xs.map RegionAbs.id = ys.map RegionAbs.id →
      xs.flatMap (fun A => f A.id) = ys.flatMap (fun A => f A.id)
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.flatMap_cons, h.1, os_flatMap_eq_of_map_id f xs ys h.2]
private theorem os_mem_zip_of_mem_left {α β : Type _} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      ∀ {x}, x ∈ xs → ∃ y, (x, y) ∈ xs.zip ys
  | [], [], _, _, hx => by cases hx
  | _ :: _, y :: _, _, _, .head _ => ⟨y, by simp⟩
  | _ :: xs, _ :: ys, hlen, x, .tail _ hx => by
    obtain ⟨y, hy⟩ := os_mem_zip_of_mem_left (Nat.succ.inj hlen) hx
    exact ⟨y, by simp [hy]⟩
/-- Transport `InterpAbsShrDagEager` across `endAbsFlat` / `endAbsDag`, preserving
    non-active-loan and `.loanShr` zip entries while regenerating non-`.loanShr` active-loan
    entries whose fractions are `AbsEntryFrac.none`. -/
theorem os_interpAbsShrDagEager_endAbs_step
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
  have hstep_not_shr : ∀ {B B₀ : RegionAbs}, B ∈ Ω_after.abs → B₀ ∈ Ω_rem.abs → B.id = B₀.id →
      ([∗list] p ∈ (B₀.entries.zip (F_abs B₀.id)).filter (fun p => !p.1.isLoanShr),
        InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
      ([∗list] p ∈ (B.entries.zip (F_abs' B.id)).filter (fun p => !p.1.isLoanShr),
        InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) := by
    intro B B₀ hB hB₀ hid
    iintro H0
    ihave Hp0 := (BigSepL.bigSepL_perm (PROP := IProp GF) (os_perm_absEntryFrac_not_shr (B₀.entries.zip (F_abs B₀.id)))).1 $$ H0
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hp0 with ⟨Hnon0, Hother0⟩
    have hother_cond0 : ∀ p ∈ (B₀.entries.zip (F_abs B₀.id)).filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr),
        p.1.isActiveLoan = true ∧ p.1.isLoanShr = false := fun p hp => by
      simpa only [Bool.and_eq_true, Bool.not_eq_true'] using (List.mem_filter.mp hp).2
    ihave %hnone0 := os_bigSepL_otherAct_extract env L Γ Γ_symB S γt _ hother_cond0 $$ Hother0
    have hother_cond : ∀ p ∈ (B.entries.zip (F_abs' B.id)).filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr),
        p.1.isActiveLoan = true ∧ p.1.isLoanShr = false ∧ p.2 = .none := fun p hp => by
      have hmf := List.mem_filter.mp hp
      have hm2 : p.1.isActiveLoan = true ∧ p.1.isLoanShr = false := by
        simpa only [Bool.and_eq_true, Bool.not_eq_true'] using hmf.2
      refine ⟨hm2.1, hm2.2, ?_⟩
      rcases hzip_act B hB B₀ hB₀ hid p hmf.1 hm2.1 with hp₀ | hp_none
      · exact hnone0 p (List.mem_filter.mpr ⟨hp₀, hmf.2⟩)
      · exact hp_none
    ihave Hother := (os_bigSepL_otherAct_build env L Γ Γ_symB S γt _ hother_cond) $$ []; · itrivial
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) (os_perm_absEntryFrac_not_shr (B.entries.zip (F_abs' B.id))).symm).1
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
    isplitl [Hnon0]; · rw [hzip_non B hB B₀ hB₀ hid]; iexact Hnon0
    · iexact Hother
  have hmem_match : ∀ B ∈ Ω_after.abs, ∃ B₀ ∈ Ω_rem.abs, B.id = B₀.id := fun B hB => by
    have hm : B.id ∈ Ω_rem.abs.map RegionAbs.id := by rw [← hid_map]; exact List.mem_map_of_mem hB
    rw [List.mem_map] at hm; rcases hm with ⟨B₀, hB₀, hid⟩; exact ⟨B₀, hB₀, hid.symm⟩
  have hlist_step :
      ∀ (xs ys : List RegionAbs), xs.map RegionAbs.id = ys.map RegionAbs.id →
        (∀ B ∈ xs, B ∈ Ω_after.abs) → (∀ B₀ ∈ ys, B₀ ∈ Ω_rem.abs) →
        ([∗list] B₀ ∈ ys, OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs B₀.id) B₀ (F_abs B₀.id)) ⊢@{IProp GF}
        ([∗list] B ∈ xs, OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs B.id) B (F_abs' B.id)) := by
    intro xs; induction xs with
    | nil => intro ys hmap _ _; cases ys with | nil => exact .rfl | cons _ _ => simp at hmap
    | cons B Bs ih =>
      intro ys hmap hxs hys; cases ys with | nil => simp at hmap | cons B₀ B₀s =>
        simp only [List.map_cons, List.cons.injEq] at hmap; rcases hmap with ⟨hid, htl⟩
        refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
        refine BI.sep_mono ?_ (ih B₀s htl (fun X hX => hxs X (.tail _ hX)) (fun X hX => hys X (.tail _ hX)))
        have hB := hxs B (.head _); have hB₀ := hys B₀ (.head _)
        have hns := hstep_not_shr hB hB₀ hid
        unfold OwnAbsShrEntryEager
        iintro ⟨_, Hshr0, Hrest0⟩
        isplitr; · ipureintro; exact hlen_after B hB
        isplitl [Hshr0]; · rw [hzip_shr B hB B₀ hB₀ hid]; iexact Hshr0
        cases hr : shrReqs B.id with
        | nil =>
          have hr₀ : shrReqs B₀.id = [] := hid ▸ hr
          irevert Hrest0; rw [hr₀]; dsimp only; iintro Hrest0
          iapply hns; iexact Hrest0
        | cons q reqs =>
          have hr₀ : shrReqs B₀.id = q :: reqs := hid ▸ hr
          irevert Hrest0; rw [hr₀]; dsimp only; iintro Hrest0 Hpool Hreqs
          imod Hrest0 $$ Hpool Hreqs with ⟨Hpool', H0⟩
          imodintro; isplitl [Hpool']; · iexact Hpool'
          iapply hns; iexact H0
  unfold InterpAbsShrDagEager
  iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩
  isplitr
  · ipureintro; refine ⟨?_, ?_, ?_⟩
    · rw [os_flatMap_eq_of_map_id shrReqs Ω_after.abs Ω_rem.abs hid_map]; exact hnd
    · intro B hB p hp
      obtain ⟨B₀, hB₀, hid⟩ := hmem_match B hB
      obtain ⟨snap, hsn⟩ := hmem B₀ hB₀ p (hid ▸ hp)
      obtain ⟨f, hf⟩ := os_mem_zip_of_mem_left (hlen_rem B₀ hB₀) hsn
      have hfm : (.loanShr p.1 snap, f) ∈ (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr) :=
        List.mem_filter.mpr ⟨hf, rfl⟩
      rw [← hzip_shr B hB B₀ hB₀ hid] at hfm
      exact ⟨snap, (List.of_mem_zip (List.mem_filter.mp hfm).1).1⟩
    · intro aid haid; apply hfr aid; intro ⟨B₀, hB₀, hid₀⟩
      have hm : aid ∈ Ω_after.abs.map RegionAbs.id := by rw [hid_map]; exact List.mem_map.mpr ⟨B₀, hB₀, hid₀⟩
      rw [List.mem_map] at hm; rcases hm with ⟨B, hB, hid⟩; exact haid ⟨B, hB, hid⟩
  · iapply (hlist_step Ω_after.abs Ω_rem.abs hid_map (fun _ h => h) (fun _ h => h)); iexact Hlist
/-- Phase-2 `CharonStateInterpBody` repacking helper after `endAbsFlat` / `endAbsDag` (`20` conjuncts
    + `{extPin}`), applying `os_interpAbsShrDagEager_endAbs_step` automatically. -/
theorem CharonStateInterpBody_endAbs_repack_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω_rem Ω_after : SymState} {env' : SymExecEnv sc.ctx}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB_free : SymBValEnv}
    {vals_symB : SymValEnv sc.ctx} {S : ShrLoanPin T GF Eff pc}
    {anonTy? : LLBC.Unnamed → Option SymTy} {anonApp? : LLBC.Unnamed → Option TyApp}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs' F_abs_free F_abs_free' : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    {llbcLoc : LocalId → LLBCVal} {llbcAnon : LLBC.Unnamed → LLBCVal}
    {slotRes : SlotResMap sc.ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx sc.ctx GF} {edges : List (HandoffEdge sc.ctx GF)}
    {shrReqs' : AbsId → List (LLBC.Loan × Qp)} (hsr_nil : ∀ aid, shrReqs' aid = [])
    {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    {placePin : BackSlotKey → List MrPlace}
    {slotResWit : Option (CharonSlotResWit sc.env sc.ctx sc.bridge L γt slotRes)}
    {callShrBag : CallShrWandsBag T GF Eff pc S L γt}
    (hbag_ret : ∀ w ∈ callShrBag.wands, ∀ p ∈ w.retCollected, (S.get? (L p.1)).isSome = true)
    (hbag_park : ∀ w ∈ callShrBag.wands, ∀ p ∈ w.parkedIn, (S.get? (L p.ℓ_in)).isSome = true)
    (hbag_sub : ∀ s ∈ callShrBag.subpins,
      (∀ ℓ, s.e_half.valSym.containsBorrowShrRes ℓ = true → (S.get? (L ℓ)).isSome = true) ∧
      (∀ ℓ, (s.e_half.inner.containsLoanShr ℓ = true ∨ s.e_half.inner.containsBorrowShrRes ℓ = true) →
        (S.get? (L ℓ)).isSome = true))
    {extShrRetired : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (hextShrLoansSub : ∀ ℓ ty, extShrLoans[ℓ]? = some ty → ℓ ∈ sc.ext.shrLoans)
    {opaqueSymBBag : List (OpaqueSymBEntry T sc.ctx GF)}
    (localShrSide : LocalShrSidecar T GF Eff pc sc.env γt)
    (absShrSide : AbsShrSidecar T GF Eff pc sc.env γt)
    (ledger' : LocalShrLoanLedger T GF Eff pc sc.env L Γ Γ_symB S γt Ω_after F_loc F_anon F_abs' complSyms)
    (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env L Γ_symB S γt Ω_after F_loc F_anon F_abs' shrReqs' complSyms callShrBag.cancelledFracSym)
    (statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob S L γt (Ω_after.crateStaticView sc.sglobSig))
    (dynStatRes' : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig S L γt env'.vals Ω_after)
    (hid_map : Ω_after.abs.map RegionAbs.id = Ω_rem.abs.map RegionAbs.id)
    (hlen_rem : ∀ B₀ ∈ Ω_rem.abs, B₀.entries.length = (F_abs_free B₀.id).length)
    (hlen_after : ∀ B ∈ Ω_after.abs, B.entries.length = (F_abs_free' B.id).length)
    (hzip_non : ∀ B ∈ Ω_after.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      (B.entries.zip (F_abs_free' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs_free B₀.id)).filter (fun (e, _) => !e.isActiveLoan))
    (hzip_shr : ∀ B ∈ Ω_after.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      (B.entries.zip (F_abs_free' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs_free B₀.id)).filter (fun (e, _) => e.isLoanShr))
    (hzip_act : ∀ B ∈ Ω_after.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      ∀ p ∈ B.entries.zip (F_abs_free' B.id), p.1.isActiveLoan = true →
        p ∈ B₀.entries.zip (F_abs_free B₀.id) ∨ p.2 = .none)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext Ω_after)
    (hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω_after Γ Γ_symB S L env' vals_symB extShrLoans)
    (hinj' : ExtRootLoanMapInj sc.ext Ω_after sc.sglob L)
    (hwire' : CharonWireCoherent Ω_after env'.innerOrigin ectx)
    (hpin' : AllShrRefLoansPinned Ω_after Γ_symB S L (ledger'.entries.map (·.snap)) complSyms)
    (huns' : UnsizeReadyInv sc.ctx slotRes L U Ω_after)
    (hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω_after Γ Γ_symB vals_symB env')
    (hqret' : ∀ e ∈ ledger'.entries, e.q_ret.isSome = true)
    (hlocSide' : localShrSide.Covers ledger' (some callShrBag.addrPins))
    (habsSide' : absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some callShrBag.addrPins))
    (hsymBF' : CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free callShrBag)
    (hfAbsF' : CallShrWandsBag.fAbsFreeCoherent Ω_after F_abs' F_abs_free' callShrBag)
    (hslotWit' : slotResWit.isSome = true)
    (hledCompat' : ∀ e ∈ ledger'.entries, SymTyAppCompat sc.env e.τ_snap (TyApp.ofPoly sc.env.hκ.toInstCtx e.polyTy))
    (habsAl' : AbsShrSidecarStateAligned Ω_after L Γ Γ_symB S absShrSide)
    (hendFlat' : CharonEndableFlatMutResolvable sc Ω_after)
    (hopCoh' : OpaqueSymBBagCoherent sc Ω_after llbcLoc llbcAnon opaqueSymBBag)
    (extPin : CharonExtPinHook T GF sc)
    (hextPin' : extPin Ω_after L S slotRes U edges ectx F_abs' shrReqs' extShrRetired) :
    let wit' : CharonStateWit sc γt Ω_after env' :=
      { L, Γ, Γ_symB, vals_symB, S, anonTy?, anonApp?, F_loc, F_anon, F_abs := F_abs', complSyms,
        llbcLoc, llbcAnon, slotRes, U, ectx, edges, shrReqs := shrReqs', shrReqsNil := hsr_nil,
        loanTy?, ledger := ledger', callShrBag, callShrBagRetPinned := hbag_ret,
        callShrBagParkedPinned := hbag_park, callShrSubpinsPinned := hbag_sub,
        absLedger := absLedger', statRes := statRes', dynStatRes := dynStatRes',
        extShrRetired, localShrSide, absShrSide, placePin, slotResWit,
        Γ_symB_free, F_abs_free := F_abs_free', extShrLoans, extShrLoansSub := hextShrLoansSub, opaqueSymBBag }
    sc.sglob.inv -∗
    OwnLocalSlots sc.env L Γ Γ_symB S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc Ω_after -∗
    OwnAnonSlots sc.env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω_after -∗
    OwnAnonPolyVals sc.env γt anonTy? anonApp? llbcAnon Ω_after -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig anonTy? placePin Ω_after env' anonApp? llbcAnon -∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc llbcAnon Ω_after -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs' Ω_after env' -∗
    InterpAbsShrDagEager sc.env L Γ Γ_symB_free S γt shrReqs' F_abs_free Ω_rem -∗
    callShrBag.inv -∗ ledger'.inv -∗ absLedger'.inv -∗ statRes'.inv -∗ dynStatRes'.inv -∗
    ComplSymsTokBag sc.env.krate L Γ_symB S γt complSyms -∗
    LoanPlaceBounds T loanTy? -∗
    CharonExtRetInv callShrBag.relays extShrRetired ectx opaqueSymBBag -∗
    CharonStateInterpBody sc γt γf fr Ω_after env' wit' extPin := by
  intro wit'
  iintro #Hsglob Hloc Han Hpoly HanonMut #Hbdp Hdag HshrRem Hbag Hled HabsLed Hstat Hdyn Hcomp #Hlb Hret
  ihave Hshr' := (os_interpAbsShrDagEager_endAbs_step hid_map hlen_rem hlen_after hzip_non hzip_shr hzip_act) $$ HshrRem
  unfold CharonStateInterpBody
  isplitr; · ipureintro; exact hwf'
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr; · ipureintro; exact ⟨hwire', hpin', huns', hsbLeaf', hqret', hlocSide', habsSide', hsymBF', hfAbsF',
    ⟨hslotWit', hledCompat', habsAl', hendFlat', hopCoh'⟩, hextPin'⟩
  iframe Hsglob Hloc Han Hpoly HanonMut Hbdp Hdag Hshr' Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret
theorem CharonStateInterpBody_endAbs_repack
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω_rem Ω_after : SymState} {env' : SymExecEnv sc.ctx}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB_free : SymBValEnv}
    {vals_symB : SymValEnv sc.ctx} {S : ShrLoanPin T GF Eff pc}
    {anonTy? : LLBC.Unnamed → Option SymTy} {anonApp? : LLBC.Unnamed → Option TyApp}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs' F_abs_free F_abs_free' : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    {llbcLoc : LocalId → LLBCVal} {llbcAnon : LLBC.Unnamed → LLBCVal}
    {slotRes : SlotResMap sc.ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx sc.ctx GF} {edges : List (HandoffEdge sc.ctx GF)}
    {shrReqs' : AbsId → List (LLBC.Loan × Qp)} (hsr_nil : ∀ aid, shrReqs' aid = [])
    {loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty}
    {placePin : BackSlotKey → List MrPlace}
    {slotResWit : Option (CharonSlotResWit sc.env sc.ctx sc.bridge L γt slotRes)}
    {callShrBag : CallShrWandsBag T GF Eff pc S L γt}
    (hbag_ret : ∀ w ∈ callShrBag.wands, ∀ p ∈ w.retCollected, (S.get? (L p.1)).isSome = true)
    (hbag_park : ∀ w ∈ callShrBag.wands, ∀ p ∈ w.parkedIn, (S.get? (L p.ℓ_in)).isSome = true)
    (hbag_sub : ∀ s ∈ callShrBag.subpins,
      (∀ ℓ, s.e_half.valSym.containsBorrowShrRes ℓ = true → (S.get? (L ℓ)).isSome = true) ∧
      (∀ ℓ, (s.e_half.inner.containsLoanShr ℓ = true ∨ s.e_half.inner.containsBorrowShrRes ℓ = true) →
        (S.get? (L ℓ)).isSome = true))
    {extShrRetired : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (hextShrLoansSub : ∀ ℓ ty, extShrLoans[ℓ]? = some ty → ℓ ∈ sc.ext.shrLoans)
    {opaqueSymBBag : List (OpaqueSymBEntry T sc.ctx GF)}
    (localShrSide : LocalShrSidecar T GF Eff pc sc.env γt)
    (absShrSide : AbsShrSidecar T GF Eff pc sc.env γt)
    (ledger' : LocalShrLoanLedger T GF Eff pc sc.env L Γ Γ_symB S γt Ω_after F_loc F_anon F_abs' complSyms)
    (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env L Γ_symB S γt Ω_after F_loc F_anon F_abs' shrReqs' complSyms callShrBag.cancelledFracSym)
    (statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob S L γt (Ω_after.crateStaticView sc.sglobSig))
    (dynStatRes' : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig S L γt env'.vals Ω_after)
    (hid_map : Ω_after.abs.map RegionAbs.id = Ω_rem.abs.map RegionAbs.id)
    (hlen_rem : ∀ B₀ ∈ Ω_rem.abs, B₀.entries.length = (F_abs_free B₀.id).length)
    (hlen_after : ∀ B ∈ Ω_after.abs, B.entries.length = (F_abs_free' B.id).length)
    (hzip_non : ∀ B ∈ Ω_after.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      (B.entries.zip (F_abs_free' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs_free B₀.id)).filter (fun (e, _) => !e.isActiveLoan))
    (hzip_shr : ∀ B ∈ Ω_after.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      (B.entries.zip (F_abs_free' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs_free B₀.id)).filter (fun (e, _) => e.isLoanShr))
    (hzip_act : ∀ B ∈ Ω_after.abs, ∀ B₀ ∈ Ω_rem.abs, B.id = B₀.id →
      ∀ p ∈ B.entries.zip (F_abs_free' B.id), p.1.isActiveLoan = true →
        p ∈ B₀.entries.zip (F_abs_free B₀.id) ∨ p.2 = .none)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext Ω_after)
    (hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω_after Γ Γ_symB S L env' vals_symB extShrLoans)
    (hinj' : ExtRootLoanMapInj sc.ext Ω_after sc.sglob L)
    (hwire' : CharonWireCoherent Ω_after env'.innerOrigin ectx)
    (hpin' : AllShrRefLoansPinned Ω_after Γ_symB S L (ledger'.entries.map (·.snap)) complSyms)
    (huns' : UnsizeReadyInv sc.ctx slotRes L U Ω_after)
    (hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω_after Γ Γ_symB vals_symB env')
    (hqret' : ∀ e ∈ ledger'.entries, e.q_ret.isSome = true)
    (hlocSide' : localShrSide.Covers ledger' (some callShrBag.addrPins))
    (habsSide' : absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some callShrBag.addrPins))
    (hsymBF' : CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free callShrBag)
    (hfAbsF' : CallShrWandsBag.fAbsFreeCoherent Ω_after F_abs' F_abs_free' callShrBag)
    (hslotWit' : slotResWit.isSome = true)
    (hledCompat' : ∀ e ∈ ledger'.entries, SymTyAppCompat sc.env e.τ_snap (TyApp.ofPoly sc.env.hκ.toInstCtx e.polyTy))
    (habsAl' : AbsShrSidecarStateAligned Ω_after L Γ Γ_symB S absShrSide)
    (hendFlat' : CharonEndableFlatMutResolvable sc Ω_after)
    (hopCoh' : OpaqueSymBBagCoherent sc Ω_after llbcLoc llbcAnon opaqueSymBBag) :
    let wit' : CharonStateWit sc γt Ω_after env' :=
      { L, Γ, Γ_symB, vals_symB, S, anonTy?, anonApp?, F_loc, F_anon, F_abs := F_abs', complSyms,
        llbcLoc, llbcAnon, slotRes, U, ectx, edges, shrReqs := shrReqs', shrReqsNil := hsr_nil,
        loanTy?, ledger := ledger', callShrBag, callShrBagRetPinned := hbag_ret,
        callShrBagParkedPinned := hbag_park, callShrSubpinsPinned := hbag_sub,
        absLedger := absLedger', statRes := statRes', dynStatRes := dynStatRes',
        extShrRetired, localShrSide, absShrSide, placePin, slotResWit,
        Γ_symB_free, F_abs_free := F_abs_free', extShrLoans, extShrLoansSub := hextShrLoansSub, opaqueSymBBag }
    sc.sglob.inv -∗
    OwnLocalSlots sc.env L Γ Γ_symB S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc Ω_after -∗
    OwnAnonSlots sc.env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω_after -∗
    OwnAnonPolyVals sc.env γt anonTy? anonApp? llbcAnon Ω_after -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig anonTy? placePin Ω_after env' anonApp? llbcAnon -∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc llbcAnon Ω_after -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs' Ω_after env' -∗
    InterpAbsShrDagEager sc.env L Γ Γ_symB_free S γt shrReqs' F_abs_free Ω_rem -∗
    callShrBag.inv -∗ ledger'.inv -∗ absLedger'.inv -∗ statRes'.inv -∗ dynStatRes'.inv -∗
    ComplSymsTokBag sc.env.krate L Γ_symB S γt complSyms -∗
    LoanPlaceBounds T loanTy? -∗
    CharonExtRetInv callShrBag.relays extShrRetired ectx opaqueSymBBag -∗
    CharonStateInterpBody sc γt γf fr Ω_after env' wit' :=
  CharonStateInterpBody_endAbs_repack_withExtPin sc γt γf fr hsr_nil hbag_ret hbag_park hbag_sub
    hextShrLoansSub localShrSide absShrSide ledger' absLedger' statRes' dynStatRes'
    hid_map hlen_rem hlen_after hzip_non hzip_shr hzip_act hwf' hcoh' hinj' hwire' hpin' huns'
    hsbLeaf' hqret' hlocSide' habsSide' hsymBF' hfAbsF' hslotWit' hledCompat' habsAl' hendFlat' hopCoh'
    (fun _ _ _ _ _ _ _ _ _ _ => True) trivial
private def osStripTopPat_p2 : SymTy → SymTy
  | .pattern base _ => osStripTopPat_p2 base
  | τ => τ
private theorem osStripTopPat_p2_not_pattern :
    ∀ (τ : SymTy) (b : SymTy) (p : TypePattern), osStripTopPat_p2 τ ≠ .pattern b p
  | .pattern base _, b, p => osStripTopPat_p2_not_pattern base b p
  | .scalar _, _, _ | .tuple _, _, _ | .adt _ _ _ _ _, _, _ | .array _ _, _, _ | .slice _, _, _ | .box _, _, _
  | .ref _ _ _, _, _ | .rawPtr _ _, _, _ | .fnPtr _ _, _, _ | .fnDef _ _, _, _ | .typeVar _, _, _
  | .traitType _ _, _, _ | .never, _, _ => fun h => by cases h
private theorem os_AnonValMutPayloads_stripTopPat_p2 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    (v : SymVal) (v_llbc : LLBCVal) : ∀ τ : SymTy,
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v (osStripTopPat_p2 τ) v_llbc =
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc
  | .pattern base _ => by
    rw [osStripTopPat_p2, os_AnonValMutPayloads_stripTopPat_p2 env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v v_llbc base]
    conv => rhs; rw [AnonValMutPayloads.eq_def]
  | .scalar _ | .tuple _ | .adt _ _ _ _ _ | .array _ _ | .slice _ | .box _
  | .ref _ _ _ | .rawPtr _ _ | .fnPtr _ _ | .fnDef _ _ | .typeVar _ | .traitType _ _ | .never => rfl
private theorem os_NestedInnerAddrPins_stripTopPat_p2 (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (ℓ : LLBC.Loan) (nextIdx : RegionVar → Nat) (v : SymVal) :
    ∀ τ : SymTy,
      NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ nextIdx v (osStripTopPat_p2 τ) =
        NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ nextIdx v τ
  | .pattern base _ => by
    rw [osStripTopPat_p2, os_NestedInnerAddrPins_stripTopPat_p2 krate L io placePin ℓ nextIdx v base]
    conv => rhs; rw [NestedInnerAddrPinsStep.eq_def]
  | .scalar _ | .tuple _ | .adt _ _ _ _ _ | .array _ _ | .slice _ | .box _
  | .ref _ _ _ | .rawPtr _ _ | .fnPtr _ _ | .fnDef _ _ | .typeVar _ | .traitType _ _ | .never => rfl
private theorem os_NestedInnerAddrPinsList_congr_step_p2 (krate : Crate)
    (L io₁ io₂ : LLBC.Loan → LLBC.Loan) (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan) :
    ∀ (gs : List SymVal), (∀ g ∈ gs, ∀ n τ', NestedInnerAddrPinsStep (GF := GF) krate L io₂ placePin ℓ_outer n g τ' = NestedInnerAddrPinsStep (GF := GF) krate L io₁ placePin ℓ_outer n g τ') →
      ∀ n τs, NestedInnerAddrPinsList (GF := GF) krate L io₂ placePin ℓ_outer n gs τs = NestedInnerAddrPinsList (GF := GF) krate L io₁ placePin ℓ_outer n gs τs
  | [], _, _, τs => by cases τs <;> rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]
  | g :: gs', hg, n, τs => by
    cases τs with
    | nil => rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]
    | cons t ts =>
      rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; dsimp only
      rw [hg g (.head _) n t, os_NestedInnerAddrPinsList_congr_step_p2 krate L io₁ io₂ placePin ℓ_outer gs' (fun z hz => hg z (.tail _ hz))]
private theorem os_nestedInnerAddrPins_congr_io (krate : Crate)
    (L io₁ io₂ : LLBC.Loan → LLBC.Loan) (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan)
    (hio : io₂ ℓ_outer = io₁ ℓ_outer) :
    ∀ (v : SymVal) (nextIdx : RegionVar → Nat) (τ : SymTy),
      NestedInnerAddrPinsStep (GF := GF) krate L io₂ placePin ℓ_outer nextIdx v τ =
        NestedInnerAddrPinsStep (GF := GF) krate L io₁ placePin ℓ_outer nextIdx v τ := by
  intro v; induction v using SymVal.ind with
  | box w ih =>
    intro nextIdx τ
    rw [← os_NestedInnerAddrPins_stripTopPat_p2 (GF := GF) krate L io₂ placePin ℓ_outer nextIdx (.box w) τ,
        ← os_NestedInnerAddrPins_stripTopPat_p2 (GF := GF) krate L io₁ placePin ℓ_outer nextIdx (.box w) τ]
    generalize hτ : osStripTopPat_p2 τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (osStripTopPat_p2_not_pattern τ b p hτ)
    | box τ_in => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact ih nextIdx τ_in
    | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
    | _ => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
  | borrowMut ℓ_in w_in ih =>
    intro nextIdx τ
    rw [← os_NestedInnerAddrPins_stripTopPat_p2 (GF := GF) krate L io₂ placePin ℓ_outer nextIdx (.borrowMut ℓ_in w_in) τ,
        ← os_NestedInnerAddrPins_stripTopPat_p2 (GF := GF) krate L io₁ placePin ℓ_outer nextIdx (.borrowMut ℓ_in w_in) τ]
    generalize hτ : osStripTopPat_p2 τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (osStripTopPat_p2_not_pattern τ b p hτ)
    | ref r τ_in kd =>
      cases kd with
      | Shared => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      | Mut =>
        rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only
        rw [hio]; cases τ_in.hasBorrows with | false => rfl | true => rw [ih _ τ_in]
    | _ => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
  | tuple vs ih =>
    intro nextIdx τ
    rw [← os_NestedInnerAddrPins_stripTopPat_p2 (GF := GF) krate L io₂ placePin ℓ_outer nextIdx (.tuple vs) τ,
        ← os_NestedInnerAddrPins_stripTopPat_p2 (GF := GF) krate L io₁ placePin ℓ_outer nextIdx (.tuple vs) τ]
    generalize hτ : osStripTopPat_p2 τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (osStripTopPat_p2_not_pattern τ b p hτ)
    | tuple τs => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact os_NestedInnerAddrPinsList_congr_step_p2 krate L io₁ io₂ placePin ℓ_outer vs ih nextIdx τs
    | adt id rs ts cs trs =>
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only
      cases structFieldSymTys? krate id rs ts cs trs with | none => rfl | some fTys => exact os_NestedInnerAddrPinsList_congr_step_p2 krate L io₁ io₂ placePin ℓ_outer vs ih nextIdx fTys
    | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
    | _ => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
  | variant tyId vid disc vs ih =>
    intro nextIdx τ
    rw [← os_NestedInnerAddrPins_stripTopPat_p2 (GF := GF) krate L io₂ placePin ℓ_outer nextIdx (.variant tyId vid disc vs) τ,
        ← os_NestedInnerAddrPins_stripTopPat_p2 (GF := GF) krate L io₁ placePin ℓ_outer nextIdx (.variant tyId vid disc vs) τ]
    generalize hτ : osStripTopPat_p2 τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (osStripTopPat_p2_not_pattern τ b p hτ)
    | adt id rs ts cs trs =>
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only
      by_cases h : (tyId == id) = true
      · simp only [h, ↓reduceIte]; cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with | none => rfl | some vTys => exact os_NestedInnerAddrPinsList_congr_step_p2 krate L io₁ io₂ placePin ℓ_outer vs ih nextIdx vTys
      · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
    | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
    | _ => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
  | array et es ih =>
    intro nextIdx τ
    rw [← os_NestedInnerAddrPins_stripTopPat_p2 (GF := GF) krate L io₂ placePin ℓ_outer nextIdx (.array et es) τ,
        ← os_NestedInnerAddrPins_stripTopPat_p2 (GF := GF) krate L io₁ placePin ℓ_outer nextIdx (.array et es) τ]
    generalize hτ : osStripTopPat_p2 τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (osStripTopPat_p2_not_pattern τ b p hτ)
    | array elemTy _ | slice elemTy => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact os_NestedInnerAddrPinsList_congr_step_p2 krate L io₁ io₂ placePin ℓ_outer es ih nextIdx (es.map fun _ => elemTy)
    | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
    | _ => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
  | slice et es ih =>
    intro nextIdx τ
    rw [← os_NestedInnerAddrPins_stripTopPat_p2 (GF := GF) krate L io₂ placePin ℓ_outer nextIdx (.slice et es) τ,
        ← os_NestedInnerAddrPins_stripTopPat_p2 (GF := GF) krate L io₁ placePin ℓ_outer nextIdx (.slice et es) τ]
    generalize hτ : osStripTopPat_p2 τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (osStripTopPat_p2_not_pattern τ b p hτ)
    | array elemTy _ | slice elemTy => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact os_NestedInnerAddrPinsList_congr_step_p2 krate L io₁ io₂ placePin ℓ_outer es ih nextIdx (es.map fun _ => elemTy)
    | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
    | _ => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
  | _ =>
    intro nextIdx τ
    rw [← os_NestedInnerAddrPins_stripTopPat_p2 (GF := GF) krate L io₂ placePin ℓ_outer nextIdx _ τ,
        ← os_NestedInnerAddrPins_stripTopPat_p2 (GF := GF) krate L io₁ placePin ℓ_outer nextIdx _ τ]
    generalize hτ : osStripTopPat_p2 τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (osStripTopPat_p2_not_pattern τ b p hτ)
    | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
    | box _ | tuple _ | adt _ _ _ _ _ | array _ _ | slice _ => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
    | _ => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
theorem os_anonMutPayloads_congr_eval_p2 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω₁ Ω₂ : SymState) (env₁ env₂ : SymExecEnv ctx)
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none)
    (llbcAnon : LLBC.Unnamed → LLBCVal := fun _ => .unit)
    (hanon : Ω₁.anons = Ω₂.anons)
    (hvals : env₁.vals = env₂.vals)
    (hio : ∀ ℓ ∈ Ω₁.allLoans, env₂.innerOrigin ℓ = env₁.innerOrigin ℓ)
    (hev : ∀ {w : SymVal} {τ_in : SymTy} {a_in : ctx.carrier τ_in},
      (∀ ℓ, w.containsLoan ℓ = true → ℓ ∈ Ω₁.allLoans) →
      (∀ ℓ, w.containsBorrowShrRes ℓ = true → Ω₁.containsBorrowShrRes ℓ) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env₁.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env₂.vals w τ_in a_in) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω₁ env₁ anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω₂ env₂ anonApp? llbcAnon :=
  AnonMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig anonTy?
    (fun _ _ => rfl) (fun _ _ _ _ => .rfl) (fun _ _ _ _ hl hbr hev0 => hev hl hbr hev0)
    (fun _ _ _ => by rw [hvals]) (fun _ _ _ _ h => by rwa [← hvals] at h)
    (fun ℓ w τ_in hℓ _ _ => by
      unfold NestedInnerAddrPins
      rw [congrArg Prod.fst (os_nestedInnerAddrPins_congr_io (GF := GF) krate L
        env₁.innerOrigin env₂.innerOrigin placePin ℓ (hio ℓ hℓ) w (fun _ => 0) τ_in)])
    hanon.symm anonApp? llbcAnon
/-! ## Section 2: `CharonStateInterp{Body,}_clearAbs_fire{_withExtPin}` -/
private theorem os_charonStateInterpBody_unpack
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ ∗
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
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount
        wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
      OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
        wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ∗
      BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω ∗
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ∗
      InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ∗
      wit.callShrBag.inv ∗ wit.ledger.inv ∗ wit.absLedger.inv ∗ wit.statRes.inv ∗ wit.dynStatRes.inv ∗
      ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms ∗
      LoanPlaceBounds T wit.loanTy? ∗
      CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx wit.opaqueSymBBag := .rfl
/-- Clear an empty parentless abstraction (`StateRelStepWithEnv.clearAbs`) directly inside
    20-conjunct Phase-2 `CharonStateInterpBody`, preserving `{extPin}`. -/
theorem CharonStateInterpBody_clearAbs_fire_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {aid : AbsId} {A : RegionAbs}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hempty : A.entries = []) (hparents : A.parents = []) (hcan : A.canEnd = true)
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.removeAbs aid))
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin :
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin (Ω.removeAbs aid) wit.L wit.S wit.slotRes wit.U wit.edges (wit.ectx.clearAbs aid)
        wit.F_abs wit.shrReqs wit.extShrRetired) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (execEndAbsBack sc.ctx aid [] [] [] env_exec) Ψ -∗
    |={⊤}=> ∃ (env' : SymExecEnv sc.ctx) (wit' : CharonStateWit sc γt (Ω.removeAbs aid) env'),
      ⌜env'.vals = env_exec.vals ∧ env'.innerOrigin = env_exec.innerOrigin ∧
        env'.usedOrigins = env_exec.usedOrigins ∧
        wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
        wit'.S = wit.S ∧ wit'.U = wit.U ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
        wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧ wit'.F_abs = wit.F_abs ∧
        wit'.complSyms = wit.complSyms ∧ wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
        wit'.slotRes = wit.slotRes ∧ wit'.ectx = wit.ectx.clearAbs aid ∧ wit'.edges = wit.edges ∧
        wit'.shrReqs = wit.shrReqs ∧ wit'.loanTy? = wit.loanTy? ∧ wit'.placePin = wit.placePin ∧
        wit'.extShrRetired = wit.extShrRetired ∧ wit'.extShrLoans = wit.extShrLoans⌝ ∗
      NaPool γt (↑unsyncN) ∗
      CharonStateInterpBody sc γt γf fr (Ω.removeAbs aid) env' wit' extPin ∗ Ψ env' := by
  iintro Hbody Hpool Hwp
  icases os_charonStateInterpBody_unpack sc γt γf fr Ω env_exec wit extPin $$ Hbody with
    ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBF, hfAbsF, hp6, hextPin⟩,
     #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have hAid := os_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hnoInWires : wit.ectx.inWiresOf aid = [] :=
    hAid ▸ hwire.inWiresOf_nil_of_canEnd_parents_nil hA_mem hcan hparents
  imod (InterpAbsDag_clearAbs_fire hA huniq hempty hparents hcan hnoWaiter hnoInWires) $$ Hdag Hpool Hwp with
    ⟨%env', %⟨hv, hio, huo⟩, Hpool', Hdag', Hψ⟩
  have hshr_extract :
      InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ⊢@{IProp GF}
      ⌜wit.shrReqs aid = []⌝ ∗
      InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω := by
    unfold InterpAbsShrDagEager
    iintro ⟨%⟨h1, h2, h3⟩, Hl⟩
    isplitr
    · ipureintro
      exact List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
        obtain ⟨_, hsn⟩ := h2 A hA_mem p (hAid ▸ hp)
        rw [hempty] at hsn; cases hsn
    · isplitr
      · ipureintro; exact ⟨h1, h2, h3⟩
      · iexact Hl
  icases hshr_extract $$ HshrDag with ⟨%hsr_aid, HshrDag⟩
  icases InterpAbsShrDagEager_removeAbs hA huniq $$ HshrDag with ⟨_, HshrRem⟩
  have hsr_eq : (fun id => if id == aid then ([] : List (LLBC.Loan × Qp)) else wit.shrReqs id) = wit.shrReqs := by
    funext id; cases h : id == aid
    · rfl
    · rw [beq_iff_eq.mp h]; exact hsr_aid.symm
  irevert HshrRem; rw [hsr_eq]; iintro HshrRem
  have hperm_rem : Ω.abs.Perm (A :: (Ω.removeAbs aid).abs) := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  have hmem_rem : ∀ B ∈ (Ω.removeAbs aid).abs, B ∈ Ω.abs ∧ B.id ≠ aid := fun B hB =>
    ⟨(List.mem_filter.mp hB).1, bne_iff_ne.mp (List.mem_filter.mp hB).2⟩
  have hsb_sub : ∀ σ, (Ω.removeAbs aid).containsSymB σ → Ω.containsSymB σ := fun σ hc => by
    rcases hc with h1 | h2 | ⟨B, hB, hb⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨B, (hmem_rem B hB).1, hb⟩)
  have hsyms_sub : ∀ s ∈ (Ω.removeAbs aid).allSyms, s ∈ Ω.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs ⊢
    rcases hs with h1 | h2 | ⟨B, hB, hb⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨B, (hmem_rem B hB).1, hb⟩)
  have habs_sub : ∀ B ∈ (Ω.removeAbs aid).abs, ∀ e ∈ B.entries, ∃ A₀ ∈ Ω.abs, e ∈ A₀.entries :=
    fun B hB e he => ⟨B, (hmem_rem B hB).1, he⟩
  have habs_shr : ∀ ℓ aid₀ idx C snap,
      findLoanShr? Ω ℓ = some (.absHole aid₀ idx C) →
      (SymReadTarget.absHole aid₀ idx C).read? Ω = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? (Ω.removeAbs aid) ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? (Ω.removeAbs aid) = some (.loanShr ℓ snap) := fun ℓ aid₀ idx C snap hf hr => by
    refine os_findLoanShr?_abs_preserve (Ω₁ := Ω) (Ω₂ := Ω.removeAbs aid) rfl rfl hwf'.partialWF.allUniqueAbs hwf'.partialWF.uniqueLoanDefs hf ?_
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid₀ <;> simp only [hfa] at hr <;> try contradiction
    rename_i A₀; cases hent : A₀.entries[idx]? <;> simp only [hent] at hr <;> try contradiction
    rename_i e₀; have hA₀_mem := List.mem_of_find?_eq_some hfa
    have hne₀ : A₀.id ≠ aid := fun he => by
      have hA_eq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hA₀_mem he
      subst hA_eq; have hm := List.mem_of_getElem? hent; rw [hempty] at hm; cases hm
    refine ⟨A₀, List.mem_filter.mpr ⟨hA₀_mem, bne_iff_ne.mpr hne₀⟩, idx, C, ?_⟩
    simpa [hent] using hr
  have hcoh' := os_symEnvCoherence_congr_p2 (Ω₁ := Ω) (Ω₂ := Ω.removeAbs aid) rfl rfl rfl hsb_sub habs_sub habs_shr hv.symm hcoh
  have hsbLeaf' := os_symBLeafCoherent_congr_merge hv hsyms_sub hsb_sub hsbLeaf
  have hsum_eq : ∀ o L₀ ℓ_p,
      stateShrFracSumPhys o sc.env.krate (Ω.removeAbs aid) wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms =
      stateShrFracSumPhys o sc.env.krate Ω wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := by
    intro o L₀ ℓ_p; unfold stateShrFracSumPhys; congr 1; congr 1
    rw [os_rat_perm_sum_eq (hperm_rem.map _), List.map_cons, List.sum_cons, hempty]
    have hA0 : absEntriesShrFracSum o L₀ [] (wit.F_abs A.id) ℓ_p +
        absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p [] +
        absEntriesSymBShrFracSum o wit.Γ_symB L₀ [] (wit.F_abs A.id) ℓ_p = 0 := by
      simp [absEntriesShrFracSum, absProjBorrowsShrFracSum, absEntriesSymBShrFracSum]
    rw [hA0, Rat.zero_add]
  have hres_eq : ∀ o L₀ ℓ_p,
      stateResOnlyFracSum o (Ω.removeAbs aid) L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p =
      stateResOnlyFracSum o Ω L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p := by
    intro o L₀ ℓ_p; unfold stateResOnlyFracSum; congr 1
    rw [os_rat_perm_sum_eq (hperm_rem.map _), List.map_cons, List.sum_cons, hempty]; simp [absEntriesResFracSum]
  have habs_hd : ∀ {head : AbsProjEntry → Prop} {ℓ₀},
      AbsHeadShadowsBorrowShr Ω head ℓ₀ → AbsHeadShadowsBorrowShr (Ω.removeAbs aid) head ℓ₀ :=
    AbsHeadShadowsBorrowShr.map_abs fun B hB =>
      match List.mem_cons.mp (hperm_rem.subset hB) with
      | .inl hBA => ⟨B, by exfalso; subst hBA; trivial, fun e he => by exfalso; subst hBA; rw [hempty] at he; cases he,
          fun _ _ hls => by exfalso; subst hBA; rw [hempty] at hls; cases hls,
          fun _ e he => by exfalso; subst hBA; rw [hempty] at he; cases he⟩
      | .inr hrem => ⟨B, hrem, fun e he hh => ⟨e, he, hh⟩, fun _ sn hls => ⟨sn, hls⟩, fun _ e he hm => ⟨e, he, hm⟩⟩
  have hsh_tr : ∀ ℓ_r ℓ_p,
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn (Ω.removeAbs aid) wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms :=
    fun ℓ_r ℓ_p ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩ =>
    ⟨⟨fun x v hx => (hl x v hx).imp id habs_hd,
      fun u v hu => (ha u v hu).imp id habs_hd,
      fun B hB => (hab B (hmem_rem B hB).1).imp id habs_hd,
      hcp.imp id habs_hd⟩,
     ⟨fun ℓ_v hne hL => by
        rw [show stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate (Ω.removeAbs aid) wit.Γ_symB
              wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms =
            stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB
              wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms from hsum_eq _ id ℓ_v]
        exact (hs ℓ_v hne hL).imp id habs_hd,
      fun ℓ_v hne hL => by rw [hres_eq _ id ℓ_v]; exact hr ℓ_v hne hL⟩⟩
  obtain ⟨ledger', hLed, hsn_led, hled_entries⟩ := os_localLedger_transport_full
    (L₂ := wit.L) (Γ₂ := wit.Γ) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω.removeAbs aid)
    (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs) (cs₂ := wit.complSyms)
    wit.ledger
    (fun e _ =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap
        ownSnapRel := e.ownSnapRel, hosted := e.hosted, hL := e.hL, hS := e.hS
        hsnap_noLoans := e.hsnap_noLoans, hsnap_noBdp := e.hsnap_noBdp, howns_noBor := e.howns_noBor
        hsum := by rw [hsum_eq]; exact e.hsum
        hshadow := hsh_tr e.ℓ_root e.ℓ_phys e.hshadow
        unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac })
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => h)
  obtain ⟨absLedger', hAbsLed, habs_entries⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω.removeAbs aid)
    (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs)
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms) (cancelledSym₂ := wit.callShrBag.cancelledFracSym)
    (fun _ ⟨B, hB, sn, hs⟩ => ⟨B, (hmem_rem B hB).1, sn, hs⟩)
    (fun e _ => e.hL) (fun e _ => e.hS)
    (fun e _ _ => by
      obtain ⟨B, hB, hid, sn, hs⟩ := e.hosted
      rcases List.mem_cons.mp (hperm_rem.subset hB) with rfl | hrem
      · rw [hempty] at hs; cases hs
      · exact ⟨B, hrem, hid, sn, hs⟩)
    (fun e _ A₀ hA₀ => e.hq_tot A₀ (hmem_rem A₀ hA₀).1)
    (fun e _ => congrArg (· + _) (hsum_eq _ id e.ℓ_root))
  have hinj' : ExtRootLoanMapInj sc.ext (Ω.removeAbs aid) sc.sglob wit.L :=
    hinj.mono (fun _ _ _ h => h)
      (fun _ hr => by
        rcases hr with h1 | h2 | h3 | ⟨he, hbm⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · refine Or.inr (Or.inr (Or.inr ⟨he, ?_⟩))
          rcases hbm with h | h | ⟨B, hB, hb⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨B, (hmem_rem B hB).1, hb⟩))
      (fun _ hns => by
        rcases hns with h1 | h2 | ⟨he, hbm⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · refine Or.inr (Or.inr ⟨he, ?_⟩)
          rcases hbm with h | h | ⟨B, hB, hb⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨B, (hmem_rem B hB).1, hb⟩))
      (fun _ h => h) (fun _ ⟨B, hB, sn, hs⟩ => ⟨B, (hmem_rem B hB).1, sn, hs⟩)
  have hwire' : CharonWireCoherent (Ω.removeAbs aid) env'.innerOrigin (wit.ectx.clearAbs aid) := by
    rw [hio]
    refine ⟨fun C hC x hx => ?_, fun C hC o r τ hm => ?_, fun P hP o r τ hm => ?_,
      fun A₁ hA₁ ℓ₁ ty₁ he₁ A₂ hA₂ ℓ₂ ty₂ he₂ heq => ?_,
      fun B hB hcB ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hneℓ => ?_,
      fun Ao hAo ℓ ty_in he htb r τ hne hcr hgb ⟨P₀, hP₀, hp0, hr0⟩ => ?_,
      fun P hP hcP ℓ v₀ ty₀ he hpt htb r τ hne hcr hgb ⟨C₀, hC₀, hp0, hr0⟩ => ?_⟩
    · have ⟨hC0, hCne⟩ := hmem_rem C hC
      simp only [EdgeResCtx.clearAbs, beq_false_of_ne hCne, Bool.false_eq_true, ↓reduceIte] at hx
      obtain ⟨P, hP, hp1, hp2⟩ := hwire.outerPipeIn_backed C hC0 x hx
      have hPne : P.id ≠ aid := fun he => hnoWaiter C hC0 (he ▸ hp1)
      exact ⟨P, List.mem_filter.mpr ⟨hP, bne_iff_ne.mpr hPne⟩, hp1, by simpa [EdgeResCtx.clearAbs, hPne] using hp2⟩
    · have ⟨hC0, hCne⟩ := hmem_rem C hC
      simp only [EdgeResCtx.clearAbs, beq_false_of_ne hCne, Bool.false_eq_true, ↓reduceIte] at hm
      obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerIn_backed C hC0 o r τ hm
      refine ⟨hr1, hr2, ?_⟩
      rcases hdisj with ⟨P, hP, hp1, rest⟩ | ⟨M, hM, hmpar, hcM⟩
      · have hPne : P.id ≠ aid := fun he => hnoWaiter C hC0 (he ▸ hp1)
        exact Or.inl ⟨P, List.mem_filter.mpr ⟨hP, bne_iff_ne.mpr hPne⟩, hp1, rest⟩
      · have hMne : M.id ≠ aid := fun he => hnoWaiter C hC0 (he ▸ hmpar)
        exact Or.inr ⟨M, List.mem_filter.mpr ⟨hM, bne_iff_ne.mpr hMne⟩, hmpar, hcM⟩
    · have ⟨hP0, hPne⟩ := hmem_rem P hP
      simp only [EdgeResCtx.clearAbs, beq_false_of_ne hPne, Bool.false_eq_true, ↓reduceIte] at hm
      obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerOut_backed P hP0 o r τ hm
      refine ⟨hr1, hr2, ?_⟩
      rcases hdisj with ⟨Al, hAl, hpa, rest⟩ | ⟨M, hM, hmpar, hcM⟩
      · have hAlne : Al.id ≠ aid := fun he => hnoWaiter P hP0 (he ▸ hpa)
        exact Or.inl ⟨Al, List.mem_filter.mpr ⟨hAl, bne_iff_ne.mpr hAlne⟩, hpa, rest⟩
      · have hMne : M.id ≠ aid := fun he => hnoWaiter P hP0 (he ▸ hmpar)
        exact Or.inr ⟨M, List.mem_filter.mpr ⟨hM, bne_iff_ne.mpr hMne⟩, hmpar, hcM⟩
    · exact hwire.loanMut_origin_ty_compat A₁ (hmem_rem A₁ hA₁).1 ℓ₁ ty₁ he₁ A₂ (hmem_rem A₂ hA₂).1 ℓ₂ ty₂ he₂ heq
    · exact hwire.borrowMut_origin_inj B (hmem_rem B hB).1 hcB ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hneℓ
    · have ⟨hAo0, _⟩ := hmem_rem Ao hAo; have ⟨hP0, _⟩ := hmem_rem P₀ hP₀
      obtain ⟨Pt, hPt, hp_t, hr_t, hin_t, hex_t⟩ :=
        hwire.innerOut_unsplit_complete_exact Ao hAo0 ℓ ty_in he htb r τ hne hcr hgb ⟨P₀, hP0, hp0, hr0⟩
      have hPtne : Pt.id ≠ aid := fun h => by
        have hPtA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hPt h; subst Pt; rw [hparents] at hp_t; cases hp_t
      exact ⟨Pt, List.mem_filter.mpr ⟨hPt, bne_iff_ne.mpr hPtne⟩, hp_t, hr_t,
        by simpa [EdgeResCtx.clearAbs, hPtne] using hin_t, fun τ₀ h => hex_t τ₀ (by simpa [EdgeResCtx.clearAbs, hPtne] using h)⟩
    · have ⟨hP0, _⟩ := hmem_rem P hP; have ⟨hC0, _⟩ := hmem_rem C₀ hC₀
      obtain ⟨Ct, hCt, hp_t, hr_t, hin_t, hex_t⟩ :=
        hwire.innerIn_unreleased_complete_exact P hP0 hcP ℓ v₀ ty₀ he hpt htb r τ hne hcr hgb ⟨C₀, hC0, hp0, hr0⟩
      have hCtne : Ct.id ≠ aid := fun h => by
        have hCtA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hCt h; subst Ct; rw [hparents] at hp_t; cases hp_t
      exact ⟨Ct, List.mem_filter.mpr ⟨hCt, bne_iff_ne.mpr hCtne⟩, hp_t, hr_t,
        by simpa [EdgeResCtx.clearAbs, hCtne] using hin_t, fun τ₀ h => hex_t τ₀ (by simpa [EdgeResCtx.clearAbs, hCtne] using h)⟩
  have hpin_all' : AllShrRefLoansPinned (Ω.removeAbs aid) wit.Γ_symB wit.S wit.L (ledger'.entries.map (·.snap)) wit.complSyms :=
    os_allShrRefLoansPinned_mono (Ω₁ := Ω) (Ω₂ := Ω.removeAbs aid) rfl rfl (fun B hB e he => Or.inl ⟨B, (hmem_rem B hB).1, he⟩)
      (fun _ hc => hsb_sub _ hc) (fun _ h => Or.inl (hsn_led ▸ h)) hpin_all
  have hloans_sub : ∀ ℓ ∈ (Ω.removeAbs aid).allLoans, ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with h | h | h | ⟨B, hB, hc⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨B, (hmem_rem B hB).1, hc⟩))
  have hlm_sub : ∀ ℓ ty, hasLoanMutAt (Ω.removeAbs aid) ℓ ty → hasLoanMutAt Ω ℓ ty := fun ℓ ty hm => by
    rcases hm with h | h | ⟨B, hB, hs⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨B, (hmem_rem B hB).1, hs⟩)
  have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U (Ω.removeAbs aid) :=
    os_unsizeReadyInv_mono hloans_sub hlm_sub (fun B hB =>
      ⟨fun ℓ' ty hm => ⟨B, (hmem_rem B hB).1, hm⟩, fun ℓ' v hm => ⟨B, (hmem_rem B hB).1, hm⟩⟩) huns
  have hfAbsF' : CallShrWandsBag.fAbsFreeCoherent (Ω.removeAbs aid) wit.F_abs wit.F_abs_free wit.callShrBag :=
    ⟨fun w hw p hp hnc => by
      obtain ⟨B, hB, hid, ty, hget⟩ := hfAbsF.1 w hw p hp hnc
      have hBne : B.id ≠ aid := fun he => by
        have hBA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB he; subst B
        have hm := List.mem_of_getElem? hget; rw [hempty] at hm; cases hm
      exact ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBne⟩, hid, ty, hget⟩,
     ⟨hfAbsF.2.1.1, fun r hr => let ⟨hno, hrest⟩ := hfAbsF.2.1.2 r hr
       ⟨fun hc => hno (by
         rcases hc with h1 | h2 | h3 | ⟨B, hB, hc'⟩
         · exact Or.inl h1
         · exact Or.inr (Or.inl h2)
         · exact Or.inr (Or.inr (Or.inl h3))
         · exact Or.inr (Or.inr (Or.inr ⟨B, (hmem_rem B hB).1, hc'⟩))),
        hrest⟩⟩,
     fun B hB => hfAbsF.2.2.1 B (hmem_rem B hB).1,
     by
       have hrem_shr : ∀ {B : RegionAbs} {ℓ : LLBC.Loan} {sn : SymVal},
           B ∈ Ω.abs → .loanShr ℓ sn ∈ B.entries → B ∈ (Ω.removeAbs aid).abs := by
         intro B ℓ sn hB hsn
         have hBne : B.id ≠ aid := fun he => by
           have hBA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB he; subst B
           rw [hempty] at hsn; cases hsn
         exact List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBne⟩
       have haux : ∀ ws : List (CallShrRegionWand T GF Eff pc wit.S wit.L γt),
           CallShrWandsBag.WandListWf Ω ws wit.callShrBag.relays →
           CallShrWandsBag.WandListWf (Ω.removeAbs aid) ws wit.callShrBag.relays := by
         intro ws; induction ws with | nil => intro _; trivial | cons w ws ih =>
           intro hw
           refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun p hp hqc => ?_,
             hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, fun p hp hnc => ?_, ih hw.2.2.2.2.2.2.2.2⟩
           · obtain ⟨hor, haid⟩ := hw.2.2.2.2.1 p hp hqc
             exact ⟨hor.elim (fun ⟨B, hB, hid, sn, hsn⟩ => Or.inl ⟨B, hrem_shr hB hsn, hid, sn, hsn⟩) Or.inr, haid⟩
           · exact (hw.2.2.2.2.2.2.2.1 p hp hnc).elim
               (fun ⟨B, hB, hid, sn, hsn⟩ => Or.inl ⟨B, hrem_shr hB hsn, hid, sn, hsn⟩) Or.inr
       exact haux wit.callShrBag.wands hfAbsF.2.2.2⟩
  have hqret' : ∀ e' ∈ ledger'.entries, e'.q_ret.isSome = true := fun e' he' => by
    obtain ⟨e, he, rfl⟩ := hled_entries e' he'; exact hqret e he
  have hlocSide' : wit.localShrSide.Covers ledger' (some wit.callShrBag.addrPins) :=
    LocalShrSidecar.Covers.transport_ledger hlocSide fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hled_entries e' he'
      exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) :=
    AbsShrSidecar.Covers.of_addrPins (fun p hp => by
      simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
      obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_entries e' he'
      obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide.lookup (List.mem_map_of_mem he)
      exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩) habsSide.2
  ihave HanonMut' := os_anonMutPayloads_congr_eval_p2 sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
    sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω (Ω.removeAbs aid) env_exec env' wit.anonApp? wit.llbcAnon
    rfl hv.symm (fun ℓ _ => congrFun hio ℓ)
    (fun _ _ hev => os_evalSymVal_congr_loc_an_stat_p2 (Ω₁ := Ω) (Ω₂ := Ω.removeAbs aid) rfl rfl rfl habs_shr hv.symm hev) $$ HanonMut
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt ((Ω.removeAbs aid).crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => wit.statRes.inView x hx, covers := fun ℓ τ hs => wit.statRes.covers ℓ τ hs }
  obtain ⟨dynStatRes', hDyn⟩ := wit.dynStatRes.transport_congr
    (S₂ := wit.S) (L₂ := wit.L) (vals₂ := env'.vals) (Ω₂ := Ω.removeAbs aid)
    (fun _ _ h _ => h) (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => by rw [hv]; exact e.hstat)
    (fun ℓ τ₁ τ₂ h1 h2 => wit.dynStatRes.statUniq ℓ τ₁ τ₂ (by rwa [hv] at h1) (by rwa [hv] at h2))
  let wit' : CharonStateWit sc γt (Ω.removeAbs aid) env' :=
    { wit with
      ectx := wit.ectx.clearAbs aid
      ledger := ledger'
      absLedger := absLedger'
      statRes := statRes'
      dynStatRes := dynStatRes' }
  imodintro; iexists env', wit'
  isplitr; · ipureintro; exact ⟨hv, hio, huo, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  isplitl [Hpool']; · iexact Hpool'
  isplitr [Hψ]
  · unfold CharonStateInterpBody; dsimp only [wit']
    isplitr; · ipureintro; exact hwf'
    isplitr; · ipureintro; exact hcoh'
    isplitr; · ipureintro; exact hinj'
    isplitr; · ipureintro; exact ⟨hwire', hpin_all', huns', hsbLeaf', hqret', hlocSide', habsSide', hsymBF, hfAbsF',
      ⟨hp6.slotResWitSome,
       fun e' he' => by obtain ⟨e, he, rfl⟩ := hled_entries e' he'; exact hp6.ledgerPolyCompat e he,
       fun B hB => hp6.absShrAligned B (hmem_rem B hB).1,
       fun B hB => hp6.endableFlatMut B (hmem_rem B hB).1,
       hp6.opaqueBagCoh⟩,
      hExtPin hextPin⟩
    isplitr; · iexact Hsglob
    isplitl [Hloc]; · unfold OwnLocalSlots; dsimp only [SymState.removeAbs]; iexact Hloc
    isplitl [Han]; · unfold OwnAnonSlots; dsimp only [SymState.removeAbs]; iexact Han
    isplitl [Hpoly]; · unfold OwnAnonPolyVals; dsimp only [SymState.removeAbs]; iexact Hpoly
    isplitl [HanonMut']; · iexact HanonMut'
    isplitr; · iapply (os_boxDerefPtrCoherence_congr_loc_an (Ω₁ := Ω) (Ω₂ := Ω.removeAbs aid) sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon rfl rfl); iexact Hbdp
    isplitl [Hdag']; · iexact Hdag'
    isplitl [HshrRem]; · iexact HshrRem
    isplitl [Hbag]; · iexact Hbag
    isplitl [Hled]; · iapply hLed; iexact Hled
    isplitl [HabsLed]; · iapply hAbsLed; iexact HabsLed
    isplitl [Hstat]; · unfold StaticShrLoanReserve.inv; dsimp only [statRes']; iexact Hstat
    isplitl [Hdyn]; · iapply hDyn; iexact Hdyn
    isplitl [Hcomp]; · iexact Hcomp
    isplitr; · iexact Hlb
    iapply (CharonExtRetInv_congr (fun r hr _ => ⟨r, hr, rfl, rfl, rfl⟩) (wit.ectx.spWireInv_clearAbs aid)); iexact Hret
  · iexact Hψ
theorem CharonStateInterpBody_clearAbs_fire
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {aid : AbsId} {A : RegionAbs}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hempty : A.entries = []) (hparents : A.parents = []) (hcan : A.canEnd = true)
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.removeAbs aid)) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (execEndAbsBack sc.ctx aid [] [] [] env_exec) Ψ -∗
    |={⊤}=> ∃ (env' : SymExecEnv sc.ctx) (wit' : CharonStateWit sc γt (Ω.removeAbs aid) env'),
      ⌜env'.vals = env_exec.vals ∧ env'.innerOrigin = env_exec.innerOrigin ∧
        env'.usedOrigins = env_exec.usedOrigins ∧
        wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
        wit'.S = wit.S ∧ wit'.U = wit.U ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
        wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧ wit'.F_abs = wit.F_abs ∧
        wit'.complSyms = wit.complSyms ∧ wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
        wit'.slotRes = wit.slotRes ∧ wit'.ectx = wit.ectx.clearAbs aid ∧ wit'.edges = wit.edges ∧
        wit'.shrReqs = wit.shrReqs ∧ wit'.loanTy? = wit.loanTy? ∧ wit'.placePin = wit.placePin ∧
        wit'.extShrRetired = wit.extShrRetired ∧ wit'.extShrLoans = wit.extShrLoans⌝ ∗
      NaPool γt (↑unsyncN) ∗
      CharonStateInterpBody sc γt γf fr (Ω.removeAbs aid) env' wit' ∗ Ψ env' :=
  CharonStateInterpBody_clearAbs_fire_withExtPin sc γt γf fr Ω env_exec wit hA huniq hempty hparents hcan hnoWaiter
    hwf' (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ => trivial)
theorem CharonStateInterp_clearAbs_fire_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {aid : AbsId} {A : RegionAbs}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hempty : A.entries = []) (hparents : A.parents = []) (hcan : A.canEnd = true)
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.removeAbs aid))
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extShrRetired,
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin (Ω.removeAbs aid) L S slotRes U edges (ectx.clearAbs aid) F_abs shrReqs extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (execEndAbsBack sc.ctx aid [] [] [] env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
      NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr (Ω.removeAbs aid) env' extPin ∗ Ψ env' := by
  iintro H Hpool Hwp
  irevert Hpool Hwp
  iapply (CharonStateInterp_elim fun wit => ?_) $$ H
  iintro Hb Hpool Hwp
  imod (CharonStateInterpBody_clearAbs_fire_withExtPin sc γt γf fr Ω env_exec wit hA huniq hempty hparents
    hcan hnoWaiter hwf' extPin (hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired))
    $$ Hb Hpool Hwp with ⟨%env', %wit', _, Hpool', Hb', Hψ⟩
  imodintro; iexists env'; iframe Hpool' Hψ
  iapply (CharonStateInterp_intro wit'); iexact Hb'
theorem CharonStateInterp_clearAbs_fire
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {aid : AbsId} {A : RegionAbs}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hempty : A.entries = []) (hparents : A.parents = []) (hcan : A.canEnd = true)
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.removeAbs aid)) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (execEndAbsBack sc.ctx aid [] [] [] env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
      NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr (Ω.removeAbs aid) env' ∗ Ψ env' :=
  CharonStateInterp_clearAbs_fire_withExtPin sc γt γf fr Ω env_exec hA huniq hempty hparents hcan hnoWaiter
    hwf' (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ => trivial)
/-! ## Section 3: `CharonStateInterp{Body,}_pushAbs{_withExtPin}` -/
private theorem os_findLoanShr?_pushAbs_preserve {Ω : SymState} {A : RegionAbs}
    (hua' : (Ω.pushAbs A).AllUniqueAbs) (huniq' : (Ω.pushAbs A).UniqueLoanDefs)
    {ℓ : LLBC.Loan} {aid : AbsId} {idx : Nat} {C : SymValCtx} {snap : SymVal}
    (hf : findLoanShr? Ω ℓ = some (.absHole aid idx C))
    (hr : (SymReadTarget.absHole aid idx C).read? Ω = some (.loanShr ℓ snap)) :
    ∃ t', findLoanShr? (Ω.pushAbs A) ℓ = some t' ∧ t'.isHoleTarget = true ∧
      t'.read? (Ω.pushAbs A) = some (.loanShr ℓ snap) := by
  refine os_findLoanShr?_abs_preserve (Ω₁ := Ω) (Ω₂ := Ω.pushAbs A) rfl rfl hua' huniq' hf ?_
  simp only [SymReadTarget.read?] at hr
  cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
  rename_i B
  cases hent : B.entries[idx]? <;> simp only [hent] at hr <;> try contradiction
  exact ⟨B, List.mem_append_left _ (List.mem_of_find?_eq_some hfa), idx, C, by simpa [hent] using hr⟩
/-- Push a fresh parentless abstraction `A` into 20-conjunct Phase-2 `CharonStateInterpBody`
    (`{extPin}`-preserving). -/
theorem CharonStateInterpBody_pushAbs_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec env' : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {A : RegionAbs} {fs_A : List AbsEntryFrac}
    (hf : Ω.AbsIdFresh A.id) (hpar : A.parents = []) (hno_child : ∀ C ∈ Ω.abs, A.id ∉ C.parents)
    (hcoh' : ProjSlotTyCoherent (Ω.pushAbs A)) (hmut' : MutLoanSlotTyCoherent sc.env wit.L wit.U (Ω.pushAbs A))
    (hsr' : SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ (Ω.pushAbs A).allLoans))
    (hloans' : ∀ ℓ ∈ loansInAbs A, env'.innerOrigin ℓ ∈ env'.usedOrigins)
    (hvals' : env'.vals = env_exec.vals)
    (hio_eq : ∀ ℓ ∈ Ω.allLoans, env'.innerOrigin ℓ = env_exec.innerOrigin ℓ)
    (hbacks_old : ∀ B ∈ Ω.abs, env'.backs B.id = env_exec.backs B.id)
    (hbacks_fr : ∀ aid, Ω.AbsIdFresh aid → aid ≠ A.id → env'.backs aid = fun _ => pure (SlotValMap.empty sc.ctx))
    (hio_old : ∀ ℓ ∈ Ω.allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins)
    (hused_sub : ∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.pushAbs A))
    (hEnvCoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      (Ω.pushAbs A) wit.Γ wit.Γ_symB wit.S wit.L env' wit.vals_symB wit.extShrLoans)
    (hinj' : ExtRootLoanMapInj sc.ext (Ω.pushAbs A) sc.sglob wit.L)
    (hwire' : CharonWireCoherent (Ω.pushAbs A) env'.innerOrigin wit.ectx)
    (hpin_A : ∀ e ∈ A.entries, ∀ ℓ, (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) →
      (wit.S.get? (wit.L ℓ)).isSome = true)
    (huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U (Ω.pushAbs A))
    (hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge (Ω.pushAbs A) wit.Γ wit.Γ_symB wit.vals_symB env')
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin :
      let F_abs' := fun id => if id == A.id then fs_A else wit.F_abs id
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin (Ω.pushAbs A) wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx F_abs' wit.shrReqs wit.extShrRetired)
    (hled_upd :
      let F_abs' := fun id => if id == A.id then fs_A else wit.F_abs id
      let F_abs_free' := fun id => if id == A.id then fs_A else wit.F_abs_free id
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (Ω.pushAbs A)
          wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt (Ω.pushAbs A)
          wit.F_loc wit.F_anon F_abs' wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym),
        ⌜ledger'.entries.map (·.snap) = wit.ledger.entries.map (·.snap) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' (some wit.callShrBag.addrPins) ∧
         wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
           (some wit.callShrBag.addrPins) ∧
         A.entries.length = fs_A.length ∧
         (∀ σ, A.containsSymB σ = true → Ω.containsSymB σ) ∧
         CallShrWandsBag.fAbsFreeCoherent (Ω.pushAbs A) F_abs' F_abs_free' wit.callShrBag ∧
         (∀ e' ∈ ledger'.entries, SymTyAppCompat sc.env e'.τ_snap (TyApp.ofPoly sc.env.hκ.toInstCtx e'.polyTy)) ∧
         AbsShrSidecarStateAligned (Ω.pushAbs A) wit.L wit.Γ wit.Γ_symB wit.S wit.absShrSide ∧
         CharonEndableFlatMutResolvable sc (Ω.pushAbs A)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let F_abs' := fun id => if id == A.id then fs_A else wit.F_abs id
    OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env' wit.edges A fs_A -∗
    OwnAbsShrEntryEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt [] A fs_A -∗
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗
    |={⊤}=> ∃ wit' : CharonStateWit sc γt (Ω.pushAbs A) env',
      ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
        wit'.S = wit.S ∧ wit'.U = wit.U ∧ wit'.F_abs = F_abs' ∧ wit'.ectx = wit.ectx ∧
        wit'.edges = wit.edges ∧ wit'.shrReqs = wit.shrReqs ∧ wit'.extShrRetired = wit.extShrRetired ∧
        wit'.extShrLoans = wit.extShrLoans⌝ ∗
      CharonStateInterpBody sc γt γf fr (Ω.pushAbs A) env' wit' extPin := by
  let F_abs' := fun id => if id == A.id then fs_A else wit.F_abs id
  let F_abs_free' := fun id => if id == A.id then fs_A else wit.F_abs_free id
  iintro HA_dag HA_shr Hbody
  icases os_charonStateInterpBody_unpack sc γt γf fr Ω env_exec wit extPin $$ Hbody with
    ⟨_, _, _, %⟨_, hpin_all, _, _, _, _, _, hsymBF, _, hp6, hextPin⟩,
     #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu, hru⟩, HdagL⟩
  have hclr := hwf_c.fresh_isClearedAt A.id hf
  have hin_nil := wit.ectx.inWiresOf_eq_nil_of_isClearedAt hclr
  have hout_nil := wit.ectx.outWiresOf_eq_nil_of_isClearedAt hclr
  have hwf_c' : EdgeResCtxWF (Ω.pushAbs A) wit.ectx := by
    refine ⟨?_, hwf_c.2.1, fun P hP => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [SymState.pushAbs, List.map_append, List.map_singleton]
      exact List.nodup_append.mpr ⟨hwf_c.1, by simp, fun id₁ h1 id₂ h2 heq => by
        simp only [List.mem_map] at h1; simp only [List.mem_singleton] at h2
        rcases h1 with ⟨B, hB, rfl⟩; subst h2; exact hf ⟨B, hB, heq⟩⟩
    · simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hP
      rcases hP with hP | rfl
      · obtain ⟨hnd, hiff⟩ := hwf_c.2.2.1 P hP
        refine ⟨hnd, fun cid => (hiff cid).trans ⟨fun ⟨C, hC, hid, hm⟩ => ⟨C, by simp [SymState.pushAbs, hC], hid, hm⟩, fun ⟨C, hC, hid, hm⟩ => ?_⟩⟩
        simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hC
        rcases hC with hC | rfl; exact ⟨C, hC, hid, hm⟩; rw [hpar] at hm; cases hm
      · refine ⟨hclr.1 ▸ List.nodup_nil, fun cid => ⟨(fun hc => by rw [hclr.1] at hc; cases hc), fun ⟨C, hC, _, hm⟩ => ?_⟩⟩
        simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hC
        rcases hC with hC | rfl; exact absurd hm (hno_child C hC); rw [hpar] at hm; cases hm
    · intro P hP k hk; simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hP
      rcases hP with hP | rfl
      · obtain ⟨hk_t, hk_in, hk_out⟩ := hwf_c.2.2.2.1 P hP k hk
        refine ⟨hk_t, fun B hB p hp => ?_, fun B hB p hp => ?_⟩
        · simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB | rfl; exact hk_in B hB p hp; rw [hin_nil] at hp; cases hp
        · simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB | rfl; exact hk_out B hB p hp; rw [hout_nil] at hp; cases hp
      · rw [hclr.2.2.2.2.2] at hk; cases hk
    · simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hin_nil]; exact hwf_c.2.2.2.2.1
    · simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hout_nil]; exact hwf_c.2.2.2.2.2.1
    · intro A₁ hA₁ B₁ hB₁ p₁ hp₁ p₂ hp₂ heq
      simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hA₁ hB₁
      rcases hA₁ with hA₁ | rfl <;> rcases hB₁ with hB₁ | rfl
      · exact hwf_c.2.2.2.2.2.2.1 A₁ hA₁ B₁ hB₁ p₁ hp₁ p₂ hp₂ heq
      · rw [hout_nil] at hp₂; cases hp₂
      · rw [hin_nil] at hp₁; cases hp₁
      · rw [hin_nil] at hp₁; cases hp₁
    · intro bid hfb; exact hwf_c.2.2.2.2.2.2.2 bid fun ⟨B, hB, hid⟩ => hfb ⟨B, by simp [SymState.pushAbs, hB], hid⟩
  have hwf_e' : HandoffEdgesWF (Ω.pushAbs A) wit.edges := fun e he => by
    obtain ⟨hs, ⟨P, hP, hp⟩, ⟨C, hC, hc, hm⟩⟩ := hwf_e e he
    exact ⟨hs, ⟨P, by simp [SymState.pushAbs, hP], hp⟩, ⟨C, by simp [SymState.pushAbs, hC], hc, hm⟩⟩
  have hfr' : ∀ aid, (Ω.pushAbs A).AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty sc.ctx) :=
    fun aid haid => hbacks_fr aid (fun ⟨B, hB, hid⟩ => haid ⟨B, by simp [SymState.pushAbs, hB], hid⟩)
      (fun he => haid ⟨A, by simp [SymState.pushAbs], he.symm⟩)
  have hio' : ∀ ℓ ∈ (Ω.pushAbs A).allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins := fun ℓ hℓ => by
    simp only [SymState.allLoans, SymState.pushAbs, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_append] at hℓ
    by_cases h_new : ℓ ∈ loansInAbs A
    · exact hloans' ℓ h_new
    · exact hio_old ℓ (by simpa only [SymState.allLoans, List.mem_append, h_new, or_false] using hℓ)
  have hwire_u' : ∀ B ∈ (Ω.pushAbs A).abs, ∀ o r τ,
      (o, r, τ) ∈ wit.ectx.innerIn B.id ++ wit.ectx.innerOut B.id ++ wit.ectx.outerPipeIn B.id ++ wit.ectx.outerPipeOut B.id →
      o ∈ env'.usedOrigins := fun B hB o r τ hm => by
    simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hused_sub o (hwu B hB o r τ hm)
    · simp [hclr.2.1, hclr.2.2.1, hclr.2.2.2.1, hclr.2.2.2.2.1] at hm
  have hret_u' : ∀ B ∈ (Ω.pushAbs A).abs, ∀ k ∈ wit.ectx.retiredWires B.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins := fun B hB k hk o r hko => by
    simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hused_sub o (hru B hB k hk o r hko)
    · rw [hclr.2.2.2.2.2] at hk; cases hk
  have hdag_repack : ([∗list] A ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U
        wit.ectx wit.edges wit.F_abs Ω env_exec := by
    iintro Hl; unfold InterpAbsDag; isplitr
    · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu, hru⟩
    · iexact Hl
  ihave Hdag0 := hdag_repack $$ HdagL
  ihave Hd1 := InterpAbsDag_congr_F_len (F_abs₁ := wit.F_abs) (F_abs₂ := F_abs')
    (fun B hB => by have hne : B.id ≠ A.id := fun he => hf ⟨B, hB, he⟩; simp [F_abs', hne]) $$ Hdag0
  ihave Hdag_fin := InterpAbsDag_pushAbs_with_ectx hwf_c' hwf_e' hcoh' hmut' hsr' hfr' hio' hwire_u' hret_u'
    (fun B hB => by
      have hne : B.id ≠ A.id := fun he => hf ⟨B, hB, he⟩
      simp only [F_abs', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact OwnAbsDagEntry_congr_back (hbacks_old B hB).symm) $$ Hd1 [HA_dag]
  · simp only [F_abs', beq_self_eq_true, ↓reduceIte]; iexact HA_dag
  irevert HshrDag; unfold InterpAbsShrDagEager; iintro ⟨%⟨hnd_shr, hmem_shr, hfr_shr⟩, HshrList⟩
  have hshr_repack : ([∗list] B ∈ Ω.abs, OwnAbsShrEntryEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt
        (wit.shrReqs B.id) B (wit.F_abs_free B.id)) ⊢@{IProp GF}
      InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs F_abs_free' Ω := by
    iintro Hl; unfold InterpAbsShrDagEager; isplitr; · ipureintro; exact ⟨hnd_shr, hmem_shr, hfr_shr⟩
    iapply (BigSepL.bigSepL_mono (Φ := fun _ B => OwnAbsShrEntryEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt
      (wit.shrReqs B.id) B (wit.F_abs_free B.id)) fun {_ B} hB => by
      have hne : B.id ≠ A.id := fun he => hf ⟨B, (List.mem_of_getElem? hB), he⟩
      simp only [F_abs_free', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact .rfl)
    iexact Hl
  ihave Hshr0 := hshr_repack $$ HshrList
  ihave Hshr_fin := InterpAbsShrDagEager_pushAbs hf $$ Hshr0 [HA_shr]
  · simp only [F_abs_free', beq_self_eq_true, ↓reduceIte]; iexact HA_shr
  have hshr_eq : (fun id => if id == A.id then ([] : List (LLBC.Loan × Qp)) else wit.shrReqs id) = wit.shrReqs := by
    funext id; cases h : id == A.id
    · rfl
    · rw [beq_iff_eq.mp h]; exact (hfr_shr A.id hf).symm
  irevert Hshr_fin; rw [hshr_eq]; iintro Hshr_fin
  imod hled_upd $$ Hled HabsLed with ⟨%ledger', %absLedger', %⟨hsn_led, hqret', hlocSide', habsSide', _hlenA, hsbA, hfAbsF', hledCompat', habsAl', hendFlat'⟩, Hled', HabsLed'⟩
  have hpin_all' : AllShrRefLoansPinned (Ω.pushAbs A) wit.Γ_symB wit.S wit.L (ledger'.entries.map (·.snap)) wit.complSyms :=
    ⟨hpin_all.1, hpin_all.2.1, fun B hB e he ℓ hlr => by
      simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact hpin_all.2.2.1 B hB e he ℓ hlr
      · exact hpin_A e he ℓ hlr,
     fun σ e hc hg => hpin_all.2.2.2.1 σ e (hc.imp_left fun h => by
       rcases h with h1 | h2 | ⟨B, hB, hb⟩
       · exact Or.inl h1
       · exact Or.inr (Or.inl h2)
       · simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
         rcases hB with hB | rfl
         · exact Or.inr (Or.inr ⟨B, hB, hb⟩)
         · exact hsbA σ hb) hg,
     hsn_led ▸ hpin_all.2.2.2.2⟩
  ihave HanonMut' := os_anonMutPayloads_congr_eval_p2 sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
    sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω (Ω.pushAbs A) env_exec env' wit.anonApp? wit.llbcAnon
    rfl hvals'.symm hio_eq (fun _ _ hev => os_evalSymVal_congr_loc_an_stat_p2 (Ω₁ := Ω) (Ω₂ := Ω.pushAbs A) rfl rfl rfl
      (fun _ _ _ _ _ hf0 hr0 => os_findLoanShr?_pushAbs_preserve hwf'.partialWF.allUniqueAbs hwf'.partialWF.uniqueLoanDefs hf0 hr0)
      hvals'.symm hev) $$ HanonMut
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt ((Ω.pushAbs A).crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => wit.statRes.inView x hx, covers := fun ℓ τ hs => wit.statRes.covers ℓ τ hs }
  obtain ⟨dynStatRes', hDyn⟩ := wit.dynStatRes.transport_congr
    (S₂ := wit.S) (L₂ := wit.L) (vals₂ := env'.vals) (Ω₂ := Ω.pushAbs A)
    (fun _ _ h _ => h) (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => by rw [hvals']; exact e.hstat)
    (fun ℓ τ₁ τ₂ h1 h2 => wit.dynStatRes.statUniq ℓ τ₁ τ₂ (by rwa [hvals'] at h1) (by rwa [hvals'] at h2))
  let wit' : CharonStateWit sc γt (Ω.pushAbs A) env' :=
    { wit with
      F_abs := F_abs'
      F_abs_free := F_abs_free'
      ledger := ledger'
      absLedger := absLedger'
      statRes := statRes'
      dynStatRes := dynStatRes' }
  imodintro; iexists wit'
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold CharonStateInterpBody; dsimp only [wit']
  isplitr; · ipureintro; exact hwf'
  isplitr; · ipureintro; exact hEnvCoh'
  isplitr; · ipureintro; exact hinj'
  isplitr; · ipureintro; exact ⟨hwire', hpin_all', huns', hsbLeaf', hqret', hlocSide', habsSide', hsymBF, hfAbsF',
    ⟨hp6.slotResWitSome, hledCompat', habsAl', hendFlat', hp6.opaqueBagCoh⟩, hExtPin hextPin⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · unfold OwnLocalSlots; dsimp only [SymState.pushAbs]; iexact Hloc
  isplitl [Han]; · unfold OwnAnonSlots; dsimp only [SymState.pushAbs]; iexact Han
  isplitl [Hpoly]; · unfold OwnAnonPolyVals; dsimp only [SymState.pushAbs]; iexact Hpoly
  isplitl [HanonMut']; · iexact HanonMut'
  isplitr; · iapply (os_boxDerefPtrCoherence_congr_loc_an (Ω₁ := Ω) (Ω₂ := Ω.pushAbs A) sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon rfl rfl); iexact Hbdp
  isplitl [Hdag_fin]; · iexact Hdag_fin
  isplitl [Hshr_fin]; · iexact Hshr_fin
  isplitl [Hbag]; · iexact Hbag
  isplitl [Hled']; · iexact Hled'
  isplitl [HabsLed']; · iexact HabsLed'
  isplitl [Hstat]; · unfold StaticShrLoanReserve.inv; dsimp only [statRes']; iexact Hstat
  isplitl [Hdyn]; · iapply hDyn; iexact Hdyn
  iframe Hcomp Hlb Hret
theorem CharonStateInterpBody_pushAbs
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec env' : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {A : RegionAbs} {fs_A : List AbsEntryFrac}
    (hf : Ω.AbsIdFresh A.id) (hpar : A.parents = []) (hno_child : ∀ C ∈ Ω.abs, A.id ∉ C.parents)
    (hcoh' : ProjSlotTyCoherent (Ω.pushAbs A)) (hmut' : MutLoanSlotTyCoherent sc.env wit.L wit.U (Ω.pushAbs A))
    (hsr' : SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ (Ω.pushAbs A).allLoans))
    (hloans' : ∀ ℓ ∈ loansInAbs A, env'.innerOrigin ℓ ∈ env'.usedOrigins)
    (hvals' : env'.vals = env_exec.vals)
    (hio_eq : ∀ ℓ ∈ Ω.allLoans, env'.innerOrigin ℓ = env_exec.innerOrigin ℓ)
    (hbacks_old : ∀ B ∈ Ω.abs, env'.backs B.id = env_exec.backs B.id)
    (hbacks_fr : ∀ aid, Ω.AbsIdFresh aid → aid ≠ A.id → env'.backs aid = fun _ => pure (SlotValMap.empty sc.ctx))
    (hio_old : ∀ ℓ ∈ Ω.allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins)
    (hused_sub : ∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.pushAbs A))
    (hEnvCoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      (Ω.pushAbs A) wit.Γ wit.Γ_symB wit.S wit.L env' wit.vals_symB wit.extShrLoans)
    (hinj' : ExtRootLoanMapInj sc.ext (Ω.pushAbs A) sc.sglob wit.L)
    (hwire' : CharonWireCoherent (Ω.pushAbs A) env'.innerOrigin wit.ectx)
    (hpin_A : ∀ e ∈ A.entries, ∀ ℓ, (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) →
      (wit.S.get? (wit.L ℓ)).isSome = true)
    (huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U (Ω.pushAbs A))
    (hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge (Ω.pushAbs A) wit.Γ wit.Γ_symB wit.vals_symB env')
    (hled_upd :
      let F_abs' := fun id => if id == A.id then fs_A else wit.F_abs id
      let F_abs_free' := fun id => if id == A.id then fs_A else wit.F_abs_free id
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (Ω.pushAbs A)
          wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt (Ω.pushAbs A)
          wit.F_loc wit.F_anon F_abs' wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym),
        ⌜ledger'.entries.map (·.snap) = wit.ledger.entries.map (·.snap) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' (some wit.callShrBag.addrPins) ∧
         wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
           (some wit.callShrBag.addrPins) ∧
         A.entries.length = fs_A.length ∧
         (∀ σ, A.containsSymB σ = true → Ω.containsSymB σ) ∧
         CallShrWandsBag.fAbsFreeCoherent (Ω.pushAbs A) F_abs' F_abs_free' wit.callShrBag ∧
         (∀ e' ∈ ledger'.entries, SymTyAppCompat sc.env e'.τ_snap (TyApp.ofPoly sc.env.hκ.toInstCtx e'.polyTy)) ∧
         AbsShrSidecarStateAligned (Ω.pushAbs A) wit.L wit.Γ wit.Γ_symB wit.S wit.absShrSide ∧
         CharonEndableFlatMutResolvable sc (Ω.pushAbs A)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let F_abs' := fun id => if id == A.id then fs_A else wit.F_abs id
    OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env' wit.edges A fs_A -∗
    OwnAbsShrEntryEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt [] A fs_A -∗
    CharonStateInterpBody sc γt γf fr Ω env_exec wit -∗
    |={⊤}=> ∃ wit' : CharonStateWit sc γt (Ω.pushAbs A) env',
      ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
        wit'.S = wit.S ∧ wit'.U = wit.U ∧ wit'.F_abs = F_abs' ∧ wit'.ectx = wit.ectx ∧
        wit'.edges = wit.edges ∧ wit'.shrReqs = wit.shrReqs ∧ wit'.extShrRetired = wit.extShrRetired ∧
        wit'.extShrLoans = wit.extShrLoans⌝ ∗
      CharonStateInterpBody sc γt γf fr (Ω.pushAbs A) env' wit' :=
  CharonStateInterpBody_pushAbs_withExtPin sc γt γf fr Ω env_exec env' wit hf hpar hno_child
    hcoh' hmut' hsr' hloans' hvals' hio_eq hbacks_old hbacks_fr hio_old hused_sub hwf' hEnvCoh'
    hinj' hwire' hpin_A huns' hsbLeaf' (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ => trivial) hled_upd
/-! ## Section 4: `CharonStateInterp{Body,}_absEndSharedLoanDrop{_withExtPin}` -/
private noncomputable def os_callShrWandsBag_dropAbsEntry
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (k : Nat) :
    CallShrWandsBag T GF Eff pc S L γt :=
  { bag with
    wands := bag.wands.map fun w =>
      { w with
        parkedIn := w.parkedIn.map fun p =>
          if !p.isCancelled && (p.aid == aid) && (k < p.idx) then { p with idx := p.idx - 1 } else p
        hinTokens := by
          have hmap : (w.parkedIn.map fun p =>
              if !p.isCancelled && (p.aid == aid) && (k < p.idx) then { p with idx := p.idx - 1 } else p).map
                (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
            rw [List.map_map]; apply List.map_congr_left; intro p _
            dsimp only [Function.comp_def]; split <;> rfl
          rw [hmap]; exact w.hinTokens } }
private theorem os_callShrWandsBag_dropAbsEntry_inv
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (k : Nat) :
    (os_callShrWandsBag_dropAbsEntry bag aid k).inv ⊣⊢@{IProp GF} bag.inv := by
  unfold CallShrWandsBag.inv os_callShrWandsBag_dropAbsEntry; dsimp only
  refine BI.sep_congr ?_ .rfl
  rw [BigSepL.bigSepL_map]
  exact ⟨BigSepL.bigSepL_mono (fun {_} {_} _ => .rfl), BigSepL.bigSepL_mono (fun {_} {_} _ => .rfl)⟩
private theorem os_callShrWandsBag_dropAbsEntry_cancelled
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (k : Nat) (ℓ_r : LLBC.Loan) :
    (os_callShrWandsBag_dropAbsEntry bag aid k).cancelledFracSym ℓ_r = bag.cancelledFracSym ℓ_r := by
  unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs os_callShrWandsBag_dropAbsEntry; dsimp only
  congr 1; induction bag.wands with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
    rw [List.map_map]; apply List.map_congr_left; intro p _
    dsimp only [Function.comp_def]; split <;> rfl
private theorem os_nodup_fst_eq {α β : Type _} :
    ∀ {xs : List (α × β)} {a b : α × β},
      (xs.map Prod.fst).Nodup → a ∈ xs → b ∈ xs → a.1 = b.1 → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, a, b, hnd, ha, hb, heq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (hnd.1 (heq ▸ List.mem_map_of_mem hb'))
    · exact False.elim (hnd.1 (heq.symm ▸ List.mem_map_of_mem ha'))
    · exact os_nodup_fst_eq hnd.2 ha' hb' heq
private theorem os_rat_list_sum_nonneg : ∀ (xs : List Rat), (∀ x ∈ xs, 0 ≤ x) → 0 ≤ xs.sum
  | [], _ => Rat.le_refl
  | x :: xs, h => by
    simp only [List.sum_cons]
    have h1 := h x (.head _); have h2 := os_rat_list_sum_nonneg xs fun z hz => h z (.tail _ hz)
    grind
private def os_splitFirst {α : Type _} (p : α → Bool) : List α → List α × List α
  | [] => ([], [])
  | x :: xs => if p x then ([], x :: xs) else let r := os_splitFirst p xs; (x :: r.1, r.2)
private theorem os_splitFirst_props {α : Type _} (p : α → Bool) :
    ∀ xs : List α,
      (os_splitFirst p xs).1 ++ (os_splitFirst p xs).2 = xs ∧
      (∀ x ∈ (os_splitFirst p xs).1, p x = false) ∧
      (∀ w post, (os_splitFirst p xs).2 = w :: post → p w = true)
  | [] => ⟨rfl, (fun _ h => by cases h), fun _ _ h => by cases h⟩
  | x :: xs => by
    have ih := os_splitFirst_props p xs
    dsimp only [os_splitFirst]
    cases hx : p x
    · refine ⟨congrArg (x :: ·) ih.1, fun y hy => ?_, ih.2.2⟩
      rcases List.mem_cons.mp hy with rfl | htl; exact hx; exact ih.2.1 y htl
    · exact ⟨rfl, (fun _ h => by cases h), fun _ _ h => by cases h; exact hx⟩
private theorem os_wandListWf_drop_base
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal}
    {pre suf : List AbsProjEntry}
    (hA : Ω.findAbs? aid = some A) (hua : Ω.AllUniqueAbs)
    (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    {relays relays' : List (CallRelayLedgerEntry T GF Eff pc S L γt)}
    (hrel_sub : ∀ r ∈ relays, r ∈ relays') :
    let Ω' := Ω.updateAbsEntries aid (pre ++ suf)
    let trP : CallParkedBorrow → CallParkedBorrow := fun p =>
      if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx - 1 } else p
    let trW : CallShrRegionWand T GF Eff pc S L γt → CallShrRegionWand T GF Eff pc S L γt := fun w =>
      { w with
        parkedIn := w.parkedIn.map trP
        hinTokens := by
          have hmap : (w.parkedIn.map trP).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
            rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def, trP]; split <;> rfl
          rw [hmap]; exact w.hinTokens }
    ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt)),
      CallShrWandsBag.WandListWf Ω ws relays →
      (∀ w ∈ ws, ∀ p ∈ w.parkedIn, p.isCancelled = true → p.ℓ_in = ℓ → ∃ r ∈ relays', r.ℓ_root = ℓ) →
      (∀ w ∈ ws, ∀ p ∈ w.retLoans, p ∉ w.retCollected → p.1 = ℓ →
        ∃ r ∈ relays', r.ℓ_root = p.1 ∧ r.q_tot = p.2) →
      CallShrWandsBag.WandListWf Ω' (ws.map trW) relays' := by
  intro Ω' trP trW ws
  have hAid := os_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  let A' : RegionAbs := { A with entries := pre ++ suf }
  have hA'_mem : A' ∈ Ω'.abs := List.mem_map.mpr ⟨A, hA_mem, by simp [A', hAid]⟩
  have htrP_c : ∀ p : CallParkedBorrow, (trP p).isCancelled = p.isCancelled := fun p => by dsimp only [trP]; split <;> rfl
  have htrP_aid : ∀ p : CallParkedBorrow, (trP p).aid = p.aid := fun p => by dsimp only [trP]; split <;> rfl
  have htrP_l : ∀ p : CallParkedBorrow, (trP p).ℓ_in = p.ℓ_in := fun p => by dsimp only [trP]; split <;> rfl
  have hmap_abs_shr : ∀ {B₀ : RegionAbs} {ℓ₀ : LLBC.Loan} {sn₀ : SymVal},
      ℓ₀ ≠ ℓ → B₀ ∈ Ω.abs → .loanShr ℓ₀ sn₀ ∈ B₀.entries →
      ∃ B' ∈ Ω'.abs, B'.id = B₀.id ∧ .loanShr ℓ₀ sn₀ ∈ B'.entries := by
    intro B₀ ℓ₀ sn₀ hne hB₀ hsn
    by_cases hba : B₀.id = aid
    · have hBA := hua.eq_of_findAbs? hA hB₀ hba; subst B₀
      rw [hes, List.mem_append, List.mem_append, List.mem_singleton] at hsn
      have hsn' : .loanShr ℓ₀ sn₀ ∈ A'.entries := by
        dsimp only [A']; rcases hsn with (h1 | hc) | h2
        · exact List.mem_append_left _ h1
        · cases hc; exact absurd rfl hne
        · exact List.mem_append_right _ h2
      exact ⟨A', hA'_mem, rfl, hsn'⟩
    · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [beq_false_of_ne hba]⟩, rfl, hsn⟩
  induction ws with
  | nil => intro _ _ _; trivial
  | cons w ws ih =>
    intro hwf hpk hrt; simp only [List.map_cons]
    refine ⟨hwf.1,
      (fun p hp w' hw' => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; exact hwf.2.1 p hp w₀ hw₀),
      (fun p hp => ⟨fun q' hq' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]; exact (hwf.2.2.1 p hp).1 q hq,
        fun w' hw' q' hq' => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]; exact (hwf.2.2.1 p hp).2 w₀ hw₀ q hq⟩),
      (fun q' hq' hnc' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hnc'; rw [htrP_aid]; exact hwf.2.2.2.1 q hq hnc'),
      (fun q' hq' hqc' => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hqc'; rw [htrP_l]
        obtain ⟨hor, haid⟩ := hwf.2.2.2.2.1 q hq hqc'
        refine ⟨?_, fun w' hw' pr hpr_ret hnc_pr hpr => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; exact haid w₀ hw₀ pr hpr_ret hnc_pr hpr⟩
        by_cases hql : q.ℓ_in = ℓ
        · obtain ⟨r, hr, hr1⟩ := hpk w (.head _) q hq hqc' hql; exact Or.inr ⟨r, hr, hr1.trans hql.symm⟩
        · rcases hor with ⟨B₀, hB₀, hid, sn₀, hsn⟩ | ⟨r, hr, hrl⟩
          · obtain ⟨B', hB', hid', hsn'⟩ := hmap_abs_shr hql hB₀ hsn; exact Or.inl ⟨B', hB', hid'.trans hid, sn₀, hsn'⟩
          · exact Or.inr ⟨r, hrel_sub r hr, hrl⟩),
      hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
      (fun p hp hnc => by
        by_cases hpl : p.1 = ℓ
        · exact Or.inr (hrt w (.head _) p hp hnc hpl)
        · rcases hwf.2.2.2.2.2.2.2.1 p hp hnc with ⟨B₀, hB₀, hid, sn₀, hsn⟩ | ⟨r, hr, hrl⟩
          · obtain ⟨B', hB', hid', hsn'⟩ := hmap_abs_shr hpl hB₀ hsn; exact Or.inl ⟨B', hB', hid'.trans hid, sn₀, hsn'⟩
          · exact Or.inr ⟨r, hrel_sub r hr, hrl⟩),
      ih hwf.2.2.2.2.2.2.2.2 (fun z hz => hpk z (.tail _ hz)) (fun z hz => hrt z (.tail _ hz))⟩
private theorem os_wandListWf_upd_drop_to_deposit
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal}
    {pre suf : List AbsProjEntry}
    (hA : Ω.findAbs? aid = some A) (hua : Ω.AllUniqueAbs)
    (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    {relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)} :
    let Ω' := Ω.updateAbsEntries aid (pre ++ suf)
    let trP : CallParkedBorrow → CallParkedBorrow := fun p =>
      if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx - 1 } else p
    let trW : CallShrRegionWand T GF Eff pc S L γt → CallShrRegionWand T GF Eff pc S L γt := fun w =>
      { w with
        parkedIn := w.parkedIn.map trP
        hinTokens := by
          have hmap : (w.parkedIn.map trP).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
            rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def, trP]; split <;> rfl
          rw [hmap]; exact w.hinTokens }
    ∀ (preW postW : List (CallShrRegionWand T GF Eff pc S L γt))
      (w : CallShrRegionWand T GF Eff pc S L γt),
      CallShrWandsBag.WandListWf Ω (preW ++ w :: postW) relays →
      (∀ u ∈ preW ++ w :: postW, ∀ p ∈ u.parkedIn, p.isCancelled = true → p.ℓ_in ≠ ℓ) →
      (∀ u ∈ preW, ∀ p ∈ u.retLoans, p ∉ u.retCollected → p.1 ≠ ℓ) →
      (ℓ, (1 : Qp)) ∈ w.retLoans → (ℓ, (1 : Qp)) ∉ w.retCollected →
      CallShrWandsBag.WandListWf Ω' (preW.map trW ++ (trW w).deposit ℓ 1 :: postW.map trW) relays := by
  intro Ω' trP trW preW postW w hwf hno_pk hpre_ne hmem_ret hnot_col
  have hAid := os_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  let A' : RegionAbs := { A with entries := pre ++ suf }
  have hA'_mem : A' ∈ Ω'.abs := List.mem_map.mpr ⟨A, hA_mem, by simp [A', hAid]⟩
  have htrP_c : ∀ p : CallParkedBorrow, (trP p).isCancelled = p.isCancelled := fun p => by dsimp only [trP]; split <;> rfl
  have htrP_aid : ∀ p : CallParkedBorrow, (trP p).aid = p.aid := fun p => by dsimp only [trP]; split <;> rfl
  have htrP_l : ∀ p : CallParkedBorrow, (trP p).ℓ_in = p.ℓ_in := fun p => by dsimp only [trP]; split <;> rfl
  have hmap_abs_shr : ∀ {B₀ : RegionAbs} {ℓ₀ : LLBC.Loan} {sn₀ : SymVal},
      ℓ₀ ≠ ℓ → B₀ ∈ Ω.abs → .loanShr ℓ₀ sn₀ ∈ B₀.entries →
      ∃ B' ∈ Ω'.abs, B'.id = B₀.id ∧ .loanShr ℓ₀ sn₀ ∈ B'.entries := by
    intro B₀ ℓ₀ sn₀ hne hB₀ hsn
    by_cases hba : B₀.id = aid
    · have hBA := hua.eq_of_findAbs? hA hB₀ hba; subst B₀
      rw [hes, List.mem_append, List.mem_append, List.mem_singleton] at hsn
      have hsn' : .loanShr ℓ₀ sn₀ ∈ A'.entries := by
        dsimp only [A']; rcases hsn with (h1 | hc) | h2
        · exact List.mem_append_left _ h1
        · cases hc; exact absurd rfl hne
        · exact List.mem_append_right _ h2
      exact ⟨A', hA'_mem, rfl, hsn'⟩
    · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [beq_false_of_ne hba]⟩, rfl, hsn⟩
  induction preW with
  | nil =>
    simp only [List.nil_append, List.map_nil] at hwf hno_pk ⊢
    have hnd_ret : (w.retLoans.map Prod.fst).Nodup := hwf.1.1
    have hnot_fst : ℓ ∉ w.retCollected.map Prod.fst := by
      intro hm; obtain ⟨c, hc, hcf⟩ := List.mem_map.mp hm
      exact hnot_col (os_nodup_fst_eq hnd_ret (hwf.2.2.2.2.2.2.1 c hc) hmem_ret hcf ▸ hc)
    have htl_wf : CallShrWandsBag.WandListWf Ω' (postW.map trW) relays :=
      os_wandListWf_drop_base hA hua hes (fun _ h => h) postW hwf.2.2.2.2.2.2.2.2
        (fun u hu q hq hqc hql => absurd hql (hno_pk u (.tail _ hu) q hq hqc))
        (fun u hu p hp _ hpl => absurd hpl.symm (hwf.2.1 (ℓ, 1) hmem_ret u hu p hp).symm)
    refine ⟨hwf.1,
      (fun p hp w' hw' => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; exact hwf.2.1 p hp w₀ hw₀),
      (fun p hp => ⟨fun q' hq' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]; exact (hwf.2.2.1 p hp).1 q hq,
        fun w' hw' q' hq' => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]; exact (hwf.2.2.1 p hp).2 w₀ hw₀ q hq⟩),
      (fun q' hq' hnc' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hnc'; rw [htrP_aid]; exact hwf.2.2.2.1 q hq hnc'),
      (fun q' hq' hqc' => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hqc'; rw [htrP_l]
        have hne_l := hno_pk w (.head _) q hq hqc'
        obtain ⟨hor, haid⟩ := hwf.2.2.2.2.1 q hq hqc'
        exact ⟨hor.imp (fun ⟨B₀, hB₀, hid, sn₀, hsn⟩ => let ⟨B', hB', hid', hsn'⟩ := hmap_abs_shr hne_l hB₀ hsn; ⟨B', hB', hid'.trans hid, sn₀, hsn'⟩) id,
          fun w' hw' pr hpr_ret hnc_pr hpr => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; exact haid w₀ hw₀ pr hpr_ret hnc_pr hpr⟩),
      by simp only [CallShrRegionWand.deposit, List.map_cons, List.nodup_cons]; exact ⟨hnot_fst, hwf.2.2.2.2.2.1⟩,
      (fun c hc => by simp only [CallShrRegionWand.deposit, List.mem_cons] at hc; rcases hc with rfl | htl; exact hmem_ret; exact hwf.2.2.2.2.2.2.1 c htl),
      (fun p hp hnc => by
        have hne_p : p ≠ (ℓ, 1) := fun h => hnc (h ▸ .head _)
        have hnc₀ : p ∉ w.retCollected := fun h => hnc (.tail _ h)
        have hpl : p.1 ≠ ℓ := fun h => hne_p (os_nodup_fst_eq hnd_ret hp hmem_ret h)
        rcases hwf.2.2.2.2.2.2.2.1 p hp hnc₀ with ⟨B₀, hB₀, hid, sn₀, hsn⟩ | ⟨r, hr, hrl⟩
        · obtain ⟨B', hB', hid', hsn'⟩ := hmap_abs_shr hpl hB₀ hsn; exact Or.inl ⟨B', hB', hid'.trans hid, sn₀, hsn'⟩
        · exact Or.inr ⟨r, hr, hrl⟩),
      htl_wf⟩
  | cons u us ih =>
    simp only [List.cons_append, List.map_cons] at hwf hno_pk hpre_ne ⊢
    have hih := ih hwf.2.2.2.2.2.2.2.2 (fun z hz => hno_pk z (.tail _ hz)) (fun z hz => hpre_ne z (.tail _ hz))
    refine ⟨hwf.1,
      (fun p hp w' hw' => by
        simp only [List.mem_append, List.mem_cons, List.mem_map] at hw'
        rcases hw' with ⟨w₀, hw₀, rfl⟩ | (rfl | ⟨w₀, hw₀, rfl⟩)
        · exact hwf.2.1 p hp w₀ (List.mem_append_left _ hw₀)
        · exact hwf.2.1 p hp w (List.mem_append_right _ (.head _))
        · exact hwf.2.1 p hp w₀ (List.mem_append_right _ (.tail _ hw₀))),
      (fun p hp => ⟨fun q' hq' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]; exact (hwf.2.2.1 p hp).1 q hq,
        fun w' hw' q' hq' => by
          simp only [List.mem_append, List.mem_cons, List.mem_map] at hw'
          rcases hw' with ⟨w₀, hw₀, rfl⟩ | (rfl | ⟨w₀, hw₀, rfl⟩)
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]
            exact (hwf.2.2.1 p hp).2 w₀ (List.mem_append_left _ hw₀) q hq
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]
            exact (hwf.2.2.1 p hp).2 w (List.mem_append_right _ (.head _)) q hq
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]
            exact (hwf.2.2.1 p hp).2 w₀ (List.mem_append_right _ (.tail _ hw₀)) q hq⟩),
      (fun q' hq' hnc' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hnc'; rw [htrP_aid]; exact hwf.2.2.2.1 q hq hnc'),
      (fun q' hq' hqc' => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hqc'; rw [htrP_l]
        have hne_l := hno_pk u (.head _) q hq hqc'
        obtain ⟨hor, haid⟩ := hwf.2.2.2.2.1 q hq hqc'
        refine ⟨hor.imp (fun ⟨B₀, hB₀, hid, sn₀, hsn⟩ => let ⟨B', hB', hid', hsn'⟩ := hmap_abs_shr hne_l hB₀ hsn; ⟨B', hB', hid'.trans hid, sn₀, hsn'⟩) id,
          fun w' hw' pr hpr_ret hnc_pr hpr => ?_⟩
        simp only [List.mem_append, List.mem_cons, List.mem_map] at hw'
        rcases hw' with ⟨w₀, hw₀, rfl⟩ | (rfl | ⟨w₀, hw₀, rfl⟩)
        · exact haid w₀ (List.mem_append_left _ hw₀) pr hpr_ret hnc_pr hpr
        · exact haid w (List.mem_append_right _ (.head _)) pr hpr_ret (fun hc => hnc_pr (.tail _ hc)) hpr
        · exact haid w₀ (List.mem_append_right _ (.tail _ hw₀)) pr hpr_ret hnc_pr hpr),
      hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
      (fun p hp hnc => by
        have hpl := hpre_ne u (.head _) p hp hnc
        rcases hwf.2.2.2.2.2.2.2.1 p hp hnc with ⟨B₀, hB₀, hid, sn₀, hsn⟩ | ⟨r, hr, hrl⟩
        · obtain ⟨B', hB', hid', hsn'⟩ := hmap_abs_shr hpl hB₀ hsn; exact Or.inl ⟨B', hB', hid'.trans hid, sn₀, hsn'⟩
        · exact Or.inr ⟨r, hr, hrl⟩),
      hih⟩
private theorem os_callShrWandsBag_dropAbsEntry_fAbsFree_relay
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt)
    {Ω : SymState} {F_abs F_abs_free : AbsId → List AbsEntryFrac}
    {aid : AbsId} {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal}
    {pre suf : List AbsProjEntry} {fs_pre fs_suf gs_pre gs_suf : List AbsEntryFrac} {f_drop : AbsEntryFrac}
    (hA : Ω.findAbs? aid = some A) (hua : Ω.AllUniqueAbs)
    (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    (hfresh : (Ω.updateAbsEntries aid (pre ++ suf)).LoanFresh ℓ)
    (hf_eq : F_abs aid = fs_pre ++ [f_drop] ++ fs_suf) (hg_eq : F_abs_free aid = gs_pre ++ [f_drop] ++ gs_suf)
    (hf_p : fs_pre.length = pre.length) (hf_s : fs_suf.length = suf.length)
    (hg_p : gs_pre.length = pre.length) (hg_s : gs_suf.length = suf.length)
    (hf : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag)
    (bag' : CallShrWandsBag T GF Eff pc S L γt)
    (hact :
      let bag₀ := os_callShrWandsBag_dropAbsEntry bag aid pre.length
      (bag.cancelledFracSym ℓ = 0 ∧
        ((bag' = bag₀ ∧ ∀ w ∈ bag.wands, ∀ p ∈ w.retLoans, p ∉ w.retCollected → p.1 ≠ ℓ) ∨
         (∃ preW w postW, bag.wands = preW ++ w :: postW ∧
           (∀ u ∈ preW, ∀ p ∈ u.retLoans, p ∉ u.retCollected → p.1 ≠ ℓ) ∧
           (ℓ, (1 : Qp)) ∈ w.retLoans ∧ (ℓ, (1 : Qp)) ∉ w.retCollected ∧
           let trP : CallParkedBorrow → CallParkedBorrow := fun p =>
             if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx - 1 } else p
           let trW : CallShrRegionWand T GF Eff pc S L γt → CallShrRegionWand T GF Eff pc S L γt := fun u =>
             { u with
               parkedIn := u.parkedIn.map trP
               hinTokens := by
                 have hmap : (u.parkedIn.map trP).map (fun p => (p.ℓ_in, p.q_in)) = u.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
                   rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def, trP]; split <;> rfl
                 rw [hmap]; exact u.hinTokens }
           bag' = { bag₀ with wands := preW.map trW ++ (trW w).deposit ℓ 1 :: postW.map trW }))) ∨
      (∃ r : CallRelayLedgerEntry T GF Eff pc S L γt,
        r.ℓ_root = ℓ ∧ optQpVal r.q_ret + bag.cancelledFracSym ℓ = r.q_tot.val ∧
        S.get? (L ℓ) = some r.pin ∧ (r.pin.isScaledHi = true → r.q_tot = 1) ∧
        bag' = { bag₀ with relays := r :: bag₀.relays })) :
    let Ω' := Ω.updateAbsEntries aid (pre ++ suf)
    let F_abs' := fun id => if id == aid then fs_pre ++ fs_suf else F_abs id
    let F_abs_free' := fun id => if id == aid then gs_pre ++ gs_suf else F_abs_free id
    CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag' := by
  intro Ω' F_abs' F_abs_free'
  let trP : CallParkedBorrow → CallParkedBorrow := fun p =>
    if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx - 1 } else p
  let trW : CallShrRegionWand T GF Eff pc S L γt → CallShrRegionWand T GF Eff pc S L γt := fun w =>
    { w with
      parkedIn := w.parkedIn.map trP
      hinTokens := by
        have hmap : (w.parkedIn.map trP).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
          rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def, trP]; split <;> rfl
        rw [hmap]; exact w.hinTokens }
  let bag₀ := os_callShrWandsBag_dropAbsEntry bag aid pre.length
  have hbag₀_wands : bag₀.wands = bag.wands.map trW := rfl
  let A' : RegionAbs := { A with entries := pre ++ suf }
  have hAid := os_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hA'_mem : A' ∈ Ω'.abs := List.mem_map.mpr ⟨A, hA_mem, by simp [A', hAid]⟩
  have hsub_abs : ∀ B' ∈ Ω'.abs, (B' ∈ Ω.abs ∧ B'.id ≠ aid) ∨ B' = A' := fun B' hB' => by
    simp only [Ω', SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨C, hC, rfl⟩
    by_cases hc : C.id = aid
    · have hCA := hua.eq_of_findAbs? hA hC hc; subst C; right; simp [A', hAid]
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]; left; exact ⟨hC, hc⟩
  have hloans_sub : ∀ ℓ₀, Ω'.containsLoan ℓ₀ → Ω.containsLoan ℓ₀ := fun ℓ₀ hl => by
    rcases hl with h1 | h2 | h3 | ⟨B', hB', hc⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · rcases hsub_abs B' hB' with ⟨hB, _⟩ | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨B', hB, hc⟩))
      · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc
        refine Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, ?_, hce⟩⟩))
        rw [hes]; exact (List.mem_append.mp he).elim (fun a => List.mem_append_left _ (List.mem_append_left _ a)) (fun b => List.mem_append_right _ b)
  have hget_shift : ∀ {α : Type _} (ys zs : List α) (mid : α) (j : Nat),
      ys.length = pre.length →
      (ys ++ zs)[j]? = (ys ++ [mid] ++ zs)[if j < pre.length then j else j + 1]? := by
    intro α ys zs mid j hy
    by_cases hlt : j < pre.length
    · simp only [hlt, ↓reduceIte, List.getElem?_append_left (hy ▸ hlt)]
      rw [List.append_assoc, List.getElem?_append_left (hy ▸ hlt)]
    · have hj : ys.length ≤ j := hy ▸ Nat.le_of_not_lt hlt
      simp only [hlt, ↓reduceIte, List.getElem?_append_right hj]
      rw [List.append_assoc, List.getElem?_append_right (by omega : ys.length ≤ j + 1)]
      cases hj' : j + 1 - ys.length with | zero => omega | succ d =>
        have hd : j - ys.length = d := by omega
        rw [hd]; rfl
  have hbag_parked_mem : ∀ w' ∈ bag'.wands, ∃ w ∈ bag.wands, w'.parkedIn = (trW w).parkedIn := by
    intro w' hw'
    rcases hact with ⟨_, ⟨rfl, _⟩ | ⟨preW, w, postW, hw_sp, _, _, _, rfl⟩⟩ | ⟨_, _, _, _, _, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; exact ⟨w, hw, rfl⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_map] at hw'
      rcases hw' with ⟨u, hu, rfl⟩ | (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨u, hw_sp ▸ List.mem_append_left _ hu, rfl⟩
      · exact ⟨w, hw_sp ▸ List.mem_append_right _ (.head _), rfl⟩
      · exact ⟨u, hw_sp ▸ List.mem_append_right _ (.tail _ hu), rfl⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; exact ⟨w, hw, rfl⟩
  have hbag_wands_map_parked : bag'.wands.map (·.parkedIn) = bag₀.wands.map (·.parkedIn) := by
    rcases hact with ⟨_, ⟨rfl, _⟩ | ⟨_, _, _, hw_sp, _, _, _, rfl⟩⟩ | ⟨_, _, _, _, _, rfl⟩
    · rfl
    · simp only [bag₀, hbag₀_wands, hw_sp, List.map_append, List.map_cons]; rfl
    · rfl
  have hbag_canc_eq : ∀ ℓ_r, bag'.cancelledFracSym ℓ_r = bag.cancelledFracSym ℓ_r := fun ℓ_r => by
    have h0 := os_callShrWandsBag_dropAbsEntry_cancelled bag aid pre.length ℓ_r
    have h1 : bag'.cancelledFracSym ℓ_r = bag₀.cancelledFracSym ℓ_r := by
      unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs
      have : ∀ (ws₁ ws₂ : List (CallShrRegionWand T GF Eff pc S L γt)),
          ws₁.map (·.parkedIn) = ws₂.map (·.parkedIn) →
          (ws₁.flatMap fun w => w.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ_r) then p.q_in.val else 0) =
            (ws₂.flatMap fun w => w.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ_r) then p.q_in.val else 0) := by
        intro ws₁ ws₂ heq; induction ws₁ generalizing ws₂ with
        | nil => cases ws₂ <;> simp at heq; rfl
        | cons a ws₁ ih => cases ws₂ with | nil => simp at heq | cons b ws₂ =>
          simp only [List.map_cons, List.cons.injEq] at heq; simp only [List.flatMap_cons, heq.1, ih ws₂ heq.2]
      exact congrArg List.sum (this _ _ hbag_wands_map_parked)
    exact h1.trans h0
  have hpark_eq : ∀ bid idx,
      (bid ≠ aid → bag'.parkedActiveFracAt bid idx = bag.parkedActiveFracAt bid idx) ∧
      (bid = aid → bag'.parkedActiveFracAt aid idx =
        bag.parkedActiveFracAt aid (if idx < pre.length then idx else idx + 1)) := by
    intro bid idx
    have hpe : ∀ b i, bag'.parkedActiveFracAt b i = bag₀.parkedActiveFracAt b i := fun b i => by
      unfold CallShrWandsBag.parkedActiveFracAt
      have : ∀ (ws₁ ws₂ : List (CallShrRegionWand T GF Eff pc S L γt)),
          ws₁.map (·.parkedIn) = ws₂.map (·.parkedIn) →
          (ws₁.flatMap fun w => w.parkedIn.map fun p => if !p.isCancelled && (p.aid == b) && (p.idx == i) then p.q_in.val else 0) =
            (ws₂.flatMap fun w => w.parkedIn.map fun p => if !p.isCancelled && (p.aid == b) && (p.idx == i) then p.q_in.val else 0) := by
        intro ws₁ ws₂ heq; induction ws₁ generalizing ws₂ with
        | nil => cases ws₂ <;> simp at heq; rfl
        | cons x ws₁ ih => cases ws₂ with | nil => simp at heq | cons y ws₂ =>
          simp only [List.map_cons, List.cons.injEq] at heq; simp only [List.flatMap_cons, heq.1, ih ws₂ heq.2]
      exact congrArg List.sum (this _ _ hbag_wands_map_parked)
    constructor <;> intro hbid
    · rw [hpe bid idx]; dsimp only [bag₀]; unfold CallShrWandsBag.parkedActiveFracAt os_callShrWandsBag_dropAbsEntry; dsimp only
      congr 1; induction bag.wands with | nil => rfl | cons w ws ih =>
        simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
        rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]
        by_cases hc : (!p.isCancelled && (p.aid == aid) && (pre.length < p.idx)) = true
        · simp only [hc, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          simp [beq_false_of_ne (hc.1.2.symm ▸ hbid.symm)]
        · simp [Bool.eq_false_iff.mpr hc]
    · subst bid; rw [hpe aid idx]; dsimp only [bag₀]; unfold CallShrWandsBag.parkedActiveFracAt os_callShrWandsBag_dropAbsEntry; dsimp only
      congr 1
      suffices ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt), (∀ w ∈ ws, w ∈ bag.wands) →
          ((ws.map trW).flatMap fun w => w.parkedIn.map fun p =>
            if !p.isCancelled && (p.aid == aid) && (p.idx == idx) then p.q_in.val else 0) =
          (ws.flatMap fun w => w.parkedIn.map fun p =>
            if !p.isCancelled && (p.aid == aid) && (p.idx == if idx < pre.length then idx else idx + 1) then p.q_in.val else 0) from
        this bag.wands (fun _ h => h)
      intro ws hws; induction ws with | nil => rfl | cons w ws ih =>
        simp only [List.map_cons, List.flatMap_cons, ih fun z hz => hws z (.tail _ hz)]; congr 1
        rw [List.map_map]; apply List.map_congr_left; intro p hp; dsimp only [Function.comp_def, trP]
        by_cases hnc : p.isCancelled = false
        · by_cases ha : p.aid = aid
          · have hne_pre : p.idx ≠ pre.length := fun heq => by
              obtain ⟨A₀, hA₀, hid₀, _, hget₀⟩ := hf.1 w (hws w (.head _)) p hp hnc
              have hA_eq₀ := hua.eq_of_findAbs? hA hA₀ (hid₀.trans ha); subst A₀
              rw [hes, heq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at hget₀
              cases hget₀
            by_cases hlt : pre.length < p.idx
            · have hcond_t : (!p.isCancelled && (p.aid == aid) && decide (pre.length < p.idx)) = true := by simp [hnc, ha, hlt]
              simp only [hcond_t, ↓reduceIte]
              by_cases hidx_lt : idx < pre.length
              · simp [hidx_lt, hnc, ha, beq_false_of_ne (by omega : p.idx - 1 ≠ idx), beq_false_of_ne (by omega : p.idx ≠ idx)]
              · have h1 : (p.idx - 1 == idx) = (p.idx == idx + 1) :=
                  Bool.eq_iff_iff.mpr ⟨fun h => beq_iff_eq.mpr (by have := beq_iff_eq.mp h; omega),
                    fun h => beq_iff_eq.mpr (by have := beq_iff_eq.mp h; omega)⟩
                simp [hidx_lt, hnc, ha, h1]
            · have hcond_f : (!p.isCancelled && (p.aid == aid) && decide (pre.length < p.idx)) = false := by simp [hnc, ha, hlt]
              simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
              by_cases hidx_lt : idx < pre.length
              · simp [hidx_lt]
              · simp [hidx_lt, beq_false_of_ne (by omega : p.idx ≠ idx + 1), beq_false_of_ne (by omega : p.idx ≠ idx)]
          · simp [hnc, beq_false_of_ne ha]
        · have hct : p.isCancelled = true := by cases c : p.isCancelled; exact absurd c hnc; rfl
          simp [hct]
  have hℓ_in : Ω.containsLoan ℓ :=
    Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨.loanShr ℓ snap, by rw [hes]; simp, by simp [AbsProjEntry.containsLoan]⟩⟩))
  have hcanc0_no_pk : bag.cancelledFracSym ℓ = 0 →
      ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, p.isCancelled = true → p.ℓ_in ≠ ℓ := by
    intro hc0 w hw p hp hpc hpl
    have hpos : 0 < bag.cancelledFracSym ℓ := by
      unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs
      have hnn_q : ∀ q : CallParkedBorrow, 0 ≤ (if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0) := fun q => by
        by_cases h : (q.isCancelled && (q.ℓ_in == ℓ)) = true
        · simp [h, Rat.le_of_lt q.q_in.2]
        · simp [h]
      have hnn_pk : ∀ ps : List CallParkedBorrow,
          0 ≤ (ps.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum := fun ps =>
        os_rat_list_sum_nonneg _ fun _ hy => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy; exact hnn_q q
      have hnn_ws : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt),
          0 ≤ (ws.flatMap fun w₀ => w₀.parkedIn.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum := fun ws =>
        os_rat_list_sum_nonneg _ fun _ hy => by
          rw [List.mem_flatMap] at hy; obtain ⟨_, _, hy'⟩ := hy; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy'; exact hnn_q q
      have hterm : (if p.isCancelled && (p.ℓ_in == ℓ) then p.q_in.val else 0) = p.q_in.val := by simp [hpc, hpl]
      have hw_le : p.q_in.val ≤ (w.parkedIn.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum := by
        rw [← hterm]
        suffices haux : ∀ ps : List CallParkedBorrow, p ∈ ps →
            (if p.isCancelled && (p.ℓ_in == ℓ) then p.q_in.val else 0) ≤
              (ps.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum from haux w.parkedIn hp
        intro ps hps; induction ps with
        | nil => cases hps
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          have _ := hnn_pk xs; have _ := hnn_q x
          rcases List.mem_cons.mp hps with rfl | htl; · grind
          · have := ih htl; grind
      have hws_le : (w.parkedIn.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum ≤
          (bag.wands.flatMap fun w₀ => w₀.parkedIn.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum := by
        suffices haux : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt), w ∈ ws →
            (w.parkedIn.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum ≤
              (ws.flatMap fun w₀ => w₀.parkedIn.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum from haux bag.wands hw
        intro ws hws; induction ws with
        | nil => cases hws
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.sum_append]
          have _ := hnn_pk x.parkedIn; have _ := hnn_ws xs
          rcases List.mem_cons.mp hws with rfl | htl; · grind
          · have := ih htl; grind
      have _ := p.q_in.2; grind
    rw [hc0] at hpos; exact absurd hpos (by decide)
  refine ⟨?_, ?_, fun B' hB' => ?_, ?_⟩
  · intro w' hw' p' hp' hnc'
    obtain ⟨w, hw, hpk_eq⟩ := hbag_parked_mem w' hw'; rw [hpk_eq] at hp'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    have hnc : p.isCancelled = false := by
      cases hc : p.isCancelled; · rfl
      · have : (trP p).isCancelled = true := by dsimp only [trP]; simp [hc]
        rw [this] at hnc'; cases hnc'
    obtain ⟨A₀, hA₀, hid₀, ty, hget⟩ := hf.1 w hw p hp hnc
    by_cases ha : p.aid = aid
    · have hA_eq := hua.eq_of_findAbs? hA hA₀ (hid₀.trans ha); subst A₀
      have hne_len : p.idx ≠ pre.length := fun heq => by
        rw [hes, heq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at hget
        cases hget
      by_cases hlt : pre.length < p.idx
      · have htr : trP p = { p with idx := p.idx - 1 } := by dsimp only [trP]; simp [hnc, ha, hlt]
        rw [htr]; refine ⟨A', hA'_mem, by simp [A', hAid, ha], ty, ?_⟩
        dsimp only [A']; rw [hget_shift pre suf (.loanShr ℓ snap) (p.idx - 1) rfl]
        have hgt : ¬ (p.idx - 1 < pre.length) := by omega
        simp only [hgt, ↓reduceIte, show p.idx - 1 + 1 = p.idx by omega]; rw [← hes]; exact hget
      · have hlt' : p.idx < pre.length := by omega
        have htr : trP p = p := by dsimp only [trP]; simp [hnc, ha, hlt]
        rw [htr]; refine ⟨A', hA'_mem, by simp [A', hAid, ha], ty, ?_⟩
        dsimp only [A']; rw [hget_shift pre suf (.loanShr ℓ snap) p.idx rfl]
        simp only [hlt', ↓reduceIte]; rw [← hes]; exact hget
    · have htr : trP p = p := by dsimp only [trP]; simp [hnc, beq_false_of_ne ha]
      rw [htr]; have hA₀_ne : A₀.id ≠ aid := hid₀.symm ▸ ha
      exact ⟨A₀, List.mem_map.mpr ⟨A₀, hA₀, by simp [beq_false_of_ne hA₀_ne]⟩, hid₀, ty, hget⟩
  · rcases hact with ⟨_, ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl⟩⟩ | ⟨_, hr_root, hr_sum, _, _, rfl⟩
    · exact ⟨hf.2.1.1, fun r hr => let ⟨hno, hsum⟩ := hf.2.1.2 r hr; ⟨fun hc => hno (hloans_sub _ hc), by rw [hbag_canc_eq]; exact hsum⟩⟩
    · exact ⟨hf.2.1.1, fun r hr => let ⟨hno, hsum⟩ := hf.2.1.2 r hr; ⟨fun hc => hno (hloans_sub _ hc), by rw [hbag_canc_eq]; exact hsum⟩⟩
    · refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hf.2.1.1⟩, fun r hr => ?_⟩
      · simp only [List.mem_map] at hm; rcases hm with ⟨r₀, hr₀, heq⟩
        have hnc0 := (hf.2.1.2 r₀ hr₀).1; rw [heq, hr_root] at hnc0; exact hnc0 hℓ_in
      · rcases List.mem_cons.mp hr with rfl | htl
        · exact ⟨by rw [hr_root]; exact hfresh, by rw [hbag_canc_eq, hr_root]; exact hr_sum⟩
        · obtain ⟨hno, hsum⟩ := hf.2.1.2 r htl; exact ⟨fun hc => hno (hloans_sub _ hc), by rw [hbag_canc_eq]; exact hsum⟩
  · rcases hsub_abs B' hB' with ⟨hB, hBne⟩ | rfl
    · obtain ⟨hnp, hl1, hl2, hloop⟩ := hf.2.2.1 B' hB
      simp only [F_abs', F_abs_free', beq_false_of_ne hBne, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hnp, hl1, hl2, fun idx e he => ?_⟩
      have h0 := hloop idx e he
      cases e with
      | borrowShr ℓ_in _ =>
        rw [(hpark_eq B'.id idx).1 hBne]
        refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, h0.2⟩
        obtain ⟨w, hw, hpk_eq⟩ := hbag_parked_mem w' hw'; rw [hpk_eq] at hp'
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
        have hnc : p.isCancelled = false := by
          cases hc : p.isCancelled; · rfl
          · have : (trP p).isCancelled = true := by dsimp only [trP]; simp [hc]
            rw [this] at hnc'; cases hnc'
        by_cases ha : p.aid = aid
        · exfalso; have htr_aid : (trP p).aid = aid := by dsimp only [trP]; split <;> exact ha
          exact hBne (htr_aid.symm.trans hid').symm
        · have htr : trP p = p := by dsimp only [trP]; simp [hnc, beq_false_of_ne ha]
          rw [htr] at hid' hidx' ⊢; exact h0.1 w hw p hp hnc hid' hidx'
      | _ => exact h0
    · obtain ⟨hnp, _, _, hloop⟩ := hf.2.2.1 A hA_mem
      simp only [A', hAid, F_abs', F_abs_free', beq_self_eq_true, ↓reduceIte]
      have hnp' : ∀ f ∈ fs_pre ++ fs_suf, f ≠ .parked := fun f hf_m => by
        apply hnp f; rw [hAid, hf_eq, List.mem_append, List.mem_append]
        exact (List.mem_append.mp hf_m).elim (fun h1 => Or.inl (Or.inl h1)) Or.inr
      refine ⟨hnp', by simp [hf_p, hf_s], by simp [hg_p, hg_s], fun idx e he => ?_⟩
      let idx₀ := if idx < pre.length then idx else idx + 1
      have hA_get : A.entries[idx₀]? = some e := by
        rw [hes, ← hget_shift pre suf (.loanShr ℓ snap) idx rfl]; exact he
      have hf_get : (F_abs' aid)[idx]? = (F_abs aid)[idx₀]? := by
        dsimp only [F_abs']; simp only [beq_self_eq_true, ↓reduceIte, hf_eq]
        exact hget_shift fs_pre fs_suf f_drop idx hf_p
      have hg_get : (F_abs_free' aid)[idx]? = (F_abs_free aid)[idx₀]? := by
        dsimp only [F_abs_free']; simp only [beq_self_eq_true, ↓reduceIte, hg_eq]
        exact hget_shift gs_pre gs_suf f_drop idx hg_p
      have h0 := hloop idx₀ e hA_get; rw [hAid] at h0
      cases e with
      | borrowShr ℓ_in _ =>
        dsimp only [F_abs', F_abs_free'] at hf_get hg_get ⊢
        simp only [beq_self_eq_true, ↓reduceIte] at hf_get hg_get ⊢
        rw [hf_get, hg_get, (hpark_eq aid idx).2 rfl]
        refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, h0.2⟩
        obtain ⟨w, hw, hpk_eq⟩ := hbag_parked_mem w' hw'; rw [hpk_eq] at hp'
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
        have hnc : p.isCancelled = false := by
          cases hc : p.isCancelled; · rfl
          · have : (trP p).isCancelled = true := by dsimp only [trP]; simp [hc]
            rw [this] at hnc'; cases hnc'
        have ha : p.aid = aid := by
          by_cases ha0 : p.aid = aid; · exact ha0
          · have htr : trP p = p := by dsimp only [trP]; simp [hnc, beq_false_of_ne ha0]
            rw [htr] at hid'; exact absurd hid' ha0
        have hp_idx : p.idx = idx₀ := by
          by_cases hlt : pre.length < p.idx
          · have htr : trP p = { p with idx := p.idx - 1 } := by dsimp only [trP]; simp [hnc, ha, hlt]
            rw [htr] at hidx'; dsimp only at hidx'; subst hidx'; dsimp only [idx₀]; split <;> omega
          · have htr : trP p = p := by dsimp only [trP]; simp [hnc, ha, hlt]
            rw [htr] at hidx'; subst hidx'
            obtain ⟨A₀', hA₀', hid₀', _, hget₀⟩ := hf.1 w hw p hp hnc
            have hA_eq₀ := hua.eq_of_findAbs? hA hA₀' (hid₀'.trans ha); subst A₀'
            have hne_p : p.idx ≠ pre.length := fun heq => by
              rw [hes, heq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at hget₀
              cases hget₀
            have hlt' : p.idx < pre.length := by omega
            dsimp only [idx₀]; simp [hlt']
        have hℓ_tr : (trP p).ℓ_in = p.ℓ_in := by dsimp only [trP]; split <;> rfl
        rw [hℓ_tr]; exact h0.1 w hw p hp hnc ha hp_idx
      | loanMut _ _ | borrowMut _ _ | loanShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
        dsimp only [F_abs', F_abs_free'] at hf_get hg_get ⊢
        simp only [beq_self_eq_true, ↓reduceIte] at hf_get hg_get ⊢
        rw [hf_get, hg_get]; exact h0
  · rcases hact with ⟨hc0, ⟨rfl, hno_ret⟩ | ⟨preW, w, postW, hw_sp, hpre_ne, hmem_ret, hnot_col, rfl⟩⟩ |
        ⟨r_new, hr_root, _, hSr, hr_sc, rfl⟩
    · exact os_wandListWf_drop_base hA hua hes (fun _ h => h) bag.wands hf.2.2.2
        (fun w hw q hq hqc hql => absurd hql (hcanc0_no_pk hc0 w hw q hq hqc))
        (fun w hw p hp hnc hpl => absurd hpl (hno_ret w hw p hp hnc))
    · exact os_wandListWf_upd_drop_to_deposit hA hua hes preW postW w
        (hw_sp ▸ hf.2.2.2) (fun u hu q hq hqc => hcanc0_no_pk hc0 u (hw_sp ▸ hu) q hq hqc) hpre_ne hmem_ret hnot_col
    · have hwl_ws : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt),
          CallShrWandsBag.WandListWf Ω ws bag.relays →
          ∀ w ∈ ws, ∀ p ∈ w.retLoans, p ∉ w.retCollected → p.1 = ℓ → r_new.ℓ_root = p.1 ∧ r_new.q_tot = p.2 := by
        intro ws; induction ws with
        | nil => intro _ _ h; cases h
        | cons u us ih =>
          intro hwf u' hu' p hp hnc hpl
          rcases List.mem_cons.mp hu' with rfl | htl
          · obtain ⟨hp2, pin', hSpin', hcr'⟩ := hwf.1.2 p hp
            rw [hpl, hSr, Option.some.injEq] at hSpin'; subst hSpin'
            exact ⟨hr_root.trans hpl.symm, (hr_sc (ShrLoanPinEntry.isScaledHi_of_isCallRetHi hcr')).trans hp2.symm⟩
          · exact ih hwf.2.2.2.2.2.2.2.2 u' htl p hp hnc hpl
      exact os_wandListWf_drop_base hA hua hes (fun _ hr => List.mem_cons_of_mem _ hr) bag.wands hf.2.2.2
        (fun _ _ _ _ _ _ => ⟨r_new, .head _, hr_root⟩)
        (fun u hu p hp hnc hpl => ⟨r_new, .head _, hwl_ws bag.wands hf.2.2.2 u hu p hp hnc hpl⟩)
private theorem os_isShrDropVal_containsLoanShr_false :
    ∀ v : SymVal, v.isShrDropVal = true → ∀ ℓ, v.containsLoanShr ℓ = false
  | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _ | .boxDerefPtr _ _, _, _
  | .bot _, _, _ | .ignored _, _, _ | .sym _ _, _, _ | .borrowShr _ _, _, _ | .borrowFake _, _, _ => by
    simp [SymVal.containsLoanShr]
  | .loanMut _ _, h, _ | .borrowMut _ _, h, _ | .loanShr _ _, h, _ | .borrowRes _ _, h, _ | .symB _ _, h, _ => by
    simp [SymVal.isShrDropVal] at h
  | .box inner, h, ℓ => by
    simpa [SymVal.containsLoanShr] using
      os_isShrDropVal_containsLoanShr_false inner (by simpa [SymVal.isShrDropVal] using h) ℓ
  | .tuple fs, h, ℓ | .variant _ _ _ fs, h, ℓ | .array _ fs, h, ℓ | .slice _ fs, h, ℓ => by
    simp only [SymVal.isShrDropVal, List.all_eq_true, List.mem_attach, true_implies] at h
    simp only [SymVal.containsLoanShr, List.any_eq_false]
    intro ⟨f, hf⟩ _; simp [os_isShrDropVal_containsLoanShr_false f (h ⟨f, hf⟩) ℓ]

private theorem os_extract?_not_loanShr_of_not_contains {C : SymValCtx} {root snap : SymVal} {ℓ : LLBC.Loan}
    (hno : root.containsLoanShr ℓ = false) (hex : C.extract? root = some (.loanShr ℓ snap)) : False := by
  have hplug := SymValCtx.extract?_eq_some_iff.mp hex; subst hplug; clear hex
  induction C with
  | hole => simp [SymValCtx.plug, SymVal.containsLoanShr] at hno
  | box _ ih | borrowMut _ _ ih => simp only [SymValCtx.plug, SymVal.containsLoanShr] at hno; exact ih hno
  | loanShr _ _ ih => simp only [SymValCtx.plug, SymVal.containsLoanShr, Bool.or_eq_false_iff] at hno; exact ih hno.2
  | tuple _ C _ ih | variant _ _ _ _ C _ ih | array _ _ C _ ih | slice _ _ C _ ih =>
    simp only [SymValCtx.plug] at hno; rw [SymVal.containsLoanShr] at hno
    exact ih (osib_containsLoanShr_list_false hno (C.plug (.loanShr ℓ snap)) (by simp))

private theorem os_extract?_loanShr_containsBorrowShrRes_p2 (ℓ_drop : LLBC.Loan) :
    ∀ (C : SymValCtx) (v : SymVal) {ℓ' : LLBC.Loan} {snap : SymVal},
      C.extract? v = some (.loanShr ℓ' snap) →
      snap.containsBorrowShrRes ℓ_drop = true →
      v.containsBorrowShrRes ℓ_drop = true
  | .hole, v, _, _, h, hs => by
    simp only [SymValCtx.extract?_hole, Option.some.injEq] at h; subst h
    simpa [SymVal.containsBorrowShrRes] using hs
  | .box C, v, _, _, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    simpa [SymVal.containsBorrowShrRes] using os_extract?_loanShr_containsBorrowShrRes_p2 ℓ_drop C _ h hs
  | .borrowMut _ C, v, _, _, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simpa [SymVal.containsBorrowShrRes] using os_extract?_loanShr_containsBorrowShrRes_p2 ℓ_drop C _ h hs
  | .loanShr _ C, v, _, _, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simpa [SymVal.containsBorrowShrRes] using os_extract?_loanShr_containsBorrowShrRes_p2 ℓ_drop C _ h hs
  | .tuple _ C _, v, _, _, h, hs => by
    cases v <;> simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h <;> try contradiction
    rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, os_extract?_loanShr_containsBorrowShrRes_p2 ℓ_drop C mid hm hs⟩
  | .variant _ _ _ _ C _, v, _, _, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, os_extract?_loanShr_containsBorrowShrRes_p2 ℓ_drop C mid hm hs⟩
  | .array _ _ C _, v, _, _, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, os_extract?_loanShr_containsBorrowShrRes_p2 ℓ_drop C mid hm hs⟩
  | .slice _ _ C _, v, _, _, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, os_extract?_loanShr_containsBorrowShrRes_p2 ℓ_drop C mid hm hs⟩

private theorem os_readTarget_loanShr_containsBorrowShrRes_p2 {Ω : SymState} {t : SymReadTarget}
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
      exact Or.inl ⟨x, _, hx, os_extract?_loanShr_containsBorrowShrRes_p2 ℓ_drop C _ hr hs⟩
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      exact Or.inr (Or.inl ⟨u, _, hu, os_extract?_loanShr_containsBorrowShrRes_p2 ℓ_drop C _ hr hs⟩)
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
    have hc := os_extract?_loanShr_containsBorrowShrRes_p2 ℓ_drop C v hex hs
    refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
    cases e with
    | borrowMut _ _ | loanShr _ _ =>
      simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
      simpa [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes] using hc
    | _ => simp [AbsProjEntry.val?] at hv
  | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht

/-- `{extPin}` obligation for `absEndSharedLoanDrop`, exposing the 2-way `((ℓ, wit.L ℓ, q_tot, pin) ∈ extRet' ∨ pin.isCallRetHi = true)` postcondition. -/
abbrev AbsEndShrDropExtPin (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (aid : AbsId) (ℓ : LLBC.Loan) (pre suf : List AbsProjEntry) (extPin : CharonExtPinHook T GF sc) : Prop :=
  ∀ (fs_pre fs_suf : List AbsEntryFrac) (f_drop : AbsEntryFrac)
      (extShrRetired' : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)),
    let Ω' := Ω.updateAbsEntries aid (pre ++ suf)
    let F_abs' := fun id => if id == aid then fs_pre ++ fs_suf else wit.F_abs id
    StateWF krate sc.opaqueAdts sc.ext Ω →
    CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag →
    wit.F_abs aid = fs_pre ++ [f_drop] ++ fs_suf → fs_pre.length = pre.length → fs_suf.length = suf.length →
    (∀ r ∈ wit.extShrRetired, r ∈ extShrRetired') →
    (∀ r ∈ extShrRetired', r ∈ wit.extShrRetired ∨ wit.S.get? r.2.1 = some r.2.2.2) →
    (∃ (q_tot : Qp) (pin : ShrLoanPinEntry T GF Eff pc),
      wit.S.get? (wit.L ℓ) = some pin ∧ (pin.isScaledHi = true → q_tot = 1) ∧
      ((ℓ, wit.L ℓ, q_tot, pin) ∈ extShrRetired' ∨ pin.isCallRetHi = true)) →
    extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
    extPin Ω' wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx F_abs' wit.shrReqs extShrRetired'

/-- Ledger & self-token reconciliation callback for `absEndSharedLoanDrop`. -/
noncomputable abbrev AbsEndShrDropReconcile (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (aid : AbsId) (ℓ : LLBC.Loan) (snap : SymVal) (pre suf : List AbsProjEntry) :=
  ∀ (fs_pre fs_suf : List AbsEntryFrac) (f_drop : AbsEntryFrac)
      (e_drop : AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω
        wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym)
      (rem : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω
        wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym)),
    let Ω' := Ω.updateAbsEntries aid (pre ++ suf)
    let F_abs' := fun id => if id == aid then fs_pre ++ fs_suf else wit.F_abs id
    StateWF krate sc.opaqueAdts sc.ext Ω →
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
    AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms →
    wit.F_abs aid = fs_pre ++ [f_drop] ++ fs_suf → fs_pre.length = pre.length → fs_suf.length = suf.length →
    e_drop.ℓ_root = ℓ → (rem.map AbsShrLoanLedgerEntry.ℓ_root).Nodup → (∀ e' ∈ rem, e'.ℓ_root ≠ ℓ) →
    (∀ ℓ', ℓ' ≠ ℓ → AbsHostedLoanShr Ω' ℓ' → ∃ e' ∈ rem, e'.ℓ_root = ℓ') →
    e_drop.retTok -∗ InterpAbsEntryF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (.loanShr ℓ snap) f_drop -∗
    ([∗list] x ∈ rem, x.retTok) -∗ wit.ledger.inv -∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
    ([∗list] r ∈ wit.extShrRetired, CharonExtRetEntryProp wit.callShrBag.relays r) -∗
    |={⊤}=> ∃ (complSyms' : List SymId) (q_self : Option Qp)
      (extRet_mid : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc))
      (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' complSyms')
      (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.shrReqs complSyms' wit.callShrBag.cancelledFracSym),
      ⌜(∀ σ ∈ complSyms', σ ∈ wit.complSyms) ∧ optQpVal q_self + wit.callShrBag.cancelledFracSym ℓ = e_drop.q_tot.val ∧
       (∀ r ∈ wit.extShrRetired, r ∈ extRet_mid) ∧ (∀ r ∈ extRet_mid, r ∈ wit.extShrRetired ∨ wit.S.get? r.2.1 = some r.2.2.2) ∧
       (∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
       (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧ wit.localShrSide.Covers ledger' ∧
       (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
         e'.aid = e.aid ∧ e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
       (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
      (match q_self with | some q => e_drop.pin.tokOf γt q e_drop.ℓ_phys | none => iprop(emp)) ∗
      ledger'.inv ∗ absLedger'.inv ∗ ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt complSyms' ∗
      ([∗list] r ∈ extRet_mid, CharonExtRetEntryProp wit.callShrBag.relays r)

/-- Drop a dead `.loanShr ℓ snap` entry from `A.entries = pre ++ [.loanShr ℓ snap] ++ suf`
    (`StateRelStepRel.absEndSharedLoanDrop`) across 20-conjunct Phase-2 `CharonStateInterpBody`
    (`{extPin}`-preserving, routing `e_drop.retTok` + released self-fraction 3-ways into
    `extShrRetired'` / `CallShrWandsBag.depositAt` / `CallRelayLedgerEntry`). -/
theorem CharonStateInterpBody_absEndSharedLoanDrop_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {aid : AbsId} {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal} {pre suf : List AbsProjEntry}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (hdrop : snap.isShrDropVal = true)
    (hfresh : (Ω.updateAbsEntries aid (pre ++ suf)).LoanFresh ℓ)
    (hnoSymB : ∀ σ e, Ω.containsSymB σ → wit.Γ_symB.get? σ = some e →
      e.valSym.containsBorrowShrRes ℓ = false ∧ e.inner.containsBorrowShrRes ℓ = false)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.updateAbsEntries aid (pre ++ suf)))
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : AbsEndShrDropExtPin sc γt Ω env_exec wit aid ℓ pre suf extPin)
    (hreconcile : AbsEndShrDropReconcile sc γt Ω env_exec wit aid ℓ snap pre suf) :
    let Ω' := Ω.updateAbsEntries aid (pre ++ suf)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗
    |={⊤}=> ∃ wit' : CharonStateWit sc γt Ω' env_exec,
      CharonStateInterpBody sc γt γf fr Ω' env_exec wit' extPin := by
  intro Ω'
  iintro Hbody
  icases os_charonStateInterpBody_unpack sc γt γf fr Ω env_exec wit extPin $$ Hbody with
    ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBF, hfAbsF, hp6, hextPin⟩,
     #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  irevert Hret; unfold CharonExtRetInv; iintro ⟨Hret_list, Hsp_wire, Hop_bag⟩
  have hAid := os_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hhost : AbsHostedLoanShr Ω ℓ := ⟨A, hA_mem, snap, by rw [hes]; simp⟩
  icases wit.absLedger.split_at_hosted hhost $$ HabsLed with
    ⟨%e_drop, %absRem, %⟨he_drop_root, hrem_nd, hrem_ne, hrem_cov⟩, He_drop_tok, Hrem_tok⟩
  have hlen_f : (wit.F_abs A.id).length = A.entries.length := (hfAbsF.2.2.1 A hA_mem).2.1
  have hlen_g : (wit.F_abs_free A.id).length = A.entries.length := (hfAbsF.2.2.1 A hA_mem).2.2.1
  have hn_lt : pre.length < A.entries.length := by rw [hes]; simp
  let fs_pre := (wit.F_abs aid).take pre.length
  let f_drop := (wit.F_abs aid)[pre.length]'(by rw [← hAid, hlen_f]; exact hn_lt)
  let fs_suf := (wit.F_abs aid).drop (pre.length + 1)
  have hlp_f : fs_pre.length = pre.length := by simp [fs_pre]; rw [← hAid, hlen_f]; omega
  have hfs_eq : wit.F_abs aid = fs_pre ++ [f_drop] ++ fs_suf := by
    have h1 := (List.take_append_drop pre.length (wit.F_abs aid)).symm
    have h2 := List.drop_eq_getElem_cons (i := pre.length) (l := wit.F_abs aid) (by rw [← hAid, hlen_f]; exact hn_lt)
    rw [h1, h2]; simp [fs_pre, f_drop, fs_suf]
  have hls_f : fs_suf.length = suf.length := by
    have h1 := congrArg List.length hfs_eq; have h2 := congrArg List.length hes
    rw [← hAid, hlen_f] at h1; simp at h1 h2; omega
  let gs_pre := (wit.F_abs_free aid).take pre.length
  let g_drop := (wit.F_abs_free aid)[pre.length]'(by rw [← hAid, hlen_g]; exact hn_lt)
  let gs_suf := (wit.F_abs_free aid).drop (pre.length + 1)
  have hlp_g : gs_pre.length = pre.length := by simp [gs_pre]; rw [← hAid, hlen_g]; omega
  have hgs_eq : wit.F_abs_free aid = gs_pre ++ [g_drop] ++ gs_suf := by
    have h1 := (List.take_append_drop pre.length (wit.F_abs_free aid)).symm
    have h2 := List.drop_eq_getElem_cons (i := pre.length) (l := wit.F_abs_free aid) (by rw [← hAid, hlen_g]; exact hn_lt)
    rw [h1, h2]; simp [gs_pre, g_drop, gs_suf]
  have hls_g : gs_suf.length = suf.length := by
    have h1 := congrArg List.length hgs_eq; have h2 := congrArg List.length hes
    rw [← hAid, hlen_g] at h1; simp at h1 h2; omega
  have hfg_drop : g_drop = f_drop := by
    have hget_A : A.entries[pre.length]? = some (.loanShr ℓ snap) := by
      rw [hes, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.singleton_append, List.getElem?_cons_zero]
    have h0 := (hfAbsF.2.2.1 A hA_mem).2.2.2 pre.length (.loanShr ℓ snap) hget_A
    dsimp only at h0; rw [hAid] at h0
    rw [List.getElem?_eq_getElem (by rw [← hAid, hlen_g]; exact hn_lt),
        List.getElem?_eq_getElem (by rw [← hAid, hlen_f]; exact hn_lt), Option.some.injEq] at h0
    exact h0
  let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == aid then fs_pre ++ fs_suf else wit.F_abs id
  let F_abs_free' : AbsId → List AbsEntryFrac := fun id => if id == aid then gs_pre ++ gs_suf else wit.F_abs_free id
  let A' : RegionAbs := { A with entries := pre ++ suf }
  have hupd_eq : Ω' = Ω.updateAbs aid (fun _ => A') := by
    dsimp only [Ω', SymState.updateAbsEntries, SymState.updateAbs]; congr 1
    refine List.map_congr_left fun B hB => ?_
    by_cases hid : B.id = aid
    · have hBA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB hid; simp [hBA, A']
    · simp [beq_false_of_ne hid]
  have hA'_mem : A' ∈ Ω'.abs := by
    rw [hupd_eq]; exact List.mem_map.mpr ⟨A, hA_mem, by simp [hAid, A']⟩
  obtain ⟨pre_a, suf_a, hsp_a⟩ := List.append_of_mem hA_mem
  have hne_pre_suf : ∀ B ∈ pre_a ++ suf_a, B.id ≠ aid := fun B hB hid => by
    have hcnt : (pre_a ++ A :: suf_a).countP (fun X => X.id == aid) ≤ 1 := hsp_a ▸ huniq
    rw [List.countP_append, List.countP_cons, beq_iff_eq.mpr hAid] at hcnt
    have hc_ps : (pre_a ++ suf_a).countP (fun X => X.id == aid) = 0 := by
      rw [List.countP_append]; simp only [↓reduceIte] at hcnt; omega
    have hpos := (List.countP_pos_iff (p := fun X : RegionAbs => X.id == aid)).mpr ⟨B, hB, beq_iff_eq.mpr hid⟩
    omega
  have hupd_abs : Ω'.abs = pre_a ++ A' :: suf_a := by
    rw [hupd_eq]; dsimp only [SymState.updateAbs]; rw [hsp_a, List.map_append, List.map_cons]
    have hm1 : pre_a.map (fun B => if B.id == aid then A' else B) = pre_a :=
      (List.map_congr_left (fun B hB => by simp [beq_false_of_ne (hne_pre_suf B (List.mem_append_left _ hB))])).trans
        (List.map_id pre_a)
    have hm2 : suf_a.map (fun B => if B.id == aid then A' else B) = suf_a :=
      (List.map_congr_left (fun B hB => by simp [beq_false_of_ne (hne_pre_suf B (List.mem_append_right _ hB))])).trans
        (List.map_id suf_a)
    rw [hm1, hm2, hAid, beq_self_eq_true]; rfl
  irevert HshrDag; unfold InterpAbsShrDagEager; iintro ⟨%⟨hnd_shr, _, _⟩, HshrList⟩
  irevert HshrList; rw [hsp_a]; iintro HshrList
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ HshrList with ⟨Hshr_pre, Hshr_cons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hshr_cons with ⟨HA_shr, Hshr_suf⟩
  irevert HA_shr; rw [hAid]; iintro HA_shr
  icases (OwnAbsShrEntryEager.extract_loanShr_split sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt
      (wit.shrReqs aid) A (wit.F_abs_free aid) hes hgs_eq hlp_g.symm) $$ HA_shr with ⟨Hdrop_f, HA'_shr⟩
  irevert Hdrop_f; rw [hfg_drop]; iintro Hdrop_f
  have hΓ_free_eq : ∀ σ, wit.Γ_symB_free.get? σ = wit.Γ_symB.get? σ := fun σ =>
    (hsymBF.2.2 σ).1 fun s hs => by rw [hsymBF.1] at hs; cases hs
  ihave Hdrop :=
    (InterpAbsEntryF_congr_ctx sc.env γt f_drop (fun _ _ => rfl) (fun _ _ => rfl)
      (fun σ _ => hΓ_free_eq σ) (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
      (fun _ _ => rfl)).1 $$ Hdrop_f
  have hsub_abs : ∀ B ∈ Ω'.abs, B ∈ Ω.abs ∨ (B = A' ∧ A ∈ Ω.abs) := fun B hB => by
    rw [hupd_eq] at hB; simp only [SymState.updateAbs, List.mem_map] at hB
    rcases hB with ⟨C, hC, rfl⟩; by_cases hid : C.id = aid
    · simp [hid, hA_mem, A']
    · simp [beq_false_of_ne hid, hC]
  have hsub_ent : ∀ e ∈ A'.entries, e ∈ A.entries := fun e he => by
    dsimp only [A'] at he; rw [hes]
    exact (List.mem_append.mp he).elim (fun h1 => List.mem_append_left _ (List.mem_append_left _ h1)) (fun h2 => List.mem_append_right _ h2)
  have hcov' : ∀ ℓ', ℓ' ≠ ℓ → AbsHostedLoanShr Ω' ℓ' → ∃ e' ∈ absRem, e'.ℓ_root = ℓ' := fun ℓ' hne ⟨B, hB, sn, hs⟩ => by
    apply hrem_cov ℓ' hne
    rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
    · exact ⟨B, hB0, sn, hs⟩
    · exact ⟨A, hA0, sn, hsub_ent _ hs⟩
  imod (hreconcile fs_pre fs_suf f_drop e_drop absRem hwf hcoh hpin_all hfs_eq hlp_f hls_f
      he_drop_root hrem_nd hrem_ne hcov') $$
      He_drop_tok Hdrop Hrem_tok Hled Hcomp Hret_list with
    ⟨%complSyms', %q_self, %extRet_mid, %ledger', %absLedger',
     %⟨hcomp_sub, hq_self_tot, hret_sub0, hret_pin0, hsn_led, hqret', hlocSide', habs_cov, hled_compat⟩,
     Hself_tok, Hled', HabsLed', Hcomp', Hret_mid⟩
  have hsb_sub : ∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ := fun σ hc => by
    rcases hc with h1 | h2 | ⟨B, hB, ha⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact Or.inr (Or.inr ⟨B, hB0, ha⟩)
      obtain ⟨e, he, hce⟩ := List.any_eq_true.mp ha
      exact Or.inr (Or.inr ⟨A, hA0, List.any_eq_true.mpr ⟨e, hsub_ent e he, hce⟩⟩)
  have hsyms_sub : ∀ s ∈ Ω'.allSyms, s ∈ Ω.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs ⊢
    rcases hs with h1 | h2 | ⟨B, hB, ha⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact Or.inr (Or.inr ⟨B, hB0, ha⟩)
      obtain ⟨e, he, hce⟩ := List.any_eq_true.mp ha
      exact Or.inr (Or.inr ⟨A, hA0, List.any_eq_true.mpr ⟨e, hsub_ent e he, hce⟩⟩)
  have habs_sub : ∀ B ∈ Ω'.abs, ∀ e ∈ B.entries, ∃ B₀ ∈ Ω.abs, e ∈ B₀.entries := fun B hB e he => by
    rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact ⟨B, hB0, he⟩; exact ⟨A, hA0, hsub_ent e he⟩
  have habs_shr : ∀ ℓ' aid₀ idx₀ C₀ sn₀, ℓ' ≠ ℓ →
      findLoanShr? Ω ℓ' = some (.absHole aid₀ idx₀ C₀) →
      (SymReadTarget.absHole aid₀ idx₀ C₀).read? Ω = some (.loanShr ℓ' sn₀) →
      ∃ t', findLoanShr? Ω' ℓ' = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω' = some (.loanShr ℓ' sn₀) := fun ℓ' aid₀ idx₀ C₀ sn₀ hne hf0 hr0 => by
    refine os_findLoanShr?_abs_preserve (Ω₁ := Ω) (Ω₂ := Ω') rfl rfl hwf'.partialWF.allUniqueAbs hwf'.partialWF.uniqueLoanDefs hf0 ?_
    simp only [SymReadTarget.read?] at hr0
    cases hfa : Ω.findAbs? aid₀ <;> simp only [hfa] at hr0 <;> try contradiction
    rename_i A₀; cases hent : A₀.entries[idx₀]? <;> simp only [hent] at hr0 <;> try contradiction
    rename_i e₀; simp only [Option.bind_eq_some_iff] at hr0; rcases hr0 with ⟨v₀, hv₀, hex₀⟩
    have hA₀_mem := List.mem_of_find?_eq_some hfa
    by_cases ha : A₀.id = aid
    · have hA_eq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hA₀_mem ha; subst A₀
      have hne_len : idx₀ ≠ pre.length := fun heq => by
        subst heq
        have he_eq : e₀ = .loanShr ℓ snap := by
          rw [hes, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at hent
          cases hent; rfl
        subst he_eq; simp only [AbsProjEntry.val?, Option.some.injEq] at hv₀; subst hv₀
        cases C₀ with
        | hole => simp only [SymValCtx.extract?_hole, Option.some.injEq, SymVal.loanShr.injEq] at hex₀; exact hne hex₀.1.symm
        | loanShr _ C' =>
          simp only [SymValCtx.extract?] at hex₀; split at hex₀ <;> try contradiction
          exact os_extract?_not_loanShr_of_not_contains (os_isShrDropVal_containsLoanShr_false snap hdrop ℓ') hex₀
        | _ => simp [SymValCtx.extract?] at hex₀
      by_cases hlt : idx₀ < pre.length
      · refine ⟨A', hA'_mem, idx₀, C₀, ?_⟩
        dsimp only [A']; rw [List.getElem?_append_left hlt]
        have he_pre : pre[idx₀]? = some e₀ := by
          rw [hes, List.getElem?_append_left (by simp; omega), List.getElem?_append_left hlt] at hent; exact hent
        rw [he_pre]; simp [hv₀, hex₀]
      · refine ⟨A', hA'_mem, idx₀ - 1, C₀, ?_⟩
        dsimp only [A']; rw [List.getElem?_append_right (by omega)]
        have he_suf : suf[idx₀ - 1 - pre.length]? = some e₀ := by
          rw [hes, List.append_assoc, List.getElem?_append_right (by omega), List.singleton_append] at hent
          cases hd : idx₀ - pre.length with
          | zero => omega
          | succ d => rw [hd] at hent; simp only [List.getElem?_cons_succ] at hent; simpa [show idx₀ - 1 - pre.length = d by omega] using hent
        rw [he_suf]; simp [hv₀, hex₀]
    · refine ⟨A₀, ?_, idx₀, C₀, ?_⟩
      · simp only [Ω', SymState.updateAbsEntries, List.mem_map]; exact ⟨A₀, hA₀_mem, by simp [beq_false_of_ne ha]⟩
      · rw [hent]; simp [hv₀, hex₀]
  have hcoh' := os_symEnvCoherence_congr_p2_ne (Ω₁ := Ω) (Ω₂ := Ω') (env₁ := env_exec) (env₂ := env_exec)
    ℓ rfl rfl rfl hnoBor hsb_sub habs_sub hnoSymB habs_shr rfl hcoh
  have hsbLeaf' := os_symBLeafCoherent_congr_merge (Ω₁ := Ω) (Ω₂ := Ω') (env₁ := env_exec) (env₂ := env_exec)
    rfl hsyms_sub hsb_sub hsbLeaf
  have hbm_iff : ∀ ℓ₀ v₀, AbsProjEntry.borrowMut ℓ₀ v₀ ∈ A'.entries ↔ AbsProjEntry.borrowMut ℓ₀ v₀ ∈ A.entries :=
    fun ℓ₀ v₀ => ⟨fun h => hsub_ent _ h, fun h => by
      rw [hes] at h; exact (List.mem_append.mp h).elim
        (fun h1 => (List.mem_append.mp h1).elim (fun a => List.mem_append_left _ a) (fun b => by simp at b))
        (fun h2 => List.mem_append_right _ h2)⟩
  have hlm_iff : ∀ ℓ₀ ty₀, AbsProjEntry.loanMut ℓ₀ ty₀ ∈ A'.entries ↔ AbsProjEntry.loanMut ℓ₀ ty₀ ∈ A.entries :=
    fun ℓ₀ ty₀ => ⟨fun h => hsub_ent _ h, fun h => by
      rw [hes] at h; exact (List.mem_append.mp h).elim
        (fun h1 => (List.mem_append.mp h1).elim (fun a => List.mem_append_left _ a) (fun b => by simp at b))
        (fun h2 => List.mem_append_right _ h2)⟩
  have hwire' : CharonWireCoherent Ω' env_exec.innerOrigin wit.ectx := by
    refine ⟨fun C hC x hx => ?_, fun C hC o r τ hm => ?_, fun P hP o r τ hm => ?_,
      fun A₁ hA₁ ℓ₁ ty₁ he₁ A₂ hA₂ ℓ₂ ty₂ he₂ heq => ?_,
      fun B hB hcB ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hneℓ => ?_,
      fun Ao hAo ℓ₀ ty_in he htb r τ hne hcr hgb ⟨P₀, hP₀, hp0, hr0⟩ => ?_,
      fun P hP hcP ℓ₀ v₀ ty₀ he hpt htb r τ hne hcr hgb ⟨C₀, hC₀, hp0, hr0⟩ => ?_⟩
    · have ⟨C₀, hC₀, hCid, hCpar⟩ : ∃ C₀ ∈ Ω.abs, C₀.id = C.id ∧ C₀.parents = C.parents := by
        rcases hsub_abs C hC with hC0 | ⟨rfl, hA0⟩; exact ⟨C, hC0, rfl, rfl⟩; exact ⟨A, hA0, rfl, rfl⟩
      rw [← hCid] at hx; obtain ⟨P, hP, hp1, hp2⟩ := hwire.outerPipeIn_backed C₀ hC₀ x hx
      by_cases hp_id : P.id = aid
      · have hPA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hP hp_id; subst P
        exact ⟨A', hA'_mem, hCpar ▸ hp1, hp2⟩
      · exact ⟨P, List.mem_map.mpr ⟨P, hP, by simp [beq_false_of_ne hp_id]⟩, hCpar ▸ hp1, hp2⟩
    · have ⟨C₀, hC₀, hCid, hCreg, hCpar, hCcan, hCent⟩ : ∃ C₀ ∈ Ω.abs, C₀.id = C.id ∧ C₀.regions = C.regions ∧ C₀.parents = C.parents ∧ C₀.canEnd = C.canEnd ∧ ∀ e ∈ C.entries, e ∈ C₀.entries := by
        rcases hsub_abs C hC with hC0 | ⟨rfl, hA0⟩; exact ⟨C, hC0, rfl, rfl, rfl, rfl, fun _ h => h⟩
        exact ⟨A, hA0, rfl, rfl, rfl, rfl, fun e he => hsub_ent e he⟩
      rw [← hCid] at hm; obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerIn_backed C₀ hC₀ o r τ hm
      refine ⟨hCreg ▸ hr1, hr2, ?_⟩
      rcases hdisj with ⟨P, hP, hp1, ℓ₁, v₁, ty₁, he_p, rest⟩ | ⟨M, hM, hmpar, hcM⟩
      · left; by_cases hp_id : P.id = aid
        · have hPA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hP hp_id; subst P
          exact ⟨A', hA'_mem, hCpar ▸ hp1, ℓ₁, v₁, ty₁, (hbm_iff ℓ₁ v₁).mpr he_p, rest⟩
        · exact ⟨P, List.mem_map.mpr ⟨P, hP, by simp [beq_false_of_ne hp_id]⟩, hCpar ▸ hp1, ℓ₁, v₁, ty₁, he_p, rest⟩
      · right; by_cases hm_id : M.id = aid
        · have hMA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hM hm_id; subst M
          exact ⟨A', hA'_mem, hCpar ▸ hmpar, hcM⟩
        · exact ⟨M, List.mem_map.mpr ⟨M, hM, by simp [beq_false_of_ne hm_id]⟩, hCpar ▸ hmpar, hcM⟩
    · have ⟨P₀, hP₀, hPid, hPreg, hPpar⟩ : ∃ P₀ ∈ Ω.abs, P₀.id = P.id ∧ P₀.regions = P.regions ∧ P₀.parents = P.parents := by
        rcases hsub_abs P hP with hP0 | ⟨rfl, hA0⟩; exact ⟨P, hP0, rfl, rfl, rfl⟩; exact ⟨A, hA0, rfl, rfl, rfl⟩
      rw [← hPid] at hm; obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerOut_backed P₀ hP₀ o r τ hm
      refine ⟨hPreg ▸ hr1, hr2, ?_⟩
      rcases hdisj with ⟨Al, hAl, hpa, ℓ₁, ty₁, hm_al, rest⟩ | ⟨M, hM, hmpar, hcM⟩
      · left; by_cases ha_id : Al.id = aid
        · have hAlA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hAl ha_id; subst Al
          exact ⟨A', hA'_mem, hPpar ▸ hpa, ℓ₁, ty₁, (hlm_iff ℓ₁ ty₁).mpr hm_al, rest⟩
        · exact ⟨Al, List.mem_map.mpr ⟨Al, hAl, by simp [beq_false_of_ne ha_id]⟩, hPpar ▸ hpa, ℓ₁, ty₁, hm_al, rest⟩
      · right; by_cases hm_id : M.id = aid
        · have hMA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hM hm_id; subst M
          exact ⟨A', hA'_mem, hPpar ▸ hmpar, hcM⟩
        · exact ⟨M, List.mem_map.mpr ⟨M, hM, by simp [beq_false_of_ne hm_id]⟩, hPpar ▸ hmpar, hcM⟩
    · obtain ⟨A₁₀, hA₁₀, he₁₀⟩ := habs_sub A₁ hA₁ (.loanMut ℓ₁ ty₁) he₁
      obtain ⟨A₂₀, hA₂₀, he₂₀⟩ := habs_sub A₂ hA₂ (.loanMut ℓ₂ ty₂) he₂
      exact hwire.loanMut_origin_ty_compat A₁₀ hA₁₀ ℓ₁ ty₁ he₁₀ A₂₀ hA₂₀ ℓ₂ ty₂ he₂₀ heq
    · rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
      · exact hwire.borrowMut_origin_inj B hB0 hcB ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hneℓ
      · exact hwire.borrowMut_origin_inj A hA0 hcB ℓ₁ v₁ ty₁ (hsub_ent _ he₁) hpt₁ htb₁ ℓ₂ v₂ ty₂ (hsub_ent _ he₂) hpt₂ htb₂ hneℓ
    · have ⟨Ao₀, hAo₀, hAoid, he₀⟩ : ∃ Ao₀ ∈ Ω.abs, Ao₀.id = Ao.id ∧ .loanMut ℓ₀ ty_in ∈ Ao₀.entries := by
        rcases hsub_abs Ao hAo with h0 | ⟨rfl, hA0⟩; exact ⟨Ao, h0, rfl, he⟩; exact ⟨A, hA0, rfl, hsub_ent _ he⟩
      have ⟨P₀', hP₀', hP0par, hP0reg⟩ : ∃ P₀' ∈ Ω.abs, Ao₀.id ∈ P₀'.parents ∧ r ∈ P₀'.regions := by
        rcases hsub_abs P₀ hP₀ with h0 | ⟨rfl, hA0⟩; exact ⟨P₀, h0, hAoid ▸ hp0, hr0⟩; exact ⟨A, hA0, hAoid ▸ hp0, hr0⟩
      obtain ⟨Pt, hPt, hp_t, hr_t, hin_t, hex_t⟩ :=
        hwire.innerOut_unsplit_complete_exact Ao₀ hAo₀ ℓ₀ ty_in he₀ htb r τ hne hcr hgb ⟨P₀', hP₀', hP0par, hP0reg⟩
      by_cases hpt_id : Pt.id = aid
      · have hPtA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hPt hpt_id; subst Pt
        exact ⟨A', hA'_mem, hAoid ▸ hp_t, hr_t, hin_t, hex_t⟩
      · exact ⟨Pt, List.mem_map.mpr ⟨Pt, hPt, by simp [beq_false_of_ne hpt_id]⟩, hAoid ▸ hp_t, hr_t, hin_t, hex_t⟩
    · have ⟨P₀, hP₀, hP0id, hP0can, he₀⟩ : ∃ P₀ ∈ Ω.abs, P₀.id = P.id ∧ P₀.canEnd = true ∧ .borrowMut ℓ₀ v₀ ∈ P₀.entries := by
        rcases hsub_abs P hP with h0 | ⟨rfl, hA0⟩; exact ⟨P, h0, rfl, hcP, he⟩; exact ⟨A, hA0, rfl, hcP, hsub_ent _ he⟩
      have ⟨C₀', hC₀', hC0par, hC0reg⟩ : ∃ C₀' ∈ Ω.abs, P₀.id ∈ C₀'.parents ∧ r ∈ C₀'.regions := by
        rcases hsub_abs C₀ hC₀ with h0 | ⟨rfl, hA0⟩; exact ⟨C₀, h0, hP0id ▸ hp0, hr0⟩; exact ⟨A, hA0, hP0id ▸ hp0, hr0⟩
      obtain ⟨Ct, hCt, hp_t, hr_t, hin_t, hex_t⟩ :=
        hwire.innerIn_unreleased_complete_exact P₀ hP₀ hP0can ℓ₀ v₀ ty₀ he₀ hpt htb r τ hne hcr hgb ⟨C₀', hC₀', hC0par, hC0reg⟩
      by_cases hct_id : Ct.id = aid
      · have hCtA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hCt hct_id; subst Ct
        exact ⟨A', hA'_mem, hP0id ▸ hp_t, hr_t, hin_t, hex_t⟩
      · exact ⟨Ct, List.mem_map.mpr ⟨Ct, hCt, by simp [beq_false_of_ne hct_id]⟩, hP0id ▸ hp_t, hr_t, hin_t, hex_t⟩
  have hpin_all₀ : AllShrRefLoansPinned Ω' wit.Γ_symB wit.S wit.L (ledger'.entries.map (·.snap)) wit.complSyms :=
    os_allShrRefLoansPinned_mono (Ω₁ := Ω) (Ω₂ := Ω') rfl rfl (fun B hB e he => Or.inl (habs_sub B hB e he))
      (fun _ hc => hsb_sub _ hc) (fun sn h => Or.inl (hsn_led sn h)) hpin_all
  have hpin_all' : AllShrRefLoansPinned Ω' wit.Γ_symB wit.S wit.L (ledger'.entries.map (·.snap)) complSyms' :=
    ⟨hpin_all₀.1, hpin_all₀.2.1, hpin_all₀.2.2.1,
     fun σ e hc => hpin_all₀.2.2.2.1 σ e (hc.imp_right (hcomp_sub σ)), hpin_all₀.2.2.2.2⟩
  have hloans_sub : ∀ ℓ₀ ∈ Ω'.allLoans, ℓ₀ ∈ Ω.allLoans := fun ℓ₀ hℓ₀ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ₀ ⊢
    rcases hℓ₀ with h | h | h | ⟨B, hB, hc⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc; obtain ⟨B₀, hB₀, he₀⟩ := habs_sub B hB e he
      exact Or.inr (Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he₀, hce⟩⟩))
  have hlm_sub : ∀ ℓ₀ ty₀, hasLoanMutAt Ω' ℓ₀ ty₀ → hasLoanMutAt Ω ℓ₀ ty₀ := fun ℓ₀ ty₀ hm => by
    rcases hm with h | h | ⟨B, hB, e, he, hs⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨B₀, hB₀, he₀⟩ := habs_sub B hB e he
      exact Or.inr (Or.inr ⟨B₀, hB₀, e, he₀, hs⟩)
  have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω' :=
    os_unsizeReadyInv_mono hloans_sub hlm_sub (fun B hB =>
      ⟨fun ℓ' ty hm => habs_sub B hB _ hm, fun ℓ' v hm => habs_sub B hB _ hm⟩) huns
  have hinj' : ExtRootLoanMapInj sc.ext Ω' sc.sglob wit.L :=
    hinj.mono (fun _ _ _ h => h)
      (fun _ hr => by
        rcases hr with h1 | h2 | h3 | ⟨he, hbm⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · refine Or.inr (Or.inr (Or.inr ⟨he, ?_⟩))
          rcases hbm with h | h | ⟨B, hB, hm⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · obtain ⟨e, he', hce⟩ := List.any_eq_true.mp hm; obtain ⟨B₀, hB₀, he₀⟩ := habs_sub B hB e he'
            exact Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he₀, hce⟩⟩))
      (fun _ hns => by
        rcases hns with h1 | h2 | ⟨he, hbm⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · refine Or.inr (Or.inr ⟨he, ?_⟩)
          rcases hbm with h | h | ⟨B, hB, hm⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · obtain ⟨e, he', hce⟩ := List.any_eq_true.mp hm; obtain ⟨B₀, hB₀, he₀⟩ := habs_sub B hB e he'
            exact Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he₀, hce⟩⟩))
      (fun _ h => h) (fun _ ⟨B, hB, sn, hs⟩ => let ⟨B₀, hB₀, hs₀⟩ := habs_sub B hB _ hs; ⟨B₀, hB₀, sn, hs₀⟩)
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwc, hwe, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
  have hdag_repack : ([∗list] B ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx env_exec wit.edges B (wit.F_abs B.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U
        wit.ectx wit.edges wit.F_abs Ω env_exec := by
    iintro Hl; unfold InterpAbsDag; isplitr
    · ipureintro; exact ⟨hwc, hwe, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩
    · iexact Hl
  ihave Hdag0 := hdag_repack $$ HdagL
  icases (InterpAbsDag_focus_abs_update_F hA huniq) $$ Hdag0 with ⟨HA_dag, Hdag_close⟩
  have hsub_proj : ∀ σ r τ, SymStateProjTyAt (Ω.updateAbs aid (fun _ => A')) σ r τ → SymStateProjTyAt Ω σ r τ := fun σ r τ hp => by
    rw [← hupd_eq] at hp; rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hreg⟩
    · obtain ⟨B₀, hB₀, he₀⟩ := habs_sub B hB e he; exact Or.inl ⟨B₀, hB₀, e, he₀, hm⟩
    · refine Or.inr ⟨?_, hreg⟩; rcases hb with h1 | h2 | ⟨B, hB, e, he, hsub⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · obtain ⟨B₀, hB₀, he₀⟩ := habs_sub B hB e he; exact Or.inr (Or.inr ⟨B₀, hB₀, e, he₀, hsub⟩)
  have hcoh_upd : ProjSlotTyCoherent (Ω.updateAbs aid (fun _ => A')) := fun σ r τ₁ τ₂ h1 h2 =>
    hcoh_d σ r τ₁ τ₂ (hsub_proj σ r τ₁ h1) (hsub_proj σ r τ₂ h2)
  have hmut_upd : MutLoanSlotTyCoherent sc.env wit.L wit.U (Ω.updateAbs aid (fun _ => A')) := fun B hB e he ℓ₀ v₀ heq hv => by
    rw [← hupd_eq] at hB
    obtain ⟨B₀, hB₀, he₀⟩ := habs_sub B hB e he
    obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut_d B₀ hB₀ e he₀ ℓ₀ v₀ heq hv
    refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty (by rw [← hupd_eq] at hty; exact hlm_sub ℓ₀ ty hty)⟩
    unfold loanMutEraseTyCompat at hcomp ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
    refine ⟨hcomp.1, fun C hC => ?_⟩; rw [← hupd_eq] at hC
    rcases hsub_abs C hC with hC0 | ⟨rfl, hA0⟩
    · exact hcomp.2 C hC0
    · exact fun e₁ he₁ => hcomp.2 A hA0 e₁ (hsub_ent e₁ he₁)
  have hloans_A' : ∀ ℓ' ∈ loansInAbs A', ℓ' ∈ Ω.allLoans := fun ℓ' hℓ' => by
    rw [mem_loansInAbs_iff] at hℓ'; rw [mem_allLoans_iff_containsLoan]
    simp only [RegionAbs.containsLoan, List.any_eq_true] at hℓ'; rcases hℓ' with ⟨e, he, hce⟩
    exact Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, hsub_ent e he, hce⟩⟩))
  have hio_upd : ∀ ℓ' ∈ (Ω.updateAbs aid (fun _ => A')).allLoans, env_exec.innerOrigin ℓ' ∈ env_exec.usedOrigins := fun ℓ' hℓ' =>
    hio_d ℓ' (hloans_sub ℓ' (hupd_eq ▸ hℓ'))
  ihave HA_dag' : OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx env_exec wit.edges A' (fs_pre ++ fs_suf) $$ [HA_dag]
  · unfold OwnAbsDagEntry InterpAbsDagWand
    icases HA_dag with ⟨%held, Hheld, %_, Hw⟩
    iexists held; isplitl [Hheld]; · iexact Hheld
    isplitr; · ipureintro; dsimp only [A']; simp [hlp_f, hls_f]
    iintro %m_in %TermPost %Ψ Hh Hpool_i Hin Hwin Hpar HexIn Hwp
    have Hin_full : InterpAbsInEntries sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U m_in A'.entries ⊢@{IProp GF}
        InterpAbsInEntries sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U m_in A.entries := by
      rw [hes]; dsimp only [A']; unfold InterpAbsInEntries
      iintro H; icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ H with ⟨Hp, Hs⟩
      iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [Hp]
      · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [Hp]; · iexact Hp
        iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; unfold InterpAbsInEntry; itrivial
      · iexact Hs
    ihave Hin' := Hin_full $$ Hin
    imod Hw $$ %m_in %TermPost %Ψ Hh Hpool_i Hin' Hwin Hpar HexIn Hwp with
      ⟨%m_out, %hdom, Hpool_o, Hout, Hwout, Hcons, HexOut, Hψ⟩
    imodintro; iexists m_out
    have hdom' : OutputKeyDom A' (wit.ectx.outWiresOf A'.id) (wit.ectx.retiredWires A'.id) m_out :=
      OutputKeyDom_mono (A := A) (A' := A') rfl (fun k hk => by
        have hout_eq : absOutKeys A = absOutKeys A' := by dsimp only [absOutKeys, A']; rw [hes]; simp [List.flatMap_append, absOutKeysOfEntry]
        rwa [← hout_eq]) hdom
    isplitr; · ipureintro; exact hdom'
    iframe Hpool_o Hwout Hcons HexOut Hψ
    irevert Hout; rw [hes, hfs_eq]; iintro Hout
    icases (InterpAbsOutEntries_append sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes
        (U := wit.U) m_out (pre ++ [.loanShr ℓ snap]) suf (fs_pre ++ [f_drop]) fs_suf (by simp [hlp_f])).mp $$ Hout with ⟨H12, H3⟩
    icases (InterpAbsOutEntries_append sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes
        (U := wit.U) m_out pre [.loanShr ℓ snap] fs_pre [f_drop] hlp_f.symm).mp $$ H12 with ⟨H1', _⟩
    iapply (InterpAbsOutEntries_append sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes
      (U := wit.U) m_out pre suf fs_pre fs_suf hlp_f.symm).mpr; iframe H1' H3
  ihave Hdag_upd := Hdag_close $$ %A' %(fs_pre ++ fs_suf) %env_exec %⟨hAid, rfl, hcoh_upd, hmut_upd, hloans_A', hio_upd, (fun _ h => h), (fun _ _ => rfl)⟩ HA_dag'
  have hperm_dag : (Ω.updateAbs aid (fun _ => A')).abs.Perm Ω'.abs := by rw [hupd_eq]
  ihave Hdag' := InterpAbsDag_absPerm (Ω₁ := Ω.updateAbs aid (fun _ => A')) (Ω₂ := Ω') rfl rfl rfl hperm_dag $$ Hdag_upd
  let bag₀ := os_callShrWandsBag_dropAbsEntry wit.callShrBag aid pre.length
  let trP : CallParkedBorrow → CallParkedBorrow := fun p =>
    if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx - 1 } else p
  let trW : CallShrRegionWand T GF Eff pc wit.S wit.L γt → CallShrRegionWand T GF Eff pc wit.S wit.L γt := fun w =>
    { w with
      parkedIn := w.parkedIn.map trP
      hinTokens := by
        have hmap : (w.parkedIn.map trP).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
          rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def, trP]; split <;> rfl
        rw [hmap]; exact w.hinTokens }
  let depPred : CallShrRegionWand T GF Eff pc wit.S wit.L γt → Bool := fun w =>
    w.retLoans.any (fun p => p.1 == ℓ) && w.retCollected.all (fun c => c.1 != ℓ)
  let sp := os_splitFirst depPred wit.callShrBag.wands
  have hsp_eq := (os_splitFirst_props depPred wit.callShrBag.wands).1
  have hsp_fst := (os_splitFirst_props depPred wit.callShrBag.wands).2.1
  have hsp_snd := (os_splitFirst_props depPred wit.callShrBag.wands).2.2
  let bag' : CallShrWandsBag T GF Eff pc wit.S wit.L γt :=
    if wit.callShrBag.cancelledFracSym ℓ == 0 then
      match sp.2 with
      | w :: postW => { bag₀ with wands := sp.1.map trW ++ (trW w).deposit ℓ 1 :: postW.map trW }
      | [] => bag₀
    else
      { bag₀ with
        relays := { ℓ_root := ℓ, ℓ_phys := e_drop.ℓ_phys, pin := e_drop.pin
                    q_ret := q_self, q_tot := e_drop.q_tot, hL := he_drop_root ▸ e_drop.hL, hS := e_drop.hS } :: bag₀.relays }
  let extShrRetired' : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc) :=
    if (wit.callShrBag.cancelledFracSym ℓ == 0 && sp.2.isEmpty) || !e_drop.pin.isCallRetHi then
      (ℓ, e_drop.ℓ_phys, e_drop.q_tot, e_drop.pin) :: extRet_mid
    else extRet_mid
  have hbag_wands_map_parked : bag'.wands.map (·.parkedIn) = bag₀.wands.map (·.parkedIn) := by
    dsimp only [bag']; split
    · cases h2 : sp.2 with
      | nil => rfl
      | cons w postW =>
        have hbag₀_eq : bag₀.wands = sp.1.map trW ++ (trW w) :: postW.map trW := by
          have := congrArg (List.map trW) hsp_eq
          rw [h2, List.map_append, List.map_cons] at this
          exact this.symm
        simp only [hbag₀_eq, List.map_append, List.map_cons]; rfl
    · rfl
  have hbag_canc : bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym := by
    funext ℓ_r
    have h1 : bag'.cancelledFracSym ℓ_r = bag₀.cancelledFracSym ℓ_r := by
      unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs
      have aux : ∀ (ws₁ ws₂ : List (CallShrRegionWand T GF Eff pc wit.S wit.L γt)),
          ws₁.map (·.parkedIn) = ws₂.map (·.parkedIn) →
          (ws₁.flatMap fun w => w.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ_r) then p.q_in.val else 0) =
            (ws₂.flatMap fun w => w.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ_r) then p.q_in.val else 0) := by
        intro ws₁ ws₂ heq; induction ws₁ generalizing ws₂ with
        | nil => cases ws₂ <;> simp at heq; rfl
        | cons a ws₁ ih => cases ws₂ with | nil => simp at heq | cons b ws₂ =>
          simp only [List.map_cons, List.cons.injEq] at heq; simp only [List.flatMap_cons, heq.1, ih ws₂ heq.2]
      exact congrArg List.sum (aux _ _ hbag_wands_map_parked)
    exact h1.trans (os_callShrWandsBag_dropAbsEntry_cancelled wit.callShrBag aid pre.length ℓ_r)
  have hdep_equiv : ∀ (ws : List (CallShrRegionWand T GF Eff pc wit.S wit.L γt)),
      CallShrWandsBag.WandListWf Ω ws wit.callShrBag.relays →
      ∀ w ∈ ws, depPred w = true ↔ ∃ p ∈ w.retLoans, p.1 = ℓ ∧ p ∉ w.retCollected := by
    intro ws; induction ws with
    | nil => intro _ _ h; cases h
    | cons u us ih =>
      intro hwf_w w hw
      rcases List.mem_cons.mp hw with rfl | htl
      · constructor
        · intro hd
          simp only [depPred, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne] at hd
          obtain ⟨p, hp, hpl⟩ := hd.1
          exact ⟨p, hp, hpl, fun hc => hd.2 p hc hpl⟩
        · rintro ⟨p, hp, hpl, hnc⟩
          simp only [depPred, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne]
          refine ⟨⟨p, hp, hpl⟩, fun c hc hcl => hnc ?_⟩
          have hc_ret := hwf_w.2.2.2.2.2.2.1 c hc
          have : c = p := os_nodup_fst_eq hwf_w.1.1 hc_ret hp (hcl.trans hpl.symm)
          exact this ▸ hc
      · exact ih hwf_w.2.2.2.2.2.2.2.2 w htl
  have hq1_of_ret : ∀ (ws : List (CallShrRegionWand T GF Eff pc wit.S wit.L γt)),
      CallShrWandsBag.WandListWf Ω ws wit.callShrBag.relays →
      ∀ w ∈ ws, ∀ p ∈ w.retLoans, p.1 = ℓ → p = (ℓ, 1) ∧ e_drop.q_tot = 1 ∧ e_drop.pin.isCallRetHi = true := by
    intro ws; induction ws with
    | nil => intro _ _ h; cases h
    | cons u us ih =>
      intro hwf_w w hw p hp hpl
      rcases List.mem_cons.mp hw with rfl | htl
      · obtain ⟨hp2, pin', hSpin', hsc'⟩ := hwf_w.1.2 p hp
        have hSpin_e : wit.S.get? (wit.L p.1) = some e_drop.pin := by
          rw [hpl, ← he_drop_root, e_drop.hL]; exact e_drop.hS
        rw [hSpin_e, Option.some.injEq] at hSpin'; subst hSpin'
        exact ⟨Prod.ext hpl hp2, e_drop.hscaledQtot (e_drop.pin.isScaledHi_of_isCallRetHi hsc'), hsc'⟩
      · exact ih hwf_w.2.2.2.2.2.2.2.2 w htl p hp hpl
  let r_new : CallRelayLedgerEntry T GF Eff pc wit.S wit.L γt :=
    { ℓ_root := ℓ, ℓ_phys := e_drop.ℓ_phys, pin := e_drop.pin, q_ret := q_self, q_tot := e_drop.q_tot
      hL := he_drop_root ▸ e_drop.hL, hS := e_drop.hS }
  have hS_drop : wit.S.get? (wit.L ℓ) = some e_drop.pin := by rw [← he_drop_root, e_drop.hL]; exact e_drop.hS
  have hfAbsF' : CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag' := by
    refine os_callShrWandsBag_dropAbsEntry_fAbsFree_relay wit.callShrBag hA hwf.partialWF.allUniqueAbs hes hfresh
      hfs_eq (hfg_drop ▸ hgs_eq) hlp_f hls_f hlp_g hls_g hfAbsF bag' ?_
    by_cases hcanc : (wit.callShrBag.cancelledFracSym ℓ == 0) = true
    · left; refine ⟨beq_iff_eq.mp hcanc, ?_⟩
      cases h2 : sp.2 with
      | nil =>
        left; refine ⟨by dsimp only [bag', bag₀]; simp [hcanc, h2], fun w hw p hp hnc hpl => ?_⟩
        have hw₁ : w ∈ sp.1 := by have h1 : sp.1 ++ sp.2 = wit.callShrBag.wands := hsp_eq; rw [h2, List.append_nil] at h1; rwa [h1]
        have hd_f := hsp_fst w hw₁
        have h_eq := (hdep_equiv wit.callShrBag.wands hfAbsF.2.2.2 w hw).mpr ⟨p, hp, hpl, hnc⟩
        rw [hd_f] at h_eq; cases h_eq
      | cons w₀ postW₀ =>
        have hw_sp0 : wit.callShrBag.wands = sp.1 ++ w₀ :: postW₀ := by rw [← hsp_eq, h2]
        have hpre_ne : ∀ u ∈ sp.1, ∀ p ∈ u.retLoans, p ∉ u.retCollected → p.1 ≠ ℓ := fun u hu p hp hnc hpl => by
          have hu_mem : u ∈ wit.callShrBag.wands := hw_sp0 ▸ List.mem_append_left _ hu
          have hd_f := hsp_fst u hu
          have h_eq := (hdep_equiv wit.callShrBag.wands hfAbsF.2.2.2 u hu_mem).mpr ⟨p, hp, hpl, hnc⟩
          rw [hd_f] at h_eq; cases h_eq
        have hw₀_mem : w₀ ∈ wit.callShrBag.wands := hw_sp0 ▸ List.mem_append_right _ (.head _)
        obtain ⟨p₀, hp₀, hp0l, hp0nc⟩ := (hdep_equiv wit.callShrBag.wands hfAbsF.2.2.2 w₀ hw₀_mem).mp (hsp_snd w₀ postW₀ h2)
        obtain ⟨rfl, _, _⟩ := hq1_of_ret wit.callShrBag.wands hfAbsF.2.2.2 w₀ hw₀_mem p₀ hp₀ hp0l
        right; refine ⟨sp.1, w₀, postW₀, hw_sp0, hpre_ne, hp₀, hp0nc, ?_⟩
        dsimp only [bag']; simp only [hcanc, ↓reduceIte, h2]; rfl
    · right
      exact ⟨r_new, rfl, hq_self_tot, hS_drop, e_drop.hscaledQtot,
        by dsimp only [bag', r_new, bag₀]; simp [hcanc]⟩
  ihave Hbag_ret : iprop(bag'.inv ∗ [∗list] r ∈ extShrRetired', CharonExtRetEntryProp bag'.relays r) $$
      [Hbag Hself_tok Hret_mid]
  · by_cases hcanc : (wit.callShrBag.cancelledFracSym ℓ == 0) = true
    · have hcanc0 : wit.callShrBag.cancelledFracSym ℓ = 0 := beq_iff_eq.mp hcanc
      have hq_self_eq : q_self = some e_drop.q_tot := by
        have hs0 := hq_self_tot; rw [hcanc0, Rat.add_zero] at hs0
        cases hqs : q_self with
        | none =>
          rw [hqs, optQpVal_none] at hs0; exfalso
          have := e_drop.q_tot.2; rw [← hs0] at this; exact absurd this (by decide)
        | some q => rw [hqs, optQpVal_some] at hs0; exact congrArg some (Subtype.ext hs0)
      ihave Htok_qt : e_drop.pin.tokOf γt e_drop.q_tot e_drop.ℓ_phys $$ [Hself_tok]
      · irevert Hself_tok; rw [hq_self_eq]; dsimp only; iintro H; iexact H
      cases h2 : sp.2 with
      | nil =>
        have hbag_eq : bag' = bag₀ := by dsimp only [bag']; simp [hcanc, h2]
        have hext_eq : extShrRetired' = (ℓ, e_drop.ℓ_phys, e_drop.q_tot, e_drop.pin) :: extRet_mid := by
          simp [extShrRetired', hcanc, h2]
        rw [hbag_eq, hext_eq]
        isplitl [Hbag]
        · iapply (os_callShrWandsBag_dropAbsEntry_inv wit.callShrBag aid pre.length).2; iexact Hbag
        · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl [Htok_qt]; { unfold CharonExtRetEntryProp; ileft; iexact Htok_qt }
          { dsimp only [bag₀, os_callShrWandsBag_dropAbsEntry]; iexact Hret_mid }
      | cons w₀ postW₀ =>
        have hbag_eq : bag' = { bag₀ with wands := sp.1.map trW ++ (trW w₀).deposit ℓ 1 :: postW₀.map trW } := by
          dsimp only [bag']; simp [hcanc, h2]
        have hw₀_mem : w₀ ∈ wit.callShrBag.wands := by rw [← hsp_eq, h2]; exact List.mem_append_right _ (.head _)
        obtain ⟨p₀, hp₀, hp0l, _⟩ := (hdep_equiv wit.callShrBag.wands hfAbsF.2.2.2 w₀ hw₀_mem).mp (hsp_snd w₀ postW₀ h2)
        obtain ⟨_, hqt_1, hcr_w₀⟩ := hq1_of_ret wit.callShrBag.wands hfAbsF.2.2.2 w₀ hw₀_mem p₀ hp₀ hp0l
        have hext_eq : extShrRetired' = extRet_mid := by simp [extShrRetired', hcanc, h2, hcr_w₀]
        ihave Htok_1 : e_drop.pin.tokOf γt 1 (wit.L ℓ) $$ [Htok_qt]
        · rw [← he_drop_root, e_drop.hL, ← hqt_1]; iexact Htok_qt
        ihave Hbag₀ : bag₀.inv $$ [Hbag]
        · iapply (os_callShrWandsBag_dropAbsEntry_inv wit.callShrBag aid pre.length).2; iexact Hbag
        have hbag₀_sp : bag₀.wands = sp.1.map trW ++ (trW w₀) :: postW₀.map trW := by
          have := congrArg (List.map trW) hsp_eq; rw [h2, List.map_append, List.map_cons] at this; exact this.symm
        have hbag₀_eta : bag₀ = { bag₀ with wands := sp.1.map trW ++ (trW w₀) :: postW₀.map trW } := by rw [← hbag₀_sp]
        irevert Hbag₀; rw [hbag₀_eta]; iintro Hbag₀_sp
        rw [hbag_eq, hext_eq]
        isplitr [Hret_mid]
        · iapply (CallShrWandsBag.depositAt (pre := sp.1.map trW) (post := postW₀.map trW) (w := trW w₀)
            (subpins := bag₀.subpins) (relays := bag₀.relays) (addrPins := bag₀.addrPins)
            (ℓ_ret := ℓ) (q_ret := 1) (pin := e_drop.pin) hS_drop)
          iframe Hbag₀_sp Htok_1
        · dsimp only [bag₀, os_callShrWandsBag_dropAbsEntry]; iexact Hret_mid
    · have hbag_eq : bag' = { bag₀ with relays := r_new :: bag₀.relays } := by
        dsimp only [bag']; simp [hcanc, r_new]
      rw [hbag_eq]
      ihave Hret_mid' := (CharonExtRetList_congr_relays (relays₁ := wit.callShrBag.relays)
        (relays₂ := r_new :: bag₀.relays) extRet_mid (fun rel hrel _ => ⟨rel, .tail _ hrel, rfl, rfl, rfl⟩)) $$ Hret_mid
      isplitr [Hret_mid']
      · ihave Hbag₀ := (os_callShrWandsBag_dropAbsEntry_inv wit.callShrBag aid pre.length).2 $$ Hbag
        irevert Hbag₀; unfold CallShrWandsBag.inv; dsimp only
        iintro ⟨Hw, Hrl, Hadd⟩; isplitl [Hw]; { iexact Hw }; isplitr [Hadd]
        · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl [Hself_tok]; { unfold CallRelayLedgerEntry.retTok; dsimp only [r_new]; iexact Hself_tok }; { iexact Hrl }
        · iexact Hadd
      · dsimp only
        cases hcr : e_drop.pin.isCallRetHi
        · have hext_eq : extShrRetired' = (ℓ, e_drop.ℓ_phys, e_drop.q_tot, e_drop.pin) :: extRet_mid := by
            simp [extShrRetired', hcanc, hcr]
          rw [hext_eq]; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitr [Hret_mid']
          · unfold CharonExtRetEntryProp; iright; ipureintro; exact ⟨hcr, r_new, .head _, rfl, rfl, rfl⟩
          · iexact Hret_mid'
        · have hext_eq : extShrRetired' = extRet_mid := by simp [extShrRetired', hcanc, hcr]
          rw [hext_eq]; iexact Hret_mid'
  icases Hbag_ret with ⟨Hbag', Hret_list'⟩
  have hbagRet' : ∀ w ∈ bag'.wands, ∀ p ∈ w.retCollected, (wit.S.get? (wit.L p.1)).isSome = true := by
    intro w hw p hp
    dsimp only [bag'] at hw; split at hw
    · cases h2 : sp.2 with
      | nil => rw [h2] at hw; obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw; exact wit.callShrBagRetPinned w₀ hw₀ p hp
      | cons w₀ postW₀ =>
        rw [h2] at hw; simp only [List.mem_append, List.mem_cons, List.mem_map] at hw
        rcases hw with ⟨u, hu, rfl⟩ | (rfl | ⟨u, hu, rfl⟩)
        · exact wit.callShrBagRetPinned u (by rw [← hsp_eq]; exact List.mem_append_left _ hu) p hp
        · simp only [CallShrRegionWand.deposit, List.mem_cons] at hp
          rcases hp with rfl | htl
          · rw [← he_drop_root, e_drop.hL, e_drop.hS]; rfl
          · exact wit.callShrBagRetPinned w₀ (by rw [← hsp_eq, h2]; exact List.mem_append_right _ (.head _)) p htl
        · exact wit.callShrBagRetPinned u (by rw [← hsp_eq, h2]; exact List.mem_append_right _ (.tail _ hu)) p hp
    · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw; exact wit.callShrBagRetPinned w₀ hw₀ p hp
  have hbagParked' : ∀ w ∈ bag'.wands, ∀ p ∈ w.parkedIn, (wit.S.get? (wit.L p.ℓ_in)).isSome = true := by
    intro w hw p hp
    dsimp only [bag'] at hw; split at hw
    · cases h2 : sp.2 with
      | nil =>
        rw [h2] at hw; obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
        have hℓ_eq : (if !p₀.isCancelled && (p₀.aid == aid) && (pre.length < p₀.idx) then { p₀ with idx := p₀.idx - 1 } else p₀).ℓ_in = p₀.ℓ_in := by
          split <;> rfl
        rw [hℓ_eq]; exact wit.callShrBagParkedPinned w₀ hw₀ p₀ hp₀
      | cons w₀ postW₀ =>
        rw [h2] at hw; simp only [List.mem_append, List.mem_cons, List.mem_map] at hw
        rcases hw with ⟨u, hu, rfl⟩ | (rfl | ⟨u, hu, rfl⟩)
        · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
          have hℓ_eq : (trP p₀).ℓ_in = p₀.ℓ_in := by dsimp only [trP]; split <;> rfl
          rw [hℓ_eq]; exact wit.callShrBagParkedPinned u (by rw [← hsp_eq]; exact List.mem_append_left _ hu) p₀ hp₀
        · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
          have hℓ_eq : (trP p₀).ℓ_in = p₀.ℓ_in := by dsimp only [trP]; split <;> rfl
          rw [hℓ_eq]; exact wit.callShrBagParkedPinned w₀ (by rw [← hsp_eq, h2]; exact List.mem_append_right _ (.head _)) p₀ hp₀
        · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
          have hℓ_eq : (trP p₀).ℓ_in = p₀.ℓ_in := by dsimp only [trP]; split <;> rfl
          rw [hℓ_eq]; exact wit.callShrBagParkedPinned u (by rw [← hsp_eq, h2]; exact List.mem_append_right _ (.tail _ hu)) p₀ hp₀
    · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      have hℓ_eq : (if !p₀.isCancelled && (p₀.aid == aid) && (pre.length < p₀.idx) then { p₀ with idx := p₀.idx - 1 } else p₀).ℓ_in = p₀.ℓ_in := by
        split <;> rfl
      rw [hℓ_eq]; exact wit.callShrBagParkedPinned w₀ hw₀ p₀ hp₀
  have hbag_subpins : bag'.subpins = wit.callShrBag.subpins := by
    dsimp only [bag']; split; { cases sp.2 <;> rfl }; { rfl }
  have hbag_addr : bag'.addrPins = wit.callShrBag.addrPins := by
    dsimp only [bag']; split; { cases sp.2 <;> rfl }; { rfl }
  have hbagSub' : ∀ s ∈ bag'.subpins,
      (∀ ℓ, s.e_half.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
      (∀ ℓ, (s.e_half.inner.containsLoanShr ℓ = true ∨ s.e_half.inner.containsBorrowShrRes ℓ = true) →
        (wit.S.get? (wit.L ℓ)).isSome = true) := by
    rw [hbag_subpins]; exact wit.callShrSubpinsPinned
  have hsymBF' : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free bag' := by
    unfold CallShrWandsBag.symBFreeCoherent; rw [hbag_subpins]; exact hsymBF
  obtain ⟨absLedger'', hAbsLed''⟩ := absLedger'.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω')
    (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := F_abs')
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := complSyms') (cancelledSym₂ := bag'.cancelledFracSym)
    (fun _ h => h) (fun e _ => e.hL) (fun e _ => e.hS) (fun e _ _ => e.hosted)
    (fun e _ => e.hq_tot) (fun e _ => by rw [hbag_canc])
  have habsSide' : wit.absShrSide.Covers (absLedger''.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some bag'.addrPins) :=
    AbsShrSidecar.Covers.of_addrPins (fun p' hp' => by
      simp only [List.mem_map] at hp'; rcases hp' with ⟨e'', he'', rfl⟩
      obtain ⟨e', he', ha', hr', hp', hpin', _⟩ := hAbsLed''.2 e'' he''
      obtain ⟨e, he, ha, hr, hp, hpin⟩ := habs_cov e' he'
      obtain ⟨s, hs, h1, h2, h3, h4⟩ := habsSide.lookup (List.mem_map_of_mem he)
      exact ⟨s, hs, (ha' ▸ ha) ▸ h1, (hr' ▸ hr) ▸ h2, (hp' ▸ hp) ▸ h3, (hpin' ▸ hpin) ▸ h4⟩) (hbag_addr ▸ habsSide.2)
  ihave HanonMut' := os_anonMutPayloads_congr_eval_p2 sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
    sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω Ω' env_exec env_exec wit.anonApp? wit.llbcAnon
    rfl rfl (fun _ _ => rfl) (fun _ hbr hev => os_evalSymVal_congr_loc_an_stat_guarded_p2 (Ω₁ := Ω) (Ω₂ := Ω')
      (Γ₁ := env_exec.vals) (Γ₂ := env_exec.vals) rfl rfl rfl (fun ℓ' => ℓ' ≠ ℓ)
      (fun ℓ' aid₀ idx₀ C₀ sn₀ hne hf0 hr0 => habs_shr ℓ' aid₀ idx₀ C₀ sn₀ hne hf0 hr0)
      (fun t ℓ' snap ℓ₀ ht hr hs heq => hnoBor (heq ▸ os_readTarget_loanShr_containsBorrowShrRes_p2 ht hr hs))
      rfl hev (fun ℓ₀ hc heq => hnoBor (heq ▸ hbr ℓ₀ hc))) $$ HanonMut
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => wit.statRes.inView x hx, covers := fun ℓ₀ τ₀ hs => wit.statRes.covers ℓ₀ τ₀ hs }
  obtain ⟨dynStatRes', hDyn⟩ := wit.dynStatRes.transport_congr
    (S₂ := wit.S) (L₂ := wit.L) (vals₂ := env_exec.vals) (Ω₂ := Ω')
    (fun _ _ h _ => h) (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => e.hstat) wit.dynStatRes.statUniq
  have hret_sub : ∀ r ∈ wit.extShrRetired, r ∈ extShrRetired' := by
    intro r hr; dsimp only [extShrRetired']; split
    · exact List.mem_cons_of_mem _ (hret_sub0 r hr)
    · exact hret_sub0 r hr
  have hret_pin_or : ∀ r ∈ extShrRetired', r ∈ wit.extShrRetired ∨ wit.S.get? r.2.1 = some r.2.2.2 := by
    intro r hr; dsimp only [extShrRetired'] at hr; split at hr
    · rcases List.mem_cons.mp hr with rfl | htl
      · exact Or.inr e_drop.hS
      · exact hret_pin0 r htl
    · exact hret_pin0 r hr
  have hdrop_case : ∃ (q_tot : Qp) (pin : ShrLoanPinEntry T GF Eff pc),
      wit.S.get? (wit.L ℓ) = some pin ∧
      (pin.isScaledHi = true → q_tot = 1) ∧
      ((ℓ, wit.L ℓ, q_tot, pin) ∈ extShrRetired' ∨ pin.isCallRetHi = true) := by
    refine ⟨e_drop.q_tot, e_drop.pin, he_drop_root ▸ e_drop.hL ▸ e_drop.hS, e_drop.hscaledQtot, ?_⟩
    cases hcr : e_drop.pin.isCallRetHi
    · left
      have hLp_eq : wit.L ℓ = e_drop.ℓ_phys := he_drop_root ▸ e_drop.hL
      rw [hLp_eq]; simp [extShrRetired', hcr]
    · exact Or.inr rfl
  let wit' : CharonStateWit sc γt Ω' env_exec := { wit with
    F_abs := F_abs', F_abs_free := F_abs_free', complSyms := complSyms', callShrBag := bag',
    callShrBagRetPinned := hbagRet', callShrBagParkedPinned := hbagParked', callShrSubpinsPinned := hbagSub',
    ledger := ledger', absLedger := absLedger'', statRes := statRes', dynStatRes := dynStatRes', extShrRetired := extShrRetired' }
  imodintro; iexists wit'
  unfold CharonStateInterpBody; dsimp only [wit']
  isplitr; · ipureintro; exact hwf'
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr; · ipureintro; exact ⟨hwire', hpin_all', huns', hsbLeaf', hqret',
    LocalShrSidecar.Covers.of_addrPins hlocSide' (hbag_addr ▸ hlocSide.2), habsSide', hsymBF', hfAbsF',
    { slotResWitSome := hp6.slotResWitSome
      ledgerPolyCompat := fun e' he' => by obtain ⟨e, he, hτ, hpty⟩ := hled_compat e' he'; rw [hτ, hpty]; exact hp6.ledgerPolyCompat e he
      absShrAligned := fun B hB ℓ' snap' hsn' => by
        rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
        · exact hp6.absShrAligned B hB0 ℓ' snap' hsn'
        · exact hp6.absShrAligned A hA0 ℓ' snap' (hsub_ent _ hsn')
      endableFlatMut := fun B hB hce ℓ' v' ty' hm' => by
        rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
        · exact hp6.endableFlatMut B hB0 hce ℓ' v' ty' hm'
        · exact hp6.endableFlatMut A hA0 hce ℓ' v' ty' (hsub_ent _ hm')
      opaqueBagCoh := hp6.opaqueBagCoh },
    hExtPin fs_pre fs_suf f_drop extShrRetired' hwf hfAbsF hfs_eq hlp_f hls_f hret_sub hret_pin_or hdrop_case hextPin⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · unfold OwnLocalSlots; dsimp only [Ω', SymState.updateAbsEntries]; iexact Hloc
  isplitl [Han]; · unfold OwnAnonSlots; dsimp only [Ω', SymState.updateAbsEntries]; iexact Han
  isplitl [Hpoly]; · unfold OwnAnonPolyVals; dsimp only [Ω', SymState.updateAbsEntries]; iexact Hpoly
  isplitl [HanonMut']; · iexact HanonMut'
  isplitr; · iapply (os_boxDerefPtrCoherence_congr_loc_an (Ω₁ := Ω) (Ω₂ := Ω') sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon rfl rfl); iexact Hbdp
  isplitl [Hdag']; · iexact Hdag'
  isplitl [Hshr_pre HA'_shr Hshr_suf]
  · unfold InterpAbsShrDagEager; rw [hupd_abs]
    isplitr
    · ipureintro; refine ⟨?_, (fun _ _ _ hp => by rw [wit.shrReqsNil] at hp; cases hp), fun bid _ => wit.shrReqsNil bid⟩
      have hfm : ((pre_a ++ A' :: suf_a).flatMap fun B => wit.shrReqs B.id) =
          ((pre_a ++ A :: suf_a).flatMap fun B => wit.shrReqs B.id) := by
        simp [List.flatMap_append, List.flatMap_cons, A', hAid]
      rw [hfm, ← hsp_a]; exact hnd_shr
    · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
      isplitl [Hshr_pre]
      · iapply (BigSepL.bigSepL_mono (PROP := IProp GF) fun {_ B} hm => by
          have hne := hne_pre_suf B (List.mem_append_left _ (List.mem_of_getElem? hm))
          dsimp only [F_abs_free']; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact .rfl)
        iexact Hshr_pre
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [HA'_shr]
        · dsimp only [F_abs_free', A']; simp only [hAid, beq_self_eq_true, ↓reduceIte]; iexact HA'_shr
        · iapply (BigSepL.bigSepL_mono (PROP := IProp GF) fun {_ B} hm => by
            have hne := hne_pre_suf B (List.mem_append_right _ (List.mem_of_getElem? hm))
            dsimp only [F_abs_free']; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact .rfl)
          iexact Hshr_suf
  isplitl [Hbag']; · iexact Hbag'
  isplitl [Hled']; · iexact Hled'
  isplitl [HabsLed']; · iapply hAbsLed''.1; iexact HabsLed'
  isplitl [Hstat]; · unfold StaticShrLoanReserve.inv; dsimp only [statRes']; iexact Hstat
  isplitl [Hdyn]; · iapply hDyn; iexact Hdyn
  isplitl [Hcomp']; · iexact Hcomp'
  isplitr [Hret_list' Hsp_wire Hop_bag]; · iexact Hlb
  · unfold CharonExtRetInv; iframe Hret_list' Hsp_wire Hop_bag

theorem CharonStateInterpBody_absEndSharedLoanDrop
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {aid : AbsId} {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal} {pre suf : List AbsProjEntry}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (hdrop : snap.isShrDropVal = true)
    (hfresh : (Ω.updateAbsEntries aid (pre ++ suf)).LoanFresh ℓ)
    (hnoSymB : ∀ σ e, Ω.containsSymB σ → wit.Γ_symB.get? σ = some e →
      e.valSym.containsBorrowShrRes ℓ = false ∧ e.inner.containsBorrowShrRes ℓ = false)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.updateAbsEntries aid (pre ++ suf)))
    (hreconcile : AbsEndShrDropReconcile sc γt Ω env_exec wit aid ℓ snap pre suf) :
    let Ω' := Ω.updateAbsEntries aid (pre ++ suf)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit -∗
    |={⊤}=> ∃ wit' : CharonStateWit sc γt Ω' env_exec,
      CharonStateInterpBody sc γt γf fr Ω' env_exec wit' :=
  CharonStateInterpBody_absEndSharedLoanDrop_withExtPin sc γt γf fr Ω env_exec wit
    hA huniq hes hnoBor hdrop hfresh hnoSymB hwf' (fun _ _ _ _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hreconcile

/-- Sealed `CharonStateInterp` wrapper for `absEndSharedLoanDrop` (`{extPin}`-preserving). -/
theorem CharonStateInterp_absEndSharedLoanDrop_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {aid : AbsId} {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal} {pre suf : List AbsProjEntry}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (hdrop : snap.isShrDropVal = true)
    (hfresh : (Ω.updateAbsEntries aid (pre ++ suf)).LoanFresh ℓ)
    (hnoSymB : ∀ (wit : CharonStateWit sc γt Ω env_exec) σ e,
      Ω.containsSymB σ → wit.Γ_symB.get? σ = some e →
      e.valSym.containsBorrowShrRes ℓ = false ∧ e.inner.containsBorrowShrRes ℓ = false)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.updateAbsEntries aid (pre ++ suf)))
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ wit : CharonStateWit sc γt Ω env_exec, AbsEndShrDropExtPin sc γt Ω env_exec wit aid ℓ pre suf extPin)
    (hreconcile : ∀ wit : CharonStateWit sc γt Ω env_exec, AbsEndShrDropReconcile sc γt Ω env_exec wit aid ℓ snap pre suf) :
    let Ω' := Ω.updateAbsEntries aid (pre ++ suf)
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      |={⊤}=> CharonStateInterp sc γt γf fr Ω' env_exec extPin := by
  intro Ω'; refine CharonStateInterp_elim fun wit => ?_; iintro Hb
  imod (CharonStateInterpBody_absEndSharedLoanDrop_withExtPin sc γt γf fr Ω env_exec wit
    hA huniq hes hnoBor hdrop hfresh (hnoSymB wit) hwf' extPin (hExtPin wit) (hreconcile wit)) $$ Hb
    with ⟨%wit', Hb'⟩
  imodintro; iapply (CharonStateInterp_intro wit'); iexact Hb'

theorem CharonStateInterp_absEndSharedLoanDrop
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {aid : AbsId} {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal} {pre suf : List AbsProjEntry}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (hdrop : snap.isShrDropVal = true)
    (hfresh : (Ω.updateAbsEntries aid (pre ++ suf)).LoanFresh ℓ)
    (hnoSymB : ∀ (wit : CharonStateWit sc γt Ω env_exec) σ e,
      Ω.containsSymB σ → wit.Γ_symB.get? σ = some e →
      e.valSym.containsBorrowShrRes ℓ = false ∧ e.inner.containsBorrowShrRes ℓ = false)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.updateAbsEntries aid (pre ++ suf)))
    (hreconcile : ∀ wit : CharonStateWit sc γt Ω env_exec, AbsEndShrDropReconcile sc γt Ω env_exec wit aid ℓ snap pre suf) :
    let Ω' := Ω.updateAbsEntries aid (pre ++ suf)
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      |={⊤}=> CharonStateInterp sc γt γf fr Ω' env_exec :=
  CharonStateInterp_absEndSharedLoanDrop_withExtPin sc γt γf fr Ω env_exec
    hA huniq hes hnoBor hdrop hfresh hnoSymB hwf' (fun _ _ _ _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hreconcile

/-! ## Section 5: Lifecycle (`init_empty`, `init_globals`, `finalize_extract`) -/

/-- Initial empty-state witness & sealed `CharonStateInterp` constructor (`SymState.empty`,
    `SymExecEnv.empty`, `{extPin}`-parameterized). -/
theorem CharonStateInterp_init_empty_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (hwf₀ : StateWF krate sc.opaqueAdts sc.ext SymState.empty)
    (hsig₀ : StaticGlobalSigValid SymState.empty sc.sglobSig)
    (hEnv : HiEnvEraseCoherent sc.env sc.ctx sc.bridge)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hExtPin : extPin SymState.empty id ShrLoanPin.empty
      (charonDefaultSlotRes sc.env sc.ctx sc.bridge OpaqueBorrowAdtSpec.empty id γt
        (fun _ => []) (fun _ => none) (fun _ => none) (fun _ _ => [])
        (fun _ _ _ _ _ => iprop(emp)) (fun _ _ _ => iprop(emp)) (fun _ _ _ _ _ => iprop(emp))
        (fun _ _ _ _ => iprop(emp)))
      (fun _ => none) [] {} (fun _ => []) (fun _ => []) []) :
    sc.sglob.inv ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr SymState.empty (SymExecEnv.empty sc.ctx) extPin := by
  let L₀ : LLBC.Loan → LLBC.Loan := id; let Γ₀ : SymValTypedEnv T GF Eff pc := SymValTypedEnv.empty
  let Γ_symB₀ : SymBValEnv := SymBValEnv.empty; let S₀ : ShrLoanPin T GF Eff pc := ShrLoanPin.empty
  let F_loc₀ : LocalId → BorShrFracMap := fun _ => BorShrFracMap.empty
  let F_anon₀ : LLBC.Unnamed → BorShrFracMap := fun _ => BorShrFracMap.empty
  let F_abs₀ : AbsId → List AbsEntryFrac := fun _ => []; let shrReqs₀ : AbsId → List (LLBC.Loan × Qp) := fun _ => []
  let ledger₀ : LocalShrLoanLedger T GF Eff pc sc.env L₀ Γ₀ Γ_symB₀ S₀ γt SymState.empty F_loc₀ F_anon₀ F_abs₀ [] :=
    { entries := [], nodupRoot := List.nodup_nil
      covers := fun _ ⟨h, _, hr⟩ => by cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr }
  let absLedger₀ := AbsShrLoanLedger.empty sc.env L₀ Γ_symB₀ S₀ γt F_loc₀ F_anon₀ F_abs₀ shrReqs₀ [] (CallShrWandsBag.empty S₀ L₀ γt).cancelledFracSym
  let statRes₀ : StaticShrLoanReserve T GF Eff pc sc.sglob S₀ L₀ γt (SymState.empty.crateStaticView sc.sglobSig) :=
    { entries := [], nodupLoans := List.nodup_nil, staticL := (fun _ h => by cases h), inView := (fun _ h => by cases h),
      covers := fun _ _ hs => by dsimp only [SymState.crateStaticView, SymState.getStaticLoan?, SymState.empty] at hs; rw [Std.ExtTreeMap.getElem?_filter', Std.ExtTreeMap.getElem?_empty] at hs; cases hs }
  let dynStatRes₀ := DynStaticShrLoanReserve.empty sc.env sc.ctx sc.bridge sc.sglobSig S₀ L₀ γt (SymExecEnv.empty sc.ctx).vals
  let srWit₀ := charonDefaultSlotRes_wit sc.env sc.ctx sc.bridge L₀ γt
  let wit₀ : CharonStateWit sc γt SymState.empty (SymExecEnv.empty sc.ctx) :=
    { L := L₀, Γ := Γ₀, Γ_symB := Γ_symB₀, vals_symB := (SymExecEnv.empty sc.ctx).vals,
      S := S₀, anonTy? := fun _ => none, F_loc := F_loc₀, F_anon := F_anon₀, F_abs := F_abs₀, complSyms := [],
      llbcLoc := fun _ => .bool false, llbcAnon := fun _ => .bool false,
      slotRes := charonDefaultSlotRes sc.env sc.ctx sc.bridge OpaqueBorrowAdtSpec.empty L₀ γt
        (fun _ => []) (fun _ => none) (fun _ => none) (fun _ _ => [])
        (fun _ _ _ _ _ => iprop(emp)) (fun _ _ _ => iprop(emp)) (fun _ _ _ _ _ => iprop(emp)) (fun _ _ _ _ => iprop(emp)),
      U := fun _ => none, ectx := {}, edges := [], shrReqs := shrReqs₀, loanTy? := fun _ => none,
      ledger := ledger₀, absLedger := absLedger₀, statRes := statRes₀, dynStatRes := dynStatRes₀, slotResWit := some srWit₀ }
  have hcoh₀ : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      SymState.empty Γ₀ Γ_symB₀ S₀ L₀ (SymExecEnv.empty sc.ctx) (SymExecEnv.empty sc.ctx).vals ∅ :=
    { staticSigValid := hsig₀
      staticLoansWf := fun _ _ h => by rw [Std.ExtTreeMap.getElem?_filter', SymState.empty, Std.ExtTreeMap.getElem?_empty] at h; cases h
      symCoherent := fun _ _ hc => by rcases hc with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩; { simp [SymState.getLocal?, SymState.empty] at hx }; { simp [SymState.getAnon?, SymState.empty] at hu }; { cases hA }
      symBCoherent := fun _ _ hc => by rcases hc with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩; { simp [SymState.getLocal?, SymState.empty] at hx }; { simp [SymState.getAnon?, SymState.empty] at hu }; { cases hA }
      symBPlainSymCoherent := fun _ _ _ _ hc => by rcases hc with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩; { simp [SymState.getLocal?, SymState.empty] at hx }; { simp [SymState.getAnon?, SymState.empty] at hu }; { cases hA }
      symBInnerCoherent := fun _ _ hc => by rcases hc with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩; { simp [SymState.getLocal?, SymState.empty] at hx }; { simp [SymState.getAnon?, SymState.empty] at hu }; { cases hA }
      pinCoherent := fun _ _ _ _ _ _ ⟨h, hr⟩ _ => by cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
      sglobCoherent := fun gid entry hg => by have hst := (hsig₀ gid entry hg).1; simp [SymState.getStaticLoan?, SymState.empty] at hst
      shrLoanSnapEval := fun _ _ _ hc => by rcases hc with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩; { simp [SymState.getLocal?, SymState.empty] at hx }; { simp [SymState.getAnon?, SymState.empty] at hu }; { cases hA }
      resLoanSnapEval := fun _ _ _ hc => by rcases hc with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩; { simp [SymState.getLocal?, SymState.empty] at hx }; { simp [SymState.getAnon?, SymState.empty] at hu } }
  have hsbLeaf₀ : SymBLeafCoherent sc.env sc.ctx sc.bridge SymState.empty Γ₀ Γ_symB₀ (SymExecEnv.empty sc.ctx).vals (SymExecEnv.empty sc.ctx) :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ hc => by rcases hc with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩; { simp [SymState.getLocal?, SymState.empty] at hx }; { simp [SymState.getAnon?, SymState.empty] at hu }; { cases hA }⟩
  have hwf_c₀ : EdgeResCtxWF SymState.empty ({} : EdgeResCtx sc.ctx GF) :=
    EdgeResCtxWF.empty (by simp [SymState.empty]) (fun _ h => by cases h)
  have hslot_coh : SlotResEraseCoherent sc.ctx wit₀.slotRes L₀ wit₀.U (· ∈ SymState.empty.allLoans) :=
    srWit₀.slotResEraseCoherent hEnv wit₀.U _
  have hdag₀ : ⊢@{IProp GF} InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L₀ Γ₀ Γ_symB₀ S₀ γt
      wit₀.slotRes wit₀.U {} [] F_abs₀ SymState.empty (SymExecEnv.empty sc.ctx) := by
    unfold InterpAbsDag; isplitr
    · ipureintro
      refine ⟨hwf_c₀, HandoffEdgesWF.nil _, hEnv,
        (fun _ _ _ _ h1 => by
          rcases h1 with ⟨A, hA, _⟩ | ⟨⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨A, hA, _⟩, _⟩
          · cases hA
          · simp [SymState.getLocal?, SymState.empty] at hx
          · simp [SymState.getAnon?, SymState.empty] at hu
          · cases hA),
        (fun _ hA => by cases hA), hslot_coh, (fun _ _ => rfl),
        (fun ℓ hℓ => by simp [SymState.allLoans, SymState.empty] at hℓ),
        (fun _ hA => by cases hA), (fun _ hA => by cases hA)⟩
    · simp only [SymState.empty]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  iintro #Hsglob
  iapply (CharonStateInterp_intro wit₀)
  unfold CharonStateInterpBody
  isplitr; · ipureintro; exact hwf₀
  isplitr; · ipureintro; exact hcoh₀
  isplitr; · ipureintro; exact ExtRootLoanMapInj.empty sc.ext sc.sglob L₀
  isplitr
  · ipureintro
    refine ⟨CharonWireCoherent.empty _ _, AllShrRefLoansPinned.empty Γ_symB₀ S₀ L₀,
      UnsizeReadyInv.empty sc.ctx wit₀.slotRes L₀ wit₀.U, hsbLeaf₀, (fun _ h => by cases h),
      ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩,
      ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩,
      CallShrWandsBag.symBFreeCoherent_empty Γ_symB₀,
      CallShrWandsBag.fAbsFreeCoherent_empty SymState.empty F_abs₀ (fun _ hA => by cases hA),
      ⟨rfl, fun _ h => by cases h, fun _ hA => by cases hA, fun _ hA => by cases hA, OpaqueSymBBagCoherent.nil _ _ _ _⟩,
      hExtPin⟩
  isplitr; · iexact Hsglob
  isplitl []; · unfold OwnLocalSlots SymState.empty; rw [cntExtTreeMap_empty_toList]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · unfold OwnAnonSlots SymState.empty; rw [cntExtTreeMap_empty_toList]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · iapply (OwnAnonPolyVals_empty sc.env γt wit₀.anonTy? wit₀.anonApp? wit₀.llbcAnon).mpr; itrivial
  isplitl []; · iapply (AnonMutPayloads_empty sc.env sc.ctx sc.bridge L₀ γt wit₀.slotRes wit₀.U sc.opaqueAdts sc.sglobSig wit₀.anonTy? wit₀.placePin (SymExecEnv.empty sc.ctx) wit₀.anonApp? wit₀.llbcAnon).mpr; itrivial
  isplitr; · iapply (BoxDerefPtrCoherence_of_nil sc.env fr sc.localPty? wit₀.llbcLoc wit₀.llbcAnon (by simp [SymState.allBoxDerefPtrPlaces, SymState.empty, cntExtTreeMap_empty_toList]))
  isplitl []; · iapply hdag₀
  isplitl []; · iapply (InterpAbsShrDagEager_empty sc.env L₀ Γ₀ Γ_symB₀ S₀ γt F_abs₀ rfl)
  isplitl []; · iapply (CallShrWandsBag.empty_inv S₀ L₀ γt).2; itrivial
  isplitl []; · unfold LocalShrLoanLedger.inv; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · iapply (AbsShrLoanLedger.empty_inv sc.env L₀ Γ_symB₀ S₀ γt F_loc₀ F_anon₀ F_abs₀ shrReqs₀ [] _).mpr; itrivial
  isplitl []; · unfold StaticShrLoanReserve.inv; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · unfold DynStaticShrLoanReserve.inv; dsimp only [wit₀, dynStatRes₀, DynStaticShrLoanReserve.empty]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · iapply (ComplSymsTokBag_nil sc.env.krate L₀ Γ_symB₀ S₀ γt).mpr; itrivial
  isplitr; · iapply LoanPlaceBounds.empty
  · iapply (CharonExtRetInv_nil _).mpr; itrivial

theorem CharonStateInterp_init_empty
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (hwf₀ : StateWF krate sc.opaqueAdts sc.ext SymState.empty)
    (hsig₀ : StaticGlobalSigValid SymState.empty sc.sglobSig)
    (hEnv : HiEnvEraseCoherent sc.env sc.ctx sc.bridge) :
    sc.sglob.inv ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr SymState.empty (SymExecEnv.empty sc.ctx) :=
  CharonStateInterp_init_empty_withExtPin sc γt γf fr hwf₀ hsig₀ hEnv
    (fun _ _ _ _ _ _ _ _ _ _ => True) trivial

/-- Initial crate-globals state constructor (`Ω₀` with empty `locals`, `anons`, `abs` and
    pre-populated crate static loans in `Ω₀.staticLoans` backed by `sc.sglob`, `{extPin}`-preserving). -/
theorem CharonStateInterp_init_globals_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω₀ : SymState)
    (hwf₀ : StateWF krate sc.opaqueAdts sc.ext Ω₀)
    (hloc₀ : Ω₀.locals = ∅) (han₀ : Ω₀.anons = ∅) (habs₀ : Ω₀.abs = [])
    (hsig₀ : StaticGlobalSigValid Ω₀ sc.sglobSig)
    (hnd_sglob : (sc.sglob.entries.map (·.staticLoan)).Nodup)
    (hsglobCoh : ∀ (gid : GlobalDeclId) (entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd sc.ctx),
      sc.sglobSig gid = some entry →
      ∃ (eg : Aeneas.IrisWP.StaticGlobalEntry T GF Eff pc) (hsym : entry.symTy = eg.symTy),
        sc.sglob.lookup? gid = some eg ∧ entry.loanId = eg.staticLoan ∧
        (∀ hres : sc.env.resolve? eg.symTy = some eg.H,
          sc.bridge.rel eg.symTy eg.H hres (cast (congrArg sc.ctx.carrier hsym) entry.layer1) eg.hiVal))
    (hstat_crate : ∀ ℓ symTy, (Ω₀.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy →
      ∃ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ ∧ eg.symTy = symTy)
    (hno_dyn : ∀ ℓ symTy, Ω₀.getStaticLoan? ℓ = some symTy →
      ∃ gid e, sc.sglobSig gid = some e ∧ e.loanId = ℓ)
    (hsglob_wf : sc.sglob.StaticLoansWf (Ω₀.staticLoans.filter (fun ℓ _ => sc.sglob.entries.any (fun e => e.staticLoan == ℓ))))
    (hEnv : HiEnvEraseCoherent sc.env sc.ctx sc.bridge)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hExtPin : extPin Ω₀ id ShrLoanPin.empty
      (charonDefaultSlotRes sc.env sc.ctx sc.bridge OpaqueBorrowAdtSpec.empty id γt
        (fun _ => []) (fun _ => none) (fun _ => none) (fun _ _ => [])
        (fun _ _ _ _ _ => iprop(emp)) (fun _ _ _ => iprop(emp)) (fun _ _ _ _ _ => iprop(emp))
        (fun _ _ _ _ => iprop(emp)))
      (fun _ => none) [] {} (fun _ => []) (fun _ => []) []) :
    let env₀ : SymExecEnv sc.ctx := { SymExecEnv.empty sc.ctx with usedOrigins := Ω₀.allLoans }
    sc.sglob.inv ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω₀ env₀ extPin := by
  intro env₀
  let L₀ : LLBC.Loan → LLBC.Loan := id
  let Γ₀ : SymValTypedEnv T GF Eff pc := SymValTypedEnv.empty
  let Γ_symB₀ : SymBValEnv := SymBValEnv.empty
  let S₀ : ShrLoanPin T GF Eff pc := ShrLoanPin.empty
  let F_loc₀ : LocalId → BorShrFracMap := fun _ => BorShrFracMap.empty
  let F_anon₀ : LLBC.Unnamed → BorShrFracMap := fun _ => BorShrFracMap.empty
  let F_abs₀ : AbsId → List AbsEntryFrac := fun _ => []
  let shrReqs₀ : AbsId → List (LLBC.Loan × Qp) := fun _ => []
  let loanTy?₀ : LLBC.Loan → Option _root_.MiniRust.Ty := fun ℓ =>
    (sc.sglob.lookupByLoan? ℓ).map (·.H.semInterp.resolvedTy.ty)
  have hno_sym_hole : ∀ h : SymHole, ∀ v, h.read? Ω₀ ≠ some v := fun h v hr => by
    cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc₀, han₀] at hr
  let ledger₀ : LocalShrLoanLedger T GF Eff pc sc.env L₀ Γ₀ Γ_symB₀ S₀ γt Ω₀
      F_loc₀ F_anon₀ F_abs₀ [] :=
    { entries := [], nodupRoot := List.nodup_nil
      covers := fun _ ⟨h, _, hr⟩ => absurd hr (hno_sym_hole h _) }
  let absLedger₀ : AbsShrLoanLedger T GF Eff pc sc.env L₀ Γ_symB₀ S₀ γt Ω₀
      F_loc₀ F_anon₀ F_abs₀ shrReqs₀ [] (CallShrWandsBag.empty S₀ L₀ γt).cancelledFracSym :=
    { entries := [], nodupRoot := .nil
      covers := fun _ ⟨A, hA, _⟩ => by rw [habs₀] at hA; cases hA }
  let filtered := sc.sglob.entries.filter fun eg =>
    match (Ω₀.crateStaticView sc.sglobSig).getStaticLoan? eg.staticLoan with
    | some ty => ty == eg.symTy
    | none => false
  have hmem_filt : ∀ eg, eg ∈ filtered ↔
      eg ∈ sc.sglob.entries ∧ (Ω₀.crateStaticView sc.sglobSig).getStaticLoan? eg.staticLoan = some eg.symTy := fun eg => by
    dsimp only [filtered]; rw [List.mem_filter]; constructor
    · rintro ⟨hm, heq⟩; refine ⟨hm, ?_⟩
      cases hg : (Ω₀.crateStaticView sc.sglobSig).getStaticLoan? eg.staticLoan with
      | none => simp [hg] at heq
      | some ty => rw [hg] at heq; cases beq_iff_eq.mp heq; rfl
    · rintro ⟨hm, hg⟩; exact ⟨hm, by simp [hg]⟩
  let statEntries : List (Σ p : LLBC.Loan × SymTy, StaticShrLoanReserveEntry T GF Eff pc sc.sglob S₀ γt p.1 p.2) :=
    filtered.attach.map fun ⟨eg, hmem⟩ =>
      ⟨(eg.staticLoan, eg.symTy), StaticShrLoanReserveEntry.unmaterialized eg (hmem_filt eg |>.1 hmem).1 rfl rfl rfl⟩
  have hnd_stat : (statEntries.map fun x => x.1.1).Nodup := by
    have hmap_eq : (statEntries.map fun x => x.1.1) = filtered.map (·.staticLoan) := by
      dsimp only [statEntries]
      rw [List.map_map]
      have hfn : ((fun x : (Σ p : LLBC.Loan × SymTy, StaticShrLoanReserveEntry T GF Eff pc sc.sglob S₀ γt p.1 p.2) => x.1.1) ∘
          fun (x : { eg // eg ∈ filtered }) =>
            ⟨(x.1.staticLoan, x.1.symTy), StaticShrLoanReserveEntry.unmaterialized x.1 (hmem_filt x.1 |>.1 x.2).1 rfl rfl rfl⟩) =
          (fun x : { eg // eg ∈ filtered } => x.1.staticLoan) := by
        funext ⟨_, _⟩; rfl
      rw [hfn, List.map_attach_eq_pmap, List.pmap_eq_map]
    rw [hmap_eq]; exact hnd_sglob.sublist (List.filter_sublist.map _)
  let statRes₀ : StaticShrLoanReserve T GF Eff pc sc.sglob S₀ L₀ γt (Ω₀.crateStaticView sc.sglobSig) :=
    { entries := statEntries, nodupLoans := hnd_stat, staticL := fun _ _ => rfl
      inView := fun x hx => by
        dsimp only [statEntries] at hx; rw [List.mem_map] at hx
        rcases hx with ⟨⟨eg, hmem⟩, _, rfl⟩; exact (hmem_filt eg |>.1 hmem).2
      covers := fun ℓ symTy hs => by
        obtain ⟨eg, hmem, rfl, rfl⟩ := hstat_crate ℓ symTy hs
        exact ⟨⟨(eg.staticLoan, eg.symTy), .unmaterialized eg hmem rfl rfl rfl⟩,
          List.mem_map.mpr ⟨⟨eg, (hmem_filt eg).mpr ⟨hmem, hs⟩⟩, List.mem_attach _ _, rfl⟩, rfl⟩ }
  let dynStatRes₀ : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig S₀ L₀ γt env₀.vals Ω₀ :=
    { entries := [], nodupLoans := .nil
      covers := fun ℓ symTy hs hnot => by
        obtain ⟨gid, e, hsg, hid⟩ := hno_dyn ℓ symTy hs
        exact absurd hid (hnot gid e hsg)
      statUniq := by intro _ _ _ h1 _; simp +zetaDelta [SymValEnv.empty, SymExecEnv.empty] at h1 }
  let srWit₀ := charonDefaultSlotRes_wit sc.env sc.ctx sc.bridge L₀ γt
  let wit₀ : CharonStateWit sc γt Ω₀ env₀ :=
    { L := L₀, Γ := Γ₀, Γ_symB := Γ_symB₀, vals_symB := env₀.vals,
      S := S₀, anonTy? := fun _ => none, F_loc := F_loc₀, F_anon := F_anon₀, F_abs := F_abs₀, complSyms := [],
      llbcLoc := fun _ => .bool false, llbcAnon := fun _ => .bool false,
      slotRes := charonDefaultSlotRes sc.env sc.ctx sc.bridge OpaqueBorrowAdtSpec.empty L₀ γt
        (fun _ => []) (fun _ => none) (fun _ => none) (fun _ _ => [])
        (fun _ _ _ _ _ => iprop(emp)) (fun _ _ _ => iprop(emp)) (fun _ _ _ _ _ => iprop(emp))
        (fun _ _ _ _ => iprop(emp)),
      U := fun _ => none,
      ectx := {}, edges := [], shrReqs := shrReqs₀, loanTy? := loanTy?₀,
      ledger := ledger₀, absLedger := absLedger₀, statRes := statRes₀, dynStatRes := dynStatRes₀,
      slotResWit := some srWit₀ }
  have hcoh₀ : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω₀ Γ₀ Γ_symB₀ S₀ L₀ env₀ env₀.vals ∅ :=
    { staticSigValid := hsig₀, staticLoansWf := hsglob_wf
      symCoherent := fun _ _ hc => by rcases hc with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩; { simp [SymState.getLocal?, hloc₀] at hx }; { simp [SymState.getAnon?, han₀] at hu }; { rw [habs₀] at hA; cases hA }
      symBCoherent := fun _ _ hc => by rcases hc with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩; { simp [SymState.getLocal?, hloc₀] at hx }; { simp [SymState.getAnon?, han₀] at hu }; { rw [habs₀] at hA; cases hA }
      symBPlainSymCoherent := fun _ _ _ _ hc => by rcases hc with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩; { simp [SymState.getLocal?, hloc₀] at hx }; { simp [SymState.getAnon?, han₀] at hu }; { rw [habs₀] at hA; cases hA }
      symBInnerCoherent := fun _ _ hc => by rcases hc with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩; { simp [SymState.getLocal?, hloc₀] at hx }; { simp [SymState.getAnon?, han₀] at hu }; { rw [habs₀] at hA; cases hA }
      pinCoherent := fun _ _ _ _ _ _ ⟨h, hr⟩ _ => absurd hr (hno_sym_hole h _)
      sglobCoherent := fun gid entry hg => let ⟨eg, hsym, hlk, hl, hbr⟩ := hsglobCoh gid entry hg; ⟨eg, hsym, hlk, hl, rfl, hbr⟩
      shrLoanSnapEval := fun _ _ _ hc => by rcases hc with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩; { simp [SymState.getLocal?, hloc₀] at hx }; { simp [SymState.getAnon?, han₀] at hu }; { rw [habs₀] at hA; cases hA }
      resLoanSnapEval := fun _ _ _ hc => by rcases hc with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩; { simp [SymState.getLocal?, hloc₀] at hx }; { simp [SymState.getAnon?, han₀] at hu } }
  have hinj₀ : ExtRootLoanMapInj sc.ext Ω₀ sc.sglob L₀ :=
    { staticId := fun _ _ _ _ => rfl, rootInj := fun _ _ _ _ heq => heq
      nonStaticDisj := fun _ hns => by
        rcases hns with ⟨h, _, hr⟩ | ⟨h, _, hr⟩ | ⟨_, ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩⟩
        · exact absurd hr (hno_sym_hole h _)
        · exact absurd hr (hno_sym_hole h _)
        · simp [SymState.getLocal?, hloc₀] at hx
        · simp [SymState.getAnon?, han₀] at hu
        · rw [habs₀] at hA; cases hA
      symAbsPhysDisj := fun _ _ ⟨h, _, hr⟩ => absurd hr (hno_sym_hole h _) }
  have hwire₀ : CharonWireCoherent Ω₀ env₀.innerOrigin ({} : EdgeResCtx sc.ctx GF) :=
    ⟨(fun _ h => by rw [habs₀] at h; cases h), (fun _ h => by rw [habs₀] at h; cases h), (fun _ h => by rw [habs₀] at h; cases h),
     (fun _ h => by rw [habs₀] at h; cases h), (fun _ h => by rw [habs₀] at h; cases h), (fun _ h => by rw [habs₀] at h; cases h), (fun _ h => by rw [habs₀] at h; cases h)⟩
  have hpin_all₀ : AllShrRefLoansPinned Ω₀ Γ_symB₀ S₀ L₀ (ledger₀.entries.map (·.snap)) [] :=
    ⟨(fun _ _ hx => by simp [SymState.getLocal?, hloc₀] at hx), (fun _ _ hu => by simp [SymState.getAnon?, han₀] at hu),
     (fun _ hA => by rw [habs₀] at hA; cases hA),
     (fun _ _ hc => by rcases hc with (⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩) | hc; { simp [SymState.getLocal?, hloc₀] at hx }; { simp [SymState.getAnon?, han₀] at hu }; { rw [habs₀] at hA; cases hA }; { cases hc }),
     (fun _ h => by cases h)⟩
  have huns₀ : UnsizeReadyInv sc.ctx wit₀.slotRes L₀ wit₀.U Ω₀ := by
    have hno : ∀ ℓ ty, ¬ hasLoanMutAt Ω₀ ℓ ty := fun ℓ ty hm => by
      rcases hm with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩; { simp [SymState.getLocal?, hloc₀] at hx }; { simp [SymState.getAnon?, han₀] at hu }; { rw [habs₀] at hA; cases hA }
    exact ⟨(fun _ _ _ _ ⟨_, _, _, _, hm, _⟩ => absurd hm (hno _ _)), (fun _ _ _ hm => absurd hm (hno _ _)), (fun _ _ _ _ hm => absurd hm (hno _ _)), (fun _ _ _ _ _ _ hm => absurd hm (hno _ _))⟩
  have hsbLeaf₀ : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω₀ Γ₀ Γ_symB₀ env₀.vals env₀ :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ hc => by rcases hc with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩; { simp [SymState.getLocal?, hloc₀] at hx }; { simp [SymState.getAnon?, han₀] at hu }; { rw [habs₀] at hA; cases hA }⟩
  have hwf_c₀ : EdgeResCtxWF Ω₀ ({} : EdgeResCtx sc.ctx GF) :=
    EdgeResCtxWF.empty (by rw [habs₀]; exact .nil) (fun _ h => by rw [habs₀] at h; cases h)
  have hslot_coh : SlotResEraseCoherent sc.ctx wit₀.slotRes L₀ wit₀.U (· ∈ Ω₀.allLoans) :=
    srWit₀.slotResEraseCoherent hEnv wit₀.U _
  have hdag₀ : ⊢@{IProp GF} InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L₀ Γ₀ Γ_symB₀ S₀ γt
      wit₀.slotRes wit₀.U {} [] F_abs₀ Ω₀ env₀ := by
    unfold InterpAbsDag; isplitr
    · ipureintro
      refine ⟨hwf_c₀, HandoffEdgesWF.nil _, hEnv,
        (fun _ _ _ _ h1 => by
          rcases h1 with ⟨A, hA, _⟩ | ⟨⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨A, hA, _⟩, _⟩
          · rw [habs₀] at hA; cases hA
          · simp [SymState.getLocal?, hloc₀] at hx
          · simp [SymState.getAnon?, han₀] at hu
          · rw [habs₀] at hA; cases hA),
        (fun _ hA => by rw [habs₀] at hA; cases hA), hslot_coh, (fun _ _ => rfl),
        (fun ℓ hℓ => hℓ),
        (fun _ hA => by rw [habs₀] at hA; cases hA), (fun _ hA => by rw [habs₀] at hA; cases hA)⟩
    · rw [habs₀]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  have hbdp_empty : Ω₀.allBoxDerefPtrPlaces = [] := by
    simp [SymState.allBoxDerefPtrPlaces, hloc₀, han₀, cntExtTreeMap_empty_toList]
  have hstat_emp : ⊢@{IProp GF} statRes₀.inv := by
    unfold StaticShrLoanReserve.inv; dsimp only [statRes₀, statEntries]; rw [BigSepL.bigSepL_map]
    generalize filtered.attach = xs
    induction xs with
    | nil => iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons _ _ ih =>
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr
      · dsimp only [StaticShrLoanReserveEntry.resTok]; itrivial
      · iapply ih
  iintro #Hsglob
  iapply (CharonStateInterp_intro wit₀)
  unfold CharonStateInterpBody
  isplitr; · ipureintro; exact hwf₀
  isplitr; · ipureintro; exact hcoh₀
  isplitr; · ipureintro; exact hinj₀
  isplitr
  · ipureintro
    refine ⟨hwire₀, hpin_all₀, huns₀, hsbLeaf₀, (fun _ h => by cases h),
      ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩,
      ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩,
      CallShrWandsBag.symBFreeCoherent_empty Γ_symB₀,
      CallShrWandsBag.fAbsFreeCoherent_empty Ω₀ F_abs₀ (fun _ hA => by rw [habs₀] at hA; cases hA)
        (fun _ hA => by rw [habs₀] at hA; cases hA),
      ⟨rfl, fun _ h => by cases h, fun _ hA => by rw [habs₀] at hA; cases hA,
       fun _ hA => by rw [habs₀] at hA; cases hA, OpaqueSymBBagCoherent.nil _ _ _ _⟩,
      hExtPin⟩
  isplitr; · iexact Hsglob
  isplitl []; · unfold OwnLocalSlots; rw [hloc₀, cntExtTreeMap_empty_toList]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · unfold OwnAnonSlots; rw [han₀, cntExtTreeMap_empty_toList]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · unfold OwnAnonPolyVals; rw [han₀, cntExtTreeMap_empty_toList]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · unfold AnonMutPayloads; rw [han₀, cntExtTreeMap_empty_toList]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitr; · iapply (BoxDerefPtrCoherence_of_nil sc.env fr sc.localPty? wit₀.llbcLoc wit₀.llbcAnon hbdp_empty)
  isplitl []; · iapply hdag₀
  isplitl []; · iapply (InterpAbsShrDagEager_empty sc.env L₀ Γ₀ Γ_symB₀ S₀ γt F_abs₀ habs₀)
  isplitl []; · iapply (CallShrWandsBag.empty_inv S₀ L₀ γt).2; itrivial
  isplitl []; · unfold LocalShrLoanLedger.inv; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · unfold AbsShrLoanLedger.inv; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · iapply hstat_emp
  isplitl []; · unfold DynStaticShrLoanReserve.inv; dsimp only [wit₀, dynStatRes₀, DynStaticShrLoanReserve.empty]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  isplitl []; · iapply (ComplSymsTokBag_nil sc.env.krate L₀ Γ_symB₀ S₀ γt).mpr; itrivial
  isplitr; · iapply sc.sglob.loanPlaceBounds_to_loanPlaceBounds; iexact Hsglob
  · iapply (CharonExtRetInv_nil _).mpr; itrivial

theorem CharonStateInterp_init_globals
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω₀ : SymState)
    (hwf₀ : StateWF krate sc.opaqueAdts sc.ext Ω₀)
    (hloc₀ : Ω₀.locals = ∅) (han₀ : Ω₀.anons = ∅) (habs₀ : Ω₀.abs = [])
    (hsig₀ : StaticGlobalSigValid Ω₀ sc.sglobSig)
    (hnd_sglob : (sc.sglob.entries.map (·.staticLoan)).Nodup)
    (hsglobCoh : ∀ (gid : GlobalDeclId) (entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd sc.ctx),
      sc.sglobSig gid = some entry →
      ∃ (eg : Aeneas.IrisWP.StaticGlobalEntry T GF Eff pc) (hsym : entry.symTy = eg.symTy),
        sc.sglob.lookup? gid = some eg ∧ entry.loanId = eg.staticLoan ∧
        (∀ hres : sc.env.resolve? eg.symTy = some eg.H,
          sc.bridge.rel eg.symTy eg.H hres (cast (congrArg sc.ctx.carrier hsym) entry.layer1) eg.hiVal))
    (hstat_crate : ∀ ℓ symTy, (Ω₀.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy →
      ∃ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ ∧ eg.symTy = symTy)
    (hno_dyn : ∀ ℓ symTy, Ω₀.getStaticLoan? ℓ = some symTy →
      ∃ gid e, sc.sglobSig gid = some e ∧ e.loanId = ℓ)
    (hsglob_wf : sc.sglob.StaticLoansWf (Ω₀.staticLoans.filter (fun ℓ _ => sc.sglob.entries.any (fun e => e.staticLoan == ℓ))))
    (hEnv : HiEnvEraseCoherent sc.env sc.ctx sc.bridge) :
    let env₀ : SymExecEnv sc.ctx := { SymExecEnv.empty sc.ctx with usedOrigins := Ω₀.allLoans }
    sc.sglob.inv ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω₀ env₀ :=
  CharonStateInterp_init_globals_withExtPin sc γt γf fr Ω₀ hwf₀ hloc₀ han₀ habs₀ hsig₀
    hnd_sglob hsglobCoh hstat_crate hno_dyn hsglob_wf hEnv (fun _ _ _ _ _ _ _ _ _ _ => True) trivial

/-- Finalize/extract all 20 conjuncts of sealed Phase-2 `CharonStateInterp` (`{extPin}`-preserving). -/
theorem CharonStateInterp_finalize_extract_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      ∃ wit : CharonStateWit sc γt Ω env_exec,
        ⌜StateWF krate sc.opaqueAdts sc.ext Ω ∧
         SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
           Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans ∧
         ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L ∧
         CharonWireCoherent Ω env_exec.innerOrigin wit.ectx ∧
         AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
         UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω ∧
         SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec ∧
         (∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers wit.ledger ∧
         wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) ∧
         CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag ∧
         CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag ∧
         CharonPass6Coh sc γt Ω env_exec wit ∧
         extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired⌝ ∗
        sc.sglob.inv ∗
        OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
          sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
        OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
          sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ∗
        BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω ∗
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ∗
        InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ∗
        wit.callShrBag.inv ∗
        wit.ledger.inv ∗ wit.absLedger.inv ∗ wit.statRes.inv ∗ wit.dynStatRes.inv ∗
        ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms ∗
        LoanPlaceBounds T wit.loanTy? ∗
        CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx wit.opaqueSymBBag :=
  CharonStateInterp_elim fun wit => by
    unfold CharonStateInterpBody
    iintro ⟨%hwf, %hcoh, %hinj, %⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hp6, h10⟩,
      #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    iexists wit
    isplitr; · ipureintro; exact ⟨hwf, hcoh, hinj, h1, h2, h3, h4, h5, h6.to_none, h7.to_none, h8, h9, hp6, h10⟩
    iframe Hsglob Hloc Han Hpoly HanonMut Hbdp Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret

theorem CharonStateInterp_finalize_extract
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      ∃ wit : CharonStateWit sc γt Ω env_exec,
        ⌜StateWF krate sc.opaqueAdts sc.ext Ω ∧
         SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
           Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans ∧
         ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L ∧
         CharonWireCoherent Ω env_exec.innerOrigin wit.ectx ∧
         AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
         UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω ∧
         SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec ∧
         (∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers wit.ledger ∧
         wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) ∧
         CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag ∧
         CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag ∧
         CharonPass6Coh sc γt Ω env_exec wit⌝ ∗
        sc.sglob.inv ∗
        OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
          sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
        OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
          sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ∗
        BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω ∗
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ∗
        InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ∗
        wit.callShrBag.inv ∗
        wit.ledger.inv ∗ wit.absLedger.inv ∗ wit.statRes.inv ∗ wit.dynStatRes.inv ∗
        ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms ∗
        LoanPlaceBounds T wit.loanTy? ∗
        CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx wit.opaqueSymBBag :=
  (CharonStateInterp_finalize_extract_withExtPin sc γt γf fr Ω env_exec).trans (by
    iintro ⟨%wit, %h, Hrest⟩; iexists wit; isplitr; · ipureintro; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    iexact Hrest)

end ZeroUnfoldOwnState

/-! ## Section 6: Silent `B3a` Integration Canaries (`private example`) -/

section B3aIntegrationCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Canary 1: Phase-2 `CharonStateInterp` sealed extractors & `evacuateComplSym`. -/
private example (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (σ_new : SymId)
    {v : SymVal} {τ : SymTy} (hin : (∃ x, Ω.getLocal? x = some (.live v)) ∨ (∃ u, Ω.getAnon? u = some v))
    (hty : SymValTypedForEval krate sc.opaqueAdts sc.ctx env_exec.vals v τ) :
    (CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF} ⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ ∗ CharonStateInterp sc γt γf fr Ω env_exec) ∧
    (CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      ⌜∃ a_l1 : sc.ctx.carrier τ, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v τ a_l1⌝ ∗
      CharonStateInterp sc γt γf fr Ω env_exec) ∧
    (∀ wit : CharonStateWit sc γt Ω env_exec, Ω.SymFresh σ_new →
      CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
        ∃ wit' : CharonStateWit sc γt Ω env_exec,
          ⌜σ_new ∉ wit'.complSyms⌝ ∗ CharonStateInterpBody sc γt γf fr Ω env_exec wit') :=
  ⟨CharonStateInterp_stateWF sc γt γf fr Ω env_exec,
   CharonStateInterp_evalSymVal_total sc γt γf fr Ω env_exec hin hty,
   fun wit hfr => (CharonStateInterpBody_evacuateComplSym sc γt γf fr Ω env_exec wit hfr).trans
     (by iintro ⟨%wit', %hm, Hb⟩; iexists wit'; isplitr; { ipureintro; exact hm.1 }; iexact Hb)⟩

/-- Canary 2: Local `LUpd1` accessor (`OwnValPlace`) & `LoanPlaceBounds.insert`. -/
private example (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {E F : CoPset} {x : LocalId} {v_sym : SymVal} {τ_x : SymTy} {pty : PolyTyId}
    {ℓ_new : LLBC.Loan} {ty_l : _root_.MiniRust.Ty} {p_l : MrPlace} (hal : p_l.aligned = true)
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none) (hget : Ω.getLocal? x = some (.live v_sym))
    (hty : sc.localTy? x = some τ_x) (hpty : sc.localPty? x = some pty) :
    (CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      LUpd1 sc.env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          alloc_info (T := T) id .Stack ba sz al ∗
          OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_loc x) (stackPlace id ba)
            v_sym τ_x pty (wit.llbcLoc x) ∗
          (∀ (v_sym' : SymVal) (v_llbc' : LLBCVal) (F_x' : BorShrFracMap) (E' F' : CoPset),
            OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_x' (stackPlace id ba)
              v_sym' τ_x pty v_llbc' -∗
            LUpd1 sc.env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
                sc.localTy? sc.localPty? sc.argCount
                (fun y => if y = x then F_x' else wit.F_loc y) sc.dropRoot?
                (fun y => if y = x then v_llbc' else wit.llbcLoc y)
                (Ω.setLocal x (.live v_sym')))))) ∗
        CharonStateRestExceptLocals sc γt fr Ω env_exec wit) ∧
    (LoanPlaceBounds (GF := GF) T wit.loanTy? -∗ (ℓ_new ↦addr p_l) -∗ PlaceInboundsForTy T ty_l p_l -∗
      LoanPlaceBounds (GF := GF) T (fun ℓ => if ℓ == ℓ_new then some ty_l else wit.loanTy? ℓ)) :=
  ⟨CharonStateInterpBody_lupd_local_ownValPlace_acc sc γt γf fr Ω env_exec wit hndg hget hty hpty,
   LoanPlaceBounds.insert ℓ_new ty_l p_l hal⟩

/-- Canary 3: Phase-2 `AbsShrLoanLedger` extraction typechecks with zero unfolds. -/
private example (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (_γf : GName)
    (_fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) {ℓ : LLBC.Loan}
    (hhost : AbsHostedLoanShr Ω ℓ) (hno : ¬ Ω.containsBorrowShrRes ℓ)
    (hsymB : SymBShrReachableShadowed sc.env.krate (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) Ω
      wit.Γ_symB id wit.F_abs ℓ ℓ wit.complSyms)
    (hcanc0 : wit.callShrBag.cancelledFracSym ℓ = 0) :
    wit.absLedger.inv ⊢@{IProp GF}
      ∃ (e : AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω wit.F_loc wit.F_anon wit.F_abs
          wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym)
        (rem : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω wit.F_loc wit.F_anon wit.F_abs
          wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym)),
        ⌜e.ℓ_root = ℓ ∧ e.q_ret = some e.q_tot ∧
          (rem.map AbsShrLoanLedgerEntry.ℓ_root).Nodup ∧ (∀ e' ∈ rem, e'.ℓ_root ≠ ℓ) ∧
          (∀ ℓ', ℓ' ≠ ℓ → AbsHostedLoanShr Ω ℓ' → ∃ e' ∈ rem, e'.ℓ_root = ℓ')⌝ ∗
        e.retTok ∗ ([∗list] x ∈ rem, x.retTok) :=
  wit.absLedger.extract_of_not_containsBorrowShrRes hhost hno hsymB hcanc0

/-- Canary 4: `CrateFnSpecsCharon.singleton_LAllFnSpecs_{dropGlue,shallowBoxDrop}` dispatch. -/
private example (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (fnEnv : CrateFnEnv T GF Eff pc krate)
    {e_dg : CrateDropGlueEntry T GF Eff pc} (he_dg : e_dg ∈ fnEnv.dropGlues)
    {mfn_dg : MiniRust.Function} (p : MrPlace) (a : e_dg.H.HiTy) (Ψ : Unit → IProp GF)
    (hfn_dg : pc.env.prog.functions.get e_dg.fnName = some mfn_dg)
    {e_sb : CrateShallowBoxDropEntry} (he_sb : e_sb ∈ fnEnv.shallowBoxDrops)
    {mfn_sb : MiniRust.Function} (p_b : MrPlace)
    (hfn_sb : pc.env.prog.functions.get e_sb.fnName = some mfn_sb) :
    (CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      LAllFnSpecs pc TermPost (singletonFnSpec e_dg.fnName (dropGlueFnSpec pc MSpecs TermPost e_dg.H e_dg.metaKind p a Ψ))) ∧
    (CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      LAllFnSpecs pc TermPost (singletonFnSpec e_sb.fnName (shallowBoxDropFnSpec pc e_sb.boxPointee e_sb.boxTy e_sb.innerTy p_b))) :=
  ⟨CrateFnSpecsCharon.singleton_LAllFnSpecs_dropGlue pc tbl TermPost MSpecs krate fnEnv he_dg p a Ψ hfn_dg,
   CrateFnSpecsCharon.singleton_LAllFnSpecs_shallowBoxDrop pc tbl TermPost MSpecs krate fnEnv he_sb p_b hfn_sb⟩

/-- Canary 5: `ExternFunCharon.toEntry`, `DagWirePredsCoherent`, & `Persistent (CrateFnSpecsCharon ...)`. -/
private example (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (sglob : StaticGlobalEnv T GF Eff pc)
    (ext : ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv)
    (ctx : PolyTyCtx Eff krate fd) (dp : DagWirePredsCoherent (T := T) (pc := pc) GF ctx) :
    CratePolyFnEntry Eff krate × (ctx.carrier (.scalar .Bool) → IProp GF) ×
      PLift (Persistent (PROP := IProp GF) (CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv)) :=
  (ext.toEntry, dp.wirePreds.mainInWire (.free 0) 0 (.scalar .Bool), ⟨inferInstance⟩)

/-- Canary 6: Top-level Phase-2 lifecycle & transitions typecheck cleanly with zero unfolds. -/
private noncomputable example : @CharonStateInterp_init_empty = @CharonStateInterp_init_empty := rfl
private noncomputable example : @CharonStateInterp_init_globals = @CharonStateInterp_init_globals := rfl
private noncomputable example : @CharonStateInterp_finalize_extract = @CharonStateInterp_finalize_extract := rfl
private noncomputable example : @CharonStateInterp_clearAbs_fire = @CharonStateInterp_clearAbs_fire := rfl
private noncomputable example : @CharonStateInterpBody_pushAbs = @CharonStateInterpBody_pushAbs := rfl
private noncomputable example : @CharonStateInterpBody_absEndSharedLoanDrop = @CharonStateInterpBody_absEndSharedLoanDrop := rfl
private noncomputable example : @CharonStateInterp_absEndSharedLoanDrop = @CharonStateInterp_absEndSharedLoanDrop := rfl

end B3aIntegrationCanaries

end Aeneas.IrisWP
