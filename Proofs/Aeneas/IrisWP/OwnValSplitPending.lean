/-
  Wave-3A Pending Mutable-Borrow Splitting (`OwnValSplitProj` / `splitPendingByTy` /
  `splitPendingByTyDag`) (`Aeneas.IrisWP.OwnValSplitPending`).
-/
import Proofs.Aeneas.IrisWP.OwnValSplitFrac

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section PendingSplitHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Stage 3b-1 linear `.borrowShr` transfer: moves linear `InterpAbsEntries ... [.borrowShr ℓ ty_v]`
    into `pipeEntries` while weakening the outer occurrence to `.ignored (.ref ρ' ty' .Shared)` (`emp`). -/
theorem OwnValLoanFrac_splitPendingByTy_linear_borrowShr (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F F' : BorShrFracMap)
    (ℓ : LLBC.Loan) (ty_v : SymTy) (ρ' : RegionVar) (ty' : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared) v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F' (.ignored (.ref ρ' ty' .Shared)) (.ref ρ' ty' .Shared) v_llbc ∗
        InterpAbsEntries env L Γ Γ_symB S γt [.borrowShr ℓ ty_v] := by
  refine (ovs_OwnValLoanFrac_to_borrowShr_entry env L Γ Γ_symB S γt F ℓ ty_v
    (.ref ρ' ty' .Shared) v_llbc).trans ?_
  iintro H
  isplitl []
  · iapply (OwnValLoanFrac_ignored_iff env L Γ Γ_symB S γt F' (.ref ρ' ty' .Shared)
      (.ref ρ' ty' .Shared) v_llbc).mpr; itrivial
  · iapply (InterpAbsEntries_cons ..).mpr
    isplitl [H]; · iexact H
    iapply (InterpAbsEntries_nil ..).mpr; itrivial

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
def ovsShiftFrac (k : Nat) (F : BorShrFracMap) : BorShrFracMap :=
  ⟨fun p ℓ => match p with
    | i :: rest => F.get? ((k + i) :: rest) ℓ
    | [] => F.get? [] ℓ⟩

theorem ovs_OwnValLoanFracList_shift (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) :
    ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
      OwnValLoanFracList env L Γ Γ_symB S γt F (k + 1) fs τs vs ⊢@{IProp GF}
        OwnValLoanFracList env L Γ Γ_symB S γt (ovsShiftFrac 1 F) k fs τs vs
  | k, [], [], [] =>
    (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F (k + 1)).1.trans
      (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt (ovsShiftFrac 1 F) k).2
  | k, f :: fs, t :: ts, v :: vs => by
    refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F (k + 1) f fs t ts v vs).1.trans ?_
    iintro ⟨Hhd, Htl⟩
    iapply (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt (ovsShiftFrac 1 F) k f fs t ts v vs).mpr
    isplitl [Hhd]
    · have heq : (ovsShiftFrac 1 F).atIdx k = F.atIdx (k + 1) := by
        cases F; apply congrArg BorShrFracMap.mk; funext p ℓ
        simp [ovsShiftFrac, Nat.add_comm]
      rw [heq]; iexact Hhd
    · iapply (ovs_OwnValLoanFracList_shift env L Γ Γ_symB S γt F (k + 1) fs ts vs)
      iexact Htl
  | _, [], _ :: _, _ | _, [], [], _ :: _ | _, _ :: _, [], _ | _, _ :: _, _ :: _, [] =>
    (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt _ _ _ _ _ (by simp)).1.trans <|
      by iintro %hf; cases hf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ovs_zip_attach_map_eq {α β γ : Type _} (xs : List α) (ys : List β)
    (g : {a : α // a ∈ xs} × β → γ) (f : α → β → γ)
    (h : ∀ a ha b, g (⟨a, ha⟩, b) = f a b) :
    (xs.attach.zip ys).map g = (xs.zip ys).map (fun p => f p.1 p.2) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.attach_cons, List.zip_cons_cons, List.map_cons, h x (.head _) y,
        List.zip_map_left, List.map_map]
      congr 1
      have hsub := ih ys (fun p => g (⟨p.1.1, .tail _ p.1.2⟩, p.2)) (fun a ha b => h a (.tail _ ha) b)
      simpa [List.map_map, Function.comp_def, Prod.map] using hsub

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ovs_attach_map_eq {α γ : Type _} (xs : List α)
    (g : {a : α // a ∈ xs} → γ) (f : α → γ)
    (h : ∀ a ha, g ⟨a, ha⟩ = f a) :
    xs.attach.map g = xs.map f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, h x (.head _), List.map_map]
    congr 1
    exact ih (fun p => g ⟨p.1, .tail _ p.2⟩) (fun a ha => h a (.tail _ ha))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_valToAbsEntries_tuple_eq (vs : List SymVal) :
    valToAbsEntries? (.tuple vs) = valListToAbsEntries? vs := by
  rw [valToAbsEntries?]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_valToAbsEntries_array_eq (ty : SymTy) (vs : List SymVal) :
    valToAbsEntries? (.array ty vs) = valListToAbsEntries? vs := by
  rw [valToAbsEntries?]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_valToAbsEntries_slice_eq (ty : SymTy) (vs : List SymVal) :
    valToAbsEntries? (.slice ty vs) = valListToAbsEntries? vs := by
  rw [valToAbsEntries?]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_splitPendingByTy_tuple_unfold (R : List RegionVar)
    (vs : List SymVal) (ts : List SymTy) :
    splitPendingByTy R (.tuple vs) (.tuple ts) =
      let res := (vs.zip ts).map (fun p => splitPendingByTy R p.1 p.2)
      (.tuple (res.map Prod.fst), (res.map Prod.snd).flatten) := by
  have hmap := ovs_zip_attach_map_eq vs ts (fun x => splitPendingByTy R x.1.1 x.2)
    (splitPendingByTy R) (fun _ _ _ => rfl)
  rw [splitPendingByTy]; dsimp only; rw [hmap]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_splitPendingByTy_array_unfold (R : List RegionVar) (elemTy ty' : SymTy)
    (len : Nat) (vs : List SymVal) :
    splitPendingByTy R (.array elemTy vs) (.array ty' len) =
      let res := vs.map (fun v => splitPendingByTy R v ty')
      (.array elemTy (res.map Prod.fst), (res.map Prod.snd).flatten) := by
  have hmap := ovs_attach_map_eq vs (fun x => splitPendingByTy R x.1 ty')
    (fun v => splitPendingByTy R v ty') (fun _ _ => rfl)
  rw [splitPendingByTy]; dsimp only; rw [hmap]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_splitPendingByTy_slice_unfold (R : List RegionVar) (elemTy ty' : SymTy)
    (vs : List SymVal) :
    splitPendingByTy R (.slice elemTy vs) (.slice ty') =
      let res := vs.map (fun v => splitPendingByTy R v ty')
      (.slice elemTy (res.map Prod.fst), (res.map Prod.snd).flatten) := by
  have hmap := ovs_attach_map_eq vs (fun x => splitPendingByTy R x.1 ty')
    (fun v => splitPendingByTy R v ty') (fun _ _ => rfl)
  rw [splitPendingByTy]; dsimp only; rw [hmap]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_splitPendingByTyDag_tuple_unfold (R : List RegionVar)
    (vs : List SymVal) (ts : List SymTy) :
    splitPendingByTyDag R (.tuple vs) (.tuple ts) =
      let res := (vs.zip ts).map (fun p => splitPendingByTyDag R p.1 p.2)
      (.tuple (res.map Prod.fst), (res.map Prod.snd).flatten) := by
  have hmap := ovs_zip_attach_map_eq vs ts (fun x => splitPendingByTyDag R x.1.1 x.2)
    (splitPendingByTyDag R) (fun _ _ _ => rfl)
  rw [splitPendingByTyDag]; dsimp only; rw [hmap]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_splitPendingByTyDag_array_unfold (R : List RegionVar) (elemTy ty' : SymTy)
    (len : Nat) (vs : List SymVal) :
    splitPendingByTyDag R (.array elemTy vs) (.array ty' len) =
      let res := vs.map (fun v => splitPendingByTyDag R v ty')
      (.array elemTy (res.map Prod.fst), (res.map Prod.snd).flatten) := by
  have hmap := ovs_attach_map_eq vs (fun x => splitPendingByTyDag R x.1 ty')
    (fun v => splitPendingByTyDag R v ty') (fun _ _ => rfl)
  rw [splitPendingByTyDag]; dsimp only; rw [hmap]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_splitPendingByTyDag_slice_unfold (R : List RegionVar) (elemTy ty' : SymTy)
    (vs : List SymVal) :
    splitPendingByTyDag R (.slice elemTy vs) (.slice ty') =
      let res := vs.map (fun v => splitPendingByTyDag R v ty')
      (.slice elemTy (res.map Prod.fst), (res.map Prod.snd).flatten) := by
  have hmap := ovs_attach_map_eq vs (fun x => splitPendingByTyDag R x.1 ty')
    (fun v => splitPendingByTyDag R v ty') (fun _ _ => rfl)
  rw [splitPendingByTyDag]; dsimp only; rw [hmap]

private theorem ovs_splitPendingByTy_core (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar) :
    ∀ (v : SymVal) (ty : SymTy) (F : BorShrFracMap) (v_llbc : LLBCVal),
      v.canSplitPendingMut = true →
      splitPendingArgOK R v ty = true →
      SymBOrigTyOk env.krate Γ_symB v ty →
      (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) →
      OwnValLoanFrac env L Γ Γ_symB S γt F v ty v_llbc ⊢@{IProp GF}
        (∃ outerEs : List AbsProjEntry,
          ⌜valToAbsEntries? (splitPendingByTy R v ty).1 = some outerEs⌝ ∗
          InterpAbsEntries env L Γ Γ_symB S γt outerEs) ∗
        InterpAbsEntries env L Γ Γ_symB S γt (splitPendingByTy R v ty).2
  | .bool b, ty, F, v_llbc, _, hok, _, _ => by
    cases ty <;> try simp [splitPendingArgOK] at hok
    simp only [splitPendingByTy]
    iintro _
    isplitl []
    · iexists []; isplitr; · { ipureintro; rw [valToAbsEntries?] }; iapply (InterpAbsEntries_nil ..).mpr; itrivial
    · iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | .int it n, ty, F, v_llbc, _, hok, _, _ => by
    cases ty <;> try simp [splitPendingArgOK] at hok
    simp only [splitPendingByTy]
    iintro _
    isplitl []
    · iexists []; isplitr; · { ipureintro; rw [valToAbsEntries?] }; iapply (InterpAbsEntries_nil ..).mpr; itrivial
    · iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | .char c, ty, F, v_llbc, _, hok, _, _ => by
    cases ty <;> try simp [splitPendingArgOK] at hok
    simp only [splitPendingByTy]
    iintro _
    isplitl []
    · iexists []; isplitr; · { ipureintro; rw [valToAbsEntries?] }; iapply (InterpAbsEntries_nil ..).mpr; itrivial
    · iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | .fnDef fp, ty, F, v_llbc, _, hok, _, _ => by
    cases ty <;> try simp [splitPendingArgOK] at hok
    simp only [splitPendingByTy]
    iintro _
    isplitl []
    · iexists []; isplitr; · { ipureintro; rw [valToAbsEntries?] }; iapply (InterpAbsEntries_nil ..).mpr; itrivial
    · iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | .sym σ ty_s, ty, F, v_llbc, _, hok, _, _ => by
    have hsp : splitPendingByTy R (.sym σ ty_s) ty = (.sym σ ty_s, []) := by
      cases ty <;> simp [splitPendingByTy]
    rw [hsp]
    iintro _
    isplitl []
    · iexists []; isplitr; · { ipureintro; rw [valToAbsEntries?] }; iapply (InterpAbsEntries_nil ..).mpr; itrivial
    · iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | .loanMut ℓ ty_r, ty, F, v_llbc, _, _, _, _ => by
    have hsp : splitPendingByTy R (.loanMut ℓ ty_r) ty = (.loanMut ℓ ty_r, []) := by
      cases ty <;> simp [splitPendingByTy]
    rw [hsp]
    iintro _
    isplitl []
    · iexists [.loanMut ℓ ty_r]; isplitr; · { ipureintro; rw [valToAbsEntries?] }
      iapply (InterpAbsEntries_cons ..).mpr
      isplitl []; · { unfold InterpAbsEntry; itrivial }
      iapply (InterpAbsEntries_nil ..).mpr; itrivial
    · iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | .borrowShr ℓ ty_v, ty, F, v_llbc, _, hok, _, _ => by
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Mut => simp [splitPendingArgOK] at hok
      | Shared =>
        simp only [splitPendingArgOK, Bool.and_eq_true] at hok
        have hr : R.contains ρ' = true := hok.1.1
        have hsp : splitPendingByTy R (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared) =
            (.ignored (.ref ρ' ty' .Shared), [.borrowShr ℓ ty_v]) := by
          rw [splitPendingByTy]; simp only [hr, ↓reduceIte]
        rw [hsp]
        refine (OwnValLoanFrac_splitPendingByTy_linear_borrowShr env L Γ Γ_symB S γt F F
          ℓ ty_v ρ' ty' v_llbc).trans ?_
        iintro ⟨_, Hpipe⟩
        isplitl []
        · iexists []; isplitr; · { ipureintro; rw [valToAbsEntries?] }; iapply (InterpAbsEntries_nil ..).mpr; itrivial
        · iexact Hpipe
    | _ => simp [splitPendingArgOK] at hok
  | .symB σ ty_s, ty, F, v_llbc, _, _, hOrig, hnoIn => by
    have hsp : splitPendingByTy R (.symB σ ty_s) ty =
        (if ty.containsAnyRegion R then (.ignored ty, [.projBorrows σ ty (R.filter ty.containsRegion)])
         else (.symB σ ty, [])) := by
      cases ty <;> simp [splitPendingByTy]
    rw [hsp]
    refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ ty_s ty v_llbc).1.trans ?_
    iintro ⟨%e, %hget, Hval⟩
    rw [SymBOrigTyOk] at hOrig
    have horig : e.origTy = ty := hOrig e hget
    have hnone : e.innerSnap? = none := hnoIn σ e (by simp [SymVal.containsSymB]) hget
    cases hreg : ty.containsAnyRegion R
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hem : (ty.allRegions.eraseDups.filter (· != .erased)).isEmpty = true
      · isplitl []
        · iexists []; isplitr
          · ipureintro; rw [valToAbsEntries?]; simp only [hem, ↓reduceIte]
          · iapply (InterpAbsEntries_nil ..).mpr; itrivial
        · iapply (InterpAbsEntries_nil ..).mpr; itrivial
      · have hnem : (ty.allRegions.eraseDups.filter (· != .erased)).isEmpty = false :=
          Bool.eq_false_iff.mpr hem
        isplitl [Hval]
        · iexists [.projBorrows σ ty (ty.allRegions.eraseDups.filter (· != .erased))]
          isplitr
          · ipureintro; rw [valToAbsEntries?]; simp only [hnem, Bool.false_eq_true, ↓reduceIte]
          · iapply (InterpAbsEntries_cons ..).mpr
            isplitl [Hval]
            · unfold InterpAbsEntry; dsimp only; rw [hget]; dsimp only; rw [horig]
              isplitl [Hval]; · iapply OwnValLoanFrac_to_typedValShrTokBag; iexact Hval
              unfold symBInnerTokBag; rw [hnone]; itrivial
            · iapply (InterpAbsEntries_nil ..).mpr; itrivial
        · iapply (InterpAbsEntries_nil ..).mpr; itrivial
    · simp only [↓reduceIte]
      isplitl []
      · iexists []; isplitr; · { ipureintro; rw [valToAbsEntries?] }; iapply (InterpAbsEntries_nil ..).mpr; itrivial
      · iapply (InterpAbsEntries_cons ..).mpr
        isplitl [Hval]
        · unfold InterpAbsEntry; dsimp only; rw [hget]; dsimp only; rw [horig]
          isplitl [Hval]; · iapply OwnValLoanFrac_to_typedValShrTokBag; iexact Hval
          unfold symBInnerTokBag; rw [hnone]; itrivial
        · iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | .box w, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | box ty' =>
      cases v_llbc with
      | box p_heap inner_v =>
        simp only [SymVal.canSplitPendingMut] at hcan
        simp only [splitPendingArgOK] at hok
        have hOrig' : SymBOrigTyOk env.krate Γ_symB w ty' := by
          simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
        have hnoIn' : ∀ σ e, w.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none :=
          fun σ e h => hnoIn σ e (by simpa [SymVal.containsSymB] using h)
        rw [splitPendingByTy]; dsimp only
        refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F w ty' p_heap inner_v).1.trans ?_
        refine (ovs_splitPendingByTy_core env L Γ Γ_symB S γt R w ty' F.atInner inner_v hcan hok hOrig' hnoIn').trans ?_
        iintro ⟨⟨%outerEs, %hve, Hout⟩, Hpipe⟩
        isplitl [Hout]
        · iexists outerEs; isplitr; · { ipureintro; rw [valToAbsEntries?]; exact hve }; iexact Hout
        · iexact Hpipe
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => simp [splitPendingArgOK] at hok
  | .borrowMut ℓ w, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared => simp [splitPendingArgOK] at hok
      | Mut =>
        simp only [SymVal.canSplitPendingMut] at hcan
        simp only [splitPendingArgOK, Bool.and_eq_true] at hok
        have hOrig' : SymBOrigTyOk env.krate Γ_symB w ty' := by
          simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
        have hnoIn' : ∀ σ e, w.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none :=
          fun σ e h => hnoIn σ e (by simpa [SymVal.containsSymB] using h)
        rw [splitPendingByTy]; dsimp only; simp only [hok.1.1, ↓reduceIte]
        refine (ovs_OwnValLoanFrac_borrowMut_inner env L Γ Γ_symB S γt F ℓ w ρ' ty' v_llbc).trans ?_
        iintro ⟨%v_in, Hw⟩
        have hrec := ovs_splitPendingByTy_core env L Γ Γ_symB S γt R w ty' F.atInner v_in hcan hok.2 hOrig' hnoIn'
        icases hrec $$ Hw with ⟨⟨%outerEs, %hve, Hout⟩, _⟩
        isplitl [Hout]
        · iexists outerEs; isplitr; · { ipureintro; exact hve }; iexact Hout
        · iapply (InterpAbsEntries_cons ..).mpr
          isplitl []; · { unfold InterpAbsEntry; itrivial }
          iapply (InterpAbsEntries_nil ..).mpr; itrivial
    | _ => simp [splitPendingArgOK] at hok
  | .tuple vs, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | tuple ts =>
      cases v_llbc with
      | tuple vl =>
        cases hvs : vs with
        | nil =>
          subst hvs
          cases ts with
          | nil =>
            rw [ovs_splitPendingByTy_tuple_unfold]
            simp only [List.zip_nil_left, List.map_nil, List.flatten_nil]
            iintro _
            isplitl []
            · iexists []; isplitr
              · ipureintro; rw [ovs_valToAbsEntries_tuple_eq, valListToAbsEntries?.eq_def]
              · iapply (InterpAbsEntries_nil ..).mpr; itrivial
            · iapply (InterpAbsEntries_nil ..).mpr; itrivial
          | cons _ _ => simp [splitPendingArgOK] at hok
        | cons v vs' =>
          subst hvs
          cases ts with
          | nil => simp [splitPendingArgOK] at hok
          | cons t ts' =>
            cases vl with
            | nil =>
              refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (v :: vs') (t :: ts') []).1.trans ?_
              iintro ⟨%⟨_, hl⟩, _⟩; simp at hl
            | cons v_l vl' =>
              have hcan_split : v.canSplitPendingMut = true ∧ (SymVal.tuple vs').canSplitPendingMut = true := by
                rw [SymVal.canSplitPendingMut] at hcan
                simp only [List.all_eq_true, List.mem_attach, true_implies] at hcan
                exact ⟨hcan ⟨v, .head _⟩, by
                  rw [SymVal.canSplitPendingMut, List.all_eq_true]
                  rintro ⟨x, hx⟩ _; exact hcan ⟨x, .tail _ hx⟩⟩
              have hok_split : splitPendingArgOK R v t = true ∧
                  splitPendingArgOK R (.tuple vs') (.tuple ts') = true := by
                rw [splitPendingArgOK] at hok
                simp only [Bool.and_eq_true, List.length_cons, Nat.succ.injEq, beq_iff_eq,
                  List.all_eq_true] at hok
                have h0 := hok.2 (⟨v, .head _⟩, t) (by rw [List.attach_cons, List.zip_cons_cons]; exact .head _)
                refine ⟨h0, ?_⟩
                rw [splitPendingArgOK]; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
                refine ⟨hok.1, fun ⟨⟨x, hx⟩, y⟩ hxy => ?_⟩
                apply hok.2 (⟨x, .tail _ hx⟩, y)
                rw [List.attach_cons, List.zip_cons_cons, List.zip_map_left]
                exact .tail _ (List.mem_map.mpr ⟨(⟨x, hx⟩, y), hxy, rfl⟩)
              have hOrig_split : SymBOrigTyOk env.krate Γ_symB v t ∧
                  SymBOrigTyOk env.krate Γ_symB (.tuple vs') (.tuple ts') := by
                have hOrig' : SymBOrigTyOkList env.krate Γ_symB (v :: vs') (t :: ts') := by
                  simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
                rw [SymBOrigTyOkList.eq_def] at hOrig'; dsimp only at hOrig'
                exact ⟨hOrig'.1, by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'.2⟩
              refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (v :: vs') (t :: ts') (v_l :: vl')).1.trans ?_
              iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
              simp only [List.length_cons, Nat.succ.injEq] at hl1 hl2
              icases (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F 0 v vs' t ts' v_l vl').mp $$
                Hlist with ⟨Hhd, Htl⟩
              ihave Hsh := ovs_OwnValLoanFracList_shift env L Γ Γ_symB S γt F 0 vs' ts' vl' $$ Htl
              ihave Htail_tup := (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt (ovsShiftFrac 1 F)
                vs' ts' vl').mpr $$ [Hsh]
              · isplitr; · { ipureintro; exact ⟨hl1, hl2⟩ }; iexact Hsh
              have hnoIn_split : (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) ∧
                  (∀ σ e, (SymVal.tuple vs').containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) :=
                ⟨fun σ e hs => hnoIn σ e (by
                    simp only [SymVal.containsSymB]
                    exact List.any_eq_true.mpr ⟨⟨v, .head _⟩, List.mem_attach _ _, hs⟩),
                  fun σ e hs => hnoIn σ e (by
                    simp only [SymVal.containsSymB, List.any_eq_true] at hs ⊢
                    obtain ⟨⟨x, hx⟩, _, hxs⟩ := hs
                    exact ⟨⟨x, .tail _ hx⟩, List.mem_attach _ _, hxs⟩)⟩
              have hrec_hd := ovs_splitPendingByTy_core env L Γ Γ_symB S γt R v t (F.atIdx 0) v_l
                hcan_split.1 hok_split.1 hOrig_split.1 hnoIn_split.1
              have hrec_tl := ovs_splitPendingByTy_core env L Γ Γ_symB S γt R (.tuple vs') (.tuple ts')
                (ovsShiftFrac 1 F) (.tuple vl') hcan_split.2 hok_split.2 hOrig_split.2 hnoIn_split.2
              icases hrec_hd $$ Hhd with ⟨⟨%es0, %hve0, Hout0⟩, Hpipe0⟩
              icases hrec_tl $$ Htail_tup with ⟨⟨%es_tl, %hve_tl, Hout_tl⟩, Hpipe_tl⟩
              rw [ovs_splitPendingByTy_tuple_unfold]
              rw [ovs_splitPendingByTy_tuple_unfold] at hve_tl
              irevert Hpipe_tl; rw [ovs_splitPendingByTy_tuple_unfold]; iintro Hpipe_tl
              simp only [List.zip_cons_cons, List.map_cons, List.flatten_cons]
              isplitl [Hout0 Hout_tl]
              · iexists (es0 ++ es_tl)
                isplitr
                · ipureintro
                  rw [ovs_valToAbsEntries_tuple_eq]
                  rw [ovs_valToAbsEntries_tuple_eq] at hve_tl
                  rw [valListToAbsEntries?.eq_def]
                  simp only [hve0, List.map_map, Function.comp_def] at hve_tl ⊢
                  rw [hve_tl]; rfl
                · iapply (InterpAbsEntries_append ..).mpr; iframe Hout0 Hout_tl
              · iapply (InterpAbsEntries_append ..).mpr; iframe Hpipe0 Hpipe_tl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => simp [splitPendingArgOK] at hok
  | .array elemTy vs, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | array ty' len =>
      cases v_llbc with
      | array vl =>
        cases hvs : vs with
        | nil =>
          subst hvs
          rw [ovs_splitPendingByTy_array_unfold]
          simp only [List.map_nil, List.flatten_nil]
          iintro _
          isplitl []
          · iexists []; isplitr
            · ipureintro; rw [ovs_valToAbsEntries_array_eq, valListToAbsEntries?.eq_def]
            · iapply (InterpAbsEntries_nil ..).mpr; itrivial
          · iapply (InterpAbsEntries_nil ..).mpr; itrivial
        | cons v vs' =>
          subst hvs
          cases vl with
          | nil =>
            refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy ty' (v :: vs') len []).1.trans ?_
            iintro ⟨%⟨_, hl⟩, _⟩; simp at hl
          | cons v_l vl' =>
            have hcan_split : v.canSplitPendingMut = true ∧ (SymVal.array elemTy vs').canSplitPendingMut = true := by
              rw [SymVal.canSplitPendingMut] at hcan
              simp only [List.all_eq_true, List.mem_attach, true_implies] at hcan
              exact ⟨hcan ⟨v, .head _⟩, by
                rw [SymVal.canSplitPendingMut, List.all_eq_true]
                rintro ⟨x, hx⟩ _; exact hcan ⟨x, .tail _ hx⟩⟩
            have hok_split : splitPendingArgOK R v ty' = true ∧
                splitPendingArgOK R (.array elemTy vs') (.array ty' vs'.length) = true := by
              rw [splitPendingArgOK] at hok
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach, true_implies] at hok
              refine ⟨hok.2 ⟨v, .head _⟩, ?_⟩
              rw [splitPendingArgOK]; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
                List.mem_attach, true_implies]
              exact ⟨trivial, fun ⟨x, hx⟩ => hok.2 ⟨x, .tail _ hx⟩⟩
            have hOrig_split : SymBOrigTyOk env.krate Γ_symB v ty' ∧
                SymBOrigTyOk env.krate Γ_symB (.array elemTy vs') (.array ty' vs'.length) := by
              have hOrig' : SymBOrigTyOkList env.krate Γ_symB (v :: vs') (List.replicate (v :: vs').length ty') := by
                simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
              rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hOrig'; dsimp only at hOrig'
              exact ⟨hOrig'.1, by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'.2⟩
            refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy ty' (v :: vs') len (v_l :: vl')).1.trans ?_
            iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
            simp only [List.length_cons, Nat.succ.injEq] at hl1 hl2
            irevert Hlist; rw [List.length_cons, List.replicate_succ]; iintro Hlist
            icases (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F 0 v vs' ty'
              (List.replicate vs'.length ty') v_l vl').mp $$ Hlist with ⟨Hhd, Htl⟩
            ihave Hsh := ovs_OwnValLoanFracList_shift env L Γ Γ_symB S γt F 0 vs'
              (List.replicate vs'.length ty') vl' $$ Htl
            ihave Htail_arr := (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt (ovsShiftFrac 1 F)
              elemTy ty' vs' vs'.length vl').mpr $$ [Hsh]
            · isplitr; · { ipureintro; exact ⟨rfl, hl2⟩ }; iexact Hsh
            have hnoIn_split : (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) ∧
                (∀ σ e, (SymVal.array elemTy vs').containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) :=
              ⟨fun σ e hs => hnoIn σ e (by
                  simp only [SymVal.containsSymB]
                  exact List.any_eq_true.mpr ⟨⟨v, .head _⟩, List.mem_attach _ _, hs⟩),
                fun σ e hs => hnoIn σ e (by
                  simp only [SymVal.containsSymB, List.any_eq_true] at hs ⊢
                  obtain ⟨⟨x, hx⟩, _, hxs⟩ := hs
                  exact ⟨⟨x, .tail _ hx⟩, List.mem_attach _ _, hxs⟩)⟩
            have hrec_hd := ovs_splitPendingByTy_core env L Γ Γ_symB S γt R v ty' (F.atIdx 0) v_l
              hcan_split.1 hok_split.1 hOrig_split.1 hnoIn_split.1
            have hrec_tl := ovs_splitPendingByTy_core env L Γ Γ_symB S γt R (.array elemTy vs')
              (.array ty' vs'.length) (ovsShiftFrac 1 F) (.array vl') hcan_split.2 hok_split.2 hOrig_split.2 hnoIn_split.2
            icases hrec_hd $$ Hhd with ⟨⟨%es0, %hve0, Hout0⟩, Hpipe0⟩
            icases hrec_tl $$ Htail_arr with ⟨⟨%es_tl, %hve_tl, Hout_tl⟩, Hpipe_tl⟩
            rw [ovs_splitPendingByTy_array_unfold]
            rw [ovs_splitPendingByTy_array_unfold] at hve_tl
            irevert Hpipe_tl; rw [ovs_splitPendingByTy_array_unfold]; iintro Hpipe_tl
            simp only [List.map_cons, List.flatten_cons]
            isplitl [Hout0 Hout_tl]
            · iexists (es0 ++ es_tl)
              isplitr
              · ipureintro
                rw [ovs_valToAbsEntries_array_eq]
                rw [ovs_valToAbsEntries_array_eq] at hve_tl
                rw [valListToAbsEntries?.eq_def]
                simp only [hve0, List.map_map, Function.comp_def] at hve_tl ⊢
                rw [hve_tl]; rfl
              · iapply (InterpAbsEntries_append ..).mpr; iframe Hout0 Hout_tl
            · iapply (InterpAbsEntries_append ..).mpr; iframe Hpipe0 Hpipe_tl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => simp [splitPendingArgOK] at hok
  | .slice elemTy vs, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | slice ty' =>
      cases v_llbc with
      | slice vl =>
        cases hvs : vs with
        | nil =>
          subst hvs
          rw [ovs_splitPendingByTy_slice_unfold]
          simp only [List.map_nil, List.flatten_nil]
          iintro _
          isplitl []
          · iexists []; isplitr
            · ipureintro; rw [ovs_valToAbsEntries_slice_eq, valListToAbsEntries?.eq_def]
            · iapply (InterpAbsEntries_nil ..).mpr; itrivial
          · iapply (InterpAbsEntries_nil ..).mpr; itrivial
        | cons v vs' =>
          subst hvs
          cases vl with
          | nil =>
            refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy ty' (v :: vs') []).1.trans ?_
            iintro ⟨%hl, _⟩; simp at hl
          | cons v_l vl' =>
            have hcan_split : v.canSplitPendingMut = true ∧ (SymVal.slice elemTy vs').canSplitPendingMut = true := by
              rw [SymVal.canSplitPendingMut] at hcan
              simp only [List.all_eq_true, List.mem_attach, true_implies] at hcan
              exact ⟨hcan ⟨v, .head _⟩, by
                rw [SymVal.canSplitPendingMut, List.all_eq_true]
                rintro ⟨x, hx⟩ _; exact hcan ⟨x, .tail _ hx⟩⟩
            have hok_split : splitPendingArgOK R v ty' = true ∧
                splitPendingArgOK R (.slice elemTy vs') (.slice ty') = true := by
              rw [splitPendingArgOK] at hok
              simp only [List.all_eq_true, List.mem_attach, true_implies] at hok
              refine ⟨hok ⟨v, .head _⟩, ?_⟩
              rw [splitPendingArgOK]; simp only [List.all_eq_true, List.mem_attach, true_implies]
              exact fun ⟨x, hx⟩ => hok ⟨x, .tail _ hx⟩
            have hOrig_split : SymBOrigTyOk env.krate Γ_symB v ty' ∧
                SymBOrigTyOk env.krate Γ_symB (.slice elemTy vs') (.slice ty') := by
              have hOrig' : SymBOrigTyOkList env.krate Γ_symB (v :: vs') (List.replicate (v :: vs').length ty') := by
                simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
              rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hOrig'; dsimp only at hOrig'
              exact ⟨hOrig'.1, by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'.2⟩
            refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy ty' (v :: vs') (v_l :: vl')).1.trans ?_
            iintro ⟨%hl, Hlist⟩
            simp only [List.length_cons, Nat.succ.injEq] at hl
            irevert Hlist; rw [List.length_cons, List.replicate_succ]; iintro Hlist
            icases (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F 0 v vs' ty'
              (List.replicate vs'.length ty') v_l vl').mp $$ Hlist with ⟨Hhd, Htl⟩
            ihave Hsh := ovs_OwnValLoanFracList_shift env L Γ Γ_symB S γt F 0 vs'
              (List.replicate vs'.length ty') vl' $$ Htl
            ihave Htail_sl := (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt (ovsShiftFrac 1 F)
              elemTy ty' vs' vl').mpr $$ [Hsh]
            · isplitr; · { ipureintro; exact hl }; iexact Hsh
            have hnoIn_split : (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) ∧
                (∀ σ e, (SymVal.slice elemTy vs').containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) :=
              ⟨fun σ e hs => hnoIn σ e (by
                  simp only [SymVal.containsSymB]
                  exact List.any_eq_true.mpr ⟨⟨v, .head _⟩, List.mem_attach _ _, hs⟩),
                fun σ e hs => hnoIn σ e (by
                  simp only [SymVal.containsSymB, List.any_eq_true] at hs ⊢
                  obtain ⟨⟨x, hx⟩, _, hxs⟩ := hs
                  exact ⟨⟨x, .tail _ hx⟩, List.mem_attach _ _, hxs⟩)⟩
            have hrec_hd := ovs_splitPendingByTy_core env L Γ Γ_symB S γt R v ty' (F.atIdx 0) v_l
              hcan_split.1 hok_split.1 hOrig_split.1 hnoIn_split.1
            have hrec_tl := ovs_splitPendingByTy_core env L Γ Γ_symB S γt R (.slice elemTy vs')
              (.slice ty') (ovsShiftFrac 1 F) (.slice vl') hcan_split.2 hok_split.2 hOrig_split.2 hnoIn_split.2
            icases hrec_hd $$ Hhd with ⟨⟨%es0, %hve0, Hout0⟩, Hpipe0⟩
            icases hrec_tl $$ Htail_sl with ⟨⟨%es_tl, %hve_tl, Hout_tl⟩, Hpipe_tl⟩
            rw [ovs_splitPendingByTy_slice_unfold]
            rw [ovs_splitPendingByTy_slice_unfold] at hve_tl
            irevert Hpipe_tl; rw [ovs_splitPendingByTy_slice_unfold]; iintro Hpipe_tl
            simp only [List.map_cons, List.flatten_cons]
            isplitl [Hout0 Hout_tl]
            · iexists (es0 ++ es_tl)
              isplitr
              · ipureintro
                rw [ovs_valToAbsEntries_slice_eq]
                rw [ovs_valToAbsEntries_slice_eq] at hve_tl
                rw [valListToAbsEntries?.eq_def]
                simp only [hve0, List.map_map, Function.comp_def] at hve_tl ⊢
                rw [hve_tl]; rfl
              · iapply (InterpAbsEntries_append ..).mpr; iframe Hout0 Hout_tl
            · iapply (InterpAbsEntries_append ..).mpr; iframe Hpipe0 Hpipe_tl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => simp [splitPendingArgOK] at hok
  | .boxDerefPtr _ _, _, _, _, _, hok, _, _ | .variant _ _ _ _, _, _, _, _, hok, _, _ => by
    simp [splitPendingArgOK] at hok
  | .bot _, _, _, _, hcan, _, _, _ | .loanShr _ _, _, _, _, hcan, _, _, _
  | .borrowRes _ _, _, _, _, hcan, _, _, _ | .ignored _, _, _, _, hcan, _, _, _ => by
    simp [SymVal.canSplitPendingMut] at hcan
  | .borrowFake _, ty, _, _, _, hok, _, _ => by cases ty <;> simp [splitPendingArgOK] at hok
termination_by v _ _ _ => sizeOf v
decreasing_by
  all_goals (try subst_vars)
  all_goals simp_wf
  all_goals omega

/-- `splitPendingByTy` resource splitting (`ReorgOne.splitPendingMutBorrow`):
    splits `OwnValLoanFrac` at `(v_inner, ty_in)` into `InterpAbsEntries` for `outerEs`
    (`valToAbsEntries? (splitPendingByTy R v_inner ty_in).1 = some outerEs`) and `pipeEntries`. -/
theorem OwnValLoanFrac_splitPendingByTy_abs (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (R : List RegionVar) (v_inner : SymVal) (ty_in : SymTy) (v_llbc : LLBCVal)
    (outerEs : List AbsProjEntry)
    (hcan : v_inner.canSplitPendingMut = true)
    (hok : splitPendingArgOK R v_inner ty_in = true)
    (hOrig : SymBOrigTyOk env.krate Γ_symB v_inner ty_in)
    (hnoIn : ∀ σ e, v_inner.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none)
    (hve : valToAbsEntries? (splitPendingByTy R v_inner ty_in).1 = some outerEs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_inner ty_in v_llbc ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt outerEs ∗
        InterpAbsEntries env L Γ Γ_symB S γt (splitPendingByTy R v_inner ty_in).2 := by
  refine (ovs_splitPendingByTy_core env L Γ Γ_symB S γt R v_inner ty_in F v_llbc hcan hok hOrig hnoIn).trans ?_
  iintro ⟨⟨%es', %hve', Hout⟩, Hpipe⟩
  rw [hve] at hve'; cases hve'
  iframe Hout Hpipe

/-- Packaged `OwnValSplitProj` wrapper for `ReorgSoundSplitPending`. -/
abbrev OwnValSplitProj := @OwnValLoanFrac_splitPendingByTy_abs

private theorem ovs_bigSepL_targets_emp (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (targets : List SplitPendingTarget)
    (f : SplitPendingTarget → List AbsProjEntry)
    (hemp : ∀ t ∈ targets, ⊢@{IProp GF} InterpAbsEntries env L Γ Γ_symB S γt (f t)) :
    ⊢@{IProp GF} [∗list] t ∈ targets, InterpAbsEntries env L Γ Γ_symB S γt (f t) := by
  induction targets with
  | nil => iapply BigSepL.bigSepL_nil.mpr; itrivial
  | cons t ts ih =>
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl []
    · iapply (hemp t (.head _))
    · iapply (ih (fun t' ht' => hemp t' (.tail _ ht')))

private theorem ovs_bigSepL_disjoint_borrowShr (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓ : LLBC.Loan) (ty_v ty' : SymTy)
    (ρ' : RegionVar) :
    ∀ targets : List SplitPendingTarget,
      targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg) →
      InterpAbsEntry env L Γ Γ_symB S γt (.borrowShr ℓ ty_v) ⊢@{IProp GF}
        [∗list] t ∈ targets,
          InterpAbsEntries env L Γ Γ_symB S γt
            (splitPendingByTyDag t.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2
  | [], _ => by iintro _; iapply BigSepL.bigSepL_nil.mpr; itrivial
  | t :: ts, hp => by
    rw [List.pairwise_cons] at hp
    iintro H
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    by_cases hc : t.R_reg.contains ρ' = true
    · have hsp : splitPendingByTyDag t.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared) =
          (.ignored (.ref ρ' ty' .Shared), [.borrowShr ℓ ty_v]) := by
        rw [splitPendingByTyDag]; simp only [hc, ↓reduceIte]
      isplitl [H]
      · rw [hsp]; iapply (InterpAbsEntries_cons ..).mpr
        isplitl [H]; · iexact H
        iapply (InterpAbsEntries_nil ..).mpr; itrivial
      · iapply (ovs_bigSepL_targets_emp env L Γ Γ_symB S γt ts _)
        intro t' hmem
        have hnc : t'.R_reg.contains ρ' = false := by
          cases hc' : t'.R_reg.contains ρ' with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc') (hp.1 t' hmem (List.contains_iff_mem.mp hc))
        have hsp' : (splitPendingByTyDag t'.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2 = [] := by
          rw [splitPendingByTyDag]; simp only [hnc, Bool.false_eq_true, ↓reduceIte]
        rw [hsp']; iapply (InterpAbsEntries_nil ..).mpr; itrivial
    · have hnc : t.R_reg.contains ρ' = false := Bool.eq_false_iff.mpr hc
      have hsp : (splitPendingByTyDag t.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2 = [] := by
        rw [splitPendingByTyDag]; simp only [hnc, Bool.false_eq_true, ↓reduceIte]
      isplitl []
      · rw [hsp]; iapply (InterpAbsEntries_nil ..).mpr; itrivial
      · iapply (ovs_bigSepL_disjoint_borrowShr env L Γ Γ_symB S γt ℓ ty_v ty' ρ' ts hp.2); iexact H

private theorem ovs_bigSepL_targets_mono (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (f₁ f₂ : SplitPendingTarget → List AbsProjEntry)
    (hmono : ∀ t, InterpAbsEntries env L Γ Γ_symB S γt (f₁ t) ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt (f₂ t)) :
    ∀ targets : List SplitPendingTarget,
      ([∗list] t ∈ targets, InterpAbsEntries env L Γ Γ_symB S γt (f₁ t)) ⊢@{IProp GF}
        [∗list] t ∈ targets, InterpAbsEntries env L Γ Γ_symB S γt (f₂ t)
  | [] => BigSepL.bigSepL_nil.1.trans BigSepL.bigSepL_nil.2
  | t :: ts => by
    iintro H
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hh, Ht⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hh]
    · iapply (hmono t); iexact Hh
    · iapply (ovs_bigSepL_targets_mono env L Γ Γ_symB S γt f₁ f₂ hmono ts); iexact Ht

private theorem ovs_bigSepL_targets_append (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (f₁ f₂ : SplitPendingTarget → List AbsProjEntry) :
    ∀ targets : List SplitPendingTarget,
      ([∗list] t ∈ targets, InterpAbsEntries env L Γ Γ_symB S γt (f₁ t)) ∗
      ([∗list] t ∈ targets, InterpAbsEntries env L Γ Γ_symB S γt (f₂ t)) ⊢@{IProp GF}
        [∗list] t ∈ targets, InterpAbsEntries env L Γ Γ_symB S γt (f₁ t ++ f₂ t)
  | [] => by iintro ⟨_, _⟩; iapply BigSepL.bigSepL_nil.mpr; itrivial
  | t :: ts => by
    iintro ⟨H1, H2⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H1 with ⟨H1h, H1t⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H2 with ⟨H2h, H2t⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [H1h H2h]
    · iapply (InterpAbsEntries_append ..).mpr; iframe H1h H2h
    · iapply (ovs_bigSepL_targets_append env L Γ Γ_symB S γt f₁ f₂ ts); iframe H1t H2t

private theorem ovs_bigSepL_symB_targets (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (σ : SymId) (ty_s ty : SymTy)
    {e : SymBValEntry} (hget : Γ_symB.get? σ = some e) (hnone : e.innerSnap? = none) :
    ∀ targets : List SplitPendingTarget,
      ([∗list] t ∈ targets,
        typedValShrTokBag env.krate L S γt (t.R_reg.filter ty.containsRegion) e.fracMap e.valSym e.origTy) ⊢@{IProp GF}
        [∗list] t ∈ targets,
          InterpAbsEntries env L Γ Γ_symB S γt (splitPendingByTyDag t.R_reg (.symB σ ty_s) ty).2
  | [] => BigSepL.bigSepL_nil.1.trans BigSepL.bigSepL_nil.2
  | t :: ts => by
    iintro H
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hh, Ht⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    have hsp : splitPendingByTyDag t.R_reg (.symB σ ty_s) ty =
        (if ty.containsAnyRegion t.R_reg then (.ignored ty, [.projBorrows σ ty (t.R_reg.filter ty.containsRegion)])
         else (.symB σ ty, [])) := by
      cases ty <;> simp [splitPendingByTyDag]
    isplitl [Hh]
    · rw [hsp]; split
      · iapply (InterpAbsEntries_cons ..).mpr
        isplitl [Hh]
        · unfold InterpAbsEntry; dsimp only; rw [hget]; dsimp only
          isplitl [Hh]; · iexact Hh
          unfold symBInnerTokBag; rw [hnone]; itrivial
        · iapply (InterpAbsEntries_nil ..).mpr; itrivial
      · iapply (InterpAbsEntries_nil ..).mpr; itrivial
    · iapply (ovs_bigSepL_symB_targets env L Γ Γ_symB S γt σ ty_s ty hget hnone ts); iexact Ht

private theorem ovs_splitPendingByTyDag_multi_core (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (targets : List SplitPendingTarget)
    (hdisj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg)) :
    ∀ (v : SymVal) (ty : SymTy) (F : BorShrFracMap) (v_llbc : LLBCVal),
      v.canSplitPendingMut = true →
      splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v ty = true →
      SymBOrigTyOk env.krate Γ_symB v ty →
      (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) →
      OwnValLoanFrac env L Γ Γ_symB S γt F v ty v_llbc ⊢@{IProp GF}
        (∃ outerEs : List AbsProjEntry,
          ⌜valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v ty).1 =
            some outerEs⌝ ∗
          InterpAbsEntries env L Γ Γ_symB S γt outerEs) ∗
        ([∗list] t ∈ targets, InterpAbsEntries env L Γ Γ_symB S γt (splitPendingByTyDag t.R_reg v ty).2)
  | .bool b, ty, _, _, _, hok, _, _ => by
    cases ty <;> try simp [splitPendingArgOKDag] at hok
    simp only [splitPendingByTyDag]; iintro _; isplitl []
    · iexists []; isplitr; · { ipureintro; rw [valToAbsEntries?] }; iapply (InterpAbsEntries_nil ..).mpr; itrivial
    · iapply (ovs_bigSepL_targets_emp env L Γ Γ_symB S γt targets _); intro _ _; iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | .int it n, ty, _, _, _, hok, _, _ => by
    cases ty <;> try simp [splitPendingArgOKDag] at hok
    simp only [splitPendingByTyDag]; iintro _; isplitl []
    · iexists []; isplitr; · { ipureintro; rw [valToAbsEntries?] }; iapply (InterpAbsEntries_nil ..).mpr; itrivial
    · iapply (ovs_bigSepL_targets_emp env L Γ Γ_symB S γt targets _); intro _ _; iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | .char c, ty, _, _, _, hok, _, _ => by
    cases ty <;> try simp [splitPendingArgOKDag] at hok
    simp only [splitPendingByTyDag]; iintro _; isplitl []
    · iexists []; isplitr; · { ipureintro; rw [valToAbsEntries?] }; iapply (InterpAbsEntries_nil ..).mpr; itrivial
    · iapply (ovs_bigSepL_targets_emp env L Γ Γ_symB S γt targets _); intro _ _; iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | .fnDef fp, ty, _, _, _, hok, _, _ => by
    cases ty <;> try simp [splitPendingArgOKDag] at hok
    simp only [splitPendingByTyDag]; iintro _; isplitl []
    · iexists []; isplitr; · { ipureintro; rw [valToAbsEntries?] }; iapply (InterpAbsEntries_nil ..).mpr; itrivial
    · iapply (ovs_bigSepL_targets_emp env L Γ Γ_symB S γt targets _); intro _ _; iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | .sym σ ty_s, ty, _, _, _, _, _, _ => by
    have hsp (R' : List RegionVar) : splitPendingByTyDag R' (.sym σ ty_s) ty = (.sym σ ty_s, []) := by
      cases ty <;> simp [splitPendingByTyDag]
    rw [hsp]; iintro _; isplitl []
    · iexists []; isplitr; · { ipureintro; rw [valToAbsEntries?] }; iapply (InterpAbsEntries_nil ..).mpr; itrivial
    · iapply (ovs_bigSepL_targets_emp env L Γ Γ_symB S γt targets _)
      intro t _; rw [hsp t.R_reg]; iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | .loanMut ℓ ty_r, ty, _, _, _, _, _, _ => by
    have hsp (R' : List RegionVar) : splitPendingByTyDag R' (.loanMut ℓ ty_r) ty = (.loanMut ℓ ty_r, []) := by
      cases ty <;> simp [splitPendingByTyDag]
    rw [hsp]; iintro _; isplitl []
    · iexists [.loanMut ℓ ty_r]; isplitr; · { ipureintro; rw [valToAbsEntries?] }
      iapply (InterpAbsEntries_cons ..).mpr; isplitl []; · { unfold InterpAbsEntry; itrivial }
      iapply (InterpAbsEntries_nil ..).mpr; itrivial
    · iapply (ovs_bigSepL_targets_emp env L Γ Γ_symB S γt targets _)
      intro t _; rw [hsp t.R_reg]; iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | .borrowShr ℓ ty_v, ty, F, v_llbc, _, hok, _, _ => by
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Mut => simp [splitPendingArgOKDag] at hok
      | Shared =>
        simp only [splitPendingArgOKDag, Bool.and_eq_true] at hok
        have hr : (targets.flatMap SplitPendingTarget.R_reg).contains ρ' = true := hok.1.1
        have hsp : splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg)
            (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared) =
            (.ignored (.ref ρ' ty' .Shared), [.borrowShr ℓ ty_v]) := by
          rw [splitPendingByTyDag]; simp only [hr, ↓reduceIte]
        rw [hsp]
        refine (ovs_OwnValLoanFrac_to_borrowShr_entry env L Γ Γ_symB S γt F ℓ ty_v
          (.ref ρ' ty' .Shared) v_llbc).trans ?_
        iintro H; isplitl []
        · iexists []; isplitr; · { ipureintro; rw [valToAbsEntries?] }; iapply (InterpAbsEntries_nil ..).mpr; itrivial
        · iapply (ovs_bigSepL_disjoint_borrowShr env L Γ Γ_symB S γt ℓ ty_v ty' ρ' targets hdisj); iexact H
    | _ => simp [splitPendingArgOKDag] at hok
  | .symB σ ty_s, ty, F, v_llbc, _, _, hOrig, hnoIn => by
    have hsp (R' : List RegionVar) : splitPendingByTyDag R' (.symB σ ty_s) ty =
        (if ty.containsAnyRegion R' then (.ignored ty, [.projBorrows σ ty (R'.filter ty.containsRegion)])
         else (.symB σ ty, [])) := by
      cases ty <;> simp [splitPendingByTyDag]
    rw [hsp]
    refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ ty_s ty v_llbc).1.trans ?_
    iintro ⟨%e, %hget, Hval⟩
    rw [SymBOrigTyOk] at hOrig
    have horig : e.origTy = ty := hOrig e hget
    have hnone : e.innerSnap? = none := hnoIn σ e (by simp [SymVal.containsSymB]) hget
    cases hreg : ty.containsAnyRegion (targets.flatMap SplitPendingTarget.R_reg)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hemp_pipe : ∀ t ∈ targets,
          ⊢@{IProp GF} InterpAbsEntries env L Γ Γ_symB S γt (splitPendingByTyDag t.R_reg (.symB σ ty_s) ty).2 := by
        intro t ht
        have htreg : ty.containsAnyRegion t.R_reg = false := Bool.eq_false_iff.mpr fun hm => by
          simp only [SymTy.containsAnyRegion, List.any_eq_true] at hm
          rcases hm with ⟨r, hr, hcr⟩
          have hall : ty.containsAnyRegion (targets.flatMap SplitPendingTarget.R_reg) = true := by
            simp only [SymTy.containsAnyRegion, List.any_eq_true, List.mem_flatMap]
            exact ⟨r, ⟨t, ht, hr⟩, hcr⟩
          rw [hall] at hreg; cases hreg
        rw [hsp t.R_reg]; simp only [htreg, Bool.false_eq_true, ↓reduceIte]
        iapply (InterpAbsEntries_nil ..).mpr; itrivial
      by_cases hem : (ty.allRegions.eraseDups.filter (· != .erased)).isEmpty = true
      · isplitl []
        · iexists []; isplitr
          · ipureintro; rw [valToAbsEntries?]; simp only [hem, ↓reduceIte]
          · iapply (InterpAbsEntries_nil ..).mpr; itrivial
        · iapply (ovs_bigSepL_targets_emp env L Γ Γ_symB S γt targets _ hemp_pipe)
      · have hnem : (ty.allRegions.eraseDups.filter (· != .erased)).isEmpty = false :=
          Bool.eq_false_iff.mpr hem
        isplitl [Hval]
        · iexists [.projBorrows σ ty (ty.allRegions.eraseDups.filter (· != .erased))]
          isplitr
          · ipureintro; rw [valToAbsEntries?]; simp only [hnem, Bool.false_eq_true, ↓reduceIte]
          · iapply (InterpAbsEntries_cons ..).mpr
            isplitl [Hval]
            · unfold InterpAbsEntry; dsimp only; rw [hget]; dsimp only; rw [horig]
              isplitl [Hval]; · iapply OwnValLoanFrac_to_typedValShrTokBag; iexact Hval
              unfold symBInnerTokBag; rw [hnone]; itrivial
            · iapply (InterpAbsEntries_nil ..).mpr; itrivial
        · iapply (ovs_bigSepL_targets_emp env L Γ Γ_symB S γt targets _ hemp_pipe)
    · simp only [↓reduceIte]
      isplitl []
      · iexists []; isplitr; · { ipureintro; rw [valToAbsEntries?] }; iapply (InterpAbsEntries_nil ..).mpr; itrivial
      · have hdisj_regs : (targets.map fun t => t.R_reg.filter ty.containsRegion).Pairwise List.Disjoint :=
          List.pairwise_map.mpr (hdisj.imp fun h r hr1 hr2 =>
            h (List.mem_filter.mp hr1).1 (List.mem_filter.mp hr2).1)
        have hbag_all : OwnValLoanFrac env L Γ Γ_symB S γt e.fracMap e.valSym ty v_llbc ⊢@{IProp GF}
            [∗list] t ∈ targets,
              typedValShrTokBag env.krate L S γt (t.R_reg.filter ty.containsRegion)
                e.fracMap e.valSym e.origTy := by
          refine (OwnValLoanFrac_to_typedValShrTokBag env L Γ Γ_symB S γt
            (targets.map fun t => t.R_reg.filter ty.containsRegion).flatten e.fracMap e.valSym ty v_llbc).trans ?_
          refine (typedValShrTokBag_split_pairwise env.krate L S γt e.fracMap e.valSym ty
            (targets.map fun t => t.R_reg.filter ty.containsRegion) hdisj_regs).1.trans ?_
          rw [BigSepL.bigSepL_map]
          rw [show (fun t : SplitPendingTarget =>
              typedValShrTokBag env.krate L S γt (t.R_reg.filter ty.containsRegion) e.fracMap e.valSym ty) =
              (fun t : SplitPendingTarget =>
              typedValShrTokBag env.krate L S γt (t.R_reg.filter ty.containsRegion) e.fracMap e.valSym e.origTy) from
            funext fun _ => congrArg _ horig.symm]
        iapply (ovs_bigSepL_symB_targets env L Γ Γ_symB S γt σ ty_s ty hget hnone targets)
        iapply hbag_all; iexact Hval
  | .box w, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | box ty' =>
      cases v_llbc with
      | box p_heap inner_v =>
        simp only [SymVal.canSplitPendingMut] at hcan; simp only [splitPendingArgOKDag] at hok
        have hOrig' : SymBOrigTyOk env.krate Γ_symB w ty' := by
          simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
        have hnoIn' : ∀ σ e, w.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none :=
          fun σ e h => hnoIn σ e (by simpa [SymVal.containsSymB] using h)
        have hbox (R' : List RegionVar) : splitPendingByTyDag R' (.box w) (.box ty') =
            ((splitPendingByTyDag R' w ty').1.box, (splitPendingByTyDag R' w ty').2) := by
          rw [splitPendingByTyDag]
        rw [hbox]
        refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F w ty' p_heap inner_v).1.trans ?_
        refine (ovs_splitPendingByTyDag_multi_core env L Γ Γ_symB S γt targets hdisj w ty'
          F.atInner inner_v hcan hok hOrig' hnoIn').trans ?_
        iintro ⟨⟨%outerEs, %hve, Hout⟩, Hpipe⟩
        isplitl [Hout]
        · iexists outerEs; isplitr; · { ipureintro; rw [valToAbsEntries?]; exact hve }; iexact Hout
        · iapply (ovs_bigSepL_targets_mono env L Γ Γ_symB S γt
            (fun t => (splitPendingByTyDag t.R_reg w ty').2)
            (fun t => (splitPendingByTyDag t.R_reg (.box w) (.box ty')).2)
            (fun t => by rw [hbox t.R_reg]) targets)
          iexact Hpipe
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => simp [splitPendingArgOKDag] at hok
  | .borrowMut ℓ w, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared => simp [splitPendingArgOKDag] at hok
      | Mut =>
        simp only [SymVal.canSplitPendingMut] at hcan; simp only [splitPendingArgOKDag, Bool.and_eq_true] at hok
        have hOrig' : SymBOrigTyOk env.krate Γ_symB w ty' := by
          simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
        have hnoIn' : ∀ σ e, w.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none :=
          fun σ e h => hnoIn σ e (by simpa [SymVal.containsSymB] using h)
        rw [splitPendingByTyDag]; dsimp only; simp only [hok.1.1, ↓reduceIte]
        refine (ovs_OwnValLoanFrac_borrowMut_inner env L Γ Γ_symB S γt F ℓ w ρ' ty' v_llbc).trans ?_
        iintro ⟨%v_in, Hw⟩
        have hrec := ovs_splitPendingByTyDag_multi_core env L Γ Γ_symB S γt targets hdisj
          w ty' F.atInner v_in hcan hok.2 hOrig' hnoIn'
        icases hrec $$ Hw with ⟨⟨%outerEs, %hve, Hout⟩, Hpipes⟩
        isplitl [Hout]
        · iexists outerEs; isplitr; · { ipureintro; exact hve }; iexact Hout
        · iapply (ovs_bigSepL_targets_mono env L Γ Γ_symB S γt
            (fun t => (splitPendingByTyDag t.R_reg w ty').2)
            (fun t => (splitPendingByTyDag t.R_reg (.borrowMut ℓ w) (.ref ρ' ty' .Mut)).2)
            (fun t => by
              rw [splitPendingByTyDag]; dsimp only; split
              · iintro Hws; iapply (InterpAbsEntries_append ..).mpr
                isplitl []; · { iapply (InterpAbsEntries_cons ..).mpr; isplitl []; · { unfold InterpAbsEntry; itrivial }; iapply (InterpAbsEntries_nil ..).mpr; itrivial }
                iexact Hws
              · exact .rfl)
            targets)
          iexact Hpipes
    | _ => simp [splitPendingArgOKDag] at hok
  | .tuple vs, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | tuple ts =>
      cases v_llbc with
      | tuple vl =>
        cases hvs : vs with
        | nil =>
          subst hvs; cases ts with
          | nil =>
            rw [ovs_splitPendingByTyDag_tuple_unfold]; simp only [List.zip_nil_left, List.map_nil]
            iintro _; isplitl []
            · iexists []; isplitr; · { ipureintro; rw [ovs_valToAbsEntries_tuple_eq, valListToAbsEntries?.eq_def] }
              iapply (InterpAbsEntries_nil ..).mpr; itrivial
            · iapply (ovs_bigSepL_targets_emp env L Γ Γ_symB S γt targets _)
              intro t _; rw [ovs_splitPendingByTyDag_tuple_unfold]
              simp only [List.zip_nil_left, List.map_nil, List.flatten_nil]; iapply (InterpAbsEntries_nil ..).mpr; itrivial
          | cons _ _ => simp [splitPendingArgOKDag] at hok
        | cons v vs' =>
          subst hvs; cases ts with
          | nil => simp [splitPendingArgOKDag] at hok
          | cons t ts' =>
            cases vl with
            | nil =>
              refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (v :: vs') (t :: ts') []).1.trans ?_
              iintro ⟨%⟨_, hl⟩, _⟩; simp at hl
            | cons v_l vl' =>
              have hcan_split : v.canSplitPendingMut = true ∧ (SymVal.tuple vs').canSplitPendingMut = true := by
                rw [SymVal.canSplitPendingMut] at hcan; simp only [List.all_eq_true, List.mem_attach, true_implies] at hcan
                exact ⟨hcan ⟨v, .head _⟩, by rw [SymVal.canSplitPendingMut, List.all_eq_true]; rintro ⟨x, hx⟩ _; exact hcan ⟨x, .tail _ hx⟩⟩
              have hok_split : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v t = true ∧
                  splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) (.tuple vs') (.tuple ts') = true := by
                rw [splitPendingArgOKDag] at hok
                simp only [Bool.and_eq_true, List.length_cons, Nat.succ.injEq, beq_iff_eq, List.all_eq_true] at hok
                refine ⟨hok.2 (⟨v, .head _⟩, t) (by rw [List.attach_cons, List.zip_cons_cons]; exact .head _), ?_⟩
                rw [splitPendingArgOKDag]; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
                refine ⟨hok.1, fun ⟨⟨x, hx⟩, y⟩ hxy => ?_⟩
                apply hok.2 (⟨x, .tail _ hx⟩, y)
                rw [List.attach_cons, List.zip_cons_cons, List.zip_map_left]
                exact .tail _ (List.mem_map.mpr ⟨(⟨x, hx⟩, y), hxy, rfl⟩)
              have hOrig_split : SymBOrigTyOk env.krate Γ_symB v t ∧
                  SymBOrigTyOk env.krate Γ_symB (.tuple vs') (.tuple ts') := by
                have hOrig' : SymBOrigTyOkList env.krate Γ_symB (v :: vs') (t :: ts') := by
                  simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
                rw [SymBOrigTyOkList.eq_def] at hOrig'; dsimp only at hOrig'
                exact ⟨hOrig'.1, by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'.2⟩
              refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (v :: vs') (t :: ts') (v_l :: vl')).1.trans ?_
              iintro ⟨%⟨hl1, hl2⟩, Hlist⟩; simp only [List.length_cons, Nat.succ.injEq] at hl1 hl2
              icases (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F 0 v vs' t ts' v_l vl').mp $$ Hlist with ⟨Hhd, Htl⟩
              ihave Hsh := ovs_OwnValLoanFracList_shift env L Γ Γ_symB S γt F 0 vs' ts' vl' $$ Htl
              ihave Htail := (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt (ovsShiftFrac 1 F) vs' ts' vl').mpr $$ [Hsh]
              · isplitr; · { ipureintro; exact ⟨hl1, hl2⟩ }; iexact Hsh
              have hnoIn_split : (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) ∧
                  (∀ σ e, (SymVal.tuple vs').containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) :=
                ⟨fun σ e hs => hnoIn σ e (by
                    simp only [SymVal.containsSymB]
                    exact List.any_eq_true.mpr ⟨⟨v, .head _⟩, List.mem_attach _ _, hs⟩),
                  fun σ e hs => hnoIn σ e (by
                    simp only [SymVal.containsSymB, List.any_eq_true] at hs ⊢
                    obtain ⟨⟨x, hx⟩, _, hxs⟩ := hs
                    exact ⟨⟨x, .tail _ hx⟩, List.mem_attach _ _, hxs⟩)⟩
              icases (ovs_splitPendingByTyDag_multi_core env L Γ Γ_symB S γt targets hdisj
                v t (F.atIdx 0) v_l hcan_split.1 hok_split.1 hOrig_split.1 hnoIn_split.1) $$ Hhd with ⟨⟨%es0, %hve0, Hout0⟩, Hpipe0⟩
              icases (ovs_splitPendingByTyDag_multi_core env L Γ Γ_symB S γt targets hdisj
                (.tuple vs') (.tuple ts') (ovsShiftFrac 1 F) (.tuple vl') hcan_split.2 hok_split.2 hOrig_split.2 hnoIn_split.2) $$ Htail with
                ⟨⟨%es_tl, %hve_tl, Hout_tl⟩, Hpipe_tl⟩
              rw [ovs_splitPendingByTyDag_tuple_unfold]; rw [ovs_splitPendingByTyDag_tuple_unfold] at hve_tl
              simp only [List.zip_cons_cons, List.map_cons]
              isplitl [Hout0 Hout_tl]
              · iexists (es0 ++ es_tl); isplitr
                · ipureintro
                  rw [ovs_valToAbsEntries_tuple_eq]; rw [ovs_valToAbsEntries_tuple_eq] at hve_tl
                  rw [valListToAbsEntries?.eq_def]; simp only [hve0, List.map_map, Function.comp_def] at hve_tl ⊢
                  rw [hve_tl]; rfl
                · iapply (InterpAbsEntries_append ..).mpr; iframe Hout0 Hout_tl
              · ihave Hcomb := ovs_bigSepL_targets_append env L Γ Γ_symB S γt
                  (fun t' => (splitPendingByTyDag t'.R_reg v t).2)
                  (fun t' => (splitPendingByTyDag t'.R_reg (.tuple vs') (.tuple ts')).2)
                  targets $$ [Hpipe0 Hpipe_tl]
                · iframe Hpipe0 Hpipe_tl
                iapply (ovs_bigSepL_targets_mono env L Γ Γ_symB S γt
                  (fun t' => (splitPendingByTyDag t'.R_reg v t).2 ++
                    (splitPendingByTyDag t'.R_reg (.tuple vs') (.tuple ts')).2)
                  (fun t' => (splitPendingByTyDag t'.R_reg (.tuple (v :: vs')) (.tuple (t :: ts'))).2)
                  (fun t' => by
                    rw [ovs_splitPendingByTyDag_tuple_unfold (vs := v :: vs')]
                    dsimp only; simp only [List.zip_cons_cons, List.map_cons, List.flatten_cons]
                    rw [ovs_splitPendingByTyDag_tuple_unfold (vs := vs')]) targets)
                iexact Hcomb
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => simp [splitPendingArgOKDag] at hok
  | .array elemTy vs, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | array ty' len =>
      cases v_llbc with
      | array vl =>
        cases hvs : vs with
        | nil =>
          subst hvs; rw [ovs_splitPendingByTyDag_array_unfold]; simp only [List.map_nil]
          iintro _; isplitl []
          · iexists []; isplitr; · { ipureintro; rw [ovs_valToAbsEntries_array_eq, valListToAbsEntries?.eq_def] }
            iapply (InterpAbsEntries_nil ..).mpr; itrivial
          · iapply (ovs_bigSepL_targets_emp env L Γ Γ_symB S γt targets _)
            intro t _; rw [ovs_splitPendingByTyDag_array_unfold]
            simp only [List.map_nil, List.flatten_nil]; iapply (InterpAbsEntries_nil ..).mpr; itrivial
        | cons v vs' =>
          subst hvs; cases vl with
          | nil =>
            refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy ty' (v :: vs') len []).1.trans ?_
            iintro ⟨%⟨_, hl⟩, _⟩; simp at hl
          | cons v_l vl' =>
            have hcan_split : v.canSplitPendingMut = true ∧ (SymVal.array elemTy vs').canSplitPendingMut = true := by
              rw [SymVal.canSplitPendingMut] at hcan; simp only [List.all_eq_true, List.mem_attach, true_implies] at hcan
              exact ⟨hcan ⟨v, .head _⟩, by rw [SymVal.canSplitPendingMut, List.all_eq_true]; rintro ⟨x, hx⟩ _; exact hcan ⟨x, .tail _ hx⟩⟩
            have hok_split : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v ty' = true ∧
                splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) (.array elemTy vs') (.array ty' vs'.length) = true := by
              rw [splitPendingArgOKDag] at hok; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach, true_implies] at hok
              refine ⟨hok.2 ⟨v, .head _⟩, ?_⟩
              rw [splitPendingArgOKDag]; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach, true_implies]
              exact ⟨trivial, fun ⟨x, hx⟩ => hok.2 ⟨x, .tail _ hx⟩⟩
            have hOrig_split : SymBOrigTyOk env.krate Γ_symB v ty' ∧
                SymBOrigTyOk env.krate Γ_symB (.array elemTy vs') (.array ty' vs'.length) := by
              have hOrig' : SymBOrigTyOkList env.krate Γ_symB (v :: vs') (List.replicate (v :: vs').length ty') := by
                simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
              rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hOrig'; dsimp only at hOrig'
              exact ⟨hOrig'.1, by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'.2⟩
            refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy ty' (v :: vs') len (v_l :: vl')).1.trans ?_
            iintro ⟨%⟨hl1, hl2⟩, Hlist⟩; simp only [List.length_cons, Nat.succ.injEq] at hl1 hl2
            irevert Hlist; rw [List.length_cons, List.replicate_succ]; iintro Hlist
            icases (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F 0 v vs' ty' (List.replicate vs'.length ty') v_l vl').mp $$ Hlist with ⟨Hhd, Htl⟩
            ihave Hsh := ovs_OwnValLoanFracList_shift env L Γ Γ_symB S γt F 0 vs' (List.replicate vs'.length ty') vl' $$ Htl
            ihave Htail := (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt (ovsShiftFrac 1 F) elemTy ty' vs' vs'.length vl').mpr $$ [Hsh]
            · isplitr; · { ipureintro; exact ⟨rfl, hl2⟩ }; iexact Hsh
            have hnoIn_split : (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) ∧
                (∀ σ e, (SymVal.array elemTy vs').containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) :=
              ⟨fun σ e hs => hnoIn σ e (by
                  simp only [SymVal.containsSymB]
                  exact List.any_eq_true.mpr ⟨⟨v, .head _⟩, List.mem_attach _ _, hs⟩),
                fun σ e hs => hnoIn σ e (by
                  simp only [SymVal.containsSymB, List.any_eq_true] at hs ⊢
                  obtain ⟨⟨x, hx⟩, _, hxs⟩ := hs
                  exact ⟨⟨x, .tail _ hx⟩, List.mem_attach _ _, hxs⟩)⟩
            icases (ovs_splitPendingByTyDag_multi_core env L Γ Γ_symB S γt targets hdisj
              v ty' (F.atIdx 0) v_l hcan_split.1 hok_split.1 hOrig_split.1 hnoIn_split.1) $$ Hhd with ⟨⟨%es0, %hve0, Hout0⟩, Hpipe0⟩
            icases (ovs_splitPendingByTyDag_multi_core env L Γ Γ_symB S γt targets hdisj
              (.array elemTy vs') (.array ty' vs'.length) (ovsShiftFrac 1 F) (.array vl') hcan_split.2 hok_split.2 hOrig_split.2 hnoIn_split.2) $$ Htail with
              ⟨⟨%es_tl, %hve_tl, Hout_tl⟩, Hpipe_tl⟩
            rw [ovs_splitPendingByTyDag_array_unfold]; rw [ovs_splitPendingByTyDag_array_unfold] at hve_tl
            simp only [List.map_cons]
            isplitl [Hout0 Hout_tl]
            · iexists (es0 ++ es_tl); isplitr
              · ipureintro
                rw [ovs_valToAbsEntries_array_eq]; rw [ovs_valToAbsEntries_array_eq] at hve_tl
                rw [valListToAbsEntries?.eq_def]; simp only [hve0, List.map_map, Function.comp_def] at hve_tl ⊢
                rw [hve_tl]; rfl
              · iapply (InterpAbsEntries_append ..).mpr; iframe Hout0 Hout_tl
            · ihave Hcomb := ovs_bigSepL_targets_append env L Γ Γ_symB S γt
                (fun t' => (splitPendingByTyDag t'.R_reg v ty').2)
                (fun t' => (splitPendingByTyDag t'.R_reg (.array elemTy vs') (.array ty' vs'.length)).2)
                targets $$ [Hpipe0 Hpipe_tl]
              · iframe Hpipe0 Hpipe_tl
              iapply (ovs_bigSepL_targets_mono env L Γ Γ_symB S γt
                (fun t' => (splitPendingByTyDag t'.R_reg v ty').2 ++
                  (splitPendingByTyDag t'.R_reg (.array elemTy vs') (.array ty' vs'.length)).2)
                (fun t' => (splitPendingByTyDag t'.R_reg (.array elemTy (v :: vs')) (.array ty' len)).2)
                (fun t' => by
                  rw [ovs_splitPendingByTyDag_array_unfold (vs := v :: vs')]
                  dsimp only; simp only [List.map_cons, List.flatten_cons]
                  rw [ovs_splitPendingByTyDag_array_unfold (vs := vs')]) targets)
              iexact Hcomb
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => simp [splitPendingArgOKDag] at hok
  | .slice elemTy vs, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | slice ty' =>
      cases v_llbc with
      | slice vl =>
        cases hvs : vs with
        | nil =>
          subst hvs; rw [ovs_splitPendingByTyDag_slice_unfold]; simp only [List.map_nil]
          iintro _; isplitl []
          · iexists []; isplitr; · { ipureintro; rw [ovs_valToAbsEntries_slice_eq, valListToAbsEntries?.eq_def] }
            iapply (InterpAbsEntries_nil ..).mpr; itrivial
          · iapply (ovs_bigSepL_targets_emp env L Γ Γ_symB S γt targets _)
            intro t _; rw [ovs_splitPendingByTyDag_slice_unfold]
            simp only [List.map_nil, List.flatten_nil]; iapply (InterpAbsEntries_nil ..).mpr; itrivial
        | cons v vs' =>
          subst hvs; cases vl with
          | nil =>
            refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy ty' (v :: vs') []).1.trans ?_
            iintro ⟨%hl, _⟩; simp at hl
          | cons v_l vl' =>
            have hcan_split : v.canSplitPendingMut = true ∧ (SymVal.slice elemTy vs').canSplitPendingMut = true := by
              rw [SymVal.canSplitPendingMut] at hcan; simp only [List.all_eq_true, List.mem_attach, true_implies] at hcan
              exact ⟨hcan ⟨v, .head _⟩, by rw [SymVal.canSplitPendingMut, List.all_eq_true]; rintro ⟨x, hx⟩ _; exact hcan ⟨x, .tail _ hx⟩⟩
            have hok_split : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v ty' = true ∧
                splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) (.slice elemTy vs') (.slice ty') = true := by
              rw [splitPendingArgOKDag] at hok; simp only [List.all_eq_true, List.mem_attach, true_implies] at hok
              refine ⟨hok ⟨v, .head _⟩, ?_⟩
              rw [splitPendingArgOKDag]; simp only [List.all_eq_true, List.mem_attach, true_implies]
              exact fun ⟨x, hx⟩ => hok ⟨x, .tail _ hx⟩
            have hOrig_split : SymBOrigTyOk env.krate Γ_symB v ty' ∧
                SymBOrigTyOk env.krate Γ_symB (.slice elemTy vs') (.slice ty') := by
              have hOrig' : SymBOrigTyOkList env.krate Γ_symB (v :: vs') (List.replicate (v :: vs').length ty') := by
                simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
              rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hOrig'; dsimp only at hOrig'
              exact ⟨hOrig'.1, by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'.2⟩
            refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy ty' (v :: vs') (v_l :: vl')).1.trans ?_
            iintro ⟨%hl, Hlist⟩; simp only [List.length_cons, Nat.succ.injEq] at hl
            irevert Hlist; rw [List.length_cons, List.replicate_succ]; iintro Hlist
            icases (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F 0 v vs' ty' (List.replicate vs'.length ty') v_l vl').mp $$ Hlist with ⟨Hhd, Htl⟩
            ihave Hsh := ovs_OwnValLoanFracList_shift env L Γ Γ_symB S γt F 0 vs' (List.replicate vs'.length ty') vl' $$ Htl
            ihave Htail := (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt (ovsShiftFrac 1 F) elemTy ty' vs' vl').mpr $$ [Hsh]
            · isplitr; · { ipureintro; exact hl }; iexact Hsh
            have hnoIn_split : (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) ∧
                (∀ σ e, (SymVal.slice elemTy vs').containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) :=
              ⟨fun σ e hs => hnoIn σ e (by
                  simp only [SymVal.containsSymB]
                  exact List.any_eq_true.mpr ⟨⟨v, .head _⟩, List.mem_attach _ _, hs⟩),
                fun σ e hs => hnoIn σ e (by
                  simp only [SymVal.containsSymB, List.any_eq_true] at hs ⊢
                  obtain ⟨⟨x, hx⟩, _, hxs⟩ := hs
                  exact ⟨⟨x, .tail _ hx⟩, List.mem_attach _ _, hxs⟩)⟩
            icases (ovs_splitPendingByTyDag_multi_core env L Γ Γ_symB S γt targets hdisj
              v ty' (F.atIdx 0) v_l hcan_split.1 hok_split.1 hOrig_split.1 hnoIn_split.1) $$ Hhd with ⟨⟨%es0, %hve0, Hout0⟩, Hpipe0⟩
            icases (ovs_splitPendingByTyDag_multi_core env L Γ Γ_symB S γt targets hdisj
              (.slice elemTy vs') (.slice ty') (ovsShiftFrac 1 F) (.slice vl') hcan_split.2 hok_split.2 hOrig_split.2 hnoIn_split.2) $$ Htail with
              ⟨⟨%es_tl, %hve_tl, Hout_tl⟩, Hpipe_tl⟩
            rw [ovs_splitPendingByTyDag_slice_unfold]; rw [ovs_splitPendingByTyDag_slice_unfold] at hve_tl
            simp only [List.map_cons]
            isplitl [Hout0 Hout_tl]
            · iexists (es0 ++ es_tl); isplitr
              · ipureintro
                rw [ovs_valToAbsEntries_slice_eq]; rw [ovs_valToAbsEntries_slice_eq] at hve_tl
                rw [valListToAbsEntries?.eq_def]; simp only [hve0, List.map_map, Function.comp_def] at hve_tl ⊢
                rw [hve_tl]; rfl
              · iapply (InterpAbsEntries_append ..).mpr; iframe Hout0 Hout_tl
            · ihave Hcomb := ovs_bigSepL_targets_append env L Γ Γ_symB S γt
                (fun t' => (splitPendingByTyDag t'.R_reg v ty').2)
                (fun t' => (splitPendingByTyDag t'.R_reg (.slice elemTy vs') (.slice ty')).2)
                targets $$ [Hpipe0 Hpipe_tl]
              · iframe Hpipe0 Hpipe_tl
              iapply (ovs_bigSepL_targets_mono env L Γ Γ_symB S γt
                (fun t' => (splitPendingByTyDag t'.R_reg v ty').2 ++
                  (splitPendingByTyDag t'.R_reg (.slice elemTy vs') (.slice ty')).2)
                (fun t' => (splitPendingByTyDag t'.R_reg (.slice elemTy (v :: vs')) (.slice ty')).2)
                (fun t' => by
                  rw [ovs_splitPendingByTyDag_slice_unfold (vs := v :: vs')]
                  dsimp only; simp only [List.map_cons, List.flatten_cons]
                  rw [ovs_splitPendingByTyDag_slice_unfold (vs := vs')]) targets)
              iexact Hcomb
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => simp [splitPendingArgOKDag] at hok
  | .boxDerefPtr _ _, _, _, _, _, hok, _, _ | .variant _ _ _ _, _, _, _, _, hok, _, _ => by
    simp [splitPendingArgOKDag] at hok
  | .bot _, _, _, _, hcan, _, _, _ | .loanShr _ _, _, _, _, hcan, _, _, _
  | .borrowRes _ _, _, _, _, hcan, _, _, _ | .ignored _, _, _, _, hcan, _, _, _ => by
    simp [SymVal.canSplitPendingMut] at hcan
  | .borrowFake _, ty, _, _, _, hok, _, _ => by cases ty <;> simp [splitPendingArgOKDag] at hok
termination_by v _ _ _ => sizeOf v
decreasing_by
  all_goals (try subst_vars)
  all_goals simp_wf
  all_goals omega

/-- Multi-target DAG `splitPendingByTyDag` splitting (`ReorgOne.splitPendingMutBorrowMulti`). -/
theorem OwnValLoanFrac_splitPendingByTyDag_multi (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (targets : List SplitPendingTarget) (v_inner : SymVal) (ty_in : SymTy) (v_llbc : LLBCVal)
    (outerEs : List AbsProjEntry)
    (hdisj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hcan : v_inner.canSplitPendingMut = true)
    (hok : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
    (hOrig : SymBOrigTyOk env.krate Γ_symB v_inner ty_in)
    (hnoIn : ∀ σ e, v_inner.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none)
    (hve : valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 =
      some outerEs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_inner ty_in v_llbc ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt outerEs ∗
        [∗list] t ∈ targets,
          InterpAbsEntries env L Γ Γ_symB S γt (splitPendingByTyDag t.R_reg v_inner ty_in).2 := by
  refine (ovs_splitPendingByTyDag_multi_core env L Γ Γ_symB S γt targets hdisj v_inner ty_in F
    v_llbc hcan hok hOrig hnoIn).trans ?_
  iintro ⟨⟨%es', %hve', Hout⟩, Hpipes⟩
  rw [hve] at hve'; cases hve'
  iframe Hout Hpipes

/-- Single-target DAG `splitPendingByTyDag` resource splitting (corollary of `_multi`). -/
theorem OwnValLoanFrac_splitPendingByTyDag_abs (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (R : List RegionVar) (v_inner : SymVal) (ty_in : SymTy) (v_llbc : LLBCVal)
    (outerEs : List AbsProjEntry)
    (hcan : v_inner.canSplitPendingMut = true)
    (hok : splitPendingArgOKDag R v_inner ty_in = true)
    (hOrig : SymBOrigTyOk env.krate Γ_symB v_inner ty_in)
    (hnoIn : ∀ σ e, v_inner.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none)
    (hve : valToAbsEntries? (splitPendingByTyDag R v_inner ty_in).1 = some outerEs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_inner ty_in v_llbc ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt outerEs ∗
        InterpAbsEntries env L Γ Γ_symB S γt (splitPendingByTyDag R v_inner ty_in).2 := by
  have hm := OwnValLoanFrac_splitPendingByTyDag_multi env L Γ Γ_symB S γt F [{ pipeId := 0, R_reg := R }]
    v_inner ty_in v_llbc outerEs (List.pairwise_singleton _ _) hcan (by simpa using hok) hOrig hnoIn (by simpa using hve)
  refine hm.trans ?_
  iintro ⟨Hout, Hlist⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨Hpipe, _⟩
  iframe Hout Hpipe


end PendingSplitHelpers

end Aeneas.IrisWP
