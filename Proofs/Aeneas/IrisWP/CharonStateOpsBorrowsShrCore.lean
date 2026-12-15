/-
  Phase-2 Shared-Borrow Lifecycle Core Algebra, Ledger Drop/Splice, & Post-`#48` Delta
  (`Aeneas.IrisWP.CharonStateOpsBorrowsShrCore`, Milestone `M48`).

  Core companion module imported by `CharonStateOpsBorrowsShr` (so all Phase-2 borrow
  modules stay cleanly `≤ 3,450` LoC, `0` `sorry`, `0` banned tokens):
  - **Section 1.1 (`BorShrFracMap.plugCtx` Algebra)**:
      `cs_valShrFracSum_plugCtx_swap`, `cs_valResFracSum_plugCtx_swap`,
      `cs_valSymBShrFracSum_plug_swap`, `cs_stateShrFracSumPhys_write_hole`,
      `cs_stateShrFracSumSym_write_hole`, `cs_stateResOnlyFracSum_write_hole`.
  - **Section 1.2 (`SymHole` General Write Conjuncts & `LocalShrLoanLedger` Drop)**:
      `cs_symHole_read?_loanShr_unique`, `cs_extRootLoanMapInj_endShrLoan_{symHole,absHole}`,
      `cs_findLoanShr?_preserves_of_write_hole`, `cs_symEnvCoherence_of_hole_write`,
      `cs_allShrRefLoansPinned_of_hole_write`, `cs_unsizeReadyInv_of_hole_write`,
      `cs_symBLeafCoherent_of_hole_write`, `cs_interpAbsDag_of_hole_write`,
      `cs_boxDerefPtrCoherence_of_hole_write`, `cs_anonMutPayloads_of_hole_write`,
      `cs_localLedger_drop_at`.
  - **Section 1.3 (`#2` `AbsShrLoanLedger` Drop, `CallShrWandsBag` 3-Way Update, & `InterpAbsShrDagEager`)**:
      `cs_absHole_read?_loanShr_eq_hole`, `cs_absLedger_drop_at`,
      `cs_callShrWandsBag_dropAbsEntry`, `cs_interpAbsShrDagEager_replaceAbsLoanShr`.
  - **Section 1.4 (`CharonBorrowsPost48Delta`)**:
      Minimal isolated post-`#48` `OwnState` / `CharonStateWit` invariant bundle bridging
      locked `#40..#48` `OwnState*.lean` to strict zero-supply `CharonStateOpsBorrowsInst`.
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsHole
import Proofs.Aeneas.IrisWP.ReorgSoundBorrowsNested

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-- `SymVal.hasMutBorrow`: whether `v` contains any `.borrowMut` leaf (outside `.bot` / leaves). -/
def _root_.Aeneas.Sym.SymVal.hasMutBorrow : SymVal → Bool
  | .borrowMut _ _ => true
  | .box inner | .loanShr _ inner => inner.hasMutBorrow
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.hasMutBorrow
  | _ => false
termination_by v => sizeOf v

/-! ## Section 1.1: Exact `BorShrFracMap.plugCtx` Conservation for `valShrFracSum` & `valResFracSum` -/

section SharedGeneralHoleWriteHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem cs_plugPath_cons_atIdx_ne_eq {k j : Nat} (hne : j ≠ k) (path : List Nat)
    (F F_hole : BorShrFracMap) :
    (F.plugPath (k :: path) F_hole).atIdx j = F.atIdx j := by
  apply congrArg BorShrFracMap.mk
  funext p ℓ
  exact BorShrFracMap.plugPath_cons_atIdx_ne hne path F F_hole p ℓ

private theorem cs_plugCtx_box_eq (C_i : SymValCtx) (F F_hole : BorShrFracMap) :
    (F.plugCtx (.box C_i) F_hole).atInner = F.atInner.plugCtx C_i F_hole := by
  change (F.plugPath (0 :: symValCtxPath C_i) F_hole).atIdx 0 =
    (F.atIdx 0).plugPath (symValCtxPath C_i) F_hole
  exact BorShrFracMap.plugPath_cons_atIdx_eq 0 (symValCtxPath C_i) F F_hole

private theorem cs_plugCtx_borrowMut_eq (ℓ : LLBC.Loan) (C_i : SymValCtx) (F F_hole : BorShrFracMap) :
    (F.plugCtx (.borrowMut ℓ C_i) F_hole).atInner = F.atInner.plugCtx C_i F_hole := by
  change (F.plugPath (0 :: symValCtxPath C_i) F_hole).atIdx 0 =
    (F.atIdx 0).plugPath (symValCtxPath C_i) F_hole
  exact BorShrFracMap.plugPath_cons_atIdx_eq 0 (symValCtxPath C_i) F F_hole

private theorem cs_valShrFracSumList_plugCtx_swap
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (m₁ m₂ : SymVal) (C_i : SymValCtx) (F F_hole : BorShrFracMap) (post : List SymVal) :
    ∀ (pre : List SymVal) (k : Nat) (F_plug : BorShrFracMap),
      (∀ j, j ≠ k + pre.length → F_plug.atIdx j = F.atIdx j) →
      F_plug.atIdx (k + pre.length) = (F.atIdx (k + pre.length)).plugCtx C_i F_hole →
      (valShrFracSum ownsSnap L (F.atIdx (k + pre.length)) ℓ_phys (C_i.plug m₁) +
         valShrFracSum ownsSnap L F_hole ℓ_phys m₂ =
       valShrFracSum ownsSnap L ((F.atIdx (k + pre.length)).plugCtx C_i F_hole) ℓ_phys (C_i.plug m₂) +
         valShrFracSum ownsSnap L ((F.atIdx (k + pre.length)).atCtx C_i) ℓ_phys m₁) →
      valShrFracSumList ownsSnap L F ℓ_phys k (pre ++ C_i.plug m₁ :: post) +
        valShrFracSum ownsSnap L F_hole ℓ_phys m₂ =
      valShrFracSumList ownsSnap L F_plug ℓ_phys k (pre ++ C_i.plug m₂ :: post) +
        valShrFracSum ownsSnap L ((F.atIdx (k + pre.length)).atCtx C_i) ℓ_phys m₁
  | [], k, F_plug, hne, heq, hmid => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at hne heq hmid ⊢
    rw [valShrFracSumList.eq_2, valShrFracSumList.eq_2]
    have htail : valShrFracSumList ownsSnap L F_plug ℓ_phys (k + 1) post =
        valShrFracSumList ownsSnap L F ℓ_phys (k + 1) post := by
      have hge : ∀ j, k + 1 ≤ j → F_plug.atIdx j = F.atIdx j := fun j hj => hne j (by omega)
      clear hmid heq hne
      induction post generalizing k with
      | nil => simp [valShrFracSumList]
      | cons g gs ihg =>
        rw [valShrFracSumList.eq_2, valShrFracSumList.eq_2]
        have h1 := hge (k + 1) (by omega)
        have ih' := ihg (k + 1) fun j hj => hge j (by omega)
        rw [h1, ih']
    rw [heq, htail]; grind
  | p :: ps, k, F_plug, hne, heq, hmid => by
    simp only [List.cons_append, List.length_cons] at hne heq hmid ⊢
    rw [valShrFracSumList.eq_2, valShrFracSumList.eq_2]
    have h0 : F_plug.atIdx k = F.atIdx k := hne k (by omega)
    have hidx : k + (ps.length + 1) = (k + 1) + ps.length := by omega
    rw [hidx] at hne heq hmid ⊢
    have ih := cs_valShrFracSumList_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i F F_hole post
      ps (k + 1) F_plug hne heq hmid
    rw [h0]; grind

/-- General `BorShrFracMap.plugCtx` conservation law for `valShrFracSum` (`C.insideLoanShr = false`). -/
theorem cs_valShrFracSum_plugCtx_swap
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (m₁ m₂ : SymVal) :
    ∀ (C : SymValCtx) (F F_hole : BorShrFracMap),
      C.insideLoanShr = false →
      valShrFracSum ownsSnap L F ℓ_phys (C.plug m₁) +
        valShrFracSum ownsSnap L F_hole ℓ_phys m₂ =
      valShrFracSum ownsSnap L (F.plugCtx C F_hole) ℓ_phys (C.plug m₂) +
        valShrFracSum ownsSnap L (F.atCtx C) ℓ_phys m₁
  | .hole, F, F_hole, _ => by
    simp only [SymValCtx.plug, BorShrFracMap.plugCtx_hole, BorShrFracMap.atCtx_hole]; grind
  | .loanShr _ _, _, _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .box C_i, F, F_hole, hns => by
    have ih := cs_valShrFracSum_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i F.atInner F_hole
      (by simpa [SymValCtx.insideLoanShr] using hns)
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_box]
    rw [valShrFracSum.eq_def (v := .box (C_i.plug m₁)), valShrFracSum.eq_def (v := .box (C_i.plug m₂)),
      cs_plugCtx_box_eq]
    exact ih
  | .borrowMut ℓ C_i, F, F_hole, hns => by
    have ih := cs_valShrFracSum_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i F.atInner F_hole
      (by simpa [SymValCtx.insideLoanShr] using hns)
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_borrowMut]
    rw [valShrFracSum.eq_def (v := .borrowMut ℓ (C_i.plug m₁)),
      valShrFracSum.eq_def (v := .borrowMut ℓ (C_i.plug m₂)),
      cs_plugCtx_borrowMut_eq]
    exact ih
  | .tuple pre C_i post, F, F_hole, hns => by
    have ih := cs_valShrFracSum_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i (F.atIdx pre.length) F_hole
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hsw := cs_valShrFracSumList_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i F F_hole post pre 0
      (F.plugCtx (.tuple pre C_i post) F_hole)
      (fun j hne => cs_plugPath_cons_atIdx_ne_eq (by simpa using hne) (symValCtxPath C_i) F F_hole)
      (by simpa [BorShrFracMap.plugCtx, symValCtxPath_tuple] using
        BorShrFracMap.plugPath_atIdx_eq_plugCtx pre.length C_i F F_hole)
      (by simpa using ih)
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_tuple]
    rw [valShrFracSum.eq_def (v := .tuple (pre ++ C_i.plug m₁ :: post)),
      valShrFracSum.eq_def (v := .tuple (pre ++ C_i.plug m₂ :: post))]
    simpa using hsw
  | .variant tid vid disc pre C_i post, F, F_hole, hns => by
    have ih := cs_valShrFracSum_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i (F.atIdx pre.length) F_hole
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hsw := cs_valShrFracSumList_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i F F_hole post pre 0
      (F.plugCtx (.variant tid vid disc pre C_i post) F_hole)
      (fun j hne => cs_plugPath_cons_atIdx_ne_eq (by simpa using hne) (symValCtxPath C_i) F F_hole)
      (by simpa [BorShrFracMap.plugCtx, symValCtxPath_variant] using
        BorShrFracMap.plugPath_atIdx_eq_plugCtx pre.length C_i F F_hole)
      (by simpa using ih)
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_variant]
    rw [valShrFracSum.eq_def (v := .variant tid vid disc (pre ++ C_i.plug m₁ :: post)),
      valShrFracSum.eq_def (v := .variant tid vid disc (pre ++ C_i.plug m₂ :: post))]
    simpa using hsw
  | .array et pre C_i post, F, F_hole, hns => by
    have ih := cs_valShrFracSum_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i (F.atIdx pre.length) F_hole
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hsw := cs_valShrFracSumList_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i F F_hole post pre 0
      (F.plugCtx (.array et pre C_i post) F_hole)
      (fun j hne => cs_plugPath_cons_atIdx_ne_eq (by simpa using hne) (symValCtxPath C_i) F F_hole)
      (by simpa [BorShrFracMap.plugCtx, symValCtxPath_array] using
        BorShrFracMap.plugPath_atIdx_eq_plugCtx pre.length C_i F F_hole)
      (by simpa using ih)
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_array]
    rw [valShrFracSum.eq_def (v := .array et (pre ++ C_i.plug m₁ :: post)),
      valShrFracSum.eq_def (v := .array et (pre ++ C_i.plug m₂ :: post))]
    simpa using hsw
  | .slice et pre C_i post, F, F_hole, hns => by
    have ih := cs_valShrFracSum_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i (F.atIdx pre.length) F_hole
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hsw := cs_valShrFracSumList_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i F F_hole post pre 0
      (F.plugCtx (.slice et pre C_i post) F_hole)
      (fun j hne => cs_plugPath_cons_atIdx_ne_eq (by simpa using hne) (symValCtxPath C_i) F F_hole)
      (by simpa [BorShrFracMap.plugCtx, symValCtxPath_slice] using
        BorShrFracMap.plugPath_atIdx_eq_plugCtx pre.length C_i F F_hole)
      (by simpa using ih)
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_slice]
    rw [valShrFracSum.eq_def (v := .slice et (pre ++ C_i.plug m₁ :: post)),
      valShrFracSum.eq_def (v := .slice et (pre ++ C_i.plug m₂ :: post))]
    simpa using hsw

private theorem cs_valResFracSumList_plugCtx_swap
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (m₁ m₂ : SymVal) (C_i : SymValCtx) (F F_hole : BorShrFracMap) (post : List SymVal) :
    ∀ (pre : List SymVal) (k : Nat) (F_plug : BorShrFracMap),
      (∀ j, j ≠ k + pre.length → F_plug.atIdx j = F.atIdx j) →
      F_plug.atIdx (k + pre.length) = (F.atIdx (k + pre.length)).plugCtx C_i F_hole →
      (valResFracSum ownsSnap L (F.atIdx (k + pre.length)) ℓ_phys (C_i.plug m₁) +
         valResFracSum ownsSnap L F_hole ℓ_phys m₂ =
       valResFracSum ownsSnap L ((F.atIdx (k + pre.length)).plugCtx C_i F_hole) ℓ_phys (C_i.plug m₂) +
         valResFracSum ownsSnap L ((F.atIdx (k + pre.length)).atCtx C_i) ℓ_phys m₁) →
      valResFracSumList ownsSnap L F ℓ_phys k (pre ++ C_i.plug m₁ :: post) +
        valResFracSum ownsSnap L F_hole ℓ_phys m₂ =
      valResFracSumList ownsSnap L F_plug ℓ_phys k (pre ++ C_i.plug m₂ :: post) +
        valResFracSum ownsSnap L ((F.atIdx (k + pre.length)).atCtx C_i) ℓ_phys m₁
  | [], k, F_plug, hne, heq, hmid => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at hne heq hmid ⊢
    rw [valResFracSumList.eq_2, valResFracSumList.eq_2]
    have htail : valResFracSumList ownsSnap L F_plug ℓ_phys (k + 1) post =
        valResFracSumList ownsSnap L F ℓ_phys (k + 1) post := by
      have hge : ∀ j, k + 1 ≤ j → F_plug.atIdx j = F.atIdx j := fun j hj => hne j (by omega)
      clear hmid heq hne
      induction post generalizing k with
      | nil => simp [valResFracSumList]
      | cons g gs ihg =>
        rw [valResFracSumList.eq_2, valResFracSumList.eq_2]
        have h1 := hge (k + 1) (by omega)
        have ih' := ihg (k + 1) fun j hj => hge j (by omega)
        rw [h1, ih']
    rw [heq, htail]; grind
  | p :: ps, k, F_plug, hne, heq, hmid => by
    simp only [List.cons_append, List.length_cons] at hne heq hmid ⊢
    rw [valResFracSumList.eq_2, valResFracSumList.eq_2]
    have h0 : F_plug.atIdx k = F.atIdx k := hne k (by omega)
    have hidx : k + (ps.length + 1) = (k + 1) + ps.length := by omega
    rw [hidx] at hne heq hmid ⊢
    have ih := cs_valResFracSumList_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i F F_hole post
      ps (k + 1) F_plug hne heq hmid
    rw [h0]; grind

/-- General `BorShrFracMap.plugCtx` conservation law for `valResFracSum` (`C.insideLoanShr = false`). -/
theorem cs_valResFracSum_plugCtx_swap
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (m₁ m₂ : SymVal) :
    ∀ (C : SymValCtx) (F F_hole : BorShrFracMap),
      C.insideLoanShr = false →
      valResFracSum ownsSnap L F ℓ_phys (C.plug m₁) +
        valResFracSum ownsSnap L F_hole ℓ_phys m₂ =
      valResFracSum ownsSnap L (F.plugCtx C F_hole) ℓ_phys (C.plug m₂) +
        valResFracSum ownsSnap L (F.atCtx C) ℓ_phys m₁
  | .hole, F, F_hole, _ => by
    simp only [SymValCtx.plug, BorShrFracMap.plugCtx_hole, BorShrFracMap.atCtx_hole]; grind
  | .loanShr _ _, _, _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .box C_i, F, F_hole, hns => by
    have ih := cs_valResFracSum_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i F.atInner F_hole
      (by simpa [SymValCtx.insideLoanShr] using hns)
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_box]
    rw [valResFracSum.eq_def (v := .box (C_i.plug m₁)), valResFracSum.eq_def (v := .box (C_i.plug m₂)),
      cs_plugCtx_box_eq]
    exact ih
  | .borrowMut ℓ C_i, F, F_hole, hns => by
    have ih := cs_valResFracSum_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i F.atInner F_hole
      (by simpa [SymValCtx.insideLoanShr] using hns)
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_borrowMut]
    rw [valResFracSum.eq_def (v := .borrowMut ℓ (C_i.plug m₁)),
      valResFracSum.eq_def (v := .borrowMut ℓ (C_i.plug m₂)),
      cs_plugCtx_borrowMut_eq]
    exact ih
  | .tuple pre C_i post, F, F_hole, hns => by
    have ih := cs_valResFracSum_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i (F.atIdx pre.length) F_hole
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hsw := cs_valResFracSumList_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i F F_hole post pre 0
      (F.plugCtx (.tuple pre C_i post) F_hole)
      (fun j hne => cs_plugPath_cons_atIdx_ne_eq (by simpa using hne) (symValCtxPath C_i) F F_hole)
      (by simpa [BorShrFracMap.plugCtx, symValCtxPath_tuple] using
        BorShrFracMap.plugPath_atIdx_eq_plugCtx pre.length C_i F F_hole)
      (by simpa using ih)
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_tuple]
    rw [valResFracSum.eq_def (v := .tuple (pre ++ C_i.plug m₁ :: post)),
      valResFracSum.eq_def (v := .tuple (pre ++ C_i.plug m₂ :: post))]
    simpa using hsw
  | .variant tid vid disc pre C_i post, F, F_hole, hns => by
    have ih := cs_valResFracSum_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i (F.atIdx pre.length) F_hole
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hsw := cs_valResFracSumList_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i F F_hole post pre 0
      (F.plugCtx (.variant tid vid disc pre C_i post) F_hole)
      (fun j hne => cs_plugPath_cons_atIdx_ne_eq (by simpa using hne) (symValCtxPath C_i) F F_hole)
      (by simpa [BorShrFracMap.plugCtx, symValCtxPath_variant] using
        BorShrFracMap.plugPath_atIdx_eq_plugCtx pre.length C_i F F_hole)
      (by simpa using ih)
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_variant]
    rw [valResFracSum.eq_def (v := .variant tid vid disc (pre ++ C_i.plug m₁ :: post)),
      valResFracSum.eq_def (v := .variant tid vid disc (pre ++ C_i.plug m₂ :: post))]
    simpa using hsw
  | .array et pre C_i post, F, F_hole, hns => by
    have ih := cs_valResFracSum_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i (F.atIdx pre.length) F_hole
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hsw := cs_valResFracSumList_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i F F_hole post pre 0
      (F.plugCtx (.array et pre C_i post) F_hole)
      (fun j hne => cs_plugPath_cons_atIdx_ne_eq (by simpa using hne) (symValCtxPath C_i) F F_hole)
      (by simpa [BorShrFracMap.plugCtx, symValCtxPath_array] using
        BorShrFracMap.plugPath_atIdx_eq_plugCtx pre.length C_i F F_hole)
      (by simpa using ih)
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_array]
    rw [valResFracSum.eq_def (v := .array et (pre ++ C_i.plug m₁ :: post)),
      valResFracSum.eq_def (v := .array et (pre ++ C_i.plug m₂ :: post))]
    simpa using hsw
  | .slice et pre C_i post, F, F_hole, hns => by
    have ih := cs_valResFracSum_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i (F.atIdx pre.length) F_hole
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hsw := cs_valResFracSumList_plugCtx_swap ownsSnap L ℓ_phys m₁ m₂ C_i F F_hole post pre 0
      (F.plugCtx (.slice et pre C_i post) F_hole)
      (fun j hne => cs_plugPath_cons_atIdx_ne_eq (by simpa using hne) (symValCtxPath C_i) F F_hole)
      (by simpa [BorShrFracMap.plugCtx, symValCtxPath_slice] using
        BorShrFracMap.plugPath_atIdx_eq_plugCtx pre.length C_i F F_hole)
      (by simpa using ih)
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_slice]
    rw [valResFracSum.eq_def (v := .slice et (pre ++ C_i.plug m₁ :: post)),
      valResFracSum.eq_def (v := .slice et (pre ++ C_i.plug m₂ :: post))]
    simpa using hsw

theorem cs_valSymBShrFracSum_plug_swap
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (m₁ m₂ : SymVal)
    (h12 : valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys m₁ = valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys m₂) :
    ∀ (C : SymValCtx),
      C.insideLoanShr = false →
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (C.plug m₁) =
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (C.plug m₂)
  | .hole, _ => h12
  | .loanShr _ _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .box C_i, hns => by
    have ih := cs_valSymBShrFracSum_plug_swap ownsSnap Γ_symB L ℓ_phys m₁ m₂ h12 C_i
      (by simpa [SymValCtx.insideLoanShr] using hns)
    simp only [SymValCtx.plug]
    rw [valSymBShrFracSum.eq_def (v := .box (C_i.plug m₁)), valSymBShrFracSum.eq_def (v := .box (C_i.plug m₂))]
    exact ih
  | .borrowMut ℓ C_i, hns => by
    have ih := cs_valSymBShrFracSum_plug_swap ownsSnap Γ_symB L ℓ_phys m₁ m₂ h12 C_i
      (by simpa [SymValCtx.insideLoanShr] using hns)
    simp only [SymValCtx.plug]
    rw [valSymBShrFracSum.eq_def (v := .borrowMut ℓ (C_i.plug m₁)),
      valSymBShrFracSum.eq_def (v := .borrowMut ℓ (C_i.plug m₂))]
    exact ih
  | .tuple pre C_i post, hns | .variant _ _ _ pre C_i post, hns
  | .array _ pre C_i post, hns | .slice _ pre C_i post, hns => by
    have ih := cs_valSymBShrFracSum_plug_swap ownsSnap Γ_symB L ℓ_phys m₁ m₂ h12 C_i
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hlist : ∀ gs : List SymVal,
        valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys (gs ++ C_i.plug m₁ :: post) =
          valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys (gs ++ C_i.plug m₂ :: post) := fun gs => by
      induction gs with
      | nil =>
        simp only [List.nil_append]
        conv => lhs; rw [valSymBShrFracSumList.eq_def]
        conv => rhs; rw [valSymBShrFracSumList.eq_def]
        dsimp only; rw [ih]
      | cons g gs ihg =>
        simp only [List.cons_append]
        conv => lhs; rw [valSymBShrFracSumList.eq_def]
        conv => rhs; rw [valSymBShrFracSumList.eq_def]
        dsimp only; rw [ihg]
    simp only [SymValCtx.plug]
    first
    | rw [valSymBShrFracSum.eq_def (v := .tuple _), valSymBShrFracSum.eq_def (v := .tuple _)]
    | rw [valSymBShrFracSum.eq_def (v := .variant _ _ _ _), valSymBShrFracSum.eq_def (v := .variant _ _ _ _)]
    | rw [valSymBShrFracSum.eq_def (v := .array _ _), valSymBShrFracSum.eq_def (v := .array _ _)]
    | rw [valSymBShrFracSum.eq_def (v := .slice _ _), valSymBShrFracSum.eq_def (v := .slice _ _)]
    exact hlist pre

/-- General `stateShrFracSumPhys` shift equation across `h.write? Ω v_new = some Ω'` with
    updated `(F_loc', F_anon')` (`plugCtx` at `h`). -/
theorem cs_stateShrFracSumPhys_write_hole
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (complSyms : List SymId)
    {Ω Ω' : SymState} {h : SymHole} {v_old v_new : SymVal} (F_hole' : BorShrFracMap)
    (hlook : h.read? Ω = some v_old) (hns : h.insideLoanShr = false)
    (hupd : h.write? Ω v_new = some Ω')
    (hsymB_in : ∀ ℓ_p, valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v_old = valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v_new)
    (ℓ_phys : LLBC.Loan) :
    let F_hole := match h with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C
    let F_loc' := match h with | .localHole x C => fun y => if y = x then (F_loc x).plugCtx C F_hole' else F_loc y | .anonHole _ _ => F_loc
    let F_anon' := match h with | .localHole _ _ => F_anon | .anonHole u C => fun w => if w = u then (F_anon u).plugCtx C F_hole' else F_anon w
    stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms +
      valShrFracSum ownsSnap L F_hole' ℓ_phys v_new =
    stateShrFracSumPhys ownsSnap krate Ω' Γ_symB L F_loc' F_anon' F_abs ℓ_phys complSyms +
      valShrFracSum ownsSnap L F_hole ℓ_phys v_old := by
  have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hupd
  cases h with
  | localHole x C =>
    simp only [SymHole.read?, SymHole.write?, SymHole.insideLoanShr] at hlook hupd hns
    cases hx : Ω.getLocal? x <;> simp [hx] at hlook hupd
    rename_i s; cases s <;> simp at hlook hupd
    rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook; rcases hupd with ⟨_, rfl⟩; dsimp only
    let F_loc' := fun y => if y = x then (F_loc x).plugCtx C F_hole' else F_loc y
    have hloc_er : ∀ (y : LocalId) (sy : LocalSlot), (Ω.locals.erase x)[y]? = some sy →
        (match sy with
          | .dead _ => (0 : Rat)
          | .live v => valShrFracSum ownsSnap L (F_loc' y) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v) =
        (match sy with
          | .dead _ => (0 : Rat)
          | .live v => valShrFracSum ownsSnap L (F_loc y) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v) := by
      intro y sy hy
      rw [Std.ExtTreeMap.getElem?_erase] at hy
      split at hy
      · cases hy
      · rename_i hne
        have hne' : y ≠ x := fun he => hne (Std.LawfulEqCmp.compare_eq_iff_eq.mpr he.symm)
        simp [F_loc', hne']
    have hs1 := cb_extTreeMap_insert_sum_eq (v₂ := .live (C.plug v_new)) Ω.locals hx (fun (k : LocalId) (sl : LocalSlot) =>
      match sl with | .dead _ => 0 | .live v => valShrFracSum ownsSnap L (F_loc k) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v)
    have hplug_eq : (((Ω.setLocal x (.live (C.plug v_new))).locals).toList.map fun p =>
        match p with | (y, s) => match s with
        | .dead _ => (0 : Rat)
        | .live v => valShrFracSum ownsSnap L (F_loc' y) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v).sum =
        (((Ω.locals.insert x (.live (C.plug v_new))).toList.map fun p =>
        match p.2 with
        | .dead _ => (0 : Rat)
        | .live v => valShrFracSum ownsSnap L (F_loc p.1) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v).sum -
          valShrFracSum ownsSnap L (F_loc x) ℓ_phys (C.plug v_new) +
          valShrFracSum ownsSnap L ((F_loc x).plugCtx C F_hole') ℓ_phys (C.plug v_new)) := by
      have hp_new := cb_extTreeMap_insert_some_perm Ω.locals (.live (C.plug v_new)) hx
      have hs_a := os_rat_perm_sum_eq (hp_new.map fun p : LocalId × LocalSlot =>
        match p with | (y, s) => match s with
        | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc' y) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v)
      have hs_b := os_rat_perm_sum_eq (hp_new.map fun p : LocalId × LocalSlot =>
        match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc p.1) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v)
      have her_eq : ((Ω.locals.erase x).toList.map fun p =>
          match p with | (y, s) => match s with
          | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc' y) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v) =
          ((Ω.locals.erase x).toList.map fun p =>
          match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc p.1) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v) := by
        refine List.map_congr_left fun p hp => ?_
        exact hloc_er p.1 p.2 (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
      simp only [List.map_cons, List.sum_cons, F_loc', ↓reduceIte, her_eq] at hs_a hs_b
      dsimp only [SymState.setLocal]; grind
    have hsw := cs_valShrFracSum_plugCtx_swap ownsSnap L ℓ_phys v_old v_new C (F_loc x) F_hole' hns
    have hsb := cs_valSymBShrFracSum_plug_swap ownsSnap Γ_symB L ℓ_phys v_old v_new (hsymB_in ℓ_phys) C hns
    have hmap_l : (Ω.locals.toList.map fun (y, s) => match s with
        | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc y) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v) =
        Ω.locals.toList.map fun p => match p.2 with
        | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc p.1) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v :=
      List.map_congr_left fun ⟨_, _⟩ _ => rfl
    have hmap_r : ((Ω.setLocal x (.live (C.plug v_new))).locals.toList.map fun p => match p with | (y, s) => match s with
        | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc' y) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v) =
        (Ω.setLocal x (.live (C.plug v_new))).locals.toList.map fun (y, s) => match s with
        | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap L (F_loc' y) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v :=
      List.map_congr_left fun ⟨_, _⟩ _ => rfl
    unfold stateShrFracSumPhys; dsimp only [F_loc'] at hplug_eq hmap_r
    dsimp only at hs1 hmap_l hmap_r ⊢
    change _ + _ = (_ + _ + _ + _) + _
    rw [← hmap_r, hplug_eq, hmap_l]
    dsimp only [SymState.setLocal] at hs1 ⊢
    have han_eq : (Ω.setLocal x (.live (C.plug v_new))).anons = Ω.anons := rfl
    have hab_eq : (Ω.setLocal x (.live (C.plug v_new))).abs = Ω.abs := rfl
    rw [han_eq, hab_eq]; grind
  | anonHole u C =>
    simp only [SymHole.read?, SymHole.write?, SymHole.insideLoanShr] at hlook hupd hns
    cases hu : Ω.getAnon? u <;> simp [hu] at hlook hupd
    rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook; rcases hupd with ⟨_, rfl⟩; dsimp only
    let F_anon' := fun w => if w = u then (F_anon u).plugCtx C F_hole' else F_anon w
    have han_er : ∀ w vw, (Ω.anons.erase u)[w]? = some vw →
        valShrFracSum ownsSnap L (F_anon' w) ℓ_phys vw + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys vw =
        valShrFracSum ownsSnap L (F_anon w) ℓ_phys vw + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys vw := by
      intro w vw hw
      rw [Std.ExtTreeMap.getElem?_erase] at hw
      split at hw
      · cases hw
      · rename_i hne
        have hne' : w ≠ u := fun he => hne (Std.LawfulEqCmp.compare_eq_iff_eq.mpr he.symm)
        simp [F_anon', hne']
    have hs1 := cb_extTreeMap_insert_sum_eq Ω.anons hu (fun k v =>
      valShrFracSum ownsSnap L (F_anon k) ℓ_phys v + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v)
    have hplug_eq : (((Ω.setAnon u (C.plug v_new)).anons).toList.map fun p =>
        valShrFracSum ownsSnap L (F_anon' p.1) ℓ_phys p.2 + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys p.2).sum =
        (((Ω.anons.insert u (C.plug v_new)).toList.map fun p =>
        valShrFracSum ownsSnap L (F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys p.2).sum -
          valShrFracSum ownsSnap L (F_anon u) ℓ_phys (C.plug v_new) +
          valShrFracSum ownsSnap L ((F_anon u).plugCtx C F_hole') ℓ_phys (C.plug v_new)) := by
      have hp_new := cb_extTreeMap_insert_some_perm Ω.anons (C.plug v_new) hu
      have hs_a := os_rat_perm_sum_eq (hp_new.map fun p : LLBC.Unnamed × SymVal =>
        valShrFracSum ownsSnap L (F_anon' p.1) ℓ_phys p.2 + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys p.2)
      have hs_b := os_rat_perm_sum_eq (hp_new.map fun p : LLBC.Unnamed × SymVal =>
        valShrFracSum ownsSnap L (F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys p.2)
      have her_eq : ((Ω.anons.erase u).toList.map fun p =>
          valShrFracSum ownsSnap L (F_anon' p.1) ℓ_phys p.2 + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys p.2) =
          ((Ω.anons.erase u).toList.map fun p =>
          valShrFracSum ownsSnap L (F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys p.2) := by
        refine List.map_congr_left fun p hp => ?_
        exact han_er p.1 p.2 (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
      simp only [List.map_cons, List.sum_cons, F_anon', ↓reduceIte, her_eq] at hs_a hs_b
      dsimp only [SymState.setAnon]; grind
    have hsw := cs_valShrFracSum_plugCtx_swap ownsSnap L ℓ_phys v_old v_new C (F_anon u) F_hole' hns
    have hsb := cs_valSymBShrFracSum_plug_swap ownsSnap Γ_symB L ℓ_phys v_old v_new (hsymB_in ℓ_phys) C hns
    unfold stateShrFracSumPhys; dsimp only at hs1 hplug_eq ⊢
    change _ + _ = (_ + _ + _ + _) + _
    rw [hplug_eq]; dsimp only [SymState.setAnon] at hs1 ⊢
    have hloc_eq : (Ω.setAnon u (C.plug v_new)).locals = Ω.locals := rfl
    have hab_eq : (Ω.setAnon u (C.plug v_new)).abs = Ω.abs := rfl
    rw [hloc_eq, hab_eq]; grind

/-- General `stateShrFracSumSym` shift equation across `h.write? Ω v_new = some Ω'`. -/
theorem cs_stateShrFracSumSym_write_hole
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (complSyms : List SymId)
    {Ω Ω' : SymState} {h : SymHole} {v_old v_new : SymVal} (F_hole' : BorShrFracMap)
    (hlook : h.read? Ω = some v_old) (hns : h.insideLoanShr = false)
    (hupd : h.write? Ω v_new = some Ω')
    (hsymB_in : ∀ ℓ_r, valSymBShrFracSum ownsSnap Γ_symB id ℓ_r v_old = valSymBShrFracSum ownsSnap Γ_symB id ℓ_r v_new)
    (ℓ_r : LLBC.Loan) :
    let F_hole := match h with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C
    let F_loc' := match h with | .localHole x C => fun y => if y = x then (F_loc x).plugCtx C F_hole' else F_loc y | .anonHole _ _ => F_loc
    let F_anon' := match h with | .localHole _ _ => F_anon | .anonHole u C => fun w => if w = u then (F_anon u).plugCtx C F_hole' else F_anon w
    stateShrFracSumSym ownsSnap krate Ω Γ_symB F_loc F_anon F_abs ℓ_r complSyms +
      valShrFracSum ownsSnap id F_hole' ℓ_r v_new =
    stateShrFracSumSym ownsSnap krate Ω' Γ_symB F_loc' F_anon' F_abs ℓ_r complSyms +
      valShrFracSum ownsSnap id F_hole ℓ_r v_old :=
  cs_stateShrFracSumPhys_write_hole (krate := krate) ownsSnap Γ_symB id F_loc F_anon F_abs complSyms
    F_hole' hlook hns hupd hsymB_in ℓ_r

/-- General `stateResOnlyFracSum` shift equation across `h.write? Ω v_new = some Ω'`. -/
theorem cs_stateResOnlyFracSum_write_hole
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac)
    {Ω Ω' : SymState} {h : SymHole} {v_old v_new : SymVal} (F_hole' : BorShrFracMap)
    (hlook : h.read? Ω = some v_old) (hns : h.insideLoanShr = false)
    (hupd : h.write? Ω v_new = some Ω') (ℓ_phys : LLBC.Loan) :
    let F_hole := match h with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C
    let F_loc' := match h with | .localHole x C => fun y => if y = x then (F_loc x).plugCtx C F_hole' else F_loc y | .anonHole _ _ => F_loc
    let F_anon' := match h with | .localHole _ _ => F_anon | .anonHole u C => fun w => if w = u then (F_anon u).plugCtx C F_hole' else F_anon w
    stateResOnlyFracSum ownsSnap Ω L F_loc F_anon F_abs ℓ_phys +
      valResFracSum ownsSnap L F_hole' ℓ_phys v_new =
    stateResOnlyFracSum ownsSnap Ω' L F_loc' F_anon' F_abs ℓ_phys +
      valResFracSum ownsSnap L F_hole ℓ_phys v_old := by
  have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hupd
  cases h with
  | localHole x C =>
    simp only [SymHole.read?, SymHole.write?, SymHole.insideLoanShr] at hlook hupd hns
    cases hx : Ω.getLocal? x <;> simp [hx] at hlook hupd
    rename_i s; cases s <;> simp at hlook hupd
    rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook; rcases hupd with ⟨_, rfl⟩; dsimp only
    let F_loc' := fun y => if y = x then (F_loc x).plugCtx C F_hole' else F_loc y
    have hloc_er : ∀ (y : LocalId) (sy : LocalSlot), (Ω.locals.erase x)[y]? = some sy →
        (match sy with | .dead _ => (0 : Rat) | .live v => valResFracSum ownsSnap L (F_loc' y) ℓ_phys v) =
        (match sy with | .dead _ => (0 : Rat) | .live v => valResFracSum ownsSnap L (F_loc y) ℓ_phys v) := by
      intro y sy hy; rw [Std.ExtTreeMap.getElem?_erase] at hy; split at hy
      · cases hy
      · rename_i hne; have hne' : y ≠ x := fun he => hne (Std.LawfulEqCmp.compare_eq_iff_eq.mpr he.symm)
        simp [F_loc', hne']
    have hs1 := cb_extTreeMap_insert_sum_eq (v₂ := .live (C.plug v_new)) Ω.locals hx (fun (k : LocalId) (sl : LocalSlot) =>
      match sl with | .dead _ => 0 | .live v => valResFracSum ownsSnap L (F_loc k) ℓ_phys v)
    have hplug_eq : (((Ω.setLocal x (.live (C.plug v_new))).locals).toList.map fun p =>
        match p with | (y, s) => match s with
        | .dead _ => (0 : Rat) | .live v => valResFracSum ownsSnap L (F_loc' y) ℓ_phys v).sum =
        (((Ω.locals.insert x (.live (C.plug v_new))).toList.map fun p =>
        match p.2 with | .dead _ => (0 : Rat) | .live v => valResFracSum ownsSnap L (F_loc p.1) ℓ_phys v).sum -
          valResFracSum ownsSnap L (F_loc x) ℓ_phys (C.plug v_new) +
          valResFracSum ownsSnap L ((F_loc x).plugCtx C F_hole') ℓ_phys (C.plug v_new)) := by
      have hp_new := cb_extTreeMap_insert_some_perm Ω.locals (.live (C.plug v_new)) hx
      have hs_a := os_rat_perm_sum_eq (hp_new.map fun p : LocalId × LocalSlot =>
        match p with | (y, s) => match s with
        | .dead _ => (0 : Rat) | .live v => valResFracSum ownsSnap L (F_loc' y) ℓ_phys v)
      have hs_b := os_rat_perm_sum_eq (hp_new.map fun p : LocalId × LocalSlot =>
        match p.2 with | .dead _ => (0 : Rat) | .live v => valResFracSum ownsSnap L (F_loc p.1) ℓ_phys v)
      have her_eq : ((Ω.locals.erase x).toList.map fun p =>
          match p with | (y, s) => match s with
          | .dead _ => (0 : Rat) | .live v => valResFracSum ownsSnap L (F_loc' y) ℓ_phys v) =
          ((Ω.locals.erase x).toList.map fun p =>
          match p.2 with | .dead _ => (0 : Rat) | .live v => valResFracSum ownsSnap L (F_loc p.1) ℓ_phys v) := by
        refine List.map_congr_left fun p hp => ?_
        exact hloc_er p.1 p.2 (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
      simp only [List.map_cons, List.sum_cons, F_loc', ↓reduceIte, her_eq] at hs_a hs_b
      dsimp only [SymState.setLocal]; grind
    have hsw := cs_valResFracSum_plugCtx_swap ownsSnap L ℓ_phys v_old v_new C (F_loc x) F_hole' hns
    have hmap_l : (Ω.locals.toList.map fun (y, s) => match s with
        | .dead _ => (0 : Rat) | .live v => valResFracSum ownsSnap L (F_loc y) ℓ_phys v) =
        Ω.locals.toList.map fun p => match p.2 with
        | .dead _ => (0 : Rat) | .live v => valResFracSum ownsSnap L (F_loc p.1) ℓ_phys v :=
      List.map_congr_left fun ⟨_, _⟩ _ => rfl
    have hmap_r : ((Ω.setLocal x (.live (C.plug v_new))).locals.toList.map fun p => match p with | (y, s) => match s with
        | .dead _ => (0 : Rat) | .live v => valResFracSum ownsSnap L (F_loc' y) ℓ_phys v) =
        (Ω.setLocal x (.live (C.plug v_new))).locals.toList.map fun (y, s) => match s with
        | .dead _ => (0 : Rat) | .live v => valResFracSum ownsSnap L (F_loc' y) ℓ_phys v :=
      List.map_congr_left fun ⟨_, _⟩ _ => rfl
    unfold stateResOnlyFracSum; dsimp only [F_loc'] at hplug_eq hmap_r
    dsimp only at hs1 hmap_l hmap_r ⊢
    change _ + _ = (_ + _ + _) + _
    rw [← hmap_r, hplug_eq, hmap_l]
    dsimp only [SymState.setLocal] at hs1 ⊢
    have han_eq : (Ω.setLocal x (.live (C.plug v_new))).anons = Ω.anons := rfl
    have hab_eq : (Ω.setLocal x (.live (C.plug v_new))).abs = Ω.abs := rfl
    rw [han_eq, hab_eq]; grind
  | anonHole u C =>
    simp only [SymHole.read?, SymHole.write?, SymHole.insideLoanShr] at hlook hupd hns
    cases hu : Ω.getAnon? u <;> simp [hu] at hlook hupd
    rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook; rcases hupd with ⟨_, rfl⟩; dsimp only
    let F_anon' := fun w => if w = u then (F_anon u).plugCtx C F_hole' else F_anon w
    have han_er : ∀ w vw, (Ω.anons.erase u)[w]? = some vw →
        valResFracSum ownsSnap L (F_anon' w) ℓ_phys vw = valResFracSum ownsSnap L (F_anon w) ℓ_phys vw := by
      intro w vw hw; rw [Std.ExtTreeMap.getElem?_erase] at hw; split at hw
      · cases hw
      · rename_i hne; have hne' : w ≠ u := fun he => hne (Std.LawfulEqCmp.compare_eq_iff_eq.mpr he.symm)
        simp [F_anon', hne']
    have hs1 := cb_extTreeMap_insert_sum_eq Ω.anons hu (fun k v => valResFracSum ownsSnap L (F_anon k) ℓ_phys v)
    have hplug_eq : (((Ω.setAnon u (C.plug v_new)).anons).toList.map fun p =>
        valResFracSum ownsSnap L (F_anon' p.1) ℓ_phys p.2).sum =
        (((Ω.anons.insert u (C.plug v_new)).toList.map fun p =>
        valResFracSum ownsSnap L (F_anon p.1) ℓ_phys p.2).sum -
          valResFracSum ownsSnap L (F_anon u) ℓ_phys (C.plug v_new) +
          valResFracSum ownsSnap L ((F_anon u).plugCtx C F_hole') ℓ_phys (C.plug v_new)) := by
      have hp_new := cb_extTreeMap_insert_some_perm Ω.anons (C.plug v_new) hu
      have hs_a := os_rat_perm_sum_eq (hp_new.map fun p : LLBC.Unnamed × SymVal =>
        valResFracSum ownsSnap L (F_anon' p.1) ℓ_phys p.2)
      have hs_b := os_rat_perm_sum_eq (hp_new.map fun p : LLBC.Unnamed × SymVal =>
        valResFracSum ownsSnap L (F_anon p.1) ℓ_phys p.2)
      have her_eq : ((Ω.anons.erase u).toList.map fun p => valResFracSum ownsSnap L (F_anon' p.1) ℓ_phys p.2) =
          ((Ω.anons.erase u).toList.map fun p => valResFracSum ownsSnap L (F_anon p.1) ℓ_phys p.2) := by
        refine List.map_congr_left fun p hp => ?_
        exact han_er p.1 p.2 (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
      simp only [List.map_cons, List.sum_cons, F_anon', ↓reduceIte, her_eq] at hs_a hs_b
      dsimp only [SymState.setAnon]; grind
    have hsw := cs_valResFracSum_plugCtx_swap ownsSnap L ℓ_phys v_old v_new C (F_anon u) F_hole' hns
    unfold stateResOnlyFracSum; dsimp only at hs1 hplug_eq ⊢
    change _ + _ = (_ + _ + _) + _
    rw [hplug_eq]; dsimp only [SymState.setAnon] at hs1 ⊢
    have hloc_eq : (Ω.setAnon u (C.plug v_new)).locals = Ω.locals := rfl
    have hab_eq : (Ω.setAnon u (C.plug v_new)).abs = Ω.abs := rfl
    rw [hloc_eq, hab_eq]; grind

private theorem cs_containsBorrowRes_list_false {ℓ : LLBC.Loan} {fs : List SymVal}
    (h : (fs.attach.any fun ⟨f, _⟩ => f.containsBorrowRes ℓ) = false) :
    ∀ f ∈ fs, f.containsBorrowRes ℓ = false := by
  rw [List.any_eq_false] at h
  intro f hf; exact Bool.eq_false_iff.mpr fun hc => h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩) hc

private theorem cs_rat_add_eq_zero_iff_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 0) : a = 0 ∧ b = 0 := by
  have _ := ha; have _ := hb; have _ := hab
  constructor <;> grind

mutual
  private theorem cs_valResFracSum_eq_zero_of_alias_zero (ownsSnap : LLBC.Loan → Bool)
      (L : LLBC.Loan → LLBC.Loan) (ℓ_root ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (v : SymVal),
        v.containsBorrowRes ℓ_root = false →
        (∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys → valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id F ℓ v = 0) →
        valResFracSum ownsSnap L F ℓ_phys v = 0
    | F, .borrowRes ℓ _ => fun hroot halias => by
      rw [valResFracSum.eq_def]; dsimp only; split
      · rename_i hEq
        have h0 := halias ℓ (fun he => by subst he; simp [SymVal.containsBorrowRes] at hroot) (beq_iff_eq.mp hEq)
        rw [valResFracSum.eq_def] at h0; simpa using h0
      · rfl
    | F, .loanShr ℓ snap => fun hroot halias => by
      rw [valResFracSum.eq_def]; dsimp only; split
      · rfl
      · rename_i hos
        refine cs_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F.atInner snap
          (by simpa [SymVal.containsBorrowRes] using hroot) (fun ℓ' hne hL => ?_)
        have h0 := halias ℓ' hne hL; rw [valResFracSum.eq_def] at h0; simpa [hos] using h0
    | F, .box inner => fun hroot halias => by
      rw [valResFracSum.eq_def]
      exact cs_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F.atInner inner
        (by simpa [SymVal.containsBorrowRes] using hroot) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valResFracSum.eq_def] at h0; exact h0)
    | F, .borrowMut _ inner => fun hroot halias => by
      rw [valResFracSum.eq_def]
      exact cs_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F.atInner inner
        (by simpa [SymVal.containsBorrowRes] using hroot) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valResFracSum.eq_def] at h0; exact h0)
    | F, .tuple fs => fun hroot halias => by
      rw [valResFracSum.eq_def]
      exact cs_valResFracSumList_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F 0 fs
        (cs_containsBorrowRes_list_false (by simpa [SymVal.containsBorrowRes] using hroot)) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valResFracSum.eq_def] at h0; exact h0)
    | F, .variant _ _ _ fs => fun hroot halias => by
      rw [valResFracSum.eq_def]
      exact cs_valResFracSumList_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F 0 fs
        (cs_containsBorrowRes_list_false (by simpa [SymVal.containsBorrowRes] using hroot)) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valResFracSum.eq_def] at h0; exact h0)
    | F, .array _ fs => fun hroot halias => by
      rw [valResFracSum.eq_def]
      exact cs_valResFracSumList_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F 0 fs
        (cs_containsBorrowRes_list_false (by simpa [SymVal.containsBorrowRes] using hroot)) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valResFracSum.eq_def] at h0; exact h0)
    | F, .slice _ fs => fun hroot halias => by
      rw [valResFracSum.eq_def]
      exact cs_valResFracSumList_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F 0 fs
        (cs_containsBorrowRes_list_false (by simpa [SymVal.containsBorrowRes] using hroot)) (fun ℓ hne hL => by have h0 := halias ℓ hne hL; rw [valResFracSum.eq_def] at h0; exact h0)
    | _, .bot _ | _, .loanMut _ _ | _, .ignored _ | _, .sym _ _ | _, .symB _ _
    | _, .bool _ | _, .int _ _ | _, .char _ | _, .fnDef _
    | _, .boxDerefPtr _ _ | _, .borrowShr _ _ | _, .borrowFake _ => fun _ _ => by rw [valResFracSum.eq_def]
  termination_by _ v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem cs_valResFracSumList_eq_zero_of_alias_zero (ownsSnap : LLBC.Loan → Bool)
      (L : LLBC.Loan → LLBC.Loan) (ℓ_root ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal),
        (∀ f ∈ fs, f.containsBorrowRes ℓ_root = false) →
        (∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys → valResFracSumList (fun ℓ' => ownsSnap (L ℓ')) id F ℓ k fs = 0) →
        valResFracSumList ownsSnap L F ℓ_phys k fs = 0
    | _, _, [] => fun _ _ => by rw [valResFracSumList.eq_def]
    | F, k, f :: fs => fun hroot halias => by
      rw [valResFracSumList.eq_def]; dsimp only
      have hpart : ∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
          valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F.atIdx k) ℓ f = 0 ∧
          valResFracSumList (fun ℓ' => ownsSnap (L ℓ')) id F ℓ (k + 1) fs = 0 := fun ℓ hne hL => by
        have h0 := halias ℓ hne hL; rw [valResFracSumList.eq_def] at h0
        exact cs_rat_add_eq_zero_iff_nonneg (valResFracSum_nonneg _ id ℓ _ f) (valResFracSumList_nonneg _ id ℓ F (k + 1) fs) h0
      rw [cs_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys (F.atIdx k) f
          (hroot f (.head _)) (fun ℓ hne hL => (hpart ℓ hne hL).1),
        cs_valResFracSumList_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F (k + 1) fs
          (fun g hg => hroot g (.tail _ hg)) (fun ℓ hne hL => (hpart ℓ hne hL).2),
        Rat.add_zero]
  termination_by _ _ fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem cs_absEntriesResFracSum_eq_zero_of_alias_zero (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_root ℓ_phys : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, (∀ ℓ v, e = .borrowMut ℓ v → v.containsBorrowRes ℓ_root = false) ∧
        (∀ ℓ snap, e = .loanShr ℓ snap → snap.containsBorrowRes ℓ_root = false)) →
      (∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys → absEntriesResFracSum (fun ℓ' => ownsSnap (L ℓ')) id es fs ℓ = 0) →
      absEntriesResFracSum ownsSnap L es fs ℓ_phys = 0
  | [], _, _, _ | _, [], _, _ => by simp [absEntriesResFracSum]
  | e :: es, f :: fs, hroot, halias => by
    rw [absEntriesResFracSum_cons]
    have hpart : ∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
        absEntryResFracVal (fun ℓ' => ownsSnap (L ℓ')) id ℓ e f = 0 ∧
        absEntriesResFracSum (fun ℓ' => ownsSnap (L ℓ')) id es fs ℓ = 0 := fun ℓ hne hL => by
      have h0 := halias ℓ hne hL; rw [absEntriesResFracSum_cons] at h0
      exact cs_rat_add_eq_zero_iff_nonneg (absEntryResFracVal_nonneg _ id ℓ e f) (absEntriesResFracSum_nonneg _ id ℓ es fs) h0
    have ⟨hbm, hls⟩ := hroot e (.head _)
    have hhd0 : absEntryResFracVal ownsSnap L ℓ_phys e f = 0 := by
      cases e with
      | borrowMut ℓ' v => cases f with | none | parked | shr _ => rfl | sub F_in => cases v with
        | ignored _ => rfl
        | _ => exact cs_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F_in _ (hbm ℓ' _ rfl) (fun ℓ hne hL => (hpart ℓ hne hL).1)
      | loanShr ℓ' snap => cases f with | none | parked | shr _ => rfl | sub F_in =>
        dsimp only [absEntryResFracVal]; split
        · rfl
        · rename_i hos
          refine cs_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F_in snap (hls ℓ' snap rfl) (fun ℓ hne hL => ?_)
          have hh := (hpart ℓ hne hL).1; dsimp only [absEntryResFracVal] at hh; simpa [hos] using hh
      | loanMut _ _ | borrowShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => cases f <;> rfl
    rw [hhd0, Rat.zero_add]
    exact cs_absEntriesResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys es fs
      (fun g hg => hroot g (.tail _ hg)) (fun ℓ hne hL => (hpart ℓ hne hL).2)

private theorem cs_rat_sum_map_eq_zero {α : Type _} (f : α → Rat) :
    ∀ (xs : List α), (∀ x ∈ xs, 0 ≤ f x) → (xs.map f).sum = 0 → ∀ x ∈ xs, f x = 0
  | [], _, _, _, h => by cases h
  | y :: ys, hn, hz, x, hx => by
    simp only [List.map_cons, List.sum_cons] at hz
    have ⟨hy0, hys0⟩ := cs_rat_add_eq_zero_iff_nonneg (hn y (.head _))
      (os_rat_sum_nonneg _ _ fun z hz' => hn z (.tail _ hz')) hz
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hy0
    · exact cs_rat_sum_map_eq_zero f ys (fun z hz' => hn z (.tail _ hz')) hys0 x hmem

private theorem cs_stateResOnlyFracSum_eq_zero_of_alias_zero
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_root ℓ_phys : LLBC.Loan)
    (Ω : SymState) (F_loc : LocalId → BorShrFracMap)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (hnoRes : ¬ Ω.containsBorrowShrRes ℓ_root)
    (halias : ∀ ℓ_v, ℓ_v ≠ ℓ_root → L ℓ_v = ℓ_phys →
      stateResOnlyFracSum (fun ℓ' => ownsSnap (L ℓ')) Ω id F_loc F_anon F_abs ℓ_v = 0) :
    stateResOnlyFracSum ownsSnap Ω L F_loc F_anon F_abs ℓ_phys = 0 := by
  have hpart : ∀ ℓ_v, ℓ_v ≠ ℓ_root → L ℓ_v = ℓ_phys →
      ((Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_loc p.1) ℓ_v v).sum = 0 ∧
       (Ω.anons.toList.map fun p => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_anon p.1) ℓ_v p.2).sum = 0 ∧
       (Ω.abs.map fun A => absEntriesResFracSum (fun ℓ' => ownsSnap (L ℓ')) id A.entries (F_abs A.id) ℓ_v).sum = 0) := by
    intro ℓ_v hne hL
    have h0 := halias ℓ_v hne hL
    unfold stateResOnlyFracSum at h0
    have hl : 0 ≤ (Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_loc p.1) ℓ_v v).sum :=
      os_rat_sum_nonneg _ _ fun ⟨_, s⟩ _ => by cases s with | dead _ => exact Rat.le_refl | live v => exact valResFracSum_nonneg _ _ _ _ _
    have ha : 0 ≤ (Ω.anons.toList.map fun p => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_anon p.1) ℓ_v p.2).sum :=
      os_rat_sum_nonneg _ _ fun ⟨_, _⟩ _ => valResFracSum_nonneg _ _ _ _ _
    have hb : 0 ≤ (Ω.abs.map fun A => absEntriesResFracSum (fun ℓ' => ownsSnap (L ℓ')) id A.entries (F_abs A.id) ℓ_v).sum :=
      os_rat_sum_nonneg _ _ fun _ _ => absEntriesResFracSum_nonneg _ _ _ _ _
    obtain ⟨hla, hhb⟩ := cs_rat_add_eq_zero_iff_nonneg (Rat.add_nonneg hl ha) hb h0
    obtain ⟨hhl, hha⟩ := cs_rat_add_eq_zero_iff_nonneg hl ha hla
    exact ⟨hhl, hha, hhb⟩
  unfold stateResOnlyFracSum
  rw [os_rat_sum_eq_zero Ω.locals.toList _ (fun ⟨x, s⟩ hm => by
      cases s with
      | dead _ => rfl
      | live v =>
        have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
        exact cs_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys (F_loc x) v
          (Bool.eq_false_iff.mpr fun hc => hnoRes (Or.inl ⟨x, v, hx, SymVal.containsBorrowShrRes_of_containsBorrowRes hc⟩))
          (fun ℓ_v hne hL => by
            have hz := (hpart ℓ_v hne hL).1
            have hn : ∀ p ∈ Ω.locals.toList, 0 ≤ match p.2 with | .dead _ => (0 : Rat) | .live w => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_loc p.1) ℓ_v w :=
              fun ⟨_, sl⟩ _ => by cases sl with | dead _ => exact Rat.le_refl | live _ => exact valResFracSum_nonneg _ _ _ _ _
            have := cs_rat_sum_map_eq_zero (fun p : LocalId × LocalSlot => match p.2 with | .dead _ => (0 : Rat) | .live w => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_loc p.1) ℓ_v w) Ω.locals.toList hn hz ⟨x, .live v⟩ hm
            simpa using this)),
    os_rat_sum_eq_zero Ω.anons.toList _ (fun ⟨u, v⟩ hm => by
      have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
      exact cs_valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys (F_anon u) v
        (Bool.eq_false_iff.mpr fun hc => hnoRes (Or.inr (Or.inl ⟨u, v, hu, SymVal.containsBorrowShrRes_of_containsBorrowRes hc⟩)))
        (fun ℓ_v hne hL => by
          have hz := (hpart ℓ_v hne hL).2.1
          have hn : ∀ p ∈ Ω.anons.toList, 0 ≤ valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_anon p.1) ℓ_v p.2 :=
            fun ⟨_, _⟩ _ => valResFracSum_nonneg _ _ _ _ _
          exact cs_rat_sum_map_eq_zero (fun p : LLBC.Unnamed × SymVal => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_anon p.1) ℓ_v p.2) Ω.anons.toList hn hz ⟨u, v⟩ hm)),
    os_rat_sum_eq_zero Ω.abs _ (fun A hA =>
      cs_absEntriesResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys A.entries (F_abs A.id)
        (fun en hen => ⟨fun ℓ v heq => Bool.eq_false_iff.mpr fun hc => by subst heq; exact hnoRes (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ v, hen, by simp [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes_of_containsBorrowRes hc]⟩⟩)),
          fun ℓ snap heq => Bool.eq_false_iff.mpr fun hc => by subst heq; exact hnoRes (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ snap, hen, by simp [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes_of_containsBorrowRes hc]⟩⟩))⟩)
        (fun ℓ_v hne hL => by
          have hz := (hpart ℓ_v hne hL).2.2
          have hn : ∀ B ∈ Ω.abs, 0 ≤ absEntriesResFracSum (fun ℓ' => ownsSnap (L ℓ')) id B.entries (F_abs B.id) ℓ_v :=
            fun _ _ => absEntriesResFracSum_nonneg _ _ _ _ _
          exact cs_rat_sum_map_eq_zero (fun B : Sym.RegionAbs => absEntriesResFracSum (fun ℓ' => ownsSnap (L ℓ')) id B.entries (F_abs B.id) ℓ_v) Ω.abs hn hz A hA))]
  simp [Rat.add_zero]

private theorem cs_plugCtx_atCtx_self (F : BorShrFracMap) (C : SymValCtx) :
    F.plugCtx C (F.atCtx C) = F := by
  have hg : (F.plugCtx C (F.atCtx C)).get? = F.get? :=
    funext fun p => funext fun ℓ => BorShrFracMap.plugCtx_atCtx_self C F p ℓ
  cases h₁ : F.plugCtx C (F.atCtx C); cases F; rw [h₁] at hg; exact congrArg BorShrFracMap.mk hg

/-- Compute exact `stateResOnlyFracSum ... e.ℓ_phys = optQpVal (F_bor.get? [] ℓ)` for
    `activateResBor` from `hnoRes₁ : ¬ Ω₁.containsBorrowShrRes ℓ` + `e.hshadow.2.2`. -/
theorem cs_stateResOnlyFracSum_activateResBor_eq
    {ownsSnap : LLBC.Loan → Bool} {L : LLBC.Loan → LLBC.Loan}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac}
    {Ω Ω₁ : SymState} {h_bor : SymHole} {ℓ : LLBC.Loan} {ty_bor : SymTy} {ℓ_phys : LLBC.Loan}
    (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
    (hns : h_bor.insideLoanShr = false)
    (hclear₁ : h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) = some Ω₁)
    (hnoRes₁ : ¬ Ω₁.containsBorrowShrRes ℓ)
    (hL : L ℓ = ℓ_phys)
    (halias : ∀ ℓ_v, ℓ_v ≠ ℓ → L ℓ_v = ℓ_phys →
      stateResOnlyFracSum (fun ℓ' => ownsSnap (L ℓ')) Ω id F_loc F_anon F_abs ℓ_v = 0) :
    let F_bor := match h_bor with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C
    stateResOnlyFracSum ownsSnap Ω L F_loc F_anon F_abs ℓ_phys = optQpVal (F_bor.get? [] ℓ) := by
  have hzero₁ : stateResOnlyFracSum ownsSnap Ω₁ L F_loc F_anon F_abs ℓ_phys = 0 := by
    refine cs_stateResOnlyFracSum_eq_zero_of_alias_zero ownsSnap L ℓ ℓ_phys Ω₁ F_loc F_anon F_abs hnoRes₁
      fun ℓ_v hne hLv => ?_
    have hle := cb_stateResOnlyFracSum_write_bot_le (ownsSnap := fun ℓ' => ownsSnap (L ℓ'))
      (L := id) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) hbor hns hclear₁ ℓ_v
    have hnn := stateResOnlyFracSum_nonneg (fun ℓ' => ownsSnap (L ℓ')) Ω₁ id F_loc F_anon F_abs ℓ_v
    have hz0 := halias ℓ_v hne hLv
    grind
  cases h_bor with
  | localHole x C =>
    let F_bor := (F_loc x).atCtx C
    have hsh := cs_stateResOnlyFracSum_write_hole ownsSnap L F_loc F_anon F_abs F_bor hbor hns hclear₁ ℓ_phys
    have hbot0 : valResFracSum ownsSnap L F_bor ℓ_phys (.bot (.ref .erased ty_bor .Mut)) = 0 := by
      rw [valResFracSum.eq_def]
    have hres_v : valResFracSum ownsSnap L F_bor ℓ_phys (.borrowRes ℓ ty_bor) = optQpVal (F_bor.get? [] ℓ) := by
      rw [valResFracSum.eq_def]; simp [hL]
    have hid_f : (fun y => if y = x then (F_loc x).plugCtx C F_bor else F_loc y) = F_loc := by
      funext y; by_cases hy : y = x <;> simp [hy, F_bor, cs_plugCtx_atCtx_self]
    dsimp only at hsh; rw [hbot0, hres_v, hid_f, hzero₁] at hsh; grind
  | anonHole u C =>
    let F_bor := (F_anon u).atCtx C
    have hsh := cs_stateResOnlyFracSum_write_hole ownsSnap L F_loc F_anon F_abs F_bor hbor hns hclear₁ ℓ_phys
    have hbot0 : valResFracSum ownsSnap L F_bor ℓ_phys (.bot (.ref .erased ty_bor .Mut)) = 0 := by
      rw [valResFracSum.eq_def]
    have hres_v : valResFracSum ownsSnap L F_bor ℓ_phys (.borrowRes ℓ ty_bor) = optQpVal (F_bor.get? [] ℓ) := by
      rw [valResFracSum.eq_def]; simp [hL]
    have hid_a : (fun w => if w = u then (F_anon u).plugCtx C F_bor else F_anon w) = F_anon := by
      funext w; by_cases hw : w = u <;> simp [hw, F_bor, cs_plugCtx_atCtx_self]
    dsimp only at hsh; rw [hbot0, hres_v, hid_a, hzero₁] at hsh; grind

end SharedGeneralHoleWriteHelpers

/-! ## Section 1.2: General `SymHole` Write Conjuncts, `findLoanShr?`, & `LocalShrLoanLedger` Drop -/

section GeneralHoleWriteConjuncts

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem cs_extract_loanShr_count_pos (ℓ : LLBC.Loan) :
    ∀ (C : SymValCtx) (v snap : SymVal),
      C.extract? v = some (.loanShr ℓ snap) →
      1 ≤ (shrLoansInVal v).count ℓ := by
  intro C v snap he; rw [SymValCtx.extract?_eq_some_iff] at he; subst he
  have h1 := (shrLoansInVal_plug_perm C (.loanShr ℓ snap)).count_eq ℓ
  have h2 : 1 ≤ (shrLoansInVal (.loanShr ℓ snap)).count ℓ :=
    List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ _).mpr (by simp [SymVal.containsLoanShr]))
  rw [List.count_append] at h1
  omega

private theorem cs_extract_loanShr_unique_in_val (ℓ : LLBC.Loan) :
    ∀ (C₁ : SymValCtx) {v s₁ s₂ : SymVal} {C₂ : SymValCtx},
      (shrLoansInVal v).count ℓ ≤ 1 →
      C₁.extract? v = some (.loanShr ℓ s₁) →
      C₂.extract? v = some (.loanShr ℓ s₂) →
      s₁ = s₂ := by
  intro C₁; induction C₁ with
  | hole =>
    intro v s₁ s₂ C₂ hcnt he₁ he₂
    simp only [SymValCtx.extract?, Option.some.injEq] at he₁; subst he₁
    cases C₂ with
    | hole => simp only [SymValCtx.extract?, Option.some.injEq, SymVal.loanShr.injEq] at he₂; exact he₂.2
    | loanShr _ C₂' =>
      simp only [SymValCtx.extract?] at he₂; split at he₂
      · have hp := cs_extract_loanShr_count_pos ℓ C₂' s₁ s₂ he₂
        have hls : shrLoansInVal (.loanShr ℓ s₁) = ℓ :: shrLoansInVal s₁ := by simp [shrLoansInVal]
        rw [hls, List.count_cons_self] at hcnt; omega
      · cases he₂
    | _ => simp [SymValCtx.extract?] at he₂
  | loanShr ℓ' C₁' ih =>
    intro v s₁ s₂ C₂ hcnt he₁ he₂
    cases v <;> simp [SymValCtx.extract?] at he₁
    rename_i ℓ₀ sn₀; rcases he₁ with ⟨rfl, he₁'⟩
    have hls : shrLoansInVal (.loanShr ℓ' sn₀) = ℓ' :: shrLoansInVal sn₀ := by simp [shrLoansInVal]
    cases C₂ with
    | hole =>
      simp only [SymValCtx.extract?, Option.some.injEq, SymVal.loanShr.injEq] at he₂
      rcases he₂ with ⟨hℓ, rfl⟩; subst hℓ
      have hp := cs_extract_loanShr_count_pos _ C₁' _ _ he₁'
      rw [hls, List.count_cons_self] at hcnt; omega
    | loanShr _ C₂' =>
      simp only [SymValCtx.extract?] at he₂; split at he₂
      · rw [hls, List.count_cons] at hcnt; exact ih (by omega) he₁' he₂
      · cases he₂
    | _ => simp [SymValCtx.extract?] at he₂
  | box C₁' ih | borrowMut _ C₁' ih =>
    intro v s₁ s₂ C₂ hcnt he₁ he₂
    cases v <;> simp [SymValCtx.extract?] at he₁
    all_goals
      try (rcases he₁ with ⟨rfl, he₁⟩)
      cases C₂ <;> simp [SymValCtx.extract?] at he₂
      try (rcases he₂ with ⟨_, he₂⟩)
      exact ih (by simpa [shrLoansInVal, collectInVal_box, collectInVal_borrowMut] using hcnt) he₁ he₂
  | tuple p₁ C₁' q₁ ih | variant _ _ _ p₁ C₁' q₁ ih
  | array _ p₁ C₁' q₁ ih | slice _ p₁ C₁' q₁ ih =>
    intro v s₁ s₂ C₂ hcnt he₁ he₂
    have hflat_le : ∀ (pa : List SymVal) (m₁ : SymVal) (qa : List SymVal),
        (shrLoansInVal m₁).count ℓ ≤ ((pa ++ m₁ :: qa).flatMap shrLoansInVal).count ℓ ∧
        (∀ (pb : List SymVal) (m₂ : SymVal) (qb : List SymVal),
          pa ++ m₁ :: qa = pb ++ m₂ :: qb → pa.length < pb.length →
          (shrLoansInVal m₁).count ℓ + (shrLoansInVal m₂).count ℓ ≤ ((pa ++ m₁ :: qa).flatMap shrLoansInVal).count ℓ) := by
      intro pa m₁ qa
      refine ⟨by simp [List.flatMap_append, List.flatMap_cons, List.count_append]; omega, ?_⟩
      intro pb m₂ qb h2 hlt
      have hg := congrArg (·[pb.length]?) h2
      obtain ⟨k, hk⟩ : ∃ k, pb.length - pa.length = k + 1 := ⟨pb.length - pa.length - 1, by omega⟩
      rw [List.getElem?_append_right (Nat.le_of_lt hlt), hk, List.getElem?_cons_succ,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hg
      obtain ⟨qa₁, qa₂, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hg)
      simp [List.flatMap_append, List.flatMap_cons, List.count_append]; omega
    have hlist_step : ∀ {C_a C_b : SymValCtx} {fs p₁ q₁ p₂ q₂ : List SymVal} {m₁ m₂ : SymVal},
        (fs.flatMap shrLoansInVal).count ℓ ≤ 1 →
        fs = p₁ ++ m₁ :: q₁ → C_a.extract? m₁ = some (.loanShr ℓ s₁) →
        fs = p₂ ++ m₂ :: q₂ → C_b.extract? m₂ = some (.loanShr ℓ s₂) →
        (∀ {v s₁' s₂' : SymVal} {C₂' : SymValCtx}, (shrLoansInVal v).count ℓ ≤ 1 →
          C_a.extract? v = some (.loanShr ℓ s₁') → C₂'.extract? v = some (.loanShr ℓ s₂') → s₁' = s₂') →
        s₁ = s₂ := by
      intro C_a C_b fs p₁ q₁ p₂ q₂ m₁ m₂ hcnt_fs hfs₁ hex₁ hfs₂ hex₂ ih'
      rw [hfs₁] at hcnt_fs
      by_cases hlen_eq : p₁.length = p₂.length
      · obtain ⟨_, rfl, _⟩ := cb_list_append_cons_eq_set (hfs₁.symm.trans hfs₂) hlen_eq.symm
        exact ih' (Nat.le_trans (hflat_le p₁ m₁ q₁).1 hcnt_fs) hex₁ hex₂
      · exfalso
        have hp₁ := cs_extract_loanShr_count_pos ℓ C_a m₁ s₁ hex₁
        have hp₂ := cs_extract_loanShr_count_pos ℓ C_b m₂ s₂ hex₂
        rcases Nat.lt_or_gt_of_ne hlen_eq with hlt | hgt
        · have hsum := (hflat_le p₁ m₁ q₁).2 p₂ m₂ q₂ (hfs₁.symm.trans hfs₂) hlt; omega
        · have hsum := (hflat_le p₂ m₂ q₂).2 p₁ m₁ q₁ (hfs₂.symm.trans hfs₁) hgt
          rw [hfs₁.symm.trans hfs₂] at hcnt_fs; omega
    cases v <;> simp only [SymValCtx.extract?] at he₁ <;> try (simp at he₁; done)
    all_goals
      try (split at he₁ <;> try (simp at he₁; done))
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at he₁
      rcases he₁ with ⟨m₁, hfs₁, hex₁⟩
      cases C₂ <;> simp only [SymValCtx.extract?] at he₂ <;> try (simp at he₂; done)
      try (split at he₂ <;> try (simp at he₂; done))
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at he₂
      rcases he₂ with ⟨m₂, hfs₂, hex₂⟩
      exact hlist_step (by simpa [shrLoansInVal] using hcnt) hfs₁ hex₁ hfs₂ hex₂ ih

/-- Under `StateWF.partialWF.uniqueLoanDefs`, any two `isHoleTarget` reads of `.loanShr ℓ _`
    in `Ω` agree on the snapshot `s₁ = s₂`. -/
theorem cs_readTarget_loanShr_unique
    {ext : ExtSigEnv} {opaqueAdts : List TypeDeclId} {Ω : SymState}
    (hwf : StateWF krate opaqueAdts ext Ω)
    {ℓ : LLBC.Loan} {t₁ t₂ : SymReadTarget} {s₁ s₂ : SymVal}
    (ht₁ : t₁.isHoleTarget = true) (ht₂ : t₂.isHoleTarget = true)
    (hr₁ : t₁.read? Ω = some (.loanShr ℓ s₁)) (hr₂ : t₂.read? Ω = some (.loanShr ℓ s₂)) :
    s₁ = s₂ := by
  have hdef : Ω.allLoanDefs.count ℓ ≤ 1 :=
    (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ
  rw [SymState.count_allLoanDefs_eq] at hdef
  have hloc_pos : ∀ (y : LocalId) (vy : SymVal) (Cy : SymValCtx) (sn : SymVal), Ω.getLocal? y = some (.live vy) →
      Cy.extract? vy = some (.loanShr ℓ sn) →
      (shrLoansInVal vy).count ℓ ≥ 1 ∧
      (shrLoansInVal vy).count ℓ + ((Ω.locals.erase y).toList.flatMap (fun p => p.2.shrLoans)).count ℓ =
        (Ω.locals.toList.flatMap (fun p => p.2.shrLoans)).count ℓ := by
    intro y vy Cy sn hy hex
    have hb := count_flatMap_extTreeMap_erase Ω.locals LocalSlot.shrLoans y ℓ
    simp only [SymState.getLocal?] at hy; rw [hy] at hb
    exact ⟨cs_extract_loanShr_count_pos ℓ Cy vy sn hex,
      by change _ + (shrLoansInVal vy).count ℓ = _ at hb; omega⟩
  have han_pos : ∀ (u : LLBC.Unnamed) (vu : SymVal) (Cu : SymValCtx) (sn : SymVal), Ω.getAnon? u = some vu →
      Cu.extract? vu = some (.loanShr ℓ sn) →
      (shrLoansInVal vu).count ℓ ≥ 1 ∧
      (shrLoansInVal vu).count ℓ + ((Ω.anons.erase u).toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ =
        (Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ := by
    intro u vu Cu sn hu hex
    have hb := count_flatMap_extTreeMap_erase Ω.anons shrLoansInVal u ℓ
    simp only [SymState.getAnon?] at hu; rw [hu] at hb
    exact ⟨cs_extract_loanShr_count_pos ℓ Cu vu sn hex,
      by change _ + (shrLoansInVal vu).count ℓ = _ at hb; omega⟩
  have habs_entry_shr : ∀ (en : AbsProjEntry) (ve : SymVal),
      en.val? = some ve → shrLoansInAbsEntry en = shrLoansInVal ve := by
    intro en ve hve; cases en <;> simp [AbsProjEntry.val?, shrLoansInAbsEntry] at hve ⊢ <;> subst hve <;> simp [shrLoansInVal]
  have habs_pos : ∀ (aid : AbsId) (idx : Nat) (Ca : SymValCtx) (sn : SymVal)
      (A : Sym.RegionAbs) (en : AbsProjEntry) (ve : SymVal),
      Ω.findAbs? aid = some A → A.entries[idx]? = some en → en.val? = some ve →
      Ca.extract? ve = some (.loanShr ℓ sn) →
      (shrLoansInVal ve).count ℓ ≥ 1 ∧
      (shrLoansInVal ve).count ℓ ≤ (shrLoansInAbs A).count ℓ ∧
      (shrLoansInAbs A).count ℓ ≤ (Ω.abs.flatMap shrLoansInAbs).count ℓ := by
    intro aid idx Ca sn A en ve hfa hen hve hex
    obtain ⟨pa, qa, hA_eq⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa)
    obtain ⟨pe, qe, he_eq⟩ := List.append_of_mem (List.mem_of_getElem? hen)
    refine ⟨cs_extract_loanShr_count_pos ℓ Ca ve sn hex, ?_, ?_⟩
    · unfold shrLoansInAbs; rw [he_eq]
      simp [List.flatMap_append, List.flatMap_cons, List.count_append, habs_entry_shr en ve hve]; omega
    · rw [hA_eq]; simp [List.flatMap_append, List.flatMap_cons, List.count_append]; omega
  cases t₁ with
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₁
  | symHole h₁ =>
    cases h₁ with
    | localHole y₁ C₁ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr₁
      cases hy₁ : Ω.getLocal? y₁ <;> simp [hy₁] at hr₁
      rename_i sl₁; cases sl₁ <;> simp at hr₁; rename_i v₁
      have hp₁ := hloc_pos y₁ v₁ C₁ s₁ hy₁ hr₁
      cases t₂ with
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₂
      | absHole aid₂ idx₂ C₂ =>
        simp only [SymReadTarget.read?] at hr₂
        cases hfa₂ : Ω.findAbs? aid₂ <;> simp [hfa₂] at hr₂; rename_i A₂
        cases he₂ : A₂.entries[idx₂]? <;> simp [he₂] at hr₂; rename_i en₂
        cases hv₂ : en₂.val? <;> simp [hv₂] at hr₂; rename_i ve₂
        have hp₂ := habs_pos aid₂ idx₂ C₂ s₂ A₂ en₂ ve₂ hfa₂ he₂ hv₂ hr₂; omega
      | symHole h₂ =>
        cases h₂ with
        | anonHole u₂ C₂ =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₂
          cases hu₂ : Ω.getAnon? u₂ <;> simp [hu₂] at hr₂; rename_i vu₂
          have hp₂ := han_pos u₂ vu₂ C₂ s₂ hu₂ hr₂; omega
        | localHole y₂ C₂ =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₂
          cases hy₂ : Ω.getLocal? y₂ <;> simp [hy₂] at hr₂
          rename_i sl₂; cases sl₂ <;> simp at hr₂; rename_i v₂
          by_cases hyy : y₁ = y₂
          · subst hyy; rw [hy₁] at hy₂; injection hy₂ with h'; injection h' with h'; subst h'
            exact cs_extract_loanShr_unique_in_val ℓ C₁ (by omega) hr₁ hr₂
          · have hb₂ := count_flatMap_extTreeMap_erase (Ω.locals.erase y₁) LocalSlot.shrLoans y₂ ℓ
            have hgy₂ : (Ω.locals.erase y₁)[y₂]? = some (.live v₂) := by
              rw [Std.ExtTreeMap.getElem?_erase]; simp [Std.LawfulEqCmp.compare_eq_iff_eq, hyy]; exact hy₂
            rw [hgy₂] at hb₂; change _ + (shrLoansInVal v₂).count ℓ = _ at hb₂
            have hc₂ := cs_extract_loanShr_count_pos ℓ C₂ v₂ s₂ hr₂; omega
    | anonHole u₁ C₁ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr₁
      cases hu₁ : Ω.getAnon? u₁ <;> simp [hu₁] at hr₁; rename_i v₁
      have hp₁ := han_pos u₁ v₁ C₁ s₁ hu₁ hr₁
      cases t₂ with
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₂
      | absHole aid₂ idx₂ C₂ =>
        simp only [SymReadTarget.read?] at hr₂
        cases hfa₂ : Ω.findAbs? aid₂ <;> simp [hfa₂] at hr₂; rename_i A₂
        cases he₂ : A₂.entries[idx₂]? <;> simp [he₂] at hr₂; rename_i en₂
        cases hv₂ : en₂.val? <;> simp [hv₂] at hr₂; rename_i ve₂
        have hp₂ := habs_pos aid₂ idx₂ C₂ s₂ A₂ en₂ ve₂ hfa₂ he₂ hv₂ hr₂; omega
      | symHole h₂ =>
        cases h₂ with
        | localHole y₂ C₂ =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₂
          cases hy₂ : Ω.getLocal? y₂ <;> simp [hy₂] at hr₂
          rename_i sl₂; cases sl₂ <;> simp at hr₂; rename_i v₂
          have hp₂ := hloc_pos y₂ v₂ C₂ s₂ hy₂ hr₂; omega
        | anonHole u₂ C₂ =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₂
          cases hu₂ : Ω.getAnon? u₂ <;> simp [hu₂] at hr₂; rename_i v₂
          by_cases huu : u₁ = u₂
          · subst huu; rw [hu₁] at hu₂; injection hu₂ with h'; subst h'
            exact cs_extract_loanShr_unique_in_val ℓ C₁ (by omega) hr₁ hr₂
          · have hb₂ := count_flatMap_extTreeMap_erase (Ω.anons.erase u₁) shrLoansInVal u₂ ℓ
            have hgu₂ : (Ω.anons.erase u₁)[u₂]? = some v₂ := by
              rw [Std.ExtTreeMap.getElem?_erase]; simp [Std.LawfulEqCmp.compare_eq_iff_eq, huu]; exact hu₂
            rw [hgu₂] at hb₂; change _ + (shrLoansInVal v₂).count ℓ = _ at hb₂
            have hc₂ := cs_extract_loanShr_count_pos ℓ C₂ v₂ s₂ hr₂; omega
  | absHole aid₁ idx₁ C₁ =>
    simp only [SymReadTarget.read?] at hr₁
    cases hfa₁ : Ω.findAbs? aid₁ <;> simp [hfa₁] at hr₁; rename_i A₁
    cases he₁ : A₁.entries[idx₁]? <;> simp [he₁] at hr₁; rename_i en₁
    cases hv₁ : en₁.val? <;> simp [hv₁] at hr₁; rename_i ve₁
    have hp₁ := habs_pos aid₁ idx₁ C₁ s₁ A₁ en₁ ve₁ hfa₁ he₁ hv₁ hr₁
    cases t₂ with
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₂
    | symHole h₂ =>
      cases h₂ with
      | localHole y₂ C₂ =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr₂
        cases hy₂ : Ω.getLocal? y₂ <;> simp [hy₂] at hr₂
        rename_i sl₂; cases sl₂ <;> simp at hr₂; rename_i v₂
        have hp₂ := hloc_pos y₂ v₂ C₂ s₂ hy₂ hr₂; omega
      | anonHole u₂ C₂ =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr₂
        cases hu₂ : Ω.getAnon? u₂ <;> simp [hu₂] at hr₂; rename_i v₂
        have hp₂ := han_pos u₂ v₂ C₂ s₂ hu₂ hr₂; omega
    | absHole aid₂ idx₂ C₂ =>
      simp only [SymReadTarget.read?] at hr₂
      cases hfa₂ : Ω.findAbs? aid₂ <;> simp [hfa₂] at hr₂; rename_i A₂
      cases he₂ : A₂.entries[idx₂]? <;> simp [he₂] at hr₂; rename_i en₂
      cases hv₂ : en₂.val? <;> simp [hv₂] at hr₂; rename_i ve₂
      have hA₁_id : A₁.id = aid₁ := by simpa [beq_iff_eq] using List.find?_some hfa₁
      have hA₂_id : A₂.id = aid₂ := by simpa [beq_iff_eq] using List.find?_some hfa₂
      by_cases haa : aid₁ = aid₂
      · subst haa; rw [hfa₁] at hfa₂; injection hfa₂ with hA; subst hA
        by_cases hii : idx₁ = idx₂
        · subst hii; rw [he₁] at he₂; injection he₂ with hen; subst hen
          rw [hv₁] at hv₂; injection hv₂ with hve; subst hve
          exact cs_extract_loanShr_unique_in_val ℓ C₁ (by omega) hr₁ hr₂
        · exfalso
          have htwo : ∀ (es : List AbsProjEntry) {i j : Nat} {ei ej : AbsProjEntry},
              i < j → es[i]? = some ei → es[j]? = some ej →
              (shrLoansInAbsEntry ei).count ℓ + (shrLoansInAbsEntry ej).count ℓ ≤
                (es.flatMap shrLoansInAbsEntry).count ℓ := by
            intro es i j ei ej hij hi hj
            have hlt_len : i < es.length := (List.getElem?_eq_some_iff.mp hi).1
            let p1 := es.take i; let r1 := es.drop i
            have hr1 : es = p1 ++ r1 := (List.take_append_drop i es).symm
            have hp1_len : p1.length = i := by simp [p1, Nat.le_of_lt hlt_len]
            cases h_r1 : r1 with
            | nil => rw [hr1, h_r1, List.getElem?_append_right (by omega), hp1_len, Nat.sub_self] at hi; simp at hi
            | cons x1 q1 =>
              rw [h_r1] at hr1
              rw [hr1, List.getElem?_append_right (by omega), hp1_len, Nat.sub_self, List.getElem?_cons_zero] at hi
              injection hi with h'; subst h'
              obtain ⟨k, hk⟩ : ∃ k, j - i = k + 1 := ⟨j - i - 1, by omega⟩
              rw [hr1, List.getElem?_append_right (by omega), hp1_len, hk, List.getElem?_cons_succ] at hj
              obtain ⟨q1a, q1b, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hj)
              rw [hr1]; simp [List.flatMap_append, List.flatMap_cons, List.count_append]; omega
          have hc₁ := cs_extract_loanShr_count_pos ℓ C₁ ve₁ s₁ hr₁
          have hc₂ := cs_extract_loanShr_count_pos ℓ C₂ ve₂ s₂ hr₂
          have hA_le := hp₁.2.2
          rcases Nat.lt_or_gt_of_ne hii with hlt | hgt
          · have h2 := htwo A₁.entries hlt he₁ he₂
            change _ + _ ≤ (shrLoansInAbs A₁).count ℓ at h2
            rw [habs_entry_shr en₁ ve₁ hv₁, habs_entry_shr en₂ ve₂ hv₂] at h2; omega
          · have h2 := htwo A₁.entries hgt he₂ he₁
            change _ + _ ≤ (shrLoansInAbs A₁).count ℓ at h2
            rw [habs_entry_shr en₁ ve₁ hv₁, habs_entry_shr en₂ ve₂ hv₂] at h2; omega
      · exfalso
        have hm₁ := List.mem_of_find?_eq_some hfa₁
        have hm₂ := List.mem_of_find?_eq_some hfa₂
        obtain ⟨pa, qa, hΩ_abs⟩ := List.append_of_mem hm₁
        have hm₂' : A₂ ∈ pa ∨ A₂ ∈ qa := by
          rw [hΩ_abs, List.mem_append, List.mem_cons] at hm₂
          rcases hm₂ with h1 | rfl | h2
          · exact Or.inl h1
          · exact absurd (hA₁_id.symm.trans hA₂_id) haa
          · exact Or.inr h2
        have hp₂ := habs_pos aid₂ idx₂ C₂ s₂ A₂ en₂ ve₂ hfa₂ he₂ hv₂ hr₂
        rcases hm₂' with h_in_pa | h_in_qa
        · obtain ⟨pa₁, pa₂, rfl⟩ := List.append_of_mem h_in_pa
          rw [hΩ_abs] at hdef; simp [List.flatMap_append, List.flatMap_cons, List.count_append] at hdef; omega
        · obtain ⟨qa₁, qa₂, rfl⟩ := List.append_of_mem h_in_qa
          rw [hΩ_abs] at hdef; simp [List.flatMap_append, List.flatMap_cons, List.count_append] at hdef; omega

/-- Under `StateWF.partialWF.uniqueLoanDefs`, two `SymHole`s reading `.loanShr ℓ _` in `Ω`
    agree on `snap`. -/
theorem cs_symHole_read?_loanShr_unique
    {ext : ExtSigEnv} {opaqueAdts : List TypeDeclId} {Ω : SymState}
    (hwf : StateWF krate opaqueAdts ext Ω)
    {h₁ h₂ : SymHole} {ℓ : LLBC.Loan} {sn₁ sn₂ : SymVal}
    (hr₁ : h₁.read? Ω = some (.loanShr ℓ sn₁)) (hr₂ : h₂.read? Ω = some (.loanShr ℓ sn₂)) :
    sn₁ = sn₂ :=
  cs_readTarget_loanShr_unique hwf (t₁ := .symHole h₁) (t₂ := .symHole h₂) rfl rfl hr₁ hr₂

private theorem cs_plug_ind_sub (P : SymVal → Prop)
    (h_box : ∀ {inner}, P (.box inner) → P inner)
    (h_bm : ∀ {ℓ inner}, P (.borrowMut ℓ inner) → P inner)
    (h_ls : ∀ {ℓ snap}, P (.loanShr ℓ snap) → P snap)
    (h_tup : ∀ {fs}, P (.tuple fs) → ∃ f ∈ fs, P f)
    (h_var : ∀ {tid vid d fs}, P (.variant tid vid d fs) → ∃ f ∈ fs, P f)
    (h_arr : ∀ {et es}, P (.array et es) → ∃ e ∈ es, P e)
    (h_sl : ∀ {et es}, P (.slice et es) → ∃ e ∈ es, P e)
    (mk_box : ∀ {inner}, P inner → P (.box inner))
    (mk_bm : ∀ {ℓ inner}, P inner → P (.borrowMut ℓ inner))
    (mk_ls : ∀ {ℓ snap}, P snap → P (.loanShr ℓ snap))
    (mk_tup : ∀ {fs f}, f ∈ fs → P f → P (.tuple fs))
    (mk_var : ∀ {tid vid d fs f}, f ∈ fs → P f → P (.variant tid vid d fs))
    (mk_arr : ∀ {et es e}, e ∈ es → P e → P (.array et es))
    (mk_sl : ∀ {et es e}, e ∈ es → P e → P (.slice et es))
    {v_old v_new : SymVal} (h_end : P v_new → P v_old) :
    ∀ (C : SymValCtx), P (C.plug v_new) → P (C.plug v_old)
  | .hole, h => h_end h
  | .box _, h => mk_box (cs_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
      mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl h_end _ (h_box h))
  | .borrowMut _ _, h => mk_bm (cs_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
      mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl h_end _ (h_bm h))
  | .loanShr _ _, h => mk_ls (cs_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
      mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl h_end _ (h_ls h))
  | .tuple pre _ post, h => by
    obtain ⟨f, hf, hpf⟩ := h_tup h; rcases List.mem_append.mp hf with hp | hrest
    · exact mk_tup (List.mem_append_left _ hp) hpf
    · rcases List.mem_cons.mp hrest with rfl | hq
      · exact mk_tup (by simp) (cs_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
          mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl h_end _ hpf)
      · exact mk_tup (List.mem_append_right _ (List.mem_cons_of_mem _ hq)) hpf
  | .variant _ _ _ pre _ post, h => by
    obtain ⟨f, hf, hpf⟩ := h_var h; rcases List.mem_append.mp hf with hp | hrest
    · exact mk_var (List.mem_append_left _ hp) hpf
    · rcases List.mem_cons.mp hrest with rfl | hq
      · exact mk_var (by simp) (cs_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
          mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl h_end _ hpf)
      · exact mk_var (List.mem_append_right _ (List.mem_cons_of_mem _ hq)) hpf
  | .array _ pre _ post, h => by
    obtain ⟨f, hf, hpf⟩ := h_arr h; rcases List.mem_append.mp hf with hp | hrest
    · exact mk_arr (List.mem_append_left _ hp) hpf
    · rcases List.mem_cons.mp hrest with rfl | hq
      · exact mk_arr (by simp) (cs_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
          mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl h_end _ hpf)
      · exact mk_arr (List.mem_append_right _ (List.mem_cons_of_mem _ hq)) hpf
  | .slice _ pre _ post, h => by
    obtain ⟨f, hf, hpf⟩ := h_sl h; rcases List.mem_append.mp hf with hp | hrest
    · exact mk_sl (List.mem_append_left _ hp) hpf
    · rcases List.mem_cons.mp hrest with rfl | hq
      · exact mk_sl (by simp) (cs_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
          mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl h_end _ hpf)
      · exact mk_sl (List.mem_append_right _ (List.mem_cons_of_mem _ hq)) hpf

private theorem cs_list_any_true {xs : List SymVal} {p : SymVal → Bool}
    (h : xs.attach.any (fun ⟨f, _⟩ => p f) = true) : ∃ f ∈ xs, p f = true := by
  rw [List.any_eq_true] at h; rcases h with ⟨⟨f, hf⟩, _, hp⟩; exact ⟨f, hf, hp⟩

private theorem cs_list_any_mk {xs : List SymVal} {f : SymVal} {p : SymVal → Bool}
    (hm : f ∈ xs) (hp : p f = true) : xs.attach.any (fun ⟨g, _⟩ => p g) = true :=
  List.any_eq_true.mpr ⟨⟨f, hm⟩, List.mem_attach _ _, hp⟩

private theorem cs_write?_slot2_sub
    {Ω Ω' : SymState} {h : SymHole} {v_old v_new : SymVal}
    (hlook : h.read? Ω = some v_old) (hupd : h.write? Ω v_new = some Ω')
    (P : SymVal → Prop) (hplug : ∀ C : SymValCtx, P (C.plug v_new) → P (C.plug v_old)) :
    ((∃ y vy, Ω'.getLocal? y = some (.live vy) ∧ P vy) ∨
     (∃ u' vu, Ω'.getAnon? u' = some vu ∧ P vu)) →
    ((∃ y vy, Ω.getLocal? y = some (.live vy) ∧ P vy) ∨
     (∃ u' vu, Ω.getAnon? u' = some vu ∧ P vu)) := by
  intro hm
  rcases cntWrite?_root_replace hlook hupd with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
  · rcases hm with ⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
        subst hy; exact Or.inl ⟨y, _, hx, hplug _ hvy⟩
      · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
    · exact Or.inr ⟨u', vu, hu', hvu⟩
  · rcases hm with ⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩
    · exact Or.inl ⟨y, vy, hy, hvy⟩
    · by_cases huu : u' = u
      · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'
        subst hu'; exact Or.inr ⟨u', _, hu, hplug _ hvu⟩
      · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'; exact Or.inr ⟨u', vu, hu', hvu⟩

private theorem cs_write?_slot3_sub
    {Ω Ω' : SymState} {h : SymHole} {v_old v_new : SymVal}
    (hlook : h.read? Ω = some v_old) (hupd : h.write? Ω v_new = some Ω')
    (P : SymVal → Prop) (Q : RegionAbs → Prop)
    (hplug : ∀ C : SymValCtx, P (C.plug v_new) → P (C.plug v_old)) :
    ((∃ y vy, Ω'.getLocal? y = some (.live vy) ∧ P vy) ∨
     (∃ u' vu, Ω'.getAnon? u' = some vu ∧ P vu) ∨
     (∃ A ∈ Ω'.abs, Q A)) →
    ((∃ y vy, Ω.getLocal? y = some (.live vy) ∧ P vy) ∨
     (∃ u' vu, Ω.getAnon? u' = some vu ∧ P vu) ∨
     (∃ A ∈ Ω.abs, Q A)) := by
  have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hupd
  rintro (h1 | h2 | ⟨A, hA, hAc⟩)
  · exact (cs_write?_slot2_sub hlook hupd P hplug (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl)
  · exact (cs_write?_slot2_sub hlook hupd P hplug (Or.inr h2)).elim Or.inl (Or.inr ∘ Or.inl)
  · exact Or.inr (Or.inr ⟨A, habs ▸ hA, hAc⟩)

theorem cs_plug_symValContainsBorrowShrTy_sub_of_fn {C : SymValCtx} {v_old v_new : SymVal}
    {ℓ : LLBC.Loan} {ty_b : SymTy}
    (h_bs : symValContainsBorrowShrTy ℓ ty_b v_new → symValContainsBorrowShrTy ℓ ty_b v_old) :
    symValContainsBorrowShrTy ℓ ty_b (C.plug v_new) → symValContainsBorrowShrTy ℓ ty_b (C.plug v_old) :=
  cs_plug_ind_sub (symValContainsBorrowShrTy ℓ ty_b)
    (fun h => by cases h with | box h' => exact h')
    (fun h => by cases h with | borrowMut h' => exact h')
    (fun h => by cases h with | loanShr h' => exact h')
    (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
    .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice h_bs C

theorem cs_plug_symValContainsBorrowResTy_sub_of_fn {C : SymValCtx} {v_old v_new : SymVal}
    {ℓ : LLBC.Loan} {ty_b : SymTy}
    (h_br : symValContainsBorrowResTy ℓ ty_b v_new → symValContainsBorrowResTy ℓ ty_b v_old) :
    symValContainsBorrowResTy ℓ ty_b (C.plug v_new) → symValContainsBorrowResTy ℓ ty_b (C.plug v_old) :=
  cs_plug_ind_sub (symValContainsBorrowResTy ℓ ty_b)
    (fun h => by cases h with | box h' => exact h')
    (fun h => by cases h with | borrowMut h' => exact h')
    (fun h => by cases h with | loanShr h' => exact h')
    (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
    .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice h_br C

private theorem cs_plug_bool_sub (P : SymVal → Bool)
    (h_box : ∀ {inner}, P (.box inner) = true → P inner = true)
    (h_bm : ∀ {ℓ inner}, P (.borrowMut ℓ inner) = true → P inner = true)
    (h_ls : ∀ {ℓ snap}, P (.loanShr ℓ snap) = true → P snap = true)
    (h_tup : ∀ {fs}, P (.tuple fs) = true → ∃ f ∈ fs, P f = true)
    (h_var : ∀ {tid vid d fs}, P (.variant tid vid d fs) = true → ∃ f ∈ fs, P f = true)
    (h_arr : ∀ {et es}, P (.array et es) = true → ∃ e ∈ es, P e = true)
    (h_sl : ∀ {et es}, P (.slice et es) = true → ∃ e ∈ es, P e = true)
    (mk_box : ∀ {inner}, P inner = true → P (.box inner) = true)
    (mk_bm : ∀ {ℓ inner}, P inner = true → P (.borrowMut ℓ inner) = true)
    (mk_ls : ∀ {ℓ snap}, P snap = true → P (.loanShr ℓ snap) = true)
    (mk_tup : ∀ {fs f}, f ∈ fs → P f = true → P (.tuple fs) = true)
    (mk_var : ∀ {tid vid d fs f}, f ∈ fs → P f = true → P (.variant tid vid d fs) = true)
    (mk_arr : ∀ {et es e}, e ∈ es → P e = true → P (.array et es) = true)
    (mk_sl : ∀ {et es e}, e ∈ es → P e = true → P (.slice et es) = true)
    {v_old v_new : SymVal} (h_base : P v_new = true → P v_old = true) (C : SymValCtx) :
    P (C.plug v_new) = true → P (C.plug v_old) = true :=
  cs_plug_ind_sub (fun v => P v = true) h_box h_bm h_ls h_tup h_var h_arr h_sl
    mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl h_base C

/-- General pure backwards monotonicity across any `h.write? Ω v_new = some Ω'` when all
    occurrences of loans, symbols, borrows, and `.symB` in `v_new` are backed by `v_old`. -/
theorem cs_symHole_write?_sub
    {Ω Ω' : SymState} {h : SymHole} {v_old v_new : SymVal}
    (hlook : h.read? Ω = some v_old) (hupd : h.write? Ω v_new = some Ω')
    (h_loan : ∀ ℓ, v_new.containsLoan ℓ = true → v_old.containsLoan ℓ = true)
    (h_lshr : ∀ ℓ, v_new.containsLoanShr ℓ = true → v_old.containsLoanShr ℓ = true)
    (h_bsr : ∀ ℓ, v_new.containsBorrowShrRes ℓ = true → v_old.containsBorrowShrRes ℓ = true)
    (h_sym : ∀ σ, v_new.containsSym σ = true → v_old.containsSym σ = true)
    (h_symB : ∀ σ, v_new.containsSymB σ = true → v_old.containsSymB σ = true)
    (h_symTy : ∀ σ τ', symValContainsSymTy σ τ' v_new → symValContainsSymTy σ τ' v_old)
    (h_symBTy : ∀ σ τ', symValContainsSymBTy σ τ' v_new → symValContainsSymBTy σ τ' v_old)
    (h_bsTy : ∀ ℓ τ', symValContainsBorrowShrTy ℓ τ' v_new → symValContainsBorrowShrTy ℓ τ' v_old)
    (h_brTy : ∀ ℓ τ', symValContainsBorrowResTy ℓ τ' v_new → symValContainsBorrowResTy ℓ τ' v_old)
    (h_lmAt : ∀ ℓ τ', SymValHasLoanMutAt ℓ τ' v_new → SymValHasLoanMutAt ℓ τ' v_old) :
    Ω'.abs = Ω.abs ∧
    Ω'.staticLoans = Ω.staticLoans ∧
    (∀ s ∈ Ω'.allSyms, s ∈ Ω.allSyms) ∧
    (∀ σ τ', SymStateContainsEnvSymTy Ω' σ τ' → SymStateContainsEnvSymTy Ω σ τ') ∧
    (∀ σ τ', SymStateContainsEnvSymBTy Ω' σ τ' → SymStateContainsEnvSymBTy Ω σ τ') ∧
    (∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ) ∧
    (∀ ℓ ∈ Ω'.allLoans, ℓ ∈ Ω.allLoans) ∧
    (∀ ℓ, Ω'.containsLoanShr ℓ → Ω.containsLoanShr ℓ) ∧
    (∀ ℓ, Ω'.containsBorrowShrRes ℓ → Ω.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, SymHoleHostedLoanShr Ω' ℓ → SymHoleHostedLoanShr Ω ℓ) ∧
    (∀ ℓ, AbsHostedLoanShr Ω' ℓ → AbsHostedLoanShr Ω ℓ) ∧
    (∀ ℓ ty', hasLoanMutAt Ω' ℓ ty' → hasLoanMutAt Ω ℓ ty') ∧
    (∀ σ r τ', SymStateProjTyAt Ω' σ r τ' → SymStateProjTyAt Ω σ r τ') ∧
    (∀ ℓ ty_b,
      ((∃ y vy, Ω'.getLocal? y = some (.live vy) ∧ symValContainsBorrowShrTy ℓ ty_b vy) ∨
       (∃ u' vu, Ω'.getAnon? u' = some vu ∧ symValContainsBorrowShrTy ℓ ty_b vu) ∨
       (∃ A ∈ Ω'.abs, .borrowShr ℓ ty_b ∈ A.entries ∨
         (∃ ℓ₀ v, .loanShr ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
         (∃ ℓ₀ v, .borrowMut ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v))) →
      ((∃ y vy, Ω.getLocal? y = some (.live vy) ∧ symValContainsBorrowShrTy ℓ ty_b vy) ∨
       (∃ u' vu, Ω.getAnon? u' = some vu ∧ symValContainsBorrowShrTy ℓ ty_b vu) ∨
       (∃ A ∈ Ω.abs, .borrowShr ℓ ty_b ∈ A.entries ∨
         (∃ ℓ₀ v, .loanShr ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
         (∃ ℓ₀ v, .borrowMut ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)))) ∧
    (∀ ℓ ty_b,
      ((∃ y vy, Ω'.getLocal? y = some (.live vy) ∧ symValContainsBorrowResTy ℓ ty_b vy) ∨
       (∃ u' vu, Ω'.getAnon? u' = some vu ∧ symValContainsBorrowResTy ℓ ty_b vu)) →
      ((∃ y vy, Ω.getLocal? y = some (.live vy) ∧ symValContainsBorrowResTy ℓ ty_b vy) ∨
       (∃ u' vu, Ω.getAnon? u' = some vu ∧ symValContainsBorrowResTy ℓ ty_b vu))) := by
  have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hupd
  have hstat : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hupd
  have hplug_loan : ∀ C : SymValCtx, ∀ ℓ, (C.plug v_new).containsLoan ℓ = true → (C.plug v_old).containsLoan ℓ = true := fun C ℓ hc =>
    (mem_loansInVal_iff ℓ _).mp ((mem_loansInVal_plug C v_old ℓ).mpr
      (((mem_loansInVal_plug C v_new ℓ).mp ((mem_loansInVal_iff ℓ _).mpr hc)).elim
        Or.inl fun hm => Or.inr ((mem_loansInVal_iff ℓ v_old).mpr (h_loan ℓ ((mem_loansInVal_iff ℓ v_new).mp hm)))))
  have hplug_lshr : ∀ C : SymValCtx, ∀ ℓ, (C.plug v_new).containsLoanShr ℓ = true → (C.plug v_old).containsLoanShr ℓ = true := fun C ℓ hc =>
    (mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug C v_old ℓ).mpr
      (((mem_shrLoansInVal_plug C v_new ℓ).mp ((mem_shrLoansInVal_iff ℓ _).mpr hc)).elim
        Or.inl fun hm => Or.inr ((mem_shrLoansInVal_iff ℓ v_old).mpr (h_lshr ℓ ((mem_shrLoansInVal_iff ℓ v_new).mp hm)))))
  have hplug_bsr : ∀ C : SymValCtx, ∀ ℓ, (C.plug v_new).containsBorrowShrRes ℓ = true → (C.plug v_old).containsBorrowShrRes ℓ = true := fun C ℓ hc =>
    cs_plug_bool_sub (·.containsBorrowShrRes ℓ)
      (by simp [SymVal.containsBorrowShrRes]) (by simp [SymVal.containsBorrowShrRes]) (by simp [SymVal.containsBorrowShrRes])
      (fun h => cs_list_any_true (by simpa [SymVal.containsBorrowShrRes] using h))
      (fun h => cs_list_any_true (by simpa [SymVal.containsBorrowShrRes] using h))
      (fun h => cs_list_any_true (by simpa [SymVal.containsBorrowShrRes] using h))
      (fun h => cs_list_any_true (by simpa [SymVal.containsBorrowShrRes] using h))
      (by simp [SymVal.containsBorrowShrRes]) (by simp [SymVal.containsBorrowShrRes]) (by simp [SymVal.containsBorrowShrRes])
      (fun hm hp => by simpa [SymVal.containsBorrowShrRes] using cs_list_any_mk hm hp)
      (fun hm hp => by simpa [SymVal.containsBorrowShrRes] using cs_list_any_mk hm hp)
      (fun hm hp => by simpa [SymVal.containsBorrowShrRes] using cs_list_any_mk hm hp)
      (fun hm hp => by simpa [SymVal.containsBorrowShrRes] using cs_list_any_mk hm hp) (h_bsr ℓ) C hc
  have hplug_sym : ∀ C : SymValCtx, ∀ σ, (C.plug v_new).containsSym σ = true → (C.plug v_old).containsSym σ = true := fun C σ hc =>
    cs_plug_bool_sub (·.containsSym σ)
      (by simp [SymVal.containsSym]) (by simp [SymVal.containsSym]) (by simp [SymVal.containsSym])
      (fun h => cs_list_any_true (by simpa [SymVal.containsSym] using h))
      (fun h => cs_list_any_true (by simpa [SymVal.containsSym] using h))
      (fun h => cs_list_any_true (by simpa [SymVal.containsSym] using h))
      (fun h => cs_list_any_true (by simpa [SymVal.containsSym] using h))
      (by simp [SymVal.containsSym]) (by simp [SymVal.containsSym]) (by simp [SymVal.containsSym])
      (fun hm hp => by simpa [SymVal.containsSym] using cs_list_any_mk hm hp)
      (fun hm hp => by simpa [SymVal.containsSym] using cs_list_any_mk hm hp)
      (fun hm hp => by simpa [SymVal.containsSym] using cs_list_any_mk hm hp)
      (fun hm hp => by simpa [SymVal.containsSym] using cs_list_any_mk hm hp) (h_sym σ) C hc
  have hplug_symB : ∀ C : SymValCtx, ∀ σ, (C.plug v_new).containsSymB σ = true → (C.plug v_old).containsSymB σ = true := fun C σ hc =>
    cs_plug_bool_sub (·.containsSymB σ)
      (by simp [SymVal.containsSymB]) (by simp [SymVal.containsSymB]) (by simp [SymVal.containsSymB])
      (fun h => cs_list_any_true (by simpa [SymVal.containsSymB] using h))
      (fun h => cs_list_any_true (by simpa [SymVal.containsSymB] using h))
      (fun h => cs_list_any_true (by simpa [SymVal.containsSymB] using h))
      (fun h => cs_list_any_true (by simpa [SymVal.containsSymB] using h))
      (by simp [SymVal.containsSymB]) (by simp [SymVal.containsSymB]) (by simp [SymVal.containsSymB])
      (fun hm hp => by simpa [SymVal.containsSymB] using cs_list_any_mk hm hp)
      (fun hm hp => by simpa [SymVal.containsSymB] using cs_list_any_mk hm hp)
      (fun hm hp => by simpa [SymVal.containsSymB] using cs_list_any_mk hm hp)
      (fun hm hp => by simpa [SymVal.containsSymB] using cs_list_any_mk hm hp) (h_symB σ) C hc
  have hplug_symTy : ∀ (C : SymValCtx) σ τ', symValContainsSymTy σ τ' (C.plug v_new) → symValContainsSymTy σ τ' (C.plug v_old) := fun C σ τ' hc =>
    cs_plug_ind_sub (symValContainsSymTy σ τ')
      (fun h => by cases h with | box h' => exact h')
      (fun h => by cases h with | borrowMut h' => exact h')
      (fun h => by cases h with | loanShr h' => exact h')
      (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
      .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice (h_symTy σ τ') C hc
  have hplug_symBTy : ∀ (C : SymValCtx) σ τ', symValContainsSymBTy σ τ' (C.plug v_new) → symValContainsSymBTy σ τ' (C.plug v_old) := fun C σ τ' hc =>
    cs_plug_ind_sub (symValContainsSymBTy σ τ')
      (fun h => by cases h with | box h' => exact h')
      (fun h => by cases h with | borrowMut h' => exact h')
      (fun h => by cases h with | loanShr h' => exact h')
      (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
      .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice (h_symBTy σ τ') C hc
  have hplug_lmAt : ∀ (C : SymValCtx) ℓ τ', SymValHasLoanMutAt ℓ τ' (C.plug v_new) → SymValHasLoanMutAt ℓ τ' (C.plug v_old) := fun C ℓ τ' hc =>
    cs_plug_ind_sub (SymValHasLoanMutAt ℓ τ')
      (fun h => by cases h with | box h' => exact h')
      (fun h => by cases h with | borrowMut h' => exact h')
      (fun h => by cases h with | loanShr h' => exact h')
      (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩)
      (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
      .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice (h_lmAt ℓ τ') C hc
  refine ⟨habs, hstat, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs; rw [mem_allSyms_iff_containsSym] at hs ⊢
    exact cs_write?_slot3_sub hlook hupd _ _ (fun C => hplug_sym C s) hs
  · intro σ τ' hst; exact cs_write?_slot3_sub hlook hupd _ _ (fun C => hplug_symTy C σ τ') hst
  · intro σ τ' hst; exact cs_write?_slot3_sub hlook hupd _ _ (fun C => hplug_symBTy C σ τ') hst
  · intro σ hs; exact cs_write?_slot3_sub hlook hupd _ _ (fun C => hplug_symB C σ) hs
  · intro ℓ hℓ; rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with h1 | h2 | h3 | ⟨A, hA, hcA⟩
    · exact (cs_write?_slot2_sub hlook hupd _ (fun C => hplug_loan C ℓ) (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl)
    · exact (cs_write?_slot2_sub hlook hupd _ (fun C => hplug_loan C ℓ) (Or.inr h2)).elim Or.inl (Or.inr ∘ Or.inl)
    · exact Or.inr (Or.inr (Or.inl (by dsimp only [SymState.getStaticLoan?] at h3 ⊢; rw [hstat] at h3; exact h3)))
    · exact Or.inr (Or.inr (Or.inr ⟨A, habs ▸ hA, hcA⟩))
  · intro ℓ hℓ
    rcases hℓ with h1 | h2 | h3 | ⟨A, hA, hcA⟩
    · exact (cs_write?_slot2_sub hlook hupd _ (fun C => hplug_lshr C ℓ) (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl)
    · exact (cs_write?_slot2_sub hlook hupd _ (fun C => hplug_lshr C ℓ) (Or.inr h2)).elim Or.inl (Or.inr ∘ Or.inl)
    · exact Or.inr (Or.inr (Or.inl (by dsimp only [SymState.getStaticLoan?] at h3 ⊢; rw [hstat] at h3; exact h3)))
    · exact Or.inr (Or.inr (Or.inr ⟨A, habs ▸ hA, hcA⟩))
  · intro ℓ hℓ; exact cs_write?_slot3_sub hlook hupd _ _ (fun C => hplug_bsr C ℓ) hℓ
  · intro ℓ ⟨sh, snap, hr⟩
    rcases cntWrite?_root_replace hlook hupd with ⟨x, _, _, hx, heq, rfl⟩ | ⟨u, _, _, hu, heq, rfl⟩
    · cases sh with
      | localHole y C₁ =>
        by_cases hyx : y = x
        · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr
          rw [SymValCtx.extract?_eq_some_iff] at hr
          have hcs : (h.ctx.plug v_new).containsLoanShr ℓ = true := by
            rw [hr]; exact (mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug C₁ (.loanShr ℓ snap) ℓ).mpr
              (Or.inr (by simp [shrLoansInVal])))
          exact cb_symHoleHostedLoanShr_of_local hx (heq ▸ hplug_lshr h.ctx ℓ hcs)
        · exact ⟨.localHole y C₁, snap, by rwa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr⟩
      | anonHole u₁ C₁ => exact ⟨.anonHole u₁ C₁, snap, hr⟩
    · cases sh with
      | localHole y C₁ => exact ⟨.localHole y C₁, snap, hr⟩
      | anonHole u₁ C₁ =>
        by_cases huu : u₁ = u
        · subst huu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr
          rw [SymValCtx.extract?_eq_some_iff] at hr
          have hcs : (h.ctx.plug v_new).containsLoanShr ℓ = true := by
            rw [hr]; exact (mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug C₁ (.loanShr ℓ snap) ℓ).mpr
              (Or.inr (by simp [shrLoansInVal])))
          exact cb_symHoleHostedLoanShr_of_anon hu (heq ▸ hplug_lshr h.ctx ℓ hcs)
        · exact ⟨.anonHole u₁ C₁, snap, by rwa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hr⟩
  · intro ℓ ⟨A, hA, sn, he⟩; exact ⟨A, habs ▸ hA, sn, he⟩
  · intro ℓ ty' hm; exact cs_write?_slot3_sub hlook hupd _ _ (fun C => hplug_lmAt C ℓ ty') hm
  · intro σ r τ' hp
    rcases hp with ⟨A, hA, e, he, hm⟩ | ⟨hb, hreg⟩
    · exact Or.inl ⟨A, habs ▸ hA, e, he, hm⟩
    · exact Or.inr ⟨cs_write?_slot3_sub hlook hupd _ _ (fun C => hplug_symBTy C σ τ') hb, hreg⟩
  · intro ℓ ty_b hbs
    exact cs_write?_slot3_sub hlook hupd _ _ (fun _ => cs_plug_symValContainsBorrowShrTy_sub_of_fn (h_bsTy ℓ ty_b)) hbs
  · intro ℓ ty_b hbr
    exact cs_write?_slot2_sub hlook hupd _ (fun _ => cs_plug_symValContainsBorrowResTy_sub_of_fn (h_brTy ℓ ty_b)) hbr

private theorem cs_keys_eq {α β₁ β₂ : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m₁ : Std.ExtTreeMap α β₁ cmp) (m₂ : Std.ExtTreeMap α β₂ cmp)
    (hdom : ∀ k : α, m₁[k]?.isSome = m₂[k]?.isSome) :
    m₁.toList.map Prod.fst = m₂.toList.map Prod.fst := by
  have hp₁ : (m₁.toList.map Prod.fst).Pairwise (fun a b => cmp a b = .lt) :=
    List.pairwise_map.mpr m₁.ordered_keys_toList
  have hp₂ : (m₂.toList.map Prod.fst).Pairwise (fun a b => cmp a b = .lt) :=
    List.pairwise_map.mpr m₂.ordered_keys_toList
  have hmem : ∀ k : α, k ∈ m₁.toList.map Prod.fst ↔ k ∈ m₂.toList.map Prod.fst := fun k => by
    simp only [List.mem_map, Prod.exists, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
    constructor <;> rintro ⟨v, b, hv, rfl⟩
    · have hs : m₂[v]?.isSome = true := (hdom v).symm.trans (by simp [hv])
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hs; exact ⟨v, b', hb', rfl⟩
    · have hs : m₁[v]?.isSome = true := (hdom v).trans (by simp [hv])
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hs; exact ⟨v, b', hb', rfl⟩
  have hlt_irrefl : ∀ a, ¬ (cmp a a = .lt) := fun a ha => by
    rw [Std.ReflCmp.compare_self (cmp := cmp) (a := a)] at ha; cases ha
  have hlt_asymm : ∀ a b, cmp a b = .lt → ¬ (cmp b a = .lt) := fun a b hab hba =>
    hlt_irrefl a (Std.TransCmp.lt_trans hab hba)
  clear hdom
  revert hp₂
  generalize m₁.toList.map Prod.fst = l₁ at hp₁ hmem ⊢
  generalize m₂.toList.map Prod.fst = l₂ at hmem ⊢
  intro hp₂
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons y _ => exact False.elim (List.not_mem_nil ((hmem y).mpr (.head _)))
  | cons x xs ih =>
    cases l₂ with | nil => exact False.elim (List.not_mem_nil ((hmem x).mp (.head _))) | cons y ys =>
      rw [List.pairwise_cons] at hp₁ hp₂
      have hxy : x = y := by
        rcases List.mem_cons.mp ((hmem x).mp (.head _)) with h0 | hx_ys
        · exact h0
        · rcases List.mem_cons.mp ((hmem y).mpr (.head _)) with h0 | hy_xs
          · exact h0.symm
          · exact False.elim (hlt_asymm x y (hp₁.1 y hy_xs) (hp₂.1 x hx_ys))
      subst hxy; congr 1
      refine ih hp₁.2 ys (fun z => ⟨fun hz => ?_, fun hz => ?_⟩) hp₂.2
      · rcases List.mem_cons.mp ((hmem z).mp (.tail _ hz)) with rfl | h0
        · exact False.elim (hlt_irrefl z (hp₁.1 z hz))
        · exact h0
      · rcases List.mem_cons.mp ((hmem z).mpr (.tail _ hz)) with rfl | h0
        · exact False.elim (hlt_irrefl z (hp₂.1 z hz))
        · exact h0

private theorem cs_map_fst_findSome {α β γ : Type} (xs : List (α × β)) (g : α → Option γ) :
    xs.findSome? (fun p => g p.1) = (xs.map Prod.fst).findSome? g := by
  induction xs with | nil => rfl | cons p xs ih => simp [List.findSome?_cons, ih]

private theorem cs_findSome?_mem {α β : Type} {xs : List α} {f : α → Option β} {b : β}
    (hs : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at hs
  | cons a rest ih =>
    simp only [List.findSome?_cons] at hs
    cases hfa : f a with
    | some y => rw [hfa] at hs; injection hs with hy; subst hy; exact ⟨a, .head _, hfa⟩
    | none => rw [hfa] at hs; obtain ⟨a', ha', hfa'⟩ := ih hs; exact ⟨a', .tail _ ha', hfa'⟩

/-- General `findLoanShr?` preservation across `h.write? Ω₁ v_new = some Ω₂` (`hns : h.insideLoanShr = false`)
    for any `ℓ` where `v_old ↦ v_new` preserves `findLoanShrInVal? ℓ` (covers BOTH `v_old, v_new` without
    `.loanShr ℓ` AND `#1`'s `.loanShr ℓ₀ snap ↦ snap` for `ℓ ≠ ℓ₀`). -/
theorem cs_findLoanShr?_preserves_of_hole_write
    {Ω₁ Ω₂ : SymState} {h : SymHole} {v_old v_new : SymVal}
    (hns : h.insideLoanShr = false)
    (hread : h.read? Ω₁ = some v_old)
    (hwrite : h.write? Ω₁ v_new = some Ω₂) :
    ∀ ℓ t₁ snap,
      ((findLoanShrInVal? ℓ v_old = none ∧ findLoanShrInVal? ℓ v_new = none) ∨
       ∃ C₁ C₂ sn₀, findLoanShrInVal? ℓ v_old = some C₁ ∧ findLoanShrInVal? ℓ v_new = some C₂ ∧
         C₁.extract? v_old = some (.loanShr ℓ sn₀) ∧ C₂.extract? v_new = some (.loanShr ℓ sn₀)) →
      findLoanShr? Ω₁ ℓ = some t₁ → t₁.isHoleTarget = true →
      t₁.read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t₂, findLoanShr? Ω₂ ℓ = some t₂ ∧ t₂.isHoleTarget = true ∧
        t₂.read? Ω₂ = some (.loanShr ℓ snap) := by
  have find_plug_list : ∀ (ℓ : LLBC.Loan) (pre post : List SymVal) {a₁ a₂ : SymVal},
      ((findLoanShrInVal? ℓ a₁ = none ∧ findLoanShrInVal? ℓ a₂ = none) ∨
       ∃ C₁ C₂ snap,
         findLoanShrInVal? ℓ a₁ = some C₁ ∧ findLoanShrInVal? ℓ a₂ = some C₂ ∧
         C₁.extract? a₁ = some (.loanShr ℓ snap) ∧ C₂.extract? a₂ = some (.loanShr ℓ snap)) →
      ((findLoanShrInList? ℓ (pre ++ a₁ :: post) = none ∧ findLoanShrInList? ℓ (pre ++ a₂ :: post) = none) ∨
       ∃ p₁ p₂ C₁ C₂ q₁ q₂ snap,
         findLoanShrInList? ℓ (pre ++ a₁ :: post) = some (p₁, C₁, q₁) ∧
         findLoanShrInList? ℓ (pre ++ a₂ :: post) = some (p₂, C₂, q₂) ∧
         (∃ mid₁, pre ++ a₁ :: post = p₁ ++ mid₁ :: q₁ ∧ C₁.extract? mid₁ = some (.loanShr ℓ snap)) ∧
         (∃ mid₂, pre ++ a₂ :: post = p₂ ++ mid₂ :: q₂ ∧ C₂.extract? mid₂ = some (.loanShr ℓ snap))) := by
    intro ℓ pre post a₁ a₂ hmid
    induction pre with
    | nil =>
      simp only [List.nil_append, findLoanShrInList?]
      rcases hmid with ⟨hn1, hn2⟩ | ⟨C₁, C₂, snap, hs1, hs2, he1, he2⟩
      · simp only [hn1, hn2]
        cases hpost : findLoanShrInList? ℓ post with
        | none => exact Or.inl ⟨rfl, rfl⟩
        | some t₀ =>
          rcases t₀ with ⟨p₀, C₀, q₀⟩
          obtain ⟨mid₀, snap₀, hsp, hex₀⟩ := findLoanShrInList?_sound ℓ post p₀ C₀ q₀ hpost
          exact Or.inr ⟨a₁ :: p₀, a₂ :: p₀, C₀, C₀, q₀, q₀, snap₀, rfl, rfl,
            ⟨mid₀, by simp [hsp], hex₀⟩, ⟨mid₀, by simp [hsp], hex₀⟩⟩
      · simp only [hs1, hs2]
        exact Or.inr ⟨[], [], C₁, C₂, post, post, snap, rfl, rfl, ⟨a₁, rfl, he1⟩, ⟨a₂, rfl, he2⟩⟩
    | cons x xs ih =>
      simp only [List.cons_append, findLoanShrInList?]
      cases hx : findLoanShrInVal? ℓ x with
      | some Cx =>
        obtain ⟨snap, hex⟩ := findLoanShrInVal?_sound ℓ x Cx hx
        exact Or.inr ⟨[], [], Cx, Cx, xs ++ a₁ :: post, xs ++ a₂ :: post, snap, rfl, rfl, ⟨x, rfl, hex⟩, ⟨x, rfl, hex⟩⟩
      | none =>
        rcases ih with ⟨hn1, hn2⟩ | ⟨p₁, p₂, C₁, C₂, q₁, q₂, snap, hs1, hs2, ⟨mid₁, hsp1, he1⟩, ⟨mid₂, hsp2, he2⟩⟩
        · simp [hn1, hn2]
        · simp only [hs1, hs2, Option.map_some]
          exact Or.inr ⟨x :: p₁, x :: p₂, C₁, C₂, q₁, q₂, snap, rfl, rfl,
            ⟨mid₁, by simp [hsp1], he1⟩, ⟨mid₂, by simp [hsp2], he2⟩⟩
  have find_plug : ∀ (ℓ : LLBC.Loan) {m₁ m₂ : SymVal},
      ((findLoanShrInVal? ℓ m₁ = none ∧ findLoanShrInVal? ℓ m₂ = none) ∨
       ∃ C₁ C₂ snap,
         findLoanShrInVal? ℓ m₁ = some C₁ ∧ findLoanShrInVal? ℓ m₂ = some C₂ ∧
         C₁.extract? m₁ = some (.loanShr ℓ snap) ∧ C₂.extract? m₂ = some (.loanShr ℓ snap)) →
      ∀ (C : SymValCtx), C.insideLoanShr = false →
        ((findLoanShrInVal? ℓ (C.plug m₁) = none ∧ findLoanShrInVal? ℓ (C.plug m₂) = none) ∨
         ∃ C₁ C₂ snap,
           findLoanShrInVal? ℓ (C.plug m₁) = some C₁ ∧ findLoanShrInVal? ℓ (C.plug m₂) = some C₂ ∧
           C₁.extract? (C.plug m₁) = some (.loanShr ℓ snap) ∧
           C₂.extract? (C.plug m₂) = some (.loanShr ℓ snap)) := by
    intro ℓ m₁ m₂ hmid C hnsC
    induction C with
    | hole => exact hmid
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hnsC
    | box C_i ih =>
      rcases ih (by simpa [SymValCtx.insideLoanShr] using hnsC) with ⟨hn1, hn2⟩ | ⟨C₁, C₂, snap, hs1, hs2, he1, he2⟩
      · exact Or.inl ⟨by simp [SymValCtx.plug, findLoanShrInVal?, hn1], by simp [SymValCtx.plug, findLoanShrInVal?, hn2]⟩
      · exact Or.inr ⟨.box C₁, .box C₂, snap, by simp [SymValCtx.plug, findLoanShrInVal?, hs1],
          by simp [SymValCtx.plug, findLoanShrInVal?, hs2],
          by simp [SymValCtx.plug, SymValCtx.extract?, he1], by simp [SymValCtx.plug, SymValCtx.extract?, he2]⟩
    | borrowMut ℓ' C_i ih =>
      rcases ih (by simpa [SymValCtx.insideLoanShr] using hnsC) with ⟨hn1, hn2⟩ | ⟨C₁, C₂, snap, hs1, hs2, he1, he2⟩
      · exact Or.inl ⟨by simp [SymValCtx.plug, findLoanShrInVal?, hn1], by simp [SymValCtx.plug, findLoanShrInVal?, hn2]⟩
      · exact Or.inr ⟨.borrowMut ℓ' C₁, .borrowMut ℓ' C₂, snap, by simp [SymValCtx.plug, findLoanShrInVal?, hs1],
          by simp [SymValCtx.plug, findLoanShrInVal?, hs2],
          by simp [SymValCtx.plug, SymValCtx.extract?, he1], by simp [SymValCtx.plug, SymValCtx.extract?, he2]⟩
    | tuple pre C_i post ih =>
      rcases find_plug_list ℓ pre post (ih (by simpa [SymValCtx.insideLoanShr] using hnsC)) with
        ⟨hn1, hn2⟩ | ⟨p₁, p₂, C₁, C₂, q₁, q₂, snap, hs1, hs2, ⟨_, hsp1, he1⟩, ⟨_, hsp2, he2⟩⟩
      · exact Or.inl ⟨by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hn1],
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hn2]⟩
      · exact Or.inr ⟨.tuple p₁ C₁ q₁, .tuple p₂ C₂ q₂, snap,
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hs1],
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hs2],
          by simp [SymValCtx.plug, hsp1, SymValCtx.extract?, he1],
          by simp [SymValCtx.plug, hsp2, SymValCtx.extract?, he2]⟩
    | variant tid vid disc pre C_i post ih =>
      rcases find_plug_list ℓ pre post (ih (by simpa [SymValCtx.insideLoanShr] using hnsC)) with
        ⟨hn1, hn2⟩ | ⟨p₁, p₂, C₁, C₂, q₁, q₂, snap, hs1, hs2, ⟨_, hsp1, he1⟩, ⟨_, hsp2, he2⟩⟩
      · exact Or.inl ⟨by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hn1],
          by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hn2]⟩
      · exact Or.inr ⟨.variant tid vid disc p₁ C₁ q₁, .variant tid vid disc p₂ C₂ q₂, snap,
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hs1],
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hs2],
          by simp [SymValCtx.plug, hsp1, SymValCtx.extract?, he1],
          by simp [SymValCtx.plug, hsp2, SymValCtx.extract?, he2]⟩
    | array et pre C_i post ih =>
      rcases find_plug_list ℓ pre post (ih (by simpa [SymValCtx.insideLoanShr] using hnsC)) with
        ⟨hn1, hn2⟩ | ⟨p₁, p₂, C₁, C₂, q₁, q₂, snap, hs1, hs2, ⟨_, hsp1, he1⟩, ⟨_, hsp2, he2⟩⟩
      · exact Or.inl ⟨by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hn1],
          by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hn2]⟩
      · exact Or.inr ⟨.array et p₁ C₁ q₁, .array et p₂ C₂ q₂, snap,
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hs1],
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hs2],
          by simp [SymValCtx.plug, hsp1, SymValCtx.extract?, he1],
          by simp [SymValCtx.plug, hsp2, SymValCtx.extract?, he2]⟩
    | slice et pre C_i post ih =>
      rcases find_plug_list ℓ pre post (ih (by simpa [SymValCtx.insideLoanShr] using hnsC)) with
        ⟨hn1, hn2⟩ | ⟨p₁, p₂, C₁, C₂, q₁, q₂, snap, hs1, hs2, ⟨_, hsp1, he1⟩, ⟨_, hsp2, he2⟩⟩
      · exact Or.inl ⟨by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hn1],
          by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hn2]⟩
      · exact Or.inr ⟨.slice et p₁ C₁ q₁, .slice et p₂ C₂ q₂, snap,
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hs1],
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hs2],
          by simp [SymValCtx.plug, hsp1, SymValCtx.extract?, he1],
          by simp [SymValCtx.plug, hsp2, SymValCtx.extract?, he2]⟩
  have treeMap_step : ∀ {κ β : Type} [DecidableEq κ] {cmp : κ → κ → Ordering}
      [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
      (ℓ : LLBC.Loan) {Ω_a Ω_b : SymState} (m₁ m₂ : Std.ExtTreeMap κ β cmp)
      (val? : β → Option SymVal) (mkHole : κ → SymValCtx → SymHole)
      (k₀ : κ) (C : SymValCtx) (v_a v_b : SymVal),
      ((findLoanShrInVal? ℓ v_a = none ∧ findLoanShrInVal? ℓ v_b = none) ∨
       ∃ C₁ C₂ sn₀, findLoanShrInVal? ℓ v_a = some C₁ ∧ findLoanShrInVal? ℓ v_b = some C₂ ∧
         C₁.extract? v_a = some (.loanShr ℓ sn₀) ∧ C₂.extract? v_b = some (.loanShr ℓ sn₀)) →
      C.insideLoanShr = false →
      (∀ k : κ, m₁[k]?.isSome = m₂[k]?.isSome) →
      (m₁[k₀]? >>= val?) = some (C.plug v_a) →
      (m₂[k₀]? >>= val?) = some (C.plug v_b) →
      (∀ k ≠ k₀, m₂[k]? = m₁[k]?) →
      (∀ k Ck sn, (m₁[k]? >>= val?) = some (Ck.plug (.loanShr ℓ sn)) →
        (SymReadTarget.symHole (mkHole k Ck)).read? Ω_a = some (.loanShr ℓ sn)) →
      (∀ k Ck sn, (m₂[k]? >>= val?) = some (Ck.plug (.loanShr ℓ sn)) →
        (SymReadTarget.symHole (mkHole k Ck)).read? Ω_b = some (.loanShr ℓ sn)) →
      let g₁ : κ → Option SymReadTarget := fun k =>
        (m₁[k]? >>= val?).bind fun v' => (findLoanShrInVal? ℓ v').map fun Ck => .symHole (mkHole k Ck)
      let g₂ : κ → Option SymReadTarget := fun k =>
        (m₂[k]? >>= val?).bind fun v' => (findLoanShrInVal? ℓ v').map fun Ck => .symHole (mkHole k Ck)
      (m₁.toList.findSome? (fun p => g₁ p.1) = none ∧ m₂.toList.findSome? (fun p => g₂ p.1) = none) ∨
      ∃ b₁ b₂ sn, m₁.toList.findSome? (fun p => g₁ p.1) = some b₁ ∧
        m₂.toList.findSome? (fun p => g₂ p.1) = some b₂ ∧
        b₁.isHoleTarget = true ∧ b₂.isHoleTarget = true ∧
        b₁.read? Ω_a = some (.loanShr ℓ sn) ∧ b₂.read? Ω_b = some (.loanShr ℓ sn) := by
    intro κ β _ cmp _ _ ℓ Ω_a Ω_b m₁ m₂ val? mkHole k₀ C v_a v_b hmid hnsC hdom hk₀ hk₀' hne hr1 hr2
    dsimp only; simp only [cs_map_fst_findSome]; rw [cs_keys_eq m₁ m₂ hdom]
    generalize m₁.toList.map Prod.fst = ks
    induction ks with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons k ks ih =>
      simp only [List.findSome?_cons]
      by_cases hk : k = k₀
      · subst hk; simp only [hk₀, hk₀', Option.bind_some]
        rcases find_plug ℓ hmid C hnsC with ⟨hn1, hn2⟩ | ⟨C₁, C₂, sn, hs1, hs2, he1, he2⟩
        · simp only [hn1, hn2, Option.map_none]; exact ih
        · simp only [hs1, hs2, Option.map_some]
          refine Or.inr ⟨.symHole (mkHole k C₁), .symHole (mkHole k C₂), sn, rfl, rfl, rfl, rfl,
            hr1 k C₁ sn ?_, hr2 k C₂ sn ?_⟩
          · rw [hk₀, SymValCtx.extract?_eq_some_iff.mp he1]
          · rw [hk₀', SymValCtx.extract?_eq_some_iff.mp he2]
      · simp only [hne k hk]
        cases hmk : (m₁[k]? >>= val?) with
        | none => exact ih
        | some vk =>
          cases hfk : findLoanShrInVal? ℓ vk with
          | none => simp only [Option.bind_some, Option.map_none]; exact ih
          | some Ck =>
            obtain ⟨sn, hex⟩ := findLoanShrInVal?_sound ℓ vk Ck hfk
            simp only [Option.bind_some, Option.map_some]
            have hpl := hmk.trans (congrArg some (SymValCtx.extract?_eq_some_iff.mp hex))
            exact Or.inr ⟨.symHole (mkHole k Ck), .symHole (mkHole k Ck), sn, rfl, rfl, rfl, rfl,
              hr1 k Ck sn hpl, hr2 k Ck sn (by rw [hne k hk]; exact hpl)⟩
  intro ℓ t₁ snap hmid hf₁ ht₁ hr₁
  cases h with
  | localHole x C =>
    simp only [SymHole.read?, SymHole.write?] at hread hwrite
    cases hx : Ω₁.getLocal? x <;> simp [hx] at hread hwrite
    rename_i s; cases s <;> simp at hread hwrite
    rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread; rcases hwrite with ⟨_, rfl⟩
    have hstep := treeMap_step ℓ (Ω_a := Ω₁) (Ω_b := Ω₁.setLocal x (.live (C.plug v_new)))
      Ω₁.locals (Ω₁.setLocal x (.live (C.plug v_new))).locals
      (fun | .dead _ => none | .live v => some v) SymHole.localHole x C v_old v_new hmid
      (by dsimp only [SymHole.insideLoanShr, SymHole.ctx] at hns; exact hns)
      (fun y => by
        by_cases hy : y = x
        · subst hy; simp [SymState.setLocal, hx]
        · exact congrArg Option.isSome (SymState.getLocal?_setLocal_ne Ω₁ _ hy.symm).symm)
      (by simp [show Ω₁.locals[x]? = some (.live (C.plug v_old)) from hx])
      (by change ((Ω₁.setLocal x (.live (C.plug v_new))).getLocal? x >>= _) = _; simp [SymState.getLocal?_setLocal_self])
      (fun y hy => by change (Ω₁.setLocal x _).getLocal? y = Ω₁.getLocal? y; exact SymState.getLocal?_setLocal_ne Ω₁ _ hy.symm)
      (fun y Cy sn hy => by
        cases hgy : Ω₁.getLocal? y <;> simp [show Ω₁.locals[y]? = Ω₁.getLocal? y from rfl, hgy] at hy
        rename_i sy; cases sy <;> simp at hy; simp [SymReadTarget.read?, SymHole.read?, hgy, hy])
      (fun y Cy sn hy => by
        have hgy' : (Ω₁.setLocal x (.live (C.plug v_new))).locals[y]? =
            (Ω₁.setLocal x (.live (C.plug v_new))).getLocal? y := rfl
        cases hgy : (Ω₁.setLocal x (.live (C.plug v_new))).getLocal? y <;> simp [hgy', hgy] at hy
        rename_i sy; cases sy <;> simp at hy; simp [SymReadTarget.read?, SymHole.read?, hgy, hy])
    have hloc_fn : ∀ st : SymState,
        (st.locals.toList.findSome? fun p => match st.getLocal? p.1 with
          | some (.live v') => (findLoanShrInVal? ℓ v').map fun Cy => SymReadTarget.symHole (.localHole p.1 Cy) | _ => none) =
        st.locals.toList.findSome? fun p => (st.locals[p.1]? >>= fun | .dead _ => none | .live v => some v).bind fun v' =>
          (findLoanShrInVal? ℓ v').map fun Cy => SymReadTarget.symHole (.localHole p.1 Cy) := fun st => by
      congr 1; funext p; cases st.locals[p.1]? with | none => rfl | some s => cases s <;> rfl
    unfold findLoanShr? at hf₁ ⊢; dsimp only at hf₁ ⊢
    rcases hstep with ⟨hn1, hn2⟩ | ⟨b₁, b₂, sn, hs1, hs2, _, hb2, hrb1, hrb2⟩
    · rw [hloc_fn Ω₁, hn1] at hf₁; rw [hloc_fn (Ω₁.setLocal x _), hn2]
      have hnot_loc : ∀ y Cy, t₁ ≠ .symHole (.localHole y Cy) := fun y Cy heq => by
        subst heq; split at hf₁
        · rename_i han; obtain ⟨⟨u, _⟩, _, hfu⟩ := cs_findSome?_mem han
          cases hgu : Ω₁.getAnon? u <;> simp [hgu] at hfu; rcases hfu with ⟨_, _, hEq⟩
          injection hf₁ with ht; rw [← hEq] at ht; cases ht
        · split at hf₁
          · rename_i hab; obtain ⟨A, _, hfA⟩ := cs_findSome?_mem hab
            cases hfa : Ω₁.findAbs? A.id <;> simp [hfa] at hfA; rcases hfA with ⟨_, _, _, hEq⟩
            injection hf₁ with ht; rw [← hEq] at ht; cases ht
          · simp only [Option.map_eq_some_iff] at hf₁; rcases hf₁ with ⟨_, _, hEq⟩; cases hEq
      have hr₂ : t₁.read? (Ω₁.setLocal x (.live (C.plug v_new))) = some (.loanShr ℓ snap) := by
        cases t₁ with
        | symHole sh => cases sh with | localHole y Cy => exact absurd rfl (hnot_loc y Cy) | anonHole _ _ => exact hr₁
        | absHole _ _ _ => exact hr₁ | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₁
      exact ⟨t₁, hf₁, ht₁, hr₂⟩
    · rw [hloc_fn Ω₁, hs1] at hf₁; rw [hloc_fn (Ω₁.setLocal x _), hs2]
      injection hf₁ with hb; subst hb; rw [hr₁] at hrb1; injection hrb1 with hsn; subst hsn; exact ⟨b₂, rfl, hb2, hrb2⟩
  | anonHole u C =>
    simp only [SymHole.read?, SymHole.write?] at hread hwrite
    cases hu : Ω₁.getAnon? u <;> simp [hu] at hread hwrite
    rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread; rcases hwrite with ⟨_, rfl⟩
    have hstep := treeMap_step ℓ (Ω_a := Ω₁) (Ω_b := Ω₁.setAnon u (C.plug v_new))
      Ω₁.anons (Ω₁.setAnon u (C.plug v_new)).anons some SymHole.anonHole u C v_old v_new hmid
      (by dsimp only [SymHole.insideLoanShr, SymHole.ctx] at hns; exact hns)
      (fun w => by
        by_cases hw : w = u
        · subst hw; simp [SymState.setAnon, hu]
        · exact congrArg Option.isSome (SymState.getAnon?_setAnon_ne Ω₁ _ hw.symm).symm)
      (by simp [show Ω₁.anons[u]? = some (C.plug v_old) from hu])
      (by change ((Ω₁.setAnon u (C.plug v_new)).getAnon? u >>= some) = _; simp [SymState.getAnon?_setAnon_self])
      (fun w hw => by change (Ω₁.setAnon u _).getAnon? w = Ω₁.getAnon? w; exact SymState.getAnon?_setAnon_ne Ω₁ _ hw.symm)
      (fun w Cw sn hw => by
        cases hgw : Ω₁.getAnon? w <;> simp [show Ω₁.anons[w]? = Ω₁.getAnon? w from rfl, hgw] at hw
        simp [SymReadTarget.read?, SymHole.read?, hgw, hw])
      (fun w Cw sn hw => by
        have hgw' : (Ω₁.setAnon u (C.plug v_new)).anons[w]? = (Ω₁.setAnon u (C.plug v_new)).getAnon? w := rfl
        cases hgw : (Ω₁.setAnon u (C.plug v_new)).getAnon? w <;> simp [hgw', hgw] at hw
        simp [SymReadTarget.read?, SymHole.read?, hgw, hw])
    have han_fn : ∀ st : SymState,
        (st.anons.toList.findSome? fun p => match st.getAnon? p.1 with
          | some v' => (findLoanShrInVal? ℓ v').map fun Cw => SymReadTarget.symHole (.anonHole p.1 Cw) | none => none) =
        st.anons.toList.findSome? fun p => (st.anons[p.1]? >>= some).bind fun v' =>
          (findLoanShrInVal? ℓ v').map fun Cw => SymReadTarget.symHole (.anonHole p.1 Cw) := fun st => by
      congr 1; funext p; cases st.anons[p.1]? <;> rfl
    unfold findLoanShr? at hf₁ ⊢; dsimp only at hf₁ ⊢
    cases hloc : (Ω₁.locals.toList.findSome? fun p => match Ω₁.getLocal? p.1 with
        | some (.live v') => (findLoanShrInVal? ℓ v').map fun C => SymReadTarget.symHole (.localHole p.1 C) | _ => none) with
    | some t_loc =>
      rw [hloc] at hf₁; injection hf₁ with htl; subst htl
      obtain ⟨⟨x, _⟩, _, hfx⟩ := cs_findSome?_mem hloc
      cases hgx : Ω₁.getLocal? x <;> simp [hgx] at hfx
      rename_i sx; cases sx <;> simp at hfx; rcases hfx with ⟨Cx, _, rfl⟩
      exact ⟨.symHole (.localHole x Cx), by simp [hloc], rfl, hr₁⟩
    | none =>
      rw [hloc] at hf₁; simp only [hloc]
      rcases hstep with ⟨hn1, hn2⟩ | ⟨b₁, b₂, sn, hs1, hs2, _, hb2, hrb1, hrb2⟩
      · rw [han_fn Ω₁, hn1] at hf₁; rw [han_fn (Ω₁.setAnon u _), hn2]
        have hnot_an : ∀ w Cw, t₁ ≠ .symHole (.anonHole w Cw) := fun w Cw heq => by
          subst heq; split at hf₁
          · rename_i hab; obtain ⟨A, _, hfA⟩ := cs_findSome?_mem hab
            cases hfa : Ω₁.findAbs? A.id <;> simp [hfa] at hfA; rcases hfA with ⟨_, _, _, hEq⟩
            injection hf₁ with ht; rw [← hEq] at ht; cases ht
          · simp only [Option.map_eq_some_iff] at hf₁; rcases hf₁ with ⟨_, _, hEq⟩; cases hEq
        have hr₂ : t₁.read? (Ω₁.setAnon u (C.plug v_new)) = some (.loanShr ℓ snap) := by
          cases t₁ with
          | symHole sh => cases sh with | localHole _ _ => exact hr₁ | anonHole w Cw => exact absurd rfl (hnot_an w Cw)
          | absHole _ _ _ => exact hr₁ | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₁
        exact ⟨t₁, hf₁, ht₁, hr₂⟩
      · rw [han_fn Ω₁, hs1] at hf₁; rw [han_fn (Ω₁.setAnon u _), hs2]
        injection hf₁ with hb; subst hb; rw [hr₁] at hrb1; injection hrb1 with hsn; subst hsn; exact ⟨b₂, rfl, hb2, hrb2⟩

theorem cs_findLoanShr?_endShrLoan_symHole
    {Ω₁ Ω₂ : SymState} {h : SymHole} {ℓ₀ : LLBC.Loan} {snap : SymVal}
    (hns : h.insideLoanShr = false)
    (hread : h.read? Ω₁ = some (.loanShr ℓ₀ snap))
    (hwrite : h.write? Ω₁ snap = some Ω₂) :
    ∀ ℓ t₁ snap₁, ℓ ≠ ℓ₀ →
      findLoanShr? Ω₁ ℓ = some t₁ → t₁.isHoleTarget = true →
      t₁.read? Ω₁ = some (.loanShr ℓ snap₁) →
      ∃ t₂, findLoanShr? Ω₂ ℓ = some t₂ ∧ t₂.isHoleTarget = true ∧
        t₂.read? Ω₂ = some (.loanShr ℓ snap₁) := by
  intro ℓ t₁ snap₁ hne hf₁ ht₁ hr₁
  refine cs_findLoanShr?_preserves_of_hole_write hns hread hwrite ℓ t₁ snap₁ ?_ hf₁ ht₁ hr₁
  cases hfs : findLoanShrInVal? ℓ snap with
  | none => exact Or.inl ⟨by simp [findLoanShrInVal?, beq_false_of_ne hne.symm, hfs], rfl⟩
  | some C_s =>
    obtain ⟨sn₀, he_s⟩ := findLoanShrInVal?_sound ℓ snap C_s hfs
    exact Or.inr ⟨.loanShr ℓ₀ C_s, C_s, sn₀,
      by simp [findLoanShrInVal?, beq_false_of_ne hne.symm, hfs], rfl,
      by simp [SymValCtx.extract?, he_s], he_s⟩

theorem cs_findLoanShr?_none_of_no_loanShr
    (ℓ : LLBC.Loan) {v : SymVal} (hno : v.containsLoanShr ℓ = false) :
    findLoanShrInVal? ℓ v = none := by
  induction v using SymVal.ind with
  | loanShr ℓ' snap ih =>
    simp only [SymVal.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    rw [findLoanShrInVal?.eq_def]; simp [beq_false_of_ne hno.1.symm, ih hno.2]
  | borrowMut _ inner ih | box inner ih =>
    rw [findLoanShrInVal?.eq_def]; simp [ih (by simpa [SymVal.containsLoanShr] using hno)]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.containsLoanShr, List.any_eq_false] at hno
    have hlist : ∀ gs : List SymVal, (∀ g ∈ gs, findLoanShrInVal? ℓ g = none) → findLoanShrInList? ℓ gs = none := by
      intro gs hgs; induction gs with
      | nil => rw [findLoanShrInList?.eq_def]
      | cons g gs ihg => rw [findLoanShrInList?.eq_def]; simp [hgs g (.head _), ihg (fun z hz => hgs z (.tail _ hz))]
    have hnone := hlist fs fun f hf =>
      ih f hf (Bool.eq_false_iff.mpr fun ht => hno ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht))
    rw [findLoanShrInVal?.eq_def]; simp [hnone]
  | _ => rw [findLoanShrInVal?.eq_def]

theorem cs_symHole_write?_containsLoanShr_false_of_self
    {ext : ExtSigEnv} {opaqueAdts : List TypeDeclId} {Ω Ω' : SymState}
    {h : SymHole} {ℓ : LLBC.Loan} {snap : SymVal}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hread : h.read? Ω = some (.loanShr ℓ snap))
    (hnoSelf : snap.containsLoan ℓ = false)
    (hwrite : h.write? Ω snap = some Ω') :
    ¬ Ω'.containsLoanShr ℓ := by
  intro hc
  have hdef : Ω.allLoanDefs.count ℓ ≤ 1 :=
    (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ
  have hns : snap.containsLoanShr ℓ = false := by
    by_cases h1 : snap.containsLoanShr ℓ = true
    · have hl := SymVal.containsLoan_of_containsLoanShr h1; rw [hnoSelf] at hl; cases hl
    · exact Bool.eq_false_iff.mpr h1
  have hc_sub : (shrLoansInVal snap).count ℓ = 0 :=
    List.count_eq_zero.mpr fun hm => by
      have hc' := (mem_shrLoansInVal_iff ℓ snap).mp hm; rw [hns] at hc'; cases hc'
  have hc_old : 1 ≤ (shrLoansInVal (.loanShr ℓ snap)).count ℓ := by
    have : shrLoansInVal (.loanShr ℓ snap) = ℓ :: shrLoansInVal snap := by simp [shrLoansInVal]
    rw [this, List.count_cons_self]; omega
  rw [SymState.count_allLoanDefs_eq] at hdef
  have hc' := (mem_allShrLoans_iff_containsLoanShr Ω' ℓ).mpr hc
  have hst_cnt : ∀ (l : List LLBC.Loan), l.Pairwise (fun a b => ¬compare a b = .eq) → l.count ℓ ≤ 1 := by
    intro l hp
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.pairwise_cons] at hp
      have ha_nmem : a ∉ l := fun hm => hp.1 a hm (Std.ReflCmp.compare_self (cmp := compare))
      by_cases ha : a = ℓ
      · subst ha; rw [List.count_cons_self, List.count_eq_zero.mpr ha_nmem]
      · simp [List.count_cons, ha]; exact ih hp.2
  have hpos' : 1 ≤ (Ω'.locals.toList.flatMap (fun p => p.2.shrLoans)).count ℓ +
      (Ω'.anons.toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ +
      (if (Ω'.getStaticLoan? ℓ).isSome then 1 else 0) +
      (Ω'.abs.flatMap shrLoansInAbs).count ℓ := by
    have hp := List.count_pos_iff.mpr hc'
    simp only [SymState.allShrLoans, List.count_append] at hp
    have hst : (Ω'.staticLoans.toList.map Prod.fst).count ℓ ≤ if (Ω'.getStaticLoan? ℓ).isSome = true then 1 else 0 := by
      by_cases hs : (Ω'.getStaticLoan? ℓ).isSome = true
      · simp [hs]; exact hst_cnt _ Ω'.staticLoans.distinct_keys
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.le_zero, List.count_eq_zero, List.mem_map, Prod.exists,
          Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
        rintro ⟨v, b, hv, rfl⟩; exact hs (by simp [SymState.getStaticLoan?, hv])
    omega
  have hsl : ∀ v : SymVal, (LocalSlot.live v).shrLoans = shrLoansInVal v := fun _ => rfl
  rcases cntWrite?_root_replace hread hwrite with ⟨x, _, _, hx, hr_eq, rfl⟩ | ⟨u, _, _, hu, hr_eq, rfl⟩
  · dsimp only [SymState.setLocal, SymState.getStaticLoan?] at hpos' ⊢
    have hb_old := count_flatMap_extTreeMap_erase Ω.locals LocalSlot.shrLoans x ℓ
    have hb_new := count_flatMap_extTreeMap_erase (Ω.locals.insert x (.live (h.ctx.plug snap))) LocalSlot.shrLoans x ℓ
    have her : (Ω.locals.insert x (.live (h.ctx.plug snap))).erase x = Ω.locals.erase x :=
      Std.ExtTreeMap.ext_getElem? fun y => by
        rw [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_erase]
        split
        · rfl
        · rename_i hne; rw [Std.ExtTreeMap.getElem?_insert]; simp [hne]
    simp only [SymState.getLocal?] at hx
    rw [hx] at hb_old; dsimp only at hb_old; rw [hsl, hr_eq] at hb_old
    have hx' : (Ω.locals.insert x (.live (h.ctx.plug snap)))[x]? = some (.live (h.ctx.plug snap)) := by
      rw [Std.ExtTreeMap.getElem?_insert]; simp [Std.ReflCmp.compare_self]
    rw [hx'] at hb_new; dsimp only at hb_new; rw [hsl, her] at hb_new
    have hperm_old := (shrLoansInVal_plug_perm h.ctx (.loanShr ℓ snap)).count_eq ℓ
    have hperm_new := (shrLoansInVal_plug_perm h.ctx snap).count_eq ℓ
    rw [hperm_old, List.count_append] at hb_old
    rw [hperm_new, List.count_append] at hb_new
    dsimp only [SymState.getStaticLoan?] at hdef; omega
  · dsimp only [SymState.setAnon, SymState.getStaticLoan?] at hpos' ⊢
    have hb_old := count_flatMap_extTreeMap_erase Ω.anons shrLoansInVal u ℓ
    have hb_new := count_flatMap_extTreeMap_erase (Ω.anons.insert u (h.ctx.plug snap)) shrLoansInVal u ℓ
    have her : (Ω.anons.insert u (h.ctx.plug snap)).erase u = Ω.anons.erase u :=
      Std.ExtTreeMap.ext_getElem? fun y => by
        rw [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_erase]
        split
        · rfl
        · rename_i hne; rw [Std.ExtTreeMap.getElem?_insert]; simp [hne]
    simp only [SymState.getAnon?] at hu
    rw [hu] at hb_old; dsimp only at hb_old; rw [hr_eq] at hb_old
    have hu' : (Ω.anons.insert u (h.ctx.plug snap))[u]? = some (h.ctx.plug snap) := by
      rw [Std.ExtTreeMap.getElem?_insert]; simp [Std.ReflCmp.compare_self]
    rw [hu'] at hb_new; dsimp only at hb_new; rw [her] at hb_new
    have hperm_old := (shrLoansInVal_plug_perm h.ctx (.loanShr ℓ snap)).count_eq ℓ
    have hperm_new := (shrLoansInVal_plug_perm h.ctx snap).count_eq ℓ
    rw [hperm_old, List.count_append] at hb_old
    rw [hperm_new, List.count_append] at hb_new
    dsimp only [SymState.getStaticLoan?] at hdef; omega

private theorem cs_plug_list_loanShr_pres {v_old v_new : SymVal} {ℓ : LLBC.Loan} {snap : SymVal}
    {C_i : SymValCtx} (ih : ∀ C₁ : SymValCtx, C₁.extract? (C_i.plug v_new) = some (.loanShr ℓ snap) →
      ∃ C₀ : SymValCtx, C₀.extract? (C_i.plug v_old) = some (.loanShr ℓ snap))
    {pre post pre₁ post₁ : List SymVal} {C₁' : SymValCtx}
    (heq : pre ++ C_i.plug v_new :: post = pre₁ ++ C₁'.plug (.loanShr ℓ snap) :: post₁) :
    ∃ p₀ (C₀ : SymValCtx) q₀, pre ++ C_i.plug v_old :: post = p₀ ++ C₀.plug (.loanShr ℓ snap) :: q₀ := by
  have hidx := congrArg (·[pre₁.length]?) heq
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hidx
  rcases Nat.lt_trichotomy pre₁.length pre.length with hlt | heq_l | hgt
  · rw [List.getElem?_append_left hlt] at hidx
    obtain ⟨p₀, q₀, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hidx)
    exact ⟨p₀, C₁', q₀ ++ C_i.plug v_old :: post, by simp⟩
  · rw [heq_l, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hidx
    injection hidx with heq_mid
    obtain ⟨C₀, hc⟩ := ih C₁' (SymValCtx.extract?_eq_some_iff.mpr heq_mid)
    exact ⟨pre, C₀, post, by simp [SymValCtx.extract?_eq_some_iff.mp hc]⟩
  · have hg1 : (pre ++ C_i.plug v_new :: post)[pre₁.length]? = post[pre₁.length - pre.length - 1]? := by
      rw [List.getElem?_append_right (Nat.le_of_lt hgt)]
      cases hdiff : pre₁.length - pre.length with | zero => omega | succ k => simp
    rw [hg1] at hidx
    obtain ⟨p₀, q₀, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hidx)
    exact ⟨pre ++ C_i.plug v_old :: p₀, C₁', q₀, by simp [List.append_assoc]⟩

/-- Preserve exact-snapshot `SymHoleHostedLoanShr` witness across `h.write? Ω v_new = some Ω'`
    (`hns : h.insideLoanShr = false`) whenever every `.loanShr` inside `v_new` exists in `v_old`. -/
theorem cs_symHoleHostedLoanShr_snap_sub
    {Ω Ω' : SymState} {h : SymHole} {v_old v_new : SymVal}
    (hlook : h.read? Ω = some v_old) (hns : h.insideLoanShr = false) (hupd : h.write? Ω v_new = some Ω')
    (hsub : ∀ ℓ_r snap' (C₂ : SymValCtx), C₂.extract? v_new = some (.loanShr ℓ_r snap') →
      ∃ C₁ : SymValCtx, C₁.extract? v_old = some (.loanShr ℓ_r snap'))
    {ℓ_r : LLBC.Loan} {snap' : SymVal}
    (h' : ∃ sh' : SymHole, sh'.read? Ω' = some (.loanShr ℓ_r snap')) :
    ∃ sh : SymHole, sh.read? Ω = some (.loanShr ℓ_r snap') := by
  have hplug : ∀ C_b C₁ : SymValCtx, C_b.insideLoanShr = false →
      C₁.extract? (C_b.plug v_new) = some (.loanShr ℓ_r snap') →
      ∃ C₀ : SymValCtx, C₀.extract? (C_b.plug v_old) = some (.loanShr ℓ_r snap') := by
    intro C_b; induction C_b with
    | hole => exact fun C₁ _ hex => hsub ℓ_r snap' C₁ hex
    | loanShr _ _ => intro _ hns'; simp [SymValCtx.insideLoanShr] at hns'
    | box C_i ih =>
      intro C₁ hns' hex; cases C₁ with
      | hole => simp [SymValCtx.plug, SymValCtx.extract?] at hex
      | box C₁' =>
        obtain ⟨C₀, hc⟩ := ih C₁' (by simpa [SymValCtx.insideLoanShr] using hns') hex
        exact ⟨.box C₀, by simp [SymValCtx.plug, SymValCtx.extract?, hc]⟩
      | _ => simp [SymValCtx.plug, SymValCtx.extract?] at hex
    | borrowMut ℓ_b C_i ih =>
      intro C₁ hns' hex; cases C₁ with
      | hole => simp [SymValCtx.plug, SymValCtx.extract?] at hex
      | borrowMut ℓ' C₁' =>
        simp only [SymValCtx.plug, SymValCtx.extract?] at hex; split at hex <;> try contradiction
        obtain ⟨C₀, hc⟩ := ih C₁' (by simpa [SymValCtx.insideLoanShr] using hns') hex
        exact ⟨.borrowMut ℓ_b C₀, by simp [SymValCtx.plug, SymValCtx.extract?, hc]⟩
      | _ => simp [SymValCtx.plug, SymValCtx.extract?] at hex
    | tuple pre C_i post ih =>
      intro C₁ hns' hex; rw [SymValCtx.extract?_eq_some_iff] at hex; cases C₁ with
      | tuple pre₁ C₁' post₁ =>
        simp only [SymValCtx.plug, SymVal.tuple.injEq] at hex
        obtain ⟨p₀, C₀, q₀, hp⟩ := cs_plug_list_loanShr_pres (fun C => ih C (by simpa [SymValCtx.insideLoanShr] using hns')) hex
        exact ⟨.tuple p₀ C₀ q₀, by simp [SymValCtx.extract?_eq_some_iff, SymValCtx.plug, hp]⟩
      | _ => simp [SymValCtx.plug] at hex
    | variant tid vid disc pre C_i post ih =>
      intro C₁ hns' hex; rw [SymValCtx.extract?_eq_some_iff] at hex; cases C₁ with
      | variant _ _ _ pre₁ C₁' post₁ =>
        simp only [SymValCtx.plug, SymVal.variant.injEq] at hex
        obtain ⟨p₀, C₀, q₀, hp⟩ := cs_plug_list_loanShr_pres (fun C => ih C (by simpa [SymValCtx.insideLoanShr] using hns')) hex.2.2.2
        exact ⟨.variant tid vid disc p₀ C₀ q₀, by simp [SymValCtx.extract?_eq_some_iff, SymValCtx.plug, hp]⟩
      | _ => simp [SymValCtx.plug] at hex
    | array et pre C_i post ih =>
      intro C₁ hns' hex; rw [SymValCtx.extract?_eq_some_iff] at hex; cases C₁ with
      | array _ pre₁ C₁' post₁ =>
        simp only [SymValCtx.plug, SymVal.array.injEq] at hex
        obtain ⟨p₀, C₀, q₀, hp⟩ := cs_plug_list_loanShr_pres (fun C => ih C (by simpa [SymValCtx.insideLoanShr] using hns')) hex.2
        exact ⟨.array et p₀ C₀ q₀, by simp [SymValCtx.extract?_eq_some_iff, SymValCtx.plug, hp]⟩
      | _ => simp [SymValCtx.plug] at hex
    | slice et pre C_i post ih =>
      intro C₁ hns' hex; rw [SymValCtx.extract?_eq_some_iff] at hex; cases C₁ with
      | slice _ pre₁ C₁' post₁ =>
        simp only [SymValCtx.plug, SymVal.slice.injEq] at hex
        obtain ⟨p₀, C₀, q₀, hp⟩ := cs_plug_list_loanShr_pres (fun C => ih C (by simpa [SymValCtx.insideLoanShr] using hns')) hex.2
        exact ⟨.slice et p₀ C₀ q₀, by simp [SymValCtx.extract?_eq_some_iff, SymValCtx.plug, hp]⟩
      | _ => simp [SymValCtx.plug] at hex
  rcases h' with ⟨sh', hr⟩
  rcases cntWrite?_root_replace hlook hupd with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
  · cases sh' with
    | anonHole u₁ C₁ => exact ⟨.anonHole u₁ C₁, hr⟩
    | localHole y C₁ =>
      by_cases hyx : y = x
      · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr
        obtain ⟨C₀, hc₀⟩ := hplug h.ctx C₁ hns hr
        exact ⟨.localHole y C₀, by simp [SymHole.read?, hx, hc₀]⟩
      · exact ⟨.localHole y C₁, by rwa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr⟩
  · cases sh' with
    | localHole y C₁ => exact ⟨.localHole y C₁, hr⟩
    | anonHole u₁ C₁ =>
      by_cases huu : u₁ = u
      · subst huu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr
        obtain ⟨C₀, hc₀⟩ := hplug h.ctx C₁ hns hr
        exact ⟨.anonHole u₁ C₀, by simp [SymHole.read?, hu, hc₀]⟩
      · exact ⟨.anonHole u₁ C₁, by rwa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hr⟩

/-- `ExtRootLoanMapInj` preservation across `endShrLoan` on `.symHole h` (`#1`). -/
theorem cs_extRootLoanMapInj_endShrLoan_symHole
    {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {h : SymHole} {ℓ : LLBC.Loan} {snap : SymVal}
    (hinj : ExtRootLoanMapInj ext Ω sglob L)
    (hlook : h.read? Ω = some (.loanShr ℓ snap))
    (hupd : h.write? Ω snap = some Ω') :
    ExtRootLoanMapInj ext Ω' sglob L := by
  have hsub := cs_symHole_write?_sub hlook hupd
    (fun _ hc => by simp [SymVal.containsLoan, hc])
    (fun _ hc => by simp [SymVal.containsLoanShr, hc])
    (fun _ hc => by simpa [SymVal.containsBorrowShrRes] using hc)
    (fun _ hc => by simpa [SymVal.containsSym] using hc)
    (fun _ hc => by simpa [SymVal.containsSymB] using hc)
    (fun _ _ hc => .loanShr hc) (fun _ _ hc => .loanShr hc)
    (fun _ _ hc => .loanShr hc) (fun _ _ hc => .loanShr hc)
    (fun _ _ hc => .loanShr hc)
  have habs := hsub.1
  have hstat := hsub.2.1
  have hsh := hsub.2.2.2.2.2.2.2.2.2.1
  have hab := hsub.2.2.2.2.2.2.2.2.2.2.1
  have hmu : ∀ ℓ', SymHoleHostedLoanMut Ω' ℓ' → SymHoleHostedLoanMut Ω ℓ' := fun ℓ' ⟨h₁, ty₁, hr₁⟩ => by
    rcases cntWrite?_root_replace hlook hupd with ⟨x, _, _, hx, hr_eq, rfl⟩ | ⟨u, _, _, hu, hr_eq, rfl⟩
    · cases h₁ with
      | localHole y C₁ =>
        by_cases hyx : y = x
        · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr₁
          rw [SymValCtx.extract?_eq_some_iff] at hr₁
          have hc_old : (h.ctx.plug (.loanShr ℓ snap)).containsLoanMut ℓ' = true := by
            have hm := (mem_mutLoansInVal_plug h.ctx snap ℓ').mp (by
              rw [hr₁]; exact (mem_mutLoansInVal_plug C₁ (.loanMut ℓ' ty₁) ℓ').mpr
                (Or.inr (by simp [mutLoansInVal, collectInVal])))
            exact (mem_mutLoansInVal_iff ℓ' _).mp ((mem_mutLoansInVal_plug h.ctx (.loanShr ℓ snap) ℓ').mpr
              (hm.imp id fun hs => by simpa [mutLoansInVal, collectInVal] using hs))
          obtain ⟨C_old, ty_old, hext⟩ := rb_exists_ctx_extract?_loanMut_of_containsLoanMut (h.ctx.plug (.loanShr ℓ snap)) hc_old
          exact ⟨.localHole y C_old, ty_old, by simp [SymHole.read?, hx, hr_eq, hext]⟩
        · exact ⟨.localHole y C₁, ty₁, by rwa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr₁⟩
      | anonHole u₁ C₁ => exact ⟨.anonHole u₁ C₁, ty₁, hr₁⟩
    · cases h₁ with
      | localHole y C₁ => exact ⟨.localHole y C₁, ty₁, hr₁⟩
      | anonHole u₁ C₁ =>
        by_cases huu : u₁ = u
        · subst huu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr₁
          rw [SymValCtx.extract?_eq_some_iff] at hr₁
          have hc_old : (h.ctx.plug (.loanShr ℓ snap)).containsLoanMut ℓ' = true := by
            have hm := (mem_mutLoansInVal_plug h.ctx snap ℓ').mp (by
              rw [hr₁]; exact (mem_mutLoansInVal_plug C₁ (.loanMut ℓ' ty₁) ℓ').mpr
                (Or.inr (by simp [mutLoansInVal, collectInVal])))
            exact (mem_mutLoansInVal_iff ℓ' _).mp ((mem_mutLoansInVal_plug h.ctx (.loanShr ℓ snap) ℓ').mpr
              (hm.imp id fun hs => by simpa [mutLoansInVal, collectInVal] using hs))
          obtain ⟨C_old, ty_old, hext⟩ := rb_exists_ctx_extract?_loanMut_of_containsLoanMut (h.ctx.plug (.loanShr ℓ snap)) hc_old
          exact ⟨.anonHole u₁ C_old, ty_old, by simp [SymHole.read?, hu, hr_eq, hext]⟩
        · exact ⟨.anonHole u₁ C₁, ty₁, by rwa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hr₁⟩
  have hext_sub : ∀ ℓ', ExtMutInState ext Ω' ℓ' → ExtMutInState ext Ω ℓ' := fun ℓ' ⟨hext, hbm⟩ => by
    refine ⟨hext, ?_⟩
    exact cs_write?_slot3_sub hlook hupd (fun v => v.containsBorrowMut ℓ' = true)
      (fun A => A.containsBorrowMut ℓ' = true)
      (fun C hc => (mem_mutBorrowsInVal_iff ℓ' _).mp ((mem_mutBorrowsInVal_plug C (.loanShr ℓ snap) ℓ').mpr
        (((mem_mutBorrowsInVal_plug C snap ℓ').mp ((mem_mutBorrowsInVal_iff ℓ' (C.plug snap)).mpr hc)).imp
          id fun hs => by simpa [mutBorrowsInVal, collectInVal] using hs))) hbm
  exact ExtRootLoanMapInj.mono hinj
    (fun _ _ _ h' => by simpa [SymState.getStaticLoan?, hstat] using h')
    (fun ℓ' hr => by
      rcases hr with h1 | ⟨e, he, hid, hs⟩ | h3 | h4
      · exact Or.inl (hsh ℓ' h1)
      · exact Or.inr (Or.inl ⟨e, he, hid, by simpa [SymState.getStaticLoan?, hstat] using hs⟩)
      · exact Or.inr (Or.inr (Or.inl (hmu ℓ' h3)))
      · exact Or.inr (Or.inr (Or.inr (hext_sub ℓ' h4))))
    (fun ℓ' hns => by
      rcases hns with h1 | h2 | h3
      · exact Or.inl (hsh ℓ' h1)
      · exact Or.inr (Or.inl (hmu ℓ' h2))
      · exact Or.inr (Or.inr (hext_sub ℓ' h3)))
    hsh hab

/-- `ExtRootLoanMapInj` preservation across `endShrLoan` on `.absHole aid idx .hole` (`#2`). -/
theorem cs_extRootLoanMapInj_endShrLoan_absHole
    {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {aid : AbsId} {_idx : Nat} {ℓ : LLBC.Loan} {snap : SymVal} {A : RegionAbs}
    {pre suf es : List AbsProjEntry}
    (hinj : ExtRootLoanMapInj ext Ω sglob L)
    (hA : Ω.findAbs? aid = some A) (hua : Ω.AllUniqueAbs)
    (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    (hnoLoans : snap.hasLoans = false) (hnoMut : snap.hasMutBorrow = false)
    (hval : valToAbsEntries? snap = some es)
    (hupd : Ω' = Ω.updateAbsEntries aid (pre ++ es ++ suf)) :
    ExtRootLoanMapInj ext Ω' sglob L := by
  have hloc : Ω'.locals = Ω.locals := by rw [hupd]; rfl
  have han : Ω'.anons = Ω.anons := by rw [hupd]; rfl
  have hstat : Ω'.staticLoans = Ω.staticLoans := by rw [hupd]; rfl
  have hes_no : ∀ e ∈ es, (∀ ℓ' sn', e ≠ .loanShr ℓ' sn') ∧
      (∀ ℓ' ty', e ≠ .loanMut ℓ' ty') ∧ (∀ ℓ' v', e ≠ .borrowMut ℓ' v') := by
    have aux : ∀ (w : SymVal) (ew : List AbsProjEntry),
        w.hasLoans = false → w.hasMutBorrow = false → valToAbsEntries? w = some ew →
        ∀ e ∈ ew, (∀ ℓ' sn', e ≠ .loanShr ℓ' sn') ∧
          (∀ ℓ' ty', e ≠ .loanMut ℓ' ty') ∧ (∀ ℓ' v', e ≠ .borrowMut ℓ' v') := by
      intro w; induction w using SymVal.ind with
      | loanMut _ _ | loanShr _ _ => intro ew hl; simp [SymVal.hasLoans] at hl
      | borrowMut _ _ => intro ew _ hm; simp [SymVal.hasMutBorrow] at hm
      | borrowRes _ _ => intro ew _ _ hv; simp [valToAbsEntries?] at hv
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ | borrowFake _ =>
        intro ew _ _ hv e he; simp [valToAbsEntries?] at hv; subst hv; cases he
      | borrowShr _ _ =>
        intro ew _ _ hv e he; simp [valToAbsEntries?] at hv; subst hv
        rcases List.mem_singleton.mp he with rfl
        exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      | symB _ _ =>
        intro ew _ _ hv e he; simp only [valToAbsEntries?] at hv; split at hv <;> cases hv
        · cases he
        · rcases List.mem_singleton.mp he with rfl
          exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      | box inner ih =>
        intro ew hl hm hv; simp only [SymVal.hasLoans] at hl; simp only [SymVal.hasMutBorrow] at hm
        simp only [valToAbsEntries?] at hv; exact ih ew hl hm hv
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        intro ew hl hm hv
        have hfl : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
          simp only [SymVal.hasLoans, List.any_eq_false] at hl
          exact Bool.eq_false_iff.mpr fun ht => hl ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
        have hfm : ∀ f ∈ fs, f.hasMutBorrow = false := fun f hf => by
          simp only [SymVal.hasMutBorrow, List.any_eq_false] at hm
          exact Bool.eq_false_iff.mpr fun ht => hm ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
        have aux_list : ∀ gs : List SymVal,
            (∀ g ∈ gs, ∀ ew', g.hasLoans = false → g.hasMutBorrow = false → valToAbsEntries? g = some ew' →
              ∀ e ∈ ew', (∀ ℓ' sn', e ≠ .loanShr ℓ' sn') ∧ (∀ ℓ' ty', e ≠ .loanMut ℓ' ty') ∧ (∀ ℓ' v', e ≠ .borrowMut ℓ' v')) →
            (∀ g ∈ gs, g.hasLoans = false) → (∀ g ∈ gs, g.hasMutBorrow = false) →
            ∀ ew', valListToAbsEntries? gs = some ew' →
              ∀ e ∈ ew', (∀ ℓ' sn', e ≠ .loanShr ℓ' sn') ∧ (∀ ℓ' ty', e ≠ .loanMut ℓ' ty') ∧ (∀ ℓ' v', e ≠ .borrowMut ℓ' v') := by
          intro gs; induction gs with
          | nil => intro _ _ _ ew' hv' e he; simp [valListToAbsEntries?] at hv'; subst hv'; cases he
          | cons g gs ihg =>
            intro hrec hgl hgm ew' hv' e he
            simp only [valListToAbsEntries?, bind, Option.bind] at hv'
            cases hg1 : valToAbsEntries? g with
            | none => rw [hg1] at hv'; cases hv'
            | some eg =>
              rw [hg1] at hv'; dsimp only at hv'
              cases hg2 : valListToAbsEntries? gs with
              | none => rw [hg2] at hv'; cases hv'
              | some egs =>
                rw [hg2] at hv'; injection hv' with hew; subst hew
                rcases List.mem_append.mp he with h1 | h2
                · exact hrec g (.head _) eg (hgl g (.head _)) (hgm g (.head _)) hg1 e h1
                · exact ihg (fun z hz => hrec z (.tail _ hz)) (fun z hz => hgl z (.tail _ hz)) (fun z hz => hgm z (.tail _ hz)) egs hg2 e h2
        simp only [valToAbsEntries?] at hv
        exact aux_list fs ih hfl hfm ew hv
    exact aux snap es hnoLoans hnoMut hval
  have habs_sub_entry : ∀ B ∈ Ω'.abs, ∀ e ∈ B.entries,
      ((∀ ℓ' sn', e ≠ .loanShr ℓ' sn') ∧ (∀ ℓ' ty', e ≠ .loanMut ℓ' ty') ∧ (∀ ℓ' v', e ≠ .borrowMut ℓ' v')) ∨
      ∃ B₀ ∈ Ω.abs, e ∈ B₀.entries := by
    intro B hB e he
    rw [hupd] at hB; simp only [SymState.updateAbsEntries, List.mem_map] at hB
    rcases hB with ⟨C, hC, rfl⟩
    by_cases hc : C.id = aid
    · have hCA := hua.eq_of_findAbs? hA hC hc; subst hCA
      simp only [hc, beq_self_eq_true, ↓reduceIte] at he
      rw [List.mem_append, List.mem_append] at he
      rcases he with (h1 | h2) | h3
      · exact Or.inr ⟨C, hC, by rw [hes]; exact List.mem_append_left _ (List.mem_append_left _ h1)⟩
      · exact Or.inl (hes_no e h2)
      · exact Or.inr ⟨C, hC, by rw [hes]; exact List.mem_append_right _ h3⟩
    · have hbeq : (C.id == aid) = false := beq_false_of_ne hc
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at he
      exact Or.inr ⟨C, hC, he⟩
  have hsh : ∀ ℓ', SymHoleHostedLoanShr Ω' ℓ' → SymHoleHostedLoanShr Ω ℓ' := fun ℓ' ⟨sh, sn, hr⟩ =>
    ⟨sh, sn, by cases sh <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] using hr⟩
  have hmu : ∀ ℓ', SymHoleHostedLoanMut Ω' ℓ' → SymHoleHostedLoanMut Ω ℓ' := fun ℓ' ⟨sh, ty, hr⟩ =>
    ⟨sh, ty, by cases sh <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] using hr⟩
  have hext_sub : ∀ ℓ', ExtMutInState ext Ω' ℓ' → ExtMutInState ext Ω ℓ' := fun ℓ' ⟨he, hbm⟩ => by
    refine ⟨he, ?_⟩
    rcases hbm with h1 | h2 | ⟨B, hB, hm⟩
    · exact Or.inl (by simpa [SymState.getLocal?, hloc] using h1)
    · exact Or.inr (Or.inl (by simpa [SymState.getAnon?, han] using h2))
    · obtain ⟨e, he_m, hce⟩ := List.any_eq_true.mp hm
      rcases habs_sub_entry B hB e he_m with ⟨h1, _, h3⟩ | ⟨B₀, hB₀, he₀⟩
      · exfalso
        cases e with
        | borrowMut ℓ' v' => exact h3 ℓ' v' rfl
        | loanShr ℓ' sn' => exact h1 ℓ' sn' rfl
        | _ => simp [AbsProjEntry.containsBorrowMut] at hce
      · exact Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he₀, hce⟩⟩)
  have hab : ∀ ℓ', AbsHostedLoanShr Ω' ℓ' → AbsHostedLoanShr Ω ℓ' := fun ℓ' ⟨B, hB, sn, hs⟩ => by
    rcases habs_sub_entry B hB (.loanShr ℓ' sn) hs with ⟨h1, _, _⟩ | ⟨B₀, hB₀, hs₀⟩
    · exact absurd rfl (h1 ℓ' sn)
    · exact ⟨B₀, hB₀, sn, hs₀⟩
  exact ExtRootLoanMapInj.mono hinj
    (fun _ _ _ h' => by simpa [SymState.getStaticLoan?, hstat] using h')
    (fun ℓ' hr => by
      rcases hr with h1 | ⟨e, he, hid, hs⟩ | h3 | h4
      · exact Or.inl (hsh ℓ' h1)
      · exact Or.inr (Or.inl ⟨e, he, hid, by simpa [SymState.getStaticLoan?, hstat] using hs⟩)
      · exact Or.inr (Or.inr (Or.inl (hmu ℓ' h3)))
      · exact Or.inr (Or.inr (Or.inr (hext_sub ℓ' h4))))
    (fun ℓ' hns => by
      rcases hns with h1 | h2 | h3
      · exact Or.inl (hsh ℓ' h1)
      · exact Or.inr (Or.inl (hmu ℓ' h2))
      · exact Or.inr (Or.inr (hext_sub ℓ' h3)))
    hsh hab

mutual
  private theorem cs_symBInnerCoherent_congr_eval_guarded
      {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
      {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω₁ Ω₂ : SymState} {vals₁ vals₂ : SymValEnv ctx}
      (live : LLBC.Loan → Prop)
      (heval : ∀ {v τ a}, (∀ ℓ, v.containsBorrowShrRes ℓ = true → live ℓ) →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ vals₁ v τ a →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ vals₂ v τ a) :
      ∀ (sn : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        SymBInnerCoherent opaqueAdts ctx sglobSig Ω₁ vals₁ sn v_sym τ →
        (∀ ℓ, sn.containsBorrowShrRes ℓ = true → live ℓ) →
        SymBInnerCoherent opaqueAdts ctx sglobSig Ω₂ vals₂ sn v_sym τ
    | .none, _, _, _, _ => by rw [SymBInnerCoherent.eq_def]; trivial
    | .shr v_in _ sub _ _ _, _, τ, hc, hk => by
      rw [SymBInnerCoherent.eq_def] at hc ⊢; dsimp only at hc ⊢
      cases hτ : ovsStripPatternsCore τ <;> simp only [hτ] at hc ⊢ <;> try trivial
      case ref ρ innerTy kd =>
        cases kd with
        | Mut => trivial
        | Shared =>
          refine ⟨let ⟨a_in, hev⟩ := hc.1; ⟨a_in, heval (fun ℓ h => hk ℓ (by
            rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; simp [h])) hev⟩,
            cs_symBInnerCoherent_congr_eval_guarded live heval sub v_in innerTy hc.2 fun ℓ h => hk ℓ (by
              rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; simp [h])⟩
    | .fields ss, v_sym, τ, hc, hk => by
      have hk_f : ∀ s ∈ ss, ∀ ℓ, s.containsBorrowShrRes ℓ = true → live ℓ := fun s hs ℓ hcs => by
        apply hk ℓ; rw [SymBInnerSnap.containsBorrowShrRes.eq_def]
        simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨s, hs, hcs⟩
      rw [SymBInnerCoherent.eq_def] at hc ⊢
      cases v_sym <;> cases hτ : ovsStripPatternsCore τ <;> simp only [hτ] at hc ⊢ <;> try trivial
      case box.box inner innerTy =>
        cases hss : ss with
        | nil => simp only [hss] at hc ⊢
        | cons s ss_tl =>
          cases htl : ss_tl with
          | nil => simp only [hss, htl] at hc ⊢; exact cs_symBInnerCoherent_congr_eval_guarded live heval s inner innerTy hc (hk_f s (by simp [hss]))
          | cons _ _ => simp only [hss, htl] at hc ⊢
      case borrowMut.ref ℓ inner ρ innerTy k =>
        cases k <;> try trivial
        cases hss : ss with
        | nil => simp only [hss] at hc ⊢
        | cons s ss_tl =>
          cases htl : ss_tl with
          | nil => simp only [hss, htl] at hc ⊢; exact cs_symBInnerCoherent_congr_eval_guarded live heval s inner innerTy hc (hk_f s (by simp [hss]))
          | cons _ _ => simp only [hss, htl] at hc ⊢
      case tuple.tuple fs τs =>
        (split at hc <;> split) <;> first | exact cs_symBInnerCoherentList_congr_eval_guarded live heval ss fs τs hc hk_f | exact hc | contradiction
      case tuple.adt fs id rs ts cs trs =>
        cases hs : structFieldSymTys? krate id rs ts cs trs <;> simp only [hs] at hc ⊢
        (split at hc <;> split) <;> first | exact cs_symBInnerCoherentList_congr_eval_guarded live heval ss fs _ hc hk_f | exact hc | contradiction
      case variant.adt tid vid disc fs tid' rs ts cs trs =>
        by_cases htid : (tid == tid') = true <;> simp only [htid, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        cases hs : enumVariantFieldSymTys? krate tid vid disc rs ts cs trs <;> simp only [hs] at hc ⊢
        (split at hc <;> split) <;> first | exact cs_symBInnerCoherentList_congr_eval_guarded live heval ss fs _ hc hk_f | exact hc | contradiction
      case array.array et fs el len =>
        (split at hc <;> split) <;> first | exact cs_symBInnerCoherentList_congr_eval_guarded live heval ss fs _ hc hk_f | exact hc | contradiction
      case slice.slice et fs el =>
        (split at hc <;> split) <;> first | exact cs_symBInnerCoherentList_congr_eval_guarded live heval ss fs _ hc hk_f | exact hc | contradiction
      case slice.array et fs el len =>
        (split at hc <;> split) <;> first | exact cs_symBInnerCoherentList_congr_eval_guarded live heval ss fs _ hc hk_f | exact hc | contradiction
  termination_by sn _ _ => sizeOf sn

  private theorem cs_symBInnerCoherentList_congr_eval_guarded
      {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
      {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω₁ Ω₂ : SymState} {vals₁ vals₂ : SymValEnv ctx}
      (live : LLBC.Loan → Prop)
      (heval : ∀ {v τ a}, (∀ ℓ, v.containsBorrowShrRes ℓ = true → live ℓ) →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ vals₁ v τ a →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ vals₂ v τ a) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (ts : List SymTy),
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω₁ vals₁ ss fs ts →
        (∀ s ∈ ss, ∀ ℓ, s.containsBorrowShrRes ℓ = true → live ℓ) →
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω₂ vals₂ ss fs ts
    | [], [], [], _, _ => by rw [SymBInnerCoherentList.eq_def]; trivial
    | s :: ss, f :: fs, t :: ts, hc', hk' => by
      rw [SymBInnerCoherentList.eq_def] at hc' ⊢
      exact ⟨cs_symBInnerCoherent_congr_eval_guarded live heval s f t hc'.1 (hk' s (.head _)),
        cs_symBInnerCoherentList_congr_eval_guarded live heval ss fs ts hc'.2 (fun z hz => hk' z (.tail _ hz))⟩
    | [], _ :: _, _, _, _ | [], [], _ :: _, _, _ | _ :: _, [], _, _, _ | _ :: _, _ :: _, [], _, _ => by
      rw [SymBInnerCoherentList.eq_def]; trivial
  termination_by ss _ _ => sizeOf ss
end

/-- General `SymEnvCoherence` preservation across `h.write? Ω v_new = some Ω'` when `findLoanShr?`
    is preserved on all live `.borrowShr`/`.borrowRes`/pinned roots (`#1` and `#3`). -/
theorem cs_symEnvCoherence_of_hole_write
    {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {sglob : StaticGlobalEnv T GF Eff pc}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv ctx} {vals_symB : SymValEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {h : SymHole} {v_old v_new : SymVal}
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L
      env_exec vals_symB extShrLoans)
    (_hlook : h.read? Ω = some v_old)
    (hupd : h.write? Ω v_new = some Ω')
    (hsub_envSym : ∀ σ τ', SymStateContainsEnvSymTy Ω' σ τ' → SymStateContainsEnvSymTy Ω σ τ')
    (hsub_envSymB : ∀ σ τ', SymStateContainsEnvSymBTy Ω' σ τ' → SymStateContainsEnvSymBTy Ω σ τ')
    (hsub_symB : ∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ)
    (hsub_host : ∀ ℓ_root snap,
      (∃ sh' : SymHole, sh'.read? Ω' = some (.loanShr ℓ_root snap)) →
      ∃ sh : SymHole, sh.read? Ω = some (.loanShr ℓ_root snap))
    (hsub_bsTy : ∀ ℓ ty_b,
      ((∃ y vy, Ω'.getLocal? y = some (.live vy) ∧ symValContainsBorrowShrTy ℓ ty_b vy) ∨
       (∃ u' vu, Ω'.getAnon? u' = some vu ∧ symValContainsBorrowShrTy ℓ ty_b vu) ∨
       (∃ A ∈ Ω'.abs, .borrowShr ℓ ty_b ∈ A.entries ∨
         (∃ ℓ₀ v, .loanShr ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
         (∃ ℓ₀ v, .borrowMut ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v))) →
      ((∃ y vy, Ω.getLocal? y = some (.live vy) ∧ symValContainsBorrowShrTy ℓ ty_b vy) ∨
       (∃ u' vu, Ω.getAnon? u' = some vu ∧ symValContainsBorrowShrTy ℓ ty_b vu) ∨
       (∃ A ∈ Ω.abs, .borrowShr ℓ ty_b ∈ A.entries ∨
         (∃ ℓ₀ v, .loanShr ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
         (∃ ℓ₀ v, .borrowMut ℓ₀ v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v))))
    (hsub_brTy : ∀ ℓ ty_b,
      ((∃ y vy, Ω'.getLocal? y = some (.live vy) ∧ symValContainsBorrowResTy ℓ ty_b vy) ∨
       (∃ u' vu, Ω'.getAnon? u' = some vu ∧ symValContainsBorrowResTy ℓ ty_b vu)) →
      ((∃ y vy, Ω.getLocal? y = some (.live vy) ∧ symValContainsBorrowResTy ℓ ty_b vy) ∨
       (∃ u' vu, Ω.getAnon? u' = some vu ∧ symValContainsBorrowResTy ℓ ty_b vu)))
    (hshr_pres : ∀ ℓ t₁ snap,
      findLoanShr? Ω ℓ = some t₁ → t₁.isHoleTarget = true → t₁.read? Ω = some (.loanShr ℓ snap) →
      (∃ t₂, findLoanShr? Ω' ℓ = some t₂ ∧ t₂.isHoleTarget = true ∧ t₂.read? Ω' = some (.loanShr ℓ snap)) ∨
        (¬ Ω.containsBorrowShrRes ℓ ∧ ¬ Ω'.containsBorrowShrRes ℓ ∧
          ∀ σ e, Ω'.containsSymB σ → Γ_symB.get? σ = some e →
            e.valSym.containsBorrowShrRes ℓ = false ∧ e.inner.containsBorrowShrRes ℓ = false)) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω' Γ Γ_symB S L
      env_exec vals_symB extShrLoans := by
  have hstat : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hupd
  let liveInΩ' : LLBC.Loan → Prop := fun ℓ =>
    ∀ t₁ snap, findLoanShr? Ω ℓ = some t₁ → t₁.isHoleTarget = true → t₁.read? Ω = some (.loanShr ℓ snap) →
      ∃ t₂, findLoanShr? Ω' ℓ = some t₂ ∧ t₂.isHoleTarget = true ∧ t₂.read? Ω' = some (.loanShr ℓ snap)
  have hlive_of_res' : ∀ ℓ, Ω'.containsBorrowShrRes ℓ → liveInΩ' ℓ := fun ℓ hbr' t₁ snap hf ht hr =>
    (hshr_pres ℓ t₁ snap hf ht hr).elim id fun ⟨_, hn', _⟩ => absurd hbr' hn'
  have hread_res' : ∀ {t : SymReadTarget} {ℓ' : LLBC.Loan} {snap : SymVal} {ℓ₀ : LLBC.Loan},
      t.isHoleTarget = true → t.read? Ω' = some (.loanShr ℓ' snap) →
      snap.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ := by
    intro t ℓ' snap ℓ₀ ht hr hs
    have hc_plug : ∀ (C : SymValCtx) (v : SymVal), C.extract? v = some (.loanShr ℓ' snap) →
        v.containsBorrowShrRes ℓ₀ = true := by
      intro C v hex
      induction C generalizing v with
      | hole => simp only [SymValCtx.extract?_hole, Option.some.injEq] at hex; subst hex; simpa [SymVal.containsBorrowShrRes] using hs
      | box _ ih =>
        cases v <;> simp only [SymValCtx.extract?] at hex <;> try contradiction
        simpa [SymVal.containsBorrowShrRes] using ih _ hex
      | borrowMut _ _ ih | loanShr _ _ ih =>
        cases v <;> simp only [SymValCtx.extract?] at hex <;> try contradiction
        split at hex <;> try contradiction
        simpa [SymVal.containsBorrowShrRes] using ih _ hex
      | tuple pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
        cases v <;> simp only [SymValCtx.extract?] at hex <;> try contradiction
        all_goals
          try (split at hex <;> try contradiction)
          simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at hex
          rcases hex with ⟨mid, rfl, hm⟩
          simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨mid, by simp, ih _ hm⟩
      | variant _ _ _ pre _ post ih =>
        cases v <;> simp only [SymValCtx.extract?] at hex <;> try contradiction
        split at hex <;> try contradiction
        simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at hex
        rcases hex with ⟨mid, rfl, hm⟩
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨mid, by simp, ih _ hm⟩
    cases t with
    | symHole sh =>
      cases sh with
      | localHole x C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr
        cases hx : Ω'.getLocal? x <;> simp only [hx] at hr <;> try contradiction
        rename_i sl; cases sl <;> simp only at hr <;> try contradiction
        exact Or.inl ⟨x, _, hx, hc_plug C _ hr⟩
      | anonHole u C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr
        cases hu : Ω'.getAnon? u <;> simp only [hu] at hr <;> try contradiction
        exact Or.inr (Or.inl ⟨u, _, hu, hc_plug C _ hr⟩)
    | absHole aid idx C =>
      simp only [SymReadTarget.read?] at hr
      cases hfa : Ω'.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
      rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
      rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
      refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
      cases e with
      | borrowMut _ _ | loanShr _ _ =>
        simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
        simpa [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes] using hc_plug C _ hex
      | _ => simp [AbsProjEntry.val?] at hv
    | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht
  have heval_live : ∀ {Γ₁ : SymValEnv ctx} {Ω₁ Ω₂ : SymState},
      (∀ ℓ t₁ snap, liveInΩ' ℓ →
        findLoanShr? Ω₁ ℓ = some t₁ → t₁.isHoleTarget = true → t₁.read? Ω₁ = some (.loanShr ℓ snap) →
        ∃ t₂, findLoanShr? Ω₂ ℓ = some t₂ ∧ t₂.isHoleTarget = true ∧ t₂.read? Ω₂ = some (.loanShr ℓ snap)) →
      (∀ (t₂ : SymReadTarget) ℓ (snap : SymVal) ℓ₀, t₂.isHoleTarget = true → t₂.read? Ω₂ = some (.loanShr ℓ snap) →
        snap.containsBorrowShrRes ℓ₀ = true → liveInΩ' ℓ₀) →
      (∀ ℓ ty_s, (∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ) →
        Ω₁.getStaticLoan? ℓ = some ty_s → Ω₂.getStaticLoan? ℓ = some ty_s) →
      ∀ {v τ a}, (∀ ℓ, v.containsBorrowShrRes ℓ = true → liveInΩ' ℓ) →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ₁ v τ a →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₁ v τ a := by
    intro Γ₁ Ω₁ Ω₂ hshr_l hsn_l hst_l v τ a hbv hev
    exact EvalSymVal.rec
      (motive_1 := fun w τ₀ a₀ _ => (∀ ℓ, w.containsBorrowShrRes ℓ = true → liveInΩ' ℓ) →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₁ w τ₀ a₀)
      (motive_2 := fun ws el as' _ => (∀ w ∈ ws, ∀ ℓ, w.containsBorrowShrRes ℓ = true → liveInΩ' ℓ) →
        EvalSymValList krate opaqueAdts ctx sglobSig Ω₂ Γ₁ ws el as')
      (motive_3 := fun ws τs tup _ => (∀ w ∈ ws, ∀ ℓ, w.containsBorrowShrRes ℓ = true → liveInΩ' ℓ) →
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₂ Γ₁ ws τs tup)
      (fun b _ => .bool b) (fun uty n u hu _ => .uint uty n u hu) (fun ity n i hi _ => .sint ity n i hi)
      (fun c _ => .char c) (fun hfp heq _ => .fnDef hfp heq) (fun hty heq _ => .boxDerefPtr hty heq)
      (fun hg hty heq _ => .sym hg hty heq) (fun hg hty heq _ => .symB hg hty heq)
      (fun hg hty heq _ => .symSliceAsArray hg hty heq) (fun hg hty heq _ => .symBSliceAsArray hg hty heq)
      (fun _ ih hb => .box (ih fun ℓ hc => hb ℓ (by simpa [SymVal.containsBorrowShrRes] using hc)))
      (fun _ ih hb => .borrowMut (ih fun ℓ hc => hb ℓ (by simpa [SymVal.containsBorrowShrRes] using hc)))
      (fun hf ht hr _ ih hb =>
        let ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_l _ _ _ (hb _ (by simp [SymVal.containsBorrowShrRes])) hf ht hr
        .borrowShrLocal hf₂ ht₂ hr₂ (ih fun ℓ' hc => hsn_l t₂ _ _ ℓ' ht₂ hr₂ hc))
      (fun hf ht hr _ ih hb =>
        let ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_l _ _ _ (hb _ (by simp [SymVal.containsBorrowShrRes])) hf ht hr
        .borrowRes hf₂ ht₂ hr₂ (ih fun ℓ' hc => hsn_l t₂ _ _ ℓ' ht₂ hr₂ hc))
      (fun hs hl hty heq _ => .borrowShrStatic hs hl hty heq)
      (fun hs hnot hget hty heq _ => .borrowShrDynStatic (hst_l _ _ hnot hs) hnot hget hty heq)
      (fun _ ih hb => .loanShr (ih fun ℓ hc => hb ℓ (by simpa [SymVal.containsBorrowShrRes] using hc)))
      (fun hty hlen _ ih hb => .array hty hlen (ih fun f hf ℓ hc => hb ℓ (by
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hc⟩)))
      (fun hty _ ih hb => .slice hty (ih fun f hf ℓ hc => hb ℓ (by
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hc⟩)))
      (fun hty _ ih hb => .arrayAsSlice hty (ih fun f hf ℓ hc => hb ℓ (by
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hc⟩)))
      (fun hty hlen _ ih hb => .sliceAsArray hty hlen (ih fun f hf ℓ hc => hb ℓ (by
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hc⟩)))
      (fun _ heq ha ih hb => .tuple (ih fun f hf ℓ hc => hb ℓ (by
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hc⟩)) heq ha)
      (fun _ heq ih hb => .pattern (ih hb) heq)
      (fun hfl _ hpk ih hb => .structAdt hfl (ih fun f hf ℓ hc => hb ℓ (by
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hc⟩)) hpk)
      (fun hfl _ hpk ih hb => .enumAdt hfl (ih fun f hf ℓ hc => hb ℓ (by
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hc⟩)) hpk)
      (fun elemTy _ => .nil elemTy)
      (fun _ _ ih1 ih2 hb => .cons (ih1 (hb _ (.head _))) (ih2 fun z hz => hb z (.tail _ hz)))
      (fun _ => .nil)
      (fun _ ih hb => .single (ih (hb _ (.head _))))
      (fun _ _ ih1 ih2 hb => .cons (ih1 (hb _ (.head _))) (ih2 fun z hz => hb z (.tail _ hz)))
      hev hbv
  have heval_Ω : ∀ {v τ a}, (∀ ℓ, v.containsBorrowShrRes ℓ = true → liveInΩ' ℓ) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' env_exec.vals v τ a := fun hbv hev =>
    heval_live (fun _ _ _ hl hf ht hr => hl _ _ hf ht hr)
      (fun _ _ _ _ ht hr hs => hlive_of_res' _ (hread_res' ht hr hs))
      (fun _ _ _ hs => by simpa [SymState.getStaticLoan?, hstat] using hs) hbv hev
  have heval_g : ∀ {v τ a}, (∀ ℓ, v.containsBorrowShrRes ℓ = true → liveInΩ' ℓ) →
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω'.withGhostStaticLoans extShrLoans) vals_symB v τ a := fun hbv hev =>
    heval_live
      (fun ℓ t₁ snap hl hf ht hr => by
        have hf1 := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω extShrLoans ℓ ht).mp hf
        have hr1 := (SymState.withGhostStaticLoans_readTarget_read? Ω extShrLoans ht).symm.trans hr
        obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hl t₁ snap hf1 ht hr1
        exact ⟨t₂, (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω' extShrLoans ℓ ht₂).mpr hf₂, ht₂,
          (SymState.withGhostStaticLoans_readTarget_read? Ω' extShrLoans ht₂).trans hr₂⟩)
      (fun t₂ ℓ snap ℓ₀ ht hr hs =>
        hlive_of_res' ℓ₀ (hread_res' ht ((SymState.withGhostStaticLoans_readTarget_read? Ω' extShrLoans ht).symm.trans hr) hs))
      (fun ℓ ty_s _ hs => by simpa [SymState.getStaticLoan?, SymState.withGhostStaticLoans, hstat] using hs) hbv hev
  have hinner_g : ∀ (sn : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      SymBInnerCoherent opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB sn v_sym τ →
      (∀ ℓ, sn.containsBorrowShrRes ℓ = true → liveInΩ' ℓ) →
      SymBInnerCoherent opaqueAdts ctx sglobSig (Ω'.withGhostStaticLoans extShrLoans) vals_symB sn v_sym τ :=
    cs_symBInnerCoherent_congr_eval_guarded liveInΩ' heval_g
  have hlive_symB : ∀ σ e, Ω'.containsSymB σ → Γ_symB.get? σ = some e →
      (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → liveInΩ' ℓ) ∧
      (∀ ℓ, e.inner.containsBorrowShrRes ℓ = true → liveInΩ' ℓ) := by
    intro σ e hσ hg
    refine ⟨?_, ?_⟩
    · intro ℓ hc t₁ snap hf ht hr
      exact (hshr_pres ℓ t₁ snap hf ht hr).elim id fun ⟨_, _, hno⟩ => by
        rw [(hno σ e hσ hg).1] at hc; exact Bool.noConfusion hc
    · intro ℓ hc t₁ snap hf ht hr
      exact (hshr_pres ℓ t₁ snap hf ht hr).elim id fun ⟨_, _, hno⟩ => by
        rw [(hno σ e hσ hg).2] at hc; exact Bool.noConfusion hc
  have hcs_env : ∀ {σ τ' v}, symValContainsSymBTy σ τ' v → v.containsSymB σ = true := by
    intro σ τ' v h; induction h with
    | symB => simp [SymVal.containsSymB]
    | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSymB] using ih
    | tuple hmem _ ih | variant hmem _ ih | array hmem _ ih | slice hmem _ ih =>
      simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hmem, ih⟩
  have hsb_from_env : ∀ {σ τ}, SymStateContainsEnvSymBTy Ω' σ τ → Ω'.containsSymB σ := fun {σ τ} hc => by
    rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A', hA', ⟨ℓ, v, he, hv⟩ | ⟨ℓ, sn, he, hv⟩⟩
    · exact Or.inl ⟨x, v, hx, hcs_env hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, hcs_env hv⟩)
    · exact Or.inr (Or.inr ⟨A', hA', List.any_eq_true.mpr ⟨.borrowMut ℓ v, he, by simpa [AbsProjEntry.containsSymB] using hcs_env hv⟩⟩)
    · exact Or.inr (Or.inr ⟨A', hA', List.any_eq_true.mpr ⟨.loanShr ℓ sn, he, by simpa [AbsProjEntry.containsSymB] using hcs_env hv⟩⟩)
  have hleaf_res : ∀ {ℓ : LLBC.Loan} {v : SymVal}, symValContainsBorrowShrLeaf ℓ v → v.containsBorrowShrRes ℓ = true := by
    intro ℓ v h; induction h with
    | borrowShr => simp [SymVal.containsBorrowShrRes]
    | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsBorrowShrRes] using ih
    | tuple hmem _ ih | variant hmem _ ih | array hmem _ ih | slice hmem _ ih =>
      simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hmem, ih⟩
  have hc_ty_res : ∀ {ℓ ty_b v}, symValContainsBorrowShrTy ℓ ty_b v → v.containsBorrowShrRes ℓ = true :=
    fun h => hleaf_res (symValContainsBorrowShrLeaf_iff_exists_ty.mpr ⟨_, h⟩)
  have hbr_ty_res : ∀ {ℓ ty_b v}, symValContainsBorrowResTy ℓ ty_b v → v.containsBorrowShrRes ℓ = true := by
    intro ℓ ty_b v h; induction h with
    | borrowRes => simp [SymVal.containsBorrowShrRes]
    | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsBorrowShrRes] using ih
    | tuple hmem _ ih | variant hmem _ ih | array hmem _ ih | slice hmem _ ih =>
      simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hmem, ih⟩
  refine
    { staticSigValid := fun g e hs => by simpa [SymState.getStaticLoan?, hstat] using hcoh.staticSigValid g e hs
      staticLoansWf := by simpa [hstat] using hcoh.staticLoansWf
      symCoherent := fun σ τ' hc => hcoh.symCoherent σ τ' (hsub_envSym σ τ' hc)
      symBCoherent := fun σ τ' hc => by
        have hσ := hsb_from_env hc
        rcases hcoh.symBCoherent σ τ' (hsub_envSymB σ τ' hc) with
          ⟨e, a_l1, heq, hg, horig, hv, hev⟩ |
          ⟨el, len, e, a_sl, a_arr, heq, rfl, heq_er, hg, hsl, harr, hl, hcast, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hg, horig, hv, heval_g (hlive_symB σ e hσ hg).1 hev⟩
        · exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, rfl, heq_er, hg, hsl, harr, hl, hcast,
            heval_g (hlive_symB σ e hσ hg).1 hev⟩
      symBPlainSymCoherent := fun σ_b e s τ₀ hΩ => hcoh.symBPlainSymCoherent σ_b e s τ₀ (hsub_symB σ_b hΩ)
      symBInnerCoherent := fun σ_b e hΩ hg =>
        hinner_g e.inner e.valSym e.origTy (hcoh.symBInnerCoherent σ_b e (hsub_symB σ_b hΩ) hg)
          (hlive_symB σ_b e hΩ hg).2
      pinCoherent := fun ℓ_root snap H a_hi w u ⟨sh', hr'⟩ hpin => by
        obtain ⟨sh, hr⟩ := hsub_host ℓ_root snap ⟨sh', hr'⟩
        obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ_root snap H a_hi w u ⟨sh, hr⟩ hpin
        exact ⟨τ_s, hres, a_l1, hrel, heval_Ω (fun ℓ₀ hs =>
          hlive_of_res' ℓ₀ (hread_res' (t := .symHole sh') rfl hr' hs)) hev⟩
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ ty_b τ hocc heq hcar => by
        have hbr' : Ω'.containsBorrowShrRes ℓ := by
          rcases hocc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, he | ⟨ℓ', v, he, hv⟩ | ⟨ℓ', v, he, hv⟩⟩
          · exact Or.inl ⟨x, v, hx, hc_ty_res hv⟩
          · exact Or.inr (Or.inl ⟨u, v, hu, hc_ty_res hv⟩)
          · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowShr ℓ ty_b, he, by simp [AbsProjEntry.containsBorrowShrRes]⟩⟩)
          · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ' v, he, by simp [AbsProjEntry.containsBorrowShrRes, hc_ty_res hv]⟩⟩)
          · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ' v, he, by simp [AbsProjEntry.containsBorrowShrRes, hc_ty_res hv]⟩⟩)
        rcases hcoh.shrLoanSnapEval ℓ ty_b τ (hsub_bsTy ℓ ty_b hocc) heq hcar with
          ⟨t_loan, snap, hf, ht, hr, a_sn, hev⟩ | hglob | ⟨ty_s, a_st, hs, hng, hgt, heqr, hcr⟩
        · obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hlive_of_res' ℓ hbr' t_loan snap hf ht hr
          exact Or.inl ⟨t₂, snap, hf₂, ht₂, hr₂, a_sn, heval_Ω (fun ℓ₀ hs =>
            hlive_of_res' ℓ₀ (hread_res' ht₂ hr₂ hs)) hev⟩
        · exact Or.inr (Or.inl hglob)
        · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, hstat] using hs, hng, hgt, heqr, hcr⟩)
      resLoanSnapEval := fun ℓ ty_b τ hocc heq hcar => by
        have hbr' : Ω'.containsBorrowShrRes ℓ := by
          rcases hocc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩
          · exact Or.inl ⟨x, v, hx, hbr_ty_res hv⟩
          · exact Or.inr (Or.inl ⟨u, v, hu, hbr_ty_res hv⟩)
        obtain ⟨t_loan, snap, hf, ht, hr, a_sn, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ (hsub_brTy ℓ ty_b hocc) heq hcar
        obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hlive_of_res' ℓ hbr' t_loan snap hf ht hr
        exact ⟨t₂, snap, hf₂, ht₂, hr₂, a_sn, heval_Ω (fun ℓ₀ hs =>
          hlive_of_res' ℓ₀ (hread_res' ht₂ hr₂ hs)) hev⟩ }

private theorem cs_ctxAdapt_dichotomy_gen (chkShr : Bool) (v_old v_new : SymVal) :
    ∀ (C C_r : SymValCtx) (v_tgt : SymVal),
      (if chkShr then C_r.insideLoanShr = false else True) →
      (∀ K : SymValCtx, (if chkShr then K.insideLoanShr = false else True) → v_old = K.plug v_tgt → False) →
      C.plug v_old = C_r.plug v_tgt →
      ((cbCtxAdapt v_new C C_r).plug v_tgt = C.plug v_new ∧
        ∀ K : SymValCtx, cbCtxAdapt v_new C (C_r.comp K) = (cbCtxAdapt v_new C C_r).comp K) ∨
      (∃ C_tail : SymValCtx, C_tail ≠ .hole ∧
        C = C_r.comp C_tail ∧ v_tgt = C_tail.plug v_old ∧ cbCtxAdapt v_new C C_r = C_r)
  | .hole, C_r, v_tgt, hns, hdisj, heq => by
    exact absurd heq (hdisj C_r hns)
  | C, .hole, v_tgt, _, hdisj, heq =>
    have hne : C ≠ .hole := fun h => by subst h; exact hdisj .hole (by cases chkShr <;> simp [SymValCtx.insideLoanShr]) heq
    Or.inr ⟨C, hne, rfl, heq.symm, by cases C <;> rfl⟩
  | .box C', .box C_r', v_tgt, hns, hdisj, heq => by
    simp only [SymValCtx.plug, SymVal.box.injEq] at heq
    rcases cs_ctxAdapt_dichotomy_gen chkShr v_old v_new C' C_r' v_tgt
      (by cases chkShr <;> first | exact hns | (simp [SymValCtx.insideLoanShr] at hns; exact hns)) hdisj heq with
      ⟨h1, h2⟩ | ⟨Ct, hne, hc, hv, ha⟩
    · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
    · exact Or.inr ⟨Ct, hne, by simp [hc, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
  | .borrowMut ℓ C', .borrowMut ℓ' C_r', v_tgt, hns, hdisj, heq => by
    simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
    rcases cs_ctxAdapt_dichotomy_gen chkShr v_old v_new C' C_r' v_tgt
      (by cases chkShr <;> first | exact hns | (simp [SymValCtx.insideLoanShr] at hns; exact hns)) hdisj heq' with
      ⟨h1, h2⟩ | ⟨Ct, hne, hc, hv, ha⟩
    · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
    · exact Or.inr ⟨Ct, hne, by simp [hc, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
  | .loanShr ℓ C', .loanShr ℓ' C_r', v_tgt, hns, hdisj, heq => by
    cases chkShr
    · simp only [SymValCtx.plug, SymVal.loanShr.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
      rcases cs_ctxAdapt_dichotomy_gen false v_old v_new C' C_r' v_tgt trivial hdisj heq' with
        ⟨h1, h2⟩ | ⟨Ct, hne, hc, hv, ha⟩
      · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
      · exact Or.inr ⟨Ct, hne, by simp [hc, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
    · simp [SymValCtx.insideLoanShr] at hns
  | .tuple pre C' post, .tuple pre_r C_r' post_r, v_tgt, hns, hdisj, heq => by
    simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
    by_cases hlt1 : pre_r.length < pre.length
    · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
      simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.tuple.injEq]
      exact cb_list_append_set_lt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq.symm hlt1
    · by_cases hlt2 : pre.length < pre_r.length
      · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
        simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.tuple.injEq]
        exact cb_list_append_set_gt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq.symm hlt2
      · have hlen : pre.length = pre_r.length := by omega
        obtain ⟨rfl, hc, rfl⟩ := cb_list_append_cons_eq_set heq.symm hlen
        rcases cs_ctxAdapt_dichotomy_gen chkShr v_old v_new C' C_r' v_tgt
          (by cases chkShr <;> first | exact hns | (simp [SymValCtx.insideLoanShr] at hns; exact hns)) hdisj hc.symm with
          ⟨h1, h2⟩ | ⟨Ct, hne, hct, hv, ha⟩
        · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
        · exact Or.inr ⟨Ct, hne, by simp [hct, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
  | .variant tid vid disc pre C' post, .variant tid' vid' disc' pre_r C_r' post_r, v_tgt, hns, hdisj, heq => by
    simp only [SymValCtx.plug, SymVal.variant.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, heq'⟩
    by_cases hlt1 : pre_r.length < pre.length
    · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
      simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.variant.injEq, _root_.true_and]
      exact cb_list_append_set_lt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt1
    · by_cases hlt2 : pre.length < pre_r.length
      · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
        simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.variant.injEq, _root_.true_and]
        exact cb_list_append_set_gt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt2
      · have hlen : pre.length = pre_r.length := by omega
        obtain ⟨rfl, hc, rfl⟩ := cb_list_append_cons_eq_set heq'.symm hlen
        rcases cs_ctxAdapt_dichotomy_gen chkShr v_old v_new C' C_r' v_tgt
          (by cases chkShr <;> first | exact hns | (simp [SymValCtx.insideLoanShr] at hns; exact hns)) hdisj hc.symm with
          ⟨h1, h2⟩ | ⟨Ct, hne, hct, hv, ha⟩
        · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
        · exact Or.inr ⟨Ct, hne, by simp [hct, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
  | .array et pre C' post, .array et' pre_r C_r' post_r, v_tgt, hns, hdisj, heq => by
    simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
    by_cases hlt1 : pre_r.length < pre.length
    · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
      simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.array.injEq, _root_.true_and]
      exact cb_list_append_set_lt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt1
    · by_cases hlt2 : pre.length < pre_r.length
      · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
        simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.array.injEq, _root_.true_and]
        exact cb_list_append_set_gt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt2
      · have hlen : pre.length = pre_r.length := by omega
        obtain ⟨rfl, hc, rfl⟩ := cb_list_append_cons_eq_set heq'.symm hlen
        rcases cs_ctxAdapt_dichotomy_gen chkShr v_old v_new C' C_r' v_tgt
          (by cases chkShr <;> first | exact hns | (simp [SymValCtx.insideLoanShr] at hns; exact hns)) hdisj hc.symm with
          ⟨h1, h2⟩ | ⟨Ct, hne, hct, hv, ha⟩
        · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
        · exact Or.inr ⟨Ct, hne, by simp [hct, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
  | .slice et pre C' post, .slice et' pre_r C_r' post_r, v_tgt, hns, hdisj, heq => by
    simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
    by_cases hlt1 : pre_r.length < pre.length
    · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
      simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.slice.injEq, _root_.true_and]
      exact cb_list_append_set_lt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt1
    · by_cases hlt2 : pre.length < pre_r.length
      · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
        simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.slice.injEq, _root_.true_and]
        exact cb_list_append_set_gt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt2
      · have hlen : pre.length = pre_r.length := by omega
        obtain ⟨rfl, hc, rfl⟩ := cb_list_append_cons_eq_set heq'.symm hlen
        rcases cs_ctxAdapt_dichotomy_gen chkShr v_old v_new C' C_r' v_tgt
          (by cases chkShr <;> first | exact hns | (simp [SymValCtx.insideLoanShr] at hns; exact hns)) hdisj hc.symm with
          ⟨h1, h2⟩ | ⟨Ct, hne, hct, hv, ha⟩
        · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
        · exact Or.inr ⟨Ct, hne, by simp [hct, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
  | .box _, .borrowMut _ _, _, _, _, heq | .box _, .loanShr _ _, _, _, _, heq
  | .box _, .tuple _ _ _, _, _, _, heq | .box _, .variant _ _ _ _ _ _, _, _, _, heq
  | .box _, .array _ _ _ _, _, _, _, heq | .box _, .slice _ _ _ _, _, _, _, heq
  | .borrowMut _ _, .box _, _, _, _, heq | .borrowMut _ _, .loanShr _ _, _, _, _, heq
  | .borrowMut _ _, .tuple _ _ _, _, _, _, heq | .borrowMut _ _, .variant _ _ _ _ _ _, _, _, _, heq
  | .borrowMut _ _, .array _ _ _ _, _, _, _, heq | .borrowMut _ _, .slice _ _ _ _, _, _, _, heq
  | .loanShr _ _, .box _, _, _, _, heq | .loanShr _ _, .borrowMut _ _, _, _, _, heq
  | .loanShr _ _, .tuple _ _ _, _, _, _, heq | .loanShr _ _, .variant _ _ _ _ _ _, _, _, _, heq
  | .loanShr _ _, .array _ _ _ _, _, _, _, heq | .loanShr _ _, .slice _ _ _ _, _, _, _, heq
  | .tuple _ _ _, .box _, _, _, _, heq | .tuple _ _ _, .borrowMut _ _, _, _, _, heq
  | .tuple _ _ _, .loanShr _ _, _, _, _, heq | .tuple _ _ _, .variant _ _ _ _ _ _, _, _, _, heq
  | .tuple _ _ _, .array _ _ _ _, _, _, _, heq | .tuple _ _ _, .slice _ _ _ _, _, _, _, heq
  | .variant _ _ _ _ _ _, .box _, _, _, _, heq | .variant _ _ _ _ _ _, .borrowMut _ _, _, _, _, heq
  | .variant _ _ _ _ _ _, .loanShr _ _, _, _, _, heq | .variant _ _ _ _ _ _, .tuple _ _ _, _, _, _, heq
  | .variant _ _ _ _ _ _, .array _ _ _ _, _, _, _, heq | .variant _ _ _ _ _ _, .slice _ _ _ _, _, _, _, heq
  | .array _ _ _ _, .box _, _, _, _, heq | .array _ _ _ _, .borrowMut _ _, _, _, _, heq
  | .array _ _ _ _, .loanShr _ _, _, _, _, heq | .array _ _ _ _, .tuple _ _ _, _, _, _, heq
  | .array _ _ _ _, .variant _ _ _ _ _ _, _, _, _, heq | .array _ _ _ _, .slice _ _ _ _, _, _, _, heq
  | .slice _ _ _ _, .box _, _, _, _, heq | .slice _ _ _ _, .borrowMut _ _, _, _, _, heq
  | .slice _ _ _ _, .loanShr _ _, _, _, _, heq | .slice _ _ _ _, .tuple _ _ _, _, _, _, heq
  | .slice _ _ _ _, .variant _ _ _ _ _ _, _, _, _, heq | .slice _ _ _ _, .array _ _ _ _, _, _, _, heq => by
    simp [SymValCtx.plug] at heq

private theorem cs_holeAdapt_read?_gen {Ω Ω' : SymState} {h_upd : SymHole} {v_old v_new : SymVal}
    (hlook : h_upd.read? Ω = some v_old) (hupd : h_upd.write? Ω v_new = some Ω')
    (chkShr : Bool) (h : SymHole) (v_tgt : SymVal)
    (hns : if chkShr then h.insideLoanShr = false else True)
    (hdisj : ∀ K : SymValCtx, (if chkShr then K.insideLoanShr = false else True) → v_old = K.plug v_tgt → False)
    (hr : h.read? Ω = some v_tgt) :
    ((cbHoleAdapt v_new h_upd h).read? Ω' = some v_tgt ∧
      ∀ K : SymValCtx, cbHoleAdapt v_new h_upd (h.comp K) = (cbHoleAdapt v_new h_upd h).comp K) ∨
    (∃ C_tail : SymValCtx, C_tail ≠ .hole ∧ v_tgt = C_tail.plug v_old ∧
      (∀ K : SymValCtx, cbHoleAdapt v_new h_upd (h.comp K) = h.comp (cbCtxAdapt v_new C_tail K)) ∧
      h.read? Ω' = some (C_tail.plug v_new)) := by
  rcases cntWrite?_root_replace hlook hupd with
    ⟨x, _, hbx, hx, hroot, rfl⟩ | ⟨u, _, hbu, hu, hroot, rfl⟩
  · cases h with
    | anonHole _ _ => exact Or.inl ⟨by rw [hbx]; exact hr, fun K => by rw [hbx]; rfl⟩
    | localHole y C_r =>
      by_cases hyx : y = x
      · subst hyx
        simp only [SymHole.read?, hx, SymValCtx.extract?_eq_some_iff] at hr
        rw [hroot] at hr; rw [hbx] at hr ⊢
        simp only [cbHoleAdapt, ↓reduceIte, SymHole.comp, SymHole.read?, SymState.getLocal?_setLocal_self,
          SymValCtx.extract?_eq_some_iff]
        rcases cs_ctxAdapt_dichotomy_gen chkShr v_old v_new h_upd.ctx C_r v_tgt
          (by cases chkShr <;> exact hns) hdisj hr with
          ⟨h1, h2⟩ | ⟨Ct, hne_c, hc, hv, _⟩
        · exact Or.inl ⟨h1.symm, fun K => by simp [h2 K]⟩
        · exact Or.inr ⟨Ct, hne_c, hv, fun K => by rw [hc, cb_ctxAdapt_comp_left],
            by change h_upd.ctx.plug v_new = _; rw [hc, SymValCtx.plug_comp]⟩
      · rw [hbx]; simp only [cbHoleAdapt, hyx, ↓reduceIte, SymHole.comp, SymHole.read?,
          SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr ⊢
        exact Or.inl ⟨hr, fun _ => trivial⟩
  · cases h with
    | localHole _ _ => exact Or.inl ⟨by rw [hbu]; exact hr, fun K => by rw [hbu]; rfl⟩
    | anonHole w C_r =>
      by_cases hwu : w = u
      · subst hwu
        simp only [SymHole.read?, hu, SymValCtx.extract?_eq_some_iff] at hr
        rw [hroot] at hr; rw [hbu] at hr ⊢
        simp only [cbHoleAdapt, ↓reduceIte, SymHole.comp, SymHole.read?, SymState.getAnon?_setAnon_self,
          SymValCtx.extract?_eq_some_iff]
        rcases cs_ctxAdapt_dichotomy_gen chkShr v_old v_new h_upd.ctx C_r v_tgt
          (by cases chkShr <;> exact hns) hdisj hr with
          ⟨h1, h2⟩ | ⟨Ct, hne_c, hc, hv, _⟩
        · exact Or.inl ⟨h1.symm, fun K => by simp [h2 K]⟩
        · exact Or.inr ⟨Ct, hne_c, hv, fun K => by rw [hc, cb_ctxAdapt_comp_left],
            by change h_upd.ctx.plug v_new = _; rw [hc, SymValCtx.plug_comp]⟩
      · rw [hbu]; simp only [cbHoleAdapt, hwu, ↓reduceIte, SymHole.comp, SymHole.read?,
          SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hwu)] at hr ⊢
        exact Or.inl ⟨hr, fun _ => trivial⟩

private theorem cs_ctxAdapt_hole (v_new : SymVal) :
    ∀ C : SymValCtx, cbCtxAdapt v_new C .hole = .hole
  | .hole | .box _ | .borrowMut _ _ | .loanShr _ _
  | .tuple _ _ _ | .variant _ _ _ _ _ _ | .array _ _ _ _ | .slice _ _ _ _ => rfl

private theorem cs_holeLLBCVal?_adapt (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (v_w : SymVal) (h_upd h : SymHole) :
    holeLLBCVal? llbcLoc llbcAnon (cbHoleAdapt v_w h_upd h) = holeLLBCVal? llbcLoc llbcAnon h := by
  cases h_upd <;> cases h <;> simp [cbHoleAdapt] <;> split <;> simp [holeLLBCVal?, cb_symValCtxLLBC?_adapt]

private theorem cs_plug_boxDerefPtr_empty_contra (bp : SymPlace) (it : SymTy) :
    ∀ (K : SymValCtx) (v : SymVal), boxDerefPtrPlacesInVal v = [] →
      v = K.plug (.boxDerefPtr bp it) → False := by
  intro K v h0 heq
  have hmem : bp ∈ boxDerefPtrPlacesInVal v := by
    have hp := mem_boxDerefPtrPlacesInVal_plug K (.boxDerefPtr bp it) bp
    rw [← heq] at hp; exact hp (by simp [boxDerefPtrPlacesInVal])
  rw [h0] at hmem; cases hmem

/-- General `BoxDerefPtrCoherence` preservation across any hole write `h_upd.write? Ω v_new = some Ω'`
    (`hold_bdp0`, `hnew_bdp0`, `(cbIsContainer v_old = false ∨ ∃ ℓ sn, v_old = .loanShr ℓ sn)`). -/
theorem cs_boxDerefPtrCoherence_of_hole_write
    (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId)
    {llbcLoc : LocalId → LLBCVal} {llbcAnon : LLBC.Unnamed → LLBCVal}
    {Ω Ω' : SymState} {h_upd : SymHole} {v_old v_new : SymVal}
    (hlook : h_upd.read? Ω = some v_old) (hupd : h_upd.write? Ω v_new = some Ω')
    (hold_bdp0 : boxDerefPtrPlacesInVal v_old = [])
    (hnew_bdp0 : boxDerefPtrPlacesInVal v_new = [])
    (hold_kind : cbIsContainer v_old = false ∨ ∃ ℓ sn, v_old = .loanShr ℓ sn)
    (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal)
    (hll_spec :
      (∃ (x : LocalId) (C : SymValCtx) (τ : SymTy) (τ_sub : SymTy) (v_sub : LLBCVal)
          (repl : LLBCVal → LLBCVal) (u : LLBCVal),
        h_upd = .localHole x C ∧
        CbReplShape (krate := env.krate) C τ (llbcLoc x) τ_sub v_sub repl ∧
        llbcLoc' = (fun y => if y = x then repl u else llbcLoc y) ∧
        llbcAnon' = llbcAnon) ∨
      (∃ (u_id : LLBC.Unnamed) (C : SymValCtx) (τ : SymTy) (τ_sub : SymTy) (v_sub : LLBCVal)
          (repl : LLBCVal → LLBCVal) (u : LLBCVal),
        h_upd = .anonHole u_id C ∧
        CbReplShape (krate := env.krate) C τ (llbcAnon u_id) τ_sub v_sub repl ∧
        llbcLoc' = llbcLoc ∧
        llbcAnon' = (fun w => if w = u_id then repl u else llbcAnon w)) ∨
      (∃ (u_id : LLBC.Unnamed) (u_new : LLBCVal),
        h_upd = .anonHole u_id .hole ∧
        llbcLoc' = llbcLoc ∧
        llbcAnon' = (fun w => if w = u_id then u_new else llbcAnon w)) ∨
      (llbcLoc' = llbcLoc ∧ llbcAnon' = llbcAnon)) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc' llbcAnon' Ω' := by
  have hsub : ∀ bp ∈ Ω'.allBoxDerefPtrPlaces, bp ∈ Ω.allBoxDerefPtrPlaces := fun bp hm => by
    rcases allBoxDerefPtrPlaces_write?_sub hupd bp hm with hw | hold
    · rw [hnew_bdp0] at hw; cases hw
    · exact hold
  have hdisj_of_not_in_shr : ∀ (v₀ : SymVal), (cbIsContainer v₀ = false ∨ ∃ ℓ sn, v₀ = .loanShr ℓ sn) →
      ∀ (C_r : SymValCtx) (v_tgt : SymVal), cbIsContainer v_tgt = true → C_r.insideLoanShr = false →
      (∀ ℓ sn, v_tgt ≠ .loanShr ℓ sn) →
      v₀ = C_r.plug v_tgt → False := by
    intro v₀ hk C_r v_tgt hct hns hne heq
    rcases hk with hnc | ⟨ℓ, sn, rfl⟩
    · cases C_r with
      | hole => simp only [SymValCtx.plug] at heq; rw [heq] at hnc; rw [hct] at hnc; cases hnc
      | _ => simp [SymValCtx.plug] at heq; rw [heq] at hnc; cases hnc
    · cases C_r with
      | hole => exact hne ℓ sn (by simpa [SymValCtx.plug] using heq.symm)
      | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
      | _ => simp [SymValCtx.plug] at heq
  have hdisj_old_leaf : ∀ (v_tgt : SymVal), (∀ ℓ sn, v_tgt ≠ .loanShr ℓ sn) →
      cbIsContainer v_tgt = true →
      (∀ K : SymValCtx, K.insideLoanShr = false → v_old = K.plug v_tgt → False) :=
    fun v_tgt hne hct K hns heq => hdisj_of_not_in_shr v_old hold_kind K v_tgt hct hns hne heq
  -- Direct `cs_holeAdapt_read?_gen` restricted to `ResolvePlace` steps (`h.insideLoanShr = false` & `cbIsContainer v_tgt = true`)
  have hread_adapt_res : ∀ (h : SymHole) (v_tgt : SymVal),
      h.insideLoanShr = false → cbIsContainer v_tgt = true → (∀ ℓ sn, v_tgt ≠ .loanShr ℓ sn) →
      h.read? Ω = some v_tgt →
      ((cbHoleAdapt v_new h_upd h).read? Ω' = some v_tgt ∧
        ∀ K : SymValCtx, cbHoleAdapt v_new h_upd (h.comp K) = (cbHoleAdapt v_new h_upd h).comp K) ∨
      (∃ C_tail : SymValCtx, C_tail ≠ .hole ∧ v_tgt = C_tail.plug v_old ∧
        (∀ K : SymValCtx, cbHoleAdapt v_new h_upd (h.comp K) = h.comp (cbCtxAdapt v_new C_tail K)) ∧
        h.read? Ω' = some (C_tail.plug v_new)) := fun h v_tgt hns hct hne hr =>
    cs_holeAdapt_read?_gen hlook hupd true h v_tgt hns (fun K hnsK heq => hdisj_old_leaf v_tgt hne hct K hnsK heq) hr
  have hcomp_nshr : ∀ (C₁ C₂ : SymValCtx),
      C₁.insideLoanShr = false → C₂.insideLoanShr = false → (C₁.comp C₂).insideLoanShr = false := by
    intro C₁ C₂ h1 h2
    induction C₁ with
    | hole => exact h2
    | box _ ih | borrowMut _ _ ih | tuple _ _ _ ih | variant _ _ _ _ _ _ ih
    | array _ _ _ _ ih | slice _ _ _ _ ih =>
      exact ih (by simpa [SymValCtx.insideLoanShr] using h1)
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at h1
  have hres_nshr : ∀ {bp hb}, ResolvePlace Ω bp hb → hb.insideLoanShr = false := by
    intro bp hb hres
    induction hres with
    | loc _ => rfl
    | fieldTuple _ _ _ ih | fieldVariant _ _ _ ih | indexArray _ _ _ ih | indexSlice _ _ _ ih
    | derefMut _ _ ih | derefBox _ _ ih =>
      simp only [SymHole.insideLoanShr, SymHole.comp] at ih ⊢
      cases ‹SymHole› <;> exact hcomp_nshr _ _ ih rfl
    | derefBoxPtr _ _ _ _ _ ihB =>
      simp only [SymHole.insideLoanShr, SymHole.comp] at ihB ⊢
      cases ‹SymHole› <;> exact hcomp_nshr _ _ ihB rfl
  have hres_adapt : ∀ {bp hb}, ResolvePlace Ω bp hb → ResolvePlace Ω' bp (cbHoleAdapt v_new h_upd hb) := by
    intro bp hb hres
    induction hres with
    | @loc y _ hlook_y =>
      rcases cntWrite?_root_replace hlook hupd with ⟨x, _, hbx, hx, _, rfl⟩ | ⟨_, _, hbu, _, _, rfl⟩
      · rw [hbx]
        by_cases hyx : y = x
        · subst hyx; have hce : cbHoleAdapt v_new (.localHole y h_upd.ctx) (.localHole y .hole) = .localHole y .hole := by
            cases hC : h_upd.ctx <;> simp [cbHoleAdapt, cbCtxAdapt]
          rw [hce]; exact ResolvePlace.loc (SymState.getLocal?_setLocal_self _ _ _)
        · simp only [cbHoleAdapt, hyx, ↓reduceIte]
          exact ResolvePlace.loc (by rwa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)])
      · rw [hbu]; exact ResolvePlace.loc hlook_y
    | @fieldTuple p h fid pre post f hp hread hfid ih =>
      have hns := hres_nshr hp
      rcases hread_adapt_res h (.tuple (pre ++ f :: post)) hns rfl (fun _ _ h => by cases h) hread with
        ⟨hr', hk⟩ | ⟨Ct, hne_c, hv, hk, hr'⟩
      · rw [hk]; exact ResolvePlace.fieldTuple ih hr' hfid
      · have ih' : ResolvePlace Ω' p h := by
          have hcomp := hk .hole; rw [cs_ctxAdapt_hole, SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih
        rw [hk]
        cases Ct with
        | hole => exact absurd rfl hne_c
        | tuple pre_c C_c post_c =>
          simp only [SymValCtx.plug, SymVal.tuple.injEq] at hv
          dsimp only [SymValCtx.plug] at hr'
          by_cases hlt1 : pre.length < pre_c.length
          · have heq := cb_list_append_set_lt pre post pre_c f (C_c.plug v_old) (C_c.plug v_new) post_c hv hlt1
            rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, ↓reduceIte]; exact ResolvePlace.fieldTuple ih' hr' hfid
          · by_cases hlt2 : pre_c.length < pre.length
            · have heq := cb_list_append_set_gt pre post pre_c f (C_c.plug v_old) (C_c.plug v_new) post_c hv hlt2
              rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte]; exact ResolvePlace.fieldTuple ih' hr' (by simp [hfid])
            · have hlen : pre_c.length = pre.length := by omega
              obtain ⟨rfl, _, rfl⟩ := cb_list_append_cons_eq_set hv hlen
              simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte, cs_ctxAdapt_hole]; exact ResolvePlace.fieldTuple ih' hr' hfid
        | _ => simp [SymValCtx.plug] at hv
    | @fieldVariant p h tyId vid disc fid pre post f hp hread hfid ih =>
      have hns := hres_nshr hp
      rcases hread_adapt_res h (.variant tyId vid disc (pre ++ f :: post)) hns rfl (fun _ _ h => by cases h) hread with
        ⟨hr', hk⟩ | ⟨Ct, hne_c, hv, hk, hr'⟩
      · rw [hk]; exact ResolvePlace.fieldVariant ih hr' hfid
      · have ih' : ResolvePlace Ω' p h := by
          have hcomp := hk .hole; rw [cs_ctxAdapt_hole, SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih
        rw [hk]
        cases Ct with
        | hole => exact absurd rfl hne_c
        | variant tid_c vid_c disc_c pre_c C_c post_c =>
          simp only [SymValCtx.plug, SymVal.variant.injEq] at hv; rcases hv with ⟨rfl, rfl, rfl, hv⟩
          dsimp only [SymValCtx.plug] at hr'
          by_cases hlt1 : pre.length < pre_c.length
          · have heq := cb_list_append_set_lt pre post pre_c f (C_c.plug v_old) (C_c.plug v_new) post_c hv hlt1
            rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, ↓reduceIte]; exact ResolvePlace.fieldVariant ih' hr' hfid
          · by_cases hlt2 : pre_c.length < pre.length
            · have heq := cb_list_append_set_gt pre post pre_c f (C_c.plug v_old) (C_c.plug v_new) post_c hv hlt2
              rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte]; exact ResolvePlace.fieldVariant ih' hr' (by simp [hfid])
            · have hlen : pre_c.length = pre.length := by omega
              obtain ⟨rfl, _, rfl⟩ := cb_list_append_cons_eq_set hv hlen
              simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte, cs_ctxAdapt_hole]; exact ResolvePlace.fieldVariant ih' hr' hfid
        | _ => simp [SymValCtx.plug] at hv
    | @indexArray p h elemTy idx fromEnd pre post e hp hread hidx ih =>
      have hns := hres_nshr hp
      rcases hread_adapt_res h (.array elemTy (pre ++ e :: post)) hns rfl (fun _ _ h => by cases h) hread with
        ⟨hr', hk⟩ | ⟨Ct, hne_c, hv, hk, hr'⟩
      · rw [hk]; exact ResolvePlace.indexArray ih hr' hidx
      · have ih' : ResolvePlace Ω' p h := by
          have hcomp := hk .hole; rw [cs_ctxAdapt_hole, SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih
        rw [hk]
        cases Ct with
        | hole => exact absurd rfl hne_c
        | array et_c pre_c C_c post_c =>
          simp only [SymValCtx.plug, SymVal.array.injEq] at hv; rcases hv with ⟨rfl, hv⟩
          dsimp only [SymValCtx.plug] at hr'
          by_cases hlt1 : pre.length < pre_c.length
          · have heq := cb_list_append_set_lt pre post pre_c e (C_c.plug v_old) (C_c.plug v_new) post_c hv hlt1
            rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, ↓reduceIte]; exact ResolvePlace.indexArray ih' hr' (by simpa [List.length_set] using hidx)
          · by_cases hlt2 : pre_c.length < pre.length
            · have heq := cb_list_append_set_gt pre post pre_c e (C_c.plug v_old) (C_c.plug v_new) post_c hv hlt2
              rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte]; exact ResolvePlace.indexArray ih' hr' (by simpa [List.length_set] using hidx)
            · have hlen : pre_c.length = pre.length := by omega
              obtain ⟨rfl, _, rfl⟩ := cb_list_append_cons_eq_set hv hlen
              simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte, cs_ctxAdapt_hole]; exact ResolvePlace.indexArray ih' hr' hidx
        | _ => simp [SymValCtx.plug] at hv
    | @indexSlice p h elemTy idx fromEnd pre post e hp hread hidx ih =>
      have hns := hres_nshr hp
      rcases hread_adapt_res h (.slice elemTy (pre ++ e :: post)) hns rfl (fun _ _ h => by cases h) hread with
        ⟨hr', hk⟩ | ⟨Ct, hne_c, hv, hk, hr'⟩
      · rw [hk]; exact ResolvePlace.indexSlice ih hr' hidx
      · have ih' : ResolvePlace Ω' p h := by
          have hcomp := hk .hole; rw [cs_ctxAdapt_hole, SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih
        rw [hk]
        cases Ct with
        | hole => exact absurd rfl hne_c
        | slice et_c pre_c C_c post_c =>
          simp only [SymValCtx.plug, SymVal.slice.injEq] at hv; rcases hv with ⟨rfl, hv⟩
          dsimp only [SymValCtx.plug] at hr'
          by_cases hlt1 : pre.length < pre_c.length
          · have heq := cb_list_append_set_lt pre post pre_c e (C_c.plug v_old) (C_c.plug v_new) post_c hv hlt1
            rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, ↓reduceIte]; exact ResolvePlace.indexSlice ih' hr' (by simpa [List.length_set] using hidx)
          · by_cases hlt2 : pre_c.length < pre.length
            · have heq := cb_list_append_set_gt pre post pre_c e (C_c.plug v_old) (C_c.plug v_new) post_c hv hlt2
              rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte]; exact ResolvePlace.indexSlice ih' hr' (by simpa [List.length_set] using hidx)
            · have hlen : pre_c.length = pre.length := by omega
              obtain ⟨rfl, _, rfl⟩ := cb_list_append_cons_eq_set hv hlen
              simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte, cs_ctxAdapt_hole]; exact ResolvePlace.indexSlice ih' hr' hidx
        | _ => simp [SymValCtx.plug] at hv
    | @derefMut p h ℓ inner hp hread ih =>
      have hns := hres_nshr hp
      rcases hread_adapt_res h (.borrowMut ℓ inner) hns rfl (fun _ _ h => by cases h) hread with
        ⟨hr', hk⟩ | ⟨Ct, hne_c, hv, hk, hr'⟩
      · rw [hk]; exact ResolvePlace.derefMut ih hr'
      · have ih' : ResolvePlace Ω' p h := by
          have hcomp := hk .hole; rw [cs_ctxAdapt_hole, SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih
        rw [hk]; cases Ct with
        | hole => exact absurd rfl hne_c
        | borrowMut ℓ' _ => simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hv; rcases hv with ⟨rfl, _⟩; simp only [cbCtxAdapt, cs_ctxAdapt_hole]; exact ResolvePlace.derefMut ih' hr'
        | _ => simp [SymValCtx.plug] at hv
    | @derefBox p h inner hp hread ih =>
      have hns := hres_nshr hp
      rcases hread_adapt_res h (.box inner) hns rfl (fun _ _ h => by cases h) hread with
        ⟨hr', hk⟩ | ⟨Ct, hne_c, hv, hk, hr'⟩
      · rw [hk]; exact ResolvePlace.derefBox ih hr'
      · have ih' : ResolvePlace Ω' p h := by
          have hcomp := hk .hole; rw [cs_ctxAdapt_hole, SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih
        rw [hk]; cases Ct with
        | hole => exact absurd rfl hne_c
        | box _ => simp only [cbCtxAdapt, cs_ctxAdapt_hole]; exact ResolvePlace.derefBox ih' hr'
        | _ => simp [SymValCtx.plug] at hv
    | @derefBoxPtr p boxPlace h h_box innerTy inner hp hread hbox hreadBox ihp ihBox =>
      have hread' : (cbHoleAdapt v_new h_upd h).read? Ω' = some (.boxDerefPtr boxPlace innerTy) := by
        have hns_p := hres_nshr hp
        have hdisj_p : ∀ K : SymValCtx, True → v_old = K.plug (.boxDerefPtr boxPlace innerTy) → False :=
          fun K _ heq => cs_plug_boxDerefPtr_empty_contra boxPlace innerTy K v_old hold_bdp0 heq
        rcases cs_holeAdapt_read?_gen hlook hupd false h (.boxDerefPtr boxPlace innerTy) trivial hdisj_p hread with
          ⟨hr', _⟩ | ⟨Ct, _, hv, _, _⟩
        · exact hr'
        · exfalso; cases Ct <;> simp [SymValCtx.plug] at hv; exact hdisj_p .hole trivial hv.symm
      have hns_b := hres_nshr hbox
      rcases hread_adapt_res h_box (.box inner) hns_b rfl (fun _ _ h => by cases h) hreadBox with
        ⟨hr_b, hk_b⟩ | ⟨Ct, hne_c, hv_b, hk_b, hr_b⟩
      · rw [hk_b]; exact ResolvePlace.derefBoxPtr ihp hread' ihBox hr_b
      · have ihBox' : ResolvePlace Ω' boxPlace h_box := by
          have hcomp := hk_b .hole; rw [cs_ctxAdapt_hole, SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ihBox
        rw [hk_b]; cases Ct with
        | hole => exact absurd rfl hne_c
        | box _ => simp only [cbCtxAdapt, cs_ctxAdapt_hole]; exact ResolvePlace.derefBoxPtr ihp hread' ihBox' hr_b
        | _ => simp [SymValCtx.plug] at hv_b
  have hrev_read : ∀ (h_src : SymHole) (bp : SymPlace) (it : SymTy),
      h_src.read? Ω' = some (.boxDerefPtr bp it) →
      (cbHoleAdapt v_old h_upd h_src).read? Ω = some (.boxDerefPtr bp it) ∧
      (∀ C_r u_id, h_upd = .anonHole u_id C_r → ∀ C_s, h_src = .anonHole u_id C_s →
        C_r.plug v_new = C_s.plug (.boxDerefPtr bp it)) := by
    intro h_src bp it hr'
    have hdisj_new : ∀ K : SymValCtx, True → v_new = K.plug (.boxDerefPtr bp it) → False :=
      fun K _ heq => cs_plug_boxDerefPtr_empty_contra bp it K v_new hnew_bdp0 heq
    rcases cntWrite?_root_replace hlook hupd with
      ⟨x, _, hbx, hx, hroot, rfl⟩ | ⟨u, _, hbu, hu, hroot, rfl⟩
    · refine ⟨?_, fun _ _ hb => by rw [hb] at hbx; cases hbx⟩
      cases h_src with
      | anonHole _ _ => rw [hbx]; exact hr'
      | localHole y C_s =>
        rw [hbx]; by_cases hyx : y = x
        · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self, SymValCtx.extract?_eq_some_iff] at hr'
          simp only [cbHoleAdapt, ↓reduceIte, SymHole.read?, hx, SymValCtx.extract?_eq_some_iff]; rw [hroot]
          rcases cs_ctxAdapt_dichotomy_gen false v_new v_old h_upd.ctx C_s (.boxDerefPtr bp it) trivial hdisj_new hr' with
            ⟨h1, _⟩ | ⟨Ct, _, _, hv, _⟩
          · exact h1.symm
          · exfalso; cases Ct <;> simp [SymValCtx.plug] at hv; exact hdisj_new .hole trivial hv.symm
        · simp only [cbHoleAdapt, hyx, ↓reduceIte, SymHole.read?,
            SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr' ⊢; exact hr'
    · refine ⟨?_, fun C_r u_id hb C_s hs => ?_⟩
      · cases h_src with
        | localHole _ _ => rw [hbu]; exact hr'
        | anonHole w C_s =>
          rw [hbu]; by_cases hwu : w = u
          · subst hwu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr'
            simp only [cbHoleAdapt, ↓reduceIte, SymHole.read?, hu, SymValCtx.extract?_eq_some_iff]; rw [hroot]
            rcases cs_ctxAdapt_dichotomy_gen false v_new v_old h_upd.ctx C_s (.boxDerefPtr bp it) trivial hdisj_new hr' with
              ⟨h1, _⟩ | ⟨Ct, _, _, hv, _⟩
            · exact h1.symm
            · exfalso; cases Ct <;> simp [SymValCtx.plug] at hv; exact hdisj_new .hole trivial hv.symm
          · simp only [cbHoleAdapt, hwu, ↓reduceIte, SymHole.read?,
              SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hwu)] at hr' ⊢; exact hr'
      · rw [hb] at hbu; injection hbu with huu _; subst huu hs
        rw [hb] at hr'; simp only [SymHole.read?, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr'; exact hr'
  have hctx_llbc_adapt : ∀ {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal}
      {repl : LLBCVal → LLBCVal},
      CbReplShape (krate := env.krate) C τ v_llbc τ_sub v_sub repl →
      ∀ (C_r : SymValCtx) (v_tgt : SymVal) (w : LLBCVal),
        C.plug v_old = C_r.plug v_tgt → symValCtxLLBC? C_r v_llbc = some w →
        ((∀ inner, C_r.insideLoanShr = false → v_tgt = .box inner → ∀ u,
            ∃ w', symValCtxLLBC? (cbCtxAdapt v_new C C_r) (repl u) = some w' ∧
              ∀ p_heap iv, w = .box p_heap iv → ∃ iv', w' = .box p_heap iv') ∧
         (∀ bp it, v_tgt = .boxDerefPtr bp it → ∀ u,
            symValCtxLLBC? (cbCtxAdapt v_new C C_r) (repl u) = some w)) := by
    intro C τ v_llbc τ_sub v_sub repl hsh C_r v_tgt w heq hll
    have aux : ∀ {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal}
        {repl : LLBCVal → LLBCVal},
        CbReplShape (krate := env.krate) C τ v_llbc τ_sub v_sub repl →
        ∀ (C_r : SymValCtx) (v_tgt : SymVal) (w : LLBCVal),
          C.plug v_old = C_r.plug v_tgt → symValCtxLLBC? C_r v_llbc = some w →
          ((∀ inner, C_r.insideLoanShr = false → v_tgt = .box inner → ∀ u,
              ∃ w', symValCtxLLBC? (cbCtxAdapt v_new C C_r) (repl u) = some w' ∧
                ∀ p_heap iv, w = .box p_heap iv → ∃ iv', w' = .box p_heap iv') ∧
           (∀ bp it, v_tgt = .boxDerefPtr bp it → ∀ u,
              symValCtxLLBC? (cbCtxAdapt v_new C C_r) (repl u) = some w)) := by
      intro C τ v_llbc τ_sub v_sub repl hsh; induction hsh with
      | hole _ _ =>
        intro C_r v_tgt w heq _
        exact ⟨fun inner hns hv => absurd heq (hdisj_of_not_in_shr v_old hold_kind C_r _ (by rw [hv]; rfl) hns (fun _ _ h => by rw [hv] at h; cases h)),
          fun bp it hv => absurd (hv ▸ heq) (fun he => cs_plug_boxDerefPtr_empty_contra bp it C_r v_old hold_bdp0 he)⟩
      | pattern _ _ ih => exact ih
      | @tuple pre post C_i _ _ _ vs_pre v_mid vs_post _ _ repl_i _ _ hvs_pre _ _ ih =>
        intro C_r v_tgt w heq hll; cases C_r with
        | hole => simp only [SymValCtx.plug] at heq; refine ⟨fun _ _ hv => ?_, fun _ _ hv => ?_⟩ <;> (rw [hv] at heq; cases heq)
        | tuple pre_r C_r' post_r =>
          simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq; simp only [symValCtxLLBC?] at hll
          by_cases hne : pre_r.length = pre.length
          · obtain ⟨_, hmid, _⟩ := cb_list_append_cons_eq_set heq.symm hne.symm
            simp only [hne.trans hvs_pre.symm, cb_getElem?_append_cons_zero, Option.bind_some] at hll
            obtain ⟨hb, hd⟩ := ih C_r' v_tgt w hmid.symm hll
            exact ⟨fun inner hns hi u => by
              rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?, hne.trans hvs_pre.symm, cb_getElem?_append_cons_zero, Option.bind_some]
              simpa [cb_symValCtxLLBC?_adapt] using hb inner (by simpa [SymValCtx.insideLoanShr] using hns) hi u,
              fun bp it hb u => by
                rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?, hne.trans hvs_pre.symm, cb_getElem?_append_cons_zero, Option.bind_some]
                simpa [cb_symValCtxLLBC?_adapt] using hd bp it hb u⟩
          · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
            refine ⟨fun _ _ _ u => ⟨w, ?_, fun _ _ h => ⟨_, h⟩⟩, fun _ _ _ u => ?_⟩ <;>
              · rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?]; rw [cb_list_append_getElem?_eq_ne vs_pre vs_post v_mid (repl_i u) hne_vs]; exact hll
        | _ => simp [SymValCtx.plug] at heq
      | @struct _ _ _ _ _ pre post C_i _ _ _ vs_pre v_mid vs_post _ _ repl_i _ _ _ hvs_pre _ _ ih =>
        intro C_r v_tgt w heq hll; cases C_r with
        | hole => simp only [SymValCtx.plug] at heq; refine ⟨fun _ _ hv => ?_, fun _ _ hv => ?_⟩ <;> (rw [hv] at heq; cases heq)
        | tuple pre_r C_r' post_r =>
          simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq; simp only [symValCtxLLBC?] at hll
          by_cases hne : pre_r.length = pre.length
          · obtain ⟨_, hmid, _⟩ := cb_list_append_cons_eq_set heq.symm hne.symm
            simp only [hne.trans hvs_pre.symm, cb_getElem?_append_cons_zero, Option.bind_some] at hll
            obtain ⟨hb, hd⟩ := ih C_r' v_tgt w hmid.symm hll
            exact ⟨fun inner hns hi u => by
              rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?, hne.trans hvs_pre.symm, cb_getElem?_append_cons_zero, Option.bind_some]
              simpa [cb_symValCtxLLBC?_adapt] using hb inner (by simpa [SymValCtx.insideLoanShr] using hns) hi u,
              fun bp it hb u => by
                rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?, hne.trans hvs_pre.symm, cb_getElem?_append_cons_zero, Option.bind_some]
                simpa [cb_symValCtxLLBC?_adapt] using hd bp it hb u⟩
          · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
            refine ⟨fun _ _ _ u => ⟨w, ?_, fun _ _ h => ⟨_, h⟩⟩, fun _ _ _ u => ?_⟩ <;>
              · rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?]; rw [cb_list_append_getElem?_eq_ne vs_pre vs_post v_mid (repl_i u) hne_vs]; exact hll
        | _ => simp [SymValCtx.plug] at heq
      | @variant _ _ disc _ _ _ _ pre post C_i _ _ _ vs_pre v_mid vs_post _ _ repl_i _ _ _ hvs_pre _ _ ih =>
        intro C_r v_tgt w heq hll; cases C_r with
        | hole => simp only [SymValCtx.plug] at heq; refine ⟨fun _ _ hv => ?_, fun _ _ hv => ?_⟩ <;> (rw [hv] at heq; cases heq)
        | variant _ _ _ pre_r C_r' post_r =>
          simp only [SymValCtx.plug, SymVal.variant.injEq] at heq; rcases heq with ⟨_, _, rfl, heq'⟩
          simp only [symValCtxLLBC?, beq_self_eq_true, ↓reduceIte] at hll
          by_cases hne : pre_r.length = pre.length
          · obtain ⟨_, hmid, _⟩ := cb_list_append_cons_eq_set heq'.symm hne.symm
            simp only [hne.trans hvs_pre.symm, cb_getElem?_append_cons_zero, Option.bind_some] at hll
            obtain ⟨hb, hd⟩ := ih C_r' v_tgt w hmid.symm hll
            exact ⟨fun inner hns hi u => by
              rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?, beq_self_eq_true, ↓reduceIte, hne.trans hvs_pre.symm, cb_getElem?_append_cons_zero, Option.bind_some]
              simpa [cb_symValCtxLLBC?_adapt] using hb inner (by simpa [SymValCtx.insideLoanShr] using hns) hi u,
              fun bp it hb u => by
                rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?, beq_self_eq_true, ↓reduceIte, hne.trans hvs_pre.symm, cb_getElem?_append_cons_zero, Option.bind_some]
                simpa [cb_symValCtxLLBC?_adapt] using hd bp it hb u⟩
          · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
            refine ⟨fun _ _ _ u => ⟨w, ?_, fun _ _ h => ⟨_, h⟩⟩, fun _ _ _ u => ?_⟩ <;>
              · rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?, beq_self_eq_true, ↓reduceIte]; rw [cb_list_append_getElem?_eq_ne vs_pre vs_post v_mid (repl_i u) hne_vs]; exact hll
        | _ => simp [SymValCtx.plug] at heq
      | @array _ _ pre post C_i vs_pre v_mid vs_post _ _ repl_i hvs_pre _ _ ih =>
        intro C_r v_tgt w heq hll; cases C_r with
        | hole => simp only [SymValCtx.plug] at heq; refine ⟨fun _ _ hv => ?_, fun _ _ hv => ?_⟩ <;> (rw [hv] at heq; cases heq)
        | array _ pre_r C_r' post_r =>
          simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨_, heq'⟩
          simp only [symValCtxLLBC?] at hll
          by_cases hne : pre_r.length = pre.length
          · obtain ⟨_, hmid, _⟩ := cb_list_append_cons_eq_set heq'.symm hne.symm
            simp only [hne.trans hvs_pre.symm, cb_getElem?_append_cons_zero, Option.bind_some] at hll
            obtain ⟨hb, hd⟩ := ih C_r' v_tgt w hmid.symm hll
            exact ⟨fun inner hns hi u => by
              rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?, hne.trans hvs_pre.symm, cb_getElem?_append_cons_zero, Option.bind_some]
              simpa [cb_symValCtxLLBC?_adapt] using hb inner (by simpa [SymValCtx.insideLoanShr] using hns) hi u,
              fun bp it hb u => by
                rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?, hne.trans hvs_pre.symm, cb_getElem?_append_cons_zero, Option.bind_some]
                simpa [cb_symValCtxLLBC?_adapt] using hd bp it hb u⟩
          · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
            refine ⟨fun _ _ _ u => ⟨w, ?_, fun _ _ h => ⟨_, h⟩⟩, fun _ _ _ u => ?_⟩ <;>
              · rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?]; rw [cb_list_append_getElem?_eq_ne vs_pre vs_post v_mid (repl_i u) hne_vs]; exact hll
        | _ => simp [SymValCtx.plug] at heq
      | @slice _ _ pre post C_i vs_pre v_mid vs_post _ _ repl_i hvs_pre _ _ ih =>
        intro C_r v_tgt w heq hll; cases C_r with
        | hole => simp only [SymValCtx.plug] at heq; refine ⟨fun _ _ hv => ?_, fun _ _ hv => ?_⟩ <;> (rw [hv] at heq; cases heq)
        | slice _ pre_r C_r' post_r =>
          simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨_, heq'⟩
          simp only [symValCtxLLBC?] at hll
          by_cases hne : pre_r.length = pre.length
          · obtain ⟨_, hmid, _⟩ := cb_list_append_cons_eq_set heq'.symm hne.symm
            simp only [hne.trans hvs_pre.symm, cb_getElem?_append_cons_zero, Option.bind_some] at hll
            obtain ⟨hb, hd⟩ := ih C_r' v_tgt w hmid.symm hll
            exact ⟨fun inner hns hi u => by
              rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?, hne.trans hvs_pre.symm, cb_getElem?_append_cons_zero, Option.bind_some]
              simpa [cb_symValCtxLLBC?_adapt] using hb inner (by simpa [SymValCtx.insideLoanShr] using hns) hi u,
              fun bp it hb u => by
                rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?, hne.trans hvs_pre.symm, cb_getElem?_append_cons_zero, Option.bind_some]
                simpa [cb_symValCtxLLBC?_adapt] using hd bp it hb u⟩
          · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
            refine ⟨fun _ _ _ u => ⟨w, ?_, fun _ _ h => ⟨_, h⟩⟩, fun _ _ _ u => ?_⟩ <;>
              · rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?]; rw [cb_list_append_getElem?_eq_ne vs_pre vs_post v_mid (repl_i u) hne_vs]; exact hll
        | _ => simp [SymValCtx.plug] at heq
      | @sliceArray _ _ pre post C_i vs_pre v_mid vs_post _ _ repl_i hvs_pre _ _ ih =>
        intro C_r v_tgt w heq hll; cases C_r with
        | hole => simp only [SymValCtx.plug] at heq; refine ⟨fun _ _ hv => ?_, fun _ _ hv => ?_⟩ <;> (rw [hv] at heq; cases heq)
        | slice _ pre_r C_r' post_r => simp [symValCtxLLBC?] at hll
        | _ => simp [SymValCtx.plug] at heq
      | @box C_i _ p_heap inner_v _ _ repl_i _ ih =>
        intro C_r v_tgt w heq hll; cases C_r with
        | hole =>
          simp only [SymValCtx.plug] at heq
          refine ⟨fun inner _ hv => ?_, fun _ _ hv => by rw [hv] at heq; cases heq⟩
          simp only [symValCtxLLBC?, Option.some.injEq] at hll; subst hll
          exact fun u => ⟨.box p_heap (repl_i u), by rw [cs_ctxAdapt_hole]; rfl, fun _ _ h => by cases h; exact ⟨_, rfl⟩⟩
        | box C_r' =>
          simp only [SymValCtx.plug, SymVal.box.injEq] at heq; simp only [symValCtxLLBC?] at hll
          obtain ⟨hb, hd⟩ := ih C_r' v_tgt w heq hll
          exact ⟨fun inner hns hi u => by
            rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?]
            simpa only [cb_symValCtxLLBC?_adapt] using hb inner (by simpa [SymValCtx.insideLoanShr] using hns) hi u,
            fun bp it hb u => by
              rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?]
              simpa only [cb_symValCtxLLBC?_adapt] using hd bp it hb u⟩
        | _ => simp [SymValCtx.plug] at heq
      | @borrowMut _ _ C_i _ _ v_in _ _ repl_i _ ih =>
        intro C_r v_tgt w heq hll; cases C_r with
        | hole => simp only [SymValCtx.plug] at heq; refine ⟨fun _ _ hv => ?_, fun _ _ hv => ?_⟩ <;> (rw [hv] at heq; cases heq)
        | borrowMut _ C_r' =>
          simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq; rcases heq with ⟨_, heq'⟩; simp only [symValCtxLLBC?] at hll
          obtain ⟨hb, hd⟩ := ih C_r' v_tgt w heq' hll
          exact ⟨fun inner hns hi u => by
            rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?]
            simpa only [cb_symValCtxLLBC?_adapt] using hb inner (by simpa [SymValCtx.insideLoanShr] using hns) hi u,
            fun bp it hb u => by
              rw [cb_symValCtxLLBC?_adapt]; simp only [symValCtxLLBC?]
              simpa only [cb_symValCtxLLBC?_adapt] using hd bp it hb u⟩
        | _ => simp [SymValCtx.plug] at heq
    exact aux hsh C_r v_tgt w heq hll
  have h_alive_box : ∀ {bp hb inner},
      ResolvePlace Ω bp hb → hb.read? Ω = some (.box inner) →
      ∃ inner', ResolvePlace Ω' bp (cbHoleAdapt v_new h_upd hb) ∧
        (cbHoleAdapt v_new h_upd hb).read? Ω' = some (.box inner') := by
    intro bp hb inner hres hread
    have hns_hb := hres_nshr hres
    rcases hread_adapt_res hb (.box inner) hns_hb rfl (fun _ _ h => by cases h) hread with
      ⟨hr', _⟩ | ⟨Ct, hne_c, hv, ha, hr'⟩
    · exact ⟨inner, hres_adapt hres, hr'⟩
    · rw [ha]; cases Ct with
      | hole => exact absurd rfl hne_c
      | box _ => exact ⟨_, hres_adapt hres, hr'⟩
      | _ => simp [SymValCtx.plug] at hv
  have hbig_intro : ∀ {α : Type _} {P : IProp GF} [Persistent (PROP := IProp GF) P]
      {Φ : α → IProp GF} [∀ a, Persistent (PROP := IProp GF) (Φ a)] (l : List α),
      (∀ a ∈ l, P ⊢@{IProp GF} Φ a) → P ⊢@{IProp GF} ([∗list] a ∈ l, Φ a) := by
    intro α P _ Φ _ l h; induction l with
    | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons a l ih =>
      iintro #HP; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr; · { iapply (h a (.head _)); iexact HP }; · { iapply (ih fun b hb => h b (.tail _ hb)); iexact HP }
  unfold BoxDerefPtrCoherence
  iintro ⟨%halive, #Hlist⟩
  have halive' : Ω'.boxDerefPtrsAlive := fun bp hm =>
    let ⟨hb, inner, hres, hread⟩ := halive bp (hsub bp hm)
    let ⟨_, hres', hread'⟩ := h_alive_box hres hread
    ⟨cbHoleAdapt v_new h_upd hb, _, hres', hread'⟩
  isplitr; · ipureintro; exact halive'
  iapply (hbig_intro Ω'.allBoxDerefPtrPlaces fun bp hm' => ?_) $$ Hlist
  have hm := hsub bp hm'
  iintro #HL
  icases (BigSepL.bigSepL_mem (PROP := IProp GF) hm) $$ HL with #Hbp
  unfold BoxDerefPtrTargetCoh
  icases Hbp with ⟨%hb, %inner, %p_heap, %inner_v, %⟨hres, hread, hll_hb, hraw⟩, #Hbak⟩
  have hns_hb := hres_nshr hres
  obtain ⟨inner', hres', hread'⟩ := h_alive_box hres hread
  have hbak' : boxTargetBak env fr localPty? Ω hb ⊢@{IProp GF}
      boxTargetBak env fr localPty? Ω' (cbHoleAdapt v_new h_upd hb) := by
    have hloc := hres.isLocal
    cases hb with
    | anonHole _ _ => simp [SymHole.isLocal] at hloc
    | localHole y C_r =>
      cases h_upd with
      | anonHole _ _ => exact .rfl
      | localHole x C => by_cases hyx : y = x <;> simp [cbHoleAdapt, hyx, boxTargetBak] <;> exact .rfl
  have hraw_pres : ∀ h_src it, h_src.read? Ω' = some (.boxDerefPtr bp it) →
      holeLLBCVal? llbcLoc' llbcAnon' h_src = some (.rawPtr p_heap.ptr) := by
    intro h_src it hr_s
    obtain ⟨hr_old, h_an⟩ := hrev_read h_src bp it hr_s
    have hll_raw := hraw (cbHoleAdapt v_old h_upd h_src) it hr_old
    have hdisj_new : ∀ K : SymValCtx, True → v_new = K.plug (.boxDerefPtr bp it) → False :=
      fun K _ heq => cs_plug_boxDerefPtr_empty_contra bp it K v_new hnew_bdp0 heq
    rcases hll_spec with
      ⟨x, C, τ, τ_sub, v_sub, repl, u_val, rfl, hsh, rfl, rfl⟩ |
      ⟨u_id, C, τ, τ_sub, v_sub, repl, u_val, rfl, hsh, rfl, rfl⟩ |
      ⟨u_id, u_new, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · cases h_src with
      | anonHole _ _ => exact hll_raw
      | localHole y C_s =>
        by_cases hyx : y = x
        · subst hyx
          have heq_plug' : C.plug v_new = C_s.plug (.boxDerefPtr bp it) := by
            rcases cntWrite?_root_replace hlook hupd with ⟨_, _, hbx, _, _, rfl⟩ | ⟨_, _, hbu, _, _, _⟩
            · cases hbx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self, SymValCtx.extract?_eq_some_iff] at hr_s; exact hr_s
            · cases hbu
          have heq_plug : C.plug v_old = (cbCtxAdapt v_old C C_s).plug (.boxDerefPtr bp it) := by
            rcases cs_ctxAdapt_dichotomy_gen false v_new v_old C C_s (.boxDerefPtr bp it) trivial hdisj_new heq_plug' with
              ⟨h1, _⟩ | ⟨Ct, _, _, hv, _⟩
            · exact h1.symm
            · exfalso; cases Ct <;> simp [SymValCtx.plug] at hv; exact hdisj_new .hole trivial hv.symm
          simp only [cbHoleAdapt, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢
          have hll_src := (hctx_llbc_adapt hsh (cbCtxAdapt v_old C C_s) (.boxDerefPtr bp it) (.rawPtr p_heap.ptr) heq_plug hll_raw).2 bp it rfl u_val
          rw [cb_symValCtxLLBC?_adapt, cb_symValCtxLLBC?_adapt] at hll_src; exact hll_src
        · simp only [cbHoleAdapt, hyx, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢; exact hll_raw
    · cases h_src with
      | localHole _ _ => exact hll_raw
      | anonHole w C_s =>
        by_cases hwu : w = u_id
        · subst hwu
          have heq_plug' := h_an C w rfl C_s rfl
          have heq_plug : C.plug v_old = (cbCtxAdapt v_old C C_s).plug (.boxDerefPtr bp it) := by
            rcases cs_ctxAdapt_dichotomy_gen false v_new v_old C C_s (.boxDerefPtr bp it) trivial hdisj_new heq_plug' with
              ⟨h1, _⟩ | ⟨Ct, _, _, hv, _⟩
            · exact h1.symm
            · exfalso; cases Ct <;> simp [SymValCtx.plug] at hv; exact hdisj_new .hole trivial hv.symm
          simp only [cbHoleAdapt, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢
          have hll_src := (hctx_llbc_adapt hsh (cbCtxAdapt v_old C C_s) (.boxDerefPtr bp it) (.rawPtr p_heap.ptr) heq_plug hll_raw).2 bp it rfl u_val
          rw [cb_symValCtxLLBC?_adapt, cb_symValCtxLLBC?_adapt] at hll_src; exact hll_src
        · simp only [cbHoleAdapt, hwu, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢; exact hll_raw
    · cases h_src with
      | localHole _ _ => exact hll_raw
      | anonHole w C_s =>
        by_cases hwu : w = u_id
        · subst hwu; exfalso; have heq_plug' := h_an .hole w rfl C_s rfl
          exact cs_plug_boxDerefPtr_empty_contra bp it C_s v_new hnew_bdp0 heq_plug'
        · simp only [cbHoleAdapt, hwu, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢; exact hll_raw
    · rwa [cs_holeLLBCVal?_adapt] at hll_raw
  have hll_hb_adapt : ∃ inner_v',
      holeLLBCVal? llbcLoc' llbcAnon' (cbHoleAdapt v_new h_upd hb) = some (.box p_heap inner_v') := by
    rcases hll_spec with
      ⟨x, C, τ, τ_sub, v_sub, repl, u_val, rfl, hsh, rfl, rfl⟩ |
      ⟨u_id, C, τ, τ_sub, v_sub, repl, u_val, rfl, hsh, rfl, rfl⟩ |
      ⟨u_id, u_new, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · cases hb with
      | anonHole _ _ => exact ⟨inner_v, hll_hb⟩
      | localHole y C_r =>
        by_cases hyx : y = x
        · subst hyx; rcases cntWrite?_root_replace hlook hupd with ⟨_, _, hbx, hx, hroot, _⟩ | ⟨_, _, hbu, _, _, _⟩
          · cases hbx; simp only [SymHole.read?, hx, SymValCtx.extract?_eq_some_iff] at hread
            rw [hroot] at hread
            simp only [cbHoleAdapt, ↓reduceIte, holeLLBCVal?] at hll_hb ⊢
            obtain ⟨w', hw', hiv⟩ := (hctx_llbc_adapt hsh C_r (.box inner) (.box p_heap inner_v) hread hll_hb).1
              inner (by exact hns_hb) rfl u_val
            obtain ⟨inner_v', rfl⟩ := hiv p_heap inner_v rfl
            exact ⟨inner_v', hw'⟩
          · cases hbu
        · simp only [cbHoleAdapt, hyx, ↓reduceIte, holeLLBCVal?] at hll_hb ⊢
          exact ⟨inner_v, hll_hb⟩
    · cases hb with
      | localHole _ _ => exact ⟨inner_v, hll_hb⟩
      | anonHole w C_r =>
        by_cases hwu : w = u_id
        · subst hwu; rcases cntWrite?_root_replace hlook hupd with ⟨_, _, hbx, _, _, _⟩ | ⟨_, _, hbu, hu, hroot, _⟩
          · cases hbx
          · cases hbu; simp only [SymHole.read?, hu, SymValCtx.extract?_eq_some_iff] at hread
            rw [hroot] at hread
            simp only [cbHoleAdapt, ↓reduceIte, holeLLBCVal?] at hll_hb ⊢
            obtain ⟨w', hw', hiv⟩ := (hctx_llbc_adapt hsh C_r (.box inner) (.box p_heap inner_v) hread hll_hb).1
              inner (by exact hns_hb) rfl u_val
            obtain ⟨inner_v', rfl⟩ := hiv p_heap inner_v rfl
            exact ⟨inner_v', hw'⟩
        · simp only [cbHoleAdapt, hwu, ↓reduceIte, holeLLBCVal?] at hll_hb ⊢; exact ⟨inner_v, hll_hb⟩
    · have hu_ne : ∀ C_s, hb ≠ .anonHole u_id C_s := fun C_s heq => by
        subst heq; simp only [SymHole.read?] at hlook hread
        cases hu : Ω.getAnon? u_id <;> rw [hu] at hlook hread
        · cases hlook
        · rw [SymValCtx.extract?_eq_some_iff] at hlook hread
          exact hdisj_of_not_in_shr v_old hold_kind C_s (.box inner) rfl
            (by exact hns_hb) (fun _ _ h => by cases h) (hlook.symm.trans hread)
      rw [cs_holeLLBCVal?_adapt, cb_holeLLBCVal?_anon_ne hu_ne]; exact ⟨inner_v, hll_hb⟩
    · rw [cs_holeLLBCVal?_adapt]; exact ⟨inner_v, hll_hb⟩
  obtain ⟨inner_v', hll_hb'⟩ := hll_hb_adapt
  iexists cbHoleAdapt v_new h_upd hb, inner', p_heap, inner_v'
  isplitr; · ipureintro; exact ⟨hres', hread', hll_hb', hraw_pres⟩
  · iapply hbak'; iexact Hbak

end GeneralHoleWriteConjuncts

end Aeneas.IrisWP
