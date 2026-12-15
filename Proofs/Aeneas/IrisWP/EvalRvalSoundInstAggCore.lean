/-
  Phase-2 Aggregate/Repeat Fractional Accounting & Pending-Slot Repack
  (`Aeneas.IrisWP.EvalRvalSoundInstAggCore`, Milestone `M58` Part 2 / Instantiation Bridge).

  Target module path: `Proofs.Aeneas.IrisWP.EvalRvalSoundInstAggCore`
  Provides:
  - `borShrFracMapOfList` & `borShrFracMapOfList_atIdx`
  - `ers_inst_pack_frac_sums`, `pushPendingAnons_anons_perm_pending`, `pushPendingAnons_getAnon?_eq_some_cases`
  - `ers_inst_pack_pending_bodyPending` (`pushPendingAnons Ω pendingVs → pushPendingAnon Ω v_agg`)
  - `ers_inst_repeat_transport_env_out` (`env_fin → env_out` transport for `#18`)
-/
import Proofs.Aeneas.IrisWP.EvalRvalSoundInstAggTypes

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks FnPtr TypePattern)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 2: `borShrFracMapOfList` & General Pending-Slot Repacking -/

section PendingSlotRepack

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

/-- Combine per-child `BorShrFracMap`s `Fs` at index prefix `[k]` (`F.atIdx k = Fs[k]`). -/
def borShrFracMapOfList (Fs : List BorShrFracMap) : BorShrFracMap :=
  ⟨fun p ℓ => match p with
    | [] => none
    | i :: rest => (Fs[i]?).bind (·.get? rest ℓ)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
@[simp] theorem borShrFracMapOfList_atIdx (Fs : List BorShrFracMap) (k : Nat) (hk : k < Fs.length) :
    (borShrFracMapOfList Fs).atIdx k = Fs[k] := by
  cases heq : Fs[k]
  apply congrArg BorShrFracMap.mk; funext p ℓ
  simp [BorShrFracMap.atIdx, borShrFracMapOfList, List.getElem?_eq_getElem hk, heq]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem valShrFracSumList_eq_sum_idx (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) :
    ∀ (k : Nat) (vs : List SymVal),
      valShrFracSumList ownsSnap L F ℓ_phys k vs =
        (((List.range vs.length).zip vs).map fun (i, w) =>
          valShrFracSum ownsSnap L (F.atIdx (k + i)) ℓ_phys w).sum
  | _, [] => by rw [valShrFracSumList.eq_def]; rfl
  | k, w :: vs => by
    rw [valShrFracSumList.eq_def]
    have ih := valShrFracSumList_eq_sum_idx ownsSnap L F ℓ_phys (k + 1) vs
    rw [ih, Nat.add_zero, List.length_cons, List.range_succ_eq_map, List.zip_cons_cons,
        List.map_cons, List.sum_cons, List.zip_map_left, List.map_map]
    congr 1; congr 1
    apply List.map_congr_left; intro ⟨i, u⟩ _; simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1 i]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem valResFracSumList_eq_sum_idx (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) :
    ∀ (k : Nat) (vs : List SymVal),
      valResFracSumList ownsSnap L F ℓ_phys k vs =
        (((List.range vs.length).zip vs).map fun (i, w) =>
          valResFracSum ownsSnap L (F.atIdx (k + i)) ℓ_phys w).sum
  | _, [] => by rw [valResFracSumList.eq_def]; rfl
  | k, w :: vs => by
    rw [valResFracSumList.eq_def]
    have ih := valResFracSumList_eq_sum_idx ownsSnap L F ℓ_phys (k + 1) vs
    rw [ih, Nat.add_zero, List.length_cons, List.range_succ_eq_map, List.zip_cons_cons,
        List.map_cons, List.sum_cons, List.zip_map_left, List.map_map]
    congr 1; congr 1
    apply List.map_congr_left; intro ⟨i, u⟩ _; simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1 i]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem valSymBShrFracSumList_eq_sum (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (vs : List SymVal),
      valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys vs =
        (vs.map fun w => valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys w).sum
  | [] => by rw [valSymBShrFracSumList.eq_def]; rfl
  | w :: vs => by
    rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList_eq_sum ownsSnap Γ_symB L ℓ_phys vs]
    rfl

private theorem OwnValLoanFracList_of_bigSepL
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) :
    ∀ (k : Nat) (vs : List SymVal) (τs : List SymTy) (v_llbc : List LLBCVal)
      (P_list : List (Nat → IProp GF)),
      P_list.length = vs.length → vs.length = τs.length → v_llbc.length = vs.length →
      (∀ i w τ_w v_w Pi, vs[i]? = some w → τs[i]? = some τ_w → v_llbc[i]? = some v_w → P_list[i]? = some Pi →
        Pi (k + i) ⊢@{IProp GF} OwnValLoanFrac sc.env L Γ Γ_symB S γt (F.atIdx (k + i)) w τ_w v_w) →
      ([∗list] i ↦ Pi ∈ P_list, Pi (k + i)) ⊢@{IProp GF}
        OwnValLoanFracList sc.env L Γ Γ_symB S γt F k vs τs v_llbc := by
  intro k vs
  induction vs generalizing k with
  | nil =>
    intro τs v_llbc P_list hP hτ hv _
    cases τs <;> cases v_llbc <;> cases P_list <;> simp at hP hτ hv
    iintro _; iapply (OwnValLoanFracList_nil_iff sc.env L Γ Γ_symB S γt F k).mpr; itrivial
  | cons w vs ih =>
    intro τs v_llbc P_list hP hτ hv hstep
    cases τs with | nil => simp at hτ | cons τ_w τs =>
    cases v_llbc with | nil => simp at hv | cons v_w v_llbc =>
    cases P_list with | nil => simp at hP | cons Pi P_list =>
    simp only [List.length_cons, Nat.succ.injEq] at hP hτ hv
    rw [BigSepL.bigSepL_cons.to_eq]
    iintro ⟨HP0, HPrest⟩
    iapply (OwnValLoanFracList_cons_iff sc.env L Γ Γ_symB S γt F k w vs τ_w τs v_w v_llbc).mpr
    isplitl [HP0]
    · iapply (hstep 0 w τ_w v_w Pi rfl rfl rfl rfl); simpa using HP0
    · have ih' := ih (k + 1) τs v_llbc P_list hP hτ hv (fun i w' τ' v' Pi' hw hτ' hv' hPi' => by
        have hs := hstep (i + 1) w' τ' v' Pi' (by simpa using hw) (by simpa using hτ')
          (by simpa using hv') (by simpa using hPi')
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using hs)
      iapply ih'
      iapply (BigSepL.bigSepL_mono (fun i Pi' hm => by
        change Pi' (k + (i + 1)) ⊢ Pi' (k + 1 + i)
        rw [Nat.add_assoc, Nat.add_comm 1 i]; exact .rfl))
      iexact HPrest

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem pushPendingAnons_anons_perm_pending :
    ∀ (Ω : SymState) (pendingVs : List SymVal),
      (pushPendingAnons Ω pendingVs).anons.toList.Perm
        (((pendingSlotIds Ω pendingVs).zip pendingVs) ++ Ω.anons.toList)
  | _, [] => by simp [pushPendingAnons_nil, pendingSlotIds_nil]
  | Ω, v :: vs => by
    have ih := pushPendingAnons_anons_perm_pending (pushPendingAnon Ω v) vs
    have hfr : Ω.getAnon? Ω.freshAnon = none := by
      have h := Ω.freshAnon_isFresh; simpa [SymState.AnonFresh, SymState.getAnon?] using h
    have hp1 : (pushPendingAnon Ω v).anons.toList.Perm ((Ω.freshAnon, v) :: Ω.anons.toList) :=
      osf_extTreeMap_insert_none_perm Ω.anons v hfr
    have hp2 : (((pendingSlotIds (pushPendingAnon Ω v) vs).zip vs) ++ (pushPendingAnon Ω v).anons.toList).Perm
        (((pendingSlotIds (pushPendingAnon Ω v) vs).zip vs) ++ ((Ω.freshAnon, v) :: Ω.anons.toList)) :=
      List.Perm.append_left _ hp1
    exact ih.trans (hp2.trans (by
      simp only [pendingSlotIds_cons, List.zip_cons_cons, List.cons_append]
      exact List.perm_middle))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem pushPendingAnons_getAnon?_eq_some_cases :
    ∀ (Ω : SymState) (vs : List SymVal) {u : LLBC.Unnamed} {w : SymVal},
      (pushPendingAnons Ω vs).getAnon? u = some w →
      Ω.getAnon? u = some w ∨ (Ω.getAnon? u = none ∧ w ∈ vs ∧ u ∈ pendingSlotIds Ω vs)
  | _, [], _, _, hu => Or.inl hu
  | Ω, v :: vs, u, w, hu => by
    rw [pushPendingAnons_cons] at hu
    rcases pushPendingAnons_getAnon?_eq_some_cases (pushPendingAnon Ω v) vs hu with h1 | ⟨hnone, hmem, hslot⟩
    · by_cases heq : u = Ω.freshAnon
      · subst heq
        simp only [pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at h1
        subst h1
        have hfr : Ω.getAnon? Ω.freshAnon = none := by
          have h := Ω.freshAnon_isFresh; simpa [SymState.AnonFresh, SymState.getAnon?] using h
        exact Or.inr ⟨hfr, .head _, by simp⟩
      · simp only [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ heq] at h1
        exact Or.inl h1
    · by_cases heq : u = Ω.freshAnon
      · subst heq; simp [pushPendingAnon, SymState.getAnon?_setAnon_self] at hnone
      · simp only [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ heq] at hnone
        exact Or.inr ⟨hnone, .tail _ hmem, by simp [hslot]⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_rat_sum_eq_zero_of_nonneg {α : Type} (f : α → Rat) :
    ∀ (xs : List α), (∀ x ∈ xs, 0 ≤ f x) → (xs.map f).sum = 0 → ∀ x ∈ xs, f x = 0
  | [], _, _, _, h => by cases h
  | x :: xs, hnn, hsum, y, hy => by
    simp only [List.map_cons, List.sum_cons] at hsum
    have h0 := hnn x (.head _)
    have htl : 0 ≤ (xs.map f).sum := by
      clear hsum hy
      induction xs with
      | nil => exact Rat.le_refl
      | cons z zs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Rat.add_nonneg (hnn z (.tail _ (.head _))) (ih (fun a ha => hnn a (by rcases ha with rfl | h' <;> simp_all)))
    have hx0 : f x = 0 := by linarith
    have htl0 : (xs.map f).sum = 0 := by linarith
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx0
    · exact ers_inst_rat_sum_eq_zero_of_nonneg f xs (fun a ha => hnn a (.tail _ ha)) htl0 y hy'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_rat_sum_zero_of_forall_zero {α : Type} (f : α → Rat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0
  | [], _ => rfl
  | x :: xs, hz => by
    simp only [List.map_cons, List.sum_cons, hz x (.head _),
      ers_inst_rat_sum_zero_of_forall_zero f xs (fun a ha => hz a (.tail _ ha)), Rat.add_zero]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_findSome?_eq_some_mem {α β : Type} {xs : List α} {f : α → Option β} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?_cons] at h
    cases hx : f x with
    | some y => simp only [hx, Option.some.injEq] at h; subst h; exact ⟨x, .head _, hx⟩
    | none => simp only [hx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_findSome?_eq_none_iff {α β : Type} {xs : List α} {f : α → Option β} :
    xs.findSome? f = none ↔ ∀ a ∈ xs, f a = none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.findSome?_cons, List.mem_cons]
    cases hx : f x with
    | some y => simp [hx]
    | none =>
      simp only [hx, ih]
      exact ⟨fun h a ha => ha.elim (fun hax => hax ▸ hx) (h a), fun h a ha => h a (.inr ha)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_list_findSome?_of_perm_unique {α β : Type} {xs ys : List α}
    (hp : xs.Perm ys) (f : α → Option β)
    (huniq : ∀ a b, a ∈ xs → b ∈ xs → (f a).isSome → (f b).isSome → f a = f b) :
    xs.findSome? f = ys.findSome? f := by
  cases hx : xs.findSome? f with
  | some b =>
    obtain ⟨a, ha, hfa⟩ := ers_inst_findSome?_eq_some_mem hx
    have ha_y := hp.mem_iff.mp ha
    cases hy : ys.findSome? f with
    | none =>
      have hn := ers_inst_findSome?_eq_none_iff.mp hy a ha_y
      rw [hn] at hfa; cases hfa
    | some b' =>
      obtain ⟨a', ha', hfa'⟩ := ers_inst_findSome?_eq_some_mem hy
      have ha'_x := hp.mem_iff.mpr ha'
      have heq := huniq a a' ha ha'_x (by simp [hfa]) (by simp [hfa'])
      rw [hfa, hfa', Option.some.injEq] at heq; rw [heq]
  | none =>
    symm; apply ers_inst_findSome?_eq_none_iff.mpr
    intro a ha; exact ers_inst_findSome?_eq_none_iff.mp hx a (hp.mem_iff.mpr ha)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_findLoanShrInVal?_none_of_not_containsLoanShr {ℓ : LLBC.Loan} {v : SymVal}
    (hnl : v.hasLoans = false) : findLoanShrInVal? ℓ v = none := by
  by_contra hne
  cases hc : findLoanShrInVal? ℓ v with
  | none => exact hne hc
  | some C =>
    obtain ⟨snap, hex⟩ := findLoanShrInVal?_sound ℓ v C hc
    have hc_shr : v.containsLoanShr ℓ = true := by
      rw [← hex]; exact SymVal.containsLoanShr_plug_self C (.loanShr ℓ snap)
    rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hc_shr)] at hnl; cases hnl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_findLoanShr?_pushPendingAnon_eq
    {Ω : SymState} {v : SymVal}
    (huniq : Ω.UniqueLoanDefs)
    (hnl : v.hasLoans = false) (ℓ : LLBC.Loan) :
    findLoanShr? (pushPendingAnon Ω v) ℓ = findLoanShr? Ω ℓ := by
  let u_new := Ω.freshAnon
  let Ω_p := pushPendingAnon Ω v
  have hfr_none : Ω.getAnon? u_new = none := by
    have hfr := Ω.freshAnon_isFresh; simpa [SymState.AnonFresh, SymState.getAnon?] using hfr
  have hperm_an : Ω_p.anons.toList.Perm ((u_new, v) :: Ω.anons.toList) :=
    osf_extTreeMap_insert_none_perm Ω.anons v hfr_none
  have huniq_an : ∀ a b : LLBC.Unnamed × SymVal, a ∈ Ω_p.anons.toList → b ∈ Ω_p.anons.toList →
      (match Ω_p.getAnon? a.1 with | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole a.1 C)) | none => none).isSome →
      (match Ω_p.getAnon? b.1 with | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole b.1 C)) | none => none).isSome →
      (match Ω_p.getAnon? a.1 with | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole a.1 C)) | none => none) =
      (match Ω_p.getAnon? b.1 with | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole b.1 C)) | none => none) := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ha hb h1 h2
    have hmem_of : ∀ {u₀ : LLBC.Unnamed},
        (match Ω_p.getAnon? u₀ with | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole u₀ C)) | none => none).isSome →
        u₀ ≠ u_new ∧ ∃ w₀ C₀, Ω.getAnon? u₀ = some w₀ ∧ C₀.extract? w₀ = some (.loanShr ℓ _) := by
      intro u₀ hs
      by_cases hu : u₀ = u_new
      · subst hu
        simp only [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self,
          ers_inst_findLoanShrInVal?_none_of_not_containsLoanShr hnl, Option.map_none] at hs
        cases hs
      · have hg : Ω_p.getAnon? u₀ = Ω.getAnon? u₀ := by
          simp [Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu]
        rw [hg] at hs
        cases ho : Ω.getAnon? u₀ with
        | none => rw [ho] at hs; cases hs
        | some w₀ =>
          rw [ho] at hs
          cases hf : findLoanShrInVal? ℓ w₀ with
          | none => simp [hf] at hs
          | some C₀ =>
            obtain ⟨sn₀, hex⟩ := findLoanShrInVal?_sound ℓ w₀ C₀ hf
            exact ⟨hu, w₀, C₀, ho, by rw [← hex]; exact SymValCtx.extract?_plug _ _⟩
    obtain ⟨_, w₁, C₁, hw1, hc1⟩ := hmem_of h1
    obtain ⟨_, w₂, C₂, hw2, hc2⟩ := hmem_of h2
    have heq_u : u₁ = u₂ := by
      by_contra hne12
      have hsub1 : w₁.containsLoanShr ℓ = true := by
        rw [(SymValCtx.extract?_eq_some_iff C₁ w₁ _).mp hc1]; exact SymVal.containsLoanShr_plug_self _ _
      have hsub2 : w₂.containsLoanShr ℓ = true := by
        rw [(SymValCtx.extract?_eq_some_iff C₂ w₂ _).mp hc2]; exact SymVal.containsLoanShr_plug_self _ _
      have hcnt1 : 1 ≤ (shrLoansInVal w₁).count ℓ :=
        Nat.succ_le_of_lt (List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ w₁).mp hsub1))
      have hcnt2 : 1 ≤ (shrLoansInVal w₂).count ℓ :=
        Nat.succ_le_of_lt (List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ w₂).mp hsub2))
      have hp_an := osf_extTreeMap_erase_cons_perm Ω.anons hw1
      have hw2' : (Ω.eraseAnon u₁).getAnon? u₂ = some w₂ := by
        simpa [SymState.eraseAnon, SymState.getAnon?, Std.ExtTreeMap.getElem?_erase,
          Std.LawfulEqCmp.compare_eq_iff_eq, hne12] using hw2
      have hm2 : (u₂, w₂) ∈ (Ω.anons.erase u₁).toList :=
        Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hw2'
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hm2
      have hcnt_an : 2 ≤ (Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ := by
        have hperm_flat : (Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2)).Perm
            (shrLoansInVal w₁ ++ (pre ++ (u₂, w₂) :: post).flatMap (fun p => shrLoansInVal p.2)) := by
          rw [← hsplit]; simpa using (hp_an.flatMap fun p => shrLoansInVal p.2)
        rw [hperm_flat.count_eq]
        simp only [List.count_append, List.flatMap_append, List.flatMap_cons, List.count_append]
        omega
      have hcnt_all : 2 ≤ Ω.allLoanDefs.count ℓ := by
        have hle : (Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ ≤ Ω.allLoanDefs.count ℓ := by
          simp [SymState.allLoanDefs, SymState.allShrLoans, List.count_append]; omega
        omega
      have hu_le := (List.nodup_iff_count_le_one.mp huniq) ℓ
      omega
    subst heq_u; rfl
  have han_eq : Ω_p.anons.toList.findSome? (fun p =>
      match Ω_p.getAnon? p.1 with
      | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole p.1 C))
      | none => none) =
      Ω.anons.toList.findSome? (fun p =>
      match Ω.getAnon? p.1 with
      | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole p.1 C))
      | none => none) := by
    rw [ers_inst_list_findSome?_of_perm_unique hperm_an _ huniq_an]
    simp only [List.findSome?_cons, Ω_p, pushPendingAnon, SymState.getAnon?_setAnon_self,
      ers_inst_findLoanShrInVal?_none_of_not_containsLoanShr hnl, Option.map_none]
    have hcongr : ∀ (xs : List (LLBC.Unnamed × SymVal)),
        (∀ p ∈ xs, p.1 ≠ u_new) →
        xs.findSome? (fun p =>
          match Ω_p.getAnon? p.1 with
          | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole p.1 C))
          | none => none) =
        xs.findSome? (fun p =>
          match Ω.getAnon? p.1 with
          | some v' => (findLoanShrInVal? ℓ v').map (fun C => SymReadTarget.symHole (.anonHole p.1 C))
          | none => none) := by
      intro xs hne; induction xs with
      | nil => rfl
      | cons x xs ih =>
        have hx := hne x (.head _)
        simp only [List.findSome?_cons, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hx,
          ih (fun p hp => hne p (.tail _ hp))]
    exact hcongr Ω.anons.toList fun p hp => by
      have hm := (Ω.getAnon?_eq_some_iff_mem_toList p.1 p.2).mpr hp
      intro heq; subst heq; rw [hfr_none] at hm; cases hm
  unfold findLoanShr?
  simp only [Ω_p, pushPendingAnon, SymState.setAnon_locals, SymState.setAnon_abs, SymState.getLocal?,
    SymState.findAbs?, SymState.getStaticLoan?] at *
  rw [han_eq]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_uniqueLoanDefs_pushPendingAnon_plain {Ω : SymState} {v : SymVal}
    (huniq : Ω.UniqueLoanDefs) (hnl : v.hasLoans = false) :
    (pushPendingAnon Ω v).UniqueLoanDefs := by
  have hfr : Ω.getAnon? Ω.freshAnon = none := by
    have h := Ω.freshAnon_isFresh; simpa [SymState.AnonFresh, SymState.getAnon?] using h
  have hperm := osf_extTreeMap_insert_none_perm Ω.anons v hfr
  have hm0 : mutLoansInVal v = [] := by
    cases hml : mutLoansInVal v with
    | nil => rfl
    | cons ℓ _ =>
      have hcon : v.containsLoan ℓ = true := SymVal.containsLoan_of_containsLoanMut
        ((mem_mutLoansInVal_iff ℓ v).mpr (by rw [hml]; exact .head _))
      rw [SymVal.hasLoans_of_containsLoan hcon] at hnl; cases hnl
  have hs0 : shrLoansInVal v = [] := by
    cases hsl : shrLoansInVal v with
    | nil => rfl
    | cons ℓ _ =>
      have hcon : v.containsLoan ℓ = true := SymVal.containsLoan_of_containsLoanShr
        ((mem_shrLoansInVal_iff ℓ v).mpr (by rw [hsl]; exact .head _))
      rw [SymVal.hasLoans_of_containsLoan hcon] at hnl; cases hnl
  have hmut_p : (pushPendingAnon Ω v).allMutLoans.Perm Ω.allMutLoans := by
    simp only [SymState.allMutLoans, pushPendingAnon, SymState.setAnon_locals, SymState.setAnon_abs]
    refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
    have := hperm.flatMap fun p => mutLoansInVal p.2
    simpa [hm0] using this
  have hshr_p : (pushPendingAnon Ω v).allShrLoans.Perm Ω.allShrLoans := by
    simp only [SymState.allShrLoans, pushPendingAnon, SymState.setAnon_locals, SymState.setAnon_abs, SymState.setAnon]
    refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
    have := hperm.flatMap fun p => shrLoansInVal p.2
    simpa [hs0] using this
  exact ((hmut_p.append hshr_p).nodup_iff).mpr huniq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_uniqueLoanDefs_of_pushPendingAnon_plain {Ω : SymState} {v : SymVal}
    (huniq : (pushPendingAnon Ω v).UniqueLoanDefs) (hnl : v.hasLoans = false) :
    Ω.UniqueLoanDefs := by
  have hfr : Ω.getAnon? Ω.freshAnon = none := by
    have h := Ω.freshAnon_isFresh; simpa [SymState.AnonFresh, SymState.getAnon?] using h
  have hperm := osf_extTreeMap_insert_none_perm Ω.anons v hfr
  have hm0 : mutLoansInVal v = [] := by
    cases hml : mutLoansInVal v with
    | nil => rfl
    | cons ℓ _ =>
      have hcon : v.containsLoan ℓ = true := SymVal.containsLoan_of_containsLoanMut
        ((mem_mutLoansInVal_iff ℓ v).mpr (by rw [hml]; exact .head _))
      rw [SymVal.hasLoans_of_containsLoan hcon] at hnl; cases hnl
  have hs0 : shrLoansInVal v = [] := by
    cases hsl : shrLoansInVal v with
    | nil => rfl
    | cons ℓ _ =>
      have hcon : v.containsLoan ℓ = true := SymVal.containsLoan_of_containsLoanShr
        ((mem_shrLoansInVal_iff ℓ v).mpr (by rw [hsl]; exact .head _))
      rw [SymVal.hasLoans_of_containsLoan hcon] at hnl; cases hnl
  have hmut_p : (pushPendingAnon Ω v).allMutLoans.Perm Ω.allMutLoans := by
    simp only [SymState.allMutLoans, pushPendingAnon, SymState.setAnon_locals, SymState.setAnon_abs]
    refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
    have := hperm.flatMap fun p => mutLoansInVal p.2
    simpa [hm0] using this
  have hshr_p : (pushPendingAnon Ω v).allShrLoans.Perm Ω.allShrLoans := by
    simp only [SymState.allShrLoans, pushPendingAnon, SymState.setAnon_locals, SymState.setAnon_abs, SymState.setAnon]
    refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
    have := hperm.flatMap fun p => shrLoansInVal p.2
    simpa [hs0] using this
  exact ((hmut_p.append hshr_p).nodup_iff).mp huniq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_findLoanShr?_pushPendingAnons_eq :
    ∀ (Ω : SymState) (ws : List SymVal) (ℓ : LLBC.Loan),
      Ω.UniqueLoanDefs → (∀ w ∈ ws, w.hasLoans = false) →
      findLoanShr? (pushPendingAnons Ω ws) ℓ = findLoanShr? Ω ℓ
  | _, [], _, _, _ => rfl
  | Ω, w :: ws, ℓ, hu, hnl => by
    rw [pushPendingAnons_cons]
    have hnl_w := hnl w (.head _)
    have hu' := ers_inst_uniqueLoanDefs_pushPendingAnon_plain hu hnl_w
    rw [ers_inst_findLoanShr?_pushPendingAnons_eq (pushPendingAnon Ω w) ws ℓ hu' (fun a ha => hnl a (.tail _ ha)),
        ers_inst_findLoanShr?_pushPendingAnon_eq hu hnl_w ℓ]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_resolvePlace_localHole {Ω : SymState} {bp : SymPlace} {hb : SymHole}
    (hres : ResolvePlace Ω bp hb) : ∃ x C, hb = .localHole x C := by
  induction hres with
  | loc _ => exact ⟨_, .hole, rfl⟩
  | fieldTuple _ _ _ ih | fieldVariant _ _ _ ih | indexArray _ _ _ ih | indexSlice _ _ _ ih
  | derefMut _ _ ih | derefBox _ _ ih =>
    rcases ih with ⟨x, C, rfl⟩; exact ⟨x, _, rfl⟩
  | derefBoxPtr _ _ _ _ _ ihb =>
    rcases ihb with ⟨x, C, rfl⟩; exact ⟨x, _, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_resolvePlace_congr_locals {Ω₁ Ω₂ : SymState}
    (hloc : Ω₂.locals = Ω₁.locals) {bp : SymPlace} {hb : SymHole}
    (hres : ResolvePlace Ω₁ bp hb) : ResolvePlace Ω₂ bp hb := by
  have hread_loc : ∀ {h : SymHole} {v : SymVal}, (∃ x C, h = .localHole x C) →
      h.read? Ω₁ = some v → h.read? Ω₂ = some v := fun ⟨x, C, heq⟩ hr => by
    subst heq; simpa [SymHole.read?, SymState.getLocal?, hloc] using hr
  induction hres with
  | loc hl => exact .loc (by simpa [SymState.getLocal?, hloc] using hl)
  | fieldTuple hp hr hf ih => exact .fieldTuple ih (hread_loc (ers_inst_resolvePlace_localHole hp) hr) hf
  | fieldVariant hp hr hf ih => exact .fieldVariant ih (hread_loc (ers_inst_resolvePlace_localHole hp) hr) hf
  | indexArray hp hr hi ih => exact .indexArray ih (hread_loc (ers_inst_resolvePlace_localHole hp) hr) hi
  | indexSlice hp hr hi ih => exact .indexSlice ih (hread_loc (ers_inst_resolvePlace_localHole hp) hr) hi
  | derefMut hp hr ih => exact .derefMut ih (hread_loc (ers_inst_resolvePlace_localHole hp) hr)
  | derefBox hp hr ih => exact .derefBox ih (hread_loc (ers_inst_resolvePlace_localHole hp) hr)
  | derefBoxPtr hp hr hb hrb ihp ihb =>
    exact .derefBoxPtr ihp (hread_loc (ers_inst_resolvePlace_localHole hp) hr)
      ihb (hread_loc (ers_inst_resolvePlace_localHole hb) hrb)

theorem ers_inst_pack_pending_bodyPending
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω : SymState} {pendingVs : List SymVal}
    {v_agg : SymVal} {τ_agg : SymTy} {t_agg : TyApp} {v_llbc : LLBCVal}
    (F_agg : BorShrFracMap) {env : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt (pushPendingAnons Ω pendingVs) env)
    (extHook : CharonExtPinHook T GF sc)
    (hstab : CharonExtPinExprStable sc extHook)
    (hall_nl : ∀ w ∈ pendingVs, w.hasLoans = false)
    (hv_nl : v_agg.hasLoans = false)
    (hwf_next : StateWF krate sc.opaqueAdts sc.ext (pushPendingAnon Ω v_agg))
    (hsb_mem : ∀ σ, v_agg.containsSymB σ = true ↔ ∃ w ∈ pendingVs, w.containsSymB σ = true)
    (hsym_all : ∀ s, v_agg.containsSym s = true → ∃ w ∈ pendingVs, w.containsSym s = true)
    (hsbTy_mem : ∀ σ τ₀, SymValContainsSymBTy σ τ₀ v_agg → ∃ w ∈ pendingVs, SymValContainsSymBTy σ τ₀ w)
    (hsymTy_mem : ∀ σ τ₀, SymValContainsSymTy σ τ₀ v_agg → ∃ w ∈ pendingVs, SymValContainsSymTy σ τ₀ w)
    (hshTy_mem : ∀ ℓ ty_b, symValContainsBorrowShrTy ℓ ty_b v_agg → ∃ w ∈ pendingVs, symValContainsBorrowShrTy ℓ ty_b w)
    (hresTy_mem : ∀ ℓ ty_b, symValContainsBorrowResTy ℓ ty_b v_agg → ∃ w ∈ pendingVs, symValContainsBorrowResTy ℓ ty_b w)
    (hsh_mem : ∀ ℓ, v_agg.containsBorrowShr ℓ = true ↔ ∃ w ∈ pendingVs, w.containsBorrowShr ℓ = true)
    (hres_mem : ∀ ℓ, v_agg.containsBorrowRes ℓ = true ↔ ∃ w ∈ pendingVs, w.containsBorrowRes ℓ = true)
    (hmut_mem : ∀ ℓ, v_agg.containsBorrowMut ℓ = true ↔ ∃ w ∈ pendingVs, w.containsBorrowMut ℓ = true)
    (hbp_sub : ∀ bp, bp ∈ boxDerefPtrPlacesInVal v_agg → ∃ w ∈ pendingVs, bp ∈ boxDerefPtrPlacesInVal w)
    (hllbc_bdp : ∀ (C : SymValCtx) (bp : SymPlace) (it : SymTy),
      C.extract? v_agg = some (.boxDerefPtr bp it) →
      ∃ (u_k : LLBC.Unnamed) (C_k : SymValCtx),
        (SymHole.anonHole u_k C_k).read? (pushPendingAnons Ω pendingVs) = some (.boxDerefPtr bp it) ∧
        symValCtxLLBC? C v_llbc = symValCtxLLBC? C_k (wit.llbcAnon u_k))
    (hsum_phys : ∀ owns L ℓ_p,
      valShrFracSum owns L F_agg ℓ_p v_agg + valSymBShrFracSum owns wit.Γ_symB L ℓ_p v_agg =
        (((pendingSlotIds Ω pendingVs).zip pendingVs).map fun (u, w) =>
          valShrFracSum owns L (wit.F_anon u) ℓ_p w + valSymBShrFracSum owns wit.Γ_symB L ℓ_p w).sum)
    (hsum_sym : ∀ owns ℓ_r,
      valShrFracSum owns id F_agg ℓ_r v_agg + valSymBShrFracSum owns wit.Γ_symB id ℓ_r v_agg =
        (((pendingSlotIds Ω pendingVs).zip pendingVs).map fun (u, w) =>
          valShrFracSum owns id (wit.F_anon u) ℓ_r w + valSymBShrFracSum owns wit.Γ_symB id ℓ_r w).sum)
    (hsum_res : ∀ owns ℓ_v,
      valResFracSum owns id F_agg ℓ_v v_agg =
        (((pendingSlotIds Ω pendingVs).zip pendingVs).map fun (u, w) =>
          valResFracSum owns id (wit.F_anon u) ℓ_v w).sum)
    (hsum_sb : ∀ owns L ℓ_p,
      valSymBShrFracSum owns wit.Γ_symB L ℓ_p v_agg =
        (pendingVs.map fun w => valSymBShrFracSum owns wit.Γ_symB L ℓ_p w).sum) :
    CharonStateInterpBodyPending sc γt γf fr Ω pendingVs env wit extHook ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt (pushPendingAnon Ω v_agg) env,
        ⌜let u_new := Ω.freshAnon
          wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧
          wit'.vals_symB = wit.vals_symB ∧ wit'.S = wit.S ∧
          wit'.anonTy? u_new = some τ_agg ∧ wit'.anonApp? u_new = some t_agg ∧
          wit'.llbcAnon u_new = v_llbc ∧ wit'.F_anon u_new = F_agg ∧
          (∀ u, u ≠ u_new →
            wit'.anonTy? u = wit.anonTy? u ∧ wit'.anonApp? u = wit.anonApp? u ∧
            wit'.llbcAnon u = wit.llbcAnon u ∧ wit'.F_anon u = wit.F_anon u)⌝ ∗
        CharonStateInterpBodyPending sc γt γf fr Ω [v_agg] env wit' extHook := by
  let u_new := Ω.freshAnon
  let Ω_p0 := pushPendingAnons Ω pendingVs
  let Ω_p1 := pushPendingAnon Ω v_agg
  let anonTy'? := fun w => if w = u_new then some τ_agg else wit.anonTy? w
  let anonApp'? := fun w => if w = u_new then some t_agg else wit.anonApp? w
  let llbcAnon' := fun w => if w = u_new then v_llbc else wit.llbcAnon w
  let F_anon' := fun w => if w = u_new then F_agg else wit.F_anon w
  have hfr_none : Ω.getAnon? u_new = none := by
    have hfr := Ω.freshAnon_isFresh; simpa [SymState.AnonFresh, SymState.getAnon?] using hfr
  have hne_u : ∀ u w, Ω.getAnon? u = some w → u ≠ u_new := fun u w hu heq => by
    subst heq; rw [hfr_none] at hu; cases hu
  have hperm_p0 : Ω_p0.anons.toList.Perm (((pendingSlotIds Ω pendingVs).zip pendingVs) ++ Ω.anons.toList) :=
    pushPendingAnons_anons_perm_pending Ω pendingVs
  have hperm_p1 : Ω_p1.anons.toList.Perm ((u_new, v_agg) :: Ω.anons.toList) :=
    osf_extTreeMap_insert_none_perm Ω.anons v_agg hfr_none
  have hloc_01 : Ω_p1.locals = Ω_p0.locals := by simp [Ω_p1, Ω_p0, pushPendingAnon, pushPendingAnons_locals]
  have habs_01 : Ω_p1.abs = Ω_p0.abs := by simp [Ω_p1, Ω_p0, pushPendingAnon, pushPendingAnons_abs]
  have hstat_01 : ∀ ℓ, Ω_p1.getStaticLoan? ℓ = Ω_p0.getStaticLoan? ℓ := fun ℓ => by
    simp [Ω_p1, Ω_p0, pushPendingAnon, SymState.getStaticLoan?, pushPendingAnons_staticLoans]
  have hhost_eq : ∀ ℓ_r, SymHoleHostedLoanShr Ω_p1 ℓ_r ↔ SymHoleHostedLoanShr Ω_p0 ℓ_r := by
    intro ℓ_r; constructor
    · rintro ⟨h, hr⟩
      cases h with
      | localHole x C => exact ⟨.localHole x C, by simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr⟩
      | anonHole u C =>
        by_cases hu : u = u_new
        · subst hu; simp only [SymHole.read?, Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr
          have hcon := (SymValCtx.extract?_eq_some_iff C v_agg (.loanShr ℓ_r _)).mp hr ▸
            SymVal.containsLoanShr_plug_self C (.loanShr ℓ_r _)
          rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hcon)] at hv_nl; cases hv_nl
        · have hr0 : (SymHole.anonHole u C).read? Ω = some (.loanShr ℓ_r _) := by
            simpa [SymHole.read?, Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu] using hr
          simp only [SymHole.read?] at hr0
          cases hu₀ : Ω.getAnon? u with
          | none => simp [hu₀] at hr0
          | some w₀ =>
            exact ⟨.anonHole u C, by
              simpa [SymHole.read?, Ω_p0, pushPendingAnons_getAnon?_of_isSome Ω pendingVs hu₀, hu₀] using hr0⟩
    · rintro ⟨h, hr⟩
      cases h with
      | localHole x C => exact ⟨.localHole x C, by simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr⟩
      | anonHole u C =>
        simp only [SymHole.read?] at hr
        cases hu₀ : Ω_p0.getAnon? u with
        | none => simp [hu₀] at hr
        | some w₀ =>
          rcases pushPendingAnons_getAnon?_eq_some_cases Ω pendingVs hu₀ with hbase | ⟨_, hw_mem, _⟩
          · exact ⟨.anonHole u C, by
              simpa [SymHole.read?, Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u w₀ hbase), hbase] using hr⟩
          · have hcon := (SymValCtx.extract?_eq_some_iff C w₀ (.loanShr ℓ_r _)).mp hr ▸
              SymVal.containsLoanShr_plug_self C (.loanShr ℓ_r _)
            have hnl_w := hall_nl w₀ hw_mem
            rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hcon)] at hnl_w; cases hnl_w
  have hmut_eq : ∀ ℓ_r, SymHoleHostedLoanMut Ω_p1 ℓ_r ↔ SymHoleHostedLoanMut Ω_p0 ℓ_r := by
    intro ℓ_r; constructor
    · rintro ⟨h, t_m, hr⟩
      cases h with
      | localHole x C => exact ⟨.localHole x C, t_m, by simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr⟩
      | anonHole u C =>
        by_cases hu : u = u_new
        · subst hu; simp only [SymHole.read?, Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr
          have hcon := (SymValCtx.extract?_eq_some_iff C v_agg (.loanMut ℓ_r t_m)).mp hr ▸
            SymVal.containsLoanMut_plug_self C (.loanMut ℓ_r t_m)
          rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanMut hcon)] at hv_nl; cases hv_nl
        · have hr0 : (SymHole.anonHole u C).read? Ω = some (.loanMut ℓ_r t_m) := by
            simpa [SymHole.read?, Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu] using hr
          simp only [SymHole.read?] at hr0
          cases hu₀ : Ω.getAnon? u with
          | none => simp [hu₀] at hr0
          | some w₀ =>
            exact ⟨.anonHole u C, t_m, by
              simpa [SymHole.read?, Ω_p0, pushPendingAnons_getAnon?_of_isSome Ω pendingVs hu₀, hu₀] using hr0⟩
    · rintro ⟨h, t_m, hr⟩
      cases h with
      | localHole x C => exact ⟨.localHole x C, t_m, by simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr⟩
      | anonHole u C =>
        simp only [SymHole.read?] at hr
        cases hu₀ : Ω_p0.getAnon? u with
        | none => simp [hu₀] at hr
        | some w₀ =>
          rcases pushPendingAnons_getAnon?_eq_some_cases Ω pendingVs hu₀ with hbase | ⟨_, hw_mem, _⟩
          · exact ⟨.anonHole u C, t_m, by
              simpa [SymHole.read?, Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u w₀ hbase), hbase] using hr⟩
          · have hcon := (SymValCtx.extract?_eq_some_iff C w₀ (.loanMut ℓ_r t_m)).mp hr ▸
              SymVal.containsLoanMut_plug_self C (.loanMut ℓ_r t_m)
            have hnl_w := hall_nl w₀ hw_mem
            rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanMut hcon)] at hnl_w; cases hnl_w
  have hsum_phys_eq : ∀ ℓ_p,
      stateShrFracSumPhys wit.S.ownsSnapFn krate Ω_p1 wit.Γ_symB wit.L wit.F_loc F_anon' wit.F_abs ℓ_p wit.complSyms =
      stateShrFracSumPhys wit.S.ownsSnapFn krate Ω_p0 wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := by
    intro ℓ_p
    have hp0 := (hperm_p0.map fun (u, v) =>
        valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_anon u) ℓ_p v +
          valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v).sum_eq
    have hp1 := (hperm_p1.map fun (u, v) =>
        valShrFracSum wit.S.ownsSnapFn wit.L (F_anon' u) ℓ_p v +
          valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v).sum_eq
    have hbase_eq : (Ω.anons.toList.map fun (u, v) =>
          valShrFracSum wit.S.ownsSnapFn wit.L (F_anon' u) ℓ_p v +
            valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v) =
        (Ω.anons.toList.map fun (u, v) =>
          valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_anon u) ℓ_p v +
            valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v) := by
      apply List.map_congr_left; intro ⟨u, w⟩ hu
      have hne := hne_u u w ((Ω.getAnon?_eq_some_iff_mem_toList u w).mpr hu)
      simp [F_anon', hne]
    rw [List.map_append, List.sum_append] at hp0
    rw [List.map_cons, List.sum_cons] at hp1
    have heq_m := (hsum_phys wit.S.ownsSnapFn wit.L ℓ_p).symm
    unfold stateShrFracSumPhys
    rw [hloc_01, habs_01, hp0, hp1, hbase_eq]
    have hsp0 : (List.map (fun x : LLBC.Unnamed × SymVal =>
          valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_anon x.1) ℓ_p x.2 +
            valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p x.2)
          ((pendingSlotIds Ω pendingVs).zip pendingVs)).sum =
        valShrFracSum wit.S.ownsSnapFn wit.L F_agg ℓ_p v_agg +
          valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v_agg := heq_m.symm
    simp only [F_anon', ↓reduceIte]
    linarith
  have hsum_sym_eq : ∀ ℓ_r,
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) krate Ω_p1 wit.Γ_symB wit.F_loc F_anon' wit.F_abs ℓ_r wit.complSyms =
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) krate Ω_p0 wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms := by
    intro ℓ_r
    have hp0 := (hperm_p0.map fun (u, v) =>
        valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_anon u) ℓ_r v +
          valSymBShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id ℓ_r v).sum_eq
    have hp1 := (hperm_p1.map fun (u, v) =>
        valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (F_anon' u) ℓ_r v +
          valSymBShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id ℓ_r v).sum_eq
    have hbase_eq : (Ω.anons.toList.map fun (u, v) =>
          valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (F_anon' u) ℓ_r v +
            valSymBShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id ℓ_r v) =
        (Ω.anons.toList.map fun (u, v) =>
          valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_anon u) ℓ_r v +
            valSymBShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id ℓ_r v) := by
      apply List.map_congr_left; intro ⟨u, w⟩ hu
      have hne := hne_u u w ((Ω.getAnon?_eq_some_iff_mem_toList u w).mpr hu)
      simp [F_anon', hne]
    rw [List.map_append, List.sum_append] at hp0
    rw [List.map_cons, List.sum_cons] at hp1
    have heq_m := (hsum_sym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) ℓ_r).symm
    unfold stateShrFracSumSym stateShrFracSumPhys
    rw [hloc_01, habs_01, hp0, hp1, hbase_eq]
    have hsp0 : (List.map (fun x : LLBC.Unnamed × SymVal =>
          valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_anon x.1) ℓ_r x.2 +
            valSymBShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id ℓ_r x.2)
          ((pendingSlotIds Ω pendingVs).zip pendingVs)).sum =
        valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id F_agg ℓ_r v_agg +
          valSymBShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id ℓ_r v_agg := heq_m.symm
    simp only [F_anon', ↓reduceIte]
    linarith
  have hres0 : ∀ ℓ_v,
      stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω_p1 id wit.F_loc F_anon' wit.F_abs ℓ_v =
      stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω_p0 id wit.F_loc wit.F_anon wit.F_abs ℓ_v := by
    intro ℓ_v
    have hp0 := (hperm_p0.map fun (u, v) =>
        valResFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_anon u) ℓ_v v).sum_eq
    have hp1 := (hperm_p1.map fun (u, v) =>
        valResFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (F_anon' u) ℓ_v v).sum_eq
    have hbase_eq : (Ω.anons.toList.map fun (u, v) =>
          valResFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (F_anon' u) ℓ_v v) =
        (Ω.anons.toList.map fun (u, v) =>
          valResFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_anon u) ℓ_v v) := by
      apply List.map_congr_left; intro ⟨u, w⟩ hu
      have hne := hne_u u w ((Ω.getAnon?_eq_some_iff_mem_toList u w).mpr hu)
      simp [F_anon', hne]
    rw [List.map_append, List.sum_append] at hp0
    rw [List.map_cons, List.sum_cons] at hp1
    have heq_m := (hsum_res (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) ℓ_v).symm
    unfold stateResOnlyFracSum
    rw [hloc_01, habs_01, hp0, hp1, hbase_eq]
    have hsp0 : (List.map (fun x : LLBC.Unnamed × SymVal =>
          valResFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_anon x.1) ℓ_v x.2)
          ((pendingSlotIds Ω pendingVs).zip pendingVs)).sum =
        valResFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id F_agg ℓ_v v_agg := heq_m.symm
    simp only [F_anon', ↓reduceIte]
    linarith
  have hsh_eq : ∀ ℓ_r ℓ_p,
      RootShrShadowed krate wit.S.ownsSnapFn Ω_p1 wit.Γ_symB wit.L wit.F_loc F_anon' wit.F_abs ℓ_r ℓ_p wit.complSyms ↔
      RootShrShadowed krate wit.S.ownsSnapFn Ω_p0 wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms := by
    intro ℓ_r ℓ_p
    have hsb_b : SymStateContainsBorrowShr Ω_p1 ℓ_r ↔ SymStateContainsBorrowShr Ω_p0 ℓ_r := by
      constructor
      · rintro (⟨x, w, hx, hc⟩ | ⟨u, w, hu, hc⟩ | ⟨A, hA, hAc⟩)
        · exact Or.inl ⟨x, w, by rwa [← hloc_01], hc⟩
        · by_cases hu_eq : u = u_new
          · subst hu_eq; simp [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
            obtain ⟨w_k, hw_mem, hwc⟩ := (hsh_mem ℓ_r).mp hc
            obtain ⟨u_k, hu_k⟩ := (pushPendingAnons_exists_anon_iff Ω pendingVs w_k).mpr (Or.inr hw_mem)
            exact Or.inr (Or.inl ⟨u_k, w_k, hu_k, hwc⟩)
          · have hu_base : Ω.getAnon? u = some w := by
              simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu
            exact Or.inr (Or.inl ⟨u, w, pushPendingAnons_getAnon?_of_isSome Ω pendingVs hu_base, hc⟩)
        · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], hAc⟩)
      · rintro (⟨x, w, hx, hc⟩ | ⟨u, w, hu, hc⟩ | ⟨A, hA, hAc⟩)
        · exact Or.inl ⟨x, w, by rwa [hloc_01], hc⟩
        · rcases pushPendingAnons_getAnon?_eq_some_cases Ω pendingVs hu with hbase | ⟨_, hw_mem, _⟩
          · exact Or.inr (Or.inl ⟨u, w, by
              simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u w hbase)] using hbase, hc⟩)
          · exact Or.inr (Or.inl ⟨u_new, v_agg, by simp [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self],
              (hsh_mem ℓ_r).mpr ⟨w, hw_mem, hc⟩⟩)
        · exact Or.inr (Or.inr ⟨A, by rwa [habs_01], hAc⟩)
    constructor <;> rintro ⟨⟨h1, h2, h3, h4⟩, ⟨ha1, ha2⟩⟩
    · refine ⟨⟨fun x w hx => (h1 x w (by rwa [← hloc_01])).imp id hsb_b.mp,
        fun u w hu => ?_,
        fun A hA => (h3 A (by rwa [← habs_01])).imp id hsb_b.mp,
        h4.imp id hsb_b.mp⟩,
        ⟨fun ℓ_v hv hl => by rw [← hsum_sym_eq ℓ_v]; exact (ha1 ℓ_v hv hl).imp id hsb_b.mp,
         fun ℓ_v hv hl => by rw [← hres0 ℓ_v]; exact ha2 ℓ_v hv hl⟩⟩
      rcases pushPendingAnons_getAnon?_eq_some_cases Ω pendingVs hu with hbase | ⟨_, hw_mem, _⟩
      · have hne := hne_u u w hbase
        exact (h2 u w (by simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne] using hbase)).imp id hsb_b.mp
      · rcases (h2 u_new v_agg (by simp [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self])).imp id hsb_b.mp with h0 | hsh
        · rw [hsum_sb] at h0
          exact Or.inl (ers_inst_rat_sum_eq_zero_of_nonneg (valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p)
            pendingVs (fun x _ => valSymBShrFracSum_nonneg _ _ _ _ _) h0 w hw_mem)
        · exact Or.inr hsh
    · refine ⟨⟨fun x w hx => (h1 x w (by rwa [hloc_01])).imp id hsb_b.mpr,
        fun u w hu => ?_,
        fun A hA => (h3 A (by rwa [habs_01])).imp id hsb_b.mpr,
        h4.imp id hsb_b.mpr⟩,
        ⟨fun ℓ_v hv hl => by rw [hsum_sym_eq ℓ_v]; exact (ha1 ℓ_v hv hl).imp id hsb_b.mpr,
         fun ℓ_v hv hl => by rw [hres0 ℓ_v]; exact ha2 ℓ_v hv hl⟩⟩
      by_cases hu_eq : u = u_new
      · subst hu_eq; simp only [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu
        subst hu
        by_cases hsh : SymStateContainsBorrowShr Ω_p0 ℓ_r
        · exact Or.inr (hsb_b.mpr hsh)
        · refine Or.inl ?_
          rw [hsum_sb]
          apply ers_inst_rat_sum_zero_of_forall_zero
          intro w_k hw_k
          obtain ⟨u_k, hu_k⟩ := (pushPendingAnons_exists_anon_iff Ω pendingVs w_k).mpr (Or.inr hw_k)
          rcases h2 u_k w_k hu_k with hz | hc
          · exact hz
          · exact absurd hc hsh
      · have hbase : Ω.getAnon? u = some w := by
          simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu
        exact (h2 u w (pushPendingAnons_getAnon?_of_isSome Ω pendingVs hbase)).imp id hsb_b.mpr
  have huniq_base : Ω.UniqueLoanDefs :=
    ers_inst_uniqueLoanDefs_of_pushPendingAnon_plain hwf_next.partialWF.uniqueLoanDefs hv_nl
  have hfind_01 : ∀ ℓ, findLoanShr? Ω_p1 ℓ = findLoanShr? Ω_p0 ℓ := fun ℓ => by
    rw [show Ω_p1 = pushPendingAnon Ω v_agg from rfl,
        show Ω_p0 = pushPendingAnons Ω pendingVs from rfl,
        ers_inst_findLoanShr?_pushPendingAnon_eq huniq_base hv_nl ℓ,
        ers_inst_findLoanShr?_pushPendingAnons_eq Ω pendingVs ℓ huniq_base hall_nl]
  have hread_loanShr_p1_to_p0 : ∀ (h : SymHole) ℓ_r w,
      h.read? Ω_p1 = some (.loanShr ℓ_r w) → h.read? Ω_p0 = some (.loanShr ℓ_r w) := by
    intro h ℓ_r w hr
    cases h with
    | localHole x C => simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr
    | anonHole u C =>
      by_cases hu : u = u_new
      · subst hu; simp only [SymHole.read?, Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr
        have hcon := (SymValCtx.extract?_eq_some_iff C v_agg (.loanShr ℓ_r w)).mp hr ▸
          SymVal.containsLoanShr_plug_self C (.loanShr ℓ_r w)
        rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hcon)] at hv_nl; cases hv_nl
      · have hr0 : (SymHole.anonHole u C).read? Ω = some (.loanShr ℓ_r w) := by
          simpa [SymHole.read?, Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu] using hr
        simp only [SymHole.read?] at hr0 ⊢
        cases hu₀ : Ω.getAnon? u with
        | none => simp [hu₀] at hr0
        | some w₀ => rw [pushPendingAnons_getAnon?_of_isSome Ω pendingVs hu₀]; exact hr0
  have hread_loanShr_p0_to_p1 : ∀ (h : SymHole) ℓ_r w,
      h.read? Ω_p0 = some (.loanShr ℓ_r w) → h.read? Ω_p1 = some (.loanShr ℓ_r w) := by
    intro h ℓ_r w hr
    cases h with
    | localHole x C => simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr
    | anonHole u C =>
      simp only [SymHole.read?] at hr ⊢
      cases hu₀ : Ω_p0.getAnon? u with
      | none => simp [hu₀] at hr
      | some w₀ =>
        rw [hu₀] at hr
        rcases pushPendingAnons_getAnon?_eq_some_cases Ω pendingVs hu₀ with hbase | ⟨_, hw_mem, _⟩
        · simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ (hne_u u w₀ hbase), hbase] using hr
        · have hcon := (SymValCtx.extract?_eq_some_iff C w₀ (.loanShr ℓ_r w)).mp hr ▸
            SymVal.containsLoanShr_plug_self C (.loanShr ℓ_r w)
          have hnl_w := hall_nl w₀ hw_mem
          rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hcon)] at hnl_w; cases hnl_w
  have hread_tgt_p01 : ∀ (t : SymReadTarget) ℓ sn, t.isHoleTarget = true →
      t.read? Ω_p0 = some (.loanShr ℓ sn) → t.read? Ω_p1 = some (.loanShr ℓ sn) := by
    intro t ℓ sn ht hr
    cases t with
    | symHole sh => exact hread_loanShr_p0_to_p1 sh ℓ sn hr
    | absHole aid idx _ => simpa [SymReadTarget.read?, habs_01] using hr
    | staticLoan _ _ _ | global _ _ => cases ht
  have hev_p01 : ∀ {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_p0 env.vals v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_p1 env.vals v τ a := by
    intro v τ a hev
    exact ers_inst_evalSymVal_congr_anons_stat (fun _ => True) (fun _ _ => trivial)
      hloc_01 habs_01 hstat_01
      (fun ℓ t ht hf => by rw [hfind_01 ℓ]; exact hf)
      (fun ℓ sh sn _ hr => hread_loanShr_p0_to_p1 sh ℓ sn hr)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => trivial) hev
  have hev_gh_p01 : ∀ {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_p0.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_p1.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a := by
    intro v τ a hev
    have hfind_gh : ∀ ℓ, findLoanShr? (Ω_p1.withGhostStaticLoans wit.extShrLoans) ℓ =
        findLoanShr? (Ω_p0.withGhostStaticLoans wit.extShrLoans) ℓ := fun ℓ => by
      have hcomm0 : Ω_p0.withGhostStaticLoans wit.extShrLoans =
          pushPendingAnons (Ω.withGhostStaticLoans wit.extShrLoans) pendingVs := by
        clear hev
        induction pendingVs generalizing Ω with
        | nil => rfl
        | cons w ws ih =>
          simp only [pushPendingAnons_cons]
          have hstep : (pushPendingAnon Ω w).withGhostStaticLoans wit.extShrLoans =
              pushPendingAnon (Ω.withGhostStaticLoans wit.extShrLoans) w := by
            simp [SymState.withGhostStaticLoans, pushPendingAnon, SymState.setAnon, SymState.freshAnon]
          rw [ih (pushPendingAnon Ω w), hstep]
      have hcomm1 : Ω_p1.withGhostStaticLoans wit.extShrLoans =
          pushPendingAnon (Ω.withGhostStaticLoans wit.extShrLoans) v_agg := by
        simp [Ω_p1, SymState.withGhostStaticLoans, pushPendingAnon, SymState.setAnon, SymState.freshAnon]
      have huniq_gh : (Ω.withGhostStaticLoans wit.extShrLoans).UniqueLoanDefs := by
        simpa [SymState.withGhostStaticLoans, SymState.allLoanDefs] using huniq_base
      rw [hcomm0, hcomm1, ers_inst_findLoanShr?_pushPendingAnon_eq huniq_gh hv_nl ℓ,
          ers_inst_findLoanShr?_pushPendingAnons_eq _ pendingVs ℓ huniq_gh hall_nl]
    exact ers_inst_evalSymVal_congr_anons_stat (fun _ => True) (fun _ _ => trivial)
      (by simpa [SymState.withGhostStaticLoans] using hloc_01)
      (by simpa [SymState.withGhostStaticLoans] using habs_01)
      (by intro ℓ; simp [SymState.withGhostStaticLoans, SymState.getStaticLoan?, hstat_01 ℓ])
      (fun ℓ t ht hf => by rw [hfind_gh ℓ]; exact hf)
      (fun ℓ sh sn _ hr => by
        rw [SymState.withGhostStaticLoans_readTarget_read? _ _ rfl (t := .symHole sh)] at hr ⊢
        exact hread_loanShr_p0_to_p1 sh ℓ sn hr)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => trivial) hev
  have hsub_symB : ∀ σ_b, Ω_p1.containsSymB σ_b → Ω_p0.containsSymB σ_b := fun σ_b hc => by
    rcases hc with ⟨x, w, hx, hs⟩ | ⟨u, w, hu, hs⟩ | ⟨A, hA, e, he, hs⟩
    · exact Or.inl ⟨x, w, by rwa [← hloc_01], hs⟩
    · by_cases hu_eq : u = u_new
      · subst hu_eq; simp [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
        obtain ⟨w_k, hw_k, hwk_sb⟩ := (hsb_mem σ_b).mp hs
        obtain ⟨u_k, hu_k⟩ := (pushPendingAnons_exists_anon_iff Ω pendingVs w_k).mpr (Or.inr hw_k)
        exact Or.inr (Or.inl ⟨u_k, w_k, hu_k, hwk_sb⟩)
      · have hbase : Ω.getAnon? u = some w := by
          simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu
        exact Or.inr (Or.inl ⟨u, w, pushPendingAnons_getAnon?_of_isSome Ω pendingVs hbase, hs⟩)
    · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], e, he, hs⟩)
  unfold CharonStateInterpBodyPending
  iintro ⟨%hwf0, %hcoh0, %hinj0, %⟨hwire0, hpin0, huns0, hsb0, hret0, hls0, has0, hbf0, hff0, hext0⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω_p1 wit.Γ wit.Γ_symB wit.S wit.L env wit.vals_symB wit.extShrLoans :=
    { staticSigValid := fun gid entry hg => by
        simpa [StaticGlobalSigValid, SymState.getStaticLoan?, hstat_01] using hcoh0.staticSigValid gid entry hg
      staticLoansWf := by simpa [Ω_p1, Ω_p0, pushPendingAnon, pushPendingAnons_staticLoans] using hcoh0.staticLoansWf
      symCoherent := fun σ τ' hc => by
        refine hcoh0.symCoherent σ τ' ?_
        rcases hc with ⟨x, w, hx, hs⟩ | ⟨u, w, hu, hs⟩
        · exact Or.inl ⟨x, w, by rwa [← hloc_01], hs⟩
        · by_cases hu_eq : u = u_new
          · subst hu_eq; simp [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
            obtain ⟨w_k, hw_k, hwk_s⟩ := hsymTy_mem σ τ' hs
            obtain ⟨u_k, hu_k⟩ := (pushPendingAnons_exists_anon_iff Ω pendingVs w_k).mpr (Or.inr hw_k)
            exact Or.inr ⟨u_k, w_k, hu_k, hwk_s⟩
          · have hbase : Ω.getAnon? u = some w := by
              simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu
            exact Or.inr ⟨u, w, pushPendingAnons_getAnon?_of_isSome Ω pendingVs hbase, hs⟩
      symBCoherent := fun σ τ' hc => by
        have hc0 : SymStateContainsEnvSymBTy Ω_p0 σ τ' := by
          rcases hc with ⟨x, w, hx, hs⟩ | ⟨u, w, hu, hs⟩
          · exact Or.inl ⟨x, w, by rwa [← hloc_01], hs⟩
          · by_cases hu_eq : u = u_new
            · subst hu_eq; simp [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
              obtain ⟨w_k, hw_k, hwk_sb⟩ := hsbTy_mem σ τ' hs
              obtain ⟨u_k, hu_k⟩ := (pushPendingAnons_exists_anon_iff Ω pendingVs w_k).mpr (Or.inr hw_k)
              exact Or.inr ⟨u_k, w_k, hu_k, hwk_sb⟩
            · have hbase : Ω.getAnon? u = some w := by
                simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu
              exact Or.inr ⟨u, w, pushPendingAnons_getAnon?_of_isSome Ω pendingVs hbase, hs⟩
        rcases hcoh0.symBCoherent σ τ' hc0 with
          ⟨e, a_l1, heq, hg, heqo, hval, hev⟩ | ⟨el, len, e, a_sl, a_arr, heq, rfl, heqo, hg, hsl, harr, hlen, hca, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hg, heqo, hval, hev_gh_p01 hev⟩
        · exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, rfl, heqo, hg, hsl, harr, hlen, hca, hev_gh_p01 hev⟩
      symBPlainSymCoherent := fun σ_b e σ τ₀ hcB hg hcs =>
        hcoh0.symBPlainSymCoherent σ_b e σ τ₀ (hsub_symB σ_b hcB) hg hcs
      symBInnerCoherent := fun σ_b e hcB hg =>
        SymBInnerCoherent_congr (fun _ => True) (fun _ _ _ _ hev => hev_gh_p01 hev) e.inner e.valSym e.origTy
          (fun _ _ => trivial) (hcoh0.symBInnerCoherent σ_b e (hsub_symB σ_b hcB) hg)
      pinCoherent := fun ℓ_root snap H a_hi w u ⟨h, hr⟩ hpin => by
        obtain ⟨τ_s, hres, a_l1, hbr, hev⟩ :=
          hcoh0.pinCoherent ℓ_root snap H a_hi w u ⟨h, hread_loanShr_p1_to_p0 h ℓ_root snap hr⟩ hpin
        exact ⟨τ_s, hres, a_l1, hbr, hev_p01 hev⟩
      sglobCoherent := hcoh0.sglobCoherent
      shrLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
        have hc0 : (∃ x v, Ω_p0.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
            (∃ u v, Ω_p0.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
            (∃ A ∈ Ω_p0.abs,
              (.borrowShr ℓ ty_b ∈ A.entries) ∨
              (∃ ℓ' v, .loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
              (∃ ℓ' v, .borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)) := by
          rcases hc with ⟨x, w, hx, hb⟩ | ⟨u, w, hu, hb⟩ | ⟨A, hA, hAb⟩
          · exact Or.inl ⟨x, w, by rwa [← hloc_01], hb⟩
          · by_cases hu_eq : u = u_new
            · subst hu_eq; simp [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
              obtain ⟨w_k, hw_k, hwk_sh⟩ := hshTy_mem ℓ ty_b hb
              obtain ⟨u_k, hu_k⟩ := (pushPendingAnons_exists_anon_iff Ω pendingVs w_k).mpr (Or.inr hw_k)
              exact Or.inr (Or.inl ⟨u_k, w_k, hu_k, hwk_sh⟩)
            · have hbase : Ω.getAnon? u = some w := by
                simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu
              exact Or.inr (Or.inl ⟨u, w, pushPendingAnons_getAnon?_of_isSome Ω pendingVs hbase, hb⟩)
          · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], hAb⟩)
        rcases hcoh0.shrLoanSnapEval ℓ ty_b τ hc0 heq hcar with ⟨t_loan, snap, hf, ht, hr, a_snap, hev⟩ | h2 | h3
        · exact Or.inl ⟨t_loan, snap, (hfind_01 ℓ).symm ▸ hf, ht, hread_tgt_p01 t_loan ℓ snap ht hr, a_snap, hev_p01 hev⟩
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h3.choose, h3.choose_spec.choose, hstat_01 ℓ ▸ h3.choose_spec.choose_spec.1,
            h3.choose_spec.choose_spec.2⟩)
      resLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
        have hc0 : (∃ x v, Ω_p0.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty_b v) ∨
            (∃ u v, Ω_p0.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty_b v) := by
          rcases hc with ⟨x, w, hx, hb⟩ | ⟨u, w, hu, hb⟩
          · exact Or.inl ⟨x, w, by rwa [← hloc_01], hb⟩
          · by_cases hu_eq : u = u_new
            · subst hu_eq; simp [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
              obtain ⟨w_k, hw_k, hwk_res⟩ := hresTy_mem ℓ ty_b hb
              obtain ⟨u_k, hu_k⟩ := (pushPendingAnons_exists_anon_iff Ω pendingVs w_k).mpr (Or.inr hw_k)
              exact Or.inr ⟨u_k, w_k, hu_k, hwk_res⟩
            · have hbase : Ω.getAnon? u = some w := by
                simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu
              exact Or.inr ⟨u, w, pushPendingAnons_getAnon?_of_isSome Ω pendingVs hbase, hb⟩
        obtain ⟨t_loan, snap, hf, ht, hr, a_snap, hev⟩ := hcoh0.resLoanSnapEval ℓ ty_b τ hc0 heq hcar
        exact ⟨t_loan, snap, (hfind_01 ℓ).symm ▸ hf, ht, hread_tgt_p01 t_loan ℓ snap ht hr, a_snap, hev_p01 hev⟩ }
  have hext' : extHook Ω_p1 wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired :=
    hstab Ω_p0 Ω_p1 wit.L wit.L wit.S wit.S wit.slotRes wit.slotRes wit.U wit.U
      wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
      habs_01 (fun ℓ ty hst => ⟨hstat_01 ℓ ▸ hst, rfl⟩)
      (fun _ _ => rfl) (fun _ _ h => h) (fun _ _ => rfl) rfl hext0
  have hmap_led : ∀ e ∈ wit.ledger.entries,
      LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω_p1
        wit.F_loc F_anon' wit.F_abs wit.complSyms := fun e he =>
    { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
      place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
      F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
      hosted := (hhost_eq e.ℓ_root).mpr e.hosted
      hL := e.hL, hS := e.hS
      hsum := by rw [hsum_phys_eq e.ℓ_phys]; exact e.hsum
      hshadow := (hsh_eq e.ℓ_root e.ℓ_phys).mpr e.hshadow
      unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac }
  obtain ⟨led', hled_i, hsnap_eq, hled_src⟩ := os_localLedger_transport_full wit.ledger hmap_led
    (fun _ _ => rfl) (fun _ _ => rfl) (fun ℓ h => (hhost_eq ℓ).mp h) (fun _ _ => rfl)
  obtain ⟨absLed', habs_i, habs_src⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω_p1)
    (F_loc₂ := wit.F_loc) (F_anon₂ := F_anon') (F_abs₂ := wit.F_abs)
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms)
    (cancelledSym₂ := wit.callShrBag.cancelledFracSym)
    (fun ℓ_r ⟨A, hA, sn, hs⟩ => ⟨A, by rwa [← habs_01], sn, hs⟩)
    (fun e _ => e.hL) (fun e _ => e.hS)
    (fun e _ _ => let ⟨A₀, hA₀, hid₀, sn₀, hs₀⟩ := e.hosted; ⟨A₀, by rwa [← habs_01], hid₀, sn₀, hs₀⟩)
    (fun e _ A hA hid hcan q hq => e.hq_tot A (by rwa [← habs_01]) hid hcan q hq)
    (fun e _ => congrArg (· + _) (hsum_sym_eq e.ℓ_root))
  have hstat_view : Ω_p1.crateStaticView sc.sglobSig = Ω_p0.crateStaticView sc.sglobSig := by
    simp only [SymState.crateStaticView, SymState.getStaticLoan?, Ω_p1, Ω_p0, pushPendingAnon, pushPendingAnons_staticLoans]
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω_p1.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => by simpa [hstat_view] using wit.statRes.inView x hx
      covers := fun ℓ τ hst => wit.statRes.covers ℓ τ (by simpa [hstat_view] using hst) }
  obtain ⟨dynStatRes', hdync⟩ := wit.dynStatRes.transport_congr
    (S₂ := wit.S) (L₂ := wit.L) (vals₂ := env.vals) (Ω₂ := Ω_p1)
    (fun ℓ symTy hst _ => by rwa [← hstat_01 ℓ])
    (fun _ _ _ => rfl) (fun _ d _ => d.hpin) (fun _ d _ => d.hstat)
  have hinj' : ExtRootLoanMapInj sc.ext Ω_p1 sc.sglob wit.L :=
    hinj0.mono
      (fun ℓ _ _ hst => by rwa [← hstat_01 ℓ])
      (fun ℓ hr => by
        rcases hr with h1 | ⟨eg, heg, rfl, hst⟩ | h3 | h4
        · exact Or.inl ((hhost_eq ℓ).mp h1)
        · exact Or.inr (Or.inl ⟨eg, heg, rfl, by rwa [← hstat_01 _]⟩)
        · exact Or.inr (Or.inr (Or.inl ((hmut_eq ℓ).mp h3)))
        · rcases h4 with ⟨hext, hx, w, hxw, hb⟩ | ⟨hext, hu, w, huw, hb⟩ | ⟨hext, A, hA, e, he, hb⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, hx, w, by rwa [← hloc_01], hb⟩)))
          · by_cases hu_eq : hu = u_new
            · subst hu_eq; simp [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at huw; subst huw
              obtain ⟨w_k, hw_k, hwk_m⟩ := (hmut_mem ℓ).mp hb
              obtain ⟨u_k, hu_k⟩ := (pushPendingAnons_exists_anon_iff Ω pendingVs w_k).mpr (Or.inr hw_k)
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, u_k, w_k, hu_k, hwk_m⟩))))
            · have hbase : Ω.getAnon? hu = some w := by
                simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using huw
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, hu, w, pushPendingAnons_getAnon?_of_isSome Ω pendingVs hbase, hb⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hext, A, by rwa [← habs_01], e, he, hb⟩)))))
      (fun ℓ hns => by
        rcases hns with h1 | h3 | h4
        · exact Or.inl ((hhost_eq ℓ).mp h1)
        · exact Or.inr (Or.inl ((hmut_eq ℓ).mp h3))
        · rcases h4 with ⟨hext, hx, w, hxw, hb⟩ | ⟨hext, hu, w, huw, hb⟩ | ⟨hext, A, hA, e, he, hb⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hext, hx, w, by rwa [← hloc_01], hb⟩))
          · by_cases hu_eq : hu = u_new
            · subst hu_eq; simp [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at huw; subst huw
              obtain ⟨w_k, hw_k, hwk_m⟩ := (hmut_mem ℓ).mp hb
              obtain ⟨u_k, hu_k⟩ := (pushPendingAnons_exists_anon_iff Ω pendingVs w_k).mpr (Or.inr hw_k)
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, u_k, w_k, hu_k, hwk_m⟩)))
            · have hbase : Ω.getAnon? hu = some w := by
                simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using huw
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hext, hu, w, pushPendingAnons_getAnon?_of_isSome Ω pendingVs hbase, hb⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hext, A, by rwa [← habs_01], e, he, hb⟩))))
      (fun ℓ h => (hhost_eq ℓ).mp h)
      (fun ℓ ⟨A, hA, sn, hsn⟩ => ⟨A, by rwa [← habs_01], sn, hsn⟩)
  have hwire' : CharonWireCoherent Ω_p1 env.innerOrigin wit.ectx :=
    CharonWireCoherent_of_abs_eq habs_01 hwire0
  have hpin_all' : AllShrRefLoansPinned Ω_p1 wit.Γ_symB wit.S wit.L (led'.entries.map (·.snap)) wit.complSyms := by
    refine ⟨fun x v hx ℓ hc => hpin0.1 x v (by rwa [← hloc_01]) ℓ hc,
      fun u v hu ℓ hc => ?_,
      fun A hA => hpin0.2.2.1 A (by rwa [← habs_01]),
      fun σ e hc => hpin0.2.2.2.1 σ e (hc.imp hsub_symB id),
      hsnap_eq ▸ hpin0.2.2.2.2⟩
    by_cases hu_eq : u = u_new
    · subst hu_eq; simp [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
      rcases hc with hc | hc
      · exact absurd (SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanShr hc)) (by rw [hv_nl]; decide)
      · rcases SymVal.containsBorrowShrRes_iff.mp hc with hsh | hres
        · obtain ⟨w_k, hw_k, hwk_sh⟩ := (hsh_mem ℓ).mp hsh
          obtain ⟨u_k, hu_k⟩ := (pushPendingAnons_exists_anon_iff Ω pendingVs w_k).mpr (Or.inr hw_k)
          exact hpin0.2.1 u_k w_k hu_k ℓ (SymVal.containsBorrowShrRes_of_containsBorrowShr hwk_sh)
        · obtain ⟨w_k, hw_k, hwk_res⟩ := (hres_mem ℓ).mp hres
          obtain ⟨u_k, hu_k⟩ := (pushPendingAnons_exists_anon_iff Ω pendingVs w_k).mpr (Or.inr hw_k)
          exact hpin0.2.1 u_k w_k hu_k ℓ (SymVal.containsBorrowShrRes_of_containsBorrowRes hwk_res)
    · have hbase : Ω.getAnon? u = some v := by
        simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu
      exact hpin0.2.1 u v (pushPendingAnons_getAnon?_of_isSome Ω pendingVs hbase) ℓ hc
  have hloans_sub : ∀ ℓ, ℓ ∈ Ω_p1.allLoans → ℓ ∈ Ω_p0.allLoans := fun ℓ hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with ⟨x, v, hx, hl⟩ | ⟨u, v, hu, hl⟩ | ⟨A, hA, hl⟩
    · exact Or.inl ⟨x, v, by rwa [← hloc_01], hl⟩
    · by_cases hu_eq : u = u_new
      · subst hu_eq; simp [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
        rw [SymVal.hasLoans_of_containsLoan hl] at hv_nl; cases hv_nl
      · have hbase : Ω.getAnon? u = some v := by
          simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu
        exact Or.inr (Or.inl ⟨u, v, pushPendingAnons_getAnon?_of_isSome Ω pendingVs hbase, hl⟩)
    · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], hl⟩)
  have hmut_rev : ∀ ℓ e len, Ω_p1.hasLoanMutAt ℓ e len = true → Ω_p0.hasLoanMutAt ℓ e len = true := by
    intro ℓ e len hm
    obtain ⟨h_l, hr_l⟩ := hasLoanMutAt_implies_read? hm
    cases h_l with
    | localHole x C =>
      exact read?_loanMut_implies_hasLoanMutAt (t := .symHole (.localHole x C))
        (by simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr_l)
    | anonHole u C =>
      by_cases hu_eq : u = u_new
      · subst hu_eq; simp only [SymHole.read?, Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr_l
        have hcon := (SymValCtx.extract?_eq_some_iff C v_agg (.loanMut ℓ (.array e len))).mp hr_l ▸
          SymVal.containsLoanMut_plug_self C (.loanMut ℓ (.array e len))
        rw [SymVal.hasLoans_of_containsLoan (SymVal.containsLoan_of_containsLoanMut hcon)] at hv_nl; cases hv_nl
      · have hr0 : (SymHole.anonHole u C).read? Ω = some (.loanMut ℓ (.array e len)) := by
          simpa [SymHole.read?, Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hr_l
        simp only [SymHole.read?] at hr0
        cases hu₀ : Ω.getAnon? u with
        | none => simp [hu₀] at hr0
        | some w₀ =>
          exact read?_loanMut_implies_hasLoanMutAt (t := .symHole (.anonHole u C))
            (by simpa [SymHole.read?, Ω_p0, pushPendingAnons_getAnon?_of_isSome Ω pendingVs hu₀, hu₀] using hr0)
  have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω_p1 :=
    ⟨fun ℓ e₁ e₂ len ⟨h1, ℓ_a, e_a, l_a, h2, h3⟩ =>
        huns0.1 ℓ e₁ e₂ len ⟨hloans_sub ℓ h1, ℓ_a, e_a, l_a, hmut_rev ℓ_a e_a l_a h2, h3⟩,
     fun ℓ_a e_a l_a h1 hU A hA =>
        huns0.2.1 ℓ_a e_a l_a (hmut_rev ℓ_a e_a l_a h1) hU A (by rwa [← habs_01]),
     fun ℓ e_a l_a n h1 => huns0.2.2.1 ℓ e_a l_a n (hmut_rev ℓ e_a l_a h1),
     fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 => huns0.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ (hmut_rev ℓ₁ e₁ l₁ h1) (hmut_rev ℓ₂ e₂ l₂ h2)⟩
  have hsyms_sub : ∀ s, s ∈ Ω_p1.allSyms → s ∈ Ω_p0.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs ⊢
    rcases hs with ⟨x, w, hx, hcs⟩ | ⟨u, w, hu, hcs⟩ | ⟨A, hA, hcs⟩
    · exact Or.inl ⟨x, w, by rwa [← hloc_01], hcs⟩
    · by_cases hu_eq : u = u_new
      · subst hu_eq; simp [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
        obtain ⟨w_k, hw_k, hwk_s⟩ := hsym_all s hcs
        obtain ⟨u_k, hu_k⟩ := (pushPendingAnons_exists_anon_iff Ω pendingVs w_k).mpr (Or.inr hw_k)
        exact Or.inr (Or.inl ⟨u_k, w_k, hu_k, hwk_s⟩)
      · have hbase : Ω.getAnon? u = some w := by
          simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu
        exact Or.inr (Or.inl ⟨u, w, pushPendingAnons_getAnon?_of_isSome Ω pendingVs hbase, hcs⟩)
    · exact Or.inr (Or.inr ⟨A, by rwa [← habs_01], hcs⟩)
  have hsb' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω_p1 wit.Γ wit.Γ_symB wit.vals_symB env :=
    ⟨fun s hs τ => hsb0.1 s (hsyms_sub s hs) τ,
     fun ℓ ty hst => hsb0.2.1 ℓ ty (by rwa [← hstat_01 ℓ]),
     fun σ e hc hg => hsb0.2.2 σ e (hsub_symB σ hc) hg⟩
  have hqret' : ∀ e ∈ led'.entries, e.q_ret.isSome = true := fun e he => by
    obtain ⟨e₀, he₀, rfl⟩ := hled_src e he; exact hret0 e₀ he₀
  have hlocSide' : wit.localShrSide.Covers led' (some wit.callShrBag.addrPins) :=
    hls0.transport_ledger fun e he => by
      obtain ⟨e₀, he₀, rfl⟩ := hled_src e he
      exact ⟨e₀, he₀, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have habsSide' : wit.absShrSide.Covers (absLed'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) :=
    AbsShrSidecar.Covers.of_addrPins (fun p hp => by
      simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
      obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_src e' he'
      obtain ⟨s, hs, s1, s2, s3, s4⟩ := has0.lookup (List.mem_map_of_mem he)
      exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩) has0.2
  have hff' : CallShrWandsBag.fAbsFreeCoherent Ω_p1 wit.F_abs wit.F_abs_free wit.callShrBag := by
    simpa [CallShrWandsBag.fAbsFreeCoherent, Ω_p1, Ω_p0, pushPendingAnon, pushPendingAnons_abs] using hff0
  have hbp_none : ∀ u, (Ω.getAnon? u).isSome → anonTy'? u = wit.anonTy? u ∧
      anonApp'? u = wit.anonApp? u ∧ llbcAnon' u = wit.llbcAnon u ∧ F_anon' u = wit.F_anon u := by
    intro u hu; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hu
    have hne := hne_u u w hw
    simp [anonTy'?, anonApp'?, llbcAnon', F_anon', hne]
  have halive_p : Ω_p1.boxDerefPtrsAlive := hwf_next.partialWF.boxDerefPtrsAlive
  have hbdp_p : BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc llbcAnon' Ω_p1 := by
    refine BoxDerefPtrCoherence_of_preserve sc.env sc.localPty? halive_p ?_ ?_ $$ Hbdp
    · intro bp hmem
      rcases mem_allBoxDerefPtrPlaces_iff.mp hmem with ⟨x, w, hx, hbp⟩ | ⟨u, w, hu, hbp⟩
      · exact mem_allBoxDerefPtrPlaces_iff.mpr (Or.inl ⟨x, w, by rwa [← hloc_01], hbp⟩)
      · by_cases hu_eq : u = u_new
        · subst hu_eq; simp [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at hu; subst hu
          obtain ⟨w_k, hw_k, hwk_bp⟩ := hbp_sub bp hbp
          obtain ⟨u_k, hu_k⟩ := (pushPendingAnons_exists_anon_iff Ω pendingVs w_k).mpr (Or.inr hw_k)
          exact mem_allBoxDerefPtrPlaces_iff.mpr (Or.inr ⟨u_k, w_k, hu_k, hwk_bp⟩)
        · have hbase : Ω.getAnon? u = some w := by
            simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hu
          exact mem_allBoxDerefPtrPlaces_iff.mpr (Or.inr ⟨u, w, pushPendingAnons_getAnon?_of_isSome Ω pendingVs hbase, hbp⟩)
    · intro bp hb inner p_heap inner_v hmem1 hres0 hr0 hll0 hraw0
      have hres_p : ResolvePlace Ω_p1 bp hb := ers_inst_resolvePlace_congr_locals hloc_01.symm hres0
      rcases ers_inst_resolvePlace_localHole hres0 with ⟨x_b, C_b, rfl⟩
      have hr_p : (SymHole.localHole x_b C_b).read? Ω_p1 = some (.box inner) := by
        simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr0
      have hll_p : holeLLBCVal? wit.llbcLoc llbcAnon' (.localHole x_b C_b) = some (.box p_heap inner_v) := hll0
      have hraw_p : ∀ h_src it, h_src.read? Ω_p1 = some (.boxDerefPtr bp it) →
          holeLLBCVal? wit.llbcLoc llbcAnon' h_src = some (.rawPtr p_heap.ptr) := by
        intro h_src it hr_s
        cases h_src with
        | localHole x C => exact hraw0 (.localHole x C) it (by simpa [SymHole.read?, SymState.getLocal?, hloc_01] using hr_s)
        | anonHole u C =>
          by_cases hu_eq : u = u_new
          · subst hu_eq
            simp only [SymHole.read?, Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr_s
            obtain ⟨u_k, C_k, hr_k, hll_eq⟩ := hllbc_bdp C bp it hr_s
            have h0 := hraw0 (.anonHole u_k C_k) it hr_k
            simp only [holeLLBCVal?, llbcAnon', ↓reduceIte] at h0 ⊢
            rw [hll_eq]; exact h0
          · have hbase_r : (SymHole.anonHole u C).read? Ω = some (.boxDerefPtr bp it) := by
              simpa [SymHole.read?, Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] using hr_s
            simp only [SymHole.read?] at hbase_r
            cases hu₀ : Ω.getAnon? u with
            | none => simp [hu₀] at hbase_r
            | some w₀ =>
              have h0 := hraw0 (.anonHole u C) it (by
                simpa [SymHole.read?, pushPendingAnons_getAnon?_of_isSome Ω pendingVs hu₀, hu₀] using hbase_r)
              simpa [holeLLBCVal?, llbcAnon', hu_eq] using h0
      exact ⟨inner, inner_v, hres_p, hr_p, hll_p, hraw_p,
        (fun _ _ _ => FramePreservesLocal_refl _ _), fun _ _ hhb => by cases hhb⟩
  let wit' : CharonStateWit sc γt Ω_p1 env :=
    { L := wit.L, Γ := wit.Γ, Γ_symB := wit.Γ_symB, vals_symB := wit.vals_symB, S := wit.S
      anonTy? := anonTy'?, anonApp? := anonApp'?, F_loc := wit.F_loc, F_anon := F_anon'
      F_abs := wit.F_abs, complSyms := wit.complSyms, llbcLoc := wit.llbcLoc, llbcAnon := llbcAnon'
      slotRes := wit.slotRes, U := wit.U, ectx := wit.ectx, edges := wit.edges
      shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil, loanTy? := wit.loanTy?
      ledger := led', callShrBag := wit.callShrBag, callShrBagRetPinned := wit.callShrBagRetPinned
      callShrBagParkedPinned := wit.callShrBagParkedPinned, callShrSubpinsPinned := wit.callShrSubpinsPinned
      absLedger := absLed', statRes := statRes', dynStatRes := dynStatRes'
      extShrRetired := wit.extShrRetired, localShrSide := wit.localShrSide, absShrSide := wit.absShrSide
      placePin := wit.placePin, slotResWit := wit.slotResWit
      Γ_symB_free := wit.Γ_symB_free, F_abs_free := wit.F_abs_free
      extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }
  iexists wit'
  isplitr
  · ipureintro; refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [anonTy'?], by simp [anonApp'?],
      by simp [llbcAnon'], by simp [F_anon'], fun u hu => by simp [anonTy'?, anonApp'?, llbcAnon', F_anon', hu]⟩
  unfold CharonStateInterpBodyPending
  isplitr; · ipureintro; exact hwf_next
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr
  · ipureintro; exact ⟨hwire', hpin_all', huns', hsb', hqret', hlocSide', habsSide', hbf0, hff', hext'⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]
  · change OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
        sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ⊢@{IProp GF} _
    iexact Hloc
  isplitl [Han]
  · have hll_an : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ⊢@{IProp GF}
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon' Ω := by
      unfold OwnAnonSlots
      refine BigSepL.bigSepL_mono fun _ ⟨u, v⟩ hm => ?_
      have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hm)
      rw [OwnAnonSlot_congr_llbc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon
        (llbcAnon₂ := llbcAnon') (fun w hw => by subst hw; exact (hbp_none u (by simp [hu])).2.2.1.symm) u v]
      exact .rfl
    ihave Han_ll := hll_an $$ Han
    iapply (OwnAnonSlots_congr_ctx sc.env γt llbcAnon' Ω
      (fun u hu => (hbp_none u hu).1.symm)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
      (fun _ _ _ _ _ => rfl)
      (fun u hu p ℓ => by rw [(hbp_none u hu).2.2.2])).1
    iexact Han_ll
  isplitl [Hpoly]
  · iapply (OwnAnonPolyVals_congr_ctx sc.env γt Ω
      (fun u v hu => (hbp_none u (by simp [hu])).1.symm)
      (fun u v hu => (hbp_none u (by simp [hu])).2.1.symm)
      (fun u v hu => (hbp_none u (by simp [hu])).2.2.1.symm)).1
    iexact Hpoly
  isplitl [HanonMut]
  · iapply (AnonMutPayloads_congr_ctx sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.placePin Ω env
      (fun u v hu => (hbp_none u (by simp [hu])).1.symm)
      (fun u v hu => (hbp_none u (by simp [hu])).2.1.symm)
      (fun u v hu => (hbp_none u (by simp [hu])).2.2.1.symm)).1
    iexact HanonMut
  isplitr; · iexact hbdp_p
  isplitl [Hdag]
  · irevert Hdag; unfold InterpAbsDag
    iintro ⟨%⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
    isplitr
    · ipureintro
      exact ⟨habs_01 ▸ hwc_d, habs_01 ▸ hwe_d, habs_01 ▸ hEnv_d,
        by simpa [ProjSlotTyCoherent, habs_01] using hcoh_d,
        ⟨fun A hA ℓ ty hm hres => hmut_d.1 A (habs_01 ▸ hA) ℓ ty hm hres |>.imp id
           (fun ⟨ℓ', h1, h2⟩ => ⟨ℓ', h1, fun ht => let ⟨l0, b0⟩ := h2 ht; ⟨l0, b0⟩⟩),
         fun A hA => hmut_d.2 A (habs_01 ▸ hA)⟩,
        hsr_d.mono_active hloans_sub,
        by simpa [SymState.AbsIdFresh, habs_01] using hfr_d,
        fun ℓ hl => hio_d ℓ (hloans_sub ℓ hl),
        fun A hA => hwu_d A (habs_01 ▸ hA),
        fun A hA => hru_d A (habs_01 ▸ hA)⟩
    · rw [← habs_01]; iexact HdagL
  isplitl [HshrDag]
  · irevert HshrDag; unfold InterpAbsShrDagEager; rw [← habs_01]; iintro H'; iexact H'
  isplitl [Hbag]; · unfold CallShrWandsBag.inv; dsimp only [wit']; iexact Hbag
  isplitl [Hled]; · iapply hled_i; iexact Hled
  isplitl [HabsLed]; · iapply habs_i; iexact HabsLed
  isplitl [Hstat]; · iexact Hstat
  isplitl [Hdyn]; · iapply hdync; iexact Hdyn
  iframe Hcomp Hlb Hret

/-! ### `ers_inst_repeat_transport_env_out`: `env_fin → env_out` transport for `#18` -/

private theorem ers_absEntry_not_containsSym_of_fresh {Ω : SymState} {σ : SymId}
    (hΩ : ¬ Ω.containsSym σ) {A : RegionAbs} (hA : A ∈ Ω.abs) {e : AbsProjEntry} (he : e ∈ A.entries) :
    e.containsSym σ = false :=
  Bool.eq_false_iff.mpr fun hc => hΩ (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩))

private theorem ers_interpAbsShrDagEager_evacuatePlainSym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (shrReqs : AbsId → List (LLBC.Loan × Qp)) (F_abs : AbsId → List AbsEntryFrac)
    (Ω : SymState) (σ_new σ_old : SymId) (hΩ : ¬ Ω.containsSym σ_new)
    (hgb : ∀ σ e, Γ_symB.get? σ = some e →
      e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      InterpAbsShrDagEager env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt shrReqs F_abs Ω := by
  unfold InterpAbsShrDagEager
  iintro ⟨%hp, Hlist⟩; isplitr; · ipureintro; exact hp
  istop; refine BigSepL.bigSepL_mono fun {_} {A} hm => ?_
  have hA := List.mem_of_getElem? hm
  have hL_ent : ∀ e ∈ A.entries, ∀ f,
      InterpAbsEntryF env L Γ Γ_symB S γt e f ⊢@{IProp GF}
        InterpAbsEntryF env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt e f :=
    fun e he f =>
      (InterpAbsEntryF_evacuatePlainSym env L Γ Γ_symB S γt e f σ_new σ_old
        (ers_absEntry_not_containsSym_of_fresh hΩ hA he) (fun σ entry _ hg => hgb σ entry hg)).2
  have hfilter : ∀ pred : (AbsProjEntry × AbsEntryFrac) → Bool,
      ([∗list] p ∈ (A.entries.zip (F_abs A.id)).filter pred, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
      ([∗list] p ∈ (A.entries.zip (F_abs A.id)).filter pred,
        InterpAbsEntryF env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt p.1 p.2) :=
    fun pred => BigSepL.bigSepL_mono fun {_} {p} hm' =>
      hL_ent p.1 (List.of_mem_zip (List.mem_filter.mp (List.mem_of_getElem? hm')).1).1 p.2
  unfold OwnAbsShrEntryEager
  cases hreq : shrReqs A.id with
  | nil =>
    dsimp only; iintro ⟨%hl, Hl, Hnl⟩
    isplitr; · ipureintro; exact hl
    isplitl [Hl]; · iapply (hfilter (fun p => p.1.isLoanShr)); iexact Hl
    iapply (hfilter (fun p => !p.1.isLoanShr)); iexact Hnl
  | cons p reqs =>
    dsimp only; iintro ⟨%hl, Hl, Hw⟩
    isplitr; · ipureintro; exact hl
    isplitl [Hl]; · iapply (hfilter (fun p => p.1.isLoanShr)); iexact Hl
    iintro Hpool Hreqs
    imod Hw $$ Hpool Hreqs with ⟨Hpool', Hents⟩
    imodintro; isplitl [Hpool']; · iexact Hpool'
    iapply (hfilter (fun p => !p.1.isLoanShr)); iexact Hents

private def ers_evacInnerSyms : SymBInnerSnap → List SymId
  | .none => []
  | .shr v_in _ sub _ _ _ => symsInVal v_in ++ ers_evacInnerSyms sub
  | .fields fs => fs.attach.flatMap fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      ers_evacInnerSyms f
termination_by s => sizeOf s

private theorem ers_evacInnerSyms_map_attach (fs : List SymBInnerSnap) :
    (fs.attach.flatMap fun ⟨f, _⟩ => ers_evacInnerSyms f) = fs.flatMap ers_evacInnerSyms := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [List.attach_cons, List.flatMap_map, ih]

private theorem ers_mem_evacInnerSyms_of_containsPlainSym {σ : SymId} :
    ∀ {s : SymBInnerSnap}, s.containsPlainSym σ = true → σ ∈ ers_evacInnerSyms s := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro h; simp at h
  | shr v_in _ sub _ _ _ ih =>
    intro h; rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_true] at h
    rw [ers_evacInnerSyms.eq_def]
    rcases h with hv | hs
    · exact List.mem_append_left _ ((mem_symsInVal_iff σ v_in).mpr hv)
    · exact List.mem_append_right _ (ih hs)
  | fields fs ih =>
    intro h; rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_true] at h
    rcases h with ⟨⟨f, hf⟩, _, hcf⟩
    rw [ers_evacInnerSyms.eq_def]; dsimp only; rw [ers_evacInnerSyms_map_attach, List.mem_flatMap]
    exact ⟨f, hf, ih f hf hcf⟩

private theorem ers_inner_renamePlainSym_containsPlainSymTy_rev {σ_g σ_old : SymId} :
    ∀ {s : SymBInnerSnap} {t : SymId} {τ₀ : SymTy},
      s.containsPlainSym σ_g = false →
      (s.renamePlainSym σ_g σ_old).ContainsPlainSymTy t τ₀ →
      s.ContainsPlainSymTy (if t == σ_g then σ_old else t) τ₀ := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro _ _ _ h; rw [SymBInnerSnap.renamePlainSym.eq_def] at h; dsimp only at h; simp [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy] at h
  | shr v_in _ sub _ _ _ ih =>
    intro t τ₀ hfr h
    rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_false_iff] at hfr
    rw [SymBInnerSnap.renamePlainSym.eq_def] at h; dsimp only at h
    rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy] at h ⊢
    rcases h with hv | hs
    · exact Or.inl (osib_renamePlainSym_containsSymTy_rev v_in hfr.1 hv)
    · exact Or.inr (ih hfr.2 hs)
  | fields fs ih =>
    intro t τ₀ hfr h
    rw [SymBInnerSnap.renamePlainSym.eq_def] at h; dsimp only at h; rw [SymBInnerSnap.map_attach_renamePlainSym] at h
    rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy] at h ⊢
    rcases h with ⟨_, hm, hcf⟩
    rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
    exact ⟨f, hf, ih f hf (SymBInnerSnap.containsPlainSym_fields_false hfr f hf) hcf⟩

private theorem ers_inner_renamePlainSym_containsSym_old_false {σ_g σ_old : SymId}
    (hne : σ_g ≠ σ_old) :
    ∀ s : SymBInnerSnap, (s.renamePlainSym σ_g σ_old).containsPlainSym σ_old = false := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only; rw [SymBInnerSnap.containsPlainSym.eq_def]
  | shr v_in _ sub hns _ _ ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only; rw [SymBInnerSnap.containsPlainSym.eq_def]
    simp [osib_renamePlainSym_containsSym_old_false hne v_in hns, ih]
  | fields fs ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only; rw [SymBInnerSnap.map_attach_renamePlainSym,
      SymBInnerSnap.containsPlainSym.eq_def]; dsimp only; rw [List.any_eq_false]
    rintro ⟨_, hm⟩ _; rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; simp [ih f hf]

private theorem ers_inner_renamePlainSym_containsPlainSym_ne {σ_g σ_old t : SymId}
    (hne1 : t ≠ σ_g) (hne2 : t ≠ σ_old) :
    ∀ s : SymBInnerSnap, (s.renamePlainSym σ_g σ_old).containsPlainSym t = s.containsPlainSym t := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => rw [SymBInnerSnap.renamePlainSym.eq_def]
  | shr v_in _ sub _ _ _ ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only; rw [SymBInnerSnap.containsPlainSym.eq_def,
      SymBInnerSnap.containsPlainSym.eq_def]
    simp [osib_renamePlainSym_containsSym_ne hne1 hne2, ih]
  | fields fs ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only; rw [SymBInnerSnap.map_attach_renamePlainSym,
      SymBInnerSnap.containsPlainSym.eq_def, SymBInnerSnap.containsPlainSym.eq_def]; dsimp only
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
    exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf) ▸ hc⟩,
      fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).symm ▸ hc⟩⟩

private theorem ers_inner_renamePlainSym_containsBorrowShrRes_iff (σ_g σ_old : SymId) (ℓ : LLBC.Loan) :
    ∀ s : SymBInnerSnap,
      (s.renamePlainSym σ_g σ_old).containsBorrowShrRes ℓ = s.containsBorrowShrRes ℓ := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => rw [SymBInnerSnap.renamePlainSym.eq_def]
  | shr v_in _ sub _ _ _ ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only; rw [SymBInnerSnap.containsBorrowShrRes.eq_def,
      SymBInnerSnap.containsBorrowShrRes.eq_def]
    simp [osib_renamePlainSym_containsBorrowShrRes_iff, ih]
  | fields fs ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only; rw [SymBInnerSnap.map_attach_renamePlainSym,
      SymBInnerSnap.containsBorrowShrRes.eq_def, SymBInnerSnap.containsBorrowShrRes.eq_def]; dsimp only
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
    exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf) ▸ hc⟩,
      fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).symm ▸ hc⟩⟩

private theorem ers_symBLeafCoherent_step
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {vals_symB : SymValEnv ctx} {env_exec : SymExecEnv ctx}
    (hsb : SymBLeafCoherent env ctx bridge Ω Γ Γ_symB vals_symB env_exec)
    (σ_g σ_old : SymId) (hΩ : ¬ Ω.containsSym σ_g)
    (hgb : ∀ σ e, Γ_symB.get? σ = some e →
      e.valSym.containsSym σ_g = false ∧ e.inner.containsPlainSym σ_g = false) :
    SymBLeafCoherent env ctx bridge Ω (Γ.copyKey σ_g σ_old) (Γ_symB.renamePlainSym σ_g σ_old)
      (vals_symB.aliasSym σ_old σ_g) env_exec := by
  have hne_Ω : ∀ s ∈ Ω.allSyms, s ≠ σ_g := fun s hs heq => hΩ (heq ▸ (mem_allSyms_iff_containsSym Ω s).mp hs)
  have hbind_step : ∀ s τ₀, SymBindingCoherent env ctx bridge Γ vals_symB (if s == σ_g then σ_old else s) τ₀ →
      SymBindingCoherent env ctx bridge (Γ.copyKey σ_g σ_old) (vals_symB.aliasSym σ_old σ_g) s τ₀ := fun s τ₀ hb => by
    by_cases hsg : s = σ_g
    · subst hsg; simp only [beq_self_eq_true, ↓reduceIte] at hb
      rcases hb with ⟨H, hres, a_hi, a_l1, hB, hv, hrel⟩ |
          ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hB, hsl, harr, hl, hc, hrel⟩
      · exact Or.inl ⟨H, hres, a_hi, a_l1, (SymValTypedEnv.binds_copyKey_self Γ _ σ_old).mpr hB,
          by simpa [SymValEnv.aliasSym_sym] using hv, hrel⟩
      · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, (SymValTypedEnv.binds_copyKey_self Γ _ σ_old).mpr hB,
          by simpa [SymValEnv.aliasSym_sym] using hsl, by simpa [SymValEnv.aliasSym_sym] using harr, hl, hc, hrel⟩
    · simp only [beq_false_of_ne hsg, Bool.false_eq_true, ↓reduceIte] at hb
      rcases hb with ⟨H, hres, a_hi, a_l1, hB, hv, hrel⟩ |
          ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hB, hsl, harr, hl, hc, hrel⟩
      · exact Or.inl ⟨H, hres, a_hi, a_l1, (SymValTypedEnv.binds_copyKey_ne Γ σ_g σ_old hsg).mpr hB,
          by simpa [SymValEnv.aliasSym_sym, beq_false_of_ne hsg] using hv, hrel⟩
      · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, (SymValTypedEnv.binds_copyKey_ne Γ σ_g σ_old hsg).mpr hB,
          by simpa [SymValEnv.aliasSym_sym, beq_false_of_ne hsg] using hsl,
          by simpa [SymValEnv.aliasSym_sym, beq_false_of_ne hsg] using harr, hl, hc, hrel⟩
  refine ⟨fun s hs τ => by simp [SymValEnv.aliasSym_sym, beq_false_of_ne (hne_Ω s hs), hsb.1 s hs τ],
    hsb.2.1, fun σ e' hσ hg' => ?_⟩
  rw [SymBValEnv.get?_renamePlainSym, Option.map_eq_some_iff] at hg'
  rcases hg' with ⟨e, hg, rfl⟩
  have hb0 := hsb.2.2 σ e hσ hg
  have hg0 := hgb σ e hg
  refine ⟨fun s τ₀ hcs => hbind_step s τ₀ (hb0.1 _ τ₀ (osib_renamePlainSym_containsSymTy_rev e.valSym hg0.1 hcs)),
    fun s τ₀ hcs => hbind_step s τ₀ (hb0.2 _ τ₀ (ers_inner_renamePlainSym_containsPlainSymTy_rev hg0.2 hcs))⟩

private theorem ers_allShrRefLoansPinned_step {Ω : SymState} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {snaps : List SymVal} {complSyms : List SymId} (σ_g σ_old : SymId)
    (hpin : AllShrRefLoansPinned Ω Γ_symB S L snaps complSyms) :
    AllShrRefLoansPinned Ω (Γ_symB.renamePlainSym σ_g σ_old) S L snaps complSyms := by
  refine ⟨hpin.1, hpin.2.1, hpin.2.2.1, fun σ e' hc hg' => ?_, hpin.2.2.2.2⟩
  rw [SymBValEnv.get?_renamePlainSym, Option.map_eq_some_iff] at hg'
  rcases hg' with ⟨e, hg, rfl⟩
  have h0 := hpin.2.2.2.1 σ e hc hg
  refine ⟨fun ℓ hb => h0.1 ℓ (by simpa [SymBValEntry.renamePlainSym, osib_renamePlainSym_containsBorrowShrRes_iff] using hb),
    fun ℓ hlr => h0.2 ℓ (hlr.imp
      (fun h => by rw [symBInnerSnap_containsLoanShr_false] at h; cases h)
      (fun h => by simpa [SymBValEntry.renamePlainSym, ers_inner_renamePlainSym_containsBorrowShrRes_iff] using h))⟩

private def ers_evacSymFreshAbove {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (Ω : SymState) (Γ_symB Γ_symB_free : SymBValEnv)
    (complSyms : List SymId) (snaps : List SymVal) (allAvoid : List SymId)
    (subpins : List (SubpinShrParkEntry T GF Eff pc S γt)) : SymId :=
  1 + (Ω.allSyms ++ complSyms ++ allAvoid ++ snaps.flatMap symsInVal ++
    (Γ_symB.map.toList.flatMap fun (_, e) => symsInVal e.valSym ++ ers_evacInnerSyms e.inner) ++
    (Γ_symB_free.map.toList.flatMap fun (_, e) => symsInVal e.valSym ++ ers_evacInnerSyms e.inner) ++
    (subpins.flatMap fun s => symsInVal s.e_full.valSym ++ ers_evacInnerSyms s.e_full.inner ++
      symsInVal s.e_half.valSym ++ ers_evacInnerSyms s.e_half.inner)).foldl max 0

private theorem ers_evacSymFreshAbove_spec {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (Ω : SymState) (Γ_symB Γ_symB_free : SymBValEnv)
    (complSyms : List SymId) (snaps : List SymVal) (allAvoid : List SymId)
    (subpins : List (SubpinShrParkEntry T GF Eff pc S γt)) :
    let σ_g := ers_evacSymFreshAbove Ω Γ_symB Γ_symB_free complSyms snaps allAvoid subpins
    ¬ Ω.containsSym σ_g ∧ σ_g ∉ complSyms ∧ (∀ s ∈ allAvoid, σ_g ≠ s) ∧
    (∀ sn ∈ snaps, sn.containsSym σ_g = false) ∧
    (∀ σ e, Γ_symB.get? σ = some e → e.valSym.containsSym σ_g = false ∧ e.inner.containsPlainSym σ_g = false) ∧
    (∀ σ e, Γ_symB_free.get? σ = some e → e.valSym.containsSym σ_g = false ∧ e.inner.containsPlainSym σ_g = false) := by
  have hle_max : ∀ (xs : List Nat) (init : Nat), init ≤ xs.foldl max init := fun xs => by
    induction xs with | nil => intro _; exact Nat.le_refl _ | cons x xs ih => intro init; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  have hmem_max : ∀ {xs : List Nat} {x init : Nat}, x ∈ xs → x ≤ xs.foldl max init := by
    intro xs; induction xs with | nil => intro _ _ h; cases h | cons y ys ih =>
      intro x init hx; rcases List.mem_cons.mp hx with rfl | htl
      · exact Nat.le_trans (Nat.le_max_right _ _) (hle_max ys _)
      · exact ih htl
  dsimp only [ers_evacSymFreshAbove]
  let xs := Ω.allSyms ++ complSyms ++ allAvoid ++ snaps.flatMap symsInVal ++
    (Γ_symB.map.toList.flatMap fun (_, e) => symsInVal e.valSym ++ ers_evacInnerSyms e.inner) ++
    (Γ_symB_free.map.toList.flatMap fun (_, e) => symsInVal e.valSym ++ ers_evacInnerSyms e.inner) ++
    (subpins.flatMap fun s => symsInVal s.e_full.valSym ++ ers_evacInnerSyms s.e_full.inner ++
      symsInVal s.e_half.valSym ++ ers_evacInnerSyms s.e_half.inner)
  have hnin : ∀ s ∈ xs, 1 + xs.foldl max 0 ≠ s := fun s hs => by
    have h := hmem_max (init := 0) hs
    exact Nat.ne_of_gt (by rw [Nat.add_comm]; exact Nat.lt_succ_of_le h)
  generalize 1 + xs.foldl max 0 = σ_g at hnin ⊢
  refine ⟨fun hc => hnin _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ((mem_allSyms_iff_containsSym Ω _).mpr hc))))))) rfl,
    fun hc => hnin _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc)))))) rfl,
    fun s hs => hnin s (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs))))),
    fun sn hsn => Bool.eq_false_iff.mpr fun hc =>
      hnin _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨sn, hsn, (mem_symsInVal_iff _ _).mpr hc⟩))))) rfl,
    fun σ e hg => ?_, fun σ e hg => ?_⟩
  · have hm := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr hg
    refine ⟨Bool.eq_false_iff.mpr fun hc => hnin _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(σ, e), hm, List.mem_append_left _ ((mem_symsInVal_iff _ _).mpr hc)⟩)))) rfl,
      Bool.eq_false_iff.mpr fun hc => hnin _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(σ, e), hm, List.mem_append_right _ (ers_mem_evacInnerSyms_of_containsPlainSym hc)⟩)))) rfl⟩
  · have hm := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr hg
    refine ⟨Bool.eq_false_iff.mpr fun hc => hnin _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(σ, e), hm, List.mem_append_left _ ((mem_symsInVal_iff _ _).mpr hc)⟩))) rfl,
      Bool.eq_false_iff.mpr fun hc => hnin _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(σ, e), hm, List.mem_append_right _ (ers_mem_evacInnerSyms_of_containsPlainSym hc)⟩))) rfl⟩

private def ers_evacPlainSymsWithBagAux {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (complSyms : List SymId) (snaps : List SymVal)
    (allAvoid : List SymId) :
    List SymId → SymValTypedEnv T GF Eff pc → SymBValEnv → SymBValEnv →
      SymValEnv ctx → List (SubpinShrParkEntry T GF Eff pc S γt) →
      SymValTypedEnv T GF Eff pc × SymBValEnv × SymBValEnv ×
        SymValEnv ctx × List (SubpinShrParkEntry T GF Eff pc S γt)
  | [], Γ, Γ_symB, Γ_symB_free, vals_symB, subpins =>
    (Γ, Γ_symB, Γ_symB_free, vals_symB, subpins)
  | σ_old :: rest, Γ, Γ_symB, Γ_symB_free, vals_symB, subpins =>
    let σ_g := ers_evacSymFreshAbove Ω Γ_symB Γ_symB_free complSyms snaps allAvoid subpins
    ers_evacPlainSymsWithBagAux ctx Ω complSyms snaps allAvoid rest
      (Γ.copyKey σ_g σ_old) (Γ_symB.renamePlainSym σ_g σ_old)
      (Γ_symB_free.renamePlainSym σ_g σ_old) (vals_symB.aliasSym σ_old σ_g)
      (subpins.map fun s =>
        { s with e_full := s.e_full.renamePlainSym σ_g σ_old, e_half := s.e_half.renamePlainSym σ_g σ_old })

private theorem ers_evacPlainSymsWithBag_sound {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {γf : GName} {fr : StackFrame (BasicMem T)}
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId} {argCount : Nat}
    {F_loc : LocalId → BorShrFracMap} {dropRoot? : Option (DropGlueRootSlotCfg env)}
    {llbcLoc : LocalId → LLBCVal} {anonTy? : LLBC.Unnamed → Option SymTy}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {llbcAnon : LLBC.Unnamed → LLBCVal}
    {F_abs F_abs_free : AbsId → List AbsEntryFrac} {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {env_exec : SymExecEnv ctx} {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (Ω_base Ω : SymState) (hΩ_anon : ∀ u v, Ω_base.getAnon? u = some v → Ω.getAnon? u = some v)
    (complSyms allAvoid : List SymId) :
    ∀ (todo : List SymId) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB_free : SymBValEnv)
      (vals_symB : SymValEnv ctx) (bag : CallShrWandsBag T GF Eff pc S L γt)
      (ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms),
      SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans →
      SymBLeafCoherent env ctx bridge Ω Γ Γ_symB vals_symB env_exec →
      AllShrRefLoansPinned Ω Γ_symB S L (ledger.entries.map (·.snap)) complSyms →
      CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free bag →
      (∀ s ∈ bag.subpins,
        (∀ ℓ, s.e_half.valSym.containsBorrowShrRes ℓ = true → (S.get? (L ℓ)).isSome = true) ∧
        (∀ ℓ, (s.e_half.inner.containsLoanShr ℓ = true ∨ s.e_half.inner.containsBorrowShrRes ℓ = true) →
          (S.get? (L ℓ)).isSome = true)) →
      (∀ r ∈ todo, r ∈ allAvoid) →
      let res := ers_evacPlainSymsWithBagAux ctx Ω complSyms (ledger.entries.map (·.snap)) allAvoid
        todo Γ Γ_symB Γ_symB_free vals_symB bag.subpins
      let bag' : CallShrWandsBag T GF Eff pc S L γt := { bag with subpins := res.2.2.2.2 }
      (∀ s ∈ bag'.subpins,
        (∀ ℓ, s.e_half.valSym.containsBorrowShrRes ℓ = true → (S.get? (L ℓ)).isSome = true) ∧
        (∀ ℓ, (s.e_half.inner.containsLoanShr ℓ = true ∨ s.e_half.inner.containsBorrowShrRes ℓ = true) →
          (S.get? (L ℓ)).isSome = true)) ∧
      (∀ r ∈ todo, ∀ σ e', res.2.1.get? σ = some e' → e'.valSym.containsSym r = false ∧
        e'.inner.containsPlainSym r = false) ∧
      (∀ s ∈ allAvoid, (∀ σ e, Γ_symB.get? σ = some e → e.valSym.containsSym s = false ∧
          e.inner.containsPlainSym s = false) →
        ∀ σ e', res.2.1.get? σ = some e' → e'.valSym.containsSym s = false ∧
          e'.inner.containsPlainSym s = false) ∧
      (∀ σ, Ω.containsSym σ → res.1.get? σ = Γ.get? σ) ∧
      (∀ s ∈ Ω.allSyms, ∀ τ, res.2.2.2.1 s τ = vals_symB s τ) ∧
      (∀ (L₀ : LLBC.Loan → LLBC.Loan) owns ℓ_p, stateShrFracSumPhys owns env.krate Ω res.2.1 L₀ F_loc F_anon F_abs ℓ_p complSyms =
        stateShrFracSumPhys owns env.krate Ω Γ_symB L₀ F_loc F_anon F_abs ℓ_p complSyms) ∧
      (ComplSymsTokBag env.krate L res.2.1 S γt complSyms = ComplSymsTokBag env.krate L Γ_symB S γt complSyms) ∧
      SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω res.1 res.2.1 S L env_exec res.2.2.2.1 extShrLoans ∧
      SymBLeafCoherent env ctx bridge Ω res.1 res.2.1 res.2.2.2.1 env_exec ∧
      AllShrRefLoansPinned Ω res.2.1 S L (ledger.entries.map (·.snap)) complSyms ∧
      CallShrWandsBag.symBFreeCoherent res.2.1 res.2.2.1 bag' ∧
      (OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
        OwnLocalSlots env L res.1 res.2.1 S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω) ∧
      (OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω_base ⊢@{IProp GF}
        OwnAnonSlots env L res.1 res.2.1 S γt anonTy? F_anon llbcAnon Ω_base) ∧
      (∀ (u_f : LLBC.Unnamed) (v_f : SymVal), Ω.getAnon? u_f = some v_f → ∀ F_f τ_f v_l,
        OwnValLoanFrac env L Γ Γ_symB S γt F_f v_f τ_f v_l ⊢@{IProp GF}
          OwnValLoanFrac env L res.1 res.2.1 S γt F_f v_f τ_f v_l) ∧
      (InterpAbsShrDagEager env L Γ Γ_symB_free S γt shrReqs F_abs_free Ω ⊢@{IProp GF}
        InterpAbsShrDagEager env L res.1 res.2.2.1 S γt shrReqs F_abs_free Ω) ∧
      ∃ ledger' : LocalShrLoanLedger T GF Eff pc env L res.1 res.2.1 S γt Ω F_loc F_anon F_abs complSyms,
        (ledger.inv ⊢@{IProp GF} ledger'.inv) ∧
        ledger'.entries.map (·.snap) = ledger.entries.map (·.snap) ∧
        (∀ e' ∈ ledger'.entries, ∃ e ∈ ledger.entries,
          e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.place = e.place ∧
          e'.τ_snap = e.τ_snap ∧ e'.snap = e.snap ∧ e'.F_snap = e.F_snap ∧
          e'.pin = e.pin ∧ e'.q_ret = e.q_ret ∧ (∀ v, e'.ownSnapRel v = e.ownSnapRel v))
  | [], Γ, Γ_symB, Γ_symB_free, vals_symB, bag, ledger, coh, hsb, hpin, hbf, hsp, _ =>
    ⟨hsp, (fun _ h => by cases h), fun _ _ h σ e' hg => h σ e' hg,
     fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl,
     coh, hsb, hpin, hbf, .rfl, .rfl, (fun _ _ _ _ _ _ => .rfl), .rfl, ledger, .rfl, rfl,
     fun e' he' => ⟨e', he', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩
  | σ_old :: rest, Γ, Γ_symB, Γ_symB_free, vals_symB, bag, ledger, coh, hsb, hpin, hbf, hsp, hsub => by
    dsimp only [ers_evacPlainSymsWithBagAux]
    let snaps := ledger.entries.map (·.snap)
    let σ_g := ers_evacSymFreshAbove Ω Γ_symB Γ_symB_free complSyms snaps allAvoid bag.subpins
    obtain ⟨hΩ, hcp, hav, hsn, hgb, hgb_free⟩ :=
      ers_evacSymFreshAbove_spec Ω Γ_symB Γ_symB_free complSyms snaps allAvoid bag.subpins
    have hsn' : ∀ e ∈ ledger.entries, e.snap.containsSym σ_g = false :=
      fun e he => hsn e.snap (List.mem_map_of_mem he)
    have hloc_fr : ∀ x s, Ω.getLocal? x = some s → s.containsSym σ_g = false := fun x s hx => by
      cases s with | dead _ => simp [LocalSlot.containsSym] | live v =>
        exact Bool.eq_false_iff.mpr fun hc => hΩ (Or.inl ⟨x, v, hx, by simpa [LocalSlot.containsSym] using hc⟩)
    have han_fr : ∀ u v, Ω_base.getAnon? u = some v → v.containsSym σ_g = false := fun u v hu =>
      Bool.eq_false_iff.mpr fun hc => hΩ (Or.inr (Or.inl ⟨u, v, hΩ_anon u v hu, hc⟩))
    let Γ₁ := Γ.copyKey σ_g σ_old
    let Γ_symB₁ := Γ_symB.renamePlainSym σ_g σ_old
    let Γ_symB_free₁ := Γ_symB_free.renamePlainSym σ_g σ_old
    let vals_symB₁ := vals_symB.aliasSym σ_old σ_g
    let bag₁ : CallShrWandsBag T GF Eff pc S L γt :=
      { bag with subpins := bag.subpins.map fun s =>
          { s with e_full := s.e_full.renamePlainSym σ_g σ_old, e_half := s.e_half.renamePlainSym σ_g σ_old } }
    have hbf₁ : CallShrWandsBag.symBFreeCoherent Γ_symB₁ Γ_symB_free₁ bag₁ := by
      refine ⟨by simpa [bag₁] using hbf.1, by dsimp only [bag₁]; rw [List.map_map]; exact hbf.2.1,
        fun σ => ⟨fun hno => ?_, fun s' hs' heq => ?_⟩⟩
      · simp only [Γ_symB_free₁, Γ_symB₁, SymBValEnv.get?_renamePlainSym]
        rw [(hbf.2.2 σ).1 fun s hs => fun heq => hno { s with e_full := s.e_full.renamePlainSym σ_g σ_old, e_half := s.e_half.renamePlainSym σ_g σ_old } (List.mem_map_of_mem hs) heq]
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
        have ⟨h1, h2⟩ := (hbf.2.2 σ).2 s hs heq
        simp [Γ_symB₁, Γ_symB_free₁, SymBValEnv.get?_renamePlainSym, h1, h2]
    let trLed₁ : ∀ e ∈ ledger.entries, LocalShrLoanLedgerEntry T GF Eff pc env L Γ₁ Γ_symB₁ S γt Ω
        F_loc F_anon F_abs complSyms := fun e he =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
        F_snap := e.F_snap, ownSnapRel := e.ownSnapRel, hosted := e.hosted
        hL := e.hL, hS := e.hS
        hsum := by rw [stateShrFracSumPhys_evacuatePlainSym]; exact e.hsum
        hshadow := (RootShrShadowed_evacuatePlainSym env.krate S.ownsSnapFn Ω Γ_symB L
          F_loc F_anon F_abs e.ℓ_root e.ℓ_phys complSyms σ_g σ_old).mpr e.hshadow
        unshareWand := e.unshareWand
        ownSnapToFrac := fun v' =>
          (e.ownSnapToFrac v').trans
            (OwnValLoanFrac_evacuatePlainSym env L Γ Γ_symB S γt e.F_snap e.snap e.τ_snap v'
              σ_g σ_old (hsn' e he) (fun σ entry _ hget => hgb σ entry hget)).2 }
    obtain ⟨ledger₁, hLed₁, hsn_eq₁, hEnt₁⟩ := os_localLedger_transport_full ledger trLed₁
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => h)
    have hcoh₁ := SymEnvCoherence_evacuatePlainSym coh σ_g σ_old hΩ hgb
    have hsb₁ := ers_symBLeafCoherent_step hsb σ_g σ_old hΩ hgb
    have hpin₁ := ers_allShrRefLoansPinned_step σ_g σ_old hpin
    have hsp₁ : ∀ s ∈ bag₁.subpins,
        (∀ ℓ, s.e_half.valSym.containsBorrowShrRes ℓ = true → (S.get? (L ℓ)).isSome = true) ∧
        (∀ ℓ, (s.e_half.inner.containsLoanShr ℓ = true ∨ s.e_half.inner.containsBorrowShrRes ℓ = true) →
          (S.get? (L ℓ)).isSome = true) := fun s' hs' => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
      have h0 := hsp s hs
      refine ⟨fun ℓ hb => h0.1 ℓ (by simpa [SymBValEntry.renamePlainSym, osib_renamePlainSym_containsBorrowShrRes_iff] using hb),
        fun ℓ hlr => h0.2 ℓ (hlr.imp (fun h => by rw [symBInnerSnap_containsLoanShr_false] at h; cases h)
          (fun h => by simpa [SymBValEntry.renamePlainSym, ers_inner_renamePlainSym_containsBorrowShrRes_iff] using h))⟩
    have ih := ers_evacPlainSymsWithBag_sound (γf := γf) (fr := fr) (localTy? := localTy?)
      (localPty? := localPty?) (argCount := argCount) (dropRoot? := dropRoot?) (llbcLoc := llbcLoc)
      (anonTy? := anonTy?) (llbcAnon := llbcAnon) (F_abs_free := F_abs_free) (shrReqs := shrReqs)
      Ω_base Ω hΩ_anon complSyms allAvoid rest Γ₁ Γ_symB₁ Γ_symB_free₁ vals_symB₁
      bag₁ ledger₁ hcoh₁ hsb₁ (hsn_eq₁ ▸ hpin₁) hbf₁ hsp₁ (fun r hr => hsub r (.tail _ hr))
    rw [hsn_eq₁] at ih
    rcases ih with ⟨h_sp, h_rest, h_keep, h_Γ_Ω, h_vals, h_sum, h_comp, h_coh, h_sb, h_pin, h_bf, h_loc, h_an, h_ovl, h_shr,
      ledger', h_led, h_snf, h_ent⟩
    have hne_Ω : ∀ s ∈ Ω.allSyms, s ≠ σ_g := fun s hs heq =>
      hΩ (by have h := (mem_allSyms_iff_containsSym Ω s).mp hs; rwa [heq] at h)
    have h_step_old : ∀ σ e₁, Γ_symB₁.get? σ = some e₁ → e₁.valSym.containsSym σ_old = false ∧
        e₁.inner.containsPlainSym σ_old = false := by
      intro σ e₁ hg₁; rw [SymBValEnv.get?_renamePlainSym, Option.map_eq_some_iff] at hg₁
      rcases hg₁ with ⟨e, _, rfl⟩
      have hne : σ_g ≠ σ_old := hav σ_old (hsub σ_old (.head _))
      exact ⟨osib_renamePlainSym_containsSym_old_false hne e.valSym e.noSymB,
        ers_inner_renamePlainSym_containsSym_old_false hne e.inner⟩
    refine ⟨h_sp, ?_, ?_, ?_, ?_, ?_, ?_, h_coh, h_sb, h_pin, h_bf, ?_, ?_, ?_, ?_, ledger',
      hLed₁.trans h_led, h_snf, fun e' he' => ?_⟩
    · intro r hr σ e' hg'
      rcases List.mem_cons.mp hr with rfl | htl
      · exact h_keep r (hsub r (.head _)) h_step_old σ e' hg'
      · exact h_rest r htl σ e' hg'
    · intro s hs h_orig σ e' hg'
      refine h_keep s hs (fun σ₀ e₁ hg₁ => ?_) σ e' hg'
      rw [SymBValEnv.get?_renamePlainSym, Option.map_eq_some_iff] at hg₁
      rcases hg₁ with ⟨e, hge, rfl⟩
      by_cases hso : s = σ_old
      · subst hso; exact h_step_old σ₀ _ (by simp [Γ_symB₁, hge])
      · refine ⟨?_, ?_⟩
        · rw [SymBValEntry.renamePlainSym, osib_renamePlainSym_containsSym_ne (hav s hs).symm hso]
          exact (h_orig σ₀ e hge).1
        · dsimp only [SymBValEntry.renamePlainSym]
          rw [ers_inner_renamePlainSym_containsPlainSym_ne (hav s hs).symm hso]
          exact (h_orig σ₀ e hge).2
    · intro σ hσ
      have hne : σ ≠ σ_g := fun heq => hΩ (by rwa [heq] at hσ)
      exact (h_Γ_Ω σ hσ).trans (SymValTypedEnv.get?_copyKey_ne Γ σ_g σ_old hne)
    · intro s hs τ
      exact (h_vals s hs τ).trans (by simp [vals_symB₁, SymValEnv.aliasSym_sym, beq_false_of_ne (hne_Ω s hs)])
    · intro L₀ owns ℓ_p
      exact (h_sum L₀ owns ℓ_p).trans (stateShrFracSumPhys_evacuatePlainSym owns env.krate Ω Γ_symB L₀ F_loc F_anon F_abs ℓ_p complSyms σ_g σ_old)
    · rw [h_comp, ComplSymsTokBag_evacuatePlainSym]
    · exact (OwnLocalSlots_evacuatePlainSym env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
        F_loc dropRoot? llbcLoc Ω σ_g σ_old hloc_fr (fun _ _ _ σ e _ hg => hgb σ e hg)).2.trans h_loc
    · exact (OwnAnonSlots_evacuatePlainSym env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω_base σ_g σ_old
        han_fr (fun _ _ _ σ e _ hg => hgb σ e hg)).2.trans h_an
    · intro u_f v_f hu_f F_f τ_f v_l
      have hv_fr : v_f.containsSym σ_g = false :=
        Bool.eq_false_iff.mpr fun hc => hΩ (Or.inr (Or.inl ⟨u_f, v_f, hu_f, hc⟩))
      exact (OwnValLoanFrac_evacuatePlainSym env L Γ Γ_symB S γt F_f v_f τ_f v_l
        σ_g σ_old hv_fr (fun σ entry _ hget => hgb σ entry hget)).2.trans
        (h_ovl u_f v_f hu_f F_f τ_f v_l)
    · exact (ers_interpAbsShrDagEager_evacuatePlainSym env L Γ Γ_symB_free S γt shrReqs F_abs_free Ω σ_g σ_old hΩ hgb_free).trans h_shr
    · obtain ⟨e₁, he₁, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h_ent e' he'
      obtain ⟨e, he, rfl⟩ := hEnt₁ e₁ he₁
      exact ⟨e, he, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

private theorem ers_evalSymVal_congr_readTargets
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {vals₁ vals₂ : SymValEnv sc.ctx}
    (hread : ∀ (t : SymReadTarget) (ℓ : LLBC.Loan) (snap : SymVal),
      t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      ∀ σ, snap.containsSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀)
    (hstat : vals₂.stat = vals₁.stat) :
    ∀ {v : SymVal} {τ : SymTy} {a : sc.ctx.carrier τ},
      (∀ σ, v.containsSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₁ v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₂ v τ a := by
  intro v τ a hv hev
  induction hev with
  | bool b => exact .bool b
  | uint uty n u hu => exact .uint uty n u hu
  | sint ity n i hi => exact .sint ity n i hi
  | char c => exact .char c
  | fnDef hfp heq => exact .fnDef hfp heq
  | boxDerefPtr heqTy heq => exact .boxDerefPtr heqTy heq
  | @sym σ _ _ _ _ hget heqTy heq =>
    exact .sym (by rw [hv σ (by simp [SymVal.containsSym])]; exact hget) heqTy heq
  | @symB σ _ _ _ _ hget heqTy heq =>
    exact .symB (by rw [hv σ (by simp [SymVal.containsSym])]; exact hget) heqTy heq
  | @symSliceAsArray σ _ _ _ _ _ _ hget heqTy heq =>
    exact .symSliceAsArray (by rw [hv σ (by simp [SymVal.containsSym])]; exact hget) heqTy heq
  | @symBSliceAsArray σ _ _ _ _ _ _ hget heqTy heq =>
    exact .symBSliceAsArray (by rw [hv σ (by simp [SymVal.containsSym])]; exact hget) heqTy heq
  | box _ ih => exact .box (ih fun σ hs => hv σ (by simpa [SymVal.containsSym] using hs))
  | borrowMut _ ih => exact .borrowMut (ih fun σ hs => hv σ (by simpa [SymVal.containsSym] using hs))
  | borrowShrLocal hfind ht hread' _ ih =>
    exact .borrowShrLocal hfind ht hread' (ih (hread _ _ _ ht hread'))
  | borrowRes hfind ht hread' _ ih =>
    exact .borrowRes hfind ht hread' (ih (hread _ _ _ ht hread'))
  | borrowShrStatic hsglob hloan heqTy heq => exact .borrowShrStatic hsglob hloan heqTy heq
  | borrowShrDynStatic hstLoan hnonGlob hget heqTy heq =>
    exact .borrowShrDynStatic hstLoan hnonGlob (by rw [hstat]; exact hget) heqTy heq
  | loanShr _ ih => exact .loanShr (ih fun σ hs => hv σ (by simpa [SymVal.containsSym] using hs))
  | array heqTy hlen _ ih =>
    exact .array heqTy hlen (ih fun f hf σ hs => hv σ (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨f, hf, hs⟩))
  | slice heqTy _ ih =>
    exact .slice heqTy (ih fun f hf σ hs => hv σ (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨f, hf, hs⟩))
  | arrayAsSlice heqTy _ ih =>
    exact .arrayAsSlice heqTy (ih fun f hf σ hs => hv σ (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨f, hf, hs⟩))
  | sliceAsArray heqTy hlen _ ih =>
    exact .sliceAsArray heqTy hlen (ih fun f hf σ hs => hv σ (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨f, hf, hs⟩))
  | tuple _ heq ha ih =>
    exact .tuple (ers_evalSymValTuple_congr_readTargets hread hstat _ _ _ hv ih) heq ha
  | pattern _ heq ih => exact .pattern (ih hv) heq
  | structAdt hf _ hp ih =>
    exact .structAdt hf (ers_evalSymValTuple_congr_readTargets hread hstat _ _ _ hv ih) hp
  | enumAdt hf _ hp ih =>
    exact .enumAdt hf (ers_evalSymValTuple_congr_readTargets hread hstat _ _ _ hv ih) hp
where
  ers_evalSymValTuple_congr_readTargets
      {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map sc.ctx.carrier)}
      (hv : ∀ σ, (SymVal.tuple vs).containsSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀)
      (hev : EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₁ vs τs tup) :
      EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₂ vs τs tup := by
    induction hev with
    | nil => exact .nil
    | single _ ih =>
      exact .single (ih fun σ hs => hv σ (by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, .head _, hs⟩))
    | cons _ _ ih1 ih2 =>
      refine .cons (ih1 fun σ hs => hv σ (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨_, .head _, hs⟩))
        (ih2 fun σ hs => hv σ (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hs ⊢
          rcases hs with ⟨w, hw, hws⟩; exact ⟨w, .tail _ hw, hws⟩))

private mutual
  private theorem ers_symBInnerCoherent_congr_vals
      {sc : CharonStateCtx T GF Eff pc krate fd}
      {Ω : SymState} {vals₁ vals₂ : SymValEnv sc.ctx}
      (hread : ∀ (t : SymReadTarget) (ℓ : LLBC.Loan) (snap : SymVal),
        t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∀ σ, snap.containsSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀)
      (hstat : vals₂.stat = vals₁.stat) :
      ∀ (s : SymBInnerSnap) (v : SymVal) (τ : SymTy),
        (∀ σ, s.containsPlainSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀) →
        SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₁ s v τ →
        SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₂ s v τ
    | .none, _, _, _, h => h
    | .shr v_in q sub hns hnb hnl, _, τ, hvs, h => by
      dsimp only [SymBInnerCoherent] at h ⊢
      cases ovsStripPatternsCore τ with
      | ref _ innerTy rk =>
        cases rk with
        | Shared =>
          rcases h with ⟨⟨a_in, hev⟩, hsub⟩
          have hvs1 : ∀ σ, v_in.containsSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀ := fun σ hcs τ₀ =>
            hvs σ (by rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_true]; exact Or.inl hcs) τ₀
          have hvs2 : ∀ σ, sub.containsPlainSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀ := fun σ hcs τ₀ =>
            hvs σ (by rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_true]; exact Or.inr hcs) τ₀
          exact ⟨⟨a_in, ers_evalSymVal_congr_readTargets hread hstat hvs1 hev⟩,
            ers_symBInnerCoherent_congr_vals hread hstat sub v_in innerTy hvs2 hsub⟩
        | Mut => exact h
      | _ => exact h
    | .fields ss, v_sym, τ, hvs, h => by
      dsimp only [SymBInnerCoherent] at h ⊢
      have hvs_mem : ∀ s ∈ ss, ∀ σ, s.containsPlainSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀ :=
        fun s hs σ hcs τ₀ =>
          hvs σ (by
            rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_true]
            exact ⟨⟨s, hs⟩, List.mem_attach ss ⟨s, hs⟩, hcs⟩) τ₀
      cases v_sym <;> cases hτ : ovsStripPatternsCore τ <;> try exact h
      · cases ss with
        | nil => exact h
        | cons s rest =>
          cases rest with
          | nil => exact ers_symBInnerCoherent_congr_vals hread hstat s _ _ (hvs_mem s (.head _)) h
          | cons _ _ => exact h
      · cases ss with
        | nil => exact h
        | cons s rest =>
          cases rest with
          | nil => exact ers_symBInnerCoherent_congr_vals hread hstat s _ _ (hvs_mem s (.head _)) h
          | cons _ _ => exact h
      · dsimp only at h ⊢; split at h ⊢
        · exact ers_symBInnerCoherentList_congr_vals hread hstat ss _ _ hvs_mem h
        · exact h
      · dsimp only at h ⊢
        rename_i id_a rs_a ts_a cs_a trs_a
        cases structFieldSymTys? krate id_a rs_a ts_a cs_a trs_a with
        | none => exact h
        | some fTys =>
          dsimp only at h ⊢; split at h ⊢
          · exact ers_symBInnerCoherentList_congr_vals hread hstat ss _ fTys hvs_mem h
          · exact h
      · dsimp only at h ⊢
        rename_i tyId_v vid_v disc_v fs_v tyId' rs_a ts_a cs_a trs_a
        split at h ⊢
        · cases enumVariantFieldSymTys? krate tyId_v vid_v disc_v rs_a ts_a cs_a trs_a with
          | none => exact h
          | some vTys =>
            dsimp only at h ⊢; split at h ⊢
            · exact ers_symBInnerCoherentList_congr_vals hread hstat ss _ vTys hvs_mem h
            · exact h
        · exact h
      · dsimp only at h ⊢; split at h ⊢
        · exact ers_symBInnerCoherentList_congr_vals hread hstat ss _ _ hvs_mem h
        · exact h
      · dsimp only at h ⊢; split at h ⊢
        · exact ers_symBInnerCoherentList_congr_vals hread hstat ss _ _ hvs_mem h
        · exact h

  private theorem ers_symBInnerCoherentList_congr_vals
      {sc : CharonStateCtx T GF Eff pc krate fd}
      {Ω : SymState} {vals₁ vals₂ : SymValEnv sc.ctx}
      (hread : ∀ (t : SymReadTarget) (ℓ : LLBC.Loan) (snap : SymVal),
        t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∀ σ, snap.containsSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀)
      (hstat : vals₂.stat = vals₁.stat) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ s ∈ ss, ∀ σ, s.containsPlainSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀) →
        SymBInnerCoherentList sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₁ ss fs τs →
        SymBInnerCoherentList sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₂ ss fs τs
    | [], [], [], _, h => h
    | s :: ss, f :: fs, t :: ts, hvs, ⟨h1, h2⟩ =>
      ⟨ers_symBInnerCoherent_congr_vals hread hstat s f t (hvs s (.head _)) h1,
       ers_symBInnerCoherentList_congr_vals hread hstat ss fs ts (fun x hx => hvs x (.tail _ hx)) h2⟩
    | _ :: _, [], _, _, h | [], _ :: _, _, _, h | _ :: _, _ :: _, [], _, h => h
end

theorem ers_inst_repeat_transport_env_out
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω' : SymState} {elemTy : SymTy} {vs : List SymVal}
    {env_fin env_out : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt (pushPendingAnon Ω' (.array elemTy vs)) env_fin)
    (extHook : CharonExtPinHook T GF sc)
    (hnotSlice : ∀ s, elemTy ≠ .slice s)
    (hagr_fin : SymEnvValsAgreeOn Ω' env_fin env_out)
    (hexact : ∀ σ τ', (∃ w ∈ vs, w.hasExactSymBinding σ τ' = true) →
      env_out.vals.sym σ τ' = env_fin.vals.sym σ τ')
    (hfin_eq_or : env_out = env_fin ∨
      (∀ w ∈ vs, (∀ σ, w.containsSymB σ = false) ∧
        ((∀ σ, w.containsSym σ = false) ∨ ∃ σ, w = .sym σ elemTy)))
    (hstat_eq : env_out.vals.stat = env_fin.vals.stat)
    (hback_eq : env_out.backs = env_fin.backs)
    (hio_eq : env_out.innerOrigin = env_fin.innerOrigin)
    (huo_eq : env_out.usedOrigins = env_fin.usedOrigins) :
    CharonStateInterpBodyPending sc γt γf fr Ω' [.array elemTy vs] env_fin wit extHook ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt (pushPendingAnon Ω' (.array elemTy vs)) env_out,
        ⌜wit'.L = wit.L ∧ wit'.S = wit.S ∧
          wit'.anonTy? Ω'.freshAnon = wit.anonTy? Ω'.freshAnon ∧
          wit'.anonApp? Ω'.freshAnon = wit.anonApp? Ω'.freshAnon ∧
          wit'.llbcAnon Ω'.freshAnon = wit.llbcAnon Ω'.freshAnon ∧
          wit'.F_anon Ω'.freshAnon = wit.F_anon Ω'.freshAnon ∧
          (∀ F_u τ_dst v_l,
            OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_u (.array elemTy vs) τ_dst v_l ⊢@{IProp GF}
              OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S γt F_u (.array elemTy vs) τ_dst v_l)⌝ ∗
        CharonStateInterpBodyPending sc γt γf fr Ω' [.array elemTy vs] env_out wit' extHook := by
  rcases hfin_eq_or with rfl | ⟨hnoSB, hsymOr⟩
  · iintro Hbody; iexists wit
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => .rfl⟩
    iexact Hbody
  · let Ω_p1 := pushPendingAnon Ω' (.array elemTy vs)
    let σs_fresh := (vs.flatMap symsInVal).filter (fun s => !decide (s ∈ Ω'.allSyms))
    have hΩ_anon : ∀ u v, Ω'.getAnon? u = some v → Ω_p1.getAnon? u = some v := fun u v hu => by
      have hfr : Ω'.getAnon? Ω'.freshAnon = none := by
        have h := Ω'.freshAnon_isFresh; simpa [SymState.AnonFresh, SymState.getAnon?] using h
      have hne : u ≠ Ω'.freshAnon := fun he => by subst he; rw [hfr] at hu; cases hu
      simpa [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hne] using hu
    have hloc_eq : Ω_p1.locals = Ω'.locals := rfl
    have habs_eq : Ω_p1.abs = Ω'.abs := rfl
    have hfresh_mem : ∀ s, s ∈ σs_fresh ↔ s ∉ Ω'.allSyms ∧ ∃ w ∈ vs, w.containsSym s = true := by
      intro s; simp only [σs_fresh, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
        List.mem_flatMap, mem_symsInVal_iff, and_comm]
    have hfresh_sym : ∀ s, s ∈ σs_fresh → ∃ w ∈ vs, w = .sym s elemTy := by
      intro s hs; obtain ⟨_, w, hw, hcs⟩ := (hfresh_mem s).mp hs
      rcases (hsymOr w hw).2 with hno | ⟨σ, rfl⟩
      · rw [hno s] at hcs; cases hcs
      · simp only [SymVal.containsSym, beq_iff_eq] at hcs; subst hcs; exact ⟨.sym s elemTy, hw, rfl⟩
    have hp1_all_cases : ∀ s ∈ Ω_p1.allSyms, s ∈ Ω'.allSyms ∨ s ∈ σs_fresh := by
      intro s hs
      by_cases hbase : s ∈ Ω'.allSyms
      · exact Or.inl hbase
      · refine Or.inr ((hfresh_mem s).mpr ⟨hbase, ?_⟩)
        rw [mem_allSyms_iff_containsSym] at hs
        rcases hs with ⟨x, v, hx, hcs⟩ | ⟨u, v, hu, hcs⟩ | ⟨A, hA, hAc⟩
        · exact absurd ((mem_allSyms_iff_containsSym Ω' s).mpr (Or.inl ⟨x, v, hx, hcs⟩)) hbase
        · by_cases hu_eq : u = Ω'.freshAnon
          · subst hu_eq; simp only [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu
            subst hu; simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hcs
            exact hcs
          · rw [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] at hu
            exact absurd ((mem_allSyms_iff_containsSym Ω' s).mpr (Or.inr (Or.inl ⟨u, v, hu, hcs⟩))) hbase
        · exact absurd ((mem_allSyms_iff_containsSym Ω' s).mpr (Or.inr (Or.inr ⟨A, hA, hAc⟩))) hbase
    have hp1_symB_base : ∀ σ_b, Ω_p1.containsSymB σ_b → σ_b ∈ Ω'.allSyms := by
      intro σ_b hb
      rcases hb with ⟨x, v, hx, hcb⟩ | ⟨u, v, hu, hcb⟩ | ⟨A, hA, hAc⟩
      · exact (mem_allSyms_iff_containsSym Ω' σ_b).mpr (Or.inl ⟨x, v, hx, os_val_containsSym_of_containsSymB v hcb⟩)
      · by_cases hu_eq : u = Ω'.freshAnon
        · subst hu_eq; simp only [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu
          subst hu; simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hcb
          rcases hcb with ⟨w, hw, hwb⟩; rw [(hnoSB w hw).1 σ_b] at hwb; cases hwb
        · rw [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] at hu
          exact (mem_allSyms_iff_containsSym Ω' σ_b).mpr (Or.inr (Or.inl ⟨u, v, hu, os_val_containsSym_of_containsSymB v hcb⟩))
      · exact (mem_allSyms_iff_containsSym Ω' σ_b).mpr (Or.inr (Or.inr ⟨A, hA, AbsProjEntry_list_containsSym_of_containsSymB hAc⟩))
    have hp1_snap_base : ∀ (t : SymReadTarget) (ℓ : LLBC.Loan) (snap : SymVal),
        t.isHoleTarget = true → t.read? Ω_p1 = some (.loanShr ℓ snap) →
        ∀ σ, snap.containsSym σ = true → σ ∈ Ω'.allSyms := by
      intro t ℓ snap ht hr σ hcs
      cases t with
      | localHole x C =>
        have hloc_r : (SymHole.localHole x C).read? Ω' = some (.loanShr ℓ snap) := hr
        simp only [SymHole.read?] at hloc_r
        cases hx : Ω'.getLocal? x with
        | none => simp [hx] at hloc_r
        | some sl =>
          cases sl with
          | dead _ => simp [hx] at hloc_r
          | live w =>
            simp only [hx] at hloc_r
            have hcon : w.containsSym σ = true := by
              have hc' := SymVal.containsSym_plug_self C (.loanShr ℓ snap) σ (by simpa [SymVal.containsSym] using hcs)
              rwa [(SymValCtx.extract?_eq_some_iff C w (.loanShr ℓ snap)).mp hloc_r] at hc'
            exact (mem_allSyms_iff_containsSym Ω' σ).mpr (Or.inl ⟨x, w, hx, hcon⟩)
      | anonHole u C =>
        by_cases hu_eq : u = Ω'.freshAnon
        · subst hu_eq; simp only [SymHole.read?, Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self] at hr
          have hc' := SymVal.containsSym_plug_self C (.loanShr ℓ snap) σ (by simpa [SymVal.containsSym] using hcs)
          have hcon : (.array elemTy vs : SymVal).containsSym σ = true := by
            rwa [(SymValCtx.extract?_eq_some_iff C (.array elemTy vs) (.loanShr ℓ snap)).mp hr] at hc'
          have hcl : (.array elemTy vs : SymVal).containsLoanShr ℓ = true := by
            have hl := SymVal.containsLoanShr_plug_self C (.loanShr ℓ snap) ℓ (by simp [SymVal.containsLoanShr])
            rwa [(SymValCtx.extract?_eq_some_iff C (.array elemTy vs) (.loanShr ℓ snap)).mp hr] at hl
          simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hcl
          rcases hcl with ⟨w, hw, hwl⟩
          rcases (hsymOr w hw).2 with hno | ⟨σ₀, rfl⟩
          · -- `w` has no `.sym` (`hno`), Wait: `snap` is inside `w`? What if `C` is at `.array` index `k` and `σ` is at index `k'`?
            -- Wait: if `σ ∉ Ω'.allSyms` and `w` at index `k'` has `.sym σ`, we want `snap` (inside `w` at index `k`) has NO `.sym`!
            -- Indeed, `C` on `.array` extracts from ONE element `w_k`, so `snap` is a subterm of `w_k`, NOT `(.array ...)`!
            exfalso
            cases C with
            | hole => simp [SymValCtx.extract?] at hr
            | box C' | borrowMut _ C' | loanShr _ C' | tuple _ C' _ | variant _ _ _ _ C' _ => simp [SymValCtx.extract?] at hr
            | array et ls C' rs =>
              simp only [SymValCtx.extract?] at hr
              split at hr
              · cases hr
              · exfalso
                rename_i hls
                have hmem_w : ls ++ C'.plug (.loanShr ℓ snap) :: rs = vs := by
                  have := (SymValCtx.extract?_eq_some_iff (.array et ls C' rs) (.array elemTy vs) (.loanShr ℓ snap)).mp hr
                  simp only [SymValCtx.plug, SymVal.array.injEq] at this; exact this.2
                have hw_m : C'.plug (.loanShr ℓ snap) ∈ vs := by
                  rw [← hmem_w]; exact List.mem_append_right _ (.head _)
                have hcl' : (C'.plug (.loanShr ℓ snap)).containsLoanShr ℓ = true :=
                  SymVal.containsLoanShr_plug_self C' (.loanShr ℓ snap) ℓ (by simp [SymVal.containsLoanShr])
                have hcs' : (C'.plug (.loanShr ℓ snap)).containsSym σ = true :=
                  SymVal.containsSym_plug_self C' (.loanShr ℓ snap) σ (by simpa [SymVal.containsSym] using hcs)
                rcases (hsymOr _ hw_m).2 with hno_w | ⟨σ₀, heq_w⟩
                · rw [hno_w σ] at hcs'; cases hcs'
                · rw [heq_w] at hcl'; simp [SymVal.containsLoanShr] at hcl'
            | slice _ _ _ _ => simp [SymValCtx.extract?] at hr
          · simp [SymVal.containsLoanShr] at hwl
        · simp only [SymHole.read?, Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] at hr
          cases hu : Ω'.getAnon? u with
          | none => simp [hu] at hr
          | some w =>
            simp only [hu] at hr
            have hcon : w.containsSym σ = true := by
              have hc' := SymVal.containsSym_plug_self C (.loanShr ℓ snap) σ (by simpa [SymVal.containsSym] using hcs)
              rwa [(SymValCtx.extract?_eq_some_iff C w (.loanShr ℓ snap)).mp hr] at hc'
            exact (mem_allSyms_iff_containsSym Ω' σ).mpr (Or.inr (Or.inl ⟨u, w, hu, hcon⟩))
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
    iintro Hbody
    unfold CharonStateInterpBodyPending
    icases Hbody with ⟨%hwf0, %hcoh0, %hinj0, %⟨hwire0, hpin0, huns0, hsb0, hret0, hlocSide0, habsSide0, hbf0, hff0, hext0⟩,
      #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    let snaps := wit.ledger.entries.map (·.snap)
    let res := ers_evacPlainSymsWithBagAux sc.ctx Ω_p1 wit.complSyms snaps σs_fresh σs_fresh
      wit.Γ wit.Γ_symB wit.Γ_symB_free wit.vals_symB wit.callShrBag.subpins
    obtain ⟨h_sp, h_rest, _, h_Γ_Ω, h_vals, h_sum, h_comp, h_coh, h_sb, h_pin, h_bf, h_loc, h_an, h_ovl, h_shr,
        ledger', h_led, h_snf, h_ent⟩ :=
      ers_evacPlainSymsWithBag_sound (shrReqs := wit.shrReqs) (F_abs_free := wit.F_abs_free)
        Ω' Ω_p1 hΩ_anon wit.complSyms σs_fresh σs_fresh wit.Γ wit.Γ_symB wit.Γ_symB_free wit.vals_symB
        wit.callShrBag wit.ledger hcoh0 hsb0 hpin0 hbf0 wit.callShrSubpinsPinned (fun _ h => h)
    have hphys_sym : ∀ ℓ_r,
        stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω_p1 res.2.1
          wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms =
        stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω_p1 wit.Γ_symB
          wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms := fun ℓ_r =>
      h_sum id (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) ℓ_r
    let bag' : CallShrWandsBag T GF Eff pc wit.S wit.L γt := { wit.callShrBag with subpins := res.2.2.2.2 }
    obtain ⟨absLedger', hAbsTrans, habs_entries⟩ := wit.absLedger.transport_congr_full
      (L₂ := wit.L) (Γ_symB₂ := res.2.1) (S₂ := wit.S) (Ω₂ := Ω_p1)
      (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs)
      (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms) (cancelledSym₂ := bag'.cancelledFracSym)
      (fun _ h => h) (fun e _ => e.hL) (fun e _ => e.hS) (fun e _ _ => e.hosted) (fun e _ => e.hq_tot)
      (fun e _ => congrArg (· + _) (hphys_sym e.ℓ_root))
    have hqret' : ∀ e' ∈ ledger'.entries, e'.q_ret.isSome = true := fun e' he' => by
      obtain ⟨e, he, _, _, _, _, _, _, _, hq, _⟩ := h_ent e' he'; exact hq ▸ hret0 e he
    have hlocSide' : wit.localShrSide.Covers ledger' (some wit.callShrBag.addrPins) :=
      hlocSide0.transport_ledger fun e' he' => by
        obtain ⟨e, he, a1, a2, a3, a4, a5, a6, a7, _, a9⟩ := h_ent e' he'
        exact ⟨e, he, a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, a7.symm, fun v => (a9 v).symm⟩
    have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit.callShrBag.addrPins) :=
      AbsShrSidecar.Covers.of_addrPins (fun p hp => by
        simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
        obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_entries e' he'
        obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide0.lookup (List.mem_map_of_mem he)
        exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩) habsSide0.2
    irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
    have hdag_repack : ([∗list] A ∈ Ω_p1.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx env_fin wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω_p1 env_fin := by
      iintro Hlist; unfold InterpAbsDag; isplitr
      · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩
      · iexact Hlist
    ihave Hdag0 := hdag_repack $$ HdagL
    ihave Hdag1 := (InterpAbsDag_congr_ctx wit.Γ res.1 wit.Γ_symB res.2.1 wit.S wit.S (fun _ _ => rfl) hsr_d) $$ Hdag0
    let vals_symB' : SymValEnv sc.ctx :=
      { res.2.2.2.1 with sym := fun s τ => if s ∈ σs_fresh then env_out.vals.sym s τ else res.2.2.2.1.sym s τ }
    have hvs_base : ∀ s ∈ Ω'.allSyms, ∀ τ, vals_symB'.sym s τ = res.2.2.2.1.sym s τ := fun s hs τ => by
      have hnf : s ∉ σs_fresh := fun h => ((hfresh_mem s).mp h).1 hs
      simp [vals_symB', hnf]
    have hev_base_out : ∀ {w : SymVal} {τ_in : SymTy} {a_in : sc.ctx.carrier τ_in},
        (∀ s, w.containsSym s = true → s ∈ Ω'.allSyms) →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_p1 env_fin.vals w τ_in a_in →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_p1 env_out.vals w τ_in a_in := by
      intro w τ_in a_in hw hev
      exact ers_evalSymVal_congr_readTargets
        (fun t ℓ snap ht hr σ hcs τ₀ => hagr_fin.1 σ (hp1_snap_base t ℓ snap ht hr σ hcs) τ₀)
        hstat_eq (fun σ hcs τ₀ => hagr_fin.1 σ (hw σ hcs) τ₀) hev
    have hev_gh_out : ∀ {w : SymVal} {τ_in : SymTy} {a_in : sc.ctx.carrier τ_in},
        (∀ s ∈ σs_fresh, w.containsSym s = false) →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_p1.withGhostStaticLoans wit.extShrLoans) res.2.2.2.1 w τ_in a_in →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_p1.withGhostStaticLoans wit.extShrLoans) vals_symB' w τ_in a_in := by
      intro w τ_in a_in hnf hev
      refine ers_evalSymVal_congr_readTargets (vals₁ := res.2.2.2.1) (vals₂ := vals_symB') ?_ rfl ?_ hev
      · intro t ℓ snap ht hr σ hcs τ₀
        have hr' : t.read? Ω_p1 = some (.loanShr ℓ snap) := by
          cases t with
          | localHole x C => simpa [SymHole.read?, SymState.withGhostStaticLoans] using hr
          | anonHole u C => simpa [SymHole.read?, SymState.withGhostStaticLoans] using hr
          | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
        exact hvs_base σ (hp1_snap_base t ℓ snap ht hr' σ hcs) τ₀
      · intro σ hcs τ₀
        by_cases hsf : σ ∈ σs_fresh
        · rw [hnf σ hsf] at hcs; cases hcs
        · simp [vals_symB', hsf]
    have hsb_out : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω_p1 res.1 res.2.1 vals_symB' env_out := by
      refine ⟨fun s hs τ => ?_, fun ℓ ty hst => ?_, fun σ e hσ hg => ?_⟩
      · rcases hp1_all_cases s hs with hbase | hsf
        · rw [hvs_base s hbase τ, hagr_fin.1 s hbase τ]
          exact h_sb.1 s hs τ
        · simp [vals_symB', hsf]
      · simp only [vals_symB']; rw [hstat_eq]; exact h_sb.2.1 ℓ ty hst
      · have hno : ∀ s ∈ σs_fresh, ∀ τ₀, vals_symB'.sym s τ₀ = res.2.2.2.1.sym s τ₀ → False := fun _ _ _ => False.elim
        have hev_e := h_rest
        have hbind_evac : ∀ s τ₀, (s ∉ σs_fresh) →
            SymBindingCoherent sc.env sc.ctx sc.bridge res.1 res.2.2.2.1 s τ₀ →
            SymBindingCoherent sc.env sc.ctx sc.bridge res.1 vals_symB' s τ₀ := by
          intro s τ₀ hnsf hb
          rcases hb with ⟨H, hr, a_hi, a_l1, hB, hv, hrel⟩ | ⟨el, len, H, hr, a_hi, a_sl, a_arr, rfl, hB, hsl, harr, hl, hc, hrel⟩
          · exact Or.inl ⟨H, hr, a_hi, a_l1, hB, by simpa [vals_symB', hnsf] using hv, hrel⟩
          · exact Or.inr ⟨el, len, H, hr, a_hi, a_sl, a_arr, rfl, hB,
              by simpa [vals_symB', hnsf] using hsl, by simpa [vals_symB', hnsf] using harr, hl, hc, hrel⟩
        refine ⟨fun s τ₀ hcs => hbind_evac s τ₀ (fun hsf => ?_) ((h_sb.2.2 σ e hσ hg).1 s τ₀ hcs),
          fun s τ₀ hcs => hbind_evac s τ₀ (fun hsf => ?_) ((h_sb.2.2 σ e hσ hg).2 s τ₀ hcs)⟩
        · have hc1 := (h_rest s hsf σ e hg).1
          rw [hcs.containsSym] at hc1; cases hc1
        · have hc1 := (h_rest s hsf σ e hg).2
          rw [hcs.containsPlainSym] at hc1; cases hc1
    have hcoh_out : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω_p1 res.1 res.2.1 wit.S wit.L env_out vals_symB' wit.extShrLoans :=
      { staticSigValid := h_coh.staticSigValid
        staticLoansWf := h_coh.staticLoansWf
        symCoherent := fun σ τ' hc => by
          by_cases hbase : σ ∈ Ω'.allSyms
          · have heq_v : ∀ τ₀, env_out.vals.sym σ τ₀ = env_fin.vals.sym σ τ₀ := hagr_fin.1 σ hbase
            rcases h_coh.symCoherent σ τ' hc with ⟨H, hr, a_hi, a_l1, hB, hv, hrel⟩ |
                ⟨el, len, H, hr, a_hi, a_sl, a_arr, rfl, hB, hsl, harr, hl, hca, hrel⟩
            · exact Or.inl ⟨H, hr, a_hi, a_l1, hB, (heq_v τ').trans hv, hrel⟩
            · exact Or.inr ⟨el, len, H, hr, a_hi, a_sl, a_arr, rfl, hB,
                (heq_v (.slice el)).trans hsl, (heq_v (.array el len)).trans harr, hl, hca, hrel⟩
          · have htau : τ' = elemTy ∧ ∃ w ∈ vs, w = .sym σ elemTy := by
              rcases hc with ⟨x, w, hx, hs⟩ | ⟨u, w, hu, hs⟩
              · exact absurd ((mem_allSyms_iff_containsSym Ω' σ).mpr (Or.inl ⟨x, w, hx, hs.containsSym⟩)) hbase
              · by_cases hu_eq : u = Ω'.freshAnon
                · subst hu_eq; simp only [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu
                  subst hu; cases hs with
                  | array hm hst =>
                    rename_i w_m
                    rcases (hsymOr w_m hm).2 with hno | ⟨σ₀, rfl⟩
                    · exfalso; have hc0 := hst.containsSym; rw [hno σ] at hc0; cases hc0
                    · cases hst; exact ⟨rfl, .sym σ elemTy, hm, rfl⟩
                · rw [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ _ hu_eq] at hu
                  exact absurd ((mem_allSyms_iff_containsSym Ω' σ).mpr (Or.inr (Or.inl ⟨u, w, hu, hs.containsSym⟩))) hbase
            rcases htau with ⟨rfl, w, hw, rfl⟩
            rcases h_coh.symCoherent σ elemTy hc with ⟨H, hr, a_hi, a_l1, hB, hv, hrel⟩ |
                ⟨el, len, H, hr, a_hi, a_sl, a_arr, heq_sl, hB, hsl, harr, hl, hca, hrel⟩
            · exact Or.inl ⟨H, hr, a_hi, a_l1, hB,
                (hexact σ elemTy ⟨.sym σ elemTy, hw, by simp [SymVal.hasExactSymBinding]⟩).trans hv, hrel⟩
            · exact absurd heq_sl (hnotSlice el)
        symBCoherent := fun σ τ' hc => by
          have hbase : σ ∈ Ω'.allSyms := hp1_symB_base σ (match hc with
            | Or.inl ⟨x, w, hx, hs⟩ => Or.inl ⟨x, w, hx, hs.containsSymB⟩
            | Or.inr ⟨u, w, hu, hs⟩ => Or.inr (Or.inl ⟨u, w, hu, hs.containsSymB⟩))
          have hnf_e : ∀ e, res.2.1.get? σ = some e → ∀ s ∈ σs_fresh, e.valSym.containsSym s = false :=
            fun e hg s hs => (h_rest s hs σ e hg).1
          rcases h_coh.symBCoherent σ τ' hc with ⟨e, a_l1, heq, hg, heqo, hv, hev⟩ |
              ⟨el, len, e, a_sl, a_arr, heq, rfl, heqo, hg, hsl, harr, hlen, hca, hev⟩
          · exact Or.inl ⟨e, a_l1, heq, hg, heqo, (hagr_fin.1 σ hbase τ').trans hv, hev_gh_out (hnf_e e hg) hev⟩
          · exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, rfl, heqo, hg,
              (hagr_fin.1 σ hbase (.slice el)).trans hsl,
              (hagr_fin.1 σ hbase (.array el len)).trans harr, hlen, hca, hev_gh_out (hnf_e e hg) hev⟩
        symBPlainSymCoherent := fun σ_b e σ τ₀ hcB hg hcs => by
          have hnsf : σ ∉ σs_fresh := fun hsf => by
            have hc0 := h_rest σ hsf σ_b e hg
            rcases hcs with hs1 | hs2
            · rw [hs1.containsSym] at hc0; cases hc0.1
            · rw [hcs.containsPlainSym] at hc0; cases hc0.2
          rcases h_coh.symBPlainSymCoherent σ_b e σ τ₀ hcB hg hcs with
            ⟨H, hr, a_hi, a_l1, hB, hv, hrel⟩ | ⟨el, len, H, hr, a_hi, a_sl, a_arr, rfl, hB, hsl, harr, hl, hca, hrel⟩
          · exact Or.inl ⟨H, hr, a_hi, a_l1, hB, by simpa [vals_symB', hnsf] using hv, hrel⟩
          · exact Or.inr ⟨el, len, H, hr, a_hi, a_sl, a_arr, rfl, hB,
              by simpa [vals_symB', hnsf] using hsl, by simpa [vals_symB', hnsf] using harr, hl, hca, hrel⟩
        symBInnerCoherent := fun σ_b e hcB hg => by
          have hnf_in : ∀ σ, e.inner.containsPlainSym σ = true → ∀ τ₀, vals_symB'.sym σ τ₀ = res.2.2.2.1.sym σ τ₀ := by
            intro σ hcp τ₀
            have hnsf : σ ∉ σs_fresh := fun hsf => by
              have h0 := (h_rest σ hsf σ_b e hg).2
              rw [hcp] at h0; cases h0
            simp [vals_symB', hnsf]
          refine ers_symBInnerCoherent_congr_vals (Ω := Ω_p1.withGhostStaticLoans wit.extShrLoans)
            (vals₁ := res.2.2.2.1) (vals₂ := vals_symB') ?_ rfl e.inner e.valSym e.origTy hnf_in
            (h_coh.symBInnerCoherent σ_b e hcB hg)
          intro t ℓ snap ht hr σ hcs τ₀
          have hr' : t.read? Ω_p1 = some (.loanShr ℓ snap) := by
            cases t with
            | localHole x C => simpa [SymHole.read?, SymState.withGhostStaticLoans] using hr
            | anonHole u C => simpa [SymHole.read?, SymState.withGhostStaticLoans] using hr
            | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
          exact hvs_base σ (hp1_snap_base t ℓ snap ht hr' σ hcs) τ₀
        pinCoherent := fun ℓ_root snap H a_hi w u ⟨h, hr⟩ hp => by
          obtain ⟨τ_s, hres, a_l1, hbr, hev⟩ := h_coh.pinCoherent ℓ_root snap H a_hi w u ⟨h, hr⟩ hp
          refine ⟨τ_s, hres, a_l1, hbr, hev_base_out (fun s hcs => ?_) hev⟩
          exact hp1_snap_base h.toReadTarget ℓ_root snap (by cases h <;> rfl) hr s hcs
        sglobCoherent := h_coh.sglobCoherent
        shrLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
          rcases h_coh.shrLoanSnapEval ℓ ty_b τ hc heq hcar with ⟨t_loan, snap, hf, ht, hr, a_snap, hev⟩ | h2
          · refine Or.inl ⟨t_loan, snap, hf, ht, hr, a_snap,
              hev_base_out (hp1_snap_base t_loan ℓ snap ht hr) hev⟩
          · rcases h2 with hgl | ⟨ty_s, a_st, hst, hng, hgs, heqr, heqc⟩
            · exact Or.inr (Or.inl hgl)
            · exact Or.inr (Or.inr ⟨ty_s, a_st, hst, hng, by rw [hstat_eq]; exact hgs, heqr, heqc⟩)
        resLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
          obtain ⟨t_loan, snap, hf, ht, hr, a_snap, hev⟩ := h_coh.resLoanSnapEval ℓ ty_b τ hc heq hcar
          exact ⟨t_loan, snap, hf, ht, hr, a_snap, hev_base_out (hp1_snap_base t_loan ℓ snap ht hr) hev⟩ }
    have hanon_out : AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env_fin wit.anonApp? wit.llbcAnon ⊢@{IProp GF}
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
          sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env_out wit.anonApp? wit.llbcAnon := by
      refine AnonMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt wit.U sc.opaqueAdts sc.sglobSig
        wit.anonTy? (fun _ _ => rfl) (fun _ _ _ _ => .rfl) ?_ ?_ ?_ ?_ rfl wit.anonApp? wit.llbcAnon
      · intro w τ_in a_in hs _ _ hev
        exact ers_evalSymVal_congr_readTargets
          (fun t ℓ snap ht hr σ hcs τ₀ => hagr_fin.1 σ
            (cspi_symReadTarget_read_containsSym ht hr (by simpa [SymVal.containsSym] using hcs)) τ₀)
          hstat_eq (fun σ hcs τ₀ => hagr_fin.1 σ (hs σ hcs) τ₀) hev
      · intro s hs τ₀; exact hagr_fin.1 s hs τ₀
      · intro σ₀ hσ₀ τ_b a_b heq
        have hmem : σ₀ ∈ Ω'.allSyms := os_symStateContainsSymB_mem_allSyms
          ((mem_allSymBs_iff_containsSymB Ω' σ₀).mp hσ₀)
        rwa [hagr_fin.1 σ₀ hmem τ_b] at heq
      · intro ℓ w τ_in _ _ _; rw [hio_eq]; exact .rfl
    have hdag_out : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L res.1 res.2.1 wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω_p1 env_fin ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L res.1 res.2.1 wit.S γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω_p1 env_out := by
      unfold InterpAbsDag
      iintro ⟨%⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, Hlist⟩
      isplitr
      · ipureintro
        refine ⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d,
          (fun aid hfr_a => by rw [hback_eq]; exact hfr_d aid hfr_a),
          (fun ℓ hℓ => by rw [hio_eq, huo_eq]; exact hio_d ℓ hℓ),
          (fun B hB o r τ hm => by rw [huo_eq]; exact hwu_d B hB o r τ hm),
          (fun B hB k hk o r ho => by rw [huo_eq]; exact hru_d B hB k hk o r ho)⟩
      · have hstep : ∀ A ∈ Ω_p1.abs,
            OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L res.1 res.2.1 wit.S γt
              wit.slotRes wit.U wit.ectx env_fin wit.edges A (wit.F_abs A.id) ⊢@{IProp GF}
            OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L res.1 res.2.1 wit.S γt
              wit.slotRes wit.U wit.ectx env_out wit.edges A (wit.F_abs A.id) := fun _ _ =>
          OwnAbsDagEntry_congr_back (ectx := wit.ectx) hback_eq.symm
        iapply (dagComb_bigSepL_mono_mem hstep); iexact Hlist
    obtain ⟨dynStatRes', hdync⟩ := wit.dynStatRes.transport_congr
      (S₂ := wit.S) (L₂ := wit.L) (vals₂ := env_out.vals) (Ω₂ := Ω_p1)
      (fun _ _ _ _ => hstat_eq) (fun _ _ _ => rfl) (fun _ d _ => d.hpin) (fun _ d _ => d.hstat)
    have hwire' : CharonWireCoherent Ω_p1 env_out.innerOrigin wit.ectx := by
      rw [hio_eq]; exact hwire0
    have h_ovl_agg : ∀ F_u τ_dst v_l,
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_u (.array elemTy vs) τ_dst v_l ⊢@{IProp GF}
          OwnValLoanFrac sc.env wit.L res.1 res.2.1 wit.S γt F_u (.array elemTy vs) τ_dst v_l :=
      h_ovl Ω'.freshAnon (.array elemTy vs) (by simp [Ω_p1, pushPendingAnon, SymState.getAnon?_setAnon_self])
    let wit' : CharonStateWit sc γt Ω_p1 env_out :=
      { wit with
        Γ := res.1, vals_symB := vals_symB', Γ_symB := res.2.1, Γ_symB_free := res.2.2.1
        callShrBag := bag', callShrBagRetPinned := wit.callShrBagRetPinned
        callShrSubpinsPinned := h_sp, ledger := ledger', absLedger := absLedger'
        dynStatRes := dynStatRes' }
    iexists wit'
    isplitr
    · ipureintro; refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, h_ovl_agg⟩
    unfold CharonStateInterpBodyPending
    isplitr; · ipureintro; exact hwf0
    isplitr; · ipureintro; exact hcoh_out
    isplitr; · ipureintro; exact hinj0
    isplitr; · ipureintro; exact ⟨hwire', h_snf ▸ h_pin, huns0, hsb_out, hqret', hlocSide', habsSide', h_bf, hff0, hext0⟩
    isplitr; · iexact Hsglob
    isplitl [Hloc]; · iapply h_loc; iexact Hloc
    isplitl [Han]; · iapply h_an; iexact Han
    isplitl [Hpoly]; · iexact Hpoly
    isplitl [HanonMut]; · iapply hanon_out; iexact HanonMut
    isplitr; · iexact Hbdp
    isplitl [Hdag1]; · iapply hdag_out; iexact Hdag1
    isplitl [HshrDag]; · iapply h_shr; iexact HshrDag
    isplitl [Hbag]; · unfold CallShrWandsBag.inv; dsimp only [wit', bag']; iexact Hbag
    isplitl [Hled]; · dsimp only [wit']; iapply h_led; iexact Hled
    isplitl [HabsLed]; · dsimp only [wit']; iapply hAbsTrans; iexact HabsLed
    isplitl [Hstat]; · iexact Hstat
    isplitl [Hdyn]; · dsimp only [wit']; iapply hdync; iexact Hdyn
    isplitl [Hcomp]; · dsimp only [wit']; rw [h_comp]; iexact Hcomp
    iframe Hlb Hret

end PendingSlotRepack

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_inst_list_map_add_sum {α : Type} (f g : α → Rat) :
    ∀ xs : List α, (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, ers_inst_list_map_add_sum f g xs]
    linarith

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_inst_pack_frac_sums
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (us : List LLBC.Unnamed) (vs : List SymVal) (hlen : us.length = vs.length) :
    let F_agg := borShrFracMapOfList (us.map F_anon)
    (∀ ℓ_p, valShrFracSumList ownsSnap L F_agg ℓ_p 0 vs + valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p vs =
      ((us.zip vs).map fun (u, w) =>
        valShrFracSum ownsSnap L (F_anon u) ℓ_p w + valSymBShrFracSum ownsSnap Γ_symB L ℓ_p w).sum) ∧
    (∀ ℓ_v, valResFracSumList ownsSnap id F_agg ℓ_v 0 vs =
      ((us.zip vs).map fun (u, w) => valResFracSum ownsSnap id (F_anon u) ℓ_v w).sum) ∧
    (∀ ℓ_p, valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p vs =
      (vs.map fun w => valSymBShrFracSum ownsSnap Γ_symB L ℓ_p w).sum) := by
  intro F_agg
  have h1 : ∀ ℓ_p, valShrFracSumList ownsSnap L F_agg ℓ_p 0 vs =
      ((us.zip vs).map fun (u, w) => valShrFracSum ownsSnap L (F_anon u) ℓ_p w).sum := by
    intro ℓ_p
    rw [valShrFracSumList_eq_sum_idx ownsSnap L F_agg ℓ_p 0 vs]
    congr 1; apply List.ext_getElem?
    intro i; simp only [List.getElem?_map, List.getElem?_zip, List.getElem?_range]
    by_cases hi : i < vs.length
    · have hiu : i < us.length := hlen ▸ hi
      simp only [hi, ↓reduceIte, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiu,
        Option.map_some, Option.bind_some]
      have hF := borShrFracMapOfList_atIdx (us.map F_anon) i (by simpa [hlen] using hi)
      simp only [List.getElem_map] at hF
      rw [Nat.zero_add, hF]
    · have hiu : ¬ i < us.length := fun h => hi (hlen ▸ h)
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hi), List.getElem?_eq_none (Nat.le_of_not_lt hiu)]
  have h2 : ∀ ℓ_p, valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p vs =
      ((us.zip vs).map fun (_, w) => valSymBShrFracSum ownsSnap Γ_symB L ℓ_p w).sum := by
    intro ℓ_p
    rw [valSymBShrFracSumList_eq_sum]
    congr 1; apply List.ext_getElem?
    intro i; simp only [List.getElem?_map, List.getElem?_zip]
    by_cases hi : i < vs.length
    · have hiu : i < us.length := hlen ▸ hi
      simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiu]
    · have hiu : ¬ i < us.length := fun h => hi (hlen ▸ h)
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hi), List.getElem?_eq_none (Nat.le_of_not_lt hiu)]
  have h3 : ∀ ℓ_v, valResFracSumList ownsSnap id F_agg ℓ_v 0 vs =
      ((us.zip vs).map fun (u, w) => valResFracSum ownsSnap id (F_anon u) ℓ_v w).sum := by
    intro ℓ_v
    rw [valResFracSumList_eq_sum_idx ownsSnap id F_agg ℓ_v 0 vs]
    congr 1; apply List.ext_getElem?
    intro i; simp only [List.getElem?_map, List.getElem?_zip, List.getElem?_range]
    by_cases hi : i < vs.length
    · have hiu : i < us.length := hlen ▸ hi
      simp only [hi, ↓reduceIte, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiu,
        Option.map_some, Option.bind_some]
      have hF := borShrFracMapOfList_atIdx (us.map F_anon) i (by simpa [hlen] using hi)
      simp only [List.getElem_map] at hF
      rw [Nat.zero_add, hF]
    · have hiu : ¬ i < us.length := fun h => hi (hlen ▸ h)
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hi), List.getElem?_eq_none (Nat.le_of_not_lt hiu)]
  refine ⟨fun ℓ_p => ?_, h3, fun ℓ_p => valSymBShrFracSumList_eq_sum ownsSnap Γ_symB L ℓ_p vs⟩
  rw [h1 ℓ_p, h2 ℓ_p, ← ers_inst_list_map_add_sum
    (fun (p : LLBC.Unnamed × SymVal) => valShrFracSum ownsSnap L (F_anon p.1) ℓ_p p.2)
    (fun (p : LLBC.Unnamed × SymVal) => valSymBShrFracSum ownsSnap Γ_symB L ℓ_p p.2) (us.zip vs)]


end Aeneas.IrisWP
