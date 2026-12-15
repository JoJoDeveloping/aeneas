/-
  Phase-2 Pre-Stage DAG Abstraction Merge Core Helpers (`Aeneas.IrisWP.OwnStateMergeCore`,
  Milestone `M47` Part 2 / Phase 2).

  Imports `OwnStateSubstAndDag` & `OwnStateDagCompose` (`≤ 2,700` LoC, `0` banned tokens):
  1. **`[P1-Merge-1]`**: Fixed `os_mergeAbs_loanShr_mem` / single `os_merge_findLoanShr_preserve` and
     `wit.Γ_symB` argument on `absEntriesSymBShrFracSum`.
  2. **`[P1-Merge-2]`**: Symbolic `AbsShrLoanLedger` (`stateShrFracSumSym`, explicit `q_tot : Qp`,
     `hq_tot` guarded strictly on `A.canEnd = true`) supporting cross-`canEnd` `mergeAbs`.
  3. **`[P1-Merge-3]`**: Lazy `OwnAbsShrEntryEager` wand composition with **zero** external
     `InterpAbsLoanShrIn` preconditions: `.union`/`.mutCancel` keep both wands lazy on
     `shrReqs A₁.id ++ shrReqs A₂.id`, while cancelling merges (`.shrCancel`/`.projCancel`) keep `A₁`
     lazy on `shrReqs A₁.id` and use `!A₂.entries.any (·.isLoanShr)` (`shrReqs A₂.id = []`).
  4. **`[P1-Merge-4]`**: Discharges `noUnsplitChildPipeMutCancel` automatically from Phase-1
     `hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true` (+ `hnoNestedParent` /
     `hparentCanEnd` for `mergeParentChild`), and exports sealed `CharonStateInterp_mergeAbs*` &
     `CharonStateInterp_mergeParentChild*` preserving `extPin : CharonExtPinHook`.
  5. **Phase-2 `CharonStateWit` / `CharonStateInterpBody` alignment**: threads `vals_symB`,
     `anonApp?`, `OwnAnonPolyVals`, `SymBLeafCoherent`, `ExtRootLoanMapInj` (`sglobSig`),
     `dynStatRes`, `localShrSide`, `absShrSide` (remapping `aid` on surviving `A_merged` entries),
     `hqRet`, and 4-tuple `extShrRetired`.
-/
import Proofs.Aeneas.IrisWP.OwnStateSubstAndDag
import Proofs.Aeneas.IrisWP.OwnStateDagCompose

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

section ZeroUnfoldMerge

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
attribute [local simp] Rat.zero_add Rat.add_zero

/-! ## Section 0: Phase-2 Helpers (`InterpAbsShrDagEager`, `SymEnvCoherence`, `SymBLeafCoherent`, & `AbsShrSidecar`) -/

private theorem os_list_perm_filter_not_merge {α : Type _} (p : α → Bool) :
    ∀ xs : List α, xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => .nil
  | x :: xs => by
    have ih := os_list_perm_filter_not_merge p xs
    cases hp : p x with
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons x
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons x).trans List.perm_middle.symm

theorem absEntriesSymBShrFracSum_append (ownsSnap : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) {ℓ_phys : LLBC.Loan}
    (es₁ es₂ : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac) (h : es₁.length = fs₁.length) :
    absEntriesSymBShrFracSum ownsSnap Γ_symB L (es₁ ++ es₂) (fs₁ ++ fs₂) ℓ_phys =
      absEntriesSymBShrFracSum ownsSnap Γ_symB L es₁ fs₁ ℓ_phys +
      absEntriesSymBShrFracSum ownsSnap Γ_symB L es₂ fs₂ ℓ_phys := by
  induction es₁ generalizing fs₁ with
  | nil => cases fs₁ with | nil => simp [absEntriesSymBShrFracSum] | cons _ _ => simp at h
  | cons e es₁ ih =>
    cases fs₁ with | nil => simp at h | cons f fs₁ =>
      simp only [List.cons_append, absEntriesSymBShrFracSum_cons, ih fs₁ (Nat.succ.inj h)]
      grind

theorem absEntriesResFracSum_append (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) {ℓ_phys : LLBC.Loan}
    (es₁ es₂ : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac) (h : es₁.length = fs₁.length) :
    absEntriesResFracSum ownsSnap L (es₁ ++ es₂) (fs₁ ++ fs₂) ℓ_phys =
      absEntriesResFracSum ownsSnap L es₁ fs₁ ℓ_phys +
      absEntriesResFracSum ownsSnap L es₂ fs₂ ℓ_phys := by
  induction es₁ generalizing fs₁ with
  | nil => cases fs₁ with | nil => simp [absEntriesResFracSum] | cons _ _ => simp at h
  | cons e es₁ ih =>
    cases fs₁ with | nil => simp at h | cons f fs₁ =>
      simp only [List.cons_append, absEntriesResFracSum_cons, ih fs₁ (Nat.succ.inj h)]
      grind

theorem osm_perm_flatMap {α β : Type _} (f : α → List β) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → (l₁.flatMap f).Perm (l₂.flatMap f)
  | _, _, .nil => .nil
  | _, _, .cons _ h => (osm_perm_flatMap f h).append_left _
  | _, _, .swap _ _ _ => by
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | _, _, .trans h₁ h₂ => (osm_perm_flatMap f h₁).trans (osm_perm_flatMap f h₂)

theorem InterpAbsShrDagEager_removeAbs
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs aid) A (F_abs aid) ∗
      InterpAbsShrDagEager env L Γ Γ_symB S γt
        (fun id => if id == aid then [] else shrReqs id) F_abs (Ω.removeAbs aid) := by
  have hAid : A.id = aid := os_findAbs?_id hA
  have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id => if id == aid then [] else shrReqs id
  unfold InterpAbsShrDagEager
  iintro ⟨%⟨hnd_r, hmem_r, hfr_r⟩, Hlist⟩
  ihave Hcons := (BigSepL.bigSepL_perm (PROP := IProp GF) hpermΩ).1 $$ Hlist
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hcons with ⟨HA, Hrest⟩
  irevert HA; rw [hAid]; iintro HA
  isplitl [HA]; · iexact HA
  have hfm_eq : ∀ (xs : List RegionAbs), (∀ B ∈ xs, B.id ≠ aid) →
      (xs.flatMap fun B => shrReqs' B.id) = (xs.flatMap fun B => shrReqs B.id) := by
    intro xs hne; induction xs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.flatMap_cons, shrReqs', beq_false_of_ne (hne B (.head _)), Bool.false_eq_true,
        ↓reduceIte, ih fun X hX => hne X (.tail _ hX)]
  have hne_rem : ∀ B ∈ (Ω.removeAbs aid).abs, B.id ≠ aid := fun B hB he => by
    have hb := (List.mem_filter.mp hB).2; simp [he] at hb
  isplitr
  · ipureintro; refine ⟨?_, ?_, ?_⟩
    · rw [hfm_eq (Ω.removeAbs aid).abs hne_rem]
      have hperm_fm := (osm_perm_flatMap (fun B : RegionAbs => shrReqs B.id) hpermΩ.symm).map Prod.fst
      have hnd_all := hperm_fm.nodup_iff.mpr hnd_r
      simp only [List.flatMap_cons, List.map_append] at hnd_all
      exact (List.nodup_append.mp hnd_all).2.1
    · intro B hB p hp
      have hne := hne_rem B hB
      have hp' : p ∈ shrReqs B.id := by
        dsimp only [shrReqs'] at hp
        simpa only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] using hp
      exact hmem_r B (List.mem_filter.mp hB).1 p hp'
    · intro bid hfb
      by_cases hba : bid = aid
      · simp [hba]
      · simp only [beq_false_of_ne hba, Bool.false_eq_true, ↓reduceIte]
        exact hfr_r bid fun ⟨B, hB, hid⟩ => hfb ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr (hid ▸ hba)⟩, hid⟩
  · have hmono :
        ([∗list] B ∈ (Ω.removeAbs aid).abs,
          OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs B.id) B (F_abs B.id)) ⊢@{IProp GF}
        ([∗list] B ∈ (Ω.removeAbs aid).abs,
          OwnAbsShrEntryEager env L Γ Γ_symB S γt (if B.id == aid then [] else shrReqs B.id) B (F_abs B.id)) :=
      BigSepL.bigSepL_mono fun {_ B} hB => by
        simp only [beq_false_of_ne (hne_rem B (List.mem_of_getElem? hB))]; exact .rfl
    iapply hmono; iexact Hrest

theorem InterpAbsShrDagEager_pushAbs
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {A : RegionAbs}
    (hf : Ω.AbsIdFresh A.id)
    (reqs : List (LLBC.Loan × Qp) := [])
    (hnd_reqs : (reqs.map Prod.fst).Nodup := by simp)
    (hdisj_reqs : ∀ p ∈ reqs, ∀ B ∈ Ω.abs, ∀ q ∈ shrReqs B.id, p.1 ≠ q.1 := by intro _ hp; cases hp)
    (hmem_reqs : ∀ p ∈ reqs, ∃ snap, .loanShr p.1 snap ∈ A.entries := by intro _ hp; cases hp) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω -∗
    OwnAbsShrEntryEager env L Γ Γ_symB S γt reqs A (F_abs A.id) -∗
    InterpAbsShrDagEager env L Γ Γ_symB S γt
      (fun id => if id == A.id then reqs else shrReqs id) F_abs (Ω.pushAbs A) := by
  let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id => if id == A.id then reqs else shrReqs id
  unfold InterpAbsShrDagEager
  iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩ HA
  have hne_old : ∀ B ∈ Ω.abs, B.id ≠ A.id := fun B hB he => hf ⟨B, hB, he⟩
  have hfm_old : (Ω.abs.flatMap fun B => shrReqs' B.id) = Ω.abs.flatMap fun B => shrReqs B.id := by
    have haux : ∀ xs : List RegionAbs, (∀ B ∈ xs, B.id ≠ A.id) →
        (xs.flatMap fun B => shrReqs' B.id) = xs.flatMap fun B => shrReqs B.id := by
      intro xs hne; induction xs with | nil => rfl | cons B Bs ih =>
        simp only [List.flatMap_cons, shrReqs', beq_false_of_ne (hne B (.head _)),
          Bool.false_eq_true, ↓reduceIte, ih fun X hX => hne X (.tail _ hX)]
    exact haux Ω.abs hne_old
  isplitr
  · ipureintro; refine ⟨?_, ?_, ?_⟩
    · simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hfm_old, shrReqs', beq_self_eq_true, ↓reduceIte, List.map_append]
      refine List.nodup_append.mpr ⟨hnd, hnd_reqs, fun ℓ h1 ℓ' h2 heq => ?_⟩
      subst heq; rw [List.mem_map] at h1 h2
      rcases h1 with ⟨q, hq, rfl⟩; rcases h2 with ⟨p, hp, hpeq⟩
      rw [List.mem_flatMap] at hq; rcases hq with ⟨B, hB, hqB⟩
      exact hdisj_reqs p hp B hB q hqB hpeq
    · intro B hB p hp
      simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · dsimp only [shrReqs'] at hp
        simp only [beq_false_of_ne (hne_old B hB), Bool.false_eq_true, ↓reduceIte] at hp
        exact hmem B hB p hp
      · dsimp only [shrReqs'] at hp
        simp only [beq_self_eq_true, ↓reduceIte] at hp; exact hmem_reqs p hp
    · intro bid hfb
      have hne_bid : bid ≠ A.id := fun he => hfb ⟨A, by simp [SymState.pushAbs], he.symm⟩
      dsimp only [shrReqs']; simp only [beq_false_of_ne hne_bid, Bool.false_eq_true, ↓reduceIte]
      exact hfr bid fun ⟨B, hB, hid⟩ => hfb ⟨B, by simp [SymState.pushAbs, hB], hid⟩
  · simp only [SymState.pushAbs]
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hlist]
    · iapply (BigSepL.bigSepL_mono (PROP := IProp GF) fun {_ B} hB => by
        simp only [beq_false_of_ne (hne_old B (List.mem_of_getElem? hB)), Bool.false_eq_true, ↓reduceIte]; exact .rfl)
      iexact Hlist
    · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)
        (Φ := fun _ x => OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs' x.id) x (F_abs x.id))).mpr
      dsimp only [shrReqs']; simp only [beq_self_eq_true, ↓reduceIte]; iexact HA

private theorem osm_findLoanShr?_hole_congr {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons) {ℓ : LLBC.Loan} {h : SymHole}
    (hf : findLoanShr? Ω₁ ℓ = some (.symHole h)) :
    findLoanShr? Ω₂ ℓ = some (.symHole h) := by
  have hmem_findSome : ∀ {α β : Type _} {xs : List α} {f : α → Option β} {y : β},
      xs.findSome? f = some y → ∃ x ∈ xs, f x = some y := by
    intro α β xs f y h; induction xs with
    | nil => simp at h
    | cons x xs ih =>
      simp only [List.findSome?_cons] at h
      cases fx : f x with
      | some z => simp [fx] at h; subst h; exact ⟨x, .head _, fx⟩
      | none => simp [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩
  simp only [findLoanShr?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hf ⊢
  split at hf
  · exact hf
  · split at hf
    · exact hf
    · exfalso
      split at hf
      · simp only [Option.some.injEq] at hf; rename_i t3 h3
        obtain ⟨A, _, hfa'⟩ := hmem_findSome h3
        cases hfa'' : Ω₁.findAbs? A.id with
        | none => simp [hfa''] at hfa'
        | some _ => simp only [hfa'', Option.map_eq_some_iff] at hfa'; rcases hfa' with ⟨⟨_, _⟩, _, heq⟩; rw [← heq] at hf; cases hf
      · simp only [Option.map_eq_some_iff] at hf
        rcases hf with ⟨_, _, hmk⟩; cases hmk

private theorem osm_findLoanShr?_hole_congr_gen {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons)
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}
    (hf : findLoanShr? Ω₁ ℓ = some t) (ht : t.isHoleTarget = true)
    (hr : t.read? Ω₁ = some (.loanShr ℓ snap)) :
    ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
      t'.read? Ω₂ = some (.loanShr ℓ snap) := by
  cases t with
  | symHole h =>
    refine ⟨.symHole h, osm_findLoanShr?_hole_congr hloc han hf, rfl, ?_⟩
    cases h <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← han] using hr
  | absHole aid idx C => exact habs_shr ℓ aid idx C snap hf hr
  | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht

private theorem osm_extract?_loanShr_containsBorrowShrRes (ℓ_drop : LLBC.Loan) :
    ∀ (C : SymValCtx) (v : SymVal) {ℓ' : LLBC.Loan} {snap : SymVal},
      C.extract? v = some (.loanShr ℓ' snap) →
      snap.containsBorrowShrRes ℓ_drop = true →
      v.containsBorrowShrRes ℓ_drop = true
  | .hole, v, _, snap, h, hs => by
    simp only [SymValCtx.extract?_hole, Option.some.injEq] at h; subst h
    simpa [SymVal.containsBorrowShrRes] using hs
  | .box C, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    simpa [SymVal.containsBorrowShrRes] using osm_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ h hs
  | .borrowMut _ C, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simpa [SymVal.containsBorrowShrRes] using osm_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ h hs
  | .loanShr _ C, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simpa [SymVal.containsBorrowShrRes] using osm_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ h hs
  | .tuple pre C post, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h <;> try contradiction
    rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, osm_extract?_loanShr_containsBorrowShrRes ℓ_drop C mid hm hs⟩
  | .variant _ _ _ pre C post, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, osm_extract?_loanShr_containsBorrowShrRes ℓ_drop C mid hm hs⟩
  | .array _ pre C post, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, osm_extract?_loanShr_containsBorrowShrRes ℓ_drop C mid hm hs⟩
  | .slice _ pre C post, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, osm_extract?_loanShr_containsBorrowShrRes ℓ_drop C mid hm hs⟩

private theorem osm_readTarget_loanShr_containsBorrowShrRes {Ω : SymState} {t : SymReadTarget}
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
      exact Or.inl ⟨x, _, hx, osm_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ hr hs⟩
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      exact Or.inr (Or.inl ⟨u, _, hu, osm_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ hr hs⟩)
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
    have hc := osm_extract?_loanShr_containsBorrowShrRes ℓ_drop C v hex hs
    refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
    cases e with
    | borrowMut _ _ | loanShr _ _ =>
      simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
      simpa [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes] using hc
    | _ => simp [AbsProjEntry.val?] at hv
  | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht

theorem os_evalSymVal_congr_loc_an_stat_guarded_p2 {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (keep : LLBC.Loan → Prop)
    (habs_shr : ∀ ℓ aid idx C snap, keep ℓ →
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hkeep_Ω : ∀ (t : SymReadTarget) (ℓ' : LLBC.Loan) (snap : SymVal) (ℓ : LLBC.Loan),
      t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ' snap) →
      snap.containsBorrowShrRes ℓ = true → keep ℓ)
    (hvals : Γ₁ = Γ₂) :
    (∀ {v τ a}, EvalSymVal krate opaqueAdts ctx sglob Ω₁ Γ₁ v τ a →
      (∀ ℓ, v.containsBorrowShrRes ℓ = true → keep ℓ) →
      EvalSymVal krate opaqueAdts ctx sglob Ω₂ Γ₂ v τ a) := by
  subst hvals
  intro v τ a h hk
  refine @EvalSymVal.rec Eff krate opaqueAdts fd ctx sglob Ω₁ Γ₁
    (fun v τ a _ => (∀ ℓ, v.containsBorrowShrRes ℓ = true → keep ℓ) →
      EvalSymVal krate opaqueAdts ctx sglob Ω₂ Γ₁ v τ a)
    (fun vs el as' _ => (∀ v ∈ vs, ∀ ℓ, v.containsBorrowShrRes ℓ = true → keep ℓ) →
      EvalSymValList krate opaqueAdts ctx sglob Ω₂ Γ₁ vs el as')
    (fun vs τs tup _ => (∀ v ∈ vs, ∀ ℓ, v.containsBorrowShrRes ℓ = true → keep ℓ) →
      EvalSymValTuple krate opaqueAdts ctx sglob Ω₂ Γ₁ vs τs tup)
    (fun b _ => .bool b) (fun _ _ _ hu _ => .uint _ _ _ hu) (fun _ _ _ hi _ => .sint _ _ _ hi)
    (fun c _ => .char c) (fun hfp heq _ => .fnDef hfp heq) (fun hty heq _ => .boxDerefPtr hty heq)
    (fun hg hty heq _ => .sym hg hty heq) (fun hg hty heq _ => .symB hg hty heq)
    (fun hg hty heq _ => .symSliceAsArray hg hty heq) (fun hg hty heq _ => .symBSliceAsArray hg hty heq)
    (fun _ ih hk0 => .box (ih fun ℓ hc => hk0 ℓ (by simpa [SymVal.containsBorrowShrRes] using hc)))
    (fun _ ih hk0 => .borrowMut (ih fun ℓ hc => hk0 ℓ (by simpa [SymVal.containsBorrowShrRes] using hc)))
    (fun {ℓ _ _ _ t_loan snap _} hf ht hr _ ih hk0 =>
      have hkℓ : keep ℓ := hk0 ℓ (by simp [SymVal.containsBorrowShrRes])
      have hsub : ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
          t'.read? Ω₂ = some (.loanShr ℓ snap) := by
        cases t_loan with
        | symHole sh =>
          refine ⟨.symHole sh, osm_findLoanShr?_hole_congr hloc hanon hf, rfl, ?_⟩
          cases sh <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr
        | absHole aid idx C => exact habs_shr ℓ aid idx C snap hkℓ hf hr
        | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht
      let ⟨_, hf', ht', hr'⟩ := hsub
      .borrowShrLocal hf' ht' hr' (ih fun ℓ₀ hc => hkeep_Ω t_loan ℓ snap ℓ₀ ht hr hc))
    (fun {ℓ _ _ _ t_loan snap _} hf ht hr _ ih hk0 =>
      have hkℓ : keep ℓ := hk0 ℓ (by simp [SymVal.containsBorrowShrRes])
      have hsub : ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
          t'.read? Ω₂ = some (.loanShr ℓ snap) := by
        cases t_loan with
        | symHole sh =>
          refine ⟨.symHole sh, osm_findLoanShr?_hole_congr hloc hanon hf, rfl, ?_⟩
          cases sh <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr
        | absHole aid idx C => exact habs_shr ℓ aid idx C snap hkℓ hf hr
        | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht
      let ⟨_, hf', ht', hr'⟩ := hsub
      .borrowRes hf' ht' hr' (ih fun ℓ₀ hc => hkeep_Ω t_loan ℓ snap ℓ₀ ht hr hc))
    (fun hs hl hty heq _ => .borrowShrStatic hs hl hty heq)
    (fun hst hng hg hty heq _ => .borrowShrDynStatic (by simpa [SymState.getStaticLoan?, ← hstat] using hst) hng hg hty heq)
    (fun _ ih hk0 => .loanShr (ih fun ℓ hc => hk0 ℓ (by simpa [SymVal.containsBorrowShrRes] using hc)))
    (fun hty hlen _ ih hk0 => .array hty hlen (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)))
    (fun hty _ ih hk0 => .slice hty (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)))
    (fun hty _ ih hk0 => .arrayAsSlice hty (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)))
    (fun hty hlen _ ih hk0 => .sliceAsArray hty hlen (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)))
    (fun _ heq ha ih hk0 => .tuple (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)) heq ha)
    (fun _ heq ih hk0 => .pattern (ih hk0) heq)
    (fun hfl _ hpk ih hk0 => .structAdt hfl (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)) hpk)
    (fun hfl _ hpk ih hk0 => .enumAdt hfl (ih fun f hf ℓ hc => hk0 ℓ (by rw [SymVal.containsBorrowShrRes, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, hc⟩)) hpk)
    (fun elemTy _ => .nil elemTy)
    (fun _ _ ih1 ih2 hk0 => .cons (ih1 (hk0 _ (.head _))) (ih2 fun f hf => hk0 f (.tail _ hf)))
    (fun _ => .nil)
    (fun _ ih hk0 => .single (ih (hk0 _ (.head _))))
    (fun _ _ ih1 ih2 hk0 => .cons (ih1 (hk0 _ (.head _))) (ih2 fun f hf => hk0 f (.tail _ hf)))
    v τ a h hk

theorem os_evalSymVal_congr_loc_an_stat_p2 {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hvals : Γ₁ = Γ₂) :
    (∀ {v τ a}, EvalSymVal krate opaqueAdts ctx sglob Ω₁ Γ₁ v τ a →
      EvalSymVal krate opaqueAdts ctx sglob Ω₂ Γ₂ v τ a) := fun h =>
  os_evalSymVal_congr_loc_an_stat_guarded_p2 hloc hanon hstat (fun _ => True)
    (fun ℓ aid idx C snap _ => habs_shr ℓ aid idx C snap) (fun _ _ _ _ _ _ _ => trivial) hvals h (fun _ _ => trivial)

mutual
  theorem os_symBInnerCoherent_congr_loc_an_stat_guarded {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
      (keep : LLBC.Loan → Prop)
      (habs_shr : ∀ ℓ aid idx C snap, keep ℓ →
        findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
        (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ snap))
      (hkeep_Ω : ∀ (t : SymReadTarget) (ℓ' : LLBC.Loan) (snap : SymVal) (ℓ : LLBC.Loan),
        t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ' snap) → snap.containsBorrowShrRes ℓ = true → keep ℓ)
      (hvals : Γ₁ = Γ₂) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        SymBInnerCoherent opaqueAdts ctx sglob Ω₁ Γ₁ snap v_sym τ →
        (∀ ℓ, snap.containsBorrowShrRes ℓ = true → keep ℓ) →
        SymBInnerCoherent opaqueAdts ctx sglob Ω₂ Γ₂ snap v_sym τ
    | .none, _, _, _, _ => by rw [SymBInnerCoherent.eq_def]; trivial
    | .shr v_in _ sub _ _ _, _, τ, hc, hk => by
      rw [SymBInnerCoherent.eq_def] at hc ⊢; dsimp only at hc ⊢
      generalize ovsStripPatternsCore τ = τ_s at hc ⊢
      cases τ_s with
      | ref _ innerTy kd =>
        cases kd with
        | Mut => trivial
        | Shared =>
          dsimp only at hc ⊢
          refine ⟨let ⟨a_in, hev⟩ := hc.1; ⟨a_in, os_evalSymVal_congr_loc_an_stat_guarded_p2 hloc hanon hstat keep habs_shr hkeep_Ω hvals hev
            fun ℓ h => hk ℓ (by rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; simp [h])⟩,
            os_symBInnerCoherent_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals sub v_in innerTy hc.2
              (fun ℓ h => hk ℓ (by rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; simp [h]))⟩
      | _ => trivial
    | .fields ss, v_sym, τ, hc, hk => by
      have hk_ss : ∀ s ∈ ss, ∀ ℓ, s.containsBorrowShrRes ℓ = true → keep ℓ := fun s hs ℓ h =>
        hk ℓ (by rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; exact List.any_eq_true.mpr ⟨⟨s, hs⟩, List.mem_attach _ _, h⟩)
      rw [SymBInnerCoherent.eq_def] at hc ⊢; dsimp only at hc ⊢
      cases v_sym with
      | tuple fs =>
        cases hs : ovsStripPatternsCore τ with
        | tuple τs =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hlen : (ss.length == fs.length && fs.length == τs.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hlen, ↓reduceIte] at hc ⊢
            exact os_symBInnerCoherentList_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals ss fs τs hc hk_ss
        | adt id rs ts cs trs =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hst : structFieldSymTys? krate id rs ts cs trs with
          | none => trivial
          | some fTys =>
            rw [hst] at hc; dsimp only at hc ⊢
            cases hlen : (ss.length == fs.length && fs.length == fTys.length)
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · simp only [hlen, ↓reduceIte] at hc ⊢
              exact os_symBInnerCoherentList_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals ss fs fTys hc hk_ss
        | _ => trivial
      | variant tyId vid disc fs =>
        cases hs : ovsStripPatternsCore τ with
        | adt tyId' rs ts cs trs =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hty : (tyId == tyId')
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hty, ↓reduceIte] at hc ⊢
            cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
            | none => trivial
            | some vTys =>
              rw [hen] at hc; dsimp only at hc ⊢
              cases hlen : (ss.length == fs.length && fs.length == vTys.length)
              · simp only [Bool.false_eq_true, ↓reduceIte]
              · simp only [hlen, ↓reduceIte] at hc ⊢
                exact os_symBInnerCoherentList_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals ss fs vTys hc hk_ss
        | _ => trivial
      | array _ es =>
        cases hs : ovsStripPatternsCore τ with
        | array elemTy' _ =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hlen : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hlen, ↓reduceIte] at hc ⊢
            exact os_symBInnerCoherentList_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals ss es _ hc hk_ss
        | _ => trivial
      | slice _ es =>
        cases hs : ovsStripPatternsCore τ with
        | slice elemTy' =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hlen : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hlen, ↓reduceIte] at hc ⊢
            exact os_symBInnerCoherentList_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals ss es _ hc hk_ss
        | array elemTy' _ =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases hlen : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hlen, ↓reduceIte] at hc ⊢
            exact os_symBInnerCoherentList_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals ss es _ hc hk_ss
        | _ => trivial
      | box inner =>
        cases hs : ovsStripPatternsCore τ with
        | box innerTy =>
          rw [hs] at hc; dsimp only at hc ⊢
          cases h1 : ss with
          | nil => trivial
          | cons s ss' =>
            cases h2 : ss' with
            | nil =>
              have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
              rw [h1, h2] at hc; dsimp only at hc ⊢
              exact os_symBInnerCoherent_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals s inner innerTy hc
                (hk_ss s (by subst h2 h1; exact .head _))
            | cons _ _ => trivial
        | _ => trivial
      | borrowMut _ inner =>
        cases hs : ovsStripPatternsCore τ with
        | ref _ innerTy k =>
          rw [hs] at hc
          cases k with
          | Shared => trivial
          | Mut =>
            dsimp only at hc ⊢
            cases h1 : ss with
            | nil => trivial
            | cons s ss' =>
              cases h2 : ss' with
              | nil =>
                have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
                rw [h1, h2] at hc; dsimp only at hc ⊢
                exact os_symBInnerCoherent_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals s inner innerTy hc
                  (hk_ss s (by subst h2 h1; exact .head _))
              | cons _ _ => trivial
        | _ => trivial
      | _ => cases ovsStripPatternsCore τ <;> exact True.intro
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem os_symBInnerCoherentList_congr_loc_an_stat_guarded {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
      (keep : LLBC.Loan → Prop)
      (habs_shr : ∀ ℓ aid idx C snap, keep ℓ →
        findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
        (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ snap))
      (hkeep_Ω : ∀ (t : SymReadTarget) (ℓ' : LLBC.Loan) (snap : SymVal) (ℓ : LLBC.Loan),
        t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ' snap) → snap.containsBorrowShrRes ℓ = true → keep ℓ)
      (hvals : Γ₁ = Γ₂) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        SymBInnerCoherentList opaqueAdts ctx sglob Ω₁ Γ₁ ss fs τs →
        (∀ s ∈ ss, ∀ ℓ, s.containsBorrowShrRes ℓ = true → keep ℓ) →
        SymBInnerCoherentList opaqueAdts ctx sglob Ω₂ Γ₂ ss fs τs
    | [], [], [], _, _ => by rw [SymBInnerCoherentList.eq_def]; trivial
    | s :: ss, f :: fs, t :: ts, hc, hk => by
      rw [SymBInnerCoherentList.eq_def] at hc ⊢
      exact ⟨os_symBInnerCoherent_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals s f t hc.1 (hk s (.head _)),
       os_symBInnerCoherentList_congr_loc_an_stat_guarded hloc hanon hstat keep habs_shr hkeep_Ω hvals ss fs ts hc.2 (fun z hz => hk z (.tail _ hz))⟩
    | [], _ :: _, _, _, _ | [], [], _ :: _, _, _ | _ :: _, [], _, _, _ | _ :: _, _ :: _, [], _, _ => by
      rw [SymBInnerCoherentList.eq_def]; trivial
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem os_symEnvCoherence_congr_p2_flex {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {env₁ env₂ : SymExecEnv ctx}
    {vals_symB : SymValEnv ctx} {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (hsb_sub : ∀ σ, Ω₂.containsSymB σ → Ω₁.containsSymB σ)
    (habs_sym : ∀ σ τ,
      (∃ A ∈ Ω₂.abs, (∃ ℓ v, .borrowMut ℓ v ∈ A.entries ∧ symValContainsSymTy σ τ v) ∨
        (∃ ℓ snap, .loanShr ℓ snap ∈ A.entries ∧ symValContainsSymTy σ τ snap)) →
      SymStateContainsEnvSymTy Ω₁ σ τ ∨
      ((∃ (H : HiTyRel T GF Eff pc) (hres : env.resolve? τ = some H) (a_hi : H.HiTy) (a_l1 : ctx.carrier τ),
          Γ.Binds σ H a_hi ∧ env₂.vals σ τ = some a_l1 ∧ bridge.rel τ H hres a_l1 a_hi) ∨
       (∃ (elemTy' : SymTy) (len : Nat) (H : HiTyRel T GF Eff pc) (hres : env.resolve? (.array elemTy' len) = some H)
          (a_hi : H.HiTy) (a_sl : ctx.carrier (.slice elemTy')) (a_arr : ctx.carrier (.array elemTy' len)),
          τ = .slice elemTy' ∧ Γ.Binds σ H a_hi ∧ env₂.vals σ (.slice elemTy') = some a_sl ∧
          env₂.vals σ (.array elemTy' len) = some a_arr ∧
          (cast (ctx.carrier_slice elemTy') a_sl).length = len ∧
          cast (ctx.carrier_array elemTy' len) a_arr = cast (ctx.carrier_slice elemTy') a_sl ∧
          bridge.rel (.array elemTy' len) H hres a_arr a_hi)))
    (habs_symB : ∀ σ τ,
      (∃ A ∈ Ω₂.abs, (∃ ℓ v, .borrowMut ℓ v ∈ A.entries ∧ symValContainsSymBTy σ τ v) ∨
        (∃ ℓ snap, .loanShr ℓ snap ∈ A.entries ∧ symValContainsSymBTy σ τ snap)) →
      SymStateContainsEnvSymBTy Ω₁ σ τ)
    (habs_bs : ∀ A₂ ∈ Ω₂.abs, ∀ ℓ ty_b,
      (.borrowShr ℓ ty_b ∈ A₂.entries ∨
       (∃ ℓ' v, .loanShr ℓ' v ∈ A₂.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
       (∃ ℓ' v, .borrowMut ℓ' v ∈ A₂.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)) →
      (∃ A₁ ∈ Ω₁.abs,
        (.borrowShr ℓ ty_b ∈ A₁.entries ∨
         (∃ ℓ' v, .loanShr ℓ' v ∈ A₁.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
         (∃ ℓ' v, .borrowMut ℓ' v ∈ A₁.entries ∧ symValContainsBorrowShrTy ℓ ty_b v))) ∨
      ∀ τ, ty_b.eqUpToErasedRegions τ = true → ctx.carrier ty_b = ctx.carrier τ →
        (∃ t_loan snap, findLoanShr? Ω₂ ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
          t_loan.read? Ω₂ = some (.loanShr ℓ snap) ∧
          ∃ a_snap, EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env₂.vals snap τ a_snap) ∨
        (∃ gid entry, sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
          entry.symTy.eqUpToRegions τ = true ∧ ctx.carrier entry.symTy = ctx.carrier τ) ∨
        (∃ ty_s a_st, Ω₂.getStaticLoan? ℓ = some ty_s ∧
          (∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ) ∧
          env₂.vals.stat ℓ ty_s = some a_st ∧
          ty_s.eqUpToRegions τ = true ∧ ctx.carrier ty_s = ctx.carrier τ))
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hvals : env₁.vals = env₂.vals)
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω₁ Γ Γ_symB S L env₁ vals_symB extShrLoans) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω₂ Γ Γ_symB S L env₂ vals_symB extShrLoans :=
  have hext_shr : ∀ ℓ aid idx C snap,
      findLoanShr? (Ω₁.withGhostStaticLoans extShrLoans) ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? (Ω₁.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? (Ω₂.withGhostStaticLoans extShrLoans) ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? (Ω₂.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ snap) := fun ℓ aid idx C snap hf hr => by
    have hf1 := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω₁ extShrLoans ℓ (t := .absHole aid idx C) rfl).mp hf
    have hr1 : (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) := by
      rwa [← SymState.withGhostStaticLoans_readTarget_read? Ω₁ extShrLoans rfl]
    obtain ⟨t', hf', ht', hr'⟩ := habs_shr ℓ aid idx C snap hf1 hr1
    exact ⟨t', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω₂ extShrLoans ℓ ht').mpr hf', ht',
      (SymState.withGhostStaticLoans_readTarget_read? Ω₂ extShrLoans ht').trans hr'⟩
  have hst_ext : (Ω₁.withGhostStaticLoans extShrLoans).staticLoans = (Ω₂.withGhostStaticLoans extShrLoans).staticLoans := by
    simp only [SymState.withGhostStaticLoans, hstat]
  have hloc_ext : (Ω₁.withGhostStaticLoans extShrLoans).locals = (Ω₂.withGhostStaticLoans extShrLoans).locals := by
    simp only [SymState.withGhostStaticLoans, hloc]
  have hanon_ext : (Ω₁.withGhostStaticLoans extShrLoans).anons = (Ω₂.withGhostStaticLoans extShrLoans).anons := by
    simp only [SymState.withGhostStaticLoans, hanon]
  { staticSigValid := fun g e hs => by simpa [SymState.getStaticLoan?, ← hstat] using hcoh.staticSigValid g e hs
    staticLoansWf := by simpa [← hstat] using hcoh.staticLoansWf
    symCoherent := fun σ τ hc => by
      rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | habs
      · simpa only [← hvals] using hcoh.symCoherent σ τ (Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩)
      · simpa only [← hvals] using hcoh.symCoherent σ τ (Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩))
      · rcases habs_sym σ τ habs with h1 | hnew
        · simpa only [← hvals] using hcoh.symCoherent σ τ h1
        · exact hnew
    symBCoherent := fun σ τ hc => by
      have hc₁ : SymStateContainsEnvSymBTy Ω₁ σ τ := by
        rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | habs
        · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
        · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
        · exact habs_symB σ τ habs
      rcases hcoh.symBCoherent σ τ hc₁ with
        ⟨e, a_l1, heq, hget, heq_orig, hv, hev⟩ |
        ⟨elemTy', len, e, a_sl, a_arr, heq, rfl, heq_orig, hget, hsl, harr, hlen, hcast, hev⟩
      · exact Or.inl ⟨e, a_l1, heq, hget, heq_orig, hvals ▸ hv,
          os_evalSymVal_congr_loc_an_stat_p2 hloc_ext hanon_ext hst_ext hext_shr rfl hev⟩
      · exact Or.inr ⟨elemTy', len, e, a_sl, a_arr, heq, rfl, heq_orig, hget, hvals ▸ hsl, hvals ▸ harr, hlen, hcast,
          os_evalSymVal_congr_loc_an_stat_p2 hloc_ext hanon_ext hst_ext hext_shr rfl hev⟩
    symBPlainSymCoherent := fun σ_b e s τ₀ hΩ => hcoh.symBPlainSymCoherent σ_b e s τ₀ (hsb_sub σ_b hΩ)
    symBInnerCoherent := fun σ_b e hΩ hg =>
      os_symBInnerCoherent_congr_loc_an_stat_guarded hloc_ext hanon_ext hst_ext (fun _ => True)
        (fun ℓ aid idx C snap _ => hext_shr ℓ aid idx C snap) (fun _ _ _ _ _ _ _ => trivial) rfl
        e.inner e.valSym e.origTy (hcoh.symBInnerCoherent σ_b e (hsb_sub σ_b hΩ) hg) (fun _ _ => trivial)
    pinCoherent := fun ℓ sn H a w u ⟨h, hr⟩ hp => by
      have hr1 : h.read? Ω₁ = some (.loanShr ℓ sn) := by
        cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hr
      obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ sn H a w u ⟨h, hr1⟩ hp
      exact ⟨τ_s, hres, a_l1, hrel, os_evalSymVal_congr_loc_an_stat_p2 hloc hanon hstat habs_shr hvals hev⟩
    sglobCoherent := hcoh.sglobCoherent
    shrLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
      have tr_res :
          ((∃ t_loan snap, findLoanShr? Ω₁ ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
              t_loan.read? Ω₁ = some (.loanShr ℓ snap) ∧
              ∃ a_snap, EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env₁.vals snap τ a_snap) ∨
            (∃ gid entry, sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
              entry.symTy.eqUpToRegions τ = true ∧ ctx.carrier entry.symTy = ctx.carrier τ) ∨
            (∃ ty_s a_st, Ω₁.getStaticLoan? ℓ = some ty_s ∧
              (∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ) ∧
              env₁.vals.stat ℓ ty_s = some a_st ∧
              ty_s.eqUpToRegions τ = true ∧ ctx.carrier ty_s = ctx.carrier τ)) →
          (∃ t_loan snap, findLoanShr? Ω₂ ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
            t_loan.read? Ω₂ = some (.loanShr ℓ snap) ∧
            ∃ a_snap, EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env₂.vals snap τ a_snap) ∨
          (∃ gid entry, sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
            entry.symTy.eqUpToRegions τ = true ∧ ctx.carrier entry.symTy = ctx.carrier τ) ∨
          (∃ ty_s a_st, Ω₂.getStaticLoan? ℓ = some ty_s ∧
            (∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ) ∧
            env₂.vals.stat ℓ ty_s = some a_st ∧
            ty_s.eqUpToRegions τ = true ∧ ctx.carrier ty_s = ctx.carrier τ) := fun h => by
        rcases h with ⟨t, sn, hf, ht, hr, a, hev⟩ | hsg | ⟨ty_s, a_st, hst, hng, hvst, heqT, hcarT⟩
        · obtain ⟨t', hf', ht', hr'⟩ := osm_findLoanShr?_hole_congr_gen hloc hanon habs_shr hf ht hr
          exact Or.inl ⟨t', sn, hf', ht', hr', a, os_evalSymVal_congr_loc_an_stat_p2 hloc hanon hstat habs_shr hvals hev⟩
        · exact Or.inr (Or.inl hsg)
        · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, ← hstat] using hst,
            hng, hvals ▸ hvst, heqT, hcarT⟩)
      rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A₂, hA₂, hdisj⟩
      · exact tr_res (hcoh.shrLoanSnapEval ℓ ty_b τ (Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩) heq hcar)
      · exact tr_res (hcoh.shrLoanSnapEval ℓ ty_b τ (Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)) heq hcar)
      · rcases habs_bs A₂ hA₂ ℓ ty_b hdisj with hA₁ | hnew
        · exact tr_res (hcoh.shrLoanSnapEval ℓ ty_b τ (Or.inr (Or.inr hA₁)) heq hcar)
        · exact hnew τ heq hcar
    resLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
      obtain ⟨t, sn, hf, ht, hr, a, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ
        (by simpa [SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hc) heq hcar
      obtain ⟨t', hf', ht', hr'⟩ := osm_findLoanShr?_hole_congr_gen hloc hanon habs_shr hf ht hr
      exact ⟨t', sn, hf', ht', hr', a, os_evalSymVal_congr_loc_an_stat_p2 hloc hanon hstat habs_shr hvals hev⟩ }

theorem os_symEnvCoherence_congr_p2 {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {env₁ env₂ : SymExecEnv ctx}
    {vals_symB : SymValEnv ctx} {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (hsb_sub : ∀ σ, Ω₂.containsSymB σ → Ω₁.containsSymB σ)
    (habs_sub : ∀ A₂ ∈ Ω₂.abs, ∀ e ∈ A₂.entries, ∃ A₁ ∈ Ω₁.abs, e ∈ A₁.entries)
    (habs_shr : ∀ ℓ aid idx C snap,
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hvals : env₁.vals = env₂.vals)
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω₁ Γ Γ_symB S L env₁ vals_symB extShrLoans) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω₂ Γ Γ_symB S L env₂ vals_symB extShrLoans :=
  os_symEnvCoherence_congr_p2_flex hloc hanon hstat hsb_sub
    (fun σ τ habs => Or.inl (Or.inr (Or.inr (by
      rcases habs with ⟨A₂, hA₂, ⟨ℓ, v, he, hv⟩ | ⟨ℓ, sn, he, hv⟩⟩
      · obtain ⟨A₁, hA₁, he₁⟩ := habs_sub A₂ hA₂ (.borrowMut ℓ v) he
        exact ⟨A₁, hA₁, Or.inl ⟨ℓ, v, he₁, hv⟩⟩
      · obtain ⟨A₁, hA₁, he₁⟩ := habs_sub A₂ hA₂ (.loanShr ℓ sn) he
        exact ⟨A₁, hA₁, Or.inr ⟨ℓ, sn, he₁, hv⟩⟩))))
    (fun σ τ habs => by
      rcases habs with ⟨A₂, hA₂, ⟨ℓ, v, he, hv⟩ | ⟨ℓ, sn, he, hv⟩⟩
      · obtain ⟨A₁, hA₁, he₁⟩ := habs_sub A₂ hA₂ (.borrowMut ℓ v) he
        exact Or.inr (Or.inr ⟨A₁, hA₁, Or.inl ⟨ℓ, v, he₁, hv⟩⟩)
      · obtain ⟨A₁, hA₁, he₁⟩ := habs_sub A₂ hA₂ (.loanShr ℓ sn) he
        exact Or.inr (Or.inr ⟨A₁, hA₁, Or.inr ⟨ℓ, sn, he₁, hv⟩⟩))
    (fun A₂ hA₂ ℓ ty_b hdisj => Or.inl (by
      rcases hdisj with he | ⟨ℓ', v, he, hv⟩ | ⟨ℓ', v, he, hv⟩
      · obtain ⟨A₁, hA₁, he₁⟩ := habs_sub A₂ hA₂ (.borrowShr ℓ ty_b) he
        exact ⟨A₁, hA₁, Or.inl he₁⟩
      · obtain ⟨A₁, hA₁, he₁⟩ := habs_sub A₂ hA₂ (.loanShr ℓ' v) he
        exact ⟨A₁, hA₁, Or.inr (Or.inl ⟨ℓ', v, he₁, hv⟩)⟩
      · obtain ⟨A₁, hA₁, he₁⟩ := habs_sub A₂ hA₂ (.borrowMut ℓ' v) he
        exact ⟨A₁, hA₁, Or.inr (Or.inr ⟨ℓ', v, he₁, hv⟩)⟩))
    habs_shr hvals hcoh

theorem os_symEnvCoherence_congr_p2_ne {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {env₁ env₂ : SymExecEnv ctx}
    {vals_symB : SymValEnv ctx} {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (ℓ_drop : LLBC.Loan)
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (hnoBor : ¬ Ω₁.containsBorrowShrRes ℓ_drop)
    (hsb_sub : ∀ σ, Ω₂.containsSymB σ → Ω₁.containsSymB σ)
    (habs_sub : ∀ A₂ ∈ Ω₂.abs, ∀ e ∈ A₂.entries, ∃ A₁ ∈ Ω₁.abs, e ∈ A₁.entries)
    (hnoSymB : ∀ σ e, Ω₁.containsSymB σ → Γ_symB.get? σ = some e →
      e.valSym.containsBorrowShrRes ℓ_drop = false ∧ e.inner.containsBorrowShrRes ℓ_drop = false)
    (habs_shr : ∀ ℓ aid idx C snap, ℓ ≠ ℓ_drop →
      findLoanShr? Ω₁ ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap))
    (hvals : env₁.vals = env₂.vals)
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω₁ Γ Γ_symB S L env₁ vals_symB extShrLoans) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω₂ Γ Γ_symB S L env₂ vals_symB extShrLoans :=
  have hkeep_Ω : ∀ (t : SymReadTarget) ℓ' snap ℓ, t.isHoleTarget = true →
      t.read? Ω₁ = some (.loanShr ℓ' snap) → snap.containsBorrowShrRes ℓ = true → ℓ ≠ ℓ_drop :=
    fun t ℓ' snap ℓ ht hr hs heq => hnoBor (heq ▸ osm_readTarget_loanShr_containsBorrowShrRes ht hr hs)
  have hev_ne : ∀ {v τ a}, EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env₁.vals v τ a →
      (∀ ℓ, v.containsBorrowShrRes ℓ = true → ℓ ≠ ℓ_drop) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env₂.vals v τ a :=
    os_evalSymVal_congr_loc_an_stat_guarded_p2 hloc hanon hstat (fun ℓ => ℓ ≠ ℓ_drop) habs_shr hkeep_Ω hvals
  have hext_shr : ∀ ℓ aid idx C snap, ℓ ≠ ℓ_drop →
      findLoanShr? (Ω₁.withGhostStaticLoans extShrLoans) ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? (Ω₁.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? (Ω₂.withGhostStaticLoans extShrLoans) ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? (Ω₂.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ snap) := fun ℓ aid idx C snap hne hf hr => by
    have hf1 := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω₁ extShrLoans ℓ (t := .absHole aid idx C) rfl).mp hf
    have hr1 : (SymReadTarget.absHole aid idx C).read? Ω₁ = some (.loanShr ℓ snap) := by
      rwa [← SymState.withGhostStaticLoans_readTarget_read? Ω₁ extShrLoans rfl]
    obtain ⟨t', hf', ht', hr'⟩ := habs_shr ℓ aid idx C snap hne hf1 hr1
    exact ⟨t', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω₂ extShrLoans ℓ ht').mpr hf', ht',
      (SymState.withGhostStaticLoans_readTarget_read? Ω₂ extShrLoans ht').trans hr'⟩
  have hkeep_ext : ∀ (t : SymReadTarget) ℓ' snap ℓ, t.isHoleTarget = true →
      t.read? (Ω₁.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ' snap) →
      snap.containsBorrowShrRes ℓ = true → ℓ ≠ ℓ_drop := fun t ℓ' snap ℓ ht hr hs =>
    hkeep_Ω t ℓ' snap ℓ ht ((SymState.withGhostStaticLoans_readTarget_read? Ω₁ extShrLoans ht).symm.trans hr) hs
  have hst_ext : (Ω₁.withGhostStaticLoans extShrLoans).staticLoans = (Ω₂.withGhostStaticLoans extShrLoans).staticLoans := by
    simp only [SymState.withGhostStaticLoans, hstat]
  have hloc_ext : (Ω₁.withGhostStaticLoans extShrLoans).locals = (Ω₂.withGhostStaticLoans extShrLoans).locals := by
    simp only [SymState.withGhostStaticLoans, hloc]
  have hanon_ext : (Ω₁.withGhostStaticLoans extShrLoans).anons = (Ω₂.withGhostStaticLoans extShrLoans).anons := by
    simp only [SymState.withGhostStaticLoans, hanon]
  have hev_ne_sb : ∀ {v τ a}, EvalSymVal krate opaqueAdts ctx sglobSig (Ω₁.withGhostStaticLoans extShrLoans) vals_symB v τ a →
      (∀ ℓ, v.containsBorrowShrRes ℓ = true → ℓ ≠ ℓ_drop) →
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω₂.withGhostStaticLoans extShrLoans) vals_symB v τ a :=
    os_evalSymVal_congr_loc_an_stat_guarded_p2 hloc_ext hanon_ext hst_ext (fun ℓ => ℓ ≠ ℓ_drop) hext_shr hkeep_ext rfl
  have hin_ne_sb : ∀ {snap v_sym τ}, SymBInnerCoherent opaqueAdts ctx sglobSig (Ω₁.withGhostStaticLoans extShrLoans) vals_symB snap v_sym τ →
      (∀ ℓ, snap.containsBorrowShrRes ℓ = true → ℓ ≠ ℓ_drop) →
      SymBInnerCoherent opaqueAdts ctx sglobSig (Ω₂.withGhostStaticLoans extShrLoans) vals_symB snap v_sym τ :=
    fun hc hk => os_symBInnerCoherent_congr_loc_an_stat_guarded hloc_ext hanon_ext hst_ext (fun ℓ => ℓ ≠ ℓ_drop) hext_shr hkeep_ext rfl _ _ _ hc hk
  have hcs_env : ∀ {σ τ' v}, symValContainsSymBTy σ τ' v → v.containsSymB σ = true := by
    intro σ τ' v h; induction h with
    | symB => simp [SymVal.containsSymB]
    | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSymB] using ih
    | tuple hmem _ ih | variant hmem _ ih | array hmem _ ih | slice hmem _ ih =>
      simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hmem, ih⟩
  have hleaf_res : ∀ {ℓ : LLBC.Loan} {v : SymVal}, symValContainsBorrowShrLeaf ℓ v → v.containsBorrowShrRes ℓ = true := by
    intro ℓ v; induction v using SymVal.ind with
    | borrowShr _ _ => intro h; cases h; simp [SymVal.containsBorrowShrRes]
    | box _ ih => intro h; cases h with | box h' => simpa [SymVal.containsBorrowShrRes] using ih h'
    | borrowMut _ _ ih => intro h; cases h with | borrowMut h' => simpa [SymVal.containsBorrowShrRes] using ih h'
    | loanShr _ _ ih => intro h; cases h with | loanShr h' => simpa [SymVal.containsBorrowShrRes] using ih h'
    | tuple fs ih =>
      intro h; cases h with | tuple hm h' =>
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, hm, ih _ hm h'⟩
    | variant _ _ _ fs ih =>
      intro h; cases h with | variant hm h' =>
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, hm, ih _ hm h'⟩
    | array _ fs ih =>
      intro h; cases h with | array hm h' =>
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, hm, ih _ hm h'⟩
    | slice _ fs ih =>
      intro h; cases h with | slice hm h' =>
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, hm, ih _ hm h'⟩
    | _ => intro h; cases h
  have hc_ty_res : ∀ {ℓ ty_b v}, symValContainsBorrowShrTy ℓ ty_b v → v.containsBorrowShrRes ℓ = true :=
    fun h => hleaf_res (symValContainsBorrowShrLeaf_iff_exists_ty.mpr ⟨_, h⟩)
  have hres_ty_res : ∀ {ℓ : LLBC.Loan} {ty : SymTy} {v : SymVal}, symValContainsBorrowResTy ℓ ty v → v.containsBorrowShrRes ℓ = true := by
    intro ℓ ty v h; induction h <;> simp_all [SymVal.containsBorrowShrRes]; all_goals ((try simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]); exact ⟨_, ‹_›, ‹_›⟩)
  have hc_sb2_to_1 : ∀ {σ τ}, SymStateContainsEnvSymBTy Ω₂ σ τ → SymStateContainsEnvSymBTy Ω₁ σ τ := fun {σ τ} hc => by
    rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A₂, hA₂, ⟨ℓ, v, he, hv⟩ | ⟨ℓ, sn, he, hv⟩⟩
    · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
    · obtain ⟨A₁, hA₁, he₁⟩ := habs_sub A₂ hA₂ (.borrowMut ℓ v) he
      exact Or.inr (Or.inr ⟨A₁, hA₁, Or.inl ⟨ℓ, v, he₁, hv⟩⟩)
    · obtain ⟨A₁, hA₁, he₁⟩ := habs_sub A₂ hA₂ (.loanShr ℓ sn) he
      exact Or.inr (Or.inr ⟨A₁, hA₁, Or.inr ⟨ℓ, sn, he₁, hv⟩⟩)
  have hsb_from_env : ∀ {σ τ}, SymStateContainsEnvSymBTy Ω₂ σ τ → Ω₂.containsSymB σ := fun {σ τ} hc => by
    rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A₂, hA₂, ⟨ℓ, v, he, hv⟩ | ⟨ℓ, sn, he, hv⟩⟩
    · exact Or.inl ⟨x, v, hx, hcs_env hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, hcs_env hv⟩)
    · exact Or.inr (Or.inr ⟨A₂, hA₂, List.any_eq_true.mpr ⟨.borrowMut ℓ v, he, by simpa [AbsProjEntry.containsSymB] using hcs_env hv⟩⟩)
    · exact Or.inr (Or.inr ⟨A₂, hA₂, List.any_eq_true.mpr ⟨.loanShr ℓ sn, he, by simpa [AbsProjEntry.containsSymB] using hcs_env hv⟩⟩)
  { staticSigValid := fun g e hs => by simpa [SymState.getStaticLoan?, ← hstat] using hcoh.staticSigValid g e hs
    staticLoansWf := by simpa [← hstat] using hcoh.staticLoansWf
    symCoherent := fun σ τ hc => by
      have hc₁ : SymStateContainsEnvSymTy Ω₁ σ τ := by
        rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A₂, hA₂, ⟨ℓ, v, he, hv⟩ | ⟨ℓ, sn, he, hv⟩⟩
        · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
        · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
        · obtain ⟨A₁, hA₁, he₁⟩ := habs_sub A₂ hA₂ (.borrowMut ℓ v) he
          exact Or.inr (Or.inr ⟨A₁, hA₁, Or.inl ⟨ℓ, v, he₁, hv⟩⟩)
        · obtain ⟨A₁, hA₁, he₁⟩ := habs_sub A₂ hA₂ (.loanShr ℓ sn) he
          exact Or.inr (Or.inr ⟨A₁, hA₁, Or.inr ⟨ℓ, sn, he₁, hv⟩⟩)
      simpa only [← hvals] using hcoh.symCoherent σ τ hc₁
    symBCoherent := fun σ τ hc => by
      have hsb₂ : Ω₂.containsSymB σ := hsb_from_env hc
      rcases hcoh.symBCoherent σ τ (hc_sb2_to_1 hc) with
        ⟨e, a_l1, heq, hget, heq_orig, hv, hev⟩ |
        ⟨elemTy', len, e, a_sl, a_arr, heq, rfl, heq_orig, hget, hsl, harr, hlen, hcast, hev⟩
      · exact Or.inl ⟨e, a_l1, heq, hget, heq_orig, hvals ▸ hv, hev_ne_sb hev fun ℓ hc' heq' => by
          rw [heq', (hnoSymB σ e (hsb_sub σ hsb₂) hget).1] at hc'; cases hc'⟩
      · exact Or.inr ⟨elemTy', len, e, a_sl, a_arr, heq, rfl, heq_orig, hget, hvals ▸ hsl, hvals ▸ harr, hlen, hcast,
          hev_ne_sb hev fun ℓ hc' heq' => by rw [heq', (hnoSymB σ e (hsb_sub σ hsb₂) hget).1] at hc'; cases hc'⟩
    symBPlainSymCoherent := fun σ_b e s τ₀ hΩ => hcoh.symBPlainSymCoherent σ_b e s τ₀ (hsb_sub σ_b hΩ)
    symBInnerCoherent := fun σ_b e hΩ hg =>
      hin_ne_sb (hcoh.symBInnerCoherent σ_b e (hsb_sub σ_b hΩ) hg) fun ℓ hc heq => by
        rw [heq, (hnoSymB σ_b e (hsb_sub σ_b hΩ) hg).2] at hc; cases hc
    pinCoherent := fun ℓ sn H a w u ⟨h, hr⟩ hp => by
      have hr1 : h.read? Ω₁ = some (.loanShr ℓ sn) := by
        cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hr
      obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ sn H a w u ⟨h, hr1⟩ hp
      exact ⟨τ_s, hres, a_l1, hrel, hev_ne hev fun ℓ₀ hc heq =>
        hkeep_Ω (.symHole h) ℓ sn ℓ₀ rfl hr1 hc heq⟩
    sglobCoherent := hcoh.sglobCoherent
    shrLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
      have hc₁ : ((∃ x v, Ω₁.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
          (∃ u v, Ω₁.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
          (∃ A ∈ Ω₁.abs, (.borrowShr ℓ ty_b ∈ A.entries) ∨
            (∃ ℓ' v, .loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
            (∃ ℓ' v, .borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v))) := by
        rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A₂, hA₂, he | ⟨ℓ', v, he, hv⟩ | ⟨ℓ', v, he, hv⟩⟩
        · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
        · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
        · obtain ⟨A₁, hA₁, he₁⟩ := habs_sub A₂ hA₂ (.borrowShr ℓ ty_b) he
          exact Or.inr (Or.inr ⟨A₁, hA₁, Or.inl he₁⟩)
        · obtain ⟨A₁, hA₁, he₁⟩ := habs_sub A₂ hA₂ (.loanShr ℓ' v) he
          exact Or.inr (Or.inr ⟨A₁, hA₁, Or.inr (Or.inl ⟨ℓ', v, he₁, hv⟩)⟩)
        · obtain ⟨A₁, hA₁, he₁⟩ := habs_sub A₂ hA₂ (.borrowMut ℓ' v) he
          exact Or.inr (Or.inr ⟨A₁, hA₁, Or.inr (Or.inr ⟨ℓ', v, he₁, hv⟩)⟩)
      have hne : ℓ ≠ ℓ_drop := fun heq_l => hnoBor (by
        subst heq_l
        rcases hc₁ with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A₁, hA₁, he | ⟨ℓ', v, he, hv⟩ | ⟨ℓ', v, he, hv⟩⟩
        · exact Or.inl ⟨x, v, hx, hc_ty_res hv⟩
        · exact Or.inr (Or.inl ⟨u, v, hu, hc_ty_res hv⟩)
        · exact Or.inr (Or.inr ⟨A₁, hA₁, List.any_eq_true.mpr ⟨.borrowShr ℓ ty_b, he, by simp [AbsProjEntry.containsBorrowShrRes]⟩⟩)
        · exact Or.inr (Or.inr ⟨A₁, hA₁, List.any_eq_true.mpr ⟨.loanShr ℓ' v, he, by simp [AbsProjEntry.containsBorrowShrRes, hc_ty_res hv]⟩⟩)
        · exact Or.inr (Or.inr ⟨A₁, hA₁, List.any_eq_true.mpr ⟨.borrowMut ℓ' v, he, by simp [AbsProjEntry.containsBorrowShrRes, hc_ty_res hv]⟩⟩))
      rcases hcoh.shrLoanSnapEval ℓ ty_b τ hc₁ heq hcar with
        ⟨t, sn, hf, ht, hr, a, hev⟩ | hsg | ⟨ty_s, a_st, hst, hng, hvst, heqT, hcarT⟩
      · obtain ⟨t', hf', ht', hr'⟩ : ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
            t'.read? Ω₂ = some (.loanShr ℓ sn) := by
          cases t with
          | symHole sh =>
            refine ⟨.symHole sh, osm_findLoanShr?_hole_congr hloc hanon hf, rfl, ?_⟩
            cases sh <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr
          | absHole aid idx C => exact habs_shr ℓ aid idx C sn hne hf hr
          | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht
        exact Or.inl ⟨t', sn, hf', ht', hr', a, hev_ne hev fun ℓ₀ hc0 heq0 => hkeep_Ω t ℓ sn ℓ₀ ht hr hc0 heq0⟩
      · exact Or.inr (Or.inl hsg)
      · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, ← hstat] using hst,
          hng, hvals ▸ hvst, heqT, hcarT⟩)
    resLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
      obtain ⟨t, sn, hf, ht, hr, a, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ
        (by simpa [SymState.getLocal?, SymState.getAnon?, hloc, hanon] using hc) heq hcar
      have hne : ℓ ≠ ℓ_drop := fun heq0 => hnoBor (by
        rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩
        · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, heq0 ▸ hres_ty_res hv⟩
        · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, heq0 ▸ hres_ty_res hv⟩))
      obtain ⟨t', hf', ht', hr'⟩ : ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
          t'.read? Ω₂ = some (.loanShr ℓ sn) := by
        cases t with
        | symHole sh =>
          refine ⟨.symHole sh, osm_findLoanShr?_hole_congr hloc hanon hf, rfl, ?_⟩
          cases sh <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc, ← hanon] using hr
        | absHole aid idx C => exact habs_shr ℓ aid idx C sn hne hf hr
        | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht
      exact ⟨t', sn, hf', ht', hr', a, hev_ne hev fun ℓ₀ hc0 heq0 => hkeep_Ω t ℓ sn ℓ₀ ht hr hc0 heq0⟩ }

theorem os_anonMutPayloads_congr_eval {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω₁ Ω₂ : SymState) (env₁ env₂ : SymExecEnv ctx)
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none)
    (hanon : Ω₁.anons = Ω₂.anons)
    (hvals : env₂.vals = env₁.vals)
    (hio : env₂.innerOrigin = env₁.innerOrigin)
    (hev : ∀ {w : SymVal} {τ_in : SymTy} {a_in : ctx.carrier τ_in},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env₁.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env₂.vals w τ_in a_in)
    (llbcAnon : LLBC.Unnamed → LLBCVal := fun _ => .unit) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω₁ env₁ anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω₂ env₂ anonApp? llbcAnon :=
  AnonMutPayloads_congr_eval env ctx bridge γt U opaqueAdts sglobSig anonTy?
    (fun _ _ => rfl) (fun _ _ _ => .rfl) (fun _ _ _ h => hev h)
    (fun _ _ _ => by rw [hvals]) (fun _ _ _ _ hb => by rwa [hvals] at hb)
    (fun _ _ _ _ => by rw [hio]) hanon.symm anonApp? llbcAnon

theorem os_symBLeafCoherent_congr_merge {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {Ω₁ Ω₂ : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {vals_symB : SymValEnv ctx} {env₁ env₂ : SymExecEnv ctx}
    (hvals : env₂.vals = env₁.vals)
    (hsyms : ∀ s ∈ Ω₂.allSyms, s ∈ Ω₁.allSyms)
    (hsb_sub : ∀ σ, Ω₂.containsSymB σ → Ω₁.containsSymB σ)
    (hsb : SymBLeafCoherent env ctx bridge Ω₁ Γ Γ_symB vals_symB env₁)
    (hstat : Ω₁.staticLoans = Ω₂.staticLoans := by rfl) :
    SymBLeafCoherent env ctx bridge Ω₂ Γ Γ_symB vals_symB env₂ :=
  ⟨fun s hs τ => (hsb.1 s (hsyms s hs) τ).trans (by rw [hvals]),
   fun ℓ ty hst => (hsb.2.1 ℓ ty (by simpa [SymState.getStaticLoan?, hstat] using hst)).trans (by rw [hvals]),
   fun σ e hc hg => hsb.2.2 σ e (hsb_sub σ hc) hg⟩

/-! ## Section 1: Pure Merge Invariants & Phase-2 `CharonWireCoherent` Preservation -/

/-- `noSelfMutConflict A = true` iff `A` does not hold both `.loanMut ℓ _` and `.borrowMut ℓ _` for the same `ℓ`. -/
def noSelfMutConflict (A : RegionAbs) : Bool :=
  !(A.entries.any fun e₁ =>
    match e₁ with
    | .loanMut ℓ _ => A.containsBorrowMut ℓ
    | _ => false)

private theorem os_mergeAbs_loanShr_mem :
    ∀ {B₁ A₂ A_merged : RegionAbs}, MergeAbs B₁ A₂ A_merged →
      ∀ (e : AbsProjEntry) (v : SymVal) (C : SymValCtx) (ℓ : LLBC.Loan) (snap : SymVal),
        (e ∈ B₁.entries ∨ e ∈ A₂.entries) →
        e.val? = some v → C.extract? v = some (.loanShr ℓ snap) →
        e ∈ A_merged.entries
  | _, _, _, .union _ _ _ _ _ _ => fun _ _ _ _ _ h _ _ => List.mem_append.mpr h
  | _, _, _, .mutCancel hes₁ hes₂ hplain hrest => fun e v C ℓ snap h hv hex => by
    have hnot_bm : ∀ {v₀ : SymVal}, v₀.hasNoLoansOrBorrows = true →
        ∀ ℓ₀, e = .borrowMut ℓ₀ v₀ → False := fun {v₀} hp ℓ₀ heq => by
      subst heq; simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
      cases C with
      | hole => cases hex
      | borrowMut _ C' =>
        simp only [SymValCtx.extract?] at hex
        split at hex <;> try contradiction
        have hplug_loans : ∀ (C₀ : SymValCtx), (C₀.plug (.loanShr ℓ snap)).hasLoans = true := fun C₀ => by
          induction C₀ with
          | hole | loanShr _ _ => simp [SymValCtx.plug, SymVal.hasLoans]
          | box _ ih | borrowMut _ _ ih => simpa [SymValCtx.plug, SymVal.hasLoans] using ih
          | tuple _ C₁ _ ih | variant _ _ _ _ C₁ _ ih | array _ _ C₁ _ ih | slice _ _ C₁ _ ih =>
            simp only [SymValCtx.plug, SymVal.hasLoans, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
            exact ⟨C₁.plug (.loanShr ℓ snap), by simp, ih⟩
        rw [SymValCtx.extract?_eq_some_iff.mp hex] at hp
        simp [SymVal.hasNoLoansOrBorrows, hplug_loans C'] at hp
      | _ => simp [SymValCtx.extract?] at hex
    refine os_mergeAbs_loanShr_mem hrest e v C ℓ snap ?_ hv hex
    rcases h with h1 | h2
    · rw [hes₁] at h1; simp only [List.mem_append, List.mem_singleton] at h1
      rcases h1 with (ha | rfl) | hb
      · exact Or.inl (List.mem_append_left _ ha)
      · simp [AbsProjEntry.val?] at hv
      · exact Or.inl (List.mem_append_right _ hb)
    · rw [hes₂] at h2; simp only [List.mem_append, List.mem_singleton] at h2
      rcases h2 with (ha | rfl) | hb
      · exact Or.inr (List.mem_append_left _ ha)
      · exact False.elim (hnot_bm hplain _ rfl)
      · exact Or.inr (List.mem_append_right _ hb)
  | _, _, _, .shrCancel _ hes₂ hrest => fun e v C ℓ snap h hv hex => by
    refine os_mergeAbs_loanShr_mem hrest e v C ℓ snap ?_ hv hex
    rcases h with h1 | h2
    · exact Or.inl h1
    · rw [hes₂] at h2; simp only [List.mem_append, List.mem_singleton] at h2
      rcases h2 with (ha | rfl) | hb
      · exact Or.inr (List.mem_append_left _ ha)
      · simp [AbsProjEntry.val?] at hv
      · exact Or.inr (List.mem_append_right _ hb)
  | _, _, _, .projCancel hes₁ hes₂ _ hrest => fun e v C ℓ snap h hv hex => by
    refine os_mergeAbs_loanShr_mem hrest e v C ℓ snap ?_ hv hex
    rcases h with h1 | h2
    · rw [hes₁] at h1; simp only [List.mem_append, List.mem_singleton] at h1
      rcases h1 with (ha | rfl) | hb
      · exact Or.inl (List.mem_append_left _ ha)
      · simp [AbsProjEntry.val?] at hv
      · exact Or.inl (List.mem_append_right _ hb)
    · rw [hes₂] at h2; simp only [List.mem_append, List.mem_singleton] at h2
      rcases h2 with (ha | rfl) | hb
      · exact Or.inr (List.mem_append_left _ ha)
      · simp [AbsProjEntry.val?] at hv
      · exact Or.inr (List.mem_append_right _ hb)

theorem os_merge_findLoanShr_preserve
    {Ω : SymState} {A₁ A₂ B₁ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hB₁_ent : B₁.entries = A₁.entries) (hmerge : MergeAbs B₁ A₂ A_merged)
    (hua' : (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged).AllUniqueAbs)
    (huniq' : (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged).UniqueLoanDefs) :
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    ∀ ℓ aid idx C snap,
      findLoanShr? Ω ℓ = some (.absHole aid idx C) →
      (SymReadTarget.absHole aid idx C).read? Ω = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω' = some (.loanShr ℓ snap) := by
  intro Ω' ℓ aid idx C snap hf hr
  let Ω_rem := (Ω.removeAbs A₁.id).removeAbs A₂.id
  have hΩ'_eq : { Ω_rem with abs := Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id) }.pushAbs A_merged = Ω' := by
    dsimp only [Ω', Ω_rem, SymState.rewriteParentAll, SymState.dedupParentsAll, SymState.pushAbs, dagCompose_updRemAbs]
    rw [List.map_map, List.map_map]; rfl
  have huniq_eq : ∀ {X Y : RegionAbs}, Ω.UniqueAbsAt X.id → Ω.findAbs? X.id = some X →
      Y ∈ Ω.abs → Y.id = X.id → Y = X := fun {X Y} hu hfX hY hid => by
    obtain ⟨as₁, as₂, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfX)
    dsimp only [SymState.UniqueAbsAt] at hu
    by_cases heq : Y = X
    · exact heq
    · exfalso; rw [hsp] at hY hu; rcases List.mem_append.mp hY with h1 | h2
      · have hp := (List.countP_pos_iff (p := fun Z : RegionAbs => Z.id == X.id)).mpr ⟨Y, h1, beq_iff_eq.mpr hid⟩
        simp [List.countP_append] at hu; omega
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact heq rfl
        · have hp := (List.countP_pos_iff (p := fun Z : RegionAbs => Z.id == X.id)).mpr ⟨Y, h3, beq_iff_eq.mpr hid⟩
          simp [List.countP_append] at hu; omega
  simp only [SymReadTarget.read?] at hr
  cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
  rename_i A₀; cases he : A₀.entries[idx]? <;> simp only [he] at hr <;> try contradiction
  rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
  have hA₀_mem : A₀ ∈ Ω.abs := List.mem_of_find?_eq_some hfa
  have he_mem : e ∈ A₀.entries := List.mem_of_getElem? he
  have hAm_mem : A_merged ∈ Ω'.abs := by rw [← hΩ'_eq]; dsimp only [SymState.pushAbs]; simp
  have hex₂ : ∃ A₂' ∈ Ω'.abs, ∃ (idx₂ : Nat) (C₂ : SymValCtx),
      A₂'.entries[idx₂]?.bind (fun (e : AbsProjEntry) => e.val?.bind C₂.extract?) = some (SymVal.loanShr ℓ snap) := by
    by_cases h1 : A₀.id = A₁.id
    · have hAeq := huniq_eq huniq₁ hA₁ hA₀_mem h1; subst A₀
      have he_am := os_mergeAbs_loanShr_mem hmerge e v C ℓ snap (Or.inl (hB₁_ent ▸ he_mem)) hv hex
      obtain ⟨idx₂, hidx₂⟩ := List.mem_iff_getElem?.mp he_am
      exact ⟨A_merged, hAm_mem, idx₂, C, by simp [hidx₂, hv, hex]⟩
    · by_cases h2 : A₀.id = A₂.id
      · have hAeq := huniq_eq huniq₂ hA₂ hA₀_mem h2; subst A₀
        have he_am := os_mergeAbs_loanShr_mem hmerge e v C ℓ snap (Or.inr he_mem) hv hex
        obtain ⟨idx₂, hidx₂⟩ := List.mem_iff_getElem?.mp he_am
        exact ⟨A_merged, hAm_mem, idx₂, C, by simp [hidx₂, hv, hex]⟩
      · have hrem : A₀ ∈ Ω_rem.abs := dagCompose_mem_removeAbs2_iff.mpr ⟨hA₀_mem, h1, h2⟩
        have hmem' : dagCompose_updRemAbs A₁.id A₂.id A_merged.id A₀ ∈ Ω'.abs := by
          rw [← hΩ'_eq]; dsimp only [SymState.pushAbs]; exact List.mem_append_left _ (List.mem_map_of_mem hrem)
        exact ⟨dagCompose_updRemAbs A₁.id A₂.id A_merged.id A₀, hmem', idx, C, by simp [dagCompose_updRemAbs_entries, he, hv, hex]⟩
  exact os_findLoanShr?_abs_preserve (Ω₁ := Ω) (Ω₂ := Ω') rfl rfl hua' huniq' hf hex₂

theorem os_mergeAbs_entries_sub :
    ∀ {B₁ A₂ A_merged : RegionAbs}, MergeAbs B₁ A₂ A_merged →
      ∀ e ∈ A_merged.entries, e ∈ B₁.entries ∨ e ∈ A₂.entries
  | _, _, _, .union _ _ _ _ _ _ => fun _ he => List.mem_append.mp he
  | _, _, _, .mutCancel hes₁ hes₂ _ hrest => fun e he => by
    rcases os_mergeAbs_entries_sub hrest e he with h1 | h2
    · rw [hes₁]; simp only [List.mem_append] at h1 ⊢; exact Or.inl (h1.elim (fun a => Or.inl (Or.inl a)) Or.inr)
    · rw [hes₂]; simp only [List.mem_append] at h2 ⊢; exact Or.inr (h2.elim (fun a => Or.inl (Or.inl a)) Or.inr)
  | _, _, _, .shrCancel _ hes₂ hrest => fun e he => by
    rcases os_mergeAbs_entries_sub hrest e he with h1 | h2
    · exact Or.inl h1
    · rw [hes₂]; simp only [List.mem_append] at h2 ⊢; exact Or.inr (h2.elim (fun a => Or.inl (Or.inl a)) Or.inr)
  | _, _, _, .projCancel hes₁ hes₂ _ hrest => fun e he => by
    rcases os_mergeAbs_entries_sub hrest e he with h1 | h2
    · rw [hes₁]; simp only [List.mem_append] at h1 ⊢; exact Or.inl (h1.elim (fun a => Or.inl (Or.inl a)) Or.inr)
    · rw [hes₂]; simp only [List.mem_append] at h2 ⊢; exact Or.inr (h2.elim (fun a => Or.inl (Or.inl a)) Or.inr)

private theorem os_findSome?_mem_spec {α β : Type _} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?_cons] at h
    cases fx : f x with
    | some y => rw [fx] at h; injection h with hy; subst hy; exact ⟨x, .head _, fx⟩
    | none => rw [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩

private theorem os_cancelMatchingProjsAux_borrowMut_mem :
    ∀ (n : Nat) (es₁ es₂ : List AbsProjEntry),
      (∀ ℓ v, .borrowMut ℓ v ∈ es₁ → .borrowMut ℓ v ∈ (cancelMatchingProjsAux n es₁ es₂).1) ∧
      (∀ ℓ v, .borrowMut ℓ v ∈ es₂ → .borrowMut ℓ v ∈ (cancelMatchingProjsAux n es₁ es₂).2)
  | 0, _, _ => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | n + 1, es₁, es₂ => by
    simp only [cancelMatchingProjsAux]
    cases hs : cancelMatchingProjsStep? es₁ es₂ with
    | none => exact ⟨fun _ _ h => h, fun _ _ h => h⟩
    | some p =>
      obtain ⟨ih₁, ih₂⟩ := os_cancelMatchingProjsAux_borrowMut_mem n p.1 p.2
      dsimp only [cancelMatchingProjsStep?] at hs
      obtain ⟨⟨pre₁, e₁, suf₁⟩, hm₁, hres₁⟩ := os_findSome?_mem_spec hs
      cases e₁ with
      | projLoans σ τ₁ R₁ =>
        obtain ⟨⟨pre₂, e₂, suf₂⟩, hm₂, hres₂⟩ := os_findSome?_mem_spec hres₁
        cases e₂ with
        | projBorrows σ' τ₂ R₂ =>
          dsimp only at hres₂; split at hres₂ <;> try contradiction
          injection hres₂ with hpeq; subst hpeq
          have hes₁ := listSplits_mem_spec hm₁; have hes₂ := listSplits_mem_spec hm₂
          refine ⟨fun ℓ v h => ih₁ ℓ v ?_, fun ℓ v h => ih₂ ℓ v ?_⟩
          · rw [hes₁] at h; simp only [List.mem_append, List.mem_singleton] at h ⊢
            rcases h with (h1 | hc) | h2; exact Or.inl h1; cases hc; exact Or.inr h2
          · rw [hes₂] at h; simp only [List.mem_append, List.mem_singleton] at h ⊢
            rcases h with (h1 | hc) | h2; exact Or.inl h1; cases hc; exact Or.inr h2
        | _ => simp at hres₂
      | _ => simp at hres₁

private theorem os_cancelMatchingProjs_loanMut_sub :
    ∀ (n : Nat) (es₁ es₂ : List AbsProjEntry) (ℓ : LLBC.Loan) (ty : SymTy),
      .loanMut ℓ ty ∈ (cancelMatchingProjsAux n es₁ es₂).1 → .loanMut ℓ ty ∈ es₁
  | 0, _, _, _, _, h => h
  | n + 1, es₁, es₂, ℓ, ty, h => by
    simp only [cancelMatchingProjsAux] at h
    cases hs : cancelMatchingProjsStep? es₁ es₂ with
    | none => rw [hs] at h; exact h
    | some p =>
      rw [hs] at h
      have hsub := os_cancelMatchingProjs_loanMut_sub n p.1 p.2 ℓ ty h
      dsimp only [cancelMatchingProjsStep?] at hs
      obtain ⟨⟨pre₁, e₁, suf₁⟩, hm₁, hres₁⟩ := os_findSome?_mem_spec hs
      cases e₁ with
      | projLoans _ _ _ =>
        obtain ⟨⟨pre₂, e₂, suf₂⟩, _, hres₂⟩ := os_findSome?_mem_spec hres₁
        cases e₂ with
        | projBorrows _ _ _ =>
          dsimp only at hres₂; split at hres₂ <;> try contradiction
          injection hres₂ with hpeq; subst hpeq
          rw [listSplits_mem_spec hm₁]; simp only [List.mem_append] at hsub ⊢
          exact hsub.elim (fun a => Or.inl (Or.inl a)) Or.inr
        | _ => simp at hres₂
      | _ => simp at hres₁

private theorem os_cancelMatchingMutBorrowsAux_borrowMut_pres (Ω_rem : SymState) :
    ∀ (n : Nat) (es₁ es₂ : List AbsProjEntry),
      (∀ ℓ₁ v₁, .borrowMut ℓ₁ v₁ ∈ es₁ → .borrowMut ℓ₁ v₁ ∈ (cancelMatchingMutBorrowsAux Ω_rem n es₁ es₂).1) ∧
      (∀ ℓ₂ v₂, .borrowMut ℓ₂ v₂ ∈ es₂ → (∀ ty, .loanMut ℓ₂ ty ∉ es₁) →
        .borrowMut ℓ₂ v₂ ∈ (cancelMatchingMutBorrowsAux Ω_rem n es₁ es₂).2)
  | 0, _, _ => ⟨fun _ _ h => h, fun _ _ h _ => h⟩
  | n + 1, es₁, es₂ => by
    simp only [cancelMatchingMutBorrowsAux]
    cases hs : cancelMatchingMutBorrowsStep? Ω_rem es₁ es₂ with
    | none => exact ⟨fun _ _ h => h, fun _ _ h _ => h⟩
    | some p =>
      obtain ⟨ih₁, ih₂⟩ := os_cancelMatchingMutBorrowsAux_borrowMut_pres Ω_rem n p.1 p.2
      dsimp only [cancelMatchingMutBorrowsStep?] at hs
      obtain ⟨⟨pre₁, e₁, suf₁⟩, hm₁, hres₁⟩ := os_findSome?_mem_spec hs
      cases e₁ with
      | loanMut ℓ ty =>
        obtain ⟨⟨pre₂, e₂, suf₂⟩, hm₂, hres₂⟩ := os_findSome?_mem_spec hres₁
        cases e₂ with
        | borrowMut ℓ' v =>
          dsimp only at hres₂; split at hres₂ <;> try contradiction
          rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with ⟨⟨⟨⟨rfl, _⟩, _⟩, _⟩, _⟩
          injection hres₂ with hpeq; subst hpeq
          have hes₁ := listSplits_mem_spec hm₁; have hes₂ := listSplits_mem_spec hm₂
          refine ⟨fun ℓ₁ v₁ h => ih₁ ℓ₁ v₁ ?_, fun ℓ₂ v₂ h hno => ih₂ ℓ₂ v₂ ?_ fun ty' h' => ?_⟩
          · rw [hes₁] at h; simp only [List.mem_append, List.mem_singleton] at h ⊢
            rcases h with (h1 | hc) | h2; exact Or.inl h1; cases hc; exact Or.inr h2
          · rw [hes₂] at h; simp only [List.mem_append, List.mem_singleton] at h ⊢
            rcases h with (h1 | hc) | h2
            · exact Or.inl h1
            · cases hc; exact absurd (by rw [hes₁]; simp) (hno ty)
            · exact Or.inr h2
          · apply hno ty'; rw [hes₁]; simp only [List.mem_append] at h' ⊢
            exact h'.elim (fun a => Or.inl (Or.inl a)) Or.inr
        | _ => simp at hres₂
      | _ => simp at hres₁

private theorem os_cancelMatchingShrBorrowsAux_borrowMut_pres (Ω_rem : SymState) (es₁ : List AbsProjEntry) :
    ∀ (n : Nat) (es₂ : List AbsProjEntry) ℓ v,
      .borrowMut ℓ v ∈ es₂ → .borrowMut ℓ v ∈ cancelMatchingShrBorrowsAux Ω_rem es₁ n es₂
  | 0, _, _, _, h => h
  | n + 1, es₂, ℓ, v, h => by
    simp only [cancelMatchingShrBorrowsAux]
    cases hs : cancelMatchingShrBorrowsStep? Ω_rem es₁ es₂ with
    | none => exact h
    | some es₂' =>
      refine os_cancelMatchingShrBorrowsAux_borrowMut_pres Ω_rem es₁ n es₂' ℓ v ?_
      dsimp only [cancelMatchingShrBorrowsStep?] at hs
      obtain ⟨⟨pre₂, e₂, suf₂⟩, hm₂, hres₂⟩ := os_findSome?_mem_spec hs
      cases e₂ with
      | borrowShr _ _ =>
        dsimp only at hres₂; split at hres₂ <;> try contradiction
        injection hres₂ with hpeq; subst hpeq
        rw [listSplits_mem_spec hm₂] at h; simp only [List.mem_append, List.mem_singleton] at h ⊢
        rcases h with (h1 | hc) | h2; exact Or.inl h1; cases hc; exact Or.inr h2
      | _ => simp at hres₂

private theorem os_mergeAbs_mut_count_le :
    ∀ {C₁ C₂ A : RegionAbs}, MergeAbs C₁ C₂ A → ∀ ℓ : LLBC.Loan,
      (mutLoansInAbs C₁).count ℓ + (mutBorrowsInAbs A).count ℓ ≤
        (mutLoansInAbs A).count ℓ + (mutBorrowsInAbs C₁).count ℓ + (mutBorrowsInAbs C₂).count ℓ
  | _, _, _, .union C₁ C₂ _ _ _ _ => fun ℓ => by
    simp only [mutLoansInAbs, mutBorrowsInAbs, List.flatMap_append, List.count_append]; omega
  | _, _, _, @MergeAbs.mutCancel C₁ C₂ A ℓ₀ ty v pre₁ suf₁ pre₂ suf₂ hes₁ hes₂ hplain hrest => fun ℓ => by
    have ih := os_mergeAbs_mut_count_le hrest ℓ
    have hnl : v.hasLoans = false ∧ v.hasBorrows = false := (SymVal.hasNoLoansOrBorrows_iff v).mp hplain
    have hvb : mutBorrowsInVal v = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun ℓ' hm => ?_
      have hcb := (mem_mutBorrowsInVal_iff ℓ' v).mp hm
      suffices ∀ (w : SymVal), w.hasBorrows = false → w.containsBorrowMut ℓ' = true → False from
        this v hnl.2 hcb
      intro w; induction w using SymVal.ind with
      | borrowMut _ _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | symB _ _ =>
        intro hb0 _; simp [SymVal.hasBorrows] at hb0
      | box _ ihv | loanShr _ _ ihv =>
        intro hb0 hcw
        exact ihv (by simpa [SymVal.hasBorrows] using hb0) (by simpa [SymVal.containsBorrowMut] using hcw)
      | tuple fs ihv | variant _ _ _ fs ihv | array _ fs ihv | slice _ fs ihv =>
        intro hb0 hcw
        simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hcw
        simp only [SymVal.hasBorrows, List.any_eq_false] at hb0
        rcases hcw with ⟨f, hf, hcf⟩
        exact ihv f hf (Bool.eq_false_iff.mpr (hb0 ⟨f, hf⟩ (List.mem_attach _ _))) hcf
      | _ => intro _ hcw; simp [SymVal.containsBorrowMut] at hcw
    have hl1 : (mutLoansInAbs C₁).count ℓ =
        (mutLoansInAbs { C₁ with entries := pre₁ ++ suf₁ }).count ℓ + (if ℓ₀ = ℓ then 1 else 0) := by
      simp only [mutLoansInAbs, hes₁, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, mutLoansInAbsEntry, List.count_append, List.count_singleton]
      split <;> simp_all <;> omega
    have hb1 : (mutBorrowsInAbs C₁).count ℓ = (mutBorrowsInAbs { C₁ with entries := pre₁ ++ suf₁ }).count ℓ := by
      simp only [mutBorrowsInAbs, hes₁, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, mutBorrowsInAbsEntry, List.count_append]
    have hb2 : (mutBorrowsInAbs C₂).count ℓ =
        (mutBorrowsInAbs { C₂ with entries := pre₂ ++ suf₂ }).count ℓ + (if ℓ₀ = ℓ then 1 else 0) := by
      simp only [mutBorrowsInAbs, hes₂, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, mutBorrowsInAbsEntry, hvb, List.count_append, List.count_cons, List.count_nil]
      split <;> simp_all <;> omega
    omega
  | _, _, _, @MergeAbs.shrCancel C₁ C₂ A ℓ₀ snap ty pre₂ suf₂ _ hes₂ hrest => fun ℓ => by
    have ih := os_mergeAbs_mut_count_le hrest ℓ
    have hb2 : (mutBorrowsInAbs C₂).count ℓ = (mutBorrowsInAbs { C₂ with entries := pre₂ ++ suf₂ }).count ℓ := by
      simp only [mutBorrowsInAbs, hes₂, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, mutBorrowsInAbsEntry, List.count_append]
    omega
  | _, _, _, @MergeAbs.projCancel C₁ C₂ A _ _ _ _ _ pre₁ suf₁ pre₂ suf₂ hes₁ hes₂ _ hrest => fun ℓ => by
    have ih := os_mergeAbs_mut_count_le hrest ℓ
    have hl1 : (mutLoansInAbs C₁).count ℓ = (mutLoansInAbs { C₁ with entries := pre₁ ++ suf₁ }).count ℓ := by
      simp only [mutLoansInAbs, hes₁, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, mutLoansInAbsEntry, List.count_append]
    have hb1 : (mutBorrowsInAbs C₁).count ℓ = (mutBorrowsInAbs { C₁ with entries := pre₁ ++ suf₁ }).count ℓ := by
      simp only [mutBorrowsInAbs, hes₁, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, mutBorrowsInAbsEntry, List.count_append]
    have hb2 : (mutBorrowsInAbs C₂).count ℓ = (mutBorrowsInAbs { C₂ with entries := pre₂ ++ suf₂ }).count ℓ := by
      simp only [mutBorrowsInAbs, hes₂, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, mutBorrowsInAbsEntry, List.count_append]
    omega

/-- Derive the post-cancellation cross-`borrowMut` non-collision obligation of
    `os_merge_wireCoherent` directly from Layer-1 `noDualNestedMutBorPostCancel Ω A₁ A₂ = true`
    plus `hnoUncancMut` and `CountingWF`. -/
theorem os_noBorOriginColl_of_guard {ext : ExtSigEnv} {Ω : SymState}
    (hwf : CountingWF ext Ω)
    {A₁ A₂ B₁ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hB₁_ent : B₁.entries = A₁.entries)
    (hmerge : MergeAbs B₁ A₂ A_merged)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoDual : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true) :
    A₁.canEnd = true → A₂.canEnd = true →
    ∀ ℓ₁ v₁ ty₁, .borrowMut ℓ₁ v₁ ∈ B₁.entries → .borrowMut ℓ₁ v₁ ∈ A_merged.entries →
      v₁.absBorrowMutPointeeTy? = some ty₁ → ty₁.hasBorrows = true →
    ∀ ℓ₂ v₂ ty₂, .borrowMut ℓ₂ v₂ ∈ A₂.entries → .borrowMut ℓ₂ v₂ ∈ A_merged.entries →
      v₂.absBorrowMutPointeeTy? = some ty₂ → ty₂.hasBorrows = true →
    False := by
  intro hc1 hc2 ℓ₁ v₁ ty₁ hb₁ _ hpt₁ htb₁ ℓ₂ v₂ ty₂ hb₂ hm₂ hpt₂ htb₂
  let Ω_rem := (Ω.removeAbs A₁.id).removeAbs A₂.id
  have hp1 := cntPerm_cons_removeAbs_of_findAbs? hA₁ huniq₁
  have hA₂' : (Ω.removeAbs A₁.id).findAbs? A₂.id = some A₂ := by
    rw [SymState.findAbs?_removeAbs_ne Ω hne.symm]; exact hA₂
  have huniq₂' : (Ω.removeAbs A₁.id).UniqueAbsAt A₂.id := by
    have hpeq := List.Perm.countP_eq (fun B : RegionAbs => B.id == A₂.id) hp1
    simp only [List.countP_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hpeq
    dsimp only [SymState.UniqueAbsAt] at huniq₂ ⊢; omega
  have hp2 := cntPerm_cons_removeAbs_of_findAbs? hA₂' huniq₂'
  have hp_all : Ω.abs.Perm (A₁ :: A₂ :: Ω_rem.abs) := hp1.trans (.cons A₁ hp2)
  have hno_loan : ∀ ty, .loanMut ℓ₂ ty ∉ A₁.entries := fun ty hlm => by
    have hlm₁ : A₁.containsLoanMut ℓ₂ = true :=
      List.any_eq_true.mpr ⟨.loanMut ℓ₂ ty, hlm, by simp [AbsProjEntry.containsLoanMut]⟩
    have hbm₂ : A₂.containsBorrowMut ℓ₂ = true :=
      List.any_eq_true.mpr ⟨.borrowMut ℓ₂ v₂, hb₂, by simp [AbsProjEntry.containsBorrowMut]⟩
    have hnc := hnoUncancMut ℓ₂ hlm₁ hbm₂
    have hcnt_am_l : (mutLoansInAbs A_merged).count ℓ₂ = 0 :=
      List.count_eq_zero.mpr (mt (mem_mutLoansInAbs_iff ℓ₂ A_merged).mp (by simp [hnc]))
    have hcnt_b1_l : 1 ≤ (mutLoansInAbs B₁).count ℓ₂ :=
      List.count_pos_iff.mpr ((mem_mutLoansInAbs_iff ℓ₂ B₁).mpr
        (List.any_eq_true.mpr ⟨.loanMut ℓ₂ ty, hB₁_ent ▸ hlm, by simp [AbsProjEntry.containsLoanMut]⟩))
    have hcnt_am_b : 1 ≤ (mutBorrowsInAbs A_merged).count ℓ₂ :=
      List.count_pos_iff.mpr ((mem_mutBorrowsInAbs_iff ℓ₂ A_merged).mpr
        (List.any_eq_true.mpr ⟨.borrowMut ℓ₂ v₂, hm₂, by simp [AbsProjEntry.containsBorrowMut]⟩))
    have hle_m := os_mergeAbs_mut_count_le hmerge ℓ₂
    have hud : Ω.allMutBorrows.Nodup :=
      (SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω).mp hwf.mutCons.uniqueBorrowMut
    have hle_u := (nodup_iff_count_le_one Ω.allMutBorrows).mp hud ℓ₂
    rw [SymState.count_allMutBorrows_eq, (cntPerm_flatMap hp_all mutBorrowsInAbs).count_eq ℓ₂] at hle_u
    simp only [List.flatMap_cons, List.count_append] at hle_u
    have hbe : mutBorrowsInAbs B₁ = mutBorrowsInAbs A₁ := by simp [mutBorrowsInAbs, hB₁_ent]
    rw [hbe] at hle_m
    omega
  have hrem1 : .borrowMut ℓ₁ v₁ ∈ (applyMultiCancel Ω_rem A₁.entries A₂.entries).1 := by
    dsimp only [applyMultiCancel]
    exact (os_cancelMatchingMutBorrowsAux_borrowMut_pres Ω_rem _ _ _).1 _ _
      ((os_cancelMatchingProjsAux_borrowMut_mem _ A₁.entries A₂.entries).1 _ _ (hB₁_ent ▸ hb₁))
  have hrem2 : .borrowMut ℓ₂ v₂ ∈ (applyMultiCancel Ω_rem A₁.entries A₂.entries).2 := by
    dsimp only [applyMultiCancel]
    refine os_cancelMatchingShrBorrowsAux_borrowMut_pres Ω_rem _ _ _ _ _ ?_
    refine (os_cancelMatchingMutBorrowsAux_borrowMut_pres Ω_rem _ _ _).2 _ _
      ((os_cancelMatchingProjsAux_borrowMut_mem _ A₁.entries A₂.entries).2 _ _ hb₂) fun ty h => ?_
    exact hno_loan ty (os_cancelMatchingProjs_loanMut_sub _ A₁.entries A₂.entries ℓ₂ ty h)
  have hboth : ((applyMultiCancel Ω_rem A₁.entries A₂.entries).1.any _root_.Aeneas.Sym.entryIsNestedMutBor &&
      (applyMultiCancel Ω_rem A₁.entries A₂.entries).2.any _root_.Aeneas.Sym.entryIsNestedMutBor) = true := by
    rw [Bool.and_eq_true]
    exact ⟨List.any_eq_true.mpr ⟨.borrowMut ℓ₁ v₁, hrem1, by simp [_root_.Aeneas.Sym.entryIsNestedMutBor, hpt₁, htb₁]⟩,
           List.any_eq_true.mpr ⟨.borrowMut ℓ₂ v₂, hrem2, by simp [_root_.Aeneas.Sym.entryIsNestedMutBor, hpt₂, htb₂]⟩⟩
  dsimp only [_root_.Aeneas.Sym.noDualNestedMutBorPostCancel] at hnoDual
  change (if !(A₁.canEnd && A₂.canEnd) then true else
    !((applyMultiCancel Ω_rem A₁.entries A₂.entries).1.any _root_.Aeneas.Sym.entryIsNestedMutBor &&
      (applyMultiCancel Ω_rem A₁.entries A₂.entries).2.any _root_.Aeneas.Sym.entryIsNestedMutBor)) = true at hnoDual
  rw [hc1, hc2, hboth] at hnoDual; cases hnoDual

private theorem os_noCrossWireMerge_parts {Ω : SymState} {A₁ A₂ : RegionAbs}
    (hcw : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true) :
    (∀ r ∈ A₁.regions, r ≠ .erased → r ∈ A₂.regions →
      (Aeneas.Sym.hasInnerOutBackingParent Ω A₂ r && Aeneas.Sym.hasInnerInBackingParent Ω A₁ r) = false ∧
      (Aeneas.Sym.hasInnerOutBackingParent Ω A₁ r && Aeneas.Sym.hasInnerInBackingParent Ω A₂ r) = false) ∧
    (∀ C ∈ Ω.abs, C.id ≠ A₁.id → C.id ≠ A₂.id →
      (A₂.id ∈ C.parents → A₁.id ∉ C.parents → ∀ r ∈ C.regions, r ≠ .erased → Aeneas.Sym.absHoldsNestedFor A₁ r = false) ∧
      (A₁.id ∈ C.parents → A₂.id ∉ C.parents → ∀ r ∈ C.regions, r ≠ .erased → Aeneas.Sym.absHoldsNestedFor A₂ r = false)) ∧
    (∀ P ∈ Ω.abs, P.id ≠ A₁.id → P.id ≠ A₂.id →
      (P.id ∈ A₁.parents → P.id ∉ A₂.parents → ∀ r ∈ A₂.regions, r ≠ .erased → r ∉ A₁.regions → Aeneas.Sym.absHoldsNestedFor P r = false) ∧
      (P.id ∈ A₂.parents → P.id ∉ A₁.parents → ∀ r ∈ A₁.regions, r ≠ .erased → r ∉ A₂.regions → Aeneas.Sym.absHoldsNestedFor P r = false)) := by
  dsimp only [Aeneas.Sym.noCrossWireMerge] at hcw
  simp only [Bool.and_eq_true, List.all_eq_true] at hcw
  rcases hcw with ⟨⟨hc_can, hc_ch⟩, hc_par⟩
  refine ⟨fun r hr1 hne_r hr2 => ?_, fun C hC h1 h2 => ?_, fun P hP h1 h2 => ?_⟩
  · have h := hc_can r hr1
    simp only [bne_iff_ne.mpr hne_r, List.contains_iff_mem.mpr hr2, and_self, ↓reduceIte,
      Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h
  · have h := hc_ch C hC
    simp only [bne_iff_ne.mpr h1, bne_iff_ne.mpr h2, and_self, ↓reduceIte, Bool.and_eq_true] at h
    refine ⟨fun hp2 hnp1 r hr hne_r => ?_, fun hp1 hnp2 r hr hne_r => ?_⟩
    · have h1' := h.1; rw [Bool.or_eq_true] at h1'
      rcases h1' with h_f | h_f
      · have hp_t : (C.parents.contains A₂.id && !C.parents.contains A₁.id) = true := by
          rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
          exact ⟨List.contains_iff_mem.mpr hp2, fun hc => hnp1 (List.contains_iff_mem.mp hc)⟩
        rw [hp_t] at h_f; cases h_f
      · rw [Bool.not_eq_true'] at h_f
        exact Bool.eq_false_iff.mpr fun ht => by
          have hr_ok : (r != .erased && Aeneas.Sym.absHoldsNestedFor A₁ r) = true := by
            rw [Bool.and_eq_true]; exact ⟨bne_iff_ne.mpr hne_r, ht⟩
          rw [List.any_eq_true.mpr ⟨r, hr, hr_ok⟩] at h_f; cases h_f
    · have h2' := h.2; rw [Bool.or_eq_true] at h2'
      rcases h2' with h_f | h_f
      · have hp_t : (C.parents.contains A₁.id && !C.parents.contains A₂.id) = true := by
          rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
          exact ⟨List.contains_iff_mem.mpr hp1, fun hc => hnp2 (List.contains_iff_mem.mp hc)⟩
        rw [hp_t] at h_f; cases h_f
      · rw [Bool.not_eq_true'] at h_f
        exact Bool.eq_false_iff.mpr fun ht => by
          have hr_ok : (r != .erased && Aeneas.Sym.absHoldsNestedFor A₂ r) = true := by
            rw [Bool.and_eq_true]; exact ⟨bne_iff_ne.mpr hne_r, ht⟩
          rw [List.any_eq_true.mpr ⟨r, hr, hr_ok⟩] at h_f; cases h_f
  · have h := hc_par P hP
    simp only [bne_iff_ne.mpr h1, bne_iff_ne.mpr h2, and_self, ↓reduceIte, Bool.and_eq_true] at h
    refine ⟨fun hp1 hnp2 r hr2 hne_r hnr1 => ?_, fun hp2 hnp1 r hr1 hne_r hnr2 => ?_⟩
    · have h1' := h.1; rw [Bool.or_eq_true] at h1'
      rcases h1' with h_f | h_f
      · have hp_t : (A₁.parents.contains P.id && !A₂.parents.contains P.id) = true := by
          rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
          exact ⟨List.contains_iff_mem.mpr hp1, fun hc => hnp2 (List.contains_iff_mem.mp hc)⟩
        rw [hp_t] at h_f; cases h_f
      · rw [Bool.not_eq_true'] at h_f
        exact Bool.eq_false_iff.mpr fun ht => by
          have hr_ok : (r != .erased && !A₁.regions.contains r && Aeneas.Sym.absHoldsNestedFor P r) = true := by
            rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
            exact ⟨⟨bne_iff_ne.mpr hne_r, fun hc => hnr1 (List.contains_iff_mem.mp hc)⟩, ht⟩
          rw [List.any_eq_true.mpr ⟨r, hr2, hr_ok⟩] at h_f; cases h_f
    · have h2' := h.2; rw [Bool.or_eq_true] at h2'
      rcases h2' with h_f | h_f
      · have hp_t : (A₂.parents.contains P.id && !A₁.parents.contains P.id) = true := by
          rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
          exact ⟨List.contains_iff_mem.mpr hp2, fun hc => hnp1 (List.contains_iff_mem.mp hc)⟩
        rw [hp_t] at h_f; cases h_f
      · rw [Bool.not_eq_true'] at h_f
        exact Bool.eq_false_iff.mpr fun ht => by
          have hr_ok : (r != .erased && !A₂.regions.contains r && Aeneas.Sym.absHoldsNestedFor P r) = true := by
            rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
            exact ⟨⟨bne_iff_ne.mpr hne_r, fun hc => hnr2 (List.contains_iff_mem.mp hc)⟩, ht⟩
          rw [List.any_eq_true.mpr ⟨r, hr1, hr_ok⟩] at h_f; cases h_f

omit [LLBCBaseGS GF] in
theorem os_merge_wireCoherent {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {ext : ExtSigEnv} {opaqueAdts : List TypeDeclId}
    {Ω : SymState} {innerOrigin : LLBC.Loan → LLBC.Loan} {ectx : EdgeResCtx ctx GF}
    {A₁ A₂ B₁ A_merged : RegionAbs}
    (hwf : StateWF krate opaqueAdts ext Ω) (hwf_c : EdgeResCtxWF Ω ectx)
    (hwire : CharonWireCoherent Ω innerOrigin ectx)
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hB₁_id : B₁.id = A₁.id) (hB₁_ent : B₁.entries = A₁.entries) (hB₁_reg : B₁.regions = A₁.regions)
    (hB₁_can : B₁.canEnd = A₁.canEnd)
    (hB₁_par : B₁.parents = A₁.parents ∨ B₁.parents = A₁.parents.filter (· != A₂.id))
    (hmerge : MergeAbs B₁ A₂ A_merged)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hpar_ok : (A₂.id ∉ A₁.parents ∧ A₁.id ∉ A₂.parents) ∨
      (A₂.id ∈ A₁.parents ∧ A₁.id ∉ A₂.parents ∧ B₁.parents = A₁.parents.filter (· != A₂.id) ∧
        noUnsplitParentNestedFor A₁.regions A₂ = true ∧ A₂.canEnd = true))
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true) :
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
      A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonWireCoherent Ω' innerOrigin (dagCompose_ectx ectx B₁ A₂ A_merged.id) := by
  intro Ω'
  let Ω_rem := (Ω.removeAbs A₁.id).removeAbs A₂.id
  let ectx' := dagCompose_ectx ectx B₁ A₂ A_merged.id
  have hA₁_mem : A₁ ∈ Ω.abs := List.mem_of_find?_eq_some hA₁
  have hA₂_mem : A₂ ∈ Ω.abs := List.mem_of_find?_eq_some hA₂
  have hm_props := dagCompose_mergeAbs_props hmerge
  have hnoBorOriginColl : A₁.canEnd = true → A₂.canEnd = true →
      ∀ ℓ₁ v₁ ty₁, .borrowMut ℓ₁ v₁ ∈ B₁.entries → .borrowMut ℓ₁ v₁ ∈ A_merged.entries →
        v₁.absBorrowMutPointeeTy? = some ty₁ → ty₁.hasBorrows = true →
      ∀ ℓ₂ v₂ ty₂, .borrowMut ℓ₂ v₂ ∈ A₂.entries → .borrowMut ℓ₂ v₂ ∈ A_merged.entries →
        v₂.absBorrowMutPointeeTy? = some ty₂ → ty₂.hasBorrows = true →
      ℓ₁ ≠ ℓ₂ → innerOrigin ℓ₁ ≠ innerOrigin ℓ₂ :=
    fun hc1 hc2 ℓ₁ v₁ ty₁ hb₁ hm₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ hb₂ hm₂ hpt₂ htb₂ _ _ =>
      False.elim (os_noBorOriginColl_of_guard hwf.countingWF hA₁ hA₂ hne huniq₁ huniq₂
        hB₁_ent hmerge hnoUncancMut hnoDualBor hc1 hc2 ℓ₁ v₁ ty₁ hb₁ hm₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ hb₂ hm₂ hpt₂ htb₂)
  have hAm_mem : A_merged ∈ Ω'.abs := by simp [Ω', SymState.pushAbs]
  have hrem_ne_m : ∀ B ∈ Ω_rem.abs, B.id ≠ A_merged.id := fun B hB h => hfresh ⟨B, hB, h⟩
  have hA'_cases : ∀ B' ∈ Ω'.abs, (∃ B ∈ Ω_rem.abs, B' = dagCompose_updRemAbs A₁.id A₂.id A_merged.id B) ∨ B' = A_merged := by
    intro B' hB'; dsimp only [Ω', SymState.pushAbs, SymState.dedupParentsAll, SymState.rewriteParentAll] at hB'
    rcases List.mem_append.mp hB' with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨B₁', hB₁', rfl⟩; rcases List.mem_map.mp hB₁' with ⟨B₂', hB₂', rfl⟩
      rcases List.mem_map.mp hB₂' with ⟨B, hB, rfl⟩; exact Or.inl ⟨B, hB, rfl⟩
    · exact Or.inr (List.mem_singleton.mp h2)
  have hmem_rem : ∀ B ∈ Ω_rem.abs, B ∈ Ω.abs ∧ B.id ≠ A₁.id ∧ B.id ≠ A₂.id := fun B hB =>
    dagCompose_mem_removeAbs2_iff.mp hB
  have hfind_rem : ∀ P ∈ Ω.abs, P.id ≠ A₁.id → P.id ≠ A₂.id →
      ∃ P' ∈ Ω'.abs, P' = dagCompose_updRemAbs A₁.id A₂.id A_merged.id P ∧ P'.id = P.id ∧ P'.entries = P.entries ∧
        P'.regions = P.regions ∧ P'.canEnd = P.canEnd := fun P hP h1 h2 =>
    ⟨dagCompose_updRemAbs A₁.id A₂.id A_merged.id P,
      by simp only [Ω', SymState.pushAbs, List.mem_append, SymState.dedupParentsAll, SymState.rewriteParentAll, List.mem_map]
         exact Or.inl ⟨_, ⟨_, ⟨P, dagCompose_mem_removeAbs2_iff.mpr ⟨hP, h1, h2⟩, rfl⟩, rfl⟩, rfl⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  have hpar_upd : ∀ B ∈ Ω_rem.abs, ∀ p ∈ B.parents,
      (p = A₁.id → A_merged.id ∈ (dagCompose_updRemAbs A₁.id A₂.id A_merged.id B).parents) ∧
      (p = A₂.id → A_merged.id ∈ (dagCompose_updRemAbs A₁.id A₂.id A_merged.id B).parents) ∧
      (p ≠ A₁.id → p ≠ A₂.id → p ≠ A_merged.id → p ∈ (dagCompose_updRemAbs A₁.id A₂.id A_merged.id B).parents) :=
    fun B _ p hp =>
      ⟨fun h => (dagCompose_mem_updRemAbs_parents_iff A₁.id A₂.id A_merged.id B A_merged.id).mpr (Or.inl ⟨rfl, Or.inl (h ▸ hp)⟩),
       fun h => (dagCompose_mem_updRemAbs_parents_iff A₁.id A₂.id A_merged.id B A_merged.id).mpr (Or.inl ⟨rfl, Or.inr (Or.inl (h ▸ hp))⟩),
       fun h1 h2 hn => (dagCompose_mem_updRemAbs_parents_iff A₁.id A₂.id A_merged.id B p).mpr (Or.inr ⟨hn, h1, h2, hp⟩)⟩
  have hpar_m_no_12 : A₁.id ∉ B₁.parents ∧ A₁.id ∉ A₂.parents ∧ A₂.id ∉ B₁.parents ∧ A₂.id ∉ A₂.parents := by
    have hir := hwf.partialWF.parentsWF.irrefl
    rcases hpar_ok with ⟨h21, h12⟩ | ⟨_, h12, hbp, _⟩
    · refine ⟨fun h => hir A₁ hA₁_mem (hB₁_par.elim (· ▸ h) (fun h' => (List.mem_filter.mp (h' ▸ h)).1)),
        h12, fun h => h21 (hB₁_par.elim (· ▸ h) (fun h' => (List.mem_filter.mp (h' ▸ h)).1)), hir A₂ hA₂_mem⟩
    · refine ⟨fun h => hir A₁ hA₁_mem (List.mem_filter.mp (hbp ▸ h)).1, h12,
        fun h => by rw [hbp, List.mem_filter] at h; simp at h, hir A₂ hA₂_mem⟩
  have hsurv_loan : ∀ ℓ ty, .loanMut ℓ ty ∈ B₁.entries →
      .loanMut ℓ ty ∈ A_merged.entries ∨ (B₁.containsLoanMut ℓ = true ∧ A₂.containsBorrowMut ℓ = true) := by
    have hmem3 : ∀ {pre suf : List AbsProjEntry} {mid e : AbsProjEntry},
        e ∈ pre ++ suf → e ∈ pre ++ [mid] ++ suf :=
      fun h => (List.mem_append.mp h).elim (fun a => List.mem_append_left _ (List.mem_append_left _ a)) (List.mem_append_right _)
    have haux : ∀ {C₁ C₂ A : RegionAbs}, MergeAbs C₁ C₂ A → ∀ ℓ ty, .loanMut ℓ ty ∈ C₁.entries →
        .loanMut ℓ ty ∈ A.entries ∨ (C₁.containsLoanMut ℓ = true ∧ C₂.containsBorrowMut ℓ = true) := by
      intro _ _ _ hm; induction hm with
      | union _ _ _ _ _ _ => intro ℓ ty h; exact Or.inl (List.mem_append_left _ h)
      | mutCancel hes₁ hes₂ _ _ ih =>
        intro ℓ ty h
        have hcl1 := (List.any_eq_true (p := fun e => e.containsLoanMut ℓ)).mpr
          ⟨AbsProjEntry.loanMut ℓ ty, h, by simp [AbsProjEntry.containsLoanMut]⟩
        rw [hes₁] at h; simp only [List.mem_append, List.mem_singleton] at h
        rcases h with (h1 | hc) | h2
        · rcases ih ℓ ty (List.mem_append_left _ h1) with hs | ⟨_, hb⟩; exact Or.inl hs
          obtain ⟨e₂, he₂, hc₂⟩ := List.any_eq_true.mp hb
          exact Or.inr ⟨hcl1, List.any_eq_true.mpr ⟨e₂, hes₂ ▸ hmem3 he₂, hc₂⟩⟩
        · injection hc with hℓ _; subst hℓ
          exact Or.inr ⟨hcl1, List.any_eq_true.mpr ⟨_, hes₂ ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
            by simp [AbsProjEntry.containsBorrowMut]⟩⟩
        · rcases ih ℓ ty (List.mem_append_right _ h2) with hs | ⟨_, hb⟩; exact Or.inl hs
          obtain ⟨e₂, he₂, hc₂⟩ := List.any_eq_true.mp hb
          exact Or.inr ⟨hcl1, List.any_eq_true.mpr ⟨e₂, hes₂ ▸ hmem3 he₂, hc₂⟩⟩
      | shrCancel _ hes₂ _ ih =>
        intro ℓ ty h; rcases ih ℓ ty h with hs | ⟨hl, hb⟩; exact Or.inl hs
        obtain ⟨e₂, he₂, hc₂⟩ := List.any_eq_true.mp hb
        exact Or.inr ⟨hl, List.any_eq_true.mpr ⟨e₂, hes₂ ▸ hmem3 he₂, hc₂⟩⟩
      | projCancel hes₁ hes₂ _ _ ih =>
        intro ℓ ty h
        have hcl1 := (List.any_eq_true (p := fun e => e.containsLoanMut ℓ)).mpr
          ⟨AbsProjEntry.loanMut ℓ ty, h, by simp [AbsProjEntry.containsLoanMut]⟩
        rw [hes₁] at h; simp only [List.mem_append, List.mem_singleton] at h
        rcases h with (h1 | hc) | h2
        · rcases ih ℓ ty (List.mem_append_left _ h1) with hs | ⟨_, hb⟩; exact Or.inl hs
          obtain ⟨e₂, he₂, hc₂⟩ := List.any_eq_true.mp hb
          exact Or.inr ⟨hcl1, List.any_eq_true.mpr ⟨e₂, hes₂ ▸ hmem3 he₂, hc₂⟩⟩
        · cases hc
        · rcases ih ℓ ty (List.mem_append_right _ h2) with hs | ⟨_, hb⟩; exact Or.inl hs
          obtain ⟨e₂, he₂, hc₂⟩ := List.any_eq_true.mp hb
          exact Or.inr ⟨hcl1, List.any_eq_true.mpr ⟨e₂, hes₂ ▸ hmem3 he₂, hc₂⟩⟩
    exact haux hmerge
  have hsurv_A₂_loan : ∀ ℓ ty, .loanMut ℓ ty ∈ A₂.entries → .loanMut ℓ ty ∈ A_merged.entries := by
    have haux : ∀ {C₁ C₂ A : RegionAbs}, MergeAbs C₁ C₂ A → ∀ ℓ ty, .loanMut ℓ ty ∈ C₂.entries → .loanMut ℓ ty ∈ A.entries := by
      intro C₁ C₂ A hm; induction hm with
      | union _ _ _ _ _ _ => intro ℓ ty h; exact List.mem_append_right _ h
      | mutCancel _ hes₂ _ _ ih =>
        intro ℓ ty h; rw [hes₂] at h; simp only [List.mem_append, List.mem_singleton] at h
        rcases h with (h1 | hc) | h2; exact ih ℓ ty (List.mem_append_left _ h1); cases hc; exact ih ℓ ty (List.mem_append_right _ h2)
      | shrCancel _ hes₂ _ ih =>
        intro ℓ ty h; rw [hes₂] at h; simp only [List.mem_append, List.mem_singleton] at h
        rcases h with (h1 | hc) | h2; exact ih ℓ ty (List.mem_append_left _ h1); cases hc; exact ih ℓ ty (List.mem_append_right _ h2)
      | projCancel _ hes₂ _ _ ih =>
        intro ℓ ty h; rw [hes₂] at h; simp only [List.mem_append, List.mem_singleton] at h
        rcases h with (h1 | hc) | h2; exact ih ℓ ty (List.mem_append_left _ h1); cases hc; exact ih ℓ ty (List.mem_append_right _ h2)
    exact haux hmerge
  have h_merge_ent_sub : ∀ e ∈ A_merged.entries, e ∈ B₁.entries ∨ e ∈ A₂.entries :=
    os_mergeAbs_entries_sub hmerge
  have hopI_disj : ∀ A B : RegionAbs, A ∈ Ω.abs → B ∈ Ω.abs → A.id ≠ B.id →
      ∀ x ∈ ectx.outerPipeIn A.id, x ∉ ectx.outerPipeIn B.id := by
    intro A B hA hB hne x hx1 hx2
    obtain ⟨as₁, as₂, hsp1⟩ := List.append_of_mem hA
    have hnd := hwf_c.2.2.2.2.1
    have hB_rem : B ∈ as₁ ++ as₂ := by
      have hm : B ∈ as₁ ++ A :: as₂ := hsp1 ▸ hB
      rcases List.mem_append.mp hm with h1 | h2; exact List.mem_append_left _ h1
      rcases List.mem_cons.mp h2 with rfl | h3; exact absurd rfl hne; exact List.mem_append_right _ h3
    have hm1 : BackSlotKey.outerToPipe x.1 x.2.1 ∈ (ectx.inWiresOf A.id).map Prod.fst :=
      List.mem_map.mpr ⟨(BackSlotKey.outerToPipe x.1 x.2.1, x.2.2), List.mem_append_right _ (List.mem_map.mpr ⟨x, hx1, rfl⟩), rfl⟩
    have hm2 : BackSlotKey.outerToPipe x.1 x.2.1 ∈ ((as₁ ++ as₂).flatMap fun X => ectx.inWiresOf X.id).map Prod.fst :=
      List.mem_map.mpr ⟨(BackSlotKey.outerToPipe x.1 x.2.1, x.2.2), List.mem_flatMap.mpr ⟨B, hB_rem,
        List.mem_append_right _ (List.mem_map.mpr ⟨x, hx2, rfl⟩)⟩, rfl⟩
    rw [hsp1, List.flatMap_append, List.flatMap_cons] at hnd
    have hp : ((as₁.flatMap fun X => ectx.inWiresOf X.id).map Prod.fst ++
        ((ectx.inWiresOf A.id).map Prod.fst ++ (as₂.flatMap fun X => ectx.inWiresOf X.id).map Prod.fst)).Perm
        ((ectx.inWiresOf A.id).map Prod.fst ++ ((as₁ ++ as₂).flatMap fun X => ectx.inWiresOf X.id).map Prod.fst) := by
      simp only [List.flatMap_append, List.map_append]
      exact .trans (.append_left _ List.perm_append_comm) (by rw [← List.append_assoc]; exact List.perm_append_comm)
    rw [List.map_append, List.map_append] at hnd
    exact (List.nodup_append.mp (hp.nodup_iff.mp hnd)).2.2 _ hm1 _ hm2 rfl
  have hA2_bm_surv_or_top : ∀ {ℓ₀ v₀}, .borrowMut ℓ₀ v₀ ∈ A₂.entries →
      .borrowMut ℓ₀ v₀ ∈ A_merged.entries ∨ ∃ ty₁, .loanMut ℓ₀ ty₁ ∈ B₁.entries := by
    have hmem3 : ∀ {pre suf : List AbsProjEntry} {mid e : AbsProjEntry},
        e ∈ pre ++ suf → e ∈ pre ++ [mid] ++ suf :=
      fun h => (List.mem_append.mp h).elim (fun a => List.mem_append_left _ (List.mem_append_left _ a)) (List.mem_append_right _)
    suffices ∀ {C₁ C₂ A : RegionAbs}, MergeAbs C₁ C₂ A → ∀ ℓ₀ v₀, .borrowMut ℓ₀ v₀ ∈ C₂.entries →
        .borrowMut ℓ₀ v₀ ∈ A.entries ∨ ∃ ty₁, .loanMut ℓ₀ ty₁ ∈ C₁.entries from fun {ℓ₀ v₀} h => this hmerge ℓ₀ v₀ h
    intro _ _ _ hm; induction hm with
    | union _ _ _ _ _ _ => intro _ _ h; exact Or.inl (List.mem_append_right _ h)
    | mutCancel hes₁ hes₂ _ _ ih =>
      intro ℓ₀ v₀ h; rw [hes₂] at h; simp only [List.mem_append, List.mem_singleton] at h
      rcases h with (h1 | hc) | h2
      · exact (ih ℓ₀ v₀ (List.mem_append_left _ h1)).imp id fun ⟨ty₁, ht⟩ => ⟨ty₁, hes₁ ▸ hmem3 ht⟩
      · injection hc with hℓ _; subst hℓ
        exact Or.inr ⟨_, hes₁ ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩
      · exact (ih ℓ₀ v₀ (List.mem_append_right _ h2)).imp id fun ⟨ty₁, ht⟩ => ⟨ty₁, hes₁ ▸ hmem3 ht⟩
    | shrCancel _ hes₂ _ ih =>
      intro ℓ₀ v₀ h; rw [hes₂] at h; simp only [List.mem_append, List.mem_singleton] at h
      rcases h with (h1 | hc) | h2
      · exact ih ℓ₀ v₀ (List.mem_append_left _ h1)
      · cases hc
      · exact ih ℓ₀ v₀ (List.mem_append_right _ h2)
    | projCancel hes₁ hes₂ _ _ ih =>
      intro ℓ₀ v₀ h; rw [hes₂] at h; simp only [List.mem_append, List.mem_singleton] at h
      rcases h with (h1 | hc) | h2
      · exact (ih ℓ₀ v₀ (List.mem_append_left _ h1)).imp id fun ⟨ty₁, ht⟩ => ⟨ty₁, hes₁ ▸ hmem3 ht⟩
      · cases hc
      · exact (ih ℓ₀ v₀ (List.mem_append_right _ h2)).imp id fun ⟨ty₁, ht⟩ => ⟨ty₁, hes₁ ▸ hmem3 ht⟩
  have hno_A2_child : ∀ {ℓ₀ v₀ ty₀ ty₁}, .borrowMut ℓ₀ v₀ ∈ A₂.entries →
      v₀.absBorrowMutPointeeTy? = some ty₀ → ty₀.hasBorrows = true →
      .loanMut ℓ₀ ty₁ ∈ B₁.entries →
      ∀ B ∈ Ω_rem.abs, A₂.id ∉ B.parents := by
    intro ℓ₀ v₀ ty₀ ty₁ he₂ hpt htb he₁_b B hB hpar
    have ⟨hB0, hB1, hB2⟩ := hmem_rem B hB
    have he₁ : .loanMut ℓ₀ ty₁ ∈ A₁.entries := hB₁_ent ▸ he₁_b
    have hlm₁ : A₁.containsLoanMut ℓ₀ = true :=
      List.any_eq_true.mpr ⟨.loanMut ℓ₀ ty₁, he₁, by simp [AbsProjEntry.containsLoanMut]⟩
    have hbm : A₂.containsBorrowMut ℓ₀ = true :=
      List.any_eq_true.mpr ⟨.borrowMut ℓ₀ v₀, he₂, by simp [AbsProjEntry.containsBorrowMut]⟩
    have hnc := hnoUncancMut ℓ₀ hlm₁ hbm
    have ho := hnoOrphan; unfold noOrphanNestedMutCancel at ho; dsimp only at ho
    split at ho
    · rename_i hnot_nest
      rw [Bool.not_eq_true', List.any_eq_false] at hnot_nest
      apply hnot_nest (AbsProjEntry.loanMut ℓ₀ ty₁) he₁
      dsimp only
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true]
      refine ⟨⟨Or.inr (List.any_eq_true.mpr ⟨AbsProjEntry.borrowMut ℓ₀ v₀, he₂, ?_⟩), hbm⟩, by simp [hnc]⟩
      simp [hpt, htb]
    · cases hce : A_merged.canEnd
      · rw [hce] at ho
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', List.any_eq_false] at ho
        have hf := ho B hB0; simp [hB1, hB2, hpar] at hf
      · rw [hce] at ho
        simp only [↓reduceIte, Bool.not_eq_true', List.any_eq_false] at ho
        have hf := ho B hB0; simp [hB1, hB2, hpar] at hf
  have hno_A1_or_can_false : ∀ {ℓ ty_in}, .loanMut ℓ ty_in ∈ B₁.entries → ty_in.hasBorrows = true →
      B₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true →
      ∀ B ∈ Ω_rem.abs, A₁.id ∈ B.parents → A_merged.canEnd = false := by
    intro ℓ ty_in he₁ htb hlm hbm B hB hpar
    have ⟨hB0, hB1, hB2⟩ := hmem_rem B hB
    have hlm₁ : A₁.containsLoanMut ℓ = true := by
      unfold RegionAbs.containsLoanMut at hlm ⊢; rwa [← hB₁_ent]
    have hnc := hnoUncancMut ℓ hlm₁ hbm
    cases hce : A_merged.canEnd with
    | false => rfl
    | true =>
      exfalso
      have ho := hnoOrphan; unfold noOrphanNestedMutCancel at ho; dsimp only at ho
      split at ho
      · rename_i hnot_nest
        rw [Bool.not_eq_true', List.any_eq_false] at hnot_nest
        apply hnot_nest (AbsProjEntry.loanMut ℓ ty_in) (hB₁_ent ▸ he₁)
        dsimp only; simp [htb, hbm, hnc]
      · simp only [Bool.not_eq_true', List.any_eq_false] at ho
        have hf := ho B hB0; simp [hB1, hB2, hpar] at hf
  have hnot_a2_bor_a1 : ∀ {r ℓ₀ v₀ ty₀ τ}, r ∈ A₁.regions → .borrowMut ℓ₀ v₀ ∈ A₂.entries →
      v₀.absBorrowMutPointeeTy? = some ty₀ → ty₀.hasBorrows = true → ty₀.giveBackSlotTy? [r] = some τ →
      A₂.id ∈ A₁.parents → False := by
    intro r ℓ₀ v₀ ty₀ τ hr he₂ hpt htb hgb hp
    rcases hpar_ok with ⟨h21, _⟩ | ⟨_, _, _, hnp, _⟩
    · exact h21 hp
    · have h1 := List.all_eq_true.mp hnp (.borrowMut ℓ₀ v₀) he₂
      dsimp only at h1; rw [hpt] at h1; dsimp only at h1
      have hcr := os_containsRegion_of_giveBackSlotTy?_some r hgb
      have hca : ty₀.containsAnyRegion A₁.regions = true := List.any_eq_true.mpr ⟨r, hr, hcr⟩
      simp [htb, hca] at h1
  have hnot_a2_loan_a1 : ∀ {r ℓ ty_in τ}, r ∈ A₁.regions → .loanMut ℓ ty_in ∈ A₂.entries →
      ty_in.hasBorrows = true → ty_in.giveBackSlotTy? [r] = some τ → A₂.id ∈ A₁.parents → False := by
    intro r ℓ ty_in τ hr he₂ htb hgb hp
    rcases hpar_ok with ⟨h21, _⟩ | ⟨_, _, _, hnp, _⟩
    · exact h21 hp
    · have h1 := List.all_eq_true.mp hnp (.loanMut ℓ ty_in) he₂
      dsimp only at h1
      have hcr := os_containsRegion_of_giveBackSlotTy?_some r hgb
      have hca : ty_in.containsAnyRegion A₁.regions = true := List.any_eq_true.mpr ⟨r, hr, hcr⟩
      simp [htb, hca] at h1
  have hnot_a2_m_a1 : ∀ {M : RegionAbs}, M ∈ Ω.abs → M.id = A₂.id → M.canEnd = false → A₂.id ∈ A₁.parents → False := by
    intro M hM hid hcan hp
    have hMeq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hM hid; subst M
    rcases hpar_ok with ⟨h21, _⟩ | ⟨_, _, _, _, hcan2⟩
    · exact h21 hp
    · rw [hcan2] at hcan; cases hcan
  have hinW_disj : ∀ A B : RegionAbs, A ∈ Ω.abs → B ∈ Ω.abs → A.id ≠ B.id →
      ∀ o r τ₁ τ₂, (o, r, τ₁) ∈ ectx.innerIn A.id → (o, r, τ₂) ∉ ectx.innerIn B.id := by
    intro A B hA hB hne_ab o r τ₁ τ₂ h1 h2
    obtain ⟨as₁, as₂, hsp1⟩ := List.append_of_mem hA
    have hnd := hwf_c.2.2.2.2.1
    have hB_rem : B ∈ as₁ ++ as₂ := by
      have hm : B ∈ as₁ ++ A :: as₂ := hsp1 ▸ hB
      rcases List.mem_append.mp hm with h1' | h2'; exact List.mem_append_left _ h1'
      rcases List.mem_cons.mp h2' with rfl | h3'; exact absurd rfl hne_ab; exact List.mem_append_right _ h3'
    have hm1 : BackSlotKey.loanInner o r ∈ (ectx.inWiresOf A.id).map Prod.fst :=
      List.mem_map.mpr ⟨(BackSlotKey.loanInner o r, τ₁), List.mem_append_left _ (List.mem_map.mpr ⟨(o, r, τ₁), h1, rfl⟩), rfl⟩
    have hm2 : BackSlotKey.loanInner o r ∈ ((as₁ ++ as₂).flatMap fun X => ectx.inWiresOf X.id).map Prod.fst :=
      List.mem_map.mpr ⟨(BackSlotKey.loanInner o r, τ₂), List.mem_flatMap.mpr ⟨B, hB_rem,
        List.mem_append_left _ (List.mem_map.mpr ⟨(o, r, τ₂), h2, rfl⟩)⟩, rfl⟩
    rw [hsp1, List.flatMap_append, List.flatMap_cons] at hnd
    have hp : ((as₁.flatMap fun X => ectx.inWiresOf X.id).map Prod.fst ++
        ((ectx.inWiresOf A.id).map Prod.fst ++ (as₂.flatMap fun X => ectx.inWiresOf X.id).map Prod.fst)).Perm
        ((ectx.inWiresOf A.id).map Prod.fst ++ ((as₁ ++ as₂).flatMap fun X => ectx.inWiresOf X.id).map Prod.fst) := by
      simp only [List.flatMap_append, List.map_append]
      exact .trans (.append_left _ List.perm_append_comm) (by rw [← List.append_assoc]; exact List.perm_append_comm)
    rw [List.map_append, List.map_append] at hnd
    exact (List.nodup_append.mp (hp.nodup_iff.mp hnd)).2.2 _ hm1 _ hm2 rfl
  have houtW_disj : ∀ A B : RegionAbs, A ∈ Ω.abs → B ∈ Ω.abs → A.id ≠ B.id →
      ∀ o r τ₁ τ₂, (o, r, τ₁) ∈ ectx.innerOut A.id → (o, r, τ₂) ∉ ectx.innerOut B.id := by
    intro A B hA hB hne_ab o r τ₁ τ₂ h1 h2
    obtain ⟨as₁, as₂, hsp1⟩ := List.append_of_mem hA
    have hnd := hwf_c.2.2.2.2.2.1
    have hB_rem : B ∈ as₁ ++ as₂ := by
      have hm : B ∈ as₁ ++ A :: as₂ := hsp1 ▸ hB
      rcases List.mem_append.mp hm with h1' | h2'; exact List.mem_append_left _ h1'
      rcases List.mem_cons.mp h2' with rfl | h3'; exact absurd rfl hne_ab; exact List.mem_append_right _ h3'
    have hm1 : BackSlotKey.loanInner o r ∈ (ectx.outWiresOf A.id).map Prod.fst :=
      List.mem_map.mpr ⟨(BackSlotKey.loanInner o r, τ₁), List.mem_append_left _ (List.mem_map.mpr ⟨(o, r, τ₁), h1, rfl⟩), rfl⟩
    have hm2 : BackSlotKey.loanInner o r ∈ ((as₁ ++ as₂).flatMap fun X => ectx.outWiresOf X.id).map Prod.fst :=
      List.mem_map.mpr ⟨(BackSlotKey.loanInner o r, τ₂), List.mem_flatMap.mpr ⟨B, hB_rem,
        List.mem_append_left _ (List.mem_map.mpr ⟨(o, r, τ₂), h2, rfl⟩)⟩, rfl⟩
    rw [hsp1, List.flatMap_append, List.flatMap_cons] at hnd
    have hp : ((as₁.flatMap fun X => ectx.outWiresOf X.id).map Prod.fst ++
        ((ectx.outWiresOf A.id).map Prod.fst ++ (as₂.flatMap fun X => ectx.outWiresOf X.id).map Prod.fst)).Perm
        ((ectx.outWiresOf A.id).map Prod.fst ++ ((as₁ ++ as₂).flatMap fun X => ectx.outWiresOf X.id).map Prod.fst) := by
      simp only [List.flatMap_append, List.map_append]
      exact .trans (.append_left _ List.perm_append_comm) (by rw [← List.append_assoc]; exact List.perm_append_comm)
    rw [List.map_append, List.map_append] at hnd
    exact (List.nodup_append.mp (hp.nodup_iff.mp hnd)).2.2 _ hm1 _ hm2 rfl
  have hnc_parts := os_noCrossWireMerge_parts hnoCrossWire
  have hno_out2_in1 : ∀ {o r τ}, (o, r, τ) ∈ ectx.innerOut A₂.id → (o, r, τ) ∉ ectx.innerIn A₁.id := by
    intro o r τ ho2 hi1
    obtain ⟨hr2, hne_r, hd_out⟩ := hwire.innerOut_backed A₂ hA₂_mem o r τ ho2
    obtain ⟨hr1, _, hd_in⟩ := hwire.innerIn_backed A₁ hA₁_mem o r τ hi1
    have hout_b : Aeneas.Sym.hasInnerOutBackingParent Ω A₂ r = true := by
      dsimp only [Aeneas.Sym.hasInnerOutBackingParent]; rw [List.any_eq_true]
      rcases hd_out with ⟨Al, hAl, hp, ℓ, ty, he, htb, _, hgb⟩ | ⟨M, hM, hp, hc⟩
      · exact ⟨Al, hAl, by
          rw [Bool.and_eq_true, Bool.or_eq_true]
          exact ⟨List.contains_iff_mem.mpr hp,
            Or.inr (List.any_eq_true.mpr ⟨AbsProjEntry.loanMut ℓ ty, he, by simp [htb, hgb]⟩)⟩⟩
      · exact ⟨M, hM, by simp [hp, hc]⟩
    have hin_b : Aeneas.Sym.hasInnerInBackingParent Ω A₁ r = true := by
      dsimp only [Aeneas.Sym.hasInnerInBackingParent]; rw [List.any_eq_true]
      rcases hd_in with ⟨P, hP, hp, ℓ, v, ty, he, hpt, htb, _, hgb⟩ | ⟨M, hM, hp, hc⟩
      · exact ⟨P, hP, by
          rw [Bool.and_eq_true, Bool.or_eq_true]
          exact ⟨List.contains_iff_mem.mpr hp,
            Or.inr (List.any_eq_true.mpr ⟨AbsProjEntry.borrowMut ℓ v, he, by simp [hpt, htb, hgb]⟩)⟩⟩
      · exact ⟨M, hM, by simp [hp, hc]⟩
    have hnc := (hnc_parts.1 r hr1 hne_r hr2).1
    rw [hout_b, hin_b] at hnc; cases hnc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. outerPipeIn_backed
    intro C' hC' x hx
    rcases hA'_cases C' hC' with ⟨B, hB, rfl⟩ | hAm
    · have ⟨hB0, hB1, hB2⟩ := hmem_rem B hB; have hBn := hrem_ne_m B hB
      dsimp only [ectx', dagCompose_ectx] at hx
      simp only [dagCompose_updRemAbs_id, beq_false_of_ne hBn, beq_false_of_ne (hB₁_id ▸ hB1), beq_false_of_ne hB2,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hx
      obtain ⟨P, hP, hp_par, hp_out⟩ := hwire.outerPipeIn_backed B hB0 x hx
      by_cases hp1 : P.id = A₁.id
      · have hPeq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ hP hp1; subst P
        refine ⟨A_merged, hAm_mem, (hpar_upd B hB A₁.id hp_par).1 rfl, ?_⟩
        dsimp only [ectx', dagCompose_ectx]; simp [hB₁_id, hp_out]
      · by_cases hp2 : P.id = A₂.id
        · have hPeq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hP hp2; subst P
          refine ⟨A_merged, hAm_mem, (hpar_upd B hB A₂.id hp_par).2.1 rfl, ?_⟩
          dsimp only [ectx', dagCompose_ectx]; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter]
          exact Or.inr ⟨hp_out, by
            rw [Bool.not_eq_true', Bool.eq_false_iff]
            exact fun hm => hopI_disj B A₁ hB0 hA₁_mem hB1 x hx (hB₁_id ▸ List.contains_iff_mem.mp hm)⟩
        · obtain ⟨P', hP', rfl, hPid, _, _, _⟩ := hfind_rem P hP hp1 hp2
          have hPn : P.id ≠ A_merged.id := hrem_ne_m P (dagCompose_mem_removeAbs2_iff.mpr ⟨hP, hp1, hp2⟩)
          refine ⟨_, hP', (hpar_upd B hB P.id hp_par).2.2 hp1 hp2 hPn, ?_⟩
          dsimp only [ectx', dagCompose_ectx]; simp [hPid, hPn, hB₁_id ▸ hp1, hp2, hp_out]
    · subst C'; dsimp only [ectx', dagCompose_ectx] at hx
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter, Bool.not_eq_true'] at hx
      rcases hx with h_a2 | ⟨h_b1, hnot⟩
      · obtain ⟨P, hP, hp_par, hp_out⟩ := hwire.outerPipeIn_backed A₂ hA₂_mem x h_a2
        have hP1 : P.id ≠ A₁.id := fun h => hpar_m_no_12.2.1 (h ▸ hp_par)
        have hP2 : P.id ≠ A₂.id := fun h => hpar_m_no_12.2.2.2 (h ▸ hp_par)
        obtain ⟨P', hP', rfl, hPid, _, _, _⟩ := hfind_rem P hP hP1 hP2
        have hPn : P.id ≠ A_merged.id := hrem_ne_m P (dagCompose_mem_removeAbs2_iff.mpr ⟨hP, hP1, hP2⟩)
        refine ⟨_, hP', (dagCompose_mem_merged_parents_iff hmerge).mpr ⟨Or.inr hp_par, hB₁_id ▸ hP1, hP2, hPn⟩, ?_⟩
        dsimp only [ectx', dagCompose_ectx]; simp [hPid, hPn, hB₁_id ▸ hP1, hP2, hp_out]
      · obtain ⟨P, hP, hp_par, hp_out⟩ := hwire.outerPipeIn_backed A₁ hA₁_mem x (hB₁_id ▸ h_b1)
        have hP1 : P.id ≠ A₁.id := fun h => hwf.partialWF.parentsWF.irrefl A₁ hA₁_mem (h ▸ hp_par)
        have hP2 : P.id ≠ A₂.id := fun h => by
          have hPeq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hP h; subst P
          rw [List.contains_iff_mem.mpr hp_out] at hnot; cases hnot
        obtain ⟨P', hP', rfl, hPid, _, _, _⟩ := hfind_rem P hP hP1 hP2
        have hPn : P.id ≠ A_merged.id := hrem_ne_m P (dagCompose_mem_removeAbs2_iff.mpr ⟨hP, hP1, hP2⟩)
        refine ⟨_, hP', ?_, ?_⟩
        · have hp_b1 : P.id ∈ B₁.parents := by rcases hB₁_par with h | h; exact h ▸ hp_par; rw [h, List.mem_filter]; exact ⟨hp_par, bne_iff_ne.mpr hP2⟩
          exact (dagCompose_mem_merged_parents_iff hmerge).mpr ⟨Or.inl hp_b1, hB₁_id ▸ hP1, hP2, hPn⟩
        · dsimp only [ectx', dagCompose_ectx]; simp [hPid, hPn, hB₁_id ▸ hP1, hP2, hp_out]
  · -- 2. innerIn_backed
    intro C' hC' o r τ hm
    rcases hA'_cases C' hC' with ⟨B, hB, rfl⟩ | hAm
    · have ⟨hB0, hB1, hB2⟩ := hmem_rem B hB; have hBn := hrem_ne_m B hB
      dsimp only [ectx', dagCompose_ectx] at hm
      simp only [dagCompose_updRemAbs_id, beq_false_of_ne hBn, beq_false_of_ne (hB₁_id ▸ hB1), beq_false_of_ne hB2,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hm
      obtain ⟨hr_mem, hr_ne, hdisj⟩ := hwire.innerIn_backed B hB0 o r τ hm
      refine ⟨hr_mem, hr_ne, ?_⟩
      rcases hdisj with ⟨P, hP, hp_par, ℓ₀, v₀, ty₀, he_p, hpt, htb, rfl, hgb⟩ | ⟨M, hM, hm_par, hM_can⟩
      · by_cases hp1 : P.id = A₁.id
        · have hPeq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ hP hp1; subst P
          exact Or.inl ⟨A_merged, hAm_mem, (hpar_upd B hB A₁.id hp_par).1 rfl, ℓ₀, v₀, ty₀,
            dagCompose_B1_borrowMut_mem_merged hmerge (hB₁_ent ▸ he_p), hpt, htb, rfl, hgb⟩
        · by_cases hp2 : P.id = A₂.id
          · have hPeq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hP hp2; subst P
            rcases hA2_bm_surv_or_top he_p with hsurv | ⟨ty₁, hlm_top⟩
            · exact Or.inl ⟨A_merged, hAm_mem, (hpar_upd B hB A₂.id hp_par).2.1 rfl, ℓ₀, v₀, ty₀, hsurv, hpt, htb, rfl, hgb⟩
            · exact absurd hp_par (hno_A2_child he_p hpt htb hlm_top B hB)
          · obtain ⟨P', hP', rfl, _, hPent, _, _⟩ := hfind_rem P hP hp1 hp2
            have hPn : P.id ≠ A_merged.id := hrem_ne_m P (dagCompose_mem_removeAbs2_iff.mpr ⟨hP, hp1, hp2⟩)
            exact Or.inl ⟨_, hP', (hpar_upd B hB P.id hp_par).2.2 hp1 hp2 hPn, ℓ₀, v₀, ty₀, hPent ▸ he_p, hpt, htb, rfl, hgb⟩
      · by_cases hm1 : M.id = A₁.id
        · exact Or.inr ⟨A_merged, hAm_mem, (hpar_upd B hB A₁.id (hm1 ▸ hm_par)).1 rfl, by
            have hMeq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ hM hm1; subst M
            rw [hm_props.2.2.1, hB₁_can, hM_can]⟩
        · by_cases hm2 : M.id = A₂.id
          · exact Or.inr ⟨A_merged, hAm_mem, (hpar_upd B hB A₂.id (hm2 ▸ hm_par)).2.1 rfl, by
              have hMeq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hM hm2; subst M
              rw [hm_props.2.2.1, hM_can, Bool.and_false]⟩
          · obtain ⟨M', hM', rfl, _, _, _, hMcan⟩ := hfind_rem M hM hm1 hm2
            have hMn : M.id ≠ A_merged.id := hrem_ne_m M (dagCompose_mem_removeAbs2_iff.mpr ⟨hM, hm1, hm2⟩)
            exact Or.inr ⟨_, hM', (hpar_upd B hB M.id hm_par).2.2 hm1 hm2 hMn, hMcan ▸ hM_can⟩
    · subst C'; dsimp only [ectx', dagCompose_ectx] at hm
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter] at hm
      rcases hm with h_a2 | ⟨h_b1, _⟩
      · obtain ⟨hr_mem, hr_ne, hdisj⟩ := hwire.innerIn_backed A₂ hA₂_mem o r τ h_a2
        refine ⟨by rw [hm_props.1]; exact List.mem_eraseDups.mpr (List.mem_append_right _ hr_mem), hr_ne, ?_⟩
        rcases hdisj with ⟨P, hP, hp_par, ℓ₀, v₀, ty₀, he_p, hpt, htb, rfl, hgb⟩ | ⟨M, hM, hm_par, hM_can⟩
        · have hP1 : P.id ≠ A₁.id := fun h => hpar_m_no_12.2.1 (h ▸ hp_par)
          have hP2 : P.id ≠ A₂.id := fun h => hpar_m_no_12.2.2.2 (h ▸ hp_par)
          obtain ⟨P', hP', rfl, _, hPent, _, _⟩ := hfind_rem P hP hP1 hP2
          have hPn : P.id ≠ A_merged.id := hrem_ne_m P (dagCompose_mem_removeAbs2_iff.mpr ⟨hP, hP1, hP2⟩)
          exact Or.inl ⟨_, hP', (dagCompose_mem_merged_parents_iff hmerge).mpr ⟨Or.inr hp_par, hB₁_id ▸ hP1, hP2, hPn⟩,
            ℓ₀, v₀, ty₀, hPent ▸ he_p, hpt, htb, rfl, hgb⟩
        · have hM1 : M.id ≠ A₁.id := fun h => hpar_m_no_12.2.1 (h ▸ hm_par)
          have hM2 : M.id ≠ A₂.id := fun h => hpar_m_no_12.2.2.2 (h ▸ hm_par)
          obtain ⟨M', hM', rfl, _, _, _, hMcan⟩ := hfind_rem M hM hM1 hM2
          have hMn : M.id ≠ A_merged.id := hrem_ne_m M (dagCompose_mem_removeAbs2_iff.mpr ⟨hM, hM1, hM2⟩)
          exact Or.inr ⟨_, hM', (dagCompose_mem_merged_parents_iff hmerge).mpr ⟨Or.inr hm_par, hB₁_id ▸ hM1, hM2, hMn⟩, hMcan ▸ hM_can⟩
      · obtain ⟨hr_mem, hr_ne, hdisj⟩ := hwire.innerIn_backed A₁ hA₁_mem o r τ (hB₁_id ▸ h_b1)
        refine ⟨by rw [hm_props.1]; exact List.mem_eraseDups.mpr (List.mem_append_left _ (hB₁_reg ▸ hr_mem)), hr_ne, ?_⟩
        rcases hdisj with ⟨P, hP, hp_par, ℓ₀, v₀, ty₀, he_p, hpt, htb, rfl, hgb⟩ | ⟨M, hM, hm_par, hM_can⟩
        · have hP1 : P.id ≠ A₁.id := fun h => hwf.partialWF.parentsWF.irrefl A₁ hA₁_mem (h ▸ hp_par)
          have hP2 : P.id ≠ A₂.id := fun h => by
            have hPeq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hP h; subst P
            exact hnot_a2_bor_a1 hr_mem he_p hpt htb hgb hp_par
          obtain ⟨P', hP', rfl, _, hPent, _, _⟩ := hfind_rem P hP hP1 hP2
          have hPn : P.id ≠ A_merged.id := hrem_ne_m P (dagCompose_mem_removeAbs2_iff.mpr ⟨hP, hP1, hP2⟩)
          have hp_b1 : P.id ∈ B₁.parents := hB₁_par.elim (· ▸ hp_par) (fun h => by rw [h, List.mem_filter]; exact ⟨hp_par, bne_iff_ne.mpr hP2⟩)
          exact Or.inl ⟨_, hP', (dagCompose_mem_merged_parents_iff hmerge).mpr ⟨Or.inl hp_b1, hB₁_id ▸ hP1, hP2, hPn⟩,
            ℓ₀, v₀, ty₀, hPent ▸ he_p, hpt, htb, rfl, hgb⟩
        · have hM1 : M.id ≠ A₁.id := fun h => hwf.partialWF.parentsWF.irrefl A₁ hA₁_mem (h ▸ hm_par)
          have hM2 : M.id ≠ A₂.id := fun h => hnot_a2_m_a1 hM h hM_can (h ▸ hm_par)
          obtain ⟨M', hM', rfl, _, _, _, hMcan⟩ := hfind_rem M hM hM1 hM2
          have hMn : M.id ≠ A_merged.id := hrem_ne_m M (dagCompose_mem_removeAbs2_iff.mpr ⟨hM, hM1, hM2⟩)
          have hm_b1 : M.id ∈ B₁.parents := hB₁_par.elim (· ▸ hm_par) (fun h => by rw [h, List.mem_filter]; exact ⟨hm_par, bne_iff_ne.mpr hM2⟩)
          exact Or.inr ⟨_, hM', (dagCompose_mem_merged_parents_iff hmerge).mpr ⟨Or.inl hm_b1, hB₁_id ▸ hM1, hM2, hMn⟩, hMcan ▸ hM_can⟩
  · -- 3. innerOut_backed
    intro P' hP' o r τ hm
    rcases hA'_cases P' hP' with ⟨B, hB, rfl⟩ | hAm
    · have ⟨hB0, hB1, hB2⟩ := hmem_rem B hB; have hBn := hrem_ne_m B hB
      dsimp only [ectx', dagCompose_ectx] at hm
      simp only [dagCompose_updRemAbs_id, beq_false_of_ne hBn, beq_false_of_ne (hB₁_id ▸ hB1), beq_false_of_ne hB2,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hm
      obtain ⟨hr_mem, hr_ne, hdisj⟩ := hwire.innerOut_backed B hB0 o r τ hm
      refine ⟨hr_mem, hr_ne, ?_⟩
      rcases hdisj with ⟨Al, hAl, hal_par, ℓ, ty_in, he_al, htb, rfl, hgb⟩ | ⟨M, hM, hm_par, hM_can⟩
      · by_cases hal1 : Al.id = A₁.id
        · have hAleq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ hAl hal1; subst Al
          rcases hsurv_loan ℓ ty_in (hB₁_ent ▸ he_al) with hsurv | ⟨hlm, hbm⟩
          · exact Or.inl ⟨A_merged, hAm_mem, (hpar_upd B hB A₁.id hal_par).1 rfl, ℓ, ty_in, hsurv, htb, rfl, hgb⟩
          · exact Or.inr ⟨A_merged, hAm_mem, (hpar_upd B hB A₁.id hal_par).1 rfl,
              hno_A1_or_can_false (hB₁_ent ▸ he_al) htb hlm hbm B hB hal_par⟩
        · by_cases hal2 : Al.id = A₂.id
          · have hAleq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hAl hal2; subst Al
            exact Or.inl ⟨A_merged, hAm_mem, (hpar_upd B hB A₂.id hal_par).2.1 rfl, ℓ, ty_in, hsurv_A₂_loan ℓ ty_in he_al, htb, rfl, hgb⟩
          · obtain ⟨Al', hAl', rfl, _, hAlent, _, _⟩ := hfind_rem Al hAl hal1 hal2
            have hAln : Al.id ≠ A_merged.id := hrem_ne_m Al (dagCompose_mem_removeAbs2_iff.mpr ⟨hAl, hal1, hal2⟩)
            exact Or.inl ⟨_, hAl', (hpar_upd B hB Al.id hal_par).2.2 hal1 hal2 hAln, ℓ, ty_in, hAlent ▸ he_al, htb, rfl, hgb⟩
      · by_cases hm1 : M.id = A₁.id
        · exact Or.inr ⟨A_merged, hAm_mem, (hpar_upd B hB A₁.id (hm1 ▸ hm_par)).1 rfl, by
            have hMeq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ hM hm1; subst M
            rw [hm_props.2.2.1, hB₁_can, hM_can]⟩
        · by_cases hm2 : M.id = A₂.id
          · exact Or.inr ⟨A_merged, hAm_mem, (hpar_upd B hB A₂.id (hm2 ▸ hm_par)).2.1 rfl, by
              have hMeq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hM hm2; subst M
              rw [hm_props.2.2.1, hM_can, Bool.and_false]⟩
          · obtain ⟨M', hM', rfl, _, _, _, hMcan⟩ := hfind_rem M hM hm1 hm2
            have hMn : M.id ≠ A_merged.id := hrem_ne_m M (dagCompose_mem_removeAbs2_iff.mpr ⟨hM, hm1, hm2⟩)
            exact Or.inr ⟨_, hM', (hpar_upd B hB M.id hm_par).2.2 hm1 hm2 hMn, hMcan ▸ hM_can⟩
    · subst P'; dsimp only [ectx', dagCompose_ectx] at hm
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter] at hm
      rcases hm with h_b1 | ⟨h_a2, _⟩
      · obtain ⟨hr_mem, hr_ne, hdisj⟩ := hwire.innerOut_backed A₁ hA₁_mem o r τ (hB₁_id ▸ h_b1)
        refine ⟨by rw [hm_props.1]; exact List.mem_eraseDups.mpr (List.mem_append_left _ (hB₁_reg ▸ hr_mem)), hr_ne, ?_⟩
        rcases hdisj with ⟨Al, hAl, hal_par, ℓ, ty_in, he_al, htb, rfl, hgb⟩ | ⟨M, hM, hm_par, hM_can⟩
        · have hAl1 : Al.id ≠ A₁.id := fun h => hwf.partialWF.parentsWF.irrefl A₁ hA₁_mem (h ▸ hal_par)
          have hAl2 : Al.id ≠ A₂.id := fun h => by
            have hAleq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hAl h; subst Al
            exact hnot_a2_loan_a1 hr_mem he_al htb hgb hal_par
          obtain ⟨Al', hAl', rfl, _, hAlent, _, _⟩ := hfind_rem Al hAl hAl1 hAl2
          have hAln : Al.id ≠ A_merged.id := hrem_ne_m Al (dagCompose_mem_removeAbs2_iff.mpr ⟨hAl, hAl1, hAl2⟩)
          have hal_b1 : Al.id ∈ B₁.parents := hB₁_par.elim (· ▸ hal_par) (fun h => by rw [h, List.mem_filter]; exact ⟨hal_par, bne_iff_ne.mpr hAl2⟩)
          exact Or.inl ⟨_, hAl', (dagCompose_mem_merged_parents_iff hmerge).mpr ⟨Or.inl hal_b1, hB₁_id ▸ hAl1, hAl2, hAln⟩,
            ℓ, ty_in, hAlent ▸ he_al, htb, rfl, hgb⟩
        · have hM1 : M.id ≠ A₁.id := fun h => hwf.partialWF.parentsWF.irrefl A₁ hA₁_mem (h ▸ hm_par)
          have hM2 : M.id ≠ A₂.id := fun h => hnot_a2_m_a1 hM h hM_can (h ▸ hm_par)
          obtain ⟨M', hM', rfl, _, _, _, hMcan⟩ := hfind_rem M hM hM1 hM2
          have hMn : M.id ≠ A_merged.id := hrem_ne_m M (dagCompose_mem_removeAbs2_iff.mpr ⟨hM, hM1, hM2⟩)
          have hm_b1 : M.id ∈ B₁.parents := hB₁_par.elim (· ▸ hm_par) (fun h => by rw [h, List.mem_filter]; exact ⟨hm_par, bne_iff_ne.mpr hM2⟩)
          exact Or.inr ⟨_, hM', (dagCompose_mem_merged_parents_iff hmerge).mpr ⟨Or.inl hm_b1, hB₁_id ▸ hM1, hM2, hMn⟩, hMcan ▸ hM_can⟩
      · obtain ⟨hr_mem, hr_ne, hdisj⟩ := hwire.innerOut_backed A₂ hA₂_mem o r τ h_a2
        refine ⟨by rw [hm_props.1]; exact List.mem_eraseDups.mpr (List.mem_append_right _ hr_mem), hr_ne, ?_⟩
        rcases hdisj with ⟨Al, hAl, hal_par, ℓ, ty_in, he_al, htb, rfl, hgb⟩ | ⟨M, hM, hm_par, hM_can⟩
        · have hAl1 : Al.id ≠ A₁.id := fun h => hpar_m_no_12.2.1 (h ▸ hal_par)
          have hAl2 : Al.id ≠ A₂.id := fun h => hpar_m_no_12.2.2.2 (h ▸ hal_par)
          obtain ⟨Al', hAl', rfl, _, hAlent, _, _⟩ := hfind_rem Al hAl hAl1 hAl2
          have hAln : Al.id ≠ A_merged.id := hrem_ne_m Al (dagCompose_mem_removeAbs2_iff.mpr ⟨hAl, hAl1, hAl2⟩)
          exact Or.inl ⟨_, hAl', (dagCompose_mem_merged_parents_iff hmerge).mpr ⟨Or.inr hal_par, hB₁_id ▸ hAl1, hAl2, hAln⟩,
            ℓ, ty_in, hAlent ▸ he_al, htb, rfl, hgb⟩
        · have hM1 : M.id ≠ A₁.id := fun h => hpar_m_no_12.2.1 (h ▸ hm_par)
          have hM2 : M.id ≠ A₂.id := fun h => hpar_m_no_12.2.2.2 (h ▸ hm_par)
          obtain ⟨M', hM', rfl, _, _, _, hMcan⟩ := hfind_rem M hM hM1 hM2
          have hMn : M.id ≠ A_merged.id := hrem_ne_m M (dagCompose_mem_removeAbs2_iff.mpr ⟨hM, hM1, hM2⟩)
          exact Or.inr ⟨_, hM', (dagCompose_mem_merged_parents_iff hmerge).mpr ⟨Or.inr hm_par, hB₁_id ▸ hM1, hM2, hMn⟩, hMcan ▸ hM_can⟩
  · -- 4. loanMut_origin_ty_compat
    intro C₁ hC₁ ℓ₁ ty₁ he₁ C₂ hC₂ ℓ₂ ty₂ he₂ heq r τ₁ τ₂ hgb₁ hgb₂
    have hback : ∀ C' ∈ Ω'.abs, ∀ e ∈ C'.entries, ∃ C₀ ∈ Ω.abs, e ∈ C₀.entries := fun C' hC' e he => by
      rcases hA'_cases C' hC' with ⟨B, hB, rfl⟩ | hAm
      · exact ⟨B, (hmem_rem B hB).1, he⟩
      · subst C'; rcases h_merge_ent_sub e he with h1 | h2
        · exact ⟨A₁, hA₁_mem, hB₁_ent ▸ h1⟩
        · exact ⟨A₂, hA₂_mem, h2⟩
    obtain ⟨C₁₀, hC₁₀, hc1⟩ := hback C₁ hC₁ _ he₁
    obtain ⟨C₂₀, hC₂₀, hc2⟩ := hback C₂ hC₂ _ he₂
    exact hwire.loanMut_origin_ty_compat C₁₀ hC₁₀ ℓ₁ ty₁ hc1 C₂₀ hC₂₀ ℓ₂ ty₂ hc2 heq r τ₁ τ₂ hgb₁ hgb₂
  · -- 5. borrowMut_origin_inj
    intro C hC hc ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hneℓ
    rcases hA'_cases C hC with ⟨B, hB, rfl⟩ | hAm
    · exact hwire.borrowMut_origin_inj B (hmem_rem B hB).1 hc ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hneℓ
    · subst C; rw [hm_props.2.2.1, hB₁_can, Bool.and_eq_true] at hc
      rcases h_merge_ent_sub _ he₁ with h1a | h1b <;> rcases h_merge_ent_sub _ he₂ with h2a | h2b
      · exact hwire.borrowMut_origin_inj A₁ hA₁_mem hc.1 ℓ₁ v₁ ty₁ (hB₁_ent ▸ h1a) hpt₁ htb₁
          ℓ₂ v₂ ty₂ (hB₁_ent ▸ h2a) hpt₂ htb₂ hneℓ
      · exact hnoBorOriginColl hc.1 hc.2 ℓ₁ v₁ ty₁ h1a he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ h2b he₂ hpt₂ htb₂ hneℓ
      · exact fun h => (hnoBorOriginColl hc.1 hc.2 ℓ₂ v₂ ty₂ h2a he₂ hpt₂ htb₂ ℓ₁ v₁ ty₁ h1b he₁ hpt₁ htb₁ hneℓ.symm) h.symm
      · exact hwire.borrowMut_origin_inj A₂ hA₂_mem hc.2 ℓ₁ v₁ ty₁ h1b hpt₁ htb₁ ℓ₂ v₂ ty₂ h2b hpt₂ htb₂ hneℓ
  · -- 6. innerOut_unsplit_complete_exact
    intro Ao' hAo' ℓ ty_in he_ao htb r τ hne_r hcr hgb ⟨P₀', hP₀', hP₀'_par, hr_P₀⟩
    have hholds_lo : ∀ {X : RegionAbs}, .loanMut ℓ ty_in ∈ X.entries → ty_in.hasBorrows = true →
        Aeneas.Sym.absHoldsNestedFor X r = true := fun hm htb0 =>
      List.any_eq_true.mpr ⟨.loanMut ℓ ty_in, hm, by simp [htb0, hgb]⟩
    rcases hA'_cases Ao' hAo' with ⟨Ao, hAo_rem, rfl⟩ | hAm_ao
    · have ⟨hAo0, hAo1, hAo2⟩ := hmem_rem Ao hAo_rem
      rcases hA'_cases P₀' hP₀' with ⟨P₀, hP₀_rem, rfl⟩ | hAm_p0
      · have ⟨hP₀0, hP₀1, hP₀2⟩ := hmem_rem P₀ hP₀_rem
        have hp_orig : Ao.id ∈ P₀.parents := by
          rcases (dagCompose_mem_updRemAbs_parents_iff A₁.id A₂.id A_merged.id P₀ Ao.id).mp hP₀'_par with
            ⟨h1, _⟩ | ⟨_, _, _, h4⟩
          · exact absurd h1 (hrem_ne_m Ao hAo_rem)
          · exact h4
        obtain ⟨Pt, hPt, hPt_par, hPt_reg, hPt_in, hPt_ex⟩ :=
          hwire.innerOut_unsplit_complete_exact Ao hAo0 ℓ ty_in he_ao htb r τ hne_r hcr hgb ⟨P₀, hP₀0, hp_orig, hr_P₀⟩
        by_cases h1 : Pt.id = A₁.id
        · have hPteq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ hPt h1; subst Pt
          refine ⟨A_merged, hAm_mem, (dagCompose_mem_merged_parents_iff hmerge).mpr
              ⟨Or.inl (hB₁_par.elim (· ▸ hPt_par) (fun hf => by rw [hf, List.mem_filter]; exact ⟨hPt_par, bne_iff_ne.mpr hAo2⟩)),
               hB₁_id ▸ hAo1, hAo2, hrem_ne_m Ao hAo_rem⟩,
            by rw [hm_props.1]; exact List.mem_eraseDups.mpr (List.mem_append_left _ (hB₁_reg ▸ hPt_reg)), ?_, ?_⟩
          · dsimp only [ectx', dagCompose_ectx]; simp [hB₁_id, hPt_in]
          · intro τ₀ hτ₀; dsimp only [ectx', dagCompose_ectx] at hτ₀; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter] at hτ₀
            rcases hτ₀ with h_b1 | ⟨h_a2, _⟩
            · exact hPt_ex τ₀ (hB₁_id ▸ h_b1)
            · exact absurd h_a2 (houtW_disj A₁ A₂ hA₁_mem hA₂_mem hne _ r τ τ₀ hPt_in)
        · by_cases h2 : Pt.id = A₂.id
          · have hPteq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hPt h2; subst Pt
            refine ⟨A_merged, hAm_mem, (dagCompose_mem_merged_parents_iff hmerge).mpr
                ⟨Or.inr hPt_par, hB₁_id ▸ hAo1, hAo2, hrem_ne_m Ao hAo_rem⟩,
              by rw [hm_props.1]; exact List.mem_eraseDups.mpr (List.mem_append_right _ hPt_reg), ?_, ?_⟩
            · dsimp only [ectx', dagCompose_ectx]; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter]
              exact Or.inr ⟨hPt_in, by
                rw [Bool.not_eq_true', Bool.eq_false_iff]
                exact fun hm => hno_out2_in1 hPt_in (hB₁_id ▸ List.contains_iff_mem.mp hm)⟩
            · intro τ₀ hτ₀; dsimp only [ectx', dagCompose_ectx] at hτ₀; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter] at hτ₀
              rcases hτ₀ with h_b1 | ⟨h_a2, _⟩
              · exact absurd (hB₁_id ▸ h_b1) (houtW_disj A₂ A₁ hA₂_mem hA₁_mem hne.symm _ r τ τ₀ hPt_in)
              · exact hPt_ex τ₀ h_a2
          · obtain ⟨Pt', hPt', rfl, hPtid, _, hPtreg, _⟩ := hfind_rem Pt hPt h1 h2
            refine ⟨_, hPt', (hpar_upd Pt (dagCompose_mem_removeAbs2_iff.mpr ⟨hPt, h1, h2⟩) Ao.id hPt_par).2.2 hAo1 hAo2 (hrem_ne_m Ao hAo_rem),
              hPtreg ▸ hPt_reg, ?_, ?_⟩
            · dsimp only [ectx', dagCompose_ectx]; simp [hPtid, hrem_ne_m _ (dagCompose_mem_removeAbs2_iff.mpr ⟨hPt, h1, h2⟩), hB₁_id ▸ h1, h2, hPt_in]
            · intro τ₀ hτ₀; dsimp only [ectx', dagCompose_ectx] at hτ₀
              simp [hPtid, hrem_ne_m _ (dagCompose_mem_removeAbs2_iff.mpr ⟨hPt, h1, h2⟩), hB₁_id ▸ h1, h2] at hτ₀
              exact hPt_ex τ₀ hτ₀
      · subst P₀'
        have hAo_par : Ao.id ∈ A₁.parents ∨ Ao.id ∈ A₂.parents := by
          rcases (dagCompose_mem_merged_parents_iff hmerge).mp hP₀'_par with ⟨h1 | h2, _⟩
          · exact Or.inl (hB₁_par.elim (· ▸ h1) (fun hf => (List.mem_filter.mp (hf ▸ h1)).1))
          · exact Or.inr h2
        have hr_m : r ∈ A₁.regions ∨ r ∈ A₂.regions := by
          rw [hm_props.1] at hr_P₀; rcases List.mem_append.mp (List.mem_eraseDups.mp hr_P₀) with hr1 | hr2
          · exact Or.inl (hB₁_reg ▸ hr1)
          · exact Or.inr hr2
        have h_go : (∃ P₀ ∈ Ω.abs, Ao.id ∈ P₀.parents ∧ r ∈ P₀.regions) := by
          rcases hAo_par with hp1 | hp2 <;> rcases hr_m with hr1 | hr2
          · exact ⟨A₁, hA₁_mem, hp1, hr1⟩
          · by_cases h2 : Ao.id ∈ A₂.parents
            · exact ⟨A₂, hA₂_mem, h2, hr2⟩
            · by_cases hr1' : r ∈ A₁.regions
              · exact ⟨A₁, hA₁_mem, hp1, hr1'⟩
              · exfalso; have hf := (hnc_parts.2.2 Ao hAo0 hAo1 hAo2).1 hp1 h2 r hr2 hne_r hr1'
                rw [hholds_lo (X := Ao) he_ao htb] at hf; cases hf
          · by_cases h1 : Ao.id ∈ A₁.parents
            · exact ⟨A₁, hA₁_mem, h1, hr1⟩
            · by_cases hr2' : r ∈ A₂.regions
              · exact ⟨A₂, hA₂_mem, hp2, hr2'⟩
              · exfalso; have hf := (hnc_parts.2.2 Ao hAo0 hAo1 hAo2).2 hp2 h1 r hr1 hne_r hr2'
                rw [hholds_lo (X := Ao) he_ao htb] at hf; cases hf
          · exact ⟨A₂, hA₂_mem, hp2, hr2⟩
        obtain ⟨Pt, hPt, hPt_par, hPt_reg, hPt_in, hPt_ex⟩ :=
          hwire.innerOut_unsplit_complete_exact Ao hAo0 ℓ ty_in he_ao htb r τ hne_r hcr hgb h_go
        by_cases h1 : Pt.id = A₁.id
        · have hPteq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ hPt h1; subst Pt
          refine ⟨A_merged, hAm_mem, (dagCompose_mem_merged_parents_iff hmerge).mpr
              ⟨Or.inl (hB₁_par.elim (· ▸ hPt_par) (fun hf => by rw [hf, List.mem_filter]; exact ⟨hPt_par, bne_iff_ne.mpr hAo2⟩)),
               hB₁_id ▸ hAo1, hAo2, hrem_ne_m Ao hAo_rem⟩,
            by rw [hm_props.1]; exact List.mem_eraseDups.mpr (List.mem_append_left _ (hB₁_reg ▸ hPt_reg)), ?_, ?_⟩
          · dsimp only [ectx', dagCompose_ectx]; simp [hB₁_id, hPt_in]
          · intro τ₀ hτ₀; dsimp only [ectx', dagCompose_ectx] at hτ₀; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter] at hτ₀
            rcases hτ₀ with h_b1 | ⟨h_a2, _⟩
            · exact hPt_ex τ₀ (hB₁_id ▸ h_b1)
            · exact absurd h_a2 (houtW_disj A₁ A₂ hA₁_mem hA₂_mem hne _ r τ τ₀ hPt_in)
        · by_cases h2 : Pt.id = A₂.id
          · have hPteq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hPt h2; subst Pt
            refine ⟨A_merged, hAm_mem, (dagCompose_mem_merged_parents_iff hmerge).mpr
                ⟨Or.inr hPt_par, hB₁_id ▸ hAo1, hAo2, hrem_ne_m Ao hAo_rem⟩,
              by rw [hm_props.1]; exact List.mem_eraseDups.mpr (List.mem_append_right _ hPt_reg), ?_, ?_⟩
            · dsimp only [ectx', dagCompose_ectx]; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter]
              exact Or.inr ⟨hPt_in, by
                rw [Bool.not_eq_true', Bool.eq_false_iff]
                exact fun hm => hno_out2_in1 hPt_in (hB₁_id ▸ List.contains_iff_mem.mp hm)⟩
            · intro τ₀ hτ₀; dsimp only [ectx', dagCompose_ectx] at hτ₀; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter] at hτ₀
              rcases hτ₀ with h_b1 | ⟨h_a2, _⟩
              · exact absurd (hB₁_id ▸ h_b1) (houtW_disj A₂ A₁ hA₂_mem hA₁_mem hne.symm _ r τ τ₀ hPt_in)
              · exact hPt_ex τ₀ h_a2
          · obtain ⟨Pt', hPt', rfl, hPtid, _, hPtreg, _⟩ := hfind_rem Pt hPt h1 h2
            refine ⟨_, hPt', (hpar_upd Pt (dagCompose_mem_removeAbs2_iff.mpr ⟨hPt, h1, h2⟩) Ao.id hPt_par).2.2 hAo1 hAo2 (hrem_ne_m Ao hAo_rem),
              hPtreg ▸ hPt_reg, ?_, ?_⟩
            · dsimp only [ectx', dagCompose_ectx]; simp [hPtid, hrem_ne_m _ (dagCompose_mem_removeAbs2_iff.mpr ⟨hPt, h1, h2⟩), hB₁_id ▸ h1, h2, hPt_in]
            · intro τ₀ hτ₀; dsimp only [ectx', dagCompose_ectx] at hτ₀
              simp [hPtid, hrem_ne_m _ (dagCompose_mem_removeAbs2_iff.mpr ⟨hPt, h1, h2⟩), hB₁_id ▸ h1, h2] at hτ₀
              exact hPt_ex τ₀ hτ₀
    · subst Ao'
      rcases hA'_cases P₀' hP₀' with ⟨P₀, hP₀_rem, rfl⟩ | hAm_p0
      · have ⟨hP₀0, hP₀1, hP₀2⟩ := hmem_rem P₀ hP₀_rem
        have hP₀_par : A₁.id ∈ P₀.parents ∨ A₂.id ∈ P₀.parents := by
          rcases (dagCompose_mem_updRemAbs_parents_iff A₁.id A₂.id A_merged.id P₀ A_merged.id).mp hP₀'_par with
            ⟨_, h1 | h2 | hn⟩ | ⟨hn, _⟩
          · exact Or.inl h1
          · exact Or.inr h2
          · obtain ⟨X, hX, hXid⟩ := hwf.partialWF.parentsWF.targets_exist P₀ hP₀0 A_merged.id hn
            by_cases hx1 : X.id = A₁.id
            · exact Or.inl ((hXid.symm.trans hx1) ▸ hn)
            · by_cases hx2 : X.id = A₂.id
              · exact Or.inr ((hXid.symm.trans hx2) ▸ hn)
              · exact absurd ⟨X, dagCompose_mem_removeAbs2_iff.mpr ⟨hX, hx1, hx2⟩, hXid⟩ hfresh
          · exact absurd rfl hn
        rcases h_merge_ent_sub _ he_ao with h_b1 | h_a2
        · have he1 : .loanMut ℓ ty_in ∈ A₁.entries := hB₁_ent ▸ h_b1
          have hP₀_p1 : A₁.id ∈ P₀.parents := by
            rcases hP₀_par with h1 | h2
            · exact h1
            · by_cases h1 : A₁.id ∈ P₀.parents; exact h1
              exfalso; have hf := (hnc_parts.2.1 P₀ hP₀0 hP₀1 hP₀2).1 h2 h1 r hr_P₀ hne_r
              rw [hholds_lo he1 htb] at hf; cases hf
          obtain ⟨Pt, hPt, hPt_par, hPt_reg, hPt_in, hPt_ex⟩ :=
            hwire.innerOut_unsplit_complete_exact A₁ hA₁_mem ℓ ty_in he1 htb r τ hne_r hcr hgb ⟨P₀, hP₀0, hP₀_p1, hr_P₀⟩
          have hPt1 : Pt.id ≠ A₁.id := fun h => by
            have hPteq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ hPt h; subst Pt
            exact hwf.partialWF.parentsWF.irrefl A₁ hA₁_mem hPt_par
          have hPt2 : Pt.id ≠ A₂.id := fun h => by
            have hPteq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hPt h; subst Pt
            exact hpar_m_no_12.2.1 hPt_par
          obtain ⟨Pt', hPt', rfl, hPtid, _, hPtreg, _⟩ := hfind_rem Pt hPt hPt1 hPt2
          refine ⟨_, hPt', (hpar_upd Pt (dagCompose_mem_removeAbs2_iff.mpr ⟨hPt, hPt1, hPt2⟩) A₁.id hPt_par).1 rfl,
            hPtreg ▸ hPt_reg, ?_, ?_⟩
          · dsimp only [ectx', dagCompose_ectx]; simp [hPtid, hrem_ne_m _ (dagCompose_mem_removeAbs2_iff.mpr ⟨hPt, hPt1, hPt2⟩), hB₁_id ▸ hPt1, hPt2, hPt_in]
          · intro τ₀ hτ₀; dsimp only [ectx', dagCompose_ectx] at hτ₀
            simp [hPtid, hrem_ne_m _ (dagCompose_mem_removeAbs2_iff.mpr ⟨hPt, hPt1, hPt2⟩), hB₁_id ▸ hPt1, hPt2] at hτ₀
            exact hPt_ex τ₀ hτ₀
        · have hP₀_p2 : A₂.id ∈ P₀.parents := by
            rcases hP₀_par with h1 | h2
            · by_cases h2 : A₂.id ∈ P₀.parents; exact h2
              exfalso; have hf := (hnc_parts.2.1 P₀ hP₀0 hP₀1 hP₀2).2 h1 h2 r hr_P₀ hne_r
              rw [hholds_lo h_a2 htb] at hf; cases hf
            · exact h2
          obtain ⟨Pt, hPt, hPt_par, hPt_reg, hPt_in, hPt_ex⟩ :=
            hwire.innerOut_unsplit_complete_exact A₂ hA₂_mem ℓ ty_in h_a2 htb r τ hne_r hcr hgb ⟨P₀, hP₀0, hP₀_p2, hr_P₀⟩
          have hPt1 : Pt.id ≠ A₁.id := fun h => by
            have hPteq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ hPt h; subst Pt
            exact hnot_a2_loan_a1 hPt_reg h_a2 htb hgb hPt_par
          have hPt2 : Pt.id ≠ A₂.id := fun h => by
            have hPteq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hPt h; subst Pt
            exact hwf.partialWF.parentsWF.irrefl A₂ hA₂_mem hPt_par
          obtain ⟨Pt', hPt', rfl, hPtid, _, hPtreg, _⟩ := hfind_rem Pt hPt hPt1 hPt2
          refine ⟨_, hPt', (hpar_upd Pt (dagCompose_mem_removeAbs2_iff.mpr ⟨hPt, hPt1, hPt2⟩) A₂.id hPt_par).2.1 rfl,
            hPtreg ▸ hPt_reg, ?_, ?_⟩
          · dsimp only [ectx', dagCompose_ectx]; simp [hPtid, hrem_ne_m _ (dagCompose_mem_removeAbs2_iff.mpr ⟨hPt, hPt1, hPt2⟩), hB₁_id ▸ hPt1, hPt2, hPt_in]
          · intro τ₀ hτ₀; dsimp only [ectx', dagCompose_ectx] at hτ₀
            simp [hPtid, hrem_ne_m _ (dagCompose_mem_removeAbs2_iff.mpr ⟨hPt, hPt1, hPt2⟩), hB₁_id ▸ hPt1, hPt2] at hτ₀
            exact hPt_ex τ₀ hτ₀
      · subst P₀'; exfalso
        rcases (dagCompose_mem_merged_parents_iff hmerge).mp hP₀'_par with ⟨_, _, _, hne_mm⟩
        exact hne_mm rfl
  · -- 7. innerIn_unreleased_complete_exact
    intro P' hP' hcP' ℓ v₀ ty₀ he_p hpt htb r τ hne_r hcr hgb ⟨C₀', hC₀', hC₀'_par, hr_C₀⟩
    have hholds_bm : ∀ {X : RegionAbs}, .borrowMut ℓ v₀ ∈ X.entries → v₀.absBorrowMutPointeeTy? = some ty₀ → ty₀.hasBorrows = true →
        Aeneas.Sym.absHoldsNestedFor X r = true := fun hm hpt0 htb0 =>
      List.any_eq_true.mpr ⟨.borrowMut ℓ v₀, hm, by simp [hpt0, htb0, hgb]⟩
    rcases hA'_cases P' hP' with ⟨P, hP_rem, rfl⟩ | hAm_p
    · have ⟨hP0, hP1, hP2⟩ := hmem_rem P hP_rem
      rcases hA'_cases C₀' hC₀' with ⟨C₀, hC₀_rem, rfl⟩ | hAm_c0
      · have ⟨hC₀0, hC₀1, hC₀2⟩ := hmem_rem C₀ hC₀_rem
        have hp_orig : P.id ∈ C₀.parents := by
          rcases (dagCompose_mem_updRemAbs_parents_iff A₁.id A₂.id A_merged.id C₀ P.id).mp hC₀'_par with
            ⟨h1, _⟩ | ⟨_, _, _, h4⟩
          · exact absurd h1 (hrem_ne_m P hP_rem)
          · exact h4
        obtain ⟨Ct, hCt, hCt_par, hCt_reg, hCt_in, hCt_ex⟩ :=
          hwire.innerIn_unreleased_complete_exact P hP0 hcP' ℓ v₀ ty₀ he_p hpt htb r τ hne_r hcr hgb ⟨C₀, hC₀0, hp_orig, hr_C₀⟩
        by_cases h2 : Ct.id = A₂.id
        · have hCteq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hCt h2; subst Ct
          refine ⟨A_merged, hAm_mem, (dagCompose_mem_merged_parents_iff hmerge).mpr
              ⟨Or.inr hCt_par, hB₁_id ▸ hP1, hP2, hrem_ne_m P hP_rem⟩,
            by rw [hm_props.1]; exact List.mem_eraseDups.mpr (List.mem_append_right _ hCt_reg), ?_, ?_⟩
          · dsimp only [ectx', dagCompose_ectx]; simp [hCt_in]
          · intro τ₀ hτ₀; dsimp only [ectx', dagCompose_ectx] at hτ₀; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter] at hτ₀
            rcases hτ₀ with h_a2 | ⟨h_b1, _⟩
            · exact hCt_ex τ₀ h_a2
            · exact absurd (hB₁_id ▸ h_b1) (hinW_disj A₂ A₁ hA₂_mem hA₁_mem hne.symm _ r τ τ₀ hCt_in)
        · by_cases h1 : Ct.id = A₁.id
          · have hCteq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ hCt h1; subst Ct
            refine ⟨A_merged, hAm_mem, (dagCompose_mem_merged_parents_iff hmerge).mpr
                ⟨Or.inl (hB₁_par.elim (· ▸ hCt_par) (fun hf => by rw [hf, List.mem_filter]; exact ⟨hCt_par, bne_iff_ne.mpr hP2⟩)),
                 hB₁_id ▸ hP1, hP2, hrem_ne_m P hP_rem⟩,
              by rw [hm_props.1]; exact List.mem_eraseDups.mpr (List.mem_append_left _ (hB₁_reg ▸ hCt_reg)), ?_, ?_⟩
            · dsimp only [ectx', dagCompose_ectx]; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter]
              exact Or.inr ⟨hB₁_id ▸ hCt_in, by
                rw [Bool.not_eq_true', Bool.eq_false_iff]
                exact fun hm => hno_out2_in1 (List.contains_iff_mem.mp hm) hCt_in⟩
            · intro τ₀ hτ₀; dsimp only [ectx', dagCompose_ectx] at hτ₀; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter] at hτ₀
              rcases hτ₀ with h_a2 | ⟨h_b1, _⟩
              · exact absurd h_a2 (hinW_disj A₁ A₂ hA₁_mem hA₂_mem hne _ r τ τ₀ hCt_in)
              · exact hCt_ex τ₀ (hB₁_id ▸ h_b1)
          · obtain ⟨Ct', hCt', rfl, hCtid, _, hCtreg, _⟩ := hfind_rem Ct hCt h1 h2
            refine ⟨_, hCt', (hpar_upd Ct (dagCompose_mem_removeAbs2_iff.mpr ⟨hCt, h1, h2⟩) P.id hCt_par).2.2 hP1 hP2 (hrem_ne_m P hP_rem),
              hCtreg ▸ hCt_reg, ?_, ?_⟩
            · dsimp only [ectx', dagCompose_ectx]; simp [hCtid, hrem_ne_m _ (dagCompose_mem_removeAbs2_iff.mpr ⟨hCt, h1, h2⟩), hB₁_id ▸ h1, h2, hCt_in]
            · intro τ₀ hτ₀; dsimp only [ectx', dagCompose_ectx] at hτ₀
              simp [hCtid, hrem_ne_m _ (dagCompose_mem_removeAbs2_iff.mpr ⟨hCt, h1, h2⟩), hB₁_id ▸ h1, h2] at hτ₀
              exact hCt_ex τ₀ hτ₀
      · subst C₀'
        have hP_par : P.id ∈ A₁.parents ∨ P.id ∈ A₂.parents := by
          rcases (dagCompose_mem_merged_parents_iff hmerge).mp hC₀'_par with ⟨h1 | h2, _⟩
          · exact Or.inl (hB₁_par.elim (· ▸ h1) (fun hf => (List.mem_filter.mp (hf ▸ h1)).1))
          · exact Or.inr h2
        have hr_m : r ∈ A₁.regions ∨ r ∈ A₂.regions := by
          rw [hm_props.1] at hr_C₀; rcases List.mem_append.mp (List.mem_eraseDups.mp hr_C₀) with hr1 | hr2
          · exact Or.inl (hB₁_reg ▸ hr1)
          · exact Or.inr hr2
        have h_go : (∃ C₀ ∈ Ω.abs, P.id ∈ C₀.parents ∧ r ∈ C₀.regions) := by
          rcases hP_par with hp1 | hp2 <;> rcases hr_m with hr1 | hr2
          · exact ⟨A₁, hA₁_mem, hp1, hr1⟩
          · by_cases h2 : P.id ∈ A₂.parents
            · exact ⟨A₂, hA₂_mem, h2, hr2⟩
            · by_cases hr1' : r ∈ A₁.regions
              · exact ⟨A₁, hA₁_mem, hp1, hr1'⟩
              · exfalso; have hf := (hnc_parts.2.2 P hP0 hP1 hP2).1 hp1 h2 r hr2 hne_r hr1'
                rw [hholds_bm (X := P) he_p hpt htb] at hf; cases hf
          · by_cases h1 : P.id ∈ A₁.parents
            · exact ⟨A₁, hA₁_mem, h1, hr1⟩
            · by_cases hr2' : r ∈ A₂.regions
              · exact ⟨A₂, hA₂_mem, hp2, hr2'⟩
              · exfalso; have hf := (hnc_parts.2.2 P hP0 hP1 hP2).2 hp2 h1 r hr1 hne_r hr2'
                rw [hholds_bm (X := P) he_p hpt htb] at hf; cases hf
          · exact ⟨A₂, hA₂_mem, hp2, hr2⟩
        obtain ⟨Ct, hCt, hCt_par, hCt_reg, hCt_in, hCt_ex⟩ :=
          hwire.innerIn_unreleased_complete_exact P hP0 hcP' ℓ v₀ ty₀ he_p hpt htb r τ hne_r hcr hgb h_go
        by_cases h2 : Ct.id = A₂.id
        · have hCteq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hCt h2; subst Ct
          refine ⟨A_merged, hAm_mem, (dagCompose_mem_merged_parents_iff hmerge).mpr
              ⟨Or.inr hCt_par, hB₁_id ▸ hP1, hP2, hrem_ne_m P hP_rem⟩,
            by rw [hm_props.1]; exact List.mem_eraseDups.mpr (List.mem_append_right _ hCt_reg), ?_, ?_⟩
          · dsimp only [ectx', dagCompose_ectx]; simp [hCt_in]
          · intro τ₀ hτ₀; dsimp only [ectx', dagCompose_ectx] at hτ₀; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter] at hτ₀
            rcases hτ₀ with h_a2 | ⟨h_b1, _⟩
            · exact hCt_ex τ₀ h_a2
            · exact absurd (hB₁_id ▸ h_b1) (hinW_disj A₂ A₁ hA₂_mem hA₁_mem hne.symm _ r τ τ₀ hCt_in)
        · by_cases h1 : Ct.id = A₁.id
          · have hCteq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ hCt h1; subst Ct
            refine ⟨A_merged, hAm_mem, (dagCompose_mem_merged_parents_iff hmerge).mpr
                ⟨Or.inl (hB₁_par.elim (· ▸ hCt_par) (fun hf => by rw [hf, List.mem_filter]; exact ⟨hCt_par, bne_iff_ne.mpr hP2⟩)),
                 hB₁_id ▸ hP1, hP2, hrem_ne_m P hP_rem⟩,
              by rw [hm_props.1]; exact List.mem_eraseDups.mpr (List.mem_append_left _ (hB₁_reg ▸ hCt_reg)), ?_, ?_⟩
            · dsimp only [ectx', dagCompose_ectx]; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter]
              exact Or.inr ⟨hB₁_id ▸ hCt_in, by
                rw [Bool.not_eq_true', Bool.eq_false_iff]
                exact fun hm => hno_out2_in1 (List.contains_iff_mem.mp hm) hCt_in⟩
            · intro τ₀ hτ₀; dsimp only [ectx', dagCompose_ectx] at hτ₀; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_filter] at hτ₀
              rcases hτ₀ with h_a2 | ⟨h_b1, _⟩
              · exact absurd h_a2 (hinW_disj A₁ A₂ hA₁_mem hA₂_mem hne _ r τ τ₀ hCt_in)
              · exact hCt_ex τ₀ (hB₁_id ▸ h_b1)
          · obtain ⟨Ct', hCt', rfl, hCtid, _, hCtreg, _⟩ := hfind_rem Ct hCt h1 h2
            refine ⟨_, hCt', (hpar_upd Ct (dagCompose_mem_removeAbs2_iff.mpr ⟨hCt, h1, h2⟩) P.id hCt_par).2.2 hP1 hP2 (hrem_ne_m P hP_rem),
              hCtreg ▸ hCt_reg, ?_, ?_⟩
            · dsimp only [ectx', dagCompose_ectx]; simp [hCtid, hrem_ne_m _ (dagCompose_mem_removeAbs2_iff.mpr ⟨hCt, h1, h2⟩), hB₁_id ▸ h1, h2, hCt_in]
            · intro τ₀ hτ₀; dsimp only [ectx', dagCompose_ectx] at hτ₀
              simp [hCtid, hrem_ne_m _ (dagCompose_mem_removeAbs2_iff.mpr ⟨hCt, h1, h2⟩), hB₁_id ▸ h1, h2] at hτ₀
              exact hCt_ex τ₀ hτ₀
    · subst P'
      rw [hm_props.2.2.1, hB₁_can, Bool.and_eq_true] at hcP'
      rcases hA'_cases C₀' hC₀' with ⟨C₀, hC₀_rem, rfl⟩ | hAm_c0
      · have ⟨hC₀0, hC₀1, hC₀2⟩ := hmem_rem C₀ hC₀_rem
        have hC₀_par : A₁.id ∈ C₀.parents ∨ A₂.id ∈ C₀.parents := by
          rcases (dagCompose_mem_updRemAbs_parents_iff A₁.id A₂.id A_merged.id C₀ A_merged.id).mp hC₀'_par with
            ⟨_, h1 | h2 | hn⟩ | ⟨hn, _⟩
          · exact Or.inl h1
          · exact Or.inr h2
          · obtain ⟨X, hX, hXid⟩ := hwf.partialWF.parentsWF.targets_exist C₀ hC₀0 A_merged.id hn
            by_cases hx1 : X.id = A₁.id
            · exact Or.inl ((hXid.symm.trans hx1) ▸ hn)
            · by_cases hx2 : X.id = A₂.id
              · exact Or.inr ((hXid.symm.trans hx2) ▸ hn)
              · exact absurd ⟨X, dagCompose_mem_removeAbs2_iff.mpr ⟨hX, hx1, hx2⟩, hXid⟩ hfresh
          · exact absurd rfl hn
        rcases h_merge_ent_sub _ he_p with h_b1 | h_a2
        · have he1 : .borrowMut ℓ v₀ ∈ A₁.entries := hB₁_ent ▸ h_b1
          have hC₀_p1 : A₁.id ∈ C₀.parents := by
            rcases hC₀_par with h1 | h2
            · exact h1
            · by_cases h1 : A₁.id ∈ C₀.parents; exact h1
              exfalso; have hf := (hnc_parts.2.1 C₀ hC₀0 hC₀1 hC₀2).1 h2 h1 r hr_C₀ hne_r
              rw [hholds_bm he1 hpt htb] at hf; cases hf
          obtain ⟨Ct, hCt, hCt_par, hCt_reg, hCt_in, hCt_ex⟩ :=
            hwire.innerIn_unreleased_complete_exact A₁ hA₁_mem hcP'.1 ℓ v₀ ty₀ he1 hpt htb r τ hne_r hcr hgb ⟨C₀, hC₀0, hC₀_p1, hr_C₀⟩
          have hCt1 : Ct.id ≠ A₁.id := fun h => by
            have hCteq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ hCt h; subst Ct
            exact hwf.partialWF.parentsWF.irrefl A₁ hA₁_mem hCt_par
          have hCt2 : Ct.id ≠ A₂.id := fun h => by
            have hCteq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hCt h; subst Ct
            exact hpar_m_no_12.2.1 hCt_par
          obtain ⟨Ct', hCt', rfl, hCtid, _, hCtreg, _⟩ := hfind_rem Ct hCt hCt1 hCt2
          refine ⟨_, hCt', (hpar_upd Ct (dagCompose_mem_removeAbs2_iff.mpr ⟨hCt, hCt1, hCt2⟩) A₁.id hCt_par).1 rfl,
            hCtreg ▸ hCt_reg, ?_, ?_⟩
          · dsimp only [ectx', dagCompose_ectx]; simp [hCtid, hrem_ne_m _ (dagCompose_mem_removeAbs2_iff.mpr ⟨hCt, hCt1, hCt2⟩), hB₁_id ▸ hCt1, hCt2, hCt_in]
          · intro τ₀ hτ₀; dsimp only [ectx', dagCompose_ectx] at hτ₀
            simp [hCtid, hrem_ne_m _ (dagCompose_mem_removeAbs2_iff.mpr ⟨hCt, hCt1, hCt2⟩), hB₁_id ▸ hCt1, hCt2] at hτ₀
            exact hCt_ex τ₀ hτ₀
        · have hC₀_p2 : A₂.id ∈ C₀.parents := by
            rcases hC₀_par with h1 | h2
            · by_cases h2 : A₂.id ∈ C₀.parents; exact h2
              exfalso; have hf := (hnc_parts.2.1 C₀ hC₀0 hC₀1 hC₀2).2 h1 h2 r hr_C₀ hne_r
              rw [hholds_bm h_a2 hpt htb] at hf; cases hf
            · exact h2
          obtain ⟨Ct, hCt, hCt_par, hCt_reg, hCt_in, hCt_ex⟩ :=
            hwire.innerIn_unreleased_complete_exact A₂ hA₂_mem hcP'.2 ℓ v₀ ty₀ h_a2 hpt htb r τ hne_r hcr hgb ⟨C₀, hC₀0, hC₀_p2, hr_C₀⟩
          have hCt1 : Ct.id ≠ A₁.id := fun h => by
            have hCteq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₁ hCt h; subst Ct
            exact hnot_a2_bor_a1 hCt_reg h_a2 hpt htb hgb hCt_par
          have hCt2 : Ct.id ≠ A₂.id := fun h => by
            have hCteq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA₂ hCt h; subst Ct
            exact hwf.partialWF.parentsWF.irrefl A₂ hA₂_mem hCt_par
          obtain ⟨Ct', hCt', rfl, hCtid, _, hCtreg, _⟩ := hfind_rem Ct hCt hCt1 hCt2
          refine ⟨_, hCt', (hpar_upd Ct (dagCompose_mem_removeAbs2_iff.mpr ⟨hCt, hCt1, hCt2⟩) A₂.id hCt_par).2.1 rfl,
            hCtreg ▸ hCt_reg, ?_, ?_⟩
          · dsimp only [ectx', dagCompose_ectx]; simp [hCtid, hrem_ne_m _ (dagCompose_mem_removeAbs2_iff.mpr ⟨hCt, hCt1, hCt2⟩), hB₁_id ▸ hCt1, hCt2, hCt_in]
          · intro τ₀ hτ₀; dsimp only [ectx', dagCompose_ectx] at hτ₀
            simp [hCtid, hrem_ne_m _ (dagCompose_mem_removeAbs2_iff.mpr ⟨hCt, hCt1, hCt2⟩), hB₁_id ▸ hCt1, hCt2] at hτ₀
            exact hCt_ex τ₀ hτ₀
      · subst C₀'; exfalso
        rcases (dagCompose_mem_merged_parents_iff hmerge).mp hC₀'_par with ⟨_, _, _, hne_mm⟩
        exact hne_mm rfl

theorem os_merge_wire_pin_uns_inj_preserve
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {Ω : SymState} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {U : LLBC.Loan → Option Nat} {slotRes : SlotResMap sc.ctx GF}
    {snaps : List SymVal} {complSyms : List SymId}
    {A₁ A₂ B₁ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hB₁_ent : B₁.entries = A₁.entries) (hmerge : MergeAbs B₁ A₂ A_merged)
    (hinj : ExtRootLoanMapInj sc.ext Ω sc.sglob L)
    (hpin : AllShrRefLoansPinned Ω Γ_symB S L snaps complSyms)
    (huns : UnsizeReadyInv sc.ctx slotRes L U Ω) :
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    ExtRootLoanMapInj sc.ext Ω' sc.sglob L ∧
    AllShrRefLoansPinned Ω' Γ_symB S L snaps complSyms ∧
    UnsizeReadyInv sc.ctx slotRes L U Ω' := by
  intro Ω'
  let Ω_rem := (Ω.removeAbs A₁.id).removeAbs A₂.id
  have hA₁_mem : A₁ ∈ Ω.abs := List.mem_of_find?_eq_some hA₁
  have hA₂_mem : A₂ ∈ Ω.abs := List.mem_of_find?_eq_some hA₂
  have hΩ'_eq : { Ω_rem with abs := Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id) }.pushAbs A_merged = Ω' := by
    dsimp only [Ω', Ω_rem, SymState.rewriteParentAll, SymState.dedupParentsAll, SymState.pushAbs, dagCompose_updRemAbs]
    rw [List.map_map, List.map_map]; rfl
  have habs_src : ∀ A' ∈ Ω'.abs, ∀ e ∈ A'.entries, ∃ A ∈ Ω.abs, e ∈ A.entries := fun A' hA' e he => by
    rw [← hΩ'_eq] at hA'; simp only [SymState.pushAbs, List.mem_append, List.mem_singleton, List.mem_map] at hA'
    rcases hA' with ⟨B, hB, rfl⟩ | rfl
    · exact ⟨B, (dagCompose_mem_removeAbs2_iff.mp hB).1, he⟩
    · rcases os_mergeAbs_entries_sub hmerge e he with h1 | h2
      · exact ⟨A₁, hA₁_mem, hB₁_ent ▸ h1⟩
      · exact ⟨A₂, hA₂_mem, h2⟩
  have hsb_sub : ∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ := fun σ hc => by
    rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A', hA', hAc⟩
    · exact Or.inl ⟨x, v, hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
    · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hAc
      obtain ⟨A, hA, he0⟩ := habs_src A' hA' e he
      exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he0, hce⟩⟩)
  have hloans_sub : ∀ ℓ ∈ Ω'.allLoans, ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with h | h | h | ⟨A', hA', hc⟩
    · exact Or.inl h |>.imp id id
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc
      obtain ⟨A, hA, he0⟩ := habs_src A' hA' e he
      exact Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he0, hce⟩⟩))
  have hmut_sub : ∀ ℓ ty, hasLoanMutAt Ω' ℓ ty → hasLoanMutAt Ω ℓ ty := fun ℓ ty hm => by
    rcases hm with h | h | ⟨A', hA', e, he, hs⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨A, hA, he0⟩ := habs_src A' hA' e he
      exact Or.inr (Or.inr ⟨A, hA, e, he0, hs⟩)
  have hext_mut_sub : ∀ ℓ, ExtMutInState sc.ext Ω' ℓ → ExtMutInState sc.ext Ω ℓ := fun ℓ ⟨hm, hb⟩ => by
    refine ⟨hm, ?_⟩
    rcases hb with h | h | ⟨A', hA', hc⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc
      obtain ⟨A, hA, he0⟩ := habs_src A' hA' e he
      exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he0, hce⟩⟩)
  have hinj' : ExtRootLoanMapInj sc.ext Ω' sc.sglob L :=
    hinj.mono (fun _ _ _ h => h)
      (fun ℓ h => by
        rcases h with h1 | h2 | h3 | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (hext_mut_sub ℓ h4))))
      (fun ℓ h => by
        rcases h with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (hext_mut_sub ℓ h3)))
      (fun _ h => h)
      (fun ℓ ⟨A', hA', sn, hs⟩ => by
        obtain ⟨A₀, hA₀, hs₀⟩ := habs_src A' hA' (.loanShr ℓ sn) hs
        exact ⟨A₀, hA₀, sn, hs₀⟩)
  exact ⟨hinj',
    os_allShrRefLoansPinned_mono (Ω₁ := Ω) (Ω₂ := Ω') rfl rfl (fun A' hA' e he => Or.inl (habs_src A' hA' e he)) hsb_sub (fun _ h => Or.inl h) hpin,
    os_unsizeReadyInv_mono hloans_sub hmut_sub (fun A' hA' =>
      ⟨fun ℓ' ty he => habs_src A' hA' _ he, fun ℓ' v he => habs_src A' hA' _ he⟩) huns⟩


private theorem os_tuple_nil_eq :
    SymTy.eqUpToRegions (.tuple []) (.tuple []) = true := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inr ⟨[], []⟩)))) = true := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
  rw [SymTy.eqUpToRegions.eq_def]; with_unfolding_all exact h

private theorem os_tuple_cons_eq (t : SymTy) (ts : List SymTy) :
    SymTy.eqUpToRegions (.tuple (t :: ts)) (.tuple (t :: ts)) =
      (t.eqUpToRegions t && SymTy.eqUpToRegions (.tuple ts) (.tuple ts)) := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inr ⟨t :: ts, t :: ts⟩)))) =
      (t.eqUpToRegions t && SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inr ⟨ts, ts⟩))))) := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
    with_unfolding_all rfl
  rw [SymTy.eqUpToRegions.eq_def (.tuple (t :: ts)), SymTy.eqUpToRegions.eq_def (.tuple ts)]
  with_unfolding_all exact h

private theorem os_tr_nil_eq :
    SymTraitRef.eqUpToRegions (.traitImpl 0 [] [] [] []) (.traitImpl 0 [] [] [] []) = true := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inl ⟨[], []⟩)))) = true := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
  rw [SymTraitRef.eqUpToRegions.eq_def]
  have h0 := os_tuple_nil_eq; rw [SymTy.eqUpToRegions.eq_def] at h0
  simp only [beq_self_eq_true, Bool.true_and, h0]; with_unfolding_all exact h

private theorem os_tr_cons_eq (r : SymTraitRef) (rs : List SymTraitRef) :
    SymTraitRef.eqUpToRegions (.traitImpl 0 [] [] [] (r :: rs)) (.traitImpl 0 [] [] [] (r :: rs)) =
      (r.eqUpToRegions r && SymTraitRef.eqUpToRegions (.traitImpl 0 [] [] [] rs) (.traitImpl 0 [] [] [] rs)) := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inl ⟨r :: rs, r :: rs⟩)))) =
      (r.eqUpToRegions r && SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inl ⟨rs, rs⟩))))) := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
    with_unfolding_all rfl
  have h0 := os_tuple_nil_eq; rw [SymTy.eqUpToRegions.eq_def] at h0
  rw [SymTraitRef.eqUpToRegions.eq_def (.traitImpl 0 [] [] [] (r :: rs)),
      SymTraitRef.eqUpToRegions.eq_def (.traitImpl 0 [] [] [] rs)]
  simp only [beq_self_eq_true, Bool.true_and, h0]; with_unfolding_all exact h

private theorem os_assoc_nil_eq :
    SymTraitRef.eqUpToRegions (.builtinOrAuto 0 []) (.builtinOrAuto 0 []) = true := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inl ⟨[], []⟩)) = true := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
  rw [SymTraitRef.eqUpToRegions.eq_def]; simp only [beq_self_eq_true, Bool.true_and]
  with_unfolding_all exact h

private theorem os_assoc_cons_eq (a : AssocTypeId) (t : SymTy) (ps : List (AssocTypeId × SymTy)) :
    SymTraitRef.eqUpToRegions (.builtinOrAuto 0 ((a, t) :: ps)) (.builtinOrAuto 0 ((a, t) :: ps)) =
      (t.eqUpToRegions t && SymTraitRef.eqUpToRegions (.builtinOrAuto 0 ps) (.builtinOrAuto 0 ps)) := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inl ⟨(a, t) :: ps, (a, t) :: ps⟩)) =
      ((a == a) && t.eqUpToRegions t && SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inl ⟨ps, ps⟩))) := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
    with_unfolding_all rfl
  rw [SymTraitRef.eqUpToRegions.eq_def (.builtinOrAuto 0 ((a, t) :: ps)),
      SymTraitRef.eqUpToRegions.eq_def (.builtinOrAuto 0 ps)]
  simp only [beq_self_eq_true, Bool.true_and] at h ⊢
  with_unfolding_all exact h

private theorem os_scalarTy_beq_refl (s : ScalarTy) : (s == s) = true := by
  cases s with
  | Bool | Char => rfl
  | Integer t => cases t with | Signed u | Unsigned u => cases u <;> rfl
  | Float t => change (t == t) = true; exact beq_self_eq_true t

private theorem os_refKind_beq_refl (k : RefKind) : (k == k) = true := by
  cases k <;> rfl

mutual
  theorem os_symTraitRef_eqUpToRegions_refl :
      ∀ tr : SymTraitRef, SymTraitRef.eqUpToRegions tr tr = true
    | .selfId => by rw [SymTraitRef.eqUpToRegions.eq_def]
    | .clause _ => by rw [SymTraitRef.eqUpToRegions.eq_def]; simp
    | .parentClause b _ | .itemClause b _ _ => by
      rw [SymTraitRef.eqUpToRegions.eq_def]; simp [os_symTraitRef_eqUpToRegions_refl b]
    | .traitImpl _ _ ts _ trs => by
      have hts := os_symTyList_eqUpToRegions_refl ts
      have htrs := os_symTrList_eqUpToRegions_refl trs
      rw [SymTy.eqUpToRegions.eq_def] at hts
      rw [SymTraitRef.eqUpToRegions.eq_def] at htrs ⊢
      simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true] at htrs ⊢
      exact ⟨hts, htrs.2⟩
    | .builtinOrAuto _ as' => by
      have has := os_symAssocList_eqUpToRegions_refl as'
      rw [SymTraitRef.eqUpToRegions.eq_def] at has ⊢
      simp only [beq_self_eq_true, Bool.true_and] at has ⊢
      exact has
  termination_by tr => sizeOf tr

  theorem os_symTy_eqUpToRegions_refl :
      ∀ t : SymTy, SymTy.eqUpToRegions t t = true
    | .never => by rw [SymTy.eqUpToRegions.eq_def]
    | .scalar _ | .typeVar _ | .fnDef _ _ => by rw [SymTy.eqUpToRegions.eq_def]; simp [os_scalarTy_beq_refl]
    | .array e _ | .slice e | .box e | .ref _ e _ | .rawPtr e _ => by
      rw [SymTy.eqUpToRegions.eq_def]; simp [os_symTy_eqUpToRegions_refl e, os_refKind_beq_refl]
    | .pattern b _ => by
      rw [SymTy.eqUpToRegions.eq_def]; simp [os_symTy_eqUpToRegions_refl b]
    | .traitType tr _ => by
      rw [SymTy.eqUpToRegions.eq_def]; simp [os_symTraitRef_eqUpToRegions_refl tr]
    | .tuple es => os_symTyList_eqUpToRegions_refl es
    | .fnPtr ins out => by
      have hts := os_symTyList_eqUpToRegions_refl ins
      have hout := os_symTy_eqUpToRegions_refl out
      rw [SymTy.eqUpToRegions.eq_def] at hts ⊢
      simp only [Bool.and_eq_true]
      exact ⟨hts, hout⟩
    | .adt _ _ ts _ trs => by
      have hts := os_symTyList_eqUpToRegions_refl ts
      have htrs := os_symTrList_eqUpToRegions_refl trs
      rw [SymTy.eqUpToRegions.eq_def] at hts ⊢
      rw [SymTraitRef.eqUpToRegions.eq_def] at htrs
      simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true] at htrs ⊢
      exact ⟨hts, htrs.2⟩
  termination_by t => sizeOf t

  private theorem os_symTyList_eqUpToRegions_refl :
      ∀ ts : List SymTy, SymTy.eqUpToRegions (.tuple ts) (.tuple ts) = true
    | [] => os_tuple_nil_eq
    | t :: ts => by
      rw [os_tuple_cons_eq, os_symTy_eqUpToRegions_refl t, os_symTyList_eqUpToRegions_refl ts]
  termination_by ts => sizeOf ts

  private theorem os_symTrList_eqUpToRegions_refl :
      ∀ trs : List SymTraitRef,
        SymTraitRef.eqUpToRegions (.traitImpl 0 [] [] [] trs) (.traitImpl 0 [] [] [] trs) = true
    | [] => os_tr_nil_eq
    | r :: rs => by
      rw [os_tr_cons_eq, os_symTraitRef_eqUpToRegions_refl r, os_symTrList_eqUpToRegions_refl rs]
  termination_by trs => sizeOf trs

  private theorem os_symAssocList_eqUpToRegions_refl :
      ∀ as' : List (AssocTypeId × SymTy),
        SymTraitRef.eqUpToRegions (.builtinOrAuto 0 as') (.builtinOrAuto 0 as') = true
    | [] => os_assoc_nil_eq
    | (a, t) :: ps => by
      rw [os_assoc_cons_eq, os_symTy_eqUpToRegions_refl t, os_symAssocList_eqUpToRegions_refl ps]
  termination_by as' => sizeOf as'
end

private def os_shrBorCount (es : List AbsProjEntry) : Nat :=
  es.countP fun
    | .borrowShr _ _ | .projBorrows _ _ _ => true
    | _ => false

private theorem os_mergeCancelled_count_eq :
    ∀ {B₁ A₂ A_merged : RegionAbs} {c : List AbsProjEntry},
      MergeCancelledEntries B₁ A₂ A_merged c →
      os_shrBorCount B₁.entries + os_shrBorCount A₂.entries = os_shrBorCount A_merged.entries + c.length
  | _, _, _, _, .union _ _ _ _ _ _ => by simp [os_shrBorCount, List.countP_append]
  | _, _, _, _, .mutCancel hes₁ hes₂ _ hrest => by
    have ih := os_mergeCancelled_count_eq hrest
    dsimp only [os_shrBorCount] at ih ⊢
    rw [hes₁, hes₂, List.countP_append, List.countP_append, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [List.countP_append, List.countP_append] at ih; omega
  | _, _, _, _, .shrCancel _ hes₂ hrest => by
    have ih := os_mergeCancelled_count_eq hrest
    dsimp only [os_shrBorCount] at ih ⊢
    rw [hes₂, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil, ↓reduceIte, Nat.zero_add, List.length_cons]
    rw [List.countP_append] at ih; omega
  | _, _, _, _, .projCancel hes₁ hes₂ _ hrest => by
    have ih := os_mergeCancelled_count_eq hrest
    dsimp only [os_shrBorCount] at ih ⊢
    rw [hes₁, hes₂, List.countP_append, List.countP_append, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, List.length_cons]
    rw [List.countP_append, List.countP_append] at ih; omega

theorem os_mergeCancelled_nil_unique {B₁ A₂ A_merged : RegionAbs}
    (h0 : MergeCancelledEntries B₁ A₂ A_merged [])
    {c : List AbsProjEntry} (hc : MergeCancelledEntries B₁ A₂ A_merged c) : c = [] := by
  have h1 := os_mergeCancelled_count_eq h0
  have h2 := os_mergeCancelled_count_eq hc
  simp only [List.length_nil, Nat.add_zero] at h1
  exact List.length_eq_zero_iff.mp (by omega)

theorem os_merge_noCancel_of_mergeCancelled :
    ∀ {B₁ A₂ A_merged : RegionAbs} {c : List AbsProjEntry},
      MergeCancelledEntries B₁ A₂ A_merged c → MergeAbs B₁ A₂ A_merged
  | _, _, _, _, .union C₁ C₂ newId hne hwaits hnoErased => .union C₁ C₂ newId hne hwaits hnoErased
  | _, _, _, _, .mutCancel hes₁ hes₂ hplain hrest =>
    .mutCancel hes₁ hes₂ hplain (os_merge_noCancel_of_mergeCancelled hrest)
  | _, _, _, _, .shrCancel hloan hes₂ hrest =>
    .shrCancel hloan hes₂ (os_merge_noCancel_of_mergeCancelled hrest)
  | _, _, _, _, .projCancel hes₁ hes₂ hmatch hrest =>
    .projCancel hes₁ hes₂ hmatch (os_merge_noCancel_of_mergeCancelled hrest)

theorem os_mergeCancelled_shr_loan :
    ∀ {B₁ A₂ A_merged : RegionAbs} {c : List AbsProjEntry},
      MergeCancelledEntries B₁ A₂ A_merged c →
      ∀ ℓ ty, .borrowShr ℓ ty ∈ c → ∃ sn, .loanShr ℓ sn ∈ B₁.entries
  | _, _, _, _, .union _ _ _ _ _ _, _, _, h => by cases h
  | _, _, _, _, .mutCancel hes₁ _ _ hrest, ℓ, ty, h => by
    obtain ⟨sn, hsn⟩ := os_mergeCancelled_shr_loan hrest ℓ ty h
    exact ⟨sn, by rw [hes₁]; exact (List.mem_append.mp hsn).elim (fun a => List.mem_append_left _ (List.mem_append_left _ a)) (fun b => List.mem_append_right _ b)⟩
  | _, _, _, _, .shrCancel hloan _ hrest, ℓ, ty, h => by
    rcases List.mem_cons.mp h with he | htl
    · cases he; exact ⟨_, hloan⟩
    · exact os_mergeCancelled_shr_loan hrest ℓ ty htl
  | _, _, _, _, .projCancel hes₁ _ _ hrest, ℓ, ty, h => by
    rcases List.mem_cons.mp h with he | htl
    · cases he
    · obtain ⟨sn, hsn⟩ := os_mergeCancelled_shr_loan hrest ℓ ty htl
      exact ⟨sn, by rw [hes₁]; exact (List.mem_append.mp hsn).elim (fun a => List.mem_append_left _ (List.mem_append_left _ a)) (fun b => List.mem_append_right _ b)⟩

private theorem os_rat_flatMap_sum {α β : Type _} (xs : List α) (f : α → List β) (g : β → Rat) :
    (xs.flatMap (fun x => (f x).map g)).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with | nil => rfl | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem os_rat_sum_map_add {α : Type _} (xs : List α) (f g : α → Rat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with | nil => simp | cons x xs ih => simp [ih]; grind

private theorem os_rat_sum_map_swap {α β : Type _} (xs : List α) (ys : List β) (f : α → β → Rat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with | nil => rfl | cons y ys ih => simp [← ih]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← os_rat_sum_map_add]

private theorem os_rat_sum_map_eq_zero {α : Type _} (xs : List α) (f : α → Rat)
    (hf : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with | nil => rfl | cons x xs ih => simp [hf x (.head _), ih fun y hy => hf y (.tail _ hy)]

private theorem os_rat_sum_unique_idx {α : Type _} :
    ∀ (ks : List α) (g : α → Rat) (k₀ : α),
      ks.Nodup → k₀ ∈ ks → (∀ k ∈ ks, k ≠ k₀ → g k = 0) → (ks.map g).sum = g k₀
  | [], _, _, _, hk, _ => by cases hk
  | k :: ks, g, k₀, hnd, hk, hz => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hkk : k = k₀
    · subst hkk
      have hzs : (ks.map g).sum = 0 :=
        os_rat_sum_map_eq_zero ks g fun x hx => hz x (.tail _ hx) fun heq => hnd.1 (heq ▸ hx)
      rw [hzs, Rat.add_zero]
    · have hk' : k₀ ∈ ks := (List.mem_cons.mp hk).resolve_left (Ne.symm hkk)
      rw [hz k (.head _) hkk, Rat.zero_add]
      exact os_rat_sum_unique_idx ks g k₀ hnd.2 hk' fun y hy => hz y (.tail _ hy)

theorem os_callShrBag_mergeAbs_p2
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_abs F_abs_free F_abs' F_abs_free' : AbsId → List AbsEntryFrac}
    (bag : CallShrWandsBag T GF Eff pc S L γt)
    {A₁ A₂ B₁ A_merged : RegionAbs} {fs_m gs_m fs_c gs_c : List AbsEntryFrac}
    {cancelled : List AbsProjEntry}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (hu : Ω.AllUniqueAbs)
    (huniqShr : ∀ A ∈ Ω.abs, ∀ B ∈ Ω.abs, ∀ ℓ sn₁ sn₂,
      .loanShr ℓ sn₁ ∈ A.entries → .loanShr ℓ sn₂ ∈ B.entries → A.id = B.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hB₁_ent : B₁.entries = A₁.entries)
    (hmerge : MergeAbs B₁ A₂ A_merged)
    (hmc : MergeCancelledEntries B₁ A₂ A_merged cancelled)
    (hΩ'_eq : { (Ω.removeAbs A₁.id).removeAbs A₂.id with
        abs := ((Ω.removeAbs A₁.id).removeAbs A₂.id).abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id) }.pushAbs A_merged = Ω')
    (hloans_sub : ∀ ℓ, Ω'.containsLoan ℓ → Ω.containsLoan ℓ)
    (hF' : ∀ bid, F_abs' bid = if bid == A_merged.id then fs_m else F_abs bid)
    (hG' : ∀ bid, F_abs_free' bid = if bid == A_merged.id then gs_m else F_abs_free bid)
    (hlen_fm : A_merged.entries.length = fs_m.length) (hlen_gm : A_merged.entries.length = gs_m.length)
    (hlen_fc : cancelled.length = fs_c.length) (hlen_gc : cancelled.length = gs_c.length)
    {map₁ map₂ cmap : Nat → Option Nat}
    (hm₁ : ∀ i₁ m, map₁ i₁ = some m → i₁ < B₁.entries.length ∧ m < A_merged.entries.length ∧
      A_merged.entries[m]? = B₁.entries[i₁]? ∧ fs_m[m]? = (F_abs A₁.id)[i₁]? ∧ gs_m[m]? = (F_abs_free A₁.id)[i₁]?)
    (hm₂ : ∀ i₂ m, map₂ i₂ = some m → i₂ < A₂.entries.length ∧ m < A_merged.entries.length ∧
      A_merged.entries[m]? = A₂.entries[i₂]? ∧ fs_m[m]? = (F_abs A₂.id)[i₂]? ∧ gs_m[m]? = (F_abs_free A₂.id)[i₂]?)
    (hinj₁ : ∀ i₁ i₁' m, map₁ i₁ = some m → map₁ i₁' = some m → i₁ = i₁')
    (hinj₂ : ∀ i₂ i₂' m, map₂ i₂ = some m → map₂ i₂' = some m → i₂ = i₂')
    (hdisj : ∀ i₁ i₂ m, map₁ i₁ = some m → map₂ i₂ = some m → False)
    (hsurj : ∀ m < A_merged.entries.length, (∃ i₁, map₁ i₁ = some m) ∨ (∃ i₂, map₂ i₂ = some m))
    (hb1s : ∀ i₁ ℓ_b ty_b, B₁.entries[i₁]? = some (.borrowShr ℓ_b ty_b) → ∃ m, map₁ i₁ = some m)
    (hcmap : ∀ k < cancelled.length, ∃ j < A₂.entries.length, cmap k = some j ∧ map₂ j = none ∧
      A₂.entries[j]? = cancelled[k]? ∧ fs_c[k]? = (F_abs A₂.id)[j]? ∧ gs_c[k]? = (F_abs_free A₂.id)[j]?)
    (hcinj : ∀ k₁ k₂ j, k₁ < cancelled.length → k₂ < cancelled.length →
      cmap k₁ = some j → cmap k₂ = some j → k₁ = k₂)
    (hcsurj : ∀ j < A₂.entries.length, ∀ ℓ_b ty_b, A₂.entries[j]? = some (.borrowShr ℓ_b ty_b) →
      map₂ j = none → ∃ k < cancelled.length, cmap k = some j)
    (hf : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag) :
    let bag' := bag.mergeAbs A₁.id A₂.id A_merged.id map₁ map₂
    CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag' ∧
    (∀ ownsSnap ℓ_r,
      absEntriesShrFracSum ownsSnap id cancelled fs_c ℓ_r + bag.cancelledFracSym ℓ_r =
      absEntriesShrFracSum ownsSnap id cancelled gs_c ℓ_r + bag'.cancelledFracSym ℓ_r) ∧
    (cancelled = [] → bag'.cancelledFracSym = bag.cancelledFracSym) := by
  intro bag'
  have hA₁_mem := List.mem_of_find?_eq_some hA₁
  have hA₂_mem := List.mem_of_find?_eq_some hA₂
  have hAm_mem : A_merged ∈ Ω'.abs := by rw [← hΩ'_eq]; simp [SymState.pushAbs]
  let Ω_rem := (Ω.removeAbs A₁.id).removeAbs A₂.id
  let trP : CallParkedBorrow → CallParkedBorrow := fun p =>
    if !p.isCancelled && (p.aid == A₁.id) then
      match map₁ p.idx with | some i' => { p with aid := A_merged.id, idx := i' } | none => { p with isCancelled := true }
    else if !p.isCancelled && (p.aid == A₂.id) then
      match map₂ p.idx with | some i' => { p with aid := A_merged.id, idx := i' } | none => { p with isCancelled := true }
    else p
  let trW : CallShrRegionWand T GF Eff pc S L γt → CallShrRegionWand T GF Eff pc S L γt := fun w =>
    { w with
      ownerAid := if (w.ownerAid == A₁.id) || (w.ownerAid == A₂.id) then A_merged.id else w.ownerAid
      parkedIn := w.parkedIn.map trP
      hinTokens := by
        have hmap : (w.parkedIn.map trP).map (fun p => (p.ℓ_in, p.q_in)) =
            w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
          rw [List.map_map]; apply List.map_congr_left; intro p _
          dsimp only [Function.comp_def, trP]
          split <;> first | (cases map₁ p.idx <;> rfl) | (split <;> first | (cases map₂ p.idx <;> rfl) | rfl)
        rw [hmap]; exact w.hinTokens }
  have hbag'_wands : bag'.wands = bag.wands.map trW := rfl
  have hb1_surv_p : ∀ {w p}, w ∈ bag.wands → p ∈ w.parkedIn → p.isCancelled = false →
      p.aid = A₁.id → ∃ m, map₁ p.idx = some m := by
    intro w p hw hp hnc ha1
    obtain ⟨A, hA, hid, ty, hget⟩ := hf.1 w hw p hp hnc
    have hA_eq := hu.eq_of_findAbs? hA₁ hA (hid.trans ha1); subst A
    exact hb1s p.idx p.ℓ_in ty (hB₁_ent ▸ hget)
  have htrP_a1 : ∀ {p m'}, p.isCancelled = false → p.aid = A₁.id → map₁ p.idx = some m' →
      trP p = { p with aid := A_merged.id, idx := m' } := fun hnc ha1 hm => by
    dsimp only [trP]
    simp only [hnc, ha1, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte, hm]
  have htrP_a2_none : ∀ {p}, p.isCancelled = false → p.aid = A₂.id → map₂ p.idx = none →
      trP p = { p with isCancelled := true } := fun hnc ha2 hm => by
    dsimp only [trP]
    simp only [hnc, ha2, Bool.not_false, beq_false_of_ne hne.symm, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, hm]
  have htrP_a2_some : ∀ {p m'}, p.isCancelled = false → p.aid = A₂.id → map₂ p.idx = some m' →
      trP p = { p with aid := A_merged.id, idx := m' } := fun hnc ha2 hm => by
    dsimp only [trP]
    simp only [hnc, ha2, Bool.not_false, beq_false_of_ne hne.symm, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, hm]
  have htrP_other : ∀ {p}, p.isCancelled = false → p.aid ≠ A₁.id → p.aid ≠ A₂.id →
      trP p = p := fun hnc ha1 ha2 => by
    dsimp only [trP]
    simp only [hnc, Bool.not_false, beq_false_of_ne ha1, beq_false_of_ne ha2,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have htrP_canc : ∀ {p}, p.isCancelled = true → trP p = p := fun hct => by
    dsimp only [trP]
    simp only [hct, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hpark_active_eq :
      (∀ B ∈ Ω_rem.abs, ∀ idx, bag'.parkedActiveFracAt B.id idx = bag.parkedActiveFracAt B.id idx) ∧
      (∀ i₁ m, map₁ i₁ = some m → bag'.parkedActiveFracAt A_merged.id m = bag.parkedActiveFracAt A₁.id i₁) ∧
      (∀ i₂ m, map₂ i₂ = some m → bag'.parkedActiveFracAt A_merged.id m = bag.parkedActiveFracAt A₂.id i₂) := by
    have hpt_eq : ∀ (g₁ g₂ : CallParkedBorrow → Rat),
        (∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, g₁ (trP p) = g₂ p) →
        (bag'.wands.flatMap fun w => w.parkedIn.map g₁).sum =
          (bag.wands.flatMap fun w => w.parkedIn.map g₂).sum := fun g₁ g₂ hpt => by
      rw [hbag'_wands, os_rat_flatMap_sum, os_rat_flatMap_sum, List.map_map]
      congr 1; refine List.map_congr_left fun w hw => ?_
      dsimp only [Function.comp_def, trW]; rw [List.map_map]; congr 1
      exact List.map_congr_left fun p hp => hpt w hw p hp
    refine ⟨fun B hB idx => ?_, fun i₁ m hm1 => ?_, fun i₂ m hm2 => ?_⟩
    · have ⟨_, hB1, hB2⟩ := dagCompose_mem_removeAbs2_iff.mp hB
      have hBn : B.id ≠ A_merged.id := fun h => hfresh ⟨B, hB, h⟩
      refine hpt_eq _ _ fun w hw p hp => ?_
      cases hct : p.isCancelled with
      | true => rw [htrP_canc hct]; simp only [hct]
      | false =>
        by_cases ha1 : p.aid = A₁.id
        · obtain ⟨m', hm'⟩ := hb1_surv_p hw hp hct ha1
          rw [htrP_a1 hct ha1 hm']
          simp only [hct, ha1, Bool.not_false, beq_false_of_ne hBn.symm, beq_false_of_ne hB1.symm,
            Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · by_cases ha2 : p.aid = A₂.id
          · cases hm : map₂ p.idx with
            | none =>
              rw [htrP_a2_none hct ha2 hm]
              simp only [ha2, Bool.not_true, Bool.not_false, beq_false_of_ne hB2.symm,
                Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            | some m' =>
              rw [htrP_a2_some hct ha2 hm]
              simp only [hct, ha2, Bool.not_false, beq_false_of_ne hBn.symm, beq_false_of_ne hB2.symm,
                Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          · rw [htrP_other hct ha1 ha2]
            simp only [hct]
    · refine hpt_eq _ _ fun w hw p hp => ?_
      cases hct : p.isCancelled with
      | true => rw [htrP_canc hct]; simp only [hct, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      | false =>
        by_cases ha1 : p.aid = A₁.id
        · obtain ⟨m', hm'⟩ := hb1_surv_p hw hp hct ha1
          rw [htrP_a1 hct ha1 hm']
          by_cases heqm : m' = m
          · subst heqm; have hi := hinj₁ p.idx i₁ m' hm' hm1
            simp only [hct, ha1, hi, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          · have hne_i : p.idx ≠ i₁ := fun h => heqm (by rw [h, hm1] at hm'; cases hm'; rfl)
            simp only [hct, ha1, Bool.not_false, beq_self_eq_true, Bool.and_self,
              beq_false_of_ne heqm, beq_false_of_ne hne_i, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · by_cases ha2 : p.aid = A₂.id
          · cases hm' : map₂ p.idx with
            | none =>
              rw [htrP_a2_none hct ha2 hm']
              simp only [ha2, Bool.not_true, Bool.not_false, beq_false_of_ne hne.symm,
                Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            | some m' =>
              rw [htrP_a2_some hct ha2 hm']
              have hne_m : m' ≠ m := fun heq => hdisj i₁ p.idx m hm1 (heq ▸ hm')
              simp only [hct, ha2, Bool.not_false, beq_self_eq_true, Bool.and_self,
                beq_false_of_ne hne_m, beq_false_of_ne hne.symm, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          · obtain ⟨A₀, hA₀, hid, _⟩ := hf.1 w hw p hp hct
            have hA₀_rem : A₀ ∈ Ω_rem.abs := dagCompose_mem_removeAbs2_iff.mpr ⟨hA₀, hid ▸ ha1, hid ▸ ha2⟩
            have hne_m : p.aid ≠ A_merged.id := fun h => hfresh ⟨A₀, hA₀_rem, hid.trans h⟩
            rw [htrP_other hct ha1 ha2]
            simp only [hct, Bool.not_false, beq_false_of_ne ha1, beq_false_of_ne hne_m,
              Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · refine hpt_eq _ _ fun w hw p hp => ?_
      cases hct : p.isCancelled with
      | true => rw [htrP_canc hct]; simp only [hct, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      | false =>
        by_cases ha1 : p.aid = A₁.id
        · obtain ⟨m', hm'⟩ := hb1_surv_p hw hp hct ha1
          rw [htrP_a1 hct ha1 hm']
          have hne_m : m' ≠ m := fun heq => hdisj p.idx i₂ m (heq ▸ hm') hm2
          simp only [hct, ha1, Bool.not_false, beq_self_eq_true, Bool.and_self,
            beq_false_of_ne hne_m, beq_false_of_ne hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · by_cases ha2 : p.aid = A₂.id
          · cases hm' : map₂ p.idx with
            | none =>
              rw [htrP_a2_none hct ha2 hm']
              have hne_i : p.idx ≠ i₂ := fun h => by rw [h, hm2] at hm'; cases hm'
              simp only [ha2, Bool.not_true, Bool.not_false, beq_self_eq_true, Bool.and_self,
                beq_false_of_ne hne_i, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            | some m' =>
              rw [htrP_a2_some hct ha2 hm']
              by_cases heqm : m' = m
              · subst heqm; have hi := hinj₂ p.idx i₂ m' hm' hm2
                simp only [hct, ha2, hi, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte]
              · have hne_i : p.idx ≠ i₂ := fun h => heqm (by rw [h, hm2] at hm'; cases hm'; rfl)
                simp only [hct, ha2, Bool.not_false, beq_self_eq_true, Bool.and_self,
                  beq_false_of_ne heqm, beq_false_of_ne hne_i, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          · obtain ⟨A₀, hA₀, hid, _⟩ := hf.1 w hw p hp hct
            have hA₀_rem : A₀ ∈ Ω_rem.abs := dagCompose_mem_removeAbs2_iff.mpr ⟨hA₀, hid ▸ ha1, hid ▸ ha2⟩
            have hne_m : p.aid ≠ A_merged.id := fun h => hfresh ⟨A₀, hA₀_rem, hid.trans h⟩
            rw [htrP_other hct ha1 ha2]
            simp only [hct, Bool.not_false, beq_false_of_ne ha2, beq_false_of_ne hne_m,
              Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hcancel_none : ∀ {w p}, w ∈ bag.wands → p ∈ w.parkedIn →
      ((!p.isCancelled && (trP p).isCancelled) = true ↔ (p.isCancelled = false ∧ p.aid = A₂.id ∧ map₂ p.idx = none)) := by
    intro w p hw hp
    cases hct : p.isCancelled with
    | true => rw [htrP_canc hct]; simp
    | false =>
      by_cases ha1 : p.aid = A₁.id
      · obtain ⟨m', hm'⟩ := hb1_surv_p hw hp hct ha1
        rw [htrP_a1 hct ha1 hm']; simp [hct, ha1, hne]
      · by_cases ha2 : p.aid = A₂.id
        · cases hm : map₂ p.idx with
          | none => rw [htrP_a2_none hct ha2 hm]; simp [ha2]
          | some m' => rw [htrP_a2_some hct ha2 hm]; simp [hct]
        · rw [htrP_other hct ha1 ha2]; simp [hct, ha2]
  have htr_canc_eq : ∀ ℓ_r, bag'.cancelledFracSym ℓ_r = bag.cancelledFracSym ℓ_r +
      (bag.wands.flatMap fun w => w.parkedIn.map fun p =>
        if !p.isCancelled && (p.aid == A₂.id) && (map₂ p.idx).isNone && (p.ℓ_in == ℓ_r) then p.q_in.val else (0 : Rat)).sum := by
    intro ℓ_r
    dsimp only [CallShrWandsBag.cancelledFracSym, CallShrWandsBag.cancelledFracWs]
    rw [hbag'_wands, os_rat_flatMap_sum, os_rat_flatMap_sum, os_rat_flatMap_sum, List.map_map, ← os_rat_sum_map_add]
    congr 1; refine List.map_congr_left fun w hw => ?_
    dsimp only [Function.comp_def, trW]; rw [List.map_map, ← os_rat_sum_map_add]
    congr 1; refine List.map_congr_left fun p hp => ?_
    dsimp only [Function.comp_def]
    have hℓ_eq : (trP p).ℓ_in = p.ℓ_in := by
      dsimp only [trP]; split <;> first | (cases map₁ p.idx <;> rfl) | (split <;> first | (cases map₂ p.idx <;> rfl) | rfl)
    have hq_eq : (trP p).q_in = p.q_in := by
      dsimp only [trP]; split <;> first | (cases map₁ p.idx <;> rfl) | (split <;> first | (cases map₂ p.idx <;> rfl) | rfl)
    rw [hℓ_eq, hq_eq]
    by_cases hct : p.isCancelled = true
    · have htr_c : (trP p).isCancelled = true := by dsimp only [trP]; simp [hct]
      simp [hct, htr_c]
    · have hnc : p.isCancelled = false := Bool.eq_false_iff.mpr hct
      have hiff := hcancel_none hw hp
      by_cases ha2 : p.aid = A₂.id <;> cases hm : map₂ p.idx <;> by_cases hl : p.ℓ_in = ℓ_r
      · have htr_c : (trP p).isCancelled = true := by
          have := hiff.mpr ⟨hnc, ha2, hm⟩; simpa [hnc] using this
        simp [hnc, ha2, hl, htr_c]
      · simp [hnc, ha2, hl]
      · have htr_c : (trP p).isCancelled = false := by
          cases hc : (trP p).isCancelled
          · rfl
          · have h2 := (hiff.mp (by simp [hnc, hc])).2.2; rw [hm] at h2; cases h2
        simp [hnc, ha2, hl, htr_c]
      · simp [hnc, ha2, hl]
      · have htr_c : (trP p).isCancelled = false := by
          cases hc : (trP p).isCancelled
          · rfl
          · have h2 := (hiff.mp (by simp [hnc, hc])).2.1; exact absurd h2 ha2
        simp [hnc, ha2, hl, htr_c]
      · simp [hnc, ha2, hl]
      · have htr_c : (trP p).isCancelled = false := by
          cases hc : (trP p).isCancelled
          · rfl
          · have h2 := (hiff.mp (by simp [hnc, hc])).2.1; exact absurd h2 ha2
        simp [hnc, hl, htr_c]
      · simp [hnc, hl]
  have hf_rel : ∀ r ∈ bag'.relays, ¬ Ω'.containsLoan r.ℓ_root ∧
      optQpVal r.q_ret + bag'.cancelledFracSym r.ℓ_root = r.q_tot.val := by
    intro r hr
    obtain ⟨hno, hsum⟩ := hf.2.1.2 r hr
    have hnot_loan : ∀ w₀ ∈ bag.wands, ∀ p ∈ w₀.parkedIn, p.isCancelled = false → p.ℓ_in ≠ r.ℓ_root := fun w₀ hw₀ p hp hnc heq => by
      obtain ⟨A, hA, _, ty, hget⟩ := hf.1 w₀ hw₀ p hp hnc
      exact hno (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowShr p.ℓ_in ty, List.mem_of_getElem? hget, by simp [AbsProjEntry.containsLoan, heq]⟩⟩)))
    have hzero : (bag.wands.flatMap fun w => w.parkedIn.map fun p =>
        if !p.isCancelled && (p.aid == A₂.id) && (map₂ p.idx).isNone && (p.ℓ_in == r.ℓ_root) then p.q_in.val else (0 : Rat)).sum = 0 := by
      rw [← List.map_id (bag.wands.flatMap _)]
      refine os_rat_sum_map_eq_zero _ id fun x hx => ?_
      simp only [List.mem_flatMap, List.mem_map] at hx; rcases hx with ⟨w₀, hw₀, p, hp, rfl⟩
      cases hnc : p.isCancelled with
      | false => have hne_l := hnot_loan w₀ hw₀ p hp hnc; simp [beq_false_of_ne hne_l]
      | true => simp
    exact ⟨fun h => hno (hloans_sub _ h), by rw [htr_canc_eq, hzero, Rat.add_zero]; exact hsum⟩
  have hmem_Am_shr : ∀ ℓ_r sn, (.loanShr ℓ_r sn ∈ A₁.entries ∨ .loanShr ℓ_r sn ∈ A₂.entries) →
      .loanShr ℓ_r sn ∈ A_merged.entries := fun ℓ_r sn hor =>
    os_mergeAbs_loanShr_mem hmerge (.loanShr ℓ_r sn) (.loanShr ℓ_r sn) .hole ℓ_r sn
      (hor.imp (fun h => hB₁_ent ▸ h) id) rfl rfl
  have hwl_step : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt)),
      (∀ w ∈ ws, w ∈ bag.wands) →
      (∀ w ∈ ws, ∀ p ∈ w.parkedIn, p.isCancelled = false →
        ∃ A ∈ Ω.abs, A.id = p.aid ∧ ∃ ty, A.entries[p.idx]? = some (.borrowShr p.ℓ_in ty)) →
      CallShrWandsBag.WandListWf Ω ws bag.relays →
      CallShrWandsBag.WandListWf Ω' (ws.map trW) bag.relays := by
    intro ws; induction ws with
    | nil => intro _ _ _; trivial
    | cons w ws ih =>
      intro hsub_ws hpk hwf
      simp only [List.map_cons]
      refine ⟨hwf.1,
        (fun p hp w' hw' => by
          obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'
          exact hwf.2.1 p hp w₀ hw₀),
        (fun p hp => ⟨fun q' hq' => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
            have hℓ : (trP q).ℓ_in = q.ℓ_in := by
              dsimp only [trP]; split <;> first | (cases map₁ q.idx <;> rfl) | (split <;> first | (cases map₂ q.idx <;> rfl) | rfl)
            rw [hℓ]; exact (hwf.2.2.1 p hp).1 q hq,
          fun w' hw' q' hq' => by
            obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
            have hℓ : (trP q).ℓ_in = q.ℓ_in := by
              dsimp only [trP]; split <;> first | (cases map₁ q.idx <;> rfl) | (split <;> first | (cases map₂ q.idx <;> rfl) | rfl)
            rw [hℓ]; exact (hwf.2.2.1 p hp).2 w₀ hw₀ q hq⟩),
        (fun q' hq' hnc' => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
          have hnc : q.isCancelled = false := by
            cases hc : q.isCancelled
            · rfl
            · have : (trP q).isCancelled = true := by dsimp only [trP]; simp [hc]
              rw [this] at hnc'; cases hnc'
          have haid := hwf.2.2.2.1 q hq hnc
          by_cases ha1 : q.aid = A₁.id
          · obtain ⟨m', hm'⟩ := hb1_surv_p (hsub_ws w (.head _)) hq hnc ha1
            rw [htrP_a1 hnc ha1 hm']; dsimp only [trW]; simp [haid.symm.trans ha1]
          · by_cases ha2 : q.aid = A₂.id
            · cases hm2' : map₂ q.idx with
              | none => rw [htrP_a2_none hnc ha2 hm2'] at hnc'; cases hnc'
              | some i' => rw [htrP_a2_some hnc ha2 hm2']; dsimp only [trW]; simp [haid.symm.trans ha2]
            · have hwa1 : w.ownerAid ≠ A₁.id := haid ▸ ha1
              have hwa2 : w.ownerAid ≠ A₂.id := haid ▸ ha2
              rw [htrP_other hnc ha1 ha2]; dsimp only [trW]
              simp only [beq_false_of_ne hwa1, beq_false_of_ne hwa2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
              exact haid),
        (fun q' hq' hqc' => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
          have hℓ : (trP q).ℓ_in = q.ℓ_in := by
            dsimp only [trP]; split <;> first | (cases map₁ q.idx <;> rfl) | (split <;> first | (cases map₂ q.idx <;> rfl) | rfl)
          rw [hℓ]
          by_cases hqc : q.isCancelled = true
          · obtain ⟨hor, hw_aid⟩ := hwf.2.2.2.2.1 q hq hqc
            refine ⟨?_, fun w' hw' pr hpr hnc_pr he => ?_⟩
            · rcases hor with ⟨A₀, hA₀, hid₀, sn, hsn⟩ | ⟨r, hr, hrl⟩
              · left; by_cases h1 : A₀.id = A₁.id
                · have hEq := hu.eq_of_findAbs? hA₁ hA₀ h1; subst A₀
                  exact ⟨A_merged, hAm_mem, by simp [trW, ← hid₀], sn, hmem_Am_shr q.ℓ_in sn (Or.inl hsn)⟩
                · by_cases h2 : A₀.id = A₂.id
                  · have hEq := hu.eq_of_findAbs? hA₂ hA₀ h2; subst A₀
                    exact ⟨A_merged, hAm_mem, by simp [trW, ← hid₀], sn, hmem_Am_shr q.ℓ_in sn (Or.inr hsn)⟩
                  · have hArem : A₀ ∈ Ω_rem.abs := dagCompose_mem_removeAbs2_iff.mpr ⟨hA₀, h1, h2⟩
                    exact ⟨dagCompose_updRemAbs A₁.id A₂.id A_merged.id A₀,
                      by rw [← hΩ'_eq]; exact List.mem_append_left _ (List.mem_map_of_mem hArem),
                      by simp [trW, dagCompose_updRemAbs_id, ← hid₀, beq_false_of_ne h1, beq_false_of_ne h2],
                      sn, by simpa [dagCompose_updRemAbs_entries] using hsn⟩
              · exact Or.inr ⟨r, hr, hrl⟩
            · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'
              have := hw_aid w₀ hw₀ pr hpr hnc_pr he
              dsimp only [trW]; rw [this]
          · have hnc : q.isCancelled = false := Bool.eq_false_iff.mpr hqc
            have hq2 := (hcancel_none (hsub_ws w (.head _)) hq).mp (by simp [hnc, hqc'])
            obtain ⟨A₀, hA₀, hid₀, ty, hget⟩ := hpk w (.head _) q hq hnc
            have hA2_eq := hu.eq_of_findAbs? hA₂ hA₀ (hid₀.trans hq2.2.1); subst A₀
            have hq_lt : q.idx < A₂.entries.length := (List.getElem?_eq_some_iff.mp hget).1
            obtain ⟨k, hk, hck⟩ := hcsurj q.idx hq_lt q.ℓ_in ty hget hq2.2.2
            obtain ⟨j, _, hcj, _, he_c, _, _⟩ := hcmap k hk
            have hj : j = q.idx := by rw [hck] at hcj; cases hcj; rfl
            have hc_mem : .borrowShr q.ℓ_in ty ∈ cancelled :=
              List.mem_of_getElem? (he_c.symm.trans (hj ▸ hget))
            obtain ⟨sn, hsn⟩ := os_mergeCancelled_shr_loan hmc q.ℓ_in ty hc_mem
            have hw_aid : w.ownerAid = A₂.id := (hwf.2.2.2.1 q hq hnc).symm.trans hq2.2.1
            refine ⟨Or.inl ⟨A_merged, hAm_mem, by simp [trW, hw_aid], sn, hmem_Am_shr q.ℓ_in sn (Or.inl (hB₁_ent ▸ hsn))⟩,
              fun w' hw' pr hpr_in hnc_pr hpr => ?_⟩
            obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'
            have hwf_tail := hwf.2.2.2.2.2.2.2.2
            have hc8 : ∀ (u : CallShrRegionWand T GF Eff pc S L γt), u ∈ ws → ∀ pr₀ ∈ u.retLoans, pr₀ ∉ u.retCollected →
                (∃ B ∈ Ω.abs, B.id = u.ownerAid ∧ ∃ sn', AbsProjEntry.loanShr pr₀.1 sn' ∈ B.entries) ∨
                (∃ r ∈ bag.relays, r.ℓ_root = pr₀.1 ∧ r.q_tot = pr₀.2) := by
              suffices ∀ ws₀, CallShrWandsBag.WandListWf Ω ws₀ bag.relays →
                  ∀ u ∈ ws₀, ∀ pr₀ ∈ u.retLoans, pr₀ ∉ u.retCollected →
                    (∃ B ∈ Ω.abs, B.id = u.ownerAid ∧ ∃ sn', AbsProjEntry.loanShr pr₀.1 sn' ∈ B.entries) ∨
                    (∃ r ∈ bag.relays, r.ℓ_root = pr₀.1 ∧ r.q_tot = pr₀.2) from
                this ws hwf_tail
              intro ws₀; induction ws₀ with
              | nil => intro _ _ hu; cases hu
              | cons z zs ihz =>
                intro hwf₀ u hu pr₀ hpr₀ hnc0
                rcases List.mem_cons.mp hu with rfl | htl
                · exact hwf₀.2.2.2.2.2.2.2.1 pr₀ hpr₀ hnc0
                · exact ihz hwf₀.2.2.2.2.2.2.2.2 u htl pr₀ hpr₀ hnc0
            rcases hc8 w₀ hw₀ pr hpr_in hnc_pr with ⟨B, hB, hBid, sn', hBsn⟩ | ⟨r, hr, hrl, _⟩
            · have hid_eq := huniqShr A₁ hA₁_mem B hB q.ℓ_in sn sn' (hB₁_ent ▸ hsn) (hpr ▸ hBsn)
              dsimp only [trW]; rw [hw_aid, hBid.symm.trans hid_eq.symm]; simp
            · exfalso
              have hno_l := (hf.2.1.2 r hr).1
              exact hno_l (Or.inr (Or.inr (Or.inr ⟨A₁, hA₁_mem, List.any_eq_true.mpr
                ⟨.loanShr q.ℓ_in sn, hB₁_ent ▸ hsn, by simp [AbsProjEntry.containsLoan, hrl, hpr]⟩⟩)))),
        hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
        (fun p hp hnc => by
          rcases hwf.2.2.2.2.2.2.2.1 p hp hnc with ⟨A₀, hA₀, hid₀, sn, hsn⟩ | ⟨r, hr, hrl⟩
          · left; by_cases h1 : A₀.id = A₁.id
            · have hEq := hu.eq_of_findAbs? hA₁ hA₀ h1; subst A₀
              exact ⟨A_merged, hAm_mem, by simp [trW, ← hid₀], sn, hmem_Am_shr p.1 sn (Or.inl hsn)⟩
            · by_cases h2 : A₀.id = A₂.id
              · have hEq := hu.eq_of_findAbs? hA₂ hA₀ h2; subst A₀
                exact ⟨A_merged, hAm_mem, by simp [trW, ← hid₀], sn, hmem_Am_shr p.1 sn (Or.inr hsn)⟩
              · have hArem : A₀ ∈ Ω_rem.abs := dagCompose_mem_removeAbs2_iff.mpr ⟨hA₀, h1, h2⟩
                exact ⟨dagCompose_updRemAbs A₁.id A₂.id A_merged.id A₀,
                  by rw [← hΩ'_eq]; exact List.mem_append_left _ (List.mem_map_of_mem hArem),
                  by simp [trW, dagCompose_updRemAbs_id, ← hid₀, beq_false_of_ne h1, beq_false_of_ne h2],
                  sn, by simpa [dagCompose_updRemAbs_entries] using hsn⟩
          · exact Or.inr ⟨r, hr, hrl⟩),
        ih (fun u hu => hsub_ws u (.tail _ hu)) (fun u hu => hpk u (.tail _ hu)) hwf.2.2.2.2.2.2.2.2⟩
  have hf_coh : CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag' := by
    refine ⟨?_, ⟨hf.2.1.1, hf_rel⟩, ?_, hwl_step bag.wands (fun _ h => h) hf.1 hf.2.2.2⟩
    · intro w' hw' p' hp' hnc'
      rw [hbag'_wands] at hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
      have hnc : p.isCancelled = false := by
        cases hc : p.isCancelled
        · rfl
        · rw [htrP_canc hc, hc] at hnc'; cases hnc'
      obtain ⟨A, hA, hid, ty, hget⟩ := hf.1 w hw p hp hnc
      by_cases ha1 : p.aid = A₁.id
      · obtain ⟨m, hm⟩ := hb1_surv_p hw hp hnc ha1
        obtain ⟨_, _, he_eq, _, _⟩ := hm₁ p.idx m hm
        have hAm_e : A_merged.entries[m]? = some (.borrowShr p.ℓ_in ty) := by
          have hA_eq := hu.eq_of_findAbs? hA₁ hA (hid.trans ha1); subst A
          rw [he_eq, hB₁_ent]; exact hget
        have htr_eq := htrP_a1 hnc ha1 hm
        exact ⟨A_merged, hAm_mem, by rw [htr_eq], ty, by rw [htr_eq]; exact hAm_e⟩
      · by_cases ha2 : p.aid = A₂.id
        · cases hm : map₂ p.idx with
          | none =>
            rw [htrP_a2_none hnc ha2 hm] at hnc'; cases hnc'
          | some m =>
            obtain ⟨_, _, he_eq, _, _⟩ := hm₂ p.idx m hm
            have hAm_e : A_merged.entries[m]? = some (.borrowShr p.ℓ_in ty) := by
              have hA_eq := hu.eq_of_findAbs? hA₂ hA (hid.trans ha2); subst A
              rw [he_eq]; exact hget
            have htr_eq := htrP_a2_some hnc ha2 hm
            exact ⟨A_merged, hAm_mem, by rw [htr_eq], ty, by rw [htr_eq]; exact hAm_e⟩
        · have hA_rem : A ∈ Ω_rem.abs := dagCompose_mem_removeAbs2_iff.mpr ⟨hA, hid ▸ ha1, hid ▸ ha2⟩
          have htr_eq := htrP_other hnc ha1 ha2
          exact ⟨dagCompose_updRemAbs A₁.id A₂.id A_merged.id A,
            by rw [← hΩ'_eq]; exact List.mem_append_left _ (List.mem_map_of_mem hA_rem),
            by rw [htr_eq]; exact hid, ty, by rw [htr_eq, dagCompose_updRemAbs_entries]; exact hget⟩
    · intro A' hA'
      rw [← hΩ'_eq] at hA'; simp only [SymState.pushAbs, List.mem_append, List.mem_singleton, List.mem_map] at hA'
      rcases hA' with ⟨B, hB, rfl⟩ | hAm_eq
      · have ⟨hB0, hB1, hB2⟩ := dagCompose_mem_removeAbs2_iff.mp hB
        have hBn : B.id ≠ A_merged.id := fun h => hfresh ⟨B, hB, h⟩
        obtain ⟨hnoPark, hl1, hl2, hloop⟩ := hf.2.2.1 B hB0
        simp only [dagCompose_updRemAbs_id, dagCompose_updRemAbs_entries, hF', hG',
          beq_false_of_ne hBn, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hnoPark, hl1, hl2, fun idx e he => ?_⟩
        have h0 := hloop idx e he
        cases e with
        | borrowShr ℓ_in _ =>
          rw [hpark_active_eq.1 B hB idx]
          refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, h0.2⟩
          rw [hbag'_wands] at hw'
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
          have hnc : p.isCancelled = false := by
            cases hc : p.isCancelled
            · rfl
            · rw [htrP_canc hc, hc] at hnc'; cases hnc'
          have htr_id : p.aid = B.id ∧ p.idx = idx ∧ (trP p).ℓ_in = p.ℓ_in := by
            by_cases ha1 : p.aid = A₁.id
            · obtain ⟨m, hm⟩ := hb1_surv_p hw hp hnc ha1
              rw [htrP_a1 hnc ha1 hm] at hid'
              exact absurd hid'.symm hBn
            · by_cases ha2 : p.aid = A₂.id
              · cases hm : map₂ p.idx with
                | none => rw [htrP_a2_none hnc ha2 hm] at hnc'; cases hnc'
                | some m => rw [htrP_a2_some hnc ha2 hm] at hid'; exact absurd hid'.symm hBn
              · rw [htrP_other hnc ha1 ha2] at hid' hidx' ⊢
                exact ⟨hid', hidx', rfl⟩
          rw [htr_id.2.2]
          exact h0.1 w hw p hp hnc htr_id.1 htr_id.2.1
        | _ => exact h0
      · subst A'
        simp only [hF', hG', beq_self_eq_true, ↓reduceIte]
        have hnoPark_m : ∀ f ∈ fs_m, f ≠ .parked := fun f hf_m => by
          obtain ⟨m, hm_lt, rfl⟩ := List.mem_iff_getElem.mp hf_m
          have hm_get : fs_m[m]? = some fs_m[m] := List.getElem?_eq_getElem hm_lt
          rcases hsurj m (hlen_fm.symm ▸ hm_lt) with ⟨i₁, hi₁⟩ | ⟨i₂, hi₂⟩
          · obtain ⟨_, _, _, hf_eq, _⟩ := hm₁ i₁ m hi₁
            have hf1 : (F_abs A₁.id)[i₁]? = some fs_m[m] := hf_eq.symm.trans hm_get
            exact (hf.2.2.1 A₁ hA₁_mem).1 fs_m[m] (List.mem_of_getElem? hf1)
          · obtain ⟨_, _, _, hf_eq, _⟩ := hm₂ i₂ m hi₂
            have hf2 : (F_abs A₂.id)[i₂]? = some fs_m[m] := hf_eq.symm.trans hm_get
            exact (hf.2.2.1 A₂ hA₂_mem).1 fs_m[m] (List.mem_of_getElem? hf2)
        refine ⟨hnoPark_m, hlen_fm.symm, hlen_gm.symm, fun m e hm => ?_⟩
        have hm_lt : m < A_merged.entries.length := (List.getElem?_eq_some_iff.mp hm).1
        rcases hsurj m hm_lt with ⟨i₁, hi₁⟩ | ⟨i₂, hi₂⟩
        · obtain ⟨_, _, he_eq, hf_eq, hg_eq⟩ := hm₁ i₁ m hi₁
          have hA1_get : A₁.entries[i₁]? = some e := by rw [← hB₁_ent, ← he_eq]; exact hm
          have h0 := (hf.2.2.1 A₁ hA₁_mem).2.2.2 i₁ e hA1_get
          cases e with
          | borrowShr ℓ_in _ =>
            rw [hf_eq, hg_eq, hpark_active_eq.2.1 i₁ m hi₁]
            refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, h0.2⟩
            rw [hbag'_wands] at hw'
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
            have hnc : p.isCancelled = false := by
              cases hc : p.isCancelled
              · rfl
              · rw [htrP_canc hc, hc] at hnc'; cases hnc'
            obtain ⟨A₀, hA₀, hid₀, _⟩ := hf.1 w hw p hp hnc
            have hba : p.aid = A₁.id ∧ p.idx = i₁ ∧ (trP p).ℓ_in = p.ℓ_in := by
              by_cases ha1 : p.aid = A₁.id
              · obtain ⟨m', hm'⟩ := hb1_surv_p hw hp hnc ha1
                rw [htrP_a1 hnc ha1 hm'] at hidx' ⊢
                exact ⟨ha1, hinj₁ p.idx i₁ m (hidx' ▸ hm') hi₁, rfl⟩
              · by_cases ha2 : p.aid = A₂.id
                · cases hm' : map₂ p.idx with
                  | none => rw [htrP_a2_none hnc ha2 hm'] at hnc'; cases hnc'
                  | some m' =>
                    rw [htrP_a2_some hnc ha2 hm'] at hidx'
                    exact False.elim (hdisj i₁ p.idx m hi₁ (hidx' ▸ hm'))
                · have hA₀_rem : A₀ ∈ Ω_rem.abs := dagCompose_mem_removeAbs2_iff.mpr ⟨hA₀, hid₀ ▸ ha1, hid₀ ▸ ha2⟩
                  rw [htrP_other hnc ha1 ha2] at hid'
                  exact absurd (hid₀.trans hid') (fun h => hfresh ⟨A₀, hA₀_rem, h⟩)
            rw [hba.2.2]
            exact h0.1 w hw p hp hnc hba.1 hba.2.1
          | loanMut _ _ | borrowMut _ _ | loanShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
            rw [hf_eq, hg_eq]; exact h0
        · obtain ⟨_, _, he_eq, hf_eq, hg_eq⟩ := hm₂ i₂ m hi₂
          have hA2_get : A₂.entries[i₂]? = some e := by rw [← he_eq]; exact hm
          have h0 := (hf.2.2.1 A₂ hA₂_mem).2.2.2 i₂ e hA2_get
          cases e with
          | borrowShr ℓ_in _ =>
            rw [hf_eq, hg_eq, hpark_active_eq.2.2 i₂ m hi₂]
            refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, h0.2⟩
            rw [hbag'_wands] at hw'
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
            have hnc : p.isCancelled = false := by
              cases hc : p.isCancelled
              · rfl
              · rw [htrP_canc hc, hc] at hnc'; cases hnc'
            obtain ⟨A₀, hA₀, hid₀, _⟩ := hf.1 w hw p hp hnc
            have hba : p.aid = A₂.id ∧ p.idx = i₂ ∧ (trP p).ℓ_in = p.ℓ_in := by
              by_cases ha1 : p.aid = A₁.id
              · obtain ⟨m', hm'⟩ := hb1_surv_p hw hp hnc ha1
                rw [htrP_a1 hnc ha1 hm'] at hidx'
                exact False.elim (hdisj p.idx i₂ m (hidx' ▸ hm') hi₂)
              · by_cases ha2 : p.aid = A₂.id
                · cases hm' : map₂ p.idx with
                  | none => rw [htrP_a2_none hnc ha2 hm'] at hnc'; cases hnc'
                  | some m' =>
                    rw [htrP_a2_some hnc ha2 hm'] at hidx' ⊢
                    exact ⟨ha2, hinj₂ p.idx i₂ m (hidx' ▸ hm') hi₂, rfl⟩
                · have hA₀_rem : A₀ ∈ Ω_rem.abs := dagCompose_mem_removeAbs2_iff.mpr ⟨hA₀, hid₀ ▸ ha1, hid₀ ▸ ha2⟩
                  rw [htrP_other hnc ha1 ha2] at hid'
                  exact absurd (hid₀.trans hid') (fun h => hfresh ⟨A₀, hA₀_rem, h⟩)
            rw [hba.2.2]
            exact h0.1 w hw p hp hnc hba.1 hba.2.1
          | loanMut _ _ | borrowMut _ _ | loanShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
            rw [hf_eq, hg_eq]; exact h0
  have hsum_sym : ∀ ownsSnap ℓ_r,
      absEntriesShrFracSum ownsSnap id cancelled fs_c ℓ_r + bag.cancelledFracSym ℓ_r =
      absEntriesShrFracSum ownsSnap id cancelled gs_c ℓ_r + bag'.cancelledFracSym ℓ_r := by
    intro ownsSnap ℓ_r
    rw [htr_canc_eq ℓ_r]
    let kTerm : Nat → Rat := fun k =>
      match cancelled[k]? with
      | some (.borrowShr ℓ_in _) =>
        if ℓ_in == ℓ_r then
          match cmap k with | some j => bag.parkedActiveFracAt A₂.id j | none => 0
        else 0
      | _ => 0
    have hkTerm_diff : ∀ k < cancelled.length,
        match cancelled[k]?, fs_c[k]?, gs_c[k]? with
        | some e_k, some f_k, some g_k =>
          absEntryFracVal ownsSnap id ℓ_r e_k f_k = absEntryFracVal ownsSnap id ℓ_r e_k g_k + kTerm k
        | _, _, _ => True := by
      intro k hk
      obtain ⟨j, hj, hcj, _, he_eq, hf_eq, hg_eq⟩ := hcmap k hk
      cases hc_get : cancelled[k]? with
      | none => exact absurd (List.getElem?_eq_some_iff.mpr ⟨hk, rfl⟩) (by rw [hc_get]; simp)
      | some e_k =>
        cases hf_get : fs_c[k]? with
        | none => exact absurd (List.getElem?_eq_some_iff.mpr ⟨hlen_fc ▸ hk, rfl⟩) (by rw [hf_get]; simp)
        | some f_k =>
          cases hg_get : gs_c[k]? with
          | none => exact absurd (List.getElem?_eq_some_iff.mpr ⟨hlen_gc ▸ hk, rfl⟩) (by rw [hg_get]; simp)
          | some g_k =>
            dsimp only [kTerm]; rw [hc_get, hcj]
            have hA2_get : A₂.entries[j]? = some e_k := he_eq.trans hc_get
            have hf2_get : (F_abs A₂.id)[j]? = some f_k := hf_eq.symm.trans hf_get
            have hg2_get : (F_abs_free A₂.id)[j]? = some g_k := hg_eq.symm.trans hg_get
            have hloop := (hf.2.2.1 A₂ hA₂_mem).2.2.2 j e_k hA2_get
            cases e_k with
            | borrowShr ℓ_in ty_b =>
              rcases hloop.2 with ⟨hq0, hgf_eq⟩ | ⟨_, q_tot, hfq, ⟨hgp, hqt_eq⟩ | ⟨q_free, hgf, hqt_eq⟩⟩
              · rw [hgf_eq, hf2_get, Option.some.injEq] at hg2_get; subst hg2_get; simp [hq0]
              · rw [hf2_get, Option.some.injEq] at hfq; subst hfq
                rw [hg2_get, Option.some.injEq] at hgp; subst hgp
                dsimp only [absEntryFracVal]; by_cases hll : ℓ_in = ℓ_r <;> simp [hll, hqt_eq]
              · rw [hf2_get, Option.some.injEq] at hfq; subst hfq
                rw [hg2_get, Option.some.injEq] at hgf; subst hgf
                dsimp only [absEntryFracVal]; by_cases hll : ℓ_in = ℓ_r <;> simp [hll, hqt_eq]
            | _ =>
              rw [hloop, hf2_get, Option.some.injEq] at hg2_get; subst hg2_get; simp
    have hdiff_sum : absEntriesShrFracSum ownsSnap id cancelled fs_c ℓ_r =
        absEntriesShrFracSum ownsSnap id cancelled gs_c ℓ_r + ((List.range cancelled.length).map kTerm).sum := by
      suffices haux : ∀ (n : Nat) (cs : List AbsProjEntry) (fs gs : List AbsEntryFrac),
          cs.length = fs.length → cs.length = gs.length →
          (∀ idx < cs.length,
            match cs[idx]?, fs[idx]?, gs[idx]? with
            | some e_k, some f_k, some g_k =>
              absEntryFracVal ownsSnap id ℓ_r e_k f_k = absEntryFracVal ownsSnap id ℓ_r e_k g_k + kTerm (n + idx)
            | _, _, _ => True) →
          absEntriesShrFracSum ownsSnap id cs fs ℓ_r =
            absEntriesShrFracSum ownsSnap id cs gs ℓ_r + ((List.range cs.length).map fun i => kTerm (n + i)).sum by
        have h0 := haux 0 cancelled fs_c gs_c hlen_fc hlen_gc fun k hk => by
          simpa only [Nat.zero_add] using hkTerm_diff k hk
        simpa only [Nat.zero_add] using h0
      intro n cs; induction cs generalizing n with
      | nil => intro fs gs hf' hg' _; cases fs <;> cases gs <;> simp at hf' hg' ⊢
      | cons c cs ih =>
        intro fs gs hf' hg' hd
        cases fs with | nil => simp at hf' | cons f fs =>
        cases gs with | nil => simp at hg' | cons g gs =>
        have h0 := hd 0 (Nat.zero_lt_succ _); simp at h0
        have ih1 := ih (n + 1) fs gs (Nat.succ.inj hf') (Nat.succ.inj hg') fun idx hidx => by
          have := hd (idx + 1) (Nat.succ_lt_succ hidx)
          simpa [Nat.add_assoc, Nat.add_comm 1 idx] using this
        rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_cons, h0, ih1]
        have hrange : List.range (cs.length + 1) = 0 :: (List.range cs.length).map (· + 1) :=
          List.range_succ_eq_map
        simp only [List.length_cons, hrange, List.map_cons, List.sum_cons, Nat.add_zero, List.map_map, Function.comp_def]
        have hcongr : (List.map (fun x => kTerm (n + (x + 1))) (List.range cs.length)).sum =
            (List.map (fun i => kTerm (n + 1 + i)) (List.range cs.length)).sum := by
          congr 1; apply List.map_congr_left; intro x _; simp [Nat.add_assoc, Nat.add_comm 1 x]
        rw [hcongr]; grind
    have hk_swap : ((List.range cancelled.length).map kTerm).sum =
        (bag.wands.flatMap fun w => w.parkedIn.map fun p =>
          if !p.isCancelled && (p.aid == A₂.id) && (map₂ p.idx).isNone && (p.ℓ_in == ℓ_r) then p.q_in.val else (0 : Rat)).sum := by
      let cell : Nat → CallParkedBorrow → Rat := fun k p =>
        match cancelled[k]? with
        | some (.borrowShr ℓ_in _) =>
          if ℓ_in == ℓ_r then
            match cmap k with
            | some j => if !p.isCancelled && (p.aid == A₂.id) && (p.idx == j) then p.q_in.val else 0
            | none => 0
          else 0
        | _ => 0
      have hk_eq : ∀ k ∈ List.range cancelled.length,
          kTerm k = (bag.wands.map fun w => (w.parkedIn.map (cell k)).sum).sum := by
        intro k hk; rw [List.mem_range] at hk; dsimp only [kTerm, cell]
        cases hc_get : cancelled[k]? with
        | none => rw [os_rat_sum_map_eq_zero _ _ fun w _ => os_rat_sum_map_eq_zero _ _ fun _ _ => rfl]
        | some e_k =>
          cases e_k with
          | borrowShr ℓ_in _ =>
            by_cases hll : ℓ_in = ℓ_r
            · cases hm : cmap k with
              | none => simp [hll, os_rat_sum_map_eq_zero _ _ fun w _ => os_rat_sum_map_eq_zero _ _ fun _ _ => rfl]
              | some j =>
                simp only [hll, beq_self_eq_true, ↓reduceIte]
                unfold CallShrWandsBag.parkedActiveFracAt; rw [os_rat_flatMap_sum]
            · simp [hll, os_rat_sum_map_eq_zero _ _ fun w _ => os_rat_sum_map_eq_zero _ _ fun _ _ => rfl]
          | _ => rw [os_rat_sum_map_eq_zero _ _ fun w _ => os_rat_sum_map_eq_zero _ _ fun _ _ => rfl]
      rw [show ((List.range cancelled.length).map kTerm) = (List.range cancelled.length).map (fun k => (bag.wands.map fun w => (w.parkedIn.map (cell k)).sum).sum) from
            List.map_congr_left hk_eq]
      rw [← os_rat_sum_map_swap, os_rat_flatMap_sum]
      congr 1; refine List.map_congr_left fun w hw => ?_
      rw [os_rat_sum_map_swap]
      congr 1; refine List.map_congr_left fun p hp => ?_
      by_cases hcond : (!p.isCancelled && (p.aid == A₂.id) && (map₂ p.idx).isNone && (p.ℓ_in == ℓ_r)) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none] at hcond
        rcases hcond with ⟨⟨⟨hnc, ha2⟩, hmn⟩, rfl⟩
        obtain ⟨A, hA, hid, ty, hget⟩ := hf.1 w hw p hp hnc
        have hA_eq := hu.eq_of_findAbs? hA₂ hA (hid.trans ha2); subst A
        have hj_lt : p.idx < A₂.entries.length := (List.getElem?_eq_some_iff.mp hget).1
        obtain ⟨k₀, hk₀, hck₀⟩ := hcsurj p.idx hj_lt p.ℓ_in ty hget hmn
        have hsum_k : ((List.range cancelled.length).map fun k => cell k p).sum = cell k₀ p := by
          refine os_rat_sum_unique_idx (List.range cancelled.length) (fun k => cell k p) k₀
            List.nodup_range (List.mem_range.mpr hk₀) fun k hk hkne => ?_
          rw [List.mem_range] at hk; dsimp only [cell]
          cases hc_get : cancelled[k]? with
          | none => rfl
          | some e_k =>
            cases e_k with
            | borrowShr ℓ_in _ =>
              dsimp only
              by_cases hll : ℓ_in = p.ℓ_in
              · simp only [hll, beq_self_eq_true, ↓reduceIte]
                cases hm : cmap k with
                | none => rfl
                | some j =>
                  dsimp only
                  by_cases hj_eq : p.idx = j
                  · exfalso; exact hkne (hcinj k k₀ j hk hk₀ hm (hj_eq ▸ hck₀))
                  · simp [hj_eq]
              · simp [hll]
            | _ => rfl
        rw [hsum_k]
        obtain ⟨j₀, _, hcj₀, _, he₀, _, _⟩ := hcmap k₀ hk₀
        have hj_eq : j₀ = p.idx := by rw [hck₀] at hcj₀; cases hcj₀; rfl
        subst hj_eq
        have hc0_get : cancelled[k₀]? = some (.borrowShr p.ℓ_in ty) := he₀.symm.trans hget
        dsimp only [cell]; rw [hc0_get, hck₀]; simp [hmn, hnc, ha2]
      · have hnot : (!p.isCancelled && (p.aid == A₂.id) && (map₂ p.idx).isNone && (p.ℓ_in == ℓ_r)) = false :=
          Bool.eq_false_iff.mpr hcond
        rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine os_rat_sum_map_eq_zero _ _ fun k hk => ?_
        rw [List.mem_range] at hk
        cases hc_get : cancelled[k]? with
        | none => rfl
        | some e_k =>
          cases e_k with
          | borrowShr ℓ_in ty_c =>
            dsimp only
            by_cases hll : ℓ_in = ℓ_r
            · simp only [hll, beq_self_eq_true, ↓reduceIte]
              obtain ⟨j, hj, hcj, hm2n, he_eq, _, _⟩ := hcmap k hk
              rw [hcj]
              by_cases hcond2 : (!p.isCancelled && (p.aid == A₂.id) && (p.idx == j)) = true
              · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond2
                rcases hcond2 with ⟨⟨hnc, ha2⟩, rfl⟩
                have hA2_get : A₂.entries[p.idx]? = some (.borrowShr ℓ_in ty_c) := he_eq.trans hc_get
                have hp_eq_l := (hf.2.2.1 A₂ hA₂_mem).2.2.2 p.idx (.borrowShr ℓ_in ty_c) hA2_get |>.1 w hw p hp hnc ha2 rfl
                exfalso; apply hcond
                simp [hnc, ha2, hm2n, hp_eq_l, hll]
              · simp [Bool.eq_false_iff.mpr hcond2]
            · simp [hll]
          | _ => rfl
    rw [hdiff_sum, hk_swap]; grind
  refine ⟨hf_coh, hsum_sym, fun hc => ?_⟩
  subst hc
  funext ℓ_r
  have h := hsum_sym (fun _ => true) ℓ_r
  simp only [absEntriesShrFracSum, List.zip_nil_left, List.map_nil, List.sum_nil, Rat.zero_add] at h
  exact h.symm


end ZeroUnfoldMerge

end Aeneas.IrisWP
