/-
  Phase-2 Wave-3B Soundness of `anonToAbs` & `borToAbs` and Uniform `LUpd1` Leaf Handlers
  (`Aeneas.IrisWP.StateRelSoundToAbsBor`, Milestone `M53` Part 3/3).

  Imports `StateRelSoundToAbsBorCore` (`valToSymB`, `[P3-B159-2]`) and `StateRelSoundToAbsBorSync`
  (`InterpAbsDag_of_toAbsBackSync_ext`, `OwnValLoanFrac_toAbsF_dual`, `InterpAbsShrDagEager_pushToAbs`,
  `toAbs_wholeState_conservation_of_midStep`), synced to the canonical 20-conjunct Phase-2
  `CharonStateInterpBody` schema and Batch-159 `[P1-B159-2,3]` / Batch-145 `[P1-1]` (`CharonExtRetInv`):
  1. **Section 1 (`ToAbsFindLoanAndInjHelpers`)**:
     - `toAbs_extract_loanShr_mem_entries`, `tabs_findLoanShr?_of_hole_read`, and
       `toAbs_findLoanShr?_push_pres`.
     - `toAbs_projSlotTyCoherent_push`, `extRootLoanMapInj_of_toAbs_push`,
       `boxDerefPtrCoherence_eraseAnon_pushAbsList`, `boxDerefPtrCoherence_pushAbsList`,
       `UnsizeReadyInv_congr_loan`, and `assignToAbsFracs_replicate_none`.
  2. **Section 2 (`ToAbsPushCore`)**:
     - `ToAbsExtractedResources` + concrete Mode-A & borrow-free constructors (`[P1-G2-3]`).
     - `[P1-B159-2]`-compliant `ToAbsPushBridge`, `toAbs_peek_body_pure`, and shared 20-conjunct
       `CharonStateInterpBody_pushToAbs_core` (`Ω_mid → Ω_mid.pushAbsList As`).
  3. **Section 3 (`AnonToAbsSound`)**:
     - `AnonToAbsBridge`, `CharonStateInterp_anonToAbs_withExtPin`,
       `CharonStateInterp_anonToAbs`, and `anonToAbs_lupd1_of_ext`.
  4. **Section 4 (`BorToAbsSound`)**:
     - `BorToAbsBridge`, `BorToAbsLUpdBridge` (supporting both `.anonHole` and re-entrant
       `.localHole` via `OwnLocalSlots_lupd_live_ownValPlace_acc` +
       `DropGlueRootSlot_elim_of_backedMut`), `CharonStateInterp_borToAbs_withExtPin`,
       `CharonStateInterp_borToAbs`, and `borToAbs_lupd1_of_ext`.
  5. **Section 5 (`StateRelSoundToAbsBorCanaries`)**:
     - Silent kernel sanity canaries (`private noncomputable example`).
-/
import Proofs.Aeneas.IrisWP.StateRelSoundToAbsBorCore
import Proofs.Aeneas.IrisWP.StateRelSoundToAbsBorSync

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

/-! ## Section 1: `findLoanShr?`, `ProjSlotTyCoherent`, `ExtRootLoanMapInj`, & `BoxDerefPtrCoherence` Push Helpers -/

section ToAbsFindLoanAndInjHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tabs_hasLoans_of_extract_loanShr {ℓ : LLBC.Loan} {snap : SymVal} :
    ∀ (C : SymValCtx) (w : SymVal), C.extract? w = some (.loanShr ℓ snap) → w.hasLoans = true := by
  intro C w hex
  obtain rfl := SymValCtx.extract?_eq_some_iff.mp hex
  clear hex
  induction C with
  | hole => simp [SymValCtx.plug, SymVal.hasLoans]
  | box _ ih | borrowMut _ _ ih => simpa [SymValCtx.plug, SymVal.hasLoans] using ih
  | loanShr _ _ _ => simp [SymValCtx.plug, SymVal.hasLoans]
  | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
    simp only [SymValCtx.plug, SymVal.hasLoans, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, List.mem_append_right _ (.head _), ih⟩

mutual
  /-- Every `.loanShr ℓ snap` subterm inside `v` (`ToAbs krate opaqueAdts v As`) lands inside
      some top-level `.loanShr ℓ₀ sn₀ ∈ B.entries` of some `B ∈ As`. -/
  theorem toAbs_extract_loanShr_mem_entries {opaqueAdts : List TypeDeclId}
      {ℓ : LLBC.Loan} {snap : SymVal} :
      ∀ {v : SymVal} {As : List RegionAbs}, ToAbs krate opaqueAdts v As →
        ∀ (C : SymValCtx), C.extract? v = some (.loanShr ℓ snap) →
        ∃ B ∈ As, ∃ (ℓ₀ : LLBC.Loan) (sn₀ : SymVal) (C' : SymValCtx),
          .loanShr ℓ₀ sn₀ ∈ B.entries ∧ C'.extract? (.loanShr ℓ₀ sn₀) = some (.loanShr ℓ snap)
    | _, _, .empty hnoLB, C, hex => by
      have hnl := ((SymVal.hasNoLoansOrBorrows_iff _).mp hnoLB).1
      rw [tabs_hasLoans_of_extract_loanShr C _ hex] at hnl; cases hnl
    | _, _, .borrowFake _, C, hex => by cases C <;> simp [SymValCtx.extract?] at hex
    | _, _, .sharedBorrow _ _ _ _ _, C, hex => by cases C <;> simp [SymValCtx.extract?] at hex
    | _, _, .mutLoan _ _ _ _ _, C, hex => by cases C <;> simp [SymValCtx.extract?] at hex
    | _, _, .symB _ _ _ _ _ _ _, C, hex => by cases C <;> simp [SymValCtx.extract?] at hex
    | _, _, .box hinner, C, hex => by
      cases C with
      | box C' => exact toAbs_extract_loanShr_mem_entries hinner C' (by simpa [SymValCtx.extract?] using hex)
      | _ => simp [SymValCtx.extract?] at hex
    | _, _, .sharedLoan _ _ ℓ₀ sn₀ _ _, C, hex => ⟨_, .head _, ℓ₀, sn₀, C, .head _, hex⟩
    | .borrowMut ℓ₀ _, _, .mutBorrow _ _ _ hinner _ _ _, C, hex => by
      cases C with
      | borrowMut _ C' =>
        simp only [SymValCtx.extract?] at hex
        split at hex <;> try contradiction
        obtain ⟨B₀, hB₀, ℓ₁, sn₀, C'', hm₀, hex₀⟩ := toAbs_extract_loanShr_mem_entries hinner C' hex
        exact ⟨_, .head _, ℓ₁, sn₀, C'', .tail _ (List.mem_flatMap.mpr ⟨B₀, hB₀, hm₀⟩), hex₀⟩
      | _ => simp [SymValCtx.extract?] at hex
    | _, _, .container hfs hlist, C, hex => by
      rcases hfs with rfl | ⟨tid, vid, disc, rfl⟩ | ⟨et, rfl⟩ | ⟨et, rfl⟩
      · cases C with
        | tuple pre C' post =>
          simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at hex
          rcases hex with ⟨mid, rfl, hmid⟩
          exact toAbsList_extract_loanShr_mem_entries hlist mid (List.mem_append_right _ (.head _)) C' hmid
        | _ => simp [SymValCtx.extract?] at hex
      · cases C with
        | variant _ _ _ pre C' post =>
          simp only [SymValCtx.extract?] at hex
          split at hex <;> try contradiction
          simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at hex
          rcases hex with ⟨mid, rfl, hmid⟩
          exact toAbsList_extract_loanShr_mem_entries hlist mid (List.mem_append_right _ (.head _)) C' hmid
        | _ => simp [SymValCtx.extract?] at hex
      · cases C with
        | array _ pre C' post =>
          simp only [SymValCtx.extract?] at hex
          split at hex <;> try contradiction
          simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at hex
          rcases hex with ⟨mid, rfl, hmid⟩
          exact toAbsList_extract_loanShr_mem_entries hlist mid (List.mem_append_right _ (.head _)) C' hmid
        | _ => simp [SymValCtx.extract?] at hex
      · cases C with
        | slice _ pre C' post =>
          simp only [SymValCtx.extract?] at hex
          split at hex <;> try contradiction
          simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at hex
          rcases hex with ⟨mid, rfl, hmid⟩
          exact toAbsList_extract_loanShr_mem_entries hlist mid (List.mem_append_right _ (.head _)) C' hmid
        | _ => simp [SymValCtx.extract?] at hex

  theorem toAbsList_extract_loanShr_mem_entries {opaqueAdts : List TypeDeclId}
      {ℓ : LLBC.Loan} {snap : SymVal} :
      ∀ {fs : List SymVal} {As : List RegionAbs}, ToAbsList krate opaqueAdts fs As →
        ∀ f ∈ fs, ∀ (C : SymValCtx), C.extract? f = some (.loanShr ℓ snap) →
        ∃ B ∈ As, ∃ (ℓ₀ : LLBC.Loan) (sn₀ : SymVal) (C' : SymValCtx),
          .loanShr ℓ₀ sn₀ ∈ B.entries ∧ C'.extract? (.loanShr ℓ₀ sn₀) = some (.loanShr ℓ snap)
    | _, _, .nil, _, hf, _, _ => by cases hf
    | _, _, .cons hd tl _, f, hf, C, hex => by
      rcases List.mem_cons.mp hf with rfl | htl
      · obtain ⟨B, hB, ℓ₀, sn₀, C', hm, hex'⟩ := toAbs_extract_loanShr_mem_entries hd C hex
        exact ⟨B, List.mem_append_left _ hB, ℓ₀, sn₀, C', hm, hex'⟩
      · obtain ⟨B, hB, ℓ₀, sn₀, C', hm, hex'⟩ := toAbsList_extract_loanShr_mem_entries tl f htl C hex
        exact ⟨B, List.mem_append_right _ hB, ℓ₀, sn₀, C', hm, hex'⟩
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tabs_findLoanShrInList?_isSome :
    ∀ (pre post : List SymVal) (mid : SymVal) (ℓ : LLBC.Loan),
      (findLoanShrInVal? ℓ mid).isSome = true → (findLoanShrInList? ℓ (pre ++ mid :: post)).isSome = true
  | [], _, mid, ℓ, hm => by rw [findLoanShrInList?.eq_def]; cases h : findLoanShrInVal? ℓ mid <;> simp [h] at hm ⊢
  | x :: xs, post, mid, ℓ, hm => by
    rw [findLoanShrInList?.eq_def]; dsimp only; cases h : findLoanShrInVal? ℓ x <;> simp [h]
    have h2 := tabs_findLoanShrInList?_isSome xs post mid ℓ hm
    cases hf : findLoanShrInList? ℓ (xs ++ mid :: post) <;> simp [hf] at h2 ⊢

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tabs_findLoanShrInVal?_isSome_of_extract? :
    ∀ (C : SymValCtx) (v : SymVal) {ℓ : LLBC.Loan} {snap : SymVal},
      C.extract? v = some (.loanShr ℓ snap) → (findLoanShrInVal? ℓ v).isSome = true
  | .hole, v, _, _, h => by
    simp only [SymValCtx.extract?_hole, Option.some.injEq] at h; subst h; rw [findLoanShrInVal?.eq_def]; simp
  | .box C, v, _, _, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    rw [findLoanShrInVal?.eq_def]; simp only [Option.isSome_map]
    exact tabs_findLoanShrInVal?_isSome_of_extract? C _ h
  | .borrowMut _ C, v, _, _, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    rw [findLoanShrInVal?.eq_def]; simp only [Option.isSome_map]
    exact tabs_findLoanShrInVal?_isSome_of_extract? C _ h
  | .loanShr _ C, v, ℓ, _, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    rename_i ℓ₀ _
    split at h <;> try contradiction
    rw [findLoanShrInVal?.eq_def]; dsimp only
    cases hb : (ℓ₀ == ℓ)
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_map]
      exact tabs_findLoanShrInVal?_isSome_of_extract? C _ h
    · simp
  | .tuple pre C post, v, ℓ, _, h => by
    cases v <;> simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h <;> try contradiction
    rcases h with ⟨mid, rfl, hm⟩
    rw [findLoanShrInVal?.eq_def]; simp only [Option.isSome_map]
    exact tabs_findLoanShrInList?_isSome pre post mid ℓ (tabs_findLoanShrInVal?_isSome_of_extract? C mid hm)
  | .variant _ _ _ pre C post, v, ℓ, _, h | .array _ pre C post, v, ℓ, _, h | .slice _ pre C post, v, ℓ, _, h => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid, rfl, hm⟩
    rw [findLoanShrInVal?.eq_def]; simp only [Option.isSome_map]
    exact tabs_findLoanShrInList?_isSome pre post mid ℓ (tabs_findLoanShrInVal?_isSome_of_extract? C mid hm)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tabs_count_shrLoansInVal_extract?_pos {ℓ : LLBC.Loan} {snap : SymVal}
    (C : SymValCtx) (v : SymVal) (hex : C.extract? v = some (.loanShr ℓ snap)) :
    1 ≤ (shrLoansInVal v).count ℓ := by
  have hc : v.containsLoanShr ℓ = true := by
    obtain rfl := SymValCtx.extract?_eq_some_iff.mp hex; exact plug_containsLoanShr_true C
  exact List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr hc)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tabs_count_le_flatMap_of_mem {α : Type _} (f : α → List LLBC.Loan) {x : α} {xs : List α}
    (hm : x ∈ xs) (ℓ : LLBC.Loan) : (f x).count ℓ ≤ (xs.flatMap f).count ℓ := by
  induction xs with
  | nil => cases hm
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.count_append]
    rcases List.mem_cons.mp hm with rfl | htl
    · omega
    · have := ih htl; omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tabs_list_extract_shr_split (ℓ : LLBC.Loan)
    {p₁ p₂ q₁ q₂ : List SymVal} {a b : SymVal}
    (heq : p₁ ++ a :: q₁ = p₂ ++ b :: q₂) (hc : ((p₁ ++ a :: q₁).flatMap shrLoansInVal).count ℓ ≤ 1)
    (ha : a.containsLoanShr ℓ = true) (hb : b.containsLoanShr ℓ = true) : p₁.length = p₂.length := by
  have pa : 0 < (shrLoansInVal a).count ℓ := by rw [List.count_pos_iff, mem_shrLoansInVal_iff]; exact ha
  have pb : 0 < (shrLoansInVal b).count ℓ := by rw [List.count_pos_iff, mem_shrLoansInVal_iff]; exact hb
  rcases Nat.lt_trichotomy p₁.length p₂.length with hlt | heq' | hgt
  · obtain ⟨_, _, _, hfn⟩ := list_append_cons_eq_split heq.symm hlt; rw [heq, hfn b] at hc
    simp only [List.flatMap_append, List.flatMap_cons, List.count_append] at hc; omega
  · exact heq'
  · obtain ⟨_, _, _, hfn⟩ := list_append_cons_eq_split heq hgt; rw [hfn a] at hc
    simp only [List.flatMap_append, List.flatMap_cons, List.count_append] at hc; omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tabs_extract?_loanShr_unique {ℓ : LLBC.Loan} :
    ∀ (C₁ C₂ : SymValCtx) (w sn₁ sn₂ : SymVal),
      (shrLoansInVal w).count ℓ ≤ 1 →
      C₁.extract? w = some (.loanShr ℓ sn₁) → C₂.extract? w = some (.loanShr ℓ sn₂) → sn₁ = sn₂ := by
  intro C₁; induction C₁ with
  | hole =>
    intro C₂ w sn₁ sn₂ hcnt h1 h2; rw [SymValCtx.extract?_eq_some_iff, SymValCtx.plug_hole] at h1; subst h1
    cases C₂ with
    | hole => rw [SymValCtx.extract?_eq_some_iff, SymValCtx.plug_hole] at h2; cases h2; rfl
    | loanShr _ C₂' =>
      rw [SymValCtx.extract?_eq_some_iff] at h2; simp only [SymValCtx.plug, SymVal.loanShr.injEq] at h2
      rcases h2 with ⟨rfl, hex⟩
      have hpos := tabs_count_shrLoansInVal_extract?_pos C₂' sn₁ (SymValCtx.extract?_eq_some_iff.mpr hex)
      have hls : shrLoansInVal (.loanShr ℓ sn₁) = ℓ :: shrLoansInVal sn₁ := by simp [shrLoansInVal]
      rw [hls, List.count_cons_self] at hcnt; omega
    | _ => simp [SymValCtx.extract?] at h2
  | loanShr ℓ' C₁' ih =>
    intro C₂ w sn₁ sn₂ hcnt h1 h2; rw [SymValCtx.extract?_eq_some_iff] at h1; subst h1
    have hls : shrLoansInVal ((SymValCtx.loanShr ℓ' C₁').plug (.loanShr ℓ sn₁)) =
        ℓ' :: shrLoansInVal (C₁'.plug (.loanShr ℓ sn₁)) := by simp [SymValCtx.plug, shrLoansInVal]
    have hcnt' : (shrLoansInVal (C₁'.plug (.loanShr ℓ sn₁))).count ℓ ≤ 1 := by
      rw [hls, List.count_cons] at hcnt; split at hcnt <;> omega
    cases C₂ with
    | hole =>
      rw [SymValCtx.extract?_eq_some_iff, SymValCtx.plug_hole] at h2
      simp only [SymValCtx.plug, SymVal.loanShr.injEq] at h2; rcases h2 with ⟨rfl, _⟩
      have hpos := tabs_count_shrLoansInVal_extract?_pos C₁' _ (SymValCtx.extract?_plug C₁' (.loanShr ℓ' sn₁))
      rw [hls, List.count_cons_self] at hcnt; omega
    | loanShr _ C₂' =>
      rw [SymValCtx.extract?_eq_some_iff] at h2; simp only [SymValCtx.plug, SymVal.loanShr.injEq] at h2
      exact ih C₂' (C₁'.plug (.loanShr ℓ sn₁)) sn₁ sn₂ hcnt' (SymValCtx.extract?_plug _ _) (SymValCtx.extract?_eq_some_iff.mpr h2.2)
    | _ => simp [SymValCtx.extract?, SymValCtx.plug] at h2
  | box C₁' ih =>
    intro C₂ w sn₁ sn₂ hcnt h1 h2; rw [SymValCtx.extract?_eq_some_iff] at h1; subst h1
    cases C₂ with
    | box C₂' =>
      rw [SymValCtx.extract?_eq_some_iff] at h2; simp only [SymValCtx.plug, SymVal.box.injEq] at h2
      exact ih C₂' _ sn₁ sn₂ (by simpa [SymValCtx.plug, shrLoansInVal, collectInVal] using hcnt)
        (SymValCtx.extract?_plug _ _) (SymValCtx.extract?_eq_some_iff.mpr h2)
    | _ => simp [SymValCtx.extract?, SymValCtx.plug] at h2
  | borrowMut _ C₁' ih =>
    intro C₂ w sn₁ sn₂ hcnt h1 h2; rw [SymValCtx.extract?_eq_some_iff] at h1; subst h1
    cases C₂ with
    | borrowMut _ C₂' =>
      rw [SymValCtx.extract?_eq_some_iff] at h2; simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at h2
      exact ih C₂' _ sn₁ sn₂ (by simpa [SymValCtx.plug, shrLoansInVal, collectInVal] using hcnt)
        (SymValCtx.extract?_plug _ _) (SymValCtx.extract?_eq_some_iff.mpr h2.2)
    | _ => simp [SymValCtx.extract?, SymValCtx.plug] at h2
  | tuple pre₁ C₁' post₁ ih | variant _ _ _ pre₁ C₁' post₁ ih
  | array _ pre₁ C₁' post₁ ih | slice _ pre₁ C₁' post₁ ih =>
    intro C₂ w sn₁ sn₂ hcnt h1 h2; rw [SymValCtx.extract?_eq_some_iff] at h1; subst h1
    have hcntL : ((pre₁ ++ C₁'.plug (.loanShr ℓ sn₁) :: post₁).flatMap shrLoansInVal).count ℓ ≤ 1 := by
      simpa only [SymValCtx.plug, shrLoansInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice] using hcnt
    have stepL : ∀ (pre₂ : List SymVal) (C₂' : SymValCtx) (post₂ : List SymVal),
        pre₁ ++ C₁'.plug (.loanShr ℓ sn₁) :: post₁ = pre₂ ++ C₂'.plug (.loanShr ℓ sn₂) :: post₂ → sn₁ = sn₂ :=
      fun pre₂ C₂' post₂ h2' => by
        have hlen := tabs_list_extract_shr_split ℓ h2' hcntL (plug_containsLoanShr_true C₁') (plug_containsLoanShr_true C₂')
        exact ih C₂' (C₁'.plug (.loanShr ℓ sn₁)) sn₁ sn₂
          (by simp only [List.flatMap_append, List.flatMap_cons, List.count_append] at hcntL; omega)
          (SymValCtx.extract?_plug _ _) (SymValCtx.extract?_eq_some_iff.mpr (List.cons.inj (List.append_inj h2' hlen).2).1)
    cases C₂ <;> rw [SymValCtx.extract?_eq_some_iff] at h2 <;> simp only [SymValCtx.plug] at h2 <;> try cases h2
    all_goals
      first
      | exact stepL _ _ _ (SymVal.tuple.inj h2)
      | exact stepL _ _ _ (SymVal.variant.inj h2).2.2.2
      | exact stepL _ _ _ (SymVal.array.inj h2).2
      | exact stepL _ _ _ (SymVal.slice.inj h2).2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tabs_uniqueLoanShr_readTarget {Ω : SymState} {ℓ : LLBC.Loan}
    (huniq : Ω.UniqueLoanDefs) {t₁ t₂ : SymReadTarget} {snap₁ snap₂ : SymVal}
    (ht₁ : t₁.isHoleTarget = true) (ht₂ : t₂.isHoleTarget = true)
    (hr₁ : t₁.read? Ω = some (.loanShr ℓ snap₁)) (hr₂ : t₂.read? Ω = some (.loanShr ℓ snap₂)) :
    snap₁ = snap₂ := by
  have hat := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp huniq ℓ
  rw [SymState.AtMostOneLoanDef, SymState.count_allLoanDefs_eq] at hat
  have habs_val : ∀ (e : AbsProjEntry) (v : SymVal), e.val? = some v →
      (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := by
    intro e v hv; cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv
    · simp [shrLoansInAbsEntry]
    · simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal_loanShr]
  have habs_idx : ∀ (es : List AbsProjEntry) (idx : Nat) (e : AbsProjEntry), es[idx]? = some e →
      (shrLoansInAbsEntry e).count ℓ ≤ (es.flatMap shrLoansInAbsEntry).count ℓ := by
    intro es idx e he; exact Nat.le_of_eq_of_le rfl (tabs_count_le_flatMap_of_mem shrLoansInAbsEntry (List.mem_of_getElem? he) ℓ)
  have habs_pos : ∀ {aid idx C snap}, (SymReadTarget.absHole aid idx C).read? Ω = some (.loanShr ℓ snap) →
      ∃ A e w, Ω.findAbs? aid = some A ∧ A.entries[idx]? = some e ∧ e.val? = some w ∧
        C.extract? w = some (.loanShr ℓ snap) ∧ 1 ≤ (shrLoansInAbs A).count ℓ ∧
        1 ≤ (Ω.abs.flatMap shrLoansInAbs).count ℓ := fun {aid idx C snap} hr => by
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid with
    | none => simp [hfa] at hr
    | some A =>
      cases he : A.entries[idx]? with
      | none => simp [hfa, he] at hr
      | some e =>
        simp only [hfa, he, Option.bind_eq_some_iff] at hr; rcases hr with ⟨w, hw, hex⟩
        have hA_pos : 1 ≤ (shrLoansInAbs A).count ℓ :=
          Nat.le_trans (Nat.le_trans (tabs_count_shrLoansInVal_extract?_pos C w hex) (habs_val e w hw)) (habs_idx A.entries idx e he)
        exact ⟨A, e, w, hfa, he, hw, hex, hA_pos, Nat.le_trans hA_pos (tabs_count_le_flatMap_of_mem shrLoansInAbs (List.mem_of_find?_eq_some hfa) ℓ)⟩
  have hsym_pos : ∀ {sh : SymHole} {snap : SymVal}, sh.read? Ω = some (.loanShr ℓ snap) →
      1 ≤ (Ω.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ +
        (Ω.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ := fun {sh snap} hr => by
    cases sh with
    | localHole x C =>
      simp only [SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp [hx] at hr
      rename_i sl; cases sl <;> simp at hr; rename_i v
      have hp := tabs_count_shrLoansInVal_extract?_pos C v hr
      have hle := tabs_count_le_flatMap_of_mem (fun p : LocalId × LocalSlot => p.2.shrLoans)
        ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx) ℓ
      have hsl : (LocalSlot.live v).shrLoans = shrLoansInVal v := rfl
      dsimp only at hle; rw [hsl] at hle; omega
    | anonHole u C =>
      simp only [SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp [hu] at hr; rename_i v
      have hp := tabs_count_shrLoansInVal_extract?_pos C v hr
      have hle := tabs_count_le_flatMap_of_mem (fun p : LLBC.Unnamed × SymVal => shrLoansInVal p.2)
        ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu) ℓ
      dsimp only at hle; omega
  cases t₁ with
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₁
  | symHole sh₁ =>
    cases t₂ with
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₂
    | symHole sh₂ => exact findLoanShr?_unique_of_uniqueLoanDefs huniq hr₁ hr₂
    | absHole _ _ _ =>
      have h1 := hsym_pos hr₁; obtain ⟨_, _, _, _, _, _, _, _, h2⟩ := habs_pos hr₂; omega
  | absHole aid₁ idx₁ C₁ =>
    cases t₂ with
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₂
    | symHole sh₂ =>
      obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := habs_pos hr₁; have h2 := hsym_pos hr₂; omega
    | absHole aid₂ idx₂ C₂ =>
      obtain ⟨A₁, e₁, w₁, hfa₁, he₁, hw₁, hex₁, hp₁, _⟩ := habs_pos hr₁
      obtain ⟨A₂, e₂, w₂, hfa₂, he₂, hw₂, hex₂, hp₂, _⟩ := habs_pos hr₂
      by_cases haid : aid₁ = aid₂
      · subst haid; rw [hfa₁] at hfa₂; injection hfa₂ with hA; subst hA
        have hc_A : (A₁.entries.flatMap shrLoansInAbsEntry).count ℓ ≤ 1 := by
          have := tabs_count_le_flatMap_of_mem shrLoansInAbs (List.mem_of_find?_eq_some hfa₁) ℓ
          dsimp only [shrLoansInAbs] at this; omega
        by_cases hidx : idx₁ = idx₂
        · subst hidx; rw [he₁] at he₂; injection he₂ with heq; subst heq
          rw [hw₁] at hw₂; injection hw₂ with hweq; subst hweq
          exact tabs_extract?_loanShr_unique C₁ C₂ w₁ snap₁ snap₂
            (Nat.le_trans (Nat.le_trans (habs_val e₁ w₁ hw₁) (habs_idx A₁.entries idx₁ e₁ he₁)) hc_A) hex₁ hex₂
        · have aux : ∀ (es : List AbsProjEntry) (i j : Nat) (x y : AbsProjEntry), i < j →
              es[i]? = some x → es[j]? = some y →
              (shrLoansInAbsEntry x).count ℓ + (shrLoansInAbsEntry y).count ℓ ≤ (es.flatMap shrLoansInAbsEntry).count ℓ := by
            intro es i j x y hlt hxi hxj; induction es generalizing i j with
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
          have he1_p := Nat.le_trans (tabs_count_shrLoansInVal_extract?_pos C₁ w₁ hex₁) (habs_val e₁ w₁ hw₁)
          have he2_p := Nat.le_trans (tabs_count_shrLoansInVal_extract?_pos C₂ w₂ hex₂) (habs_val e₂ w₂ hw₂)
          by_cases hlt : idx₁ < idx₂
          · have := aux A₁.entries idx₁ idx₂ e₁ e₂ hlt he₁ he₂; omega
          · have := aux A₁.entries idx₂ idx₁ e₂ e₁ (by omega) he₂ he₁; omega
      · obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa₁)
        have hmem₂ := List.mem_of_find?_eq_some hfa₂
        have hid₁ : (A₁.id == aid₁) = true := (List.find?_eq_some_iff_append.mp hfa₁).1
        have hid₂ : (A₂.id == aid₂) = true := (List.find?_eq_some_iff_append.mp hfa₂).1
        have hneA : A₁ ≠ A₂ := fun heq => by subst heq; simp only [beq_iff_eq] at hid₁ hid₂; exact haid (hid₁.symm.trans hid₂)
        rw [hsp, List.mem_append, List.mem_cons] at hmem₂
        rcases hmem₂ with hp | heq | hq
        · obtain ⟨c, d, rfl⟩ := List.append_of_mem hp
          rw [hsp] at hat; simp only [List.flatMap_append, List.flatMap_cons, List.count_append] at hat; omega
        · exact absurd heq.symm hneA
        · obtain ⟨c, d, rfl⟩ := List.append_of_mem hq
          rw [hsp] at hat; simp only [List.flatMap_append, List.flatMap_cons, List.count_append] at hat; omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Any `SymReadTarget` (`isHoleTarget = true`) reading `.loanShr ℓ snap` in a `PartialStateWF`
    state `Ω` is found with identical snapshot `snap` by `findLoanShr? Ω ℓ`. -/
theorem tabs_findLoanShr?_of_hole_read {Ω : SymState}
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
              obtain ⟨C', hC'⟩ := Option.isSome_iff_exists.mp (tabs_findLoanShrInVal?_isSome_of_extract? C v' hread₀)
              have hf := List.findSome?_eq_none_iff.mp heq₁ (x, .live v') ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v')).mp hx)
              simp [hx, hC'] at hf
            | anonHole u C =>
              simp only [SymReadTarget.read?, SymHole.read?] at hread₀
              cases hu : Ω.getAnon? u <;> simp only [hu] at hread₀ <;> try contradiction
              rename_i v'
              obtain ⟨C', hC'⟩ := Option.isSome_iff_exists.mp (tabs_findLoanShrInVal?_isSome_of_extract? C v' hread₀)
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
                have his := tabs_findLoanShrInVal?_isSome_of_extract? C v hex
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
  · exact ⟨t_res, hfind, ht_res, (tabs_uniqueLoanShr_readTarget hwf.uniqueLoanDefs ht_res ht₀ hread' hread₀) ▸ hread'⟩
  · subst heq; simp [SymReadTarget.isHoleTarget] at ht_res

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Unified `findLoanShr?` preservation across `Ω → Ω_mid.pushAbsList As` when `.loanShr` roots
    inside `v` migrate into `As` (`ToAbs krate opaqueAdts v As`). -/
theorem toAbs_findLoanShr?_push_pres {opaqueAdts : List TypeDeclId}
    {Ω Ω_mid : SymState} {v : SymVal} {As : List RegionAbs}
    (hwf' : PartialStateWF krate (Ω_mid.pushAbsList As))
    (habs_mid : Ω_mid.abs = Ω.abs)
    (hto : ToAbs krate opaqueAdts v As)
    (hsymHole_split : ∀ ℓ sn (h₀ : SymHole), h₀.read? Ω = some (.loanShr ℓ sn) →
      (∃ h₁ : SymHole, h₁.read? Ω_mid = some (.loanShr ℓ sn)) ∨
      ∃ C_v : SymValCtx, C_v.extract? v = some (.loanShr ℓ sn)) :
    ∀ ℓ sn t_loan, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω = some (.loanShr ℓ sn) →
      ∃ t_loan', findLoanShr? (Ω_mid.pushAbsList As) ℓ = some t_loan' ∧
        t_loan'.isHoleTarget = true ∧
        t_loan'.read? (Ω_mid.pushAbsList As) = some (.loanShr ℓ sn) := by
  let Ω' := Ω_mid.pushAbsList As
  have hnd_abs' : (Ω'.abs.map RegionAbs.id).Nodup := hwf'.allUniqueAbs
  intro ℓ sn t_loan _ ht hrd
  cases t_loan with
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hrd
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hrd <;> try contradiction
    rename_i A
    have hid : A.id = aid := by simpa [beq_iff_eq] using (List.find?_eq_some_iff_append.mp hfa).1
    have hA_in' : A ∈ Ω'.abs := by
      simp [Ω', SymState.pushAbsList, habs_mid, List.mem_of_find?_eq_some hfa]
    have hfa' : Ω'.findAbs? aid = some A := by
      rw [← hid]; exact list_find?_eq_some_of_nodup RegionAbs.id hnd_abs' hA_in'
    have hrd' : (SymReadTarget.absHole aid idx C).read? Ω' = some (.loanShr ℓ sn) := by
      simpa [SymReadTarget.read?, hfa'] using hrd
    exact tabs_findLoanShr?_of_hole_read hwf' rfl hrd'
  | symHole h₀ =>
    rcases hsymHole_split ℓ sn h₀ hrd with ⟨h₁, hh₁⟩ | ⟨C_v, hCv⟩
    · have hh₁' : (SymReadTarget.symHole h₁).read? Ω' = some (.loanShr ℓ sn) := by
        cases h₁ <;> exact hh₁
      exact tabs_findLoanShr?_of_hole_read hwf' rfl hh₁'
    · obtain ⟨B, hB, ℓ₀, sn₀, C', hmB, hex'⟩ := toAbs_extract_loanShr_mem_entries hto C_v hCv
      have hB_in' : B ∈ Ω'.abs := by simp [Ω', SymState.pushAbsList, hB]
      have hfaB : Ω'.findAbs? B.id = some B :=
        list_find?_eq_some_of_nodup RegionAbs.id hnd_abs' hB_in'
      obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmB
      have hget : B.entries[pre.length]? = some (.loanShr ℓ₀ sn₀) := by
        rw [hsp, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      have hrd' : (SymReadTarget.absHole B.id pre.length C').read? Ω' = some (.loanShr ℓ sn) := by
        simp [SymReadTarget.read?, hfaB, hget, AbsProjEntry.val?, hex']
      exact tabs_findLoanShr?_of_hole_read hwf' rfl hrd'

mutual
  /-- Every `.symB σ τ` or `.projBorrows σ τ [r]` introduced by `ToAbs` came from a
      `SymValContainsSymBTy σ τ v` occurrence inside `v`. -/
  theorem toAbs_symBTy_mem_imp {opaqueAdts : List TypeDeclId} {σ : SymId} {τ : SymTy} :
      ∀ {v : SymVal} {As : List RegionAbs}, ToAbs krate opaqueAdts v As →
        ∀ B ∈ As, ∀ e ∈ B.entries,
        ((∃ r, e = .projBorrows σ τ [r] ∧ r ∈ τ.projRegions) ∨
         (∃ ℓ w, (e = .borrowMut ℓ w ∨ e = .loanShr ℓ w) ∧ SymValContainsSymBTy σ τ w)) →
        SymValContainsSymBTy σ τ v
    | _, _, .empty _, _, hB, _, _, _ | _, _, .borrowFake _, _, hB, _, _, _ => by cases hB
    | _, _, .box hinner, B, hB, e, he, h => .box (toAbs_symBTy_mem_imp hinner B hB e he h)
    | _, _, .sharedBorrow _ _ _ _ _, B, hB, e, he, h
    | _, _, .mutLoan _ _ _ _ _, B, hB, e, he, h => by
      simp only [List.mem_singleton] at hB; subst hB
      simp only [List.mem_singleton] at he; subst he
      rcases h with ⟨_, h0, _⟩ | ⟨_, _, h0 | h0, _⟩ <;> cases h0
    | _, _, .sharedLoan _ _ _ _ _ _, B, hB, e, he, h => by
      simp only [List.mem_singleton] at hB; subst hB
      simp only [List.mem_singleton] at he; subst he
      rcases h with ⟨_, h0, _⟩ | ⟨_, _, h0 | h0, hw⟩
      · cases h0
      · cases h0
      · cases h0; exact .loanShr hw
    | _, _, .symB _ _ _ _ _ _ _, B, hB, e, he, h => by
      simp only [List.mem_singleton] at hB; subst hB
      rw [List.mem_map] at he; rcases he with ⟨r₀, _, rfl⟩
      rcases h with ⟨_, h0, _⟩ | ⟨_, _, h0 | h0, _⟩
      · cases h0; exact .symB
      · cases h0
      · cases h0
    | _, _, .mutBorrow _ _ _ hinner _ _ _, B, hB, e, he, h => by
      simp only [List.mem_singleton] at hB; subst hB
      rcases List.mem_cons.mp he with rfl | htl
      · rcases h with ⟨_, h0, _⟩ | ⟨_, _, h0 | h0, hw⟩
        · cases h0
        · cases h0; cases hw
        · cases h0
      · obtain ⟨B₀, hB₀, hm₀⟩ := List.mem_flatMap.mp htl
        exact .borrowMut (toAbs_symBTy_mem_imp hinner B₀ hB₀ e hm₀ h)
    | _, _, .container hfs hlist, B, hB, e, he, h => by
      obtain ⟨f, hf, hsf⟩ := toAbsList_symBTy_mem_imp hlist B hB e he h
      rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact .tuple hf hsf
      · exact .variant hf hsf
      · exact .array hf hsf
      · exact .slice hf hsf

  theorem toAbsList_symBTy_mem_imp {opaqueAdts : List TypeDeclId} {σ : SymId} {τ : SymTy} :
      ∀ {fs : List SymVal} {As : List RegionAbs}, ToAbsList krate opaqueAdts fs As →
        ∀ B ∈ As, ∀ e ∈ B.entries,
        ((∃ r, e = .projBorrows σ τ [r] ∧ r ∈ τ.projRegions) ∨
         (∃ ℓ w, (e = .borrowMut ℓ w ∨ e = .loanShr ℓ w) ∧ SymValContainsSymBTy σ τ w)) →
        ∃ f ∈ fs, SymValContainsSymBTy σ τ f
    | _, _, .nil, _, hB, _, _, _ => by cases hB
    | _, _, .cons hd tl _, B, hB, e, he, h => by
      rcases List.mem_append.mp hB with h1 | h2
      · exact ⟨_, .head _, toAbs_symBTy_mem_imp hd B h1 e he h⟩
      · obtain ⟨f, hf, hsf⟩ := toAbsList_symBTy_mem_imp tl B h2 e he h
        exact ⟨f, .tail _ hf, hsf⟩
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tabs_hasSymBTy_of_containsEnvSymBTy {Ω : SymState} {s : SymId} {τ : SymTy}
    (h : SymStateContainsEnvSymBTy Ω s τ) : SymStateHasSymBTy Ω s τ := by
  rcases h with h1 | h2 | ⟨B, hB, ⟨ℓ, w, hm, hw⟩ | ⟨ℓ, w, hm, hw⟩⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨B, hB, _, hm, Or.inl ⟨ℓ, w, rfl, hw⟩⟩)
  · exact Or.inr (Or.inr ⟨B, hB, _, hm, Or.inr ⟨ℓ, w, rfl, hw⟩⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- `ProjSlotTyCoherent` preservation across `Ω → Ω_mid.pushAbsList As` for `ToAbs`. -/
theorem toAbs_projSlotTyCoherent_push {opaqueAdts : List TypeDeclId}
    {Ω Ω_mid : SymState} {v : SymVal} {As : List RegionAbs}
    (hcoh_d : ProjSlotTyCoherent Ω) (habs_mid : Ω_mid.abs = Ω.abs)
    (hto : ToAbs krate opaqueAdts v As)
    (hv_in_Ω : ∀ σ τ, SymValContainsSymBTy σ τ v → SymStateContainsEnvSymBTy Ω σ τ)
    (hmid_sub : ∀ σ τ,
      ((∃ x w, Ω_mid.getLocal? x = some (.live w) ∧ SymValContainsSymBTy σ τ w) ∨
       (∃ u w, Ω_mid.getAnon? u = some w ∧ SymValContainsSymBTy σ τ w)) →
      SymStateContainsEnvSymBTy Ω σ τ) :
    ProjSlotTyCoherent (Ω_mid.pushAbsList As) := by
  have hsub_proj : ∀ {s r τ}, SymStateProjTyAt (Ω_mid.pushAbsList As) s r τ → SymStateProjTyAt Ω s r τ := by
    intro s r τ hp
    rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hreg⟩
    · simp only [SymState.pushAbsList, habs_mid, List.mem_append] at hB
      rcases hB with hB₀ | hBA
      · exact Or.inl ⟨B, hB₀, e, he, hm⟩
      · have hm_pub : toAbsProjEntryMentionsProj s r τ e := by cases e <;> exact hm
        obtain ⟨r', hr_in, rfl⟩ := (toAbs_noProjLoans_or_symProj.1 hto) B hBA e he hm_pub
        have hrr : r = r' := by
          have hm' : s = s ∧ r ∈ [r'] ∧ τ = τ := hm_pub
          simpa using hm'.2.1
        subst hrr
        have hcr : τ.containsRegion r = true :=
          (SymTy.containsRegion_iff_mem_allRegions r τ).mpr (List.mem_filter.mp (List.mem_eraseDups.mp hr_in)).1
        exact Or.inr ⟨tabs_hasSymBTy_of_containsEnvSymBTy (hv_in_Ω s τ (toAbs_symBTy_mem_imp hto B hBA _ he (Or.inl ⟨r, rfl, hr_in⟩))), hcr⟩
    · rcases hb with ⟨x, w, hx, hw⟩ | ⟨u, w, hu, hw⟩ | ⟨B, hB, e, he, hBe⟩
      · exact Or.inr ⟨tabs_hasSymBTy_of_containsEnvSymBTy (hmid_sub s τ (Or.inl ⟨x, w, hx, hw⟩)), hreg⟩
      · exact Or.inr ⟨tabs_hasSymBTy_of_containsEnvSymBTy (hmid_sub s τ (Or.inr ⟨u, w, hu, hw⟩)), hreg⟩
      · simp only [SymState.pushAbsList, habs_mid, List.mem_append] at hB
        rcases hB with hB₀ | hBA
        · exact Or.inr ⟨Or.inr (Or.inr ⟨B, hB₀, e, he, hBe⟩), hreg⟩
        · rcases hBe with ⟨ℓ', w', rfl, hw⟩ | ⟨ℓ', w', rfl, hw⟩
          · exact Or.inr ⟨tabs_hasSymBTy_of_containsEnvSymBTy (hv_in_Ω s τ (toAbs_symBTy_mem_imp hto B hBA _ he (Or.inr ⟨ℓ', w', Or.inl rfl, hw⟩))), hreg⟩
          · exact Or.inr ⟨tabs_hasSymBTy_of_containsEnvSymBTy (hv_in_Ω s τ (toAbs_symBTy_mem_imp hto B hBA _ he (Or.inr ⟨ℓ', w', Or.inr rfl, hw⟩))), hreg⟩
  intro s r τ₁ τ₂ hp₁ hp₂ heq
  exact hcoh_d s r τ₁ τ₂ (hsub_proj hp₁) (hsub_proj hp₂) heq

/-- `ExtRootLoanMapInj` preservation across `Ω → Ω_mid.pushAbsList As` when `.loanShr` roots inside
    `v` migrate from `SymHole`s of `Ω` into `As` (`ToAbs krate opaqueAdts v As`). -/
theorem extRootLoanMapInj_of_toAbs_push {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Ω Ω_mid : SymState} {v : SymVal} {As : List RegionAbs}
    (hinj : ExtRootLoanMapInj ext Ω sglob L)
    (habs_mid : Ω_mid.abs = Ω.abs) (hstat_mid : Ω_mid.staticLoans = Ω.staticLoans)
    (hto : ToAbs krate opaqueAdts v As)
    (hhosted_shr_rev : ∀ ℓ, SymHoleHostedLoanShr (Ω_mid.pushAbsList As) ℓ →
      SymHoleHostedLoanShr Ω ℓ ∧ v.containsLoanShr ℓ = false)
    (hhosted_mut_rev : ∀ ℓ, SymHoleHostedLoanMut (Ω_mid.pushAbsList As) ℓ → SymHoleHostedLoanMut Ω ℓ)
    (hext_mut_rev : ∀ ℓ, ExtMutInState ext (Ω_mid.pushAbsList As) ℓ → ExtMutInState ext Ω ℓ)
    (hshr_in_v : ∀ ℓ, v.containsLoanShr ℓ = true → SymHoleHostedLoanShr Ω ℓ) :
    ExtRootLoanMapInj ext (Ω_mid.pushAbsList As) sglob L := by
  let Ω' := Ω_mid.pushAbsList As
  have hsubNonStat : ∀ ℓ,
      (SymHoleHostedLoanShr Ω' ℓ ∨ SymHoleHostedLoanMut Ω' ℓ ∨ ExtMutInState ext Ω' ℓ) →
      (SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState ext Ω ℓ) := fun ℓ h =>
    h.imp (fun hs => (hhosted_shr_rev ℓ hs).1) (Or.imp (hhosted_mut_rev ℓ) (hext_mut_rev ℓ))
  have hsubRoot : ∀ ℓ, IsExtPhysicalRootLoan ext Ω' sglob ℓ → IsExtPhysicalRootLoan ext Ω sglob ℓ := by
    intro ℓ hr
    rcases hr with h1 | ⟨eg, heg, rfl, hst⟩ | h3 | h4
    · exact Or.inl (hhosted_shr_rev ℓ h1).1
    · exact Or.inr (Or.inl ⟨eg, heg, rfl, by simpa [Ω', SymState.pushAbsList, SymState.getStaticLoan?, hstat_mid] using hst⟩)
    · exact Or.inr (Or.inr (Or.inl (hhosted_mut_rev ℓ h3)))
    · exact Or.inr (Or.inr (Or.inr (hext_mut_rev ℓ h4)))
  refine
    { staticId := fun e he ty hst =>
        hinj.staticId e he ty (by simpa [Ω', SymState.pushAbsList, SymState.getStaticLoan?, hstat_mid] using hst)
      rootInj := fun ℓ₁ ℓ₂ h1 h2 hL => hinj.rootInj ℓ₁ ℓ₂ (hsubRoot ℓ₁ h1) (hsubRoot ℓ₂ h2) hL
      nonStaticDisj := fun ℓ hns => hinj.nonStaticDisj ℓ (hsubNonStat ℓ hns)
      symAbsPhysDisj := fun ℓ₁ ℓ₂ hsh₁ hab₂ => ?_ }
  obtain ⟨hsh₁_Ω, hnv₁⟩ := hhosted_shr_rev ℓ₁ hsh₁
  rcases hab₂ with ⟨B, hB, sn, hsn⟩
  simp only [Ω', SymState.pushAbsList, habs_mid, List.mem_append] at hB
  rcases hB with hB₀ | hBA
  · exact hinj.symAbsPhysDisj ℓ₁ ℓ₂ hsh₁_Ω ⟨B, hB₀, sn, hsn⟩
  · have hcv₂ : v.containsLoanShr ℓ₂ = true :=
      (mem_shrLoansInVal_iff ℓ₂ v).mp (List.count_pos_iff.mp (by
        rw [← (ToAbs.counts hto).2.2.1 ℓ₂]
        exact List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨B, hBA,
          List.mem_flatMap.mpr ⟨.loanShr ℓ₂ sn, hsn, (mem_shrLoansInAbsEntry_iff ℓ₂ _).mpr (by simp [AbsProjEntry.containsLoanShr])⟩⟩)))
    have hne : ℓ₁ ≠ ℓ₂ := fun heq => by subst heq; rw [hnv₁] at hcv₂; cases hcv₂
    intro hL_eq
    exact hne (hinj.rootInj ℓ₁ ℓ₂ (Or.inl hsh₁_Ω) (Or.inl (hshr_in_v ℓ₂ hcv₂)) hL_eq)

/-- Unconditional `BoxDerefPtrCoherence` preservation across `(Ω.eraseAnon u).pushAbsList As`
    (peeking `Ω.boxDerefPtrsAlive` directly from `BoxDerefPtrCoherence`!). -/
theorem boxDerefPtrCoherence_eraseAnon_pushAbsList
    (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    {Ω : SymState} (u : LLBC.Unnamed) (As : List RegionAbs) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon ((Ω.eraseAnon u).pushAbsList As) := by
  let Ω' := (Ω.eraseAnon u).pushAbsList As
  have hrd_loc : ∀ {h₀ : SymHole}, h₀.isLocal = true → h₀.read? Ω' = h₀.read? Ω := by
    intro h₀ hl; cases h₀ with | localHole _ _ => rfl | anonHole _ _ => simp [SymHole.isLocal] at hl
  have aux_fwd : ∀ p h₀, ResolvePlace Ω p h₀ → ResolvePlace Ω' p h₀ := fun p h₀ hr => by
    induction hr with
    | loc hl => exact .loc hl
    | fieldTuple hp hrd hlen ih => exact .fieldTuple ih (by rwa [hrd_loc hp.isLocal]) hlen
    | fieldVariant hp hrd hlen ih => exact .fieldVariant ih (by rwa [hrd_loc hp.isLocal]) hlen
    | indexArray hp hrd hidx ih => exact .indexArray ih (by rwa [hrd_loc hp.isLocal]) hidx
    | indexSlice hp hrd hidx ih => exact .indexSlice ih (by rwa [hrd_loc hp.isLocal]) hidx
    | derefMut hp hrd ih => exact .derefMut ih (by rwa [hrd_loc hp.isLocal])
    | derefBox hp hrd ih => exact .derefBox ih (by rwa [hrd_loc hp.isLocal])
    | derefBoxPtr hp hrd_s hbox hrd_b ih_s ih_b =>
      exact .derefBoxPtr ih_s (by rwa [hrd_loc hp.isLocal]) ih_b (by rwa [hrd_loc hbox.isLocal])
  have hsub : ∀ bp ∈ Ω'.allBoxDerefPtrPlaces, bp ∈ Ω.allBoxDerefPtrPlaces := fun bp hmem => by
    simp only [SymState.allBoxDerefPtrPlaces] at hmem ⊢
    rcases List.mem_append.mp hmem with hloc | han
    · exact List.mem_append_left _ hloc
    · rw [List.mem_flatMap] at han; rcases han with ⟨⟨u', v'⟩, hu', hbp⟩
      have hu'' := ((Ω.eraseAnon u).getAnon?_eq_some_iff_mem_toList u' v').mpr hu'
      by_cases hEq : u = u'
      · subst hEq; simp [SymState.getAnon?_eraseAnon_self] at hu''
      · rw [SymState.getAnon?_eraseAnon_ne Ω hEq] at hu''
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(u', v'), (Ω.getAnon?_eq_some_iff_mem_toList u' v').mp hu'', hbp⟩)
  change iprop(⌜Ω.boxDerefPtrsAlive⌝ ∗
      [∗list] bp ∈ Ω.allBoxDerefPtrPlaces, BoxDerefPtrTargetCoh env fr localPty? llbcLoc llbcAnon Ω bp) ⊢@{IProp GF}
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω'
  iintro ⟨%halive, #Hlist⟩
  have halive' : Ω'.boxDerefPtrsAlive := fun bp hm => by
    obtain ⟨hb, inner, hres, hrd⟩ := halive bp (hsub bp hm)
    exact ⟨hb, inner, aux_fwd bp hb hres, by rwa [hrd_loc hres.isLocal]⟩
  iapply (boxDerefPtrCoherence_eraseAnon env fr localPty? llbcLoc llbcAnon u As halive')
  unfold BoxDerefPtrCoherence
  isplitr; · ipureintro; exact halive
  iexact Hlist

/-- Lift `BoxDerefPtrCoherence` unconditionally from `Ω_mid` to `Ω_mid.pushAbsList As`. -/
theorem boxDerefPtrCoherence_pushAbsList
    (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω_mid : SymState) (As : List RegionAbs) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω_mid ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon (Ω_mid.pushAbsList As) := by
  let Ω' := Ω_mid.pushAbsList As
  have hres_iff : ∀ p h₀, ResolvePlace Ω' p h₀ ↔ ResolvePlace Ω_mid p h₀ := fun p h₀ => by
    constructor <;> intro hr <;> induction hr with
    | loc hl => exact .loc hl
    | fieldTuple _ hrd hlen ih => exact .fieldTuple ih (by cases ‹SymHole› <;> exact hrd) hlen
    | fieldVariant _ hrd hlen ih => exact .fieldVariant ih (by cases ‹SymHole› <;> exact hrd) hlen
    | indexArray _ hrd hidx ih => exact .indexArray ih (by cases ‹SymHole› <;> exact hrd) hidx
    | indexSlice _ hrd hidx ih => exact .indexSlice ih (by cases ‹SymHole› <;> exact hrd) hidx
    | derefMut _ hrd ih => exact .derefMut ih (by cases ‹SymHole› <;> exact hrd)
    | derefBox _ hrd ih => exact .derefBox ih (by cases ‹SymHole› <;> exact hrd)
    | @derefBoxPtr _ _ h₁ h₂ _ _ _ hrd_s _ hrd_b ih_s ih_b =>
      exact .derefBoxPtr ih_s (by cases h₁ <;> exact hrd_s) ih_b (by cases h₂ <;> exact hrd_b)
  change iprop(⌜Ω_mid.boxDerefPtrsAlive⌝ ∗
      [∗list] bp ∈ Ω_mid.allBoxDerefPtrPlaces, BoxDerefPtrTargetCoh env fr localPty? llbcLoc llbcAnon Ω_mid bp) ⊢@{IProp GF}
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω'
  iintro ⟨%halive_m, #Hlist⟩
  have halive' : Ω'.boxDerefPtrsAlive := fun bp hm => by
    obtain ⟨hb, inner, hres, hrd⟩ := halive_m bp hm
    exact ⟨hb, inner, (hres_iff bp hb).mpr hres, by cases hb <;> exact hrd⟩
  iapply (BoxDerefPtrCoherence_of_preserve (Ω := Ω_mid) (Ω' := Ω') env localPty? halive' (fun _ h => h) fun bp hb inner p_heap inner_v _ hres hrd hll hraw =>
    ⟨inner, inner_v, (hres_iff bp hb).mpr hres, by cases hb <;> exact hrd, hll,
      fun h_s it hs => hraw h_s it (by cases h_s <;> exact hs),
      fun _ _ _ => ⟨rfl, rfl⟩,
      fun u' C heq => by
        subst heq
        cases hg : Ω_mid.getAnon? u' with
        | none => simp [SymHole.read?, hg] at hrd
        | some _ => change (Ω_mid.getAnon? u').isSome = true; simp [hg]⟩)
  unfold BoxDerefPtrCoherence
  isplitr; · ipureintro; exact halive_m
  iexact Hlist

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- `UnsizeReadyInv` depends on `slotRes` solely at `.loan ℓ` keys. -/
theorem UnsizeReadyInv_congr_loan {ctx : PolyTyCtx Eff krate fd}
    {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat} {Ω : SymState}
    (hsl : ∀ ℓ, slotRes₂ (.loan ℓ) = slotRes₁ (.loan ℓ))
    (h : UnsizeReadyInv ctx slotRes₁ L U Ω) :
    UnsizeReadyInv ctx slotRes₂ L U Ω := by
  refine ⟨fun ℓ e₁ e₂ len hact hU heq her a₁ a₂ hlen hcast => ?_, h.2⟩
  rw [hsl ℓ]
  exact h.1 ℓ e₁ e₂ len hact hU heq her a₁ a₂ hlen hcast

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- `assignToAbsFracs` on `List.replicate (As.flatMap RegionAbs.entries).length .none` maps each
    `A ∈ As` to `List.replicate A.entries.length .none`. -/
theorem assignToAbsFracs_replicate_none :
    ∀ (As : List RegionAbs) (F_base : AbsId → List AbsEntryFrac),
      (As.map RegionAbs.id).Nodup →
      ∀ A ∈ As,
        assignToAbsFracs As (List.replicate (As.flatMap RegionAbs.entries).length .none) F_base A.id =
          List.replicate A.entries.length .none
  | [], _, _, _, h => by cases h
  | A :: As, F_base, hnd, B, hB => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [assignToAbsFracs, List.flatMap_cons, List.length_append]
    have htake : (List.replicate (A.entries.length + (As.flatMap RegionAbs.entries).length) AbsEntryFrac.none).take A.entries.length =
        List.replicate A.entries.length .none := by
      simp [List.take_replicate]
    have hdrop : (List.replicate (A.entries.length + (As.flatMap RegionAbs.entries).length) AbsEntryFrac.none).drop A.entries.length =
        List.replicate (As.flatMap RegionAbs.entries).length .none := by
      rw [List.drop_replicate]; congr 1; omega
    rw [hdrop]
    rcases List.mem_cons.mp hB with rfl | htl
    · rw [assignToAbsFracs_ne As _ _ B.id (fun C hC heq => hnd.1 (heq ▸ List.mem_map_of_mem hC))]
      simp [htake]
    · exact assignToAbsFracs_replicate_none As _ hnd.2 B htl

end ToAbsFindLoanAndInjHelpers


/-! ## Section 2: `ToAbsExtractedResources`, `[P1-B159-2]` `ToAbsPushBridge`, & 20-Conjunct `CharonStateInterpBody_pushToAbs_core` -/

section ToAbsPushCore

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Combined linear resources extracted from `v` (`ToAbs krate sc.opaqueAdts v As`) at `F_hole`:
    bundles `InterpAbsEntriesF`, `ComplSymsTokBag`, and `ToAbsBackSyncHeld` together so plain
    `.borrowMut` leaves consume `OwnValLoanFrac` + `AnonValMutPayloads` / `OwnAnonPolySlot` /
    `OwnValPlace` linearly into `ToAbsBackSyncHeld` (`fs_ab = [.none]`, `0` shared fractions) while
    shared/projector leaves split `OwnValLoanFrac` via `OwnValLoanFrac_toAbsF_dual` (`[P1-G2-3]`). -/
noncomputable def ToAbsExtractedResources
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (F_hole : BorShrFracMap) (v : SymVal) (As : List RegionAbs) : IProp GF :=
  iprop(∃ fs_ab : List AbsEntryFrac,
    ⌜fs_ab.length = (As.flatMap RegionAbs.entries).length ∧ (∀ f ∈ fs_ab, f ≠ .parked) ∧
      ∀ (owns' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
        (∀ ℓ, v.containsLoan ℓ = true → owns' (L' ℓ) = wit.S.ownsSnapFn (wit.L ℓ)) →
        absEntriesShrFracSum owns' L' (As.flatMap RegionAbs.entries) fs_ab ℓ_p =
          valShrFracSum owns' L' F_hole ℓ_p v ∧
        absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p (As.flatMap RegionAbs.entries) +
          absEntriesSymBShrFracSum owns' wit.Γ_symB L' (As.flatMap RegionAbs.entries) fs_ab ℓ_p +
          complSymsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p (symBsInToAbsVal v) =
          valSymBShrFracSum owns' wit.Γ_symB L' ℓ_p v⌝ ∗
    InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (As.flatMap RegionAbs.entries) fs_ab ∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt (symBsInToAbsVal v) ∗
    ToAbsBackSyncHeld sc.opaqueAdts sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.sglobSig Ω env_exec.vals As v)

/-- Concrete constructor 1 for `ToAbsExtractedResources`: any `.borrowMut`-free, `.symB`-free
    value `v` (covering `.empty`, `.borrowFake`, `.sharedBorrow`, `.sharedLoan`, `.mutLoan`, and
    containers/boxes thereof) splits `OwnValLoanFrac` directly via `OwnValLoanFrac_toAbsF_dual` +
    `ToAbsBackSyncHeld_of_noMutBor_noSymB`. -/
theorem ToAbsExtractedResources_of_noMutBor_noSymB
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (hadt : AdtFieldRegionsClosed sc.env.krate) (F_hole : BorShrFracMap)
    {v : SymVal} {As : List RegionAbs} (hto : ToAbs krate sc.opaqueAdts v As)
    (τ : SymTy) (v_llbc : LLBCVal)
    (hnoBM : ∀ ℓ, v.containsBorrowMut ℓ = false) (hnoSymB : v.hasNoSymB = true)
    (hOrig : SymBOrigTyOk sc.env.krate wit.Γ_symB v τ) :
    OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_hole v τ v_llbc ⊢@{IProp GF}
      ToAbsExtractedResources sc γt Ω env_exec wit F_hole v As := by
  have hSbOk : ∀ σ ty_b, SymValContainsSymBTy σ ty_b v →
      ToAbsSymBEntryOk sc.env.krate wit.Γ_symB σ ∧
      ∀ e, wit.Γ_symB.get? σ = some e → ∀ ρ ∈ e.origTy.allRegions, ρ = .erased ∨ ρ ∈ ty_b.projRegions := by
    intro σ _ hsb
    have hc := os_containsSymB_of_symValContains hsb
    have haux : ∀ w : SymVal, w.hasNoSymB = true → w.containsSymB σ = false := fun w => by
      induction w using SymVal.ind with
      | symB _ _ => intro h; simp [SymVal.hasNoSymB] at h
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        intro h; simpa [SymVal.containsSymB] using ih (by simpa [SymVal.hasNoSymB] using h)
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        intro h; have hm := ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using h)
        rw [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _; simp [ih f hf (hm f hf)]
      | _ => intro _; simp [SymVal.containsSymB]
    rw [haux v hnoSymB] at hc; cases hc
  iintro Hfrac
  icases (OwnValLoanFrac_toAbsF_dual sc.env wit.L wit.Γ wit.Γ_symB wit.S γt hadt F_hole hto τ v_llbc hOrig hSbOk) $$ Hfrac with
    ⟨%fs_ab, %hp, Habs, Hcomp⟩
  ihave Hheld := ToAbsBackSyncHeld_of_noMutBor_noSymB sc.opaqueAdts sc.env sc.ctx sc.bridge
    wit.L γt wit.slotRes wit.U sc.sglobSig Ω env_exec.vals As v hnoBM hnoSymB
  unfold ToAbsExtractedResources
  iexists fs_ab
  isplitr; · ipureintro; exact hp
  iframe Habs Hcomp Hheld

/-- Concrete constructor 2 for `ToAbsExtractedResources` (`[P1-G2-3]` Mode-A):
    a plain-pointee `.borrowMut ℓ w` (`w.hasNoLoansOrBorrows = true`) combines
    `AnonValMutPayloads` + `OwnValLoanFrac` linearly into `ToAbsBackSyncHeld` with `fs_ab = [.none]`. -/
theorem ToAbsExtractedResources_of_modeA_borrowMut_plain
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (F_hole : BorShrFracMap) (aid : AbsId) (regions : List RegionVar)
    (ℓ : LLBC.Loan) (w : SymVal) (ty : SymTy) (ρ : RegionVar) (τ_in : SymTy) (v_llbc : LLBCVal)
    (hw_noLB : w.hasNoLoansOrBorrows = true)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hsbLeaf : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec)
    (hsym_sub : ∀ s τ₀, symValContainsSymTy s τ₀ w → SymStateContainsEnvSymTy Ω s τ₀)
    (hvals_live : ∀ s τ₀, symValContainsSymTy s τ₀ w → wit.vals_symB s τ₀ = env_exec.vals s τ₀)
    (huns_res : isUnsizedTarget sc.env τ_in = true → ∃ H, sc.env.resolve? τ_in = some H)
    (hU_match : ∀ a_in : sc.ctx.carrier τ_in,
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a_in →
      (isUnsizedTarget sc.env τ_in = false → ∀ H, sc.env.resolve? τ_in = some H →
        match ovsStripPatternsCore τ_in with | .slice _ => wit.U (wit.L ℓ) = none | _ => True) ∧
      (isUnsizedTarget sc.env τ_in = true →
        (match ovsStripPatternsCore τ_in with | .slice _ => wit.U (wit.L ℓ) = none | _ => True) ∧
        (∀ N : Nat, (match id w with | .slice _ es => es.length = N | _ => True) →
          (∃ e_sl, ovsStripPatternsCore τ_in = .slice e_sl) ∧ wit.U (wit.L ℓ) = some N)))
    (hto_ownRel : ∀ (v_in : LLBCVal) (a_in : sc.ctx.carrier τ_in) (H : HiTyRel T GF Eff pc)
      (hres : sc.env.resolve? τ_in = some H),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a_in →
      SlotCarrierBridgeRel sc.env sc.ctx sc.bridge τ_in a_in →
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_hole.atInner w τ_in v_in ⊢@{IProp GF}
        ∃ a_hi : H.HiTy, ⌜sc.bridge.rel τ_in H hres a_in a_hi⌝ ∗ H.ownRel γt a_hi v_in)
    (hshr_det : ∀ ℓ' snap (τ₁ τ₂ : SymTy) (a₁ : sc.ctx.carrier τ₁) (a₂ : sc.ctx.carrier τ₂) t,
      findLoanShr? Ω ℓ' = some t → t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ' snap) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB snap τ₁ a₁ →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB snap τ₂ a₂ →
      τ₁.eqUpToRegions τ₂ = true ∧ HEq a₁ a₂)
    (hdisj_stat : ∀ ℓ' t snap, findLoanShr? Ω ℓ' = some t → t.isHoleTarget = true →
      t.read? Ω = some (.loanShr ℓ' snap) →
      (Ω.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ' = none ∧
      ∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ')
    (hdet : ∀ (a₁ : sc.ctx.carrier τ_in) (ty' : SymTy) (a₂ : sc.ctx.carrier ty'),
      AbsProjEntry.borrowMut ℓ (.ignored ty') ∈ ([{ id := aid, regions, entries := [.borrowMut ℓ (.ignored ty)] }] : List RegionAbs).flatMap RegionAbs.entries →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a₁ →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w ty' a₂ →
      SlotCarrierBridgeRel sc.env sc.ctx sc.bridge τ_in a₁ →
      LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ) τ_in a₁ ⊢@{IProp GF}
        ⌜SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty' a₂⌝ ∗
        LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ) ty' a₂) :
    let A_p : RegionAbs := { id := aid, regions, entries := [.borrowMut ℓ (.ignored ty)] }
    AnonValMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig Ω env_exec wit.placePin (.borrowMut ℓ w) (.ref ρ τ_in .Mut) v_llbc -∗
    OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_hole (.borrowMut ℓ w) (.ref ρ τ_in .Mut) v_llbc -∗
    ToAbsExtractedResources sc γt Ω env_exec wit F_hole (.borrowMut ℓ w) [A_p] := by
  intro A_p
  have hw_noSymB : w.hasNoSymB = true := by
    suffices haux : ∀ w₀ : SymVal, w₀.hasNoLoansOrBorrows = true → w₀.hasNoSymB = true from haux w hw_noLB
    intro w₀; induction w₀ using SymVal.ind with
    | symB _ _ | borrowMut _ _ _ => intro h; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasBorrows] at h
    | loanShr _ _ _ => intro h; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans] at h
    | box inner ih =>
      intro h
      obtain ⟨h1, h2⟩ := (SymVal.hasNoLoansOrBorrows_iff _).mp h
      simpa [SymVal.hasNoSymB] using ih ((SymVal.hasNoLoansOrBorrows_iff _).mpr ⟨by simpa [SymVal.hasLoans] using h1, by simpa [SymVal.hasBorrows] using h2⟩)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro h
      obtain ⟨h1, h2⟩ := (SymVal.hasNoLoansOrBorrows_iff _).mp h
      simp only [SymVal.hasLoans, SymVal.hasBorrows, List.any_eq_false] at h1 h2
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false]
      intro ⟨f, hf⟩ _
      have hf_ok := ih f hf ((SymVal.hasNoLoansOrBorrows_iff f).mpr
        ⟨Bool.eq_false_iff.mpr (h1 ⟨f, hf⟩ (List.mem_attach _ _)),
         Bool.eq_false_iff.mpr (h2 ⟨f, hf⟩ (List.mem_attach _ _))⟩)
      simp [hf_ok]
    | _ => intro _; simp [SymVal.hasNoSymB]
  have hno_sb : ∀ σ₀ τ_b, ¬ symValContainsSymBTy σ₀ τ_b w := fun σ₀ _ hb => by
    have hc := os_containsSymB_of_symValContains hb
    have hns : ∀ u : SymVal, u.hasNoSymB = true → u.containsSymB σ₀ = false := fun u => by
      induction u using SymVal.ind with
      | symB _ _ => intro h; simp [SymVal.hasNoSymB] at h
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        intro h; simpa [SymVal.containsSymB] using ih (by simpa [SymVal.hasNoSymB] using h)
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        intro h; have hm := ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using h)
        rw [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _; simp [ih f hf (hm f hf)]
      | _ => intro _; simp [SymVal.containsSymB]
    rw [hns w hw_noSymB] at hc; cases hc
  have hvalShr0 : ∀ owns' L' F' ℓ_p, valShrFracSum owns' L' F' ℓ_p w = 0 := fun owns' L' F' ℓ_p => by
    suffices haux : ∀ (w₀ : SymVal) (F₀ : BorShrFracMap), w₀.hasNoLoansOrBorrows = true → valShrFracSum owns' L' F₀ ℓ_p w₀ = 0 from haux w F' hw_noLB
    intro w₀; induction w₀ using SymVal.ind with
    | borrowShr _ _ | borrowRes _ _ | borrowMut _ _ _ => intro _ h; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasBorrows] at h
    | loanShr _ _ _ => intro _ h; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans] at h
    | box inner ih =>
      intro F₀ h
      obtain ⟨h1, h2⟩ := (SymVal.hasNoLoansOrBorrows_iff _).mp h
      rw [valShrFracSum.eq_def]
      exact ih F₀.atInner ((SymVal.hasNoLoansOrBorrows_iff _).mpr ⟨by simpa [SymVal.hasLoans] using h1, by simpa [SymVal.hasBorrows] using h2⟩)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro F₀ h
      obtain ⟨h1, h2⟩ := (SymVal.hasNoLoansOrBorrows_iff _).mp h
      simp only [SymVal.hasLoans, SymVal.hasBorrows, List.any_eq_false] at h1 h2
      rw [valShrFracSum.eq_def]
      have hm : ∀ f ∈ fs, f.hasNoLoansOrBorrows = true := fun f hf =>
        (SymVal.hasNoLoansOrBorrows_iff f).mpr
          ⟨Bool.eq_false_iff.mpr (h1 ⟨f, hf⟩ (List.mem_attach _ _)),
           Bool.eq_false_iff.mpr (h2 ⟨f, hf⟩ (List.mem_attach _ _))⟩
      suffices hl : ∀ (k : Nat) (xs : List SymVal),
          (∀ f ∈ xs, ∀ F'', f.hasNoLoansOrBorrows = true → valShrFracSum owns' L' F'' ℓ_p f = 0) →
          (∀ f ∈ xs, f.hasNoLoansOrBorrows = true) → valShrFracSumList owns' L' F₀ ℓ_p k xs = 0 from hl 0 fs ih hm
      intro k xs hxs hmx; induction xs generalizing k with
      | nil => rw [valShrFracSumList.eq_def]
      | cons x xs' ihl =>
        rw [valShrFracSumList.eq_def, hxs x (.head _) (F₀.atIdx k) (hmx x (.head _)),
          ihl (k + 1) (fun g hg => hxs g (.tail _ hg)) (fun g hg => hmx g (.tail _ hg)), Rat.add_zero]
    | _ => intro _ _; rw [valShrFracSum.eq_def]
  have hsymBs_nil : symBsInToAbsVal (.borrowMut ℓ w) = [] := by
    rw [symBsInToAbsVal.eq_def]
    suffices haux : ∀ w₀ : SymVal, w₀.hasNoSymB = true → symBsInToAbsVal w₀ = [] from haux w hw_noSymB
    intro w₀; induction w₀ using SymVal.ind with
    | symB _ _ => intro h; simp [SymVal.hasNoSymB] at h
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      intro h; rw [symBsInToAbsVal.eq_def]; exact ih (by simpa [SymVal.hasNoSymB] using h)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro h; rw [symBsInToAbsVal.eq_def]; apply List.flatMap_eq_nil_iff.mpr
      intro ⟨f, hf⟩ _; exact ih f hf (ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using h) f hf)
    | _ => intro _; rw [symBsInToAbsVal.eq_def]
  iintro Hpay Hfrac
  ihave Hheld := (AnonValMutPayloads_borrowMut_plain_to_held sc.opaqueAdts sc.env sc.ctx sc.bridge
    wit.L γt wit.slotRes wit.U sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S env_exec wit.placePin
    F_hole [A_p] ℓ w ρ τ_in v_llbc hcoh hsbLeaf hsym_sub
    (fun σ₀ τ_b hb => False.elim (hno_sb σ₀ τ_b hb))
    (fun σ₀ τ_b _ hb => False.elim (hno_sb σ₀ τ_b hb))
    hvals_live huns_res hU_match hto_ownRel
    (fun ℓ' ty' he => by subst he; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans] at hw_noLB)
    (fun ℓ' w' he => by subst he; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasBorrows] at hw_noLB)
    hw_noSymB hshr_det hdisj_stat hdet) $$ Hpay Hfrac
  unfold ToAbsExtractedResources
  iexists [.none]
  isplitr
  · ipureintro
    refine ⟨by simp [A_p], (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; simp),
      fun owns' L' ℓ_p _ => ?_⟩
    simp only [A_p, List.flatMap_cons, List.flatMap_nil, List.append_nil, hsymBs_nil]
    rw [valShrFracSum.eq_def (v := .borrowMut ℓ w), hvalShr0 owns' L' F_hole.atInner ℓ_p,
      valSymBShrFracSum.eq_def (v := .borrowMut ℓ w),
      symValHasNoSymB_valSymBShrFracSum_zero owns' wit.Γ_symB L' ℓ_p w hw_noSymB]
    simp [absEntriesShrFracSum, absEntryFracVal, absProjBorrowsShrFracSum,
      absEntriesSymBShrFracSum, absEntrySymBShrFracVal, complSymsShrFracSum]
  isplitl []
  · simp only [A_p, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    iapply (InterpAbsEntriesF_cons ..).mpr
    isplitl []
    · unfold InterpAbsEntryF; ipureintro; rfl
    · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
  isplitl []
  · rw [hsymBs_nil]; iapply (ComplSymsTokBag_nil sc.env.krate wit.L wit.Γ_symB wit.S γt).mpr; itrivial
  · iexact Hheld

/-- Peek pure invariants from `CharonStateInterpBody` and `InterpAbsDag` before instantiating
    bridge callbacks (`[P1-B159-2]`: ensures `hbr` is never quantified over unconstrained raw `wit`!). -/
theorem toAbs_peek_body_pure
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (extPin : CharonExtPinHook T GF sc) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω ∧
        SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans ∧
        ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L ∧
        CharonWireCoherent Ω env_exec.innerOrigin wit.ectx ∧
        UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω ∧
        SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec ∧
        HiEnvEraseCoherent sc.env sc.ctx sc.bridge ∧
        ProjSlotTyCoherent Ω ∧
        MutLoanSlotTyCoherent sc.env wit.L wit.U Ω ∧
        SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ Ω.allLoans) ∧
        CharonPass6Coh sc γt Ω env_exec wit⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %hExtra,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  icases dsr_interpAbsDag_peek_pure $$ Hdag with ⟨%⟨_, _, hEnv, hcoh_d, hmut_d, hsr_d, _, _, _, _⟩, Hdag⟩
  isplitr
  · ipureintro; exact ⟨hwf, hcoh, hinj, hExtra.1, hExtra.2.2.1, hExtra.2.2.2.1, hEnv, hcoh_d, hmut_d, hsr_d, hExtra.2.2.2.2.2.2.2.2.2.1⟩
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact hExtra
  iframe Hsglob Hloc Han Hpoly HanonMut Hbdp Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret

mutual
  /-- Every top-level `.loanShr ℓ snap ∈ B.entries` of `B ∈ As` (`ToAbs krate opaqueAdts v As`)
      was extracted directly from a `.loanShr ℓ snap` subterm of `v`. -/
  theorem toAbs_loanShr_mem_extract {opaqueAdts : List TypeDeclId}
      {ℓ : LLBC.Loan} {snap : SymVal} :
      ∀ {v : SymVal} {As : List RegionAbs}, ToAbs krate opaqueAdts v As →
        ∀ B ∈ As, .loanShr ℓ snap ∈ B.entries →
        ∃ C : SymValCtx, C.extract? v = some (.loanShr ℓ snap)
    | _, _, .empty _, _, hB, _ | _, _, .borrowFake _, _, hB, _ => by cases hB
    | _, _, .box hinner, B, hB, hm => by
      obtain ⟨C, hC⟩ := toAbs_loanShr_mem_extract hinner B hB hm
      exact ⟨.box C, by simpa [SymValCtx.extract?] using hC⟩
    | _, _, .sharedBorrow _ _ _ _ _, B, hB, hm
    | _, _, .mutLoan _ _ _ _ _, B, hB, hm => by
      simp only [List.mem_singleton] at hB; subst hB; simp at hm
    | _, _, .symB _ _ _ _ _ _ _, B, hB, hm => by
      simp only [List.mem_singleton] at hB; subst hB
      rw [List.mem_map] at hm; rcases hm with ⟨_, _, hEq⟩; cases hEq
    | _, _, .sharedLoan _ _ _ _ _ _, B, hB, hm => by
      simp only [List.mem_singleton] at hB; subst hB
      simp only [List.mem_singleton, AbsProjEntry.loanShr.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩; exact ⟨.hole, rfl⟩
    | .borrowMut ℓ₀ _, _, .mutBorrow _ _ _ hinner _ _ _, B, hB, hm => by
      simp only [List.mem_singleton] at hB; subst hB
      rcases List.mem_cons.mp hm with h0 | htl
      · cases h0
      · obtain ⟨B₀, hB₀, hm₀⟩ := List.mem_flatMap.mp htl
        obtain ⟨C, hC⟩ := toAbs_loanShr_mem_extract hinner B₀ hB₀ hm₀
        exact ⟨.borrowMut ℓ₀ C, by simp [SymValCtx.extract?, hC]⟩
    | _, _, .container hfs hlist, B, hB, hm => by
      obtain ⟨f, hf, C', hC'⟩ := toAbsList_loanShr_mem_extract hlist B hB hm
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
      have hplug := SymValCtx.extract?_eq_some_iff.mp hC'
      rcases hfs with rfl | ⟨tid, vid, disc, rfl⟩ | ⟨et, rfl⟩ | ⟨et, rfl⟩
      · exact ⟨.tuple pre C' post, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, hplug])⟩
      · exact ⟨.variant tid vid disc pre C' post, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, hplug])⟩
      · exact ⟨.array et pre C' post, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, hplug])⟩
      · exact ⟨.slice et pre C' post, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, hplug])⟩

  theorem toAbsList_loanShr_mem_extract {opaqueAdts : List TypeDeclId}
      {ℓ : LLBC.Loan} {snap : SymVal} :
      ∀ {fs : List SymVal} {As : List RegionAbs}, ToAbsList krate opaqueAdts fs As →
        ∀ B ∈ As, .loanShr ℓ snap ∈ B.entries →
        ∃ f ∈ fs, ∃ C : SymValCtx, C.extract? f = some (.loanShr ℓ snap)
    | _, _, .nil, _, hB, _ => by cases hB
    | _, _, .cons hd tl _, B, hB, hm => by
      rcases List.mem_append.mp hB with h1 | h2
      · exact ⟨_, .head _, toAbs_loanShr_mem_extract hd B h1 hm⟩
      · obtain ⟨f, hf, C, hC⟩ := toAbsList_loanShr_mem_extract tl B h2 hm
        exact ⟨f, .tail _ hf, C, hC⟩
end

mutual
  private theorem toAbs_no_empty_projBorrows {opaqueAdts : List TypeDeclId}
      {σ₀ : SymId} {τ_b : SymTy} :
      ∀ {w : SymVal} {As' : List RegionAbs}, ToAbs krate opaqueAdts w As' →
        ∀ B' ∈ As', AbsProjEntry.projBorrows σ₀ τ_b [] ∉ B'.entries
    | _, _, .empty _, _, hB, _ | _, _, .borrowFake _, _, hB, _ => by cases hB
    | _, _, .box hinner, B', hB', hm' => toAbs_no_empty_projBorrows hinner B' hB' hm'
    | _, _, .sharedBorrow _ _ _ _ _, B', hB', hm'
    | _, _, .sharedLoan _ _ _ _ _ _, B', hB', hm'
    | _, _, .mutLoan _ _ _ _ _, B', hB', hm' => by
      simp only [List.mem_singleton] at hB'; subst hB'; simp at hm'
    | _, _, .symB _ _ _ _ _ _ _, B', hB', hm' => by
      simp only [List.mem_singleton] at hB'; subst hB'
      rw [List.mem_map] at hm'; rcases hm' with ⟨_, _, hEq⟩; cases hEq
    | _, _, .mutBorrow _ _ _ hinner _ _ _, B', hB', hm' => by
      simp only [List.mem_singleton] at hB'; subst hB'
      rcases List.mem_cons.mp hm' with h0 | htl
      · cases h0
      · obtain ⟨B₂, hB₂, hm₂⟩ := List.mem_flatMap.mp htl
        exact toAbs_no_empty_projBorrows hinner B₂ hB₂ hm₂
    | _, _, .container _ hlist, B', hB', hm' =>
      toAbsList_no_empty_projBorrows hlist B' hB' hm'

  private theorem toAbsList_no_empty_projBorrows {opaqueAdts : List TypeDeclId}
      {σ₀ : SymId} {τ_b : SymTy} :
      ∀ {fs : List SymVal} {As' : List RegionAbs}, ToAbsList krate opaqueAdts fs As' →
        ∀ B' ∈ As', AbsProjEntry.projBorrows σ₀ τ_b [] ∉ B'.entries
    | _, _, .nil, _, hB, _ => by cases hB
    | _, _, .cons hd tl _, B', hB', hm' =>
      (List.mem_append.mp hB').elim
        (fun h1 => toAbs_no_empty_projBorrows hd B' h1 hm')
        (fun h2 => toAbsList_no_empty_projBorrows tl B' h2 hm')
end

/-- Pure semantic bridge for `Ω → Ω_mid → Ω_mid.pushAbsList As` (`anonToAbs` & `borToAbs`),
    instantiated AFTER unpacking `toAbs_peek_body_pure` (`[P1-B159-2]`). -/
structure ToAbsPushBridge
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (v : SymVal) (As : List RegionAbs)
    (xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)) : Prop where
  hwf_sync :
    ToAbsBackSyncWF sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals Ω_mid.AbsIdFresh [] v As xf
  hMutEraseCoherent :
    MutLoanSlotTyCoherent sc.env wit.L wit.U (Ω_mid.pushAbsList As)
  hUnsizeReady :
    UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U (Ω_mid.pushAbsList As)
  hWireAfter :
    ∀ (env' : SymExecEnv sc.ctx) (ectx' : EdgeResCtx sc.ctx GF) (sw : LLBC.Loan → LLBC.Loan),
      Function.Injective sw →
      (∀ x ∈ Ω_mid.allLoans, (∀ A ∈ As, x ∉ loansInAbs A) → sw (env_exec.innerOrigin x) = env'.innerOrigin x) →
      (∀ id, ectx'.innerIn id = (wit.ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
        ectx'.innerOut id = (wit.ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
        ectx'.outerPipeIn id = (wit.ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
        ectx'.outerPipeOut id = (wit.ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) →
      EdgeResCtxWF Ω wit.ectx →
      EdgeResCtxWF (Ω_mid.pushAbsList As) ectx' →
      CharonWireCoherent (Ω_mid.pushAbsList As) env'.innerOrigin ectx'
  hAbsShrSnapAligned :
    ∀ A ∈ As, ∀ ℓ snap, .loanShr ℓ snap ∈ A.entries →
      snap.hasNoSymB = true ∧ snap.hasLoans = false ∧ SymValHasMutBorrow snap = false ∧
      ((∃ p ∈ wit.S.get? (wit.L ℓ), p.ownsSnap = true) → snap.hasBorrows = false)
  hEndableFlatMut :
    ∀ A ∈ As, A.canEnd = true →
      ∀ ℓ₀ v₀ ty₀, .borrowMut ℓ₀ v₀ ∈ A.entries → v₀.absBorrowMutPointeeTy? = some ty₀ →
      ty₀.hasBorrows = false → Nonempty (sc.ctx.carrier ty₀) →
      (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? ty₀ = some H) ∧
      ((∃ e_sl, ovsStripPatternsCore ty₀ = .slice e_sl) → isUnsizedTarget sc.env ty₀ = true)
  hNoOpaqueSymB :
    ∀ e ∈ wit.opaqueSymBBag, v.containsSymB e.σ = false

/-- Concrete discharge of `ToAbsPushBridge.hWireAfter` when pre-existing `.borrowMut` / wired
    `.loanMut` loans in `Ω.abs` are disjoint from `As`. -/
theorem charonWireCoherent_toAbs_of_disj
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω Ω_mid : SymState} {As : List RegionAbs}
    {env_exec env' : SymExecEnv sc.ctx} {ectx ectx' : EdgeResCtx sc.ctx GF}
    {sw : LLBC.Loan → LLBC.Loan}
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hwire : CharonWireCoherent Ω env_exec.innerOrigin ectx)
    (habs_mid : Ω_mid.abs = Ω.abs)
    (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hpar : ∀ A ∈ As, A.parents = [])
    (hdisj_bm : ∀ B ∈ Ω.abs, ∀ x v₀, .borrowMut x v₀ ∈ B.entries → ∀ A ∈ As, x ∉ loansInAbs A)
    (hdisj_lm : ∀ A_o ∈ Ω.abs, ∀ P₀ ∈ Ω.abs, A_o.id ∈ P₀.parents →
      ∀ x ty_in, .loanMut x ty_in ∈ A_o.entries → ∀ A ∈ As, x ∉ loansInAbs A)
    (hloanMut_compat' : ∀ A₁ ∈ (Ω_mid.pushAbsList As).abs, ∀ ℓ₁ ty₁, .loanMut ℓ₁ ty₁ ∈ A₁.entries →
      ∀ A₂ ∈ (Ω_mid.pushAbsList As).abs, ∀ ℓ₂ ty₂, .loanMut ℓ₂ ty₂ ∈ A₂.entries →
      env'.innerOrigin ℓ₁ = env'.innerOrigin ℓ₂ →
      ∀ r τ₁ τ₂, ty₁.giveBackSlotTy? [r] = some τ₁ → ty₂.giveBackSlotTy? [r] = some τ₂ →
        mutBorrowLoanTyCompat τ₁ τ₂ = true ∨ mutBorrowLoanTyCompat τ₂ τ₁ = true)
    (hborrowMut_inj_As : ∀ A ∈ As, A.canEnd = true →
      ∀ ℓ₁ v₁ ty₁, .borrowMut ℓ₁ v₁ ∈ A.entries → v₁.absBorrowMutPointeeTy? = some ty₁ → ty₁.hasBorrows = true →
      ∀ ℓ₂ v₂ ty₂, .borrowMut ℓ₂ v₂ ∈ A.entries → v₂.absBorrowMutPointeeTy? = some ty₂ → ty₂.hasBorrows = true →
      ℓ₁ ≠ ℓ₂ → env'.innerOrigin ℓ₁ ≠ env'.innerOrigin ℓ₂)
    (hinj_sw : Function.Injective sw)
    (hsw_io : ∀ x ∈ Ω_mid.allLoans, (∀ A ∈ As, x ∉ loansInAbs A) → sw (env_exec.innerOrigin x) = env'.innerOrigin x)
    (hect' : ∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
      ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
      ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
      ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ)))
    (hwf_c : EdgeResCtxWF Ω ectx)
    (_hwf_c_push : EdgeResCtxWF (Ω_mid.pushAbsList As) ectx') :
    CharonWireCoherent (Ω_mid.pushAbsList As) env'.innerOrigin ectx' := by
  have hw_mid : CharonWireCoherent Ω_mid env_exec.innerOrigin ectx :=
    CharonWireCoherent_of_abs_eq habs_mid hwire
  have hno_child : ∀ A ∈ As, ∀ C ∈ Ω_mid.abs, A.id ∉ C.parents := fun A hA C hC hm =>
    let ⟨P, hP, hid⟩ := hwf.partialWF.parentsWF.targets_exist C (habs_mid ▸ hC) A.id hm
    hfresh A hA ⟨P, hP, hid⟩
  have hsw_bm : ∀ B ∈ Ω_mid.abs, ∀ x v₀, .borrowMut x v₀ ∈ B.entries → sw (env_exec.innerOrigin x) = env'.innerOrigin x :=
    fun B hB x v₀ hbm =>
      hsw_io x ((mem_allLoans_iff_containsLoan Ω_mid x).mpr (Or.inr (Or.inr (Or.inr ⟨B, hB,
        List.any_eq_true.mpr ⟨.borrowMut x v₀, hbm, by simp [AbsProjEntry.containsLoan]⟩⟩))))
        (hdisj_bm B (habs_mid ▸ hB) x v₀ hbm)
  have hsw_lm : ∀ A_o ∈ Ω_mid.abs, ∀ P₀ ∈ Ω_mid.abs, A_o.id ∈ P₀.parents →
      ∀ x ty_in, .loanMut x ty_in ∈ A_o.entries → sw (env_exec.innerOrigin x) = env'.innerOrigin x :=
    fun A_o hAo P₀ hP₀ hp x ty_in hlm =>
      hsw_io x ((mem_allLoans_iff_containsLoan Ω_mid x).mpr (Or.inr (Or.inr (Or.inr ⟨A_o, hAo,
        List.any_eq_true.mpr ⟨.loanMut x ty_in, hlm, by simp [AbsProjEntry.containsLoan]⟩⟩))))
        (hdisj_lm A_o (habs_mid ▸ hAo) P₀ (habs_mid ▸ hP₀) hp x ty_in hlm)
  refine
    { outerPipeIn_backed := fun C hC x hx => ?_
      innerIn_backed := fun C hC o r τ hm => ?_
      innerOut_backed := fun P hP o r τ hm => ?_
      loanMut_origin_ty_compat := hloanMut_compat'
      borrowMut_origin_inj := fun A hA hc ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hne => ?_
      innerOut_unsplit_complete_exact := fun A_o hAo ℓ ty_in hmem htb r τ hne hcr hgb ⟨P₀, hP₀, hp₀, hr₀⟩ => ?_
      innerIn_unreleased_complete_exact := fun P hP hcP ℓ v₀ ty₀ hmem hpt htb r τ hne hcr hgb ⟨C₀, hC₀, hp₀, hr₀⟩ => ?_ }
  · rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hC) with hC₀ | hCA
    · rw [(hect' C.id).2.2.1, List.mem_map] at hx
      rcases hx with ⟨⟨o₀, r₀, τ₀⟩, hx₀, rfl⟩
      obtain ⟨P, hP₀, hp_id, hp_out⟩ := hw_mid.outerPipeIn_backed C hC₀ (o₀, r₀, τ₀) hx₀
      exact ⟨P, by simp [SymState.pushAbsList, hP₀], hp_id, by rw [(hect' P.id).2.2.2]; exact List.mem_map_of_mem hp_out⟩
    · rw [(hect' C.id).2.2.1, (hwf_c.fresh_isClearedAt C.id (hfresh C hCA)).2.2.2.1] at hx; cases hx
  · rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hC) with hC₀ | hCA
    · rw [(hect' C.id).1, List.mem_map] at hm
      rcases hm with ⟨⟨o₀, r₀, τ₀⟩, hm₀, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩; rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
      obtain ⟨hcr, hne, hdisj⟩ := hw_mid.innerIn_backed C hC₀ o₀ r₀ τ₀ hm₀
      refine ⟨hcr, hne, ?_⟩
      rcases hdisj with ⟨P, hP₀, hp_id, ℓ₀, v₀, ty₀, hbm, hpt, htb, hio₀, hgb⟩ | ⟨M, hM₀, hm_id, hce⟩
      · exact Or.inl ⟨P, by simp [SymState.pushAbsList, hP₀], hp_id, ℓ₀, v₀, ty₀, hbm, hpt, htb,
          by rw [← hsw_bm P hP₀ ℓ₀ v₀ hbm, hio₀], hgb⟩
      · exact Or.inr ⟨M, by simp [SymState.pushAbsList, hM₀], hm_id, hce⟩
    · rw [(hect' C.id).1, (hwf_c.fresh_isClearedAt C.id (hfresh C hCA)).2.1] at hm; cases hm
  · rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hP) with hP₀ | hPA
    · rw [(hect' P.id).2.1, List.mem_map] at hm
      rcases hm with ⟨⟨o₀, r₀, τ₀⟩, hm₀, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩; rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
      obtain ⟨hpr, hne, hdisj⟩ := hw_mid.innerOut_backed P hP₀ o₀ r₀ τ₀ hm₀
      refine ⟨hpr, hne, ?_⟩
      rcases hdisj with ⟨Al, hAl₀, ha_id, ℓ, ty_in, hlm, htb, hio₀, hgb⟩ | ⟨M, hM₀, hm_id, hce⟩
      · exact Or.inl ⟨Al, by simp [SymState.pushAbsList, hAl₀], ha_id, ℓ, ty_in, hlm, htb,
          by rw [← hsw_lm Al hAl₀ P hP₀ ha_id ℓ ty_in hlm, hio₀], hgb⟩
      · exact Or.inr ⟨M, by simp [SymState.pushAbsList, hM₀], hm_id, hce⟩
    · rw [(hect' P.id).2.1, (hwf_c.fresh_isClearedAt P.id (hfresh P hPA)).2.2.1] at hm; cases hm
  · rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hA) with hA₀ | hAA
    · rw [← hsw_bm A hA₀ ℓ₁ v₁ he₁, ← hsw_bm A hA₀ ℓ₂ v₂ he₂]
      exact fun heq => hw_mid.borrowMut_origin_inj A hA₀ hc ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hne (hinj_sw heq)
    · exact hborrowMut_inj_As A hAA hc ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hne
  · have hP₀_old : P₀ ∈ Ω_mid.abs := by
      rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hP₀) with h | hPA; exact h; rw [hpar P₀ hPA] at hp₀; cases hp₀
    have hAo_old : A_o ∈ Ω_mid.abs := by
      rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hAo) with h | hAA; exact h; exact absurd hp₀ (hno_child A_o hAA P₀ hP₀_old)
    obtain ⟨P_t, hPt₀, hp_t, hr_t, hin_t, hex_t⟩ :=
      hw_mid.innerOut_unsplit_complete_exact A_o hAo_old ℓ ty_in hmem htb r τ hne hcr hgb ⟨P₀, hP₀_old, hp₀, hr₀⟩
    have hio_eq : env'.innerOrigin ℓ = sw (env_exec.innerOrigin ℓ) := (hsw_lm A_o hAo_old P₀ hP₀_old hp₀ ℓ ty_in hmem).symm
    refine ⟨P_t, by simp [SymState.pushAbsList, hPt₀], hp_t, hr_t, ?_, fun τ₀ hm' => ?_⟩
    · rw [(hect' P_t.id).2.1, hio_eq]; exact List.mem_map_of_mem hin_t
    · rw [(hect' P_t.id).2.1, hio_eq, List.mem_map] at hm'
      rcases hm' with ⟨⟨o', r', τ'⟩, hm₀, hEq⟩
      rcases Prod.mk.inj hEq with ⟨ho', hEq2⟩; rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
      exact hex_t τ' ((hinj_sw ho') ▸ hm₀)
  · have hC₀_old : C₀ ∈ Ω_mid.abs := by
      rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hC₀) with h | hCA; exact h; rw [hpar C₀ hCA] at hp₀; cases hp₀
    have hP_old : P ∈ Ω_mid.abs := by
      rcases List.mem_append.mp (by simpa [SymState.pushAbsList] using hP) with h | hPA; exact h; exact absurd hp₀ (hno_child P hPA C₀ hC₀_old)
    obtain ⟨C_t, hCt₀, hp_t, hr_t, hin_t, hex_t⟩ :=
      hw_mid.innerIn_unreleased_complete_exact P hP_old hcP ℓ v₀ ty₀ hmem hpt htb r τ hne hcr hgb ⟨C₀, hC₀_old, hp₀, hr₀⟩
    have hio_eq : env'.innerOrigin ℓ = sw (env_exec.innerOrigin ℓ) := (hsw_bm P hP_old ℓ v₀ hmem).symm
    refine ⟨C_t, by simp [SymState.pushAbsList, hCt₀], hp_t, hr_t, ?_, fun τ₀ hm' => ?_⟩
    · rw [(hect' C_t.id).1, hio_eq]; exact List.mem_map_of_mem hin_t
    · rw [(hect' C_t.id).1, hio_eq, List.mem_map] at hm'
      rcases hm' with ⟨⟨o', r', τ'⟩, hm₀, hEq⟩
      rcases Prod.mk.inj hEq with ⟨ho', hEq2⟩; rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
      exact hex_t τ' ((hinj_sw ho') ▸ hm₀)

/-- Shared 20-conjunct Phase-2 push engine (`Ω_mid → Ω_mid.pushAbsList As`) for `anonToAbs` & `borToAbs`:
    combines `ToAbsExtractedResources`, `InterpAbsShrDagEager_pushToAbs`, `InterpAbsDag_of_toAbsBackSync_ext`,
    `InterpAbsDag_congr_toAbs_F_abs`, `CharonExtRetInv_of_spWireInv`, `toAbs_wholeState_conservation_of_midStep`,
    `localAndAbsShrLedger_migrate_toAbs_p2`, `extRootLoanMapInj_of_toAbs_push`, and
    `CharonStateInterpBody_pushAbsList_p2`. -/
theorem CharonStateInterpBody_pushToAbs_core
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {v : SymVal} {As : List RegionAbs}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (F_hole : BorShrFracMap)
    (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal)
    (P_anonMut : IProp GF)
    -- Pure pre/post state WF & coherence
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω_mid.pushAbsList As))
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hinj : ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L)
    (hpin_all : AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (hsbLeaf : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec)
    (hqret : ∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true)
    (hlocSide : wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins))
    (habsSide : wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) (some wit.callShrBag.addrPins))
    (hsymBFree : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag)
    (hfAbsFree : CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag)
    (hp6 : CharonPass6Coh sc γt Ω env_exec wit)
    (hop_mid : OpaqueSymBBagCoherent sc Ω_mid llbcLoc' llbcAnon' wit.opaqueSymBBag)
    -- Step-specific `(Ω → Ω_mid)` structural hypotheses
    (hto : ToAbs krate sc.opaqueAdts v As)
    (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hmid : ToAbsMidStep wit.Γ_symB wit.F_loc wit.F_anon F_hole Ω Ω_mid v)
    (hstat_mid : Ω_mid.staticLoans = Ω.staticLoans)
    (hbr : ToAbsPushBridge sc γt Ω Ω_mid env_exec wit v As xf)
    (hv_read_in_Ω : ∃ h_v : SymHole, h_v.read? Ω = some v)
    (hsymHole_shr_split : ∀ ℓ sn (h₀ : SymHole), h₀.read? Ω = some (.loanShr ℓ sn) →
      (∃ h₁ : SymHole, h₁.read? Ω_mid = some (.loanShr ℓ sn)) ∨
      ∃ C_v : SymValCtx, C_v.extract? v = some (.loanShr ℓ sn))
    (hhosted_shr_rev : ∀ ℓ, SymHoleHostedLoanShr (Ω_mid.pushAbsList As) ℓ →
      SymHoleHostedLoanShr Ω ℓ ∧ v.containsLoanShr ℓ = false)
    (hhosted_shr_kept : ∀ e ∈ wit.ledger.entries, v.containsLoanShr e.ℓ_root = false →
      ∃ h' : SymHole, h'.read? (Ω_mid.pushAbsList As) = some (.loanShr e.ℓ_root e.snap))
    (hhosted_shr_mid_rev : ∀ ℓ sn (h' : SymHole), h'.read? Ω_mid = some (.loanShr ℓ sn) →
      ∃ h₀ : SymHole, h₀.read? Ω = some (.loanShr ℓ sn))
    (hhosted_mut_rev : ∀ ℓ, SymHoleHostedLoanMut (Ω_mid.pushAbsList As) ℓ → SymHoleHostedLoanMut Ω ℓ)
    (hmid_loans_sub : ∀ ℓ ∈ Ω_mid.allLoans, ℓ ∈ Ω.allLoans)
    (hmid_syms_sub : ∀ s ∈ Ω_mid.allSyms, s ∈ Ω.allSyms)
    (hmid_envSym_sub : ∀ s τ₀,
      ((∃ x w, Ω_mid.getLocal? x = some (.live w) ∧ SymValContainsSymTy s τ₀ w) ∨
       (∃ u w, Ω_mid.getAnon? u = some w ∧ SymValContainsSymTy s τ₀ w)) →
      SymStateContainsEnvSymTy Ω s τ₀)
    (hmid_envSymB_sub : ∀ s τ₀,
      ((∃ x w, Ω_mid.getLocal? x = some (.live w) ∧ SymValContainsSymBTy s τ₀ w) ∨
       (∃ u w, Ω_mid.getAnon? u = some w ∧ SymValContainsSymBTy s τ₀ w)) →
      SymStateContainsEnvSymBTy Ω s τ₀)
    (hmid_symB_sub : ∀ σ₀,
      ((∃ x w, Ω_mid.getLocal? x = some (.live w) ∧ w.containsSymB σ₀ = true) ∨
       (∃ u w, Ω_mid.getAnon? u = some w ∧ w.containsSymB σ₀ = true)) →
      Ω.containsSymB σ₀)
    (hmid_shrTy_sub : ∀ ℓ ty_b,
      ((∃ x w, Ω_mid.getLocal? x = some (.live w) ∧ symValContainsBorrowShrTy ℓ ty_b w) ∨
       (∃ u w, Ω_mid.getAnon? u = some w ∧ symValContainsBorrowShrTy ℓ ty_b w)) →
      ((∃ x w, Ω.getLocal? x = some (.live w) ∧ symValContainsBorrowShrTy ℓ ty_b w) ∨
       (∃ u w, Ω.getAnon? u = some w ∧ symValContainsBorrowShrTy ℓ ty_b w)))
    (hmid_resTy_sub : ∀ ℓ ty_b,
      ((∃ x w, Ω_mid.getLocal? x = some (.live w) ∧ symValContainsBorrowResTy ℓ ty_b w) ∨
       (∃ u w, Ω_mid.getAnon? u = some w ∧ symValContainsBorrowResTy ℓ ty_b w)) →
      ((∃ x w, Ω.getLocal? x = some (.live w) ∧ symValContainsBorrowResTy ℓ ty_b w) ∨
       (∃ u w, Ω.getAnon? u = some w ∧ symValContainsBorrowResTy ℓ ty_b w)))
    (hmid_bm_sub : ∀ ℓ,
      ((∃ x w, Ω_mid.getLocal? x = some (.live w) ∧ w.containsBorrowMut ℓ = true) ∨
       (∃ u w, Ω_mid.getAnon? u = some w ∧ w.containsBorrowMut ℓ = true)) →
      Ω.containsBorrowMut ℓ)
    (hmid_pin_sub : ∀ ℓ,
      ((∃ x w, Ω_mid.getLocal? x = some (.live w) ∧ (w.containsLoanShr ℓ = true ∨ w.containsBorrowShrRes ℓ = true)) ∨
       (∃ u w, Ω_mid.getAnon? u = some w ∧ (w.containsLoanShr ℓ = true ∨ w.containsBorrowShrRes ℓ = true))) →
      (wit.S.get? (wit.L ℓ)).isSome = true)
    (hmid_mutAt_sub : ∀ ℓ ty', hasLoanMutAt Ω_mid ℓ ty' → hasLoanMutAt Ω ℓ ty')
    (hAnonMut_fin : ∀ (env' : SymExecEnv sc.ctx) (slotRes' : SlotResMap sc.ctx GF),
      env'.vals = env_exec.vals →
      (∀ ℓ, slotRes' (.loan ℓ) = wit.slotRes (.loan ℓ)) →
      (∀ w τ_in (a_in : sc.ctx.carrier τ_in),
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a_in →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_mid.pushAbsList As) env'.vals w τ_in a_in) →
      P_anonMut ⊢@{IProp GF}
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U sc.opaqueAdts sc.sglobSig
          wit.anonTy? (fun _ => []) (Ω_mid.pushAbsList As) env' wit.anonApp? llbcAnon')
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin :
      ∀ slotRes' ectx' F_abs',
        (∀ ℓ, v.containsLoanMut ℓ = false → slotRes' (.loan ℓ) = wit.slotRes (.loan ℓ)) →
        (∀ σ r, slotRes' (.proj σ r) = wit.slotRes (.proj σ r)) →
        ectx'.edgeRes = wit.ectx.edgeRes →
        (∀ id, (∀ A ∈ As, A.id ≠ id) → F_abs' id = wit.F_abs id) →
        (∀ A ∈ As, (F_abs' A.id).length = A.entries.length) →
        extPin (Ω_mid.pushAbsList As) wit.L wit.S slotRes' wit.U wit.edges ectx' F_abs' wit.shrReqs wit.extShrRetired)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    let Ω' := Ω_mid.pushAbsList As
    sc.sglob.inv -∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc' Ω_mid -∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon' Ω_mid -∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' Ω_mid -∗
    P_anonMut -∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω' -∗
    ToAbsExtractedResources sc γt Ω env_exec wit F_hole v As -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec -∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω -∗
    wit.callShrBag.inv -∗
    wit.ledger.inv -∗ wit.absLedger.inv -∗ wit.statRes.inv -∗ wit.dynStatRes.inv -∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
    LoanPlaceBounds T wit.loanTy? -∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx wit.opaqueSymBBag -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env' extPin ∗ Ψ env' := by
  intro Ω'
  obtain ⟨h_v, hread_v⟩ := hv_read_in_Ω
  have habs_mid : Ω_mid.abs = Ω.abs := hmid.abs_eq
  have hstat_eq : Ω'.staticLoans = Ω.staticLoans := hstat_mid
  have hfresh_mid : ∀ A ∈ As, Ω_mid.AbsIdFresh A.id :=
    fun A hA ⟨B, hB, hid⟩ => hfresh A hA ⟨B, habs_mid ▸ hB, hid⟩
  have hnd_As : (As.map RegionAbs.id).Nodup := by
    have hnd_all : (Ω'.abs.map RegionAbs.id).Nodup := hwf'.partialWF.allUniqueAbs
    simp only [Ω', SymState.pushAbsList, List.map_append] at hnd_all
    exact (List.nodup_append.mp hnd_all).2.1
  have hno_child : ∀ A ∈ As, ∀ C ∈ Ω_mid.abs, A.id ∉ C.parents := fun A hA C hC hm =>
    let ⟨P, hP, hid⟩ := hwf.partialWF.parentsWF.targets_exist C (habs_mid ▸ hC) A.id hm
    hfresh A hA ⟨P, hP, hid⟩
  -- Sub-occurrences of `v` in `Ω` via `hread_v : h_v.read? Ω = some v`
  have hv_loan_in_Ω : ∀ ℓ, v.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun ℓ hvl => by
    rw [mem_allLoans_iff_containsLoan]
    cases h_v with
    | localHole x₀ C₀ =>
      simp only [SymHole.read?] at hread_v; cases hx₀ : Ω.getLocal? x₀ <;> simp [hx₀] at hread_v
      rename_i sl₀; cases sl₀ <;> simp at hread_v; obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread_v
      exact Or.inl ⟨x₀, _, hx₀, (mem_loansInVal_iff ℓ _).mp ((mem_loansInVal_plug C₀ v ℓ).mpr (Or.inr ((mem_loansInVal_iff ℓ v).mpr hvl)))⟩
    | anonHole u₀ C₀ =>
      simp only [SymHole.read?] at hread_v; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hread_v
      obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread_v
      exact Or.inr (Or.inl ⟨u₀, _, hu₀, (mem_loansInVal_iff ℓ _).mp ((mem_loansInVal_plug C₀ v ℓ).mpr (Or.inr ((mem_loansInVal_iff ℓ v).mpr hvl)))⟩)
  have hshr_in_v : ∀ ℓ, v.containsLoanShr ℓ = true → SymHoleHostedLoanShr Ω ℓ := fun ℓ hcv => by
    obtain ⟨C_sub, hC_sub⟩ := Option.isSome_iff_exists.mp (findLoanShrInVal?_complete ℓ v hcv)
    obtain ⟨sn, hsn⟩ := findLoanShrInVal?_sound ℓ v C_sub hC_sub
    cases h_v with
    | localHole x₀ C₀ =>
      simp only [SymHole.read?] at hread_v; cases hx₀ : Ω.getLocal? x₀ <;> simp [hx₀] at hread_v
      rename_i sl₀; cases sl₀ <;> simp at hread_v
      exact ⟨.localHole x₀ (C₀.comp C_sub), sn, by simp [SymHole.read?, hx₀, SymValCtx.extract?_comp, hread_v, hsn]⟩
    | anonHole u₀ C₀ =>
      simp only [SymHole.read?] at hread_v; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hread_v
      exact ⟨.anonHole u₀ (C₀.comp C_sub), sn, by simp [SymHole.read?, hu₀, SymValCtx.extract?_comp, hread_v, hsn]⟩
  have hnoRes_snap : ∀ e ∈ wit.ledger.entries, v.containsLoanShr e.ℓ_root = true →
      ∀ ℓ', e.snap.containsBorrowRes ℓ' = false := fun e _ hcv ℓ' => by
    obtain ⟨C_sub, hC_sub⟩ := Option.isSome_iff_exists.mp (findLoanShrInVal?_complete e.ℓ_root v hcv)
    obtain ⟨sn, hsn⟩ := findLoanShrInVal?_sound e.ℓ_root v C_sub hC_sub
    have hh_v_sn : (h_v.comp C_sub).read? Ω = some (.loanShr e.ℓ_root sn) := by
      cases h_v with
      | localHole x₀ C₀ =>
        simp only [SymHole.comp, SymHole.read?] at hread_v ⊢
        cases hx₀ : Ω.getLocal? x₀ <;> simp [hx₀] at hread_v ⊢; rename_i sl₀; cases sl₀ <;> simp at hread_v ⊢
        rw [SymValCtx.extract?_comp, hread_v, Option.bind_some]; exact hsn
      | anonHole u₀ C₀ =>
        simp only [SymHole.comp, SymHole.read?] at hread_v ⊢
        cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hread_v ⊢
        rw [SymValCtx.extract?_comp, hread_v, Option.bind_some]; exact hsn
    have hsn_eq : e.snap = sn :=
      findLoanShr?_unique_of_uniqueLoanDefs hwf.partialWF.uniqueLoanDefs e.hosted.choose_spec hh_v_sn
    rw [hsn_eq]
    obtain ⟨B, hB, ℓ₀, sn₀, C', hmB, hex'⟩ := toAbs_extract_loanShr_mem_entries hto C_sub hsn
    exact Bool.eq_false_iff.mpr fun hc => by
      have hcnt := (ToAbs.counts hto).2.2.2.2.1 ℓ'
      have hsn₀_res : ℓ' ∈ resBorrowsInVal sn₀ := by
        have hplug := SymValCtx.extract?_eq_some_iff.mp hex'
        have hm_ls : ℓ' ∈ resBorrowsInVal (.loanShr e.ℓ_root sn) := by
          simpa [resBorrowsInVal, collectInVal_loanShr] using (mem_resBorrowsInVal_iff ℓ' sn).mpr hc
        have hm_outer : ℓ' ∈ resBorrowsInVal (.loanShr ℓ₀ sn₀) :=
          hplug ▸ (mem_resBorrowsInVal_plug C' (.loanShr e.ℓ_root sn) ℓ').mpr (Or.inr hm_ls)
        simpa [resBorrowsInVal, collectInVal_loanShr] using hm_outer
      have hpos : 0 < (As.flatMap resBorrowsInAbs).count ℓ' :=
        List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨B, hB, List.mem_flatMap.mpr ⟨.loanShr ℓ₀ sn₀, hmB,
          by simpa [resBorrowsInAbsEntry] using hsn₀_res⟩⟩)
      rw [hcnt] at hpos
      have hv_res := (mem_resBorrowsInVal_iff ℓ' v).mp (List.count_pos_iff.mp hpos)
      rw [toAbs_noBorrowRes hto ℓ'] at hv_res; cases hv_res
  have hAs_loans_sub : ∀ A ∈ As, ∀ ℓ ∈ loansInAbs A, ℓ ∈ Ω.allLoans := fun A hA ℓ hℓ => by
    rw [loansInAbs, List.mem_flatMap] at hℓ; rcases hℓ with ⟨e, he, hle⟩
    exact hv_loan_in_Ω ℓ ((toAbs_counts_implies hto).2.2.1 ℓ ⟨A, hA, e, he, (mem_loansInAbsEntry_iff ℓ e).mp hle⟩)
  have hloans_sub : ∀ ℓ ∈ Ω'.allLoans, ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ
    rcases hℓ with ⟨y, w, hy, hc⟩ | ⟨u', w, hu', hc⟩ | hstat | ⟨B, hB, hBc⟩
    · exact hmid_loans_sub ℓ ((mem_allLoans_iff_containsLoan Ω_mid ℓ).mpr (Or.inl ⟨y, w, hy, hc⟩))
    · exact hmid_loans_sub ℓ ((mem_allLoans_iff_containsLoan Ω_mid ℓ).mpr (Or.inr (Or.inl ⟨u', w, hu', hc⟩)))
    · exact (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hstat_eq] using hstat))))
    · simp only [Ω', SymState.pushAbsList, habs_mid, List.mem_append] at hB
      rcases hB with hB₀ | hBA
      · exact hmid_loans_sub ℓ ((mem_allLoans_iff_containsLoan Ω_mid ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨B, habs_mid.symm ▸ hB₀, hBc⟩))))
      · obtain ⟨e, he, hle⟩ := List.any_eq_true.mp hBc
        exact hAs_loans_sub B hBA ℓ (List.mem_flatMap.mpr ⟨e, he, (mem_loansInAbsEntry_iff ℓ e).mpr hle⟩)
  have hv_symB_in_Ω : ∀ σ τ, SymValContainsSymBTy σ τ v → SymStateContainsEnvSymBTy Ω σ τ := fun σ τ hsb => by
    have hplug_sb : ∀ C₀ : SymValCtx, SymValContainsSymBTy σ τ (C₀.plug v) := fun C₀ => by
      induction C₀ with
      | hole => exact hsb
      | box _ ih => exact .box ih
      | borrowMut _ _ ih => exact .borrowMut ih
      | loanShr _ _ ih => exact .loanShr ih
      | tuple pre _ _ ih => exact .tuple (List.mem_append_right _ (.head _)) ih
      | variant _ _ _ pre _ _ ih => exact .variant (List.mem_append_right _ (.head _)) ih
      | array _ pre _ _ ih => exact .array (List.mem_append_right _ (.head _)) ih
      | slice _ pre _ _ ih => exact .slice (List.mem_append_right _ (.head _)) ih
    cases h_v with
    | localHole x₀ C₀ =>
      simp only [SymHole.read?] at hread_v; cases hx₀ : Ω.getLocal? x₀ <;> simp [hx₀] at hread_v
      rename_i sl₀; cases sl₀ <;> simp at hread_v; obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread_v
      exact Or.inl ⟨x₀, _, hx₀, hplug_sb C₀⟩
    | anonHole u₀ C₀ =>
      simp only [SymHole.read?] at hread_v; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hread_v
      obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread_v
      exact Or.inr (Or.inl ⟨u₀, _, hu₀, hplug_sb C₀⟩)
  iintro #Hsglob Hloc_m Han_m Hpoly_m Hmut_p #Hbdp' Hext Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp #Hlb Hret Hpool Hwp
  icases Hext with ⟨%fs_ab, %⟨hlen_fs, hnp_fs, hsum_v⟩, Habs_flat, Hcomp_v, Hheld⟩
  -- Prepare `InterpAbsDag` at `(F_abs_dag, Ω_mid)` and execute `InterpAbsDag_of_toAbsBackSync_ext`
  let F_abs_dag : AbsId → List AbsEntryFrac :=
    assignToAbsFracs As (List.replicate (As.flatMap RegionAbs.entries).length .none) wit.F_abs
  have hF_dag_old : ∀ B ∈ Ω.abs, F_abs_dag B.id = wit.F_abs B.id := fun B hB =>
    assignToAbsFracs_ne As _ wit.F_abs B.id fun A hA heq => hfresh A hA ⟨B, hB, heq.symm⟩
  have hF_dag_As : ∀ A ∈ As, F_abs_dag A.id = List.replicate A.entries.length .none :=
    assignToAbsFracs_replicate_none As wit.F_abs hnd_As
  unfold InterpAbsDag at Hdag
  icases Hdag with ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, Hdag_list⟩
  have hcoh_mid : ProjSlotTyCoherent Ω_mid := by
    intro s r τ₁ τ₂ hp₁ hp₂ heq
    have hsub_m : ∀ {τ}, SymStateProjTyAt Ω_mid s r τ → SymStateProjTyAt Ω s r τ := fun hp => by
      rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hreg⟩
      · exact Or.inl ⟨B, habs_mid ▸ hB, e, he, hm⟩
      · rcases hb with h1 | h2 | ⟨B, hB, e, he, h3⟩
        · exact Or.inr ⟨tabs_hasSymBTy_of_containsEnvSymBTy (hmid_envSymB_sub s _ (Or.inl h1)), hreg⟩
        · exact Or.inr ⟨tabs_hasSymBTy_of_containsEnvSymBTy (hmid_envSymB_sub s _ (Or.inr h2)), hreg⟩
        · exact Or.inr ⟨Or.inr (Or.inr ⟨B, habs_mid ▸ hB, e, he, h3⟩), hreg⟩
    exact hcoh_d s r τ₁ τ₂ (hsub_m hp₁) (hsub_m hp₂) heq
  have hmut_mid : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω_mid := by
    intro A₁ hA₁ e₁ he₁ ℓ w_e heq_e hnlb
    obtain ⟨τ₂, hpt, hcomp_Ω, hsl_ok, hty_ok⟩ := hmut_d A₁ (habs_mid ▸ hA₁) e₁ he₁ ℓ w_e heq_e hnlb
    have hcomp_m : loanMutEraseTyCompat Ω_mid ℓ τ₂ = true := by
      -- `loanMutEraseTyCompat` checks `valLoanMutCompat` on `locals`/`anons` and `absLoanMutCompat` on `abs`;
      -- equivalently it iff-characterizes `∀ ty, hasLoanMutAt Ω_mid ℓ ty → ...`, or we check directly via `hasLoanMutAt`:
      -- Wait: let's check `loanMutEraseTyCompat` on `Ω'` (`hbr.hMutEraseCoherent` already holds on `Ω'`!).
      obtain ⟨τ₂', hpt', hcomp', _, _⟩ :=
        hbr.hMutEraseCoherent A₁ (by simp [Ω', SymState.pushAbsList, hA₁]) e₁ he₁ ℓ w_e heq_e hnlb
      have hτ_eq : τ₂' = τ₂ := Option.some.inj (hpt'.symm.trans hpt)
      subst hτ_eq
      simp only [loanMutEraseTyCompat, Bool.and_eq_true, List.all_eq_true] at hcomp' ⊢
      exact ⟨⟨hcomp'.1.1, hcomp'.1.2⟩, fun B hB => hcomp'.2 B (by simp [Ω', SymState.pushAbsList, hB])⟩
    exact ⟨τ₂, hpt, hcomp_m, hsl_ok, fun ty hlm => hty_ok ty (hmid_mutAt_sub ℓ ty hlm)⟩
  have hsr_mid : SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ Ω_mid.allLoans) :=
    ⟨fun k τ₁ τ₂ hact => hsr_d.1 k τ₁ τ₂ (fun ℓ hk => hmid_loans_sub ℓ (hact ℓ hk)),
     fun ℓ e₁ e₂ len hl => hsr_d.2 ℓ e₁ e₂ len (hmid_loans_sub ℓ hl)⟩
  have hsr' : SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ Ω'.allLoans) :=
    ⟨fun k τ₁ τ₂ hact => hsr_d.1 k τ₁ τ₂ (fun ℓ hk => hloans_sub ℓ (hact ℓ hk)),
     fun ℓ e₁ e₂ len hl => hsr_d.2 ℓ e₁ e₂ len (hloans_sub ℓ hl)⟩
  have hcoh_proj' : ProjSlotTyCoherent Ω' :=
    toAbs_projSlotTyCoherent_push hcoh_d habs_mid hto hv_symB_in_Ω hmid_envSymB_sub
  ihave Hdag_mid : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges F_abs_dag Ω_mid env_exec $$ [Hdag_list]
  · unfold InterpAbsDag
    isplitr
    · ipureintro
      exact ⟨EdgeResCtxWF_of_abs_eq habs_mid hwf_c,
        fun e he =>
          let ⟨hs, ⟨P, hP, hp⟩, ⟨C, hC, hc1, hc2⟩⟩ := hwf_e e he
          ⟨hs, ⟨P, habs_mid.symm ▸ hP, hp⟩, ⟨C, habs_mid.symm ▸ hC, hc1, hc2⟩⟩,
        hEnv, hcoh_mid, hmut_mid, hsr_mid,
        fun aid hfr_m => hfr_d aid (fun ⟨B, hB, hid⟩ => hfr_m ⟨B, habs_mid.symm ▸ hB, hid⟩),
        fun ℓ hl => hio_d ℓ (hmid_loans_sub ℓ hl),
        fun B hB => hwu_d B (habs_mid ▸ hB),
        fun B hB => hru_d B (habs_mid ▸ hB)⟩
    rw [habs_mid]
    iapply (BigSepL.bigSepL_mono fun {_} {B} hm => by
      rw [hF_dag_old B (List.mem_of_getElem? hm)]; exact .rfl)
    iexact Hdag_list
  have hwit_ne : Nonempty (CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes) := by
    obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hp6.slotResWitSome; exact ⟨w⟩
  imod (InterpAbsDag_of_toAbsBackSync_ext hbr.hwf_sync hnd_As hfresh_mid hno_child
    hcoh_proj' hbr.hMutEraseCoherent hsr' hwit_ne
    (fun A hA ℓ hℓ => hio_d ℓ (hAs_loans_sub A hA ℓ hℓ)) hF_dag_As TermPost Ψ) $$
    Hdag_mid Hpool Hheld Hwp with
    ⟨%env', %slotRes', %ectx', %sw,
     %⟨hvals', hus', hinj_sw, hsl', hsp', hwit_ne', hsw_io', hect', hedge', _, hsp_inv'⟩,
     Hpool', Hdag_none', Hψ⟩
  icases dsr_interpAbsDag_peek_pure $$ Hdag_none' with ⟨%⟨hwf_c_push, _, _, _, _, _, _, _, _, _⟩, Hdag_none'⟩
  -- Adjust `F_abs_dag` to `F_abs'` on `InterpAbsDag` and advance `InterpAbsShrDagEager` & `CharonExtRetInv`
  let F_abs' := assignToAbsFracs As fs_ab wit.F_abs
  let F_abs_free' := assignToAbsFracs As fs_ab wit.F_abs_free
  let complSyms' := wit.complSyms ++ symBsInToAbsVal v
  obtain ⟨hAs_props, hsum_gen, _, _, hsh_pres⟩ :=
    toAbs_wholeState_conservation_of_midStep wit.S.ownsSnapFn wit.Γ_symB wit.L
      wit.F_loc wit.F_anon wit.F_abs F_hole wit.complSyms
      hto hmid hfresh hnd_As hlen_fs hnp_fs
      (by simpa only [sc.henv_krate] using hsum_v)
  have hF_abs_old : ∀ B ∈ Ω.abs, F_abs' B.id = wit.F_abs B.id ∧ F_abs_free' B.id = wit.F_abs_free B.id :=
    fun B hB =>
      ⟨assignToAbsFracs_ne As fs_ab wit.F_abs B.id fun A hA heq => hfresh A hA ⟨B, hB, heq.symm⟩,
       assignToAbsFracs_ne As fs_ab wit.F_abs_free B.id fun A hA heq => hfresh A hA ⟨B, hB, heq.symm⟩⟩
  -- Extract per-entry lengths from `Hdag_none'` to apply `InterpAbsDag_congr_toAbs_F_abs`
  have hdag_congr :
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt slotRes' wit.U ectx' wit.edges F_abs_dag Ω' env' ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt slotRes' wit.U ectx' wit.edges F_abs' Ω' env' := by
    unfold InterpAbsDag
    iintro ⟨%hpure_d, Hlist_d⟩
    isplitr; · ipureintro; exact hpure_d
    simp only [Ω', SymState.pushAbsList]
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hlist_d with ⟨Hold_d, HAs_d⟩
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hold_d]
    · iapply (BigSepL.bigSepL_mono fun {_} {B} hm => by
        have hB : B ∈ Ω.abs := habs_mid ▸ List.mem_of_getElem? hm
        rw [hF_dag_old B hB, (hF_abs_old B hB).1]; exact .rfl)
      iexact Hold_d
    · iapply (BigSepL.bigSepL_mono fun {_} {A} hm => by
        have hA : A ∈ As := List.mem_of_getElem? hm
        exact OwnAbsDagEntry_congr_fs_len sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB
          wit.S γt slotRes' wit.U ectx' env' wit.edges A
          (by rw [hF_dag_As A hA, List.length_replicate])
          (hAs_props A hA).1.symm)
      iexact HAs_d
  ihave Hdag' := hdag_congr $$ Hdag_none'
  ihave Hshr' := (InterpAbsShrDagEager_pushToAbs sc.env wit.L wit.Γ wit.Γ_symB wit.Γ_symB_free wit.S γt
    hsymBFree wit.shrReqs wit.shrReqsNil wit.F_abs_free Ω Ω_mid As fs_ab habs_mid hfresh hnd_As hlen_fs) $$
    HshrDag Habs_flat
  ihave Hret' := (CharonExtRetInv_of_spWireInv wit.callShrBag.relays wit.extShrRetired (opaqueBag := wit.opaqueSymBBag) hsp_inv') $$ Hret
  ihave Hcomp' := (ComplSymsTokBag_append sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms (symBsInToAbsVal v)).mpr $$
    [Hcomp Hcomp_v]
  · iframe Hcomp Hcomp_v
  -- `EvalSymVal` preservation (`Ω → Ω'`) & `AnonMutPayloads` transport
  have hfind_pres := toAbs_findLoanShr?_push_pres hwf'.partialWF habs_mid hto hsymHole_shr_split
  have hev_exec : ∀ (w : SymVal) (t₀ : SymTy) (a₀ : sc.ctx.carrier t₀),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w t₀ a₀ →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w t₀ a₀ :=
    fun w t₀ a₀ hev =>
      EvalSymVal_congr sc.ctx sc.sglobSig (fun _ => True)
        (fun _ _ _ _ hg => hvals' ▸ hg)
        (fun _ _ _ _ hg => hvals' ▸ hg)
        (fun _ _ _ hst => by simpa [SymState.getStaticLoan?, hstat_eq] using hst)
        (fun _ _ _ _ _ _ _ _ => trivial)
        hfind_pres hev (fun _ _ => trivial)
  ihave HanonMut' := (hAnonMut_fin env' slotRes' hvals' hsl' hev_exec) $$ Hmut_p
  -- Shared-loan ledgers, sidecars, & static reserves
  obtain ⟨ledger', absLedger', localShrSide', absShrSide', hLedTrans, _, _, _, hqret_sub, hlocSide', habsSide', habsSide_char⟩ :=
    localAndAbsShrLedger_migrate_toAbs_p2 wit wit.F_loc wit.F_anon F_abs' complSyms'
      hqret hlocSide habsSide hto hfresh_mid habs_mid hwf'
      hhosted_shr_rev hhosted_shr_kept hshr_in_v hnoRes_snap
      (fun ℓ_p => by rw [sc.henv_krate]; exact hsum_gen wit.S.ownsSnapFn wit.L ℓ_p (fun _ _ => rfl))
      (fun ℓ_r => by unfold stateShrFracSumSym; rw [sc.henv_krate]; exact hsum_gen (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id ℓ_r (fun _ _ => rfl))
      (fun ℓ_root ℓ_phys hsh => by rw [sc.henv_krate] at hsh ⊢; exact hsh_pres ℓ_root ℓ_phys hsh)
  icases hLedTrans $$ [Hled HabsLed] with ⟨Hled_n, Habs_n⟩
  · iframe Hled HabsLed
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglobSig) :=
    transportStaticReserve wit.statRes (fun ℓ => by simp [SymState.crateStaticView, SymState.getStaticLoan?, hstat_eq])
  obtain ⟨dynStatRes', hDyn'⟩ := wit.dynStatRes.transport_congr
    (fun _ _ hst _ => by simpa [SymState.getStaticLoan?, hstat_eq] using hst)
    (fun _ _ _ => rfl) (fun _ d _ => d.hpin)
    (fun _ d _ => by rw [hvals']; exact d.hstat)
  ihave Hstat_n := (show wit.statRes.inv ⊢@{IProp GF} statRes'.inv from .rfl) $$ Hstat
  ihave Hdyn_n := hDyn' $$ Hdyn
  -- `SymBLeafCoherent` & `SymEnvCoherence` on `Ω'`
  have hΩ'_allSyms : ∀ s ∈ Ω'.allSyms, s ∈ Ω.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs
    rcases hs with ⟨y, w', hy, hc⟩ | ⟨u', w', hu', hc⟩ | ⟨B, hB, hBc⟩
    · exact hmid_syms_sub s ((mem_allSyms_iff_containsSym Ω_mid s).mpr (Or.inl ⟨y, w', hy, hc⟩))
    · exact hmid_syms_sub s ((mem_allSyms_iff_containsSym Ω_mid s).mpr (Or.inr (Or.inl ⟨u', w', hu', hc⟩)))
    · simp only [Ω', SymState.pushAbsList, habs_mid, List.mem_append] at hB
      rcases hB with hB₀ | hBA
      · exact (mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inr ⟨B, hB₀, hBc⟩))
      · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hBc
        exact symHole_read?_containsSym_mem_allSyms hread_v (toAbs_containsSym_imp hto B hBA e he hce)
  have hsub_symB : ∀ σ₀, Ω'.containsSymB σ₀ → Ω.containsSymB σ₀ := fun σ₀ hcs => by
    rcases hcs with ⟨y, w', hy, hbw⟩ | ⟨u', w', hu', hbw⟩ | ⟨B, hB, hBb⟩
    · exact hmid_symB_sub σ₀ (Or.inl ⟨y, w', hy, hbw⟩)
    · exact hmid_symB_sub σ₀ (Or.inr ⟨u', w', hu', hbw⟩)
    · simp only [Ω', SymState.pushAbsList, habs_mid, List.mem_append] at hB
      rcases hB with hB₀ | hBA
      · exact Or.inr (Or.inr ⟨B, hB₀, hBb⟩)
      · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hBb
        have hv_sb : v.containsSymB σ₀ = true := by
          cases e with
          | projBorrows s τ_b R =>
            simp only [AbsProjEntry.containsSymB, beq_iff_eq] at hce; subst hce
            obtain ⟨r₀, _, rfl⟩ : ∃ r₀ ∈ τ_b.projRegions, R = [r₀] := by
              have hm : toAbsProjEntryMentionsProj σ₀ (R.headD .erased) τ_b (.projBorrows σ₀ τ_b R) := by
                cases hR : R with
                | nil => exact False.elim (toAbs_no_empty_projBorrows hto B hBA (hR ▸ he))
                | cons r₀ _ => simp [toAbsProjEntryMentionsProj]
              obtain ⟨r₀, hr_in, hEq⟩ := (toAbs_noProjLoans_or_symProj.1 hto) B hBA _ he hm
              cases hEq; exact ⟨r₀, hr_in, rfl⟩
            rcases ‹∃ r₀ ∈ τ_b.projRegions, R = [r₀]› with ⟨r₀, hr₀, rfl⟩
            exact os_containsSymB_of_symValContains (toAbs_symBTy_mem_imp hto B hBA _ he (Or.inl ⟨r₀, rfl, hr₀⟩))
          | borrowMut ℓ' w' | loanShr ℓ' w' =>
            dsimp only [AbsProjEntry.containsSymB] at hce
            have hex : ∃ τ_b, SymValContainsSymBTy σ₀ τ_b w' := by
              induction w' using SymVal.ind with
              | symB s t => simp only [SymVal.containsSymB, beq_iff_eq] at hce; subst hce; exact ⟨t, .symB⟩
              | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
                obtain ⟨t, ht⟩ := ih (by simpa [SymVal.containsSymB] using hce)
                exact ⟨t, by first | exact .box ht | exact .borrowMut ht | exact .loanShr ht⟩
              | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
                simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hce
                rcases hce with ⟨f, hf, hcf⟩; obtain ⟨t, ht⟩ := ih f hf hcf
                exact ⟨t, by first | exact .tuple hf ht | exact .variant hf ht | exact .array hf ht | exact .slice hf ht⟩
              | _ => simp [SymVal.containsSymB] at hce
            obtain ⟨τ_b, htw⟩ := hex
            first
            | exact os_containsSymB_of_symValContains (toAbs_symBTy_mem_imp hto B hBA _ he (Or.inr ⟨ℓ', w', Or.inl rfl, htw⟩))
            | exact os_containsSymB_of_symValContains (toAbs_symBTy_mem_imp hto B hBA _ he (Or.inr ⟨ℓ', w', Or.inr rfl, htw⟩))
          | _ => simp [AbsProjEntry.containsSymB] at hce
        cases h_v with
        | localHole x₀ C₀ =>
          simp only [SymHole.read?] at hread_v; cases hx₀ : Ω.getLocal? x₀ <;> simp [hx₀] at hread_v
          rename_i sl₀; cases sl₀ <;> simp at hread_v; obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread_v
          exact Or.inl ⟨x₀, _, hx₀, (mem_symBsInVal_iff σ₀ _).mp ((mem_symBsInVal_plug C₀ v σ₀).mpr (Or.inr ((mem_symBsInVal_iff σ₀ v).mpr hv_sb)))⟩
        | anonHole u₀ C₀ =>
          simp only [SymHole.read?] at hread_v; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hread_v
          obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread_v
          exact Or.inr (Or.inl ⟨u₀, _, hu₀, (mem_symBsInVal_iff σ₀ _).mp ((mem_symBsInVal_plug C₀ v σ₀).mpr (Or.inr ((mem_symBsInVal_iff σ₀ v).mpr hv_sb)))⟩)
  have hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω' wit.Γ wit.Γ_symB wit.vals_symB env' :=
    ⟨fun s hs τ₀ => hvals' ▸ hsbLeaf.1 s (hΩ'_allSyms s hs) τ₀,
     fun ℓ t hst => hvals' ▸ hsbLeaf.2.1 ℓ t (by simpa [SymState.getStaticLoan?, hstat_eq] using hst),
     fun σ₀ e hσ₀ hg => hsbLeaf.2.2 σ₀ e (hsub_symB σ₀ hσ₀) hg⟩
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω' wit.Γ wit.Γ_symB wit.S wit.L env' wit.vals_symB wit.extShrLoans := by
    have hstat_ghost : ∀ ℓ ty_s, (Ω.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ = some ty_s →
        (Ω'.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ = some ty_s := fun ℓ ty_s hst => by
      cases h0 : Ω.getStaticLoan? ℓ with
      | some ty₀ =>
        rw [SymState.withGhostStaticLoans_getStaticLoan?_preserved Ω wit.extShrLoans h0] at hst; cases hst
        exact SymState.withGhostStaticLoans_getStaticLoan?_preserved Ω' wit.extShrLoans (by simpa [SymState.getStaticLoan?, hstat_eq] using h0)
      | none =>
        cases hext0 : wit.extShrLoans[ℓ]? with
        | none => rw [SymState.withGhostStaticLoans_getStaticLoan?_none Ω wit.extShrLoans h0 hext0] at hst; cases hst
        | some ty₀ =>
          rw [SymState.withGhostStaticLoans_getStaticLoan?_of_mem Ω wit.extShrLoans h0 hext0] at hst; cases hst
          exact SymState.withGhostStaticLoans_getStaticLoan?_of_mem Ω' wit.extShrLoans (by simpa [SymState.getStaticLoan?, hstat_eq] using h0) hext0
    have hev_ghost : ∀ {w : SymVal} {t₀ : SymTy} {a₀ : sc.ctx.carrier t₀},
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB w t₀ a₀ →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) wit.vals_symB w t₀ a₀ :=
      fun hev =>
        EvalSymVal_congr sc.ctx sc.sglobSig (fun _ => True)
          (fun _ _ _ _ hg => hg) (fun _ _ _ _ hg => hg)
          (fun ℓ ty_s _ hst => hstat_ghost ℓ ty_s hst)
          (fun _ _ _ _ _ _ _ _ => trivial)
          (fun ℓ snap t_l hfl ht hrd => by
            rw [SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff _ _ _ ht] at hfl
            rw [SymState.withGhostStaticLoans_readTarget_read? _ _ ht] at hrd
            obtain ⟨t', hfl', ht', hrd'⟩ := hfind_pres ℓ snap t_l hfl ht hrd
            exact ⟨t', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff _ _ _ ht').mpr hfl', ht',
              (SymState.withGhostStaticLoans_readTarget_read? _ _ ht').trans hrd'⟩)
          hev (fun _ _ => trivial)
    refine
      { staticSigValid := fun gid entry hg => by simpa [StaticGlobalSigValid, SymState.getStaticLoan?, hstat_eq] using hcoh.staticSigValid gid entry hg
        staticLoansWf := by simpa [SymState.getStaticLoan?, hstat_eq] using hcoh.staticLoansWf
        symCoherent := fun s τ' hc => ?_
        symBCoherent := fun s τ' hc => ?_
        symBPlainSymCoherent := fun σ₀ e s τ₀ hc hg hs => hs.elim ((hsbLeaf'.2.2 σ₀ e hc hg).1 s τ₀) ((hsbLeaf'.2.2 σ₀ e hc hg).2 s τ₀)
        symBInnerCoherent := fun σ₀ e hσ₀ hg =>
          SymBInnerCoherent_congr (fun _ => True) (fun _ _ _ _ hev => hev_ghost hev) e.inner e.valSym e.origTy (fun _ _ => trivial)
            (hcoh.symBInnerCoherent σ₀ e (hsub_symB σ₀ hσ₀) hg)
        pinCoherent := fun ℓ_root snap H₀ ah₀ w₀ u₀ ⟨h', hh'⟩ hpin => ?_
        sglobCoherent := hcoh.sglobCoherent
        shrLoanSnapEval := fun ℓ ty_b τ hc' heq hcar => ?_
        resLoanSnapEval := fun ℓ ty_b τ hc' heq hcar => ?_ }
    · have hc0 : SymStateContainsEnvSymTy Ω s τ' := by
        rcases hc with h1 | h2 | ⟨B, hB, hBe⟩
        · exact hmid_envSym_sub s τ' (Or.inl h1)
        · exact hmid_envSym_sub s τ' (Or.inr h2)
        · simp only [Ω', SymState.pushAbsList, habs_mid, List.mem_append] at hB
          rcases hB with hB₀ | hBA
          · exact Or.inr (Or.inr ⟨B, hB₀, hBe⟩)
          · exact symHole_read?_containsEnvSymTy hread_v (toAbs_containsEnvSymTy_imp hto ⟨B, hBA, hBe⟩)
      rw [hvals']; exact hcoh.symCoherent s τ' hc0
    · have hc0 : SymStateContainsEnvSymBTy Ω s τ' := by
        rcases hc with h1 | h2 | ⟨B, hB, hBe⟩
        · exact hmid_envSymB_sub s τ' (Or.inl h1)
        · exact hmid_envSymB_sub s τ' (Or.inr h2)
        · simp only [Ω', SymState.pushAbsList, habs_mid, List.mem_append] at hB
          rcases hB with hB₀ | hBA
          · exact Or.inr (Or.inr ⟨B, hB₀, hBe⟩)
          · rcases hBe with ⟨ℓ', w', hm, hw⟩ | ⟨ℓ', w', hm, hw⟩
            · exact hv_symB_in_Ω s τ' (toAbs_symBTy_mem_imp hto B hBA _ hm (Or.inr ⟨ℓ', w', Or.inl rfl, hw⟩))
            · exact hv_symB_in_Ω s τ' (toAbs_symBTy_mem_imp hto B hBA _ hm (Or.inr ⟨ℓ', w', Or.inr rfl, hw⟩))
      rw [hvals']
      rcases hcoh.symBCoherent s τ' hc0 with
        ⟨e, al, heq, hgB, heqo, hgv, hev⟩ | ⟨el, len, e, asl, aarr, heq, rfl, heqo, hgB, hsl, harr, hlen, hca, hev⟩
      · exact Or.inl ⟨e, al, heq, hgB, heqo, hgv, hev_ghost hev⟩
      · exact Or.inr ⟨el, len, e, asl, aarr, heq, rfl, heqo, hgB, hsl, harr, hlen, hca, hev_ghost hev⟩
    · have hh_m : h'.read? Ω_mid = some (.loanShr ℓ_root snap) := by cases h' <;> exact hh'
      obtain ⟨h₀, hh₀⟩ := hhosted_shr_mid_rev ℓ_root snap h' hh_m
      obtain ⟨τ_s, hres_s, a_s, hbr_s, hev_s⟩ := hcoh.pinCoherent ℓ_root snap H₀ ah₀ w₀ u₀ ⟨h₀, hh₀⟩ hpin
      exact ⟨τ_s, hres_s, a_s, hbr_s, hev_exec snap τ_s a_s hev_s⟩
    · have hc0 : (∃ x w', Ω.getLocal? x = some (.live w') ∧ symValContainsBorrowShrTy ℓ ty_b w') ∨
          (∃ u w', Ω.getAnon? u = some w' ∧ symValContainsBorrowShrTy ℓ ty_b w') ∨
          (∃ B ∈ Ω.abs, (.borrowShr ℓ ty_b ∈ B.entries) ∨
            (∃ ℓ' w', .loanShr ℓ' w' ∈ B.entries ∧ symValContainsBorrowShrTy ℓ ty_b w') ∨
            (∃ ℓ' w', .borrowMut ℓ' w' ∈ B.entries ∧ symValContainsBorrowShrTy ℓ ty_b w')) := by
        rcases hc' with h1 | h2 | ⟨B, hB, h3⟩
        · exact (hmid_shrTy_sub ℓ ty_b (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl)
        · exact (hmid_shrTy_sub ℓ ty_b (Or.inr h2)).elim Or.inl (Or.inr ∘ Or.inl)
        · simp only [Ω', SymState.pushAbsList, habs_mid, List.mem_append] at hB
          rcases hB with hB₀ | hBA
          · exact Or.inr (Or.inr ⟨B, hB₀, h3⟩)
          · have hv_shr := toAbs_borrowShrTy_mem_imp.1 hto ⟨B, hBA, h3⟩
            cases h_v with
            | localHole x₀ C₀ =>
              simp only [SymHole.read?] at hread_v; cases hx₀ : Ω.getLocal? x₀ <;> simp [hx₀] at hread_v
              rename_i sl₀; cases sl₀ <;> simp at hread_v; obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread_v
              exact Or.inl ⟨x₀, _, hx₀, symValContainsBorrowShrTy_plug_fwd v hv_shr C₀⟩
            | anonHole u₀ C₀ =>
              simp only [SymHole.read?] at hread_v; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hread_v
              obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread_v
              exact Or.inr (Or.inl ⟨u₀, _, hu₀, symValContainsBorrowShrTy_plug_fwd v hv_shr C₀⟩)
      rcases hcoh.shrLoanSnapEval ℓ ty_b τ hc0 heq hcar with ⟨t_loan, snap, hfl, ht, hrd, a_snap, hev⟩ | hst | ⟨ty_s, a_st, hst, hnot, hget, heq_reg, hcar'⟩
      · obtain ⟨t', hfl', ht', hrd'⟩ := hfind_pres ℓ snap t_loan hfl ht hrd
        exact Or.inl ⟨t', snap, hfl', ht', hrd', a_snap, hev_exec snap τ a_snap hev⟩
      · exact Or.inr (Or.inl hst)
      · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, hstat_eq] using hst, hnot, hvals' ▸ hget, heq_reg, hcar'⟩)
    · have hc0 := hmid_resTy_sub ℓ ty_b hc'
      obtain ⟨t_loan, snap, hfl, ht, hrd, a_snap, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ hc0 heq hcar
      obtain ⟨t', hfl', ht', hrd'⟩ := hfind_pres ℓ snap t_loan hfl ht hrd
      exact ⟨t', snap, hfl', ht', hrd', a_snap, hev_exec snap τ a_snap hev⟩
  -- `ExtRootLoanMapInj`, `CharonWireCoherent`, `AllShrRefLoansPinned`, `UnsizeReadyInv`, `fAbsFreeCoherent`, & 20-conjunct assembly
  have hext_mut_rev : ∀ ℓ, ExtMutInState sc.ext Ω' ℓ → ExtMutInState sc.ext Ω ℓ := fun ℓ ⟨hext, hbm⟩ => by
    refine ⟨hext, ?_⟩
    rcases hbm with h1 | h2 | ⟨B, hB, hBb⟩
    · exact hmid_bm_sub ℓ (Or.inl h1)
    · exact hmid_bm_sub ℓ (Or.inr h2)
    · simp only [Ω', SymState.pushAbsList, habs_mid, List.mem_append] at hB
      rcases hB with hB₀ | hBA
      · exact Or.inr (Or.inr ⟨B, hB₀, hBb⟩)
      · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hBb
        have hv_bm : v.containsBorrowMut ℓ = true := (mem_mutBorrowsInVal_iff ℓ v).mp (List.count_pos_iff.mp (by
          rw [← (ToAbs.counts hto).2.1 ℓ]
          exact List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨B, hBA, (mem_mutBorrowsInAbs_iff ℓ B).mpr ⟨e, he, hce⟩⟩)))
        cases h_v with
        | localHole x₀ C₀ =>
          simp only [SymHole.read?] at hread_v; cases hx₀ : Ω.getLocal? x₀ <;> simp [hx₀] at hread_v
          rename_i sl₀; cases sl₀ <;> simp at hread_v; obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread_v
          exact Or.inl ⟨x₀, _, hx₀, (mem_mutBorrowsInVal_iff ℓ _).mp ((mem_mutBorrowsInVal_plug C₀ v ℓ).mpr (Or.inr ((mem_mutBorrowsInVal_iff ℓ v).mpr hv_bm)))⟩
        | anonHole u₀ C₀ =>
          simp only [SymHole.read?] at hread_v; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hread_v
          obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread_v
          exact Or.inr (Or.inl ⟨u₀, _, hu₀, (mem_mutBorrowsInVal_iff ℓ _).mp ((mem_mutBorrowsInVal_plug C₀ v ℓ).mpr (Or.inr ((mem_mutBorrowsInVal_iff ℓ v).mpr hv_bm)))⟩)
  have hinj' : ExtRootLoanMapInj sc.ext Ω' sc.sglob wit.L :=
    extRootLoanMapInj_of_toAbs_push hinj habs_mid hstat_mid hto
      hhosted_shr_rev hhosted_mut_rev hext_mut_rev hshr_in_v
  have hwire' : CharonWireCoherent Ω' env'.innerOrigin ectx' :=
    hbr.hWireAfter env' ectx' sw hinj_sw hsw_io' hect' hwf_c hwf_c_push
  have hv_pin_in_Ω : ∀ ℓ, (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) →
      (wit.S.get? (wit.L ℓ)).isSome = true := fun ℓ hlr => by
    cases h_v with
    | localHole x₀ C₀ =>
      simp only [SymHole.read?] at hread_v; cases hx₀ : Ω.getLocal? x₀ <;> simp [hx₀] at hread_v
      rename_i sl₀; cases sl₀ <;> simp at hread_v; obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread_v
      exact hpin_all.1 x₀ _ hx₀ ℓ (hlr.imp
        (fun hs => (mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug C₀ v ℓ).mpr (Or.inr ((mem_shrLoansInVal_iff ℓ v).mpr hs))))
        (fun hr => by
          rcases Bool.or_eq_true.mp (by simpa [SymVal.containsBorrowShrRes] using hr) with hs | hrs
          · exact SymVal.containsBorrowShrRes_of_containsBorrowShr ((mem_shrBorrowsInVal_iff ℓ _).mp ((mem_shrBorrowsInVal_plug C₀ v ℓ).mpr (Or.inr ((mem_shrBorrowsInVal_iff ℓ v).mpr hs))))
          · exact SymVal.containsBorrowShrRes_of_containsBorrowRes ((mem_resBorrowsInVal_iff ℓ _).mp ((mem_resBorrowsInVal_plug C₀ v ℓ).mpr (Or.inr ((mem_resBorrowsInVal_iff ℓ v).mpr hrs))))))
    | anonHole u₀ C₀ =>
      simp only [SymHole.read?] at hread_v; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hread_v
      obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread_v
      exact hpin_all.2.1 u₀ _ hu₀ ℓ (hlr.imp
        (fun hs => (mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug C₀ v ℓ).mpr (Or.inr ((mem_shrLoansInVal_iff ℓ v).mpr hs))))
        (fun hr => by
          rcases Bool.or_eq_true.mp (by simpa [SymVal.containsBorrowShrRes] using hr) with hs | hrs
          · exact SymVal.containsBorrowShrRes_of_containsBorrowShr ((mem_shrBorrowsInVal_iff ℓ _).mp ((mem_shrBorrowsInVal_plug C₀ v ℓ).mpr (Or.inr ((mem_shrBorrowsInVal_iff ℓ v).mpr hs))))
          · exact SymVal.containsBorrowShrRes_of_containsBorrowRes ((mem_resBorrowsInVal_iff ℓ _).mp ((mem_resBorrowsInVal_plug C₀ v ℓ).mpr (Or.inr ((mem_resBorrowsInVal_iff ℓ v).mpr hrs))))))
  have hpin_all' : AllShrRefLoansPinned Ω' wit.Γ_symB wit.S wit.L (ledger'.entries.map (·.snap)) complSyms' := by
    refine ⟨fun y w' hy ℓ hlr => hmid_pin_sub ℓ (Or.inl ⟨y, w', hy, hlr⟩),
      fun u' w' hu' ℓ hlr => hmid_pin_sub ℓ (Or.inr ⟨u', w', hu', hlr⟩),
      fun B hB e he ℓ hlr => ?_,
      fun σ' e' hc' hg' => ?_,
      fun sn' hsn' ℓ hlr => ?_⟩
    · simp only [Ω', SymState.pushAbsList, habs_mid, List.mem_append] at hB
      rcases hB with hB₀ | hBA
      · exact hpin_all.2.2.1 B hB₀ e he ℓ hlr
      · exact hv_pin_in_Ω ℓ ((toAbs_counts_implies hto).2.1 ℓ ⟨B, hBA, e, he, hlr⟩)
    · refine hpin_all.2.2.2.1 σ' e' ?_ hg'
      rcases hc' with hcs | hcomp_m
      · exact Or.inl (hsub_symB σ' hcs)
      · rcases List.mem_append.mp hcomp_m with hm₀ | hm_v
        · exact Or.inr hm₀
        · have hv_sb := symBsInToAbsVal_containsSymB σ' v hm_v
          left
          cases h_v with
          | localHole x₀ C₀ =>
            simp only [SymHole.read?] at hread_v; cases hx₀ : Ω.getLocal? x₀ <;> simp [hx₀] at hread_v
            rename_i sl₀; cases sl₀ <;> simp at hread_v; obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread_v
            exact Or.inl ⟨x₀, _, hx₀, (mem_symBsInVal_iff σ' _).mp ((mem_symBsInVal_plug C₀ v σ').mpr (Or.inr ((mem_symBsInVal_iff σ' v).mpr hv_sb)))⟩
          | anonHole u₀ C₀ =>
            simp only [SymHole.read?] at hread_v; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hread_v
            obtain rfl := SymValCtx.extract?_eq_some_iff.mp hread_v
            exact Or.inr (Or.inl ⟨u₀, _, hu₀, (mem_symBsInVal_iff σ' _).mp ((mem_symBsInVal_plug C₀ v σ').mpr (Or.inr ((mem_symBsInVal_iff σ' v).mpr hv_sb)))⟩)
    · rw [List.mem_map] at hsn'; rcases hsn' with ⟨e', he', rfl⟩
      exact hpin_all.2.2.2.2 e'.snap (hqret_sub e' he').2 ℓ hlr
  have huns' : UnsizeReadyInv sc.ctx slotRes' wit.L wit.U Ω' :=
    UnsizeReadyInv_congr_loan hsl' hbr.hUnsizeReady
  have hfAbsFree' : CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' wit.callShrBag :=
    CallShrWandsBag_fAbsFreeCoherent_pushAbsList_p2 hfAbsFree habs_mid
      (fun ℓ hl => (mem_allLoans_iff_containsLoan Ω ℓ).mp (hloans_sub ℓ ((mem_allLoans_iff_containsLoan Ω' ℓ).mpr hl)))
      hfresh hF_abs_old
      (fun A hA =>
        have hFA_eq : F_abs_free' A.id = F_abs' A.id := by
          have haux : ∀ (Bs : List RegionAbs) (fs : List AbsEntryFrac) (F₁ F₂ : AbsId → List AbsEntryFrac),
              (Bs.map RegionAbs.id).Nodup → ∀ X ∈ Bs, assignToAbsFracs Bs fs F₁ X.id = assignToAbsFracs Bs fs F₂ X.id := by
            intro Bs; induction Bs with
            | nil => intro _ _ _ _ _ h; cases h
            | cons Y Bs ih =>
              intro fs F₁ F₂ hnd X hX; rw [List.map_cons, List.nodup_cons] at hnd
              simp only [assignToAbsFracs]
              rcases List.mem_cons.mp hX with rfl | htl
              · rw [assignToAbsFracs_ne Bs _ _ X.id (fun Z hZ he => hnd.1 (he ▸ List.mem_map_of_mem hZ)),
                    assignToAbsFracs_ne Bs _ _ X.id (fun Z hZ he => hnd.1 (he ▸ List.mem_map_of_mem hZ))]
                simp
              · exact ih (fs.drop Y.entries.length) _ _ hnd.2 X htl
          exact haux As fs_ab wit.F_abs_free wit.F_abs hnd_As A hA
        ⟨(hAs_props A hA).2, hFA_eq, (hAs_props A hA).1⟩)
  have hextPin' := hExtPin slotRes' ectx' F_abs'
    (fun ℓ _ => hsl' ℓ) hsp' hedge'
    (fun id hne => assignToAbsFracs_ne As fs_ab wit.F_abs id hne)
    (fun A hA => (hAs_props A hA).1)
  let slotResWit' : Option (CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt slotRes') :=
    some (Classical.choice hwit_ne')
  have hp6_fields :
      slotResWit'.isSome = true ∧
      (∀ e' ∈ ledger'.entries, SymTyAppCompat sc.env e'.τ_snap (TyApp.ofPoly sc.env.hκ.toInstCtx e'.polyTy)) ∧
      AbsShrSidecarStateAligned Ω' wit.L wit.Γ wit.Γ_symB wit.S absShrSide' ∧
      CharonEndableFlatMutResolvable sc Ω' ∧
      OpaqueSymBBagCoherent sc Ω' llbcLoc' llbcAnon' wit.opaqueSymBBag := by
    refine ⟨rfl,
      fun e' he' => by
        obtain ⟨e, he, hτ, hp⟩ := (hqret_sub e' he').2.2
        rw [hτ, hp]; exact hp6.ledgerPolyCompat e he,
      fun B hB ℓ sn hsn s hs hsr => ?_,
      fun B hB hce ℓ₀ v₀ ty₀ hm => ?_,
      ⟨hop_mid.1, fun e he =>
        let ⟨hid, ⟨h₀, hr₀⟩, hu⟩ := hop_mid.2 e he
        ⟨hid, ⟨h₀, by cases h₀ <;> exact hr₀⟩, fun h' τ' hr' => hu h' τ' (by cases h' <;> exact hr')⟩⟩⟩
    · simp only [Ω', SymState.pushAbsList, habs_mid, List.mem_append] at hB
      rcases hB with hB₀ | hBA
      · rcases habsSide_char s hs with ⟨hs_old, _⟩ | ⟨e, _, _, he_root, _⟩
        · exact hp6.absShrAligned B hB₀ ℓ sn hsn s hs_old hsr
        · exact False.elim (hinj.symAbsPhysDisj ℓ ℓ (by rw [← hsr, he_root]; exact e.hosted) ⟨B, hB₀, sn, hsn⟩ rfl)
      · rcases habsSide_char s hs with ⟨_, hno_As⟩ | ⟨e, _, _, he_root, hs_snap, hs_pin, hL₀, hΓ₀, hΓB₀, hS₀⟩
        · exact False.elim (hno_As B hBA sn (hsr.symm ▸ hsn))
        · obtain ⟨C_sub, hC_sub⟩ := toAbs_loanShr_mem_extract hto B hBA hsn
          have hh_v_sn : (h_v.comp C_sub).read? Ω = some (.loanShr ℓ sn) := by
            cases h_v with
            | localHole x₀ C₀ =>
              simp only [SymHole.comp, SymHole.read?] at hread_v ⊢
              cases hx₀ : Ω.getLocal? x₀ <;> simp [hx₀] at hread_v ⊢; rename_i sl₀; cases sl₀ <;> simp at hread_v ⊢
              rw [SymValCtx.extract?_comp, hread_v, Option.bind_some]; exact hC_sub
            | anonHole u₀ C₀ =>
              simp only [SymHole.comp, SymHole.read?] at hread_v ⊢
              cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hread_v ⊢
              rw [SymValCtx.extract?_comp, hread_v, Option.bind_some]; exact hC_sub
          have he_ℓ : e.ℓ_root = ℓ := he_root.symm.trans hsr
          have hsn_eq : e.snap = sn :=
            findLoanShr?_unique_of_uniqueLoanDefs hwf.partialWF.uniqueLoanDefs (he_ℓ ▸ e.hosted.choose_spec) hh_v_sn
          obtain ⟨hno_sb, hnl_sn, hnm_sn, hown_nb⟩ := hbr.hAbsShrSnapAligned B hBA ℓ sn hsn
          refine ⟨hs_snap.trans hsn_eq, hno_sb, fun _ => ⟨hnl_sn, hnm_sn, fun hown => ?_,
            fun _ _ => by rw [hL₀],
            fun _ _ => by rw [hΓ₀],
            fun _ _ => by rw [hΓB₀],
            fun _ _ => by rw [hL₀, hS₀]⟩⟩
          exact hown_nb ⟨s.pin, by rw [← he_ℓ, e.hL, hs_pin]; exact e.hS, hown⟩
    · simp only [Ω', SymState.pushAbsList, habs_mid, List.mem_append] at hB
      rcases hB with hB₀ | hBA
      · exact hp6.endableFlatMut B hB₀ hce ℓ₀ v₀ ty₀ hm
      · exact hbr.hEndableFlatMut B hBA hce ℓ₀ v₀ ty₀ hm
  have hbody_step := CharonStateInterpBody_pushAbsList_p2 sc γt γf fr Ω Ω_mid env_exec env' As wit
    F_abs' F_abs_free' wit.shrReqs wit.shrReqsNil wit.Γ wit.Γ_symB wit.Γ_symB_free wit.vals_symB complSyms'
    wit.F_loc wit.F_anon wit.anonTy? wit.anonApp? llbcLoc' llbcAnon' slotRes' ectx'
    (fun _ => []) localShrSide' absShrSide' wit.callShrBag
    wit.callShrBagRetPinned wit.callShrBagParkedPinned wit.callShrSubpinsPinned
    ledger' absLedger' statRes' dynStatRes' extPin hwf' hcoh' hinj'
    ⟨hwire', hpin_all', huns', hsbLeaf',
      fun e' he' => (hqret_sub e' he').1,
      hlocSide', habsSide', hsymBFree, hfAbsFree', hextPin'⟩
    slotResWit' hp6_fields
  have hloc_push :
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc' Ω_mid =
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc' Ω' := rfl
  have han_push :
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon' Ω_mid =
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon' Ω' := rfl
  have hpoly_push :
      OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' Ω_mid =
      OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' Ω' := rfl
  rw [hloc_push] at Hloc_m; rw [han_push] at Han_m; rw [hpoly_push] at Hpoly_m
  ihave ⟨%wit', Hbody'⟩ := hbody_step $$
    [Hsglob Hloc_m Han_m Hpoly_m HanonMut' Hbdp' Hdag' Hshr' Hbag Hled_n Habs_n Hstat_n Hdyn_n Hcomp' Hlb Hret']
  · iframe Hsglob Hloc_m Han_m Hpoly_m HanonMut' Hbdp' Hdag' Hshr' Hbag Hled_n Habs_n Hstat_n Hdyn_n Hcomp' Hlb Hret'
  imodintro
  iexists env'
  isplitl [Hpool']; · iexact Hpool'
  isplitl [Hbody']
  · iapply (CharonStateInterp_intro wit'); iexact Hbody'
  · iexact Hψ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Any `.loanShr ℓ _` still hosted at a `SymHole` in `Ω_mid.pushAbsList As` (`UniqueLoanDefs`)
    cannot also occur inside `v` (`ToAbs krate opaqueAdts v As`). -/
theorem tabs_hosted_shr_push_not_in_v {opaqueAdts : List TypeDeclId}
    {Ω_mid : SymState} {v : SymVal} {As : List RegionAbs} {ℓ : LLBC.Loan}
    (hu' : (Ω_mid.pushAbsList As).UniqueLoanDefs)
    (hto : ToAbs krate opaqueAdts v As)
    (hhost : SymHoleHostedLoanShr (Ω_mid.pushAbsList As) ℓ) :
    v.containsLoanShr ℓ = false := by
  let Ω' := Ω_mid.pushAbsList As
  have hat := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω').mp hu' ℓ
  have hc_all := SymState.count_allLoanDefs_eq Ω' ℓ
  simp only [SymState.AtMostOneLoanDef] at hat
  obtain ⟨h', sn, hr'⟩ := hhost
  have hpos_sym : 1 ≤ (Ω'.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ +
      (Ω'.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ := by
    cases h' with
    | localHole x C =>
      simp only [SymHole.read?] at hr'; cases hx : Ω'.getLocal? x <;> simp [hx] at hr'
      rename_i sl; cases sl <;> simp at hr'; rename_i w
      have h1 := tabs_count_shrLoansInVal_extract?_pos C w hr'
      have h2 := tabs_count_le_flatMap_of_mem (fun p : LocalId × LocalSlot => p.2.shrLoans)
        ((Ω'.getLocal?_eq_some_iff_mem_toList x (.live w)).mp hx) ℓ
      have hsl : (LocalSlot.live w).shrLoans = shrLoansInVal w := rfl
      dsimp only at h2; rw [hsl] at h2; omega
    | anonHole u C =>
      simp only [SymHole.read?] at hr'; cases hu : Ω'.getAnon? u <;> simp [hu] at hr'; rename_i w
      have h1 := tabs_count_shrLoansInVal_extract?_pos C w hr'
      have h2 := tabs_count_le_flatMap_of_mem (fun p : LLBC.Unnamed × SymVal => shrLoansInVal p.2)
        ((Ω'.getAnon?_eq_some_iff_mem_toList u w).mp hu) ℓ
      dsimp only at h2; omega
  apply Bool.eq_false_iff.mpr; intro hcv
  have hpos_v : 1 ≤ (shrLoansInVal v).count ℓ :=
    List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr hcv)
  rw [(ToAbs.counts hto).2.2.1 ℓ] at hpos_v
  have habs_le : (As.flatMap shrLoansInAbs).count ℓ ≤ (Ω'.abs.flatMap shrLoansInAbs).count ℓ := by
    simp only [Ω', SymState.pushAbsList, List.flatMap_append, List.count_append]; omega
  omega

end ToAbsPushCore


/-! ## Section 3: `anonToAbs` Soundness (`AnonToAbsBridge`, `CharonStateInterp_anonToAbs{_withExtPin}`, `anonToAbs_lupd1_of_ext`) -/

section AnonToAbsSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Semantic bridge for `StateRelStepRel.anonToAbs` (`Ω.getAnon? u = some v`,
    `Ω → (Ω.eraseAnon u).pushAbsList As`), instantiated AFTER `toAbs_peek_body_pure` (`[P1-B159-2]`). -/
structure AnonToAbsBridge
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (u : LLBC.Unnamed) (v : SymVal) (As : List RegionAbs)
    (xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)) where
  push : ToAbsPushBridge sc γt Ω (Ω.eraseAnon u) env_exec wit v As xf
  extract :
    iprop(OwnAnonSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon u v ∗
      OwnAnonPolySlot sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon u v ∗
      AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
        wit.anonTy? wit.placePin Ω env_exec wit.anonApp? u v (wit.llbcAnon u)) ⊢@{IProp GF}
    ToAbsExtractedResources sc γt Ω env_exec wit (wit.F_anon u) v As

/-- Full 20-conjunct Phase-2 soundness of `StateRelStepWithEnv.anonToAbs` preserving `extPin`. -/
theorem CharonStateInterp_anonToAbs_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {u : LLBC.Unnamed} {v : SymVal} {regions : List RegionVar} {As : List RegionAbs}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hlook : Ω.getAnon? u = some v)
    (hnoErased : regions.all (· != .erased) = true)
    (htoAbs : ToAbs krate sc.opaqueAdts v As)
    (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hbr : ∀ wit : CharonStateWit sc γt Ω env_exec,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L →
      CharonWireCoherent Ω env_exec.innerOrigin wit.ectx →
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω →
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec →
      HiEnvEraseCoherent sc.env sc.ctx sc.bridge →
      ProjSlotTyCoherent Ω →
      MutLoanSlotTyCoherent sc.env wit.L wit.U Ω →
      SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ Ω.allLoans) →
      CharonPass6Coh sc γt Ω env_exec wit →
      AnonToAbsBridge sc γt Ω env_exec wit u v As xf)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes slotRes' U edges ectx ectx' F_abs F_abs' shrReqs extShrRetired,
        (∀ ℓ, v.containsLoanMut ℓ = false → slotRes' (.loan ℓ) = slotRes (.loan ℓ)) →
        (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) →
        ectx'.edgeRes = ectx.edgeRes →
        (∀ id, (∀ A ∈ As, A.id ≠ id) → F_abs' id = F_abs id) →
        (∀ A ∈ As, (F_abs' A.id).length = A.entries.length) →
        extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
        extPin ((Ω.eraseAnon u).pushAbsList As) L S slotRes' U edges ectx' F_abs' shrReqs extShrRetired)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr ((Ω.eraseAnon u).pushAbsList As) env' extPin ∗ Ψ env' := by
  iintro Hinterp Hpool Hwp
  icases (CharonStateInterp_elim (fun wit => .rfl)) $$ Hinterp with ⟨%wit, Hbody⟩
  icases (toAbs_peek_body_pure sc γt γf fr Ω env_exec wit extPin) $$ Hbody with
    ⟨%⟨hwf, hcoh, hinj, hwire, huns, hsbLeaf, hEnv, hcoh_d, hmut_d, hsr_d, hp6⟩, Hbody⟩
  let br := hbr wit hwf hcoh hinj hwire huns hsbLeaf hEnv hcoh_d hmut_d hsr_d hp6
  let Ω_mid := Ω.eraseAnon u
  let Ω' := Ω_mid.pushAbsList As
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' :=
    hwf.stateRelStep (.anonToAbs (aidBase := 0) hlook hnoErased htoAbs hfresh)
  have han_sub : ∀ {u' w}, Ω_mid.getAnon? u' = some w → u' ≠ u ∧ Ω.getAnon? u' = some w := by
    intro u' w hu'
    by_cases huu : u' = u
    · subst huu; simp [Ω_mid, SymState.getAnon?_eraseAnon_self] at hu'
    · exact ⟨huu, by simpa [Ω_mid, SymState.getAnon?_eraseAnon_ne Ω (Ne.symm huu)] using hu'⟩
  have hsymHole_shr_split : ∀ ℓ sn (h₀ : SymHole), h₀.read? Ω = some (.loanShr ℓ sn) →
      (∃ h₁ : SymHole, h₁.read? Ω_mid = some (.loanShr ℓ sn)) ∨
      ∃ C_v : SymValCtx, C_v.extract? v = some (.loanShr ℓ sn) := by
    intro ℓ sn h₀ hr₀
    cases h₀ with
    | localHole x C => exact Or.inl ⟨.localHole x C, hr₀⟩
    | anonHole u' C =>
      by_cases huu : u' = u
      · subst huu; simp only [SymHole.read?, hlook] at hr₀; exact Or.inr ⟨C, hr₀⟩
      · exact Or.inl ⟨.anonHole u' C, by simpa [SymHole.read?, Ω_mid, SymState.getAnon?_eraseAnon_ne Ω (Ne.symm huu)] using hr₀⟩
  have hop_mid : OpaqueSymBBagCoherent sc Ω_mid wit.llbcLoc wit.llbcAnon wit.opaqueSymBBag := by
    refine ⟨hp6.opaqueBagCoh.1, fun e he => ?_⟩
    obtain ⟨hid, ⟨h₀, hr₀⟩, hu_op⟩ := hp6.opaqueBagCoh.2 e he
    refine ⟨hid, ?_, fun h' τ' hr' => hu_op h' τ' (holeRead_eraseAnon_pushAbsList_rev (As := []) hr')⟩
    cases h₀ with
    | localHole x C => exact ⟨.localHole x C, hr₀⟩
    | anonHole u' C =>
      by_cases huu : u' = u
      · subst huu; simp only [SymHole.read?, hlook] at hr₀
        have hc := SymValCtx.extract?_eq_some_iff.mp hr₀ ▸ plug_containsSymB_true (σ := e.σ) (τ := .adt e.id e.rs e.ts e.cs e.trs) C
        rw [br.push.hNoOpaqueSymB e he] at hc; cases hc
      · exact ⟨.anonHole u' C, by simpa [SymHole.read?, Ω_mid, SymState.getAnon?_eraseAnon_ne Ω (Ne.symm huu)] using hr₀⟩
  unfold CharonStateInterpBody at Hbody
  icases Hbody with ⟨_, _, _, %hExtra,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  -- Extract `u` from `OwnAnonSlots`, `OwnAnonPolyVals`, and `AnonMutPayloads`
  icases (OwnAnonSlots_extract sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hlook).1 $$ Han with ⟨Hu, Han_mid⟩
  icases (OwnAnonPolyVals_extract sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hlook).1 $$ Hpoly with ⟨Hpu, Hpoly_mid⟩
  have hanonMut_split :
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
        wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ⊢@{IProp GF}
      AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
        wit.anonTy? wit.placePin Ω env_exec wit.anonApp? u v (wit.llbcAnon u) ∗
      ([∗list] p ∈ Ω_mid.anons.toList,
        AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
          wit.anonTy? wit.placePin Ω env_exec wit.anonApp? p.1 p.2 (wit.llbcAnon p.1)) := by
    unfold AnonMutPayloads
    exact (BigSepL.bigSepL_perm (PROP := IProp GF) (toAbs_extTreeMap_erase_cons_perm Ω.anons hlook)).1.trans
      (BigSepL.bigSepL_cons (PROP := IProp GF)).1
  icases hanonMut_split $$ HanonMut with ⟨Hmu, Hmut_rest⟩
  ihave Hext := br.extract $$ [Hu Hpu Hmu]
  · iframe Hu Hpu Hmu
  ihave #Hbdp' := (boxDerefPtrCoherence_eraseAnon_pushAbsList sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon u As) $$ Hbdp
  have hloc_mid :
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω =
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω_mid := rfl
  rw [hloc_mid] at Hloc
  iapply (CharonStateInterpBody_pushToAbs_core sc γt γf fr Ω Ω_mid env_exec wit (wit.F_anon u)
    wit.llbcLoc wit.llbcAnon
    ([∗list] p ∈ Ω_mid.anons.toList,
      AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
        wit.anonTy? wit.placePin Ω env_exec wit.anonApp? p.1 p.2 (wit.llbcAnon p.1))
    hwf hwf' hcoh hinj hExtra.2.1 hExtra.2.2.2.1 hExtra.2.2.2.2.1
    hExtra.2.2.2.2.2.1 hExtra.2.2.2.2.2.2.1 hExtra.2.2.2.2.2.2.2.1 hExtra.2.2.2.2.2.2.2.2.1
    hp6 hop_mid htoAbs hfresh
    (ToAbsMidStep.of_anonToAbs wit.Γ_symB wit.F_loc wit.F_anon hlook htoAbs) rfl br.push
    ⟨.anonHole u .hole, by simp [SymHole.read?, hlook]⟩
    hsymHole_shr_split
    (fun ℓ hh => ⟨let ⟨h', sn, hr'⟩ := hh; ⟨h', sn, holeRead_eraseAnon_pushAbsList_rev hr'⟩,
      tabs_hosted_shr_push_not_in_v hwf'.partialWF.uniqueLoanDefs htoAbs hh⟩)
    (fun e _ hcv => by
      obtain ⟨h₀, hr₀⟩ := e.hosted
      rcases hsymHole_shr_split e.ℓ_root e.snap h₀ hr₀ with ⟨h₁, hh₁⟩ | ⟨C_v, hCv⟩
      · exact ⟨h₁, by cases h₁ <;> exact hh₁⟩
      · have hc := SymValCtx.extract?_eq_some_iff.mp hCv ▸ plug_containsLoanShr_true (ℓ := e.ℓ_root) (sn := e.snap) C_v
        rw [hcv] at hc; cases hc)
    (fun _ _ h' hr' => ⟨h', holeRead_eraseAnon_pushAbsList_rev (As := []) hr'⟩)
    (fun _ ⟨h', ty', hr'⟩ => ⟨h', ty', holeRead_eraseAnon_pushAbsList_rev hr'⟩)
    (fun ℓ hℓ => by
      rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
      rcases hℓ with h1 | ⟨u', w, hu', hc⟩ | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨u', w, (han_sub hu').2, hc⟩)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4)))
    (fun s hs => by
      rw [mem_allSyms_iff_containsSym] at hs ⊢
      rcases hs with h1 | ⟨u', w, hu', hc⟩ | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨u', w, (han_sub hu').2, hc⟩)
      · exact Or.inr (Or.inr h3))
    (fun _ _ hc => hc.elim Or.inl fun ⟨u', w, hu', hw⟩ => Or.inr (Or.inl ⟨u', w, (han_sub hu').2, hw⟩))
    (fun _ _ hc => hc.elim Or.inl fun ⟨u', w, hu', hw⟩ => Or.inr (Or.inl ⟨u', w, (han_sub hu').2, hw⟩))
    (fun _ hc => hc.elim Or.inl fun ⟨u', w, hu', hw⟩ => Or.inr (Or.inl ⟨u', w, (han_sub hu').2, hw⟩))
    (fun _ _ hc => hc.elim Or.inl fun ⟨u', w, hu', hw⟩ => Or.inr ⟨u', w, (han_sub hu').2, hw⟩)
    (fun _ _ hc => hc.elim Or.inl fun ⟨u', w, hu', hw⟩ => Or.inr ⟨u', w, (han_sub hu').2, hw⟩)
    (fun _ hc => hc.elim Or.inl fun ⟨u', w, hu', hw⟩ => Or.inr (Or.inl ⟨u', w, (han_sub hu').2, hw⟩))
    (fun ℓ hc => hc.elim
      (fun ⟨x, w, hx, hlr⟩ => hExtra.2.1.1 x w hx ℓ hlr)
      (fun ⟨u', w, hu', hlr⟩ => hExtra.2.1.2.1 u' w (han_sub hu').2 ℓ hlr))
    (fun _ _ hlm => by
      rcases hlm with h1 | ⟨u', w, hu', hw⟩ | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨u', w, (han_sub hu').2, hw⟩)
      · exact Or.inr (Or.inr h3))
    (fun env' slotRes' hvals' hsl' hev_exec => by
      unfold AnonMutPayloads
      have han_eq : Ω'.anons = Ω_mid.anons := rfl
      rw [han_eq]
      apply BigSepL.bigSepL_mono; intro _ ⟨u', w'⟩ _
      unfold AnonMutSlot
      cases wit.anonTy? u' <;> cases wit.anonApp? u' <;> try exact .rfl
      exact AnonValMutPayloads_transport_emptyPin sc.env sc.ctx sc.bridge wit.L γt wit.U
        sc.opaqueAdts sc.sglobSig wit.placePin w' _ (wit.llbcAnon u')
        (fun ℓ _ _ => by rw [hsl' ℓ])
        (fun w τ_in a_in _ hev => hev_exec w τ_in a_in hev)
        (fun _ _ _ => hvals')
        (fun _ _ _ _ hg => hvals' ▸ hg))
    extPin
    (fun slotRes' ectx' F_abs' h1 h2 h3 h4 h5 =>
      hExtPin hwf wit.L wit.S wit.slotRes slotRes' wit.U wit.edges wit.ectx ectx' wit.F_abs F_abs'
        wit.shrReqs wit.extShrRetired h1 h2 h3 h4 h5 hExtra.2.2.2.2.2.2.2.2.2.2)
    TermPost Ψ) $$
    Hsglob Hloc Han_mid Hpoly_mid Hmut_rest Hbdp' Hext Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret Hpool Hwp

/-- Default-`extPin` corollary of `CharonStateInterp_anonToAbs_withExtPin`. -/
theorem CharonStateInterp_anonToAbs
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {u : LLBC.Unnamed} {v : SymVal} {regions : List RegionVar} {As : List RegionAbs}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hlook : Ω.getAnon? u = some v)
    (hnoErased : regions.all (· != .erased) = true)
    (htoAbs : ToAbs krate sc.opaqueAdts v As)
    (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hbr : ∀ wit : CharonStateWit sc γt Ω env_exec,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L →
      CharonWireCoherent Ω env_exec.innerOrigin wit.ectx →
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω →
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec →
      HiEnvEraseCoherent sc.env sc.ctx sc.bridge →
      ProjSlotTyCoherent Ω →
      MutLoanSlotTyCoherent sc.env wit.L wit.U Ω →
      SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ Ω.allLoans) →
      CharonPass6Coh sc γt Ω env_exec wit →
      AnonToAbsBridge sc γt Ω env_exec wit u v As xf)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr ((Ω.eraseAnon u).pushAbsList As) env' ∗ Ψ env' :=
  CharonStateInterp_anonToAbs_withExtPin sc γt γf fr Ω env_exec hlook hnoErased htoAbs hfresh hbr
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) TermPost Ψ

/-- Direct `LUpd1` adapter for `CharonStateInterp_anonToAbs_withExtPin`. -/
theorem anonToAbs_lupd1_of_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {u : LLBC.Unnamed} {v : SymVal} {regions : List RegionVar} {As : List RegionAbs}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hlook : Ω.getAnon? u = some v)
    (hnoErased : regions.all (· != .erased) = true)
    (htoAbs : ToAbs krate sc.opaqueAdts v As)
    (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hbr : ∀ wit : CharonStateWit sc γt Ω env_exec,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L →
      CharonWireCoherent Ω env_exec.innerOrigin wit.ectx →
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω →
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec →
      HiEnvEraseCoherent sc.env sc.ctx sc.bridge →
      ProjSlotTyCoherent Ω →
      MutLoanSlotTyCoherent sc.env wit.L wit.U Ω →
      SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ Ω.allLoans) →
      CharonPass6Coh sc γt Ω env_exec wit →
      AnonToAbsBridge sc γt Ω env_exec wit u v As xf)
    (hExtPin : StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes slotRes' U edges ectx ectx' F_abs F_abs' shrReqs extShrRetired,
        (∀ ℓ, v.containsLoanMut ℓ = false → slotRes' (.loan ℓ) = slotRes (.loan ℓ)) →
        (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) →
        ectx'.edgeRes = ectx.edgeRes →
        (∀ id, (∀ A ∈ As, A.id ≠ id) → F_abs' id = F_abs id) →
        (∀ A ∈ As, (F_abs' A.id).length = A.entries.length) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
        extHook ((Ω.eraseAnon u).pushAbsList As) L S slotRes' U edges ectx' F_abs' shrReqs extShrRetired)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env', Ψ env' ∗ CharonStateInterp sc γt γf fr ((Ω.eraseAnon u).pushAbsList As) env' extHook) :=
  toAbs_fupd_to_lupd1_ext sc extHook extHook γt γf fr Ω ((Ω.eraseAnon u).pushAbsList As) env_exec TermPost Ψ xf
    (CharonStateInterp_anonToAbs_withExtPin sc γt γf fr Ω env_exec hlook hnoErased htoAbs hfresh hbr
      extHook hExtPin TermPost Ψ)

end AnonToAbsSound


/-! ## Section 4: `borToAbs` Soundness (`BorToAbsBridge`, `BorToAbsLUpdBridge`, `CharonStateInterp_borToAbs{_withExtPin}`, `borToAbs_lupd1_of_ext`) -/

section BorToAbsSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Any `.loanShr ℓ sn` extracted from `C₁.plug v` (`C₁.insideLoanShr = false`) either persists in
    `C₁.plug (.bot ty)` outside `C₁` or lies inside `v`. -/
private theorem tabs_plug_bot_extract_loanShr_split {v : SymVal} {ty : SymTy} {ℓ : LLBC.Loan} {sn : SymVal} :
    ∀ (C₁ C₂ : SymValCtx), C₁.insideLoanShr = false →
      C₂.extract? (C₁.plug v) = some (.loanShr ℓ sn) →
      (∃ C₂' : SymValCtx, C₂'.extract? (C₁.plug (.bot ty)) = some (.loanShr ℓ sn)) ∨
      ∃ C_v : SymValCtx, C_v.extract? v = some (.loanShr ℓ sn)
  | .hole, C₂, _, hex => Or.inr ⟨C₂, hex⟩
  | .loanShr _ _, _, hns, _ => by simp [SymValCtx.insideLoanShr] at hns
  | .box C₁', C₂, hns, hex => by
    cases C₂ with
    | box C₂' =>
      exact (tabs_plug_bot_extract_loanShr_split C₁' C₂' (by simpa [SymValCtx.insideLoanShr] using hns)
        (by simpa [SymValCtx.plug, SymValCtx.extract?] using hex)).imp_left
        fun ⟨C₀, h0⟩ => ⟨.box C₀, by simpa [SymValCtx.plug, SymValCtx.extract?] using h0⟩
    | _ => rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex
  | .borrowMut ℓ' C₁', C₂, hns, hex => by
    cases C₂ with
    | borrowMut _ C₂' =>
      rw [SymValCtx.extract?_eq_some_iff] at hex
      simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hex
      rcases hex with ⟨rfl, hex'⟩
      exact (tabs_plug_bot_extract_loanShr_split C₁' C₂' (by simpa [SymValCtx.insideLoanShr] using hns)
        (SymValCtx.extract?_eq_some_iff.mpr hex')).imp_left
        fun ⟨C₀, h0⟩ => ⟨.borrowMut ℓ' C₀, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h0])⟩
    | _ => rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex
  | .tuple pre₁ C₁' post₁, C₂, hns, hex => by
    cases C₂ with
    | tuple pre₂ C₂' post₂ =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.tuple.injEq] at hex
      rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
      · obtain ⟨post₂', _, hpo, _⟩ := list_append_cons_eq_split hex.symm hlt
        exact Or.inl ⟨.tuple (pre₁ ++ C₁'.plug (.bot ty) :: post₂') C₂' post₂,
          SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, hpo, List.append_assoc])⟩
      · exact (tabs_plug_bot_extract_loanShr_split C₁' C₂' (by simpa [SymValCtx.insideLoanShr] using hns)
          (SymValCtx.extract?_eq_some_iff.mpr (List.cons.inj (List.append_inj hex heq).2).1)).imp_left
          fun ⟨C₀, h0⟩ => ⟨.tuple pre₁ C₀ post₁, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h0])⟩
      · obtain ⟨post₁', _, _, hfn⟩ := list_append_cons_eq_split hex hgt
        exact Or.inl ⟨.tuple pre₂ C₂' (post₁' ++ C₁'.plug (.bot ty) :: post₁),
          SymValCtx.extract?_eq_some_iff.mpr (by simp only [SymValCtx.plug]; rw [hfn (C₁'.plug (.bot ty))])⟩
    | _ => rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex
  | .variant tid vid disc pre₁ C₁' post₁, C₂, hns, hex => by
    cases C₂ with
    | variant _ _ _ pre₂ C₂' post₂ =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.variant.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl, hexL⟩
      rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
      · obtain ⟨post₂', _, hpo, _⟩ := list_append_cons_eq_split hexL.symm hlt
        exact Or.inl ⟨.variant tid vid disc (pre₁ ++ C₁'.plug (.bot ty) :: post₂') C₂' post₂,
          SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, hpo, List.append_assoc])⟩
      · exact (tabs_plug_bot_extract_loanShr_split C₁' C₂' (by simpa [SymValCtx.insideLoanShr] using hns)
          (SymValCtx.extract?_eq_some_iff.mpr (List.cons.inj (List.append_inj hexL heq).2).1)).imp_left
          fun ⟨C₀, h0⟩ => ⟨.variant tid vid disc pre₁ C₀ post₁, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h0])⟩
      · obtain ⟨post₁', _, _, hfn⟩ := list_append_cons_eq_split hexL hgt
        exact Or.inl ⟨.variant tid vid disc pre₂ C₂' (post₁' ++ C₁'.plug (.bot ty) :: post₁),
          SymValCtx.extract?_eq_some_iff.mpr (by simp only [SymValCtx.plug]; rw [hfn (C₁'.plug (.bot ty))])⟩
    | _ => rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex
  | .array et pre₁ C₁' post₁, C₂, hns, hex => by
    cases C₂ with
    | array _ pre₂ C₂' post₂ =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.array.injEq] at hex
      rcases hex with ⟨rfl, hexL⟩
      rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
      · obtain ⟨post₂', _, hpo, _⟩ := list_append_cons_eq_split hexL.symm hlt
        exact Or.inl ⟨.array et (pre₁ ++ C₁'.plug (.bot ty) :: post₂') C₂' post₂,
          SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, hpo, List.append_assoc])⟩
      · exact (tabs_plug_bot_extract_loanShr_split C₁' C₂' (by simpa [SymValCtx.insideLoanShr] using hns)
          (SymValCtx.extract?_eq_some_iff.mpr (List.cons.inj (List.append_inj hexL heq).2).1)).imp_left
          fun ⟨C₀, h0⟩ => ⟨.array et pre₁ C₀ post₁, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h0])⟩
      · obtain ⟨post₁', _, _, hfn⟩ := list_append_cons_eq_split hexL hgt
        exact Or.inl ⟨.array et pre₂ C₂' (post₁' ++ C₁'.plug (.bot ty) :: post₁),
          SymValCtx.extract?_eq_some_iff.mpr (by simp only [SymValCtx.plug]; rw [hfn (C₁'.plug (.bot ty))])⟩
    | _ => rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex
  | .slice et pre₁ C₁' post₁, C₂, hns, hex => by
    cases C₂ with
    | slice _ pre₂ C₂' post₂ =>
      rw [SymValCtx.extract?_eq_some_iff] at hex; simp only [SymValCtx.plug, SymVal.slice.injEq] at hex
      rcases hex with ⟨rfl, hexL⟩
      rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
      · obtain ⟨post₂', _, hpo, _⟩ := list_append_cons_eq_split hexL.symm hlt
        exact Or.inl ⟨.slice et (pre₁ ++ C₁'.plug (.bot ty) :: post₂') C₂' post₂,
          SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, hpo, List.append_assoc])⟩
      · exact (tabs_plug_bot_extract_loanShr_split C₁' C₂' (by simpa [SymValCtx.insideLoanShr] using hns)
          (SymValCtx.extract?_eq_some_iff.mpr (List.cons.inj (List.append_inj hexL heq).2).1)).imp_left
          fun ⟨C₀, h0⟩ => ⟨.slice et pre₁ C₀ post₁, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h0])⟩
      · obtain ⟨post₁', _, _, hfn⟩ := list_append_cons_eq_split hexL hgt
        exact Or.inl ⟨.slice et pre₂ C₂' (post₁' ++ C₁'.plug (.bot ty) :: post₁),
          SymValCtx.extract?_eq_some_iff.mpr (by simp only [SymValCtx.plug]; rw [hfn (C₁'.plug (.bot ty))])⟩
    | _ => rw [SymValCtx.extract?_eq_some_iff] at hex; simp [SymValCtx.plug] at hex

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tabs_write_bot_loanShr_split {Ω Ω_mid : SymState} {h : SymHole} {v : SymVal} {ty : SymTy}
    (hread : h.read? Ω = some v) (hwrite : h.write? Ω (.bot ty) = some Ω_mid)
    (hnotInShr : h.insideLoanShr = false) :
    ∀ ℓ sn (h₀ : SymHole), h₀.read? Ω = some (.loanShr ℓ sn) →
      (∃ h₁ : SymHole, h₁.read? Ω_mid = some (.loanShr ℓ sn)) ∨
      ∃ C_v : SymValCtx, C_v.extract? v = some (.loanShr ℓ sn) := by
  have hns_c : h.ctx.insideLoanShr = false := by simpa [SymHole.insideLoanShr] using hnotInShr
  intro ℓ sn h₀ hr₀
  rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩm⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩm⟩ <;> subst hΩm
  · cases h₀ with
    | localHole y C₂ =>
      by_cases hyx : y = x₀
      · subst hyx; simp only [SymHole.read?, hx₀, hr_eq] at hr₀
        exact (tabs_plug_bot_extract_loanShr_split h.ctx C₂ hns_c hr₀).imp_left
          fun ⟨C₂', h2⟩ => ⟨.localHole y C₂', by simp [SymHole.read?, SymState.getLocal?_setLocal_self, h2]⟩
      · exact Or.inl ⟨.localHole y C₂, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr₀⟩
    | anonHole u C₂ => exact Or.inl ⟨.anonHole u C₂, hr₀⟩
  · cases h₀ with
    | localHole y C₂ => exact Or.inl ⟨.localHole y C₂, hr₀⟩
    | anonHole u' C₂ =>
      by_cases huu : u' = u₀
      · subst huu; simp only [SymHole.read?, hu₀, hr_eq] at hr₀
        exact (tabs_plug_bot_extract_loanShr_split h.ctx C₂ hns_c hr₀).imp_left
          fun ⟨C₂', h2⟩ => ⟨.anonHole u' C₂', by simp [SymHole.read?, SymState.getAnon?_setAnon_self, h2]⟩
      · exact Or.inl ⟨.anonHole u' C₂, by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hr₀⟩

/-- `|={⊤}=>` semantic bridge for `StateRelStepRel.borToAbs` (`h.write? Ω (.bot ty) = some Ω_mid`,
    `Ω → Ω_mid.pushAbsList As`), instantiated AFTER `toAbs_peek_body_pure` (`[P1-B159-2]`). -/
structure BorToAbsBridge
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (h : SymHole) (v : SymVal) (As : List RegionAbs)
    (xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)) where
  push : ToAbsPushBridge sc γt Ω Ω_mid env_exec wit v As xf
  slot_step :
    iprop(OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
      OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ∗
      BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω) ⊢@{IProp GF}
    |={⊤}=> ∃ (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal) (P_anonMut : IProp GF),
      ⌜OpaqueSymBBagCoherent sc Ω_mid llbcLoc' llbcAnon' wit.opaqueSymBBag ∧
        ∀ (env' : SymExecEnv sc.ctx) (slotRes' : SlotResMap sc.ctx GF),
          env'.vals = env_exec.vals →
          (∀ ℓ, slotRes' (.loan ℓ) = wit.slotRes (.loan ℓ)) →
          (∀ w τ_in (a_in : sc.ctx.carrier τ_in),
            EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a_in →
            EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_mid.pushAbsList As) env'.vals w τ_in a_in) →
          P_anonMut ⊢@{IProp GF}
            AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U sc.opaqueAdts sc.sglobSig
              wit.anonTy? (fun _ => []) (Ω_mid.pushAbsList As) env' wit.anonApp? llbcAnon'⌝ ∗
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc' Ω_mid ∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon' Ω_mid ∗
      OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' Ω_mid ∗
      P_anonMut ∗
      BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' (Ω_mid.pushAbsList As) ∗
      ToAbsExtractedResources sc γt Ω env_exec wit (borHoleFrac wit.F_loc wit.F_anon h) v As

/-- `LUpd1` semantic bridge for `StateRelStepRel.borToAbs`, supporting BOTH `.anonHole`
    (via `BorToAbsBridge.toLUpdBridge`) AND re-entrant `.localHole` stack deinitialization
    (via `BorToAbsLUpdBridge.of_localHole` using `OwnLocalSlots_lupd_live_ownValPlace_acc` +
    `DropGlueRootSlot_elim_of_backedMut`). -/
structure BorToAbsLUpdBridge
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (h : SymHole) (v : SymVal) (As : List RegionAbs)
    (xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)) where
  push : ToAbsPushBridge sc γt Ω Ω_mid env_exec wit v As xf
  slot_step_lupd :
    iprop(OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
      OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ∗
      BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω) ⊢@{IProp GF}
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal) (P_anonMut : IProp GF),
        ⌜OpaqueSymBBagCoherent sc Ω_mid llbcLoc' llbcAnon' wit.opaqueSymBBag ∧
          ∀ (env' : SymExecEnv sc.ctx) (slotRes' : SlotResMap sc.ctx GF),
            env'.vals = env_exec.vals →
            (∀ ℓ, slotRes' (.loan ℓ) = wit.slotRes (.loan ℓ)) →
            (∀ w τ_in (a_in : sc.ctx.carrier τ_in),
              EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a_in →
              EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_mid.pushAbsList As) env'.vals w τ_in a_in) →
            P_anonMut ⊢@{IProp GF}
              AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U sc.opaqueAdts sc.sglobSig
                wit.anonTy? (fun _ => []) (Ω_mid.pushAbsList As) env' wit.anonApp? llbcAnon'⌝ ∗
        OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc' Ω_mid ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon' Ω_mid ∗
        OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' Ω_mid ∗
        P_anonMut ∗
        BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' (Ω_mid.pushAbsList As) ∗
        ToAbsExtractedResources sc γt Ω env_exec wit (borHoleFrac wit.F_loc wit.F_anon h) v As)

/-- Lift any `|={⊤}=>` `BorToAbsBridge` into a `BorToAbsLUpdBridge`. -/
def BorToAbsBridge.toLUpdBridge
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId} {γf : GName}
    {fr : StackFrame (BasicMem T)} {Ω Ω_mid : SymState} {env_exec : SymExecEnv sc.ctx}
    {wit : CharonStateWit sc γt Ω env_exec}
    {h : SymHole} {v : SymVal} {As : List RegionAbs}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (br : BorToAbsBridge sc γt γf fr Ω Ω_mid env_exec wit h v As xf) :
    BorToAbsLUpdBridge sc γt γf fr Ω Ω_mid env_exec wit h v As xf where
  push := br.push
  slot_step_lupd := by
    unfold LUpd1 LUpd
    iintro Hslots Hframe Hpool
    imod br.slot_step $$ Hslots with Hout
    imodintro; iframe Hframe Hpool Hout

/-- Re-entrant `.localHole x C` constructor for `BorToAbsLUpdBridge`: rules out the `drop_glue`
    root slot via `DropGlueRootSlot_elim_of_backedMut`, opens `OwnValPlace` at `x` inside `LUpd1`
    via `OwnLocalSlots_lupd_live_ownValPlace_acc`, runs `deinit_place`, closes `OwnLocalSlots`,
    and transports `AnonMutPayloads` directly across `(Ω → Ω_mid.pushAbsList As)` via
    `AnonMutPayloads_transport_same_anons`. -/
def BorToAbsLUpdBridge.of_localHole
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {x : LocalId} {C : SymValCtx} {v : SymVal} {ty : SymTy} {As : List RegionAbs}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hread : (SymHole.localHole x C).read? Ω = some v)
    (hwrite : (SymHole.localHole x C).write? Ω (.bot ty) = some Ω_mid)
    (hnotInBor : C.insideBorrowMut = false)
    (hnotBot : v.isBot = false)
    (hbackedMut : (mutBorrowsInVal v).all Ω.hasLoanMut = true)
    (hdropExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans)
    (hpush : ToAbsPushBridge sc γt Ω Ω_mid env_exec wit v As xf)
    (deinit_place : ∀ (id_a : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy)
        (τ_x : SymTy) (pty : PolyTyId),
      sc.localTy? x = some τ_x → sc.localPty? x = some pty →
      sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty →
      rty.ty.layout? T = some (.Sized sz al) →
      OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_loc x) (stackPlace id_a ba) (C.plug v) τ_x pty (wit.llbcLoc x) ∗
        BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω ⊢@{IProp GF}
      |={⊤}=> ∃ v_llbc_x' : LLBCVal,
        let llbcLoc' : LocalId → LLBCVal := fun y => if y = x then v_llbc_x' else wit.llbcLoc y
        ⌜OpaqueSymBBagCoherent sc Ω_mid llbcLoc' wit.llbcAnon wit.opaqueSymBBag⌝ ∗
        OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_loc x) (stackPlace id_a ba) (C.plug (.bot ty)) τ_x pty v_llbc_x' ∗
        BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' wit.llbcAnon Ω_mid ∗
        ToAbsExtractedResources sc γt Ω env_exec wit ((wit.F_loc x).atCtx C) v As) :
    BorToAbsLUpdBridge sc γt γf fr Ω Ω_mid env_exec wit (.localHole x C) v As xf where
  push := hpush
  slot_step_lupd := by
    have hnotBot_v : ∀ t, v ≠ .bot t := fun t ht => by subst ht; simp [SymVal.isBot] at hnotBot
    simp only [SymHole.read?, SymHole.write?] at hread hwrite
    cases hx : Ω.getLocal? x <;> simp [hx] at hread hwrite
    rename_i sl; cases sl <;> simp at hread hwrite; rename_i v_root
    simp only [hread, Option.some.injEq] at hwrite
    have hr_eq : v_root = C.plug v := (SymValCtx.extract?_eq_some_iff.mp hread).symm
    have hΩm : Ω_mid = Ω.setLocal x (.live (C.plug (.bot ty))) := hwrite.symm
    iintro ⟨Hloc, Han, Hpoly, HanonMut, #Hbdp⟩
    by_cases hdg : x = 1 ∧ sc.dropRoot?.isSome = true
    · obtain ⟨rfl, hdr⟩ := hdg
      cases hcfg : sc.dropRoot? with
      | none => rw [hcfg] at hdr; cases hdr
      | some cfg =>
        icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).1 $$ Hloc with ⟨H1, _⟩
        irevert H1; rw [OwnLocalSlot_dropRoot_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc cfg wit.llbcLoc (.live v_root), hr_eq]
        iintro ⟨_, Hdg⟩; iexfalso
        iapply DropGlueRootSlot_elim_of_backedMut sc hwf wit.L wit.Γ wit.Γ_symB wit.S γt γf fr (wit.F_loc 1) cfg
          hcfg hdropExt hnotInBor hnotBot_v hbackedMut
        iexact Hdg
    · have hndg : x ≠ 1 ∨ sc.dropRoot? = none := by
        by_cases hx1 : x = 1
        · subst hx1; right
          cases hdr : sc.dropRoot? with
          | none => rfl
          | some _ => exact absurd ⟨rfl, by simp [hdr]⟩ hdg
        · exact Or.inl hx1
      cases hty_x : sc.localTy? x with
      | none =>
        icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).1 $$ Hloc with ⟨Hx, _⟩
        irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hdg, hty_x]; iintro %hf; cases hf
      | some τ_x =>
        cases hpty_x : sc.localPty? x with
        | none =>
          icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).1 $$ Hloc with ⟨Hx, _⟩
          irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hdg, hty_x, hpty_x]; iintro %hf; cases hf
        | some pty =>
          unfold LUpd1 LUpd
          iintro Hframe Hpool
          ihave Hacc := (OwnLocalSlots_lupd_live_ownValPlace_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            wit.F_loc wit.llbcLoc (E := ⊤) (F := ↑unsyncN) Ω hndg hx hty_x hpty_x) $$ Hloc
          unfold LUpd1 LUpd at Hacc
          imod Hacc $$ Hframe Hpool with ⟨Hframe, Hpool, %id_a, %ba, %sz, %al, %rty, %⟨hres_p, hlay_p, _, _, _⟩, _, _, Hvp, Hclose⟩
          irevert Hvp; rw [hr_eq]; iintro Hvp
          imod (deinit_place id_a ba sz al rty τ_x pty hty_x hpty_x hres_p hlay_p) $$ [Hvp Hbdp] with
            ⟨%v_llbc_x', %hop_mid, Hvp', #Hbdp_m, Hext⟩
          · iframe Hvp Hbdp
          ihave Hcl := Hclose $$ %(C.plug (.bot ty)) %v_llbc_x' %(wit.F_loc x) %⊤ %(↑unsyncN) Hvp'
          unfold LUpd1 LUpd at Hcl
          imod Hcl $$ Hframe Hpool with ⟨Hframe, Hpool, Hloc_m⟩
          have hF_loc_eq : (fun y => if y = x then wit.F_loc x else wit.F_loc y) = wit.F_loc :=
            funext fun y => by by_cases hy : y = x <;> simp [hy]
          rw [hF_loc_eq, ← hΩm] at Hloc_m
          ihave #Hbdp' := (boxDerefPtrCoherence_pushAbsList sc.env fr sc.localPty?
            (fun y => if y = x then v_llbc_x' else wit.llbcLoc y) wit.llbcAnon Ω_mid As) $$ Hbdp_m
          have han_mid : Ω_mid.anons = Ω.anons := by rw [hΩm]; rfl
          have han_push : (Ω_mid.pushAbsList As).anons = Ω.anons := han_mid
          imodintro
          iframe Hframe Hpool
          iexists (fun y => if y = x then v_llbc_x' else wit.llbcLoc y), wit.llbcAnon,
            (AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
              wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon)
          isplitr
          · ipureintro
            refine ⟨hop_mid, fun env' slotRes' hvals' hsl' hev_exec => ?_⟩
            exact AnonMutPayloads_transport_same_anons sc.env sc.ctx sc.bridge wit.L γt wit.U
              sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin (fun _ => []) wit.anonApp? wit.llbcAnon
              han_push
              (fun ℓ w τ_in => (NestedInnerAddrPins_to_empty_placePin krate wit.L env_exec.innerOrigin env'.innerOrigin wit.placePin ℓ (fun _ => 0) w τ_in).2)
              (fun ℓ _ _ => by rw [hsl' ℓ])
              (fun w τ_in a_in _ hev => hev_exec w τ_in a_in hev)
              (fun _ _ _ => hvals')
              (fun _ _ _ _ hg => hvals' ▸ hg)
          have han_slots_eq :
              OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω =
              OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω_mid := by
            unfold OwnAnonSlots; rw [han_mid]
          have hpoly_slots_eq :
              OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω =
              OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω_mid := by
            unfold OwnAnonPolyVals; rw [han_mid]
          rw [han_slots_eq] at Han; rw [hpoly_slots_eq] at Hpoly
          have hbor_frac : borHoleFrac wit.F_loc wit.F_anon (.localHole x C) = (wit.F_loc x).atCtx C := rfl
          rw [hbor_frac]
          iframe Hloc_m Han Hpoly HanonMut Hbdp' Hext

/-- Shared `borToAbs` core given pre-extracted `(llbcLoc', llbcAnon', P_anonMut)` on `Ω_mid`. -/
private theorem CharonStateInterpBody_borToAbs_of_slots
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {h : SymHole} {v : SymVal} {regions : List RegionVar} {ty : SymTy} {As : List RegionAbs}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal) (P_anonMut : IProp GF)
    (hread : h.read? Ω = some v) (hnoOut : v.hasOuterLoan = false) (hnotBot : v.isBot = false)
    (hnotInBor : h.insideBorrowMut = false) (hnotInShr : h.insideLoanShr = false)
    (hnoErased : regions.all (· != .erased) = true)
    (hty : valMatchesErasedTy krate sc.opaqueAdts v ty = true)
    (htoAbs : ToAbs krate sc.opaqueAdts v As)
    (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hwrite : h.write? Ω (.bot ty) = some Ω_mid)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hinj : ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L)
    (hpin_all : AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (hsbLeaf : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec)
    (hqret : ∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true)
    (hlocSide : wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins))
    (habsSide : wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) (some wit.callShrBag.addrPins))
    (hsymBFree : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag)
    (hfAbsFree : CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag)
    (hp6 : CharonPass6Coh sc γt Ω env_exec wit)
    (hop_mid : OpaqueSymBBagCoherent sc Ω_mid llbcLoc' llbcAnon' wit.opaqueSymBBag)
    (hpush : ToAbsPushBridge sc γt Ω Ω_mid env_exec wit v As xf)
    (hAnonMut_fin : ∀ (env' : SymExecEnv sc.ctx) (slotRes' : SlotResMap sc.ctx GF),
      env'.vals = env_exec.vals →
      (∀ ℓ, slotRes' (.loan ℓ) = wit.slotRes (.loan ℓ)) →
      (∀ w τ_in (a_in : sc.ctx.carrier τ_in),
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a_in →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_mid.pushAbsList As) env'.vals w τ_in a_in) →
      P_anonMut ⊢@{IProp GF}
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt slotRes' wit.U sc.opaqueAdts sc.sglobSig
          wit.anonTy? (fun _ => []) (Ω_mid.pushAbsList As) env' wit.anonApp? llbcAnon')
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin_wit :
      ∀ slotRes' ectx' F_abs',
        (∀ ℓ, v.containsLoanMut ℓ = false → slotRes' (.loan ℓ) = wit.slotRes (.loan ℓ)) →
        (∀ σ r, slotRes' (.proj σ r) = wit.slotRes (.proj σ r)) →
        ectx'.edgeRes = wit.ectx.edgeRes →
        (∀ id, (∀ A ∈ As, A.id ≠ id) → F_abs' id = wit.F_abs id) →
        (∀ A ∈ As, (F_abs' A.id).length = A.entries.length) →
        extPin (Ω_mid.pushAbsList As) wit.L wit.S slotRes' wit.U wit.edges ectx' F_abs' wit.shrReqs wit.extShrRetired)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    sc.sglob.inv -∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc' Ω_mid -∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon' Ω_mid -∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' Ω_mid -∗
    P_anonMut -∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' (Ω_mid.pushAbsList As) -∗
    ToAbsExtractedResources sc γt Ω env_exec wit (borHoleFrac wit.F_loc wit.F_anon h) v As -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec -∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω -∗
    wit.callShrBag.inv -∗
    wit.ledger.inv -∗ wit.absLedger.inv -∗ wit.statRes.inv -∗ wit.dynStatRes.inv -∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
    LoanPlaceBounds T wit.loanTy? -∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx wit.opaqueSymBBag -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr (Ω_mid.pushAbsList As) env' extPin ∗ Ψ env' := by
  have hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω_mid.pushAbsList As) :=
    hwf.stateRelStep (.borToAbs (aidBase := 0) hread hnoOut hnotBot hnotInBor hnotInShr hnoErased hty htoAbs hfresh hwrite)
  have hpres_loans := write?_preserve_loans hread hwrite hnotInShr (fun _ => rfl) (fun _ => rfl)
  have hshr_split := tabs_write_bot_loanShr_split hread hwrite hnotInShr
  have hshr_res_rev := write?_shrTy_and_resTy_rev hread hwrite (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  have hmid_syms_sub : ∀ s ∈ Ω_mid.allSyms, s ∈ Ω.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs ⊢
    have hplug : ∀ C : SymValCtx, (C.plug (.bot ty)).containsSym s = true →
        (SymVal.bot ty).containsSym s = true ∨ (C.plug v).containsSym s = true := fun C hC => by
      rw [← mem_symsInVal_iff, mem_symsInVal_plug] at hC
      exact hC.elim
        (fun hc => Or.inr ((mem_symsInVal_iff s _).mp ((mem_symsInVal_plug C v s).mpr (Or.inl hc))))
        (fun hw => Or.inl ((mem_symsInVal_iff s _).mp hw))
    rcases hs with h1 | h2 | ⟨B, hB, hBc⟩
    · rcases write?_hole_sym_rev hread hwrite (·.containsSym s = true) hplug (Or.inl h1) with hw | h0
      · cases hw
      · exact h0.elim Or.inl (Or.inr ∘ Or.inl)
    · rcases write?_hole_sym_rev hread hwrite (·.containsSym s = true) hplug (Or.inr h2) with hw | h0
      · cases hw
      · exact h0.elim Or.inl (Or.inr ∘ Or.inl)
    · exact Or.inr (Or.inr ⟨B, SymHole.write?_abs_eq hwrite ▸ hB, hBc⟩)
  have hmid_symB_sub : ∀ σ₀,
      ((∃ x w, Ω_mid.getLocal? x = some (.live w) ∧ w.containsSymB σ₀ = true) ∨
       (∃ u w, Ω_mid.getAnon? u = some w ∧ w.containsSymB σ₀ = true)) →
      Ω.containsSymB σ₀ := fun σ₀ hc => by
    have hplug : ∀ C : SymValCtx, (C.plug (.bot ty)).containsSymB σ₀ = true →
        (SymVal.bot ty).containsSymB σ₀ = true ∨ (C.plug v).containsSymB σ₀ = true := fun C hC => by
      rw [← mem_symBsInVal_iff, mem_symBsInVal_plug] at hC
      exact hC.elim
        (fun hc' => Or.inr ((mem_symBsInVal_iff σ₀ _).mp ((mem_symBsInVal_plug C v σ₀).mpr (Or.inl hc'))))
        (fun hw => Or.inl ((mem_symBsInVal_iff σ₀ _).mp hw))
    rcases write?_hole_sym_rev hread hwrite (·.containsSymB σ₀ = true) hplug hc with hw | h0
    · cases hw
    · exact h0.elim Or.inl (Or.inr ∘ Or.inl)
  have hmid_pin_sub : ∀ ℓ,
      ((∃ x w, Ω_mid.getLocal? x = some (.live w) ∧ (w.containsLoanShr ℓ = true ∨ w.containsBorrowShrRes ℓ = true)) ∨
       (∃ u w, Ω_mid.getAnon? u = some w ∧ (w.containsLoanShr ℓ = true ∨ w.containsBorrowShrRes ℓ = true))) →
      (wit.S.get? (wit.L ℓ)).isSome = true := fun ℓ hc => by
    have hplug : ∀ C : SymValCtx,
        ((C.plug (.bot ty)).containsLoanShr ℓ = true ∨ (C.plug (.bot ty)).containsBorrowShrRes ℓ = true) →
        ((SymVal.bot ty).containsLoanShr ℓ = true ∨ (SymVal.bot ty).containsBorrowShrRes ℓ = true) ∨
        ((C.plug v).containsLoanShr ℓ = true ∨ (C.plug v).containsBorrowShrRes ℓ = true) := fun C hC => by
      rcases hC with hs | hr
      · rw [← mem_shrLoansInVal_iff, mem_shrLoansInVal_plug] at hs
        exact hs.elim
          (fun hc' => Or.inr (Or.inl ((mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug C v ℓ).mpr (Or.inl hc')))))
          (fun hw => Or.inl (Or.inl ((mem_shrLoansInVal_iff ℓ _).mp hw)))
      · rcases Bool.or_eq_true.mp (by simpa [SymVal.containsBorrowShrRes] using hr) with hbs | hbrs
        · rw [← mem_shrBorrowsInVal_iff, mem_shrBorrowsInVal_plug] at hbs
          exact hbs.elim
            (fun hc' => Or.inr (Or.inr (SymVal.containsBorrowShrRes_of_containsBorrowShr ((mem_shrBorrowsInVal_iff ℓ _).mp ((mem_shrBorrowsInVal_plug C v ℓ).mpr (Or.inl hc'))))))
            (fun hw => by rw [mem_shrBorrowsInVal_iff] at hw; cases hw)
        · rw [← mem_resBorrowsInVal_iff, mem_resBorrowsInVal_plug] at hbrs
          exact hbrs.elim
            (fun hc' => Or.inr (Or.inr (SymVal.containsBorrowShrRes_of_containsBorrowRes ((mem_resBorrowsInVal_iff ℓ _).mp ((mem_resBorrowsInVal_plug C v ℓ).mpr (Or.inl hc'))))))
            (fun hw => by rw [mem_resBorrowsInVal_iff] at hw; cases hw)
    rcases write?_hole_sym_rev hread hwrite
      (fun w => w.containsLoanShr ℓ = true ∨ w.containsBorrowShrRes ℓ = true) hplug hc with hw | ⟨x, w, hx, hlr⟩ | ⟨u, w, hu, hlr⟩
    · rcases hw with h0 | h0 <;> cases h0
    · exact hpin_all.1 x w hx ℓ hlr
    · exact hpin_all.2.1 u w hu ℓ hlr
  exact CharonStateInterpBody_pushToAbs_core sc γt γf fr Ω Ω_mid env_exec wit
    (borHoleFrac wit.F_loc wit.F_anon h) llbcLoc' llbcAnon' P_anonMut
    hwf hwf' hcoh hinj hpin_all hsbLeaf hqret hlocSide habsSide hsymBFree hfAbsFree hp6 hop_mid
    htoAbs hfresh
    (ToAbsMidStep.of_borToAbs wit.Γ_symB wit.F_loc wit.F_anon hread hwrite hnotInShr htoAbs)
    (SymHole.write?_staticLoans_eq hwrite) hpush
    ⟨h, hread⟩ hshr_split
    (fun ℓ hh => ⟨hpres_loans.2.1 ℓ (let ⟨h', sn, hr'⟩ := hh; ⟨h', sn, by cases h' <;> exact hr'⟩),
      tabs_hosted_shr_push_not_in_v hwf'.partialWF.uniqueLoanDefs htoAbs hh⟩)
    (fun e _ hcv => by
      obtain ⟨h₀, hr₀⟩ := e.hosted
      rcases hshr_split e.ℓ_root e.snap h₀ hr₀ with ⟨h₁, hh₁⟩ | ⟨C_v, hCv⟩
      · exact ⟨h₁, by cases h₁ <;> exact hh₁⟩
      · have hc := SymValCtx.extract?_eq_some_iff.mp hCv ▸ plug_containsLoanShr_true (ℓ := e.ℓ_root) (sn := e.snap) C_v
        rw [hcv] at hc; cases hc)
    hpres_loans.1
    (fun ℓ ⟨h', ty', hr'⟩ => hpres_loans.2.2.1 ℓ ⟨h', ty', by cases h' <;> exact hr'⟩)
    (write?_allLoans_sub hread hwrite (fun _ => rfl))
    hmid_syms_sub
    (fun s τ₀ hc => (write?_symStateContainsEnvSymTy_rev hread hwrite (fun _ _ hs => by cases hs) s τ₀
      (hc.elim Or.inl (Or.inr ∘ Or.inl))).resolve_left (fun hs => by cases hs))
    (fun s τ₀ hc => (write?_symStateContainsEnvSymBTy_rev hread hwrite (fun _ _ hs => by cases hs) s τ₀
      (hc.elim Or.inl (Or.inr ∘ Or.inl))).resolve_left (fun hs => by cases hs))
    hmid_symB_sub hshr_res_rev.1 hshr_res_rev.2
    (fun ℓ hc => write?_containsBorrowMut_rev hread hwrite (fun _ => rfl) ℓ (hc.elim Or.inl (Or.inr ∘ Or.inl)))
    hmid_pin_sub
    (write?_hasLoanMutAt_rev hread hwrite (fun _ _ hm => by cases hm))
    hAnonMut_fin extPin hExtPin_wit TermPost Ψ

/-- Full 20-conjunct Phase-2 `|={⊤}=>` soundness of `StateRelStepWithEnv.borToAbs` preserving `extPin`. -/
theorem CharonStateInterp_borToAbs_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    {h : SymHole} {v : SymVal} {regions : List RegionVar} {ty : SymTy} {As : List RegionAbs}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hread : h.read? Ω = some v) (hnoOut : v.hasOuterLoan = false) (hnotBot : v.isBot = false)
    (hnotInBor : h.insideBorrowMut = false) (hnotInShr : h.insideLoanShr = false)
    (hnoErased : regions.all (· != .erased) = true)
    (hty : valMatchesErasedTy krate sc.opaqueAdts v ty = true)
    (htoAbs : ToAbs krate sc.opaqueAdts v As)
    (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hwrite : h.write? Ω (.bot ty) = some Ω_mid)
    (hbr : ∀ wit : CharonStateWit sc γt Ω env_exec,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L →
      CharonWireCoherent Ω env_exec.innerOrigin wit.ectx →
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω →
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec →
      HiEnvEraseCoherent sc.env sc.ctx sc.bridge →
      ProjSlotTyCoherent Ω →
      MutLoanSlotTyCoherent sc.env wit.L wit.U Ω →
      SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ Ω.allLoans) →
      CharonPass6Coh sc γt Ω env_exec wit →
      BorToAbsBridge sc γt γf fr Ω Ω_mid env_exec wit h v As xf)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes slotRes' U edges ectx ectx' F_abs F_abs' shrReqs extShrRetired,
        (∀ ℓ, v.containsLoanMut ℓ = false → slotRes' (.loan ℓ) = slotRes (.loan ℓ)) →
        (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) →
        ectx'.edgeRes = ectx.edgeRes →
        (∀ id, (∀ A ∈ As, A.id ≠ id) → F_abs' id = F_abs id) →
        (∀ A ∈ As, (F_abs' A.id).length = A.entries.length) →
        extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
        extPin (Ω_mid.pushAbsList As) L S slotRes' U edges ectx' F_abs' shrReqs extShrRetired)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr (Ω_mid.pushAbsList As) env' extPin ∗ Ψ env' := by
  iintro Hinterp Hpool Hwp
  icases (CharonStateInterp_elim (fun wit => .rfl)) $$ Hinterp with ⟨%wit, Hbody⟩
  icases (toAbs_peek_body_pure sc γt γf fr Ω env_exec wit extPin) $$ Hbody with
    ⟨%⟨hwf, hcoh, hinj, hwire, huns, hsbLeaf, hEnv, hcoh_d, hmut_d, hsr_d, hp6⟩, Hbody⟩
  let br := hbr wit hwf hcoh hinj hwire huns hsbLeaf hEnv hcoh_d hmut_d hsr_d hp6
  unfold CharonStateInterpBody at Hbody
  icases Hbody with ⟨_, _, _, %hExtra,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  imod br.slot_step $$ [Hloc Han Hpoly HanonMut Hbdp] with
    ⟨%llbcLoc', %llbcAnon', %P_anonMut, %⟨hop_mid, hAnonMut_fin⟩, Hloc_m, Han_m, Hpoly_m, Hmut_p, #Hbdp', Hext⟩
  · iframe Hloc Han Hpoly HanonMut Hbdp
  iapply (CharonStateInterpBody_borToAbs_of_slots sc γt γf fr Ω Ω_mid env_exec wit
    llbcLoc' llbcAnon' P_anonMut hread hnoOut hnotBot hnotInBor hnotInShr hnoErased hty htoAbs hfresh hwrite
    hwf hcoh hinj hExtra.2.1 hExtra.2.2.2.1 hExtra.2.2.2.2.1 hExtra.2.2.2.2.2.1 hExtra.2.2.2.2.2.2.1
    hExtra.2.2.2.2.2.2.2.1 hExtra.2.2.2.2.2.2.2.2.1 hp6 hop_mid br.push hAnonMut_fin extPin
    (fun slotRes' ectx' F_abs' h1 h2 h3 h4 h5 =>
      hExtPin hwf wit.L wit.S wit.slotRes slotRes' wit.U wit.edges wit.ectx ectx' wit.F_abs F_abs'
        wit.shrReqs wit.extShrRetired h1 h2 h3 h4 h5 hExtra.2.2.2.2.2.2.2.2.2.2)
    TermPost Ψ) $$
    Hsglob Hloc_m Han_m Hpoly_m Hmut_p Hbdp' Hext Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret Hpool Hwp

/-- Default-`extPin` corollary of `CharonStateInterp_borToAbs_withExtPin`. -/
theorem CharonStateInterp_borToAbs
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    {h : SymHole} {v : SymVal} {regions : List RegionVar} {ty : SymTy} {As : List RegionAbs}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hread : h.read? Ω = some v) (hnoOut : v.hasOuterLoan = false) (hnotBot : v.isBot = false)
    (hnotInBor : h.insideBorrowMut = false) (hnotInShr : h.insideLoanShr = false)
    (hnoErased : regions.all (· != .erased) = true)
    (hty : valMatchesErasedTy krate sc.opaqueAdts v ty = true)
    (htoAbs : ToAbs krate sc.opaqueAdts v As)
    (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hwrite : h.write? Ω (.bot ty) = some Ω_mid)
    (hbr : ∀ wit : CharonStateWit sc γt Ω env_exec,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L →
      CharonWireCoherent Ω env_exec.innerOrigin wit.ectx →
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω →
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec →
      HiEnvEraseCoherent sc.env sc.ctx sc.bridge →
      ProjSlotTyCoherent Ω →
      MutLoanSlotTyCoherent sc.env wit.L wit.U Ω →
      SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ Ω.allLoans) →
      CharonPass6Coh sc γt Ω env_exec wit →
      BorToAbsBridge sc γt γf fr Ω Ω_mid env_exec wit h v As xf)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr (Ω_mid.pushAbsList As) env' ∗ Ψ env' :=
  CharonStateInterp_borToAbs_withExtPin sc γt γf fr Ω Ω_mid env_exec hread hnoOut hnotBot
    hnotInBor hnotInShr hnoErased hty htoAbs hfresh hwrite hbr
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) TermPost Ψ

/-- Full 20-conjunct Phase-2 `LUpd1` soundness of `StateRelStepWithEnv.borToAbs` preserving `extHook`
    (supporting both `.anonHole` and re-entrant `.localHole` via `BorToAbsLUpdBridge`). -/
theorem borToAbs_lupd1_of_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω_mid : SymState) (env_exec : SymExecEnv sc.ctx)
    {h : SymHole} {v : SymVal} {regions : List RegionVar} {ty : SymTy} {As : List RegionAbs}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hread : h.read? Ω = some v) (hnoOut : v.hasOuterLoan = false) (hnotBot : v.isBot = false)
    (hnotInBor : h.insideBorrowMut = false) (hnotInShr : h.insideLoanShr = false)
    (hnoErased : regions.all (· != .erased) = true)
    (hty : valMatchesErasedTy krate sc.opaqueAdts v ty = true)
    (htoAbs : ToAbs krate sc.opaqueAdts v As)
    (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hwrite : h.write? Ω (.bot ty) = some Ω_mid)
    (hbr : ∀ wit : CharonStateWit sc γt Ω env_exec,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L →
      CharonWireCoherent Ω env_exec.innerOrigin wit.ectx →
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω →
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec →
      HiEnvEraseCoherent sc.env sc.ctx sc.bridge →
      ProjSlotTyCoherent Ω →
      MutLoanSlotTyCoherent sc.env wit.L wit.U Ω →
      SlotResEraseCoherent sc.ctx wit.slotRes wit.L wit.U (· ∈ Ω.allLoans) →
      CharonPass6Coh sc γt Ω env_exec wit →
      BorToAbsLUpdBridge sc γt γf fr Ω Ω_mid env_exec wit h v As xf)
    (hExtPin : StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes slotRes' U edges ectx ectx' F_abs F_abs' shrReqs extShrRetired,
        (∀ ℓ, v.containsLoanMut ℓ = false → slotRes' (.loan ℓ) = slotRes (.loan ℓ)) →
        (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) →
        ectx'.edgeRes = ectx.edgeRes →
        (∀ id, (∀ A ∈ As, A.id ≠ id) → F_abs' id = F_abs id) →
        (∀ A ∈ As, (F_abs' A.id).length = A.entries.length) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
        extHook (Ω_mid.pushAbsList As) L S slotRes' U edges ectx' F_abs' shrReqs extShrRetired)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env', Ψ env' ∗ CharonStateInterp sc γt γf fr (Ω_mid.pushAbsList As) env' extHook) := by
  unfold LUpd1 LUpd
  iintro Hinterp Hwp Hframe Hpool
  icases (CharonStateInterp_elim (fun wit => .rfl)) $$ Hinterp with ⟨%wit, Hbody⟩
  icases (toAbs_peek_body_pure sc γt γf fr Ω env_exec wit extHook) $$ Hbody with
    ⟨%⟨hwf, hcoh, hinj, hwire, huns, hsbLeaf, hEnv, hcoh_d, hmut_d, hsr_d, hp6⟩, Hbody⟩
  let br := hbr wit hwf hcoh hinj hwire huns hsbLeaf hEnv hcoh_d hmut_d hsr_d hp6
  unfold CharonStateInterpBody at Hbody
  icases Hbody with ⟨_, _, _, %hExtra,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  ihave Hupd := br.slot_step_lupd $$ [Hloc Han Hpoly HanonMut Hbdp]
  · iframe Hloc Han Hpoly HanonMut Hbdp
  unfold LUpd1 LUpd at Hupd
  imod Hupd $$ Hframe Hpool with
    ⟨Hframe, Hpool, %llbcLoc', %llbcAnon', %P_anonMut, %⟨hop_mid, hAnonMut_fin⟩, Hloc_m, Han_m, Hpoly_m, Hmut_p, #Hbdp', Hext⟩
  imod (CharonStateInterpBody_borToAbs_of_slots sc γt γf fr Ω Ω_mid env_exec wit
    llbcLoc' llbcAnon' P_anonMut hread hnoOut hnotBot hnotInBor hnotInShr hnoErased hty htoAbs hfresh hwrite
    hwf hcoh hinj hExtra.2.1 hExtra.2.2.2.1 hExtra.2.2.2.2.1 hExtra.2.2.2.2.2.1 hExtra.2.2.2.2.2.2.1
    hExtra.2.2.2.2.2.2.2.1 hExtra.2.2.2.2.2.2.2.2.1 hp6 hop_mid br.push hAnonMut_fin extHook
    (fun slotRes' ectx' F_abs' h1 h2 h3 h4 h5 =>
      hExtPin hwf wit.L wit.S wit.slotRes slotRes' wit.U wit.edges wit.ectx ectx' wit.F_abs F_abs'
        wit.shrReqs wit.extShrRetired h1 h2 h3 h4 h5 hExtra.2.2.2.2.2.2.2.2.2.2)
    TermPost Ψ) $$
    Hsglob Hloc_m Han_m Hpoly_m Hmut_p Hbdp' Hext Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret Hpool Hwp
    with ⟨%env', Hpool', Hst', Hψ⟩
  imodintro
  iframe Hframe Hpool'
  iexists env'
  iframe Hψ Hst'

end BorToAbsSound


/-! ## Section 5: Silent Kernel Sanity Canaries -/

section StateRelSoundToAbsBorCanaries
private noncomputable example := @toAbs_findLoanShr?_push_pres
private noncomputable example := @extRootLoanMapInj_of_toAbs_push
private noncomputable example := @ToAbsExtractedResources_of_noBorrowMut_noLoanShr
private noncomputable example := @ToAbsExtractedResources_of_borrowMut_plain_modeA
private noncomputable example := @CharonStateInterpBody_pushToAbs_core
private noncomputable example := @CharonStateInterp_anonToAbs_withExtPin
private noncomputable example := @CharonStateInterp_anonToAbs
private noncomputable example := @anonToAbs_lupd1_of_ext
private noncomputable example := @BorToAbsLUpdBridge.of_localHole
private noncomputable example := @CharonStateInterp_borToAbs_withExtPin
private noncomputable example := @CharonStateInterp_borToAbs
private noncomputable example := @borToAbs_lupd1_of_ext
end StateRelSoundToAbsBorCanaries

end Aeneas.IrisWP
