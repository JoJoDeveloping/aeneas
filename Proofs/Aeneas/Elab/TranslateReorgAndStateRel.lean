import Proofs.Aeneas.Sym.Checker.DagOutlivesPrep

/-!
# Computable Reorg, StateRel, Place & Operand `ITree` Extractors (`M75a`)

Companion module to `Proofs.Aeneas.Elab.TranslateExprAndBody`:
provides computable Layer-1 `ITree` extractors and soundness proofs for
`ReorgStep` / `Reorg` (`extractReorgStepITree?`, `extractReorgTraceITree?`),
`ToAbsBackSync` (`extractToAbsBackSyncAux?`),
`StateRelStep` / `StateRel` (`extractStateRelStepITree?`, `extractStateRelTraceITree?`),
and `Place` / single-`Operand` (`extractPlaceExprITree?`, `extractOperandITree?`),
plus `tebRefreshCopyVal?_spec` and `tebApplyCopyUpd`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Elab

open Aeneas.Sym
open Aeneas.Sym.Checker
open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg
open Aeneas.Std
open Aeneas.ITree
open _root_.ITree (Effect ITree ITreeF)
open _root_.MiniRust.Iris (termE)

section ReorgAndStateRelITree

private theorem findSome?_lift_triple {α β γ : Type} (xs : List α)
    (f : α → Option γ) (g : α → Option (β × γ)) (c : γ)
    (hf : ∀ x, f x = (g x).map Prod.snd) (h : xs.findSome? f = some c) :
    ∃ b, xs.findSome? g = some (b, c) ∧ ∃ x ∈ xs, g x = some (b, c) := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?_cons] at h ⊢
    cases hgx : g x with
    | none =>
      have hfx : f x = none := by rw [hf, hgx]; rfl
      rw [hfx] at h
      obtain ⟨b, h1, y, hy, h2⟩ := ih h
      exact ⟨b, h1, y, .tail _ hy, h2⟩
    | some p =>
      have hfx : f x = some p.2 := by rw [hf, hgx]; rfl
      rw [hfx, Option.some.injEq] at h; subst h
      exact ⟨p.1, rfl, x, .head _, hgx⟩

def tebMatchProjBorrowsEntry? (Ω : SymState) (σ : SymId) (ty : SymTy) (R : List RegionVar)
    (A_anc : RegionAbs) (idx : Nat) : Option ((AbsId × List RegionVar) × SymState) :=
  match (A_anc.entries[idx]? : Option AbsProjEntry) with
  | some (.projLoans σ' ty' R') =>
    if σ' == σ && projMaskMatch ty R ty' R' then
      let pre := A_anc.entries.take idx
      let suf := A_anc.entries.drop (idx + 1)
      if Ω.findAbs? A_anc.id == some A_anc &&
         decide (Ω.UniqueAbsAt A_anc.id) &&
         A_anc.entries == pre ++ [.projLoans σ ty' R'] ++ suf &&
         (pre ++ suf).all (fun e => !(e.kind == .projLoans && e.symId? == some σ && e.regions == R')) &&
         Ω.abs.all (fun B => B.id == A_anc.id ||
           B.entries.all (fun e => !(e.kind == .projLoans && e.symId? == some σ && e.regions == R'))) then
        some ((A_anc.id, R'), Ω.updateAbsEntries A_anc.id (pre ++ suf))
      else none
    else none
  | _ => none

def tebMatchSymProjEntry? (Ω : SymState) (σ : SymId) (ty : SymTy) (R : List RegionVar)
    (A_anc : RegionAbs) (idx : Nat) : Option ((AbsId × List RegionVar) × SymState) :=
  match (A_anc.entries[idx]? : Option AbsProjEntry) with
  | some (.symProj σ' ty' R' true) =>
    if σ' == σ && projMaskMatch ty R ty' R' then
      let pre := A_anc.entries.take idx
      let suf := A_anc.entries.drop (idx + 1)
      if Ω.findAbs? A_anc.id == some A_anc &&
         decide (Ω.UniqueAbsAt A_anc.id) &&
         A_anc.entries == pre ++ [.symProj σ ty' R' true] ++ suf &&
         (pre ++ suf).all (fun e => !(e.kind == .symProj && e.symId? == some σ && e.regions == R' && e.isActiveLoan)) &&
         Ω.abs.all (fun B => B.id == A_anc.id ||
           B.entries.all (fun e => !(e.kind == .symProj && e.symId? == some σ && e.regions == R' && e.isActiveLoan))) then
        some ((A_anc.id, R'), Ω.updateAbsEntries A_anc.id (pre ++ suf))
      else none
    else none
  | _ => none

def tebExtractReleaseAbsEntriesSyms? (allowNested : Bool) (releasingAid : AbsId) (Ω : SymState) :
    List AbsProjEntry →
    Option (List (LLBC.Loan × SymId × SymTy) × List (AbsId × SymId × List RegionVar) × SymState)
  | [] => some ([], [], Ω)
  | .borrowShr ℓ ty :: es =>
    let u := Ω.freshAnon
    tebExtractReleaseAbsEntriesSyms? allowNested releasingAid (Ω.setAnon u (.borrowShr ℓ ty)) es
  | .borrowMut ℓ v' :: es =>
    match v'.absBorrowMutPointeeTy? with
    | some ty =>
      if !v'.hasLoans && !v'.hasBorrows && (allowNested || !ty.hasBorrows) &&
         (!ty.hasBorrows || childProjLoansCover releasingAid ty Ω.abs) then
        let u := Ω.freshAnon
        let σ := Ω.freshSym
        let Ω₁ := Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))
        let Ω₂ := if ty.hasBorrows then { Ω₁ with abs := depositChildProjLoans releasingAid σ ty Ω₁.abs } else Ω₁
        (tebExtractReleaseAbsEntriesSyms? allowNested releasingAid Ω₂ es).map fun (os, pl, Ω') =>
          ((ℓ, σ, ty) :: os, pl, Ω')
      else none
    | none => none
  | .projBorrows σ ty R :: es =>
    let match? := Ω.abs.findSome? fun A_anc =>
      (List.range A_anc.entries.length).findSome? (tebMatchProjBorrowsEntry? Ω σ ty R A_anc)
    match match? with
    | some ((ancId, R'), Ω₁) =>
      (tebExtractReleaseAbsEntriesSyms? allowNested releasingAid Ω₁ es).map fun (os, pl, Ω') =>
        (os, (ancId, σ, R') :: pl, Ω')
    | none => none
  | .symProj σ ty R false :: es =>
    let match? := Ω.abs.findSome? fun A_anc =>
      (List.range A_anc.entries.length).findSome? (tebMatchSymProjEntry? Ω σ ty R A_anc)
    match match? with
    | some ((ancId, R'), Ω₁) =>
      (tebExtractReleaseAbsEntriesSyms? allowNested releasingAid Ω₁ es).map fun (os, pl, Ω') =>
        (os, (ancId, σ, R') :: pl, Ω')
    | none => none
  | .loanMut _ _ :: _ | .loanShr _ _ :: _ | .projLoans _ _ _ :: _ | .symProj _ _ _ true :: _ => none

private theorem tebMatchProjBorrowsEntry?_map (Ω : SymState) (σ : SymId) (ty : SymTy) (R : List RegionVar)
    (A_anc : RegionAbs) (idx : Nat) :
    (match (A_anc.entries[idx]? : Option AbsProjEntry) with
      | some (.projLoans σ' ty' R') =>
        if σ' == σ && projMaskMatch ty R ty' R' then
          let pre := A_anc.entries.take idx
          let suf := A_anc.entries.drop (idx + 1)
          if Ω.findAbs? A_anc.id == some A_anc &&
             decide (Ω.UniqueAbsAt A_anc.id) &&
             A_anc.entries == pre ++ [.projLoans σ ty' R'] ++ suf &&
             (pre ++ suf).all (fun e => !(e.kind == .projLoans && e.symId? == some σ && e.regions == R')) &&
             Ω.abs.all (fun B => B.id == A_anc.id ||
               B.entries.all (fun e => !(e.kind == .projLoans && e.symId? == some σ && e.regions == R'))) then
            some (Ω.updateAbsEntries A_anc.id (pre ++ suf))
          else none
        else none
      | _ => none) =
    (tebMatchProjBorrowsEntry? Ω σ ty R A_anc idx).map Prod.snd := by
  dsimp only [tebMatchProjBorrowsEntry?]
  cases (A_anc.entries[idx]? : Option AbsProjEntry) with
  | none => rfl
  | some e => cases e with
    | projLoans _ _ _ => dsimp only; split; { split <;> rfl }; rfl
    | _ => rfl

private theorem tebMatchSymProjEntry?_map (Ω : SymState) (σ : SymId) (ty : SymTy) (R : List RegionVar)
    (A_anc : RegionAbs) (idx : Nat) :
    (match (A_anc.entries[idx]? : Option AbsProjEntry) with
      | some (.symProj σ' ty' R' true) =>
        if σ' == σ && projMaskMatch ty R ty' R' then
          let pre := A_anc.entries.take idx
          let suf := A_anc.entries.drop (idx + 1)
          if Ω.findAbs? A_anc.id == some A_anc &&
             decide (Ω.UniqueAbsAt A_anc.id) &&
             A_anc.entries == pre ++ [.symProj σ ty' R' true] ++ suf &&
             (pre ++ suf).all (fun e => !(e.kind == .symProj && e.symId? == some σ && e.regions == R' && e.isActiveLoan)) &&
             Ω.abs.all (fun B => B.id == A_anc.id ||
               B.entries.all (fun e => !(e.kind == .symProj && e.symId? == some σ && e.regions == R' && e.isActiveLoan))) then
            some (Ω.updateAbsEntries A_anc.id (pre ++ suf))
          else none
        else none
      | _ => none) =
    (tebMatchSymProjEntry? Ω σ ty R A_anc idx).map Prod.snd := by
  dsimp only [tebMatchSymProjEntry?]
  cases (A_anc.entries[idx]? : Option AbsProjEntry) with
  | none => rfl
  | some e => cases e with
    | symProj σ' ty' R' isL =>
      cases isL with
      | false => rfl
      | true => dsimp only; split; { split <;> rfl }; rfl
    | _ => rfl

private theorem tebExtractReleaseAbsEntriesSyms?_sound {allowNested : Bool} {releasingAid : AbsId}
    {Ω Ω' : SymState} {es : List AbsProjEntry}
    (h : releaseAbsEntries? allowNested releasingAid Ω es = some Ω') :
    ∃ outSyms projLinks,
      tebExtractReleaseAbsEntriesSyms? allowNested releasingAid Ω es = some (outSyms, projLinks, Ω') ∧
      ReleaseAbsEntriesSyms allowNested releasingAid Ω es outSyms projLinks Ω' := by
  induction es generalizing Ω Ω' with
  | nil =>
    simp only [releaseAbsEntries?, Option.some.injEq] at h; subst h
    exact ⟨[], [], rfl, .nil Ω⟩
  | cons e es ih =>
    cases e with
    | borrowShr ℓ ty =>
      obtain ⟨os, pl, hex, hos⟩ := ih h
      exact ⟨os, pl, hex, .borrowShr Ω.freshAnon_isFresh hos⟩
    | borrowMut ℓ v' =>
      simp only [releaseAbsEntries?] at h
      cases hty : v'.absBorrowMutPointeeTy? with
      | none => simp [hty] at h
      | some ty =>
        simp only [hty] at h
        split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨⟨hnl, hnb⟩, hflatB⟩, hcovB⟩
        have hflat : allowNested = false → ty.hasBorrows = false := fun hf => by subst hf; simpa using hflatB
        have hcover : ty.hasBorrows = true → childProjLoansCover releasingAid ty Ω.abs = true := fun htb => by
          rcases hcovB with hfb | hc
          · rw [htb] at hfb; cases hfb
          · exact hc
        obtain ⟨os, pl, hex, hos⟩ := ih h
        refine ⟨(ℓ, Ω.freshSym, ty) :: os, pl, ?_,
          .borrowMut hty ⟨hnl, hnb⟩ hflat Ω.freshAnon_isFresh Ω.freshSym_isFresh Ω.freshSym_gt_allSyms hcover hos⟩
        simp only [tebExtractReleaseAbsEntriesSyms?, hty, hnl, hnb, Bool.not_false, Bool.true_and,
          hex, Option.map_some]
        split at hex <;> simp_all
    | projBorrows σ ty R =>
      simp only [releaseAbsEntries?] at h
      split at h <;> try contradiction
      rename_i Ω₁ hm
      have hmapA : ∀ A_anc : RegionAbs,
          (List.range A_anc.entries.length).findSome? (fun idx =>
            match (A_anc.entries[idx]? : Option AbsProjEntry) with
            | some (.projLoans σ' ty' R') =>
              if σ' == σ && projMaskMatch ty R ty' R' then
                let pre := A_anc.entries.take idx
                let suf := A_anc.entries.drop (idx + 1)
                if Ω.findAbs? A_anc.id == some A_anc &&
                   decide (Ω.UniqueAbsAt A_anc.id) &&
                   A_anc.entries == pre ++ [.projLoans σ ty' R'] ++ suf &&
                   (pre ++ suf).all (fun e => !(e.kind == .projLoans && e.symId? == some σ && e.regions == R')) &&
                   Ω.abs.all (fun B => B.id == A_anc.id ||
                     B.entries.all (fun e => !(e.kind == .projLoans && e.symId? == some σ && e.regions == R'))) then
                  some (Ω.updateAbsEntries A_anc.id (pre ++ suf))
                else none
              else none
            | _ => none) =
          ((List.range A_anc.entries.length).findSome? (tebMatchProjBorrowsEntry? Ω σ ty R A_anc)).map Prod.snd := by
        intro A_anc
        rw [List.map_findSome? (f := tebMatchProjBorrowsEntry? Ω σ ty R A_anc) (g := Prod.snd)]
        congr 1; funext idx; exact tebMatchProjBorrowsEntry?_map Ω σ ty R A_anc idx
      obtain ⟨⟨ancId, R'⟩, hfind, A_anc, _, hA⟩ := findSome?_lift_triple Ω.abs _ _ Ω₁ hmapA hm
      obtain ⟨idx, _, hidx⟩ := dagPrep_findSome?_mem hA
      dsimp only [tebMatchProjBorrowsEntry?] at hidx
      split at hidx <;> try contradiction
      rename_i σ' ty' R'' _
      split at hidx <;> try contradiction
      rename_i hmatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨rfl, hmask⟩
      split at hidx <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq] at hcond hidx
      rcases hcond with ⟨⟨⟨⟨hanc, huniq⟩, hentries⟩, hslot⟩, hall⟩
      rcases hidx with ⟨⟨rfl, rfl⟩, rfl⟩
      have huniqSlot : ∀ e ∈ A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1),
          ¬ (e.kind = .projLoans ∧ e.symId? = some σ' ∧ e.regions = R'') := by
        intro e he ⟨hk, hs, hr⟩; have he' := List.all_eq_true.mp hslot e he; simp [hk, hs, hr] at he'
      have huniqLender : ∀ B ∈ Ω.abs, B.id ≠ A_anc.id → ∀ e ∈ B.entries,
          ¬ (e.kind = .projLoans ∧ e.symId? = some σ' ∧ e.regions = R'') := by
        intro B hB hne e he ⟨hk, hs, hr⟩
        have hB' := List.all_eq_true.mp hall B hB
        simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at hB'
        have he' := List.all_eq_true.mp hB' e he; simp [hk, hs, hr] at he'
      obtain ⟨os, pl, hex, hos⟩ := ih h
      refine ⟨os, (A_anc.id, σ', R'') :: pl, ?_, .projBorrows hanc huniq hentries huniqSlot huniqLender hmask hos⟩
      rw [tebExtractReleaseAbsEntriesSyms?.eq_def]; dsimp only
      rw [hfind]; simp [hex]
    | symProj σ ty R isLoan =>
      cases isLoan with
      | true => simp [releaseAbsEntries?] at h
      | false =>
        simp only [releaseAbsEntries?] at h
        split at h <;> try contradiction
        rename_i Ω₁ hm
        have hmapA : ∀ A_anc : RegionAbs,
            (List.range A_anc.entries.length).findSome? (fun idx =>
              match (A_anc.entries[idx]? : Option AbsProjEntry) with
              | some (.symProj σ' ty' R' true) =>
                if σ' == σ && projMaskMatch ty R ty' R' then
                  let pre := A_anc.entries.take idx
                  let suf := A_anc.entries.drop (idx + 1)
                  if Ω.findAbs? A_anc.id == some A_anc &&
                     decide (Ω.UniqueAbsAt A_anc.id) &&
                     A_anc.entries == pre ++ [.symProj σ ty' R' true] ++ suf &&
                     (pre ++ suf).all (fun e => !(e.kind == .symProj && e.symId? == some σ && e.regions == R' && e.isActiveLoan)) &&
                     Ω.abs.all (fun B => B.id == A_anc.id ||
                       B.entries.all (fun e => !(e.kind == .symProj && e.symId? == some σ && e.regions == R' && e.isActiveLoan))) then
                    some (Ω.updateAbsEntries A_anc.id (pre ++ suf))
                  else none
                else none
              | _ => none) =
            ((List.range A_anc.entries.length).findSome? (tebMatchSymProjEntry? Ω σ ty R A_anc)).map Prod.snd := by
          intro A_anc
          rw [List.map_findSome? (f := tebMatchSymProjEntry? Ω σ ty R A_anc) (g := Prod.snd)]
          congr 1; funext idx; exact tebMatchSymProjEntry?_map Ω σ ty R A_anc idx
        obtain ⟨⟨ancId, R'⟩, hfind, A_anc, _, hA⟩ := findSome?_lift_triple Ω.abs _ _ Ω₁ hmapA hm
        obtain ⟨idx, _, hidx⟩ := dagPrep_findSome?_mem hA
        dsimp only [tebMatchSymProjEntry?] at hidx
        split at hidx <;> try contradiction
        rename_i σ' ty' R'' _
        split at hidx <;> try contradiction
        rename_i hmatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        rcases hmatch with ⟨rfl, hmask⟩
        split at hidx <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq] at hcond hidx
        rcases hcond with ⟨⟨⟨⟨hanc, huniq⟩, hentries⟩, hslot⟩, hall⟩
        rcases hidx with ⟨⟨rfl, rfl⟩, rfl⟩
        have huniqSlot : ∀ e ∈ A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1),
            ¬ (e.kind = .symProj ∧ e.symId? = some σ' ∧ e.regions = R'' ∧ e.isActiveLoan = true) := by
          intro e he ⟨hk, hs, hr, ha⟩; have he' := List.all_eq_true.mp hslot e he; simp [hk, hs, hr, ha] at he'
        have huniqLender : ∀ B ∈ Ω.abs, B.id ≠ A_anc.id → ∀ e ∈ B.entries,
            ¬ (e.kind = .symProj ∧ e.symId? = some σ' ∧ e.regions = R'' ∧ e.isActiveLoan = true) := by
          intro B hB hne e he ⟨hk, hs, hr, ha⟩
          have hB' := List.all_eq_true.mp hall B hB
          simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at hB'
          have he' := List.all_eq_true.mp hB' e he; simp [hk, hs, hr, ha] at he'
        obtain ⟨os, pl, hex, hos⟩ := ih h
        refine ⟨os, (A_anc.id, σ', R'') :: pl, ?_, .symProjBorrow hanc huniq hentries huniqSlot huniqLender hmask hos⟩
        rw [tebExtractReleaseAbsEntriesSyms?.eq_def]; dsimp only
        rw [hfind]; simp [hex]
    | loanMut _ _ | loanShr _ _ | projLoans _ _ _ => simp [releaseAbsEntries?] at h

private theorem tebFindSome?_map_snd {α β γ : Type} (xs : List α) (f : α → Option (β × γ))
    (b : β) (c : γ) (h : xs.findSome? f = some (b, c)) :
    xs.findSome? (fun x => (f x).map Prod.snd) = some c := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?_cons] at h ⊢
    cases hx : f x with
    | none => rw [hx] at h; exact ih h
    | some p => rw [hx, Option.some.injEq] at h; subst h; rfl

theorem tebExtractReleaseAbsEntriesSyms?_to_releaseAbsEntries? (allowNested : Bool) (releasingAid : AbsId) :
    ∀ (es : List AbsProjEntry) (Ω Ω' : SymState)
      (outSyms : List (LLBC.Loan × SymId × SymTy))
      (projLinks : List (AbsId × SymId × List RegionVar)),
      tebExtractReleaseAbsEntriesSyms? allowNested releasingAid Ω es = some (outSyms, projLinks, Ω') →
      releaseAbsEntries? allowNested releasingAid Ω es = some Ω'
  | [], _, _, _, _, h => by
    simp only [tebExtractReleaseAbsEntriesSyms?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl⟩; rfl
  | e :: es, Ω, Ω', outSyms, projLinks, h => by
    cases e with
    | borrowShr _ _ =>
      exact tebExtractReleaseAbsEntriesSyms?_to_releaseAbsEntries? allowNested releasingAid es _ Ω' outSyms projLinks h
    | borrowMut _ v' =>
      dsimp only [tebExtractReleaseAbsEntriesSyms?] at h
      cases hty : v'.absBorrowMutPointeeTy? with
      | none => rw [hty] at h; cases h
      | some ty =>
        rw [hty] at h; dsimp only at h
        split at h <;> try contradiction
        rw [Option.map_eq_some_iff] at h
        rcases h with ⟨⟨os, pl, Ω_mid⟩, hex, _, _, rfl⟩
        dsimp only [releaseAbsEntries?]
        rw [hty]; dsimp only
        split
        · exact tebExtractReleaseAbsEntriesSyms?_to_releaseAbsEntries? allowNested releasingAid es _ Ω_mid os pl hex
        · rename_i hc _; exact absurd hc (by assumption)
    | projBorrows σ ty R =>
      dsimp only [tebExtractReleaseAbsEntriesSyms?] at h
      split at h <;> try contradiction
      rename_i ancId R' Ω₁ hm
      rw [Option.map_eq_some_iff] at h
      rcases h with ⟨⟨os, pl, Ω_mid⟩, hex, _, _, rfl⟩
      dsimp only [releaseAbsEntries?]
      have hOuter := tebFindSome?_map_snd Ω.abs _ (ancId, R') Ω₁ hm
      have heqF : (fun A_anc : RegionAbs =>
          (List.range A_anc.entries.length).findSome? (fun idx =>
            match (A_anc.entries[idx]? : Option AbsProjEntry) with
            | some (.projLoans σ' ty' R') =>
              if σ' == σ && projMaskMatch ty R ty' R' then
                if Ω.findAbs? A_anc.id == some A_anc && decide (Ω.UniqueAbsAt A_anc.id) &&
                   A_anc.entries == A_anc.entries.take idx ++ [.projLoans σ ty' R'] ++ A_anc.entries.drop (idx + 1) &&
                   (A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1)).all
                     (fun e => !(e.kind == .projLoans && e.symId? == some σ && e.regions == R')) &&
                   Ω.abs.all (fun B => B.id == A_anc.id ||
                     B.entries.all (fun e => !(e.kind == .projLoans && e.symId? == some σ && e.regions == R'))) then
                  some (Ω.updateAbsEntries A_anc.id (A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1)))
                else none
              else none
            | _ => none)) =
          (fun A_anc : RegionAbs =>
            ((List.range A_anc.entries.length).findSome? (tebMatchProjBorrowsEntry? Ω σ ty R A_anc)).map Prod.snd) := by
        funext A_anc
        rw [List.map_findSome?]
        congr 1; funext idx
        exact tebMatchProjBorrowsEntry?_map Ω σ ty R A_anc idx
      have hm' : (Ω.abs.findSome? fun A_anc : RegionAbs =>
          (List.range A_anc.entries.length).findSome? (fun idx =>
            match (A_anc.entries[idx]? : Option AbsProjEntry) with
            | some (.projLoans σ' ty' R') =>
              if σ' == σ && projMaskMatch ty R ty' R' then
                if Ω.findAbs? A_anc.id == some A_anc && decide (Ω.UniqueAbsAt A_anc.id) &&
                   A_anc.entries == A_anc.entries.take idx ++ [.projLoans σ ty' R'] ++ A_anc.entries.drop (idx + 1) &&
                   (A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1)).all
                     (fun e => !(e.kind == .projLoans && e.symId? == some σ && e.regions == R')) &&
                   Ω.abs.all (fun B => B.id == A_anc.id ||
                     B.entries.all (fun e => !(e.kind == .projLoans && e.symId? == some σ && e.regions == R'))) then
                  some (Ω.updateAbsEntries A_anc.id (A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1)))
                else none
              else none
            | _ => none)) = some Ω₁ := by
        rw [heqF]; exact hOuter
      erw [hm']
      exact tebExtractReleaseAbsEntriesSyms?_to_releaseAbsEntries? allowNested releasingAid es Ω₁ Ω_mid os pl hex
    | symProj σ ty R isL =>
      cases isL with
      | true => simp [tebExtractReleaseAbsEntriesSyms?] at h
      | false =>
        dsimp only [tebExtractReleaseAbsEntriesSyms?] at h
        split at h <;> try contradiction
        rename_i ancId R' Ω₁ hm
        rw [Option.map_eq_some_iff] at h
        rcases h with ⟨⟨os, pl, Ω_mid⟩, hex, _, _, rfl⟩
        dsimp only [releaseAbsEntries?]
        have hOuter := tebFindSome?_map_snd Ω.abs _ (ancId, R') Ω₁ hm
        have heqF : (fun A_anc : RegionAbs =>
            (List.range A_anc.entries.length).findSome? (fun idx =>
              match (A_anc.entries[idx]? : Option AbsProjEntry) with
              | some (.symProj σ' ty' R' true) =>
                if σ' == σ && projMaskMatch ty R ty' R' then
                  if Ω.findAbs? A_anc.id == some A_anc && decide (Ω.UniqueAbsAt A_anc.id) &&
                     A_anc.entries == A_anc.entries.take idx ++ [.symProj σ ty' R' true] ++ A_anc.entries.drop (idx + 1) &&
                     (A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1)).all
                       (fun e => !(e.kind == .symProj && e.symId? == some σ && e.regions == R' && e.isActiveLoan)) &&
                     Ω.abs.all (fun B => B.id == A_anc.id ||
                       B.entries.all (fun e => !(e.kind == .symProj && e.symId? == some σ && e.regions == R' && e.isActiveLoan))) then
                    some (Ω.updateAbsEntries A_anc.id (A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1)))
                  else none
                else none
              | _ => none)) =
            (fun A_anc : RegionAbs =>
              ((List.range A_anc.entries.length).findSome? (tebMatchSymProjEntry? Ω σ ty R A_anc)).map Prod.snd) := by
          funext A_anc
          rw [List.map_findSome?]
          congr 1; funext idx
          exact tebMatchSymProjEntry?_map Ω σ ty R A_anc idx
        have hm' : (Ω.abs.findSome? fun A_anc : RegionAbs =>
            (List.range A_anc.entries.length).findSome? (fun idx =>
              match (A_anc.entries[idx]? : Option AbsProjEntry) with
              | some (.symProj σ' ty' R' true) =>
                if σ' == σ && projMaskMatch ty R ty' R' then
                  if Ω.findAbs? A_anc.id == some A_anc && decide (Ω.UniqueAbsAt A_anc.id) &&
                     A_anc.entries == A_anc.entries.take idx ++ [.symProj σ ty' R' true] ++ A_anc.entries.drop (idx + 1) &&
                     (A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1)).all
                       (fun e => !(e.kind == .symProj && e.symId? == some σ && e.regions == R' && e.isActiveLoan)) &&
                     Ω.abs.all (fun B => B.id == A_anc.id ||
                       B.entries.all (fun e => !(e.kind == .symProj && e.symId? == some σ && e.regions == R' && e.isActiveLoan))) then
                    some (Ω.updateAbsEntries A_anc.id (A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1)))
                  else none
                else none
              | _ => none)) = some Ω₁ := by
          rw [heqF]; exact hOuter
        erw [hm']
        exact tebExtractReleaseAbsEntriesSyms?_to_releaseAbsEntries? allowNested releasingAid es Ω₁ Ω_mid os pl hex
    | loanMut _ _ | loanShr _ _ | projLoans _ _ _ => simp [tebExtractReleaseAbsEntriesSyms?] at h

/-- Extract the Layer-1 `SymExecEnv` transformer `xf` for a single `ReorgStep`. -/
def extractReorgStepITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (step : ReorgStep) :
    Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))) :=
  if !dagPrep_reorgStepWithEnvOk krate opaqueAdts ctx.aliasFuel Ω step then none
  else match step with
  | .endMutLoan h_loan h_bor =>
    match reorgEndMutLoan? Ω h_loan h_bor, h_loan.read? Ω, h_bor.read? Ω with
    | some Ω', some (.loanMut ℓ ty), some (.borrowMut _ v_in) =>
      match h_loan with
      | .symHole _ => some (Ω', endMutLoanLocalEnv ctx ty v_in)
      | .absHole aid _ _ =>
        let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v_in ty
        some (Ω', fun env => match valOf env with
          | some a => pure (env.partialApplyKey aid (.loan ℓ) ty a)
          | none => Aeneas.ITree.ub "missing endMutLoan value")
    | _, _, _ => none
  | .endShrLoan h_loan =>
    (reorgEndShrLoan? Ω h_loan).map (·, fun env => pure env)
  | .endShrBorHole h_bor =>
    (reorgEndShrBorHole? Ω h_bor).map (·, fun env => pure env)
  | .activateResBor h_loan h_bor =>
    (reorgActivateResBor? Ω h_loan h_bor).map (·, fun env => pure env)
  | .expandSymTuple t =>
    match reorgExpandSymTuple? Ω t, t.read? Ω with
    | some Ω', some (.sym σ (.tuple elemTys)) =>
      let σs := Ω.freshSymsList elemTys.length
      some (Ω', fun env => match env.vals σ (.tuple elemTys) with
        | none => Aeneas.ITree.ub "missing sym tuple"
        | some a_tup =>
          let tup := cast (ctx.carrier_tuple elemTys) a_tup
          match bindSymsRightProd? ctx σs elemTys tup env.vals with
          | some Γ' => pure (env.withVals (fun _ => Γ'))
          | none => Aeneas.ITree.ub "tuple arity mismatch")
    | _, _ => none
  | .expandSymBTuple t =>
    match reorgExpandSymBTuple? Ω t, t.read? Ω with
    | some Ω', some (.symB σ (.tuple elemTys)) =>
      let σs := Ω.freshSymsList elemTys.length
      match t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) with
      | some Ω₁ =>
        some (Ω', fun env => match env.vals σ (.tuple elemTys) with
          | none => Aeneas.ITree.ub "missing symB tuple"
          | some a_tup =>
            let tup := cast (ctx.carrier_tuple elemTys) a_tup
            match bindSymsRightProd? ctx σs elemTys tup env.vals with
            | some Γ' => pure (prePackTupleBacks ctx Ω₁.abs σ σs elemTys tup (env.withVals (fun _ => Γ')))
            | none => Aeneas.ITree.ub "tuple arity mismatch")
      | none => none
    | _, _ => none
  | .expandSymStruct t =>
    match reorgExpandSymStruct? krate opaqueAdts Ω t, t.read? Ω with
    | some Ω', some (.sym σ (.adt id rs ts cs trs)) =>
      match structAdtFields? krate opaqueAdts id rs ts cs trs with
      | some (var?, fieldTys) =>
        let σs := Ω.freshSymsList fieldTys.length
        some (Ω', fun env => match env.vals σ (.adt id rs ts cs trs) with
          | none => Aeneas.ITree.ub "missing sym struct"
          | some a_adt =>
            match var? with
            | none =>
              match ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt with
              | some tup =>
                match bindSymsRightProd? ctx σs fieldTys tup env.vals with
                | some Γ' => pure (env.withVals (fun _ => Γ'))
                | none => Aeneas.ITree.ub "struct arity mismatch"
              | none => Aeneas.ITree.ub "unpackStruct failed"
            | some _ =>
              match ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt with
              | some (_, _, ⟨fts, tup⟩) =>
                match bindSymPairsTyped? ctx (σs.zip fieldTys) (unpackRightProd ctx fts tup) env.vals with
                | some Γ' => pure (env.withVals (fun _ => Γ'))
                | none => Aeneas.ITree.ub "variant struct arity mismatch"
              | none => Aeneas.ITree.ub "unpackVariant failed")
      | none => none
    | _, _ => none
  | .expandSymBStruct t =>
    match reorgExpandSymBStruct? krate opaqueAdts Ω t, t.read? Ω with
    | some Ω', some (.symB σ (.adt id rs ts cs trs)) =>
      match structAdtFields? krate opaqueAdts id rs ts cs trs with
      | some (var?, fieldTys) =>
        let σs := Ω.freshSymsList fieldTys.length
        let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
        let v_new := match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs
        match t.replaceWithVal? Ω v_new with
        | some Ω₁ =>
          some (Ω', fun env => match env.vals σ (.adt id rs ts cs trs) with
            | none => Aeneas.ITree.ub "missing symB struct"
            | some a_adt =>
              match var? with
              | none =>
                match ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt with
                | some tup =>
                  match bindSymsRightProd? ctx σs fieldTys tup env.vals with
                  | some Γ' =>
                    pure (prePackAdtBacks ctx Ω₁.abs σ id rs ts cs trs none fieldTys tup
                      (σs.zip fieldTys) (env.withVals (fun _ => Γ')))
                  | none => Aeneas.ITree.ub "struct arity mismatch"
                | none => Aeneas.ITree.ub "unpackStruct failed"
              | some (vid, _) =>
                match ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt with
                | some (_, _, ⟨fts, tup⟩) =>
                  match bindSymPairsTyped? ctx (σs.zip fieldTys) (unpackRightProd ctx fts tup) env.vals with
                  | some Γ' =>
                    pure (prePackAdtBacks ctx Ω₁.abs σ id rs ts cs trs (some vid) fts tup
                      (σs.zip fieldTys) (env.withVals (fun _ => Γ')))
                  | none => Aeneas.ITree.ub "variant struct arity mismatch"
                | none => Aeneas.ITree.ub "unpackVariant failed")
        | none => none
      | none => none
    | _, _ => none
  | .expandSymBox t =>
    match reorgExpandSymBox? Ω t, t.read? Ω with
    | some Ω', some (.sym σ (.box innerTy)) =>
      let σ' := Ω.freshSym
      some (Ω', fun env => match env.vals σ (.box innerTy) with
        | some a_box => pure (env.insertVal σ' innerTy (cast (ctx.carrier_box innerTy) a_box))
        | none => Aeneas.ITree.ub "missing sym box")
    | _, _ => none
  | .expandSymBBox t =>
    match reorgExpandSymBBox? Ω t, t.read? Ω with
    | some Ω', some (.symB σ (.box innerTy)) =>
      let σ' := Ω.freshSym
      match t.replaceWithVal? Ω (.box (SymVal.mkSym σ' innerTy)) with
      | some Ω₁ =>
        some (Ω', fun env => match env.vals σ (.box innerTy) with
          | some a_box =>
            let env₁ := env.insertVal σ' innerTy (cast (ctx.carrier_box innerTy) a_box)
            pure (prePackBoxBacks ctx Ω₁.abs σ σ' innerTy env₁)
          | none => Aeneas.ITree.ub "missing symB box")
      | none => none
    | _, _ => none
  | .expandSymRefMut h =>
    match reorgExpandSymRefMut? Ω h, h.read? Ω with
    | some Ω', some (.symB σ (.ref ρ innerTy .Mut)) =>
      let ℓ := Ω.freshLoan
      let σ_in := Ω.freshSym
      let aid := Ω.freshAbsId
      some (Ω', fun env => match env.vals σ (.ref ρ innerTy .Mut) with
        | some a_ref =>
          let env₁ := (env.insertVal σ_in innerTy (cast (ctx.carrier_ref ρ innerTy .Mut) a_ref)).mintFreshLoan Ω.allLoans ℓ
          pure (env₁.insertBack aid fun m_in =>
            match m_in.getTyped? (.loan ℓ) innerTy with
            | some a => pure ((SlotValMap.empty ctx).insert (.proj σ ρ) innerTy a)
            | none => Aeneas.ITree.ub "missing expandSymRefMut input")
        | none => Aeneas.ITree.ub "missing symB mut ref")
    | _, _ => none
  | .expandSymRefShr t =>
    match reorgExpandSymRefShr? Ω t, t.read? Ω with
    | some Ω', some (.symB σ (.ref ρ innerTy .Shared)) =>
      let ℓ := Ω.freshLoan
      let σ_in := Ω.freshSym
      some (Ω', fun env => match env.vals σ (.ref ρ innerTy .Shared) with
        | some a_ref =>
          let env₁ := (env.insertVal σ_in innerTy (cast (ctx.carrier_ref ρ innerTy .Shared) a_ref)).mintFreshLoan Ω.allLoans ℓ
          let env₂ := if innerTy.hasBorrows then
            Ω.abs.foldl (fun envAcc A =>
              let rem := A.entries.foldl (fun (acc : List RegionVar) e =>
                match e with
                | .projLoans σ' _ R | .symProj σ' _ R true =>
                  if σ' == σ then acc ++ R.filter (fun r => innerTy.containsRegion r && (innerTy.giveBackSlotTy? [r]).isSome)
                  else acc
                | _ => acc) []
              if rem.isEmpty then envAcc
              else envAcc.preMapBack A.id (fun m_in => rem.foldl (fun acc r => acc.erase (.proj σ_in r)) m_in)) env₁
            else env₁
          pure env₂
        | none => Aeneas.ITree.ub "missing symB shr ref")
    | _, _ => none
  | .splitPendingMutBorrow h_loan h_bor pipeId R_reg =>
    match reorgSplitPendingMutBorrow? Ω h_loan h_bor pipeId R_reg, h_loan, h_loan.read? Ω, h_bor.read? Ω with
    | some Ω', .absHole outerId _ .hole, some (.loanMut ℓ ty_in), some (.borrowMut _ v_inner) =>
      let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v_inner ty_in
      some (Ω', fun env => match valOf env with
        | none => Aeneas.ITree.ub "missing splitPendingMutBorrow value"
        | some a =>
          let vo := (splitPendingByTy R_reg v_inner ty_in).1
          let env_pa := env.partialApplyKey outerId (.loan ℓ) ty_in a
          let env₁ :=
            if vo.hasBorrows then
              env_pa.postMapBack outerId
                (fun m_out => (splitPendingOuterMap ctx R_reg v_inner ty_in a).union m_out)
            else env_pa
          pure (env₁.postMapBack pipeId
            (splitPendingPostMap ctx (env.innerOrigin ℓ) R_reg v_inner ty_in)))
    | _, _, _, _ => none
  | .splitPendingMutBorrowMulti h_loan h_bor targets =>
    match reorgSplitPendingMutBorrowMulti? Ω h_loan h_bor targets, h_loan, h_loan.read? Ω, h_bor.read? Ω with
    | some Ω', .absHole outerId _ .hole, some (.loanMut ℓ ty_in), some (.borrowMut _ v_inner) =>
      let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v_inner ty_in
      some (Ω', fun env => match valOf env with
        | none => Aeneas.ITree.ub "missing splitPendingMutBorrowMulti value"
        | some a =>
          let R_all := targets.flatMap SplitPendingTarget.R_reg
          let vo := (splitPendingByTyDag R_all v_inner ty_in).1
          let env_pa := env.partialApplyKey outerId (.loan ℓ) ty_in a
          let env₁ :=
            if vo.hasBorrows then
              env_pa.postMapBack outerId
                (fun m_out => (splitPendingOuterMap ctx R_all v_inner ty_in a).union m_out)
            else env_pa
          let ℓ_orig := env.innerOrigin ℓ
          pure (targets.foldl (fun envAcc t =>
            envAcc.postMapBack t.pipeId
              (splitPendingPostMap ctx ℓ_orig t.R_reg v_inner ty_in)) env₁))
    | _, _, _, _ => none
  | .endAbsFlat aid =>
    match Ω.findAbs? aid with
    | some A =>
      if decide (Ω.UniqueAbsAt aid) && A.canEndNow && Ω.abs.all (fun C => !C.parents.contains aid) then
        (tebExtractReleaseAbsEntriesSyms? false aid (Ω.removeAbs aid) A.entries).map fun (outSyms, projLinks, Ω') =>
          (Ω', execEndAbsBack ctx aid outSyms projLinks)
      else none
    | none => none
  | .endAbsDag aid =>
    match Ω.findAbs? aid with
    | some A =>
      if decide (Ω.UniqueAbsAt aid) && A.canEndNow then
        (tebExtractReleaseAbsEntriesSyms? true aid (Ω.removeAbs aid) A.entries).map fun (outSyms, projLinks, Ω_mid) =>
          (Ω_mid.removeParentAll aid,
           execEndAbsBack ctx aid outSyms projLinks ((Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id))
      else none
    | none => none

/-- Extract the Layer-1 `SymExecEnv` transformer `xf` for a `List ReorgStep` trace. -/
def extractReorgTraceITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) :
    List ReorgStep → Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)))
  | [] => if Ω.checkBoxDerefPtrsAlive 16 then some (Ω, fun env => pure env) else none
  | step :: rest =>
    match extractReorgStepITree? krate opaqueAdts ctx Ω step with
    | none => none
    | some (Ω₁, xf₁) =>
      (extractReorgTraceITree? krate opaqueAdts ctx Ω₁ rest).map fun (Ω₂, xf₂) =>
        (Ω₂, fun env => xf₁ env >>= xf₂)

theorem extractReorgStepITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState} {step : ReorgStep}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : checkReorgStepWithEnv? krate opaqueAdts ctx.aliasFuel Ω step = some Ω') :
    ∃ xf,
      extractReorgStepITree? krate opaqueAdts ctx Ω step = some (Ω', xf) ∧
      StaticLoansMono Ω Ω' ∧ ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω' xf := by
  dsimp only [checkReorgStepWithEnv?] at h
  split at h <;> try contradiction
  rename_i hok
  have hreorg := applyReorgStep?_sound h
  have hmono : StaticLoansMono Ω Ω' := staticLoans_eq_imp_mono hreorg.staticLoans_eq
  have hex0 : (!dagPrep_reorgStepWithEnvOk krate opaqueAdts ctx.aliasFuel Ω step) = false := by
    simp [hok]
  cases step with
  | endMutLoan h_loan h_bor =>
    dsimp only [applyReorgStep?] at h
    have hre := h
    simp only [reorgEndMutLoan?] at h
    split at h <;> try contradiction
    rename_i ℓ ty ℓ' v_in hloan hbor
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨rfl, hnsL⟩, hnb⟩, hns⟩, hvalid⟩, _⟩, _⟩
    split at h <;> try contradiction
    rename_i v_out hcoerce
    split at h <;> try contradiction
    rename_i Ω₁ hupd₁
    split at h <;> try contradiction
    rename_i hnbm; simp only [Bool.not_eq_true'] at hnbm
    cases h_loan with
    | symHole h₀ =>
      refine ⟨_, ?_, hmono, .endMutLoanLocal rfl hloan hbor hnsL ⟨hnb, hns⟩ hvalid hcoerce hupd₁
        (SymState.not_containsBorrowMut_of_hasBorrowMut_false hnbm) h⟩
      simp [extractReorgStepITree?, hex0, hre, hloan, hbor]
    | absHole aid idx C =>
      simp only [dagPrep_reorgStepWithEnvOk, hloan, hbor, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hval := evalSymValFn?_spec hsglob hok.2.2
      refine ⟨_, ?_, hmono, .endMutLoanAbs (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v_in ty)
        hloan hbor hnsL ⟨hnb, hns⟩ hvalid hok.1 hok.2.1 hcoerce
        hupd₁ (SymState.not_containsBorrowMut_of_hasBorrowMut_false hnbm) h (fun env a => hval env.vals a)⟩
      simp [extractReorgStepITree?, hex0, hre, hloan, hbor]; rfl
  | endShrLoan h_loan =>
    dsimp only [applyReorgStep?] at h
    have hre := h
    simp only [reorgEndShrLoan?] at h
    split at h <;> try contradiction
    rename_i ℓ snap hloan
    split at h <;> try contradiction
    rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    refine ⟨_, ?_, hmono, .endShrLoan hloan
      (SymState.not_containsBorrowShrRes_of_hasBorrowShrRes_false hcond.1.1)
      hcond.1.2 (dagPrep_uniqAbsTarget_of_bool hok) h⟩
    simp [extractReorgStepITree?, hex0, hre]
  | endShrBorHole h_bor =>
    dsimp only [applyReorgStep?] at h
    have hre := h
    simp only [reorgEndShrBorHole?] at h
    split at h <;> try contradiction
    rename_i hnb; simp only [Bool.or_eq_true] at hnb
    have hnb' : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false :=
      ⟨Bool.eq_false_iff.mpr fun ht => hnb (.inl ht), Bool.eq_false_iff.mpr fun ht => hnb (.inr ht)⟩
    refine ⟨fun env => pure env, ?_, hmono, ?_⟩
    · simp [extractReorgStepITree?, hex0, hre]
    · split at h
      · rename_i ℓ ty hlook; split at h <;> try contradiction
        exact .endShrBorHole hlook (.inl ⟨ℓ, ty, rfl, SymState.containsLoanShr_of_hasLoanShr ‹_›, rfl⟩) hnb' h
      · rename_i ℓ ty hlook; split at h <;> try contradiction
        exact .endShrBorHole hlook (.inr (.inl ⟨ℓ, ty, rfl, SymState.containsLoanShr_of_hasLoanShr ‹_›, rfl⟩)) hnb' h
      · rename_i ty hlook
        exact .endShrBorHole hlook (.inr (.inr ⟨ty, rfl, rfl⟩)) hnb' h
      · contradiction
  | activateResBor h_loan h_bor =>
    dsimp only [applyReorgStep?] at h
    have hre := h
    simp only [reorgActivateResBor?] at h
    split at h <;> try contradiction
    rename_i hnb; simp only [Bool.or_eq_true] at hnb
    have hnSl : h_loan.insideLoanShr = false := Bool.eq_false_iff.mpr fun ht => hnb (.inl (.inl ht))
    have hnBb : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false :=
      ⟨Bool.eq_false_iff.mpr fun ht => hnb (.inl (.inr ht)), Bool.eq_false_iff.mpr fun ht => hnb (.inr ht)⟩
    split at h <;> try contradiction
    rename_i ℓ v ℓ' ty_bor hloan hbor
    split at h <;> try contradiction
    rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨rfl, hvalid⟩
    split at h <;> try contradiction
    rename_i ty_loan v_bor hpair
    have hcompat := activateResBorPair?_spec hpair
    split at h <;> try contradiction
    rename_i Ω₁ hc₁; split at h <;> try contradiction
    rename_i Ω₂ hc₂; split at h <;> try contradiction
    rename_i hfr; simp only [Bool.not_eq_true'] at hfr
    split at h <;> try contradiction
    rename_i Ω₃ hu₁
    refine ⟨_, ?_, hmono, .activateResBor hloan hbor hcompat hnSl hnBb hvalid hc₁ hc₂
      (SymState.loanFresh_of_hasLoan_false hfr) hu₁ h⟩
    simp [extractReorgStepITree?, hex0, hre]
  | expandSymTuple t =>
    dsimp only [applyReorgStep?] at h
    have hre := h
    simp only [reorgExpandSymTuple?] at h
    split at h <;> try contradiction
    rename_i htg; simp only [Bool.and_eq_true] at htg
    split at h <;> try contradiction
    rename_i σ elemTys hlook; split at h <;> try contradiction
    rename_i hnoBor; simp only [List.all_eq_true, Bool.not_eq_true'] at hnoBor
    simp only [dagPrep_reorgStepWithEnvOk, hlook, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
    rcases hok with ⟨hokU, hnoSl⟩
    refine ⟨_, ?_, hmono, .expandSymTuple hlook (dagPrep_uniqAbsTarget_of_bool hokU)
      (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2) (fun ty hty => ⟨hnoBor ty hty, hnoSl ty hty⟩)
      (SymState.freshSymsList_length _ _) (SymState.freshSymsList_nodup _ _)
      (SymState.freshSymsList_isFresh _ _) h⟩
    simp [extractReorgStepITree?, hex0, hre, hlook]; rfl
  | expandSymBTuple t =>
    dsimp only [applyReorgStep?] at h
    have hre := h
    simp only [reorgExpandSymBTuple?] at h
    split at h <;> try contradiction
    rename_i htg; simp only [Bool.and_eq_true] at htg
    split at h <;> try contradiction
    rename_i σ elemTys hlook; split at h <;> try contradiction
    rename_i halignB
    simp only [dagPrep_reorgStepWithEnvOk, hlook, dagPrep_projLoansTyEqOk, Bool.and_eq_true] at hok
    rcases hok with ⟨hokU, hokEq⟩
    have halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans ∧
          (SymTy.tuple ts').eqUpToRegions (.tuple elemTys) = true) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple elemTys).containsRegion ρ = true) := by
      intro A hA e he hs ha
      have he' := List.all_eq_true.mp (List.all_eq_true.mp halignB A hA) e he
      have heqB := List.all_eq_true.mp (List.all_eq_true.mp hokEq A hA) e he
      simp only [hs, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at he' heqB
      cases e with
      | projLoans σ' ty R =>
        cases ty with
        | tuple ts' => exact ⟨⟨ts', rfl, rfl, heqB⟩, fun ρ hρ => List.all_eq_true.mp he' ρ hρ⟩
        | _ => cases he'
      | _ => cases he'
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hupd, rfl⟩
    refine ⟨_, ?_, hmono, .expandSymBTuple hlook (dagPrep_uniqAbsTarget_of_bool hokU)
      (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2)
      (SymState.freshSymsList_length _ _) (SymState.freshSymsList_nodup _ _)
      (SymState.freshSymsList_isFresh _ _) halign hupd⟩
    simp [extractReorgStepITree?, hex0, hre, hlook, hupd]; rfl
  | expandSymStruct t =>
    dsimp only [applyReorgStep?] at h
    have hre := h
    simp only [reorgExpandSymStruct?] at h
    split at h <;> try contradiction
    rename_i htg; simp only [Bool.and_eq_true] at htg
    split at h <;> try contradiction
    rename_i σ id rs ts cs trs hlook; split at h <;> try contradiction
    rename_i var? fieldTys hadt; split at h <;> try contradiction
    rename_i hnoBor; simp only [List.all_eq_true, Bool.not_eq_true'] at hnoBor
    simp only [dagPrep_reorgStepWithEnvOk, hlook, hadt, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨hokU, hokNh⟩, hadtNoBor, hnoSl⟩
    cases var? with
    | none =>
      refine ⟨_, ?_, hmono, .expandSymStruct hlook (dagPrep_uniqAbsTarget_of_bool hokU)
        ⟨SymLoanTarget.isNonTopAbsHole_iff.mp htg.2.1, dagPrep_notAbsBorrowMutTopHole_eq_true hokNh⟩ hadt
        ⟨hadtNoBor, fun ty hty => ⟨hnoBor ty hty, hnoSl ty hty⟩⟩
        (SymState.freshSymsList_length _ _) (SymState.freshSymsList_nodup _ _)
        (SymState.freshSymsList_isFresh _ _) h⟩
      simp [extractReorgStepITree?, hex0, hre, hlook, hadt]; rfl
    | some p =>
      refine ⟨_, ?_, hmono, .expandSymStruct hlook (dagPrep_uniqAbsTarget_of_bool hokU)
        ⟨SymLoanTarget.isNonTopAbsHole_iff.mp htg.2.1, dagPrep_notAbsBorrowMutTopHole_eq_true hokNh⟩ hadt
        ⟨hadtNoBor, fun ty hty => ⟨hnoBor ty hty, hnoSl ty hty⟩⟩
        (SymState.freshSymsList_length _ _) (SymState.freshSymsList_nodup _ _)
        (SymState.freshSymsList_isFresh _ _) h⟩
      simp [extractReorgStepITree?, hex0, hre, hlook, hadt]; rfl
  | expandSymBStruct t =>
    dsimp only [applyReorgStep?] at h
    have hre := h
    simp only [reorgExpandSymBStruct?] at h
    split at h <;> try contradiction
    rename_i htg; simp only [Bool.and_eq_true] at htg
    split at h <;> try contradiction
    rename_i σ id rs ts cs trs hlook; split at h <;> try contradiction
    rename_i var? fieldTys hadt; split at h <;> try contradiction
    rename_i hcond; simp only [Bool.and_eq_true] at hcond
    simp only [dagPrep_reorgStepWithEnvOk, hlook, dagPrep_projLoansTyEqOk, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨hokU, hokNh⟩, hokEq⟩
    have hsub : ∀ tᵢ ∈ fieldTys, ∀ ρ ∈ tᵢ.allRegions,
        ρ = .erased ∨ (SymTy.adt id rs ts cs trs).containsRegion ρ = true := fun tᵢ htᵢ ρ hρ => by
      simpa [Bool.or_eq_true, beq_iff_eq] using List.all_eq_true.mp (List.all_eq_true.mp hcond.1 tᵢ htᵢ) ρ hρ
    have halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ id' rs' ts' cs' trs', e.ty? = some (.adt id' rs' ts' cs' trs') ∧ e.kind = .projLoans ∧
          (SymTy.adt id' rs' ts' cs' trs').eqUpToRegions (.adt id rs ts cs trs) = true) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple fieldTys).containsRegion ρ = true) := by
      intro A hA e he hs ha
      have he' := List.all_eq_true.mp (List.all_eq_true.mp hcond.2 A hA) e he
      have heqB := List.all_eq_true.mp (List.all_eq_true.mp hokEq A hA) e he
      simp only [hs, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at he' heqB
      cases e with
      | projLoans σ' ty R =>
        cases ty with
        | adt id' rs' ts' cs' trs' =>
          exact ⟨⟨id', rs', ts', cs', trs', rfl, rfl, heqB⟩, fun ρ hρ => List.all_eq_true.mp he' ρ hρ⟩
        | _ => cases he'
      | _ => cases he'
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hupd, rfl⟩
    cases var? with
    | none =>
      refine ⟨_, ?_, hmono, .expandSymBStruct hlook (dagPrep_uniqAbsTarget_of_bool hokU)
        ⟨SymLoanTarget.isNonTopAbsHole_iff.mp htg.2.1, dagPrep_notAbsBorrowMutTopHole_eq_true hokNh⟩ hadt
        (SymState.freshSymsList_length _ _) (SymState.freshSymsList_nodup _ _)
        (SymState.freshSymsList_isFresh _ _) hsub halign hupd⟩
      simp [extractReorgStepITree?, hex0, hre, hlook, hadt, hupd]; rfl
    | some p =>
      refine ⟨_, ?_, hmono, .expandSymBStruct hlook (dagPrep_uniqAbsTarget_of_bool hokU)
        ⟨SymLoanTarget.isNonTopAbsHole_iff.mp htg.2.1, dagPrep_notAbsBorrowMutTopHole_eq_true hokNh⟩ hadt
        (SymState.freshSymsList_length _ _) (SymState.freshSymsList_nodup _ _)
        (SymState.freshSymsList_isFresh _ _) hsub halign hupd⟩
      simp [extractReorgStepITree?, hex0, hre, hlook, hadt, hupd]; rfl
  | expandSymBox t =>
    dsimp only [applyReorgStep?] at h
    have hre := h
    simp only [reorgExpandSymBox?] at h
    split at h <;> try contradiction
    rename_i htg; simp only [Bool.and_eq_true] at htg
    split at h <;> try contradiction
    rename_i σ innerTy hlook; split at h <;> try contradiction
    rename_i hnoBor; simp only [Bool.not_eq_true'] at hnoBor
    simp only [dagPrep_reorgStepWithEnvOk, hlook, Bool.and_eq_true, Bool.not_eq_true'] at hok
    rcases hok with ⟨hokU, hnoSl⟩
    refine ⟨_, ?_, hmono, .expandSymBox hlook (dagPrep_uniqAbsTarget_of_bool hokU)
      (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2) ⟨hnoBor, hnoSl⟩ Ω.freshSym_isFresh h⟩
    simp [extractReorgStepITree?, hex0, hre, hlook]; rfl
  | expandSymBBox t =>
    dsimp only [applyReorgStep?] at h
    have hre := h
    simp only [reorgExpandSymBBox?] at h
    split at h <;> try contradiction
    rename_i htg; simp only [Bool.and_eq_true] at htg
    split at h <;> try contradiction
    rename_i σ innerTy hlook; split at h <;> try contradiction
    rename_i halignB
    simp only [dagPrep_reorgStepWithEnvOk, hlook, dagPrep_projLoansTyEqOk, Bool.and_eq_true] at hok
    rcases hok with ⟨hokU, hokEq⟩
    have halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans ∧
          (SymTy.box bt).eqUpToRegions (.box innerTy) = true) ∧
        (∀ ρ ∈ e.regions, innerTy.containsRegion ρ = true) := by
      intro A hA e he hs ha
      have he' := List.all_eq_true.mp (List.all_eq_true.mp halignB A hA) e he
      have heqB := List.all_eq_true.mp (List.all_eq_true.mp hokEq A hA) e he
      simp only [hs, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at he' heqB
      cases e with
      | projLoans σ' ty R =>
        cases ty with
        | box bt => exact ⟨⟨bt, rfl, rfl, heqB⟩, fun ρ hρ => List.all_eq_true.mp he' ρ hρ⟩
        | _ => cases he'
      | _ => cases he'
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hupd, rfl⟩
    refine ⟨_, ?_, hmono, .expandSymBBox hlook (dagPrep_uniqAbsTarget_of_bool hokU)
      (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2) Ω.freshSym_isFresh halign hupd⟩
    simp [extractReorgStepITree?, hex0, hre, hlook, hupd]; rfl
  | expandSymRefMut h_hole =>
    dsimp only [applyReorgStep?] at h
    have hre := h
    simp only [reorgExpandSymRefMut?] at h
    split at h <;> try contradiction
    rename_i hns; split at h <;> try contradiction
    rename_i σ ρ innerTy hlook; split at h <;> try contradiction
    rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hcond
    simp only [dagPrep_reorgStepWithEnvOk, hlook] at hok
    have hinnerRegs : ∀ r ∈ innerTy.allRegions, r = .erased ∨ r = ρ := fun r hr => by
      simpa [Bool.or_eq_true, beq_iff_eq] using List.all_eq_true.mp hcond.2 r hr
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hupd, rfl⟩
    refine ⟨_, ?_, hmono, .expandSymRefMut hlook (Bool.eq_false_iff.mpr hns) hcond.1.1 hcond.1.2 hinnerRegs
      Ω.freshLoan_isFresh Ω.freshSym_isFresh Ω.freshAbsId_isFresh hupd hok⟩
    simp [extractReorgStepITree?, hex0, hre, hlook]; rfl
  | expandSymRefShr t =>
    dsimp only [applyReorgStep?] at h
    have hre := h
    simp only [reorgExpandSymRefShr?] at h
    split at h <;> try contradiction
    rename_i htg; simp only [Bool.and_eq_true] at htg
    split at h <;> try contradiction
    rename_i σ ρ innerTy hlook; split at h <;> try contradiction
    rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hcond
    have halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∀ ρ' ∈ e.regions, ρ' = ρ ∨ innerTy.containsRegion ρ' = true) ∧
        (∃ ρ₀ inner₀, e.ty? = some (.ref ρ₀ inner₀ .Shared)) := fun A hA e he hs ha => by
      have he' := List.all_eq_true.mp (List.all_eq_true.mp hcond.2 A hA) e he
      simp only [hs, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
        Bool.and_eq_true] at he'
      refine ⟨fun ρ' hρ' => by simpa [Bool.or_eq_true, beq_iff_eq] using List.all_eq_true.mp he'.1 ρ' hρ', ?_⟩
      cases hty : e.ty? with
      | none => simp [hty] at he'
      | some ty₀ =>
        cases ty₀ with
        | ref ρ₀ inner₀ rk =>
          cases rk with
          | Shared => exact ⟨ρ₀, inner₀, rfl⟩
          | Mut => simp [hty] at he'
        | _ => simp [hty] at he'
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hupd, rfl⟩
    refine ⟨_, ?_, hmono, .expandSymRefShr hlook (dagPrep_uniqAbsTarget_of_bool hok)
      (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2) ⟨hcond.1.1.1, hcond.1.1.2⟩ hcond.1.2 halign
      Ω.freshLoan_isFresh Ω.freshSym_isFresh Ω.freshAbsId_isFresh hupd⟩
    simp [extractReorgStepITree?, hex0, hre, hlook]; rfl
  | splitPendingMutBorrow h_loan h_bor pipeId R_reg =>
    dsimp only [applyReorgStep?] at h
    have hre := h
    simp only [reorgSplitPendingMutBorrow?] at h
    cases h_loan with
    | symHole _ => simp at h
    | absHole oId i C =>
      cases C with
      | hole =>
        simp only [dagPrep_reorgStepWithEnvOk] at hok
        dsimp only at h
        cases hl : (SymLoanTarget.absHole oId i .hole).read? Ω <;> simp only [hl] at h <;> try contradiction
        rename_i v_l; cases v_l <;> try (simp only at h; contradiction)
        cases hb : h_bor.read? Ω <;> simp only [hb] at h <;> try contradiction
        rename_i v_b; cases v_b <;> try (simp only at h; contradiction)
        rename_i ℓ_l ty_l ℓ_b v_in_b
        rw [hl, hb] at hok
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨⟨⟨⟨hnbp, hnoInto⟩, hcan⟩, hpr_b⟩, hcov_b⟩, hvo_ok⟩
        have hval := evalSymValFn?_spec hsglob hcan
        have hpipe_regs : ∃ A_p, Ω.findAbs? pipeId = some A_p ∧ ∀ r ∈ R_reg, r ∈ A_p.regions := by
          cases hfp : Ω.findAbs? pipeId with
          | none => simp [hfp] at hpr_b
          | some Ap =>
            simp only [hfp, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpr_b
            exact ⟨Ap, rfl, hpr_b⟩
        have hcover_regs : ∃ A_outer, Ω.findAbs? oId = some A_outer ∧
            ∀ r ∈ ty_l.allRegions, r ≠ .erased → (ty_l.giveBackSlotTy? [r]).isSome →
              r ∈ A_outer.regions ++ R_reg := by
          cases hfo : Ω.findAbs? oId with
          | none => simp [hfo] at hcov_b
          | some Ao =>
            refine ⟨Ao, rfl, fun r hr hner hgb => ?_⟩
            simp only [hfo, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
              List.contains_eq_mem, decide_eq_true_eq] at hcov_b
            rcases hcov_b r hr with ((rfl | hnone) | hinA) | hinR
            · exact False.elim (hner rfl)
            · simp [hnone] at hgb
            · exact List.mem_append.mpr (Or.inl hinA)
            · exact List.mem_append.mpr (Or.inr hinR)
        dsimp only at h
        split at h <;> try contradiction
        rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hc
        rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne', rfl⟩, huO⟩, hnb⟩, hns⟩, hbt⟩, hfm⟩, hv⟩, hok'⟩, hnd⟩, hner⟩, huniqPipeReg⟩
        have hner' : .erased ∉ R_reg := fun hm => by rw [List.contains_iff_mem.mpr hm] at hner; cases hner
        split at h <;> try contradiction
        rename_i Ω₁' hu₁; split at h <;> try contradiction
        rename_i hnbm'; simp only [Bool.not_eq_true'] at hnbm'
        split at h <;> try contradiction
        rename_i Ω₂' hu₂; split at h <;> try contradiction
        rename_i Ap hAp; split at h <;> try contradiction
        rename_i hc₂; simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hc₂
        injection h with hEq; subst hEq
        refine ⟨_, ?_, hmono, .splitPendingMutBorrow
          (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v_in_b ty_l)
          hne' hl huO hb ⟨hnb, hns⟩ ⟨hbt, hfm⟩ ⟨hv, hnbp, hnoInto⟩ hok' ⟨hnd, hner'⟩ hu₁
          (SymState.not_containsBorrowMut_of_hasBorrowMut_false hnbm') hu₂ hAp hc₂.1 hc₂.2
          (fun r hr => beq_iff_eq.mpr (huniqPipeReg r hr)) hpipe_regs hcover_regs
          (fun outerEs hve => List.isEmpty_iff.mp (by simpa [hve] using hvo_ok))
          (fun env a => hval env.vals a)⟩
        simp [extractReorgStepITree?, hex0, hre, hl, hb]; rfl
      | _ => simp at h
  | splitPendingMutBorrowMulti h_loan h_bor targets =>
    dsimp only [applyReorgStep?] at h
    have hre := h
    simp only [reorgSplitPendingMutBorrowMulti?] at h
    cases h_loan with
    | symHole _ => simp at h
    | absHole oId i C =>
      cases C with
      | hole =>
        simp only [dagPrep_reorgStepWithEnvOk] at hok
        dsimp only at h
        cases hl : (SymLoanTarget.absHole oId i .hole).read? Ω <;> simp only [hl] at h <;> try contradiction
        rename_i v_l; cases v_l <;> try (simp only at h; contradiction)
        cases hb : h_bor.read? Ω <;> simp only [hb] at h <;> try contradiction
        rename_i v_b; cases v_b <;> try (simp only at h; contradiction)
        rename_i ℓ_l ty_l ℓ_b v_in_b
        simp only [hl, hb, Bool.and_eq_true] at hok
        rcases hok with ⟨hdisjOk, ⟨⟨⟨⟨⟨⟨hnbp, hnoInto⟩, hcan⟩, hcov_b⟩, hpr_b⟩, hvo_ok⟩, hpipesOk⟩⟩
        have hval := evalSymValFn?_spec hsglob hcan
        have hpipe_regs : ∀ t ∈ targets, ∃ A_p, Ω.findAbs? t.pipeId = some A_p ∧ ∀ r ∈ t.R_reg, r ∈ A_p.regions := by
          intro t ht
          have ht' := List.all_eq_true.mp hpr_b t ht
          cases hfp : Ω.findAbs? t.pipeId with
          | none => simp [hfp] at ht'
          | some Ap =>
            simp only [hfp, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at ht'
            exact ⟨Ap, rfl, ht'⟩
        have hcover_regs : ∃ A_outer, Ω.findAbs? oId = some A_outer ∧
            ∀ r ∈ ty_l.allRegions, r ≠ .erased → (ty_l.giveBackSlotTy? [r]).isSome →
              r ∈ A_outer.regions ++ targets.flatMap SplitPendingTarget.R_reg := by
          cases hfo : Ω.findAbs? oId with
          | none => simp [hfo] at hcov_b
          | some Ao =>
            refine ⟨Ao, rfl, fun r hr hner hgb => ?_⟩
            simp only [hfo, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
              List.contains_eq_mem, decide_eq_true_eq] at hcov_b
            rcases hcov_b r hr with ((rfl | hnone) | hinA) | hinR
            · exact False.elim (hner rfl)
            · simp [hnone] at hgb
            · exact List.mem_append.mpr (Or.inl hinA)
            · exact List.mem_append.mpr (Or.inr hinR)
        dsimp only at h
        split at h <;> try contradiction
        rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hc
        rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hnd⟩, _⟩, htreg⟩, rfl⟩, huO⟩, hnb⟩, hns⟩, hbt⟩, hnm⟩, hv⟩, hok'⟩, hnoov⟩, huniqPipeReg⟩
        have htreg' : ∀ t ∈ targets, t.R_reg.Nodup ∧ .erased ∉ t.R_reg := fun t ht => by
          have h' := htreg t ht; exact ⟨h'.1, fun hm => by rw [List.contains_iff_mem.mpr hm] at h'; cases h'.2⟩
        split at h <;> try contradiction
        rename_i Ω₁' hu₁; split at h <;> try contradiction
        rename_i hnbm'; simp only [Bool.not_eq_true'] at hnbm'
        split at h <;> try contradiction
        rename_i Ω₂' hu₂; split at h <;> try contradiction
        injection h with hEq; subst hEq
        simp only [hu₁, hu₂, List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at hpipesOk
        have hps : (∀ t ∈ targets, oId ≠ t.pipeId) ∧
            (∀ t ∈ targets, ∃ A_pipe, Ω₂'.findAbs? t.pipeId = some A_pipe ∧ Ω₂'.UniqueAbsAt t.pipeId ∧ oId ∈ A_pipe.parents) := by
          refine ⟨fun t ht he => (hpipesOk t ht).1 he.symm, fun t ht => ?_⟩
          have ht' := (hpipesOk t ht).2
          cases hf : Ω₂'.findAbs? t.pipeId with
          | none => simp [hf] at ht'
          | some Ap => simp only [hf, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at ht'; exact ⟨Ap, rfl, ht'.1, ht'.2⟩
        refine ⟨_, ?_, hmono, .splitPendingMutBorrowMulti
          (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v_in_b ty_l)
          (fun hn => by simp [hn] at hne) hnd (dagPrep_targetsDisjoint_of_bool hdisjOk) htreg' hps.1 hl huO hb ⟨hnb, hns⟩ ⟨hbt, hnm⟩
          ⟨hv, hnbp, hnoInto⟩ hok' hnoov hu₁ (SymState.not_containsBorrowMut_of_hasBorrowMut_false hnbm') hu₂ hps.2
          (fun t ht r hr => beq_iff_eq.mpr (huniqPipeReg t ht r hr)) hpipe_regs hcover_regs
          (fun outerEs hve => List.isEmpty_iff.mp (by simpa [hve] using hvo_ok))
          (fun env a => hval env.vals a)⟩
        simp [extractReorgStepITree?, hex0, hre, hl, hb]; rfl
      | _ => simp at h
  | endAbsFlat aid =>
    dsimp only [applyReorgStep?, reorgEndAbsFlat?] at h
    split at h <;> try contradiction
    rename_i A hA; split at h <;> try contradiction
    rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hnw : ∀ C ∈ Ω.abs, aid ∉ C.parents := fun C hC hm => by
      have hc' := List.all_eq_true.mp hc.2 C hC
      simp [hm] at hc'
    obtain ⟨outSyms, projLinks, hex, hsyms⟩ := tebExtractReleaseAbsEntriesSyms?_sound h
    refine ⟨_, ?_, hmono, .endAbsFlat hA hc.1.1 hc.1.2 hnw hsyms⟩
    simp only [extractReorgStepITree?, hex0, Bool.false_eq_true, ↓reduceIte, hA, hc.1.1, hc.1.2,
      hc.2, decide_true, Bool.and_self, hex, Option.map_some]
  | endAbsDag aid =>
    dsimp only [applyReorgStep?, reorgEndAbsDag?] at h
    split at h <;> try contradiction
    rename_i A hA; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω_mid, hrel, rfl⟩
    obtain ⟨outSyms, projLinks, hex, hsyms⟩ := tebExtractReleaseAbsEntriesSyms?_sound hrel
    refine ⟨_, ?_, hmono, .endAbsDag hA hc.1 hc.2 hsyms⟩
    simp [extractReorgStepITree?, hex0, hA, hc.1, hc.2, hex]

theorem extractReorgTraceITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState} {tr : List ReorgStep}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω tr = some Ω') :
    ∃ xf,
      extractReorgTraceITree? krate opaqueAdts ctx Ω tr = some (Ω', xf) ∧
      StaticLoansMono Ω Ω' ∧ ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf := by
  induction tr generalizing Ω with
  | nil =>
    simp only [checkReorgTraceWithEnv?] at h
    split at h <;> try contradiction
    rename_i hal; simp only [Option.some.injEq] at h; subst h
    refine ⟨_, ?_, StaticLoansMono.refl Ω, .nil Ω (SymState.checkBoxDerefPtrsAlive_sound hal)⟩
    simp [extractReorgTraceITree?, hal]
  | cons step rest ih =>
    simp only [checkReorgTraceWithEnv?, Option.bind_eq_some_iff] at h
    rcases h with ⟨Ω₁, hstep, hrest⟩
    obtain ⟨xf₁, hex1, hmono1, hs₁⟩ := extractReorgStepITree?_sound ctx hsglob hstep
    obtain ⟨xf₂, hex2, hmono2, hs₂⟩ := ih (StaticGlobalSigValid.mono hsglob hmono1) hrest
    refine ⟨_, ?_, hmono1.trans hmono2, .cons hs₁ hs₂⟩
    simp [extractReorgTraceITree?, hex1, hex2]

def extractToAbsBackSyncAux? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) :
    Nat → SymVal → List RegionAbs → (forbiddenIds : List AbsId := []) →
    Option (List RegionAbs × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)))
  | 0, _, _, _ => none
  | fuel' + 1, v, As, forbiddenIds =>
    match v with
    | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _
    | .bot _ | .sym _ _ | .ignored _ | .borrowFake _ => some (As, fun env => pure env)
    | .borrowRes _ _ => none
    | .loanShr _ snap =>
      if snap.hasMutOrResBorrows || !snap.hasNoSymB then none
      else match As with
      | _ :: rest => some (rest, fun env => pure env)
      | [] => none
    | .borrowShr _ _ | .loanMut _ _ =>
      match As with
      | _ :: rest => some (rest, fun env => pure env)
      | [] => none
    | .symB σ ty =>
      match As with
      | A :: rest =>
        some (rest, fun env => match env.vals σ ty with
          | none => Aeneas.ITree.ub "missing ToAbs symB value"
          | some a =>
            pure (env.insertBack A.id fun _ =>
              pure (ty.projRegions.foldl (fun acc r =>
                match ty.giveBackSlotTy? [r] with
                | some ty_r =>
                  match extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with
                  | some a_r => acc.insert (.proj σ r) ty_r a_r
                  | none => acc
                | none => acc) (SlotValMap.empty ctx))))
      | [] => none
    | .box inner => extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' inner As forbiddenIds
    | .borrowMut ℓ inner =>
      match As with
      | A :: rest =>
        match A.entries with
        | .borrowMut _ (.ignored ty) :: subEntries =>
          if inner.hasNoLoansOrBorrows then
            if (boxDerefPtrPlacesInVal inner).isEmpty &&
               dagPrep_canEvalFn krate opaqueAdts Ω ctx.aliasFuel 32 inner ty then
              let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 inner ty
              some (rest, fun env => match valOf env with
                | some a => pure (env.insertBack A.id (fun _ => pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)))
                | none => Aeneas.ITree.ub "missing ToAbs mutBorrow value")
            else none
          else match inner with
          | .loanMut ℓ_in ty' =>
            if ty' == ty then
              some (rest, fun env =>
                let env₁ :=
                  if ty.hasBorrows then
                    if Ω.abs.any (fun A => A.containsLoanMut ℓ) then env.aliasInnerLoan ℓ_in ℓ
                    else env.mintFreshLoan (Ω.allLoans.filter (· != ℓ_in)) ℓ_in
                  else env
                pure (env₁.insertBack A.id fun m_in =>
                  match m_in.getTyped? (.loan ℓ_in) ty with
                  | some a => pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)
                  | none => Aeneas.ITree.ub "missing ToAbs mutBorrowLoan input"))
            else none
          | .borrowMut ℓ_in inner' =>
            match hstrip : ty.stripPatterns, subEntries with
            | .ref ρ_o τ_o .Mut, .borrowMut ℓ_in' (.ignored ty_in) :: _ =>
              if ℓ_in' == ℓ_in && (ty_in.eraseSlotTy == τ_o.eraseSlotTy) then
                let tmpId := ((Ω.abs.map RegionAbs.id ++ forbiddenIds).foldl max A.id) + 1
                let As_in : List RegionAbs := [{ id := tmpId, regions := A.regions, entries := subEntries }]
                match extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' (.borrowMut ℓ_in inner') As_in (A.id :: forbiddenIds) with
                | some ([], xf_in) =>
                  some (rest, fun env => do
                    let env₁ ← xf_in env
                    let f_in : LocalBackClosure ctx := fun m_in =>
                      As_in.foldl (fun accM A_i => do
                        let m_acc ← accM
                        let m_a ← env₁.backs A_i.id (m_acc.union m_in)
                        pure (m_a.union m_acc)) (pure (SlotValMap.empty ctx))
                    let env₂ := As_in.foldl (fun e A => e.removeBack A.id) env₁
                    pure (env₂.insertBack A.id fun m_in => do
                      let m_out_in ← f_in m_in
                      match m_out_in.getTyped? (.loan ℓ_in) τ_o with
                      | some a =>
                        let a_ref : ctx.carrier (.ref ρ_o τ_o .Mut) := cast (ctx.carrier_ref ρ_o τ_o .Mut).symm a
                        let a_outer : ctx.carrier ty :=
                          ctx.castOfStripPatterns ty (cast (congrArg ctx.carrier hstrip.symm) a_ref)
                        pure (m_out_in.insert (.loan ℓ) ty a_outer)
                      | none => Aeneas.ITree.ub "missing ToAbs mutBorrowNested input"))
                | _ => none
              else none
            | _, _ => none
          | _ => none
        | _ => none
      | [] => none
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
      extractToAbsBackSyncListAux? krate opaqueAdts ctx Ω fuel' fs As forbiddenIds
where
  extractToAbsBackSyncListAux? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (fuel' : Nat) :
      List SymVal → List RegionAbs → List AbsId →
      Option (List RegionAbs × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)))
    | [], As, _ => some (As, fun env => pure env)
    | f :: fs, As, forbiddenIds =>
      match extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' f As forbiddenIds with
      | none => none
      | some (As₁, xf₁) =>
        let consumedIds := (As.take (As.length - As₁.length)).map RegionAbs.id
        (extractToAbsBackSyncListAux? krate opaqueAdts ctx Ω fuel' fs As₁ (consumedIds ++ forbiddenIds)).map fun (As₂, xf₂) =>
          (As₂, fun env => xf₁ env >>= xf₂)

private theorem extractToAbsBackSyncAux?_plain {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {Ω : SymState} :
    ∀ (fuel : Nat) (v : SymVal) (As rest : List RegionAbs) {forbiddenIds : List AbsId}
      {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)},
      v.hasNoLoansOrBorrows = true →
      extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel v As forbiddenIds = some (rest, xf) →
      rest = As ∧ xf = (fun env => pure env)
  | 0, _, _, _, _, _, _, h => by simp [extractToAbsBackSyncAux?] at h
  | fuel' + 1, v, As, rest, forbiddenIds, xf, hp, h => by
    cases v with
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ =>
      simp only [extractToAbsBackSyncAux?, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    | borrowMut _ _ | loanMut _ _ | loanShr _ _ | borrowShr _ _
    | borrowRes _ _ | borrowFake _ | symB _ _ =>
      simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at hp
    | box inner =>
      have hp' : inner.hasNoLoansOrBorrows = true := by
        simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hp
      exact extractToAbsBackSyncAux?_plain ctx fuel' inner As rest hp' h
    | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
      have hp' : ∀ f ∈ fs, f.hasNoLoansOrBorrows = true := fun f hf => by
        simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows,
          Bool.and_eq_true, Bool.not_eq_true'] at hp
        have h1 : f.hasLoans = false := by
          cases hfl : f.hasLoans with
          | false => rfl
          | true =>
            have hany : (fs.attach.any fun x => x.val.hasLoans) = true :=
              (List.any_eq_true (p := fun x : {x // x ∈ fs} => x.val.hasLoans)).mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hfl⟩
            rw [hany] at hp; cases hp.1
        have h2 : f.hasBorrows = false := by
          cases hfb : f.hasBorrows with
          | false => rfl
          | true =>
            have hany : (fs.attach.any fun x => x.val.hasBorrows) = true :=
              (List.any_eq_true (p := fun x : {x // x ∈ fs} => x.val.hasBorrows)).mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hfb⟩
            rw [hany] at hp; cases hp.2
        simp [SymVal.hasNoLoansOrBorrows, h1, h2]
      dsimp only [extractToAbsBackSyncAux?] at h
      clear hp
      induction fs generalizing As rest xf forbiddenIds with
      | nil =>
        simp only [extractToAbsBackSyncAux?.extractToAbsBackSyncListAux?, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.1.symm, h.2.symm⟩
      | cons f fs' ihL =>
        dsimp only [extractToAbsBackSyncAux?.extractToAbsBackSyncListAux?] at h
        cases hm : extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' f As forbiddenIds with
        | none => rw [hm] at h; cases h
        | some p1 =>
          rcases p1 with ⟨As₁, xf₁⟩
          rw [hm] at h
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          rcases h with ⟨⟨As₂, xf₂⟩, htl, rfl, rfl⟩
          obtain ⟨hAs, hxf1⟩ := extractToAbsBackSyncAux?_plain ctx fuel' f As As₁ (hp' f (.head _)) hm
          rw [hAs] at htl
          obtain ⟨hAs2, hxf2⟩ := ihL As As₂ _ xf₂ htl (fun g hg => hp' g (.tail _ hg))
          refine ⟨hAs2, ?_⟩
          rw [hxf1, hxf2]; funext env; simp

private theorem tebToAbs_nil_of_hasNoLB {krate : Crate} {opaqueAdts : List TypeDeclId} :
    ∀ (v : SymVal) (As : List RegionAbs),
      v.hasNoLoansOrBorrows = true → ToAbs krate opaqueAdts v As → As = [] := by
  intro v
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ =>
    intro As _ hto
    cases hto with
    | empty _ => rfl
    | container hfs _ => rcases hfs with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | borrowMut _ _ | loanMut _ _ | loanShr _ _ | borrowShr _ _
  | borrowRes _ _ | borrowFake _ | symB _ _ =>
    intro As hp _; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at hp
  | box inner ih =>
    intro As hp hto
    have hp' : inner.hasNoLoansOrBorrows = true := by
      simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hp
    cases hto with
    | empty _ => rfl
    | container hfs _ => rcases hfs with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | box hinner => exact ih _ hp' hinner
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro As hp hto
    cases hto with
    | empty _ => rfl
    | container hfs hlist =>
      have hp' : ∀ f ∈ fs, f.hasNoLoansOrBorrows = true := fun f hf => by
        simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows,
          Bool.and_eq_true, Bool.not_eq_true'] at hp
        have h1 : f.hasLoans = false := by
          cases hfl : f.hasLoans with
          | false => rfl
          | true =>
            have hany : (fs.attach.any fun x => x.val.hasLoans) = true :=
              (List.any_eq_true (p := fun x : {x // x ∈ fs} => x.val.hasLoans)).mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hfl⟩
            rw [hany] at hp; cases hp.1
        have h2 : f.hasBorrows = false := by
          cases hfb : f.hasBorrows with
          | false => rfl
          | true =>
            have hany : (fs.attach.any fun x => x.val.hasBorrows) = true :=
              (List.any_eq_true (p := fun x : {x // x ∈ fs} => x.val.hasBorrows)).mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hfb⟩
            rw [hany] at hp; cases hp.2
        simp [SymVal.hasNoLoansOrBorrows, h1, h2]
      clear hp
      have hfseq : ∀ {xs : List SymVal} {AsL : List RegionAbs},
          (∀ f ∈ xs, ∀ As', f.hasNoLoansOrBorrows = true → ToAbs krate opaqueAdts f As' → As' = []) →
          (∀ f ∈ xs, f.hasNoLoansOrBorrows = true) →
          ToAbsList krate opaqueAdts xs AsL → AsL = [] := by
        intro xs
        induction xs with
        | nil => intro AsL _ _ hl; cases hl; rfl
        | cons x xs' ihL =>
          intro AsL ihX hpX hl
          cases hl with
          | cons hd tl _ =>
            rw [ihX x (.head _) _ (hpX x (.head _)) hd,
                ihL (fun g hg => ihX g (.tail _ hg)) (fun g hg => hpX g (.tail _ hg)) tl]
            rfl
      rcases hfs with heq | ⟨_, _, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        (cases heq <;> exact hfseq ih hp' hlist)

mutual
  private inductive TebAbsTreeShape (krate : Crate) (opaqueAdts : List TypeDeclId) :
      SymVal → List RegionAbs → Prop where
    | empty {v : SymVal} (hplain : v.hasNoLoansOrBorrows = true) :
        TebAbsTreeShape krate opaqueAdts v []
    | borrowFake (ty : SymTy) :
        TebAbsTreeShape krate opaqueAdts (.borrowFake ty) []
    | box {v : SymVal} {As : List RegionAbs} (h : TebAbsTreeShape krate opaqueAdts v As) :
        TebAbsTreeShape krate opaqueAdts (.box v) As
    | container {v : SymVal} {fs : List SymVal} {As : List RegionAbs}
        (hfs : v = .tuple fs ∨ (∃ tid vid disc, v = .variant tid vid disc fs) ∨
          (∃ ty, v = .array ty fs) ∨ (∃ ty, v = .slice ty fs))
        (hlist : TebAbsListShape krate opaqueAdts fs As) :
        TebAbsTreeShape krate opaqueAdts v As
    | sharedBorrow (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (ty : SymTy) :
        TebAbsTreeShape krate opaqueAdts (.borrowShr ℓ ty) [{ id := aid, regions, entries := [.borrowShr ℓ ty] }]
    | sharedLoan (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (snap : SymVal) :
        TebAbsTreeShape krate opaqueAdts (.loanShr ℓ snap) [{ id := aid, regions, entries := [.loanShr ℓ snap] }]
    | mutLoan (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (ty : SymTy) :
        TebAbsTreeShape krate opaqueAdts (.loanMut ℓ ty) [{ id := aid, regions, entries := [.loanMut ℓ ty] }]
    | mutBorrow {ℓ : LLBC.Loan} {v : SymVal} {As : List RegionAbs} (aid : AbsId)
        (regions : List RegionVar) (ty : SymTy)
        (hinner : TebAbsTreeShape krate opaqueAdts v As) :
        TebAbsTreeShape krate opaqueAdts (.borrowMut ℓ v)
          [{ id := aid, regions, entries := .borrowMut ℓ (.ignored ty) :: As.flatMap RegionAbs.entries }]
    | symB (aid : AbsId) (regions : List RegionVar) (σ : SymId) (ty : SymTy) :
        TebAbsTreeShape krate opaqueAdts (.symB σ ty)
          [{ id := aid, regions, entries := ty.projRegions.map (fun r => .projBorrows σ ty [r]) }]

  private inductive TebAbsListShape (krate : Crate) (opaqueAdts : List TypeDeclId) :
      List SymVal → List RegionAbs → Prop where
    | nil : TebAbsListShape krate opaqueAdts [] []
    | cons {f : SymVal} {fs : List SymVal} {As₁ As₂ : List RegionAbs}
        (hd : TebAbsTreeShape krate opaqueAdts f As₁)
        (tl : TebAbsListShape krate opaqueAdts fs As₂) :
        TebAbsListShape krate opaqueAdts (f :: fs) (As₁ ++ As₂)
end

mutual
  private theorem tebToAbs_to_shape {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {v : SymVal} {As : List RegionAbs}, ToAbs krate opaqueAdts v As → TebAbsTreeShape krate opaqueAdts v As
    | _, _, .empty hp => .empty hp
    | _, _, .borrowFake ty => .borrowFake ty
    | _, _, .box h => .box (tebToAbs_to_shape h)
    | _, _, .container hfs hl => .container hfs (tebToAbsList_to_shape hl)
    | _, _, .sharedBorrow aid regs ℓ ty _ => .sharedBorrow aid regs ℓ ty
    | _, _, .sharedLoan aid regs ℓ snap _ _ => .sharedLoan aid regs ℓ snap
    | _, _, .mutLoan aid regs ℓ ty _ => .mutLoan aid regs ℓ ty
    | _, _, .mutBorrow aid regs ty hi _ _ _ => .mutBorrow aid regs ty (tebToAbs_to_shape hi)
    | _, _, .symB aid regs σ ty _ _ _ => .symB aid regs σ ty

  private theorem tebToAbsList_to_shape {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {fs : List SymVal} {As : List RegionAbs}, ToAbsList krate opaqueAdts fs As → TebAbsListShape krate opaqueAdts fs As
    | _, _, .nil => .nil
    | _, _, .cons hd tl _ => .cons (tebToAbs_to_shape hd) (tebToAbsList_to_shape tl)
end

private theorem tebHasNoLB_forall {fs : List SymVal}
    (hp : (SymVal.tuple fs).hasNoLoansOrBorrows = true) :
    ∀ f ∈ fs, f.hasNoLoansOrBorrows = true := fun f hf => by
  simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows,
    Bool.and_eq_true, Bool.not_eq_true'] at hp
  have h1 : f.hasLoans = false := by
    cases hfl : f.hasLoans with
    | false => rfl
    | true =>
      have hany : (fs.attach.any fun x => SymVal.hasLoans x.val) = true :=
        (List.any_eq_true (p := fun x : {x // x ∈ fs} => SymVal.hasLoans x.val)).mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hfl⟩
      rw [hany] at hp; cases hp.1
  have h2 : f.hasBorrows = false := by
    cases hfb : f.hasBorrows with
    | false => rfl
    | true =>
      have hany : (fs.attach.any fun x => SymVal.hasBorrows x.val) = true :=
        (List.any_eq_true (p := fun x : {x // x ∈ fs} => SymVal.hasBorrows x.val)).mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hfb⟩
      rw [hany] at hp; cases hp.2
  simp [SymVal.hasNoLoansOrBorrows, h1, h2]

private theorem tebShape_nil_of_hasNoLB {krate : Crate} {opaqueAdts : List TypeDeclId} :
    ∀ {v : SymVal} {As : List RegionAbs},
      v.hasNoLoansOrBorrows = true → TebAbsTreeShape krate opaqueAdts v As → As = [] := by
  intro v
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ =>
    intro As _ hsh; cases hsh with | empty _ => rfl | container hfs _ => rcases hfs with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | borrowFake _ =>
    intro As _ hsh; cases hsh with | empty _ => rfl | borrowFake _ => rfl | container hfs _ => rcases hfs with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | borrowShr _ _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | borrowMut _ _ | symB _ _ =>
    intro As hp _; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at hp
  | box inner ih =>
    intro As hp hsh
    have hp' : inner.hasNoLoansOrBorrows = true := by
      simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hp
    cases hsh with
    | empty _ => rfl
    | box h => exact ih hp' h
    | container hfs _ => rcases hfs with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro As hp hsh
    cases hsh with
    | empty _ => rfl
    | container hfs hl =>
      have hps : ∀ f ∈ fs, f.hasNoLoansOrBorrows = true := by
        rcases hfs with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
          first
          | (cases h; exact tebHasNoLB_forall (by simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hp))
          | cases h
      have hmem : ∀ (xs : List SymVal) {AsL : List RegionAbs},
          (∀ f ∈ xs, f.hasNoLoansOrBorrows = true → ∀ As', TebAbsTreeShape krate opaqueAdts f As' → As' = []) →
          (∀ f ∈ xs, f.hasNoLoansOrBorrows = true) →
          TebAbsListShape krate opaqueAdts xs AsL → AsL = [] := by
        intro xs; induction xs with
        | nil => intro _ _ _ hls; cases hls; rfl
        | cons x xs' ihL =>
          intro AsL ihX hpx hls
          cases hls with
          | cons hd tl =>
            rw [ihX x (.head _) (hpx x (.head _)) _ hd,
                ihL (fun g hg => ihX g (.tail _ hg)) (fun g hg => hpx g (.tail _ hg)) tl, List.nil_append]
      rcases hfs with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        first
        | (cases h; exact hmem fs (fun f hf hp' As' hsh' => ih f hf hp' hsh') hps hl)
        | cases h

private theorem tebShape_mutBorrow_inner_eq {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ℓ : LLBC.Loan} {v : SymVal} {As : List RegionAbs}
    (h : TebAbsTreeShape krate opaqueAdts (.borrowMut ℓ v) As) :
    ∃ aid regs ty As_sub, As = [{ id := aid, regions := regs, entries := .borrowMut ℓ (.ignored ty) :: As_sub.flatMap RegionAbs.entries }] ∧
      TebAbsTreeShape krate opaqueAdts v As_sub := by
  cases h with
  | empty hp => simp [SymVal.hasNoLoansOrBorrows, SymVal.hasBorrows] at hp
  | container hfs _ => rcases hfs with h1 | ⟨_, _, _, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> cases h1
  | mutBorrow aid regs ty hi => exact ⟨aid, regs, ty, _, rfl, hi⟩

private theorem extractToAbsBackSyncAux?_of_plain_rem {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {Ω : SymState} :
    ∀ (fuel : Nat) (v : SymVal) (As₂ : List RegionAbs) (es₂ rest : List (List AbsProjEntry))
      (forbiddenIds : List AbsId),
      v.hasNoLoansOrBorrows = true →
      dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel v es₂ = some rest →
      rest = es₂ ∧ extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel v As₂ forbiddenIds = some (As₂, fun env => pure env)
  | 0, _, _, _, _, _, _, h => by simp [dagPrep_toAbsBackSyncRem?] at h
  | fuel' + 1, v, As₂, es₂, rest, forbiddenIds, hp, h => by
    cases v with
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ =>
      simp only [dagPrep_toAbsBackSyncRem?, Option.some.injEq] at h
      exact ⟨h.symm, rfl⟩
    | borrowMut _ _ | loanMut _ _ | loanShr _ _ | borrowShr _ _
    | borrowRes _ _ | borrowFake _ | symB _ _ =>
      simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at hp
    | box inner =>
      have hp' : inner.hasNoLoansOrBorrows = true := by
        simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hp
      exact extractToAbsBackSyncAux?_of_plain_rem ctx fuel' inner As₂ es₂ rest forbiddenIds hp' h
    | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
      have hp' : ∀ f ∈ fs, f.hasNoLoansOrBorrows = true := fun f hf => by
        simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows,
          Bool.and_eq_true, Bool.not_eq_true'] at hp
        have h1 : f.hasLoans = false := by
          cases hfl : f.hasLoans with
          | false => rfl
          | true =>
            have hany : (fs.attach.any fun x => x.val.hasLoans) = true :=
              (List.any_eq_true (p := fun x : {x // x ∈ fs} => x.val.hasLoans)).mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hfl⟩
            rw [hany] at hp; cases hp.1
        have h2 : f.hasBorrows = false := by
          cases hfb : f.hasBorrows with
          | false => rfl
          | true =>
            have hany : (fs.attach.any fun x => x.val.hasBorrows) = true :=
              (List.any_eq_true (p := fun x : {x // x ∈ fs} => x.val.hasBorrows)).mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hfb⟩
            rw [hany] at hp; cases hp.2
        simp [SymVal.hasNoLoansOrBorrows, h1, h2]
      clear hp
      dsimp only [dagPrep_toAbsBackSyncRem?] at h
      dsimp only [extractToAbsBackSyncAux?]
      induction fs generalizing es₂ rest As₂ forbiddenIds with
      | nil =>
        simp only [List.foldlM_nil, pure, Option.some.injEq] at h
        exact ⟨h.symm, rfl⟩
      | cons f fs' ihL =>
        rw [List.foldlM_cons] at h; dsimp only [bind, Option.bind] at h
        cases hm : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel' f es₂ with
        | none => rw [hm] at h; cases h
        | some mid =>
          rw [hm] at h
          obtain ⟨hmid, hex1⟩ := extractToAbsBackSyncAux?_of_plain_rem ctx fuel' f As₂ es₂ mid forbiddenIds (hp' f (.head _)) hm
          rw [hmid] at h
          obtain ⟨rfl, hex2⟩ := ihL As₂ es₂ rest forbiddenIds h (fun g hg => hp' g (.tail _ hg))
          refine ⟨rfl, ?_⟩
          simp [extractToAbsBackSyncAux?.extractToAbsBackSyncListAux?, hex1, hex2]

private theorem extractToAbsBackSyncAux?_sound_shape {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob) :
    ∀ (fuel : Nat) (v : SymVal) (As₁ As₂ : List RegionAbs) (es₂ rest : List (List AbsProjEntry))
      (forbiddenIds : List AbsId),
      TebAbsTreeShape krate opaqueAdts v As₁ →
      dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel v
        (As₁.map RegionAbs.entries ++ es₂) = some rest →
      rest = es₂ ∧ ∃ xf,
        extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel v (As₁ ++ As₂) forbiddenIds = some (As₂, xf) ∧
        ToAbsBackSync krate opaqueAdts ctx sglob Ω v As₁ xf
  | 0, _, _, _, _, _, _, _, hok => by simp [dagPrep_toAbsBackSyncRem?] at hok
  | fuel' + 1, v, As₁, As₂, es₂, rest, forbiddenIds, hsh, hok => by
    cases hsh with
    | empty hp =>
      simp only [List.map_nil, List.nil_append] at hok ⊢
      obtain ⟨rfl, hex⟩ := extractToAbsBackSyncAux?_of_plain_rem ctx (fuel' + 1) v As₂ es₂ rest forbiddenIds hp hok
      exact ⟨rfl, _, hex, .empty hp⟩
    | borrowFake ty =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_nil, List.nil_append, Option.some.injEq] at hok
      exact ⟨hok.symm, _, rfl, .borrowFake ty⟩
    | box hinner =>
      dsimp only [dagPrep_toAbsBackSyncRem?, extractToAbsBackSyncAux?] at hok ⊢
      obtain ⟨rfl, xf, hex, hsync⟩ := extractToAbsBackSyncAux?_sound_shape ctx hsglob fuel' _ As₁ As₂ es₂ rest forbiddenIds hinner hok
      exact ⟨rfl, xf, hex, .box hsync⟩
    | container hfs hl =>
      have aux : ∀ (fs : List SymVal) (AsL AsR : List RegionAbs)
          (es₂' rest' : List (List AbsProjEntry)) (fids : List AbsId),
          TebAbsListShape krate opaqueAdts fs AsL →
          fs.foldlM (fun acc f => dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel' f acc)
            (AsL.map RegionAbs.entries ++ es₂') = some rest' →
          rest' = es₂' ∧ ∃ xf,
            extractToAbsBackSyncAux?.extractToAbsBackSyncListAux? krate opaqueAdts ctx Ω fuel' fs (AsL ++ AsR) fids =
              some (AsR, xf) ∧
            ToAbsListBackSync krate opaqueAdts ctx sglob Ω fs AsL xf := by
        intro fs
        induction fs with
        | nil =>
          intro AsL AsR es₂' rest' _ hls hfl
          cases hls
          simp only [List.foldlM_nil, pure, List.map_nil, List.nil_append, Option.some.injEq] at hfl
          exact ⟨hfl.symm, _, rfl, .nil⟩
        | cons f fs' ih_fs =>
          intro AsL AsR es₂' rest' fids hls hfl
          cases hls with
          | @cons _ _ Ahd Atl hd tl =>
            rw [List.foldlM_cons] at hfl; dsimp only [bind, Option.bind] at hfl
            simp only [List.map_append, List.append_assoc] at hfl
            cases hm : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel' f
                (Ahd.map RegionAbs.entries ++ (Atl.map RegionAbs.entries ++ es₂')) with
            | none => rw [hm] at hfl; cases hfl
            | some mid =>
              rw [hm] at hfl
              obtain ⟨hmid, xf₁, hex₁, hs₁⟩ := extractToAbsBackSyncAux?_sound_shape ctx hsglob fuel' f Ahd (Atl ++ AsR)
                (Atl.map RegionAbs.entries ++ es₂') mid fids hd hm
              rw [hmid] at hfl
              let cIds := ((Ahd ++ (Atl ++ AsR)).take ((Ahd ++ (Atl ++ AsR)).length - (Atl ++ AsR).length)).map RegionAbs.id
              obtain ⟨rfl, xf₂, hex₂, hs₂⟩ := ih_fs Atl AsR es₂' rest' (cIds ++ fids) tl hfl
              refine ⟨rfl, _, ?_, .cons hs₁ hs₂⟩
              have hex₁' : extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' f (Ahd ++ Atl ++ AsR) fids = some (Atl ++ AsR, xf₁) := by
                simpa [List.append_assoc] using hex₁
              have hcEq : ((Ahd ++ Atl ++ AsR).take ((Ahd ++ Atl ++ AsR).length - (Atl ++ AsR).length)).map RegionAbs.id = cIds := by
                simp only [cIds, List.append_assoc]
              dsimp only [extractToAbsBackSyncAux?.extractToAbsBackSyncListAux?]
              rw [hex₁']; dsimp only; rw [hcEq, hex₂]; rfl
      rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · obtain ⟨rfl, xf, hex, hlist⟩ := aux _ _ As₂ es₂ rest forbiddenIds hl (by simpa [dagPrep_toAbsBackSyncRem?] using hok)
        exact ⟨rfl, xf, hex, .container (.inl rfl) hlist⟩
      · obtain ⟨rfl, xf, hex, hlist⟩ := aux _ _ As₂ es₂ rest forbiddenIds hl (by simpa [dagPrep_toAbsBackSyncRem?] using hok)
        exact ⟨rfl, xf, hex, .container (.inr (.inl ⟨_, _, _, rfl⟩)) hlist⟩
      · obtain ⟨rfl, xf, hex, hlist⟩ := aux _ _ As₂ es₂ rest forbiddenIds hl (by simpa [dagPrep_toAbsBackSyncRem?] using hok)
        exact ⟨rfl, xf, hex, .container (.inr (.inr (.inl ⟨_, rfl⟩))) hlist⟩
      · obtain ⟨rfl, xf, hex, hlist⟩ := aux _ _ As₂ es₂ rest forbiddenIds hl (by simpa [dagPrep_toAbsBackSyncRem?] using hok)
        exact ⟨rfl, xf, hex, .container (.inr (.inr (.inr ⟨_, rfl⟩))) hlist⟩
    | sharedBorrow aid regs ℓ ty =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        Option.some.injEq] at hok
      exact ⟨hok.symm, _, rfl, .sharedBorrow aid regs ℓ ty⟩
    | sharedLoan aid regs ℓ snap =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hok
      split at hok <;> try contradiction
      rename_i hno
      simp only [Option.some.injEq] at hok
      have hno1 : snap.hasMutOrResBorrows = false := by cases hm : snap.hasMutOrResBorrows <;> simp_all
      have hno2 : snap.hasNoSymB = true := by cases hsb : snap.hasNoSymB <;> simp_all
      exact ⟨hok.symm, _, by simp [extractToAbsBackSyncAux?, hno1, hno2], .sharedLoan aid regs ℓ snap hno1 hno2⟩
    | mutLoan aid regs ℓ ty =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        Option.some.injEq] at hok
      exact ⟨hok.symm, _, rfl, .mutLoan aid regs ℓ ty⟩
    | symB aid regs σ ty =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        Option.some.injEq] at hok
      exact ⟨hok.symm, _, rfl, .symB aid regs σ ty⟩
    | @mutBorrow ℓ inner As_sub aid regs ty hinner =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hok
      by_cases hpl : inner.hasNoLoansOrBorrows = true
      · simp only [hpl, ↓reduceIte] at hok
        split at hok <;> try contradiction
        rename_i hbc; simp only [Bool.and_eq_true] at hbc
        simp only [Option.some.injEq] at hok; subst hok
        have hnil := tebShape_nil_of_hasNoLB hpl hinner
        subst hnil
        have hval := evalSymValFn?_spec hsglob hbc.2
        refine ⟨rfl, _, ?_, .mutBorrowPlain aid regs ℓ inner ty
          (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 inner ty)
          hpl hbc.1 (fun env a => hval env.vals a)⟩
        simp [extractToAbsBackSyncAux?, hpl, hbc.1, hbc.2]; rfl
      · have hplF : inner.hasNoLoansOrBorrows = false := Bool.eq_false_iff.mpr hpl
        simp only [hplF, Bool.false_eq_true, ↓reduceIte] at hok
        cases inner with
        | loanMut ℓ_in ty' =>
          dsimp only at hok
          split at hok <;> try contradiction
          rename_i htyEq; simp only [beq_iff_eq] at htyEq; subst htyEq
          simp only [Option.some.injEq] at hok; subst hok
          cases hinner with
          | empty hp => simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans] at hp
          | container hfs _ => rcases hfs with h1 | ⟨_, _, _, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> cases h1
          | mutLoan aid₀ regs₀ =>
            refine ⟨rfl, _, ?_, .mutBorrowLoan aid regs ℓ ℓ_in ty'⟩
            simp [extractToAbsBackSyncAux?, hplF]; rfl
        | borrowMut ℓ_in inner' =>
          obtain ⟨_, _, ty_in, As_sub₂, hAsSub, hinner₂⟩ := tebShape_mutBorrow_inner_eq hinner
          have hsub_eq : As_sub.flatMap RegionAbs.entries =
              .borrowMut ℓ_in (.ignored ty_in) :: As_sub₂.flatMap RegionAbs.entries := by
            rw [hAsSub]; simp
          cases hstrip : ty.stripPatterns with
          | ref ρ_o τ_o rk_o =>
            cases rk_o with
            | Shared => simp [hstrip, hsub_eq] at hok
            | Mut =>
              have htyEr : ty_in.eraseSlotTy = τ_o.eraseSlotTy := by
                by_cases he : ty_in.eraseSlotTy = τ_o.eraseSlotTy
                · exact he
                · simp [hstrip, hsub_eq, he] at hok
              simp [hstrip, hsub_eq, htyEr] at hok
              cases hrec' : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel'
                  (.borrowMut ℓ_in inner') [.borrowMut ℓ_in (.ignored ty_in) :: As_sub₂.flatMap RegionAbs.entries] with
              | none => rw [hrec'] at hok; cases hok
              | some recOut =>
                rw [hrec'] at hok
                cases recOut with
                | cons _ _ => cases hok
                | nil =>
                  simp only [Option.some.injEq] at hok; subst hok
                  let tmpId := ((Ω.abs.map RegionAbs.id ++ forbiddenIds).foldl max aid) + 1
                  let As_in : List RegionAbs :=
                    [{ id := tmpId, regions := regs,
                       entries := .borrowMut ℓ_in (.ignored ty_in) :: As_sub₂.flatMap RegionAbs.entries }]
                  have hrem_in : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel'
                      (.borrowMut ℓ_in inner') (As_in.map RegionAbs.entries ++ []) = some [] := by
                    simpa [As_in] using hrec'
                  obtain ⟨_, xf_in, hex_in, hsync_in⟩ := extractToAbsBackSyncAux?_sound_shape ctx hsglob fuel'
                    (.borrowMut ℓ_in inner') As_in [] [] [] (aid :: forbiddenIds) (.mutBorrow tmpId regs ty_in hinner₂) hrem_in
                  simp only [List.append_nil] at hex_in
                  have hflat : As_sub.flatMap RegionAbs.entries = As_in.flatMap RegionAbs.entries := by
                    simp [hAsSub, As_in]
                  have hsync : ToAbsBackSync krate opaqueAdts ctx sglob Ω
                      (.borrowMut ℓ (.borrowMut ℓ_in inner'))
                      [{ id := aid, regions := regs,
                         entries := .borrowMut ℓ (.ignored ty) :: As_in.flatMap RegionAbs.entries }]
                      _ :=
                    ToAbsBackSync.mutBorrowNested aid regs ℓ ℓ_in ty ρ_o τ_o hstrip inner' As_in
                      (List.any_eq_true.mpr ⟨_, List.mem_singleton.mpr rfl,
                        List.any_eq_true.mpr ⟨_, List.mem_cons_self, by simp⟩⟩)
                      ⟨_, List.mem_singleton.mpr rfl, .ignored ty_in, ty_in, List.mem_cons_self, rfl, htyEr⟩
                      xf_in hsync_in
                  rw [← hflat] at hsync
                  refine ⟨rfl, _, ?_, hsync⟩
                  simp only [extractToAbsBackSyncAux?, hplF, Bool.false_eq_true, ↓reduceIte, List.cons_append,
                    List.nil_append, hsub_eq]
                  split
                  · next ρ₁ τ₁ ℓ₁ ty₁ tail₁ heq₁ heq₂ =>
                    rw [hstrip] at heq₁; cases heq₁; cases heq₂
                    simp only [beq_self_eq_true, htyEr, Bool.and_self, ↓reduceIte]
                    have hex_in' := hex_in
                    dsimp only [As_in] at hex_in'
                    rw [hex_in']
                    dsimp only [As_in]
                    rfl
                  · next hno =>
                    exact False.elim (hno ρ_o τ_o ℓ_in ty_in _ hstrip rfl)
          | _ => simp [hstrip, hsub_eq] at hok
        | _ => simp at hok

private theorem extractToAbsBackSyncAux?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob)
    {fuel : Nat} {v : SymVal} {As₁ As₂ : List RegionAbs} {es₂ rest : List (List AbsProjEntry)}
    (hto : ToAbs krate opaqueAdts v As₁)
    (hok : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel v
      (As₁.map RegionAbs.entries ++ es₂) = some rest)
    (forbiddenIds : List AbsId := []) :
    ∃ xf,
      extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel v (As₁ ++ As₂) forbiddenIds = some (As₂, xf) ∧
      ToAbsBackSync krate opaqueAdts ctx sglob Ω v As₁ xf :=
  (extractToAbsBackSyncAux?_sound_shape ctx hsglob fuel v As₁ As₂ es₂ rest forbiddenIds (tebToAbs_to_shape hto) hok).2

/-- Extract the Layer-1 `SymExecEnv` transformer `xf` for a single `StateRelStep`. -/
noncomputable def extractStateRelStepITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (step : StateRelStep) :
    Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))) :=
  if !dagPrep_stateRelStepWithEnvOk krate opaqueAdts ctx.aliasFuel fd Ω step then none
  else match applyStateRelStep? krate opaqueAdts Ω step with
  | none => none
  | some Ω' =>
    match step with
    | .weakenToBot _ _ | .moveToAnon _ _ _ | .eraseAnon _ | .eraseAllAnons
    | .splitProjTuple _ _ | .splitProjRegions _ _ _ _
    | .absEndSharedLoanDrop _ _ | .absEndDupSharedBorrow _ _
    | .absPerm _ _ | .pushEmptyAbs _ _ =>
      some (Ω', fun env => pure env)
    | .freshSharedBorrow h _ _ ty =>
      match h.read? Ω with
      | some (.loanShr _ snap) =>
        let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 snap ty
        some (Ω', fun env => match valOf env with
          | some _ => pure env
          | none => Aeneas.ITree.ub "freshSharedBorrow snapshot eval failed")
      | _ => none
    | .freshSharedLoan _ ℓ_new =>
      some (Ω', fun env => pure (env.mintFreshLoan Ω.allLoans ℓ_new))
    | .clearAbs aid =>
      some (Ω', execEndAbsBack ctx aid [])
    | .splitProjAdt aid idx =>
      match Ω.findAbs? aid with
      | some A =>
        match A.entries[idx]? with
        | some e => some (Ω', splitProjAdtBackWrap krate opaqueAdts ctx A.id e)
        | none => none
      | none => none
    | .valToSym h σ ty =>
      match h.read? Ω with
      | some v =>
        let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v ty
        some (Ω', fun env => match valOf env with
          | some a => pure (env.insertVal σ ty a)
          | none => Aeneas.ITree.ub "missing valToSym value")
      | none => none
    | .valToSymB h σ ty aid _ =>
      match h.read? Ω with
      | some v =>
        let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v ty
        some (Ω', fun env => match valOf env with
          | some a => pure ((env.insertVal σ ty a).insertBack aid (fun m => pure (valToSymBRelay opaqueAdts ctx σ ty v m)))
          | none => Aeneas.ITree.ub "missing valToSymB value")
      | none => none
    | .substSymB σ_new σ_old =>
      some (Ω', fun env => pure ((env.copySymBindings σ_new σ_old).renameSymBKey σ_new σ_old))
    | .substLoan ℓ_new ℓ_old =>
      some (Ω', fun env => pure (env.renameLoanKey Ω.allLoans ℓ_new ℓ_old))
    | .anonToAbs u aidBase regions =>
      match Ω.getAnon? u with
      | some v =>
        match toAbs? krate opaqueAdts aidBase regions v none with
        | some (As, _) =>
          match extractToAbsBackSyncAux? krate opaqueAdts ctx Ω 32 v As with
          | some ([], xf) => some (Ω', xf)
          | _ => none
        | none => none
      | none => none
    | .borToAbs h aidBase regions ty =>
      match h.read? Ω with
      | some v =>
        match toAbs? krate opaqueAdts aidBase regions v (some ty) with
        | some (As, _) =>
          match extractToAbsBackSyncAux? krate opaqueAdts ctx Ω 32 v As with
          | some ([], xf) => some (Ω', xf)
          | _ => none
        | none => none
      | none => none
    | .freshMutLoanAbs h ℓ_new aid _ ty? =>
      match h.read? Ω with
      | some v =>
        match ty?.orElse (fun _ => v.ty?) with
        | some ty =>
          let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v ty
          some (Ω', fun env => match valOf env with
            | some a => pure ((env.mintFreshLoan Ω.allLoans ℓ_new).insertBack aid
                (fun _ => pure ((SlotValMap.empty ctx).insert (.loan ℓ_new) ty a)))
            | none => Aeneas.ITree.ub "missing freshMutLoanAbs value")
        | none => none
      | none => none
    | .reborrowMutBorAbs h ℓ_new aid _ ty? =>
      match h.read? Ω with
      | some (.borrowMut ℓ₀ v) =>
        match ty?.orElse (fun _ => v.ty?) with
        | some ty =>
          some (Ω', fun env =>
            let env₀ := env.mintFreshLoan Ω.allLoans ℓ_new
            let env₁ :=
              if ty.hasBorrows && Ω.abs.any (fun A => A.containsLoanMut ℓ₀) then env₀.aliasInnerLoan ℓ_new ℓ₀
              else env₀
            pure (env₁.insertBack aid fun m_in =>
              match m_in.getTyped? (.loan ℓ_new) ty with
              | some a => pure ((SlotValMap.empty ctx).insert (.loan ℓ₀) ty a)
              | none => Aeneas.ITree.ub "missing reborrowMutBorAbs input"))
        | none => none
      | _ => none
    | .reborrowMutLoanAbs h ℓ_new aid _ =>
      match h.read? Ω with
      | some (.loanMut ℓ₀ ty) =>
        some (Ω', fun env =>
          let env₀ := env.mintFreshLoan Ω.allLoans ℓ_new
          let env₁ :=
            if ty.hasBorrows && Ω.abs.any (fun A => A.containsLoanMut ℓ₀) then env₀.aliasInnerLoan ℓ_new ℓ₀
            else env₀
          pure (env₁.insertBack aid fun m_in =>
            match m_in.getTyped? (.loan ℓ₀) ty with
            | some a => pure ((SlotValMap.empty ctx).insert (.loan ℓ_new) ty a)
            | none => Aeneas.ITree.ub "missing reborrowMutLoanAbs input"))
      | _ => none
    | .mergeAbs aid₁ aid₂ newAid | .mergeParentChild aid₁ aid₂ newAid =>
      match Ω'.findAbs? newAid with
      | some A_merged =>
        let childIds := ((Ω.abs.filter (fun B =>
          B.id != aid₁ && B.id != aid₂ &&
          (B.parents.contains aid₁ || B.parents.contains aid₂))).map RegionAbs.id).eraseDups
        let parentIds := match Ω.findAbs? aid₁, Ω.findAbs? aid₂ with
          | some A₁, some A₂ => ((A₁.parents ++ A₂.parents).filter (fun pid => pid != aid₁ && pid != aid₂)).eraseDups
          | _, _ => []
        some (Ω', fun env => pure (env.composeBacks aid₁ aid₂ newAid childIds parentIds (keepMergedNonEdge A_merged)))
      | none => none

theorem extractStateRelStepITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState} {step : StateRelStep}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : checkStateRelStepWithEnv? krate opaqueAdts ctx.aliasFuel fd Ω step = some Ω') :
    ∃ xf,
      extractStateRelStepITree? krate opaqueAdts ctx Ω step = some (Ω', xf) ∧
      StaticLoansMono Ω Ω' ∧ StateRelStepWithEnv krate opaqueAdts ctx sglob Ω step Ω' xf := by
  have hchk := h
  dsimp only [checkStateRelStepWithEnv?] at h
  split at h <;> try contradiction
  rename_i hok
  have hrel := applyStateRelStep?_sound h
  have hmono : StaticLoansMono Ω Ω' := staticLoans_eq_imp_mono (dagPrep_stateRelStepRel_staticLoans_eq hrel)
  have hex0 : (!dagPrep_stateRelStepWithEnvOk krate opaqueAdts ctx.aliasFuel fd Ω step) = false := by
    simp [hok]
  cases hrel with
  | valToSym h1 h2 h3 h4 h5 h6 h7 =>
    simp only [dagPrep_stateRelStepWithEnvOk, h1, h7, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨hbox, hcan⟩, hfd⟩, hinShr⟩, halive⟩
    have hval := evalSymValFn?_spec hsglob hcan
    refine ⟨_, ?_, hmono, .valToSym (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 _ _)
      h1 h2 hbox ⟨h3, SymState.checkBoxDerefPtrsAlive_sound halive, dagPrep_valToSym_inShr_sound hinShr⟩
      h4 ⟨h5, hfd⟩ h6 h7 (fun env a => hval env.vals a)⟩
    simp [extractStateRelStepITree?, hex0, h, h1]; rfl
  | valToSymB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
    rename_i Ω_mid h_hole v σ ty aid regions As
    have happ := h
    simp only [applyStateRelStep?, h1] at h
    split at h <;> try contradiction
    cases hto? : toAbs? krate opaqueAdts (aid + 1) [] v (some ty) <;>
      simp only [hto?, h16] at h <;> try contradiction
    rename_i pair; rcases pair with ⟨As', nextId⟩
    have hlast := congrArg (fun Ω'' : SymState => (Ω''.abs.getLast?).map RegionAbs.entries) (Option.some.inj h)
    simp only [SymState.pushAbs, List.getLast?_concat, Option.map_some, Option.some.injEq] at hlast
    have hflat : As'.flatMap RegionAbs.entries = As.flatMap RegionAbs.entries :=
      List.append_cancel_right hlast
    simp only [dagPrep_stateRelStepWithEnvOk, h1, hto?, h16, Bool.and_eq_true] at hok
    rcases hok with ⟨htyNoEr, ⟨⟨⟨⟨hbox, hcan⟩, hfd⟩, hbacked⟩, halive, hcomp'⟩⟩
    have hval := evalSymValFn?_spec hsglob hcan
    have hcomp : absListLoanCompat Ω_mid As = true := by
      simp only [absListLoanCompat, List.all_eq_true] at hcomp' ⊢
      intro A hA e he
      have he' : e ∈ As'.flatMap RegionAbs.entries := hflat ▸ List.mem_flatMap.mpr ⟨A, hA, he⟩
      obtain ⟨A', hA', heA'⟩ := List.mem_flatMap.mp he'
      exact hcomp' A' hA' e heA'
    refine ⟨_, ?_, hmono, .valToSymB (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 _ _)
      h1 h2 ⟨h3, SymState.checkBoxDerefPtrsAlive_sound halive⟩ h4 hbox h5 h6 h7 h8 h9 h10 h11 htyNoEr
      ⟨h12, hfd⟩ hbacked h13 h14 h15 h16 (fun env a => hval env.vals a) hcomp⟩
    simp [extractStateRelStepITree?, hex0, happ, h1]; rfl
  | substSymB h1 h2 h3 =>
    refine ⟨_, ?_, hmono, .substSymB h1 h2 h3⟩
    simp [extractStateRelStepITree?, hex0, h]
  | anonToAbs h1 h2 h3 h4 =>
    rename_i u v aidBase regions As
    simp only [applyStateRelStep?, h1, h2] at h
    cases hto? : toAbs? krate opaqueAdts aidBase regions v none <;>
      simp only [hto?] at h <;> try contradiction
    rename_i pair; rcases pair with ⟨As', nextId⟩; dsimp only at h
    cases hfr? : As'.all (fun A => !Ω.hasAbsId A.id) <;> simp only [hfr?, Bool.false_eq_true, ↓reduceIte] at h
    · cases h
    · simp only [Option.some.injEq] at h
      have hAs : As' = As := @List.append_cancel_left _ Ω.abs As' As
        (by simpa [SymState.pushAbsList] using congrArg SymState.abs h)
      subst hAs
      simp only [dagPrep_stateRelStepWithEnvOk, h1, hto?, Bool.and_eq_true] at hok
      rcases hok with ⟨hbox, hsyncSome, hcompat⟩
      obtain ⟨rest, hok'⟩ := Option.isSome_iff_exists.mp hsyncSome
      have hok'' : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel 32 v
          (As'.map RegionAbs.entries ++ []) = some rest := by simpa using hok'
      obtain ⟨xf, hex_to, hxf⟩ := extractToAbsBackSyncAux?_sound ctx hsglob (As₂ := []) h3 hok''
      simp only [List.append_nil] at hex_to
      refine ⟨xf, ?_, hmono, .anonToAbs h1 hbox h2 h3 h4 hxf hcompat⟩
      have happ : applyStateRelStep? krate opaqueAdts Ω (.anonToAbs u aidBase regions) =
          some ((Ω.eraseAnon u).pushAbsList As') := by
        simp [applyStateRelStep?, h1, h2, hto?, hfr?]
      simp [extractStateRelStepITree?, hex0, happ, h1, hto?, hex_to]
  | borToAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    rename_i Ω₁ h_bor v aidBase regions ty As
    simp only [applyStateRelStep?, h1, h2, h3, h4, h5, h6, h7] at h
    cases hto? : toAbs? krate opaqueAdts aidBase regions v (some ty) <;>
      simp only [hto?] at h <;> try contradiction
    rename_i pair; rcases pair with ⟨As', nextId⟩
    rw [h10] at h; dsimp only at h
    cases hfr? : As'.all (fun A => !Ω.hasAbsId A.id) <;> simp only [hfr?, Bool.false_eq_true, ↓reduceIte] at h
    · cases h
    · have hAs : As' = As := @List.append_cancel_left _ Ω₁.abs As' As
        (by simpa [SymState.pushAbsList] using congrArg SymState.abs (Option.some.inj h))
      subst hAs
      simp only [dagPrep_stateRelStepWithEnvOk, h1, hto?, h10, Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨hbox, hfd⟩, hbacked⟩, ⟨halive, hsyncSome⟩, hcompat⟩
      obtain ⟨rest, hok'⟩ := Option.isSome_iff_exists.mp hsyncSome
      have hok'' : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel 32 v
          (As'.map RegionAbs.entries ++ []) = some rest := by simpa using hok'
      obtain ⟨xf, hex_to, hxf⟩ := extractToAbsBackSyncAux?_sound ctx hsglob (As₂ := []) h8 hok''
      simp only [List.append_nil] at hex_to
      refine ⟨xf, ?_, hmono, .borToAbs h1 hbox h2 h3 h4 ⟨h5, SymState.checkBoxDerefPtrsAlive_sound halive⟩ h6
        ⟨h7, hfd⟩ hbacked h8 h9 h10 hxf hcompat⟩
      have happ : applyStateRelStep? krate opaqueAdts Ω (.borToAbs h_bor aidBase regions ty) =
          some (Ω₁.pushAbsList As') := by
        simp [applyStateRelStep?, h1, h2, h3, h4, h5, h6, h7, hto?, h10, hfr?]
      simp [extractStateRelStepITree?, hex0, happ, h1, hto?, hex_to]
  | freshMutLoanAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    simp only [dagPrep_stateRelStepWithEnvOk, h1, h5, h11, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨hbox, hcan⟩, hfd⟩, halive⟩
    have hval := evalSymValFn?_spec hsglob hcan
    have h5' : _ := h5
    simp only [Option.orElse_eq_or] at h5'
    refine ⟨_, ?_, hmono, .freshMutLoanAbs (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 _ _)
      h1 h2 ⟨h3, SymState.checkBoxDerefPtrsAlive_sound halive⟩ h4 hbox h5 h6 ⟨h7, hfd⟩
      h8 h9 h10 h11 (fun env a => hval env.vals a)⟩
    simp [extractStateRelStepITree?, hex0, h, h1]; rw [h5']; rfl
  | reborrowMutBorAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    rename_i Ω₁ hb ℓ₀ ℓ_new v₀ aid regs ty? ty
    simp only [dagPrep_stateRelStepWithEnvOk, h1, h4, Bool.and_eq_true] at hok
    have h4' : ty?.or v₀.ty? = some ty := by simpa using h4
    refine ⟨_, ?_, hmono, .reborrowMutBorAbs h1 h2 h3 h4 h5 h6 h7 hok.1 h8 h9 h10 hok.2⟩
    simp [extractStateRelStepITree?, hex0, h, h1]; rw [h4']; rfl
  | reborrowMutLoanAbs h1 h2 h3 h4 h5 h6 h7 h8 =>
    refine ⟨_, ?_, hmono, .reborrowMutLoanAbs h1 h2 h3 h4 h5 h6 h7 h8⟩
    simp [extractStateRelStepITree?, hex0, h, h1]; rfl
  | mergeAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    rename_i A₁ A₂ A_merged
    have hfNew : ((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
        A_merged.id A₂.id).dedupParentsAll.AbsIdFresh A_merged.id := by
      rintro ⟨B, hB, hBid⟩
      simp only [SymState.dedupParentsAll, SymState.rewriteParentAll, List.mem_map] at hB
      rcases hB with ⟨B₁, ⟨B₂, ⟨B₃, hB₃, rfl⟩, rfl⟩, rfl⟩
      exact h7 ⟨B₃, hB₃, hBid⟩
    have hfind := SymState.findAbs?_pushAbs_self hfNew
    simp only [dagPrep_stateRelStepWithEnvOk, h1, h2, h, hfind, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩
    have hnonEnd₁ : !A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents := fun hne => by
      have hcF : A₁.canEnd = false := by cases hc : A₁.canEnd <;> simp [hc] at hne; rfl
      rw [hcF] at hc5
      simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
        List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc5
      exact ⟨hc5.1.1, hc5.1.2, hc5.2⟩
    have hnonEnd₂ : !A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents := fun hne => by
      have hcF : A₂.canEnd = false := by cases hc : A₂.canEnd <;> simp [hc] at hne; rfl
      rw [hcF] at hc6
      simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
        List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc6
      exact ⟨hc6.1.1, hc6.1.2, hc6.2⟩
    refine ⟨_, ?_, hmono, .mergeAbs h1 h2 (.mergeAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
      hc1 hc2 hc3 (by cases hA : A₁.canEnd <;> cases hB : A₂.canEnd <;> simp_all) hnonEnd₁ hnonEnd₂ hc7⟩
    simp [extractStateRelStepITree?, hex0, h, hfind, h1, h2]
  | mergeParentChild h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
    rename_i A₁ A₂ A_merged
    have hfNew : ((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
        A_merged.id A₂.id).dedupParentsAll.AbsIdFresh A_merged.id := by
      rintro ⟨B, hB, hBid⟩
      simp only [SymState.dedupParentsAll, SymState.rewriteParentAll, List.mem_map] at hB
      rcases hB with ⟨B₁, ⟨B₂, ⟨B₃, hB₃, rfl⟩, rfl⟩, rfl⟩
      exact h10 ⟨B₃, hB₃, hBid⟩
    have hfind := SymState.findAbs?_pushAbs_self hfNew
    simp only [dagPrep_stateRelStepWithEnvOk, h1, h2, h, hfind, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hc8⟩, hc9⟩
    have hnonEnd₁ : !A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents := fun hne => by
      have hcF : A₁.canEnd = false := by cases hc : A₁.canEnd <;> simp [hc] at hne; rfl
      rw [hcF] at hc7
      simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
        List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc7
      exact ⟨hc7.1.1, hc7.1.2, hc7.2⟩
    have hnonEnd₂ : !A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents := fun hne => by
      have hcF : A₂.canEnd = false := by cases hc : A₂.canEnd <;> simp [hc] at hne; rfl
      rw [hcF] at hc8
      simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
        List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc8
      exact ⟨hc8.1.1, hc8.1.2, hc8.2⟩
    refine ⟨_, ?_, hmono, .mergeParentChild h1 h2 (.mergeParentChild h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15)
      hc1 hc2 hc3 hc4 hc5 (by cases hA : A₁.canEnd <;> cases hB : A₂.canEnd <;> simp_all) hnonEnd₁ hnonEnd₂ hc9⟩
    simp [extractStateRelStepITree?, hex0, h, hfind, h1, h2]
  | substLoan h1 h2 h3 =>
    refine ⟨_, ?_, hmono, .substLoan h1 h2 h3⟩
    simp [extractStateRelStepITree?, hex0, h]
  | weakenToBot h1 h2 h3 h4 h5 h6 =>
    rename_i h_hole _ _
    simp only [dagPrep_stateRelStepWithEnvOk, h] at hok
    cases h_hole with
    | localHole x C =>
      simp only [Bool.and_eq_true] at hok
      refine ⟨_, ?_, hmono, .pureStep (.weakenToBot h1 h2 h3 h4 h5 h6) trivial
        ⟨SymState.checkBoxDerefPtrsAlive_sound hok.1, hok.2⟩⟩
      simp [extractStateRelStepITree?, hex0, h]
    | anonHole u C =>
      cases C <;> simp only [Bool.and_eq_true, Bool.and_false] at hok <;> try contradiction
      refine ⟨_, ?_, hmono, .pureStep (.weakenToBot h1 h2 h3 h4 h5 h6) trivial
        ⟨SymState.checkBoxDerefPtrsAlive_sound hok.1, rfl⟩⟩
      simp [extractStateRelStepITree?, hex0, h]
  | moveToAnon h1 h2 h3 h4 h5 h6 h7 h8 =>
    rename_i h_hole v _ _
    simp only [dagPrep_stateRelStepWithEnvOk, h, h1] at hok
    cases h_hole with
    | localHole x C =>
      cases C with
      | hole =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_true] at hok
        refine ⟨_, ?_, hmono, .pureStep (.moveToAnon h1 h2 h3 h4 h5 h6 h7 h8) trivial ?_⟩
        · simp [extractStateRelStepITree?, hex0, h]
        · dsimp only [PureStateRelStepOk]; rw [h1]
          exact ⟨SymState.checkBoxDerefPtrsAlive_sound hok.1, rfl, hok.2.1.1, hok.2.1.2, Or.inl rfl, hok.2.2.2⟩
      | _ =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hok
        refine ⟨_, ?_, hmono, .pureStep (.moveToAnon h1 h2 h3 h4 h5 h6 h7 h8) trivial ?_⟩
        · simp [extractStateRelStepITree?, hex0, h]
        · dsimp only [PureStateRelStepOk]; rw [h1]
          exact ⟨SymState.checkBoxDerefPtrsAlive_sound hok.1, hok.2.2.1.1, hok.2.1.1, hok.2.1.2,
            Or.inr hok.2.2.1.2, by simpa [List.isEmpty_iff] using hok.2.2.2⟩
    | anonHole u C =>
      cases C <;> simp only [Bool.and_false] at hok <;> try contradiction
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_true] at hok
      refine ⟨_, ?_, hmono, .pureStep (.moveToAnon h1 h2 h3 h4 h5 h6 h7 h8) trivial ?_⟩
      · simp [extractStateRelStepITree?, hex0, h]
      · dsimp only [PureStateRelStepOk]; rw [h1]
        exact ⟨SymState.checkBoxDerefPtrsAlive_sound hok.1, rfl, hok.2.1, hok.2.2⟩
  | eraseAnon h1 h2 =>
    refine ⟨_, ?_, hmono, .pureStep (.eraseAnon h1 h2) trivial trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | eraseAllAnons h1 =>
    refine ⟨_, ?_, hmono, .pureStep (.eraseAllAnons h1) trivial trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | freshSharedLoan h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    simp only [dagPrep_stateRelStepWithEnvOk, h1, h11, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨hloc, hnoSl⟩, hbacked, halive⟩
    refine ⟨_, ?_, hmono, .freshSharedLoan h1 hloc hnoSl ⟨h3, SymState.checkBoxDerefPtrsAlive_sound halive⟩
      h4 h5 h6 h7 h8 h9 hbacked h10 h11⟩
    simp [extractStateRelStepITree?, hex0, h]
  | freshSharedBorrow h1 h2 h3 =>
    simp only [dagPrep_stateRelStepWithEnvOk, h1, beq_self_eq_true, Bool.true_and,
      Bool.and_eq_true, Bool.not_eq_true'] at hok
    have hval := evalSymValFn?_spec hsglob hok.2
    refine ⟨_, ?_, hmono, .freshSharedBorrow
      (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 _ _)
      (.freshSharedBorrow h1 h2 h3) h1 hok.1 (fun env a => hval env.vals a)⟩
    simp [extractStateRelStepITree?, hex0, h, h1]; rfl
  | splitProjTuple h1 h2 h3 h4 h5 =>
    refine ⟨_, ?_, hmono, .pureStep (.splitProjTuple h1 h2 h3 h4 h5) trivial
      (by simpa [PureStateRelStepOk, dagPrep_stateRelStepWithEnvOk, h] using hok)⟩
    simp [extractStateRelStepITree?, hex0, h]
  | splitProjAdt hA huniq hes hlen hsplit =>
    rename_i A idx e pre suf _
    have hidx : A.entries[idx]? = some e := by
      rw [hes, ← hlen]; simp
    refine ⟨_, ?_, hmono, .splitProjAdt hA huniq hes hlen hsplit
      (by simpa [dagPrep_stateRelStepWithEnvOk, h] using hok)⟩
    simp [extractStateRelStepITree?, hex0, h, hA, hidx]
  | splitProjRegions h1 h2 h3 h4 h5 =>
    refine ⟨_, ?_, hmono, .pureStep (.splitProjRegions h1 h2 h3 h4 h5) trivial trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | absEndSharedLoanDrop h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    refine ⟨_, ?_, hmono, .pureStep (.absEndSharedLoanDrop h1 h2 h3 h4 h5 h6 h7 h8 h9) trivial trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | absEndDupSharedBorrow h1 h2 h3 h4 h5 =>
    refine ⟨_, ?_, hmono, .pureStep (.absEndDupSharedBorrow h1 h2 h3 h4 h5) trivial trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | absPerm h1 h2 h3 =>
    refine ⟨_, ?_, hmono, .pureStep (.absPerm h1 h2 h3) trivial trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | clearAbs h1 h2 h3 h4 h5 h6 =>
    refine ⟨_, ?_, hmono, .clearAbs h1 h2 h3 h4 h5 h6⟩
    simp [extractStateRelStepITree?, hex0, h]
  | pushEmptyAbs h1 h2 =>
    refine ⟨_, ?_, hmono, .pureStep (.pushEmptyAbs h1 h2) trivial trivial⟩
    simp [extractStateRelStepITree?, hex0, h]

/-- Extract the Layer-1 `SymExecEnv` transformer `xf` for a `List StateRelStep` trace. -/
noncomputable def extractStateRelTraceITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) :
    List StateRelStep → Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)))
  | [] => if Ω.checkBoxDerefPtrsAlive 16 then some (Ω, fun env => pure env) else none
  | step :: rest =>
    match extractStateRelStepITree? krate opaqueAdts ctx Ω step with
    | none => none
    | some (Ω₁, xf₁) =>
      (extractStateRelTraceITree? krate opaqueAdts ctx Ω₁ rest).map fun (Ω₂, xf₂) =>
        (Ω₂, fun env => xf₁ env >>= xf₂)

theorem extractStateRelTraceITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState} {tr : List StateRelStep}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd Ω tr = some Ω') :
    ∃ xf,
      extractStateRelTraceITree? krate opaqueAdts ctx Ω tr = some (Ω', xf) ∧
      StaticLoansMono Ω Ω' ∧ StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω' xf := by
  induction tr generalizing Ω with
  | nil =>
    simp only [checkStateRelTraceWithEnv?] at h
    split at h <;> try contradiction
    rename_i hal; simp only [Option.some.injEq] at h; subst h
    refine ⟨_, ?_, StaticLoansMono.refl Ω, .nil Ω (SymState.checkBoxDerefPtrsAlive_sound hal)⟩
    simp [extractStateRelTraceITree?, hal]
  | cons step rest ih =>
    simp only [checkStateRelTraceWithEnv?, Option.bind_eq_some_iff] at h
    rcases h with ⟨Ω₁, hstep, hrest⟩
    obtain ⟨xf₁, hex1, hmono1, hs₁⟩ := extractStateRelStepITree?_sound ctx hsglob hstep
    obtain ⟨xf₂, hex2, hmono2, hs₂⟩ := ih (StaticGlobalSigValid.mono hsglob hmono1) hrest
    refine ⟨_, ?_, hmono1.trans hmono2, .cons hs₁ hs₂⟩
    simp [extractStateRelTraceITree?, hex1, hex2]

end ReorgAndStateRelITree

section PlaceAndOperandITree

def tebApplyCopyUpd {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (nextSym : SymId) : SymVal → SymValEnv ctx → SymValEnv ctx
  | .sym σ τ, Γ => Γ.aliasSymTyped σ τ nextSym
  | .tuple fs, Γ | .variant _ _ _ fs, Γ | .array _ fs, Γ => tebApplyCopyUpdList ctx nextSym fs Γ
  | _, Γ => Γ
where
  tebApplyCopyUpdList {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
      (ctx : PolyTyCtx Eff krate fd) (nextSym : SymId) : List SymVal → SymValEnv ctx → SymValEnv ctx
    | [], Γ => Γ
    | v :: vs, Γ =>
      match dagPrep_refreshCopyVal? nextSym v with
      | some (_, _, n₁) => tebApplyCopyUpdList ctx n₁ vs (tebApplyCopyUpd ctx nextSym v Γ)
      | none => Γ

theorem tebRefreshCopyVal?_spec {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {Ω : SymState} :
    ∀ (v v' : SymVal) (nextSym nextSym' : SymId) (ns : List SymId),
      (∀ σ, nextSym ≤ σ → Ω.SymFresh σ) →
      dagPrep_refreshCopyVal? nextSym v = some (v', ns, nextSym') →
      nextSym ≤ nextSym' ∧ (∀ s ∈ ns, nextSym ≤ s ∧ s < nextSym') ∧
      RefreshCopyValRange krate ctx Ω nextSym nextSym' v v' ns (tebApplyCopyUpd ctx nextSym v) := by
  intro v
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | borrowShr _ _ | borrowFake _ =>
    intro v' ns₀ ns₁ ns _ h
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨Nat.le_refl _, by simp, .leafPlain (Nat.le_refl _) rfl⟩
  | sym σ τ =>
    intro v' ns₀ ns₁ ns hfr h
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨Nat.le_succ _, fun s hs => by simp at hs; subst hs; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩,
      .sym (hfr _ (Nat.le_refl _)) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih =>
    have hL : ∀ (xs : List SymVal)
        (ihxs : ∀ x ∈ xs, ∀ v' ns₀ ns₁ ns,
          (∀ σ, ns₀ ≤ σ → Ω.SymFresh σ) →
          dagPrep_refreshCopyVal? ns₀ x = some (v', ns, ns₁) →
          ns₀ ≤ ns₁ ∧ (∀ s ∈ ns, ns₀ ≤ s ∧ s < ns₁) ∧
          RefreshCopyValRange krate ctx Ω ns₀ ns₁ x v' ns (tebApplyCopyUpd ctx ns₀ x))
        (xs' : List SymVal) (ns₀ ns₁ : SymId) (ns : List SymId),
        (∀ σ, ns₀ ≤ σ → Ω.SymFresh σ) →
        dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? ns₀ xs = some (xs', ns, ns₁) →
        ns₀ ≤ ns₁ ∧ (∀ s ∈ ns, ns₀ ≤ s ∧ s < ns₁) ∧
        RefreshCopyValListRange krate ctx Ω ns₀ ns₁ xs xs' ns
          (tebApplyCopyUpd.tebApplyCopyUpdList ctx ns₀ xs) := by
      intro xs; induction xs with
      | nil =>
        intro _ xs' ns₀ ns₁ ns _ h
        simp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨Nat.le_refl _, by simp, .nil (Nat.le_refl _)⟩
      | cons x xs ihL =>
        intro ihxs xs' ns₀ ns₁ ns hfr h
        dsimp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?] at h
        cases hx : dagPrep_refreshCopyVal? ns₀ x <;> simp only [hx] at h <;> try contradiction
        rename_i px; rcases px with ⟨x', ns₁x, n₁⟩
        cases hxs : dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? n₁ xs <;>
          simp only [hxs] at h <;> try contradiction
        rename_i pxs; rcases pxs with ⟨xs'', ns₂x, n₂⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        obtain ⟨hle1, hrng1, hrv1⟩ := ihxs x (.head _) x' ns₀ n₁ ns₁x hfr hx
        obtain ⟨hle2, hrng2, hrv2⟩ := ihL (fun y hy => ihxs y (.tail _ hy)) xs'' n₁ n₂ ns₂x
          (fun σ hle => hfr σ (Nat.le_trans hle1 hle)) hxs
        refine ⟨Nat.le_trans hle1 hle2, fun s hs => ?_, ?_⟩
        · rw [List.mem_append] at hs
          rcases hs with hs1 | hs2
          · exact ⟨(hrng1 s hs1).1, Nat.lt_of_lt_of_le (hrng1 s hs1).2 hle2⟩
          · exact ⟨Nat.le_trans hle1 (hrng2 s hs2).1, (hrng2 s hs2).2⟩
        · have heqUpd : tebApplyCopyUpd.tebApplyCopyUpdList ctx ns₀ (x :: xs) =
              tebApplyCopyUpd.tebApplyCopyUpdList ctx n₁ xs ∘ tebApplyCopyUpd ctx ns₀ x := by
            funext Γ; simp [tebApplyCopyUpd.tebApplyCopyUpdList, hx]
          rw [heqUpd]
          exact .cons hrv1 hrv2
    all_goals
      intro v' ns₀ ns₁ ns hfr h
      dsimp only [dagPrep_refreshCopyVal?] at h
      rw [Option.map_eq_some_iff] at h
      rcases h with ⟨⟨fs', nsa, na⟩, hlist, hmk⟩
      cases hmk
      obtain ⟨hle, hrng, hrv⟩ := hL fs ih fs' ns₀ na nsa hfr hlist
      exact ⟨hle, hrng, by first | exact .tuple hrv | exact .variant hrv | exact .array hrv⟩
  | _ => intro _ _ _ _ _ h; simp [dagPrep_refreshCopyVal?] at h

theorem tebRefreshCopyValList_spec {Eff : Effect.{0}} {krate : Crate}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {Ω : SymState} :
    ∀ (xs xs' : List SymVal) (nextSym nextSym' : SymId) (ns : List SymId),
      (∀ σ, nextSym ≤ σ → Ω.SymFresh σ) →
      dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? nextSym xs = some (xs', ns, nextSym') →
      nextSym ≤ nextSym' ∧ (∀ s ∈ ns, nextSym ≤ s ∧ s < nextSym') ∧
      RefreshCopyValListRange krate ctx Ω nextSym nextSym' xs xs' ns
        (tebApplyCopyUpd.tebApplyCopyUpdList ctx nextSym xs) := by
  intro xs; induction xs with
  | nil =>
    intro xs' ns₀ ns₁ ns _ h
    simp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨Nat.le_refl _, by simp, .nil (Nat.le_refl _)⟩
  | cons x xs ih =>
    intro xs' ns₀ ns₁ ns hfr h
    dsimp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?] at h
    cases hx : dagPrep_refreshCopyVal? ns₀ x <;> simp only [hx] at h <;> try contradiction
    rename_i px; rcases px with ⟨x', ns₁x, n₁⟩
    cases hxs : dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? n₁ xs <;>
      simp only [hxs] at h <;> try contradiction
    rename_i pxs; rcases pxs with ⟨xs'', ns₂x, n₂⟩
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    obtain ⟨hle1, hrng1, hrv1⟩ := tebRefreshCopyVal?_spec ctx x x' ns₀ n₁ ns₁x hfr hx
    obtain ⟨hle2, hrng2, hrv2⟩ := ih xs'' n₁ n₂ ns₂x (fun σ hle => hfr σ (Nat.le_trans hle1 hle)) hxs
    refine ⟨Nat.le_trans hle1 hle2, fun s hs => ?_, ?_⟩
    · rw [List.mem_append] at hs
      rcases hs with hs1 | hs2
      · exact ⟨(hrng1 s hs1).1, Nat.lt_of_lt_of_le (hrng1 s hs1).2 hle2⟩
      · exact ⟨Nat.le_trans hle1 (hrng2 s hs2).1, (hrng2 s hs2).2⟩
    · have heqUpd : tebApplyCopyUpd.tebApplyCopyUpdList ctx ns₀ (x :: xs) =
          tebApplyCopyUpd.tebApplyCopyUpdList ctx n₁ xs ∘ tebApplyCopyUpd ctx ns₀ x := by
        funext Γ; simp [tebApplyCopyUpd.tebApplyCopyUpdList, hx]
      rw [heqUpd]
      exact .cons hrv1 hrv2

private theorem teb_symHole_write?_symFresh_of_sub {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    {σ : SymId} (hr : h.read? Ω = some v_old) (hw : h.write? Ω w = some Ω')
    (hsub : σ ∈ symsInVal w → σ ∈ symsInVal v_old) (hf : Ω.SymFresh σ) : Ω'.SymFresh σ := by
  cases h with
  | localHole x C =>
    dsimp only [SymHole.read?] at hr; dsimp only [SymHole.write?] at hw
    cases hx : Ω.getLocal? x <;> simp only [hx] at hr hw <;> try contradiction
    rename_i slot; cases slot <;> simp only at hr hw <;> try contradiction
    rename_i vx
    cases hce : C.extract? vx <;> simp only [hce] at hr hw <;> try contradiction
    injection hr with hr_eq; subst hr_eq
    injection hw with hw_eq; subst hw_eq
    have hplug := SymValCtx.extract?_eq_some_iff.mp hce
    refine Ω.symFresh_setLocal hf ?_
    rw [Bool.eq_false_iff]; intro ht
    have hmem := (mem_symsInVal_plug C w σ).mp ((mem_symsInVal_iff σ (C.plug w)).mpr ht)
    apply hf; left
    refine ⟨x, vx, hx, (mem_symsInVal_iff σ vx).mp ?_⟩
    rw [hplug, mem_symsInVal_plug]
    exact hmem.imp id hsub
  | anonHole u C =>
    dsimp only [SymHole.read?] at hr; dsimp only [SymHole.write?] at hw
    cases hu : Ω.getAnon? u <;> simp only [hu] at hr hw <;> try contradiction
    rename_i vu
    cases hce : C.extract? vu <;> simp only [hce] at hr hw <;> try contradiction
    injection hr with hr_eq; subst hr_eq
    injection hw with hw_eq; subst hw_eq
    have hplug := SymValCtx.extract?_eq_some_iff.mp hce
    refine Ω.symFresh_setAnon hf ?_
    rw [Bool.eq_false_iff]; intro ht
    have hmem := (mem_symsInVal_plug C w σ).mp ((mem_symsInVal_iff σ (C.plug w)).mpr ht)
    apply hf; right; left
    refine ⟨u, vu, hu, (mem_symsInVal_iff σ vu).mp ?_⟩
    rw [hplug, mem_symsInVal_plug]
    exact hmem.imp id hsub

mutual
  /-- Computable `EvalPlaceExprRange` `ITree` extractor indexed by `n : Nat` threading `nextSym`. -/
  def extractPlaceExprAtRangeITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
      Nat → SymId → SymState → MiniRust.LLBC.Reg.Place →
      Option (SymPlace × SymState × SymId × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)))
    | 0, _, _, _ => none
    | _ + 1, nextSym, Ω, ⟨.Local x, _⟩ => some (.ofLocal x, Ω, nextSym, fun env => pure env)
    | _ + 1, nextSym, Ω, ⟨.Global gid _, _⟩ => some (.ofGlobal gid, Ω, nextSym, fun env => pure env)
    | n + 1, nextSym, Ω, ⟨.Projection base .Deref, _⟩ =>
      (extractPlaceExprAtRangeITree? krate opaqueAdts ctx (n + 1) nextSym Ω base).map fun (sp, Ω', s₁, it) =>
        (sp.push .deref, Ω', s₁, it)
    | n + 1, nextSym, Ω, ⟨.Projection base (.Field vid? fid), _⟩ =>
      (extractPlaceExprAtRangeITree? krate opaqueAdts ctx (n + 1) nextSym Ω base).map fun (sp, Ω', s₁, it) =>
        (sp.push (.field vid? fid), Ω', s₁, it)
    | n + 1, nextSym, Ω, ⟨.Projection base (.Index op fromEnd), _⟩ =>
      match extractPlaceExprAtRangeITree? krate opaqueAdts ctx (n + 1) nextSym Ω base with
      | none => none
      | some (sp, Ω₁, s_b, it_base) =>
        match extractOperandAtRangeITree? krate opaqueAdts ctx n s_b Ω₁ op with
        | some (v_idx, ⟨.scalar (.Integer (.Unsigned .Usize)), Ω₂, s₁, it_idx⟩) =>
          let idx? := match v_idx with | .int _ k => if 0 ≤ k then some k.toNat else none | _ => none
          some (sp.push (.index idx? fromEnd), Ω₂, s₁, fun env => do
            let env₁ ← it_base env
            let (env₂, _) ← it_idx env₁
            pure env₂)
        | _ => none
    | n + 1, nextSym, Ω, ⟨.Projection base (.Subslice fromOp toOp fromEnd), _⟩ =>
      match extractPlaceExprAtRangeITree? krate opaqueAdts ctx (n + 1) nextSym Ω base with
      | none => none
      | some (sp, Ω₁, s_b, it_base) =>
        match extractOperandAtRangeITree? krate opaqueAdts ctx n s_b Ω₁ fromOp with
        | some (v_from, ⟨.scalar (.Integer (.Unsigned .Usize)), Ω₂, s_f, it_from⟩) =>
          match extractOperandAtRangeITree? krate opaqueAdts ctx n s_f Ω₂ toOp with
          | some (v_to, ⟨.scalar (.Integer (.Unsigned .Usize)), Ω₃, s₁, it_to⟩) =>
            let f? := match v_from with | .int _ k => if 0 ≤ k then some k.toNat else none | _ => none
            let t? := match v_to with | .int _ k => if 0 ≤ k then some k.toNat else none | _ => none
            some (sp.push (.subslice f? t? fromEnd), Ω₃, s₁, fun env => do
              let env₁ ← it_base env
              let (env₂, _) ← it_from env₁
              let (env₃, _) ← it_to env₂
              pure env₃)
          | _ => none
        | _ => none
    | n + 1, nextSym, Ω, ⟨.Projection base .PtrMetadata, _⟩ =>
      (extractPlaceExprAtRangeITree? krate opaqueAdts ctx (n + 1) nextSym Ω base).map fun (sp, Ω', s₁, it) =>
        (sp.push .ptrMetadata, Ω', s₁, it)
    | _ + 1, _, _, ⟨.Projection _ (.Offset _ _), _⟩ => none
  termination_by n _ _ pl => (n, sizeOf pl)

  /-- Computable `EvalOperandRange` `ITree` extractor indexed by `n : Nat` threading `nextSym`. -/
  def extractOperandAtRangeITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
      Nat → SymId → SymState → Operand →
      Option (SymVal × Σ τ : SymTy, SymState × SymId × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)))
    | _, nextSym, Ω, .Const c =>
      match c.kind with
      | .Bool b =>
        match c.ty with
        | .Scalar .Bool => some (.bool b, ⟨.scalar .Bool, Ω, nextSym, fun env => pure (env, cast ctx.carrier_bool.symm b)⟩)
        | _ => none
      | .Integer iv =>
        match iv.ty with
        | .Unsigned uty =>
          match UScalar.ofInt? 64 uty iv.value with
          | some u => some (.int (.Unsigned uty) iv.value, ⟨.scalar (.Integer (.Unsigned uty)), Ω, nextSym,
              fun env => pure (env, cast (ctx.carrier_uint uty).symm u)⟩)
          | none => none
        | .Signed ity =>
          match IScalar.ofInt? 64 ity iv.value with
          | some i => some (.int (.Signed ity) iv.value, ⟨.scalar (.Integer (.Signed ity)), Ω, nextSym,
              fun env => pure (env, cast (ctx.carrier_int ity).symm i)⟩)
          | none => none
      | .Char ch =>
        match c.ty with
        | .Scalar .Char => some (.char ch, ⟨.scalar .Char, Ω, nextSym, fun env => pure (env, cast ctx.carrier_char.symm ch)⟩)
        | _ => none
      | .FnDef fp => some (.fnDef fp.erase, ⟨.fnDef fp.erase [], Ω, nextSym, fun env => pure (env, cast (ctx.carrier_fnDef fp.erase []).symm ())⟩)
      | .Adt none [] => some (.tuple [], ⟨.unit, Ω, nextSym, fun env => pure (env, cast ctx.carrier_unit.symm ())⟩)
      | _ => none
    | n, nextSym, Ω, .Copy pl =>
      match extractPlaceExprAtRangeITree? krate opaqueAdts ctx n nextSym Ω pl with
      | none => none
      | some (sp, Ω_pl, s_pl, it_pl) =>
        if !dagPrep_checkPlaceBounds Ω_pl sp then none
        else match resolvePlaceRead? Ω_pl sp 16 with
        | none => none
        | some t =>
          if !t.isHoleTarget then none
          else match t.read? Ω_pl, placeSymTy? krate ctx.aliasFuel pl with
          | some v_raw, some τ =>
            let v := v_raw.stripLoans
            if semValMatchesErasedTy krate opaqueAdts v τ && τ.eqUpToRegions τ &&
               !v.hasLoans && !v.hasMutOrResBorrows && v.hasNoBot &&
               dagPrep_isAlwaysCopyable krate opaqueAdts ctx.aliasFuel τ 16 &&
               dagPrep_canEvalFn krate opaqueAdts Ω_pl ctx.aliasFuel 32 v τ then
              (dagPrep_refreshCopyVal? s_pl v).map fun (v_copy, _, s₁) =>
                let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω_pl env.vals 32 v τ
                let upd := tebApplyCopyUpd ctx s_pl v
                (v_copy, ⟨τ, Ω_pl, s₁, fun env => do
                  let env₁ ← it_pl env
                  match valOf env₁ with
                  | some a => pure (env₁.withVals upd, a)
                  | none => Aeneas.ITree.ub "missing sym val"⟩)
            else none
          | _, _ => none
    | n, nextSym, Ω, .Move pl =>
      match extractPlaceExprAtRangeITree? krate opaqueAdts ctx n nextSym Ω pl with
      | none => none
      | some (sp, Ω_pl, s₁, it_pl) =>
        if !dagPrep_checkPlaceBounds Ω_pl sp then none
        else match resolvePlace? Ω_pl sp 16 with
        | none => none
        | some h =>
          if !noAliasedBoxDerefPtr Ω_pl sp || h.insideLoanShr then none
          else match h.read? Ω_pl, placeSymTy? krate ctx.aliasFuel pl with
          | some v, some τ =>
            if !v.hasLoans && v.srHasNoBot && !v.hasIgnored && (boxDerefPtrPlacesInVal v).isEmpty &&
               semValMatchesErasedTy krate opaqueAdts v τ &&
               dagPrep_canEvalFn krate opaqueAdts Ω_pl ctx.aliasFuel 32 v τ then
              (h.write? Ω_pl (.bot τ)).map fun Ω' =>
                let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω_pl env.vals 32 v τ
                (v, ⟨τ, Ω', s₁, fun env => do
                  let env₁ ← it_pl env
                  match valOf env₁ with
                  | some a => pure (env₁, a)
                  | none => Aeneas.ITree.ub "missing sym val"⟩)
            else none
          | _, _ => none
  termination_by n _ _ op => (n, sizeOf op)
end

mutual
  private theorem extractPlaceExprAtRangeITree?_sound {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      {sglob : StaticGlobalSig Eff krate fd ctx} :
      ∀ (n : Nat) (s₀ : SymId) (Ω : SymState) (pl : MiniRust.LLBC.Reg.Place)
        (sp : SymPlace) (Ω' : SymState) (s₁ : SymId),
        StaticGlobalSigValid Ω sglob →
        (∀ σ, s₀ ≤ σ → Ω.SymFresh σ) →
        dagPrep_evalPlaceExprAtRange? krate opaqueAdts ctx.aliasFuel n s₀ Ω pl = some (sp, Ω', s₁) →
        s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
        ∃ it,
          extractPlaceExprAtRangeITree? krate opaqueAdts ctx n s₀ Ω pl = some (sp, Ω', s₁, it) ∧
          StaticLoansMono Ω Ω' ∧ EvalPlaceExprAtRange krate ctx sglob opaqueAdts n s₀ s₁ Ω pl sp Ω' it
    | 0, _, _, _, _, _, _, _, _, h => by simp [dagPrep_evalPlaceExprAtRange?] at h
    | n + 1, s₀, Ω, ⟨.Local x, ty⟩, sp, Ω', s₁, _, hfr, h => by
      simp only [dagPrep_evalPlaceExprAtRange?, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨Nat.le_refl _, hfr, _, by simp [extractPlaceExprAtRangeITree?], StaticLoansMono.refl _,
        .local (Nat.le_refl _) Ω x ty⟩
    | n + 1, s₀, Ω, ⟨.Global gid gs, ty⟩, sp, Ω', s₁, _, hfr, h => by
      simp only [dagPrep_evalPlaceExprAtRange?, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨Nat.le_refl _, hfr, _, by simp [extractPlaceExprAtRangeITree?], StaticLoansMono.refl _,
        .global (Nat.le_refl _) Ω gid gs ty⟩
    | n + 1, s₀, Ω, ⟨.Projection base .Deref, ty⟩, sp, Ω', s₁, hsglob, hfr, h => by
      simp only [dagPrep_evalPlaceExprAtRange?, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨sp₀, Ω₀, s₀'⟩, hb, rfl, rfl, rfl⟩
      obtain ⟨hle, hfr', it, hex, hm, hit⟩ :=
        extractPlaceExprAtRangeITree?_sound ctx (n + 1) s₀ Ω base sp₀ Ω₀ s₀' hsglob hfr hb
      exact ⟨hle, hfr', _, by simp [extractPlaceExprAtRangeITree?, hex], hm, .deref base ty sp₀ it hit⟩
    | n + 1, s₀, Ω, ⟨.Projection base (.Field vid? fid), ty⟩, sp, Ω', s₁, hsglob, hfr, h => by
      simp only [dagPrep_evalPlaceExprAtRange?, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨sp₀, Ω₀, s₀'⟩, hb, rfl, rfl, rfl⟩
      obtain ⟨hle, hfr', it, hex, hm, hit⟩ :=
        extractPlaceExprAtRangeITree?_sound ctx (n + 1) s₀ Ω base sp₀ Ω₀ s₀' hsglob hfr hb
      exact ⟨hle, hfr', _, by simp [extractPlaceExprAtRangeITree?, hex], hm, .field base vid? fid ty sp₀ it hit⟩
    | n + 1, s₀, Ω, ⟨.Projection base (.Index op fromEnd), ty⟩, sp, Ω', s₁, hsglob, hfr, h => by
      rw [dagPrep_evalPlaceExprAtRange?] at h
      cases hb : dagPrep_evalPlaceExprAtRange? krate opaqueAdts ctx.aliasFuel (n + 1) s₀ Ω base with
      | none => rw [hb] at h; cases h
      | some p =>
        rcases p with ⟨sp₀, Ω₁, s_b⟩; rw [hb] at h; dsimp only at h
        cases ho : dagPrep_evalOperandAtRange? krate opaqueAdts ctx.aliasFuel n s_b Ω₁ op with
        | none => rw [ho] at h; cases h
        | some q =>
          rcases q with ⟨v_i, τ_i, Ω₂, s₁'⟩; rw [ho] at h
          cases τ_i with
          | scalar s =>
            cases s with
            | Integer it =>
              cases it with
              | Unsigned u =>
                cases u <;> simp only at h <;> try contradiction
                simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
                obtain ⟨hle_b, hfr_b, itb, hexb, hmb, hitb⟩ :=
                  extractPlaceExprAtRangeITree?_sound ctx (n + 1) s₀ Ω base sp₀ Ω₁ s_b hsglob hfr hb
                obtain ⟨hle_o, hfr_o, ito, hexo, hmo, hito⟩ :=
                  extractOperandAtRangeITree?_sound ctx n s_b Ω₁ op v_i _ Ω₂ s₁'
                    (StaticGlobalSigValid.mono hsglob hmb) hfr_b ho
                refine ⟨Nat.le_trans hle_b hle_o, hfr_o, _, ?_, hmb.trans hmo,
                  .index hitb hito (by cases v_i <;> rfl)⟩
                simp [extractPlaceExprAtRangeITree?, hexb, hexo]; rfl
              | Signed _ => cases h
            | _ => cases h
          | _ => cases h
    | n + 1, s₀, Ω, ⟨.Projection base (.Subslice fOp tOp fromEnd), ty⟩, sp, Ω', s₁, hsglob, hfr, h => by
      rw [dagPrep_evalPlaceExprAtRange?] at h
      cases hb : dagPrep_evalPlaceExprAtRange? krate opaqueAdts ctx.aliasFuel (n + 1) s₀ Ω base with
      | none => rw [hb] at h; cases h
      | some p =>
        rcases p with ⟨sp₀, Ω₁, s_b⟩; rw [hb] at h; dsimp only at h
        cases hf : dagPrep_evalOperandAtRange? krate opaqueAdts ctx.aliasFuel n s_b Ω₁ fOp with
        | none => rw [hf] at h; cases h
        | some q1 =>
          rcases q1 with ⟨vf, τf, Ω₂, s_f⟩; rw [hf] at h
          cases τf with
          | scalar sf =>
            cases sf with
            | Integer itf =>
              cases itf with
              | Unsigned uf =>
                cases uf <;> simp only at h <;> try contradiction
                cases ht : dagPrep_evalOperandAtRange? krate opaqueAdts ctx.aliasFuel n s_f Ω₂ tOp with
                | none => rw [ht] at h; cases h
                | some q2 =>
                  rcases q2 with ⟨vt, τt, Ω₃, s₁'⟩; rw [ht] at h
                  cases τt with
                  | scalar st =>
                    cases st with
                    | Integer itt =>
                      cases itt with
                      | Unsigned ut =>
                        cases ut <;> simp only at h <;> try contradiction
                        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
                        obtain ⟨hle_b, hfr_b, itb, hexb, hmb, hitb⟩ :=
                          extractPlaceExprAtRangeITree?_sound ctx (n + 1) s₀ Ω base sp₀ Ω₁ s_b hsglob hfr hb
                        have hs₁ := StaticGlobalSigValid.mono hsglob hmb
                        obtain ⟨hle_f, hfr_f, itf, hexf, hmf, hitf⟩ :=
                          extractOperandAtRangeITree?_sound ctx n s_b Ω₁ fOp vf _ Ω₂ s_f hs₁ hfr_b hf
                        obtain ⟨hle_t, hfr_t, itt, hext, hmt, hitt⟩ :=
                          extractOperandAtRangeITree?_sound ctx n s_f Ω₂ tOp vt _ Ω₃ s₁'
                            (StaticGlobalSigValid.mono hs₁ hmf) hfr_f ht
                        refine ⟨Nat.le_trans hle_b (Nat.le_trans hle_f hle_t), hfr_t, _, ?_,
                          (hmb.trans hmf).trans hmt,
                          .subslice hitb hitf hitt (by cases vf <;> rfl) (by cases vt <;> rfl)⟩
                        simp [extractPlaceExprAtRangeITree?, hexb, hexf, hext]; rfl
                      | Signed _ => cases h
                    | _ => cases h
                  | _ => cases h
              | Signed _ => cases h
            | _ => cases h
          | _ => cases h
    | n + 1, _, _, ⟨.Projection _ (.Offset _ _), _⟩, _, _, _, _, _, h => by
      simp [dagPrep_evalPlaceExprAtRange?] at h
    | n + 1, s₀, Ω, ⟨.Projection base .PtrMetadata, ty⟩, sp, Ω', s₁, hsglob, hfr, h => by
      simp only [dagPrep_evalPlaceExprAtRange?, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨sp₀, Ω₀, s₀'⟩, hb, rfl, rfl, rfl⟩
      obtain ⟨hle, hfr', it, hex, hm, hit⟩ :=
        extractPlaceExprAtRangeITree?_sound ctx (n + 1) s₀ Ω base sp₀ Ω₀ s₀' hsglob hfr hb
      exact ⟨hle, hfr', _, by simp [extractPlaceExprAtRangeITree?, hex], hm, .ptrMetadata base ty sp₀ it hit⟩
  termination_by n _ _ pl => (n, sizeOf pl)

  private theorem extractOperandAtRangeITree?_sound {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      {sglob : StaticGlobalSig Eff krate fd ctx} :
      ∀ (n : Nat) (s₀ : SymId) (Ω : SymState) (op : Operand)
        (v : SymVal) (τ : SymTy) (Ω' : SymState) (s₁ : SymId),
        StaticGlobalSigValid Ω sglob →
        (∀ σ, s₀ ≤ σ → Ω.SymFresh σ) →
        dagPrep_evalOperandAtRange? krate opaqueAdts ctx.aliasFuel n s₀ Ω op = some (v, τ, Ω', s₁) →
        s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
        ∃ it,
          extractOperandAtRangeITree? krate opaqueAdts ctx n s₀ Ω op = some (v, ⟨τ, Ω', s₁, it⟩) ∧
          StaticLoansMono Ω Ω' ∧ EvalOperandAtRange krate opaqueAdts ctx sglob n s₀ s₁ Ω op v τ Ω' it
    | _, s₀, Ω, .Const c, _, _, _, _, _, hfr, h => by
      rcases c with ⟨kd, ty⟩
      cases kd with
      | Bool b =>
        cases ty with
        | Scalar sc =>
          cases sc <;> simp only [dagPrep_evalOperandAtRange?, Option.some.injEq, Prod.mk.injEq] at h <;> try contradiction
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨Nat.le_refl _, hfr, _, by simp [extractOperandAtRangeITree?], StaticLoansMono.refl _,
            .constBool (Nat.le_refl _) b (.Scalar .Bool) rfl⟩
        | _ => simp [dagPrep_evalOperandAtRange?] at h
      | Integer iv =>
        rcases iv with ⟨ity, val⟩
        cases ity with
        | Unsigned uty =>
          rw [dagPrep_evalOperandAtRange?] at h; dsimp only at h
          obtain ⟨his, h⟩ := dp_ite_some h; obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp his
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨Nat.le_refl _, hfr, _, by simp [extractOperandAtRangeITree?, hu], StaticLoansMono.refl _,
            .constUInt (Nat.le_refl _) uty val ty u hu⟩
        | Signed ity =>
          rw [dagPrep_evalOperandAtRange?] at h; dsimp only at h
          obtain ⟨his, h⟩ := dp_ite_some h; obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp his
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨Nat.le_refl _, hfr, _, by simp [extractOperandAtRangeITree?, hi], StaticLoansMono.refl _,
            .constSInt (Nat.le_refl _) ity val ty i hi⟩
      | Char ch =>
        cases ty with
        | Scalar sc =>
          cases sc <;> simp only [dagPrep_evalOperandAtRange?, Option.some.injEq, Prod.mk.injEq] at h <;> try contradiction
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨Nat.le_refl _, hfr, _, by simp [extractOperandAtRangeITree?], StaticLoansMono.refl _,
            .constChar (Nat.le_refl _) ch (.Scalar .Char) rfl⟩
        | _ => simp [dagPrep_evalOperandAtRange?] at h
      | FnDef fp =>
        simp only [dagPrep_evalOperandAtRange?, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨Nat.le_refl _, hfr, _, by simp [extractOperandAtRangeITree?], StaticLoansMono.refl _,
          .constFn (Nat.le_refl _) fp ty [] (ctx.carrier_fnDef fp.erase [])⟩
      | Adt var? args =>
        cases var? <;> cases args <;> simp only [dagPrep_evalOperandAtRange?, Option.some.injEq, Prod.mk.injEq] at h <;> try contradiction
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨Nat.le_refl _, hfr, _, by simp [extractOperandAtRangeITree?], StaticLoansMono.refl _,
          .constUnit (Nat.le_refl _) ty⟩
      | _ => simp [dagPrep_evalOperandAtRange?] at h
    | n, s₀, Ω, .Copy pl, v, τ, Ω', s₁, hsglob, hfr, h => by
      rw [dagPrep_evalOperandAtRange?] at h
      cases hp : dagPrep_evalPlaceExprAtRange? krate opaqueAdts ctx.aliasFuel n s₀ Ω pl with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases p with ⟨sp, Ω_pl, s_pl⟩; rw [hp] at h; dsimp only at h
        obtain ⟨hbnd, h⟩ := dp_ite_none_some h
        have hbndT : dagPrep_checkPlaceBounds Ω_pl sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω_pl sp <;> simp_all
        cases hres : resolvePlaceRead? Ω_pl sp 16 with
        | none => rw [hres] at h; cases h
        | some t =>
          rw [hres] at h; dsimp only at h
          obtain ⟨ht, h⟩ := dp_ite_none_some h
          have htT : t.isHoleTarget = true := by cases htc : t.isHoleTarget <;> simp_all
          cases hread : t.read? Ω_pl with
          | none => rw [hread] at h; cases h
          | some v_raw =>
            cases hty : placeSymTy? krate ctx.aliasFuel pl with
            | none => rw [hread, hty] at h; cases h
            | some τ₀ =>
              rw [hread, hty] at h; dsimp only at h
              obtain ⟨hcond, h⟩ := dp_ite_some h
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
              rcases hcond with ⟨⟨⟨⟨⟨⟨htym, heqR⟩, hnl⟩, hnm⟩, hnb⟩, hcp⟩, hcan⟩
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
              rcases h with ⟨⟨v_c, ns, n'⟩, href, rfl, rfl, rfl, rfl⟩
              obtain ⟨hle_pl, hfr_pl, itp, hexp, hmp, hitp⟩ :=
                extractPlaceExprAtRangeITree?_sound ctx n s₀ Ω pl sp Ω_pl s_pl hsglob hfr hp
              have hs₁ := StaticGlobalSigValid.mono hsglob hmp
              have hval := evalSymValFn?_spec hs₁ hcan
              obtain ⟨hle_rf, _, hrf⟩ := tebRefreshCopyVal?_spec ctx v_raw.stripLoans v_c s_pl n' ns hfr_pl href
              refine ⟨Nat.le_trans hle_pl hle_rf, fun σ hle => hfr_pl σ (Nat.le_trans hle_rf hle),
                _, ?_, hmp, .copy (fun env => evalSymValFn? krate opaqueAdts ctx Ω_pl env.vals 32 v_raw.stripLoans τ₀)
                  hitp (dagPrep_checkPlaceBounds_sound hbndT) (resolvePlaceRead?_sound hres)
                  (.hole htT hread rfl htym) ⟨τ₀, hty, heqR⟩ hnl hnm hnb
                  (dagPrep_isAlwaysCopyable_sound ctx 16 τ₀ hcp) hrf (fun env a => hval env.vals a)⟩
              simp [extractOperandAtRangeITree?, hexp, hbndT, hres, htT, hread, hty, htym, heqR, hnl, hnm, hnb, hcp, hcan, href]; rfl
    | n, s₀, Ω, .Move pl, v, τ, Ω', s₁, hsglob, hfr, h => by
      rw [dagPrep_evalOperandAtRange?] at h
      cases hp : dagPrep_evalPlaceExprAtRange? krate opaqueAdts ctx.aliasFuel n s₀ Ω pl with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases p with ⟨sp, Ω_pl, s_pl⟩; rw [hp] at h; dsimp only at h
        obtain ⟨hbnd, h⟩ := dp_ite_none_some h
        have hbndT : dagPrep_checkPlaceBounds Ω_pl sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω_pl sp <;> simp_all
        cases hres : resolvePlace? Ω_pl sp 16 with
        | none => rw [hres] at h; cases h
        | some hHole =>
          rw [hres] at h; dsimp only at h
          obtain ⟨hal, h⟩ := dp_ite_none_some h
          have hal' : noAliasedBoxDerefPtr Ω_pl sp = true ∧ hHole.insideLoanShr = false := by
            cases h1 : noAliasedBoxDerefPtr Ω_pl sp <;> cases h2 : hHole.insideLoanShr <;> simp_all
          cases hread : hHole.read? Ω_pl with
          | none => rw [hread] at h; cases h
          | some v₀ =>
            cases hty : placeSymTy? krate ctx.aliasFuel pl with
            | none => rw [hread, hty] at h; cases h
            | some τ₀ =>
              rw [hread, hty] at h; dsimp only at h
              obtain ⟨hcond, h⟩ := dp_ite_some h
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
              rcases hcond with ⟨⟨⟨⟨⟨hnl, hnb⟩, hni⟩, hnbp⟩, htym⟩, hcan⟩
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
              rcases h with ⟨Ωw, hw, rfl, rfl, rfl, rfl⟩
              obtain ⟨hle_pl, hfr_pl, itp, hexp, hmp, hitp⟩ :=
                extractPlaceExprAtRangeITree?_sound ctx n s₀ Ω pl sp Ω_pl s_pl hsglob hfr hp
              have hs₁ := StaticGlobalSigValid.mono hsglob hmp
              have hval := evalSymValFn?_spec hs₁ hcan
              refine ⟨hle_pl, fun σ hle => teb_symHole_write?_symFresh_of_sub hread hw
                  (fun hm => by simp [symsInVal, collectInVal] at hm) (hfr_pl σ hle),
                _, ?_, hmp.trans (staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw)),
                .move (fun env => evalSymValFn? krate opaqueAdts ctx Ω_pl env.vals 32 v₀ τ₀)
                  hitp (dagPrep_checkPlaceBounds_sound hbndT) (resolvePlace?_sound hres)
                  hal'.1 hal'.2 hread hnl hnb hni hnbp hty htym hw (fun env a => hval env.vals a)⟩
              simp [extractOperandAtRangeITree?, hexp, hbndT, hres, hal'.1, hal'.2, hread, hty, hnl, hnb, hni, hnbp, htym, hcan, hw]; rfl
  termination_by n _ _ op => (n, sizeOf op)
end

def extractPlaceExprRangeITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (nextSym : SymId) (Ω : SymState) (pl : MiniRust.LLBC.Reg.Place) :=
  extractPlaceExprAtRangeITree? krate opaqueAdts ctx 16 nextSym Ω pl

def extractOperandRangeITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (nextSym : SymId) (Ω : SymState) (op : Operand) :=
  extractOperandAtRangeITree? krate opaqueAdts ctx 16 nextSym Ω op

def extractPlaceExprITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (pl : MiniRust.LLBC.Reg.Place) :
    Option (SymPlace × SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))) :=
  (extractPlaceExprRangeITree? krate opaqueAdts ctx Ω.freshSym Ω pl).map fun (sp, Ω', _, it) => (sp, Ω', it)

def extractOperandITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (op : Operand) :
    Option (SymVal × Σ τ : SymTy, SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ))) :=
  (extractOperandRangeITree? krate opaqueAdts ctx Ω.freshSym Ω op).map fun (v, ⟨τ, Ω', _, it⟩) => (v, ⟨τ, Ω', it⟩)

theorem extractPlaceExprRangeITree?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {Ω' : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hfr : ∀ σ, s₀ ≤ σ → Ω.SymFresh σ)
    (h : dagPrep_evalPlaceExprRange? krate opaqueAdts ctx.aliasFuel s₀ Ω pl = some (sp, Ω', s₁)) :
    s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
    ∃ it,
      extractPlaceExprRangeITree? krate opaqueAdts ctx s₀ Ω pl = some (sp, Ω', s₁, it) ∧
      StaticLoansMono Ω Ω' ∧ EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω' it := by
  obtain ⟨hle, hfr', it, hex, hm, hit⟩ :=
    extractPlaceExprAtRangeITree?_sound ctx 16 s₀ Ω pl sp Ω' s₁ hsglob hfr h
  exact ⟨hle, hfr', it, hex, hm, 16, hit⟩

theorem extractOperandRangeITree?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω : SymState} {op : Operand} {v : SymVal} {τ : SymTy} {Ω' : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hfr : ∀ σ, s₀ ≤ σ → Ω.SymFresh σ)
    (h : dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω op = some (v, τ, Ω', s₁)) :
    s₀ ≤ s₁ ∧ (∀ σ, s₁ ≤ σ → Ω'.SymFresh σ) ∧
    ∃ it,
      extractOperandRangeITree? krate opaqueAdts ctx s₀ Ω op = some (v, ⟨τ, Ω', s₁, it⟩) ∧
      StaticLoansMono Ω Ω' ∧ EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op v τ Ω' it := by
  obtain ⟨hle, hfr', it, hex, hm, hit⟩ :=
    extractOperandAtRangeITree?_sound ctx 16 s₀ Ω op v τ Ω' s₁ hsglob hfr h
  exact ⟨hle, hfr', it, hex, hm, 16, hit⟩

theorem extractPlaceExprITree?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {Ω' : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω pl = some (sp, Ω')) :
    ∃ it,
      extractPlaceExprITree? krate opaqueAdts ctx Ω pl = some (sp, Ω', it) ∧
      StaticLoansMono Ω Ω' ∧ EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω' it := by
  simp only [dagPrep_evalPlaceExpr?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨sp', Ω'', s₁⟩, h', rfl, rfl⟩
  have hfr : ∀ σ, Ω.freshSym ≤ σ → Ω.SymFresh σ := fun σ hle hcon =>
    not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le hle) ((mem_allSyms_iff_containsSym Ω σ).mpr hcon)
  obtain ⟨_, _, it, hex, hm, hit⟩ := extractPlaceExprRangeITree?_sound ctx hsglob hfr h'
  exact ⟨it, by simp [extractPlaceExprITree?, hex], hm, Ω.freshSym, s₁, Nat.le_refl _, hit⟩

theorem extractOperandITree?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {op : Operand} {v : SymVal} {τ : SymTy} {Ω' : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω op = some (v, τ, Ω')) :
    ∃ it,
      extractOperandITree? krate opaqueAdts ctx Ω op = some (v, ⟨τ, Ω', it⟩) ∧
      StaticLoansMono Ω Ω' ∧ EvalOperand krate opaqueAdts ctx sglob Ω op v τ Ω' it := by
  simp only [dagPrep_evalOperand?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨v', τ', Ω'', s₁⟩, h', rfl, rfl, rfl⟩
  have hfr : ∀ σ, Ω.freshSym ≤ σ → Ω.SymFresh σ := fun σ hle hcon =>
    not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le hle) ((mem_allSyms_iff_containsSym Ω σ).mpr hcon)
  obtain ⟨_, _, it, hex, hm, hit⟩ := extractOperandRangeITree?_sound ctx hsglob hfr h'
  exact ⟨it, by simp [extractOperandITree?, hex], hm, Ω.freshSym, s₁, Nat.le_refl _, hit⟩

end PlaceAndOperandITree

end Aeneas.Elab
