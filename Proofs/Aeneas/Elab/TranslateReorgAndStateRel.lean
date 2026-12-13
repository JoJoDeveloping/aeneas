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
open MiniRust.LLBC
open Aeneas.Std
open Aeneas.ITree
open _root_.ITree (Effect ITree ITreeF)
open _root_.MiniRust.Iris (termE)

section ReorgAndStateRelITree

def tebExtractReleaseAbsEntriesSyms? (allowNested : Bool) (releasingAid : AbsId) (Ω : SymState) :
    List AbsProjEntry → Option (List (LLBC.Loan × SymId × SymTy) × SymState)
  | [] => some ([], Ω)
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
        (tebExtractReleaseAbsEntriesSyms? allowNested releasingAid Ω₂ es).map fun (os, Ω') =>
          ((ℓ, σ, ty) :: os, Ω')
      else none
    | none => none
  | .projBorrows σ ty R :: es =>
    let match? := Ω.abs.findSome? fun A_anc =>
      (List.range A_anc.entries.length).findSome? fun idx =>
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
        | _ => none
    match match? with
    | some Ω₁ => tebExtractReleaseAbsEntriesSyms? allowNested releasingAid Ω₁ es
    | none => none
  | .symProj σ ty R false :: es =>
    let match? := Ω.abs.findSome? fun A_anc =>
      (List.range A_anc.entries.length).findSome? fun idx =>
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
        | _ => none
    match match? with
    | some Ω₁ => tebExtractReleaseAbsEntriesSyms? allowNested releasingAid Ω₁ es
    | none => none
  | .loanMut _ _ :: _ | .loanShr _ _ :: _ | .projLoans _ _ _ :: _ | .symProj _ _ _ true :: _ => none

private theorem tebExtractReleaseAbsEntriesSyms?_sound {allowNested : Bool} {releasingAid : AbsId}
    {Ω Ω' : SymState} {es : List AbsProjEntry}
    (h : releaseAbsEntries? allowNested releasingAid Ω es = some Ω') :
    ∃ outSyms,
      tebExtractReleaseAbsEntriesSyms? allowNested releasingAid Ω es = some (outSyms, Ω') ∧
      ReleaseAbsEntriesSyms allowNested releasingAid Ω es outSyms Ω' := by
  induction es generalizing Ω Ω' with
  | nil =>
    simp only [releaseAbsEntries?, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, .nil Ω⟩
  | cons e es ih =>
    cases e with
    | borrowShr ℓ ty =>
      obtain ⟨os, hex, hos⟩ := ih h
      exact ⟨os, hex, .borrowShr Ω.freshAnon_isFresh hos⟩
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
        obtain ⟨os, hex, hos⟩ := ih h
        refine ⟨(ℓ, Ω.freshSym, ty) :: os, ?_,
          .borrowMut hty ⟨hnl, hnb⟩ hflat Ω.freshAnon_isFresh Ω.freshSym_isFresh hcover hos⟩
        simp only [tebExtractReleaseAbsEntriesSyms?, hty, hnl, hnb, Bool.not_false, Bool.true_and,
          hex, Option.map_some]
        split at hex <;> simp_all
    | projBorrows σ ty R =>
      simp only [releaseAbsEntries?] at h
      split at h <;> try contradiction
      rename_i Ω₁ hm
      obtain ⟨A_anc, _, hA⟩ := dagPrep_findSome?_mem hm
      obtain ⟨idx, _, hidx⟩ := dagPrep_findSome?_mem hA
      split at hidx <;> try contradiction
      rename_i σ' ty' R' _
      split at hidx <;> try contradiction
      rename_i hmatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨rfl, hmask⟩
      split at hidx <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.some.injEq] at hcond hidx
      rcases hcond with ⟨⟨⟨⟨hanc, huniq⟩, hentries⟩, hslot⟩, hall⟩
      subst hidx
      have huniqSlot : ∀ e ∈ A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1),
          ¬ (e.kind = .projLoans ∧ e.symId? = some σ' ∧ e.regions = R') := by
        intro e he ⟨hk, hs, hr⟩; have he' := List.all_eq_true.mp hslot e he; simp [hk, hs, hr] at he'
      have huniqLender : ∀ B ∈ Ω.abs, B.id ≠ A_anc.id → ∀ e ∈ B.entries,
          ¬ (e.kind = .projLoans ∧ e.symId? = some σ' ∧ e.regions = R') := by
        intro B hB hne e he ⟨hk, hs, hr⟩
        have hB' := List.all_eq_true.mp hall B hB
        simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at hB'
        have he' := List.all_eq_true.mp hB' e he; simp [hk, hs, hr] at he'
      obtain ⟨os, hex, hos⟩ := ih h
      refine ⟨os, ?_, .projBorrows hanc huniq hentries huniqSlot huniqLender hmask hos⟩
      have hfind : (Ω.abs.findSome? fun A_anc =>
          (List.range A_anc.entries.length).findSome? fun idx =>
            match (A_anc.entries[idx]? : Option AbsProjEntry) with
            | some (.projLoans σ'_1 ty' R') =>
              if σ'_1 == σ' && projMaskMatch ty R ty' R' then
                let pre := A_anc.entries.take idx
                let suf := A_anc.entries.drop (idx + 1)
                if Ω.findAbs? A_anc.id == some A_anc &&
                   decide (Ω.UniqueAbsAt A_anc.id) &&
                   A_anc.entries == pre ++ [.projLoans σ' ty' R'] ++ suf &&
                   (pre ++ suf).all (fun e => !(e.kind == .projLoans && e.symId? == some σ' && e.regions == R')) &&
                   Ω.abs.all (fun B => B.id == A_anc.id ||
                     B.entries.all (fun e => !(e.kind == .projLoans && e.symId? == some σ' && e.regions == R'))) then
                  some (Ω.updateAbsEntries A_anc.id (pre ++ suf))
                else none
              else none
            | _ => none) =
          some (Ω.updateAbsEntries A_anc.id (A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1))) := by
        exact hm
      rw [tebExtractReleaseAbsEntriesSyms?.eq_def]; dsimp only
      rw [hfind]; exact hex
    | symProj σ ty R isLoan =>
      cases isLoan with
      | true => simp [releaseAbsEntries?] at h
      | false =>
        simp only [releaseAbsEntries?] at h
        split at h <;> try contradiction
        rename_i Ω₁ hm
        obtain ⟨A_anc, _, hA⟩ := dagPrep_findSome?_mem hm
        obtain ⟨idx, _, hidx⟩ := dagPrep_findSome?_mem hA
        split at hidx <;> try contradiction
        rename_i σ' ty' R' _
        split at hidx <;> try contradiction
        rename_i hmatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        rcases hmatch with ⟨rfl, hmask⟩
        split at hidx <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.some.injEq] at hcond hidx
        rcases hcond with ⟨⟨⟨⟨hanc, huniq⟩, hentries⟩, hslot⟩, hall⟩
        subst hidx
        have huniqSlot : ∀ e ∈ A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1),
            ¬ (e.kind = .symProj ∧ e.symId? = some σ' ∧ e.regions = R' ∧ e.isActiveLoan = true) := by
          intro e he ⟨hk, hs, hr, ha⟩; have he' := List.all_eq_true.mp hslot e he; simp [hk, hs, hr, ha] at he'
        have huniqLender : ∀ B ∈ Ω.abs, B.id ≠ A_anc.id → ∀ e ∈ B.entries,
            ¬ (e.kind = .symProj ∧ e.symId? = some σ' ∧ e.regions = R' ∧ e.isActiveLoan = true) := by
          intro B hB hne e he ⟨hk, hs, hr, ha⟩
          have hB' := List.all_eq_true.mp hall B hB
          simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at hB'
          have he' := List.all_eq_true.mp hB' e he; simp [hk, hs, hr, ha] at he'
        obtain ⟨os, hex, hos⟩ := ih h
        refine ⟨os, ?_, .symProjBorrow hanc huniq hentries huniqSlot huniqLender hmask hos⟩
        have hfind : (Ω.abs.findSome? fun A_anc =>
            (List.range A_anc.entries.length).findSome? fun idx =>
              match (A_anc.entries[idx]? : Option AbsProjEntry) with
              | some (.symProj σ'_1 ty' R' true) =>
                if σ'_1 == σ' && projMaskMatch ty R ty' R' then
                  let pre := A_anc.entries.take idx
                  let suf := A_anc.entries.drop (idx + 1)
                  if Ω.findAbs? A_anc.id == some A_anc &&
                     decide (Ω.UniqueAbsAt A_anc.id) &&
                     A_anc.entries == pre ++ [.symProj σ' ty' R' true] ++ suf &&
                     (pre ++ suf).all (fun e => !(e.kind == .symProj && e.symId? == some σ' && e.regions == R' && e.isActiveLoan)) &&
                     Ω.abs.all (fun B => B.id == A_anc.id ||
                       B.entries.all (fun e => !(e.kind == .symProj && e.symId? == some σ' && e.regions == R' && e.isActiveLoan))) then
                    some (Ω.updateAbsEntries A_anc.id (pre ++ suf))
                  else none
                else none
              | _ => none) =
            some (Ω.updateAbsEntries A_anc.id (A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1))) := by
          exact hm
        rw [tebExtractReleaseAbsEntriesSyms?.eq_def]; dsimp only
        rw [hfind]; exact hex
    | loanMut _ _ | loanShr _ _ | projLoans _ _ _ => simp [releaseAbsEntries?] at h

/-- Extract the Layer-1 `SymExecEnv` transformer `xf` for a single `ReorgStep`. -/
def extractReorgStepITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (step : ReorgStep) :
    Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))) :=
  if !dagPrep_reorgStepWithEnvOk krate opaqueAdts ctx.aliasFuel Ω step then none
  else match step with
  | .endMutLoan h_loan h_bor =>
    match reorgEndMutLoan? Ω h_loan h_bor with
    | none => none
    | some Ω' =>
      match h_loan with
      | .symHole _ => some (Ω', fun env => pure env)
      | .absHole _ _ _ =>
        match h_loan.read? Ω, h_bor.read? Ω with
        | some (.loanMut ℓ ty), some (.borrowMut _ v_in) =>
          let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v_in ty
          some (Ω', fun env => match valOf env with
            | some a => pure (env.insertSlot (.loan ℓ) ty a)
            | none => Aeneas.ITree.ub "missing endMutLoan value")
        | _, _ => none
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
          let env₁ := env.insertVal σ_in innerTy (cast (ctx.carrier_ref ρ innerTy .Mut) a_ref)
          pure (env₁.insertBack aid fun m =>
            match m.getTyped? (.loan ℓ) innerTy with
            | some a => pure (m.insert (.proj σ ρ) innerTy a)
            | none => pure m)
        | none => Aeneas.ITree.ub "missing symB mut ref")
    | _, _ => none
  | .expandSymRefShr t =>
    match reorgExpandSymRefShr? Ω t, t.read? Ω with
    | some Ω', some (.symB σ (.ref ρ innerTy .Shared)) =>
      let σ_in := Ω.freshSym
      some (Ω', fun env => match env.vals σ (.ref ρ innerTy .Shared) with
        | some a_ref => pure (env.insertVal σ_in innerTy (cast (ctx.carrier_ref ρ innerTy .Shared) a_ref))
        | none => Aeneas.ITree.ub "missing symB shr ref")
    | _, _ => none
  | .splitPendingMutBorrow h_loan h_bor pipeId R_reg =>
    match reorgSplitPendingMutBorrow? Ω h_loan h_bor pipeId R_reg, h_loan.read? Ω, h_bor.read? Ω with
    | some Ω', some (.loanMut ℓ ty_in), some (.borrowMut _ v_inner) =>
      let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v_inner ty_in
      some (Ω', fun env => match valOf env with
        | none => Aeneas.ITree.ub "missing splitPendingMutBorrow value"
        | some a =>
          let env₁ := env.insertSlot (.loan ℓ) ty_in a
          let oldPipe := env₁.backs pipeId
          pure (env₁.insertBack pipeId fun m => do
            let m₁ ← oldPipe m
            pure (splitPendingRelay ctx ℓ R_reg v_inner ty_in m₁)))
    | _, _, _ => none
  | .splitPendingMutBorrowMulti h_loan h_bor targets =>
    match reorgSplitPendingMutBorrowMulti? Ω h_loan h_bor targets, h_loan, h_loan.read? Ω, h_bor.read? Ω with
    | some Ω', .absHole outerId _ .hole, some (.loanMut ℓ ty_in), some (.borrowMut _ v_inner) =>
      let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v_inner ty_in
      some (Ω', fun env => match valOf env with
        | none => Aeneas.ITree.ub "missing splitPendingMutBorrowMulti value"
        | some a =>
          let env₁ := env.insertSlot (.loan ℓ) ty_in a
          let env₂ := targets.foldl (fun envAcc t =>
            let oldPipe := envAcc.backs t.pipeId
            envAcc.insertBack t.pipeId fun m => do
              let m₁ ← oldPipe m
              pure (splitPendingRelay ctx ℓ t.R_reg v_inner ty_in m₁)) env₁
          let splitRegs := targets.flatMap SplitPendingTarget.R_reg
          let unsplitRegs := ty_in.allRegions.eraseDups.filter (fun r => r != .erased && !splitRegs.contains r)
          if unsplitRegs.isEmpty then pure env₂
          else
            let oldOuter := env₂.backs outerId
            pure (env₂.insertBack outerId fun m => do
              let m₁ ← oldOuter m
              pure (splitPendingRelay ctx ℓ unsplitRegs v_inner ty_in m₁)))
    | _, _, _, _ => none
  | .endAbsFlat aid =>
    match Ω.findAbs? aid with
    | some A =>
      if decide (Ω.UniqueAbsAt aid) && A.canEndNow && Ω.abs.all (fun C => !C.parents.contains aid) then
        (tebExtractReleaseAbsEntriesSyms? false aid (Ω.removeAbs aid) A.entries).map fun (outSyms, Ω') =>
          (Ω', execEndAbsBack ctx aid outSyms)
      else none
    | none => none
  | .endAbsDag aid =>
    match Ω.findAbs? aid with
    | some A =>
      if decide (Ω.UniqueAbsAt aid) && A.canEndNow then
        (tebExtractReleaseAbsEntriesSyms? true aid (Ω.removeAbs aid) A.entries).map fun (outSyms, Ω_mid) =>
          (Ω_mid.removeParentAll aid,
           execEndAbsBack ctx aid outSyms ((Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id))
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
      simp [extractReorgStepITree?, hex0, hre]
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
    rename_i ℓ v ℓ' ty hloan hbor
    split at h <;> try contradiction
    rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨rfl, hvalid⟩
    split at h <;> try contradiction
    rename_i Ω₁ hc₁; split at h <;> try contradiction
    rename_i Ω₂ hc₂; split at h <;> try contradiction
    rename_i hfr; simp only [Bool.not_eq_true'] at hfr
    split at h <;> try contradiction
    refine ⟨_, ?_, hmono, .activateResBor hloan hbor hnSl hnBb hvalid hc₁ hc₂
      (SymState.loanFresh_of_hasLoan_false hfr) ‹_› h⟩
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
    refine ⟨_, ?_, hmono, .expandSymTuple hlook (dagPrep_uniqAbsTarget_of_bool hok)
      (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2) hnoBor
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
    have halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple elemTys).containsRegion ρ = true) := by
      intro A hA e he hs ha
      have he' := List.all_eq_true.mp (List.all_eq_true.mp halignB A hA) e he
      simp only [hs, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at he'
      cases e with
      | projLoans σ' ty R =>
        cases ty with
        | tuple ts' => exact ⟨⟨ts', rfl, rfl⟩, fun ρ hρ => List.all_eq_true.mp he' ρ hρ⟩
        | _ => cases he'
      | _ => cases he'
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hupd, rfl⟩
    refine ⟨_, ?_, hmono, .expandSymBTuple hlook (dagPrep_uniqAbsTarget_of_bool hok)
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
    cases var? with
    | none =>
      refine ⟨_, ?_, hmono, .expandSymStruct hlook (dagPrep_uniqAbsTarget_of_bool hok)
        (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2) hadt hnoBor
        (SymState.freshSymsList_length _ _) (SymState.freshSymsList_nodup _ _)
        (SymState.freshSymsList_isFresh _ _) h⟩
      simp [extractReorgStepITree?, hex0, hre, hlook, hadt]; rfl
    | some p =>
      refine ⟨_, ?_, hmono, .expandSymStruct hlook (dagPrep_uniqAbsTarget_of_bool hok)
        (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2) hadt hnoBor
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
    have hsub : ∀ tᵢ ∈ fieldTys, ∀ ρ ∈ tᵢ.allRegions,
        ρ = .erased ∨ (SymTy.adt id rs ts cs trs).containsRegion ρ = true := fun tᵢ htᵢ ρ hρ => by
      simpa [Bool.or_eq_true, beq_iff_eq] using List.all_eq_true.mp (List.all_eq_true.mp hcond.1 tᵢ htᵢ) ρ hρ
    have halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ id' rs' ts' cs' trs', e.ty? = some (.adt id' rs' ts' cs' trs') ∧ e.kind = .projLoans) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple fieldTys).containsRegion ρ = true) := by
      intro A hA e he hs ha
      have he' := List.all_eq_true.mp (List.all_eq_true.mp hcond.2 A hA) e he
      simp only [hs, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at he'
      cases e with
      | projLoans σ' ty R =>
        cases ty with
        | adt id' rs' ts' cs' trs' =>
          exact ⟨⟨id', rs', ts', cs', trs', rfl, rfl⟩, fun ρ hρ => List.all_eq_true.mp he' ρ hρ⟩
        | _ => cases he'
      | _ => cases he'
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hupd, rfl⟩
    cases var? with
    | none =>
      refine ⟨_, ?_, hmono, .expandSymBStruct hlook (dagPrep_uniqAbsTarget_of_bool hok)
        (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2) hadt
        (SymState.freshSymsList_length _ _) (SymState.freshSymsList_nodup _ _)
        (SymState.freshSymsList_isFresh _ _) hsub halign hupd⟩
      simp [extractReorgStepITree?, hex0, hre, hlook, hadt, hupd]; rfl
    | some p =>
      refine ⟨_, ?_, hmono, .expandSymBStruct hlook (dagPrep_uniqAbsTarget_of_bool hok)
        (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2) hadt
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
    refine ⟨_, ?_, hmono, .expandSymBox hlook (dagPrep_uniqAbsTarget_of_bool hok)
      (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2) hnoBor Ω.freshSym_isFresh h⟩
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
    have halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans) ∧
        (∀ ρ ∈ e.regions, innerTy.containsRegion ρ = true) := by
      intro A hA e he hs ha
      have he' := List.all_eq_true.mp (List.all_eq_true.mp halignB A hA) e he
      simp only [hs, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at he'
      cases e with
      | projLoans σ' ty R =>
        cases ty with
        | box bt => exact ⟨⟨bt, rfl, rfl⟩, fun ρ hρ => List.all_eq_true.mp he' ρ hρ⟩
        | _ => cases he'
      | _ => cases he'
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hupd, rfl⟩
    refine ⟨_, ?_, hmono, .expandSymBBox hlook (dagPrep_uniqAbsTarget_of_bool hok)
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
    have hinnerRegs : ∀ r ∈ innerTy.allRegions, r = .erased ∨ r = ρ := fun r hr => by
      simpa [Bool.or_eq_true, beq_iff_eq] using List.all_eq_true.mp hcond.2 r hr
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hupd, rfl⟩
    refine ⟨_, ?_, hmono, .expandSymRefMut hlook (Bool.eq_false_iff.mpr hns) hcond.1.1 hcond.1.2 hinnerRegs
      Ω.freshLoan_isFresh Ω.freshSym_isFresh Ω.freshAbsId_isFresh hupd⟩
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
        ∀ ρ' ∈ e.regions, ρ' = ρ ∨ innerTy.containsRegion ρ' = true := fun A hA e he hs ha ρ' hρ' => by
      have he' := List.all_eq_true.mp (List.all_eq_true.mp hcond.2 A hA) e he
      simp only [hs, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at he'
      simpa [Bool.or_eq_true, beq_iff_eq] using List.all_eq_true.mp he' ρ' hρ'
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
        have hval := evalSymValFn?_spec hsglob hok
        dsimp only at h
        split at h <;> try contradiction
        rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne', rfl⟩, huO⟩, hnb⟩, hns⟩, hbt⟩, hfm⟩, hv⟩, hok'⟩, hnd⟩, hner⟩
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
          hne' hl huO hb ⟨hnb, hns⟩ ⟨hbt, hfm⟩ hv hok' ⟨hnd, hner'⟩ hu₁
          (SymState.not_containsBorrowMut_of_hasBorrowMut_false hnbm') hu₂ hAp hc₂.1 hc₂.2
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
        rcases hok with ⟨hdisjOk, hcan, hpipesOk⟩
        have hval := evalSymValFn?_spec hsglob hcan
        dsimp only at h
        split at h <;> try contradiction
        rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hc
        rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hnd⟩, _⟩, htreg⟩, rfl⟩, huO⟩, hnb⟩, hns⟩, hbt⟩, hnm⟩, hv⟩, hok'⟩, hnoov⟩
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
          hv hok' hnoov hu₁ (SymState.not_containsBorrowMut_of_hasBorrowMut_false hnbm') hu₂ hps.2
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
    obtain ⟨outSyms, hex, hsyms⟩ := tebExtractReleaseAbsEntriesSyms?_sound h
    refine ⟨_, ?_, hmono, .endAbsFlat hA hc.1.1 hc.1.2 hnw hsyms⟩
    simp only [extractReorgStepITree?, hex0, Bool.false_eq_true, ↓reduceIte, hA, hc.1.1, hc.1.2,
      hc.2, decide_true, Bool.and_self, hex, Option.map_some]
  | endAbsDag aid =>
    dsimp only [applyReorgStep?, reorgEndAbsDag?] at h
    split at h <;> try contradiction
    rename_i A hA; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω_mid, hrel, rfl⟩
    obtain ⟨outSyms, hex, hsyms⟩ := tebExtractReleaseAbsEntriesSyms?_sound hrel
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
    Nat → SymVal → List RegionAbs →
    Option (List RegionAbs × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)))
  | 0, _, _ => none
  | fuel' + 1, v, As =>
    match v with
    | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _
    | .bot _ | .sym _ _ | .ignored _ | .borrowFake _ => some (As, fun env => pure env)
    | .borrowRes _ _ => none
    | .borrowShr _ _ | .loanShr _ _ | .loanMut _ _ =>
      match As with
      | _ :: rest => some (rest, fun env => pure env)
      | [] => none
    | .symB σ ty =>
      match As with
      | A :: rest =>
        some (rest, fun env => match env.vals σ ty with
          | none => Aeneas.ITree.ub "missing ToAbs symB value"
          | some a =>
            pure (env.insertBack A.id fun m =>
              pure (ty.projRegions.foldl (fun acc r =>
                match ty.giveBackSlotTy? [r] with
                | some ty_r =>
                  if (acc (.proj σ r)).isSome then acc
                  else match extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with
                    | some a_r => acc.insert (.proj σ r) ty_r a_r
                    | none => acc
                | none => acc) m)))
      | [] => none
    | .box inner => extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' inner As
    | .borrowMut ℓ inner =>
      match As with
      | A :: rest =>
        match A.entries with
        | .borrowMut _ (.ignored ty) :: subEntries =>
          if inner.hasNoLoansOrBorrows then
            if dagPrep_canEvalFn krate opaqueAdts Ω ctx.aliasFuel 32 inner ty then
              let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 inner ty
              some (rest, fun env => match valOf env with
                | some a => pure (env.insertBack A.id (fun m => pure (m.insert (.loan ℓ) ty a)))
                | none => Aeneas.ITree.ub "missing ToAbs mutBorrow value")
            else none
          else match inner with
          | .loanMut ℓ_in ty' =>
            if ty' == ty then
              some (rest, fun env => pure (env.insertBack A.id fun m =>
                let m₁ := forwardLoanInner ctx ℓ ℓ_in ty m
                match m₁.getTyped? (.loan ℓ_in) ty with
                | some a => pure (m₁.insert (.loan ℓ) ty a)
                | none => pure m₁))
            else none
          | .borrowMut ℓ_in inner' =>
            let As_in : List RegionAbs := [{ id := A.id + 1, regions := A.regions, entries := subEntries }]
            match extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' (.borrowMut ℓ_in inner') As_in with
            | some ([], xf_in) =>
              some (rest, fun env => do
                let env₁ ← xf_in env
                let f_in := As_in.foldl (fun acc A_i => fun m => do let m₁ ← acc m; env₁.backs A_i.id m₁) (fun m => pure m)
                let env₂ := As_in.foldl (fun e A_i => e.removeBack A_i.id) env₁
                pure (env₂.insertBack A.id fun m => do
                  let m₀ := forwardLoanInner ctx ℓ ℓ_in ty m
                  let m' ← f_in m₀
                  match m'.getTyped? (.loan ℓ_in) ty with
                  | some a => pure (m'.insert (.loan ℓ) ty a)
                  | none => pure m'))
            | _ => none
          | _ => none
        | _ => none
      | [] => none
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
      extractToAbsBackSyncListAux? krate opaqueAdts ctx Ω fuel' fs As
where
  extractToAbsBackSyncListAux? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (fuel' : Nat) :
      List SymVal → List RegionAbs →
      Option (List RegionAbs × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)))
    | [], As => some (As, fun env => pure env)
    | f :: fs, As =>
      match extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' f As with
      | none => none
      | some (As₁, xf₁) =>
        (extractToAbsBackSyncListAux? krate opaqueAdts ctx Ω fuel' fs As₁).map fun (As₂, xf₂) =>
          (As₂, fun env => xf₁ env >>= xf₂)

private theorem extractToAbsBackSyncAux?_plain {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {Ω : SymState} :
    ∀ (fuel : Nat) (v : SymVal) (As rest : List RegionAbs)
      {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)},
      v.hasNoLoansOrBorrows = true →
      extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel v As = some (rest, xf) →
      rest = As ∧ xf = (fun env => pure env)
  | 0, _, _, _, _, _, h => by simp [extractToAbsBackSyncAux?] at h
  | fuel' + 1, v, As, rest, xf, hp, h => by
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
      induction fs generalizing As rest xf with
      | nil =>
        simp only [extractToAbsBackSyncAux?.extractToAbsBackSyncListAux?, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.1.symm, h.2.symm⟩
      | cons f fs' ihL =>
        dsimp only [extractToAbsBackSyncAux?.extractToAbsBackSyncListAux?] at h
        cases hm : extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' f As with
        | none => rw [hm] at h; cases h
        | some p1 =>
          rcases p1 with ⟨As₁, xf₁⟩
          rw [hm] at h
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          rcases h with ⟨⟨As₂, xf₂⟩, htl, rfl, rfl⟩
          obtain ⟨hAs, hxf1⟩ := extractToAbsBackSyncAux?_plain ctx fuel' f As As₁ (hp' f (.head _)) hm
          rw [hAs] at htl
          obtain ⟨hAs2, hxf2⟩ := ihL As As₂ xf₂ htl (fun g hg => hp' g (.tail _ hg))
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
    ∀ (fuel : Nat) (v : SymVal) (As₂ : List RegionAbs) (es₂ rest : List (List AbsProjEntry)),
      v.hasNoLoansOrBorrows = true →
      dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel v es₂ = some rest →
      rest = es₂ ∧ extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel v As₂ = some (As₂, fun env => pure env)
  | 0, _, _, _, _, _, h => by simp [dagPrep_toAbsBackSyncRem?] at h
  | fuel' + 1, v, As₂, es₂, rest, hp, h => by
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
      exact extractToAbsBackSyncAux?_of_plain_rem ctx fuel' inner As₂ es₂ rest hp' h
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
      induction fs generalizing es₂ rest As₂ with
      | nil =>
        simp only [List.foldlM_nil, pure, Option.some.injEq] at h
        exact ⟨h.symm, rfl⟩
      | cons f fs' ihL =>
        rw [List.foldlM_cons] at h; dsimp only [bind, Option.bind] at h
        cases hm : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel' f es₂ with
        | none => rw [hm] at h; cases h
        | some mid =>
          rw [hm] at h
          obtain ⟨hmid, hex1⟩ := extractToAbsBackSyncAux?_of_plain_rem ctx fuel' f As₂ es₂ mid (hp' f (.head _)) hm
          rw [hmid] at h
          obtain ⟨rfl, hex2⟩ := ihL As₂ es₂ rest h (fun g hg => hp' g (.tail _ hg))
          refine ⟨rfl, ?_⟩
          simp [extractToAbsBackSyncAux?.extractToAbsBackSyncListAux?, hex1, hex2]

private theorem extractToAbsBackSyncAux?_sound_shape {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob) :
    ∀ (fuel : Nat) (v : SymVal) (As₁ As₂ : List RegionAbs) (es₂ rest : List (List AbsProjEntry)),
      TebAbsTreeShape krate opaqueAdts v As₁ →
      dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel v
        (As₁.map RegionAbs.entries ++ es₂) = some rest →
      rest = es₂ ∧ ∃ xf,
        extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel v (As₁ ++ As₂) = some (As₂, xf) ∧
        ToAbsBackSync krate opaqueAdts ctx sglob Ω v As₁ xf
  | 0, _, _, _, _, _, _, hok => by simp [dagPrep_toAbsBackSyncRem?] at hok
  | fuel' + 1, v, As₁, As₂, es₂, rest, hsh, hok => by
    cases hsh with
    | empty hp =>
      simp only [List.map_nil, List.nil_append] at hok ⊢
      obtain ⟨rfl, hex⟩ := extractToAbsBackSyncAux?_of_plain_rem ctx (fuel' + 1) v As₂ es₂ rest hp hok
      exact ⟨rfl, _, hex, .empty hp⟩
    | borrowFake ty =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_nil, List.nil_append, Option.some.injEq] at hok
      exact ⟨hok.symm, _, rfl, .borrowFake ty⟩
    | box hinner =>
      dsimp only [dagPrep_toAbsBackSyncRem?, extractToAbsBackSyncAux?] at hok ⊢
      obtain ⟨rfl, xf, hex, hsync⟩ := extractToAbsBackSyncAux?_sound_shape ctx hsglob fuel' _ As₁ As₂ es₂ rest hinner hok
      exact ⟨rfl, xf, hex, .box hsync⟩
    | container hfs hl =>
      have aux : ∀ (fs : List SymVal) (AsL AsR : List RegionAbs)
          (es₂' rest' : List (List AbsProjEntry)),
          TebAbsListShape krate opaqueAdts fs AsL →
          fs.foldlM (fun acc f => dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel' f acc)
            (AsL.map RegionAbs.entries ++ es₂') = some rest' →
          rest' = es₂' ∧ ∃ xf,
            extractToAbsBackSyncAux?.extractToAbsBackSyncListAux? krate opaqueAdts ctx Ω fuel' fs (AsL ++ AsR) =
              some (AsR, xf) ∧
            ToAbsListBackSync krate opaqueAdts ctx sglob Ω fs AsL xf := by
        intro fs
        induction fs with
        | nil =>
          intro AsL AsR es₂' rest' hls hfl
          cases hls
          simp only [List.foldlM_nil, pure, List.map_nil, List.nil_append, Option.some.injEq] at hfl
          exact ⟨hfl.symm, _, rfl, .nil⟩
        | cons f fs' ih_fs =>
          intro AsL AsR es₂' rest' hls hfl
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
                (Atl.map RegionAbs.entries ++ es₂') mid hd hm
              rw [hmid] at hfl
              obtain ⟨rfl, xf₂, hex₂, hs₂⟩ := ih_fs Atl AsR es₂' rest' tl hfl
              refine ⟨rfl, _, ?_, .cons hs₁ hs₂⟩
              simp [extractToAbsBackSyncAux?.extractToAbsBackSyncListAux?, List.append_assoc, hex₁, hex₂]
      rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · obtain ⟨rfl, xf, hex, hlist⟩ := aux _ _ As₂ es₂ rest hl (by simpa [dagPrep_toAbsBackSyncRem?] using hok)
        exact ⟨rfl, xf, hex, .container (.inl rfl) hlist⟩
      · obtain ⟨rfl, xf, hex, hlist⟩ := aux _ _ As₂ es₂ rest hl (by simpa [dagPrep_toAbsBackSyncRem?] using hok)
        exact ⟨rfl, xf, hex, .container (.inr (.inl ⟨_, _, _, rfl⟩)) hlist⟩
      · obtain ⟨rfl, xf, hex, hlist⟩ := aux _ _ As₂ es₂ rest hl (by simpa [dagPrep_toAbsBackSyncRem?] using hok)
        exact ⟨rfl, xf, hex, .container (.inr (.inr (.inl ⟨_, rfl⟩))) hlist⟩
      · obtain ⟨rfl, xf, hex, hlist⟩ := aux _ _ As₂ es₂ rest hl (by simpa [dagPrep_toAbsBackSyncRem?] using hok)
        exact ⟨rfl, xf, hex, .container (.inr (.inr (.inr ⟨_, rfl⟩))) hlist⟩
    | sharedBorrow aid regs ℓ ty =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        Option.some.injEq] at hok
      exact ⟨hok.symm, _, rfl, .sharedBorrow aid regs ℓ ty⟩
    | sharedLoan aid regs ℓ snap =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        Option.some.injEq] at hok
      exact ⟨hok.symm, _, rfl, .sharedLoan aid regs ℓ snap⟩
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
        rename_i hcan
        simp only [Option.some.injEq] at hok; subst hok
        have hnil := tebShape_nil_of_hasNoLB hpl hinner
        subst hnil
        have hval := evalSymValFn?_spec hsglob hcan
        refine ⟨rfl, _, ?_, .mutBorrowPlain aid regs ℓ inner ty
          (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 inner ty)
          hpl (fun env a => hval env.vals a)⟩
        simp [extractToAbsBackSyncAux?, hpl, hcan]; rfl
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
          cases hrec' : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel'
              (.borrowMut ℓ_in inner') [As_sub.flatMap RegionAbs.entries] with
          | none => simp [hrec'] at hok
          | some recOut =>
            cases recOut with
            | cons _ _ => simp [hrec'] at hok
            | nil =>
              rw [hrec'] at hok; simp only [Option.some.injEq] at hok; subst hok
              obtain ⟨_, _, ty_in, As_sub₂, hAsSub, hinner₂⟩ := tebShape_mutBorrow_inner_eq hinner
              let As_in : List RegionAbs :=
                [{ id := aid + 1, regions := regs,
                   entries := .borrowMut ℓ_in (.ignored ty_in) :: As_sub₂.flatMap RegionAbs.entries }]
              have hrem_in : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel'
                  (.borrowMut ℓ_in inner') (As_in.map RegionAbs.entries ++ []) = some [] := by
                simpa [As_in, hAsSub] using hrec'
              obtain ⟨_, xf_in, hex_in, hsync_in⟩ := extractToAbsBackSyncAux?_sound_shape ctx hsglob fuel'
                (.borrowMut ℓ_in inner') As_in [] [] [] (.mutBorrow (aid + 1) regs ty_in hinner₂) hrem_in
              simp only [List.append_nil] at hex_in
              have hflat : As_sub.flatMap RegionAbs.entries = As_in.flatMap RegionAbs.entries := by
                simp [hAsSub, As_in]
              have hsub_eq : As_sub.flatMap RegionAbs.entries =
                  .borrowMut ℓ_in (.ignored ty_in) :: As_sub₂.flatMap RegionAbs.entries := by
                rw [hAsSub]; simp
              exact ⟨rfl, _, by
                simp only [extractToAbsBackSyncAux?, hplF, Bool.false_eq_true, ↓reduceIte, List.cons_append,
                  List.nil_append, hsub_eq]
                change (match extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' (.borrowMut ℓ_in inner') As_in with
                  | some ([], xf_in) => some (As₂, _) | _ => none) = some (As₂, _)
                rw [hex_in],
                by rw [hflat]; exact ToAbsBackSync.mutBorrowNested aid regs ℓ ℓ_in ty inner' As_in (by simp [As_in]) xf_in hsync_in⟩
        | _ => simp at hok

private theorem extractToAbsBackSyncAux?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob)
    {fuel : Nat} {v : SymVal} {As₁ As₂ : List RegionAbs} {es₂ rest : List (List AbsProjEntry)}
    (hto : ToAbs krate opaqueAdts v As₁)
    (hok : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel v
      (As₁.map RegionAbs.entries ++ es₂) = some rest) :
    ∃ xf,
      extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel v (As₁ ++ As₂) = some (As₂, xf) ∧
      ToAbsBackSync krate opaqueAdts ctx sglob Ω v As₁ xf :=
  (extractToAbsBackSyncAux?_sound_shape ctx hsglob fuel v As₁ As₂ es₂ rest (tebToAbs_to_shape hto) hok).2

/-- Extract the Layer-1 `SymExecEnv` transformer `xf` for a single `StateRelStep`. -/
noncomputable def extractStateRelStepITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (step : StateRelStep) :
    Option (SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))) :=
  if !dagPrep_stateRelStepWithEnvOk krate opaqueAdts ctx.aliasFuel Ω step then none
  else match applyStateRelStep? krate opaqueAdts Ω step with
  | none => none
  | some Ω' =>
    match step with
    | .weakenToBot _ _ | .moveToAnon _ _ _ | .eraseAnon _ | .eraseAllAnons
    | .freshSharedLoan _ _ | .freshSharedBorrow _ _ _ _
    | .splitProjTuple _ _ | .splitProjRegions _ _ _ _
    | .absEndSharedLoanDrop _ _ | .absEndDupSharedBorrow _ _
    | .absPerm _ _ | .clearAbs _ | .pushEmptyAbs _ _ =>
      some (Ω', fun env => pure env)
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
      match dagPrep_findSymBTy? Ω σ_old with
      | some ty =>
        some (Ω', fun env => match env.vals σ_old ty with
          | some a => pure ((env.insertVal σ_new ty a).renameSymBKey σ_new σ_old)
          | none => Aeneas.ITree.ub "missing substSymB value")
      | none => none
    | .substLoan ℓ_new ℓ_old =>
      some (Ω', fun env => pure (env.renameLoanKey ℓ_new ℓ_old))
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
    | .freshMutLoanAbs _ _ aid _ _ =>
      some (Ω', fun env => pure (env.insertBack aid (fun m => pure m)))
    | .reborrowMutBorAbs h ℓ_new aid _ ty? =>
      match h.read? Ω with
      | some (.borrowMut ℓ₀ v) =>
        match ty?.orElse (fun _ => v.ty?) with
        | some ty =>
          some (Ω', fun env => pure (env.insertBack aid fun m =>
            let m₁ := forwardLoanInner ctx ℓ₀ ℓ_new ty m
            match m₁.getTyped? (.loan ℓ_new) ty with
            | some a => pure (m₁.insert (.loan ℓ₀) ty a)
            | none => pure m₁))
        | none => none
      | _ => none
    | .reborrowMutLoanAbs h ℓ_new aid _ =>
      match h.read? Ω with
      | some (.loanMut ℓ₀ ty) =>
        some (Ω', fun env => pure (env.insertBack aid fun m =>
          let m₁ := forwardLoanInner ctx ℓ_new ℓ₀ ty m
          match m₁.getTyped? (.loan ℓ₀) ty with
          | some a => pure (m₁.insert (.loan ℓ_new) ty a)
          | none => pure m₁))
      | _ => none
    | .mergeAbs aid₁ aid₂ newAid | .mergeParentChild aid₁ aid₂ newAid =>
      some (Ω', fun env => pure (env.composeBacks aid₁ aid₂ newAid))

theorem extractStateRelStepITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState} {step : StateRelStep}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : checkStateRelStepWithEnv? krate opaqueAdts ctx.aliasFuel Ω step = some Ω') :
    ∃ xf,
      extractStateRelStepITree? krate opaqueAdts ctx Ω step = some (Ω', xf) ∧
      StaticLoansMono Ω Ω' ∧ StateRelStepWithEnv krate opaqueAdts ctx sglob Ω step Ω' xf := by
  have hchk := h
  dsimp only [checkStateRelStepWithEnv?] at h
  split at h <;> try contradiction
  rename_i hok
  have hrel := applyStateRelStep?_sound h
  have hmono : StaticLoansMono Ω Ω' := staticLoans_eq_imp_mono (dagPrep_stateRelStepRel_staticLoans_eq hrel)
  have hex0 : (!dagPrep_stateRelStepWithEnvOk krate opaqueAdts ctx.aliasFuel Ω step) = false := by
    simp [hok]
  cases hrel with
  | valToSym h1 h2 h3 h4 h5 h6 h7 =>
    simp only [dagPrep_stateRelStepWithEnvOk, h1] at hok
    have hval := evalSymValFn?_spec hsglob hok
    refine ⟨_, ?_, hmono, .valToSym (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 _ _)
      h1 h2 h3 h4 h5 h6 h7 (fun env a => hval env.vals a)⟩
    simp [extractStateRelStepITree?, hex0, h, h1]; rfl
  | valToSymB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
    simp only [dagPrep_stateRelStepWithEnvOk, h1] at hok
    have hval := evalSymValFn?_spec hsglob hok
    refine ⟨_, ?_, hmono, .valToSymB (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 _ _)
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 (fun env a => hval env.vals a)⟩
    simp [extractStateRelStepITree?, hex0, h, h1]; rfl
  | substSymB h1 h2 h3 =>
    simp only [dagPrep_stateRelStepWithEnvOk] at hok
    obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hok
    refine ⟨_, ?_, hmono, .substSymB h1 (dagPrep_findSymBTy?_spec hty) h2 h3⟩
    simp [extractStateRelStepITree?, hex0, h, hty]; rfl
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
      simp only [dagPrep_stateRelStepWithEnvOk, h1, hto?] at hok
      obtain ⟨rest, hok'⟩ := Option.isSome_iff_exists.mp hok
      have hok'' : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel 32 v
          (As'.map RegionAbs.entries ++ []) = some rest := by simpa using hok'
      obtain ⟨xf, hex_to, hxf⟩ := extractToAbsBackSyncAux?_sound ctx hsglob (As₂ := []) h3 hok''
      simp only [List.append_nil] at hex_to
      refine ⟨xf, ?_, hmono, .anonToAbs h1 h2 h3 h4 hxf⟩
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
      simp only [dagPrep_stateRelStepWithEnvOk, h1, hto?] at hok
      obtain ⟨rest, hok'⟩ := Option.isSome_iff_exists.mp hok
      have hok'' : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel 32 v
          (As'.map RegionAbs.entries ++ []) = some rest := by simpa using hok'
      obtain ⟨xf, hex_to, hxf⟩ := extractToAbsBackSyncAux?_sound ctx hsglob (As₂ := []) h8 hok''
      simp only [List.append_nil] at hex_to
      refine ⟨xf, ?_, hmono, .borToAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hxf⟩
      have happ : applyStateRelStep? krate opaqueAdts Ω (.borToAbs h_bor aidBase regions ty) =
          some (Ω₁.pushAbsList As') := by
        simp [applyStateRelStep?, h1, h2, h3, h4, h5, h6, h7, hto?, h10, hfr?]
      simp [extractStateRelStepITree?, hex0, happ, h1, hto?, hex_to]
  | freshMutLoanAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    refine ⟨_, ?_, hmono, .freshMutLoanAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11⟩
    simp [extractStateRelStepITree?, hex0, h]
  | reborrowMutBorAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    rename_i Ω₁ hb ℓ₀ ℓ_new v₀ aid regs ty? ty
    have h4' : ty?.or v₀.ty? = some ty := by simpa using h4
    refine ⟨_, ?_, hmono, .reborrowMutBorAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩
    simp [extractStateRelStepITree?, hex0, h, h1, h4']; rfl
  | reborrowMutLoanAbs h1 h2 h3 h4 h5 h6 h7 h8 =>
    refine ⟨_, ?_, hmono, .reborrowMutLoanAbs h1 h2 h3 h4 h5 h6 h7 h8⟩
    simp [extractStateRelStepITree?, hex0, h, h1]; rfl
  | mergeAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    refine ⟨_, ?_, hmono, .mergeAbs (.mergeAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)⟩
    simp [extractStateRelStepITree?, hex0, h]
  | mergeParentChild h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
    refine ⟨_, ?_, hmono, .mergeParentChild (.mergeParentChild h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15)⟩
    simp [extractStateRelStepITree?, hex0, h]
  | substLoan h1 h2 h3 =>
    refine ⟨_, ?_, hmono, .substLoan h1 h2 h3⟩
    simp [extractStateRelStepITree?, hex0, h]
  | weakenToBot h1 h2 h3 h4 h5 h6 =>
    refine ⟨_, ?_, hmono, .pureStep (.weakenToBot h1 h2 h3 h4 h5 h6) trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | moveToAnon h1 h2 h3 h4 h5 h6 h7 h8 =>
    refine ⟨_, ?_, hmono, .pureStep (.moveToAnon h1 h2 h3 h4 h5 h6 h7 h8) trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | eraseAnon h1 h2 =>
    refine ⟨_, ?_, hmono, .pureStep (.eraseAnon h1 h2) trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | eraseAllAnons h1 =>
    refine ⟨_, ?_, hmono, .pureStep (.eraseAllAnons h1) trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | freshSharedLoan h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    refine ⟨_, ?_, hmono, .pureStep (.freshSharedLoan h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | freshSharedBorrow h1 h2 h3 =>
    refine ⟨_, ?_, hmono, .pureStep (.freshSharedBorrow h1 h2 h3) trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | splitProjTuple h1 h2 h3 h4 h5 =>
    refine ⟨_, ?_, hmono, .pureStep (.splitProjTuple h1 h2 h3 h4 h5) trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | splitProjAdt hA huniq hes hlen hsplit =>
    rename_i A idx e pre suf _
    have hidx : A.entries[idx]? = some e := by
      rw [hes, ← hlen]; simp
    refine ⟨_, ?_, hmono, .splitProjAdt hA huniq hes hlen hsplit⟩
    simp [extractStateRelStepITree?, hex0, h, hA, hidx]
  | splitProjRegions h1 h2 h3 h4 h5 =>
    refine ⟨_, ?_, hmono, .pureStep (.splitProjRegions h1 h2 h3 h4 h5) trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | absEndSharedLoanDrop h1 h2 h3 h4 h5 h6 h7 h8 =>
    refine ⟨_, ?_, hmono, .pureStep (.absEndSharedLoanDrop h1 h2 h3 h4 h5 h6 h7 h8) trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | absEndDupSharedBorrow h1 h2 h3 h4 h5 =>
    refine ⟨_, ?_, hmono, .pureStep (.absEndDupSharedBorrow h1 h2 h3 h4 h5) trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | absPerm h1 h2 h3 =>
    refine ⟨_, ?_, hmono, .pureStep (.absPerm h1 h2 h3) trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | clearAbs h1 h2 h3 h4 h5 h6 =>
    refine ⟨_, ?_, hmono, .pureStep (.clearAbs h1 h2 h3 h4 h5 h6) trivial⟩
    simp [extractStateRelStepITree?, hex0, h]
  | pushEmptyAbs h1 h2 =>
    refine ⟨_, ?_, hmono, .pureStep (.pushEmptyAbs h1 h2) trivial⟩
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
    (h : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω tr = some Ω') :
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
  | .sym σ τ, Γ => match Γ σ τ with | some a => Γ.insert nextSym τ a | none => Γ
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
      RefreshCopyVal krate ctx Ω v v' ns (tebApplyCopyUpd ctx nextSym v) := by
  intro v
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | borrowShr _ _ | borrowFake _ =>
    intro v' ns₀ ns₁ ns _ h
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨Nat.le_refl _, by simp, .leafPlain rfl⟩
  | sym σ τ =>
    intro v' ns₀ ns₁ ns hfr h
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨Nat.le_succ _, fun s hs => by simp at hs; subst hs; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩,
      .sym (hfr _ (Nat.le_refl _))⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih =>
    have hL : ∀ (xs : List SymVal)
        (ihxs : ∀ x ∈ xs, ∀ v' ns₀ ns₁ ns,
          (∀ σ, ns₀ ≤ σ → Ω.SymFresh σ) →
          dagPrep_refreshCopyVal? ns₀ x = some (v', ns, ns₁) →
          ns₀ ≤ ns₁ ∧ (∀ s ∈ ns, ns₀ ≤ s ∧ s < ns₁) ∧
          RefreshCopyVal krate ctx Ω x v' ns (tebApplyCopyUpd ctx ns₀ x))
        (xs' : List SymVal) (ns₀ ns₁ : SymId) (ns : List SymId),
        (∀ σ, ns₀ ≤ σ → Ω.SymFresh σ) →
        dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? ns₀ xs = some (xs', ns, ns₁) →
        ns₀ ≤ ns₁ ∧ (∀ s ∈ ns, ns₀ ≤ s ∧ s < ns₁) ∧
        RefreshCopyValList krate ctx Ω xs xs' ns (tebApplyCopyUpd.tebApplyCopyUpdList ctx ns₀ xs) := by
      intro xs; induction xs with
      | nil =>
        intro _ xs' ns₀ ns₁ ns _ h
        simp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨Nat.le_refl _, by simp, .nil⟩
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
          exact .cons hrv1 hrv2 fun s hs1 hs2 => Nat.not_lt_of_ge (hrng2 s hs2).1 (hrng1 s hs1).2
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
      RefreshCopyValList krate ctx Ω xs xs' ns (tebApplyCopyUpd.tebApplyCopyUpdList ctx nextSym xs) := by
  intro xs; induction xs with
  | nil =>
    intro xs' ns₀ ns₁ ns _ h
    simp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨Nat.le_refl _, by simp, .nil⟩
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
      exact .cons hrv1 hrv2 fun s hs1 hs2 => Nat.not_lt_of_ge (hrng2 s hs2).1 (hrng1 s hs1).2

mutual
  /-- Computable `EvalPlaceExpr` `ITree` extractor indexed by `n : Nat`. -/
  def extractPlaceExprAtITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
      Nat → SymState → MiniRust.LLBC.Place →
      Option (SymPlace × SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)))
    | 0, _, _ => none
    | _ + 1, Ω, ⟨.Local x, _⟩ => some (.ofLocal x, Ω, fun env => pure env)
    | _ + 1, Ω, ⟨.Global gid _, _⟩ => some (.ofGlobal gid, Ω, fun env => pure env)
    | n + 1, Ω, ⟨.Projection base .Deref, _⟩ =>
      (extractPlaceExprAtITree? krate opaqueAdts ctx (n + 1) Ω base).map fun (sp, Ω', it) =>
        (sp.push .deref, Ω', it)
    | n + 1, Ω, ⟨.Projection base (.Field vid? fid), _⟩ =>
      (extractPlaceExprAtITree? krate opaqueAdts ctx (n + 1) Ω base).map fun (sp, Ω', it) =>
        (sp.push (.field vid? fid), Ω', it)
    | n + 1, Ω, ⟨.Projection base (.Index op fromEnd), _⟩ =>
      match extractPlaceExprAtITree? krate opaqueAdts ctx (n + 1) Ω base with
      | none => none
      | some (sp, Ω₁, it_base) =>
        match extractOperandAtITree? krate opaqueAdts ctx n Ω₁ op with
        | some (v_idx, ⟨.scalar (.Integer (.Unsigned .Usize)), Ω₂, it_idx⟩) =>
          let idx? := match v_idx with | .int _ k => if 0 ≤ k then some k.toNat else none | _ => none
          some (sp.push (.index idx? fromEnd), Ω₂, fun env => do
            let env₁ ← it_base env
            let (env₂, _) ← it_idx env₁
            pure env₂)
        | _ => none
    | n + 1, Ω, ⟨.Projection base (.Subslice fromOp toOp fromEnd), _⟩ =>
      match extractPlaceExprAtITree? krate opaqueAdts ctx (n + 1) Ω base with
      | none => none
      | some (sp, Ω₁, it_base) =>
        match extractOperandAtITree? krate opaqueAdts ctx n Ω₁ fromOp with
        | some (v_from, ⟨.scalar (.Integer (.Unsigned .Usize)), Ω₂, it_from⟩) =>
          match extractOperandAtITree? krate opaqueAdts ctx n Ω₂ toOp with
          | some (v_to, ⟨.scalar (.Integer (.Unsigned .Usize)), Ω₃, it_to⟩) =>
            let f? := match v_from with | .int _ k => if 0 ≤ k then some k.toNat else none | _ => none
            let t? := match v_to with | .int _ k => if 0 ≤ k then some k.toNat else none | _ => none
            some (sp.push (.subslice f? t? fromEnd), Ω₃, fun env => do
              let env₁ ← it_base env
              let (env₂, _) ← it_from env₁
              let (env₃, _) ← it_to env₂
              pure env₃)
          | _ => none
        | _ => none
    | n + 1, Ω, ⟨.Projection base .PtrMetadata, _⟩ =>
      (extractPlaceExprAtITree? krate opaqueAdts ctx (n + 1) Ω base).map fun (sp, Ω', it) =>
        (sp.push .ptrMetadata, Ω', it)
    | _ + 1, _, ⟨.Projection _ (.Offset _ _), _⟩ => none
  termination_by n _ pl => (n, sizeOf pl)

  /-- Computable `EvalOperand` `ITree` extractor indexed by `n : Nat`. -/
  def extractOperandAtITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
      Nat → SymState → Operand →
      Option (SymVal × Σ τ : SymTy, SymState × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)))
    | _, Ω, .Const c =>
      match c.kind with
      | .Bool b => some (.bool b, ⟨.scalar .Bool, Ω, fun env => pure (env, cast ctx.carrier_bool.symm b)⟩)
      | .Integer iv =>
        match iv.ty with
        | .Unsigned uty =>
          match UScalar.ofInt? 64 uty iv.value with
          | some u => some (.int (.Unsigned uty) iv.value, ⟨.scalar (.Integer (.Unsigned uty)), Ω,
              fun env => pure (env, cast (ctx.carrier_uint uty).symm u)⟩)
          | none => none
        | .Signed ity =>
          match IScalar.ofInt? 64 ity iv.value with
          | some i => some (.int (.Signed ity) iv.value, ⟨.scalar (.Integer (.Signed ity)), Ω,
              fun env => pure (env, cast (ctx.carrier_int ity).symm i)⟩)
          | none => none
      | .Char ch => some (.char ch, ⟨.scalar .Char, Ω, fun env => pure (env, cast ctx.carrier_char.symm ch)⟩)
      | .FnDef fp => some (.fnDef fp, ⟨.fnDef fp [], Ω, fun env => pure (env, cast (ctx.carrier_fnDef fp []).symm ())⟩)
      | .Adt none [] => some (.tuple [], ⟨.unit, Ω, fun env => pure (env, cast ctx.carrier_unit.symm ())⟩)
      | _ => none
    | n, Ω, .Copy pl =>
      match extractPlaceExprAtITree? krate opaqueAdts ctx n Ω pl with
      | none => none
      | some (sp, Ω_pl, it_pl) =>
        if !dagPrep_checkPlaceBounds Ω_pl sp then none
        else match resolvePlaceRead? Ω_pl sp 16 with
        | none => none
        | some t =>
          if !t.isHoleTarget then none
          else match t.read? Ω_pl, placeSymTy? krate ctx.aliasFuel pl with
          | some v_raw, some τ =>
            let v := v_raw.stripLoans
            if valMatchesErasedTy krate opaqueAdts v τ && τ.eqUpToRegions τ &&
               !v.hasLoans && !v.hasMutOrResBorrows && v.hasNoBot &&
               dagPrep_isAlwaysCopyable τ 16 &&
               dagPrep_canEvalFn krate opaqueAdts Ω_pl ctx.aliasFuel 32 v τ then
              (dagPrep_refreshCopyVal? Ω_pl.freshSym v).map fun (v_copy, _, _) =>
                let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω_pl env.vals 32 v τ
                let upd := tebApplyCopyUpd ctx Ω_pl.freshSym v
                (v_copy, ⟨τ, Ω_pl, fun env => do
                  let env₁ ← it_pl env
                  match valOf env₁ with
                  | some a => pure (env₁.withVals upd, a)
                  | none => Aeneas.ITree.ub "missing sym val"⟩)
            else none
          | _, _ => none
    | n, Ω, .Move pl =>
      match extractPlaceExprAtITree? krate opaqueAdts ctx n Ω pl with
      | none => none
      | some (sp, Ω_pl, it_pl) =>
        if !dagPrep_checkPlaceBounds Ω_pl sp then none
        else match resolvePlace? Ω_pl sp 16 with
        | none => none
        | some h =>
          if !noAliasedBoxDerefPtr Ω_pl sp || h.insideLoanShr then none
          else match h.read? Ω_pl, placeSymTy? krate ctx.aliasFuel pl with
          | some v, some τ =>
            if !v.hasLoans && v.srHasNoBot && !v.hasIgnored &&
               valMatchesErasedTy krate opaqueAdts v τ &&
               dagPrep_canEvalFn krate opaqueAdts Ω_pl ctx.aliasFuel 32 v τ then
              (h.write? Ω_pl (.bot τ)).map fun Ω' =>
                let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω_pl env.vals 32 v τ
                (v, ⟨τ, Ω', fun env => do
                  let env₁ ← it_pl env
                  match valOf env₁ with
                  | some a => pure (env₁, a)
                  | none => Aeneas.ITree.ub "missing sym val"⟩)
            else none
          | _, _ => none
  termination_by n _ op => (n, sizeOf op)
end

mutual
  private theorem extractPlaceExprAtITree?_sound {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      {sglob : StaticGlobalSig Eff krate fd ctx} :
      ∀ (n : Nat) (Ω : SymState) (pl : MiniRust.LLBC.Place) (sp : SymPlace) (Ω' : SymState),
        StaticGlobalSigValid Ω sglob →
        dagPrep_evalPlaceExprAt? krate opaqueAdts ctx.aliasFuel n Ω pl = some (sp, Ω') →
        ∃ it,
          extractPlaceExprAtITree? krate opaqueAdts ctx n Ω pl = some (sp, Ω', it) ∧
          StaticLoansMono Ω Ω' ∧ EvalPlaceExprAt krate ctx sglob opaqueAdts n Ω pl sp Ω' it
    | 0, _, _, _, _, _, h => by simp [dagPrep_evalPlaceExprAt?] at h
    | n + 1, Ω, ⟨.Local x, ty⟩, sp, Ω', _, h => by
      simp only [dagPrep_evalPlaceExprAt?, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨_, by simp [extractPlaceExprAtITree?], StaticLoansMono.refl _, .local Ω x ty⟩
    | n + 1, Ω, ⟨.Global gid gs, ty⟩, sp, Ω', _, h => by
      simp only [dagPrep_evalPlaceExprAt?, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨_, by simp [extractPlaceExprAtITree?], StaticLoansMono.refl _, .global Ω gid gs ty⟩
    | n + 1, Ω, ⟨.Projection base .Deref, ty⟩, sp, Ω', hsglob, h => by
      simp only [dagPrep_evalPlaceExprAt?, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨sp₀, Ω₀⟩, hb, rfl, rfl⟩
      obtain ⟨it, hex, hm, hit⟩ := extractPlaceExprAtITree?_sound ctx (n + 1) Ω base sp₀ Ω₀ hsglob hb
      exact ⟨_, by simp [extractPlaceExprAtITree?, hex], hm, .deref base ty sp₀ it hit⟩
    | n + 1, Ω, ⟨.Projection base (.Field vid? fid), ty⟩, sp, Ω', hsglob, h => by
      simp only [dagPrep_evalPlaceExprAt?, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨sp₀, Ω₀⟩, hb, rfl, rfl⟩
      obtain ⟨it, hex, hm, hit⟩ := extractPlaceExprAtITree?_sound ctx (n + 1) Ω base sp₀ Ω₀ hsglob hb
      exact ⟨_, by simp [extractPlaceExprAtITree?, hex], hm, .field base vid? fid ty sp₀ it hit⟩
    | n + 1, Ω, ⟨.Projection base (.Index op fromEnd), ty⟩, sp, Ω', hsglob, h => by
      rw [dagPrep_evalPlaceExprAt?] at h
      cases hb : dagPrep_evalPlaceExprAt? krate opaqueAdts ctx.aliasFuel (n + 1) Ω base with
      | none => rw [hb] at h; cases h
      | some p =>
        rcases p with ⟨sp₀, Ω₁⟩; rw [hb] at h; dsimp only at h
        cases ho : dagPrep_evalOperandAt? krate opaqueAdts ctx.aliasFuel n Ω₁ op with
        | none => rw [ho] at h; cases h
        | some q =>
          rcases q with ⟨v_i, τ_i, Ω₂⟩; rw [ho] at h
          cases τ_i with
          | scalar s =>
            cases s with
            | Integer it =>
              cases it with
              | Unsigned u =>
                cases u <;> simp only at h <;> try contradiction
                simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                obtain ⟨itb, hexb, hmb, hitb⟩ := extractPlaceExprAtITree?_sound ctx (n + 1) Ω base sp₀ Ω₁ hsglob hb
                obtain ⟨ito, hexo, hmo, hito⟩ := extractOperandAtITree?_sound ctx n Ω₁ op v_i _ Ω₂
                  (StaticGlobalSigValid.mono hsglob hmb) ho
                refine ⟨_, ?_, hmb.trans hmo, .index hitb hito (by cases v_i <;> rfl)⟩
                simp [extractPlaceExprAtITree?, hexb, hexo]; rfl
              | Signed _ => cases h
            | _ => cases h
          | _ => cases h
    | n + 1, Ω, ⟨.Projection base (.Subslice fOp tOp fromEnd), ty⟩, sp, Ω', hsglob, h => by
      rw [dagPrep_evalPlaceExprAt?] at h
      cases hb : dagPrep_evalPlaceExprAt? krate opaqueAdts ctx.aliasFuel (n + 1) Ω base with
      | none => rw [hb] at h; cases h
      | some p =>
        rcases p with ⟨sp₀, Ω₁⟩; rw [hb] at h; dsimp only at h
        cases hf : dagPrep_evalOperandAt? krate opaqueAdts ctx.aliasFuel n Ω₁ fOp with
        | none => rw [hf] at h; cases h
        | some q1 =>
          rcases q1 with ⟨vf, τf, Ω₂⟩; rw [hf] at h
          cases τf with
          | scalar sf =>
            cases sf with
            | Integer itf =>
              cases itf with
              | Unsigned uf =>
                cases uf <;> simp only at h <;> try contradiction
                cases ht : dagPrep_evalOperandAt? krate opaqueAdts ctx.aliasFuel n Ω₂ tOp with
                | none => rw [ht] at h; cases h
                | some q2 =>
                  rcases q2 with ⟨vt, τt, Ω₃⟩; rw [ht] at h
                  cases τt with
                  | scalar st =>
                    cases st with
                    | Integer itt =>
                      cases itt with
                      | Unsigned ut =>
                        cases ut <;> simp only at h <;> try contradiction
                        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                        obtain ⟨itb, hexb, hmb, hitb⟩ := extractPlaceExprAtITree?_sound ctx (n + 1) Ω base sp₀ Ω₁ hsglob hb
                        have hs₁ := StaticGlobalSigValid.mono hsglob hmb
                        obtain ⟨itf, hexf, hmf, hitf⟩ := extractOperandAtITree?_sound ctx n Ω₁ fOp vf _ Ω₂ hs₁ hf
                        obtain ⟨itt, hext, hmt, hitt⟩ := extractOperandAtITree?_sound ctx n Ω₂ tOp vt _ Ω₃
                          (StaticGlobalSigValid.mono hs₁ hmf) ht
                        refine ⟨_, ?_, (hmb.trans hmf).trans hmt, .subslice hitb hitf hitt (by cases vf <;> rfl) (by cases vt <;> rfl)⟩
                        simp [extractPlaceExprAtITree?, hexb, hexf, hext]; rfl
                      | Signed _ => cases h
                    | _ => cases h
                  | _ => cases h
              | Signed _ => cases h
            | _ => cases h
          | _ => cases h
    | n + 1, _, ⟨.Projection _ (.Offset _ _), _⟩, _, _, _, h => by simp [dagPrep_evalPlaceExprAt?] at h
    | n + 1, Ω, ⟨.Projection base .PtrMetadata, ty⟩, sp, Ω', hsglob, h => by
      simp only [dagPrep_evalPlaceExprAt?, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨sp₀, Ω₀⟩, hb, rfl, rfl⟩
      obtain ⟨it, hex, hm, hit⟩ := extractPlaceExprAtITree?_sound ctx (n + 1) Ω base sp₀ Ω₀ hsglob hb
      exact ⟨_, by simp [extractPlaceExprAtITree?, hex], hm, .ptrMetadata base ty sp₀ it hit⟩

  private theorem extractOperandAtITree?_sound {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      {sglob : StaticGlobalSig Eff krate fd ctx} :
      ∀ (n : Nat) (Ω : SymState) (op : Operand) (v : SymVal) (τ : SymTy) (Ω' : SymState),
        StaticGlobalSigValid Ω sglob →
        dagPrep_evalOperandAt? krate opaqueAdts ctx.aliasFuel n Ω op = some (v, τ, Ω') →
        ∃ it,
          extractOperandAtITree? krate opaqueAdts ctx n Ω op = some (v, ⟨τ, Ω', it⟩) ∧
          StaticLoansMono Ω Ω' ∧ EvalOperandAt krate opaqueAdts ctx sglob n Ω op v τ Ω' it
    | _, Ω, .Const c, _, _, _, _, h => by
      rcases c with ⟨kd, ty⟩
      cases kd with
      | Bool b =>
        simp only [dagPrep_evalOperandAt?, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨_, by simp [extractOperandAtITree?], StaticLoansMono.refl _, .constBool b ty⟩
      | Integer iv =>
        rcases iv with ⟨ity, val⟩
        cases ity with
        | Unsigned uty =>
          rw [dagPrep_evalOperandAt?] at h; dsimp only at h
          obtain ⟨his, h⟩ := dp_ite_some h; obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp his
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨_, by simp [extractOperandAtITree?, hu], StaticLoansMono.refl _, .constUInt uty val ty u hu⟩
        | Signed ity =>
          rw [dagPrep_evalOperandAt?] at h; dsimp only at h
          obtain ⟨his, h⟩ := dp_ite_some h; obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp his
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨_, by simp [extractOperandAtITree?, hi], StaticLoansMono.refl _, .constSInt ity val ty i hi⟩
      | Char ch =>
        simp only [dagPrep_evalOperandAt?, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨_, by simp [extractOperandAtITree?], StaticLoansMono.refl _, .constChar ch ty⟩
      | FnDef fp =>
        simp only [dagPrep_evalOperandAt?, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨_, by simp [extractOperandAtITree?], StaticLoansMono.refl _, .constFn fp ty [] (ctx.carrier_fnDef fp [])⟩
      | Adt var? args =>
        cases var? <;> cases args <;> simp only [dagPrep_evalOperandAt?, Option.some.injEq, Prod.mk.injEq] at h <;> try contradiction
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨_, by simp [extractOperandAtITree?], StaticLoansMono.refl _, .constUnit ty⟩
      | _ => simp [dagPrep_evalOperandAt?] at h
    | n, Ω, .Copy pl, v, τ, Ω', hsglob, h => by
      rw [dagPrep_evalOperandAt?] at h
      cases hp : dagPrep_evalPlaceExprAt? krate opaqueAdts ctx.aliasFuel n Ω pl with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases p with ⟨sp, Ω_pl⟩; rw [hp] at h; dsimp only at h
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
              rcases h with ⟨⟨v_c, ns, n'⟩, href, rfl, rfl, rfl⟩
              obtain ⟨itp, hexp, hmp, hitp⟩ := extractPlaceExprAtITree?_sound ctx n Ω pl sp Ω_pl hsglob hp
              have hs₁ := StaticGlobalSigValid.mono hsglob hmp
              have hval := evalSymValFn?_spec hs₁ hcan
              obtain ⟨_, _, hrf⟩ := tebRefreshCopyVal?_spec ctx v_raw.stripLoans v_c Ω_pl.freshSym n' ns
                (fun σ hle hcon => not_mem_of_listMaxNat_lt (Nat.lt_of_succ_le hle)
                  ((mem_allSyms_iff_containsSym Ω_pl σ).mpr hcon)) href
              refine ⟨_, ?_, hmp, .copy (fun env => evalSymValFn? krate opaqueAdts ctx Ω_pl env.vals 32 v_raw.stripLoans τ₀)
                hitp (dagPrep_checkPlaceBounds_sound hbndT) (resolvePlaceRead?_sound hres)
                (.hole htT hread rfl htym) ⟨τ₀, hty, heqR⟩ hnl hnm hnb
                (dagPrep_isAlwaysCopyable_sound ctx 16 τ₀ hcp) hrf (fun env a => hval env.vals a)⟩
              simp [extractOperandAtITree?, hexp, hbndT, hres, htT, hread, hty, htym, heqR, hnl, hnm, hnb, hcp, hcan, href]; rfl
    | n, Ω, .Move pl, v, τ, Ω', hsglob, h => by
      rw [dagPrep_evalOperandAt?] at h
      cases hp : dagPrep_evalPlaceExprAt? krate opaqueAdts ctx.aliasFuel n Ω pl with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases p with ⟨sp, Ω_pl⟩; rw [hp] at h; dsimp only at h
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
              rcases hcond with ⟨⟨⟨⟨hnl, hnb⟩, hni⟩, htym⟩, hcan⟩
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
              rcases h with ⟨Ωw, hw, rfl, rfl, rfl⟩
              obtain ⟨itp, hexp, hmp, hitp⟩ := extractPlaceExprAtITree?_sound ctx n Ω pl sp Ω_pl hsglob hp
              have hs₁ := StaticGlobalSigValid.mono hsglob hmp
              have hval := evalSymValFn?_spec hs₁ hcan
              refine ⟨_, ?_, hmp.trans (staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw)),
                .move (fun env => evalSymValFn? krate opaqueAdts ctx Ω_pl env.vals 32 v₀ τ₀)
                  hitp (dagPrep_checkPlaceBounds_sound hbndT) (resolvePlace?_sound hres)
                  hal'.1 hal'.2 hread hnl hnb hni hty htym hw (fun env a => hval env.vals a)⟩
              simp [extractOperandAtITree?, hexp, hbndT, hres, hal'.1, hal'.2, hread, hty, hnl, hnb, hni, htym, hcan, hw]; rfl
end

def extractPlaceExprITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (pl : MiniRust.LLBC.Place) :=
  extractPlaceExprAtITree? krate opaqueAdts ctx 16 Ω pl

def extractOperandITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (op : Operand) :=
  extractOperandAtITree? krate opaqueAdts ctx 16 Ω op

theorem extractPlaceExprITree?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {pl : MiniRust.LLBC.Place} {sp : SymPlace} {Ω' : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω pl = some (sp, Ω')) :
    ∃ it,
      extractPlaceExprITree? krate opaqueAdts ctx Ω pl = some (sp, Ω', it) ∧
      StaticLoansMono Ω Ω' ∧ EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω' it := by
  obtain ⟨it, hex, hm, hit⟩ := extractPlaceExprAtITree?_sound ctx 16 Ω pl sp Ω' hsglob h
  exact ⟨it, hex, hm, 16, hit⟩

theorem extractOperandITree?_sound {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {op : Operand} {v : SymVal} {τ : SymTy} {Ω' : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω op = some (v, τ, Ω')) :
    ∃ it,
      extractOperandITree? krate opaqueAdts ctx Ω op = some (v, ⟨τ, Ω', it⟩) ∧
      StaticLoansMono Ω Ω' ∧ EvalOperand krate opaqueAdts ctx sglob Ω op v τ Ω' it := by
  obtain ⟨it, hex, hm, hit⟩ := extractOperandAtITree?_sound ctx 16 Ω op v τ Ω' hsglob h
  exact ⟨it, hex, hm, 16, hit⟩

end PlaceAndOperandITree

end Aeneas.Elab
