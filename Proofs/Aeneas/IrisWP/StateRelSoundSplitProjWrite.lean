/-
  Phase-2 Write-Transport Helpers & `splitProj{Tuple,Regions,Adt}` Soundness
  (`Aeneas.IrisWP.StateRelSoundSplitProjWrite`, Milestone `M55`, Wave 3B).

  Imports `Proofs.Aeneas.IrisWP.StateRelSoundSplitProjCore`, `OwnStateDagStateRel`, &
  `OwnStateSubstAndDag`, providing `{extPin}`-preserving 20-conjunct Phase-2 upgrades:
  - **Section 1 (`SplitProjTupleAndRegions`)**: `CharonStateInterp{Body,}_splitProjTuple{_withExtPin}`
      & `CharonStateInterp{Body,}_splitProjRegions{_withExtPin}`.
  - **Section 2 (`SplitProjAdt`)**: `CharonStateInterp{Body,}_splitProjAdt{_withExtPin}`.
  - **Section 3 (`ReborrowMutAbs`)**: Shared write-hole fraction-sum, `CallShrWandsBag`,
      `InterpAbsShrDagEager`, `DynStaticShrLoanReserve`, `LocalShrSidecar`, `AbsShrSidecar`,
      `SymBLeafCoherent`, 13-arg `SymEnvCoherence`, `ExtRootLoanMapInj`, 7-field `CharonWireCoherent`,
      `MutLoanSlotTyCoherent`, and `sp_write_oneAbs_core_transport{_withExtPin}`.
-/
import Proofs.Aeneas.IrisWP.StateRelSoundSplitProjCore
import Proofs.Aeneas.IrisWP.OwnStateDagStateRel
import Proofs.Aeneas.IrisWP.OwnStateSubstAndDagSymB
import Proofs.Aeneas.Sym.StateWF.StateRelWF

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

/-! ## Section 1: `splitProjTuple` & Unconditional `splitProjRegions` Soundness -/

section SplitProjTupleAndRegions

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Full-state `splitProjTuple` soundness (`StateRelStepWithEnv.pureStep (.splitProjTuple ...)`),
    preserving 9-field `{extPin}`. -/
theorem CharonStateInterpBody_splitProjTuple_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {A : RegionAbs} {idx : Nat} {e : AbsProjEntry} {pre suf repl : List AbsProjEntry}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
    (hsplit : splitProjTupleEntry? e = some repl)
    (hcoh_proj : ProjSlotTyCoherent Ω →
      ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => { A with entries := pre ++ repl ++ suf })))
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hExtPin :
      let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
      let fs' := (wit.F_abs A.id).take idx ++ List.replicate repl.length .none ++ (wit.F_abs A.id).drop (idx + 1)
      let F_abs' := fun id => if id == A.id then fs' else wit.F_abs id
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx F_abs' wit.shrReqs wit.extShrRetired) :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω' env_exec, CharonStateInterpBody sc γt γf fr Ω' env_exec wit' extPin := by
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have h_ex :
      ∃ (σ : SymId), ∃ (elems : List SymTy), ∃ (rs : List RegionVar), ∃ (isLoan : Bool),
        e = (if isLoan then .projLoans σ (.tuple elems) rs else .projBorrows σ (.tuple elems) rs) ∧
        rs.all (fun r => elems.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true ∧
        repl = splitProjEntriesForTys isLoan σ rs elems := by
    cases e with
    | projLoans σ ty rs => cases ty with
      | tuple elems => simp only [splitProjTupleEntry?] at hsplit; split at hsplit <;> try contradiction
                       cases hsplit; exact ⟨σ, elems, rs, true, rfl, ‹_›, rfl⟩
      | _ => simp [splitProjTupleEntry?] at hsplit
    | projBorrows σ ty rs => cases ty with
      | tuple elems => simp only [splitProjTupleEntry?] at hsplit; split at hsplit <;> try contradiction
                       cases hsplit; exact ⟨σ, elems, rs, false, rfl, ‹_›, rfl⟩
      | _ => simp [splitProjTupleEntry?] at hsplit
    | _ => simp [splitProjTupleEntry?] at hsplit
  rcases h_ex with ⟨σ, elems, rs, isLoan, he_eq, hcp, hrepl_eq⟩
  have he_none : (∀ ℓ ty, e ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, e ≠ .borrowMut ℓ v) ∧
      (∀ ℓ snap, e ≠ .loanShr ℓ snap) ∧ (∀ ℓ ty, e ≠ .loanMut ℓ ty) := by
    rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at he_eq <;> subst he_eq <;> exact ⟨by simp, by simp, by simp, by simp⟩
  have hrepl_none : ∀ x ∈ repl, (∀ ℓ ty, x ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, x ≠ .borrowMut ℓ v) ∧
      (∀ ℓ snap, x ≠ .loanShr ℓ snap) ∧ (∀ ℓ ty, x ≠ .loanMut ℓ ty) := fun x hx => by
    rw [hrepl_eq] at hx; simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
    rcases hx with ⟨_, _, h⟩; split at h <;> try contradiction
    rcases isLoan with _ | _ <;> cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
  have hsym_repl : ∀ s, (∃ x ∈ repl, x.containsSym s = true) → e.containsSym s = true := fun s ⟨x, hx, hcs⟩ => by
    rw [hrepl_eq] at hx; simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
    rcases hx with ⟨_, _, h⟩; split at h <;> try contradiction
    rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at he_eq h <;> subst he_eq <;> cases h <;> simpa [AbsProjEntry.containsSym] using hcs
  have hsb_repl : ∀ σ', (∃ x ∈ repl, x.containsSymB σ' = true) → e.containsSymB σ' = true := fun σ' ⟨x, hx, hcs⟩ => by
    rw [hrepl_eq] at hx; simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
    rcases hx with ⟨_, _, h⟩; split at h <;> try contradiction
    rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at he_eq h <;> subst he_eq <;> cases h <;> simpa [AbsProjEntry.containsSymB] using hcs
  have hiff_ent : InterpAbsEntry sc.env wit.L wit.Γ wit.Γ_symB wit.S γt e ⊢@{IProp GF}
      InterpAbsEntries sc.env wit.L wit.Γ wit.Γ_symB wit.S γt repl := by
    have hiff : InterpAbsEntries sc.env wit.L wit.Γ wit.Γ_symB wit.S γt [e] ⊢@{IProp GF}
        InterpAbsEntries sc.env wit.L wit.Γ wit.Γ_symB wit.S γt repl := by
      simpa using (InterpAbsEntries_splitProjTuple sc.env wit.L wit.Γ wit.Γ_symB wit.S γt [] e repl [] hsplit).1
    iintro He; iapply hiff; iapply (InterpAbsEntries_cons ..).mpr; isplitl [He]; { iexact He }
    iapply (InterpAbsEntries_nil ..).mpr; itrivial
  have hpb_all : ∀ (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p (pre ++ repl ++ suf) =
      absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p A.entries := fun L₀ ℓ_p => by
    rw [hes]; exact (absProjBorrowsShrFracSum_splitProjTuple sc.env.krate wit.Γ_symB L₀ ℓ_p pre e repl suf hsplit).symm
  let A' : RegionAbs := { A with entries := pre ++ repl ++ suf }
  have hdag_upd : StateWF krate sc.opaqueAdts sc.ext Ω →
      let fs' := (wit.F_abs A.id).take idx ++ List.replicate repl.length .none ++ (wit.F_abs A.id).drop (idx + 1)
      ⌜A.entries.length = (wit.F_abs A.id).length⌝ -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id) -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges A' fs' := fun hwf => by
    have ⟨hrs_nd, hrs_noEr⟩ : rs.Nodup ∧ .erased ∉ rs := by
      have hm_e := hwf.countingWF.projCov.maskWF A hA_mem e (hes ▸ by simp)
      rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at he_eq <;> subst he_eq <;> exact ⟨hm_e.2.1, hm_e.2.2.1⟩
    have hpk := sp_splitProjTuple_keys_perm σ elems rs hrs_nd hrs_noEr hcp
    have hperm_in : (absInKeys A').Perm (absInKeys A) := by
      dsimp only [absInKeys, A']; rw [hes]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      refine List.Perm.append .rfl (List.Perm.append ?_ .rfl)
      rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at he_eq <;> subst he_eq <;> rw [hrepl_eq]
      · simp only [absInKeysOfEntry]
        have hnil : (splitProjEntriesForTys false σ rs elems).flatMap absInKeysOfEntry = [] :=
          List.flatMap_eq_nil_iff.mpr fun x hx => by
            simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
            rcases hx with ⟨_, _, h⟩; split at h <;> cases h; rfl
        rw [hnil]
      · exact hpk.1
    have hperm_out : (absOutKeys A').Perm (absOutKeys A) := by
      dsimp only [absOutKeys, A']; rw [hes]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      refine List.Perm.append .rfl (List.Perm.append ?_ .rfl)
      rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at he_eq <;> subst he_eq <;> rw [hrepl_eq]
      · exact hpk.2
      · simp only [absOutKeysOfEntry]
        have hnil : (splitProjEntriesForTys true σ rs elems).flatMap absOutKeysOfEntry = [] :=
          List.flatMap_eq_nil_iff.mpr fun x hx => by
            simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
            rcases hx with ⟨_, _, h⟩; split at h <;> cases h; rfl
        rw [hnil]
    exact sp_proj_dag_upd_of_perm hes hlen hperm_in hperm_out
  exact sp_updateAbsEntries_proj_body_transport_withExtPin sc γt γf fr Ω env_exec env_exec wit hA huniq hes hlen
    (fun hwf => hwf.stateRelStep (.splitProjTuple hA huniq hes hlen hsplit))
    he_none hrepl_none hsym_repl hsb_repl hiff_ent hpb_all rfl rfl (fun _ h => h) (fun _ _ => rfl)
    (fun _ => hcoh_proj) hdag_upd extPin hExtPin

theorem CharonStateInterpBody_splitProjTuple
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {A : RegionAbs} {idx : Nat} {e : AbsProjEntry} {pre suf repl : List AbsProjEntry}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
    (hsplit : splitProjTupleEntry? e = some repl)
    (hcoh_proj : ProjSlotTyCoherent Ω →
      ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => { A with entries := pre ++ repl ++ suf }))) :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω' env_exec, CharonStateInterpBody sc γt γf fr Ω' env_exec wit' :=
  CharonStateInterpBody_splitProjTuple_withExtPin sc γt γf fr Ω env_exec wit hA huniq hes hlen hsplit
    hcoh_proj (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ => trivial)

/-- Uniform sealed `CharonStateInterp` soundness for `splitProjTuple` (`{extPin}`-preserving). -/
theorem CharonStateInterp_splitProjTuple_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {A : RegionAbs} {idx : Nat} {e : AbsProjEntry}
    {pre suf repl : List AbsProjEntry} {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx) (hsplit : splitProjTupleEntry? e = some repl)
    (hcoh_proj : ProjSlotTyCoherent Ω →
      ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => { A with entries := pre ++ repl ++ suf })))
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extShrRetired,
      let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
      let fs' := (F_abs A.id).take idx ++ List.replicate repl.length .none ++ (F_abs A.id).drop (idx + 1)
      let F_abs' := fun id => if id == A.id then fs' else F_abs id
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin Ω' L S slotRes U edges ectx F_abs' shrReqs extShrRetired) :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env' extPin ∗ Ψ env' :=
  sp_proj_pure_wrap_withExtPin extPin fun wit =>
    CharonStateInterpBody_splitProjTuple_withExtPin sc γt γf fr Ω env_exec wit hA huniq hes hlen hsplit
      hcoh_proj extPin (hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired)

theorem CharonStateInterp_splitProjTuple
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {A : RegionAbs} {idx : Nat} {e : AbsProjEntry}
    {pre suf repl : List AbsProjEntry} {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx) (hsplit : splitProjTupleEntry? e = some repl)
    (hcoh_proj : ProjSlotTyCoherent Ω →
      ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => { A with entries := pre ++ repl ++ suf }))) :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    CharonStateInterp sc γt γf fr Ω env_exec -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env' ∗ Ψ env' :=
  CharonStateInterp_splitProjTuple_withExtPin sc γt γf fr Ω env_exec hA huniq hes hlen hsplit hcoh_proj
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ => trivial)

/-- Full-state `splitProjRegions` soundness (`StateRelStepWithEnv.pureStep (.splitProjRegions ...)`),
    preserving 9-field `{extPin}`. -/
theorem CharonStateInterpBody_splitProjRegions_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {A : RegionAbs} {idx : Nat} {e : AbsProjEntry} {pre suf repl : List AbsProjEntry} {R₁ R₂ : List RegionVar}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
    (hsplit : splitProjRegionsEntry? R₁ R₂ e = some repl)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hExtPin :
      let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
      let fs' := (wit.F_abs A.id).take idx ++ List.replicate repl.length .none ++ (wit.F_abs A.id).drop (idx + 1)
      let F_abs' := fun id => if id == A.id then fs' else wit.F_abs id
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx F_abs' wit.shrReqs wit.extShrRetired) :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω' env_exec, CharonStateInterpBody sc γt γf fr Ω' env_exec wit' extPin := by
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hparse : ∀ (rs : List RegionVar),
      (!R₁.isEmpty && !R₂.isEmpty && R₁.all (rs.contains ·) && R₂.all (rs.contains ·) &&
        R₁.all (fun r => !R₂.contains r) && rs.all (fun r => R₁.contains r || R₂.contains r) &&
        (R₁.eraseDups == R₁) && (R₂.eraseDups == R₂)) = true →
      R₁.Disjoint R₂ ∧ (∀ r, r ∈ rs ↔ r ∈ R₁ ∨ r ∈ R₂) ∧ R₁.Nodup ∧ R₂.Nodup := fun rs hc => by
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hR1⟩, hR2⟩, hdisj⟩, hcov⟩, he1⟩, he2⟩
    refine ⟨(by intro r hr1 hr2; have hf := hdisj r hr1; rw [List.contains_iff_mem.mpr hr2] at hf; cases hf),
      fun r => ⟨fun hr => by simpa [List.contains_iff_mem] using hcov r hr,
        fun hr => hr.elim (fun h1 => List.contains_iff_mem.mp (hR1 r h1)) (fun h2 => List.contains_iff_mem.mp (hR2 r h2))⟩,
      he1 ▸ cntNoDup_eraseDups _ R₁ (Nat.le_refl _), he2 ▸ cntNoDup_eraseDups _ R₂ (Nat.le_refl _)⟩
  have h_ex :
      ∃ (σ : SymId), ∃ (ty : SymTy), ∃ (rs : List RegionVar), ∃ (isLoan : Bool),
        e = (if isLoan then .projLoans σ ty rs else .projBorrows σ ty rs) ∧
        R₁.Disjoint R₂ ∧ (∀ r, r ∈ rs ↔ r ∈ R₁ ∨ r ∈ R₂) ∧ R₁.Nodup ∧ R₂.Nodup ∧
        repl = (if isLoan then [.projLoans σ ty R₁, .projLoans σ ty R₂] else [.projBorrows σ ty R₁, .projBorrows σ ty R₂]) := by
    cases e with
    | projLoans σ ty rs => simp only [splitProjRegionsEntry?] at hsplit; split at hsplit <;> try contradiction
                           cases hsplit; obtain ⟨hd, hcv, hn1, hn2⟩ := hparse rs ‹_›; exact ⟨σ, ty, rs, true, rfl, hd, hcv, hn1, hn2, rfl⟩
    | projBorrows σ ty rs => simp only [splitProjRegionsEntry?] at hsplit; split at hsplit <;> try contradiction
                             cases hsplit; obtain ⟨hd, hcv, hn1, hn2⟩ := hparse rs ‹_›; exact ⟨σ, ty, rs, false, rfl, hd, hcv, hn1, hn2, rfl⟩
    | _ => simp [splitProjRegionsEntry?] at hsplit
  rcases h_ex with ⟨σ, ty, rs, isLoan, he_eq, hdisj_R, hcov_R, hR1_nd, hR2_nd, hrepl_eq⟩
  have he_none : (∀ ℓ ty, e ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, e ≠ .borrowMut ℓ v) ∧
      (∀ ℓ snap, e ≠ .loanShr ℓ snap) ∧ (∀ ℓ ty, e ≠ .loanMut ℓ ty) := by
    rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at he_eq <;> subst he_eq <;> exact ⟨by simp, by simp, by simp, by simp⟩
  have hrepl_none : ∀ x ∈ repl, (∀ ℓ ty, x ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, x ≠ .borrowMut ℓ v) ∧
      (∀ ℓ snap, x ≠ .loanShr ℓ snap) ∧ (∀ ℓ ty, x ≠ .loanMut ℓ ty) := fun x hx => by
    rw [hrepl_eq] at hx; rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> rcases hx with rfl | rfl <;> exact ⟨by simp, by simp, by simp, by simp⟩
  have hsym_repl : ∀ s, (∃ x ∈ repl, x.containsSym s = true) → e.containsSym s = true := fun s ⟨x, hx, hcs⟩ => by
    rw [hrepl_eq] at hx; rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx he_eq <;> subst he_eq <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> rcases hx with rfl | rfl <;> simpa [AbsProjEntry.containsSym] using hcs
  have hsb_repl : ∀ σ', (∃ x ∈ repl, x.containsSymB σ' = true) → e.containsSymB σ' = true := fun σ' ⟨x, hx, hcs⟩ => by
    rw [hrepl_eq] at hx; rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx he_eq <;> subst he_eq <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> rcases hx with rfl | rfl <;> simpa [AbsProjEntry.containsSymB] using hcs
  have hiff_ent : InterpAbsEntry sc.env wit.L wit.Γ wit.Γ_symB wit.S γt e ⊢@{IProp GF}
      InterpAbsEntries sc.env wit.L wit.Γ wit.Γ_symB wit.S γt repl := by
    have hiff : InterpAbsEntries sc.env wit.L wit.Γ wit.Γ_symB wit.S γt [e] ⊢@{IProp GF}
        InterpAbsEntries sc.env wit.L wit.Γ wit.Γ_symB wit.S γt repl := by
      simpa using (InterpAbsEntries_splitProjRegions sc.env wit.L wit.Γ wit.Γ_symB wit.S γt R₁ R₂ [] e repl [] hsplit).1
    iintro He; iapply hiff; iapply (InterpAbsEntries_cons ..).mpr; isplitl [He]; { iexact He }
    iapply (InterpAbsEntries_nil ..).mpr; itrivial
  have hpb_all : ∀ (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p (pre ++ repl ++ suf) =
      absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p A.entries := fun L₀ ℓ_p => by
    rw [hes]; exact (absProjBorrowsShrFracSum_splitProjRegions sc.env.krate wit.Γ_symB L₀ ℓ_p R₁ R₂ pre e repl suf hsplit).symm
  let A' : RegionAbs := { A with entries := pre ++ repl ++ suf }
  have hdag_upd : StateWF krate sc.opaqueAdts sc.ext Ω →
      let fs' := (wit.F_abs A.id).take idx ++ List.replicate repl.length .none ++ (wit.F_abs A.id).drop (idx + 1)
      ⌜A.entries.length = (wit.F_abs A.id).length⌝ -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id) -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges A' fs' := fun hwf => by
    have hrs_nd : rs.Nodup := by
      have hm_e := hwf.countingWF.projCov.maskWF A hA_mem e (hes ▸ by simp)
      rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at he_eq <;> subst he_eq <;> exact hm_e.2.1
    have hrs_perm : rs.Perm (R₁ ++ R₂) :=
      (List.perm_ext_iff_of_nodup hrs_nd (List.nodup_append.mpr ⟨hR1_nd, hR2_nd, fun a ha b hb heq => hdisj_R ha (heq ▸ hb)⟩)).mpr
        (fun r => by simpa [List.mem_append] using hcov_R r)
    have hperm_in : (absInKeys A').Perm (absInKeys A) := by
      dsimp only [absInKeys, A']; rw [hes]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      refine List.Perm.append .rfl (List.Perm.append ?_ .rfl)
      rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at he_eq hrepl_eq <;> subst he_eq <;> rw [hrepl_eq]
      · simp [absInKeysOfEntry]
      · simp only [absInKeysOfEntry, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        simpa only [← List.filterMap_append] using hrs_perm.symm.filterMap _
    have hperm_out : (absOutKeys A').Perm (absOutKeys A) := by
      dsimp only [absOutKeys, A']; rw [hes]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      refine List.Perm.append .rfl (List.Perm.append ?_ .rfl)
      rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at he_eq hrepl_eq <;> subst he_eq <;> rw [hrepl_eq]
      · simp only [absOutKeysOfEntry, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        simpa only [← List.filterMap_append] using hrs_perm.symm.filterMap _
      · simp [absOutKeysOfEntry]
    exact sp_proj_dag_upd_of_perm hes hlen hperm_in hperm_out
  have hcoh_proj : StateWF krate sc.opaqueAdts sc.ext Ω →
      ProjSlotTyCoherent Ω → ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => A')) := fun _ =>
    sp_proj_coh_upd hA hes hrepl_none fun σ₁ r₁ τ₁ x hx hm => by
      have he_in : e ∈ A.entries := hes ▸ by simp
      rw [hrepl_eq] at hx
      rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx he_eq <;> subst he_eq <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> rcases hx with rfl | rfl <;>
      (rcases hm with ⟨rfl, hr, rfl⟩
       have hrs_m := (hcov_R r₁).mpr (by first | exact Or.inl hr | exact Or.inr hr)
       exact Or.inl ⟨A, hA_mem, _, he_in, rfl, hrs_m, rfl⟩)
  exact sp_updateAbsEntries_proj_body_transport_withExtPin sc γt γf fr Ω env_exec env_exec wit hA huniq hes hlen
    (fun hwf => hwf.stateRelStep (.splitProjRegions hA huniq hes hlen hsplit))
    he_none hrepl_none hsym_repl hsb_repl hiff_ent hpb_all rfl rfl (fun _ h => h) (fun _ _ => rfl)
    hcoh_proj hdag_upd extPin hExtPin

theorem CharonStateInterpBody_splitProjRegions
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {A : RegionAbs} {idx : Nat} {e : AbsProjEntry} {pre suf repl : List AbsProjEntry} {R₁ R₂ : List RegionVar}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
    (hsplit : splitProjRegionsEntry? R₁ R₂ e = some repl) :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω' env_exec, CharonStateInterpBody sc γt γf fr Ω' env_exec wit' :=
  CharonStateInterpBody_splitProjRegions_withExtPin sc γt γf fr Ω env_exec wit hA huniq hes hlen hsplit
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ => trivial)

/-- Uniform sealed `CharonStateInterp` soundness for `splitProjRegions` (`{extPin}`-preserving). -/
theorem CharonStateInterp_splitProjRegions_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {A : RegionAbs} {idx : Nat} {e : AbsProjEntry}
    {pre suf repl : List AbsProjEntry} {R₁ R₂ : List RegionVar}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx) (hsplit : splitProjRegionsEntry? R₁ R₂ e = some repl)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extShrRetired,
      let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
      let fs' := (F_abs A.id).take idx ++ List.replicate repl.length .none ++ (F_abs A.id).drop (idx + 1)
      let F_abs' := fun id => if id == A.id then fs' else F_abs id
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin Ω' L S slotRes U edges ectx F_abs' shrReqs extShrRetired) :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env' extPin ∗ Ψ env' :=
  sp_proj_pure_wrap_withExtPin extPin fun wit =>
    CharonStateInterpBody_splitProjRegions_withExtPin sc γt γf fr Ω env_exec wit hA huniq hes hlen hsplit
      extPin (hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired)

theorem CharonStateInterp_splitProjRegions
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {A : RegionAbs} {idx : Nat} {e : AbsProjEntry}
    {pre suf repl : List AbsProjEntry} {R₁ R₂ : List RegionVar}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx) (hsplit : splitProjRegionsEntry? R₁ R₂ e = some repl) :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    CharonStateInterp sc γt γf fr Ω env_exec -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env' ∗ Ψ env' :=
  CharonStateInterp_splitProjRegions_withExtPin sc γt γf fr Ω env_exec hA huniq hes hlen hsplit
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ => trivial)

end SplitProjTupleAndRegions

/-! ## Section 2: `splitProjAdt` Soundness -/

section SplitProjAdt

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Soundness of `StateRelStepWithEnv.splitProjAdt` at `CharonStateInterpBody`, preserving 9-field `{extPin}`. -/
theorem CharonStateInterpBody_splitProjAdt_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec env' : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {A : RegionAbs} {idx : Nat} {e : AbsProjEntry} {pre suf repl : List AbsProjEntry}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
    (hsplit : splitProjAdtEntry? krate sc.opaqueAdts 16 e = some repl)
    (_hwrap : splitProjAdtBackWrap krate sc.opaqueAdts sc.ctx A.id e env_exec = pure env')
    (hvals' : env'.vals = env_exec.vals) (hio_eq : env'.innerOrigin = env_exec.innerOrigin)
    (hused_sub : ∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) (hbacks_ne : ∀ bid, bid ≠ A.id → env'.backs bid = env_exec.backs bid)
    (hcoh_proj : ProjSlotTyCoherent Ω → ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => { A with entries := pre ++ repl ++ suf })))
    (hdag_upd :
      let A' : RegionAbs := { A with entries := pre ++ repl ++ suf }
      let fs' := (wit.F_abs A.id).take idx ++ List.replicate repl.length .none ++ (wit.F_abs A.id).drop (idx + 1)
      ⌜A.entries.length = (wit.F_abs A.id).length⌝ -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id) -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env' wit.edges A' fs')
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hExtPin :
      let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
      let fs' := (wit.F_abs A.id).take idx ++ List.replicate repl.length .none ++ (wit.F_abs A.id).drop (idx + 1)
      let F_abs' := fun id => if id == A.id then fs' else wit.F_abs id
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx F_abs' wit.shrReqs wit.extShrRetired) :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω' env', CharonStateInterpBody sc γt γf fr Ω' env' wit' extPin := by
  have h_ex :
      ∃ (σ : SymId), ∃ (ty : SymTy), ∃ (rs : List RegionVar),
      ∃ (fieldTys : List SymTy), ∃ (isLoan : Bool),
        e = (if isLoan then .projLoans σ ty rs else .projBorrows σ ty rs) ∧
        repl = splitProjEntriesForTys isLoan σ rs fieldTys := by
    cases e with
    | projLoans σ ty rs => cases ty with
      | adt _ _ _ _ _ =>
        simp only [splitProjAdtEntry?, Option.bind_eq_some_iff] at hsplit; rcases hsplit with ⟨fieldTys, _, hsp⟩
        split at hsp <;> cases hsp; exact ⟨σ, ⟨_, ⟨rs, ⟨fieldTys, ⟨true, rfl, rfl⟩⟩⟩⟩⟩
      | _ => simp [splitProjAdtEntry?] at hsplit
    | projBorrows σ ty rs => cases ty with
      | adt _ _ _ _ _ =>
        simp only [splitProjAdtEntry?, Option.bind_eq_some_iff] at hsplit; rcases hsplit with ⟨fieldTys, _, hsp⟩
        split at hsp <;> cases hsp; exact ⟨σ, ⟨_, ⟨rs, ⟨fieldTys, ⟨false, rfl, rfl⟩⟩⟩⟩⟩
      | _ => simp [splitProjAdtEntry?] at hsplit
    | _ => simp [splitProjAdtEntry?] at hsplit
  rcases h_ex with ⟨σ, _, rs, fieldTys, isLoan, he_eq, hrepl_eq⟩
  have he_none : (∀ ℓ ty, e ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, e ≠ .borrowMut ℓ v) ∧
      (∀ ℓ snap, e ≠ .loanShr ℓ snap) ∧ (∀ ℓ ty, e ≠ .loanMut ℓ ty) := by
    rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at he_eq <;> subst he_eq <;> exact ⟨by simp, by simp, by simp, by simp⟩
  have hrepl_none : ∀ x ∈ repl, (∀ ℓ ty, x ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, x ≠ .borrowMut ℓ v) ∧
      (∀ ℓ snap, x ≠ .loanShr ℓ snap) ∧ (∀ ℓ ty, x ≠ .loanMut ℓ ty) := fun x hx => by
    rw [hrepl_eq] at hx; simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
    rcases hx with ⟨_, _, h⟩; split at h <;> cases h
    rcases isLoan with _ | _ <;> exact ⟨by simp, by simp, by simp, by simp⟩
  have hsym_repl : ∀ s, (∃ x ∈ repl, x.containsSym s = true) → e.containsSym s = true := fun s ⟨x, hx, hcs⟩ => by
    rw [hrepl_eq] at hx; simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
    rcases hx with ⟨_, _, h⟩; split at h <;> try contradiction
    rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at he_eq h <;> subst he_eq <;> cases h <;> simpa [AbsProjEntry.containsSym] using hcs
  have hsb_repl : ∀ σ', (∃ x ∈ repl, x.containsSymB σ' = true) → e.containsSymB σ' = true := fun σ' ⟨x, hx, hcs⟩ => by
    rw [hrepl_eq] at hx; simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
    rcases hx with ⟨_, _, h⟩; split at h <;> try contradiction
    rcases isLoan with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at he_eq h <;> subst he_eq <;> cases h <;> simpa [AbsProjEntry.containsSymB] using hcs
  have hiff_ent : InterpAbsEntry sc.env wit.L wit.Γ wit.Γ_symB wit.S γt e ⊢@{IProp GF}
      InterpAbsEntries sc.env wit.L wit.Γ wit.Γ_symB wit.S γt repl := by
    have hiff : InterpAbsEntries sc.env wit.L wit.Γ wit.Γ_symB wit.S γt [e] ⊢@{IProp GF}
        InterpAbsEntries sc.env wit.L wit.Γ wit.Γ_symB wit.S γt repl := by
      simpa using (InterpAbsEntries_splitProjAdt sc.env wit.L wit.Γ wit.Γ_symB wit.S γt krate sc.opaqueAdts [] e repl [] hsplit).1
    iintro He; iapply hiff; iapply (InterpAbsEntries_cons ..).mpr; isplitl [He]; { iexact He }
    iapply (InterpAbsEntries_nil ..).mpr; itrivial
  have hpb_all : ∀ (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p (pre ++ repl ++ suf) =
      absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓ_p A.entries := fun L₀ ℓ_p => by
    rw [hes, sc.henv_krate]; exact (absProjBorrowsShrFracSum_splitProjAdt krate sc.opaqueAdts wit.Γ_symB L₀ ℓ_p pre e repl suf hsplit).symm
  exact sp_updateAbsEntries_proj_body_transport_withExtPin sc γt γf fr Ω env_exec env' wit hA huniq hes hlen
    (fun hwf => hwf.stateRelStep (.splitProjAdt hA huniq hes hlen hsplit))
    he_none hrepl_none hsym_repl hsb_repl hiff_ent hpb_all hvals' hio_eq hused_sub hbacks_ne
    (fun _ => hcoh_proj) (fun _ => hdag_upd) extPin hExtPin

theorem CharonStateInterpBody_splitProjAdt
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec env' : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {A : RegionAbs} {idx : Nat} {e : AbsProjEntry} {pre suf repl : List AbsProjEntry}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
    (hsplit : splitProjAdtEntry? krate sc.opaqueAdts 16 e = some repl)
    (hwrap : splitProjAdtBackWrap krate sc.opaqueAdts sc.ctx A.id e env_exec = pure env')
    (hvals' : env'.vals = env_exec.vals) (hio_eq : env'.innerOrigin = env_exec.innerOrigin)
    (hused_sub : ∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) (hbacks_ne : ∀ bid, bid ≠ A.id → env'.backs bid = env_exec.backs bid)
    (hcoh_proj : ProjSlotTyCoherent Ω → ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => { A with entries := pre ++ repl ++ suf })))
    (hdag_upd :
      let A' : RegionAbs := { A with entries := pre ++ repl ++ suf }
      let fs' := (wit.F_abs A.id).take idx ++ List.replicate repl.length .none ++ (wit.F_abs A.id).drop (idx + 1)
      ⌜A.entries.length = (wit.F_abs A.id).length⌝ -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id) -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env' wit.edges A' fs') :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω' env', CharonStateInterpBody sc γt γf fr Ω' env' wit' :=
  CharonStateInterpBody_splitProjAdt_withExtPin sc γt γf fr Ω env_exec env' wit hA huniq hes hlen hsplit
    hwrap hvals' hio_eq hused_sub hbacks_ne hcoh_proj hdag_upd (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ => trivial)

/-- Sealed `CharonStateInterp` wrapper for `StateRelStepWithEnv.splitProjAdt` (`{extPin}`-preserving). -/
theorem CharonStateInterp_splitProjAdt_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec env' : SymExecEnv sc.ctx) {A : RegionAbs} {idx : Nat} {e : AbsProjEntry}
    {pre suf repl : List AbsProjEntry} {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
    (hsplit : splitProjAdtEntry? krate sc.opaqueAdts 16 e = some repl)
    (hwrap : splitProjAdtBackWrap krate sc.opaqueAdts sc.ctx A.id e env_exec = pure env')
    (hvals' : env'.vals = env_exec.vals) (hio_eq : env'.innerOrigin = env_exec.innerOrigin)
    (hused_sub : ∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) (hbacks_ne : ∀ bid, bid ≠ A.id → env'.backs bid = env_exec.backs bid)
    (hcoh_proj : ProjSlotTyCoherent Ω → ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => { A with entries := pre ++ repl ++ suf })))
    (hdag_upd : ∀ wit : CharonStateWit sc γt Ω env_exec,
      let A' : RegionAbs := { A with entries := pre ++ repl ++ suf }
      let fs' := (wit.F_abs A.id).take idx ++ List.replicate repl.length .none ++ (wit.F_abs A.id).drop (idx + 1)
      ⌜A.entries.length = (wit.F_abs A.id).length⌝ -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id) -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env' wit.edges A' fs')
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extShrRetired,
      let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
      let fs' := (F_abs A.id).take idx ++ List.replicate repl.length .none ++ (F_abs A.id).drop (idx + 1)
      let F_abs' := fun id => if id == A.id then fs' else F_abs id
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin Ω' L S slotRes U edges ectx F_abs' shrReqs extShrRetired) :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (splitProjAdtBackWrap krate sc.opaqueAdts sc.ctx A.id e env_exec) Ψ -∗
    |={⊤}=> ∃ env_out, NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env_out extPin ∗ Ψ env_out := by
  intro Ω'; iintro Hst Hpool Hwp; irevert Hwp; rw [hwrap, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
  imod Hwp with Hψ; imodintro; iexists env'; isplitl [Hpool]; { iexact Hpool }
  isplitl [Hst]
  · iapply (CharonStateInterp_elim fun wit =>
      (CharonStateInterpBody_splitProjAdt_withExtPin sc γt γf fr Ω env_exec env' wit hA huniq hes hlen hsplit
        hwrap hvals' hio_eq hused_sub hbacks_ne hcoh_proj (hdag_upd wit) extPin
        (hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired)).trans
        (by iintro ⟨%wit', Hb⟩; iapply (CharonStateInterp_intro wit'); iexact Hb)); iexact Hst
  · iexact Hψ

theorem CharonStateInterp_splitProjAdt
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec env' : SymExecEnv sc.ctx) {A : RegionAbs} {idx : Nat} {e : AbsProjEntry}
    {pre suf repl : List AbsProjEntry} {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
    (hsplit : splitProjAdtEntry? krate sc.opaqueAdts 16 e = some repl)
    (hwrap : splitProjAdtBackWrap krate sc.opaqueAdts sc.ctx A.id e env_exec = pure env')
    (hvals' : env'.vals = env_exec.vals) (hio_eq : env'.innerOrigin = env_exec.innerOrigin)
    (hused_sub : ∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) (hbacks_ne : ∀ bid, bid ≠ A.id → env'.backs bid = env_exec.backs bid)
    (hcoh_proj : ProjSlotTyCoherent Ω → ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => { A with entries := pre ++ repl ++ suf })))
    (hdag_upd : ∀ wit : CharonStateWit sc γt Ω env_exec,
      let A' : RegionAbs := { A with entries := pre ++ repl ++ suf }
      let fs' := (wit.F_abs A.id).take idx ++ List.replicate repl.length .none ++ (wit.F_abs A.id).drop (idx + 1)
      ⌜A.entries.length = (wit.F_abs A.id).length⌝ -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id) -∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env' wit.edges A' fs') :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    CharonStateInterp sc γt γf fr Ω env_exec -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (splitProjAdtBackWrap krate sc.opaqueAdts sc.ctx A.id e env_exec) Ψ -∗
    |={⊤}=> ∃ env_out, NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env_out ∗ Ψ env_out :=
  CharonStateInterp_splitProjAdt_withExtPin sc γt γf fr Ω env_exec env' hA huniq hes hlen hsplit
    hwrap hvals' hio_eq hused_sub hbacks_ne hcoh_proj hdag_upd
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ => trivial)

end SplitProjAdt

/-! ## Section 3a: Shared Write-Hole, Fraction-Sum, Reserve, & `findLoanShr?` Prereqs -/

section SplitProjWritePrereqs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem _root_.Aeneas.Sym.SymHole.write?_locals_eq_of_anon {Ω Ω' : SymState} {u : LLBC.Unnamed} {C : SymValCtx} {w : SymVal}
    (hwrite : (SymHole.anonHole u C).write? Ω w = some Ω') : ∀ {x : LocalId}, Ω'.getLocal? x = Ω.getLocal? x := by
  intro x; simp only [SymHole.write?] at hwrite; cases hg : Ω.getAnon? u <;> simp only [hg] at hwrite <;> try contradiction
  split at hwrite
  · injection hwrite with h'; subst h'; rfl
  · cases hwrite

theorem _root_.Aeneas.Sym.SymHole.write?_anons_eq_of_local {Ω Ω' : SymState} {x : LocalId} {C : SymValCtx} {w : SymVal}
    (hwrite : (SymHole.localHole x C).write? Ω w = some Ω') : ∀ {u : LLBC.Unnamed}, Ω'.getAnon? u = Ω.getAnon? u := by
  intro u; simp only [SymHole.write?] at hwrite; cases hg : Ω.getLocal? x <;> simp only [hg] at hwrite <;> try contradiction
  rename_i slot; cases slot <;> simp only at hwrite <;> try contradiction
  split at hwrite
  · injection hwrite with h'; subst h'; rfl
  · cases hwrite

theorem _root_.Aeneas.Sym.SymVal.containsLoan_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    (C.plug v).containsLoan ℓ = (decide (ℓ ∈ loansInCtx C) || v.containsLoan ℓ) :=
  Aeneas.Sym.containsLoan_plug C v ℓ

theorem _root_.Aeneas.Sym.SymVal.containsLoanShr_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    (C.plug v).containsLoanShr ℓ = (decide (ℓ ∈ shrLoansInCtx C) || v.containsLoanShr ℓ) := by
  apply Bool.eq_iff_iff.mpr; simp only [← mem_shrLoansInVal_iff, mem_shrLoansInVal_plug, Bool.or_eq_true, decide_eq_true_eq]

theorem _root_.Aeneas.Sym.SymVal.containsLoanMut_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    (C.plug v).containsLoanMut ℓ = (decide (ℓ ∈ mutLoansInCtx C) || v.containsLoanMut ℓ) := by
  apply Bool.eq_iff_iff.mpr; simp only [← mem_mutLoansInVal_iff, mem_mutLoansInVal_plug, Bool.or_eq_true, decide_eq_true_eq]

theorem _root_.Aeneas.Sym.SymVal.containsBorrowShrRes_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    (C.plug v).containsBorrowShrRes ℓ = ((C.plug (.bool false)).containsBorrowShrRes ℓ || v.containsBorrowShrRes ℓ) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, ← mem_shrOrResBorrowsInVal_iff,
    mem_shrBorrowsInVal_plug, mem_resBorrowsInVal_plug]
  have h1 : shrBorrowsInVal (.bool false) = [] := by simp [shrBorrowsInVal, collectInVal]
  have h2 : resBorrowsInVal (.bool false) = [] := by simp [resBorrowsInVal, collectInVal]
  rw [h1, h2]; simp only [List.not_mem_nil, or_false]
  exact ⟨fun h => h.elim (fun h => h.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)))
      (fun h => h.elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h))),
    fun h => h.elim (fun h => h.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)))
      (fun h => h.elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h)))⟩

theorem _root_.Aeneas.Sym.AbsProjEntry.containsLoan_of_containsLoanShr {e : AbsProjEntry} {ℓ : LLBC.Loan}
    (h : e.containsLoanShr ℓ = true) : e.containsLoan ℓ = true := by
  cases e <;> simp [AbsProjEntry.containsLoanShr, AbsProjEntry.containsLoan] at h ⊢
  · exact Or.inr (SymVal.containsLoan_of_containsLoanShr h)
  · exact h.imp id SymVal.containsLoan_of_containsLoanShr

theorem _root_.Aeneas.Sym.AbsProjEntry.containsLoan_of_containsBorrowShrRes {e : AbsProjEntry} {ℓ : LLBC.Loan}
    (h : e.containsBorrowShrRes ℓ = true) : e.containsLoan ℓ = true := by
  cases e with
  | borrowShr _ _ => simpa [AbsProjEntry.containsBorrowShrRes, AbsProjEntry.containsLoan] using h
  | borrowMut _ v | loanShr _ v =>
    simp only [AbsProjEntry.containsBorrowShrRes] at h
    simp [AbsProjEntry.containsLoan, SymVal.containsLoan_of_containsBorrowShrRes h]
  | _ => simp [AbsProjEntry.containsBorrowShrRes] at h

theorem sp_valShrFracSum_eq_zero_of_L_ne (o : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) : ∀ (v : SymVal) (F : BorShrFracMap),
      (∀ ℓ, v.containsLoan ℓ = true → L ℓ ≠ ℓ_p) →
      valShrFracSum o L F ℓ_p v = 0 ∧ valResFracSum o L F ℓ_p v = 0 := by
  intro v; induction v using SymVal.ind with
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    intro F hL; have hn := hL ℓ (by simp [SymVal.containsLoan]); simp [valShrFracSum.eq_def, valResFracSum.eq_def, beq_false_of_ne hn]
  | loanShr ℓ snap ih =>
    intro F hL; have ih' := ih F.atInner (fun ℓ' hl => hL ℓ' (by simp [SymVal.containsLoan, hl]))
    exact ⟨by rw [valShrFracSum.eq_def]; dsimp only; split; { rfl }; exact ih'.1,
      by rw [valResFracSum.eq_def]; dsimp only; split; { rfl }; exact ih'.2⟩
  | box _ ih | borrowMut _ _ ih =>
    intro F hL; rw [valShrFracSum.eq_def, valResFracSum.eq_def]; dsimp only; exact ih F.atInner (fun ℓ' hl => hL ℓ' (by simp [SymVal.containsLoan, hl]))
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro F hL; have hl : ∀ f ∈ fs, ∀ F', valShrFracSum o L F' ℓ_p f = 0 ∧ valResFracSum o L F' ℓ_p f = 0 := fun f hf F' =>
      ih f hf F' (fun ℓ' hl => hL ℓ' (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hl⟩))
    rw [valShrFracSum.eq_def, valResFracSum.eq_def]; dsimp only; clear ih hL; constructor
    · generalize (0 : Nat) = k; induction fs generalizing k with | nil => rw [valShrFracSumList.eq_def] | cons g gs ihg => rw [valShrFracSumList.eq_def]; dsimp only; rw [(hl g (.head _) _).1, ihg (fun z hz => hl z (.tail _ hz)) (k + 1), Rat.zero_add]
    · generalize (0 : Nat) = k; induction fs generalizing k with | nil => rw [valResFracSumList.eq_def] | cons g gs ihg => rw [valResFracSumList.eq_def]; dsimp only; rw [(hl g (.head _) _).2, ihg (fun z hz => hl z (.tail _ hz)) (k + 1), Rat.zero_add]
  | _ => intro F _; simp [valShrFracSum.eq_def, valResFracSum.eq_def]

theorem sp_typedValShrFracSum_eq_zero_of_L_ne (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (ℓ_p : LLBC.Loan) : ∀ (v : SymVal) (F : BorShrFracMap) (τ : SymTy),
      (∀ ℓ, v.containsLoan ℓ = true → L ℓ ≠ ℓ_p) → typedValShrFracSum krate L R F ℓ_p v τ = 0 := by
  intro v; induction v using SymVal.ind with
  | borrowShr ℓ _ =>
    intro F τ hL; rw [typedValShrFracSum.eq_def]; dsimp only
    cases ovsStripPatterns τ with | ref _ _ rk => (cases rk with | Mut => rfl | Shared => dsimp only; simp [beq_false_of_ne (hL ℓ (by simp [SymVal.containsLoan]))]) | _ => rfl
  | box inner ih =>
    intro F τ hL; rw [typedValShrFracSum.eq_def]; dsimp only; cases ovsStripPatterns τ <;> dsimp only <;> try rfl
    exact ih _ _ (fun ℓ hl => hL ℓ (by simpa [SymVal.containsLoan] using hl))
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro F τ hL; have hl : ∀ f ∈ fs, ∀ F' τ', typedValShrFracSum krate L R F' ℓ_p f τ' = 0 := fun f hf F' τ' =>
      ih f hf F' τ' (fun ℓ hl => hL ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hl⟩))
    have hl_eq : ∀ k gs τs F₀, (∀ g ∈ gs, ∀ F' τ', typedValShrFracSum krate L R F' ℓ_p g τ' = 0) → typedValShrFracSumList krate L R F₀ ℓ_p k gs τs = 0 := fun k gs => by
      induction gs generalizing k with | nil => intro τs _ _; cases τs <;> rw [typedValShrFracSumList.eq_def] | cons g gs ihg =>
        intro τs F₀ hg; cases τs with | nil => rw [typedValShrFracSumList.eq_def] | cons t ts =>
          rw [typedValShrFracSumList.eq_def]; dsimp only; rw [hg g (.head _) (F₀.atIdx k) t, ihg (k + 1) ts F₀ (fun z hz => hg z (.tail _ hz)), Rat.zero_add]
    rw [typedValShrFracSum.eq_def]; dsimp only; cases ovsStripPatterns τ <;> dsimp only <;> try rfl
    all_goals repeat (first | exact hl_eq 0 fs _ F hl | split | rfl | cases structFieldSymTys? krate _ _ _ _ _ | cases enumVariantFieldSymTys? krate _ _ _ _ _ _ _)
  | _ => intro F τ _; rw [typedValShrFracSum.eq_def]

theorem sp_findLoanShrInVal?_isSome (ℓ : LLBC.Loan) :
    ∀ v : SymVal, v.containsLoanShr ℓ = true → (findLoanShrInVal? ℓ v).isSome = true := by
  intro v hv; induction v using SymVal.ind with
  | loanShr ℓ' snap ih =>
    rw [findLoanShrInVal?]; by_cases he : ℓ' = ℓ
    · simp [he]
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte, Option.isSome_map]
      simp only [SymVal.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hv
      exact ih (hv.resolve_left (Ne.symm he))
  | box _ ih | borrowMut _ _ ih => simpa [findLoanShrInVal?] using ih (by simpa [SymVal.containsLoanShr] using hv)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hv; rcases hv with ⟨f, hf, hcf⟩
    have hl : (findLoanShrInList? ℓ fs).isSome = true := by
      induction fs with | nil => cases hf | cons x xs ixs =>
        simp only [findLoanShrInList?]; rcases List.mem_cons.mp hf with rfl | htl
        · obtain ⟨Cx, hCx⟩ := Option.isSome_iff_exists.mp (ih _ (.head _) hcf); simp [hCx]
        · cases hx : findLoanShrInVal? ℓ x; { simp [ixs (fun g hg => ih g (.tail _ hg)) htl] }; simp
    simpa [findLoanShrInVal?] using hl
  | _ => simp [SymVal.containsLoanShr] at hv

theorem containsLoanShr_of_extract (C : SymValCtx) (v snap : SymVal) {ℓ : LLBC.Loan}
    (h : C.extract? v = some (.loanShr ℓ snap)) : v.containsLoanShr ℓ = true := by
  rw [SymValCtx.extract?_eq_some_iff] at h; subst h
  refine (mem_shrLoansInVal_iff ℓ _).mp (List.count_pos_iff.mp ?_)
  rw [count_shrLoansInVal_plug]
  have h1 : (shrLoansInVal (.loanShr ℓ snap)).count ℓ = 1 + (shrLoansInVal snap).count ℓ := by
    have hp := count_shrLoansInVal_plug (.loanShr ℓ .hole) snap ℓ
    have hc : (shrLoansInCtx (.loanShr ℓ .hole)).count ℓ = 1 := by change ([ℓ]).count ℓ = 1; simp
    rw [SymValCtx.plug, SymValCtx.plug_hole, hc] at hp; exact hp
  omega

theorem sp_extract?_loanShr_unique {ℓ : LLBC.Loan} :
    ∀ (C₁ C₂ : SymValCtx) (v snap₁ snap₂ : SymVal), (shrLoansInVal v).count ℓ ≤ 1 →
      C₁.extract? v = some (.loanShr ℓ snap₁) → C₂.extract? v = some (.loanShr ℓ snap₂) → snap₁ = snap₂ :=
  sp_extract?_loanShr_unique_core

def sp_containsLoanShrSnap (ℓ : LLBC.Loan) (snap : SymVal) : SymVal → Bool
  | .loanShr ℓ' sn => ((ℓ' == ℓ) && (sn == snap)) || sp_containsLoanShrSnap ℓ snap sn
  | .box inner | .borrowMut _ inner => sp_containsLoanShrSnap ℓ snap inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any (fun ⟨f, _⟩ => sp_containsLoanShrSnap ℓ snap f)
  | _ => false

theorem sp_containsLoanShrSnap_plug (ℓ : LLBC.Loan) (snap : SymVal) (C : SymValCtx) (v : SymVal)
    (hnc : C.insideLoanShr = false) :
    sp_containsLoanShrSnap ℓ snap (C.plug v) =
      (sp_containsLoanShrSnap ℓ snap v || sp_containsLoanShrSnap ℓ snap (C.plug (.bool false))) := by
  induction C with
  | hole => simp [SymValCtx.plug, sp_containsLoanShrSnap]
  | box _ ih | borrowMut _ _ ih => simpa [SymValCtx.plug, sp_containsLoanShrSnap] using ih hnc
  | loanShr _ _ _ => simp [SymValCtx.insideLoanShr] at hnc
  | tuple pre inner post ih | variant _ _ _ pre inner post ih | array _ pre inner post ih | slice _ pre inner post ih =>
    rw [Bool.eq_iff_iff]
    simp only [SymValCtx.plug, sp_containsLoanShrSnap, Bool.or_eq_true, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    constructor
    · rintro ⟨x, hx, hcx⟩; rcases List.mem_append.mp hx with hp | hx2
      · right; exact ⟨x, List.mem_append_left _ hp, hcx⟩
      · rcases List.mem_cons.mp hx2 with rfl | hq
        · rw [ih hnc] at hcx; exact (Bool.or_eq_true_iff.mp hcx).imp id (fun h => ⟨inner.plug (.bool false), by simp, h⟩)
        · right; exact ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hq), hcx⟩
    · rintro (hv | ⟨x, hx, hcx⟩)
      · exact ⟨inner.plug v, by simp, by rw [ih hnc]; simp [hv]⟩
      · rcases List.mem_append.mp hx with hp | hx2
        · exact ⟨x, List.mem_append_left _ hp, hcx⟩
        · rcases List.mem_cons.mp hx2 with rfl | hq
          · exact ⟨inner.plug v, by simp, by rw [ih hnc]; simp [hcx]⟩
          · exact ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hq), hcx⟩

theorem sp_containsLoanShrSnap_plug_of_val (ℓ : LLBC.Loan) (snap : SymVal) (C : SymValCtx) (v : SymVal)
    (hv : sp_containsLoanShrSnap ℓ snap v = true) :
    sp_containsLoanShrSnap ℓ snap (C.plug v) = true := by
  induction C with
  | hole => exact hv
  | box _ ih | borrowMut _ _ ih => simpa [SymValCtx.plug, sp_containsLoanShrSnap] using ih
  | loanShr _ _ ih => simp [SymValCtx.plug, sp_containsLoanShrSnap, ih]
  | tuple pre inner post ih | variant _ _ _ pre inner post ih | array _ pre inner post ih | slice _ pre inner post ih =>
    simp only [SymValCtx.plug, sp_containsLoanShrSnap, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨inner.plug v, by simp, ih⟩

theorem sp_exists_extract?_loanShrSnap (ℓ : LLBC.Loan) (snap : SymVal) :
    ∀ v : SymVal, sp_containsLoanShrSnap ℓ snap v = true → ∃ C : SymValCtx, C.extract? v = some (.loanShr ℓ snap) := by
  intro v; induction v using SymVal.ind with
  | loanShr ℓ' sn ih =>
    intro h; simp only [sp_containsLoanShrSnap, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩ | h'
    · exact ⟨.hole, rfl⟩
    · obtain ⟨C, he⟩ := ih h'; exact ⟨.loanShr ℓ' C, by simp [SymValCtx.extract?, he]⟩
  | box _ ih => intro h; obtain ⟨C, he⟩ := ih (by simpa [sp_containsLoanShrSnap] using h); exact ⟨.box C, by simp [SymValCtx.extract?, he]⟩
  | borrowMut ℓ_b _ ih => intro h; obtain ⟨C, he⟩ := ih (by simpa [sp_containsLoanShrSnap] using h); exact ⟨.borrowMut ℓ_b C, by simp [SymValCtx.extract?, he]⟩
  | tuple fs ih =>
    intro h; simp only [sp_containsLoanShrSnap, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    obtain ⟨f, hf, hcf⟩ := h; obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf; obtain ⟨C, he⟩ := ih f hf hcf
    exact ⟨.tuple pre C post, by simp [SymValCtx.extract?, he]⟩
  | variant tyId vid disc fs ih =>
    intro h; simp only [sp_containsLoanShrSnap, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    obtain ⟨f, hf, hcf⟩ := h; obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf; obtain ⟨C, he⟩ := ih f hf hcf
    exact ⟨.variant tyId vid disc pre C post, by simp [SymValCtx.extract?, he]⟩
  | array et fs ih =>
    intro h; simp only [sp_containsLoanShrSnap, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    obtain ⟨f, hf, hcf⟩ := h; obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf; obtain ⟨C, he⟩ := ih f hf hcf
    exact ⟨.array et pre C post, by simp [SymValCtx.extract?, he]⟩
  | slice et fs ih =>
    intro h; simp only [sp_containsLoanShrSnap, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    obtain ⟨f, hf, hcf⟩ := h; obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf; obtain ⟨C, he⟩ := ih f hf hcf
    exact ⟨.slice et pre C post, by simp [SymValCtx.extract?, he]⟩
  | _ => intro h; simp [sp_containsLoanShrSnap] at h

theorem sp_uniqueLoanShr_readTarget {Ω : SymState} {ℓ : LLBC.Loan}
    (huniq : Ω.UniqueLoanDefs) {t₁ t₂ : SymReadTarget} {snap₁ snap₂ : SymVal}
    (ht₁ : t₁.isHoleTarget = true) (ht₂ : t₂.isHoleTarget = true)
    (hr₁ : t₁.read? Ω = some (.loanShr ℓ snap₁)) (hr₂ : t₂.read? Ω = some (.loanShr ℓ snap₂)) :
    snap₁ = snap₂ := by
  have hall := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp huniq ℓ
  rw [SymState.AtMostOneLoanDef, SymState.count_allLoanDefs_eq] at hall
  simp only [count_flatMap_eq_sum] at hall
  have hmem_sum : ∀ {α : Type} (xs : List α) (f : α → Nat) {a : α}, a ∈ xs → f a ≤ (xs.map f).sum := by
    intro α xs f a ha; obtain ⟨p, q, rfl⟩ := List.append_of_mem ha; simp [List.map_append, List.sum_append]; omega
  have h2sum_map : ∀ {α β : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
      (m : Std.ExtTreeMap α β cmp) (cnt : β → Nat) {k₁ k₂ : α} {v₁ v₂ : β},
      k₁ ≠ k₂ → m[k₁]? = some v₁ → m[k₂]? = some v₂ → cnt v₁ + cnt v₂ ≤ (m.toList.map fun p => cnt p.2).sum := by
    intro α β cmp _ _ m cnt k₁ k₂ v₁ v₂ hne h1 h2
    obtain ⟨p, q, hsp⟩ := List.append_of_mem ((Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr h1)
    have hm2 := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr h2; rw [hsp, List.mem_append, List.mem_cons] at hm2
    rcases hm2 with hp | he | hq
    · obtain ⟨a, b, rfl⟩ := List.append_of_mem hp; rw [hsp]; simp [List.map_append, List.sum_append]; omega
    · exact absurd (congrArg Prod.fst he).symm hne
    · obtain ⟨a, b, rfl⟩ := List.append_of_mem hq; rw [hsp]; simp [List.map_append, List.sum_append]; omega
  have hcnt : ∀ (C : SymValCtx) (v s : SymVal), C.extract? v = some (.loanShr ℓ s) → 1 ≤ (shrLoansInVal v).count ℓ :=
    fun C v s h => List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (containsLoanShr_of_extract C v s h))
  have hle_abs_e : ∀ (e : AbsProjEntry) v, e.val? = some v → (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := fun e v hv => by
    cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> simp [shrLoansInAbsEntry] <;> omega
  have hsum_target : ∀ (t : SymReadTarget) (s : SymVal), t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ s) →
      ∃ (kind : Nat), ∃ (key : Nat),
        (kind = 0 → ∃ (v : SymVal), ∃ (C : SymValCtx), Ω.getLocal? key = some (.live v) ∧ C.extract? v = some (.loanShr ℓ s) ∧ (shrLoansInVal v).count ℓ ≤ (Ω.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum) ∧
        (kind = 1 → ∃ (v : SymVal), ∃ (C : SymValCtx), Ω.getAnon? key = some v ∧ C.extract? v = some (.loanShr ℓ s) ∧ (shrLoansInVal v).count ℓ ≤ (Ω.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum) ∧
        (kind = 2 → ∃ (A : RegionAbs), ∃ (idx : Nat), ∃ (e : AbsProjEntry), ∃ (v : SymVal), ∃ (C : SymValCtx), Ω.findAbs? key = some A ∧ A.entries[idx]? = some e ∧ e.val? = some v ∧ C.extract? v = some (.loanShr ℓ s) ∧
          (shrLoansInAbsEntry e).count ℓ ≤ (shrLoansInAbs A).count ℓ ∧ (shrLoansInAbs A).count ℓ ≤ (Ω.abs.map fun B => (shrLoansInAbs B).count ℓ).sum) ∧
        (kind = 0 ∨ kind = 1 ∨ kind = 2) := fun t s ht hr => by
    cases t with
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
    | symHole sh =>
      cases sh with
      | localHole x C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp [hx] at hr; rename_i sl; cases sl <;> simp at hr; rename_i v
        exact ⟨0, ⟨x, ⟨fun _ => ⟨v, ⟨C, hx, hr, by simpa [LocalSlot.shrLoans] using hmem_sum Ω.locals.toList (fun p => p.2.shrLoans.count ℓ) ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)⟩⟩,
          ⟨fun h => by omega, ⟨fun h => by omega, Or.inl rfl⟩⟩⟩⟩⟩
      | anonHole u C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp [hu] at hr; rename_i v
        exact ⟨1, ⟨u, ⟨fun h => by omega, ⟨fun _ => ⟨v, ⟨C, hu, hr, hmem_sum Ω.anons.toList (fun p => (shrLoansInVal p.2).count ℓ) ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)⟩⟩,
          ⟨fun h => by omega, Or.inr (Or.inl rfl)⟩⟩⟩⟩⟩
    | absHole aid idx C =>
      simp only [SymReadTarget.read?] at hr; cases hfa : Ω.findAbs? aid <;> simp [hfa] at hr; rename_i A
      cases he : A.entries[idx]? <;> simp [he] at hr; rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
      refine ⟨2, ⟨aid, ⟨fun h => by omega, ⟨fun h => by omega, ⟨fun _ => ⟨A, ⟨idx, ⟨e, ⟨v, ⟨C, hfa, he, hv, hex, ?_, ?_⟩⟩⟩⟩⟩, Or.inr (Or.inr rfl)⟩⟩⟩⟩⟩
      · dsimp [shrLoansInAbs]; rw [count_flatMap_eq_sum]; exact hmem_sum A.entries (fun e => (shrLoansInAbsEntry e).count ℓ) (List.mem_of_getElem? he)
      · exact hmem_sum Ω.abs (fun B => (shrLoansInAbs B).count ℓ) (List.mem_of_find?_eq_some hfa)
  obtain ⟨k₁, id₁, hl1, ha1, hab1, hk1⟩ := hsum_target t₁ snap₁ ht₁ hr₁; obtain ⟨k₂, id₂, hl2, ha2, hab2, hk2⟩ := hsum_target t₂ snap₂ ht₂ hr₂
  rcases hk1 with rfl | rfl | rfl <;> rcases hk2 with rfl | rfl | rfl
  · obtain ⟨v₁, C₁, hx1, hex1, hs1⟩ := hl1 rfl; obtain ⟨v₂, C₂, hx2, hex2, _⟩ := hl2 rfl
    by_cases he : id₁ = id₂
    · subst he; rw [hx1] at hx2; cases hx2; exact sp_extract?_loanShr_unique C₁ C₂ v₁ snap₁ snap₂ (by omega) hex1 hex2
    · have h2s : (shrLoansInVal v₁).count ℓ + (shrLoansInVal v₂).count ℓ ≤ (Ω.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum :=
        h2sum_map Ω.locals (fun s => s.shrLoans.count ℓ) he hx1 hx2
      have := hcnt C₁ v₁ snap₁ hex1; have := hcnt C₂ v₂ snap₂ hex2; omega
  · obtain ⟨v₁, C₁, _, hex1, hs1⟩ := hl1 rfl; obtain ⟨v₂, C₂, _, hex2, hs2⟩ := ha2 rfl; have := hcnt C₁ v₁ snap₁ hex1; have := hcnt C₂ v₂ snap₂ hex2; omega
  · obtain ⟨v₁, C₁, _, hex1, hs1⟩ := hl1 rfl; obtain ⟨A₂, _, e₂, v₂, C₂, _, _, hv2, hex2, hae2, hsa2⟩ := hab2 rfl; have := hcnt C₁ v₁ snap₁ hex1; have := hcnt C₂ v₂ snap₂ hex2; have := hle_abs_e e₂ v₂ hv2; omega
  · obtain ⟨v₁, C₁, _, hex1, hs1⟩ := ha1 rfl; obtain ⟨v₂, C₂, _, hex2, hs2⟩ := hl2 rfl; have := hcnt C₁ v₁ snap₁ hex1; have := hcnt C₂ v₂ snap₂ hex2; omega
  · obtain ⟨v₁, C₁, hu1, hex1, hs1⟩ := ha1 rfl; obtain ⟨v₂, C₂, hu2, hex2, _⟩ := ha2 rfl
    by_cases he : id₁ = id₂
    · subst he; rw [hu1] at hu2; cases hu2; exact sp_extract?_loanShr_unique C₁ C₂ v₁ snap₁ snap₂ (by omega) hex1 hex2
    · have := h2sum_map Ω.anons (fun v => (shrLoansInVal v).count ℓ) he hu1 hu2; have := hcnt C₁ v₁ snap₁ hex1; have := hcnt C₂ v₂ snap₂ hex2; omega
  · obtain ⟨v₁, C₁, _, hex1, hs1⟩ := ha1 rfl; obtain ⟨A₂, _, e₂, v₂, C₂, _, _, hv2, hex2, hae2, hsa2⟩ := hab2 rfl; have := hcnt C₁ v₁ snap₁ hex1; have := hcnt C₂ v₂ snap₂ hex2; have := hle_abs_e e₂ v₂ hv2; omega
  · obtain ⟨A₁, _, e₁, v₁, C₁, _, _, hv1, hex1, hae1, hsa1⟩ := hab1 rfl; obtain ⟨v₂, C₂, _, hex2, hs2⟩ := hl2 rfl; have := hcnt C₁ v₁ snap₁ hex1; have := hcnt C₂ v₂ snap₂ hex2; have := hle_abs_e e₁ v₁ hv1; omega
  · obtain ⟨A₁, _, e₁, v₁, C₁, _, _, hv1, hex1, hae1, hsa1⟩ := hab1 rfl; obtain ⟨v₂, C₂, _, hex2, hs2⟩ := ha2 rfl; have := hcnt C₁ v₁ snap₁ hex1; have := hcnt C₂ v₂ snap₂ hex2; have := hle_abs_e e₁ v₁ hv1; omega
  · obtain ⟨A₁, idx₁, e₁, v₁, C₁, hfa1, he1, hv1, hex1, hae1, hsa1⟩ := hab1 rfl; obtain ⟨A₂, idx₂, e₂, v₂, C₂, hfa2, he2, hv2, hex2, hae2, hsa2⟩ := hab2 rfl
    have hc1 := hcnt C₁ v₁ snap₁ hex1; have hc2 := hcnt C₂ v₂ snap₂ hex2; have hle1 := hle_abs_e e₁ v₁ hv1; have hle2 := hle_abs_e e₂ v₂ hv2
    by_cases heA : A₁ = A₂
    · subst heA; by_cases hi : idx₁ = idx₂
      · subst hi; rw [he1] at he2; cases he2; rw [hv1] at hv2; cases hv2; exact sp_extract?_loanShr_unique C₁ C₂ v₁ snap₁ snap₂ (by omega) hex1 hex2
      · exfalso
        have htwo : ∀ (xs : List AbsProjEntry) {i₁ i₂ : Nat} {x₁ x₂ : AbsProjEntry}, i₁ ≠ i₂ → xs[i₁]? = some x₁ → xs[i₂]? = some x₂ →
            (shrLoansInAbsEntry x₁).count ℓ + (shrLoansInAbsEntry x₂).count ℓ ≤ (xs.map fun e => (shrLoansInAbsEntry e).count ℓ).sum := fun xs => by
          induction xs with
          | nil => simp
          | cons x xs ih =>
            intro i₁ i₂ x₁ x₂ hne h1 h2; cases i₁ <;> cases i₂ <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at h1 h2
            · exact absurd rfl hne
            · cases h1; have := hmem_sum xs (fun e => (shrLoansInAbsEntry e).count ℓ) (List.mem_of_getElem? h2); simp [List.map_cons, List.sum_cons]; omega
            · cases h2; have := hmem_sum xs (fun e => (shrLoansInAbsEntry e).count ℓ) (List.mem_of_getElem? h1); simp [List.map_cons, List.sum_cons]; omega
            · have := ih (fun h => hne (congrArg Nat.succ h)) h1 h2; simp [List.map_cons, List.sum_cons]; omega
        have h2 := htwo A₁.entries hi he1 he2; rw [← count_flatMap_eq_sum] at h2; change _ ≤ (shrLoansInAbs A₁).count ℓ at h2; omega
    · exfalso; obtain ⟨p, q, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa1)
      have hm2 := List.mem_of_find?_eq_some hfa2; rw [hsp, List.mem_append, List.mem_cons] at hm2
      rcases hm2 with hp | rfl | hq
      · obtain ⟨a, b, rfl⟩ := List.append_of_mem hp; rw [hsp] at hall; simp [List.map_append, List.sum_append] at hall; omega
      · exact heA rfl
      · obtain ⟨a, b, rfl⟩ := List.append_of_mem hq; rw [hsp] at hall; simp [List.map_append, List.sum_append] at hall; omega

theorem sp_exists_extract?_loan (isMut : Bool) (ℓ : LLBC.Loan) :
    ∀ v : SymVal, (if isMut then v.containsLoanMut ℓ else v.containsLoanShr ℓ) = true →
      ∃ (C : SymValCtx), ∃ (w : SymVal), C.extract? v = some w ∧
        (if isMut then ∃ ty : SymTy, w = .loanMut ℓ ty else ∃ snap : SymVal, w = .loanShr ℓ snap) := by
  intro v; induction v using SymVal.ind with
  | loanMut ℓ' ty =>
    intro h; cases isMut
    · simp [SymVal.containsLoanShr] at h
    · simp only [↓reduceIte, SymVal.containsLoanMut, beq_iff_eq] at h; subst h; exact ⟨.hole, .loanMut ℓ ty, rfl, ty, rfl⟩
  | loanShr ℓ' snap ih =>
    intro h; cases isMut
    · simp only [Bool.false_eq_true, ↓reduceIte, SymVal.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h'
      · exact ⟨.hole, .loanShr ℓ snap, rfl, snap, rfl⟩
      · obtain ⟨C, w, hex, hw⟩ := ih h'; exact ⟨.loanShr ℓ' C, w, by simp [SymValCtx.extract?, hex], hw⟩
    · obtain ⟨C, w, hex, hw⟩ := ih (by simpa [SymVal.containsLoanMut] using h); exact ⟨.loanShr ℓ' C, w, by simp [SymValCtx.extract?, hex], hw⟩
  | box _ ih =>
    intro h; obtain ⟨C, w, hex, hw⟩ := ih (by cases isMut <;> simpa [SymVal.containsLoanMut, SymVal.containsLoanShr] using h)
    exact ⟨.box C, w, by simp [SymValCtx.extract?, hex], hw⟩
  | borrowMut ℓ_b _ ih =>
    intro h; obtain ⟨C, w, hex, hw⟩ := ih (by cases isMut <;> simpa [SymVal.containsLoanMut, SymVal.containsLoanShr] using h)
    exact ⟨.borrowMut ℓ_b C, w, by simp [SymValCtx.extract?, hex], hw⟩
  | tuple fs ih =>
    intro h; have hm : ∃ f : SymVal, f ∈ fs ∧ (if isMut then f.containsLoanMut ℓ else f.containsLoanShr ℓ) = true := by
      cases isMut <;> simpa [SymVal.containsLoanMut, SymVal.containsLoanShr] using h
    obtain ⟨f, hf, hcf⟩ := hm; obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf; obtain ⟨C, w, hex, hw⟩ := ih f hf hcf
    exact ⟨.tuple pre C post, w, by simp [SymValCtx.extract?, hex], hw⟩
  | variant tyId vid disc fs ih =>
    intro h; have hm : ∃ f : SymVal, f ∈ fs ∧ (if isMut then f.containsLoanMut ℓ else f.containsLoanShr ℓ) = true := by
      cases isMut <;> simpa [SymVal.containsLoanMut, SymVal.containsLoanShr] using h
    obtain ⟨f, hf, hcf⟩ := hm; obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf; obtain ⟨C, w, hex, hw⟩ := ih f hf hcf
    exact ⟨.variant tyId vid disc pre C post, w, by simp [SymValCtx.extract?, hex], hw⟩
  | array et fs ih =>
    intro h; have hm : ∃ f : SymVal, f ∈ fs ∧ (if isMut then f.containsLoanMut ℓ else f.containsLoanShr ℓ) = true := by
      cases isMut <;> simpa [SymVal.containsLoanMut, SymVal.containsLoanShr] using h
    obtain ⟨f, hf, hcf⟩ := hm; obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf; obtain ⟨C, w, hex, hw⟩ := ih f hf hcf
    exact ⟨.array et pre C post, w, by simp [SymValCtx.extract?, hex], hw⟩
  | slice et fs ih =>
    intro h; have hm : ∃ f : SymVal, f ∈ fs ∧ (if isMut then f.containsLoanMut ℓ else f.containsLoanShr ℓ) = true := by
      cases isMut <;> simpa [SymVal.containsLoanMut, SymVal.containsLoanShr] using h
    obtain ⟨f, hf, hcf⟩ := hm; obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf; obtain ⟨C, w, hex, hw⟩ := ih f hf hcf
    exact ⟨.slice et pre C post, w, by simp [SymValCtx.extract?, hex], hw⟩
  | _ => intro h; cases isMut <;> simp [SymVal.containsLoanMut, SymVal.containsLoanShr] at h

theorem sp_symHoleHosted_write_aux {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal}
    (pred : SymVal → Bool) (isTarget : SymVal → Prop)
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁)
    (hmem_ctx : ∀ (C_r : SymValCtx) v w_s, isTarget w_s → C_r.extract? v = some w_s → pred v = true)
    (hplug_sub : ∀ (C_w : SymValCtx), h.ctx = C_w → pred (C_w.plug w_new) = true → pred (C_w.plug w_old) = true)
    (hex : ∀ v : SymVal, pred v = true → ∃ (C : SymValCtx), ∃ (w : SymVal), C.extract? v = some w ∧ isTarget w)
    (h_s : SymHole) (w_s : SymVal) (hrs : h_s.read? Ω₁ = some w_s) (hw_s : isTarget w_s) :
    ∃ h₀ : SymHole, ∃ w₀ : SymVal, h₀.read? Ω = some w₀ ∧ isTarget w₀ := by
  cases h_s with
  | localHole x C_s =>
    simp only [SymHole.read?] at hrs; cases hx : Ω₁.getLocal? x <;> simp [hx] at hrs
    rename_i s; cases s <;> simp at hrs; rename_i v1; have hc1 := hmem_ctx C_s v1 w_s hw_s hrs
    cases h with
    | anonHole _ _ => rw [SymHole.write?_locals_eq_of_anon hwrite] at hx; exact ⟨.localHole x C_s, w_s, by simp [SymHole.read?, hx, hrs], hw_s⟩
    | localHole x' C' =>
      by_cases hxx : x = x'
      · subst hxx; simp only [SymHole.read?] at hread; cases hx0 : Ω.getLocal? x <;> simp [hx0] at hread
        rename_i s0; cases s0 <;> simp at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
        simp [SymHole.write?, hx0] at hwrite; subst hwrite
        simp [SymState.getLocal?_setLocal_self] at hx; subst hx
        obtain ⟨C₀, w₀, hex₀, hw₀⟩ := hex _ (hplug_sub C' rfl hc1); exact ⟨.localHole x C₀, w₀, by simp [SymHole.read?, hx0, hex₀], hw₀⟩
      · have hx0 : Ω.getLocal? x = some (.live v1) := by
          simp only [SymHole.write?] at hwrite; cases hx' : Ω.getLocal? x' <;> simp [hx'] at hwrite
          rename_i s'; cases s' <;> simp at hwrite; rcases hwrite with ⟨_, rfl⟩
          simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxx)] using hx
        exact ⟨.localHole x C_s, w_s, by simp [SymHole.read?, hx0, hrs], hw_s⟩
  | anonHole u C_s =>
    simp only [SymHole.read?] at hrs; cases hu : Ω₁.getAnon? u <;> simp [hu] at hrs
    rename_i v1; have hc1 := hmem_ctx C_s v1 w_s hw_s hrs
    cases h with
    | localHole _ _ => rw [SymHole.write?_anons_eq_of_local hwrite] at hu; exact ⟨.anonHole u C_s, w_s, by simp [SymHole.read?, hu, hrs], hw_s⟩
    | anonHole u' C' =>
      by_cases huu : u = u'
      · subst huu; simp only [SymHole.read?] at hread; cases hu0 : Ω.getAnon? u <;> simp [hu0] at hread
        rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
        simp [SymHole.write?, hu0] at hwrite; subst hwrite
        simp [SymState.getAnon?_setAnon_self] at hu; subst hu
        obtain ⟨C₀, w₀, hex₀, hw₀⟩ := hex _ (hplug_sub C' rfl hc1); exact ⟨.anonHole u C₀, w₀, by simp [SymHole.read?, hu0, hex₀], hw₀⟩
      · have hu0 : Ω.getAnon? u = some v1 := by
          simp only [SymHole.write?] at hwrite; cases hu' : Ω.getAnon? u' <;> simp [hu'] at hwrite
          rcases hwrite with ⟨_, rfl⟩
          simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hu
        exact ⟨.anonHole u C_s, w_s, by simp [SymHole.read?, hu0, hrs], hw_s⟩

theorem sp_symHoleHostedLoanShr_write_of_sub {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal}
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁)
    (hsub : ∀ ℓ, w_new.containsLoanShr ℓ = true → w_old.containsLoanShr ℓ = true) :
    ∀ ℓ, SymHoleHostedLoanShr Ω₁ ℓ → SymHoleHostedLoanShr Ω ℓ := fun ℓ ⟨h_s, sn, hrs⟩ => by
  obtain ⟨h₀, w₀, hr₀, ⟨sn₀, rfl⟩⟩ := sp_symHoleHosted_write_aux (SymVal.containsLoanShr ℓ) (fun w => ∃ s : SymVal, w = .loanShr ℓ s)
    hread hwrite (fun C_r v w ⟨s, heq⟩ he => by subst heq; rw [SymValCtx.extract?_eq_some_iff] at he; subst he; rw [SymVal.containsLoanShr_plug]; simp [SymVal.containsLoanShr])
    (fun C_w _ hc => by rw [SymVal.containsLoanShr_plug, Bool.or_eq_true] at hc ⊢; exact hc.imp id (hsub ℓ))
    (fun v hv => by obtain ⟨C, w, he, s, rfl⟩ := sp_exists_extract?_loan false ℓ v hv; exact ⟨C, .loanShr ℓ s, he, s, rfl⟩)
    h_s (.loanShr ℓ sn) hrs ⟨sn, rfl⟩
  exact ⟨h₀, sn₀, hr₀⟩

theorem sp_symHoleHostedLoanMut_write_of_sub {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal}
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁)
    (hsub : ∀ ℓ, w_new.containsLoanMut ℓ = true → w_old.containsLoanMut ℓ = true) :
    ∀ ℓ, SymHoleHostedLoanMut Ω₁ ℓ → SymHoleHostedLoanMut Ω ℓ := fun ℓ ⟨h_m, ty_m, hrm⟩ => by
  obtain ⟨h₀, w₀, hr₀, ⟨t₀, rfl⟩⟩ := sp_symHoleHosted_write_aux (SymVal.containsLoanMut ℓ) (fun w => ∃ t : SymTy, w = .loanMut ℓ t)
    hread hwrite (fun C_r v w ⟨t, heq⟩ he => by subst heq; rw [SymValCtx.extract?_eq_some_iff] at he; subst he; rw [SymVal.containsLoanMut_plug]; simp [SymVal.containsLoanMut])
    (fun C_w _ hc => by rw [SymVal.containsLoanMut_plug, Bool.or_eq_true] at hc ⊢; exact hc.imp id (hsub ℓ))
    (fun v hv => by obtain ⟨C, w, he, t, rfl⟩ := sp_exists_extract?_loan true ℓ v hv; exact ⟨C, .loanMut ℓ t, he, t, rfl⟩)
    h_m (.loanMut ℓ ty_m) hrm ⟨ty_m, rfl⟩
  exact ⟨h₀, t₀, hr₀⟩

theorem sp_symHoleHosted_write_single_loanMut {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal} {ℓ : LLBC.Loan}
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁) (hnot : w_new.containsLoanMut ℓ = false) :
    SymHoleHostedLoanMut Ω₁ ℓ → SymHoleHostedLoanMut Ω ℓ := fun ⟨h_m, ty_m, hrm⟩ => by
  obtain ⟨h₀, _, hr₀, ⟨t₀, rfl⟩⟩ := sp_symHoleHosted_write_aux (SymVal.containsLoanMut ℓ) (fun w => ∃ t : SymTy, w = .loanMut ℓ t)
    hread hwrite (fun _ _ _ ⟨t, heq⟩ he => by subst heq; rw [SymValCtx.extract?_eq_some_iff] at he; subst he; rw [SymVal.containsLoanMut_plug]; simp [SymVal.containsLoanMut])
    (fun C_w _ hc => by rw [SymVal.containsLoanMut_plug, Bool.or_eq_true] at hc ⊢; rcases hc with hc | hc; exact Or.inl hc; rw [hnot] at hc; cases hc)
    (fun v hv => by obtain ⟨C, w, he, t, rfl⟩ := sp_exists_extract?_loan true ℓ v hv; exact ⟨C, .loanMut ℓ t, he, t, rfl⟩)
    h_m (.loanMut ℓ ty_m) hrm ⟨ty_m, rfl⟩
  exact ⟨h₀, t₀, hr₀⟩

theorem sp_symHoleHostedLoanShr_write_fwd {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal}
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁)
    (hfwd : ∀ ℓ, w_old.containsLoanShr ℓ = true → w_new.containsLoanShr ℓ = true) :
    ∀ ℓ_r, SymHoleHostedLoanShr Ω ℓ_r → SymHoleHostedLoanShr Ω₁ ℓ_r := fun ℓ_r ⟨h_s, sn, hrs⟩ => by
  cases h_s with
  | localHole x C_s =>
    simp only [SymHole.read?] at hrs; cases hx : Ω.getLocal? x <;> simp [hx] at hrs
    rename_i s; cases s <;> simp at hrs; rename_i v0; have hc0 := containsLoanShr_of_extract C_s v0 sn hrs
    cases h with
    | anonHole _ _ => exact ⟨.localHole x C_s, sn, by simpa [SymHole.read?, SymHole.write?_locals_eq_of_anon hwrite, hx] using hrs⟩
    | localHole x' C' =>
      by_cases hxx : x = x'
      · subst hxx; simp only [SymHole.read?, hx] at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
        simp only [SymHole.write?, hx, SymValCtx.extract?_plug] at hwrite; cases hwrite
        rw [SymVal.containsLoanShr_plug, Bool.or_eq_true] at hc0
        have hcl : (C'.plug w_new).containsLoanShr ℓ_r = true := by rw [SymVal.containsLoanShr_plug, Bool.or_eq_true]; exact hc0.imp id (hfwd ℓ_r)
        obtain ⟨C₁, _, hex₁, s₁, rfl⟩ := sp_exists_extract?_loan false ℓ_r _ hcl
        exact ⟨.localHole x C₁, s₁, by simp only [SymHole.read?, SymState.getLocal?_setLocal_self, hex₁]⟩
      · exact ⟨.localHole x C_s, sn, by
          simp only [SymHole.write?] at hwrite; cases hx' : Ω.getLocal? x' <;> simp [hx'] at hwrite
          rename_i s'; cases s' <;> simp at hwrite; rcases hwrite with ⟨_, rfl⟩
          simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxx), hx] using hrs⟩
  | anonHole u C_s =>
    simp only [SymHole.read?] at hrs; cases hu : Ω.getAnon? u <;> simp [hu] at hrs; rename_i v0; have hc0 := containsLoanShr_of_extract C_s v0 sn hrs
    cases h with
    | localHole _ _ => exact ⟨.anonHole u C_s, sn, by simpa [SymHole.read?, SymHole.write?_anons_eq_of_local hwrite, hu] using hrs⟩
    | anonHole u' C' =>
      by_cases huu : u = u'
      · subst huu; simp only [SymHole.read?, hu] at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
        simp only [SymHole.write?, hu, SymValCtx.extract?_plug] at hwrite; cases hwrite
        rw [SymVal.containsLoanShr_plug, Bool.or_eq_true] at hc0
        have hcl : (C'.plug w_new).containsLoanShr ℓ_r = true := by rw [SymVal.containsLoanShr_plug, Bool.or_eq_true]; exact hc0.imp id (hfwd ℓ_r)
        obtain ⟨C₁, _, hex₁, s₁, rfl⟩ := sp_exists_extract?_loan false ℓ_r _ hcl
        exact ⟨.anonHole u C₁, s₁, by simp only [SymHole.read?, SymState.getAnon?_setAnon_self, hex₁]⟩
      · exact ⟨.anonHole u C_s, sn, by
          simp only [SymHole.write?] at hwrite; cases hu' : Ω.getAnon? u' <;> simp [hu'] at hwrite
          rcases hwrite with ⟨_, rfl⟩
          simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu), hu] using hrs⟩

theorem sp_symHoleHostedLoanShr_write_fwd_snap {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal}
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁)
    (hns : h.insideLoanShr = false)
    (hfwd : ∀ ℓ sn, (∃ C_r : SymValCtx, C_r.extract? w_old = some (.loanShr ℓ sn)) → ∃ C_w : SymValCtx, C_w.extract? w_new = some (.loanShr ℓ sn)) :
    ∀ ℓ_r sn, (∃ h_s : SymHole, h_s.read? Ω = some (.loanShr ℓ_r sn)) →
      ∃ h_s' : SymHole, h_s'.read? Ω₁ = some (.loanShr ℓ_r sn) := fun ℓ_r sn ⟨h_s, hrs⟩ => by
  cases h_s with
  | localHole x C_s =>
    simp only [SymHole.read?] at hrs; cases hx : Ω.getLocal? x <;> simp [hx] at hrs
    rename_i s; cases s <;> simp at hrs; rename_i v0
    cases h with
    | anonHole _ _ => exact ⟨.localHole x C_s, by simpa [SymHole.read?, SymHole.write?_locals_eq_of_anon hwrite, hx] using hrs⟩
    | localHole x' C' =>
      by_cases hxx : x = x'
      · subst hxx; simp only [SymHole.read?, hx] at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
        simp only [SymHole.write?, hx, SymValCtx.extract?_plug] at hwrite; cases hwrite
        have hnc : C'.insideLoanShr = false := hns
        have hc0 : sp_containsLoanShrSnap ℓ_r sn (C'.plug w_old) = true := by
          rw [SymValCtx.extract?_eq_some_iff.mp hrs]
          exact sp_containsLoanShrSnap_plug_of_val ℓ_r sn C_s (.loanShr ℓ_r sn) (by simp [sp_containsLoanShrSnap])
        rw [sp_containsLoanShrSnap_plug ℓ_r sn C' w_old hnc, Bool.or_eq_true] at hc0
        have hcl : sp_containsLoanShrSnap ℓ_r sn (C'.plug w_new) = true := by
          rw [sp_containsLoanShrSnap_plug ℓ_r sn C' w_new hnc, Bool.or_eq_true]
          exact hc0.imp (fun hw => let ⟨Cw, hCw⟩ := sp_exists_extract?_loanShrSnap ℓ_r sn w_old hw
            let ⟨C₂, hC₂⟩ := hfwd ℓ_r sn ⟨Cw, hCw⟩
            SymValCtx.extract?_eq_some_iff.mp hC₂ ▸ sp_containsLoanShrSnap_plug_of_val ℓ_r sn C₂ (.loanShr ℓ_r sn) (by simp [sp_containsLoanShrSnap])) id
        obtain ⟨C₁, hex₁⟩ := sp_exists_extract?_loanShrSnap ℓ_r sn _ hcl
        exact ⟨.localHole x C₁, by simp only [SymHole.read?, SymState.getLocal?_setLocal_self, hex₁]⟩
      · exact ⟨.localHole x C_s, by
          simp only [SymHole.write?] at hwrite; cases hx' : Ω.getLocal? x' <;> simp [hx'] at hwrite
          rename_i s'; cases s' <;> simp at hwrite; rcases hwrite with ⟨_, rfl⟩
          simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxx), hx] using hrs⟩
  | anonHole u C_s =>
    simp only [SymHole.read?] at hrs; cases hu : Ω.getAnon? u <;> simp [hu] at hrs; rename_i v0
    cases h with
    | localHole _ _ => exact ⟨.anonHole u C_s, by simpa [SymHole.read?, SymHole.write?_anons_eq_of_local hwrite, hu] using hrs⟩
    | anonHole u' C' =>
      by_cases huu : u = u'
      · subst huu; simp only [SymHole.read?, hu] at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
        simp only [SymHole.write?, hu, SymValCtx.extract?_plug] at hwrite; cases hwrite
        have hnc : C'.insideLoanShr = false := hns
        have hc0 : sp_containsLoanShrSnap ℓ_r sn (C'.plug w_old) = true := by
          rw [SymValCtx.extract?_eq_some_iff.mp hrs]
          exact sp_containsLoanShrSnap_plug_of_val ℓ_r sn C_s (.loanShr ℓ_r sn) (by simp [sp_containsLoanShrSnap])
        rw [sp_containsLoanShrSnap_plug ℓ_r sn C' w_old hnc, Bool.or_eq_true] at hc0
        have hcl : sp_containsLoanShrSnap ℓ_r sn (C'.plug w_new) = true := by
          rw [sp_containsLoanShrSnap_plug ℓ_r sn C' w_new hnc, Bool.or_eq_true]
          exact hc0.imp (fun hw => let ⟨Cw, hCw⟩ := sp_exists_extract?_loanShrSnap ℓ_r sn w_old hw
            let ⟨C₂, hC₂⟩ := hfwd ℓ_r sn ⟨Cw, hCw⟩
            SymValCtx.extract?_eq_some_iff.mp hC₂ ▸ sp_containsLoanShrSnap_plug_of_val ℓ_r sn C₂ (.loanShr ℓ_r sn) (by simp [sp_containsLoanShrSnap])) id
        obtain ⟨C₁, hex₁⟩ := sp_exists_extract?_loanShrSnap ℓ_r sn _ hcl
        exact ⟨.anonHole u C₁, by simp only [SymHole.read?, SymState.getAnon?_setAnon_self, hex₁]⟩
      · exact ⟨.anonHole u C_s, by
          simp only [SymHole.write?] at hwrite; cases hu' : Ω.getAnon? u' <;> simp [hu'] at hwrite
          rcases hwrite with ⟨_, rfl⟩
          simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu), hu] using hrs⟩

theorem sp_findLoanShr?_write_pushAbs
    {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal} {As : List RegionAbs}
    (huniq_orig : Ω.UniqueLoanDefs)
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁)
    (hns : h.insideLoanShr = false)
    (hlook_fwd : ∀ ℓ (snap : SymVal),
      (∃ C_r : SymValCtx, C_r.extract? w_old = some (.loanShr ℓ snap)) →
      ∃ C_w : SymValCtx, C_w.extract? w_new = some (.loanShr ℓ snap))
    (hlook_rev : ∀ ℓ (snap : SymVal), (findLoanShr? Ω ℓ).isSome = true →
      (∃ C_r : SymValCtx, C_r.extract? w_new = some (.loanShr ℓ snap)) →
      ∃ C_w : SymValCtx, C_w.extract? w_old = some (.loanShr ℓ snap))
    (hAs_no_ls : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ ℓ, e.containsLoanShr ℓ = false) :
    ∀ ℓ t snap, findLoanShr? Ω ℓ = some t → t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      ∃ t' : SymReadTarget, findLoanShr? (Ω₁.pushAbsList As) ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? (Ω₁.pushAbsList As) = some (.loanShr ℓ snap) := by
  intro ℓ t snap hfind₀ ht hr; let Ω' := Ω₁.pushAbsList As
  have hfl_any : ∀ (C : SymValCtx), C.insideLoanShr = false → ((findLoanShrInVal? ℓ w_old).isSome = true → (findLoanShrInVal? ℓ w_new).isSome = true) →
      (findLoanShrInVal? ℓ (C.plug w_old)).isSome = true → (findLoanShrInVal? ℓ (C.plug w_new)).isSome = true := fun C hnc himp hpo => by
    induction C with
    | hole => exact himp hpo
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hnc
    | box C ih | borrowMut _ C ih => simp only [SymValCtx.plug, findLoanShrInVal?, Option.isSome_map] at hpo ih ⊢; exact ih hnc hpo
    | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
      have hlist : ∀ (p q : List SymVal) {u₁ u₂ : SymVal}, ((findLoanShrInVal? ℓ u₁).isSome = true → (findLoanShrInVal? ℓ u₂).isSome = true) →
          (findLoanShrInList? ℓ (p ++ u₁ :: q)).isSome = true → (findLoanShrInList? ℓ (p ++ u₂ :: q)).isSome = true := fun p q u₁ u₂ hu hp1 => by
        induction p with
        | nil =>
          simp only [List.nil_append, findLoanShrInList?] at hp1 ⊢; cases hx1 : findLoanShrInVal? ℓ u₁ <;> simp only [hx1] at hp1
          · cases hx2 : findLoanShrInVal? ℓ u₂; { simpa using hp1 }; simp
          · obtain ⟨_, h2⟩ := Option.isSome_iff_exists.mp (hu (by simp [hx1])); simp [h2]
        | cons x xs ixp =>
          simp only [List.cons_append, findLoanShrInList?] at hp1 ⊢; cases hx : findLoanShrInVal? ℓ x <;> simp only [hx] at hp1 ⊢
          · simp only [Option.isSome_map] at hp1 ⊢; exact ixp hp1
          · rfl
      simp only [SymValCtx.plug, findLoanShrInVal?, Option.isSome_map] at hpo ⊢; exact hlist pre post (ih hnc) hpo
  have himp_w : (findLoanShrInVal? ℓ w_old).isSome = true → (findLoanShrInVal? ℓ w_new).isSome = true := fun ho => by
    obtain ⟨Cw, hCw⟩ := Option.isSome_iff_exists.mp ho; obtain ⟨snw, hexw⟩ := findLoanShrInVal?_sound ℓ w_old Cw hCw
    obtain ⟨C', hex'⟩ := hlook_fwd ℓ snw ⟨Cw, hexw⟩; exact sp_findLoanShrInVal?_isSome ℓ w_new (containsLoanShr_of_extract C' w_new snw hex')
  have hst_none : Ω.getStaticLoan? ℓ = none := by
    have hall := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp huniq_orig ℓ
    rw [SymState.AtMostOneLoanDef, SymState.count_allLoanDefs_eq] at hall; simp only [count_flatMap_eq_sum] at hall
    cases hst : Ω.getStaticLoan? ℓ with | none => rfl | some st =>
      exfalso
      cases t with
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
      | symHole sh =>
        cases sh with
        | localHole x C =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp [hx] at hr; rename_i s; cases s <;> simp at hr; rename_i v
          have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (containsLoanShr_of_extract C v snap hr))
          obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx); rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hall; simp [LocalSlot.shrLoans, hst] at hall; omega
        | anonHole u C =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp [hu] at hr; rename_i v
          have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (containsLoanShr_of_extract C v snap hr))
          obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu); rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hall; simp [hst] at hall; omega
      | absHole aid idx C =>
        simp only [SymReadTarget.read?] at hr; cases hfa : Ω.findAbs? aid <;> simp [hfa] at hr; rename_i A
        cases he : A.entries[idx]? <;> simp [he] at hr; rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
        have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (containsLoanShr_of_extract C v snap hex))
        obtain ⟨a1, b1, hsp1⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa); obtain ⟨a2, b2, hsp2⟩ := List.append_of_mem (List.mem_of_getElem? he)
        have hle : (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := by cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> simp [shrLoansInAbsEntry] <;> omega
        simp only [hsp1, List.map_append, List.map_cons, List.sum_append, List.sum_cons, shrLoansInAbs, count_flatMap_eq_sum, hsp2, hst, Option.isSome_some, ↓reduceIte] at hall; omega
  have hfin : (findLoanShr? Ω' ℓ).isSome = true := by
    have hex_loc_an :
        (∃ (x : LocalId), ∃ (v : SymVal), ∃ (C : SymValCtx), Ω'.getLocal? x = some (.live v) ∧ findLoanShrInVal? ℓ v = some C) ∨
        (∃ (u : LLBC.Unnamed), ∃ (v : SymVal), ∃ (C : SymValCtx), Ω'.getAnon? u = some v ∧ findLoanShrInVal? ℓ v = some C) ∨
        (∃ (aid : AbsId), ∃ (idx : Nat), ∃ (C : SymValCtx), t = .absHole aid idx C) := by
      cases t with
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
      | absHole aid idx C => exact Or.inr (Or.inr ⟨aid, idx, C, rfl⟩)
      | symHole sh =>
        cases sh with
        | localHole x C =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp [hx] at hr; rename_i s; cases s <;> simp at hr; rename_i v
          have hl_is := sp_findLoanShrInVal?_isSome ℓ v (containsLoanShr_of_extract C v snap hr); cases h with
          | anonHole _ _ =>
            obtain ⟨C₁, hC₁⟩ := Option.isSome_iff_exists.mp hl_is
            have hx' : Ω'.getLocal? x = some (.live v) := by
              change Ω₁.getLocal? x = some (.live v); rw [SymHole.write?_locals_eq_of_anon hwrite]; exact hx
            exact Or.inl ⟨x, v, C₁, hx', hC₁⟩
          | localHole x' C' =>
            by_cases hxx : x = x'
            · subst hxx; simp only [SymHole.read?, hx] at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
              simp only [SymHole.write?, hx, SymValCtx.extract?_plug] at hwrite; cases hwrite; obtain ⟨C₁, hC₁⟩ := Option.isSome_iff_exists.mp (hfl_any C' hns himp_w hl_is)
              exact Or.inl ⟨x, C'.plug w_new, C₁, SymState.getLocal?_setLocal_self _ _ _, hC₁⟩
            · obtain ⟨C₁, hC₁⟩ := Option.isSome_iff_exists.mp hl_is; simp only [SymHole.write?] at hwrite; cases hx0 : Ω.getLocal? x' <;> simp [hx0] at hwrite
              rename_i s0; cases s0 <;> simp at hwrite; rcases hwrite with ⟨_, rfl⟩
              have hx' : Ω'.getLocal? x = some (.live v) := by
                change (Ω.setLocal x' _).getLocal? x = some (.live v)
                rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxx)]; exact hx
              exact Or.inl ⟨x, v, C₁, hx', hC₁⟩
        | anonHole u C =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp [hu] at hr; rename_i v
          have hl_is := sp_findLoanShrInVal?_isSome ℓ v (containsLoanShr_of_extract C v snap hr); cases h with
          | localHole _ _ =>
            obtain ⟨C₁, hC₁⟩ := Option.isSome_iff_exists.mp hl_is
            have hu' : Ω'.getAnon? u = some v := by
              change Ω₁.getAnon? u = some v; rw [SymHole.write?_anons_eq_of_local hwrite]; exact hu
            exact Or.inr (Or.inl ⟨u, v, C₁, hu', hC₁⟩)
          | anonHole u' C' =>
            by_cases huu : u = u'
            · subst huu; simp only [SymHole.read?, hu] at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
              simp only [SymHole.write?, hu, SymValCtx.extract?_plug] at hwrite; cases hwrite; obtain ⟨C₁, hC₁⟩ := Option.isSome_iff_exists.mp (hfl_any C' hns himp_w hl_is)
              exact Or.inr (Or.inl ⟨u, C'.plug w_new, C₁, SymState.getAnon?_setAnon_self _ _ _, hC₁⟩)
            · obtain ⟨C₁, hC₁⟩ := Option.isSome_iff_exists.mp hl_is; simp only [SymHole.write?] at hwrite; cases hu0 : Ω.getAnon? u' <;> simp [hu0] at hwrite
              rcases hwrite with ⟨_, rfl⟩
              have hu' : Ω'.getAnon? u = some v := by
                change (Ω.setAnon u' _).getAnon? u = some v
                rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)]; exact hu
              exact Or.inr (Or.inl ⟨u, v, C₁, hu', hC₁⟩)
    unfold findLoanShr?
    split; { rfl }
    split; { rfl }
    split; { rfl }
    exfalso
    rcases hex_loc_an with ⟨x, v, C, hx, hC⟩ | ⟨u, v, C, hu, hC⟩ | ⟨aid, idx, C, rfl⟩
    · have h1 := List.findSome?_eq_none_iff.mp (by assumption : _ = none) (x, LocalSlot.live v) ((Ω'.getLocal?_eq_some_iff_mem_toList x (LocalSlot.live v)).mp hx); simp [hx, hC] at h1
    · have h2 := List.findSome?_eq_none_iff.mp (by assumption : _ = none) (u, v) ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu); simp [hu, hC] at h2
    · rename_i hnone_abs
      have hfm_mem : ∀ {α β : Type} {xs : List α} {f : α → Option β} {b : β}, xs.findSome? f = some b → ∃ a ∈ xs, f a = some b := by
        intro α β xs f b hf; induction xs with | nil => simp at hf | cons a xs ih =>
          simp only [List.findSome?_cons] at hf; cases hfa : f a with | some y => simp [hfa] at hf; exact ⟨a, .head _, hf ▸ hfa⟩ | none => simp [hfa] at hf; obtain ⟨x, hx, hfx⟩ := ih hf; exact ⟨x, .tail _ hx, hfx⟩
      have hf0 := hfind₀; unfold findLoanShr? at hf0
      split at hf0
      · rename_i t₁ hl0; injection hf0 with h'; subst h'; obtain ⟨⟨x, _⟩, _, hfx⟩ := hfm_mem hl0
        cases hx : Ω.getLocal? x <;> simp [hx] at hfx; rename_i sl; cases sl <;> simp at hfx
      · split at hf0
        · rename_i t₂ ha0; injection hf0 with h'; subst h'; obtain ⟨⟨u, _⟩, _, hfu⟩ := hfm_mem ha0
          cases hu : Ω.getAnon? u <;> simp [hu] at hfu
        · split at hf0
          · rename_i t₃ hab0; obtain ⟨A, hA_mem, hfA⟩ := hfm_mem hab0
            have hA_mem' : A ∈ Ω'.abs := by simp [Ω', SymState.pushAbsList, SymHole.write?_abs_eq hwrite, hA_mem]
            have hfa_eq : Ω'.findAbs? A.id = Ω.findAbs? A.id := by
              dsimp only [Ω', SymState.pushAbsList, SymState.findAbs?]; rw [List.find?_append, SymHole.write?_abs_eq hwrite]
              obtain ⟨A₀, hA₀⟩ := Option.isSome_iff_exists.mp ((List.find?_isSome (p := fun A₁ => A₁.id == A.id)).mpr ⟨A, hA_mem, beq_self_eq_true _⟩)
              rw [hA₀]; rfl
            have h3 := List.findSome?_eq_none_iff.mp hnone_abs A hA_mem'
            rw [hfa_eq] at h3; rw [h3] at hfA; cases hfA
          · simp [hst_none] at hf0
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hfin; rcases findLoanShr?_sound ht' with ⟨ht'_hole, snap', hr'⟩ | ⟨_, hstat', _⟩
  · have hread_Ω : ∃ t₀ : SymReadTarget, t₀.isHoleTarget = true ∧ t₀.read? Ω = some (.loanShr ℓ snap') := by
      cases t' with
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht'_hole
      | symHole h' =>
        have hr₁ : h'.read? Ω₁ = some (.loanShr ℓ snap') := by cases h' <;> simpa [SymReadTarget.read?, SymHole.read?, Ω', SymState.pushAbsList, SymState.getLocal?, SymState.getAnon?] using hr'
        obtain ⟨h₀, _, hr₀, rfl⟩ := sp_symHoleHosted_write_aux (sp_containsLoanShrSnap ℓ snap') (fun w => w = .loanShr ℓ snap') hread hwrite
          (fun _ _ _ heq hex => by subst heq; rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex; exact sp_containsLoanShrSnap_plug_of_val ℓ snap' _ _ (by simp [sp_containsLoanShrSnap]))
          (fun C_w hctx hc => by
            have hnc : C_w.insideLoanShr = false := by rw [← hctx]; cases h <;> exact hns
            rw [sp_containsLoanShrSnap_plug ℓ snap' C_w w_new hnc] at hc
            rw [sp_containsLoanShrSnap_plug ℓ snap' C_w w_old hnc]
            rcases Bool.or_eq_true_iff.mp hc with hw | hc'
            · obtain ⟨Cw, hexw⟩ := sp_exists_extract?_loanShrSnap ℓ snap' w_new hw
              obtain ⟨C₀, hex₀⟩ := hlook_rev ℓ snap' (by simp [hfind₀]) ⟨Cw, hexw⟩
              rw [SymValCtx.extract?_eq_some_iff] at hex₀; rw [hex₀]
              exact Bool.or_eq_true_iff.mpr (Or.inl (sp_containsLoanShrSnap_plug_of_val ℓ snap' C₀ (.loanShr ℓ snap') (by simp [sp_containsLoanShrSnap])))
            · exact Bool.or_eq_true_iff.mpr (Or.inr hc'))
          (fun v hv => by obtain ⟨C, hex⟩ := sp_exists_extract?_loanShrSnap ℓ snap' v hv; exact ⟨C, .loanShr ℓ snap', hex, rfl⟩) h' (.loanShr ℓ snap') hr₁ rfl
        exact ⟨.symHole h₀, rfl, hr₀⟩
      | absHole aid idx C =>
        simp only [SymReadTarget.read?] at hr'; cases hfa : Ω'.findAbs? aid <;> simp [hfa] at hr'; rename_i A'
        cases he : A'.entries[idx]? <;> simp [he] at hr'; rename_i e'
        have hA_orig : Ω.findAbs? aid = some A' := by
          dsimp only [Ω', SymState.pushAbsList, SymState.findAbs?] at hfa; rw [List.find?_append] at hfa
          cases hfa1 : Ω₁.abs.find? (fun X => X.id == aid) with
          | none =>
            rw [hfa1] at hfa; simp only [Option.none_or] at hfa; have hm := List.mem_of_find?_eq_some hfa; have he_m := List.mem_of_getElem? he
            simp only [Option.bind_eq_some_iff] at hr'; rcases hr' with ⟨v, hv, hex⟩
            have hc : e'.containsLoanShr ℓ = true := by
              have hvs := containsLoanShr_of_extract C v snap' hex
              cases e' <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> simpa [AbsProjEntry.containsLoanShr, SymVal.containsLoanShr] using hvs
            exact absurd (hAs_no_ls A' hm e' he_m ℓ) (by simp [hc])
          | some _ => rw [hfa1] at hfa; cases hfa; simpa [SymState.findAbs?, SymHole.write?_abs_eq hwrite] using hfa1
        exact ⟨.absHole aid idx C, rfl, by simpa [SymReadTarget.read?, hA_orig, he] using hr'⟩
    obtain ⟨t₀, ht₀, hr₀⟩ := hread_Ω; have hsn_eq := sp_uniqueLoanShr_readTarget huniq_orig ht₀ ht hr₀ hr; subst hsn_eq; exact ⟨t', ht', ht'_hole, hr'⟩
  · exfalso; have hs_eq : Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := by simp [SymState.getStaticLoan?, Ω', SymState.pushAbsList, SymHole.write?_staticLoans_eq hwrite]
    rw [hs_eq, hst_none] at hstat'; cases hstat'

theorem sp_evalSymVal_congr_findLoanShr_stat {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
    (hvals : Γ₁ = Γ₂) (hstat : Ω₂.staticLoans = Ω₁.staticLoans)
    (hfind : ∀ ℓ t snap, findLoanShr? Ω₁ ℓ = some t → t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t' : SymReadTarget, findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ snap)) :
    ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ₁ v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ v τ a := by
  subst hvals; intro v τ a hev
  exact EvalSymVal.rec
    (motive_1 := fun v τ a _ => EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₁ v τ a)
    (motive_2 := fun vs el as' _ => EvalSymValList krate opaqueAdts ctx sglobSig Ω₂ Γ₁ vs el as')
    (motive_3 := fun vs τs tup _ => EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₂ Γ₁ vs τs tup)
    (fun b => .bool b) (fun uty n u hu => .uint uty n u hu) (fun ity n i hi => .sint ity n i hi)
    (fun c => .char c) (fun hfp heq => .fnDef hfp heq) (fun hty heq => .boxDerefPtr hty heq)
    (fun hg hty heq => .sym hg hty heq) (fun hg hty heq => .symB hg hty heq)
    (fun hg hty heq => .symSliceAsArray hg hty heq) (fun hg hty heq => .symBSliceAsArray hg hty heq)
    (fun _ ih => .box ih) (fun _ ih => .borrowMut ih)
    (fun hf ht hr _ ih => let ⟨_, hf', ht', hr'⟩ := hfind _ _ _ hf ht hr; .borrowShrLocal hf' ht' hr' ih)
    (fun hf ht hr _ ih => let ⟨_, hf', ht', hr'⟩ := hfind _ _ _ hf ht hr; .borrowRes hf' ht' hr' ih)
    (fun hs hl hty heq => .borrowShrStatic hs hl hty heq)
    (fun hs hnot hget hty heq => .borrowShrDynStatic (by simpa [SymState.getStaticLoan?, hstat] using hs) hnot hget hty heq)
    (fun _ ih => .loanShr ih) (fun hty hlen _ ih => .array hty hlen ih) (fun hty _ ih => .slice hty ih)
    (fun hty _ ih => .arrayAsSlice hty ih) (fun hty hlen _ ih => .sliceAsArray hty hlen ih)
    (fun _ heq ha ih => .tuple ih heq ha) (fun _ heq ih => .pattern ih heq)
    (fun hfl _ hpk ih => .structAdt hfl ih hpk) (fun hfl _ hpk ih => .enumAdt hfl ih hpk)
    (fun elemTy => .nil elemTy) (fun _ _ ih1 ih2 => .cons ih1 ih2)
    .nil (fun _ ih => .single ih) (fun _ _ ih1 ih2 => .cons ih1 ih2) hev

theorem sp_evalSymVal_write_pushAbs
    {krate : Crate} {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Γ₁ Γ₂ : SymValEnv ctx} {Ω Ω₁ : SymState} {As : List RegionAbs}
    (hvals : Γ₁ = Γ₂)
    (hstat : (Ω₁.pushAbsList As).staticLoans = Ω.staticLoans)
    (hfind : ∀ ℓ t snap, findLoanShr? Ω ℓ = some t → t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      ∃ t' : SymReadTarget, findLoanShr? (Ω₁.pushAbsList As) ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? (Ω₁.pushAbsList As) = some (.loanShr ℓ snap)) :
    ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ₁ v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω₁.pushAbsList As) Γ₂ v τ a :=
  sp_evalSymVal_congr_findLoanShr_stat hvals hstat hfind

theorem sp_containsSymB_plug_iff (σ : SymId) (C : SymValCtx) (w : SymVal) :
    (C.plug w).containsSymB σ = true ↔ w.containsSymB σ = true ∨ (C.plug (.bool false)).containsSymB σ = true := by
  induction C with
  | hole => simp [SymValCtx.plug, SymVal.containsSymB]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, SymVal.containsSymB] using ih
  | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
    simp only [SymValCtx.plug, SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨x, (hp | rfl | hq), hx⟩
      · exact Or.inr ⟨x, Or.inl hp, hx⟩
      · exact (ih.mp hx).imp id (fun h => ⟨_, Or.inr (Or.inl rfl), h⟩)
      · exact Or.inr ⟨x, Or.inr (Or.inr hq), hx⟩
    · rintro (hw | ⟨x, (hp | rfl | hq), hx⟩)
      · exact ⟨_, Or.inr (Or.inl rfl), ih.mpr (Or.inl hw)⟩
      · exact ⟨x, Or.inl hp, hx⟩
      · exact ⟨_, Or.inr (Or.inl rfl), ih.mpr (Or.inr hx)⟩
      · exact ⟨x, Or.inr (Or.inr hq), hx⟩

theorem sp_containsSymB_plug (C : SymValCtx) (v w : SymVal) {σ : SymId}
    (hv : v.containsSymB σ = true → w.containsSymB σ = true)
    (h : (C.plug v).containsSymB σ = true) : (C.plug w).containsSymB σ = true :=
  (sp_containsSymB_plug_iff σ C w).mpr (((sp_containsSymB_plug_iff σ C v).mp h).imp hv id)

theorem sp_symHole_loc_an_sub_of_write {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal}
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁)
    (p : SymVal → Bool) (hp_plug : ∀ (C : SymValCtx) (w : SymVal), p (C.plug w) = true ↔ p w = true ∨ p (C.plug (.bool false)) = true)
    (himp : p w_new = true → p w_old = true) :
    (∀ x v, Ω₁.getLocal? x = some (.live v) → p v = true → ∃ (x₀ : LocalId), ∃ (v₀ : SymVal), Ω.getLocal? x₀ = some (.live v₀) ∧ p v₀ = true) ∧
    (∀ u v, Ω₁.getAnon? u = some v → p v = true → ∃ (u₀ : LLBC.Unnamed), ∃ (v₀ : SymVal), Ω.getAnon? u₀ = some v₀ ∧ p v₀ = true) := by
  have hp_ctx : ∀ (C : SymValCtx), p (C.plug w_new) = true → p (C.plug w_old) = true := fun C h2 => by
    rw [hp_plug C w_new] at h2; rw [hp_plug C w_old]; exact h2.imp himp id
  constructor
  · intro x v hx hv; cases h with
    | anonHole _ _ => exact ⟨x, v, by simpa [SymHole.write?_locals_eq_of_anon hwrite] using hx, hv⟩
    | localHole x_h C_h =>
      by_cases hxx : x = x_h
      · subst hxx; simp only [SymHole.read?] at hread; cases hx0 : Ω.getLocal? x <;> simp [hx0] at hread
        rename_i s0; cases s0 <;> simp at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
        simp only [SymHole.write?, hx0, SymValCtx.extract?_plug] at hwrite; cases hwrite
        simp [SymState.getLocal?_setLocal_self] at hx; subst hx; exact ⟨x, C_h.plug w_old, hx0, hp_ctx C_h hv⟩
      · simp only [SymHole.write?] at hwrite; cases hx0 : Ω.getLocal? x_h <;> simp [hx0] at hwrite
        rename_i s0; cases s0 <;> simp at hwrite; rcases hwrite with ⟨_, rfl⟩
        exact ⟨x, v, by simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxx)] using hx, hv⟩
  · intro u v hu hv; cases h with
    | localHole _ _ => exact ⟨u, v, by simpa [SymHole.write?_anons_eq_of_local hwrite] using hu, hv⟩
    | anonHole u_h C_h =>
      by_cases huu : u = u_h
      · subst huu; simp only [SymHole.read?] at hread; cases hu0 : Ω.getAnon? u <;> simp [hu0] at hread
        rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
        simp only [SymHole.write?, hu0, SymValCtx.extract?_plug] at hwrite; cases hwrite
        simp [SymState.getAnon?_setAnon_self] at hu; subst hu; exact ⟨u, C_h.plug w_old, hu0, hp_ctx C_h hv⟩
      · simp only [SymHole.write?] at hwrite; cases hu0 : Ω.getAnon? u_h <;> simp [hu0] at hwrite
        rcases hwrite with ⟨_, rfl⟩
        exact ⟨u, v, by simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hu, hv⟩

theorem sp_staticShrLoanReserve_filter_fresh
    {sglob : StaticGlobalEnv T GF Eff pc} {S : ShrLoanPin T GF Eff pc}
    {L L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {Ω Ω' : SymState}
    (res : StaticShrLoanReserve T GF Eff pc sglob S L γt Ω)
    (ℓ_new : LLBC.Loan) (hfresh : Ω.LoanFresh ℓ_new)
    (hstat_sub : ∀ ℓ ty, Ω'.getStaticLoan? ℓ = some ty → Ω.getStaticLoan? ℓ = some ty)
    (hstat_fwd : ∀ ℓ ty, Ω.getStaticLoan? ℓ = some ty → Ω'.getStaticLoan? ℓ = some ty)
    (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
    ∃ res' : StaticShrLoanReserve T GF Eff pc sglob S L' γt Ω', res.inv ⊢@{IProp GF} res'.inv := by
  let entries' := res.entries.filter (fun x => x.1.1 != ℓ_new)
  have hnd' : (entries'.map (fun x => x.1.1)).Nodup := res.nodupLoans.sublist (List.filter_sublist.map _)
  have hinv : res.inv ⊢@{IProp GF} ([∗list] x ∈ entries', x.2.resTok) := by
    unfold StaticShrLoanReserve.inv; dsimp only [entries']; generalize res.entries = xs
    induction xs with | nil => exact .rfl | cons x xs ih =>
      simp only [List.filter_cons]; refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans ?_; iintro ⟨Hx, Hxs⟩
      split
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [Hx]
        · iexact Hx
        · iapply ih
          iexact Hxs
      · iapply ih
        iexact Hxs
  refine ⟨{ entries := entries', nodupLoans := hnd'
            staticL := fun x hx => by
              rcases List.mem_filter.mp hx with ⟨hx_in, hx_ne⟩
              rw [hL_ne x.1.1 (by simpa [bne_iff_ne] using hx_ne), res.staticL x hx_in]
            inView := fun x hx => hstat_fwd x.1.1 x.1.2 (res.inView x (List.mem_filter.mp hx).1)
            covers := fun ℓ symTy hs => by
              have hs0 := hstat_sub ℓ symTy hs
              have hne : ℓ ≠ ℓ_new := fun heq => hfresh (heq ▸ Or.inr (Or.inr (Or.inl (Option.isSome_iff_exists.mpr ⟨symTy, hs0⟩))))
              obtain ⟨x, hx, heq⟩ := res.covers ℓ symTy hs0
              exact ⟨x, List.mem_filter.mpr ⟨hx, by simp [heq, bne_iff_ne, hne]⟩, heq⟩ }, hinv⟩

theorem sp_dynStaticShrLoanReserve_filter_fresh
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {S S' : ShrLoanPin T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {vals vals' : SymValEnv ctx} {Ω Ω' : SymState}
    (res : DynStaticShrLoanReserve T GF env ctx bridge sglobSig S L γt vals Ω)
    (ℓ_new : LLBC.Loan) (hfresh : Ω.LoanFresh ℓ_new)
    (hstat : ∀ ℓ symTy, Ω'.getStaticLoan? ℓ = some symTy →
      (∀ gid e, sglobSig gid = some e → e.loanId ≠ ℓ) →
      Ω.getStaticLoan? ℓ = some symTy)
    (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hS : ∀ p e, ⟨p, e⟩ ∈ res.entries → p.1 ≠ ℓ_new → S'.Pins (L' p.1) e.H e.a_hi e.w_pin e.u_pin)
    (hvals : ∀ p e, ⟨p, e⟩ ∈ res.entries → p.1 ≠ ℓ_new → vals'.stat p.1 p.2 = some e.a_l1)
    (hstatUniq : vals'.StatTypeUniq := by
      first
      | assumption
      | (intro ℓ τ₁ τ₂ h1 h2; try simp only [*] at h1 h2; exact res.statUniq ℓ τ₁ τ₂ h1 h2)) :
    ∃ res' : DynStaticShrLoanReserve T GF env ctx bridge sglobSig S' L' γt vals' Ω',
      res.inv ⊢@{IProp GF} res'.inv := by
  let res_f : DynStaticShrLoanReserve T GF env ctx bridge sglobSig S L γt vals Ω' :=
    { entries := res.entries.filter (fun x => x.1.1 != ℓ_new)
      nodupLoans := res.nodupLoans.sublist (List.filter_sublist.map _)
      covers := fun ℓ symTy hs hng => by
        have hs0 := hstat ℓ symTy hs hng
        have hne : ℓ ≠ ℓ_new := fun he => hfresh (he ▸ Or.inr (Or.inr (Or.inl (Option.isSome_iff_exists.mpr ⟨symTy, hs0⟩))))
        obtain ⟨x, hx, hxp⟩ := res.covers ℓ symTy hs0 hng
        exact ⟨x, List.mem_filter.mpr ⟨hx, by simp [hxp, bne_iff_ne, hne]⟩, hxp⟩
      statUniq := res.statUniq }
  have hinv_f : res.inv ⊢@{IProp GF} res_f.inv := by
    unfold DynStaticShrLoanReserve.inv; dsimp only [res_f]
    generalize res.entries = xs; induction xs with
    | nil => exact .rfl
    | cons x xs ih =>
      simp only [List.filter_cons]
      refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans ?_; iintro ⟨Hx, Hxs⟩
      split
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hx]; { iexact Hx }; { iapply ih; iexact Hxs }
      · iapply ih; iexact Hxs
  obtain ⟨res', htr⟩ := res_f.transport_congr (fun _ _ h _ => h)
    (fun p e hm => hL_ne p.1 (by simpa [res_f, bne_iff_ne] using (List.mem_filter.mp hm).2))
    (fun p e hm => hS p e (List.mem_filter.mp hm).1 (by simpa [res_f, bne_iff_ne] using (List.mem_filter.mp hm).2))
    (fun p e hm => hvals p e (List.mem_filter.mp hm).1 (by simpa [res_f, bne_iff_ne] using (List.mem_filter.mp hm).2))
    hstatUniq
  exact ⟨res', hinv_f.trans htr⟩

theorem sp_mem_allLoans_of_read?_loan {Ω : SymState} {h : SymHole} {w : SymVal} {ℓ : LLBC.Loan}
    (hread : h.read? Ω = some w) (hw : w.containsLoan ℓ = true) : ℓ ∈ Ω.allLoans := by
  rw [mem_allLoans_iff_containsLoan]
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hread; cases hx : Ω.getLocal? x <;> simp [hx] at hread
    rename_i s; cases s <;> simp at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    exact Or.inl ⟨x, C.plug w, hx, by rw [SymVal.containsLoan_plug]; simp [hw]⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hread; cases hu : Ω.getAnon? u <;> simp [hu] at hread
    rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    exact Or.inr (Or.inl ⟨u, C.plug w, hu, by rw [SymVal.containsLoan_plug]; simp [hw]⟩)

private theorem sp_tuple_nil_eq : SymTy.eqUpToRegions (.tuple []) (.tuple []) = true := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inr ⟨[], []⟩)))) = true := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
  rw [SymTy.eqUpToRegions.eq_def]; with_unfolding_all exact h
private theorem sp_tuple_cons_eq (t : SymTy) (ts : List SymTy) :
    SymTy.eqUpToRegions (.tuple (t :: ts)) (.tuple (t :: ts)) = (t.eqUpToRegions t && SymTy.eqUpToRegions (.tuple ts) (.tuple ts)) := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inr ⟨t :: ts, t :: ts⟩)))) =
      (t.eqUpToRegions t && SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inr ⟨ts, ts⟩))))) := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
    with_unfolding_all rfl
  rw [SymTy.eqUpToRegions.eq_def (.tuple (t :: ts)), SymTy.eqUpToRegions.eq_def (.tuple ts)]; with_unfolding_all exact h
private theorem sp_tr_nil_eq : SymTraitRef.eqUpToRegions (.traitImpl 0 [] [] [] []) (.traitImpl 0 [] [] [] []) = true := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inl ⟨[], []⟩)))) = true := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
  have h0 := sp_tuple_nil_eq; rw [SymTy.eqUpToRegions.eq_def] at h0
  rw [SymTraitRef.eqUpToRegions.eq_def]; simp only [beq_self_eq_true, Bool.true_and, h0]; with_unfolding_all exact h
private theorem sp_tr_cons_eq (r : SymTraitRef) (rs : List SymTraitRef) :
    SymTraitRef.eqUpToRegions (.traitImpl 0 [] [] [] (r :: rs)) (.traitImpl 0 [] [] [] (r :: rs)) =
      (r.eqUpToRegions r && SymTraitRef.eqUpToRegions (.traitImpl 0 [] [] [] rs) (.traitImpl 0 [] [] [] rs)) := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inl ⟨r :: rs, r :: rs⟩)))) =
      (r.eqUpToRegions r && SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inr (PSum.inr (PSum.inl ⟨rs, rs⟩))))) := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
    with_unfolding_all rfl
  have h0 := sp_tuple_nil_eq; rw [SymTy.eqUpToRegions.eq_def] at h0
  rw [SymTraitRef.eqUpToRegions.eq_def (.traitImpl 0 [] [] [] (r :: rs)), SymTraitRef.eqUpToRegions.eq_def (.traitImpl 0 [] [] [] rs)]
  simp only [beq_self_eq_true, Bool.true_and, h0]; with_unfolding_all exact h
private theorem sp_assoc_nil_eq : SymTraitRef.eqUpToRegions (.builtinOrAuto 0 []) (.builtinOrAuto 0 []) = true := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inl ⟨[], []⟩)) = true := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
  rw [SymTraitRef.eqUpToRegions.eq_def]; simp only [beq_self_eq_true, Bool.true_and]; with_unfolding_all exact h
private theorem sp_assoc_cons_eq (a : AssocTypeId) (t : SymTy) (ps : List (AssocTypeId × SymTy)) :
    SymTraitRef.eqUpToRegions (.builtinOrAuto 0 ((a, t) :: ps)) (.builtinOrAuto 0 ((a, t) :: ps)) =
      (t.eqUpToRegions t && SymTraitRef.eqUpToRegions (.builtinOrAuto 0 ps) (.builtinOrAuto 0 ps)) := by
  have h : SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inl ⟨(a, t) :: ps, (a, t) :: ps⟩)) =
      ((a == a) && t.eqUpToRegions t && SymTraitRef.eqUpToRegions._mutual (PSum.inr (PSum.inl ⟨ps, ps⟩))) := by
    conv => lhs; unfold SymTraitRef.eqUpToRegions._mutual
    with_unfolding_all rfl
  rw [SymTraitRef.eqUpToRegions.eq_def (.builtinOrAuto 0 ((a, t) :: ps)), SymTraitRef.eqUpToRegions.eq_def (.builtinOrAuto 0 ps)]
  simp only [beq_self_eq_true, Bool.true_and] at h ⊢; with_unfolding_all exact h
private theorem sp_scalarTy_beq_refl (s : ScalarTy) : (s == s) = true := by
  cases s with
  | Bool | Char => rfl
  | Integer t => cases t with | Signed u | Unsigned u => cases u <;> rfl
  | Float t => change (t == t) = true; exact beq_self_eq_true t
private theorem sp_refKind_beq_refl (k : RefKind) : (k == k) = true := by cases k <;> rfl
mutual
  theorem sp_eqUpToRegionsTr_refl : ∀ tr : SymTraitRef, SymTraitRef.eqUpToRegions tr tr = true
    | .selfId => by rw [SymTraitRef.eqUpToRegions.eq_def]
    | .clause _ => by rw [SymTraitRef.eqUpToRegions.eq_def]; simp
    | .parentClause b _ | .itemClause b _ _ => by rw [SymTraitRef.eqUpToRegions.eq_def]; simp [sp_eqUpToRegionsTr_refl b]
    | .traitImpl _ _ ts _ trs => by
      have hts := sp_eqUpToRegionsTyList_refl ts; have htrs := sp_eqUpToRegionsTrList_refl trs
      rw [SymTy.eqUpToRegions.eq_def] at hts; rw [SymTraitRef.eqUpToRegions.eq_def] at htrs ⊢
      simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true] at htrs ⊢; exact ⟨hts, htrs.2⟩
    | .builtinOrAuto _ assocTys => by
      have has := sp_eqUpToRegionsAssocList_refl assocTys
      rw [SymTraitRef.eqUpToRegions.eq_def] at has ⊢; simp only [beq_self_eq_true, Bool.true_and] at has ⊢; exact has
  termination_by tr => sizeOf tr
  theorem sp_eqUpToRegions_refl : ∀ t : SymTy, SymTy.eqUpToRegions t t = true
    | .never => by rw [SymTy.eqUpToRegions.eq_def]
    | .scalar _ | .typeVar _ | .fnDef _ _ => by rw [SymTy.eqUpToRegions.eq_def]; simp [sp_scalarTy_beq_refl]
    | .array e _ | .slice e | .box e | .ref _ e _ | .rawPtr e _ => by
      rw [SymTy.eqUpToRegions.eq_def]; simp [sp_eqUpToRegions_refl e, sp_refKind_beq_refl]
    | .pattern b _ => by rw [SymTy.eqUpToRegions.eq_def]; simp [sp_eqUpToRegions_refl b]
    | .traitType tr _ => by rw [SymTy.eqUpToRegions.eq_def]; simp [sp_eqUpToRegionsTr_refl tr]
    | .tuple es => sp_eqUpToRegionsTyList_refl es
    | .fnPtr ins out => by
      have hts := sp_eqUpToRegionsTyList_refl ins; have hout := sp_eqUpToRegions_refl out
      rw [SymTy.eqUpToRegions.eq_def] at hts ⊢; simp only [Bool.and_eq_true]; exact ⟨hts, hout⟩
    | .adt _ _ ts _ trs => by
      have hts := sp_eqUpToRegionsTyList_refl ts; have htrs := sp_eqUpToRegionsTrList_refl trs
      rw [SymTy.eqUpToRegions.eq_def] at hts ⊢; rw [SymTraitRef.eqUpToRegions.eq_def] at htrs
      simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true] at htrs ⊢; exact ⟨hts, htrs.2⟩
  termination_by t => sizeOf t
  theorem sp_eqUpToRegionsTyList_refl : ∀ ts : List SymTy, SymTy.eqUpToRegions (.tuple ts) (.tuple ts) = true
    | [] => sp_tuple_nil_eq
    | t :: ts => by rw [sp_tuple_cons_eq, sp_eqUpToRegions_refl t, sp_eqUpToRegionsTyList_refl ts]
  termination_by ts => sizeOf ts
  theorem sp_eqUpToRegionsTrList_refl : ∀ trs : List SymTraitRef, SymTraitRef.eqUpToRegions (.traitImpl 0 [] [] [] trs) (.traitImpl 0 [] [] [] trs) = true
    | [] => sp_tr_nil_eq
    | r :: rs => by rw [sp_tr_cons_eq, sp_eqUpToRegionsTr_refl r, sp_eqUpToRegionsTrList_refl rs]
  termination_by trs => sizeOf trs
  theorem sp_eqUpToRegionsAssocList_refl : ∀ as' : List (AssocTypeId × SymTy), SymTraitRef.eqUpToRegions (.builtinOrAuto 0 as') (.builtinOrAuto 0 as') = true
    | [] => sp_assoc_nil_eq
    | (a, t) :: ps => by rw [sp_assoc_cons_eq, sp_eqUpToRegions_refl t, sp_eqUpToRegionsAssocList_refl ps]
  termination_by as' => sizeOf as'
end

private theorem sp_list_perm_filter_not {α : Type _} (p : α → Bool) :
    ∀ xs : List α, xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => .nil
  | x :: xs => by
    have ih := sp_list_perm_filter_not p xs
    cases hp : p x with
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons x
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons x).trans List.perm_middle.symm

theorem sp_ownAbsShrEntryEager_of_nil_shrReqs
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (A : RegionAbs) (fs : List AbsEntryFrac) :
    InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs ⊢@{IProp GF}
      OwnAbsShrEntryEager env L Γ Γ_symB S γt [] A fs := by
  have hp := sp_list_perm_filter_not (fun p : AbsProjEntry × AbsEntryFrac => p.1.isLoanShr) (A.entries.zip fs)
  unfold InterpAbsEntriesF OwnAbsShrEntryEager
  iintro ⟨%hl, Hlist⟩
  isplitr; { ipureintro; exact hl }
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mp
  iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hp).1
  iexact Hlist

theorem sp_loanFresh_crateStaticView
    {ctx : PolyTyCtx Eff krate fd} (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω : SymState} {ℓ : LLBC.Loan} (h : Ω.LoanFresh ℓ) :
    (Ω.crateStaticView sglobSig).LoanFresh ℓ := by
  rw [SymState.LoanFresh_iff_not_mem_allLoans] at h ⊢
  intro hm; apply h; rw [mem_allLoans_iff_containsLoan] at hm ⊢
  rcases hm with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · rw [crateStaticView_getStaticLoan?] at h3; split at h3; { exact Or.inr (Or.inr (Or.inl h3)) }; cases h3
  · exact Or.inr (Or.inr (Or.inr h4))

end SplitProjWritePrereqs

/-! ## Section 3b: `reborrowMutLoanAbs` & `reborrowMutBorAbs` Soundness Helpers -/

section ReborrowMutAbs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem sp_symBInnerSnap_shrFracSum_zero_of_L_ne (o : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) :
    ∀ s : SymBInnerSnap, (∀ ℓ, s.containsLoan ℓ = true → L ℓ ≠ ℓ_p) →
      s.shrFracSum o L ℓ_p = 0 := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro _; rw [SymBInnerSnap.shrFracSum.eq_def]
  | shr v_in F_in sub _ _ _ ih =>
    intro hs; rw [SymBInnerSnap.shrFracSum.eq_def]; dsimp only
    rw [(sp_valShrFracSum_eq_zero_of_L_ne o L ℓ_p v_in F_in fun ℓ h => hs ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; simp [h])).1,
      ih (fun ℓ h => hs ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; simp [h])), Rat.zero_add]
  | fields ss ih =>
    intro hs; rw [SymBInnerSnap.shrFracSum.eq_def]; dsimp only
    have hm : ∀ f ∈ ss, f.shrFracSum o L ℓ_p = 0 := fun f hf => ih f hf fun ℓ hl =>
      hs ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; exact List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hl⟩)
    clear hs ih; induction ss with
    | nil => rw [SymBInnerSnap.shrFracSumList.eq_def]
    | cons x xs ixs =>
      rw [SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
      rw [hm x (.head _), ixs (fun z hz => hm z (.tail _ hz)), Rat.zero_add]

theorem sp_symBInnerFracSumCore_zero_of_L_ne (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (ℓ_p : LLBC.Loan) :
    ∀ (s : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      (∀ ℓ, s.containsLoan ℓ = true → L ℓ ≠ ℓ_p) →
      symBInnerFracSumCore krate L R ℓ_p s v_sym τ = 0 := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro _ _ _; rw [symBInnerFracSumCore.eq_def]
  | shr v_in F_in sub _ _ _ ih =>
    intro _ τ hs
    rw [symBInnerFracSumCore.eq_def]; dsimp only
    cases ovsStripPatterns τ with
    | ref _ innerTy rk => cases rk with
      | Mut => rfl
      | Shared =>
        dsimp only
        rw [sp_typedValShrFracSum_eq_zero_of_L_ne krate L R ℓ_p v_in F_in innerTy (fun ℓ h => hs ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; simp [h])),
          ih v_in innerTy (fun ℓ h => hs ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; simp [h])), Rat.zero_add]
    | _ => rfl
  | fields ss ih =>
    intro v_sym τ hs; rw [symBInnerFracSumCore.eq_def]; dsimp only
    have hm : ∀ f ∈ ss, ∀ v' τ', symBInnerFracSumCore krate L R ℓ_p f v' τ' = 0 := fun f hf v' τ' =>
      ih f hf v' τ' fun ℓ hl => hs ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; exact List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hl⟩)
    have hlist : ∀ xs fs τs, (∀ x ∈ xs, ∀ v' τ', symBInnerFracSumCore krate L R ℓ_p x v' τ' = 0) →
        symBInnerFracSumListCore krate L R ℓ_p xs fs τs = 0 := fun xs => by
      induction xs with
      | nil => intro fs τs _; cases fs <;> cases τs <;> rw [symBInnerFracSumListCore.eq_def]
      | cons x xs' ihx =>
        intro fs τs hx; cases fs with | nil => cases τs <;> rw [symBInnerFracSumListCore.eq_def] | cons f fs' =>
          cases τs with | nil => rw [symBInnerFracSumListCore.eq_def] | cons t ts =>
            rw [symBInnerFracSumListCore.eq_def]; dsimp only
            rw [hx x (.head _) f t, ihx fs' ts (fun z hz => hx z (.tail _ hz)), Rat.zero_add]
    cases v_sym with
    | box inner =>
      cases ovsStripPatterns τ with
      | box innerTy => cases ss with | nil => rfl | cons s0 ss' => cases ss' with | nil => exact hm s0 (.head _) inner innerTy | cons _ _ => rfl
      | _ => rfl
    | borrowMut _ inner =>
      cases ovsStripPatterns τ with
      | ref _ innerTy kd => cases kd with
        | Shared => rfl
        | Mut => cases ss with | nil => rfl | cons s0 ss' => cases ss' with | nil => exact hm s0 (.head _) inner innerTy | cons _ _ => rfl
      | _ => rfl
    | tuple fs =>
      cases ovsStripPatterns τ with
      | tuple τs => dsimp only; split; { exact hlist ss fs τs hm }; rfl
      | adt id rs ts cs trs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl
        | some fTys => dsimp only; split; { exact hlist ss fs fTys hm }; rfl
      | _ => rfl
    | variant tyId vid disc fs =>
      cases ovsStripPatterns τ with
      | adt _ rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => rfl
          | some vTys => dsimp only; split; { exact hlist ss fs vTys hm }; rfl
        · rfl
      | _ => rfl
    | array _ es =>
      cases ovsStripPatterns τ with
      | array _ _ => dsimp only; split; { exact hlist ss es _ hm }; rfl
      | _ => rfl
    | slice _ es =>
      cases ovsStripPatterns τ with
      | slice _ => dsimp only; split; { exact hlist ss es _ hm }; rfl
      | array _ _ => dsimp only; split; { exact hlist ss es _ hm }; rfl
      | _ => rfl
    | _ => rfl

theorem sp_state_sums_zero_of_L_ne {krate : Crate} (o : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (complSyms : List SymId) (Ω : SymState) (ℓ_p : LLBC.Loan)
    (hLa : ∀ ℓ ∈ Ω.allLoans, L ℓ ≠ ℓ_p)
    (hsb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      (∀ ℓ, e.valSym.containsLoan ℓ = true → L ℓ ≠ ℓ_p) ∧
      (∀ ℓ, e.inner.containsLoan ℓ = true → L ℓ ≠ ℓ_p)) :
    stateShrFracSumPhys o krate Ω Γ_symB L F_loc F_anon F_abs ℓ_p complSyms = 0 ∧
    stateResOnlyFracSum o Ω L F_loc F_anon F_abs ℓ_p = 0 ∧
    (∀ x v, Ω.getLocal? x = some (.live v) → valSymBShrFracSum o Γ_symB L ℓ_p v = 0) ∧
    (∀ u v, Ω.getAnon? u = some v → valSymBShrFracSum o Γ_symB L ℓ_p v = 0) ∧
    (∀ B ∈ Ω.abs, absProjBorrowsShrFracSum krate Γ_symB L ℓ_p B.entries + absEntriesSymBShrFracSum o Γ_symB L B.entries (F_abs B.id) ℓ_p = 0) ∧
    complSymsShrFracSum krate Γ_symB L ℓ_p complSyms = 0 := by
  have hz_l : ∀ {α : Type} (xs : List α) (f : α → Rat), (∀ a ∈ xs, f a = 0) → (xs.map f).sum = 0 := fun xs f hz => by
    induction xs with | nil => simp | cons a xs iha => simp [hz a (.head _), iha fun x hx => hz x (.tail _ hx)]
  have hsb_z : ∀ v, (∀ ℓ, v.containsLoan ℓ = true → L ℓ ≠ ℓ_p) → (∀ σ, v.containsSymB σ = true → Ω.containsSymB σ) →
      valSymBShrFracSum o Γ_symB L ℓ_p v = 0 := fun v hv hσ => by
    induction v using SymVal.ind with
    | symB σ R =>
      rw [valSymBShrFracSum.eq_def]; dsimp only; cases hg : Γ_symB.get? σ with | none => rfl | some e =>
      have hm : Ω.containsSymB σ ∨ σ ∈ complSyms := Or.inl (hσ σ (by simp [SymVal.containsSymB]))
      dsimp; rw [(sp_valShrFracSum_eq_zero_of_L_ne o L ℓ_p _ _ (hsb σ e hm hg).1).1,
        sp_symBInnerSnap_shrFracSum_zero_of_L_ne o L ℓ_p e.inner (hsb σ e hm hg).2, Rat.zero_add]
    | loanShr ℓ snap ih => rw [valSymBShrFracSum.eq_def]; dsimp only; split; { rfl }; exact ih (fun ℓ' hl => hv ℓ' (by simp [SymVal.containsLoan, hl])) (fun σ hs => hσ σ (by simp [SymVal.containsSymB, hs]))
    | box _ ih | borrowMut _ _ ih => rw [valSymBShrFracSum.eq_def]; dsimp only; exact ih (fun ℓ hl => hv ℓ (by simp [SymVal.containsLoan, hl])) (fun σ hs => hσ σ (by simp [SymVal.containsSymB, hs]))
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      have hfs : ∀ g ∈ fs, valSymBShrFracSum o Γ_symB L ℓ_p g = 0 := fun g hg =>
        ih g hg (fun ℓ hl => hv ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, hl⟩))
          (fun σ hs => hσ σ (by simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, hs⟩))
      rw [valSymBShrFracSum.eq_def]; dsimp only; clear ih hv hσ
      induction fs with
      | nil => rw [valSymBShrFracSumList.eq_def]
      | cons g gs ihg =>
        rw [valSymBShrFracSumList.eq_def]; dsimp only
        rw [hfs g (.head _), ihg (fun z hz => hfs z (.tail _ hz)), Rat.zero_add]
    | _ => rw [valSymBShrFracSum.eq_def]
  have hB_z : ∀ B ∈ Ω.abs, absEntriesShrFracSum o L B.entries (F_abs B.id) ℓ_p + absProjBorrowsShrFracSum krate Γ_symB L ℓ_p B.entries + absEntriesSymBShrFracSum o Γ_symB L B.entries (F_abs B.id) ℓ_p = 0 ∧
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_p B.entries + absEntriesSymBShrFracSum o Γ_symB L B.entries (F_abs B.id) ℓ_p = 0 := fun B hB => by
    have hB_l : ∀ e ∈ B.entries, ∀ ℓ, e.containsLoan ℓ = true → L ℓ ≠ ℓ_p := fun e he ℓ hc => hLa ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, hc⟩⟩))))
    have hB_sb : ∀ e ∈ B.entries, ∀ σ, e.containsSymB σ = true → Ω.containsSymB σ := fun e he σ hs => Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, hs⟩⟩)
    have hpb : absProjBorrowsShrFracSum krate Γ_symB L ℓ_p B.entries = 0 := hz_l B.entries _ fun e he => by
      cases e with
      | projBorrows σ _ R =>
        dsimp only; cases hg : Γ_symB.get? σ with
        | none => rfl
        | some entry =>
          have hm : Ω.containsSymB σ ∨ σ ∈ complSyms := Or.inl (hB_sb _ he σ (by simp [AbsProjEntry.containsSymB]))
          dsimp; rw [sp_typedValShrFracSum_eq_zero_of_L_ne krate L R ℓ_p _ _ _ (hsb σ entry hm hg).1]; unfold symBInnerFracSum
          rw [sp_symBInnerFracSumCore_zero_of_L_ne krate L R ℓ_p _ _ _ (hsb σ entry hm hg).2, Rat.zero_add]
      | _ => rfl
    have habs : absEntriesShrFracSum o L B.entries (F_abs B.id) ℓ_p = 0 ∧ absEntriesSymBShrFracSum o Γ_symB L B.entries (F_abs B.id) ℓ_p = 0 := by
      revert hB_l hB_sb; generalize B.entries = es; generalize F_abs B.id = fs; intro hB_l hB_sb
      induction es generalizing fs with
      | nil => cases fs <;> simp [absEntriesShrFracSum, absEntriesSymBShrFracSum]
      | cons e es ihe =>
        cases fs with
        | nil => simp [absEntriesShrFracSum, absEntriesSymBShrFracSum]
        | cons f fs =>
          have hih := ihe fs (fun g hg => hB_l g (.tail _ hg)) (fun g hg => hB_sb g (.tail _ hg)); have he := hB_l e (.head _)
          simp only [absEntriesShrFracSum_cons, absEntriesSymBShrFracSum_cons, hih.1, hih.2, Rat.add_zero]
          constructor <;> cases e with
          | borrowShr ℓ' _ =>
            cases f with
            | shr _ => first | simp [absEntryFracVal, beq_false_of_ne (he ℓ' (by simp [AbsProjEntry.containsLoan]))] | rfl
            | _ => rfl
          | borrowMut ℓ' v =>
            cases f with
            | none | parked | shr _ => cases v <;> rfl
            | sub F_in =>
              cases v with
              | ignored _ => rfl
              | _ =>
                first
                | exact (sp_valShrFracSum_eq_zero_of_L_ne o L ℓ_p _ F_in fun ℓ hl => he ℓ (by simp [AbsProjEntry.containsLoan, hl])).1
                | exact hsb_z _ (fun ℓ hl => he ℓ (by simp [AbsProjEntry.containsLoan, hl])) (fun σ hs => hB_sb (.borrowMut ℓ' _) (.head _) σ (by simp [AbsProjEntry.containsSymB, hs]))
          | loanShr ℓ' sn =>
            cases f with
            | none | parked | shr _ => rfl
            | sub F_in =>
              dsimp [absEntryFracVal, absEntrySymBShrFracVal]; split; { rfl }
              first
              | exact (sp_valShrFracSum_eq_zero_of_L_ne o L ℓ_p sn F_in fun ℓ hl => he ℓ (by simp [AbsProjEntry.containsLoan, hl])).1
              | exact hsb_z sn (fun ℓ hl => he ℓ (by simp [AbsProjEntry.containsLoan, hl])) (fun σ hs => hB_sb (.loanShr ℓ' sn) (.head _) σ (by simp [AbsProjEntry.containsSymB, hs]))
          | _ => cases f <;> rfl
    rw [hpb, habs.1, habs.2]; simp
  have hcp : complSymsShrFracSum krate Γ_symB L ℓ_p complSyms = 0 := hz_l complSyms _ fun σ hσ => by
    cases hg : Γ_symB.get? σ with | none => rfl | some entry =>
      dsimp; rw [sp_typedValShrFracSum_eq_zero_of_L_ne krate L [.erased] ℓ_p _ _ _ (hsb σ entry (Or.inr hσ) hg).1]; unfold symBInnerFracSum
      rw [sp_symBInnerFracSumCore_zero_of_L_ne krate L [.erased] ℓ_p _ _ _ (hsb σ entry (Or.inr hσ) hg).2, Rat.zero_add]
  have h3 := hz_l Ω.abs _ fun B hB => (hB_z B hB).1
  refine ⟨by
    unfold stateShrFracSumPhys
    rw [hz_l Ω.locals.toList _ (fun ⟨x, s⟩ hx => by
          cases s with | dead _ => rfl | live v =>
            dsimp only; have hl := fun ℓ hc => hLa ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x _).mpr hx, hc⟩))
            rw [(sp_valShrFracSum_eq_zero_of_L_ne o L ℓ_p v (F_loc x) hl).1, hsb_z v hl (fun σ hs => Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x _).mpr hx, hs⟩), Rat.zero_add]),
      hz_l Ω.anons.toList _ (fun ⟨u, v⟩ hu => by
        dsimp only; have hl := fun ℓ hc => hLa ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hu, hc⟩)))
        rw [(sp_valShrFracSum_eq_zero_of_L_ne o L ℓ_p v (F_anon u) hl).1, hsb_z v hl (fun σ hs => Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hu, hs⟩)), Rat.zero_add]),
      h3, hcp]
    simp, ?_,
    fun x v hx => hsb_z v (fun ℓ hl => hLa ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, v, hx, hl⟩))) (fun σ hs => Or.inl ⟨x, v, hx, hs⟩),
    fun u v hu => hsb_z v (fun ℓ hl => hLa ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu, hl⟩)))) (fun σ hs => Or.inr (Or.inl ⟨u, v, hu, hs⟩)),
    fun B hB => (hB_z B hB).2, hcp⟩
  unfold stateResOnlyFracSum
  rw [hz_l Ω.locals.toList _ (fun ⟨x, s⟩ hx => by cases s with | dead _ => rfl | live v => dsimp only; exact (sp_valShrFracSum_eq_zero_of_L_ne o L ℓ_p v (F_loc x) fun ℓ hc => hLa ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x _).mpr hx, hc⟩))).2),
    hz_l Ω.anons.toList _ (fun ⟨u, v⟩ hu => by dsimp only; exact (sp_valShrFracSum_eq_zero_of_L_ne o L ℓ_p v (F_anon u) fun ℓ hc => hLa ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hu, hc⟩)))).2),
    hz_l Ω.abs _ fun B hB => by
      have hB_l : ∀ e ∈ B.entries, ∀ ℓ, e.containsLoan ℓ = true → L ℓ ≠ ℓ_p := fun e he ℓ hc => hLa ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, hc⟩⟩))))
      revert hB_l; generalize B.entries = es; generalize F_abs B.id = fs; intro hB_l
      induction es generalizing fs with
      | nil => cases fs <;> simp [absEntriesResFracSum]
      | cons e es ihe =>
        cases fs with
        | nil => simp [absEntriesResFracSum]
        | cons f fs =>
          have hih := ihe fs (fun g hg => hB_l g (.tail _ hg))
          simp only [absEntriesResFracSum_cons, hih, Rat.add_zero]; have he := hB_l e (.head _)
          cases e with
          | borrowMut _ v =>
            cases f with
            | none | parked | shr _ => cases v <;> rfl
            | sub F_in =>
              cases v with
              | ignored _ => rfl
              | _ => exact (sp_valShrFracSum_eq_zero_of_L_ne o L ℓ_p _ F_in fun ℓ hl => he ℓ (by simp [AbsProjEntry.containsLoan, hl])).2
          | loanShr _ sn =>
            cases f with
            | none | parked | shr _ => rfl
            | sub F_in => dsimp [absEntryResFracVal]; split; { rfl }; exact (sp_valShrFracSum_eq_zero_of_L_ne o L ℓ_p sn F_in fun ℓ hl => he ℓ (by simp [AbsProjEntry.containsLoan, hl])).2
          | _ => cases f <;> rfl]; simp

theorem sp_callShrWandsBag_congr_LS
    {S S' : ShrLoanPin T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (_hsub_nil : bag.subpins = [])
    (hL_ret : ∀ w ∈ bag.wands, ∀ p ∈ w.retLoans, L' p.1 = L p.1 ∧ S'.get? (L' p.1) = S.get? (L p.1))
    (hL_col : ∀ w ∈ bag.wands, ∀ p ∈ w.retCollected, L' p.1 = L p.1 ∧ S'.get? (L' p.1) = S.get? (L p.1))
    (hL_pk : ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, L' p.ℓ_in = L p.ℓ_in ∧ S'.get? (L' p.ℓ_in) = S.get? (L p.ℓ_in))
    (hL_rel : ∀ r ∈ bag.relays, L' r.ℓ_root = L r.ℓ_root ∧ S'.get? (L' r.ℓ_root) = S.get? (L r.ℓ_root))
    (hret_old : ∀ w ∈ bag.wands, ∀ p ∈ w.retCollected, (S.get? (L p.1)).isSome = true)
    (hpark_old : ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, (S.get? (L p.ℓ_in)).isSome = true) :
    ∃ bag' : CallShrWandsBag T GF Eff pc S' L' γt,
      (bag.inv ⊢@{IProp GF} bag'.inv) ∧
      bag'.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
        bag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) ∧
      bag'.subpins = [] ∧
      bag'.relays.map (fun r => (r.ℓ_root, r.q_ret, r.q_tot)) =
        bag.relays.map (fun r => (r.ℓ_root, r.q_ret, r.q_tot)) ∧
      bag'.addrPins = bag.addrPins ∧
      bag'.cancelledFracSym = bag.cancelledFracSym ∧
      (∀ w' ∈ bag'.wands, ∀ p ∈ w'.retCollected, (S'.get? (L' p.1)).isSome = true) ∧
      (∀ w' ∈ bag'.wands, ∀ p ∈ w'.parkedIn, (S'.get? (L' p.ℓ_in)).isSome = true) ∧
      (∀ r ∈ bag.relays, ∃ r' ∈ bag'.relays, r'.ℓ_phys = r.ℓ_phys ∧ r'.q_tot = r.q_tot ∧ r'.pin = r.pin) ∧
      (∀ {Ω Ω' : SymState},
        (∀ aid₀ ℓ sn, (∃ A ∈ Ω.abs, A.id = aid₀ ∧ AbsProjEntry.loanShr ℓ sn ∈ A.entries) →
          ∃ A' ∈ Ω'.abs, A'.id = aid₀ ∧ AbsProjEntry.loanShr ℓ sn ∈ A'.entries) →
        CallShrWandsBag.WandListWf Ω bag.wands bag.relays →
        CallShrWandsBag.WandListWf Ω' bag'.wands bag'.relays) := by
  let trW : ∀ w ∈ bag.wands, CallShrRegionWand T GF Eff pc S' L' γt := fun w hw =>
    { ownerAid := w.ownerAid, retLoans := w.retLoans, retCollected := w.retCollected, parkedIn := w.parkedIn
      held := w.held, inTokensProp := w.inTokensProp
      wand := by
        iintro Hh Hp Hreqs; ihave H1 := w.wand $$ Hh; ihave H2 := H1 $$ Hp; iapply H2
        iapply (InterpAbsLoanShrIn_congr_ctx (S₁ := S') (S₂ := S) (L₁ := L') (L₂ := L) γt w.retLoans
          (fun p hp => (hL_ret w hw p hp).1) (fun p hp => (hL_ret w hw p hp).2)).1
        iexact Hreqs
      hinTokens := w.hinTokens.trans (InterpAbsLoanShrIn_congr_ctx (S₁ := S) (S₂ := S') (L₁ := L) (L₂ := L') γt
        (w.parkedIn.map fun p => (p.ℓ_in, p.q_in))
        (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact (hL_pk w hw p hp).1.symm)
        (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact (hL_pk w hw p hp).2.symm)).1 }
  let trR : ∀ r ∈ bag.relays, CallRelayLedgerEntry T GF Eff pc S' L' γt := fun r hr =>
    { ℓ_root := r.ℓ_root, ℓ_phys := r.ℓ_phys, pin := r.pin, q_ret := r.q_ret, q_tot := r.q_tot
      hL := (hL_rel r hr).1.trans r.hL
      hS := by rw [← r.hL, ← (hL_rel r hr).1, (hL_rel r hr).2, r.hL]; exact r.hS }
  let bag' : CallShrWandsBag T GF Eff pc S' L' γt :=
    { wands := bag.wands.attach.map fun p => trW p.1 p.2
      subpins := []
      relays := bag.relays.attach.map fun p => trR p.1 p.2
      addrPins := bag.addrPins }
  have hinv : bag.inv ⊢@{IProp GF} bag'.inv := by
    unfold CallShrWandsBag.inv; dsimp only [bag']; refine BI.sep_mono ?_ (BI.sep_mono ?_ .rfl)
    · rw [BigSepL.bigSepL_map]
      suffices haux : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
          (hc : ∀ w ∈ ws, ∀ p ∈ w.retCollected, L' p.1 = L p.1 ∧ S'.get? (L' p.1) = S.get? (L p.1))
          (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S' L' γt),
          (∀ w hw, (tw w hw).held = w.held ∧ (tw w hw).retCollected = w.retCollected) →
          ([∗list] w ∈ ws, w.inv) ⊢@{IProp GF} ([∗list] p ∈ ws.attach, (tw p.1 p.2).inv) from
        haux bag.wands hL_col trW fun _ _ => ⟨rfl, rfl⟩
      intro ws; induction ws with | nil => intro _ _ _; exact .rfl | cons w ws ih =>
        intro hc tw htw; simp only [List.attach_cons]; iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hw, Hws⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hw]
        · unfold CallShrRegionWand.inv; rw [(htw w (.head _)).1, (htw w (.head _)).2]
          iapply (BI.sep_mono .rfl (InterpAbsLoanShrIn_congr_ctx (S₁ := S) (S₂ := S') (L₁ := L) (L₂ := L') γt w.retCollected
            (fun p hp => (hc w (.head _) p hp).1.symm)
            (fun p hp => (hc w (.head _) p hp).2.symm)).1)
          iexact Hw
        · rw [BigSepL.bigSepL_map]
          iapply (ih (fun z hz => hc z (.tail _ hz)) (fun z hz => tw z (.tail _ hz)) (fun z hz => htw z (.tail _ hz))); iexact Hws
    · rw [BigSepL.bigSepL_map]
      suffices haux : ∀ (rs : List (CallRelayLedgerEntry T GF Eff pc S L γt))
          (tr : ∀ r ∈ rs, CallRelayLedgerEntry T GF Eff pc S' L' γt),
          (∀ r hr, (tr r hr).retTok = r.retTok) →
          ([∗list] r ∈ rs, r.retTok) ⊢@{IProp GF} ([∗list] p ∈ rs.attach, (tr p.1 p.2).retTok) from
        haux bag.relays trR fun _ _ => rfl
      intro rs; induction rs with | nil => intro _ _; exact .rfl | cons r rs ih =>
        intro tr htr; simp only [List.attach_cons]; iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hr, Hrs⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hr]; { rw [htr r (.head _)]; iexact Hr }
        · rw [BigSepL.bigSepL_map]
          iapply (ih (fun z hz => tr z (.tail _ hz)) (fun z hz => htr z (.tail _ hz))); iexact Hrs
  have hw_eq : bag'.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
      bag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) := by
    dsimp only [bag']; rw [List.map_map]
    suffices h : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt)) (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S' L' γt),
        (∀ w hw, (tw w hw).ownerAid = w.ownerAid ∧ (tw w hw).retLoans = w.retLoans ∧ (tw w hw).retCollected = w.retCollected ∧ (tw w hw).parkedIn = w.parkedIn) →
        (ws.attach.map fun p => ((tw p.1 p.2).ownerAid, (tw p.1 p.2).retLoans, (tw p.1 p.2).retCollected, (tw p.1 p.2).parkedIn)) =
          ws.map fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn) from h bag.wands trW fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
    intro ws; induction ws with | nil => intro _ _; rfl | cons w ws ih =>
      intro tw hp; obtain ⟨h0, h1, h2, h3⟩ := hp w (.head _)
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, h0, h1, h2, h3]
      exact congrArg _ (ih (fun z hz => tw z (.tail _ hz)) (fun z hz => hp z (.tail _ hz)))
  have hr_eq : bag'.relays.map (fun r => (r.ℓ_root, r.q_ret, r.q_tot)) =
      bag.relays.map (fun r => (r.ℓ_root, r.q_ret, r.q_tot)) := by
    dsimp only [bag']; rw [List.map_map]
    suffices h : ∀ (rs : List (CallRelayLedgerEntry T GF Eff pc S L γt)) (tr : ∀ r ∈ rs, CallRelayLedgerEntry T GF Eff pc S' L' γt),
        (∀ r hr, (tr r hr).ℓ_root = r.ℓ_root ∧ (tr r hr).q_ret = r.q_ret ∧ (tr r hr).q_tot = r.q_tot) →
        (rs.attach.map fun p => ((tr p.1 p.2).ℓ_root, (tr p.1 p.2).q_ret, (tr p.1 p.2).q_tot)) =
          rs.map fun r => (r.ℓ_root, r.q_ret, r.q_tot) from h bag.relays trR fun _ _ => ⟨rfl, rfl, rfl⟩
    intro rs; induction rs with | nil => intro _ _; rfl | cons r rs ih =>
      intro tr hp; obtain ⟨h1, h2, h3⟩ := hp r (.head _)
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, h1, h2, h3]
      exact congrArg _ (ih (fun z hz => tr z (.tail _ hz)) (fun z hz => hp z (.tail _ hz)))
  have hcanc : bag'.cancelledFracSym = bag.cancelledFracSym := by
    funext ℓ_r; unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs; congr 1
    have hmp : bag'.wands.map (·.parkedIn) = bag.wands.map (·.parkedIn) := by
      have := congrArg (List.map fun t => t.2.2.2) hw_eq; simpa [List.map_map, Function.comp_def] using this
    suffices h : ∀ (ws' : List (CallShrRegionWand T GF Eff pc S' L' γt)) (ws : List (CallShrRegionWand T GF Eff pc S L γt)),
        ws'.map (·.parkedIn) = ws.map (·.parkedIn) →
        (ws'.flatMap fun w => w.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ_r) then p.q_in.val else (0 : Rat)) =
        (ws.flatMap fun w => w.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ_r) then p.q_in.val else (0 : Rat)) from
      h bag'.wands bag.wands hmp
    intro ws'; induction ws' with | nil => intro ws hm; cases ws <;> simp at hm; rfl | cons w' ws' ih =>
      intro ws hm; cases ws with | nil => simp at hm | cons w ws =>
        simp only [List.map_cons, List.cons.injEq] at hm
        simp only [List.flatMap_cons, hm.1, ih ws hm.2]
  have hwf_tr : ∀ {Ω Ω' : SymState},
      (∀ aid₀ ℓ sn, (∃ A ∈ Ω.abs, A.id = aid₀ ∧ AbsProjEntry.loanShr ℓ sn ∈ A.entries) →
        ∃ A' ∈ Ω'.abs, A'.id = aid₀ ∧ AbsProjEntry.loanShr ℓ sn ∈ A'.entries) →
      CallShrWandsBag.WandListWf Ω bag.wands bag.relays →
      CallShrWandsBag.WandListWf Ω' bag'.wands bag'.relays := fun {Ω Ω'} hshr_abs hwf => by
    have hr2 : bag'.relays.map (fun r => (r.ℓ_root, r.q_tot)) = bag.relays.map (fun r => (r.ℓ_root, r.q_tot)) := by
      have := congrArg (List.map fun t => (t.1, t.2.2)) hr_eq; simpa [List.map_map, Function.comp_def] using this
    clear hinv hr_eq hcanc hret_old hpark_old
    dsimp only [bag'] at hw_eq ⊢
    suffices haux : ∀ (ws' : List (CallShrRegionWand T GF Eff pc S' L' γt)) (ws : List (CallShrRegionWand T GF Eff pc S L γt)),
        (∀ w ∈ ws, ∀ p ∈ w.retLoans, L' p.1 = L p.1 ∧ S'.get? (L' p.1) = S.get? (L p.1)) →
        ws'.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
          ws.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) →
        CallShrWandsBag.WandListWf Ω ws bag.relays → CallShrWandsBag.WandListWf Ω' ws' bag'.relays from
      haux _ bag.wands hL_ret hw_eq hwf
    intro ws'; induction ws' with
    | nil => intro ws _ heq _; cases ws <;> simp at heq; trivial
    | cons w' ws' ih =>
      intro ws hL_ws heq hw_c; cases ws with | nil => simp at heq | cons w ws =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨ho, hrL, hrC, hpI⟩, htl⟩
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hw_c
        refine ⟨⟨by simpa [hrL] using h1.1, fun p hp => ?_⟩, fun p hp w1 hw1 p1 hp1 => ?_, fun p hp => ?_,
          fun q hq hnc => by rw [hpI] at hq; rw [ho]; exact h4 q hq hnc, fun q hq hc => ?_,
          by simpa [hrC] using h6, fun c hc => by simpa [hrL, hrC] using h7 c (by simpa [hrC] using hc),
          fun p hp hnc => ?_, ih ws (fun z hz => hL_ws z (.tail _ hz)) htl h9⟩
        · obtain ⟨hp2, pin, hS_p, hsc⟩ := h1.2 p (hrL ▸ hp)
          have htr := hL_ws w (.head _) p (hrL ▸ hp)
          exact ⟨hp2, pin, htr.2.trans hS_p, hsc⟩
        · have hm := List.mem_map_of_mem (f := fun w : CallShrRegionWand T GF Eff pc S' L' γt => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) hw1
          rw [htl, List.mem_map] at hm; rcases hm with ⟨w0, hw0, hwe⟩
          simp only [Prod.mk.injEq] at hwe
          exact h2 p (hrL ▸ hp) w0 hw0 p1 (hwe.2.1 ▸ hp1)
        · refine ⟨fun q hq => (h3 p (hrL ▸ hp)).1 q (hpI ▸ hq), fun w1 hw1 q hq => ?_⟩
          have hm := List.mem_map_of_mem (f := fun w : CallShrRegionWand T GF Eff pc S' L' γt => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) hw1
          rw [htl, List.mem_map] at hm; rcases hm with ⟨w0, hw0, hwe⟩
          simp only [Prod.mk.injEq] at hwe
          exact (h3 p (hrL ▸ hp)).2 w0 hw0 q (hwe.2.2.2 ▸ hq)
        · have h5₀ := h5 q (hpI ▸ hq) hc
          refine ⟨h5₀.1.imp (fun ⟨A, hA, hid, sn, hsn⟩ =>
              let ⟨A', hA', hid', hsn'⟩ := hshr_abs w'.ownerAid q.ℓ_in sn ⟨A, hA, ho.symm ▸ hid, hsn⟩
              ⟨A', hA', hid', sn, hsn'⟩)
            (fun ⟨r, hr, hr1⟩ => by
              have hm := List.mem_map_of_mem (f := fun r : CallRelayLedgerEntry T GF Eff pc S L γt => (r.ℓ_root, r.q_tot)) hr
              rw [← hr2, List.mem_map] at hm; rcases hm with ⟨r', hr', hre⟩
              exact ⟨r', hr', hr1 ▸ (Prod.mk.inj hre).1⟩),
            fun w1 hw1 pr hpr hnc he => by
              have hm := List.mem_map_of_mem (f := fun w : CallShrRegionWand T GF Eff pc S' L' γt => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) hw1
              rw [htl, List.mem_map] at hm; rcases hm with ⟨w0, hw0, hwe⟩
              simp only [Prod.mk.injEq] at hwe
              exact hwe.1.symm.trans ((h5₀.2 w0 hw0 pr (hwe.2.1 ▸ hpr) (fun hc => hnc (hwe.2.2.1 ▸ hc)) he).trans ho.symm)⟩
        · rcases h8 p (hrL ▸ hp) (fun hc => hnc (hrC ▸ hc)) with ⟨A, hA, hid, sn, hsn⟩ | ⟨r, hr, hr1, hr2_eq⟩
          · obtain ⟨A', hA', hid', hsn'⟩ := hshr_abs w'.ownerAid p.1 sn ⟨A, hA, ho.symm ▸ hid, hsn⟩
            exact Or.inl ⟨A', hA', hid', sn, hsn'⟩
          · have hm := List.mem_map_of_mem (f := fun r : CallRelayLedgerEntry T GF Eff pc S L γt => (r.ℓ_root, r.q_tot)) hr
            rw [← hr2, List.mem_map] at hm; rcases hm with ⟨r', hr', hre⟩
            exact Or.inr ⟨r', hr', hr1 ▸ (Prod.mk.inj hre).1, hr2_eq ▸ (Prod.mk.inj hre).2⟩
  refine ⟨bag', hinv, hw_eq, rfl, hr_eq, rfl, hcanc, fun w' hw' p hp => ?_, fun w' hw' p hp => ?_,
    (fun r hr => ⟨trR r hr, List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩, rfl, rfl, rfl⟩), hwf_tr⟩
  · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'; rcases hw' with ⟨w, hw, rfl⟩
    rw [(hL_col w hw p hp).2]; exact hret_old w hw p hp
  · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'; rcases hw' with ⟨w, hw, rfl⟩
    rw [(hL_pk w hw p hp).2]; exact hpark_old w hw p hp

theorem sp_write_shr_ledgers_comp {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {krate : Crate} {fd : FunDecl} {γt : LLBCThreadId}
    (sc : CharonStateCtx T GF Eff pc krate fd) (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) {h : SymHole} {w_old w_new : SymVal}
    (L' : LLBC.Loan → LLBC.Loan) (S' : ShrLoanPin T GF Eff pc) (ℓ_new : LLBC.Loan) (As : List RegionAbs)
    (F_loc' : LocalId → BorShrFracMap) (F_anon' : LLBC.Unnamed → BorShrFracMap)
    (F_abs' F_abs_free' : AbsId → List AbsEntryFrac)
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁) (hfreshLoan : Ω.LoanFresh ℓ_new)
    (hΩ'_eq : Ω' = Ω₁.pushAbsList As) (hfresh_As : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = wit.L ℓ)
    (hS'_all : ∀ ℓ ∈ Ω.allLoans, S'.get? (L' ℓ) = wit.S.get? (wit.L ℓ))
    (hS'_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      ∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) →
        L' ℓ = wit.L ℓ ∧ S'.get? (L' ℓ) = wit.S.get? (wit.L ℓ))
    (hS'_abs_phys : ∀ e_a ∈ wit.absLedger.entries, S'.get? e_a.ℓ_phys = some e_a.pin)
    (hS'_bag_ret : ∀ w ∈ wit.callShrBag.wands, ∀ p ∈ w.retLoans, L' p.1 = wit.L p.1 ∧ S'.get? (L' p.1) = wit.S.get? (wit.L p.1))
    (hS'_bag_col : ∀ w ∈ wit.callShrBag.wands, ∀ p ∈ w.retCollected, L' p.1 = wit.L p.1 ∧ S'.get? (L' p.1) = wit.S.get? (wit.L p.1))
    (hS'_bag_pk : ∀ w ∈ wit.callShrBag.wands, ∀ p ∈ w.parkedIn, L' p.ℓ_in = wit.L p.ℓ_in ∧ S'.get? (L' p.ℓ_in) = wit.S.get? (wit.L p.ℓ_in))
    (hS'_bag_rel : ∀ r ∈ wit.callShrBag.relays, L' r.ℓ_root = wit.L r.ℓ_root ∧ S'.get? (L' r.ℓ_root) = wit.S.get? (wit.L r.ℓ_root))
    (hfr_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e → e.valSym.containsLoan ℓ_new = false)
    (hfr_in : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e → e.inner.containsLoan ℓ_new = false)
    (hpin_all : AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (hsymBF : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag)
    (hfAbsF : CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag)
    (hw_pin_sub : (∀ ℓ, w_new.containsLoanShr ℓ = true → (ℓ = ℓ_new ∧ (S'.get? (L' ℓ_new)).isSome = true) ∨ w_old.containsLoanShr ℓ = true) ∧
      (∀ ℓ, w_new.containsBorrowShrRes ℓ = true → w_old.containsBorrowShrRes ℓ = true) ∧ (∀ σ, w_new.containsSymB σ = true → w_old.containsSymB σ = true))
    (hAs_no_sh : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ ℓ, e.containsLoanShr ℓ = false ∧ e.containsBorrowShrRes ℓ = false)
    (hAs_no_bs : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ ℓ ty, e ≠ .borrowShr ℓ ty)
    (hall_loans_sub : ∀ ℓ ∈ Ω'.allLoans, ℓ = ℓ_new ∨ ℓ ∈ Ω.allLoans)
    (hfr_bag_rel : ∀ r ∈ wit.callShrBag.relays, r.ℓ_root ≠ ℓ_new)
    (hAs_no_sb : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ σ, e.containsSymB σ = false)
    (h_ent_shr : ∀ A ∈ As, InterpAbsEntriesF sc.env L' wit.Γ wit.Γ_symB_free S' γt A.entries (F_abs_free' A.id) ⊣⊢@{IProp GF} emp)
    (hF_abs_ne : ∀ id, (∀ A ∈ As, A.id ≠ id) → F_abs' id = wit.F_abs id)
    (hF_abs_free_ne : ∀ id, (∀ A ∈ As, A.id ≠ id) → F_abs_free' id = wit.F_abs_free id)
    (hF_As_len : ∀ A ∈ As, (F_abs' A.id).length = A.entries.length ∧ F_abs_free' A.id = F_abs' A.id)
    (hF_As_nopark : ∀ A ∈ As, ∀ f ∈ F_abs' A.id, f ≠ .parked)
    (hsum_eq : ∀ (b : Bool) ℓ_p F_a, F_a = F_abs' →
      (if b then stateShrFracSumSym (fun ℓ => S'.ownsSnapFn (L' ℓ)) sc.env.krate Ω' wit.Γ_symB F_loc' F_anon' F_a ℓ_p wit.complSyms
       else stateShrFracSumPhys S'.ownsSnapFn sc.env.krate Ω' wit.Γ_symB L' F_loc' F_anon' F_a ℓ_p wit.complSyms) =
      (if b then stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms
       else stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms))
    (hres_eq : ∀ ℓ_p, stateResOnlyFracSum (fun ℓ => S'.ownsSnapFn (L' ℓ)) Ω' id F_loc' F_anon' F_abs' ℓ_p = stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω id wit.F_loc wit.F_anon wit.F_abs ℓ_p)
    (hval_sb_loc : ∀ ℓ_p x v, Ω₁.getLocal? x = some (.live v) → ∃ v₀, Ω.getLocal? x = some (.live v₀) ∧ valSymBShrFracSum S'.ownsSnapFn wit.Γ_symB L' ℓ_p v = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v₀)
    (hval_sb_an : ∀ ℓ_p u v, Ω₁.getAnon? u = some v → ∃ v₀, Ω.getAnon? u = some v₀ ∧ valSymBShrFracSum S'.ownsSnapFn wit.Γ_symB L' ℓ_p v = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v₀)
    (hshr_iff : ∀ ℓ_r, SymStateContainsBorrowShr Ω' ℓ_r ↔ SymStateContainsBorrowShr Ω ℓ_r)
    (hAs_sum0 : ∀ A ∈ As, ∀ ℓp, absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓp A.entries = 0 ∧ absEntriesSymBShrFracSum S'.ownsSnapFn wit.Γ_symB L' A.entries (F_abs' A.id) ℓp = 0)
    (_hnodup_As : (As.map RegionAbs.id).Nodup) :
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ∗
      wit.absLedger.inv ∗ wit.callShrBag.inv ∗ ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms ⊢@{IProp GF}
      ∃ (bag' : CallShrWandsBag T GF Eff pc S' L' γt)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env L' wit.Γ_symB S' γt Ω' F_loc' F_anon' F_abs' wit.shrReqs wit.complSyms bag'.cancelledFracSym),
        ⌜(∀ ℓ_r ℓ_p, RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
            RootShrShadowed sc.env.krate S'.ownsSnapFn Ω' wit.Γ_symB L' F_loc' F_anon' F_abs' ℓ_r ℓ_p wit.complSyms) ∧
         (∀ x v, Ω'.getLocal? x = some (.live v) → ∀ ℓ, (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) → (S'.get? (L' ℓ)).isSome = true) ∧
         (∀ u v, Ω'.getAnon? u = some v → ∀ ℓ, (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) → (S'.get? (L' ℓ)).isSome = true) ∧
         (∀ A ∈ Ω'.abs, ∀ e ∈ A.entries, ∀ ℓ, (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) → (S'.get? (L' ℓ)).isSome = true) ∧
         (∀ σ e, (Ω'.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
           (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (S'.get? (L' ℓ)).isSome = true) ∧
           (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → (S'.get? (L' ℓ)).isSome = true)) ∧
         (∀ w ∈ bag'.wands, ∀ p ∈ w.retCollected, (S'.get? (L' p.1)).isSome = true) ∧
         (∀ w ∈ bag'.wands, ∀ p ∈ w.parkedIn, (S'.get? (L' p.ℓ_in)).isSome = true) ∧
         bag'.subpins = [] ∧
         bag'.addrPins = wit.callShrBag.addrPins ∧
         CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free bag' ∧
         CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries, e'.aid = e.aid ∧ e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
         (∀ r ∈ wit.callShrBag.relays, ∃ r' ∈ bag'.relays, r'.ℓ_phys = r.ℓ_phys ∧ r'.q_tot = r.q_tot ∧ r'.pin = r.pin)⌝ ∗
        InterpAbsShrDagEager sc.env L' wit.Γ wit.Γ_symB_free S' γt wit.shrReqs F_abs_free' Ω' ∗
        absLedger'.inv ∗ bag'.inv ∗ ComplSymsTokBag sc.env.krate L' wit.Γ_symB S' γt wit.complSyms := by
  have heq_abs := SymHole.write?_abs_eq hwrite
  have hΓ_free_eq : ∀ σ, wit.Γ_symB_free.get? σ = wit.Γ_symB.get? σ := fun σ =>
    (hsymBF.2.2 σ).1 fun s hs => by rw [hsymBF.1] at hs; cases hs
  have hsh_tr : ∀ ℓ_r ℓ_p, RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
      RootShrShadowed sc.env.krate S'.ownsSnapFn Ω' wit.Γ_symB L' F_loc' F_anon' F_abs' ℓ_r ℓ_p wit.complSyms := fun ℓ_r ℓ_p hsh => by
    rcases hsh with ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩
    have hsbi_eq : ∀ R e, e.inner.containsLoan ℓ_new = false →
        symBInnerFracSum sc.env.krate L' R ℓ_p e = symBInnerFracSum sc.env.krate wit.L R ℓ_p e := fun R e hin =>
      sp_symBInnerFracSumCore_congr_L sc.env.krate L' wit.L R ℓ_p ℓ_new hL_ne e.inner e.valSym e.origTy hin
    refine ⟨⟨fun x v hx => let ⟨v₀, hx₀, heq⟩ := hval_sb_loc ℓ_p x v (by simpa [hΩ'_eq, SymState.pushAbsList, SymState.getLocal?] using hx); heq ▸ (hl x v₀ hx₀).imp id (hshr_iff ℓ_r).mpr,
      fun u v hu => let ⟨v₀, hu₀, heq⟩ := hval_sb_an ℓ_p u v (by simpa [hΩ'_eq, SymState.pushAbsList, SymState.getAnon?] using hu); heq ▸ (ha u v₀ hu₀).imp id (hshr_iff ℓ_r).mpr,
      fun B hB => ?_, ?_⟩, ⟨fun ℓ_v hne hL => ?_, fun ℓ_v hne hL => ?_⟩⟩
    · simp only [hΩ'_eq, SymState.pushAbsList, heq_abs, List.mem_append] at hB; rcases hB with hB0 | hBA
      · rw [hF_abs_ne B.id (fun A hA he => hfresh_As A hA ⟨B, hB0, he.symm⟩)]
        have heq_pb : absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p B.entries = absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p B.entries := by
          unfold absProjBorrowsShrFracSum; congr 1; refine List.map_congr_left fun e he => ?_
          cases e with
          | projBorrows σ _ R =>
            dsimp only; cases hg : wit.Γ_symB.get? σ with
            | none => rfl
            | some entry =>
              have hmσ : Ω.containsSymB σ := Or.inr (Or.inr ⟨B, hB0, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsSymB]⟩⟩)
              dsimp only; rw [sp_typedValShrFracSum_congr_L sc.env.krate L' wit.L R ℓ_p ℓ_new hL_ne _ _ _ (hfr_sb σ entry (Or.inl hmσ) hg), hsbi_eq R entry (hfr_in σ entry (Or.inl hmσ) hg)]
          | _ => rfl
        have heq_esb : absEntriesSymBShrFracSum S'.ownsSnapFn wit.Γ_symB L' B.entries (wit.F_abs B.id) ℓ_p =
            absEntriesSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L B.entries (wit.F_abs B.id) ℓ_p := by
          have hB_l : ∀ e ∈ B.entries, ∀ ℓ, e.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun e he ℓ hc => (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨B, hB0, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
          have hB_sb : ∀ e ∈ B.entries, ∀ σ, e.containsSymB σ = true → Ω.containsSymB σ := fun e he σ hs => Or.inr (Or.inr ⟨B, hB0, List.any_eq_true.mpr ⟨e, he, hs⟩⟩)
          have hLo : ∀ e ∈ B.entries, ∀ ℓ, e.containsLoan ℓ = true → L' ℓ = wit.L ℓ ∧ S'.ownsSnapFn (L' ℓ) = wit.S.ownsSnapFn (wit.L ℓ) := fun e he ℓ hl =>
            let hne : ℓ ≠ ℓ_new := fun heq => hfreshLoan ((mem_allLoans_iff_containsLoan Ω _).mp (heq ▸ hB_l e he ℓ hl)); ⟨hL_ne ℓ hne, by simp [ShrLoanPin.ownsSnapFn, hS'_all ℓ (hB_l e he ℓ hl)]⟩
          clear hl ha hab hcp hs hr heq_pb
          revert hB_l hB_sb hLo; generalize B.entries = es; generalize (wit.F_abs B.id) = fs; intro hB_l hB_sb hLo
          induction es generalizing fs with
          | nil => cases fs <;> simp [absEntriesSymBShrFracSum]
          | cons e es ihe =>
            cases fs with
            | nil => simp [absEntriesSymBShrFracSum]
            | cons f fs =>
              have hih := ihe fs (fun g hg => hB_l g (.tail _ hg)) (fun g hg => hB_sb g (.tail _ hg)) (fun g hg => hLo g (.tail _ hg))
              simp only [absEntriesSymBShrFracSum_cons, hih]; congr 1
              cases e with
              | borrowMut ℓ' v =>
                cases f with
                | sub _ =>
                  have hv := (sp_valFracSums_congr_L_o S'.ownsSnapFn wit.S.ownsSnapFn L' wit.L wit.Γ_symB ℓ_p v BorShrFracMap.empty
                    (fun ℓ hl => hLo (.borrowMut ℓ' v) (.head _) ℓ (by simp [AbsProjEntry.containsLoan, hl]))
                    (fun σ entry hsb hg ℓ hl => let h := hS'_sb σ entry (Or.inl (hB_sb (.borrowMut ℓ' v) (.head _) σ (by simp [AbsProjEntry.containsSymB, hsb]))) hg ℓ hl; ⟨h.1, by simp [ShrLoanPin.ownsSnapFn, h.2]⟩)).2.2
                  cases v <;> first | rfl | exact hv
                | _ => cases v <;> rfl
              | loanShr ℓ' sn =>
                cases f with
                | sub _ =>
                  have hc' := hLo (.loanShr ℓ' sn) (.head _) ℓ' (by simp [AbsProjEntry.containsLoan])
                  dsimp [absEntrySymBShrFracVal]; rw [hc'.2]
                  split; { rfl }; exact (sp_valFracSums_congr_L_o S'.ownsSnapFn wit.S.ownsSnapFn L' wit.L wit.Γ_symB ℓ_p sn BorShrFracMap.empty
                    (fun ℓ hl => hLo (.loanShr ℓ' sn) (.head _) ℓ (by simp [AbsProjEntry.containsLoan, hl]))
                    (fun σ entry hsb hg ℓ hl => let h := hS'_sb σ entry (Or.inl (hB_sb (.loanShr ℓ' sn) (.head _) σ (by simp [AbsProjEntry.containsSymB, hsb]))) hg ℓ hl; ⟨h.1, by simp [ShrLoanPin.ownsSnapFn, h.2]⟩)).2.2
                | _ => rfl
              | _ => cases f <;> rfl
        rw [heq_pb, heq_esb]; exact (hab B hB0).imp id (hshr_iff ℓ_r).mpr
      · left; rw [(hAs_sum0 B hBA ℓ_p).1, (hAs_sum0 B hBA ℓ_p).2, Rat.add_zero]
    · rw [show complSymsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p wit.complSyms = complSymsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p wit.complSyms from by
        unfold complSymsShrFracSum; congr 1; refine List.map_congr_left fun σ hσ => ?_
        cases hg : wit.Γ_symB.get? σ with | none => rfl | some entry =>
          dsimp; rw [sp_typedValShrFracSum_congr_L sc.env.krate L' wit.L [.erased] ℓ_p ℓ_new hL_ne _ _ _ (hfr_sb σ entry (Or.inr hσ) hg),
            hsbi_eq [.erased] entry (hfr_in σ entry (Or.inr hσ) hg)]]; exact hcp.imp id (hshr_iff ℓ_r).mpr
    · by_cases hvn : ℓ_v = ℓ_new
      · subst hvn; left; have hs' := hsum_eq true ℓ_v F_abs' rfl; dsimp at hs'; rw [hs']
        exact (sp_state_sums_zero_of_L_ne (krate := sc.env.krate) (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id wit.F_loc wit.F_anon wit.F_abs wit.complSyms Ω ℓ_v
          (fun ℓ hℓ he => hfreshLoan ((mem_allLoans_iff_containsLoan Ω _).mp (he ▸ hℓ)))
          (fun σ e hc hg => ⟨(fun ℓ hl he => by dsimp only [id] at he; subst he; rw [hfr_sb σ e hc hg] at hl; cases hl),
            (fun ℓ hl he => by dsimp only [id] at he; subst he; rw [hfr_in σ e hc hg] at hl; cases hl)⟩)).1
      · have hs' := hsum_eq true ℓ_v F_abs' rfl; dsimp at hs'; rw [hs']; exact (hs ℓ_v hne ((hL_ne ℓ_v hvn).symm.trans hL)).imp id (hshr_iff ℓ_r).mpr
    · by_cases hvn : ℓ_v = ℓ_new
      · subst hvn; rw [hres_eq ℓ_v]
        exact (sp_state_sums_zero_of_L_ne (krate := sc.env.krate) (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id wit.F_loc wit.F_anon wit.F_abs wit.complSyms Ω ℓ_v
          (fun ℓ hℓ he => hfreshLoan ((mem_allLoans_iff_containsLoan Ω _).mp (he ▸ hℓ)))
          (fun σ e hc hg => ⟨(fun ℓ hl he => by dsimp only [id] at he; subst he; rw [hfr_sb σ e hc hg] at hl; cases hl),
            (fun ℓ hl he => by dsimp only [id] at he; subst he; rw [hfr_in σ e hc hg] at hl; cases hl)⟩)).2.1
      · rw [hres_eq ℓ_v]; exact hr ℓ_v hne ((hL_ne ℓ_v hvn).symm.trans hL)
  have hplug_ls : ∀ (ℓ : LLBC.Loan) (C : SymValCtx) (w : SymVal), (C.plug w).containsLoanShr ℓ = true ↔ w.containsLoanShr ℓ = true ∨ (C.plug (.bool false)).containsLoanShr ℓ = true := fun ℓ C w => by
    rw [SymVal.containsLoanShr_plug, SymVal.containsLoanShr_plug, Bool.or_eq_true, Bool.or_eq_true]; simp [SymVal.containsLoanShr]; exact Or.comm
  have hplug_br : ∀ (ℓ : LLBC.Loan) (C : SymValCtx) (w : SymVal), (C.plug w).containsBorrowShrRes ℓ = true ↔ w.containsBorrowShrRes ℓ = true ∨ (C.plug (.bool false)).containsBorrowShrRes ℓ = true := fun ℓ C w => by
    rw [SymVal.containsBorrowShrRes_plug, SymVal.containsBorrowShrRes_plug, Bool.or_eq_true, Bool.or_eq_true]; simp [SymVal.containsBorrowShrRes]; exact Or.comm
  have hpin_sub : (∀ x v, Ω'.getLocal? x = some (.live v) → ∀ ℓ, (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) → (S'.get? (L' ℓ)).isSome = true) ∧
      (∀ u v, Ω'.getAnon? u = some v → ∀ ℓ, (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) → (S'.get? (L' ℓ)).isSome = true) ∧
      (∀ A ∈ Ω'.abs, ∀ e ∈ A.entries, ∀ ℓ, (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) → (S'.get? (L' ℓ)).isSome = true) ∧
      (∀ σ e, (Ω'.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
        (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (S'.get? (L' ℓ)).isSome = true) ∧
        (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → (S'.get? (L' ℓ)).isSome = true)) := by
    refine ⟨fun x v hx ℓ hor => ?_, fun u v hu ℓ hor => ?_, fun B hB e he ℓ hor => ?_, fun σ e hc hg => ?_⟩
    · have hx1 : Ω₁.getLocal? x = some (.live v) := by simpa [hΩ'_eq, SymState.pushAbsList, SymState.getLocal?] using hx
      rcases hor with hl | hr
      · by_cases hs : (S'.get? (L' ℓ)).isSome = true; { exact hs }
        obtain ⟨x₀, v₀, hx₀, hl₀⟩ := (sp_symHole_loc_an_sub_of_write hread hwrite (SymVal.containsLoanShr ℓ) (hplug_ls ℓ)
          (fun hw => (hw_pin_sub.1 ℓ hw).elim (fun ⟨heq, hs1⟩ => absurd (heq ▸ hs1) hs) id)).1 x v hx1 hl
        rw [hS'_all ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x₀, v₀, hx₀, SymVal.containsLoan_of_containsLoanShr hl₀⟩))]; exact hpin_all.1 x₀ v₀ hx₀ ℓ (Or.inl hl₀)
      · obtain ⟨x₀, v₀, hx₀, hr₀⟩ := (sp_symHole_loc_an_sub_of_write hread hwrite (SymVal.containsBorrowShrRes ℓ) (hplug_br ℓ) (hw_pin_sub.2.1 ℓ)).1 x v hx1 hr
        rw [hS'_all ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x₀, v₀, hx₀, SymVal.containsLoan_of_containsBorrowShrRes hr₀⟩))]; exact hpin_all.1 x₀ v₀ hx₀ ℓ (Or.inr hr₀)
    · have hu1 : Ω₁.getAnon? u = some v := by simpa [hΩ'_eq, SymState.pushAbsList, SymState.getAnon?] using hu
      rcases hor with hl | hr
      · by_cases hs : (S'.get? (L' ℓ)).isSome = true; { exact hs }
        obtain ⟨u₀, v₀, hu₀, hl₀⟩ := (sp_symHole_loc_an_sub_of_write hread hwrite (SymVal.containsLoanShr ℓ) (hplug_ls ℓ)
          (fun hw => (hw_pin_sub.1 ℓ hw).elim (fun ⟨heq, hs1⟩ => absurd (heq ▸ hs1) hs) id)).2 u v hu1 hl
        rw [hS'_all ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u₀, v₀, hu₀, SymVal.containsLoan_of_containsLoanShr hl₀⟩)))]; exact hpin_all.2.1 u₀ v₀ hu₀ ℓ (Or.inl hl₀)
      · obtain ⟨u₀, v₀, hu₀, hr₀⟩ := (sp_symHole_loc_an_sub_of_write hread hwrite (SymVal.containsBorrowShrRes ℓ) (hplug_br ℓ) (hw_pin_sub.2.1 ℓ)).2 u v hu1 hr
        rw [hS'_all ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u₀, v₀, hu₀, SymVal.containsLoan_of_containsBorrowShrRes hr₀⟩)))]; exact hpin_all.2.1 u₀ v₀ hu₀ ℓ (Or.inr hr₀)
    · simp only [hΩ'_eq, SymState.pushAbsList, heq_abs, List.mem_append] at hB; rcases hB with hB0 | hBA
      · rw [hS'_all ℓ ((mem_allLoans_iff_containsLoan Ω _).mpr (Or.inr (Or.inr (Or.inr ⟨B, hB0, List.any_eq_true.mpr ⟨e, he, hor.elim AbsProjEntry.containsLoan_of_containsLoanShr AbsProjEntry.containsLoan_of_containsBorrowShrRes⟩⟩))))]
        exact hpin_all.2.2.1 B hB0 e he ℓ hor
      · exfalso; rcases hor with hl | hr; { exact absurd hl (by simp [(hAs_no_sh B hBA e he ℓ).1]) }; exact absurd hr (by simp [(hAs_no_sh B hBA e he ℓ).2])
    · have hσ : Ω.containsSymB σ ∨ σ ∈ wit.complSyms := hc.imp_left fun hσ => by
        rcases hσ with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hb⟩
        · exact Or.inl ((sp_symHole_loc_an_sub_of_write hread hwrite (SymVal.containsSymB σ) (sp_containsSymB_plug_iff σ) (hw_pin_sub.2.2 σ)).1 x v (by simpa [hΩ'_eq, SymState.pushAbsList, SymState.getLocal?] using hx) hv)
        · exact Or.inr (Or.inl ((sp_symHole_loc_an_sub_of_write hread hwrite (SymVal.containsSymB σ) (sp_containsSymB_plug_iff σ) (hw_pin_sub.2.2 σ)).2 u v (by simpa [hΩ'_eq, SymState.pushAbsList, SymState.getAnon?] using hu) hv))
        · simp only [hΩ'_eq, SymState.pushAbsList, heq_abs, List.mem_append] at hB; rcases hB with hB0 | hBA; exact Or.inr (Or.inr ⟨B, hB0, hb⟩)
          exfalso; simp only [RegionAbs.containsSymB, List.any_eq_true] at hb; rcases hb with ⟨e_b, he_b, hcb⟩; rw [hAs_no_sb B hBA e_b he_b σ] at hcb; cases hcb
      have hpin := hpin_all.2.2.2.1 σ e hσ hg
      refine ⟨fun ℓ hb => ?_, fun ℓ hlr => ?_⟩
      · rw [(hS'_sb σ e hσ hg ℓ (Or.inl (SymVal.containsLoan_of_containsBorrowShrRes hb))).2]; exact hpin.1 ℓ hb
      · rw [(hS'_sb σ e hσ hg ℓ (Or.inr (hlr.elim SymBInnerSnap.containsLoan_of_containsLoanShr SymBInnerSnap.containsLoan_of_containsBorrowShrRes))).2]; exact hpin.2 ℓ hlr
  obtain ⟨bag', hBagTrans, hw_eq_bag, hbag_sub_nil, hr_eq_bag, hbag_addr, hbag_canc, hbag_ret', hbag_pk', hbag_rel', hwand_wf_tr⟩ :=
    sp_callShrWandsBag_congr_LS wit.callShrBag hsymBF.1 hS'_bag_ret hS'_bag_col hS'_bag_pk hS'_bag_rel
      wit.callShrBagRetPinned wit.callShrBagParkedPinned
  have hsymBF' : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free bag' :=
    ⟨hbag_sub_nil, by rw [hbag_sub_nil]; exact .nil, fun σ => ⟨fun _ => hΓ_free_eq σ, fun s hs => False.elim (by rw [hbag_sub_nil] at hs; cases hs)⟩⟩
  have hpark_frac_eq : ∀ aid idx, bag'.parkedActiveFracAt aid idx = wit.callShrBag.parkedActiveFracAt aid idx :=
    os_bag_parkedActiveFracAt_congr bag' wit.callShrBag (by
      have := congrArg (List.map fun t => t.2.2.2) hw_eq_bag
      have aux : ∀ {S₁ S₂ : ShrLoanPin T GF Eff pc} {L₁ L₂ : LLBC.Loan → LLBC.Loan}
          (ws₁ : List (CallShrRegionWand T GF Eff pc S₁ L₁ γt)) (ws₂ : List (CallShrRegionWand T GF Eff pc S₂ L₂ γt)),
          ws₁.map (fun w => w.parkedIn) = ws₂.map (fun w => w.parkedIn) →
          ws₁.map (fun w => w.parkedIn.map fun p => (p.isCancelled, p.aid, p.idx, p.q_in)) =
            ws₂.map (fun w => w.parkedIn.map fun p => (p.isCancelled, p.aid, p.idx, p.q_in)) := by
        intro _ _ _ _ ws₁ ws₂ h; induction ws₁ generalizing ws₂ with
        | nil => cases ws₂ <;> simp at h; rfl
        | cons w₁ ws₁ ih =>
          cases ws₂ with
          | nil => simp at h
          | cons w₂ ws₂ =>
            simp only [List.map_cons, List.cons.injEq] at h ⊢; exact ⟨by rw [h.1], ih ws₂ h.2⟩
      exact aux bag'.wands wit.callShrBag.wands (by simpa [List.map_map, Function.comp_def] using this))
  have hfAbsF' : CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag' := by
    have hnd_r' : (bag'.relays.map (·.ℓ_root)).Nodup := by
      have hm : bag'.relays.map (·.ℓ_root) = wit.callShrBag.relays.map (·.ℓ_root) := by
        have := congrArg (List.map fun t => t.1) hr_eq_bag; simpa [List.map_map, Function.comp_def] using this
      rw [hm]; exact hfAbsF.2.1.1
    refine ⟨fun w' hw' p hp hnc => ?_, ⟨hnd_r', fun r' hr' => ?_⟩, fun B hB => ?_, hwand_wf_tr (fun aid₀ ℓ sn ⟨A, hA, hid, hsn⟩ =>
        ⟨A, by simp [hΩ'_eq, SymState.pushAbsList, heq_abs, hA], hid, hsn⟩) hfAbsF.2.2.2⟩
    · obtain ⟨w, hw, hwe⟩ := by
        have hmem := List.mem_map_of_mem (f := fun w : CallShrRegionWand T GF Eff pc S' L' γt => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) hw'
        rw [hw_eq_bag, List.mem_map] at hmem; exact hmem
      obtain ⟨A, hA, hid, ty, hget⟩ := hfAbsF.1 w hw p ((Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hwe).2).2).2 ▸ hp) hnc
      exact ⟨A, by simp [hΩ'_eq, SymState.pushAbsList, heq_abs, hA], hid, ty, hget⟩
    · have hmem := List.mem_map_of_mem (f := fun r : CallRelayLedgerEntry T GF Eff pc S' L' γt => (r.ℓ_root, r.q_ret, r.q_tot)) hr'
      rw [hr_eq_bag, List.mem_map] at hmem; rcases hmem with ⟨r, hr, hre⟩
      obtain ⟨h1, h23⟩ := Prod.mk.inj hre; obtain ⟨h2, h3⟩ := Prod.mk.inj h23
      obtain ⟨hno, hsum⟩ := hfAbsF.2.1.2 r hr
      refine ⟨fun hc => ?_, ?_⟩
      · rcases hall_loans_sub r'.ℓ_root ((mem_allLoans_iff_containsLoan Ω' r'.ℓ_root).mpr hc) with heq | h0
        · exact hfr_bag_rel r hr (h1.trans heq)
        · exact hno ((mem_allLoans_iff_containsLoan Ω r.ℓ_root).mp (h1 ▸ h0))
      · rw [hbag_canc, ← h1, ← h2, ← h3]; exact hsum
    · simp only [hΩ'_eq, SymState.pushAbsList, heq_abs, List.mem_append] at hB
      rcases hB with hB0 | hBA
      · have hneB : ∀ A ∈ As, A.id ≠ B.id := fun A hA he => hfresh_As A hA ⟨B, hB0, he.symm⟩
        rw [hF_abs_ne B.id hneB, hF_abs_free_ne B.id hneB]
        obtain ⟨hnp, hl1, hl2, hloop⟩ := hfAbsF.2.2.1 B hB0
        refine ⟨hnp, hl1, hl2, fun idx e he => ?_⟩
        have h0 := hloop idx e he; cases e with
        | borrowShr ℓ_in _ =>
          rw [hpark_frac_eq B.id idx]
          refine ⟨fun w' hw' p hp hnc ha hi => ?_, h0.2⟩
          have hmem := List.mem_map_of_mem (f := fun w : CallShrRegionWand T GF Eff pc S' L' γt => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) hw'
          rw [hw_eq_bag, List.mem_map] at hmem; rcases hmem with ⟨w, hw, hwe⟩
          exact h0.1 w hw p ((Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hwe).2).2).2 ▸ hp) hnc ha hi
        | _ => exact h0
      · obtain ⟨hl1, hfeq⟩ := hF_As_len B hBA
        refine ⟨hF_As_nopark B hBA, hl1, hfeq ▸ hl1, fun idx e he => ?_⟩
        have hm := List.mem_of_getElem? he
        cases e with
        | borrowShr ℓ_in ty => exact absurd rfl (hAs_no_bs B hBA _ hm ℓ_in ty)
        | _ => rw [hfeq]
  obtain ⟨absLedger', hAbsLed, habs_entries⟩ := wit.absLedger.transport_congr_full
    (L₂ := L') (Γ_symB₂ := wit.Γ_symB) (S₂ := S') (Ω₂ := Ω') (F_loc₂ := F_loc') (F_anon₂ := F_anon')
    (F_abs₂ := F_abs') (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms) (cancelledSym₂ := bag'.cancelledFracSym)
    (fun ℓ_r ⟨B, hB, sn, hs⟩ => by
      simp only [hΩ'_eq, SymState.pushAbsList, heq_abs, List.mem_append] at hB
      rcases hB with hB0 | hBA; exact ⟨B, hB0, sn, hs⟩
      exact absurd hs (fun hm => by have := (hAs_no_sh B hBA _ hm ℓ_r).1; simp [AbsProjEntry.containsLoanShr] at this))
    (fun e_a _ =>
      have hne_a : e_a.ℓ_root ≠ ℓ_new := fun he => by
        subst he; obtain ⟨A, hA, _, sn, hs⟩ := e_a.hosted
        exact hfreshLoan (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hs, by simp [AbsProjEntry.containsLoan]⟩⟩)))
      (hL_ne e_a.ℓ_root hne_a).trans e_a.hL)
    hS'_abs_phys (fun e_a _ _ => let ⟨B, hB, hid, sn, hs⟩ := e_a.hosted; ⟨B, by simp [hΩ'_eq, SymState.pushAbsList, heq_abs, hB], hid, sn, hs⟩)
    (fun e_a _ B hB hid hc q hlk => by
      simp only [hΩ'_eq, SymState.pushAbsList, heq_abs, List.mem_append] at hB
      rcases hB with hB0 | hBA; exact e_a.hq_tot B hB0 hid hc q hlk
      obtain ⟨A, hA, hid0, _⟩ := e_a.hosted; exact absurd (hid0.trans hid.symm) (fun h => hfresh_As B hBA ⟨A, hA, h⟩))
    (fun e_a _ => by
      have hsm := hsum_eq true e_a.ℓ_root F_abs' rfl; dsimp at hsm; rw [hsm, hbag_canc])
  iintro ⟨HshrDag, HabsLed, Hbag, Hcomp⟩
  irevert HshrDag; unfold InterpAbsShrDagEager; iintro ⟨%⟨hnd_s, hmem_s, hfr_s⟩, HshrList⟩
  have hshr_repack : ([∗list] B ∈ Ω.abs, OwnAbsShrEntryEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt (wit.shrReqs B.id) B (wit.F_abs_free B.id)) ⊢@{IProp GF}
      InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω := by
    iintro Hl; unfold InterpAbsShrDagEager; isplitr; { ipureintro; exact ⟨hnd_s, hmem_s, hfr_s⟩ }; iexact Hl
  ihave Hshr0 := hshr_repack $$ HshrList
  ihave Hshr1 := (InterpAbsShrDagEager_congr_ctx wit.Γ wit.Γ wit.Γ_symB_free wit.Γ_symB_free wit.S S'
    (fun ℓ hℓ => (hL_ne ℓ fun he => hfreshLoan ((mem_allLoans_iff_containsLoan Ω _).mp (he ▸ hℓ))).symm)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun B hB e he σ entry hsb hg =>
      let hm : Ω.containsSymB σ := Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, by cases e <;> simp_all [ovsAbsEntryContainsSymB, AbsProjEntry.containsSymB]⟩⟩)
      have hg0 : wit.Γ_symB.get? σ = some entry := (hΓ_free_eq σ).symm.trans hg
      ⟨fun ℓ h => (hS'_sb σ entry (Or.inl hm) hg0 ℓ h).1.symm, fun _ _ => rfl,
       fun ℓ ho => (hS'_sb σ entry (Or.inl hm) hg0 ℓ (by
         rcases ho with h | h | h | h
         · exact Or.inl (SymVal.containsLoan_of_containsLoanShr h)
         · exact Or.inl (SymVal.containsLoan_of_containsBorrowShrRes h)
         · exact Or.inr (SymBInnerSnap.containsLoan_of_containsLoanShr h)
         · exact Or.inr (SymBInnerSnap.containsLoan_of_containsBorrowShrRes h))).2.symm⟩)
    (fun B hB e he ℓ hor => by
      have hm := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, hor.elim AbsProjEntry.containsLoan_of_containsLoanShr AbsProjEntry.containsLoan_of_containsBorrowShrRes⟩⟩)))
      exact (hS'_all ℓ hm).symm)).1 $$ Hshr0
  irevert Hshr1; unfold InterpAbsShrDagEager; iintro ⟨_, Hshr_old⟩
  have hshr_fin_lem : ([∗list] B ∈ Ω.abs, OwnAbsShrEntryEager sc.env L' wit.Γ wit.Γ_symB_free S' γt (wit.shrReqs B.id) B (wit.F_abs_free B.id)) ⊢@{IProp GF}
      InterpAbsShrDagEager sc.env L' wit.Γ wit.Γ_symB_free S' γt wit.shrReqs F_abs_free' Ω' := by
    iintro Hshr_old
    have hBs : ∀ Bs : List RegionAbs, (∀ A ∈ Bs, Ω.AbsIdFresh A.id) →
        (∀ A ∈ Bs, InterpAbsEntriesF sc.env L' wit.Γ wit.Γ_symB_free S' γt A.entries (F_abs_free' A.id) ⊣⊢@{IProp GF} emp) →
        ⊢@{IProp GF} ([∗list] B ∈ Bs, OwnAbsShrEntryEager sc.env L' wit.Γ wit.Γ_symB_free S' γt (wit.shrReqs B.id) B (F_abs_free' B.id)) := by
      intro Bs hf he; induction Bs with
      | nil =>
        iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      | cons B Bs ihB =>
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitr
        · rw [hfr_s B.id (hf B (.head _))]; iapply sp_ownAbsShrEntryEager_of_nil_shrReqs; exact (he B (.head _)).2
        · exact ihB (fun A hA => hf A (.tail _ hA)) (fun A hA => he A (.tail _ hA))
    unfold InterpAbsShrDagEager; isplitr
    · ipureintro; refine ⟨?_, ?_, ?_⟩
      · have hfm : (Ω'.abs.flatMap fun B => wit.shrReqs B.id) = (Ω.abs.flatMap fun B => wit.shrReqs B.id) := by
          simp only [hΩ'_eq, SymState.pushAbsList, heq_abs, List.flatMap_append]
          have hnil : (As.flatMap fun B => wit.shrReqs B.id) = [] := List.flatMap_eq_nil_iff.mpr fun A hA => hfr_s A.id (hfresh_As A hA)
          rw [hnil, List.append_nil]
        rw [hfm]; exact hnd_s
      · simp only [hΩ'_eq, SymState.pushAbsList, heq_abs, List.mem_append]; intro B hB p hp
        rcases hB with hB0 | hBA; exact hmem_s B hB0 p hp; rw [hfr_s B.id (hfresh_As B hBA)] at hp; cases hp
      · intro id hf; exact hfr_s id fun ⟨B, hB, hid⟩ => hf ⟨B, by simp [hΩ'_eq, SymState.pushAbsList, heq_abs, hB], hid⟩
    · simp only [hΩ'_eq, SymState.pushAbsList, heq_abs]; iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
      isplitl [Hshr_old]
      · iapply (BigSepL.bigSepL_mono fun {_} {B} hB => by
          rw [hF_abs_free_ne B.id (fun A hA he => hfresh_As A hA ⟨B, List.mem_of_getElem? hB, he.symm⟩)])
        iexact Hshr_old
      · iapply hBs As hfresh_As h_ent_shr
  ihave Hshr_fin := hshr_fin_lem $$ Hshr_old
  have hcomp_lem := (ComplSymsTokBag_congr_env sc.env.krate γt wit.complSyms (fun _ _ => rfl)
    (fun σ hs entry hg ℓ hb => let h := hS'_sb σ entry (Or.inr hs) hg ℓ (hb.imp SymVal.containsLoan_of_containsBorrowShrRes SymBInnerSnap.containsLoan_of_containsBorrowShrRes); ⟨h.1.symm, h.2.symm⟩)).1
  ihave Hcomp' := hcomp_lem $$ Hcomp
  iexists bag', absLedger'; isplitr
  · ipureintro; exact ⟨hsh_tr, hpin_sub.1, hpin_sub.2.1, hpin_sub.2.2.1, hpin_sub.2.2.2,
      hbag_ret', hbag_pk', hbag_sub_nil, hbag_addr, hsymBF', hfAbsF',
      (fun e' he' => let ⟨e, he, h1, h2, h3, h4, _⟩ := habs_entries e' he'; ⟨e, he, h1, h2, h3, h4⟩), hbag_rel'⟩
  isplitl [Hshr_fin]; { unfold InterpAbsShrDagEager; iexact Hshr_fin }
  iframe Hcomp'; isplitl [HabsLed]; { iapply hAbsLed; iexact HabsLed }; iapply hBagTrans; iexact Hbag

theorem sp_write_oneAbs_core_transport_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) {h : SymHole} {w_old w_new : SymVal}
    (L' : LLBC.Loan → LLBC.Loan) (U' : LLBC.Loan → Option Nat) (ℓ_new : LLBC.Loan)
    (useAlias : Bool) (ℓ₀ : LLBC.Loan) {aid : AbsId} {regions : List RegionVar} {entries : List AbsProjEntry}
    (f_new : List AbsEntryFrac) (backFn : SlotValMap sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap sc.ctx))
    (slotRes₀ slotRes' : SlotResMap sc.ctx GF) (ectx₀ : EdgeResCtx sc.ctx GF) (P_extra : IProp GF)
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁)
    (hfreshLoan : Ω.LoanFresh ℓ_new) (hfreshAbs : Ω.AbsIdFresh aid)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω) (hwf_step : StateWF krate sc.opaqueAdts sc.ext (Ω₁.pushAbs { id := aid, regions, entries }))
    (_hinj : ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L)
    (hwire : CharonWireCoherent Ω (if useAlias then (env_exec.mintFreshLoan Ω.allLoans ℓ_new).aliasInnerLoan ℓ_new ℓ₀ else env_exec.mintFreshLoan Ω.allLoans ℓ_new).innerOrigin ectx₀)
    (hpin_all : AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (hsymBF : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag)
    (hfAbsF : CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag)
    (_huns : UnsizeReadyInv sc.ctx slotRes₀ wit.L wit.U Ω)
    (henv₀_m : (env_exec.mintFreshLoan Ω.allLoans ℓ_new).innerOrigin ℓ_new = ℓ_new ∧ ℓ_new ∈ (env_exec.mintFreshLoan Ω.allLoans ℓ_new).usedOrigins ∧
      (∀ o ∈ env_exec.usedOrigins, o ∈ (env_exec.mintFreshLoan Ω.allLoans ℓ_new).usedOrigins))
    (hio_ℓ₀ : useAlias = true → ℓ₀ ∈ Ω.allLoans) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = wit.L ℓ) (hU_old : ∀ ℓ ∈ Ω.allLoans, U' (L' ℓ) = wit.U (wit.L ℓ))
    (hsr_loan_eq : ∀ ℓ τ a, ℓ ≠ ℓ_new → slotRes' (.loan ℓ) τ a = slotRes₀ (.loan ℓ) τ a)
    (hsr_nonloan_eq : ∀ k τ a, (∀ ℓ, k ≠ .loan ℓ) → slotRes' k τ a = slotRes₀ k τ a)
    (hsr_fin : SlotResEraseCoherent sc.ctx slotRes₀ wit.L wit.U (· ∈ Ω.allLoans) → SlotResEraseCoherent sc.ctx slotRes' L' U' (· ∈ (Ω₁.pushAbs { id := aid, regions, entries }).allLoans))
    (hno_ls_new : ∀ e ∈ entries, ∀ ℓ, e.containsLoanShr ℓ = false ∧ e.containsBorrowShrRes ℓ = false)
    (hno_bs_new : ∀ e ∈ entries, ∀ ℓ ty, e ≠ .borrowShr ℓ ty)
    (hA_new_no_sb : ∀ e ∈ entries, ∀ σ, e.containsSymB σ = false)
    (hlen_f_new : f_new.length = entries.length)
    (hf_new_nopark : ∀ f ∈ f_new, f ≠ .parked)
    (h_ent_shr : ∀ L₀, InterpAbsEntriesF sc.env L₀ wit.Γ wit.Γ_symB_free wit.S γt entries f_new ⊣⊢@{IProp GF} emp)
    (hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig (Ω₁.pushAbs { id := aid, regions, entries }) wit.Γ wit.Γ_symB wit.S L'
      ((if useAlias then (env_exec.mintFreshLoan Ω.allLoans ℓ_new).aliasInnerLoan ℓ_new ℓ₀ else env_exec.mintFreshLoan Ω.allLoans ℓ_new).insertBack aid backFn)
      wit.vals_symB wit.extShrLoans)
    (hinj' : ExtRootLoanMapInj sc.ext (Ω₁.pushAbs { id := aid, regions, entries }) sc.sglob L')
    (hproj' : ProjSlotTyCoherent Ω → ProjSlotTyCoherent (Ω₁.pushAbs { id := aid, regions, entries }))
    (hmut' : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω → MutLoanSlotTyCoherent sc.env L' U' (Ω₁.pushAbs { id := aid, regions, entries }))
    (hwire_compat : ∀ A₂ ∈ Ω.abs, ∀ ℓ₂ ty₂, .loanMut ℓ₂ ty₂ ∈ A₂.entries →
      let env₁ := if useAlias then (env_exec.mintFreshLoan Ω.allLoans ℓ_new).aliasInnerLoan ℓ_new ℓ₀ else env_exec.mintFreshLoan Ω.allLoans ℓ_new
      ∀ ℓ₁ ty₁, .loanMut ℓ₁ ty₁ ∈ entries → env₁.innerOrigin ℓ₁ = env₁.innerOrigin ℓ₂ →
      ∀ r τ₁ τ₂, ty₁.giveBackSlotTy? [r] = some τ₁ → ty₂.giveBackSlotTy? [r] = some τ₂ →
        mutBorrowLoanTyCompat τ₁ τ₂ = true ∨ mutBorrowLoanTyCompat τ₂ τ₁ = true)
    (hwire_self : ∀ ℓ₁ ty₁, .loanMut ℓ₁ ty₁ ∈ entries → ∀ ℓ₂ ty₂, .loanMut ℓ₂ ty₂ ∈ entries →
      let env₁ := if useAlias then (env_exec.mintFreshLoan Ω.allLoans ℓ_new).aliasInnerLoan ℓ_new ℓ₀ else env_exec.mintFreshLoan Ω.allLoans ℓ_new
      env₁.innerOrigin ℓ₁ = env₁.innerOrigin ℓ₂ → ∀ r, ty₁.giveBackSlotTy? [r] = ty₂.giveBackSlotTy? [r])
    (hwire_bm_inj : ∀ ℓ₁ v₁ ty₁, .borrowMut ℓ₁ v₁ ∈ entries → v₁.absBorrowMutPointeeTy? = some ty₁ → ty₁.hasBorrows = true →
      ∀ ℓ₂ v₂ ty₂, .borrowMut ℓ₂ v₂ ∈ entries → v₂.absBorrowMutPointeeTy? = some ty₂ → ty₂.hasBorrows = true → ℓ₁ ≠ ℓ₂ →
      (if useAlias then (env_exec.mintFreshLoan Ω.allLoans ℓ_new).aliasInnerLoan ℓ_new ℓ₀ else env_exec.mintFreshLoan Ω.allLoans ℓ_new).innerOrigin ℓ₁ ≠
      (if useAlias then (env_exec.mintFreshLoan Ω.allLoans ℓ_new).aliasInnerLoan ℓ_new ℓ₀ else env_exec.mintFreshLoan Ω.allLoans ℓ_new).innerOrigin ℓ₂)
    (huns_upd : UnsizeReadyInv sc.ctx slotRes' L' U' (Ω₁.pushAbs { id := aid, regions, entries }))
    (hfr_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e → e.valSym.containsLoan ℓ_new = false)
    (hfr_in : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e → e.inner.containsLoan ℓ_new = false)
    (hfr_led : ∀ e ∈ wit.ledger.entries, e.snap.containsLoan ℓ_new = false)
    (hfr_bag : (∀ w ∈ wit.callShrBag.wands,
        (∀ p ∈ w.retLoans, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w.retCollected, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_new)) ∧
      (∀ r ∈ wit.callShrBag.relays, r.ℓ_root ≠ ℓ_new))
    (hsum_eq : ∀ o (b : Bool) ℓ_p F_abs', F_abs' aid = f_new → (∀ id, id ≠ aid → F_abs' id = wit.F_abs id) →
      (if b then stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (L' ℓ)) sc.env.krate (Ω₁.pushAbs { id := aid, regions, entries }) wit.Γ_symB wit.F_loc wit.F_anon F_abs' ℓ_p wit.complSyms
       else stateShrFracSumPhys o sc.env.krate (Ω₁.pushAbs { id := aid, regions, entries }) wit.Γ_symB L' wit.F_loc wit.F_anon F_abs' ℓ_p wit.complSyms) =
      (if b then stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms
       else stateShrFracSumPhys o sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms))
    (hres_eq : ∀ ℓ_p F_abs', F_abs' aid = f_new → (∀ id, id ≠ aid → F_abs' id = wit.F_abs id) →
      stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (L' ℓ)) (Ω₁.pushAbs { id := aid, regions, entries }) id wit.F_loc wit.F_anon F_abs' ℓ_p =
      stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω id wit.F_loc wit.F_anon wit.F_abs ℓ_p)
    (hshr_sub_Ω₁ : ∀ ℓ_r, SymHoleHostedLoanShr Ω₁ ℓ_r → SymHoleHostedLoanShr Ω ℓ_r)
    (hshr_fwd_Ω₁ : ∀ ℓ_r sn, (∃ h_s : SymHole, h_s.read? Ω = some (.loanShr ℓ_r sn)) →
      ∃ h_s' : SymHole, h_s'.read? Ω₁ = some (.loanShr ℓ_r sn))
    (hw_sub : (∀ ℓ, w_new.containsLoanShr ℓ = true → w_old.containsLoanShr ℓ = true) ∧
      (∀ ℓ, w_new.containsBorrowShrRes ℓ = true → w_old.containsBorrowShrRes ℓ = true) ∧
      (∀ σ, w_new.containsSymB σ = true → w_old.containsSymB σ = true))
    (hshr_iff : ∀ ℓ_r, SymStateContainsBorrowShr (Ω₁.pushAbs { id := aid, regions, entries }) ℓ_r ↔ SymStateContainsBorrowShr Ω ℓ_r)
    (hall_loans_sub : ∀ ℓ ∈ (Ω₁.pushAbs { id := aid, regions, entries }).allLoans, ℓ = ℓ_new ∨ ℓ ∈ Ω.allLoans)
    (hval_sb_loc : ∀ o ℓ_p x v, Ω₁.getLocal? x = some (.live v) → ∃ v₀, Ω.getLocal? x = some (.live v₀) ∧
      valSymBShrFracSum o wit.Γ_symB L' ℓ_p v = valSymBShrFracSum o wit.Γ_symB wit.L ℓ_p v₀)
    (hval_sb_an : ∀ o ℓ_p u v, Ω₁.getAnon? u = some v → ∃ v₀, Ω.getAnon? u = some v₀ ∧
      valSymBShrFracSum o wit.Γ_symB L' ℓ_p v = valSymBShrFracSum o wit.Γ_symB wit.L ℓ_p v₀)
    (hA_new_sum0 : ∀ L₀ ℓp, absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓp entries = 0 ∧
      absEntriesSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB L₀ entries f_new ℓp = 0)
    (hA_dag : let A_new : RegionAbs := { id := aid, regions, entries }
      let env₁ := if useAlias then (env_exec.mintFreshLoan Ω.allLoans ℓ_new).aliasInnerLoan ℓ_new ℓ₀ else env_exec.mintFreshLoan Ω.allLoans ℓ_new
      let env' := env₁.insertBack aid backFn
      ectx₀.outWiresOf aid = [] → ectx₀.consumers aid = [] → edgesExtraOut wit.edges aid = [] →
      P_extra ⊢@{IProp GF} OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs L' wit.Γ wit.Γ_symB wit.S γt slotRes' U' ectx₀ env' wit.edges A_new f_new)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hextPin : extPin Ω wit.L wit.S slotRes₀ wit.U wit.edges ectx₀ wit.F_abs wit.shrReqs wit.extShrRetired)
    (hExtPin :
      let A_new : RegionAbs := { id := aid, regions, entries }
      let Ω' := Ω₁.pushAbs A_new
      let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == aid then f_new else wit.F_abs id
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extPin Ω wit.L wit.S slotRes₀ wit.U wit.edges ectx₀ wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' L' wit.S slotRes' U' wit.edges ectx₀ F_abs' wit.shrReqs wit.extShrRetired) :
    let A_new : RegionAbs := { id := aid, regions, entries }
    let Ω' := Ω₁.pushAbs A_new
    let env₁ := if useAlias then (env_exec.mintFreshLoan Ω.allLoans ℓ_new).aliasInnerLoan ℓ_new ℓ₀ else env_exec.mintFreshLoan Ω.allLoans ℓ_new
    let env' := env₁.insertBack aid backFn
    let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == aid then f_new else wit.F_abs id
    let F_abs_free' : AbsId → List AbsEntryFrac := fun id => if id == aid then f_new else wit.F_abs_free id
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt slotRes₀ wit.U ectx₀ wit.edges wit.F_abs Ω env₁ ∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ∗
    wit.ledger.inv ∗ wit.absLedger.inv ∗ wit.callShrBag.inv ∗ wit.statRes.inv ∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms ∗ P_extra ⊢@{IProp GF}
      ∃ (bag' : CallShrWandsBag T GF Eff pc wit.S L' γt)
        (ledger' : LocalShrLoanLedger T GF Eff pc sc.env L' wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env L' wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.shrReqs wit.complSyms bag'.cancelledFracSym)
        (statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S L' γt (Ω'.crateStaticView sc.sglobSig)),
        ⌜StateWF krate sc.opaqueAdts sc.ext Ω' ∧
         SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω' wit.Γ wit.Γ_symB wit.S L' env' wit.vals_symB wit.extShrLoans ∧
         ExtRootLoanMapInj sc.ext Ω' sc.sglob L' ∧
         CharonWireCoherent Ω' env'.innerOrigin ectx₀ ∧
         AllShrRefLoansPinned Ω' wit.Γ_symB wit.S L' (ledger'.entries.map (·.snap)) wit.complSyms ∧
         UnsizeReadyInv sc.ctx slotRes' L' U' Ω' ∧
         (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries,
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin ∧ e'.place = e.place ∧
           e'.snap = e.snap ∧ e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy ∧ e'.q_ret = e.q_ret ∧
           e'.F_snap = e.F_snap ∧ e'.ownSnapRel = e.ownSnapRel) ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = e.aid ∧ e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
         (∀ w ∈ bag'.wands, ∀ p ∈ w.retCollected, (wit.S.get? (L' p.1)).isSome = true) ∧
         (∀ w ∈ bag'.wands, ∀ p ∈ w.parkedIn, (wit.S.get? (L' p.ℓ_in)).isSome = true) ∧
         bag'.subpins = [] ∧
         bag'.addrPins = wit.callShrBag.addrPins ∧
         CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free bag' ∧
         CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag' ∧
         (∀ r ∈ wit.callShrBag.relays, ∃ r' ∈ bag'.relays, r'.ℓ_phys = r.ℓ_phys ∧ r'.q_tot = r.q_tot ∧ r'.pin = r.pin) ∧
         extPin Ω' L' wit.S slotRes' U' wit.edges ectx₀ F_abs' wit.shrReqs wit.extShrRetired⌝ ∗
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L' wit.Γ wit.Γ_symB wit.S γt slotRes' U' ectx₀ wit.edges F_abs' Ω' env' ∗
        InterpAbsShrDagEager sc.env L' wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs F_abs_free' Ω' ∗
        ledger'.inv ∗ absLedger'.inv ∗ bag'.inv ∗ statRes'.inv ∗ ComplSymsTokBag sc.env.krate L' wit.Γ_symB wit.S γt wit.complSyms := by
  intro A_new Ω' env₁ env' F_abs' F_abs_free'
  iintro ⟨Hdag, HshrDag, Hled, HabsLed, Hbag, Hstat, Hcomp, Hext⟩
  have hwf' := hwf_step; have heq_abs := SymHole.write?_abs_eq hwrite
  have hfreshAbs₁ : Ω₁.AbsIdFresh aid := fun ⟨B, hB, hid⟩ => hfreshAbs ⟨B, by rw [← heq_abs]; exact hB, hid⟩
  have hno_child₁ : ∀ C ∈ Ω₁.abs, aid ∉ C.parents := fun C hC hm =>
    let ⟨B, hB, hBid⟩ := hwf.partialWF.parentsWF.targets_exist C (heq_abs ▸ hC) aid hm
    hfreshAbs ⟨B, hB, hBid⟩
  have hused_sub : ∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins := fun o ho => by
    have h1 := henv₀_m.2.2 o ho; dsimp [env', SymExecEnv.insertBack, env₁]; cases useAlias; { exact h1 }; exact List.mem_cons_of_mem _ h1
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfb_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
  have hio_new_1 : env₁.innerOrigin ℓ_new ∈ env'.usedOrigins := by
    dsimp [env', SymExecEnv.insertBack, env₁]; cases hb : useAlias
    · simp only [Bool.false_eq_true, ↓reduceIte, henv₀_m.1]; exact henv₀_m.2.1
    · simp [SymExecEnv.aliasInnerLoan]
  have hio' : ∀ ℓ ∈ Ω'.allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins := fun ℓ hℓ => (hall_loans_sub ℓ hℓ).elim (· ▸ hio_new_1) (hio_d ℓ)
  have hpres_old : ∀ B ∈ Ω₁.abs,
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt slotRes₀ wit.U ectx₀ env₁ wit.edges B (wit.F_abs B.id) ⊢@{IProp GF}
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs L' wit.Γ wit.Γ_symB wit.S γt slotRes' U' ectx₀ env' wit.edges B (F_abs' B.id) := fun B hB => by
    have hB0 : B ∈ Ω.abs := heq_abs ▸ hB; have hB_ne : B.id ≠ aid := fun he => hfreshAbs ⟨B, hB0, he⟩
    simp only [F_abs', beq_false_of_ne hB_ne, Bool.false_eq_true, ↓reduceIte]
    have hmem_B : ∀ {ℓ}, (∃ e ∈ B.entries, e.containsLoan ℓ = true) → ℓ ∈ Ω.allLoans := fun {ℓ} ⟨e, he, hc⟩ =>
      (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨B, hB0, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
    have hL_in : ∀ ℓ t, .loanMut ℓ t ∈ B.entries → wit.L ℓ = L' ℓ := fun ℓ t hm =>
      (hL_ne ℓ fun he => hfreshLoan ((mem_allLoans_iff_containsLoan Ω _).mp (he ▸ hmem_B ⟨_, hm, by simp [AbsProjEntry.containsLoan]⟩))).symm
    have hL_out : ∀ ℓ v, .borrowMut ℓ v ∈ B.entries → wit.L ℓ = L' ℓ := fun ℓ v hm =>
      (hL_ne ℓ fun he => hfreshLoan ((mem_allLoans_iff_containsLoan Ω _).mp (he ▸ hmem_B ⟨_, hm, by simp [AbsProjEntry.containsLoan]⟩))).symm
    have hU_in : ∀ ℓ t, .loanMut ℓ t ∈ B.entries → (∃ e_sl, ovsStripPatternsCore t = .slice e_sl) → wit.U (wit.L ℓ) = U' (L' ℓ) := fun ℓ t hm _ =>
      (hU_old ℓ (hmem_B ⟨_, hm, by simp [AbsProjEntry.containsLoan]⟩)).symm
    have hU_out : ∀ ℓ v τ, .borrowMut ℓ v ∈ B.entries → v.absBorrowMutPointeeTy? = some τ → (∃ e_sl, ovsStripPatternsCore τ = .slice e_sl) → wit.U (wit.L ℓ) = U' (L' ℓ) := fun ℓ v τ hm _ _ =>
      (hU_old ℓ (hmem_B ⟨_, hm, by simp [AbsProjEntry.containsLoan]⟩)).symm
    have hsr_B : ∀ p ∈ absInKeys B ++ ectx₀.inWiresOf B.id ++ absOutKeys B ++ ectx₀.outWiresOf B.id, ∀ a : sc.ctx.carrier p.2, slotRes₀ p.1 p.2 a ⊣⊢@{IProp GF} slotRes' p.1 p.2 a := fun p hp a => by
      by_cases hkl : ∃ ℓ, p.1 = .loan ℓ
      · obtain ⟨ℓ, hℓ⟩ := hkl; have hne : ℓ ≠ ℓ_new := fun he => by
          subst he; simp only [List.mem_append] at hp; rcases hp with ((hp | hp) | hp) | hp
          · dsimp [absInKeys] at hp; rw [List.mem_flatMap] at hp; rcases hp with ⟨e, he, hp⟩
            cases e with
            | loanMut ℓ' _ =>
              dsimp only [absInKeysOfEntry] at hp; simp only [List.mem_singleton] at hp; rw [hp] at hℓ; cases hℓ
              exact hfreshLoan ((mem_allLoans_iff_containsLoan Ω _).mp (hmem_B ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩))
            | projLoans _ _ _ =>
              simp only [absInKeysOfEntry, List.mem_filterMap] at hp; rcases hp with ⟨_, _, hmap⟩
              obtain ⟨_, _, hpeq⟩ := Option.map_eq_some_iff.mp hmap; rw [← congrArg Prod.fst hpeq] at hℓ; cases hℓ
            | symProj _ _ _ b =>
              cases b <;> simp only [absInKeysOfEntry, List.mem_filterMap, List.not_mem_nil] at hp
              rcases hp with ⟨_, _, hmap⟩; obtain ⟨_, _, hpeq⟩ := Option.map_eq_some_iff.mp hmap; rw [← congrArg Prod.fst hpeq] at hℓ; cases hℓ
            | _ => simp [absInKeysOfEntry] at hp
          · dsimp only [EdgeResCtx.inWiresOf] at hp; simp only [List.mem_append, List.mem_map] at hp
            rcases hp with ⟨⟨_, _, _⟩, _, hpeq⟩ | ⟨⟨_, _, _⟩, _, hpeq⟩ <;> (rw [← congrArg Prod.fst hpeq] at hℓ; cases hℓ)
          · dsimp [absOutKeys] at hp; rw [List.mem_flatMap] at hp; rcases hp with ⟨e, he, hp⟩
            cases e with
            | borrowMut ℓ' _ =>
              dsimp only [absOutKeysOfEntry] at hp; rw [List.mem_map] at hp; rcases hp with ⟨_, _, hpeq⟩; rw [← congrArg Prod.fst hpeq] at hℓ; cases hℓ
              exact hfreshLoan ((mem_allLoans_iff_containsLoan Ω _).mp (hmem_B ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩))
            | projBorrows _ _ _ =>
              simp only [absOutKeysOfEntry, List.mem_filterMap] at hp; rcases hp with ⟨_, _, hmap⟩
              obtain ⟨_, _, hpeq⟩ := Option.map_eq_some_iff.mp hmap; rw [← congrArg Prod.fst hpeq] at hℓ; cases hℓ
            | symProj _ _ _ b =>
              cases b <;> simp only [absOutKeysOfEntry, List.mem_filterMap, List.not_mem_nil] at hp
              rcases hp with ⟨_, _, hmap⟩; obtain ⟨_, _, hpeq⟩ := Option.map_eq_some_iff.mp hmap; rw [← congrArg Prod.fst hpeq] at hℓ; cases hℓ
            | _ => simp [absOutKeysOfEntry] at hp
          · dsimp only [EdgeResCtx.outWiresOf] at hp; simp only [List.mem_append, List.mem_map] at hp
            rcases hp with ⟨⟨_, _, _⟩, _, hpeq⟩ | ⟨⟨_, _, _⟩, _, hpeq⟩ <;> (rw [← congrArg Prod.fst hpeq] at hℓ; cases hℓ)
        rw [hℓ, hsr_loan_eq ℓ p.2 a hne]; exact .rfl
      · rw [hsr_nonloan_eq p.1 p.2 a fun ℓ h => hkl ⟨ℓ, h⟩]; exact .rfl
    exact (OwnAbsDagEntry_congr_loan_U hL_in hL_out hU_in hU_out).1.trans ((OwnAbsDagEntry_congr_slotRes hsr_B).1.trans (OwnAbsDagEntry_congr_back (by dsimp [env', SymExecEnv.insertBack]; simp [beq_false_of_ne hB_ne])))
  have hcons_clr := (hwc_d.fresh_isClearedAt aid hfreshAbs).1
  have hexOut_clr : edgesExtraOut wit.edges aid = [] := List.eq_nil_iff_forall_not_mem.mpr fun ⟨pid, _⟩ hp => by
    dsimp [edgesExtraOut] at hp; rw [List.mem_map] at hp; rcases hp with ⟨e, he, hmap⟩
    rw [List.mem_filter] at he; obtain ⟨P, hP, hPid⟩ := (hwe_d e he.1).2.1
    exact hfreshAbs ⟨P, hP, hPid ▸ beq_iff_eq.mp he.2⟩
  ihave HA_dag := hA_dag (ectx₀.outWiresOf_eq_nil_of_isClearedAt (hwc_d.fresh_isClearedAt aid hfreshAbs)) hcons_clr hexOut_clr $$ Hext
  have hwf_c1 : EdgeResCtxWF Ω₁ ectx₀ := ⟨by simpa [heq_abs] using hwc_d.1, by simpa [heq_abs] using hwc_d.2.1, by simpa [heq_abs] using hwc_d.2.2.1, by simpa [heq_abs] using hwc_d.2.2.2.1,
    by simpa [heq_abs] using hwc_d.2.2.2.2.1, by simpa [heq_abs] using hwc_d.2.2.2.2.2.1, by simpa [heq_abs] using hwc_d.2.2.2.2.2.2.1,
    fun bid hfb => hwc_d.2.2.2.2.2.2.2 bid fun ⟨B, hB, hid⟩ => hfb ⟨B, heq_abs.symm ▸ hB, hid⟩⟩
  have hclr₁ := hwf_c1.fresh_isClearedAt aid hfreshAbs₁; have hin_nil := ectx₀.inWiresOf_eq_nil_of_isClearedAt hclr₁; have hout_nil := ectx₀.outWiresOf_eq_nil_of_isClearedAt hclr₁
  have hwf_c' : EdgeResCtxWF Ω' ectx₀ := by
    refine ⟨?_, hwf_c1.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [Ω']; simp only [SymState.pushAbs, List.map_append, List.map_singleton]
      exact List.nodup_append.mpr ⟨hwf_c1.1, by simp, fun id₁ h1 id₂ h2 heq => by simp only [List.mem_map, List.mem_singleton] at h1 h2; rcases h1 with ⟨B, hB, rfl⟩; subst h2; exact hfreshAbs₁ ⟨B, hB, heq⟩⟩
    · intro P hP; dsimp only [Ω'] at hP; simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hP; rcases hP with hP | rfl
      · obtain ⟨hnd, hiff⟩ := hwf_c1.2.2.1 P hP; refine ⟨hnd, fun cid => (hiff cid).trans ⟨fun ⟨C, hC, hid, hm⟩ => ⟨C, by simp [Ω', SymState.pushAbs, hC], hid, hm⟩, fun ⟨C, hC, hid, hm⟩ => by dsimp only [Ω'] at hC; simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hC; rcases hC with hC | rfl; { exact ⟨C, hC, hid, hm⟩ }; cases hm⟩⟩
      · refine ⟨hclr₁.1 ▸ List.nodup_nil, fun cid => ⟨(fun hc => by rw [hclr₁.1] at hc; cases hc), fun ⟨C, hC, _, hm⟩ => by dsimp only [Ω'] at hC; simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hC; rcases hC with hC | rfl; { exact absurd hm (hno_child₁ C hC) }; cases hm⟩⟩
    · intro P hP k hk; dsimp only [Ω'] at hP; simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hP; rcases hP with hP | rfl
      · obtain ⟨ht, hi, ho⟩ := hwf_c1.2.2.2.1 P hP k hk
        exact ⟨ht, (fun B hB p hp => by dsimp only [Ω'] at hB; simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB; rcases hB with hB | rfl; { exact hi B hB p hp }; rw [hin_nil] at hp; cases hp),
          (fun B hB p hp => by dsimp only [Ω'] at hB; simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB; rcases hB with hB | rfl; { exact ho B hB p hp }; rw [hout_nil] at hp; cases hp)⟩
      · rw [hclr₁.2.2.2.2.2] at hk; cases hk
    · dsimp only [Ω', A_new]; simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hin_nil]; exact hwf_c1.2.2.2.2.1
    · dsimp only [Ω', A_new]; simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hout_nil]; exact hwf_c1.2.2.2.2.2.1
    · intro A₁ hA₁ B₁ hB₁ p₁ hp₁ p₂ hp₂ heq; dsimp only [Ω', A_new] at hA₁ hB₁ ⊢; simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hA₁ hB₁
      rcases hA₁ with hA₁ | rfl <;> rcases hB₁ with hB₁ | rfl; { exact hwf_c1.2.2.2.2.2.2.1 A₁ hA₁ B₁ hB₁ p₁ hp₁ p₂ hp₂ heq }; { rw [hout_nil] at hp₂; cases hp₂ }; { rw [hin_nil] at hp₁; cases hp₁ }; rw [hin_nil] at hp₁; cases hp₁
    · intro bid hfb; exact hwf_c1.2.2.2.2.2.2.2 bid fun ⟨B, hB, hid⟩ => hfb ⟨B, by simp [Ω', SymState.pushAbs, hB], hid⟩
  have hwf_e' : HandoffEdgesWF Ω' wit.edges := fun e he => let ⟨hs, ⟨P, hP, hp⟩, ⟨C, hC, hc, hm⟩⟩ := hwe_d e he
    ⟨hs, ⟨P, by simp [Ω', SymState.pushAbs, heq_abs, hP], hp⟩, ⟨C, by simp [Ω', SymState.pushAbs, heq_abs, hC], hc, hm⟩⟩
  have hfr_abs' : ∀ bid, Ω'.AbsIdFresh bid → env'.backs bid = fun _ => pure (SlotValMap.empty sc.ctx) := fun bid hfb => by
    have hne : bid ≠ aid := fun he => hfb ⟨A_new, by simp [Ω', SymState.pushAbs], he.symm⟩
    dsimp [env', SymExecEnv.insertBack]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact hfb_d bid fun ⟨B, hB, hid⟩ => hfb ⟨B, by simp [Ω', SymState.pushAbs, heq_abs, hB], hid⟩
  have hwire_u' : ∀ B ∈ Ω'.abs, ∀ o r τ, (o, r, τ) ∈ ectx₀.innerIn B.id ++ ectx₀.innerOut B.id ++ ectx₀.outerPipeIn B.id ++ ectx₀.outerPipeOut B.id → o ∈ env'.usedOrigins := fun B hB o r τ hm => by
    dsimp only [Ω'] at hB; simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB; rcases hB with hB | rfl
    · exact hwu_d B (by rwa [← heq_abs]) o r τ hm
    · dsimp only [A_new] at hm; simp only [hclr₁.2.1, hclr₁.2.2.1, hclr₁.2.2.2.1, hclr₁.2.2.2.2.1, List.nil_append] at hm; cases hm
  have hret_u' : ∀ B ∈ Ω'.abs, ∀ k ∈ ectx₀.retiredWires B.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins := fun B hB k hk o r hko => by
    dsimp only [Ω'] at hB; simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB; rcases hB with hB | rfl
    · exact hru_d B (by rwa [← heq_abs]) k hk o r hko
    · dsimp only [A_new] at hk; rw [hclr₁.2.2.2.2.2] at hk; cases hk
  have hdag_fin_lem : ([∗list] B ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt slotRes₀ wit.U ectx₀ env₁ wit.edges B (wit.F_abs B.id)) ⊢@{IProp GF}
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs L' wit.Γ wit.Γ_symB wit.S γt slotRes' U' ectx₀ env' wit.edges A_new f_new -∗
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L' wit.Γ wit.Γ_symB wit.S γt slotRes' U' ectx₀ wit.edges F_abs' Ω' env' := by
    iintro Hl HA_dag
    unfold InterpAbsDag; isplitr; { ipureintro; exact ⟨hwf_c', hwf_e', hEnv_d, hproj' hcoh_d, hmut' hmut_d, hsr_fin hsr_d, hfr_abs', hio', hwire_u', hret_u'⟩ }
    · dsimp only [Ω']; simp only [SymState.pushAbs, heq_abs]; iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [Hl]
      · iapply (BigSepL.bigSepL_mono fun {_} {B} hB => hpres_old B (by rw [heq_abs]; exact List.mem_of_getElem? hB))
        iexact Hl
      · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
        dsimp only [F_abs', A_new]; simp only [beq_self_eq_true, ↓reduceIte]; iexact HA_dag
  ihave hdag_fin := hdag_fin_lem $$ HdagL HA_dag
  ihave ⟨%bag', %absLedger', %⟨hsh_tr, hpin_sub1, hpin_sub2, hpin_sub3, hpin_sub4, hbag_ret', hbag_pk', hbag_sub_nil, hbag_addr, hsymBF', hfAbsF', habs_cov, hbag_rel'⟩, Hshr_fin, HabsLed', Hbag', Hcomp'⟩ :=
    (sp_write_shr_ledgers_comp sc Ω Ω₁ Ω' env_exec wit L' wit.S ℓ_new [A_new] wit.F_loc wit.F_anon F_abs' F_abs_free'
      hread hwrite hfreshLoan (by simp [Ω', SymState.pushAbs, SymState.pushAbsList]) (fun B hB => by simp at hB; subst hB; exact hfreshAbs)
      hL_ne
      (fun ℓ hℓ => congrArg wit.S.get? (hL_ne ℓ fun he => hfreshLoan ((mem_allLoans_iff_containsLoan Ω _).mp (he ▸ hℓ))))
      (fun σ e hσ hg ℓ hor => let h := hL_ne ℓ (fun he => by subst he; rcases hor with hl | hl; { rw [hfr_sb σ e hσ hg] at hl; cases hl }; rw [hfr_in σ e hσ hg] at hl; cases hl); ⟨h, congrArg wit.S.get? h⟩)
      (fun e_a _ => e_a.hS)
      (fun w hw p hp => let h := hL_ne p.1 ((hfr_bag.1 w hw).1 p hp); ⟨h, congrArg wit.S.get? h⟩)
      (fun w hw p hp => let h := hL_ne p.1 ((hfr_bag.1 w hw).2.1 p hp); ⟨h, congrArg wit.S.get? h⟩)
      (fun w hw p hp => let h := hL_ne p.ℓ_in ((hfr_bag.1 w hw).2.2 p hp); ⟨h, congrArg wit.S.get? h⟩)
      (fun r hr => let h := hL_ne r.ℓ_root (hfr_bag.2 r hr); ⟨h, congrArg wit.S.get? h⟩)
      hfr_sb hfr_in hpin_all hsymBF hfAbsF ⟨fun ℓ hc => Or.inr (hw_sub.1 ℓ hc), hw_sub.2.1, hw_sub.2.2⟩
      (fun B hB => by simp at hB; subst hB; exact hno_ls_new) (fun B hB => by simp at hB; subst hB; exact hno_bs_new)
      hall_loans_sub hfr_bag.2 (fun B hB => by simp at hB; subst hB; exact hA_new_no_sb)
      (fun B hB => by simp at hB; subst hB; simpa [F_abs_free', A_new] using h_ent_shr L')
      (fun id hid => by simp [A_new] at hid; dsimp only [F_abs']; rw [beq_false_of_ne (Ne.symm hid)]; rfl)
      (fun id hid => by simp [A_new] at hid; dsimp only [F_abs_free']; rw [beq_false_of_ne (Ne.symm hid)]; rfl)
      (fun B hB => by simp at hB; subst hB; simp [A_new, F_abs', F_abs_free', hlen_f_new])
      (fun B hB f hf => by simp at hB; subst hB; simp only [A_new, F_abs', beq_self_eq_true, ↓reduceIte] at hf; exact hf_new_nopark f hf)
      (fun b ℓ_p F_a hF => hF ▸ hsum_eq wit.S.ownsSnapFn b ℓ_p F_abs' (by dsimp only [F_abs']; simp) (fun id hid => by dsimp only [F_abs']; rw [beq_false_of_ne hid]; rfl))
      (fun ℓ_p => hres_eq ℓ_p F_abs' (by dsimp only [F_abs']; simp) (fun id hid => by dsimp only [F_abs']; rw [beq_false_of_ne hid]; rfl))
      (fun ℓ_p x v => hval_sb_loc wit.S.ownsSnapFn ℓ_p x v) (fun ℓ_p u v => hval_sb_an wit.S.ownsSnapFn ℓ_p u v)
      hshr_iff (fun B hB ℓp => by simp at hB; subst hB; simp only [A_new, F_abs', beq_self_eq_true, ↓reduceIte]; exact hA_new_sum0 L' ℓp)
      (by simp))
      $$ [HshrDag HabsLed Hbag Hcomp]
  · iframe HshrDag HabsLed Hbag Hcomp
  obtain ⟨ledger', hLed, hsn_led, hled_entries⟩ := os_localLedger_transport_full wit.ledger
    (fun e_l he_l =>
      have hne_l : e_l.ℓ_root ≠ ℓ_new := fun he => by
        subst he; obtain ⟨_, hr_e⟩ := e_l.hosted; exact hfreshLoan ((mem_allLoans_iff_containsLoan Ω _).mp (sp_mem_allLoans_of_read?_loan hr_e (by simp [SymVal.containsLoan])))
      have hhost' : ∃ h_s : SymHole, h_s.read? Ω' = some (.loanShr e_l.ℓ_root e_l.snap) :=
        let ⟨h_s, hr_s⟩ := hshr_fwd_Ω₁ e_l.ℓ_root e_l.snap e_l.hosted
        ⟨h_s, by cases h_s <;> simpa [SymHole.read?, Ω', SymState.pushAbs, SymState.getLocal?, SymState.getAnon?] using hr_s⟩
      { ℓ_root := e_l.ℓ_root, snap := e_l.snap, τ_snap := e_l.τ_snap, polyTy := e_l.polyTy, place := e_l.place
        ℓ_phys := e_l.ℓ_phys, pin := e_l.pin, q_ret := e_l.q_ret, F_snap := e_l.F_snap, ownSnapRel := e_l.ownSnapRel
        hosted := hhost', hL := (hL_ne e_l.ℓ_root hne_l).trans e_l.hL, hS := e_l.hS
        hsum := by have hsm := hsum_eq wit.S.ownsSnapFn false e_l.ℓ_phys F_abs' (by dsimp only [F_abs']; simp) (fun id hid => by dsimp only [F_abs']; rw [beq_false_of_ne hid]; rfl); dsimp at hsm; rw [hsm]; exact e_l.hsum
        hshadow := hsh_tr e_l.ℓ_root e_l.ℓ_phys e_l.hshadow, unshareWand := e_l.unshareWand
        ownSnapToFrac := fun v' => (e_l.ownSnapToFrac v').trans (OwnValLoanFrac_congr_ctx sc.env γt
          (fun ℓ hl => (hL_ne ℓ fun he => by subst he; rw [hfr_led e_l he_l] at hl; cases hl).symm)
          (fun _ _ => rfl) (fun _ _ => rfl)
          (fun σ entry hsb hg =>
            have hσ := (os_symHole_read?_loanShr_syms_in_state e_l.hosted.choose_spec).2.2 σ hsb
            ⟨fun ℓ hl => (hL_ne ℓ fun he => by
               subst he; rcases hl with hl | hl
               · rw [hfr_sb σ entry (Or.inl hσ) hg] at hl; cases hl
               · rw [hfr_in σ entry (Or.inl hσ) hg] at hl; cases hl).symm,
             fun _ _ => rfl,
             fun ℓ ho => by
               have hne : ℓ ≠ ℓ_new := fun he => by
                 subst he
                 have hl : entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true := by
                   rcases ho with h | h | h | h
                   · exact Or.inl (SymVal.containsLoan_of_containsLoanShr h)
                   · exact Or.inl (SymVal.containsLoan_of_containsBorrowShrRes h)
                   · exact Or.inr (SymBInnerSnap.containsLoan_of_containsLoanShr h)
                   · exact Or.inr (SymBInnerSnap.containsLoan_of_containsBorrowShrRes h)
                 rcases hl with hl | hl; { rw [hfr_sb σ entry (Or.inl hσ) hg] at hl; cases hl }; rw [hfr_in σ entry (Or.inl hσ) hg] at hl; cases hl
               rw [hL_ne ℓ hne]⟩)
          (fun ℓ ho => by
            have hl := ho.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
            have hne : ℓ ≠ ℓ_new := fun he => by subst he; rw [hfr_led e_l he_l] at hl; cases hl
            rw [hL_ne ℓ hne])
          (fun _ _ => rfl)).1 })
    (fun _ _ => rfl) (fun _ _ => rfl) (fun ℓ_r ⟨h_s, sn_s, hr_s⟩ =>
      hshr_sub_Ω₁ ℓ_r ⟨h_s, sn_s, by cases h_s <;> simpa [SymHole.read?, Ω', SymState.pushAbs, SymState.getLocal?, SymState.getAnon?] using hr_s⟩)
  obtain ⟨statRes', hStat⟩ := sp_staticShrLoanReserve_filter_fresh (Ω' := Ω'.crateStaticView sc.sglobSig)
    wit.statRes ℓ_new (sp_loanFresh_crateStaticView sc.sglobSig hfreshLoan)
    (fun ℓ τ hs => by simpa [SymState.crateStaticView, SymState.getStaticLoan?, Ω', SymState.pushAbs, SymHole.write?_staticLoans_eq hwrite] using hs)
    (fun ℓ τ hs => by simpa [SymState.crateStaticView, SymState.getStaticLoan?, Ω', SymState.pushAbs, SymHole.write?_staticLoans_eq hwrite] using hs) hL_ne
  have hwire' : CharonWireCoherent Ω' env'.innerOrigin ectx₀ := by
    change CharonWireCoherent Ω' env₁.innerOrigin ectx₀; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro C hC x hx; dsimp only [Ω'] at hC; simp only [SymState.pushAbs, heq_abs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC | rfl
      · obtain ⟨P, hP, hp1, hp2⟩ := hwire.outerPipeIn_backed C hC x hx; exact ⟨P, by simp [Ω', SymState.pushAbs, heq_abs, hP], hp1, hp2⟩
      · rw [hclr₁.2.2.2.1] at hx; cases hx
    · intro C hC o r τ hm; dsimp only [Ω'] at hC; simp only [SymState.pushAbs, heq_abs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC | rfl
      · obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerIn_backed C hC o r τ hm
        refine ⟨hr1, hr2, hdisj.imp (fun ⟨P, hP, hp⟩ => ⟨P, by simp [Ω', SymState.pushAbs, heq_abs, hP], hp⟩)
          (fun ⟨M, hM, hmp, hcm⟩ => ⟨M, by simp [Ω', SymState.pushAbs, heq_abs, hM], hmp, hcm⟩)⟩
      · rw [hclr₁.2.1] at hm; cases hm
    · intro P hP o r τ hm; dsimp only [Ω'] at hP; simp only [SymState.pushAbs, heq_abs, List.mem_append, List.mem_singleton] at hP
      rcases hP with hP | rfl
      · obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerOut_backed P hP o r τ hm
        refine ⟨hr1, hr2, hdisj.imp (fun ⟨Al, hAl, ha⟩ => ⟨Al, by simp [Ω', SymState.pushAbs, heq_abs, hAl], ha⟩)
          (fun ⟨M, hM, hmp, hcm⟩ => ⟨M, by simp [Ω', SymState.pushAbs, heq_abs, hM], hmp, hcm⟩)⟩
      · rw [hclr₁.2.2.1] at hm; cases hm
    · intro A₁ hA₁ ℓ₁ ty₁ hm1 A₂ hA₂ ℓ₂ ty₂ hm2 heq r τ₁ τ₂ hg1 hg2
      dsimp only [Ω'] at hA₁ hA₂; simp only [SymState.pushAbs, heq_abs, List.mem_append, List.mem_singleton] at hA₁ hA₂
      rcases hA₁ with hA₁ | rfl <;> rcases hA₂ with hA₂ | rfl
      · exact hwire.loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ hm1 A₂ hA₂ ℓ₂ ty₂ hm2 heq r τ₁ τ₂ hg1 hg2
      · exact hwire_compat A₁ hA₁ ℓ₁ ty₁ hm1 ℓ₂ ty₂ hm2 heq.symm r τ₂ τ₁ hg2 hg1 |>.symm
      · exact hwire_compat A₂ hA₂ ℓ₂ ty₂ hm2 ℓ₁ ty₁ hm1 heq r τ₁ τ₂ hg1 hg2
      · have htau : τ₁ = τ₂ := Option.some.inj (hg1.symm.trans ((hwire_self ℓ₁ ty₁ hm1 ℓ₂ ty₂ hm2 heq r).trans hg2))
        subst htau; exact Or.inl (by simp [mutBorrowLoanTyCompat, sp_eqUpToRegions_refl])
    · intro A' hA' hc' ℓ₁ v₁ ty₁ hm1 hpt1 htb1 ℓ₂ v₂ ty₂ hm2 hpt2 htb2 hne
      dsimp only [Ω'] at hA'; simp only [SymState.pushAbs, heq_abs, List.mem_append, List.mem_singleton] at hA'
      rcases hA' with hA₀ | rfl
      · exact hwire.borrowMut_origin_inj A' hA₀ hc' ℓ₁ v₁ ty₁ hm1 hpt1 htb1 ℓ₂ v₂ ty₂ hm2 hpt2 htb2 hne
      · exact hwire_bm_inj ℓ₁ v₁ ty₁ hm1 hpt1 htb1 ℓ₂ v₂ ty₂ hm2 hpt2 htb2 hne
    · intro Ao hAo ℓ ty_in hm htb r τ hr hcr hgb ⟨P₀, hP₀, hp0, hr0⟩
      dsimp only [Ω'] at hAo hP₀; simp only [SymState.pushAbs, heq_abs, List.mem_append, List.mem_singleton] at hAo hP₀
      have hP0_old : P₀ ∈ Ω.abs := by rcases hP₀ with h0 | rfl; { exact h0 }; simp [A_new] at hp0
      have hAo_old : Ao ∈ Ω.abs := by rcases hAo with h0 | rfl; { exact h0 }; exact absurd hp0 (hno_child₁ P₀ (heq_abs.symm ▸ hP0_old))
      obtain ⟨Pt, hPt, hp_t, hr_t, hin_t, hex_t⟩ := hwire.innerOut_unsplit_complete_exact Ao hAo_old ℓ ty_in hm htb r τ hr hcr hgb ⟨P₀, hP0_old, hp0, hr0⟩
      exact ⟨Pt, by simp [Ω', SymState.pushAbs, heq_abs, hPt], hp_t, hr_t, hin_t, hex_t⟩
    · intro P hP hcP ℓ v₀ ty₀ hm hpt htb r τ hr hcr hgb ⟨C₀, hC₀, hp0, hr0⟩
      dsimp only [Ω'] at hP hC₀; simp only [SymState.pushAbs, heq_abs, List.mem_append, List.mem_singleton] at hP hC₀
      have hC0_old : C₀ ∈ Ω.abs := by rcases hC₀ with h0 | rfl; { exact h0 }; simp [A_new] at hp0
      have hP_old : P ∈ Ω.abs := by rcases hP with h0 | rfl; { exact h0 }; exact absurd hp0 (hno_child₁ C₀ (heq_abs.symm ▸ hC0_old))
      obtain ⟨Ct, hCt, hp_t, hr_t, hin_t, hex_t⟩ := hwire.innerIn_unreleased_complete_exact P hP_old hcP ℓ v₀ ty₀ hm hpt htb r τ hr hcr hgb ⟨C₀, hC0_old, hp0, hr0⟩
      exact ⟨Ct, by simp [Ω', SymState.pushAbs, heq_abs, hCt], hp_t, hr_t, hin_t, hex_t⟩
  have hpin_sn' : ∀ sn ∈ ledger'.entries.map (·.snap), ∀ ℓ, (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) → (wit.S.get? (L' ℓ)).isSome = true := by
    rw [hsn_led]; intro sn hsn ℓ hor
    obtain ⟨e_l, he_l, rfl⟩ := List.mem_map.mp hsn
    rw [hL_ne ℓ fun he => by subst he; have hl := hor.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes; rw [hfr_led e_l he_l] at hl; cases hl]
    exact hpin_all.2.2.2.2 e_l.snap hsn ℓ hor
  iexists bag', ledger', absLedger', statRes'
  isplitr
  · ipureintro; exact ⟨hwf', hcoh', hinj', hwire', ⟨hpin_sub1, hpin_sub2, hpin_sub3, hpin_sub4, hpin_sn'⟩, huns_upd,
      (fun e' he' => let ⟨e, he, h⟩ := hled_entries e' he'; ⟨e, he, h ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩),
      habs_cov, hbag_ret', hbag_pk', hbag_sub_nil, hbag_addr, hsymBF', hfAbsF', hbag_rel', hExtPin hwf hextPin⟩
  isplitl [hdag_fin]; { unfold InterpAbsDag; iexact hdag_fin }
  iframe Hshr_fin; isplitl [Hled]; { iapply hLed; iexact Hled }
  isplitl [HabsLed']; { iexact HabsLed' }
  isplitl [Hbag']; { iexact Hbag' }
  isplitl [Hstat]; { iapply hStat; iexact Hstat }
  iexact Hcomp'

theorem sp_extTreeMap_insert_sum_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v_old v_new : β} (hm : m[k]? = some v_old)
    (f f' : α × β → Rat) (hk : f' (k, v_new) = f (k, v_old))
    (hne : ∀ a ∈ (m.erase k).toList, f' a = f a) :
    ((m.insert k v_new).toList.map f').sum = (m.toList.map f).sum := by
  have hp1 : m.toList.Perm ((k, v_old) :: (m.erase k).toList) := by
    refine cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup m) (List.nodup_cons.mpr ⟨fun hc => by
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hc; simp at hc, cntExtTreeMap_toList_nodup (m.erase k)⟩) fun ⟨a, b⟩ => ?_
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
    constructor
    · intro h
      by_cases he : a = k
      · subst he; rw [hm] at h; cases h; exact Or.inl rfl
      · exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm he, h])
    · rintro (h | h)
      · cases h; exact hm
      · split at h; { cases h }; exact h
  have hp2 : (m.insert k v_new).toList.Perm ((k, v_new) :: (m.erase k).toList) := by
    refine cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup _) (List.nodup_cons.mpr ⟨fun hc => by
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hc; simp at hc, cntExtTreeMap_toList_nodup (m.erase k)⟩) fun ⟨a, b⟩ => ?_
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert, List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
    constructor
    · intro h
      by_cases he : k = a
      · subst he; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq] at h; subst h; exact Or.inl rfl
      · have hc : ¬ cmp k a = .eq := fun h1 => he (Std.LawfulEqCmp.compare_eq_iff_eq.mp h1)
        simp only [hc, ↓reduceIte] at h; exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, he, h])
    · rintro (h | h)
      · cases h; simp [Std.ReflCmp.compare_self]
      · by_cases he : k = a
        · subst he; simp at h
        · have hc : ¬ cmp k a = .eq := fun h1 => he (Std.LawfulEqCmp.compare_eq_iff_eq.mp h1)
          simp only [hc, ↓reduceIte]; simp only [Std.LawfulEqCmp.compare_eq_iff_eq, he, ↓reduceIte] at h; exact h
  rw [sp_rat_perm_sum_eq (hp2.map f'), sp_rat_perm_sum_eq (hp1.map f), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hk, List.map_congr_left hne]

theorem sp_plug_sum_eq_same_F (Ω : SymState) (wit_Γ_symB : SymBValEnv) (wit_complSyms : List SymId)
    (ownsSnap : LLBC.Loan → Bool) {h : SymHole} {w_old w_new : SymVal} (ℓ_new ℓ_p : LLBC.Loan)
    (_hread : h.read? Ω = some w_old) (_hns : h.insideLoanShr = false)
    {o₁ : LLBC.Loan → Bool} {L₁ L₂ : LLBC.Loan → LLBC.Loan} {F_slot : BorShrFracMap}
    (hLa : ∀ ℓ ∈ Ω.allLoans, L₁ ℓ = L₂ ℓ ∧ o₁ (L₁ ℓ) = ownsSnap (L₂ ℓ))
    (hsb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit_complSyms) → wit_Γ_symB.get? σ = some e →
      ∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) →
      L₁ ℓ = L₂ ℓ ∧ o₁ (L₁ ℓ) = ownsSnap (L₂ ℓ))
    (hw : ∀ F, valShrFracSum o₁ L₁ F ℓ_p w_new = valShrFracSum ownsSnap L₂ F ℓ_p w_old ∧
      valResFracSum o₁ L₁ F ℓ_p w_new = valResFracSum ownsSnap L₂ F ℓ_p w_old ∧
      valSymBShrFracSum o₁ wit_Γ_symB L₁ ℓ_p w_new = valSymBShrFracSum ownsSnap wit_Γ_symB L₂ ℓ_p w_old) :
    ∀ (C : SymValCtx), C.insideLoanShr = false → (∀ ℓ ∈ loansInCtx C, ℓ ≠ ℓ_new) → (∀ ℓ ∈ loansInCtx C, ℓ ∈ Ω.allLoans) →
      (∀ σ, (C.plug (.bool false)).containsSymB σ = true → Ω.containsSymB σ) →
      valShrFracSum o₁ L₁ F_slot ℓ_p (C.plug w_new) = valShrFracSum ownsSnap L₂ F_slot ℓ_p (C.plug w_old) ∧
      valResFracSum o₁ L₁ F_slot ℓ_p (C.plug w_new) = valResFracSum ownsSnap L₂ F_slot ℓ_p (C.plug w_old) ∧
      valSymBShrFracSum o₁ wit_Γ_symB L₁ ℓ_p (C.plug w_new) = valSymBShrFracSum ownsSnap wit_Γ_symB L₂ ℓ_p (C.plug w_old) := fun C hC_ns hfr hpl hpsb =>
  sp_valFracSums_plug_eq o₁ ownsSnap L₁ L₂ wit_Γ_symB ℓ_new ℓ_p (· ∈ Ω.allLoans) Ω.containsSymB
    (fun ℓ hp _ => hLa ℓ hp) (fun σ e hσ hg ℓ hl => hsb σ e (Or.inl hσ) hg ℓ hl) C F_slot w_new w_old hC_ns hfr hpl hpsb (hw _)

theorem sp_write_sum_map_eq {h : SymHole} {Ω Ω₁ : SymState} {w_old w_new : SymVal}
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁)
    (f_loc' f_loc : LocalId → LocalSlot → Rat) (f_an' f_an : LLBC.Unnamed → SymVal → Rat)
    (hl_ne : ∀ y s, Ω.getLocal? y = some s → (∀ C, h ≠ .localHole y C) → f_loc' y s = f_loc y s)
    (hl_eq : ∀ x C, h = .localHole x C → f_loc' x (.live (C.plug w_new)) = f_loc x (.live (C.plug w_old)))
    (ha_ne : ∀ w v, Ω.getAnon? w = some v → (∀ C, h ≠ .anonHole w C) → f_an' w v = f_an w v)
    (ha_eq : ∀ u C, h = .anonHole u C → f_an' u (C.plug w_new) = f_an u (C.plug w_old)) :
    (Ω₁.locals.toList.map fun p => f_loc' p.1 p.2).sum = (Ω.locals.toList.map fun p => f_loc p.1 p.2).sum ∧
    (Ω₁.anons.toList.map fun p => f_an' p.1 p.2).sum = (Ω.anons.toList.map fun p => f_an p.1 p.2).sum := by
  have hmap : ∀ {α : Type} {f g : α → Rat} (xs : List α), (∀ a ∈ xs, f a = g a) → (xs.map f).sum = (xs.map g).sum := fun xs h => by congr 1; exact List.map_congr_left h
  cases h with
  | localHole x' C =>
    simp only [SymHole.read?] at hread; cases hx0 : Ω.getLocal? x' <;> simp [hx0] at hread; rename_i s0; cases s0 <;> simp at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    simp only [SymHole.write?, hx0, SymValCtx.extract?_plug] at hwrite; cases hwrite; constructor
    · refine sp_extTreeMap_insert_sum_eq Ω.locals hx0 _ _ (hl_eq x' C rfl) fun ⟨y, s⟩ hy => by
        rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hy
        have hy_ne : y ≠ x' := fun he => by subst he; simp at hy
        simp only [Std.LawfulEqCmp.compare_eq_iff_eq] at hy
        split at hy; { cases hy }
        exact hl_ne y s hy fun _ hc => hy_ne (SymHole.localHole.inj hc).1.symm
    · exact hmap Ω.anons.toList fun ⟨u, v⟩ hu => ha_ne u v ((Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hu) fun _ hc => by cases hc
  | anonHole u' C =>
    simp only [SymHole.read?] at hread; cases hu0 : Ω.getAnon? u' <;> simp [hu0] at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    simp only [SymHole.write?, hu0, SymValCtx.extract?_plug] at hwrite; cases hwrite; constructor
    · exact hmap Ω.locals.toList fun ⟨x, s⟩ hx => hl_ne x s ((Ω.getLocal?_eq_some_iff_mem_toList x s).mpr hx) fun _ hc => by cases hc
    · refine sp_extTreeMap_insert_sum_eq Ω.anons hu0 _ _ (ha_eq u' C rfl) fun ⟨w, v⟩ hw => by
        rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hw
        have hw_ne : w ≠ u' := fun he => by subst he; simp at hw
        simp only [Std.LawfulEqCmp.compare_eq_iff_eq] at hw
        split at hw; { cases hw }
        exact ha_ne w v hw fun _ hc => hw_ne (SymHole.anonHole.inj hc).1.symm

theorem sp_write_pushAbs_sums_helper {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {krate : Crate} {fd : FunDecl} {γt : LLBCThreadId}
    (sc : CharonStateCtx T GF Eff pc krate fd) (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) {h : SymHole} {w_old w_new : SymVal}
    (ℓ_target ℓ_new : LLBC.Loan) (As : List RegionAbs)
    (F_loc' : LocalId → BorShrFracMap) (F_anon' : LLBC.Unnamed → BorShrFracMap)
    (F_abs' : AbsId → List AbsEntryFrac) (o_new : LLBC.Loan → Bool)
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁) (hns : h.insideLoanShr = false)
    (hfreshLoan : Ω.LoanFresh ℓ_new) (hfresh_As : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hF_loc_ne : ∀ x, (∀ C, h ≠ .localHole x C) → F_loc' x = wit.F_loc x)
    (hF_anon_ne : ∀ u, (∀ C, h ≠ .anonHole u C) → F_anon' u = wit.F_anon u)
    (hF_ne : ∀ id, (∀ A ∈ As, A.id ≠ id) → F_abs' id = wit.F_abs id)
    (hLo_phys : ∀ ℓ, ℓ ∈ Ω.allLoans → (fun ℓ' => if ℓ' == ℓ_new then ℓ_target else wit.L ℓ') ℓ = wit.L ℓ ∧
      o_new ((fun ℓ' => if ℓ' == ℓ_new then ℓ_target else wit.L ℓ') ℓ) = wit.S.ownsSnapFn (wit.L ℓ))
    (hLo_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      (∀ ℓ, e.valSym.containsLoan ℓ = true → (fun ℓ' => if ℓ' == ℓ_new then ℓ_target else wit.L ℓ') ℓ = wit.L ℓ ∧
        o_new ((fun ℓ' => if ℓ' == ℓ_new then ℓ_target else wit.L ℓ') ℓ) = wit.S.ownsSnapFn (wit.L ℓ)) ∧
      (∀ ℓ, e.inner.containsLoan ℓ = true →
        (fun ℓ' => if ℓ' == ℓ_new then ℓ_target else wit.L ℓ') ℓ = wit.L ℓ ∧
        o_new ((fun ℓ' => if ℓ' == ℓ_new then ℓ_target else wit.L ℓ') ℓ) = wit.S.ownsSnapFn (wit.L ℓ)))
    (hslot_phys : ∀ ℓ_p,
      (∀ x C, h = .localHole x C →
        valShrFracSum o_new (fun ℓ => if ℓ == ℓ_new then ℓ_target else wit.L ℓ) (F_loc' x) ℓ_p (C.plug w_new) = valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_loc x) ℓ_p (C.plug w_old) ∧
        valResFracSum o_new (fun ℓ => if ℓ == ℓ_new then ℓ_target else wit.L ℓ) (F_loc' x) ℓ_p (C.plug w_new) = valResFracSum wit.S.ownsSnapFn wit.L (wit.F_loc x) ℓ_p (C.plug w_old) ∧
        valSymBShrFracSum o_new wit.Γ_symB (fun ℓ => if ℓ == ℓ_new then ℓ_target else wit.L ℓ) ℓ_p (C.plug w_new) = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p (C.plug w_old) ∧
        valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB (fun ℓ => if ℓ == ℓ_new then ℓ_target else wit.L ℓ) ℓ_p (C.plug w_new) = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p (C.plug w_old)) ∧
      (∀ u C, h = .anonHole u C →
        valShrFracSum o_new (fun ℓ => if ℓ == ℓ_new then ℓ_target else wit.L ℓ) (F_anon' u) ℓ_p (C.plug w_new) = valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_anon u) ℓ_p (C.plug w_old) ∧
        valResFracSum o_new (fun ℓ => if ℓ == ℓ_new then ℓ_target else wit.L ℓ) (F_anon' u) ℓ_p (C.plug w_new) = valResFracSum wit.S.ownsSnapFn wit.L (wit.F_anon u) ℓ_p (C.plug w_old) ∧
        valSymBShrFracSum o_new wit.Γ_symB (fun ℓ => if ℓ == ℓ_new then ℓ_target else wit.L ℓ) ℓ_p (C.plug w_new) = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p (C.plug w_old) ∧
        valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB (fun ℓ => if ℓ == ℓ_new then ℓ_target else wit.L ℓ) ℓ_p (C.plug w_new) = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p (C.plug w_old)))
    (hslot_sym : ∀ ℓ_p,
      (∀ x C, h = .localHole x C →
        valShrFracSum (fun ℓ => o_new (if ℓ == ℓ_new then ℓ_target else wit.L ℓ)) id (F_loc' x) ℓ_p (C.plug w_new) = valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_loc x) ℓ_p (C.plug w_old) ∧
        valResFracSum (fun ℓ => o_new (if ℓ == ℓ_new then ℓ_target else wit.L ℓ)) id (F_loc' x) ℓ_p (C.plug w_new) = valResFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_loc x) ℓ_p (C.plug w_old) ∧
        valSymBShrFracSum (fun ℓ => o_new (if ℓ == ℓ_new then ℓ_target else wit.L ℓ)) wit.Γ_symB id ℓ_p (C.plug w_new) = valSymBShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id ℓ_p (C.plug w_old)) ∧
      (∀ u C, h = .anonHole u C →
        valShrFracSum (fun ℓ => o_new (if ℓ == ℓ_new then ℓ_target else wit.L ℓ)) id (F_anon' u) ℓ_p (C.plug w_new) = valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_anon u) ℓ_p (C.plug w_old) ∧
        valResFracSum (fun ℓ => o_new (if ℓ == ℓ_new then ℓ_target else wit.L ℓ)) id (F_anon' u) ℓ_p (C.plug w_new) = valResFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_anon u) ℓ_p (C.plug w_old) ∧
        valSymBShrFracSum (fun ℓ => o_new (if ℓ == ℓ_new then ℓ_target else wit.L ℓ)) wit.Γ_symB id ℓ_p (C.plug w_new) = valSymBShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id ℓ_p (C.plug w_old)))
    (hA_no : ∀ L₀ ℓp (o : LLBC.Loan → Bool), ∀ A ∈ As, absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓp A.entries = 0 ∧
      absEntriesShrFracSum o L₀ A.entries (F_abs' A.id) ℓp = 0 ∧ absEntriesSymBShrFracSum o wit.Γ_symB L₀ A.entries (F_abs' A.id) ℓp = 0 ∧
      absEntriesResFracSum o L₀ A.entries (F_abs' A.id) ℓp = 0) :
    let L' := fun ℓ => if ℓ == ℓ_new then ℓ_target else wit.L ℓ
    let Ω' := Ω₁.pushAbsList As
    (∀ (b : Bool) ℓ_p,
      (if b then stateShrFracSumSym (fun ℓ => o_new (L' ℓ)) sc.env.krate Ω' wit.Γ_symB F_loc' F_anon' F_abs' ℓ_p wit.complSyms
       else stateShrFracSumPhys o_new sc.env.krate Ω' wit.Γ_symB L' F_loc' F_anon' F_abs' ℓ_p wit.complSyms) =
      (if b then stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms
       else stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms)) ∧
    (∀ ℓ_p, stateResOnlyFracSum (fun ℓ => o_new (L' ℓ)) Ω' id F_loc' F_anon' F_abs' ℓ_p = stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω id wit.F_loc wit.F_anon wit.F_abs ℓ_p) ∧
    (∀ ℓ_p x v, Ω₁.getLocal? x = some (.live v) → ∃ v₀, Ω.getLocal? x = some (.live v₀) ∧
      valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB L' ℓ_p v = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v₀) ∧
    (∀ ℓ_p u v, Ω₁.getAnon? u = some v → ∃ v₀, Ω.getAnon? u = some v₀ ∧
      valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB L' ℓ_p v = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v₀) := by
  intro L' Ω'
  have heq_abs : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hwrite
  have hmap_sum_eq : ∀ {α : Type} {f g : α → Rat} (xs : List α), (∀ a ∈ xs, f a = g a) → (xs.map f).sum = (xs.map g).sum := fun xs h => by congr 1; exact List.map_congr_left h
  have hloc_an : ∀ (o₁ o₂ : LLBC.Loan → Bool) (L₁ L₂ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      (∀ ℓ, ℓ ∈ Ω.allLoans → L₁ ℓ = L₂ ℓ ∧ o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) →
      (∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
        ∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ ∧ o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) →
      (∀ x C, h = .localHole x C → valShrFracSum o₁ L₁ (F_loc' x) ℓ_p (C.plug w_new) = valShrFracSum o₂ L₂ (wit.F_loc x) ℓ_p (C.plug w_old) ∧
        valResFracSum o₁ L₁ (F_loc' x) ℓ_p (C.plug w_new) = valResFracSum o₂ L₂ (wit.F_loc x) ℓ_p (C.plug w_old) ∧
        valSymBShrFracSum o₁ wit.Γ_symB L₁ ℓ_p (C.plug w_new) = valSymBShrFracSum o₂ wit.Γ_symB L₂ ℓ_p (C.plug w_old)) →
      (∀ u C, h = .anonHole u C → valShrFracSum o₁ L₁ (F_anon' u) ℓ_p (C.plug w_new) = valShrFracSum o₂ L₂ (wit.F_anon u) ℓ_p (C.plug w_old) ∧
        valResFracSum o₁ L₁ (F_anon' u) ℓ_p (C.plug w_new) = valResFracSum o₂ L₂ (wit.F_anon u) ℓ_p (C.plug w_old) ∧
        valSymBShrFracSum o₁ wit.Γ_symB L₁ ℓ_p (C.plug w_new) = valSymBShrFracSum o₂ wit.Γ_symB L₂ ℓ_p (C.plug w_old)) →
      (∀ x v, Ω₁.getLocal? x = some (.live v) → ∃ v₀, Ω.getLocal? x = some (.live v₀) ∧ valSymBShrFracSum o₁ wit.Γ_symB L₁ ℓ_p v = valSymBShrFracSum o₂ wit.Γ_symB L₂ ℓ_p v₀) ∧
      (∀ u v, Ω₁.getAnon? u = some v → ∃ v₀, Ω.getAnon? u = some v₀ ∧ valSymBShrFracSum o₁ wit.Γ_symB L₁ ℓ_p v = valSymBShrFracSum o₂ wit.Γ_symB L₂ ℓ_p v₀) ∧
      (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o₁ L₁ (F_loc' p.1) ℓ_p v + valSymBShrFracSum o₁ wit.Γ_symB L₁ ℓ_p v).sum =
        (Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o₂ L₂ (wit.F_loc p.1) ℓ_p v + valSymBShrFracSum o₂ wit.Γ_symB L₂ ℓ_p v).sum ∧
      (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valResFracSum o₁ L₁ (F_loc' p.1) ℓ_p v).sum =
        (Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valResFracSum o₂ L₂ (wit.F_loc p.1) ℓ_p v).sum ∧
      (Ω₁.anons.toList.map fun p => valShrFracSum o₁ L₁ (F_anon' p.1) ℓ_p p.2 + valSymBShrFracSum o₁ wit.Γ_symB L₁ ℓ_p p.2).sum =
        (Ω.anons.toList.map fun p => valShrFracSum o₂ L₂ (wit.F_anon p.1) ℓ_p p.2 + valSymBShrFracSum o₂ wit.Γ_symB L₂ ℓ_p p.2).sum ∧
      (Ω₁.anons.toList.map fun p => valResFracSum o₁ L₁ (F_anon' p.1) ℓ_p p.2).sum =
        (Ω.anons.toList.map fun p => valResFracSum o₂ L₂ (wit.F_anon p.1) ℓ_p p.2).sum := fun o₁ o₂ L₁ L₂ ℓ_p hLa hsb hwe_l hwe_a => by
    have hl_one : ∀ x v, Ω.getLocal? x = some (.live v) → ∀ F_x, valShrFracSum o₁ L₁ F_x ℓ_p v = valShrFracSum o₂ L₂ F_x ℓ_p v ∧
        valResFracSum o₁ L₁ F_x ℓ_p v = valResFracSum o₂ L₂ F_x ℓ_p v ∧ valSymBShrFracSum o₁ wit.Γ_symB L₁ ℓ_p v = valSymBShrFracSum o₂ wit.Γ_symB L₂ ℓ_p v := fun x v hx F_x =>
      sp_valFracSums_congr_L_o o₁ o₂ L₁ L₂ wit.Γ_symB ℓ_p v F_x
        (fun ℓ hc => hLa ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, v, hx, hc⟩)))
        (fun σ e hσ hg ℓ hc => hsb σ e (Or.inl (Or.inl ⟨x, v, hx, hσ⟩)) hg ℓ hc)
    have ha_one : ∀ u v, Ω.getAnon? u = some v → ∀ F_u, valShrFracSum o₁ L₁ F_u ℓ_p v = valShrFracSum o₂ L₂ F_u ℓ_p v ∧
        valResFracSum o₁ L₁ F_u ℓ_p v = valResFracSum o₂ L₂ F_u ℓ_p v ∧ valSymBShrFracSum o₁ wit.Γ_symB L₁ ℓ_p v = valSymBShrFracSum o₂ wit.Γ_symB L₂ ℓ_p v := fun u v hu F_u =>
      sp_valFracSums_congr_L_o o₁ o₂ L₁ L₂ wit.Γ_symB ℓ_p v F_u
        (fun ℓ hc => hLa ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu, hc⟩))))
        (fun σ e hσ hg ℓ hc => hsb σ e (Or.inl (Or.inr (Or.inl ⟨u, v, hu, hσ⟩))) hg ℓ hc)
    have hs1 := sp_write_sum_map_eq hread hwrite
      (fun x s => match s with | .dead _ => 0 | .live v => valShrFracSum o₁ L₁ (F_loc' x) ℓ_p v + valSymBShrFracSum o₁ wit.Γ_symB L₁ ℓ_p v)
      (fun x s => match s with | .dead _ => 0 | .live v => valShrFracSum o₂ L₂ (wit.F_loc x) ℓ_p v + valSymBShrFracSum o₂ wit.Γ_symB L₂ ℓ_p v)
      (fun u v => valShrFracSum o₁ L₁ (F_anon' u) ℓ_p v + valSymBShrFracSum o₁ wit.Γ_symB L₁ ℓ_p v)
      (fun u v => valShrFracSum o₂ L₂ (wit.F_anon u) ℓ_p v + valSymBShrFracSum o₂ wit.Γ_symB L₂ ℓ_p v)
      (fun y s hy hny => by cases s with | dead _ => rfl | live v => dsimp only; rw [hF_loc_ne y hny]; have hv := hl_one y v hy (wit.F_loc y); rw [hv.1, hv.2.2])
      (fun x C hx => by dsimp only; have hs := hwe_l x C hx; rw [hs.1, hs.2.2])
      (fun w v hw hnw => by rw [hF_anon_ne w hnw]; have hv := ha_one w v hw (wit.F_anon w); rw [hv.1, hv.2.2])
      (fun u C hu => by have hs := hwe_a u C hu; rw [hs.1, hs.2.2])
    have hs2 := sp_write_sum_map_eq hread hwrite
      (fun x s => match s with | .dead _ => 0 | .live v => valResFracSum o₁ L₁ (F_loc' x) ℓ_p v)
      (fun x s => match s with | .dead _ => 0 | .live v => valResFracSum o₂ L₂ (wit.F_loc x) ℓ_p v)
      (fun u v => valResFracSum o₁ L₁ (F_anon' u) ℓ_p v) (fun u v => valResFracSum o₂ L₂ (wit.F_anon u) ℓ_p v)
      (fun y s hy hny => by cases s with | dead _ => rfl | live v => rw [hF_loc_ne y hny]; exact (hl_one y v hy (wit.F_loc y)).2.1)
      (fun x C hx => (hwe_l x C hx).2.1)
      (fun w v hw hnw => by rw [hF_anon_ne w hnw]; exact (ha_one w v hw (wit.F_anon w)).2.1)
      (fun u C hu => (hwe_a u C hu).2.1)
    refine ⟨fun x v hx => ?_, fun u v hu => ?_, hs1.1, hs2.1, hs1.2, hs2.2⟩
    · cases h with
      | anonHole _ _ =>
        have hx0 : Ω.getLocal? x = some (.live v) := by simpa [SymHole.write?_locals_eq_of_anon hwrite] using hx
        exact ⟨v, hx0, (hl_one x v hx0 (wit.F_loc x)).2.2⟩
      | localHole x' C =>
        by_cases hxx : x = x'
        · subst hxx
          obtain ⟨v_loc, hx0⟩ : ∃ v_loc, Ω.getLocal? x = some (.live v_loc) := by
            cases h0 : Ω.getLocal? x with
            | none => simp [SymHole.read?, h0] at hread
            | some s0 => cases s0 with | dead _ => simp [SymHole.read?, h0] at hread | live vl => exact ⟨vl, rfl⟩
          simp only [SymHole.read?, hx0] at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
          simp only [SymHole.write?, hx0, SymValCtx.extract?_plug] at hwrite; cases hwrite
          simp [SymState.getLocal?_setLocal_self] at hx; subst hx
          exact ⟨C.plug w_old, hx0, (hwe_l x C rfl).2.2⟩
        · have hx0 : Ω.getLocal? x = some (.live v) := by
            simp only [SymHole.write?] at hwrite; cases hx' : Ω.getLocal? x' <;> simp [hx'] at hwrite
            rename_i s'; cases s' <;> simp at hwrite; rcases hwrite with ⟨_, rfl⟩
            simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxx)] using hx
          exact ⟨v, hx0, (hl_one x v hx0 (wit.F_loc x)).2.2⟩
    · cases h with
      | localHole _ _ =>
        have hu0 : Ω.getAnon? u = some v := by simpa [SymHole.write?_anons_eq_of_local hwrite] using hu
        exact ⟨v, hu0, (ha_one u v hu0 (wit.F_anon u)).2.2⟩
      | anonHole u' C =>
        by_cases huu : u = u'
        · subst huu
          obtain ⟨v_an, hu0⟩ : ∃ v_an, Ω.getAnon? u = some v_an := by
            cases h0 : Ω.getAnon? u with
            | none => simp [SymHole.read?, h0] at hread
            | some va => exact ⟨va, rfl⟩
          simp only [SymHole.read?, hu0] at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
          simp only [SymHole.write?, hu0, SymValCtx.extract?_plug] at hwrite; cases hwrite
          simp [SymState.getAnon?_setAnon_self] at hu; subst hu
          exact ⟨C.plug w_old, hu0, (hwe_a u C rfl).2.2⟩
        · have hu0 : Ω.getAnon? u = some v := by
            simp only [SymHole.write?] at hwrite; cases hu' : Ω.getAnon? u' <;> simp [hu'] at hwrite
            rcases hwrite with ⟨_, rfl⟩; simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hu
          exact ⟨v, hu0, (ha_one u v hu0 (wit.F_anon u)).2.2⟩
  have habs_gen : ∀ (o₁ o₂ : LLBC.Loan → Bool) (L₁ L₂ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      (∀ ℓ, ℓ ≠ ℓ_new → L₁ ℓ = L₂ ℓ) →
      (∀ ℓ, ℓ ∈ Ω.allLoans → L₁ ℓ = L₂ ℓ ∧ o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) →
      (∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
        (∀ ℓ, e.valSym.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ ∧ o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) ∧
        (∀ ℓ, e.inner.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ ∧ o₁ (L₁ ℓ) = o₂ (L₂ ℓ))) →
      (Ω'.abs.map fun B => absEntriesShrFracSum o₁ L₁ B.entries (F_abs' B.id) ℓ_p + absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₁ ℓ_p B.entries + absEntriesSymBShrFracSum o₁ wit.Γ_symB L₁ B.entries (F_abs' B.id) ℓ_p).sum =
        (Ω.abs.map fun B => absEntriesShrFracSum o₂ L₂ B.entries (wit.F_abs B.id) ℓ_p + absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₂ ℓ_p B.entries + absEntriesSymBShrFracSum o₂ wit.Γ_symB L₂ B.entries (wit.F_abs B.id) ℓ_p).sum ∧
      (Ω'.abs.map fun B => absEntriesResFracSum o₁ L₁ B.entries (F_abs' B.id) ℓ_p).sum =
        (Ω.abs.map fun B => absEntriesResFracSum o₂ L₂ B.entries (wit.F_abs B.id) ℓ_p).sum ∧
      complSymsShrFracSum sc.env.krate wit.Γ_symB L₁ ℓ_p wit.complSyms = complSymsShrFracSum sc.env.krate wit.Γ_symB L₂ ℓ_p wit.complSyms := fun o₁ o₂ L₁ L₂ ℓ_p hL_s hLa hsb => by
    have htv : ∀ R w F τ, (∀ ℓ, w.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) → typedValShrFracSum sc.env.krate L₁ R F ℓ_p w τ = typedValShrFracSum sc.env.krate L₂ R F ℓ_p w τ := fun R w F τ hw => by
      by_cases hc : w.containsLoan ℓ_new = true
      · have hL_eq : L₁ = L₂ := funext fun ℓ => by
          by_cases he : ℓ = ℓ_new
          · subst he; exact hw ℓ hc
          · exact hL_s ℓ he
        rw [hL_eq]
      · exact sp_typedValShrFracSum_congr_L sc.env.krate L₁ L₂ R ℓ_p ℓ_new hL_s w F τ (Bool.eq_false_iff.mpr hc)
    have hL_sb_e : ∀ R e, (∀ ℓ, e.valSym.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) → (∀ ℓ, e.inner.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        typedValShrFracSum sc.env.krate L₁ R e.fracMap ℓ_p e.valSym e.origTy = typedValShrFracSum sc.env.krate L₂ R e.fracMap ℓ_p e.valSym e.origTy ∧
        symBInnerFracSum sc.env.krate L₁ R ℓ_p e = symBInnerFracSum sc.env.krate L₂ R ℓ_p e := fun R e h1 h2 => by
      refine ⟨htv R e.valSym e.fracMap e.origTy h1, ?_⟩
      by_cases hc : e.inner.containsLoan ℓ_new = true
      · have hL_eq : L₁ = L₂ := funext fun ℓ => by
          by_cases he : ℓ = ℓ_new
          · subst he; exact h2 ℓ hc
          · exact hL_s ℓ he
        rw [hL_eq]
      · exact sp_symBInnerFracSumCore_congr_L sc.env.krate L₁ L₂ R ℓ_p ℓ_new hL_s e.inner e.valSym e.origTy (Bool.eq_false_iff.mpr hc)
    have hΩ'_abs : Ω'.abs = Ω.abs ++ As := by simp [Ω', SymState.pushAbsList, heq_abs]
    have hB_eq : ∀ B ∈ Ω.abs, absEntriesShrFracSum o₁ L₁ B.entries (F_abs' B.id) ℓ_p = absEntriesShrFracSum o₂ L₂ B.entries (wit.F_abs B.id) ℓ_p ∧
        absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₁ ℓ_p B.entries = absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₂ ℓ_p B.entries ∧
        absEntriesSymBShrFracSum o₁ wit.Γ_symB L₁ B.entries (F_abs' B.id) ℓ_p = absEntriesSymBShrFracSum o₂ wit.Γ_symB L₂ B.entries (wit.F_abs B.id) ℓ_p ∧
        absEntriesResFracSum o₁ L₁ B.entries (F_abs' B.id) ℓ_p = absEntriesResFracSum o₂ L₂ B.entries (wit.F_abs B.id) ℓ_p := fun B hB => by
      have hB_l : ∀ e ∈ B.entries, ∀ ℓ, e.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun e he ℓ hc => (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
      rw [hF_ne B.id (fun A hA he => hfresh_As A hA ⟨B, hB, he.symm⟩)]
      have hpb : absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₁ ℓ_p B.entries = absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₂ ℓ_p B.entries := by
        unfold absProjBorrowsShrFracSum; congr 1; refine List.map_congr_left fun e he => ?_
        cases e with
        | projBorrows σ _ R =>
          dsimp only; cases hg : wit.Γ_symB.get? σ with
          | none => rfl
          | some entry =>
            have hmσ : Ω.containsSymB σ := Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsSymB]⟩⟩)
            have hpair := hL_sb_e R entry (fun ℓ hl => ((hsb σ entry (Or.inl hmσ) hg).1 ℓ hl).1) (fun ℓ hl => ((hsb σ entry (Or.inl hmσ) hg).2 ℓ hl).1)
            dsimp only; rw [hpair.1, hpair.2]
        | _ => rfl
      have hB_sb : ∀ e ∈ B.entries, ∀ σ, e.containsSymB σ = true → Ω.containsSymB σ :=
        fun e he σ hs => Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, hs⟩⟩)
      refine ⟨?_, hpb, ?_, ?_⟩ <;>
      · clear hpb; revert hB_l hB_sb; generalize B.entries = es; generalize (wit.F_abs B.id) = fs; intro hB_l hB_sb
        induction es generalizing fs with
        | nil => cases fs <;> simp [absEntriesShrFracSum, absEntriesSymBShrFracSum, absEntriesResFracSum]
        | cons e es ihe =>
          cases fs with
          | nil => simp [absEntriesShrFracSum, absEntriesSymBShrFracSum, absEntriesResFracSum]
          | cons f fs =>
            have hih := ihe fs (fun g hg => hB_l g (.tail _ hg)) (fun g hg => hB_sb g (.tail _ hg))
            simp only [absEntriesShrFracSum_cons, absEntriesSymBShrFracSum_cons, absEntriesResFracSum_cons, hih]
            congr 1; have he := hB_l e (.head _)
            cases e with
            | borrowShr ℓ' _ =>
              cases f with
              | none | parked | sub _ => rfl
              | shr _ => first | rfl | (dsimp [absEntryFracVal]; rw [(hLa ℓ' (he ℓ' (by simp [AbsProjEntry.containsLoan]))).1])
            | borrowMut ℓ' v =>
              cases f with
              | none | parked | shr _ => cases v <;> rfl
              | sub F_in =>
                have hv := sp_valFracSums_congr_L_o o₁ o₂ L₁ L₂ wit.Γ_symB ℓ_p v F_in
                  (fun ℓ hl => hLa ℓ (he ℓ (by simp [AbsProjEntry.containsLoan, hl])))
                  (fun σ entry hcb hg ℓ hl => hl.elim
                    (fun hl => (hsb σ entry (Or.inl (hB_sb (.borrowMut ℓ' v) (.head _) σ (by simp [AbsProjEntry.containsSymB, hcb]))) hg).1 ℓ hl)
                    (fun hl => (hsb σ entry (Or.inl (hB_sb (.borrowMut ℓ' v) (.head _) σ (by simp [AbsProjEntry.containsSymB, hcb]))) hg).2 ℓ hl))
                cases v <;> first | rfl | exact hv.1 | exact hv.2.2 | exact hv.2.1
            | loanShr ℓ' snap =>
              cases f with
              | none | parked | shr _ => rfl
              | sub F_in =>
                have hc' := hLa ℓ' (he ℓ' (by simp [AbsProjEntry.containsLoan]))
                have hv := sp_valFracSums_congr_L_o o₁ o₂ L₁ L₂ wit.Γ_symB ℓ_p snap F_in
                  (fun ℓ hl => hLa ℓ (he ℓ (by simp [AbsProjEntry.containsLoan, hl])))
                  (fun σ entry hcb hg ℓ hl => hl.elim
                    (fun hl => (hsb σ entry (Or.inl (hB_sb (.loanShr ℓ' snap) (.head _) σ (by simp [AbsProjEntry.containsSymB, hcb]))) hg).1 ℓ hl)
                    (fun hl => (hsb σ entry (Or.inl (hB_sb (.loanShr ℓ' snap) (.head _) σ (by simp [AbsProjEntry.containsSymB, hcb]))) hg).2 ℓ hl))
                dsimp [absEntryFracVal, absEntrySymBShrFracVal, absEntryResFracVal]; rw [hc'.2]
                split
                · rfl
                · first | exact hv.1 | exact hv.2.2 | exact hv.2.1
            | _ => cases f <;> rfl
    have hz_list : ∀ {α : Type} (xs : List α) (f : α → Rat), (∀ a ∈ xs, f a = 0) → (xs.map f).sum = 0 := fun xs f hz => by
      induction xs with | nil => simp | cons a xs iha => simp [hz a (.head _), iha (fun x hx => hz x (.tail _ hx))]
    have hAs_z1 : (As.map fun A => absEntriesShrFracSum o₁ L₁ A.entries (F_abs' A.id) ℓ_p + absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₁ ℓ_p A.entries + absEntriesSymBShrFracSum o₁ wit.Γ_symB L₁ A.entries (F_abs' A.id) ℓ_p).sum = 0 :=
      hz_list As _ fun A hA => by obtain ⟨h1, h2, h3, _⟩ := hA_no L₁ ℓ_p o₁ A hA; simp [h1, h2, h3]
    have hAs_z2 : (As.map fun A => absEntriesResFracSum o₁ L₁ A.entries (F_abs' A.id) ℓ_p).sum = 0 :=
      hz_list As _ fun A hA => (hA_no L₁ ℓ_p o₁ A hA).2.2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [hΩ'_abs, List.map_append, List.sum_append, hAs_z1, Rat.add_zero]; exact hmap_sum_eq Ω.abs fun B hB => by obtain ⟨h1, h2, h3, _⟩ := hB_eq B hB; rw [h1, h2, h3]
    · rw [hΩ'_abs, List.map_append, List.sum_append, hAs_z2, Rat.add_zero]; exact hmap_sum_eq Ω.abs fun B hB => (hB_eq B hB).2.2.2
    · unfold complSymsShrFracSum; congr 1; refine List.map_congr_left fun σ hσ => ?_
      cases hg : wit.Γ_symB.get? σ with | none => rfl | some entry =>
        have hpair := hL_sb_e [.erased] entry (fun ℓ hl => ((hsb σ entry (Or.inr hσ) hg).1 ℓ hl).1) (fun ℓ hl => ((hsb σ entry (Or.inr hσ) hg).2 ℓ hl).1)
        dsimp only; rw [hpair.1, hpair.2]
  have hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = wit.L ℓ := fun ℓ hne => by dsimp only [L']; simp [beq_false_of_ne hne]
  have hLo_sb' : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      ∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) →
        L' ℓ = wit.L ℓ ∧ o_new (L' ℓ) = wit.S.ownsSnapFn (wit.L ℓ) := fun σ e hc hg ℓ hl =>
    hl.elim ((hLo_sb σ e hc hg).1 ℓ) ((hLo_sb σ e hc hg).2 ℓ)
  have hp_phys := fun ℓ_p => hloc_an o_new wit.S.ownsSnapFn L' wit.L ℓ_p hLo_phys hLo_sb'
    (fun x C hx => have hh := (hslot_phys ℓ_p).1 x C hx; ⟨hh.1, hh.2.1, hh.2.2.1⟩) (fun u C hu => have hh := (hslot_phys ℓ_p).2 u C hu; ⟨hh.1, hh.2.1, hh.2.2.1⟩)
  have ha_phys := fun ℓ_p => habs_gen o_new wit.S.ownsSnapFn L' wit.L ℓ_p hL_ne hLo_phys hLo_sb
  have hp_sym := fun ℓ_p => hloc_an (fun ℓ => o_new (L' ℓ)) (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id id ℓ_p (fun ℓ hℓ => ⟨rfl, (hLo_phys ℓ hℓ).2⟩)
    (fun σ e hc hg ℓ hl => ⟨rfl, hl.elim (fun h => ((hLo_sb σ e hc hg).1 ℓ h).2) (fun h => ((hLo_sb σ e hc hg).2 ℓ h).2)⟩)
    (fun x C hx => (hslot_sym ℓ_p).1 x C hx) (fun u C hu => (hslot_sym ℓ_p).2 u C hu)
  have ha_sym := fun ℓ_p => habs_gen (fun ℓ => o_new (L' ℓ)) (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id id ℓ_p (fun _ _ => rfl) (fun ℓ hℓ => ⟨rfl, (hLo_phys ℓ hℓ).2⟩)
    (fun σ e hc hg => ⟨fun ℓ hl => ⟨rfl, ((hLo_sb σ e hc hg).1 ℓ hl).2⟩, fun ℓ hl => ⟨rfl, ((hLo_sb σ e hc hg).2 ℓ hl).2⟩⟩)
  have hval_sb_same : ∀ ℓ_p v, (∀ ℓ, v.containsLoan ℓ = true → ℓ ∈ Ω.allLoans) → (∀ σ, v.containsSymB σ = true → Ω.containsSymB σ) →
      valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB L' ℓ_p v = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v := fun ℓ_p v hvl hvs =>
    (sp_valFracSums_congr_L_o wit.S.ownsSnapFn wit.S.ownsSnapFn L' wit.L wit.Γ_symB ℓ_p v BorShrFracMap.empty
      (fun ℓ hc => ⟨(hLo_phys ℓ (hvl ℓ hc)).1, congrArg wit.S.ownsSnapFn (hLo_phys ℓ (hvl ℓ hc)).1⟩)
      (fun σ e hσ hg ℓ hc => hc.elim
        (fun h => ⟨((hLo_sb σ e (Or.inl (hvs σ hσ)) hg).1 ℓ h).1, congrArg wit.S.ownsSnapFn ((hLo_sb σ e (Or.inl (hvs σ hσ)) hg).1 ℓ h).1⟩)
        (fun h => ⟨((hLo_sb σ e (Or.inl (hvs σ hσ)) hg).2 ℓ h).1, congrArg wit.S.ownsSnapFn ((hLo_sb σ e (Or.inl (hvs σ hσ)) hg).2 ℓ h).1⟩))).2.2
  have hadd : ∀ {a b c d : Rat}, a = b → c = d → a + c = b + d := fun h1 h2 => h1 ▸ h2 ▸ rfl
  refine ⟨fun b ℓ_p => ?_, fun ℓ_p => ?_, fun ℓ_p x v hx => ?_, fun ℓ_p u v hu => ?_⟩
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold stateShrFracSumPhys; dsimp only [Ω', SymState.pushAbsList]
      exact hadd (hadd (hadd (hp_phys ℓ_p).2.2.1 (hp_phys ℓ_p).2.2.2.2.1) (ha_phys ℓ_p).1) (ha_phys ℓ_p).2.2
    · simp only [↓reduceIte]; unfold stateShrFracSumSym; unfold stateShrFracSumPhys; dsimp only [Ω', SymState.pushAbsList]
      exact hadd (hadd (hadd (hp_sym ℓ_p).2.2.1 (hp_sym ℓ_p).2.2.2.2.1) (ha_sym ℓ_p).1) (ha_sym ℓ_p).2.2
  · unfold stateResOnlyFracSum; dsimp only [Ω', SymState.pushAbsList]
    exact hadd (hadd (hp_sym ℓ_p).2.2.2.1 (hp_sym ℓ_p).2.2.2.2.2) (ha_sym ℓ_p).2.1
  · cases h with
    | anonHole _ _ =>
      have hx0 : Ω.getLocal? x = some (.live v) := by simpa [SymHole.write?_locals_eq_of_anon hwrite] using hx
      exact ⟨v, hx0, hval_sb_same ℓ_p v (fun ℓ hc => (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, v, hx0, hc⟩)) (fun σ hs => Or.inl ⟨x, v, hx0, hs⟩)⟩
    | localHole x' C =>
      by_cases hxx : x = x'
      · subst hxx; simp only [SymHole.read?] at hread; cases hx0 : Ω.getLocal? x <;> simp [hx0] at hread; rename_i s0; cases s0 <;> simp at hread
        rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread; simp only [SymHole.write?, hx0, SymValCtx.extract?_plug] at hwrite; cases hwrite
        simp [SymState.getLocal?_setLocal_self] at hx; subst hx; exact ⟨C.plug w_old, rfl, ((hslot_phys ℓ_p).1 x C rfl).2.2.2⟩
      · have hx0 : Ω.getLocal? x = some (.live v) := by
          simp only [SymHole.write?] at hwrite; cases hx' : Ω.getLocal? x' <;> simp [hx'] at hwrite; rename_i s'; cases s' <;> simp at hwrite
          rcases hwrite with ⟨_, rfl⟩; simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxx)] using hx
        exact ⟨v, hx0, hval_sb_same ℓ_p v (fun ℓ hc => (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, v, hx0, hc⟩)) (fun σ hs => Or.inl ⟨x, v, hx0, hs⟩)⟩
  · cases h with
    | localHole _ _ =>
      have hu0 : Ω.getAnon? u = some v := by simpa [SymHole.write?_anons_eq_of_local hwrite] using hu
      exact ⟨v, hu0, hval_sb_same ℓ_p v (fun ℓ hc => (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu0, hc⟩))) (fun σ hs => Or.inr (Or.inl ⟨u, v, hu0, hs⟩))⟩
    | anonHole u' C =>
      by_cases huu : u = u'
      · subst huu; simp only [SymHole.read?] at hread; cases hu0 : Ω.getAnon? u <;> simp [hu0] at hread
        rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread; simp only [SymHole.write?, hu0, SymValCtx.extract?_plug] at hwrite; cases hwrite
        simp [SymState.getAnon?_setAnon_self] at hu; subst hu; exact ⟨C.plug w_old, rfl, ((hslot_phys ℓ_p).2 u C rfl).2.2.2⟩
      · have hu0 : Ω.getAnon? u = some v := by
          simp only [SymHole.write?] at hwrite; cases hu' : Ω.getAnon? u' <;> simp [hu'] at hwrite
          rcases hwrite with ⟨_, rfl⟩; simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hu
        exact ⟨v, hu0, hval_sb_same ℓ_p v (fun ℓ hc => (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu0, hc⟩))) (fun σ hs => Or.inr (Or.inl ⟨u, v, hu0, hs⟩))⟩

theorem sp_write_pushAbs_sums_same_F {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {krate : Crate} {fd : FunDecl} {γt : LLBCThreadId}
    (sc : CharonStateCtx T GF Eff pc krate fd) (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) {h : SymHole} {w_old w_new : SymVal}
    (ℓ_target ℓ_new : LLBC.Loan) (As : List RegionAbs) (F_abs' : AbsId → List AbsEntryFrac)
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁) (hns : h.insideLoanShr = false)
    (hfreshLoan : Ω.LoanFresh ℓ_new) (hfresh_As : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hF_ne : ∀ id, (∀ A ∈ As, A.id ≠ id) → F_abs' id = wit.F_abs id)
    (hfr_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e → e.valSym.containsLoan ℓ_new = false)
    (hfr_in : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e → e.inner.containsLoan ℓ_new = false)
    (hw_sum_eq : ∀ F ℓ_p,
      valShrFracSum wit.S.ownsSnapFn (fun ℓ => if ℓ == ℓ_new then ℓ_target else wit.L ℓ) F ℓ_p w_new = valShrFracSum wit.S.ownsSnapFn wit.L F ℓ_p w_old ∧
      valResFracSum wit.S.ownsSnapFn (fun ℓ => if ℓ == ℓ_new then ℓ_target else wit.L ℓ) F ℓ_p w_new = valResFracSum wit.S.ownsSnapFn wit.L F ℓ_p w_old ∧
      valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB (fun ℓ => if ℓ == ℓ_new then ℓ_target else wit.L ℓ) ℓ_p w_new = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p w_old)
    (hw_sum_sym : ∀ F ℓ_p,
      valShrFracSum (fun ℓ => wit.S.ownsSnapFn (if ℓ == ℓ_new then ℓ_target else wit.L ℓ)) id F ℓ_p w_new = valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id F ℓ_p w_old ∧
      valResFracSum (fun ℓ => wit.S.ownsSnapFn (if ℓ == ℓ_new then ℓ_target else wit.L ℓ)) id F ℓ_p w_new = valResFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id F ℓ_p w_old ∧
      valSymBShrFracSum (fun ℓ => wit.S.ownsSnapFn (if ℓ == ℓ_new then ℓ_target else wit.L ℓ)) wit.Γ_symB id ℓ_p w_new = valSymBShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) wit.Γ_symB id ℓ_p w_old)
    (hA_no : ∀ L₀ ℓp (o : LLBC.Loan → Bool), ∀ A ∈ As, absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L₀ ℓp A.entries = 0 ∧
      absEntriesShrFracSum o L₀ A.entries (F_abs' A.id) ℓp = 0 ∧ absEntriesSymBShrFracSum o wit.Γ_symB L₀ A.entries (F_abs' A.id) ℓp = 0 ∧
      absEntriesResFracSum o L₀ A.entries (F_abs' A.id) ℓp = 0) :
    let L' := fun ℓ => if ℓ == ℓ_new then ℓ_target else wit.L ℓ
    let Ω' := Ω₁.pushAbsList As
    (∀ (b : Bool) ℓ_p,
      (if b then stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (L' ℓ)) sc.env.krate Ω' wit.Γ_symB wit.F_loc wit.F_anon F_abs' ℓ_p wit.complSyms
       else stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω' wit.Γ_symB L' wit.F_loc wit.F_anon F_abs' ℓ_p wit.complSyms) =
      (if b then stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms
       else stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms)) ∧
    (∀ ℓ_p, stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (L' ℓ)) Ω' id wit.F_loc wit.F_anon F_abs' ℓ_p = stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω id wit.F_loc wit.F_anon wit.F_abs ℓ_p) ∧
    (∀ ℓ_p x v, Ω₁.getLocal? x = some (.live v) → ∃ v₀, Ω.getLocal? x = some (.live v₀) ∧
      valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB L' ℓ_p v = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v₀) ∧
    (∀ ℓ_p u v, Ω₁.getAnon? u = some v → ∃ v₀, Ω.getAnon? u = some v₀ ∧
      valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB L' ℓ_p v = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v₀) := by
  intro L' Ω'
  have hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = wit.L ℓ := fun ℓ hne => by dsimp only [L']; simp [beq_false_of_ne hne]
  have hLo_p : ∀ ℓ ∈ Ω.allLoans, L' ℓ = wit.L ℓ ∧ wit.S.ownsSnapFn (L' ℓ) = wit.S.ownsSnapFn (wit.L ℓ) := fun ℓ hℓ => by
    have h := hL_ne ℓ (fun he => hfreshLoan ((mem_allLoans_iff_containsLoan Ω _).mp (he ▸ hℓ))); exact ⟨h, by rw [h]⟩
  have hLo_s : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      (∀ ℓ, e.valSym.containsLoan ℓ = true → L' ℓ = wit.L ℓ ∧ wit.S.ownsSnapFn (L' ℓ) = wit.S.ownsSnapFn (wit.L ℓ)) ∧
      (∀ ℓ, e.inner.containsLoan ℓ = true → L' ℓ = wit.L ℓ ∧ wit.S.ownsSnapFn (L' ℓ) = wit.S.ownsSnapFn (wit.L ℓ)) := fun σ e hc hg =>
    ⟨fun ℓ hl => let h := hL_ne ℓ (fun he => by subst he; rw [hfr_sb σ e hc hg] at hl; cases hl); ⟨h, by rw [h]⟩,
     fun ℓ hl => let h := hL_ne ℓ (fun he => by subst he; rw [hfr_in σ e hc hg] at hl; cases hl); ⟨h, by rw [h]⟩⟩
  have hctx_loc : ∀ x C, h = .localHole x C → (∀ ℓ ∈ loansInCtx C, ℓ ≠ ℓ_new) ∧ (∀ ℓ ∈ loansInCtx C, ℓ ∈ Ω.allLoans) ∧ (∀ σ, (C.plug (.bool false)).containsSymB σ = true → Ω.containsSymB σ) := fun x C hx => by
    subst hx; simp only [SymHole.read?] at hread; cases hx0 : Ω.getLocal? x <;> simp [hx0] at hread; rename_i s0; cases s0 <;> simp at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    have hm : ∀ ℓ ∈ loansInCtx C, ℓ ∈ Ω.allLoans := fun ℓ hl => (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, C.plug w_old, hx0, by rw [SymVal.containsLoan_plug]; simp [hl]⟩)
    exact ⟨fun ℓ hl he => hfreshLoan ((mem_allLoans_iff_containsLoan Ω _).mp (he ▸ hm ℓ hl)), hm, fun σ hs => Or.inl ⟨x, C.plug w_old, hx0, sp_containsSymB_plug C (.bool false) w_old (fun h => by simp [SymVal.containsSymB] at h) hs⟩⟩
  have hctx_an : ∀ u C, h = .anonHole u C → (∀ ℓ ∈ loansInCtx C, ℓ ≠ ℓ_new) ∧ (∀ ℓ ∈ loansInCtx C, ℓ ∈ Ω.allLoans) ∧ (∀ σ, (C.plug (.bool false)).containsSymB σ = true → Ω.containsSymB σ) := fun u C hu => by
    subst hu; simp only [SymHole.read?] at hread; cases hu0 : Ω.getAnon? u <;> simp [hu0] at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    have hm : ∀ ℓ ∈ loansInCtx C, ℓ ∈ Ω.allLoans := fun ℓ hl => (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, C.plug w_old, hu0, by rw [SymVal.containsLoan_plug]; simp [hl]⟩))
    exact ⟨fun ℓ hl he => hfreshLoan ((mem_allLoans_iff_containsLoan Ω _).mp (he ▸ hm ℓ hl)), hm, fun σ hs => Or.inr (Or.inl ⟨u, C.plug w_old, hu0, sp_containsSymB_plug C (.bool false) w_old (fun h => by simp [SymVal.containsSymB] at h) hs⟩)⟩
  exact sp_write_pushAbs_sums_helper sc Ω Ω₁ env_exec wit ℓ_target ℓ_new As wit.F_loc wit.F_anon F_abs' wit.S.ownsSnapFn
    hread hwrite hns hfreshLoan hfresh_As (fun _ _ => rfl) (fun _ _ => rfl) hF_ne hLo_p hLo_s
    (fun ℓ_p => ⟨fun x C hx => have hc := hctx_loc x C hx; have h3 := sp_plug_sum_eq_same_F Ω wit.Γ_symB wit.complSyms wit.S.ownsSnapFn ℓ_new ℓ_p hread hns hLo_p (fun σ e h hg ℓ hl => hl.elim ((hLo_s σ e h hg).1 ℓ) ((hLo_s σ e h hg).2 ℓ)) (fun F => hw_sum_eq F ℓ_p) C (by subst hx; exact hns) hc.1 hc.2.1 hc.2.2; ⟨h3.1, h3.2.1, h3.2.2, h3.2.2⟩,
      fun u C hu => have hc := hctx_an u C hu; have h3 := sp_plug_sum_eq_same_F Ω wit.Γ_symB wit.complSyms wit.S.ownsSnapFn ℓ_new ℓ_p hread hns hLo_p (fun σ e h hg ℓ hl => hl.elim ((hLo_s σ e h hg).1 ℓ) ((hLo_s σ e h hg).2 ℓ)) (fun F => hw_sum_eq F ℓ_p) C (by subst hu; exact hns) hc.1 hc.2.1 hc.2.2; ⟨h3.1, h3.2.1, h3.2.2, h3.2.2⟩⟩)
    (fun ℓ_p => ⟨fun x C hx => have hc := hctx_loc x C hx; sp_plug_sum_eq_same_F Ω wit.Γ_symB wit.complSyms (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) ℓ_new ℓ_p hread hns (fun ℓ h => ⟨rfl, (hLo_p ℓ h).2⟩) (fun σ e h hg ℓ hl => ⟨rfl, hl.elim (fun h1 => ((hLo_s σ e h hg).1 ℓ h1).2) (fun h1 => ((hLo_s σ e h hg).2 ℓ h1).2)⟩) (fun F => hw_sum_sym F ℓ_p) C (by subst hx; exact hns) hc.1 hc.2.1 hc.2.2,
      fun u C hu => have hc := hctx_an u C hu; sp_plug_sum_eq_same_F Ω wit.Γ_symB wit.complSyms (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) ℓ_new ℓ_p hread hns (fun ℓ h => ⟨rfl, (hLo_p ℓ h).2⟩) (fun σ e h hg ℓ hl => ⟨rfl, hl.elim (fun h1 => ((hLo_s σ e h hg).1 ℓ h1).2) (fun h1 => ((hLo_s σ e h hg).2 ℓ h1).2)⟩) (fun F => hw_sum_sym F ℓ_p) C (by subst hu; exact hns) hc.1 hc.2.1 hc.2.2⟩)
    hA_no

theorem sp_valLoanMutCompat_false_of_not_containsLoan (ℓ : LLBC.Loan) (τ : SymTy) :
    ∀ v : SymVal, v.containsLoan ℓ = false → valLoanMutCompat ℓ τ v = true := by
  intro v hv; induction v using SymVal.ind with
  | loanMut ℓ' _ => simp [SymVal.containsLoan] at hv; simp [valLoanMutCompat, Ne.symm hv]
  | box _ ih => simpa [valLoanMutCompat] using ih (by simpa [SymVal.containsLoan] using hv)
  | borrowMut _ _ ih | loanShr _ _ ih => simp [SymVal.containsLoan] at hv; simpa [valLoanMutCompat] using ih hv.2
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.containsLoan, List.any_eq_false] at hv; simp only [valLoanMutCompat]
    induction fs with | nil => rfl | cons f fs ihf =>
      exact Bool.and_eq_true_iff.mpr ⟨ih f (.head _) (Bool.eq_false_iff.mpr fun ht => hv ⟨f, .head _⟩ (List.mem_attach _ _) ht),
        ihf (fun z hz => ih z (.tail _ hz)) fun ⟨z, hz⟩ _ => hv ⟨z, .tail _ hz⟩ (List.mem_attach _ _)⟩
  | _ => simp [valLoanMutCompat]

theorem sp_valLoanMutCompat_plug_pres (ℓ : LLBC.Loan) (τ : SymTy) {w₁ w₂ : SymVal}
    (hw : valLoanMutCompat ℓ τ w₁ = true → valLoanMutCompat ℓ τ w₂ = true) :
    ∀ C : SymValCtx, valLoanMutCompat ℓ τ (C.plug w₁) = true → valLoanMutCompat ℓ τ (C.plug w₂) = true := by
  have hlist : ∀ (p q : List SymVal) {u₁ u₂ : SymVal}, (valLoanMutCompat ℓ τ u₁ = true → valLoanMutCompat ℓ τ u₂ = true) →
      valListLoanMutCompat ℓ τ (p ++ u₁ :: q) = true → valListLoanMutCompat ℓ τ (p ++ u₂ :: q) = true := fun p q u₁ u₂ hu hp => by
    induction p with
    | nil => simp only [List.nil_append, valListLoanMutCompat, Bool.and_eq_true] at hp ⊢; exact ⟨hu hp.1, hp.2⟩
    | cons x xs ih => simp only [List.cons_append, valListLoanMutCompat, Bool.and_eq_true] at hp ⊢; exact ⟨hp.1, ih hp.2⟩
  intro C; induction C with
  | hole => exact hw
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa only [SymValCtx.plug, valLoanMutCompat] using ih
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    simpa only [SymValCtx.plug, valLoanMutCompat] using hlist _ _ ih

theorem sp_valLoanMutCompat_false_plug {ℓ : LLBC.Loan} {τ : SymTy} {w : SymVal}
    (hw : valLoanMutCompat ℓ τ w = true) (C : SymValCtx) (h0 : valLoanMutCompat ℓ τ (C.plug (.bool false)) = true) :
    valLoanMutCompat ℓ τ (C.plug w) = true :=
  sp_valLoanMutCompat_plug_pres ℓ τ (fun _ => hw) C h0

theorem sp_valLoanMutCompat_write_pres {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal} {ℓ : LLBC.Loan} {τ : SymTy}
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁)
    (hpres : ∀ C : SymValCtx, valLoanMutCompat ℓ τ (C.plug w_old) = true → valLoanMutCompat ℓ τ (C.plug w_new) = true) :
    ((∀ x s, Ω.getLocal? x = some s → match s with | .live v => valLoanMutCompat ℓ τ v = true | .dead _ => True) →
      ∀ x' s', Ω₁.getLocal? x' = some s' → match s' with | .live v => valLoanMutCompat ℓ τ v = true | .dead _ => True) ∧
    ((∀ u v, Ω.getAnon? u = some v → valLoanMutCompat ℓ τ v = true) → ∀ u' v', Ω₁.getAnon? u' = some v' → valLoanMutCompat ℓ τ v' = true) := by
  refine ⟨fun h0 x s hx => ?_, fun h0 u v hu => ?_⟩
  · cases h with
    | anonHole _ _ => exact h0 x s (by simpa [SymHole.write?_locals_eq_of_anon hwrite] using hx)
    | localHole x' C =>
      by_cases hxx : x = x'
      · subst hxx; simp only [SymHole.read?] at hread; cases hx0 : Ω.getLocal? x <;> simp [hx0] at hread; rename_i s0; cases s0 <;> simp at hread
        rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread; simp only [SymHole.write?, hx0, SymValCtx.extract?_plug] at hwrite; cases hwrite
        simp [SymState.getLocal?_setLocal_self] at hx; subst hx; exact hpres C (h0 x (.live _) hx0)
      · exact h0 x s (by simp only [SymHole.write?] at hwrite; cases hx' : Ω.getLocal? x' <;> simp [hx'] at hwrite; rename_i s'; cases s' <;> simp at hwrite; rcases hwrite with ⟨_, rfl⟩; simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxx)] using hx)
  · cases h with
    | localHole _ _ => exact h0 u v (by simpa [SymHole.write?_anons_eq_of_local hwrite] using hu)
    | anonHole u' C =>
      by_cases huu : u = u'
      · subst huu; simp only [SymHole.read?] at hread; cases hu0 : Ω.getAnon? u <;> simp [hu0] at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
        simp only [SymHole.write?, hu0, SymValCtx.extract?_plug] at hwrite; cases hwrite
        simp [SymState.getAnon?_setAnon_self] at hu; subst hu; exact hpres C (h0 u _ hu0)
      · exact h0 u v (by simp only [SymHole.write?] at hwrite; cases hu' : Ω.getAnon? u' <;> simp [hu'] at hwrite; rcases hwrite with ⟨_, rfl⟩; simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hu)

theorem sp_valLoanMutCompat_write_fresh {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal}
    {ℓ_new : LLBC.Loan} {τ : SymTy} (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁)
    (hfreshLoan : Ω.LoanFresh ℓ_new) (hw : valLoanMutCompat ℓ_new τ w_new = true) :
    (∀ x s, Ω₁.getLocal? x = some s → (match s with | .live v => valLoanMutCompat ℓ_new τ v | .dead _ => true) = true) ∧
    (∀ u v, Ω₁.getAnon? u = some v → valLoanMutCompat ℓ_new τ v = true) := by
  have hpr := sp_valLoanMutCompat_write_pres hread hwrite (sp_valLoanMutCompat_plug_pres ℓ_new τ (fun _ => hw))
  exact ⟨fun x s hx => by cases s with | dead _ => rfl | live v =>
    exact hpr.1 (fun x' s' hx' => match s' with | .dead _ => trivial | .live v' => sp_valLoanMutCompat_false_of_not_containsLoan ℓ_new τ v' (Bool.eq_false_iff.mpr fun hc => hfreshLoan (Or.inl ⟨x', v', hx', hc⟩))) x (.live v) hx,
    fun u v hu => hpr.2 (fun u' v' hu' => sp_valLoanMutCompat_false_of_not_containsLoan ℓ_new τ v' (Bool.eq_false_iff.mpr fun hc => hfreshLoan (Or.inr (Or.inl ⟨u', v', hu', hc⟩)))) u v hu⟩

def sp_absLoanMutEraseTyCompat (A : RegionAbs) (ℓ : LLBC.Loan) (ty : SymTy) : Bool :=
  A.entries.all fun
    | .loanMut ℓ' τ_l => if ℓ' == ℓ then mutBorrowLoanTyCompat ty τ_l else true
    | .borrowMut _ v | .loanShr _ v => valLoanMutCompat ℓ ty v
    | _ => true

theorem sp_mutCompat_write_pushAbs_old {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal}
    {ℓ : LLBC.Loan} {τ : SymTy} (A_new : RegionAbs)
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁)
    (hw : ∀ C : SymValCtx, valLoanMutCompat ℓ τ (C.plug w_old) = true → valLoanMutCompat ℓ τ (C.plug w_new) = true)
    (hA : sp_absLoanMutEraseTyCompat A_new ℓ τ = true) (hco : loanMutEraseTyCompat Ω ℓ τ = true) :
    loanMutEraseTyCompat (Ω₁.pushAbs A_new) ℓ τ = true := by
  have heq_abs := SymHole.write?_abs_eq hwrite
  have hpr := sp_valLoanMutCompat_write_pres hread hwrite hw
  unfold loanMutEraseTyCompat at hco ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hco ⊢
  refine ⟨⟨fun ⟨x, s⟩ hm => ?_, fun ⟨u, v⟩ hm => hpr.2 (fun u' v' hu' => hco.1.2 (u', v') ((Ω.getAnon?_eq_some_iff_mem_toList u' v').mp hu')) u v
      (by simpa [SymState.pushAbs, SymState.getAnon?] using (SymState.getAnon?_eq_some_iff_mem_toList (Ω₁.pushAbs A_new) u v).mpr hm)⟩, fun A hA0 => ?_⟩
  · cases s with
    | dead _ => rfl
    | live v =>
      exact hpr.1 (fun x' s' hx' => match s' with
        | .dead _ => trivial
        | .live v' => hco.1.1 (x', .live v') ((Ω.getLocal?_eq_some_iff_mem_toList x' (.live v')).mp hx')) x (.live v)
        (by simpa [SymState.pushAbs, SymState.getLocal?] using (SymState.getLocal?_eq_some_iff_mem_toList (Ω₁.pushAbs A_new) x (.live v)).mpr hm)
  · simp only [SymState.pushAbs, heq_abs, List.mem_append, List.mem_singleton] at hA0
    rcases hA0 with hB0 | rfl; exact hco.2 A hB0; unfold sp_absLoanMutEraseTyCompat at hA; exact List.all_eq_true.mp hA

theorem sp_mutCompat_write_pushAbs_fresh {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal}
    {ℓ_new : LLBC.Loan} {τ : SymTy} (A_new : RegionAbs)
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁) (hfreshLoan : Ω.LoanFresh ℓ_new)
    (hw : valLoanMutCompat ℓ_new τ w_new = true) (hA : sp_absLoanMutEraseTyCompat A_new ℓ_new τ = true) :
    loanMutEraseTyCompat (Ω₁.pushAbs A_new) ℓ_new τ = true := by
  have heq_abs := SymHole.write?_abs_eq hwrite
  have hfr_pr := sp_valLoanMutCompat_write_fresh hread hwrite hfreshLoan hw
  unfold loanMutEraseTyCompat; simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun ⟨x, s⟩ hm => hfr_pr.1 x s (by simpa [SymState.pushAbs, SymState.getLocal?] using ((Ω₁.pushAbs A_new).getLocal?_eq_some_iff_mem_toList x s).mpr hm),
    fun ⟨u, v⟩ hm => hfr_pr.2 u v (by simpa [SymState.pushAbs, SymState.getAnon?] using ((Ω₁.pushAbs A_new).getAnon?_eq_some_iff_mem_toList u v).mpr hm)⟩, fun C hC => ?_⟩
  simp only [SymState.pushAbs, heq_abs, List.mem_append, List.mem_singleton] at hC; rcases hC with hC0 | rfl
  · intro e' he'
    have hfr_e : e'.containsLoan ℓ_new = false := Bool.eq_false_iff.mpr fun hc => hfreshLoan (Or.inr (Or.inr (Or.inr ⟨C, hC0, List.any_eq_true.mpr ⟨e', he', hc⟩⟩)))
    cases e' with
    | loanMut ℓ' _ => simp [AbsProjEntry.containsLoan] at hfr_e; simp [Ne.symm hfr_e]
    | borrowMut _ v' => exact sp_valLoanMutCompat_false_of_not_containsLoan ℓ_new τ v' (by simp [AbsProjEntry.containsLoan] at hfr_e; exact hfr_e.2)
    | loanShr _ v' => exact sp_valLoanMutCompat_false_of_not_containsLoan ℓ_new τ v' (by simp [AbsProjEntry.containsLoan] at hfr_e; exact hfr_e.2)
    | _ => rfl
  · unfold sp_absLoanMutEraseTyCompat at hA; exact List.all_eq_true.mp hA

private theorem sp_symValCtx_plug_prop_iff (P : SymVal → Prop)
    (hbox : ∀ x, P (.box x) ↔ P x) (hbm : ∀ ℓ x, P (.borrowMut ℓ x) ↔ P x) (hls : ∀ ℓ x, P (.loanShr ℓ x) ↔ P x)
    (htup : ∀ fs, P (.tuple fs) ↔ ∃ f : SymVal, f ∈ fs ∧ P f) (hvar : ∀ tid vid d fs, P (.variant tid vid d fs) ↔ ∃ f : SymVal, f ∈ fs ∧ P f)
    (harr : ∀ et fs, P (.array et fs) ↔ ∃ f : SymVal, f ∈ fs ∧ P f) (hsl : ∀ et fs, P (.slice et fs) ↔ ∃ f : SymVal, f ∈ fs ∧ P f)
    (hfalse : ¬ P (.bool false)) :
    ∀ (C : SymValCtx) (w : SymVal), P (C.plug w) ↔ P w ∨ P (C.plug (.bool false)) := fun C w => by
  induction C with
  | hole => exact ⟨fun hw => Or.inl hw, fun h => h.elim id (fun hf => absurd hf hfalse)⟩
  | box C ih => simp only [SymValCtx.plug, hbox]; exact ih
  | borrowMut _ C ih => simp only [SymValCtx.plug, hbm]; exact ih
  | loanShr _ C ih => simp only [SymValCtx.plug, hls]; exact ih
  | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
    have hc : ∀ x, (∃ f : SymVal, f ∈ pre ++ x :: post ∧ P f) ↔ P x ∨ (∃ f : SymVal, f ∈ pre ++ .bool false :: post ∧ P f) := fun x => by
      simp only [List.mem_append, List.mem_cons]; constructor
      · rintro ⟨f, (hp | rfl | hq), hf⟩; { exact Or.inr ⟨f, Or.inl hp, hf⟩ }; { exact Or.inl hf }; exact Or.inr ⟨f, Or.inr (Or.inr hq), hf⟩
      · rintro (hx | ⟨f, (hp | rfl | hq), hf⟩); { exact ⟨x, Or.inr (Or.inl rfl), hx⟩ }; { exact ⟨f, Or.inl hp, hf⟩ }; { exact absurd hf hfalse }; exact ⟨f, Or.inr (Or.inr hq), hf⟩
    have hoa : ∀ {A B D : Prop}, (A ∨ B) ∨ D ↔ A ∨ (B ∨ D) :=
      ⟨fun | .inl (.inl h) => .inl h | .inl (.inr h) => .inr (.inl h) | .inr h => .inr (.inr h),
       fun | .inl h => .inl (.inl h) | .inr (.inl h) => .inl (.inr h) | .inr (.inr h) => .inr h⟩
    first
      | (simp only [SymValCtx.plug, htup]; rw [hc (C.plug w), hc (C.plug (.bool false)), ih]; exact hoa)
      | (simp only [SymValCtx.plug, hvar]; rw [hc (C.plug w), hc (C.plug (.bool false)), ih]; exact hoa)
      | (simp only [SymValCtx.plug, harr]; rw [hc (C.plug w), hc (C.plug (.bool false)), ih]; exact hoa)
      | (simp only [SymValCtx.plug, hsl]; rw [hc (C.plug w), hc (C.plug (.bool false)), ih]; exact hoa)

theorem sp_hasSymTy_plug_iff (σ : SymId) (τ : SymTy) : ∀ (C : SymValCtx) (w : SymVal), symValContainsSymTy σ τ (C.plug w) ↔ symValContainsSymTy σ τ w ∨ symValContainsSymTy σ τ (C.plug (.bool false)) :=
  sp_symValCtx_plug_prop_iff (symValContainsSymTy σ τ) (fun _ => ⟨fun | .box h => h, .box⟩) (fun _ _ => ⟨fun | .borrowMut h => h, .borrowMut⟩) (fun _ _ => ⟨fun | .loanShr h => h, .loanShr⟩)
    (fun _ => ⟨fun | .tuple hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .tuple hm h⟩) (fun _ _ _ _ => ⟨fun | .variant hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .variant hm h⟩)
    (fun _ _ => ⟨fun | .array hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .array hm h⟩) (fun _ _ => ⟨fun | .slice hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .slice hm h⟩) (fun | h => by cases h)
theorem sp_hasSymBTy_plug_iff (σ : SymId) (τ : SymTy) : ∀ (C : SymValCtx) (w : SymVal), symValContainsSymBTy σ τ (C.plug w) ↔ symValContainsSymBTy σ τ w ∨ symValContainsSymBTy σ τ (C.plug (.bool false)) :=
  sp_symValCtx_plug_prop_iff (symValContainsSymBTy σ τ) (fun _ => ⟨fun | .box h => h, .box⟩) (fun _ _ => ⟨fun | .borrowMut h => h, .borrowMut⟩) (fun _ _ => ⟨fun | .loanShr h => h, .loanShr⟩)
    (fun _ => ⟨fun | .tuple hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .tuple hm h⟩) (fun _ _ _ _ => ⟨fun | .variant hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .variant hm h⟩)
    (fun _ _ => ⟨fun | .array hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .array hm h⟩) (fun _ _ => ⟨fun | .slice hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .slice hm h⟩) (fun | h => by cases h)
theorem sp_hasBorrowShrLeaf_plug_iff (ℓ : LLBC.Loan) : ∀ (C : SymValCtx) (w : SymVal), symValContainsBorrowShrLeaf ℓ (C.plug w) ↔ symValContainsBorrowShrLeaf ℓ w ∨ symValContainsBorrowShrLeaf ℓ (C.plug (.bool false)) :=
  sp_symValCtx_plug_prop_iff (symValContainsBorrowShrLeaf ℓ) (fun _ => ⟨fun | .box h => h, .box⟩) (fun _ _ => ⟨fun | .borrowMut h => h, .borrowMut⟩) (fun _ _ => ⟨fun | .loanShr h => h, .loanShr⟩)
    (fun _ => ⟨fun | .tuple hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .tuple hm h⟩) (fun _ _ _ _ => ⟨fun | .variant hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .variant hm h⟩)
    (fun _ _ => ⟨fun | .array hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .array hm h⟩) (fun _ _ => ⟨fun | .slice hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .slice hm h⟩) (fun | h => by cases h)
theorem sp_hasBorrowShrTy_plug_iff (ℓ : LLBC.Loan) (τ : SymTy) : ∀ (C : SymValCtx) (w : SymVal), symValContainsBorrowShrTy ℓ τ (C.plug w) ↔ symValContainsBorrowShrTy ℓ τ w ∨ symValContainsBorrowShrTy ℓ τ (C.plug (.bool false)) :=
  sp_symValCtx_plug_prop_iff (symValContainsBorrowShrTy ℓ τ) (fun _ => ⟨fun | .box h => h, .box⟩) (fun _ _ => ⟨fun | .borrowMut h => h, .borrowMut⟩) (fun _ _ => ⟨fun | .loanShr h => h, .loanShr⟩)
    (fun _ => ⟨fun | .tuple hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .tuple hm h⟩) (fun _ _ _ _ => ⟨fun | .variant hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .variant hm h⟩)
    (fun _ _ => ⟨fun | .array hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .array hm h⟩) (fun _ _ => ⟨fun | .slice hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .slice hm h⟩) (fun | h => by cases h)
theorem sp_hasBorrowResTy_plug_iff (ℓ : LLBC.Loan) (τ : SymTy) : ∀ (C : SymValCtx) (w : SymVal), symValContainsBorrowResTy ℓ τ (C.plug w) ↔ symValContainsBorrowResTy ℓ τ w ∨ symValContainsBorrowResTy ℓ τ (C.plug (.bool false)) :=
  sp_symValCtx_plug_prop_iff (symValContainsBorrowResTy ℓ τ) (fun _ => ⟨fun | .box h => h, .box⟩) (fun _ _ => ⟨fun | .borrowMut h => h, .borrowMut⟩) (fun _ _ => ⟨fun | .loanShr h => h, .loanShr⟩)
    (fun _ => ⟨fun | .tuple hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .tuple hm h⟩) (fun _ _ _ _ => ⟨fun | .variant hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .variant hm h⟩)
    (fun _ _ => ⟨fun | .array hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .array hm h⟩) (fun _ _ => ⟨fun | .slice hm h => ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .slice hm h⟩) (fun | h => by cases h)

theorem sp_symBInnerCoherent_congr_findLoanShr {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ : SymValEnv ctx} (hstat : Ω₂.staticLoans = Ω₁.staticLoans)
    (hfind : ∀ ℓ t snap, findLoanShr? Ω₁ ℓ = some t → t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t' : SymReadTarget, findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ snap)) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      SymBInnerCoherent opaqueAdts ctx sglobSig Ω₁ Γ snap v_sym τ →
      SymBInnerCoherent opaqueAdts ctx sglobSig Ω₂ Γ snap v_sym τ := by
  intro snap v_sym τ
  induction snap using SymBInnerSnap.ind generalizing v_sym τ with
  | none => rw [SymBInnerCoherent.eq_def, SymBInnerCoherent.eq_def]; exact id
  | shr v_in _ sub _ _ _ ih =>
    rw [SymBInnerCoherent.eq_def, SymBInnerCoherent.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | ref _ innerTy kd => cases kd with
      | Mut => exact id
      | Shared => exact fun hc => ⟨let ⟨a_in, hev⟩ := hc.1; ⟨a_in, sp_evalSymVal_congr_findLoanShr_stat rfl hstat hfind hev⟩, ih v_in innerTy hc.2⟩
    | _ => exact id
  | fields ss ih =>
    have hl : ∀ ss' fs' τs', (∀ s ∈ ss', ∀ vs t, SymBInnerCoherent opaqueAdts ctx sglobSig Ω₁ Γ s vs t →
          SymBInnerCoherent opaqueAdts ctx sglobSig Ω₂ Γ s vs t) →
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω₁ Γ ss' fs' τs' →
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω₂ Γ ss' fs' τs' := fun ss' fs' τs' hm => by
      induction ss' generalizing fs' τs' with
      | nil => rw [SymBInnerCoherentList.eq_def, SymBInnerCoherentList.eq_def]; cases fs' <;> cases τs' <;> exact id
      | cons s ss' ixs =>
        rw [SymBInnerCoherentList.eq_def, SymBInnerCoherentList.eq_def]
        cases fs' with
        | nil => exact id
        | cons f fs' => cases τs' with
          | nil => exact id
          | cons t τs' => exact fun hc' => ⟨hm s (.head _) f t hc'.1, ixs fs' τs' (fun z hz => hm z (.tail _ hz)) hc'.2⟩
    rw [SymBInnerCoherent.eq_def, SymBInnerCoherent.eq_def]; dsimp only
    cases v_sym with
    | box inner => cases ovsStripPatternsCore τ with
      | box innerTy => cases ss with | nil => exact id | cons s ss' => cases ss' with | nil => exact ih s (.head _) inner innerTy | cons _ _ => exact id
      | _ => exact id
    | borrowMut _ inner => cases ovsStripPatternsCore τ with
      | ref _ innerTy kd => cases kd with
        | Shared => exact id
        | Mut => cases ss with | nil => exact id | cons s ss' => cases ss' with | nil => exact ih s (.head _) inner innerTy | cons _ _ => exact id
      | _ => exact id
    | tuple fs => cases ovsStripPatternsCore τ with
      | tuple τs => dsimp only; split; { exact hl ss fs τs ih }; exact id
      | adt id_a rs ts cs trs => dsimp only; cases structFieldSymTys? krate id_a rs ts cs trs with
        | none => exact id | some fTys => dsimp only; split; { exact hl ss fs fTys ih }; exact id
      | _ => exact id
    | variant tyId vid disc fs => cases ovsStripPatternsCore τ with
      | adt _ rs ts cs trs => dsimp only; split; { cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with | none => exact id | some vTys => dsimp only; split; { exact hl ss fs vTys ih }; exact id }; exact id
      | _ => exact id
    | array _ es => cases ovsStripPatternsCore τ with
      | array _ _ => dsimp only; split; { exact hl ss es _ ih }; exact id
      | _ => exact id
    | slice _ es => cases ovsStripPatternsCore τ with
      | slice _ => dsimp only; split; { exact hl ss es _ ih }; exact id
      | array _ _ => dsimp only; split; { exact hl ss es _ ih }; exact id
      | _ => exact id
    | _ => exact id

end ReborrowMutAbs

end Aeneas.IrisWP
