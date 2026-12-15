/-
  Phase-2 Wave-3B Soundness Target-Replacement Core Helpers for ADT / Tuple / Box Expansions
  (`Aeneas.IrisWP.ReorgSoundExpandAdtTargetCore`, Milestone `M49a`).

  Splits foundational pure & alignment lemmas out of `ReorgSoundExpandAdtTarget` (`≤ 2,300` LoC,
  `0` `sorry`s, `0` banned tokens):
  - `AbsTargetPointeePreserved`, `ownAnonPolyVals_setAnon_iff`, &
    `CharonStateInterpBody_evacuateAndClearSymBList` (20-conjunct Phase-2 body, `{extPin}`,
    zero `hsnap_noB` via `os_localLedgerEntry_snap_syms_in_state`)
  - `symExpand_replaceWithVal?_pure`, `evalSymVal_replaceWithVal_pres`, `valFracSums_plug_congr`,
    `replaceWithVal?_env_back` (all 3 `SymStateContainsEnvSym{,B}Ty` disjuncts including `Ω.abs`),
    & `replaceWithVal?_containsSymB_back`
  - `ExpandSymBEnvCoherent`, Phase-2 `SymBExpandEntryReady` (zipped subfields, `e.inner`,
    `complSyms` check, no `SymStateContainsEnvSymTy` restriction),
    `ownValLoanFrac_plain_align_of_coh`, `sym_resolve_eq_of_plain_align_of_coh`,
    `ownValLoanFrac_plain_evalSymVal_to_hiOwnRel_of_coh`, & `projSlotTyCoherent_replaceTarget`
-/
import Proofs.Aeneas.IrisWP.ReorgSoundExpandAdtErase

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

section ReorgSoundExpandAdtTargetCoreSec

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Pointee-type preservation predicate for `.absHole aid idx C` rewrites (`expandSymStruct`, `expandSymBStruct`). -/
def AbsTargetPointeePreserved (Ω : SymState) (t : SymLoanTarget) (w : SymVal) : Prop :=
  ∀ aid idx C, t = .absHole aid idx C → ∀ A, Ω.findAbs? aid = some A →
    ∀ ℓ v, A.entries[idx]? = some (.borrowMut ℓ v) →
      ∃ v', C.plug w = .borrowMut ℓ v' ∧ v'.absBorrowMutPointeeTy? = v.absBorrowMutPointeeTy?

theorem AbsTargetPointeePreserved.of_symHole (Ω : SymState) (h : SymHole) (w : SymVal) :
    AbsTargetPointeePreserved Ω (.symHole h) w := fun _ _ _ he => by cases he

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem val_containsSym_of_containsSymB {s : SymId} (v : SymVal) (h : v.containsSymB s = true) :
    v.containsSym s = true := by
  induction v using SymVal.ind with
  | symB _ _ => simpa [SymVal.containsSymB, SymVal.containsSym] using h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [SymVal.containsSymB, SymVal.containsSym] using ih (by simpa [SymVal.containsSymB] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨f, hf, ih f hf hcf⟩
  | _ => simp [SymVal.containsSymB] at h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem findAbs?_id {Ω : SymState} {aid : AbsId} {A : RegionAbs} (h : Ω.findAbs? aid = some A) :
    aid = A.id := by
  unfold SymState.findAbs? at h
  exact (beq_iff_eq.mp (List.find?_some (l := Ω.abs) (p := fun A => A.id == aid) (a := A) h)).symm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem foldl_erase_get? (Γ : SymBValEnv) :
    ∀ (xs : List SymId) (x : SymId), (xs.foldl SymBValEnv.erase Γ).get? x = if x ∈ xs then none else Γ.get? x
  | [], _ => rfl
  | s :: xs, x => by
    rw [List.foldl_cons, foldl_erase_get? (Γ.erase s) xs x]
    by_cases hm : x ∈ xs
    · simp [hm]
    · by_cases hxs : x = s
      · subst hxs; simp [hm, SymBValEnv.get?, SymBValEnv.erase]
      · simp only [hm, List.mem_cons, false_or, hxs, ↓reduceIte, SymBValEnv.get?, SymBValEnv.erase, Std.ExtTreeMap.getElem?_erase]
        split
        · rename_i h; exact absurd (Std.LawfulEqCmp.eq_of_compare h).symm hxs
        · rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
mutual
  theorem valSymBShrFracSum_congr_symB (ownsSnap : LLBC.Loan → Bool)
      {Γ₁ Γ₂ : SymBValEnv} (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
      ∀ v : SymVal, (∀ s, v.containsSymB s = true → Γ₁.get? s = Γ₂.get? s) →
        valSymBShrFracSum ownsSnap Γ₁ L ℓ_phys v = valSymBShrFracSum ownsSnap Γ₂ L ℓ_phys v
    | .symB s _, h => by rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only; rw [h s (by simp [SymVal.containsSymB])]
    | .loanShr _ snap, h => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
      split
      · rfl
      · exact valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys snap fun s hs => h s (by simp [SymVal.containsSymB, hs])
    | .box inner, h | .borrowMut _ inner, h => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
      exact valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys inner fun s hs => h s (by simp [SymVal.containsSymB, hs])
    | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
      exact valSymBShrFracSumList_congr_symB ownsSnap L ℓ_phys fs fun f hf s hs => h s (by
        simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, hs⟩)
    | .bot _, _ | .loanMut _ _, _ | .ignored _, _ | .sym _ _, _ | .bool _, _ | .int _ _, _
    | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _ | .borrowFake _, _ => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
  termination_by v _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem valSymBShrFracSumList_congr_symB (ownsSnap : LLBC.Loan → Bool)
      {Γ₁ Γ₂ : SymBValEnv} (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
      ∀ fs : List SymVal, (∀ f ∈ fs, ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s) →
        valSymBShrFracSumList ownsSnap Γ₁ L ℓ_phys fs = valSymBShrFracSumList ownsSnap Γ₂ L ℓ_phys fs
    | [], _ => by simp [valSymBShrFracSumList.eq_def]
    | f :: fs, h => by
      rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only
      rw [valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys f (h f (.head _)),
          valSymBShrFracSumList_congr_symB ownsSnap L ℓ_phys fs fun g hg => h g (.tail _ hg)]
  termination_by fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem tgt_extTreeMap_insert_some_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v_old : β} (v_new : β) (_hsome : m[k]? = some v_old) :
    (m.insert k v_new).toList.Perm ((k, v_new) :: (m.erase k).toList) := by
  have hnd1 := cntExtTreeMap_toList_nodup (m.insert k v_new)
  have hnd2 : ((k, v_new) :: (m.erase k).toList).Nodup := List.nodup_cons.mpr ⟨by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]; simp, cntExtTreeMap_toList_nodup (m.erase k)⟩
  apply cntPerm_of_nodup_iff hnd1 hnd2; intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
    List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro hk'
    by_cases heq : k = k'
    · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq] at hk'
      exact Or.inl (Prod.ext rfl hk'.symm)
    · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp only [hc, ↓reduceIte] at hk'
      exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, heq, hk'])
  · rintro (heq | hmem)
    · cases heq; simp [Std.ReflCmp.compare_self]
    · by_cases heq : k = k'
      · subst heq; simp at hmem
      · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
        simp only [hc, ↓reduceIte]
        simp only [Std.LawfulEqCmp.compare_eq_iff_eq, heq, ↓reduceIte] at hmem
        exact hmem

theorem ownAnonPolyVals_setAnon_iff (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) {u : LLBC.Unnamed} {v_old : SymVal}
    (hu : Ω.getAnon? u = some v_old) (v_new : SymVal) :
    OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon (Ω.setAnon u v_new) ⊣⊢@{IProp GF}
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω := by
  have h1 : OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω ⊣⊢@{IProp GF}
      OwnAnonPolySlot env γt anonTy? anonApp? llbcAnon u v_old ∗
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon (Ω.eraseAnon u) :=
    OwnAnonPolyVals_extract env γt anonTy? anonApp? llbcAnon Ω hu
  have h2 : OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon (Ω.setAnon u v_new) ⊣⊢@{IProp GF}
      OwnAnonPolySlot env γt anonTy? anonApp? llbcAnon u v_new ∗
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon (Ω.eraseAnon u) := by
    unfold OwnAnonPolyVals; dsimp only [SymState.setAnon, SymState.eraseAnon]
    exact (BigSepL.bigSepL_perm (tgt_extTreeMap_insert_some_perm Ω.anons v_new hu)).trans BigSepL.bigSepL_cons
  have hs : OwnAnonPolySlot env γt anonTy? anonApp? llbcAnon u v_new =
      OwnAnonPolySlot env γt anonTy? anonApp? llbcAnon u v_old := rfl
  rw [hs] at h2
  exact h2.trans h1.symm

/-- Any `LocalShrLoanLedgerEntry` snapshot contains no `SymFresh` symbol (`e.hosted`). -/
theorem hosted_loanShr_snap_not_containsSym_of_fresh
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    {s : SymId} (hf : Ω.SymFresh s) :
    e.snap.containsSym s = false ∧ e.snap.containsSymB s = false := by
  have h := os_localLedgerEntry_snap_syms_in_state e
  refine ⟨Bool.eq_false_iff.mpr fun hs => hf ((mem_allSyms_iff_containsSym Ω s).mp (h.1 s hs)),
    Bool.eq_false_iff.mpr fun hs => hf ((mem_allSyms_iff_containsSym Ω s).mp (h.2.1 s hs))⟩

/-- Simultaneous multi-symbol evacuation of `σs` from `wit.complSyms` + `wit.Γ_symB` clearing
    (deriving snapshot absence internally from `LocalShrLoanLedgerEntry.hosted`). -/
theorem CharonStateInterpBody_evacuateAndClearSymBList
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {σs : List SymId} (hfresh : ∀ s ∈ σs, Ω.SymFresh s)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω env_exec,
        ⌜(∀ s ∈ σs, s ∉ wit'.complSyms ∧ wit'.Γ_symB.get? s = none) ∧
          (∀ s ∈ Ω.allSyms, wit'.Γ_symB.get? s = wit.Γ_symB.get? s) ∧
          wit'.ledger.entries.map (·.snap) = wit.ledger.entries.map (·.snap) ∧
          (∀ s₀ e₀, (Ω.containsSymB s₀ ∨ s₀ ∈ wit'.complSyms) → wit'.Γ_symB.get? s₀ = some e₀ →
            ∃ s₁, (Ω.containsSymB s₁ ∨ s₁ ∈ wit.complSyms) ∧ wit.Γ_symB.get? s₁ = some e₀) ∧
          wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.vals_symB = wit.vals_symB ∧ wit'.S = wit.S ∧
          wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
          wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧ wit'.F_abs = wit.F_abs ∧
          wit'.F_abs_free = wit.F_abs_free ∧
          wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧ wit'.U = wit.U ∧
          wit'.slotRes = wit.slotRes ∧ wit'.shrReqs = wit.shrReqs ∧ wit'.loanTy? = wit.loanTy? ∧
          wit'.extShrRetired = wit.extShrRetired ∧ wit'.placePin = wit.placePin ∧
          wit'.localShrSide = wit.localShrSide ∧ wit'.absShrSide = wit.absShrSide ∧
          HEq wit'.callShrBag wit.callShrBag ∧ wit'.extShrLoans = wit.extShrLoans⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin := by
  have hsnap_noB : ∀ e ∈ wit.ledger.entries, ∀ s ∈ σs, e.snap.containsSymB s = false := fun e _ s hs =>
    (hosted_loanShr_snap_not_containsSym_of_fresh e (hfresh s hs)).2
  let gKeys := wit.Γ_symB.map.toList.map Prod.fst
  let snapSyms := wit.ledger.entries.flatMap fun e => symBsInVal e.snap
  let allUsed := Ω.allSyms ++ wit.complSyms ++ gKeys ++ snapSyms ++ σs
  let σ_base : SymId := listMaxNat allUsed + 1
  have hlt : ∀ x ∈ allUsed, x < σ_base := fun x hx =>
    Nat.lt_of_not_le fun h => not_mem_of_listMaxNat_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h) hx
  let complSyms' := wit.complSyms.map fun s => if s ∈ σs then σ_base + s else s
  let Γ_symB_ins := σs.foldl (fun acc s => match wit.Γ_symB.get? s with | some e => acc.insert (σ_base + s) e | none => acc) wit.Γ_symB
  let Γ_symB' := σs.foldl SymBValEnv.erase Γ_symB_ins
  have hnot_σs : ∀ s ∈ σs, s ∉ complSyms' ∧ Γ_symB'.get? s = none := fun s hs => by
    refine ⟨fun hc => ?_, by rw [foldl_erase_get? Γ_symB_ins σs s]; simp [hs]⟩
    obtain ⟨s₀, hmem₀, heq⟩ := List.mem_map.mp hc
    split at heq
    · exact absurd heq (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hlt s (List.mem_append_right _ hs)) (Nat.le_add_right _ _)) (Nat.le_refl _)))
    · rename_i hno; exact hno (heq ▸ hs)
  have hΓ_lt : ∀ x, x < σ_base → x ∉ σs → Γ_symB'.get? x = wit.Γ_symB.get? x := fun x hlt_x hxns => by
    rw [foldl_erase_get? Γ_symB_ins σs x, ite_eq_right (fun h => absurd h hxns)]
    suffices h : ∀ (xs : List SymId) (acc : SymBValEnv), acc.get? x = wit.Γ_symB.get? x →
        (xs.foldl (fun a s => match wit.Γ_symB.get? s with | some e => a.insert (σ_base + s) e | none => a) acc).get? x = wit.Γ_symB.get? x from h σs wit.Γ_symB rfl
    intro xs acc ha; induction xs generalizing acc with | nil => exact ha | cons s xs ih =>
      rw [List.foldl_cons]; apply ih; cases wit.Γ_symB.get? s with | none => exact ha | some e =>
        have hne : x ≠ σ_base + s := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt_x (Nat.le_add_right _ _))
        exact (SymBValEnv.get?_insert_ne acc hne e).trans ha
  have hΓ_comp : ∀ s ∈ wit.complSyms, Γ_symB'.get? (if s ∈ σs then σ_base + s else s) = wit.Γ_symB.get? s := fun s hs => by
    by_cases hmem : s ∈ σs
    · have hif : (if s ∈ σs then σ_base + s else s) = σ_base + s := ite_eq_left hmem
      rw [hif, foldl_erase_get? Γ_symB_ins σs (σ_base + s),
        ite_eq_right (fun hm => absurd (hlt _ (List.mem_append_right _ hm)) (Nat.not_lt_of_le (Nat.le_add_right _ _)))]
      have hnone0 : wit.Γ_symB.get? (σ_base + s) = none := by
        cases hg : wit.Γ_symB.get? (σ_base + s) with
        | none => rfl
        | some e =>
          have hlt_g := hlt _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨(σ_base + s, e), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hg, rfl⟩))))
          exact absurd hlt_g (Nat.not_lt_of_le (Nat.le_add_right _ _))
      suffices hs' : ∀ (xs : List SymId) (acc : SymBValEnv), s ∈ xs →
          (xs.foldl (fun a u => match wit.Γ_symB.get? u with | some e => a.insert (σ_base + u) e | none => a) acc).get? (σ_base + s) =
            match wit.Γ_symB.get? s with | some e => some e | none => acc.get? (σ_base + s) by
        have h1 := hs' σs wit.Γ_symB hmem; cases hg : wit.Γ_symB.get? s <;> simpa [hg, hnone0] using h1
      intro xs; induction xs with | nil => intro _ hc; cases hc | cons u xs ih =>
        intro acc hsm; rw [List.foldl_cons]; by_cases htl : s ∈ xs
        · have h1 := ih (match wit.Γ_symB.get? u with | some e => acc.insert (σ_base + u) e | none => acc) htl
          by_cases hsu : s = u
          · subst hsu; cases hg : wit.Γ_symB.get? s <;> simp_all
          · cases wit.Γ_symB.get? u <;> simp_all [SymBValEnv.get?_insert_ne _ (fun h => hsu (Nat.add_left_cancel h))]
        · have hsu : s = u := (List.mem_cons.mp hsm).resolve_right htl; subst hsu
          have hpres : ∀ (ys : List SymId) (a₀ : SymBValEnv), s ∉ ys →
              (ys.foldl (fun a v => match wit.Γ_symB.get? v with | some e => a.insert (σ_base + v) e | none => a) a₀).get? (σ_base + s) = a₀.get? (σ_base + s) := by
            intro ys; induction ys with | nil => intros; rfl | cons v ys ihy =>
              intro a₀ hny; rw [List.foldl_cons, ihy _ fun hm => hny (.tail _ hm)]
              cases wit.Γ_symB.get? v with
              | none => rfl
              | some _ => exact SymBValEnv.get?_insert_ne _ (fun h => hny (by have : s = v := Nat.add_left_cancel h; subst this; exact .head _)) _
          rw [hpres xs _ htl]; cases wit.Γ_symB.get? s <;> simp [SymBValEnv.get?_insert_self]
    · rw [ite_eq_right (fun h => absurd h hmem)]
      exact hΓ_lt s (hlt s (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs))))) hmem
  have hΓ_active : ∀ s ∈ Ω.allSyms, Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs =>
    hΓ_lt s (hlt s (by simp [allUsed, hs])) (fun hm => hfresh s hm ((mem_allSyms_iff_containsSym Ω s).mp hs))
  have hcomp_sum : ∀ L' ℓ_p, complSymsShrFracSum sc.env.krate Γ_symB' L' ℓ_p complSyms' =
      complSymsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p wit.complSyms := fun L' ℓ_p => by
    unfold complSymsShrFracSum; rw [List.map_map]; congr 1
    exact List.map_congr_left fun s hs => by dsimp only [Function.comp_def]; rw [hΓ_comp s hs]
  have hsymB_eq : ∀ o L' ℓ_p, (∀ x v, Ω.getLocal? x = some (.live v) → valSymBShrFracSum o Γ_symB' L' ℓ_p v = valSymBShrFracSum o wit.Γ_symB L' ℓ_p v) ∧
      (∀ u v, Ω.getAnon? u = some v → valSymBShrFracSum o Γ_symB' L' ℓ_p v = valSymBShrFracSum o wit.Γ_symB L' ℓ_p v) ∧
      (∀ A ∈ Ω.abs, absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p A.entries = absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p A.entries ∧
        absEntriesSymBShrFracSum o Γ_symB' L' A.entries (wit.F_abs A.id) ℓ_p = absEntriesSymBShrFracSum o wit.Γ_symB L' A.entries (wit.F_abs A.id) ℓ_p) := fun o L' ℓ_p => by
    refine ⟨fun x v hx => valSymBShrFracSum_congr_symB o L' ℓ_p v fun s hs => hΓ_active s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB v hs⟩)),
      fun u v hu => valSymBShrFracSum_congr_symB o L' ℓ_p v fun s hs => hΓ_active s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB v hs⟩))),
      fun A hA => ⟨by unfold absProjBorrowsShrFracSum; congr 1; apply List.map_congr_left; intro e he; cases e with
        | projBorrows s _ R => dsimp only; rw [hΓ_active s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, .projBorrows s _ R, he, by simp [ovsAbsEntryContainsSymB]⟩)))] | _ => rfl, ?_⟩⟩
    clear hnot_σs hΓ_lt hΓ_comp
    suffices hs : ∀ es fs, (∀ e ∈ es, e ∈ A.entries) → absEntriesSymBShrFracSum o Γ_symB' L' es fs ℓ_p = absEntriesSymBShrFracSum o wit.Γ_symB L' es fs ℓ_p from hs A.entries (wit.F_abs A.id) (fun _ h => h)
    intro es; induction es with | nil => intros; rfl | cons e es ih =>
      intro fs hsub; cases fs with | nil => rfl | cons f fs =>
        rw [absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_cons, ih fs fun g hg => hsub g (.tail _ hg)]; congr 1
        cases e with
        | borrowMut _ v => cases f with
          | none | parked | shr _ => cases v <;> rfl
          | sub _ =>
            cases v <;> try rfl
            all_goals exact valSymBShrFracSum_congr_symB o L' ℓ_p _ fun s hs =>
              hΓ_active s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, .borrowMut _ _, hsub _ (.head _), by simpa [ovsAbsEntryContainsSymB] using hs⟩)))
        | loanShr _ snap =>
          cases f with
          | none | parked | shr _ => rfl
          | sub _ =>
            dsimp only [absEntrySymBShrFracVal]
            split
            · rfl
            · exact valSymBShrFracSum_congr_symB o L' ℓ_p snap fun s hs =>
                hΓ_active s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, .loanShr _ snap, hsub _ (.head _), by simpa [ovsAbsEntryContainsSymB] using hs⟩)))
        | _ => cases f <;> rfl
  have hsum_eq : ∀ o L' ℓ_p, stateShrFracSumPhys o sc.env.krate Ω Γ_symB' L' wit.F_loc wit.F_anon wit.F_abs ℓ_p complSyms' =
      stateShrFracSumPhys o sc.env.krate Ω wit.Γ_symB L' wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := fun o L' ℓ_p => by
    have hsb := hsymB_eq o L' ℓ_p; unfold stateShrFracSumPhys; rw [hcomp_sum L' ℓ_p]; congr 1; congr 1; congr 1
    · exact os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, sl⟩ hm => by cases sl with | dead _ => rfl | live v => dsimp only; rw [hsb.1 x v ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm)]
    · exact os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => by dsimp only; rw [hsb.2.1 u v ((Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm)]
    · exact os_rat_sum_eq Ω.abs _ _ fun A hA => by rw [(hsb.2.2 A hA).1, (hsb.2.2 A hA).2]
  have hphys_eq := fun ℓ_p => hsum_eq wit.S.ownsSnapFn wit.L ℓ_p
  have hsym_eq : ∀ ℓ_v, stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω Γ_symB' wit.F_loc wit.F_anon wit.F_abs ℓ_v complSyms' =
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms := fun ℓ_v =>
    hsum_eq (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id ℓ_v
  have hsh_eq : ∀ ℓ_r ℓ_p, RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω Γ_symB' wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p complSyms' := fun ℓ_r ℓ_p ⟨hsb, hal⟩ => by
    have h1 := hsymB_eq wit.S.ownsSnapFn wit.L ℓ_p
    refine ⟨⟨fun x v hx => (h1.1 x v hx).symm ▸ hsb.1 x v hx, fun u v hu => (h1.2.1 u v hu).symm ▸ hsb.2.1 u v hu,
      fun A hA => by rw [(h1.2.2 A hA).1, (h1.2.2 A hA).2]; exact hsb.2.2.1 A hA, by rw [hcomp_sum wit.L ℓ_p]; exact hsb.2.2.2⟩,
      ⟨fun ℓ_v hne hL => ?_, hal.2⟩⟩
    exact (hsym_eq ℓ_v) ▸ hal.1 ℓ_v hne hL
  obtain ⟨ledger', hLed, hsn_eq, hLed_ent⟩ := os_localLedger_transport_full wit.ledger
    (fun e he =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy,
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret,
        F_snap := e.F_snap, ownSnapRel := e.ownSnapRel, hosted := e.hosted, hL := e.hL, hS := e.hS,
        hsum := (hphys_eq e.ℓ_phys).symm ▸ e.hsum,
        hshadow := hsh_eq e.ℓ_root e.ℓ_phys e.hshadow,
        unshareWand := e.unshareWand,
        ownSnapToFrac := fun v' =>
          (e.ownSnapToFrac v').trans
            (OwnValLoanFrac_congr_ctx sc.env γt (fun _ _ => rfl) (fun _ _ => rfl)
              (fun s hs => (hΓ_lt s (hlt s (by
                simp only [allUsed, snapSyms, List.mem_append, List.mem_flatMap]
                left; right; exact ⟨e, he, (mem_symBsInVal_iff s e.snap).mpr hs⟩))
                (fun hm => by rw [hsnap_noB e he s hm] at hs; cases hs)).symm)
              (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
              (fun _ _ => rfl) (fun _ _ => rfl)).1 })
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => h)
  obtain ⟨absLedger', hAbsLed, habs_ent⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := Γ_symB') (S₂ := wit.S) (Ω₂ := Ω) (F_loc₂ := wit.F_loc)
    (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs) (shrReqs₂ := wit.shrReqs) (complSyms₂ := complSyms')
    (cancelledSym₂ := wit.callShrBag.cancelledFracSym)
    (fun _ h => h) (fun e _ => e.hL) (fun e _ => e.hS) (fun e _ _ => e.hosted) (fun e _ => e.hq_tot)
    (fun e _ => congrArg (· + _) (hsym_eq e.ℓ_root))
  iintro Hbody; unfold CharonStateInterpBody
  icases Hbody with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
  have hdag0 : ([∗list] A ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec := by
    iintro Hl; iapply (InterpAbsDag_congr_ctx wit.Γ wit.Γ wit.Γ_symB Γ_symB' wit.S wit.S (fun _ _ => rfl) hsr_d)
    unfold InterpAbsDag; isplitr; · { ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩ }; iexact Hl
  have hqret' : ∀ e' ∈ ledger'.entries, e'.q_ret.isSome = true := fun e' he' => by
    obtain ⟨e, he, rfl⟩ := hLed_ent e' he'; exact hqret e he
  have hlocSide' : wit.localShrSide.Covers ledger' (some wit.callShrBag.addrPins) :=
    hlocSide.transport_ledger fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hLed_ent e' he'; exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) :=
    AbsShrSidecar.Covers.of_addrPins (fun p hp => by
      simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
      obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_ent e' he'
      obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide.lookup (List.mem_map_of_mem he)
      exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩) habsSide.2
  have hsbFree' : CallShrWandsBag.symBFreeCoherent Γ_symB' Γ_symB' wit.callShrBag :=
    ⟨hsymBFree.1, hsymBFree.2.1, fun _ => ⟨fun _ => rfl, fun s hs => False.elim (by rw [hsymBFree.1] at hs; cases hs)⟩⟩
  have hsymBFree_all : ∀ σ, wit.Γ_symB_free.get? σ = wit.Γ_symB.get? σ := fun σ =>
    (hsymBFree.2.2 σ).1 (fun _ hs => by rw [hsymBFree.1] at hs; cases hs)
  have hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ Γ_symB' wit.vals_symB env_exec :=
    ⟨hsbLeaf.1, hsbLeaf.2.1, fun σ e hΩ hg => by
      have hg0 : wit.Γ_symB.get? σ = some e :=
        (hΓ_active σ (os_symStateContainsSymB_mem_allSyms hΩ)).symm.trans hg
      exact hsbLeaf.2.2 σ e hΩ hg0⟩
  let wit' : CharonStateWit sc γt Ω env_exec :=
    { wit with Γ_symB := Γ_symB', Γ_symB_free := Γ_symB', complSyms := complSyms', ledger := ledger', absLedger := absLedger' }
  iexists wit'; isplitr
  · ipureintro
    refine ⟨hnot_σs, hΓ_active, hsn_eq, fun s₀ e₀ hc hg => ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, rfl⟩
    rcases hc with hΩ | hcm
    · exact ⟨s₀, Or.inl hΩ, (hΓ_active s₀ (os_symStateContainsSymB_mem_allSyms hΩ)).symm.trans hg⟩
    · obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hcm; exact ⟨s₁, Or.inr hs₁, (hΓ_comp s₁ hs₁).symm.trans hg⟩
  isplitr; · { ipureintro; exact hwf }
  isplitr
  · ipureintro; exact { hcoh with
    symBCoherent := fun s τ' hc => by
      have hms : s ∈ Ω.allSyms := os_symStateContainsSymB_mem_allSyms
        (by rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩ | ⟨A, hA, ⟨ℓ, v, hbm, hs⟩ | ⟨ℓ, sn, hsn, hs⟩⟩
            · exact Or.inl ⟨x, v, hx, os_containsSymB_of_symValContains hs⟩
            · exact Or.inr (Or.inl ⟨u, v, hu, os_containsSymB_of_symValContains hs⟩)
            · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hbm, by simpa [AbsProjEntry.containsSymB] using os_containsSymB_of_symValContains hs⟩⟩)
            · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hsn, by simpa [AbsProjEntry.containsSymB] using os_containsSymB_of_symValContains hs⟩⟩))
      rcases hcoh.symBCoherent s τ' hc with ⟨e, a_l1, heq, hg, hv, hev⟩ | ⟨el, len, e, a_sl, a_arr, heq, hτ, ho, hg, hsl, harr, hl, hc', hev⟩
      · exact Or.inl ⟨e, a_l1, heq, (hΓ_active s hms).trans hg, hv, hev⟩
      · exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, hτ, ho, (hΓ_active s hms).trans hg, hsl, harr, hl, hc', hev⟩
    symBPlainSymCoherent := fun σ_b e σ τ₀ hΩ hg hmem =>
      hcoh.symBPlainSymCoherent σ_b e σ τ₀ hΩ ((hΓ_active σ_b (os_symStateContainsSymB_mem_allSyms hΩ)).symm.trans hg) hmem
    symBInnerCoherent := fun σ_b e hΩ hg =>
      hcoh.symBInnerCoherent σ_b e hΩ ((hΓ_active σ_b (os_symStateContainsSymB_mem_allSyms hΩ)).symm.trans hg) }
  isplitr; · { ipureintro; exact hinj }
  isplitr
  · ipureintro
    refine ⟨hwire, ⟨hpin_all.1, hpin_all.2.1, hpin_all.2.2.1, fun s e hc hg => ?_, hsn_eq ▸ hpin_all.2.2.2.2⟩,
      huns, hsbLeaf', hqret', hlocSide', habsSide', hsbFree', hfAbsFree, hextPin⟩
    rcases hc with hΩ | hcm
    · exact hpin_all.2.2.2.1 s e (Or.inl hΩ) ((hΓ_active s (os_symStateContainsSymB_mem_allSyms hΩ)).symm.trans hg)
    · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hcm; exact hpin_all.2.2.2.1 s₀ e (Or.inr hs₀) ((hΓ_comp s₀ hs₀).symm.trans hg)
  isplitr; · { iexact Hsglob }
  isplitl [Hloc]
  · iapply (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc Ω
      (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun x v hx s hs => (hΓ_active s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB v hs⟩))).symm)
      (fun _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1
    iexact Hloc
  isplitl [Han]
  · iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon Ω
      (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun u v hu s hs => (hΓ_active s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB v hs⟩)))).symm)
      (fun _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1
    iexact Han
  isplitl [Hpoly]; · { iexact Hpoly }
  isplitl [HanonMut]; · { iexact HanonMut }
  isplitr; · { iexact Hbdp }
  isplitl [HdagL]; · { ihave Hd := hdag0 $$ HdagL; irevert Hd; unfold InterpAbsDag; iintro ⟨%hh, Hl⟩; isplitr; · { ipureintro; exact hh }; iexact Hl }
  isplitl [HshrDag]
  · iapply (InterpAbsShrDagEager_congr_ctx wit.Γ wit.Γ wit.Γ_symB_free Γ_symB' wit.S wit.S
      (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
      (fun A hA e he s hs => (hsymBFree_all s).trans
        (hΓ_active s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs⟩)))).symm)
      (fun _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
      (fun _ _ _ _ _ _ => rfl)).1
    iexact HshrDag
  isplitl [Hbag]; · { unfold CallShrWandsBag.inv; dsimp only [wit']; iexact Hbag }
  isplitl [Hled]; · { iapply hLed; iexact Hled }
  isplitl [HabsLed]; · { iapply hAbsLed; iexact HabsLed }
  isplitl [Hstat]; · { iexact Hstat }
  isplitl [Hdyn]; · { iexact Hdyn }
  isplitl [Hcomp]; · {
    unfold ComplSymsTokBag; dsimp only [wit']; rw [BigSepL.bigSepL_map]
    iapply (expandCore_bigSepL_mono_mem
      (Φ := fun s => ComplSymTokEntry sc.env.krate wit.L wit.Γ_symB wit.S γt s)
      (Ψ := fun s => ComplSymTokEntry sc.env.krate wit.L Γ_symB' wit.S γt (if s ∈ σs then σ_base + s else s))
      fun s hs => by unfold ComplSymTokEntry; rw [hΓ_comp s hs])
    iexact Hcomp }
  iframe Hlb Hret

/-! ## Section 2: `SymBInnerSnap.isAllNone`, `AdtCodecEraseCoh`, & Pure Target-Replacement Lemmas -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem target_containsSymB_mem_allSyms {Ω : SymState} {σ : SymId} (h : Ω.containsSymB σ) :
    σ ∈ Ω.allSyms := by
  refine (mem_allSyms_iff_containsSym Ω σ).mpr ?_
  rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ha⟩
  · exact Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB v hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB v hv⟩)
  · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp ha
    refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
    cases e with
    | borrowMut _ v | loanShr _ v =>
      simpa [AbsProjEntry.containsSymB, AbsProjEntry.containsSym] using val_containsSym_of_containsSymB v hce
    | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
      simpa [AbsProjEntry.containsSymB, AbsProjEntry.containsSym] using hce
    | _ => cases hce

/-- Recursive check that a `SymBInnerSnap` contains no `.shr` nodes anywhere inside. -/
def SymBInnerSnap.isAllNone : SymBInnerSnap → Bool
  | .none => true
  | .shr _ _ _ _ _ _ => false
  | .fields ss => ss.attach.all fun ⟨s, hs⟩ =>
    have : sizeOf s < sizeOf ss := list_mem_sizeOf_lt hs
    SymBInnerSnap.isAllNone s
termination_by s => sizeOf s

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem symBInnerSnap_isAllNone_props (s : SymBInnerSnap) (h : s.isAllNone = true) :
    (∀ o L ℓ_p, s.shrFracSum o L ℓ_p = 0) ∧
    (∀ ℓ, s.containsLoan ℓ = false) ∧
    (∀ ℓ, s.containsLoanShr ℓ = false) ∧
    (∀ ℓ, s.containsBorrowShrRes ℓ = false) ∧
    (∀ σ, s.containsPlainSym σ = false) ∧
    (∀ σ τ₀, ¬ s.ContainsPlainSymTy σ τ₀) := by
  induction s using SymBInnerSnap.ind with
  | none =>
    exact ⟨fun _ _ _ => by rw [SymBInnerSnap.shrFracSum.eq_def], fun _ => by rw [SymBInnerSnap.containsLoan.eq_def], fun _ => by rw [SymBInnerSnap.containsLoanShr.eq_def],
      fun _ => by rw [SymBInnerSnap.containsBorrowShrRes.eq_def],
      fun σ => by rw [SymBInnerSnap.containsPlainSym.eq_def],
      fun _ _ hc => by dsimp only [SymBInnerSnap.ContainsPlainSymTy] at hc; rw [SymBInnerContainsSymTy.eq_def] at hc; exact hc⟩
  | shr _ _ _ _ _ _ => rw [SymBInnerSnap.isAllNone.eq_def] at h; cases h
  | fields ss ih =>
    rw [SymBInnerSnap.isAllNone.eq_def, List.all_eq_true] at h
    have ih_mem : ∀ x ∈ ss, _ := fun x hx => ih x hx (h ⟨x, hx⟩ (List.mem_attach ss ⟨x, hx⟩))
    refine ⟨fun o L ℓ_p => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun σ => ?_, fun σ τ₀ hc => ?_⟩
    · rw [SymBInnerSnap.shrFracSum.eq_def]; dsimp only
      suffices hlist : ∀ xs : List SymBInnerSnap, (∀ z ∈ xs, SymBInnerSnap.shrFracSum o L ℓ_p z = 0) →
          SymBInnerSnap.shrFracSumList o L ℓ_p xs = 0 from hlist ss fun z hz => (ih_mem z hz).1 o L ℓ_p
      intro xs hxs; induction xs with
      | nil => rw [SymBInnerSnap.shrFracSumList.eq_def]
      | cons s xs ihx =>
        rw [SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
        rw [hxs s (.head _), Rat.zero_add]
        exact ihx fun y hy => hxs y (.tail _ hy)
    · rw [SymBInnerSnap.containsLoan.eq_def, List.any_eq_false]
      intro ⟨x, hx⟩ _; simp [(ih_mem x hx).2.1 ℓ]
    · rw [SymBInnerSnap.containsLoanShr.eq_def, List.any_eq_false]
      intro ⟨x, hx⟩ _; dsimp only; rw [(ih_mem x hx).2.2.1 ℓ]; exact Bool.false_ne_true
    · rw [SymBInnerSnap.containsBorrowShrRes.eq_def, List.any_eq_false]
      intro ⟨x, hx⟩ _; simp [(ih_mem x hx).2.2.2.1 ℓ]
    · rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_false]
      intro ⟨x, hx⟩ _; simp [(ih_mem x hx).2.2.2.2.1 σ]
    · dsimp only [SymBInnerSnap.ContainsPlainSymTy] at hc
      rw [SymBInnerContainsSymTy.eq_def] at hc
      rcases hc with ⟨x, hx, hc⟩
      exact (ih_mem x hx).2.2.2.2.2 σ τ₀ hc

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem symBInnerCoherent_of_isAllNone {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals : SymValEnv ctx} :
    ∀ (s : SymBInnerSnap) (v : SymVal) (τ : SymTy),
      s.isAllNone = true → SymBInnerCoherent opaqueAdts ctx sglobSig Ω vals s v τ := by
  intro s v τ hs
  induction s using SymBInnerSnap.ind generalizing v τ with
  | none => rw [SymBInnerCoherent.eq_def]; trivial
  | shr _ _ _ _ _ _ => rw [SymBInnerSnap.isAllNone.eq_def] at hs; cases hs
  | fields ss ih =>
    rw [SymBInnerSnap.isAllNone.eq_def, List.all_eq_true] at hs
    rw [SymBInnerCoherent.eq_def]; dsimp only
    have ihL : ∀ (xs : List SymBInnerSnap) (fs : List SymVal) (ts : List SymTy),
        (∀ x ∈ xs, ∀ v₀ τ₀, SymBInnerCoherent opaqueAdts ctx sglobSig Ω vals x v₀ τ₀) →
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω vals xs fs ts := by
      intro xs fs ts hxs; induction xs generalizing fs ts with
      | nil => cases fs <;> cases ts <;> rw [SymBInnerCoherentList.eq_def] <;> trivial
      | cons x xs ihx => cases fs with | nil => rw [SymBInnerCoherentList.eq_def]; trivial | cons f fs =>
        cases ts with | nil => rw [SymBInnerCoherentList.eq_def]; trivial | cons t ts =>
          rw [SymBInnerCoherentList.eq_def]; exact ⟨hxs x (.head _) f t, ihx fs ts fun y hy => hxs y (.tail _ hy)⟩
    have hmem : ∀ x ∈ ss, ∀ v₀ τ₀, SymBInnerCoherent opaqueAdts ctx sglobSig Ω vals x v₀ τ₀ :=
      fun x hx v₀ τ₀ => ih x hx v₀ τ₀ (hs ⟨x, hx⟩ (List.mem_attach _ _))
    cases v with
    | box _ => cases ovsStripPatternsCore τ with
      | box _ => cases ss with | nil => trivial | cons x xs => cases xs with | nil => exact hmem x (.head _) _ _ | cons _ _ => trivial
      | _ => trivial
    | borrowMut _ _ => cases ovsStripPatternsCore τ with
      | ref _ _ kd => cases kd with | Shared => trivial | Mut =>
        cases ss with | nil => trivial | cons x xs => cases xs with | nil => exact hmem x (.head _) _ _ | cons _ _ => trivial
      | _ => trivial
    | tuple _ => cases ovsStripPatternsCore τ with
      | tuple _ => dsimp only; split; exact ihL ss _ _ hmem; trivial
      | adt _ _ _ _ _ => dsimp only; cases structFieldSymTys? krate _ _ _ _ _ with
        | none => trivial | some _ => dsimp only; split; exact ihL ss _ _ hmem; trivial
      | _ => trivial
    | variant _ _ _ _ => cases ovsStripPatternsCore τ with
      | adt _ _ _ _ _ =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate _ _ _ _ _ _ _ with
          | none => trivial
          | some _ => dsimp only; split; exact ihL ss _ _ hmem; trivial
        · trivial
      | _ => trivial
    | array _ _ | slice _ _ =>
      cases ovsStripPatternsCore τ with
      | array _ _ | slice _ => dsimp only; try (split <;> first | exact ihL ss _ _ hmem | trivial)
      | _ => trivial
    | _ => trivial

/-- Region-erasure transport for `ctx.adtCodec` (`packStruct?` / `packVariant?`), used when
    `AnonValMutPayloads` evaluates a `.sym`/`.symB` ADT inside an anonymous `.borrowMut` cell
    at a region-erased ADT type. -/
structure AdtCodecEraseCoh (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) : Prop where
  packStruct_erase :
    ∀ id rs₁ ts₁ cs trs₁ rs₂ ts₂ trs₂ fieldTys₁ fieldTys₂ tup₁ a,
      (SymTy.adt id rs₁ ts₁ cs trs₁).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true →
      structAdtFields? krate opaqueAdts id rs₁ ts₁ cs trs₁ ctx.aliasFuel = some (none, fieldTys₁) →
      structAdtFields? krate opaqueAdts id rs₂ ts₂ cs trs₂ ctx.aliasFuel = some (none, fieldTys₂) →
      ctx.adtCodec.unpackStruct? id rs₁ ts₁ cs trs₁ fieldTys₁ a = some tup₁ →
      ∀ (heq : ctx.carrier (.adt id rs₁ ts₁ cs trs₁) = ctx.carrier (.adt id rs₂ ts₂ cs trs₂))
        (tup₂ : rightProdType (fieldTys₂.map ctx.carrier)),
        HEq tup₂ tup₁ →
        ctx.adtCodec.packStruct? id rs₂ ts₂ cs trs₂ fieldTys₂ tup₂ = some (cast heq a)
  packVariant_erase :
    ∀ id rs₁ ts₁ cs trs₁ rs₂ ts₂ trs₂ vid disc₀ disc vd₁ vd₂ fieldTys₁ fieldTys₂ tup₁ a,
      (SymTy.adt id rs₁ ts₁ cs trs₁).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true →
      enumAdtVariantFields? krate opaqueAdts id rs₁ ts₁ cs trs₁ vid (some disc₀) ctx.aliasFuel = some (vd₁, fieldTys₁) →
      enumAdtVariantFields? krate opaqueAdts id rs₂ ts₂ cs trs₂ vid (some disc₀) ctx.aliasFuel = some (vd₂, fieldTys₂) →
      ctx.adtCodec.unpackVariant? id rs₁ ts₁ cs trs₁ a = some (vid, disc, ⟨fieldTys₁, tup₁⟩) →
      ∀ (heq : ctx.carrier (.adt id rs₁ ts₁ cs trs₁) = ctx.carrier (.adt id rs₂ ts₂ cs trs₂))
        (tup₂ : rightProdType (fieldTys₂.map ctx.carrier)),
        HEq tup₂ tup₁ →
        ctx.adtCodec.packVariant? id rs₂ ts₂ cs trs₂ vid fieldTys₂ tup₂ = some (cast heq a)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem findLoanShrInVal?_isSome_of_extract (ℓ : LLBC.Loan) (snap : SymVal) :
    ∀ (C : SymValCtx) (v : SymVal), C.extract? v = some (.loanShr ℓ snap) → (findLoanShrInVal? ℓ v).isSome = true := by
  have hlist : ∀ (pre : List SymVal) (mid : SymVal) (post : List SymVal),
      (findLoanShrInVal? ℓ mid).isSome = true → (findLoanShrInList? ℓ (pre ++ mid :: post)).isSome = true := by
    intro pre; induction pre with
    | nil => intro mid post hm; obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hm; simp [findLoanShrInList?, hC]
    | cons x xs ih =>
      intro mid post hm; simp only [List.cons_append, findLoanShrInList?]
      cases findLoanShrInVal? ℓ x with | none => simp [ih mid post hm] | some _ => rfl
  intro C; induction C with
  | hole => intro v hv; obtain rfl := SymValCtx.extract?_eq_some_iff.mp hv; simp [findLoanShrInVal?]
  | loanShr ℓ' C_i ih =>
    intro v hv; cases v with
    | loanShr ℓ₀ v_i =>
      simp only [SymValCtx.extract?] at hv
      by_cases h : ℓ' = ℓ₀
      · subst h; simp only [beq_self_eq_true, ↓reduceIte] at hv; simp only [findLoanShrInVal?]
        by_cases he : ℓ' = ℓ
        · simp [he]
        · simp [beq_false_of_ne he, ih _ hv]
      · simp [beq_false_of_ne h] at hv
    | _ => simp [SymValCtx.extract?] at hv
  | box C_i ih => intro v hv; cases v <;> simp [SymValCtx.extract?] at hv; simpa [findLoanShrInVal?, Option.isSome_map] using ih _ hv
  | borrowMut _ C_i ih => intro v hv; cases v <;> simp [SymValCtx.extract?] at hv; simpa [findLoanShrInVal?, Option.isSome_map] using ih _ hv.2
  | tuple pre C_i post ih | variant _ _ _ pre C_i post ih | array _ pre C_i post ih | slice _ pre C_i post ih =>
    intro v hv; rw [SymValCtx.extract?_eq_some_iff.mp hv]; simp only [SymValCtx.plug, findLoanShrInVal?]
    exact by simpa [Option.isSome_map] using hlist pre (C_i.plug (.loanShr ℓ snap)) post (ih _ (SymValCtx.extract?_eq_some_iff.mpr rfl))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem updSymCtx_disjoint_leaf_pres {v_t w v_f : SymVal}
    (hne1 : ∀ C_i : SymValCtx, C_i.plug v_f ≠ v_t)
    (hne2 : ∀ C_i : SymValCtx, C_i.insideLoanShr = false → C_i.plug v_t ≠ v_f) :
    ∀ (C₁ C₂ : SymValCtx), C₂.insideLoanShr = false → C₁.plug v_f = C₂.plug v_t →
      (updSymCtx w C₁ C₂).plug v_f = C₂.plug w := by
  have hdrop : ∀ (p q : List SymVal) (x : SymVal), (p ++ x :: q).drop (p.length + 1) = q := fun p q x => by
    rw [List.drop_append, List.drop_of_length_le (by omega)]; simp [show p.length + 1 - p.length = 1 by omega]
  intro C₁; induction C₁ with
  | hole => intro C₂ hns heq; exact False.elim (hne2 C₂ hns heq.symm)
  | box C₁' ih =>
    intro C₂ hns heq; cases C₂ with
    | hole => exact False.elim (hne1 (.box C₁') heq)
    | box C₂' => simp only [SymValCtx.plug, SymVal.box.injEq] at heq; simp [updSymCtx, SymValCtx.plug, ih C₂' hns heq]
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | _ => simp [SymValCtx.plug] at heq
  | borrowMut ℓ₁ C₁' ih =>
    intro C₂ hns heq; cases C₂ with
    | hole => exact False.elim (hne1 (.borrowMut ℓ₁ C₁') heq)
    | borrowMut ℓ₂ C₂' =>
      simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq; rcases heq with ⟨rfl, heq⟩
      simp [updSymCtx, SymValCtx.plug, ih C₂' hns heq]
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | _ => simp [SymValCtx.plug] at heq
  | loanShr ℓ₁ C₁' _ =>
    intro C₂ hns heq; cases C₂ with
    | hole => exact False.elim (hne1 (.loanShr ℓ₁ C₁') heq)
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | _ => simp [SymValCtx.plug] at heq
  | tuple p₁ C₁' q₁ ih =>
    intro C₂ hns heq; cases C₂ with
    | hole => exact False.elim (hne1 (.tuple p₁ C₁' q₁) heq)
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | tuple p₂ C₂' q₂ =>
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq; dsimp only [updSymCtx]
      rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug v_f) (C₂'.plug v_t) heq with ⟨hl, rfl, hm, rfl⟩ | ⟨hl, mid, rfl, rfl, _⟩ | ⟨hl, mid, rfl, rfl, _⟩
      · simp [SymValCtx.plug, ih C₂' hns hm]
      · rw [ite_eq_right (Nat.ne_of_lt hl), ite_eq_left hl, hdrop]; simp [SymValCtx.plug]
      · rw [ite_eq_right (Nat.ne_of_gt hl), ite_eq_right (Nat.not_lt_of_lt hl), hdrop]; simp [SymValCtx.plug]
    | _ => simp [SymValCtx.plug] at heq
  | variant t v d p₁ C₁' q₁ ih =>
    intro C₂ hns heq; cases C₂ with
    | hole => exact False.elim (hne1 (.variant t v d p₁ C₁' q₁) heq)
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | variant _ _ _ p₂ C₂' q₂ =>
      simp only [SymValCtx.plug, SymVal.variant.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, heq⟩; dsimp only [updSymCtx]
      rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug v_f) (C₂'.plug v_t) heq with ⟨hl, rfl, hm, rfl⟩ | ⟨hl, mid, rfl, rfl, _⟩ | ⟨hl, mid, rfl, rfl, _⟩
      · simp [SymValCtx.plug, ih C₂' hns hm]
      · rw [ite_eq_right (Nat.ne_of_lt hl), ite_eq_left hl, hdrop]; simp [SymValCtx.plug]
      · rw [ite_eq_right (Nat.ne_of_gt hl), ite_eq_right (Nat.not_lt_of_lt hl), hdrop]; simp [SymValCtx.plug]
    | _ => simp [SymValCtx.plug] at heq
  | array et p₁ C₁' q₁ ih =>
    intro C₂ hns heq; cases C₂ with
    | hole => exact False.elim (hne1 (.array et p₁ C₁' q₁) heq)
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | array _ p₂ C₂' q₂ =>
      simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨rfl, heq⟩; dsimp only [updSymCtx]
      rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug v_f) (C₂'.plug v_t) heq with ⟨hl, rfl, hm, rfl⟩ | ⟨hl, mid, rfl, rfl, _⟩ | ⟨hl, mid, rfl, rfl, _⟩
      · simp [SymValCtx.plug, ih C₂' hns hm]
      · rw [ite_eq_right (Nat.ne_of_lt hl), ite_eq_left hl, hdrop]; simp [SymValCtx.plug]
      · rw [ite_eq_right (Nat.ne_of_gt hl), ite_eq_right (Nat.not_lt_of_lt hl), hdrop]; simp [SymValCtx.plug]
    | _ => simp [SymValCtx.plug] at heq
  | slice et p₁ C₁' q₁ ih =>
    intro C₂ hns heq; cases C₂ with
    | hole => exact False.elim (hne1 (.slice et p₁ C₁' q₁) heq)
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | slice _ p₂ C₂' q₂ =>
      simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨rfl, heq⟩; dsimp only [updSymCtx]
      rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug v_f) (C₂'.plug v_t) heq with ⟨hl, rfl, hm, rfl⟩ | ⟨hl, mid, rfl, rfl, _⟩ | ⟨hl, mid, rfl, rfl, _⟩
      · simp [SymValCtx.plug, ih C₂' hns hm]
      · rw [ite_eq_right (Nat.ne_of_lt hl), ite_eq_left hl, hdrop]; simp [SymValCtx.plug]
      · rw [ite_eq_right (Nat.ne_of_gt hl), ite_eq_right (Nat.not_lt_of_lt hl), hdrop]; simp [SymValCtx.plug]
    | _ => simp [SymValCtx.plug] at heq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem absHole_replace_cases {Ω Ω₁ : SymState} {aid idx : AbsId} {C : SymValCtx} {v_old w : SymVal}
    (hread : (SymLoanTarget.absHole aid idx C).read? Ω = some v_old) (hnonHole : C ≠ .hole) (hns : C.insideLoanShr = false)
    (_hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ)) (hupd : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω w = some Ω₁) :
    ∃ (A : RegionAbs) (ℓ : LLBC.Loan) (C_in : SymValCtx), Ω.findAbs? aid = some A ∧ C = .borrowMut ℓ C_in ∧
      A.entries[idx]? = some (.borrowMut ℓ (C_in.plug v_old)) ∧
      Ω₁ = Ω.updateAbsEntries aid (A.entries.set idx (.borrowMut ℓ (C_in.plug w))) := by
  cases hfa : Ω.findAbs? aid with
  | none => simp [SymLoanTarget.read?, hfa] at hread
  | some A =>
    simp only [SymLoanTarget.read?, hfa] at hread
    cases he : A.entries[idx]? with
    | none => simp [he] at hread
    | some e =>
      rw [he] at hread
      simp only [Option.bind_eq_some_iff] at hread; rcases hread with ⟨vr, hvr, hex⟩
      have hpl := SymValCtx.extract?_eq_some_iff.mp hex
      have hc : ∃ ℓ C_in, C = .borrowMut ℓ C_in ∧ e = .borrowMut ℓ (C_in.plug v_old) := by
        cases e <;> simp [AbsProjEntry.loanVal?] at hvr <;> subst hvr <;> cases C <;> simp [SymValCtx.plug, SymValCtx.insideLoanShr] at hns hnonHole hpl
        all_goals first
          | (rcases hleaf with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h] at hpl; done)
          | (rcases hpl with ⟨rfl, rfl⟩; exact ⟨_, _, rfl, rfl⟩)
      rcases hc with ⟨ℓ, C_in, rfl, rfl⟩
      have hex' : (SymValCtx.borrowMut ℓ C_in).extract? (.borrowMut ℓ (C_in.plug v_old)) = some v_old := SymValCtx.extract?_eq_some_iff.mpr rfl
      simp only [SymLoanTarget.replaceWithVal?, hfa, he, AbsProjEntry.loanVal?, SymValCtx.plug] at hupd
      rw [hex'] at hupd; simp only [Option.isSome_some, ↓reduceIte, Option.map_eq_some_iff] at hupd
      rcases hupd with ⟨e', he', rfl⟩; injection he' with h_eq; subst h_eq; exact ⟨A, ℓ, C_in, rfl, rfl, he, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem symHole_read?_disjoint_leaf_iff {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w v_f : SymVal}
    (ht_noShr : t.insideLoanShr = false)
    (h1 : ∀ C₁ C₂ : SymValCtx, C₂.insideLoanShr = false → C₁.plug v_f = C₂.plug v_old → (updSymCtx w C₁ C₂).plug v_f = C₂.plug w)
    (h2 : ∀ C₁ C₂ : SymValCtx, C₂.insideLoanShr = false → C₁.plug v_f = C₂.plug w → (updSymCtx v_old C₁ C₂).plug v_f = C₂.plug v_old)
    (hread : t.read? Ω = some v_old) (hupd : t.replaceWithVal? Ω w = some Ω₁) :
    (∃ h : SymHole, h.read? Ω₁ = some v_f) ↔ (∃ h : SymHole, h.read? Ω = some v_f) := by
  cases t with
  | absHole aid idx C =>
    simp only [SymLoanTarget.replaceWithVal?] at hupd
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hupd <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hupd <;> try contradiction
    rename_i e; cases hv : e.loanVal? <;> simp only [hv] at hupd <;> try contradiction
    split at hupd <;> try contradiction
    cases C <;> simp only [Option.map_eq_some_iff] at hupd
    · rcases hupd with ⟨es, _, rfl⟩; simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.updateAbsEntries]
    all_goals (rcases hupd with ⟨e', _, rfl⟩; simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.updateAbsEntries])
  | symHole h_u =>
    have hc := symHole_write?_cases hread hupd
    constructor
    · rintro ⟨h₀, hr⟩; cases h₀ with
      | localHole x C₁ =>
        rcases hc with ⟨x₂, C₂, _, rfl, hx, hrt, rfl⟩ | ⟨_, _, _, rfl, _, _, rfl⟩
        · by_cases hxy : x = x₂
          · subst hxy; simp [SymHole.read?, SymState.getLocal?_setLocal_self] at hr
            exact ⟨.localHole x (updSymCtx v_old C₁ C₂), by simp [SymHole.read?, hx, SymValCtx.extract?_eq_some_iff, hrt, h2 C₁ C₂ ht_noShr (SymValCtx.extract?_eq_some_iff.mp hr).symm]⟩
          · exact ⟨.localHole x C₁, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hr⟩
        · exact ⟨.localHole x C₁, hr⟩
      | anonHole u C₁ =>
        rcases hc with ⟨_, _, _, rfl, _, _, rfl⟩ | ⟨u₂, C₂, _, rfl, hu, hrt, rfl⟩
        · exact ⟨.anonHole u C₁, hr⟩
        · by_cases huv : u = u₂
          · subst huv; simp [SymHole.read?, SymState.getAnon?_setAnon_self] at hr
            exact ⟨.anonHole u (updSymCtx v_old C₁ C₂), by simp [SymHole.read?, hu, SymValCtx.extract?_eq_some_iff, hrt, h2 C₁ C₂ ht_noShr (SymValCtx.extract?_eq_some_iff.mp hr).symm]⟩
          · exact ⟨.anonHole u C₁, by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hr⟩
    · rintro ⟨h₀, hr⟩; cases h₀ with
      | localHole x C₁ =>
        rcases hc with ⟨x₂, C₂, _, rfl, hx, hrt, rfl⟩ | ⟨_, _, _, rfl, _, _, rfl⟩
        · by_cases hxy : x = x₂
          · subst hxy; simp [SymHole.read?, hx] at hr
            exact ⟨.localHole x (updSymCtx w C₁ C₂), by simp [SymHole.read?, SymState.getLocal?_setLocal_self, (h1 C₁ C₂ ht_noShr ((SymValCtx.extract?_eq_some_iff.mp hr).symm.trans hrt.symm)).symm]⟩
          · exact ⟨.localHole x C₁, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hr⟩
        · exact ⟨.localHole x C₁, hr⟩
      | anonHole u C₁ =>
        rcases hc with ⟨_, _, _, rfl, _, _, rfl⟩ | ⟨u₂, C₂, _, rfl, hu, hrt, rfl⟩
        · exact ⟨.anonHole u C₁, hr⟩
        · by_cases huv : u = u₂
          · subst huv; simp [SymHole.read?, hu] at hr
            exact ⟨.anonHole u (updSymCtx w C₁ C₂), by simp [SymHole.read?, SymState.getAnon?_setAnon_self, (h1 C₁ C₂ ht_noShr ((SymValCtx.extract?_eq_some_iff.mp hr).symm.trans hrt.symm)).symm]⟩
          · exact ⟨.anonHole u C₁, by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hr⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem val_plug_inv_props {v_old w : SymVal} (hnl_o : v_old.hasLoans = false) (hnl_w : w.hasLoans = false)
    (hnbsr_o : ∀ ℓ, v_old.containsBorrowShrRes ℓ = false) (hnbsr_w : ∀ ℓ, w.containsBorrowShrRes ℓ = false)
    (hnbm_o : ∀ ℓ, v_old.containsBorrowMut ℓ = false) (hnbm_w : ∀ ℓ, w.containsBorrowMut ℓ = false) :
    ∀ (C : SymValCtx),
      (∀ ℓ, (C.plug w).containsLoan ℓ = (C.plug v_old).containsLoan ℓ) ∧
      (∀ ℓ, (C.plug w).containsLoanShr ℓ = (C.plug v_old).containsLoanShr ℓ) ∧
      (∀ ℓ, (C.plug w).containsBorrowShrRes ℓ = (C.plug v_old).containsBorrowShrRes ℓ) ∧
      (∀ ℓ, (C.plug w).containsBorrowMut ℓ = (C.plug v_old).containsBorrowMut ℓ) ∧
      (∀ ℓ ty, SymValHasLoanMutAt ℓ ty (C.plug w) ↔ SymValHasLoanMutAt ℓ ty (C.plug v_old)) ∧
      (∀ ℓ τ₂, valLoanMutCompat ℓ τ₂ (C.plug w) = valLoanMutCompat ℓ τ₂ (C.plug v_old)) ∧
      (∀ ℓ, symValContainsBorrowShrLeaf ℓ (C.plug w) ↔ symValContainsBorrowShrLeaf ℓ (C.plug v_old)) ∧
      (∀ ℓ ty_b, symValContainsBorrowShrTy ℓ ty_b (C.plug w) ↔ symValContainsBorrowShrTy ℓ ty_b (C.plug v_old)) ∧
      (∀ ℓ ty_b, symValContainsBorrowResTy ℓ ty_b (C.plug w) ↔ symValContainsBorrowResTy ℓ ty_b (C.plug v_old)) := by
  have hcompat_list : ∀ (ℓ : LLBC.Loan) (τ₂ : SymTy) (xs : List SymVal),
      (∀ f ∈ xs, valLoanMutCompat ℓ τ₂ f = true) → valListLoanMutCompat ℓ τ₂ xs = true := fun ℓ τ₂ xs h => by
    induction xs with | nil => rfl | cons x xs ih => simp [valListLoanMutCompat, h x (.head _), ih fun z hz => h z (.tail _ hz)]
  have hl_f : ∀ v : SymVal, v.hasLoans = false → (∀ ℓ, v.containsBorrowShrRes ℓ = false) → (∀ ℓ, v.containsBorrowMut ℓ = false) →
      ∀ ℓ, v.containsLoan ℓ = false ∧ v.containsLoanShr ℓ = false ∧
      (∀ ty, ¬ SymValHasLoanMutAt ℓ ty v) ∧ ∀ τ₂, valLoanMutCompat ℓ τ₂ v = true := fun v hnl hnbsr hnbm ℓ => by
    induction v using SymVal.ind with
    | loanMut _ _ | loanShr _ _ => simp [SymVal.hasLoans] at hnl
    | borrowShr ℓ' _ =>
      have h1 := hnbsr ℓ; simp [SymVal.containsBorrowShrRes] at h1
      exact ⟨by simp [SymVal.containsLoan, h1], by simp [SymVal.containsLoanShr], (fun ty hm => by cases hm), (fun τ₂ => by simp [valLoanMutCompat])⟩
    | borrowRes ℓ' _ =>
      have h1 := hnbsr ℓ; simp [SymVal.containsBorrowShrRes] at h1
      exact ⟨by simp [SymVal.containsLoan, h1], by simp [SymVal.containsLoanShr], (fun ty hm => by cases hm), (fun τ₂ => by simp [valLoanMutCompat])⟩
    | box _ ih =>
      have h1 := ih (by simpa [SymVal.hasLoans] using hnl) (fun ℓ' => by simpa [SymVal.containsBorrowShrRes] using hnbsr ℓ') (fun ℓ' => by simpa [SymVal.containsBorrowMut] using hnbm ℓ')
      exact ⟨by simpa [SymVal.containsLoan] using h1.1, by simpa [SymVal.containsLoanShr] using h1.2.1,
        (fun ty hm => by cases hm with | box h => exact h1.2.2.1 ty h), (fun τ₂ => by simpa [valLoanMutCompat] using h1.2.2.2 τ₂)⟩
    | borrowMut ℓ' _ ih =>
      have hb0 := hnbm ℓ; simp only [SymVal.containsBorrowMut, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hb0
      have h1 := ih (by simpa [SymVal.hasLoans] using hnl) (fun ℓ'' => by simpa [SymVal.containsBorrowShrRes] using hnbsr ℓ'') (fun ℓ'' => by have := hnbm ℓ''; simp only [SymVal.containsBorrowMut, Bool.or_eq_false_iff] at this; exact this.2)
      exact ⟨by simp [SymVal.containsLoan, h1.1]; exact hb0.1, by simpa [SymVal.containsLoanShr] using h1.2.1,
        (fun ty hm => by cases hm with | borrowMut h => exact h1.2.2.1 ty h), (fun τ₂ => by simpa [valLoanMutCompat] using h1.2.2.2 τ₂)⟩
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      have hf : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by have := hnl; rw [SymVal.hasLoans, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
      have hbs : ∀ f ∈ fs, ∀ ℓ', f.containsBorrowShrRes ℓ' = false := fun f hf ℓ' => by have := hnbsr ℓ'; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
      have hbm : ∀ f ∈ fs, ∀ ℓ', f.containsBorrowMut ℓ' = false := fun f hf ℓ' => by have := hnbm ℓ'; rw [SymVal.containsBorrowMut, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
      have hl_mem : ∀ f ∈ fs, f.containsLoan ℓ = false ∧ f.containsLoanShr ℓ = false ∧ (∀ ty, ¬ SymValHasLoanMutAt ℓ ty f) ∧ ∀ τ₂, valLoanMutCompat ℓ τ₂ f = true := fun f hfm => ih f hfm (hf f hfm) (hbs f hfm) (hbm f hfm)
      refine ⟨?_, ?_, (fun ty hm => ?_), (fun τ₂ => ?_)⟩
      · simp only [SymVal.containsLoan, List.any_eq_false, List.mem_attach, true_implies]; intro ⟨f, hfm⟩; simp [(hl_mem f hfm).1]
      · simp only [SymVal.containsLoanShr, List.any_eq_false, List.mem_attach, true_implies]; intro ⟨f, hfm⟩; simp [(hl_mem f hfm).2.1]
      · cases hm <;> exact (hl_mem _ ‹_›).2.2.1 ty ‹_›
      · exact hcompat_list ℓ τ₂ fs fun f hfm => (hl_mem f hfm).2.2.2 τ₂
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      exact ⟨by simp [SymVal.containsLoan], by simp [SymVal.containsLoanShr], (fun _ hm => by cases hm), (fun _ => rfl)⟩
  have hleaf_sh : ∀ v : SymVal, (∀ ℓ, v.containsBorrowShrRes ℓ = false) → ∀ ℓ, ¬ symValContainsBorrowShrLeaf ℓ v := fun v hb ℓ hs => by
    induction v using SymVal.ind with
    | borrowShr ℓ' _ => cases hs; have := hb ℓ; simp [SymVal.containsBorrowShrRes] at this
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => cases hs; exact ih (fun ℓ' => by simpa [SymVal.containsBorrowShrRes] using hb ℓ') ‹_›
    | tuple fs ih => cases hs with | tuple hf hsf => exact ih _ hf (fun ℓ' => by have := hb ℓ'; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨_, hf⟩ (List.mem_attach _ _) (by simpa using ht)) hsf
    | variant _ _ _ fs ih => cases hs with | variant hf hsf => exact ih _ hf (fun ℓ' => by have := hb ℓ'; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨_, hf⟩ (List.mem_attach _ _) (by simpa using ht)) hsf
    | array _ fs ih => cases hs with | array hf hsf => exact ih _ hf (fun ℓ' => by have := hb ℓ'; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨_, hf⟩ (List.mem_attach _ _) (by simpa using ht)) hsf
    | slice _ fs ih => cases hs with | slice hf hsf => exact ih _ hf (fun ℓ' => by have := hb ℓ'; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨_, hf⟩ (List.mem_attach _ _) (by simpa using ht)) hsf
    | _ => cases hs
  have hleaf_shTy : ∀ v : SymVal, (∀ ℓ, v.containsBorrowShrRes ℓ = false) → ∀ ℓ ty_b, ¬ symValContainsBorrowShrTy ℓ ty_b v :=
    fun v hb ℓ _ h => hleaf_sh v hb ℓ (symValContainsBorrowShrLeaf_iff_exists_ty.mpr ⟨_, h⟩)
  have hleaf_resTy : ∀ v : SymVal, (∀ ℓ, v.containsBorrowShrRes ℓ = false) → ∀ ℓ ty_b, ¬ symValContainsBorrowResTy ℓ ty_b v :=
    fun v hb ℓ _ h => by
      have h1 := SymVal.containsBorrowShrRes_of_containsBorrowRes (containsBorrowRes_eq_true_iff_exists_ty.mpr ⟨_, h⟩)
      rw [hb ℓ] at h1; cases h1
  have hlo := hl_f v_old hnl_o hnbsr_o hnbm_o; have hlw := hl_f w hnl_w hnbsr_w hnbm_w
  have hcompat_app : ∀ (pre post : List SymVal) (a b : SymVal), (∀ ℓ τ₂, valLoanMutCompat ℓ τ₂ a = valLoanMutCompat ℓ τ₂ b) →
      ∀ ℓ τ₂, valListLoanMutCompat ℓ τ₂ (pre ++ a :: post) = valListLoanMutCompat ℓ τ₂ (pre ++ b :: post) := fun pre post a b heq ℓ τ₂ => by
    induction pre with | nil => simp [valListLoanMutCompat, heq ℓ τ₂] | cons p ps ihp => simp [valListLoanMutCompat, ihp]
  intro C; induction C with
  | hole => exact ⟨fun ℓ => by simp [(hlw ℓ).1, (hlo ℓ).1], fun ℓ => by simp [(hlw ℓ).2.1, (hlo ℓ).2.1], fun ℓ => by simp [hnbsr_w ℓ, hnbsr_o ℓ], fun ℓ => by simp [hnbm_w ℓ, hnbm_o ℓ],
      fun ℓ ty => ⟨fun h => absurd h ((hlw ℓ).2.2.1 ty), fun h => absurd h ((hlo ℓ).2.2.1 ty)⟩, fun ℓ τ₂ => by simp [(hlw ℓ).2.2.2 τ₂, (hlo ℓ).2.2.2 τ₂],
      fun ℓ => ⟨fun h => absurd h (hleaf_sh w hnbsr_w ℓ), fun h => absurd h (hleaf_sh v_old hnbsr_o ℓ)⟩,
      fun ℓ ty_b => ⟨fun h => absurd h (hleaf_shTy w hnbsr_w ℓ ty_b), fun h => absurd h (hleaf_shTy v_old hnbsr_o ℓ ty_b)⟩,
      fun ℓ ty_b => ⟨fun h => absurd h (hleaf_resTy w hnbsr_w ℓ ty_b), fun h => absurd h (hleaf_resTy v_old hnbsr_o ℓ ty_b)⟩⟩
  | box C_i ih | borrowMut _ C_i ih | loanShr _ C_i ih =>
    refine ⟨fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoan, ih.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoanShr, ih.2.1 ℓ],
      fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowShrRes, ih.2.2.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowMut, ih.2.2.2.1 ℓ],
      fun ℓ ty => ⟨fun h => by cases h; constructor; exact (ih.2.2.2.2.1 ℓ ty).mp ‹_›, fun h => by cases h; constructor; exact (ih.2.2.2.2.1 ℓ ty).mpr ‹_›⟩,
      fun ℓ τ₂ => by simp [SymValCtx.plug, valLoanMutCompat, ih.2.2.2.2.2.1 ℓ τ₂],
      fun ℓ => ⟨fun h => by cases h; constructor; exact (ih.2.2.2.2.2.2.1 ℓ).mp ‹_›, fun h => by cases h; constructor; exact (ih.2.2.2.2.2.2.1 ℓ).mpr ‹_›⟩,
      fun ℓ ty_b => ⟨fun h => by cases h; constructor; exact (ih.2.2.2.2.2.2.2.1 ℓ ty_b).mp ‹_›, fun h => by cases h; constructor; exact (ih.2.2.2.2.2.2.2.1 ℓ ty_b).mpr ‹_›⟩,
      fun ℓ ty_b => ⟨fun h => by cases h; constructor; exact (ih.2.2.2.2.2.2.2.2 ℓ ty_b).mp ‹_›, fun h => by cases h; constructor; exact (ih.2.2.2.2.2.2.2.2 ℓ ty_b).mpr ‹_›⟩⟩
  | tuple pre C_i post ih =>
    refine ⟨fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoan, List.any_append, ih.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoanShr, List.any_append, ih.2.1 ℓ],
      fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_append, ih.2.2.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowMut, List.any_append, ih.2.2.2.1 ℓ],
      fun ℓ ty => ⟨fun hm => by cases hm with | tuple h hf => simp only [List.mem_append, List.mem_cons] at h; rcases h with hp | rfl | hq; exact .tuple (List.mem_append_left _ hp) hf; exact .tuple (List.mem_append_right _ (.head _)) ((ih.2.2.2.2.1 ℓ ty).mp hf); exact .tuple (List.mem_append_right _ (.tail _ hq)) hf,
        fun hm => by cases hm with | tuple h hf => simp only [List.mem_append, List.mem_cons] at h; rcases h with hp | rfl | hq; exact .tuple (List.mem_append_left _ hp) hf; exact .tuple (List.mem_append_right _ (.head _)) ((ih.2.2.2.2.1 ℓ ty).mpr hf); exact .tuple (List.mem_append_right _ (.tail _ hq)) hf⟩,
      fun ℓ τ₂ => by simp [SymValCtx.plug, valLoanMutCompat]; exact hcompat_app pre post _ _ ih.2.2.2.2.2.1 ℓ τ₂,
      fun ℓ => ⟨fun hm => by cases hm with | tuple hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .tuple (by simp [hp]) hsf; exact .tuple (by simp) ((ih.2.2.2.2.2.2.1 ℓ).mp hsf); exact .tuple (by simp [hq]) hsf,
        fun hm => by cases hm with | tuple hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .tuple (by simp [hp]) hsf; exact .tuple (by simp) ((ih.2.2.2.2.2.2.1 ℓ).mpr hsf); exact .tuple (by simp [hq]) hsf⟩,
      fun ℓ ty_b => ⟨fun hm => by cases hm with | tuple hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .tuple (by simp [hp]) hsf; exact .tuple (by simp) ((ih.2.2.2.2.2.2.2.1 ℓ ty_b).mp hsf); exact .tuple (by simp [hq]) hsf,
        fun hm => by cases hm with | tuple hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .tuple (by simp [hp]) hsf; exact .tuple (by simp) ((ih.2.2.2.2.2.2.2.1 ℓ ty_b).mpr hsf); exact .tuple (by simp [hq]) hsf⟩,
      fun ℓ ty_b => ⟨fun hm => by cases hm with | tuple hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .tuple (by simp [hp]) hsf; exact .tuple (by simp) ((ih.2.2.2.2.2.2.2.2 ℓ ty_b).mp hsf); exact .tuple (by simp [hq]) hsf,
        fun hm => by cases hm with | tuple hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .tuple (by simp [hp]) hsf; exact .tuple (by simp) ((ih.2.2.2.2.2.2.2.2 ℓ ty_b).mpr hsf); exact .tuple (by simp [hq]) hsf⟩⟩
  | variant _ _ _ pre C_i post ih =>
    refine ⟨fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoan, List.any_append, ih.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoanShr, List.any_append, ih.2.1 ℓ],
      fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_append, ih.2.2.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowMut, List.any_append, ih.2.2.2.1 ℓ],
      fun ℓ ty => ⟨fun hm => by cases hm with | variant h hf => simp only [List.mem_append, List.mem_cons] at h; rcases h with hp | rfl | hq; exact .variant (List.mem_append_left _ hp) hf; exact .variant (List.mem_append_right _ (.head _)) ((ih.2.2.2.2.1 ℓ ty).mp hf); exact .variant (List.mem_append_right _ (.tail _ hq)) hf,
        fun hm => by cases hm with | variant h hf => simp only [List.mem_append, List.mem_cons] at h; rcases h with hp | rfl | hq; exact .variant (List.mem_append_left _ hp) hf; exact .variant (List.mem_append_right _ (.head _)) ((ih.2.2.2.2.1 ℓ ty).mpr hf); exact .variant (List.mem_append_right _ (.tail _ hq)) hf⟩,
      fun ℓ τ₂ => by simp [SymValCtx.plug, valLoanMutCompat]; exact hcompat_app pre post _ _ ih.2.2.2.2.2.1 ℓ τ₂,
      fun ℓ => ⟨fun hm => by cases hm with | variant hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .variant (by simp [hp]) hsf; exact .variant (by simp) ((ih.2.2.2.2.2.2.1 ℓ).mp hsf); exact .variant (by simp [hq]) hsf,
        fun hm => by cases hm with | variant hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .variant (by simp [hp]) hsf; exact .variant (by simp) ((ih.2.2.2.2.2.2.1 ℓ).mpr hsf); exact .variant (by simp [hq]) hsf⟩,
      fun ℓ ty_b => ⟨fun hm => by cases hm with | variant hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .variant (by simp [hp]) hsf; exact .variant (by simp) ((ih.2.2.2.2.2.2.2.1 ℓ ty_b).mp hsf); exact .variant (by simp [hq]) hsf,
        fun hm => by cases hm with | variant hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .variant (by simp [hp]) hsf; exact .variant (by simp) ((ih.2.2.2.2.2.2.2.1 ℓ ty_b).mpr hsf); exact .variant (by simp [hq]) hsf⟩,
      fun ℓ ty_b => ⟨fun hm => by cases hm with | variant hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .variant (by simp [hp]) hsf; exact .variant (by simp) ((ih.2.2.2.2.2.2.2.2 ℓ ty_b).mp hsf); exact .variant (by simp [hq]) hsf,
        fun hm => by cases hm with | variant hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .variant (by simp [hp]) hsf; exact .variant (by simp) ((ih.2.2.2.2.2.2.2.2 ℓ ty_b).mpr hsf); exact .variant (by simp [hq]) hsf⟩⟩
  | array _ pre C_i post ih =>
    refine ⟨fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoan, List.any_append, ih.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoanShr, List.any_append, ih.2.1 ℓ],
      fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_append, ih.2.2.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowMut, List.any_append, ih.2.2.2.1 ℓ],
      fun ℓ ty => ⟨fun hm => by cases hm with | array h hf => simp only [List.mem_append, List.mem_cons] at h; rcases h with hp | rfl | hq; exact .array (List.mem_append_left _ hp) hf; exact .array (List.mem_append_right _ (.head _)) ((ih.2.2.2.2.1 ℓ ty).mp hf); exact .array (List.mem_append_right _ (.tail _ hq)) hf,
        fun hm => by cases hm with | array h hf => simp only [List.mem_append, List.mem_cons] at h; rcases h with hp | rfl | hq; exact .array (List.mem_append_left _ hp) hf; exact .array (List.mem_append_right _ (.head _)) ((ih.2.2.2.2.1 ℓ ty).mpr hf); exact .array (List.mem_append_right _ (.tail _ hq)) hf⟩,
      fun ℓ τ₂ => by simp [SymValCtx.plug, valLoanMutCompat]; exact hcompat_app pre post _ _ ih.2.2.2.2.2.1 ℓ τ₂,
      fun ℓ => ⟨fun hm => by cases hm with | array hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .array (by simp [hp]) hsf; exact .array (by simp) ((ih.2.2.2.2.2.2.1 ℓ).mp hsf); exact .array (by simp [hq]) hsf,
        fun hm => by cases hm with | array hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .array (by simp [hp]) hsf; exact .array (by simp) ((ih.2.2.2.2.2.2.1 ℓ).mpr hsf); exact .array (by simp [hq]) hsf⟩,
      fun ℓ ty_b => ⟨fun hm => by cases hm with | array hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .array (by simp [hp]) hsf; exact .array (by simp) ((ih.2.2.2.2.2.2.2.1 ℓ ty_b).mp hsf); exact .array (by simp [hq]) hsf,
        fun hm => by cases hm with | array hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .array (by simp [hp]) hsf; exact .array (by simp) ((ih.2.2.2.2.2.2.2.1 ℓ ty_b).mpr hsf); exact .array (by simp [hq]) hsf⟩,
      fun ℓ ty_b => ⟨fun hm => by cases hm with | array hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .array (by simp [hp]) hsf; exact .array (by simp) ((ih.2.2.2.2.2.2.2.2 ℓ ty_b).mp hsf); exact .array (by simp [hq]) hsf,
        fun hm => by cases hm with | array hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .array (by simp [hp]) hsf; exact .array (by simp) ((ih.2.2.2.2.2.2.2.2 ℓ ty_b).mpr hsf); exact .array (by simp [hq]) hsf⟩⟩
  | slice _ pre C_i post ih =>
    refine ⟨fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoan, List.any_append, ih.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoanShr, List.any_append, ih.2.1 ℓ],
      fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_append, ih.2.2.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowMut, List.any_append, ih.2.2.2.1 ℓ],
      fun ℓ ty => ⟨fun hm => by cases hm with | slice h hf => simp only [List.mem_append, List.mem_cons] at h; rcases h with hp | rfl | hq; exact .slice (List.mem_append_left _ hp) hf; exact .slice (List.mem_append_right _ (.head _)) ((ih.2.2.2.2.1 ℓ ty).mp hf); exact .slice (List.mem_append_right _ (.tail _ hq)) hf,
        fun hm => by cases hm with | slice h hf => simp only [List.mem_append, List.mem_cons] at h; rcases h with hp | rfl | hq; exact .slice (List.mem_append_left _ hp) hf; exact .slice (List.mem_append_right _ (.head _)) ((ih.2.2.2.2.1 ℓ ty).mpr hf); exact .slice (List.mem_append_right _ (.tail _ hq)) hf⟩,
      fun ℓ τ₂ => by simp [SymValCtx.plug, valLoanMutCompat]; exact hcompat_app pre post _ _ ih.2.2.2.2.2.1 ℓ τ₂,
      fun ℓ => ⟨fun hm => by cases hm with | slice hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .slice (by simp [hp]) hsf; exact .slice (by simp) ((ih.2.2.2.2.2.2.1 ℓ).mp hsf); exact .slice (by simp [hq]) hsf,
        fun hm => by cases hm with | slice hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .slice (by simp [hp]) hsf; exact .slice (by simp) ((ih.2.2.2.2.2.2.1 ℓ).mpr hsf); exact .slice (by simp [hq]) hsf⟩,
      fun ℓ ty_b => ⟨fun hm => by cases hm with | slice hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .slice (by simp [hp]) hsf; exact .slice (by simp) ((ih.2.2.2.2.2.2.2.1 ℓ ty_b).mp hsf); exact .slice (by simp [hq]) hsf,
        fun hm => by cases hm with | slice hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .slice (by simp [hp]) hsf; exact .slice (by simp) ((ih.2.2.2.2.2.2.2.1 ℓ ty_b).mpr hsf); exact .slice (by simp [hq]) hsf⟩,
      fun ℓ ty_b => ⟨fun hm => by cases hm with | slice hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .slice (by simp [hp]) hsf; exact .slice (by simp) ((ih.2.2.2.2.2.2.2.2 ℓ ty_b).mp hsf); exact .slice (by simp [hq]) hsf,
        fun hm => by cases hm with | slice hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .slice (by simp [hp]) hsf; exact .slice (by simp) ((ih.2.2.2.2.2.2.2.2 ℓ ty_b).mpr hsf); exact .slice (by simp [hq]) hsf⟩⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem shrLoansInVal_unique_snap {ℓ : LLBC.Loan} :
    ∀ (C₁ C₂ : SymValCtx) (v s₁ s₂ : SymVal),
      (shrLoansInVal v).count ℓ ≤ 1 →
      C₁.extract? v = some (.loanShr ℓ s₁) →
      C₂.extract? v = some (.loanShr ℓ s₂) →
      s₁ = s₂ := by
  have hpos_plug : ∀ (C : SymValCtx) (u : SymVal), 1 ≤ (shrLoansInVal (C.plug (.loanShr ℓ u))).count ℓ := fun C u => by
    rw [(shrLoansInVal_plug_perm C (.loanShr ℓ u)).count_eq, List.count_append, shrLoansInVal_eq_allLoansShr]
    simp [SymVal.allLoansShr]; omega
  have hcnt_split : ∀ (pre : List SymVal) (m : SymVal) (post : List SymVal),
      (pre.flatMap shrLoansInVal).count ℓ + (shrLoansInVal m).count ℓ + (post.flatMap shrLoansInVal).count ℓ =
        ((pre ++ m :: post).flatMap shrLoansInVal).count ℓ := fun pre m post => by
    simp [List.flatMap_append, List.count_append]; omega
  have hmem_cnt : ∀ {x : SymVal} {xs : List SymVal}, x ∈ xs → (shrLoansInVal x).count ℓ ≤ (xs.flatMap shrLoansInVal).count ℓ := by
    intro x xs hx; induction xs with
    | nil => cases hx
    | cons y ys ih =>
      simp only [List.flatMap_cons, List.count_append]
      rcases List.mem_cons.mp hx with rfl | htl
      · omega
      · have := ih htl; omega
  have hlist_split_eq : ∀ (pre₁ pre₂ : List SymVal) (C₁' C₂' : SymValCtx) (post₁ post₂ : List SymVal) (s₁ s₂ : SymVal),
      ((pre₁ ++ C₁'.plug (.loanShr ℓ s₁) :: post₁).flatMap shrLoansInVal).count ℓ ≤ 1 →
      pre₁ ++ C₁'.plug (.loanShr ℓ s₁) :: post₁ = pre₂ ++ C₂'.plug (.loanShr ℓ s₂) :: post₂ →
      (shrLoansInVal (C₁'.plug (.loanShr ℓ s₁))).count ℓ ≤ 1 ∧
        C₁'.plug (.loanShr ℓ s₁) = C₂'.plug (.loanShr ℓ s₂) := by
    intro pre₁ pre₂ C₁' C₂' post₁ post₂ s₁ s₂ hcnt hlist
    have hsp := hcnt_split pre₁ (C₁'.plug (.loanShr ℓ s₁)) post₁
    rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
    · exfalso
      have hget := congrArg (·[pre₂.length]?) hlist
      rw [List.getElem?_append_right (by omega), show pre₂.length - pre₁.length = (pre₂.length - pre₁.length - 1) + 1 by omega,
        List.getElem?_cons_succ] at hget
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
      have hmem := List.mem_of_getElem? hget
      have hm1 := hmem_cnt hmem; have hp1 := hpos_plug C₁' s₁; have hp2 := hpos_plug C₂' s₂; omega
    · obtain ⟨_, hmid⟩ := List.append_inj hlist heq
      exact ⟨by omega, (List.cons.inj hmid).1⟩
    · exfalso
      have hget := congrArg (·[pre₁.length]?) hlist
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_right (by omega), show pre₁.length - pre₂.length = (pre₁.length - pre₂.length - 1) + 1 by omega,
        List.getElem?_cons_succ] at hget
      have hmem := List.mem_of_getElem? hget.symm
      have hsp2 := hcnt_split pre₂ (C₂'.plug (.loanShr ℓ s₂)) post₂
      rw [← hlist] at hsp2
      have hm2 := hmem_cnt hmem; have hp1 := hpos_plug C₁' s₁; have hp2 := hpos_plug C₂' s₂; omega
  intro C₁; induction C₁ with
  | hole =>
    intro C₂ v s₁ s₂ hcnt h1 h2
    have heq := (SymValCtx.extract?_eq_some_iff.mp h1).symm.trans (SymValCtx.extract?_eq_some_iff.mp h2)
    conv at heq => lhs; rw [SymValCtx.plug.eq_def]
    conv at heq => rhs; rw [SymValCtx.plug.eq_def]
    cases C₂ with
    | hole => dsimp only at heq; exact (SymVal.loanShr.inj heq).2
    | loanShr _ C₂' =>
      exfalso; dsimp only at heq
      obtain ⟨_, hs⟩ := SymVal.loanShr.inj heq
      rw [SymValCtx.extract?_eq_some_iff.mp h1, SymValCtx.plug.eq_def, shrLoansInVal_eq_allLoansShr, SymVal.allLoansShr, List.count_cons] at hcnt
      have hp := hpos_plug C₂' s₂; rw [← hs, shrLoansInVal_eq_allLoansShr] at hp; simp at hcnt; omega
    | _ => dsimp only at heq; cases heq
  | box C₁' ih =>
    intro C₂ v s₁ s₂ hcnt h1 h2
    have heq := (SymValCtx.extract?_eq_some_iff.mp h1).symm.trans (SymValCtx.extract?_eq_some_iff.mp h2)
    conv at heq => lhs; rw [SymValCtx.plug.eq_def]
    conv at heq => rhs; rw [SymValCtx.plug.eq_def]
    cases C₂ with
    | box C₂' =>
      dsimp only at heq
      have hsub := SymVal.box.inj heq
      rw [SymValCtx.extract?_eq_some_iff.mp h1, SymValCtx.plug.eq_def] at hcnt
      dsimp only at hcnt; rw [shrLoansInVal, collectInVal_box] at hcnt
      exact ih C₂' _ s₁ s₂ hcnt (SymValCtx.extract?_eq_some_iff.mpr rfl) (SymValCtx.extract?_eq_some_iff.mpr hsub)
    | _ => dsimp only at heq; cases heq
  | borrowMut _ C₁' ih =>
    intro C₂ v s₁ s₂ hcnt h1 h2
    have heq := (SymValCtx.extract?_eq_some_iff.mp h1).symm.trans (SymValCtx.extract?_eq_some_iff.mp h2)
    conv at heq => lhs; rw [SymValCtx.plug.eq_def]
    conv at heq => rhs; rw [SymValCtx.plug.eq_def]
    cases C₂ with
    | borrowMut _ C₂' =>
      dsimp only at heq
      have hsub := (SymVal.borrowMut.inj heq).2
      rw [SymValCtx.extract?_eq_some_iff.mp h1, SymValCtx.plug.eq_def] at hcnt
      dsimp only at hcnt; rw [shrLoansInVal, collectInVal_borrowMut] at hcnt
      exact ih C₂' _ s₁ s₂ hcnt (SymValCtx.extract?_eq_some_iff.mpr rfl) (SymValCtx.extract?_eq_some_iff.mpr hsub)
    | _ => dsimp only at heq; cases heq
  | loanShr ℓ₁ C₁' ih =>
    intro C₂ v s₁ s₂ hcnt h1 h2
    have heq := (SymValCtx.extract?_eq_some_iff.mp h1).symm.trans (SymValCtx.extract?_eq_some_iff.mp h2)
    conv at heq => lhs; rw [SymValCtx.plug.eq_def]
    conv at heq => rhs; rw [SymValCtx.plug.eq_def]
    cases C₂ with
    | hole =>
      exfalso; dsimp only at heq
      rw [SymValCtx.extract?_eq_some_iff.mp h2, SymValCtx.plug.eq_def] at hcnt
      dsimp only at hcnt; rw [shrLoansInVal_eq_allLoansShr, SymVal.allLoansShr, List.count_cons] at hcnt
      have hp := hpos_plug C₁' s₁; rw [(SymVal.loanShr.inj heq).2, shrLoansInVal_eq_allLoansShr] at hp; simp at hcnt; omega
    | loanShr _ C₂' =>
      dsimp only at heq
      have hsub := (SymVal.loanShr.inj heq).2
      rw [SymValCtx.extract?_eq_some_iff.mp h1, SymValCtx.plug.eq_def] at hcnt
      dsimp only at hcnt; rw [shrLoansInVal_eq_allLoansShr, SymVal.allLoansShr, List.count_cons] at hcnt
      exact ih C₂' _ s₁ s₂ (by rw [shrLoansInVal_eq_allLoansShr]; omega) (SymValCtx.extract?_eq_some_iff.mpr rfl) (SymValCtx.extract?_eq_some_iff.mpr hsub)
    | _ => dsimp only at heq; cases heq
  | tuple pre₁ C₁' post₁ ih =>
    intro C₂ v s₁ s₂ hcnt h1 h2
    have heq := (SymValCtx.extract?_eq_some_iff.mp h1).symm.trans (SymValCtx.extract?_eq_some_iff.mp h2)
    conv at heq => lhs; rw [SymValCtx.plug.eq_def]
    conv at heq => rhs; rw [SymValCtx.plug.eq_def]
    cases C₂ with
    | tuple pre₂ C₂' post₂ =>
      dsimp only at heq
      rw [SymValCtx.extract?_eq_some_iff.mp h1, SymValCtx.plug.eq_def] at hcnt
      dsimp only at hcnt; rw [shrLoansInVal, collectInVal_tuple] at hcnt
      change ((pre₁ ++ C₁'.plug (.loanShr ℓ s₁) :: post₁).flatMap shrLoansInVal).count ℓ ≤ 1 at hcnt
      obtain ⟨hc', hm⟩ := hlist_split_eq pre₁ pre₂ C₁' C₂' post₁ post₂ s₁ s₂ hcnt (SymVal.tuple.inj heq)
      exact ih C₂' _ s₁ s₂ hc' (SymValCtx.extract?_eq_some_iff.mpr rfl) (SymValCtx.extract?_eq_some_iff.mpr hm)
    | _ => dsimp only at heq; cases heq
  | variant _ _ _ pre₁ C₁' post₁ ih =>
    intro C₂ v s₁ s₂ hcnt h1 h2
    have heq := (SymValCtx.extract?_eq_some_iff.mp h1).symm.trans (SymValCtx.extract?_eq_some_iff.mp h2)
    conv at heq => lhs; rw [SymValCtx.plug.eq_def]
    conv at heq => rhs; rw [SymValCtx.plug.eq_def]
    cases C₂ with
    | variant _ _ _ pre₂ C₂' post₂ =>
      dsimp only at heq
      rw [SymValCtx.extract?_eq_some_iff.mp h1, SymValCtx.plug.eq_def] at hcnt
      dsimp only at hcnt; rw [shrLoansInVal, collectInVal_variant] at hcnt
      change ((pre₁ ++ C₁'.plug (.loanShr ℓ s₁) :: post₁).flatMap shrLoansInVal).count ℓ ≤ 1 at hcnt
      obtain ⟨hc', hm⟩ := hlist_split_eq pre₁ pre₂ C₁' C₂' post₁ post₂ s₁ s₂ hcnt (SymVal.variant.inj heq).2.2.2
      exact ih C₂' _ s₁ s₂ hc' (SymValCtx.extract?_eq_some_iff.mpr rfl) (SymValCtx.extract?_eq_some_iff.mpr hm)
    | _ => dsimp only at heq; cases heq
  | array _ pre₁ C₁' post₁ ih =>
    intro C₂ v s₁ s₂ hcnt h1 h2
    have heq := (SymValCtx.extract?_eq_some_iff.mp h1).symm.trans (SymValCtx.extract?_eq_some_iff.mp h2)
    conv at heq => lhs; rw [SymValCtx.plug.eq_def]
    conv at heq => rhs; rw [SymValCtx.plug.eq_def]
    cases C₂ with
    | array _ pre₂ C₂' post₂ =>
      dsimp only at heq
      rw [SymValCtx.extract?_eq_some_iff.mp h1, SymValCtx.plug.eq_def] at hcnt
      dsimp only at hcnt; rw [shrLoansInVal, collectInVal_array] at hcnt
      change ((pre₁ ++ C₁'.plug (.loanShr ℓ s₁) :: post₁).flatMap shrLoansInVal).count ℓ ≤ 1 at hcnt
      obtain ⟨hc', hm⟩ := hlist_split_eq pre₁ pre₂ C₁' C₂' post₁ post₂ s₁ s₂ hcnt (SymVal.array.inj heq).2
      exact ih C₂' _ s₁ s₂ hc' (SymValCtx.extract?_eq_some_iff.mpr rfl) (SymValCtx.extract?_eq_some_iff.mpr hm)
    | _ => dsimp only at heq; cases heq
  | slice _ pre₁ C₁' post₁ ih =>
    intro C₂ v s₁ s₂ hcnt h1 h2
    have heq := (SymValCtx.extract?_eq_some_iff.mp h1).symm.trans (SymValCtx.extract?_eq_some_iff.mp h2)
    conv at heq => lhs; rw [SymValCtx.plug.eq_def]
    conv at heq => rhs; rw [SymValCtx.plug.eq_def]
    cases C₂ with
    | slice _ pre₂ C₂' post₂ =>
      dsimp only at heq
      rw [SymValCtx.extract?_eq_some_iff.mp h1, SymValCtx.plug.eq_def] at hcnt
      dsimp only at hcnt; rw [shrLoansInVal, collectInVal_slice] at hcnt
      change ((pre₁ ++ C₁'.plug (.loanShr ℓ s₁) :: post₁).flatMap shrLoansInVal).count ℓ ≤ 1 at hcnt
      obtain ⟨hc', hm⟩ := hlist_split_eq pre₁ pre₂ C₁' C₂' post₁ post₂ s₁ s₂ hcnt (SymVal.slice.inj heq).2
      exact ih C₂' _ s₁ s₂ hc' (SymValCtx.extract?_eq_some_iff.mpr rfl) (SymValCtx.extract?_eq_some_iff.mpr hm)
    | _ => dsimp only at heq; cases heq

/-- Bundle of pure `findLoanShr?` & state-invariant preservation facts across `replaceWithVal?` + projection-only `stepE`. -/
theorem symExpand_replaceWithVal?_pure {ext : ExtSigEnv} {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs) (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs)
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hnl_o : v_old.hasLoans = false) (hnbsr_o : ∀ ℓ, v_old.containsBorrowShrRes ℓ = false) (hnbm_o : ∀ ℓ, v_old.containsBorrowMut ℓ = false)
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) (ht_noShr : t.insideLoanShr = false)
    (hw_nl : w.hasLoans = false) (hw_nbsr : ∀ ℓ, w.containsBorrowShrRes ℓ = false) (hw_nbm : ∀ ℓ, w.containsBorrowMut ℓ = false)
    (hupd : t.replaceWithVal? Ω w = some Ω₁) :
    let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    Ω'.staticLoans = Ω.staticLoans ∧
    (∀ ℓ, SymHoleHostedLoanShr Ω' ℓ ↔ SymHoleHostedLoanShr Ω ℓ) ∧
    (∀ ℓ, SymHoleHostedLoanMut Ω' ℓ ↔ SymHoleHostedLoanMut Ω ℓ) ∧
    (∀ ℓ, ExtMutInState ext Ω' ℓ → ExtMutInState ext Ω ℓ) ∧
    (∀ ℓ, AbsHostedLoanShr Ω' ℓ → AbsHostedLoanShr Ω ℓ) ∧
    (∀ ℓ ty, hasLoanMutAt Ω' ℓ ty → hasLoanMutAt Ω ℓ ty) ∧
    (∀ ℓ τ₂, loanMutEraseTyCompat Ω ℓ τ₂ = true → loanMutEraseTyCompat Ω' ℓ τ₂ = true) ∧
    (∀ ℓ, ℓ ∈ Ω'.allLoans → ℓ ∈ Ω.allLoans) ∧
    (∀ ℓ, SymStateContainsBorrowShr Ω' ℓ → SymStateContainsBorrowShr Ω ℓ) ∧
    (PartialStateWF krate Ω' → ∀ {ℓ : LLBC.Loan} {t_l : SymReadTarget} {snap : SymVal},
      t_l.isHoleTarget = true → t_l.read? Ω = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap)) := by
  intro Ω'
  have hstat : Ω'.staticLoans = Ω.staticLoans := SymLoanTarget.replaceWithVal?_staticLoans_eq (Ω := Ω) (Ω' := Ω₁) hupd
  have hno_l : ∀ (C_i : SymValCtx) (ℓ : LLBC.Loan) (s : SymVal), C_i.plug (.loanShr ℓ s) ≠ v_old := fun C_i _ _ h => by
    rcases hleaf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases C_i <;> simp [SymValCtx.plug] at h
  have hno_m : ∀ (C_i : SymValCtx) (ℓ : LLBC.Loan) (ty : SymTy), C_i.plug (.loanMut ℓ ty) ≠ v_old := fun C_i _ _ h => by
    rcases hleaf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases C_i <;> simp [SymValCtx.plug] at h
  have hplug_hasLoans : ∀ (C_i : SymValCtx) (u : SymVal), u.hasLoans = true → (C_i.plug u).hasLoans = true := fun C_i u hu => by
    induction C_i with
    | hole => exact hu
    | box _ ih | borrowMut _ _ ih => simpa [SymValCtx.plug, SymVal.hasLoans] using ih
    | loanShr _ _ => simp [SymValCtx.plug, SymVal.hasLoans]
    | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
      simp only [SymValCtx.plug, SymVal.hasLoans, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, by simp, ih⟩
  have hplug_shr_ne : ∀ ℓ snap (C_i : SymValCtx), C_i.insideLoanShr = false → C_i.plug w ≠ .loanShr ℓ snap := fun ℓ snap C_i hns he => by
    cases C_i with
    | hole => rw [SymValCtx.plug] at he; rw [he] at hw_nl; simp [SymVal.hasLoans] at hw_nl
    | loanShr _ _ => cases hns
    | _ => cases he
  have hplug_mut_ne : ∀ ℓ ty (C_i : SymValCtx), C_i.insideLoanShr = false → C_i.plug w ≠ .loanMut ℓ ty := fun ℓ ty C_i hns he => by
    cases C_i with
    | hole => rw [SymValCtx.plug] at he; rw [he] at hw_nl; simp [SymVal.hasLoans] at hw_nl
    | loanShr _ _ => cases hns
    | _ => cases he
  have hdis_shr : ∀ (C₁ C₂ : SymValCtx) ℓ snap, C₂.insideLoanShr = false → C₁.plug (.loanShr ℓ snap) = C₂.plug v_old → (updSymCtx w C₁ C₂).plug (.loanShr ℓ snap) = C₂.plug w :=
    fun C₁ C₂ ℓ snap => updSymCtx_disjoint_leaf_pres (fun C_i => hno_l C_i ℓ snap) (fun C_i hci he2 => by
      cases C_i with | hole => exact hno_l .hole ℓ snap he2.symm | _ => simp [SymValCtx.insideLoanShr, SymValCtx.plug] at hci he2) C₁ C₂
  have hdis_shr_b : ∀ (C₁ C₂ : SymValCtx) ℓ snap, C₂.insideLoanShr = false → C₁.plug (.loanShr ℓ snap) = C₂.plug w → (updSymCtx v_old C₁ C₂).plug (.loanShr ℓ snap) = C₂.plug v_old :=
    fun C₁ C₂ ℓ snap => updSymCtx_disjoint_leaf_pres
      (fun C_i h => by have hl := hplug_hasLoans C_i (.loanShr ℓ snap) (by simp [SymVal.hasLoans]); rw [h, hw_nl] at hl; cases hl)
      (hplug_shr_ne ℓ snap) C₁ C₂
  have hdis_mut : ∀ (C₁ C₂ : SymValCtx) ℓ ty, C₂.insideLoanShr = false → C₁.plug (.loanMut ℓ ty) = C₂.plug v_old → (updSymCtx w C₁ C₂).plug (.loanMut ℓ ty) = C₂.plug w :=
    fun C₁ C₂ ℓ ty => updSymCtx_disjoint_leaf_pres (fun C_i => hno_m C_i ℓ ty) (fun C_i hci he2 => by
      cases C_i with | hole => exact hno_m .hole ℓ ty he2.symm | _ => simp [SymValCtx.insideLoanShr, SymValCtx.plug] at hci he2) C₁ C₂
  have hdis_mut_b : ∀ (C₁ C₂ : SymValCtx) ℓ ty, C₂.insideLoanShr = false → C₁.plug (.loanMut ℓ ty) = C₂.plug w → (updSymCtx v_old C₁ C₂).plug (.loanMut ℓ ty) = C₂.plug v_old :=
    fun C₁ C₂ ℓ ty => updSymCtx_disjoint_leaf_pres
      (fun C_i h => by have hl := hplug_hasLoans C_i (.loanMut ℓ ty) (by simp [SymVal.hasLoans]); rw [h, hw_nl] at hl; cases hl)
      (hplug_mut_ne ℓ ty) C₁ C₂
  have hpl := val_plug_inv_props hnl_o hw_nl hnbsr_o hw_nbsr hnbm_o hw_nbm
  have hshr_rw : ∀ ℓ, SymHoleHostedLoanShr Ω' ℓ ↔ SymHoleHostedLoanShr Ω ℓ := fun ℓ =>
    ⟨fun ⟨h, snap, hr⟩ => (symHole_read?_disjoint_leaf_iff ht_noShr (fun C₁ C₂ => hdis_shr C₁ C₂ ℓ snap) (fun C₁ C₂ => hdis_shr_b C₁ C₂ ℓ snap) hread hupd).mp ⟨h, hr⟩ |>.imp fun h' hr' => ⟨snap, hr'⟩,
     fun ⟨h, snap, hr⟩ => (symHole_read?_disjoint_leaf_iff ht_noShr (fun C₁ C₂ => hdis_shr C₁ C₂ ℓ snap) (fun C₁ C₂ => hdis_shr_b C₁ C₂ ℓ snap) hread hupd).mpr ⟨h, hr⟩ |>.imp fun h' hr' => ⟨snap, hr'⟩⟩
  have hmut_rw : ∀ ℓ, SymHoleHostedLoanMut Ω' ℓ ↔ SymHoleHostedLoanMut Ω ℓ := fun ℓ =>
    ⟨fun ⟨h, ty, hr⟩ => (symHole_read?_disjoint_leaf_iff ht_noShr (fun C₁ C₂ => hdis_mut C₁ C₂ ℓ ty) (fun C₁ C₂ => hdis_mut_b C₁ C₂ ℓ ty) hread hupd).mp ⟨h, hr⟩ |>.imp fun h' hr' => ⟨ty, hr'⟩,
     fun ⟨h, ty, hr⟩ => (symHole_read?_disjoint_leaf_iff ht_noShr (fun C₁ C₂ => hdis_mut C₁ C₂ ℓ ty) (fun C₁ C₂ => hdis_mut_b C₁ C₂ ℓ ty) hread hupd).mpr ⟨h, hr⟩ |>.imp fun h' hr' => ⟨ty, hr'⟩⟩
  have habs_map_back : ∀ {A' : RegionAbs}, A' ∈ Ω'.abs → ∃ A₀ ∈ Ω.abs, A'.id = A₀.id ∧ A'.canEnd = A₀.canEnd ∧
      ∀ e' ∈ A'.entries, (e' ∈ A₀.entries) ∨ (∃ σ τ rs, e' = .projLoans σ τ rs) ∨
        (∃ aid idx ℓ C_in, t = .absHole aid idx (.borrowMut ℓ C_in) ∧ A₀.id = aid ∧ A₀.entries[idx]? = some (.borrowMut ℓ (C_in.plug v_old)) ∧ e' = .borrowMut ℓ (C_in.plug w)) := by
    intro A' hA'; obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
    have hstep_b : ∀ e' ∈ A₁.entries.flatMap (fun e => if pred e then rep e else [e]), e' ∈ A₁.entries ∨ ∃ σ τ rs, e' = .projLoans σ τ rs := fun e' he' => by
      obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he'; cases hp : pred e₀ with | false => simp [hp] at hm; exact Or.inl (hm ▸ he₀) | true => simp [hp] at hm; exact Or.inr (hrep e₀ hp e' hm)
    cases t with
    | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA₁; exact ⟨A₁, hA₁, rfl, rfl, fun e' he' => (hstep_b e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
    | absHole aid idx C =>
      obtain ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
      have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
      rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
      · refine ⟨A₀, List.mem_of_find?_eq_some hfa, rfl, rfl, fun e' he' => ?_⟩
        rcases hstep_b e' he' with h1 | h2
        · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
          rw [hset_eq] at h1; simp only [List.mem_append, List.mem_singleton] at h1; rcases h1 with (hl | rfl) | hr
          · exact Or.inl (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl))
          · exact Or.inr (Or.inr ⟨aid, idx, ℓ, C_in, rfl, (findAbs?_id hfa).symm, he₀, rfl⟩)
          · exact Or.inl (hA_eq ▸ List.mem_append_right _ hr)
        · exact Or.inr (Or.inl h2)
      · exact ⟨A₁, hpΩ.symm.subset (.tail _ hrem), rfl, rfl, fun e' he' => (hstep_b e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
  have hslot_map : (∀ x v', Ω'.getLocal? x = some (.live v') → ∃ v, Ω.getLocal? x = some (.live v) ∧ (v' = v ∨ ∃ C : SymValCtx, v' = C.plug w ∧ v = C.plug v_old)) ∧
      (∀ x v, Ω.getLocal? x = some (.live v) → ∃ v', Ω'.getLocal? x = some (.live v') ∧ (v' = v ∨ ∃ C : SymValCtx, v' = C.plug w ∧ v = C.plug v_old)) ∧
      (∀ u v', Ω'.getAnon? u = some v' → ∃ v, Ω.getAnon? u = some v ∧ (v' = v ∨ ∃ C : SymValCtx, v' = C.plug w ∧ v = C.plug v_old)) ∧
      (∀ u v, Ω.getAnon? u = some v → ∃ v', Ω'.getAnon? u = some v' ∧ (v' = v ∨ ∃ C : SymValCtx, v' = C.plug w ∧ v = C.plug v_old)) := by
    cases t with
    | absHole aid idx C =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
      exact ⟨fun _ v' h => ⟨v', h, Or.inl rfl⟩, fun _ v h => ⟨v, h, Or.inl rfl⟩, fun _ v' h => ⟨v', h, Or.inl rfl⟩, fun _ v h => ⟨v, h, Or.inl rfl⟩⟩
    | symHole h_u =>
      rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · refine ⟨fun x v' h => ?_, fun x v h => ?_, fun _ v' h => ⟨v', h, Or.inl rfl⟩, fun _ v h => ⟨v, h, Or.inl rfl⟩⟩
        · by_cases hxy : x = x₂
          · subst hxy; change (Ω.setLocal x (.live (C₂.plug w))).getLocal? x = some (.live v') at h
            rw [SymState.getLocal?_setLocal_self] at h; injection h with h1; injection h1 with h2; exact ⟨v₀, hx, Or.inr ⟨C₂, h2.symm, hrt.symm⟩⟩
          · exact ⟨v', by change (Ω.setLocal x₂ (.live (C₂.plug w))).getLocal? x = some (.live v') at h; simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using h, Or.inl rfl⟩
        · by_cases hxy : x = x₂
          · subst hxy; rw [hx] at h; cases h
            exact ⟨C₂.plug w, by change (Ω.setLocal x (.live (C₂.plug w))).getLocal? x = some (.live (C₂.plug w)); rw [SymState.getLocal?_setLocal_self], Or.inr ⟨C₂, rfl, hrt.symm⟩⟩
          · exact ⟨v, by change (Ω.setLocal x₂ (.live (C₂.plug w))).getLocal? x = some (.live v); simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using h, Or.inl rfl⟩
      · refine ⟨fun _ v' h => ⟨v', h, Or.inl rfl⟩, fun _ v h => ⟨v, h, Or.inl rfl⟩, fun u v' h => ?_, fun u v h => ?_⟩
        · by_cases huv : u = u₂
          · subst huv; change (Ω.setAnon u (C₂.plug w)).getAnon? u = some v' at h
            rw [SymState.getAnon?_setAnon_self] at h; injection h with h1; exact ⟨v₀, hu, Or.inr ⟨C₂, h1.symm, hrt.symm⟩⟩
          · exact ⟨v', by change (Ω.setAnon u₂ (C₂.plug w)).getAnon? u = some v' at h; simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using h, Or.inl rfl⟩
        · by_cases huv : u = u₂
          · subst huv; rw [hu] at h; cases h
            exact ⟨C₂.plug w, by change (Ω.setAnon u (C₂.plug w)).getAnon? u = some (C₂.plug w); rw [SymState.getAnon?_setAnon_self], Or.inr ⟨C₂, rfl, hrt.symm⟩⟩
          · exact ⟨v, by change (Ω.setAnon u₂ (C₂.plug w)).getAnon? u = some v; simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using h, Or.inl rfl⟩
  have hhas_mut : ∀ ℓ ty, hasLoanMutAt Ω' ℓ ty → hasLoanMutAt Ω ℓ ty := fun ℓ ty hm => by
    rcases hm with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A', hA', e', he', hsub⟩
    · obtain ⟨v, hx, hrel⟩ := hslot_map.1 x v' hx'; exact Or.inl ⟨x, v, hx, hrel.elim (fun h => h ▸ hm) fun ⟨C, h1, h2⟩ => h2 ▸ ((hpl C).2.2.2.2.1 ℓ ty).mp (h1 ▸ hm)⟩
    · obtain ⟨v, hu, hrel⟩ := hslot_map.2.2.1 u v' hu'; exact Or.inr (Or.inl ⟨u, v, hu, hrel.elim (fun h => h ▸ hm) fun ⟨C, h1, h2⟩ => h2 ▸ ((hpl C).2.2.2.2.1 ℓ ty).mp (h1 ▸ hm)⟩)
    · obtain ⟨A₀, hA₀, _, _, heb⟩ := habs_map_back hA'; rcases heb e' he' with h0 | ⟨_, _, _, rfl⟩ | ⟨_, _, ℓ_b, C_in, _, _, hm0, rfl⟩
      · exact Or.inr (Or.inr ⟨A₀, hA₀, e', h0, hsub⟩)
      · rcases hsub with h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
      · rcases hsub with h | ⟨_, _, h, hm1⟩ | ⟨_, _, h, _⟩
        · cases h
        · injection h with h1 h2; subst h1; subst h2
          exact Or.inr (Or.inr ⟨A₀, hA₀, _, List.mem_of_getElem? hm0, Or.inr (Or.inl ⟨ℓ_b, C_in.plug v_old, rfl, ((hpl C_in).2.2.2.2.1 ℓ ty).mp hm1⟩)⟩)
        · cases h
  refine ⟨hstat, hshr_rw, hmut_rw, ?_, ?_, hhas_mut, ?_, ?_, ?_, ?_⟩
  · rintro ℓ ⟨h1, ⟨x, v', hx', hcb⟩ | ⟨u, v', hu', hcb⟩ | ⟨A', hA', hcb⟩⟩
    · obtain ⟨v, hx, hrel⟩ := hslot_map.1 x v' hx'
      exact ⟨h1, Or.inl ⟨x, v, hx, hrel.elim (fun h => h ▸ hcb) fun ⟨C, hvw, hvo⟩ => hvo ▸ (hpl C).2.2.2.1 ℓ ▸ (hvw ▸ hcb)⟩⟩
    · obtain ⟨v, hu, hrel⟩ := hslot_map.2.2.1 u v' hu'
      exact ⟨h1, Or.inr (Or.inl ⟨u, v, hu, hrel.elim (fun h => h ▸ hcb) fun ⟨C, hvw, hvo⟩ => hvo ▸ (hpl C).2.2.2.1 ℓ ▸ (hvw ▸ hcb)⟩)⟩
    · obtain ⟨A₀, hA₀, _, _, heb⟩ := habs_map_back hA'; obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp hcb
      refine ⟨h1, Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ?_⟩)⟩
      rcases heb e' he' with h0 | ⟨_, _, _, rfl⟩ | ⟨_, _, ℓ_b, C_in, _, _, hm0, rfl⟩
      · exact ⟨e', h0, hc'⟩
      · simp [AbsProjEntry.containsBorrowMut] at hc'
      · exact ⟨.borrowMut ℓ_b (C_in.plug v_old), List.mem_of_getElem? hm0, by simpa [AbsProjEntry.containsBorrowMut, (hpl C_in).2.2.2.1 ℓ] using hc'⟩
  · rintro ℓ ⟨A', hA', sn, he'⟩
    obtain ⟨A₀, hA₀, _, _, heb⟩ := habs_map_back hA'
    rcases heb (.loanShr ℓ sn) he' with h0 | ⟨_, _, _, hno⟩ | ⟨_, _, _, _, _, _, _, hno⟩ <;> try cases hno
    exact ⟨A₀, hA₀, sn, h0⟩
  · intro ℓ τ₂ hc; simp only [loanMutEraseTyCompat, Bool.and_eq_true, List.all_eq_true] at hc ⊢; refine ⟨⟨fun ⟨x, s⟩ hm => ?_, fun ⟨u, v'⟩ hm => ?_⟩, fun A' hA' e' he' => ?_⟩
    · cases s with | dead _ => rfl | live v' =>
      obtain ⟨v, hx, hrel⟩ := hslot_map.1 x v' ((Ω'.getLocal?_eq_some_iff_mem_toList x (.live v')).mpr hm)
      have h0 := hc.1.1 (x, .live v) ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
      exact hrel.elim (fun h => h ▸ h0) fun ⟨C, hvw, hvo⟩ => by dsimp only at h0 ⊢; rw [hvw, (hpl C).2.2.2.2.2.1 ℓ τ₂, ← hvo]; exact h0
    · obtain ⟨v, hu, hrel⟩ := hslot_map.2.2.1 u v' ((Ω'.getAnon?_eq_some_iff_mem_toList u v').mpr hm)
      have h0 := hc.1.2 (u, v) ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
      exact hrel.elim (fun h => h ▸ h0) fun ⟨C, hvw, hvo⟩ => by dsimp only at h0 ⊢; rw [hvw, (hpl C).2.2.2.2.2.1 ℓ τ₂, ← hvo]; exact h0
    · obtain ⟨A₀, hA₀, _, _, heb⟩ := habs_map_back hA'; rcases heb e' he' with h0 | ⟨_, _, _, rfl⟩ | ⟨_, _, ℓ_b, C_in, _, _, hm0, rfl⟩
      · exact hc.2 A₀ hA₀ e' h0
      · rfl
      · have h0 := hc.2 A₀ hA₀ (.borrowMut ℓ_b (C_in.plug v_old)) (List.mem_of_getElem? hm0)
        simpa [(hpl C_in).2.2.2.2.2.1 ℓ τ₂] using h0
  · intro ℓ hℓ; rw [mem_allLoans_iff_containsLoan] at hℓ ⊢; rcases hℓ with ⟨x, v', hx', hv⟩ | ⟨u, v', hu', hv⟩ | hst | ⟨A', hA', ha⟩
    · obtain ⟨v, hx, hrel⟩ := hslot_map.1 x v' hx'; exact Or.inl ⟨x, v, hx, hrel.elim (fun h => h ▸ hv) fun ⟨C, hvw, hvo⟩ => hvo ▸ ((hpl C).1 ℓ) ▸ (hvw ▸ hv)⟩
    · obtain ⟨v, hu, hrel⟩ := hslot_map.2.2.1 u v' hu'; exact Or.inr (Or.inl ⟨u, v, hu, hrel.elim (fun h => h ▸ hv) fun ⟨C, hvw, hvo⟩ => hvo ▸ ((hpl C).1 ℓ) ▸ (hvw ▸ hv)⟩)
    · exact Or.inr (Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hstat] using hst)))
    · obtain ⟨A₀, hA₀, _, _, heb⟩ := habs_map_back hA'; obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp ha
      refine Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ?_⟩)); rcases heb e' he' with h0 | ⟨_, _, _, rfl⟩ | ⟨_, _, ℓ_b, C_in, _, _, hm0, rfl⟩
      · exact ⟨e', h0, hc'⟩
      · simp [AbsProjEntry.containsLoan] at hc'
      · exact ⟨.borrowMut ℓ_b (C_in.plug v_old), List.mem_of_getElem? hm0, by simpa [AbsProjEntry.containsLoan, (hpl C_in).1 ℓ] using hc'⟩
  · intro ℓ h; rcases h with ⟨x, v', hx', hs⟩ | ⟨u, v', hu', hs⟩ | ⟨A', hA', e', he', hs⟩
    · obtain ⟨v, hx, hrel⟩ := hslot_map.1 x v' hx'; exact Or.inl ⟨x, v, hx, hrel.elim (fun h => h ▸ hs) fun ⟨C, hvw, hvo⟩ => hvo ▸ ((hpl C).2.2.2.2.2.2.1 ℓ).mp (hvw ▸ hs)⟩
    · obtain ⟨v, hu, hrel⟩ := hslot_map.2.2.1 u v' hu'; exact Or.inr (Or.inl ⟨u, v, hu, hrel.elim (fun h => h ▸ hs) fun ⟨C, hvw, hvo⟩ => hvo ▸ ((hpl C).2.2.2.2.2.2.1 ℓ).mp (hvw ▸ hs)⟩)
    · obtain ⟨A₀, hA₀, _, _, heb⟩ := habs_map_back hA'; rcases heb e' he' with h0 | ⟨_, _, _, rfl⟩ | ⟨_, _, ℓ_b, C_in, _, _, hm0, rfl⟩
      · exact Or.inr (Or.inr ⟨A₀, hA₀, e', h0, hs⟩)
      · cases hs
      · exact Or.inr (Or.inr ⟨A₀, hA₀, _, List.mem_of_getElem? hm0, ((hpl C_in).2.2.2.2.2.2.1 ℓ).mp hs⟩)
  · intro hwf' ℓ t_l snap ht_l hr_l
    have hhas : (∃ (x : LocalId) (v : SymVal) (C : SymValCtx), Ω'.getLocal? x = some (.live v) ∧ C.extract? v = some (.loanShr ℓ snap)) ∨
        (∃ (u : LLBC.Unnamed) (v : SymVal) (C : SymValCtx), Ω'.getAnon? u = some v ∧ C.extract? v = some (.loanShr ℓ snap)) ∨
        (∃ B ∈ Ω'.abs, Ω'.findAbs? B.id = some B ∧ ∃ e ∈ B.entries, ∃ (v : SymVal) (C : SymValCtx), e.val? = some v ∧ C.extract? v = some (.loanShr ℓ snap)) := by
      cases t_l with
      | staticLoan _ _ _ | global _ _ => cases ht_l
      | symHole h_l =>
        change h_l.read? Ω = some (.loanShr ℓ snap) at hr_l
        obtain ⟨h', hr'⟩ := (symHole_read?_disjoint_leaf_iff ht_noShr (fun C₁ C₂ => hdis_shr C₁ C₂ ℓ snap) (fun C₁ C₂ => hdis_shr_b C₁ C₂ ℓ snap) hread hupd).mpr ⟨h_l, hr_l⟩
        cases h' with
        | localHole x C' =>
          simp only [SymHole.read?] at hr'; cases hx : Ω₁.getLocal? x with
          | none => simp [hx] at hr'
          | some sl =>
            rw [hx] at hr'; cases sl with
            | dead _ => simp at hr'
            | live v => exact Or.inl ⟨x, v, C', hx, hr'⟩
        | anonHole u C' =>
          simp only [SymHole.read?] at hr'; cases hu : Ω₁.getAnon? u with
          | none => simp [hu] at hr'
          | some v => rw [hu] at hr'; exact Or.inr (Or.inl ⟨u, v, C', hu, hr'⟩)
      | absHole aid₀ idx₀ C₀ =>
        simp only [SymReadTarget.read?] at hr_l; cases hfa₀ : Ω.findAbs? aid₀ with | none => simp [hfa₀] at hr_l | some A₀ =>
          rw [hfa₀] at hr_l; dsimp only at hr_l; cases he₀ : A₀.entries[idx₀]? with | none => simp [he₀] at hr_l | some e₀ =>
            rw [he₀, Option.bind_eq_some_iff] at hr_l; rcases hr_l with ⟨v₀, hv₀, hex₀⟩
            have hA₀_mem := List.mem_of_find?_eq_some hfa₀; have he₀_mem := List.mem_of_getElem? he₀
            have hstep_b : ∀ {B : RegionAbs} {e : AbsProjEntry} {v : SymVal} {C : SymValCtx}, B ∈ Ω'.abs → e ∈ B.entries → e.val? = some v → C.extract? v = some (.loanShr ℓ snap) →
                (∃ (x : LocalId) (v : SymVal) (C : SymValCtx), Ω'.getLocal? x = some (.live v) ∧ C.extract? v = some (.loanShr ℓ snap)) ∨
                (∃ (u : LLBC.Unnamed) (v : SymVal) (C : SymValCtx), Ω'.getAnon? u = some v ∧ C.extract? v = some (.loanShr ℓ snap)) ∨
                (∃ B ∈ Ω'.abs, Ω'.findAbs? B.id = some B ∧ ∃ e ∈ B.entries, ∃ (v : SymVal) (C : SymValCtx), e.val? = some v ∧ C.extract? v = some (.loanShr ℓ snap)) :=
              fun {B e v C} hB he hv hcx => Or.inr (Or.inr ⟨B, hB, abs_find_of_mem_nodup hwf'.allUniqueAbs hB, e, he, v, C, hv, hcx⟩)
            have hflat_keep : ∀ {es : List AbsProjEntry} {e : AbsProjEntry}, e ∈ es → e.val?.isSome = true → e ∈ es.flatMap fun x => if pred x then rep x else [x] := fun {es e} he hvs =>
              List.mem_flatMap.mpr ⟨e, he, by cases hp : pred e with | true => obtain ⟨_, _, _, rfl⟩ := hpred e hp; simp [AbsProjEntry.val?] at hvs | false => simp⟩
            cases t with
            | symHole _ =>
              let B : RegionAbs := { A₀ with entries := A₀.entries.flatMap fun e => if pred e then rep e else [e] }
              have hB : B ∈ Ω'.abs := List.mem_map.mpr ⟨A₀, by rw [SymHole.write?_abs_eq hupd]; exact hA₀_mem, rfl⟩
              exact hstep_b hB (hflat_keep he₀_mem (by simp [hv₀])) hv₀ hex₀
            | absHole aid idx C_t =>
              obtain ⟨A_t, ℓ_b, C_in, hfa_t, rfl, he_t, hΩ₁_eq⟩ := absHole_replace_cases hread (hnonHole aid idx C_t rfl) ht_noShr hleaf hupd
              have hp := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa_t (huniq aid rfl)
              by_cases hid : aid₀ = aid
              · subst hid; rw [hfa_t] at hfa₀; injection hfa₀ with hA_eq; subst hA_eq
                let A₁ : RegionAbs := { A_t with entries := A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w)) }
                have hA₁ : A₁ ∈ Ω₁.abs := by rw [hΩ₁_eq]; exact hp.symm.subset (.head _)
                let B : RegionAbs := { A₁ with entries := A₁.entries.flatMap fun e => if pred e then rep e else [e] }
                have hB : B ∈ Ω'.abs := List.mem_map.mpr ⟨A₁, hA₁, rfl⟩
                by_cases hix : idx₀ = idx
                · subst hix; rw [he_t] at he₀; injection he₀ with hE_eq; subst hE_eq; simp only [AbsProjEntry.val?, Option.some.injEq] at hv₀; subst hv₀
                  cases C₀ with
                  | hole => simp [SymValCtx.extract?] at hex₀
                  | borrowMut ℓ_c C₀' =>
                    simp only [SymValCtx.extract?] at hex₀
                    by_cases hℓc : ℓ_c = ℓ_b
                    · subst hℓc; simp only [beq_self_eq_true, ↓reduceIte] at hex₀
                      exact hstep_b (C := .borrowMut ℓ_c (updSymCtx w C₀' C_in)) hB (hflat_keep (List.mem_of_getElem? (by simp only [A₁]; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp he_t).1])) rfl) rfl
                        (by rw [SymValCtx.extract?_eq_some_iff]; conv => rhs; rw [SymValCtx.plug.eq_def]
                            exact congrArg (SymVal.borrowMut ℓ_c) (hdis_shr C₀' C_in ℓ snap ht_noShr (SymValCtx.extract?_eq_some_iff.mp hex₀).symm).symm)
                    · simp [hℓc] at hex₀
                  | _ => simp [SymValCtx.extract?] at hex₀
                · exact hstep_b hB (hflat_keep (List.mem_of_getElem? (by simp only [A₁]; rw [List.getElem?_set_ne (Ne.symm hix)]; exact he₀)) (by simp [hv₀])) hv₀ hex₀
              · have hne : A₀.id ≠ aid := fun h => hid ((findAbs?_id hfa₀).trans h)
                have hp0 := cntPerm_cons_removeAbs_of_findAbs? hfa_t (huniq aid rfl)
                have hm0 := hp0.subset hA₀_mem; rw [List.mem_cons] at hm0
                have hr0 := hm0.resolve_left fun h => hne (h ▸ (findAbs?_id hfa_t).symm)
                have hA₀' : A₀ ∈ Ω₁.abs := by rw [hΩ₁_eq]; exact hp.symm.subset (.tail _ hr0)
                let B : RegionAbs := { A₀ with entries := A₀.entries.flatMap fun e => if pred e then rep e else [e] }
                have hB : B ∈ Ω'.abs := List.mem_map.mpr ⟨A₀, hA₀', rfl⟩
                exact hstep_b hB (hflat_keep he₀_mem (by simp [hv₀])) hv₀ hex₀
    have hcl_plug : ∀ (C : SymValCtx), (C.plug (.loanShr ℓ snap)).containsLoanShr ℓ = true := fun C => by
      induction C with
      | hole => simp [SymValCtx.plug, SymVal.containsLoanShr]
      | box _ ih | borrowMut _ _ ih => simpa [SymValCtx.plug, SymVal.containsLoanShr] using ih
      | loanShr _ _ ih => simp [SymValCtx.plug, SymVal.containsLoanShr, ih]
      | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
        simp only [SymValCtx.plug, SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, by simp, ih⟩
    have hf_some : ∃ t', findLoanShr? Ω' ℓ = some t' := by
      by_cases hfl : findLoanShr? Ω' ℓ = none
      · exfalso; unfold findLoanShr? at hfl
        split at hfl; · cases hfl
        rename_i hn1; split at hfl; · cases hfl
        rename_i hn2; split at hfl; · cases hfl
        rename_i hn3
        rcases hhas with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, hB, hfb, e, he, v, C, hv, hex⟩
        · have hf := List.findSome?_eq_none_iff.mp hn1 (x, .live v) ((Ω'.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
          dsimp only at hf; rw [hx] at hf; have hs := findLoanShrInVal?_isSome_of_extract ℓ snap C v hex; obtain ⟨_, hC⟩ := Option.isSome_iff_exists.mp hs; simp [hC] at hf
        · have hf := List.findSome?_eq_none_iff.mp hn2 (u, v) ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)
          dsimp only at hf; rw [hu] at hf; have hs := findLoanShrInVal?_isSome_of_extract ℓ snap C v hex; obtain ⟨_, hC⟩ := Option.isSome_iff_exists.mp hs; simp [hC] at hf
        · have hf := List.findSome?_eq_none_iff.mp hn3 B hB; dsimp only at hf; rw [hfb] at hf; simp only [Option.map_eq_none_iff] at hf
          have hs := findLoanShrInVal?_isSome_of_extract ℓ snap C v hex; generalize B.entries = es at he hf
          revert hf; generalize (0 : Nat) = idx₀; intro hf; induction es generalizing idx₀ with | nil => cases he | cons e' rest ih =>
            conv at hf => lhs; whnf
            rcases List.mem_cons.mp he with rfl | htl
            · obtain ⟨_, hC⟩ := Option.isSome_iff_exists.mp hs; simp [hv, hC] at hf
            · cases hv' : e'.val? with
              | none => simp [hv'] at hf; exact ih htl (idx₀ + 1) hf
              | some v'' => simp [hv'] at hf; cases hc : findLoanShrInVal? ℓ v'' <;> simp [hc] at hf; exact ih htl (idx₀ + 1) hf
      · exact Option.ne_none_iff_exists'.mp hfl
    obtain ⟨t', ht'⟩ := hf_some
    have huniq_le := (nodup_iff_count_le_one Ω'.allLoanDefs).mp hwf'.uniqueLoanDefs ℓ; rw [SymState.count_allLoanDefs_eq Ω' ℓ] at huniq_le
    have hle_pos : 1 ≤ (Ω'.locals.toList.flatMap (fun p => p.2.shrLoans)).count ℓ + (Ω'.anons.toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ + (Ω'.abs.flatMap shrLoansInAbs).count ℓ := by
      rcases hhas with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, hB, _, e, he, v, C, hv, hex⟩
      · have h1 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (by rw [SymValCtx.extract?_eq_some_iff.mp hex]; exact hcl_plug C))
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) ((Ω'.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
        have h2' : (shrLoansInVal v).count ℓ ≤ (Ω'.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum := h2
        have h3 : (Ω'.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ = (Ω'.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum := by simp [count_flatMap_eq_sum]
        omega
      · have h1 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (by rw [SymValCtx.extract?_eq_some_iff.mp hex]; exact hcl_plug C))
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)
        have h2' : (shrLoansInVal v).count ℓ ≤ (Ω'.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum := h2
        have h3 : (Ω'.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ = (Ω'.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum := by simp [count_flatMap_eq_sum]
        omega
      · have h1 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (by rw [SymValCtx.extract?_eq_some_iff.mp hex]; exact hcl_plug C))
        have h2 : (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := by
          cases e with
          | borrowMut _ _ => simp [AbsProjEntry.val?] at hv; subst hv; simp [shrLoansInAbsEntry]
          | loanShr _ _ => simp [AbsProjEntry.val?] at hv; subst hv; simp [shrLoansInAbsEntry, List.count_cons]
          | _ => simp [AbsProjEntry.val?] at hv
        have h3 := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he
        have h4 := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB
        have h5 : (shrLoansInAbs B).count ℓ = (B.entries.map fun e₀ => (shrLoansInAbsEntry e₀).count ℓ).sum := by rw [shrLoansInAbs, count_flatMap_eq_sum]
        have h6 : (Ω'.abs.flatMap shrLoansInAbs).count ℓ = (Ω'.abs.map fun B₀ => (shrLoansInAbs B₀).count ℓ).sum := by simp [count_flatMap_eq_sum]
        omega
    rcases findLoanShr?_sound ht' with ⟨ht'_hole, snap', hr'⟩ | ⟨staticTy, hst', _⟩
    · refine ⟨t', ht', ht'_hole, ?_⟩
      suffices hsn : snap' = snap from hsn ▸ hr'
      have hroot : ∀ (t₀ : SymReadTarget) (s₀ : SymVal), t₀.isHoleTarget = true → t₀.read? Ω' = some (.loanShr ℓ s₀) →
          ∃ tag : LocalId ⊕ LLBC.Unnamed ⊕ AbsProjEntry, ∃ (v : SymVal) (C : SymValCtx),
            (match tag with
             | .inl x => Ω'.getLocal? x = some (.live v)
             | .inr (.inl u) => Ω'.getAnon? u = some v
             | .inr (.inr e) => ∃ B ∈ Ω'.abs, e ∈ B.entries ∧ e.val? = some v) ∧
            C.extract? v = some (.loanShr ℓ s₀) := fun t₀ s₀ ht₀ hr₀ => by
        cases t₀ with
        | staticLoan _ _ _ | global _ _ => cases ht₀
        | symHole h₀ =>
          cases h₀ with
          | localHole x C =>
            simp [SymReadTarget.read?, SymHole.read?] at hr₀; cases hx : Ω'.getLocal? x <;> simp [hx] at hr₀
            rename_i sl; cases sl with | dead _ => simp at hr₀ | live _ => exact ⟨.inl x, _, C, hx, hr₀⟩
          | anonHole u C =>
            simp [SymReadTarget.read?, SymHole.read?] at hr₀; cases hu : Ω'.getAnon? u <;> simp [hu] at hr₀
            exact ⟨.inr (.inl u), _, C, hu, hr₀⟩
        | absHole aid idx C =>
          simp [SymReadTarget.read?] at hr₀; cases hf : Ω'.findAbs? aid <;> simp [hf] at hr₀; rename_i B
          cases he : B.entries[idx]? <;> simp [he] at hr₀
          rcases Option.bind_eq_some_iff.mp hr₀ with ⟨v, hv, hex⟩
          exact ⟨.inr (.inr _), v, C, ⟨B, List.mem_of_find?_eq_some hf, List.mem_of_getElem? he, hv⟩, hex⟩
      obtain ⟨tag₁, v₁, C₁, hm₁, hex₁⟩ := hroot t' snap' ht'_hole hr'
      have ⟨tag₂, v₂, C₂, hm₂, hex₂⟩ : ∃ tag : LocalId ⊕ LLBC.Unnamed ⊕ AbsProjEntry, ∃ (v : SymVal) (C : SymValCtx),
          (match tag with
           | .inl x => Ω'.getLocal? x = some (.live v)
           | .inr (.inl u) => Ω'.getAnon? u = some v
           | .inr (.inr e) => ∃ B ∈ Ω'.abs, e ∈ B.entries ∧ e.val? = some v) ∧
          C.extract? v = some (.loanShr ℓ snap) := by
        rcases hhas with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, hB, _, e, he, v, C, hv, hex⟩
        · exact ⟨.inl x, v, C, hx, hex⟩
        · exact ⟨.inr (.inl u), v, C, hu, hex⟩
        · exact ⟨.inr (.inr e), v, C, ⟨B, hB, he, hv⟩, hex⟩
      have hcl_plug' : ∀ (C : SymValCtx) (s₀ : SymVal), (C.plug (.loanShr ℓ s₀)).containsLoanShr ℓ = true := fun C s₀ => by
        induction C with
        | hole => simp [SymValCtx.plug, SymVal.containsLoanShr]
        | box _ ih | borrowMut _ _ ih => simpa [SymValCtx.plug, SymVal.containsLoanShr] using ih
        | loanShr _ _ ih => simp [SymValCtx.plug, SymVal.containsLoanShr, ih]
        | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
          simp only [SymValCtx.plug, SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨_, by simp, ih⟩
      have hc1 : 1 ≤ (shrLoansInVal v₁).count ℓ := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v₁).mpr (by rw [SymValCtx.extract?_eq_some_iff.mp hex₁]; exact hcl_plug' C₁ snap'))
      have hc2 : 1 ≤ (shrLoansInVal v₂).count ℓ := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v₂).mpr (by rw [SymValCtx.extract?_eq_some_iff.mp hex₂]; exact hcl_plug' C₂ snap))
      have hma : ∀ {e v}, e.val? = some v → (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := fun {e v} hv => by
        cases e with
        | borrowMut _ _ => simp [AbsProjEntry.val?] at hv; subst hv; simp [shrLoansInAbsEntry]
        | loanShr _ _ => simp [AbsProjEntry.val?] at hv; subst hv; simp [shrLoansInAbsEntry, List.count_cons]
        | _ => simp [AbsProjEntry.val?] at hv
      have hc_loc := (count_flatMap_eq_sum (Ω'.locals.toList) (fun p => p.2.shrLoans) ℓ)
      have hc_an := (count_flatMap_eq_sum (Ω'.anons.toList) (fun p => shrLoansInVal p.2) ℓ)
      have hc_abs := (count_flatMap_eq_sum Ω'.abs shrLoansInAbs ℓ)
      have hle_loc : ∀ {x v}, Ω'.getLocal? x = some (.live v) →
          (shrLoansInVal v).count ℓ ≤ (Ω'.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ := fun {x v} hx => by
        have h := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) ((Ω'.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
        have h' : (shrLoansInVal v).count ℓ ≤ (Ω'.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum := h
        rw [hc_loc]; exact h'
      have h2_loc : ∀ {x₁ x₂ v₁ v₂}, x₁ ≠ x₂ → Ω'.getLocal? x₁ = some (.live v₁) → Ω'.getLocal? x₂ = some (.live v₂) →
          (shrLoansInVal v₁).count ℓ + (shrLoansInVal v₂).count ℓ ≤ (Ω'.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ := fun {x₁ x₂ v₁ v₂} hne hx1 hx2 => by
        have h := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ)
          ((Ω'.getLocal?_eq_some_iff_mem_toList x₁ (.live v₁)).mp hx1)
          ((Ω'.getLocal?_eq_some_iff_mem_toList x₂ (.live v₂)).mp hx2) (by intro he; cases he; exact hne rfl)
        have h' : (shrLoansInVal v₁).count ℓ + (shrLoansInVal v₂).count ℓ ≤ (Ω'.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum := h
        rw [hc_loc]; exact h'
      have hle_an : ∀ {u v}, Ω'.getAnon? u = some v →
          (shrLoansInVal v).count ℓ ≤ (Ω'.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ := fun {u v} hu => by
        have h := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)
        have h' : (shrLoansInVal v).count ℓ ≤ (Ω'.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum := h
        rw [hc_an]; exact h'
      have h2_an : ∀ {u₁ u₂ v₁ v₂}, u₁ ≠ u₂ → Ω'.getAnon? u₁ = some v₁ → Ω'.getAnon? u₂ = some v₂ →
          (shrLoansInVal v₁).count ℓ + (shrLoansInVal v₂).count ℓ ≤ (Ω'.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ := fun {u₁ u₂ v₁ v₂} hne hu1 hu2 => by
        have h := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ)
          ((Ω'.getAnon?_eq_some_iff_mem_toList u₁ v₁).mp hu1)
          ((Ω'.getAnon?_eq_some_iff_mem_toList u₂ v₂).mp hu2) (by intro he; cases he; exact hne rfl)
        have h' : (shrLoansInVal v₁).count ℓ + (shrLoansInVal v₂).count ℓ ≤ (Ω'.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum := h
        rw [hc_an]; exact h'
      have hle_abs : ∀ {B e v}, B ∈ Ω'.abs → e ∈ B.entries → e.val? = some v →
          (shrLoansInVal v).count ℓ ≤ (Ω'.abs.flatMap shrLoansInAbs).count ℓ := fun {B e v} hB he hv => by
        have := hma hv
        have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB
        have hcB := count_flatMap_eq_sum B.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcB
        rw [hc_abs]; omega
      rcases tag₁ with x₁ | u₁ | e₁ <;> rcases tag₂ with x₂ | u₂ | e₂
      · by_cases h : x₁ = x₂
        · subst h; dsimp at hm₁ hm₂; rw [hm₁] at hm₂; cases hm₂
          have hle := hle_loc hm₁
          exact shrLoansInVal_unique_snap C₁ C₂ v₁ snap' snap (by omega) hex₁ hex₂
        · have h2 := h2_loc h hm₁ hm₂; omega
      · have h1 := hle_loc hm₁; have h2 := hle_an hm₂; omega
      · rcases hm₂ with ⟨B₂, hB₂, he₂, hv₂⟩; have h1 := hle_loc hm₁; have h2 := hle_abs hB₂ he₂ hv₂; omega
      · have h1 := hle_an hm₁; have h2 := hle_loc hm₂; omega
      · by_cases h : u₁ = u₂
        · subst h; dsimp at hm₁ hm₂; rw [hm₁] at hm₂; cases hm₂
          have hle := hle_an hm₁
          exact shrLoansInVal_unique_snap C₁ C₂ v₁ snap' snap (by omega) hex₁ hex₂
        · have h2 := h2_an h hm₁ hm₂; omega
      · rcases hm₂ with ⟨B₂, hB₂, he₂, hv₂⟩; have h1 := hle_an hm₁; have h2 := hle_abs hB₂ he₂ hv₂; omega
      · rcases hm₁ with ⟨B₁, hB₁, he₁, hv₁⟩; have h1 := hle_abs hB₁ he₁ hv₁; have h2 := hle_loc hm₂; omega
      · rcases hm₁ with ⟨B₁, hB₁, he₁, hv₁⟩; have h1 := hle_abs hB₁ he₁ hv₁; have h2 := hle_an hm₂; omega
      · rcases hm₁ with ⟨B₁, hB₁, he₁, hv₁⟩; rcases hm₂ with ⟨B₂, hB₂, he₂, hv₂⟩; by_cases hB : B₁ = B₂
        · subst hB; have hcB := count_flatMap_eq_sum B₁.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcB; have h4 := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB₁
          by_cases heq : e₁ = e₂
          · subst heq; rw [hv₁] at hv₂; cases hv₂; have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₁; have := hma hv₁
            exact shrLoansInVal_unique_snap C₁ C₂ v₁ snap' snap (by omega) hex₁ hex₂
          · have h2 := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₁ he₂ heq; have m1 := hma hv₁; have m2 := hma hv₂; omega
        · have h4 := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB₁ hB₂ hB
          have h2a := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₁; have h2b := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₂
          have hcBa := count_flatMap_eq_sum B₁.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcBa; have hcBb := count_flatMap_eq_sum B₂.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcBb
          have m1 := hma hv₁; have m2 := hma hv₂; omega
    · simp [hst'] at huniq_le; omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
mutual
  theorem evalSymVal_replaceWithVal_pres {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (hstat_eq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
      (hfind : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
      (hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) → ∀ σ, snap.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ₁ v τ a → (∀ σ, v.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) →
        (∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀) →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ v τ a
    | _, _, _, .bool b, _, _ => .bool b | _, _, _, .uint u n u' h, _, _ => .uint u n u' h | _, _, _, .sint i n i' h, _, _ => .sint i n i' h
    | _, _, _, .char c, _, _ => .char c | _, _, _, .fnDef hf he, _, _ => .fnDef hf he | _, _, _, .boxDerefPtr ht he, _, _ => .boxDerefPtr ht he
    | _, _, _, .sym hg ht he, hΓ, _ => .sym (by rw [hΓ _ (by simp [SymVal.containsSym]) _]; exact hg) ht he
    | _, _, _, .symB hg ht he, hΓ, _ => .symB (by rw [hΓ _ (by simp [SymVal.containsSym]) _]; exact hg) ht he
    | _, _, _, .symSliceAsArray hg ht he, hΓ, _ => .symSliceAsArray (by rw [hΓ _ (by simp [SymVal.containsSym]) _]; exact hg) ht he
    | _, _, _, .symBSliceAsArray hg ht he, hΓ, _ => .symBSliceAsArray (by rw [hΓ _ (by simp [SymVal.containsSym]) _]; exact hg) ht he
    | _, _, _, .box hi, hΓ, hst => .box (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn hi (fun s hs => hΓ s (by simpa [SymVal.containsSym] using hs)) hst)
    | _, _, _, .borrowMut hi, hΓ, hst => .borrowMut (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn hi (fun s hs => hΓ s (by simpa [SymVal.containsSym] using hs)) hst)
    | _, _, _, .borrowShrLocal (ℓ := ℓ) (snap := snap) _ ht hr hs, _, hst => by
      obtain ⟨t', hf', ht', hr'⟩ := hfind ht hr
      exact .borrowShrLocal hf' ht' hr' (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn hs (hsn snap ⟨ℓ, _, ht, hr⟩) hst)
    | _, _, _, .borrowRes (ℓ := ℓ) (snap := snap) _ ht hr hs, _, hst => by
      obtain ⟨t', hf', ht', hr'⟩ := hfind ht hr
      exact .borrowRes hf' ht' hr' (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn hs (hsn snap ⟨ℓ, _, ht, hr⟩) hst)
    | _, _, _, .borrowShrStatic h1 h2 h3 h4, _, _ => .borrowShrStatic h1 h2 h3 h4
    | _, _, _, .borrowShrDynStatic h1 h2 h3 h4 h5, _, hst => .borrowShrDynStatic ((hstat_eq _).trans h1) h2 (by rw [hst]; exact h3) h4 h5
    | _, _, _, .loanShr hs, hΓ, hst => .loanShr (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn hs (fun s hs' => hΓ s (by simpa [SymVal.containsSym] using hs')) hst)
    | _, _, _, .array ht hl he, hΓ, hst => .array ht hl (evalSymValList_replaceWithVal_pres hstat_eq hfind hsn he (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst)
    | _, _, _, .slice ht he, hΓ, hst => .slice ht (evalSymValList_replaceWithVal_pres hstat_eq hfind hsn he (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst)
    | _, _, _, .arrayAsSlice ht he, hΓ, hst => .arrayAsSlice ht (evalSymValList_replaceWithVal_pres hstat_eq hfind hsn he (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst)
    | _, _, _, .sliceAsArray ht hl he, hΓ, hst => .sliceAsArray ht hl (evalSymValList_replaceWithVal_pres hstat_eq hfind hsn he (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst)
    | _, _, _, .tuple ht he ha, hΓ, hst => .tuple (evalSymValTuple_replaceWithVal_pres hstat_eq hfind hsn ht (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst) he ha
    | _, _, _, .pattern hb he, hΓ, hst => .pattern (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn hb hΓ hst) he
    | _, _, _, .structAdt hf ht hp, hΓ, hst => .structAdt hf (evalSymValTuple_replaceWithVal_pres hstat_eq hfind hsn ht (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst) hp
    | _, _, _, .enumAdt hf ht hp, hΓ, hst => .enumAdt hf (evalSymValTuple_replaceWithVal_pres hstat_eq hfind hsn ht (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst) hp
  theorem evalSymValList_replaceWithVal_pres {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (hstat_eq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
      (hfind : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
      (hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) → ∀ σ, snap.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) :
      ∀ {es : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
        EvalSymValList krate opaqueAdts ctx sglobSig Ω Γ₁ es elemTy as' → (∀ e ∈ es, ∀ σ, e.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) →
        (∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀) →
        EvalSymValList krate opaqueAdts ctx sglobSig Ω' Γ₂ es elemTy as'
    | _, _, _, .nil _, _, _ => .nil _
    | _, _, _, .cons h1 h2, hΓ, hst => .cons (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn h1 (hΓ _ (.head _)) hst) (evalSymValList_replaceWithVal_pres hstat_eq hfind hsn h2 (fun g hg => hΓ g (.tail _ hg)) hst)
  theorem evalSymValTuple_replaceWithVal_pres {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (hstat_eq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
      (hfind : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
      (hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) → ∀ σ, snap.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω Γ₁ vs τs tup → (∀ v ∈ vs, ∀ σ, v.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) →
        (∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀) →
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω' Γ₂ vs τs tup
    | _, _, _, .nil, _, _ => .nil
    | _, _, _, .single h1, hΓ, hst => .single (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn h1 (hΓ _ (.head _)) hst)
    | _, _, _, .cons h1 h2, hΓ, hst => .cons (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn h1 (hΓ _ (.head _)) hst) (evalSymValTuple_replaceWithVal_pres hstat_eq hfind hsn h2 (fun g hg => hΓ g (.tail _ hg)) hst)
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem valFracSums_plug_congr (ownsSnap : LLBC.Loan → Bool) (Γ_symB Γ_symB' : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) {v_old w : SymVal}
    (h0o : ∀ F₀, valShrFracSum ownsSnap L F₀ ℓ_p v_old = 0 ∧ valResFracSum ownsSnap L F₀ ℓ_p v_old = 0)
    (h0w : ∀ F₀, valShrFracSum ownsSnap L F₀ ℓ_p w = 0 ∧ valResFracSum ownsSnap L F₀ ℓ_p w = 0)
    (hsb_eq : valSymBShrFracSum ownsSnap Γ_symB' L ℓ_p w = valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v_old) :
    ∀ (C : SymValCtx) (F : BorShrFracMap),
      C.insideLoanShr = false → (∀ s ∈ symBsInCtx C, Γ_symB'.get? s = Γ_symB.get? s) →
      valShrFracSum ownsSnap L F ℓ_p (C.plug w) = valShrFracSum ownsSnap L F ℓ_p (C.plug v_old) ∧
      valResFracSum ownsSnap L F ℓ_p (C.plug w) = valResFracSum ownsSnap L F ℓ_p (C.plug v_old) ∧
      valSymBShrFracSum ownsSnap Γ_symB' L ℓ_p (C.plug w) = valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug v_old) := by
  have hsumL_rep : ∀ (f : Nat → SymVal → Rat) (fl : Nat → List SymVal → Rat),
      (∀ k x xs, fl k (x :: xs) = f k x + fl (k + 1) xs) →
      ∀ (k : Nat) (pre : List SymVal) (a b : SymVal) (post : List SymVal), f (k + pre.length) a = f (k + pre.length) b →
      fl k (pre ++ a :: post) = fl k (pre ++ b :: post) := fun f fl hrec k pre a b post hab => by
    induction pre generalizing k with
    | nil => simp only [List.nil_append, hrec]; exact congrArg (· + fl (k + 1) post) (by simpa using hab)
    | cons p ps ih => simp only [List.cons_append, hrec]; rw [ih (k + 1) ((by omega : k + 1 + ps.length = k + (ps.length + 1)) ▸ hab)]
  have hsbL_split : ∀ (Γ₀ : SymBValEnv) (pre : List SymVal) (mid : SymVal) (post : List SymVal),
      valSymBShrFracSumList ownsSnap Γ₀ L ℓ_p (pre ++ mid :: post) =
        valSymBShrFracSumList ownsSnap Γ₀ L ℓ_p pre + valSymBShrFracSum ownsSnap Γ₀ L ℓ_p mid +
          valSymBShrFracSumList ownsSnap Γ₀ L ℓ_p post := by
    intro Γ₀ pre mid post; induction pre with
    | nil =>
      rw [List.nil_append]
      conv => lhs; rw [valSymBShrFracSumList.eq_def]
      conv => rhs; arg 1; arg 1; rw [valSymBShrFracSumList.eq_def]
      rw [Rat.zero_add]
    | cons p ps ih =>
      simp only [List.cons_append]; rw [valSymBShrFracSumList.eq_def]
      conv => rhs; arg 1; arg 1; rw [valSymBShrFracSumList.eq_def]
      dsimp only; rw [ih]; simp only [Rat.add_assoc]
  have hsbL_congr : ∀ (xs : List SymVal), (∀ x ∈ xs, ∀ s, x.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s) →
      valSymBShrFracSumList ownsSnap Γ_symB' L ℓ_p xs = valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p xs := by
    intro xs hx; induction xs with | nil => simp [valSymBShrFracSumList.eq_def] | cons x xs ih =>
      rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]
      dsimp only
      rw [valSymBShrFracSum_congr_symB ownsSnap L ℓ_p x (hx x (.head _)), ih fun z hz => hx z (.tail _ hz)]
  intro C; induction C with
  | hole => intro F _ _; exact ⟨(h0w F).1.trans (h0o F).1.symm, (h0w F).2.trans (h0o F).2.symm, hsb_eq⟩
  | box C_i ih | borrowMut _ C_i ih =>
    intro F hns hsb; have h1 := ih F.atInner hns (by simpa [symBsInCtx, collectInCtx] using hsb)
    exact ⟨by rw [SymValCtx.plug, valShrFracSum.eq_def, valShrFracSum.eq_def]; exact h1.1,
      by rw [SymValCtx.plug, valResFracSum.eq_def, valResFracSum.eq_def]; exact h1.2.1,
      by rw [SymValCtx.plug, valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; exact h1.2.2⟩
  | loanShr _ _ => intro _ hns _; simp [SymValCtx.insideLoanShr] at hns
  | tuple pre C_i post ih | variant _ _ _ pre C_i post ih | array _ pre C_i post ih | slice _ pre C_i post ih =>
    intro F hns hsb
    have hpre_b : ∀ x ∈ pre, ∀ s, x.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s := fun x hx s hs => hsb s (by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨x, hx, (mem_symBsInVal_iff s x).mpr hs⟩)
    have hpost_b : ∀ x ∈ post, ∀ s, x.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s := fun x hx s hs => hsb s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨x, hx, (mem_symBsInVal_iff s x).mpr hs⟩))
    have hi := ih (F.atIdx pre.length) hns (fun s hs => hsb s (by simp [symBsInCtx, collectInCtx, hs]))
    have heq1 : valShrFracSumList ownsSnap L F ℓ_p 0 (pre ++ C_i.plug w :: post) = valShrFracSumList ownsSnap L F ℓ_p 0 (pre ++ C_i.plug v_old :: post) :=
      hsumL_rep (fun k x => valShrFracSum ownsSnap L (F.atIdx k) ℓ_p x) (valShrFracSumList ownsSnap L F ℓ_p) (fun _ _ _ => valShrFracSumList.eq_def ..) 0 pre (C_i.plug w) (C_i.plug v_old) post (by simpa using hi.1)
    have heq2 : valResFracSumList ownsSnap L F ℓ_p 0 (pre ++ C_i.plug w :: post) = valResFracSumList ownsSnap L F ℓ_p 0 (pre ++ C_i.plug v_old :: post) :=
      hsumL_rep (fun k x => valResFracSum ownsSnap L (F.atIdx k) ℓ_p x) (valResFracSumList ownsSnap L F ℓ_p) (fun _ _ _ => valResFracSumList.eq_def ..) 0 pre (C_i.plug w) (C_i.plug v_old) post (by simpa using hi.2.1)
    have heq3 : valSymBShrFracSumList ownsSnap Γ_symB' L ℓ_p (pre ++ C_i.plug w :: post) = valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p (pre ++ C_i.plug v_old :: post) := by
      rw [hsbL_split Γ_symB' pre (C_i.plug w) post, hsbL_split Γ_symB pre (C_i.plug v_old) post, hsbL_congr pre hpre_b, hsbL_congr post hpost_b, hi.2.2]
    exact ⟨by simp [SymValCtx.plug, valShrFracSum.eq_def, heq1], by simp [SymValCtx.plug, valResFracSum.eq_def, heq2], by simp [SymValCtx.plug, valSymBShrFracSum.eq_def, heq3]⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Full 3-disjunct (locals, anons, `abs`) backward environment tracing across `replaceWithVal?` + projection-only `stepE`. -/
theorem replaceWithVal?_env_back {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    {σs : List SymId}
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hnl_o : v_old.hasLoans = false) (hnbsr_o : ∀ ℓ, v_old.containsBorrowShrRes ℓ = false) (hnbm_o : ∀ ℓ, v_old.containsBorrowMut ℓ = false)
    (hw_nl : w.hasLoans = false) (hw_nbsr : ∀ ℓ, w.containsBorrowShrRes ℓ = false) (hw_nbm : ∀ ℓ, w.containsBorrowMut ℓ = false)
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    (hw_sy : ∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → s₀ ∈ σs)
    (hw_syB : ∀ s₀ τ₀, symValContainsSymBTy s₀ τ₀ w → s₀ ∈ σs)
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) (ht_noShr : t.insideLoanShr = false)
    (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (_hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs) :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    (∀ s₀ τ₀, SymStateContainsEnvSymTy Ω' s₀ τ₀ → s₀ ∈ σs ∨ (s₀ ∉ σs ∧ SymStateContainsEnvSymTy Ω s₀ τ₀)) ∧
    (∀ s₀ τ₀, SymStateContainsEnvSymBTy Ω' s₀ τ₀ → s₀ ∈ σs ∨ (s₀ ∉ σs ∧ SymStateContainsEnvSymBTy Ω s₀ τ₀)) ∧
    (∀ s₀ τ₀, SymStateContainsEnvSymTy Ω' s₀ τ₀ → s₀ ∈ σs → symValContainsSymTy s₀ τ₀ w) ∧
    (∀ s₀ τ₀, SymStateContainsEnvSymBTy Ω' s₀ τ₀ → s₀ ∈ σs → symValContainsSymBTy s₀ τ₀ w) ∧
    (∀ ℓ ty_b,
      ((∃ x v', Ω'.getLocal? x = some (.live v') ∧ symValContainsBorrowShrTy ℓ ty_b v') ∨
       (∃ u v', Ω'.getAnon? u = some v' ∧ symValContainsBorrowShrTy ℓ ty_b v') ∨
       (∃ A' ∈ Ω'.abs, (.borrowShr ℓ ty_b ∈ A'.entries) ∨
         (∃ ℓ' v', .loanShr ℓ' v' ∈ A'.entries ∧ symValContainsBorrowShrTy ℓ ty_b v') ∨
         (∃ ℓ' v', .borrowMut ℓ' v' ∈ A'.entries ∧ symValContainsBorrowShrTy ℓ ty_b v'))) →
      ((∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
       (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
       (∃ A ∈ Ω.abs, (.borrowShr ℓ ty_b ∈ A.entries) ∨
         (∃ ℓ' v, .loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
         (∃ ℓ' v, .borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)))) ∧
    (∀ ℓ ty_b,
      ((∃ x v', Ω'.getLocal? x = some (.live v') ∧ symValContainsBorrowResTy ℓ ty_b v') ∨
       (∃ u v', Ω'.getAnon? u = some v' ∧ symValContainsBorrowResTy ℓ ty_b v')) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty_b v) ∨
      (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty_b v)) := by
  intro Ω'
  have hpl := val_plug_inv_props hnl_o hw_nl hnbsr_o hw_nbsr hnbm_o hw_nbm
  have hs_plug : ∀ (C : SymValCtx) s₀ τ₀, symValContainsSymTy s₀ τ₀ (C.plug w) →
      symValContainsSymTy s₀ τ₀ w ∨ symValContainsSymTy s₀ τ₀ (C.plug v_old) := fun C s₀ τ₀ hc => by
    induction C with
    | hole => exact Or.inl hc | box _ ih => cases hc with | box hcf => exact (ih hcf).imp id fun h => .box h
    | borrowMut _ _ ih => cases hc with | borrowMut hcf => exact (ih hcf).imp id fun h => .borrowMut h
    | loanShr _ _ ih => cases hc with | loanShr hcf => exact (ih hcf).imp id fun h => .loanShr h
    | tuple pre C post ih => cases hc with | tuple hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.tuple (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .tuple (by simp) h
      · exact Or.inr (.tuple (by simp [h2]) hcf)
    | variant _ _ _ pre C post ih => cases hc with | variant hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.variant (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .variant (by simp) h
      · exact Or.inr (.variant (by simp [h2]) hcf)
    | array _ pre C post ih => cases hc with | array hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.array (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .array (by simp) h
      · exact Or.inr (.array (by simp [h2]) hcf)
    | slice _ pre C post ih => cases hc with | slice hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.slice (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .slice (by simp) h
      · exact Or.inr (.slice (by simp [h2]) hcf)
  have hsb_plug : ∀ (C : SymValCtx) s₀ τ₀, symValContainsSymBTy s₀ τ₀ (C.plug w) →
      symValContainsSymBTy s₀ τ₀ w ∨ symValContainsSymBTy s₀ τ₀ (C.plug v_old) := fun C s₀ τ₀ hc => by
    induction C with
    | hole => exact Or.inl hc | box _ ih => cases hc with | box hcf => exact (ih hcf).imp id fun h => .box h
    | borrowMut _ _ ih => cases hc with | borrowMut hcf => exact (ih hcf).imp id fun h => .borrowMut h
    | loanShr _ _ ih => cases hc with | loanShr hcf => exact (ih hcf).imp id fun h => .loanShr h
    | tuple pre C post ih => cases hc with | tuple hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.tuple (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .tuple (by simp) h
      · exact Or.inr (.tuple (by simp [h2]) hcf)
    | variant _ _ _ pre C post ih => cases hc with | variant hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.variant (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .variant (by simp) h
      · exact Or.inr (.variant (by simp [h2]) hcf)
    | array _ pre C post ih => cases hc with | array hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.array (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .array (by simp) h
      · exact Or.inr (.array (by simp [h2]) hcf)
    | slice _ pre C post ih => cases hc with | slice hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.slice (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .slice (by simp) h
      · exact Or.inr (.slice (by simp [h2]) hcf)
  have hcs_sy : ∀ {s₀ τ₀ v}, symValContainsSymTy s₀ τ₀ v → v.containsSym s₀ = true := by
    intro s₀ τ₀ v h; induction h with
    | sym => simp [SymVal.containsSym]
    | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
    | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hf, ih⟩
  have hn_sy : ∀ s₀ τ₀, SymStateContainsEnvSymTy Ω s₀ τ₀ → s₀ ∉ σs := fun s₀ τ₀ hs hm => by
    apply hfresh_σs s₀ hm; rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ⟨ℓ, v, hbm, hv⟩ | ⟨ℓ, sn, hsn, hv⟩⟩
    · exact Or.inl ⟨x, v, hx, hcs_sy hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, hcs_sy hv⟩)
    · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hbm, by simpa [AbsProjEntry.containsSym] using hcs_sy hv⟩⟩)
    · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hsn, by simpa [AbsProjEntry.containsSym] using hcs_sy hv⟩⟩)
  have hn_syB : ∀ s₀ τ₀, SymStateContainsEnvSymBTy Ω s₀ τ₀ → s₀ ∉ σs := fun s₀ τ₀ hs hm => by
    apply hfresh_σs s₀ hm; rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ⟨ℓ, v, hbm, hv⟩ | ⟨ℓ, sn, hsn, hv⟩⟩
    · exact Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB _ (os_containsSymB_of_symValContains hv)⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB _ (os_containsSymB_of_symValContains hv)⟩)
    · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hbm, by simpa [AbsProjEntry.containsSym] using val_containsSym_of_containsSymB _ (os_containsSymB_of_symValContains hv)⟩⟩)
    · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hsn, by simpa [AbsProjEntry.containsSym] using val_containsSym_of_containsSymB _ (os_containsSymB_of_symValContains hv)⟩⟩)
  have habs_back : ∀ {A' : RegionAbs}, A' ∈ Ω'.abs → ∃ A₀ ∈ Ω.abs,
      ∀ e' ∈ A'.entries, e' ∈ A₀.entries ∨ (∃ σ τ rs, e' = .projLoans σ τ rs) ∨
        (∃ (ℓ : LLBC.Loan) (C_in : SymValCtx), .borrowMut ℓ (C_in.plug v_old) ∈ A₀.entries ∧ e' = .borrowMut ℓ (C_in.plug w)) := fun {A'} hA' => by
    obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
    have hstep_b : ∀ e' ∈ A₁.entries.flatMap (fun e => if pred e then rep e else [e]), e' ∈ A₁.entries ∨ ∃ σ τ rs, e' = .projLoans σ τ rs := fun e' he' => by
      obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he'; cases hp : pred e₀ with | false => simp [hp] at hm; exact Or.inl (hm ▸ he₀) | true => simp [hp] at hm; exact Or.inr (hrep e₀ hp e' hm)
    cases t with
    | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA₁; exact ⟨A₁, hA₁, fun e' he' => (hstep_b e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
    | absHole aid idx C =>
      obtain ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
      have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
      rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
      · refine ⟨A₀, List.mem_of_find?_eq_some hfa, fun e' he' => ?_⟩
        rcases hstep_b e' he' with h1 | h2
        · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
          rw [hset_eq] at h1; simp only [List.mem_append, List.mem_singleton] at h1; rcases h1 with (hl | rfl) | hr
          · exact Or.inl (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl))
          · exact Or.inr (Or.inr ⟨ℓ, C_in, List.mem_of_getElem? he₀, rfl⟩)
          · exact Or.inl (hA_eq ▸ List.mem_append_right _ hr)
        · exact Or.inr (Or.inl h2)
      · exact ⟨A₁, hpΩ.symm.subset (.tail _ hrem), fun e' he' => (hstep_b e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
  have h1 : ∀ s₀ τ₀, SymStateContainsEnvSymTy Ω' s₀ τ₀ → symValContainsSymTy s₀ τ₀ w ∨ SymStateContainsEnvSymTy Ω s₀ τ₀ := fun s₀ τ₀ hs => by
    have hloc_an : ∀ v', (∃ x, Ω'.getLocal? x = some (.live v')) ∨ (∃ u, Ω'.getAnon? u = some v') →
        symValContainsSymTy s₀ τ₀ v' → symValContainsSymTy s₀ τ₀ w ∨ SymStateContainsEnvSymTy Ω s₀ τ₀ := fun v' hva hv' => by
      cases t with
      | absHole aid idx C =>
        obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
        rcases hva with ⟨x, hx⟩ | ⟨u, hu⟩
        · exact Or.inr (Or.inl ⟨x, v', hx, hv'⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu, hv'⟩))
      | symHole h_u =>
        rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
        · rcases hva with ⟨x, hx'⟩ | ⟨u, hu'⟩
          · by_cases hxy : x = x₂
            · subst hxy; change (Ω.setLocal x (.live (C₂.plug w))).getLocal? x = some (.live v') at hx'
              rw [SymState.getLocal?_setLocal_self] at hx'; cases hx'
              exact (hs_plug C₂ s₀ τ₀ hv').imp id fun h => Or.inl ⟨x, v₀, hx, hrt ▸ h⟩
            · exact Or.inr (Or.inl ⟨x, v', by
                change (Ω.setLocal x₂ (.live (C₂.plug w))).getLocal? x = some (.live v') at hx'
                simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hv'⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hv'⟩))
        · rcases hva with ⟨x, hx'⟩ | ⟨u, hu'⟩
          · exact Or.inr (Or.inl ⟨x, v', hx', hv'⟩)
          · by_cases huv : u = u₂
            · subst huv; change (Ω.setAnon u (C₂.plug w)).getAnon? u = some v' at hu'
              rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
              exact (hs_plug C₂ s₀ τ₀ hv').imp id fun h => Or.inr (Or.inl ⟨u, v₀, hu, hrt ▸ h⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨u, v', by
                change (Ω.setAnon u₂ (C₂.plug w)).getAnon? u = some v' at hu'
                simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hv'⟩))
    rcases hs with ⟨x, v', hx', hv'⟩ | ⟨u, v', hu', hv'⟩ | ⟨A', hA', ⟨ℓ, v', hbm, hv'⟩ | ⟨ℓ, sn, hsn, hv'⟩⟩
    · exact hloc_an v' (Or.inl ⟨x, hx'⟩) hv'
    · exact hloc_an v' (Or.inr ⟨u, hu'⟩) hv'
    · obtain ⟨A₀, hA₀, heb⟩ := habs_back hA'; rcases heb _ hbm with h0 | ⟨_, _, _, hno⟩ | ⟨ℓ_b, C_in, hm₀, heq⟩
      · exact Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, Or.inl ⟨ℓ, v', h0, hv'⟩⟩))
      · cases hno
      · injection heq with hℓ he_eq; rw [he_eq] at hv'
        exact (hs_plug C_in s₀ τ₀ hv').imp id fun h => Or.inr (Or.inr ⟨A₀, hA₀, Or.inl ⟨ℓ_b, C_in.plug v_old, hm₀, h⟩⟩)
    · obtain ⟨A₀, hA₀, heb⟩ := habs_back hA'; rcases heb _ hsn with h0 | ⟨_, _, _, hno⟩ | ⟨_, _, _, hno⟩
      · exact Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, Or.inr ⟨ℓ, sn, h0, hv'⟩⟩))
      · cases hno
      · cases hno
  have h2 : ∀ s₀ τ₀, SymStateContainsEnvSymBTy Ω' s₀ τ₀ → symValContainsSymBTy s₀ τ₀ w ∨ SymStateContainsEnvSymBTy Ω s₀ τ₀ := fun s₀ τ₀ hs => by
    have hloc_an : ∀ v', (∃ x, Ω'.getLocal? x = some (.live v')) ∨ (∃ u, Ω'.getAnon? u = some v') →
        symValContainsSymBTy s₀ τ₀ v' → symValContainsSymBTy s₀ τ₀ w ∨ SymStateContainsEnvSymBTy Ω s₀ τ₀ := fun v' hva hv' => by
      cases t with
      | absHole aid idx C =>
        obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
        rcases hva with ⟨x, hx⟩ | ⟨u, hu⟩
        · exact Or.inr (Or.inl ⟨x, v', hx, hv'⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu, hv'⟩))
      | symHole h_u =>
        rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
        · rcases hva with ⟨x, hx'⟩ | ⟨u, hu'⟩
          · by_cases hxy : x = x₂
            · subst hxy; change (Ω.setLocal x (.live (C₂.plug w))).getLocal? x = some (.live v') at hx'
              rw [SymState.getLocal?_setLocal_self] at hx'; cases hx'
              exact (hsb_plug C₂ s₀ τ₀ hv').imp id fun h => Or.inl ⟨x, v₀, hx, hrt ▸ h⟩
            · exact Or.inr (Or.inl ⟨x, v', by
                change (Ω.setLocal x₂ (.live (C₂.plug w))).getLocal? x = some (.live v') at hx'
                simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hv'⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hv'⟩))
        · rcases hva with ⟨x, hx'⟩ | ⟨u, hu'⟩
          · exact Or.inr (Or.inl ⟨x, v', hx', hv'⟩)
          · by_cases huv : u = u₂
            · subst huv; change (Ω.setAnon u (C₂.plug w)).getAnon? u = some v' at hu'
              rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
              exact (hsb_plug C₂ s₀ τ₀ hv').imp id fun h => Or.inr (Or.inl ⟨u, v₀, hu, hrt ▸ h⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨u, v', by
                change (Ω.setAnon u₂ (C₂.plug w)).getAnon? u = some v' at hu'
                simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hv'⟩))
    rcases hs with ⟨x, v', hx', hv'⟩ | ⟨u, v', hu', hv'⟩ | ⟨A', hA', ⟨ℓ, v', hbm, hv'⟩ | ⟨ℓ, sn, hsn, hv'⟩⟩
    · exact hloc_an v' (Or.inl ⟨x, hx'⟩) hv'
    · exact hloc_an v' (Or.inr ⟨u, hu'⟩) hv'
    · obtain ⟨A₀, hA₀, heb⟩ := habs_back hA'; rcases heb _ hbm with h0 | ⟨_, _, _, hno⟩ | ⟨ℓ_b, C_in, hm₀, heq⟩
      · exact Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, Or.inl ⟨ℓ, v', h0, hv'⟩⟩))
      · cases hno
      · injection heq with hℓ he_eq; rw [he_eq] at hv'
        exact (hsb_plug C_in s₀ τ₀ hv').imp id fun h => Or.inr (Or.inr ⟨A₀, hA₀, Or.inl ⟨ℓ_b, C_in.plug v_old, hm₀, h⟩⟩)
    · obtain ⟨A₀, hA₀, heb⟩ := habs_back hA'; rcases heb _ hsn with h0 | ⟨_, _, _, hno⟩ | ⟨_, _, _, hno⟩
      · exact Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, Or.inr ⟨ℓ, sn, h0, hv'⟩⟩))
      · cases hno
      · cases hno
  refine ⟨fun s₀ τ₀ hs => (h1 s₀ τ₀ hs).elim (fun hw => Or.inl (hw_sy s₀ τ₀ hw)) fun h0 => Or.inr ⟨hn_sy s₀ τ₀ h0, h0⟩,
    fun s₀ τ₀ hs => (h2 s₀ τ₀ hs).elim (fun hw => Or.inl (hw_syB s₀ τ₀ hw)) fun h0 => Or.inr ⟨hn_syB s₀ τ₀ h0, h0⟩,
    fun s₀ τ₀ hs hm => (h1 s₀ τ₀ hs).elim id fun h0 => absurd hm (hn_sy s₀ τ₀ h0),
    fun s₀ τ₀ hs hm => (h2 s₀ τ₀ hs).elim id fun h0 => absurd hm (hn_syB s₀ τ₀ h0), ?_, ?_⟩
  · intro ℓ ty_b hr
    have hloc_an : ∀ v', (∃ x, Ω'.getLocal? x = some (.live v')) ∨ (∃ u, Ω'.getAnon? u = some v') → symValContainsBorrowShrTy ℓ ty_b v' →
        (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
        (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
        (∃ A ∈ Ω.abs, .borrowShr ℓ ty_b ∈ A.entries ∨ (∃ ℓ' v, .loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨ (∃ ℓ' v, .borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)) := fun v' hva hs => by
      cases t with
      | absHole aid idx C =>
        obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
        rcases hva with ⟨x, hx⟩ | ⟨u, hu⟩
        · exact Or.inl ⟨x, v', hx, hs⟩
        · exact Or.inr (Or.inl ⟨u, v', hu, hs⟩)
      | symHole h_u =>
        rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
        · rcases hva with ⟨x, hx'⟩ | ⟨u, hu'⟩
          · by_cases hxy : x = x₂
            · subst hxy; change (Ω.setLocal x (.live (C₂.plug w))).getLocal? x = some (.live v') at hx'
              rw [SymState.getLocal?_setLocal_self] at hx'; cases hx'
              exact Or.inl ⟨x, v₀, hx, hrt ▸ ((hpl C₂).2.2.2.2.2.2.2.1 ℓ ty_b).mp hs⟩
            · exact Or.inl ⟨x, v', by
                change (Ω.setLocal x₂ (.live (C₂.plug w))).getLocal? x = some (.live v') at hx'
                simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hs⟩
          · exact Or.inr (Or.inl ⟨u, v', hu', hs⟩)
        · rcases hva with ⟨x, hx'⟩ | ⟨u, hu'⟩
          · exact Or.inl ⟨x, v', hx', hs⟩
          · by_cases huv : u = u₂
            · subst huv; change (Ω.setAnon u (C₂.plug w)).getAnon? u = some v' at hu'
              rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
              exact Or.inr (Or.inl ⟨u, v₀, hu, hrt ▸ ((hpl C₂).2.2.2.2.2.2.2.1 ℓ ty_b).mp hs⟩)
            · exact Or.inr (Or.inl ⟨u, v', by
                change (Ω.setAnon u₂ (C₂.plug w)).getAnon? u = some v' at hu'
                simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hs⟩)
    rcases hr with ⟨x, v', hx', hs⟩ | ⟨u, v', hu', hs⟩ | ⟨A', hA', hbs | ⟨ℓ', v', hsn, hs⟩ | ⟨ℓ', v', hbm, hs⟩⟩
    · exact hloc_an v' (Or.inl ⟨x, hx'⟩) hs
    · exact hloc_an v' (Or.inr ⟨u, hu'⟩) hs
    · obtain ⟨A₀, hA₀, heb⟩ := habs_back hA'; rcases heb _ hbs with h0 | ⟨_, _, _, hno⟩ | ⟨_, _, _, hno⟩ <;> try cases hno
      exact Or.inr (Or.inr ⟨A₀, hA₀, Or.inl h0⟩)
    · obtain ⟨A₀, hA₀, heb⟩ := habs_back hA'; rcases heb _ hsn with h0 | ⟨_, _, _, hno⟩ | ⟨_, _, _, hno⟩ <;> try cases hno
      exact Or.inr (Or.inr ⟨A₀, hA₀, Or.inr (Or.inl ⟨ℓ', v', h0, hs⟩)⟩)
    · obtain ⟨A₀, hA₀, heb⟩ := habs_back hA'; rcases heb _ hbm with h0 | ⟨_, _, _, hno⟩ | ⟨ℓ_b, C_in, hm₀, heq⟩
      · exact Or.inr (Or.inr ⟨A₀, hA₀, Or.inr (Or.inr ⟨ℓ', v', h0, hs⟩)⟩)
      · cases hno
      · injection heq with hℓ he_eq; rw [he_eq] at hs
        exact Or.inr (Or.inr ⟨A₀, hA₀, Or.inr (Or.inr ⟨ℓ_b, C_in.plug v_old, hm₀, ((hpl C_in).2.2.2.2.2.2.2.1 ℓ ty_b).mp hs⟩)⟩)
  · intro ℓ ty_b hr; cases t with
    | absHole aid idx C => obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd; exact hr
    | symHole h_u =>
      rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · rcases hr with ⟨x, v', hx', hs⟩ | ⟨u, v', hu', hs⟩
        · by_cases hxy : x = x₂
          · subst hxy; change (Ω.setLocal x (.live (C₂.plug w))).getLocal? x = some (.live v') at hx'
            rw [SymState.getLocal?_setLocal_self] at hx'; cases hx'
            exact Or.inl ⟨x, v₀, hx, hrt ▸ ((hpl C₂).2.2.2.2.2.2.2.2 ℓ ty_b).mp hs⟩
          · exact Or.inl ⟨x, v', by
              change (Ω.setLocal x₂ (.live (C₂.plug w))).getLocal? x = some (.live v') at hx'
              simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hs⟩
        · exact Or.inr ⟨u, v', hu', hs⟩
      · rcases hr with ⟨x, v', hx', hs⟩ | ⟨u, v', hu', hs⟩
        · exact Or.inl ⟨x, v', hx', hs⟩
        · by_cases huv : u = u₂
          · subst huv; change (Ω.setAnon u (C₂.plug w)).getAnon? u = some v' at hu'
            rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
            exact Or.inr ⟨u, v₀, hu, hrt ▸ ((hpl C₂).2.2.2.2.2.2.2.2 ℓ ty_b).mp hs⟩
          · exact Or.inr ⟨u, v', by
              change (Ω.setAnon u₂ (C₂.plug w)).getAnon? u = some v' at hu'
              simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hs⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem replaceWithVal?_containsSymB_back {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    {σs : List SymId}
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s) (hw_syB : ∀ s₀ τ₀, symValContainsSymBTy s₀ τ₀ w → s₀ ∈ σs)
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) (ht_noShr : t.insideLoanShr = false)
    (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (_hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (_hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs)
    (hrep_b : ∀ e s, pred e = true → ∀ e' ∈ rep e, e'.containsSymB s = true → s ∈ σs) :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    ∀ s, Ω'.containsSymB s → s ∈ σs ∨ (s ∉ σs ∧ Ω.containsSymB s) := by
  intro Ω' s hc
  have hw_b : ∀ s₀, w.containsSymB s₀ = true → s₀ ∈ σs := fun s₀ hs₀ => by
    suffices hx : ∀ v : SymVal, v.containsSymB s₀ = true → ∃ τ₀, symValContainsSymBTy s₀ τ₀ v by
      obtain ⟨τ₀, hτ⟩ := hx w hs₀; exact hw_syB s₀ τ₀ hτ
    intro v; induction v using SymVal.ind with
    | symB _ τ => intro h; simp only [SymVal.containsSymB, beq_iff_eq] at h; subst h; exact ⟨τ, .symB⟩
    | box _ ih => intro h; obtain ⟨τ, ht⟩ := ih (by simpa [SymVal.containsSymB] using h); exact ⟨τ, .box ht⟩
    | borrowMut _ _ ih => intro h; obtain ⟨τ, ht⟩ := ih (by simpa [SymVal.containsSymB] using h); exact ⟨τ, .borrowMut ht⟩
    | loanShr _ _ ih => intro h; obtain ⟨τ, ht⟩ := ih (by simpa [SymVal.containsSymB] using h); exact ⟨τ, .loanShr ht⟩
    | tuple fs ih => intro h; simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; obtain ⟨f, hf, hcf⟩ := h; obtain ⟨τ, ht⟩ := ih f hf hcf; exact ⟨τ, .tuple hf ht⟩
    | variant _ _ _ fs ih => intro h; simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; obtain ⟨f, hf, hcf⟩ := h; obtain ⟨τ, ht⟩ := ih f hf hcf; exact ⟨τ, .variant hf ht⟩
    | array _ fs ih => intro h; simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; obtain ⟨f, hf, hcf⟩ := h; obtain ⟨τ, ht⟩ := ih f hf hcf; exact ⟨τ, .array hf ht⟩
    | slice _ fs ih => intro h; simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; obtain ⟨f, hf, hcf⟩ := h; obtain ⟨τ, ht⟩ := ih f hf hcf; exact ⟨τ, .slice hf ht⟩
    | _ => intro h; simp [SymVal.containsSymB] at h
  have hcb_plug : ∀ (C : SymValCtx) v s, (C.plug v).containsSymB s = true → v.containsSymB s = true ∨ (C.plug v_old).containsSymB s = true := fun C v s h => by
    induction C with
    | hole => exact Or.inl h
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      exact (ih (by simpa [SymValCtx.plug, SymVal.containsSymB] using h)).imp id fun h' => by simpa [SymValCtx.plug, SymVal.containsSymB] using h'
    | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
      simp only [SymValCtx.plug, SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and,
        Subtype.exists, List.mem_append, List.mem_cons] at h ⊢
      obtain ⟨f, h1 | rfl | h2, hcf⟩ := h
      · exact Or.inr ⟨f, Or.inl h1, hcf⟩
      · exact (ih hcf).imp id fun h' => ⟨_, Or.inr (Or.inl rfl), h'⟩
      · exact Or.inr ⟨f, Or.inr (Or.inr h2), hcf⟩
  have hn_σ : Ω.containsSymB s → s ∉ σs := fun h hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp (os_symStateContainsSymB_mem_allSyms h))
  have hstep_abs : ∀ (A₁ : RegionAbs) (ha' : (A₁.entries.flatMap fun e => if pred e then rep e else [e]).any (fun e => e.containsSymB s) = true)
      (hback_e : ∀ e' ∈ A₁.entries, (∃ A₀ ∈ Ω.abs, e' ∈ A₀.entries) ∨
        (∃ aid idx ℓ C_in A₀, t = .absHole aid idx (.borrowMut ℓ C_in) ∧ A₀ ∈ Ω.abs ∧ A₀.entries[idx]? = some (.borrowMut ℓ (C_in.plug v_old)) ∧ e' = .borrowMut ℓ (C_in.plug w))),
      s ∈ σs ∨ Ω.containsSymB s := fun A₁ ha' hback_e => by
    obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp ha'; obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he'
    cases hp : pred e₀ with
    | true => simp [hp] at hm; exact Or.inl (hrep_b e₀ s hp e' hm hc')
    | false =>
      simp [hp] at hm; subst hm
      rcases hback_e e' he₀ with ⟨A₀, hA₀, hm₀⟩ | ⟨aid, idx, ℓ, C_in, A₀, _, hA₀, he₀_idx, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨e', hm₀, hc'⟩⟩))
      · simp only [AbsProjEntry.containsSymB] at hc'
        rcases hcb_plug C_in w s hc' with hw | h0; exact Or.inl (hw_b s hw)
        exact Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? he₀_idx, by simpa [AbsProjEntry.containsSymB] using h0⟩⟩))
  have hstep_b : Ω'.containsSymB s → s ∈ σs ∨ Ω.containsSymB s := fun h => by
    cases t with
    | symHole h_u =>
      rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · rcases h with ⟨x, v', hx', hv'⟩ | ⟨u, v', hu', hv'⟩ | ⟨A', hA', ha'⟩
        · by_cases hxy : x = x₂
          · subst hxy; change (Ω.setLocal x (.live (C₂.plug w))).getLocal? x = some (.live v') at hx'
            rw [SymState.getLocal?_setLocal_self] at hx'; cases hx'
            exact (hcb_plug C₂ w s hv').imp (hw_b s) fun h0 => Or.inl ⟨x, v₀, hx, hrt ▸ h0⟩
          · exact Or.inr (Or.inl ⟨x, v', by
              change (Ω.setLocal x₂ (.live (C₂.plug w))).getLocal? x = some (.live v') at hx'
              simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hv'⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hv'⟩))
        · obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
          change SymHole.write? Ω (.localHole x₂ C₂) w = some (Ω.setLocal x₂ (.live (C₂.plug w))) at hupd
          rw [SymHole.write?_abs_eq hupd] at hA₁
          exact hstep_abs A₁ ha' fun e' he' => Or.inl ⟨A₁, hA₁, he'⟩
      · rcases h with ⟨x, v', hx', hv'⟩ | ⟨u, v', hu', hv'⟩ | ⟨A', hA', ha'⟩
        · exact Or.inr (Or.inl ⟨x, v', hx', hv'⟩)
        · by_cases huv : u = u₂
          · subst huv; change (Ω.setAnon u (C₂.plug w)).getAnon? u = some v' at hu'
            rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
            exact (hcb_plug C₂ w s hv').imp (hw_b s) fun h0 => Or.inr (Or.inl ⟨u, v₀, hu, hrt ▸ h0⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨u, v', by
              change (Ω.setAnon u₂ (C₂.plug w)).getAnon? u = some v' at hu'
              simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hv'⟩))
        · obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
          change SymHole.write? Ω (.anonHole u₂ C₂) w = some (Ω.setAnon u₂ (C₂.plug w)) at hupd
          rw [SymHole.write?_abs_eq hupd] at hA₁
          exact hstep_abs A₁ ha' fun e' he' => Or.inl ⟨A₁, hA₁, he'⟩
    | absHole aid idx C =>
      obtain ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
      have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
      rcases h with ⟨x, v', hx', hv'⟩ | ⟨u, v', hu', hv'⟩ | ⟨A', hA', ha'⟩
      · exact Or.inr (Or.inl ⟨x, v', hx', hv'⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hv'⟩))
      · obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
        refine hstep_abs A₁ ha' fun e' he' => ?_
        rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
        · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
          rw [hset_eq] at he'; simp only [List.mem_append, List.mem_singleton] at he'
          rcases he' with (hl | rfl) | hr
          · exact Or.inl ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl)⟩
          · exact Or.inr ⟨aid, idx, ℓ, C_in, A₀, rfl, List.mem_of_find?_eq_some hfa, he₀, rfl⟩
          · exact Or.inl ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_right _ hr⟩
        · exact Or.inl ⟨A₁, hpΩ.symm.subset (.tail _ hrem), he'⟩
  rcases hstep_b hc with hm | h0; exact Or.inl hm; exact Or.inr ⟨hn_σ h0, h0⟩

/-! ## Section 3: `.symB` Bridge Lemmas (`ExpandSymBEnvCoherent`, `SymBExpandEntryReady`, Plain Alignment) -/

/-- Pure `sc`-level resolver coherence needed to bridge plain `.symB` subfields via
    `OwnValLoanFrac_evalSymVal_to_hiOwnRel`.
    Note (`[P2-B107-1]`): `sc.env.adtResolver` uses raw `genStructHiTyRel` / `genEnumHiTyRel`
    without `.iso` wrappers, keeping `.iso` transport strictly at the Layer-2 spec boundary. -/
structure ExpandSymBEnvCoherent (sc : CharonStateCtx T GF Eff pc krate fd) : Type 2 where
  adtCoh : AdtCodecBridgeCoh sc.opaqueAdts sc.env sc.ctx sc.bridge
  hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → sc.env.resolve? τ₁ = sc.env.resolve? τ₂
  hEraseCoh : ∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true) (hcar : sc.ctx.carrier τ₁ = sc.ctx.carrier τ₂)
    (H : HiTyRel T GF Eff pc) (h₁ : sc.env.resolve? τ₁ = some H) (h₂ : sc.env.resolve? τ₂ = some H) (a₁ : sc.ctx.carrier τ₁) (b : H.HiTy),
    sc.bridge.rel τ₁ H h₁ a₁ b → sc.bridge.rel τ₂ H h₂ (cast hcar a₁) b
  hPatternTy : ∀ (base : SymTy) (pat : TypePattern) (H_b H_p : HiTyRel T GF Eff pc),
    sc.env.resolve? base = some H_b → sc.env.resolve? (.pattern base pat) = some H_p → H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty
  hTupResolves : ∀ elems H, elems ≠ [] → sc.env.resolve? (.tuple elems) = some H →
    ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc) (br : TupleSemBridge pc fs tupSem),
      H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved sc.env elems fs
  hStructResolves : ∀ id rs ts cs trs fieldTys H,
    structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (none, fieldTys) →
    sc.env.resolve? (.adt id rs ts cs trs) = some H →
    ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc) (br : TupleSemBridge pc fs tupSem),
      structFieldSymTys? sc.env.krate id rs ts cs trs = some fieldTys ∧ H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved sc.env fieldTys fs
  hEnumResolves : ∀ id vid disc rs ts cs trs vd fieldTys H,
    enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid (some disc) sc.ctx.aliasFuel = some (vd, fieldTys) →
    sc.env.resolve? (.adt id rs ts cs trs) = some H →
    ∃ (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length) (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length),
      (vars[vidFin]).disc = disc ∧ enumVariantFieldSymTys? sc.env.krate id vid disc rs ts cs trs = some fieldTys ∧
      H = enumHiTyRelWithSem vars hne enumSem br ∧ FieldHiListResolved sc.env fieldTys (vars[vidFin]).fields
  aliasFuel_le : 16 ≤ sc.ctx.aliasFuel

/-- Phase-2 entry-shape & subfield readiness for `expandSymB{Box,Tuple,Struct}` on `.symB σ ty_old`
    (`e.inner` `.none` or `.fields`, zipped subfields, and no `SymStateContainsEnvSymTy`
    restriction thanks to Phase-2 `SymBLeafCoherent`). -/
def SymBExpandEntryReady (env : HiTypeEnv T GF Eff pc) (_Ω : SymState) (Γ_symB : SymBValEnv)
    (σ : SymId) (ty_old : SymTy) (var? : Option (VariantId × Int)) (subTys : List SymTy) : Prop :=
  ∀ e : SymBValEntry, Γ_symB.get? σ = some e →
    e.origTy = ty_old ∧
    match ty_old, var? with
    | .box innerTy, _ => subTys = [innerTy] ∧
        (∃ inner : SymVal, e.valSym = .box inner ∧
          (innerTy.hasBorrows = false → inner.isPlain = true ∧ boxDerefPtrPlacesInVal inner = [] ∧
            (env.resolve? innerTy).isSome = true)) ∧
        (e.inner = .none ∨ ∃ s_in, e.inner = .fields [s_in] ∧ (innerTy.hasBorrows = false → s_in.isAllNone = true))
    | .tuple _, _ =>
        (∃ fs : List SymVal, e.valSym = .tuple fs ∧ fs.length = subTys.length ∧
          ∀ p ∈ fs.zip subTys, let f := p.1; let ty := p.2;
            ty.hasBorrows = false → f.isPlain = true ∧ boxDerefPtrPlacesInVal f = [] ∧
              (env.resolve? ty).isSome = true) ∧
        (e.inner = .none ∨ ∃ ss_in : List SymBInnerSnap, e.inner = .fields ss_in ∧ ss_in.length = subTys.length ∧
          ∀ p ∈ ss_in.zip subTys, p.2.hasBorrows = false → p.1.isAllNone = true)
    | .adt _ _ _ _ _, none =>
        (∃ fs : List SymVal, e.valSym = .tuple fs ∧ fs.length = subTys.length ∧
          ∀ p ∈ fs.zip subTys, let f := p.1; let ty := p.2;
            ty.hasBorrows = false → f.isPlain = true ∧ boxDerefPtrPlacesInVal f = [] ∧
              (env.resolve? ty).isSome = true) ∧
        (e.inner = .none ∨ ∃ ss_in : List SymBInnerSnap, e.inner = .fields ss_in ∧ ss_in.length = subTys.length ∧
          ∀ p ∈ ss_in.zip subTys, p.2.hasBorrows = false → p.1.isAllNone = true)
    | .adt id _ _ _ _, some (vid, disc) =>
        (∃ fs : List SymVal, e.valSym = .variant id vid disc fs ∧ fs.length = subTys.length ∧
          ∀ p ∈ fs.zip subTys, let f := p.1; let ty := p.2;
            ty.hasBorrows = false → f.isPlain = true ∧ boxDerefPtrPlacesInVal f = [] ∧
              (env.resolve? ty).isSome = true) ∧
        (e.inner = .none ∨ ∃ ss_in : List SymBInnerSnap, e.inner = .fields ss_in ∧ ss_in.length = subTys.length ∧
          ∀ p ∈ ss_in.zip subTys, p.2.hasBorrows = false → p.1.isAllNone = true)
    | _, _ => False

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem evalSymValTuple_adts_of_symB {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {Γ_l1 : SymValEnv ctx} :
    (∀ {fs elemTys} {a_tup : ctx.carrier (.tuple elemTys)},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ_l1 (.tuple fs) (.tuple elemTys) a_tup →
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω Γ_l1 fs elemTys (cast (ctx.carrier_tuple elemTys) a_tup)) ∧
    (∀ {id rs ts cs trs fieldTys fs} {a_adt : ctx.carrier (.adt id rs ts cs trs)},
      structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (none, fieldTys) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ_l1 (.tuple fs) (.adt id rs ts cs trs) a_adt →
      ∃ tup, ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt = some tup ∧
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω Γ_l1 fs fieldTys tup) ∧
    (∀ {id rs ts cs trs vid disc fieldTys fs} {a_adt : ctx.carrier (.adt id rs ts cs trs)},
      structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (some (vid, disc), fieldTys) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ_l1 (.variant id vid disc fs) (.adt id rs ts cs trs) a_adt →
      ∃ disc' tup, ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt = some (vid, disc', ⟨fieldTys, tup⟩) ∧
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω Γ_l1 fs fieldTys tup) := by
  refine ⟨fun {fs elemTys a_tup} hev => ?_, fun {id rs ts cs trs fieldTys fs a_adt} hf hev => ?_,
    fun {id rs ts cs trs vid disc fieldTys fs a_adt} hf hev => ?_⟩
  · cases hev with | tuple ht he ha => subst ha; simp [ht]
  · cases hev with | structAdt h1 ht hpk => rw [h1] at hf; cases hf; exact ⟨_, ctx.adtCodec.struct_roundtrip _ _ _ _ _ _ _ _ hpk, ht⟩
  · cases hev with | enumAdt h1 ht hpk =>
      obtain ⟨vd, hvd⟩ := structAdtFields?_to_enumAdtVariantFields? hf
      rw [hvd] at h1; injection h1 with h1'; cases h1'
      obtain ⟨disc', hunp⟩ := ctx.adtCodec.variant_roundtrip id rs ts cs trs vid _ _ _ hpk
      exact ⟨disc', _, hunp, ht⟩

theorem ownValLoanFrac_stripPatterns_mpr {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {F : BorShrFracMap}
    (w : SymVal) (hw : (∀ σ τ₀, w ≠ .sym σ τ₀ ∧ w ≠ .symB σ τ₀) ∧ (∀ ℓ sn, w ≠ .loanShr ℓ sn) ∧ (∀ τ₀, w ≠ .ignored τ₀) ∧ (∀ b, w ≠ .bot b) ∧ (∀ ℓ τ₀, w ≠ .loanMut ℓ τ₀)) :
    ∀ (τ : SymTy) (v_llbc : LLBCVal),
      OwnValLoanFrac env L Γ Γ_symB S γt F w (ovsStripPatternsCore τ) v_llbc ⊢@{IProp GF} OwnValLoanFrac env L Γ Γ_symB S γt F w τ v_llbc
  | .pattern base pat, v_llbc =>
    have hnot : ∀ t ℓ σ snap, w ≠ .bot t ∧ w ≠ .loanMut ℓ t ∧ w ≠ .ignored t ∧
        w ≠ .sym σ t ∧ w ≠ .symB σ t ∧ w ≠ .loanShr ℓ snap := fun t ℓ σ snap =>
      ⟨hw.2.2.2.1 t, hw.2.2.2.2 ℓ t, hw.2.2.1 t, (hw.1 σ t).1, (hw.1 σ t).2, hw.2.1 ℓ snap⟩
    (ownValLoanFrac_stripPatterns_mpr w hw base v_llbc).trans (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F w base pat v_llbc hnot).2
  | .scalar _, _ | .tuple _, _ | .array _ _, _ | .slice _, _ | .adt _ _ _ _ _, _ | .box _, _
  | .ref _ _ _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .traitType _ _, _ | .never, _ => .rfl

theorem ownValLoanFrac_symList_resolve_congr {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {F : BorShrFracMap} :
    ∀ (k : Nat) (σs : List SymId) (tys₁ tys₂ : List SymTy) (vs : List LLBCVal),
      σs.length = tys₁.length → tys₁.length = tys₂.length →
      (∀ i (h1 : i < tys₂.length) (h2 : i < tys₁.length), env.resolve? tys₂[i] = env.resolve? tys₁[i]) →
      OwnValLoanFracList env L Γ Γ_symB S γt F k ((σs.zip tys₁).map fun (σ', ty) => .sym σ' ty) tys₁ vs ⊢@{IProp GF}
        OwnValLoanFracList env L Γ Γ_symB S γt F k ((σs.zip tys₁).map fun (σ', ty) => .sym σ' ty) tys₂ vs := by
  intro k σs; induction σs generalizing k with
  | nil =>
    intro tys₁ tys₂ vs h1 h2 _; cases tys₁ with | cons _ _ => cases h1 | nil =>
      cases tys₂ with | cons _ _ => cases h2 | nil =>
        cases vs with | nil => exact .rfl | cons _ _ =>
          exact (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k _ [] (_ :: _) (by simp)).1.trans (by iintro %hf; cases hf)
  | cons σ σs ih =>
    intro tys₁ tys₂ vs h1 h2 hres
    cases tys₁ with | nil => cases h1 | cons ty₁ tys₁ =>
      cases tys₂ with | nil => cases h2 | cons ty₂ tys₂ =>
        cases vs with
        | nil =>
          refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k _ (ty₁ :: tys₁) [] (by simp)).1.trans (by iintro %hf; cases hf)
        | cons v vs =>
          simp only [List.zip_cons_cons, List.map_cons]
          refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k _ _ ty₁ tys₁ v vs).1.trans
            (.trans (BI.sep_mono ?_ (ih (k + 1) tys₁ tys₂ vs (Nat.succ.inj h1) (Nat.succ.inj h2)
              fun i ha hb => hres (i + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb)))
              (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k _ _ ty₂ tys₂ v vs).2)
          have hr : env.resolve? ty₂ = env.resolve? ty₁ := hres 0 (by simp) (by simp)
          unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def, hr]

theorem ownValLoanFrac_stripPatterns_mp {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {F : BorShrFracMap}
    (w : SymVal) (hw : (∀ σ τ₀, w ≠ .sym σ τ₀ ∧ w ≠ .symB σ τ₀) ∧ (∀ ℓ sn, w ≠ .loanShr ℓ sn) ∧ (∀ τ₀, w ≠ .ignored τ₀) ∧ (∀ b, w ≠ .bot b) ∧ (∀ ℓ τ₀, w ≠ .loanMut ℓ τ₀)) :
    ∀ (τ : SymTy) (v_llbc : LLBCVal),
      OwnValLoanFrac env L Γ Γ_symB S γt F w τ v_llbc ⊢@{IProp GF} OwnValLoanFrac env L Γ Γ_symB S γt F w (ovsStripPatternsCore τ) v_llbc
  | .pattern base pat, v_llbc =>
    have hnot : ∀ t ℓ σ snap, w ≠ .bot t ∧ w ≠ .loanMut ℓ t ∧ w ≠ .ignored t ∧
        w ≠ .sym σ t ∧ w ≠ .symB σ t ∧ w ≠ .loanShr ℓ snap := fun t ℓ σ snap =>
      ⟨hw.2.2.2.1 t, hw.2.2.2.2 ℓ t, hw.2.2.1 t, (hw.1 σ t).1, (hw.1 σ t).2, hw.2.1 ℓ snap⟩
    (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F w base pat v_llbc hnot).1.trans (ownValLoanFrac_stripPatterns_mp w hw base v_llbc)
  | .scalar _, _ | .tuple _, _ | .array _ _, _ | .slice _, _ | .adt _ _ _ _ _, _ | .box _, _
  | .ref _ _ _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .traitType _ _, _ | .never, _ => .rfl

private theorem ovsStripPatternsCore_ne_pattern : ∀ τ b p, ovsStripPatternsCore τ ≠ .pattern b p
  | .pattern base _, b, p => ovsStripPatternsCore_ne_pattern base b p
  | .scalar _, _, _ | .tuple _, _, _ | .array _ _, _, _ | .slice _, _, _ | .adt _ _ _ _ _, _, _ | .box _, _, _
  | .ref _ _ _, _, _ | .rawPtr _ _, _, _ | .fnDef _ _, _, _ | .fnPtr _ _, _, _ | .typeVar _, _, _ | .traitType _ _, _, _ | .never, _, _ => by
    simp [ovsStripPatternsCore]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
mutual
  /-- For plain values (`v.isPlain = true`), `EvalSymVal` is invariant under switching the symbolic state `Ω`. -/
  theorem evalSymVal_plain_congr_state {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
      {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω₁ Ω₂ : SymState} {vals : SymValEnv ctx} :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ vals v τ a → v.isPlain = true →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ vals v τ a
    | _, _, _, .bool b, _ => .bool b
    | _, _, _, .uint uty n u h, _ => .uint uty n u h
    | _, _, _, .sint ity n i h, _ => .sint ity n i h
    | _, _, _, .char c, _ => .char c
    | _, _, _, .fnDef h1 h2, _ => .fnDef h1 h2
    | _, _, _, .boxDerefPtr h1 h2, _ => .boxDerefPtr h1 h2
    | _, _, _, .sym h1 h2 h3, _ => .sym h1 h2 h3
    | _, _, _, .symSliceAsArray h1 h2 h3, _ => .symSliceAsArray h1 h2 h3
    | _, _, _, .box h1, hpl => .box (evalSymVal_plain_congr_state h1 (by simpa [SymVal.isPlain] using hpl))
    | _, _, _, .array h1 h2 h3, hpl =>
      .array h1 h2 (evalSymValList_plain_congr_state h3 fun e he => by
        simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl; exact hpl ⟨e, he⟩)
    | _, _, _, .slice h1 h2, hpl =>
      .slice h1 (evalSymValList_plain_congr_state h2 fun e he => by
        simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl; exact hpl ⟨e, he⟩)
    | _, _, _, .arrayAsSlice h1 h2, hpl =>
      .arrayAsSlice h1 (evalSymValList_plain_congr_state h2 fun e he => by
        simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl; exact hpl ⟨e, he⟩)
    | _, _, _, .sliceAsArray h1 h2 h3, hpl =>
      .sliceAsArray h1 h2 (evalSymValList_plain_congr_state h3 fun e he => by
        simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl; exact hpl ⟨e, he⟩)
    | _, _, _, .tuple h1 h2 h3, hpl =>
      .tuple (evalSymValTuple_plain_congr_state h1 fun f hf => by
        simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl; exact hpl ⟨f, hf⟩) h2 h3
    | _, _, _, .pattern h1 h2, hpl => .pattern (evalSymVal_plain_congr_state h1 hpl) h2
    | _, _, _, .structAdt h1 h2 h3, hpl =>
      .structAdt h1 (evalSymValTuple_plain_congr_state h2 fun f hf => by
        simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl; exact hpl ⟨f, hf⟩) h3
    | _, _, _, .enumAdt h1 h2 h3, hpl =>
      .enumAdt h1 (evalSymValTuple_plain_congr_state h2 fun f hf => by
        simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl; exact hpl ⟨f, hf⟩) h3
    | _, _, _, .symB _ _ _, hpl | _, _, _, .symBSliceAsArray _ _ _, hpl
    | _, _, _, .borrowMut _, hpl | _, _, _, .borrowShrLocal _ _ _ _, hpl
    | _, _, _, .borrowRes _ _ _ _, hpl | _, _, _, .borrowShrStatic _ _ _ _, hpl
    | _, _, _, .borrowShrDynStatic _ _ _ _ _, hpl | _, _, _, .loanShr _, hpl => by
      simp [SymVal.isPlain] at hpl

  private theorem evalSymValList_plain_congr_state {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
      {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω₁ Ω₂ : SymState} {vals : SymValEnv ctx} :
      ∀ {es : List SymVal} {el : SymTy} {as' : List (ctx.carrier el)},
        EvalSymValList krate opaqueAdts ctx sglobSig Ω₁ vals es el as' →
        (∀ e ∈ es, e.isPlain = true) →
        EvalSymValList krate opaqueAdts ctx sglobSig Ω₂ vals es el as'
    | _, _, _, .nil el, _ => .nil el
    | _, _, _, .cons h1 h2, hp => .cons (evalSymVal_plain_congr_state h1 (hp _ (.head _)))
        (evalSymValList_plain_congr_state h2 fun g hg => hp g (.tail _ hg))

  private theorem evalSymValTuple_plain_congr_state {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
      {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω₁ Ω₂ : SymState} {vals : SymValEnv ctx} :
      ∀ {fs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₁ vals fs τs tup →
        (∀ f ∈ fs, f.isPlain = true) →
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₂ vals fs τs tup
    | _, _, _, .nil, _ => .nil
    | _, _, _, .single h1, hp => .single (evalSymVal_plain_congr_state h1 (hp _ (.head _)))
    | _, _, _, .cons h1 h2, hp => .cons (evalSymVal_plain_congr_state h1 (hp _ (.head _)))
        (evalSymValTuple_plain_congr_state h2 fun g hg => hp g (.tail _ hg))
end

private theorem eqUpToErasedRegions_symm {τ₁ τ₂ : SymTy} (h : τ₁.eqUpToErasedRegions τ₂ = true) :
    τ₂.eqUpToErasedRegions τ₁ = true :=
  (eqUpToErasedRegions_iff τ₂ τ₁).mpr ((eqUpToErasedRegions_iff τ₁ τ₂).mp h).symm

private theorem eqUpToErasedRegions_scalar_right {t₁ : SymTy} {s : ScalarTy}
    (h : t₁.eqUpToErasedRegions (.scalar s) = true) : t₁ = .scalar s := by
  have he := (eqUpToErasedRegions_iff t₁ (.scalar s)).mp h
  cases t₁ <;> simp [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at he; subst he; rfl

private theorem eqUpToErasedRegions_fnDef_right {t₁ : SymTy} {fp : FnPtr} {rs : List RegionVar}
    (h : t₁.eqUpToErasedRegions (.fnDef fp rs) = true) : ∃ fp' rs', t₁ = .fnDef fp' rs' := by
  have he := (eqUpToErasedRegions_iff t₁ (.fnDef fp rs)).mp h
  cases t₁ <;> simp [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at he; exact ⟨_, _, rfl⟩

private theorem eqUpToErasedRegions_box_right {t₁ i₂ : SymTy} (h : t₁.eqUpToErasedRegions (.box i₂) = true) :
    ∃ i₁, t₁ = .box i₁ ∧ i₁.eqUpToErasedRegions i₂ = true := by
  have he := (eqUpToErasedRegions_iff t₁ (.box i₂)).mp h
  cases t₁ <;> simp [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at he
  exact ⟨_, rfl, (eqUpToErasedRegions_iff _ _).mpr he⟩

private theorem eqUpToErasedRegions_array_right {t₁ el₂ : SymTy} {n : Nat} (h : t₁.eqUpToErasedRegions (.array el₂ n) = true) :
    ∃ el₁, t₁ = .array el₁ n ∧ el₁.eqUpToErasedRegions el₂ = true := by
  have he := (eqUpToErasedRegions_iff t₁ (.array el₂ n)).mp h
  cases t₁ <;> simp [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at he
  exact ⟨_, he.2 ▸ rfl, (eqUpToErasedRegions_iff _ _).mpr he.1⟩

private theorem eqUpToErasedRegions_slice_right {t₁ el₂ : SymTy} (h : t₁.eqUpToErasedRegions (.slice el₂) = true) :
    ∃ el₁, t₁ = .slice el₁ ∧ el₁.eqUpToErasedRegions el₂ = true := by
  have he := (eqUpToErasedRegions_iff t₁ (.slice el₂)).mp h
  cases t₁ <;> simp [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at he
  exact ⟨_, rfl, (eqUpToErasedRegions_iff _ _).mpr he⟩

private theorem eqUpToErasedRegions_tuple_right {t₁ : SymTy} {ts₂ : List SymTy} (h : t₁.eqUpToErasedRegions (.tuple ts₂) = true) :
    ∃ ts₁, t₁ = .tuple ts₁ ∧ ts₁.length = ts₂.length ∧ ∀ i (h1 : i < ts₁.length) (h2 : i < ts₂.length), ts₁[i].eqUpToErasedRegions ts₂[i] = true := by
  have he := (eqUpToErasedRegions_iff t₁ (.tuple ts₂)).mp h
  cases t₁ <;> simp [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at he
  obtain ⟨hl, hmem⟩ := eqUpToErasedRegions_tuple_inv h; exact ⟨_, rfl, hl, hmem⟩

private theorem eqUpToErasedRegions_adt_right {t₁ : SymTy} {id : TypeDeclId} {rs₂ : List RegionVar} {ts₂ : List SymTy} {cs : List Int} {trs₂ : List SymTraitRef}
    (h : t₁.eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true) :
    ∃ rs₁ ts₁ trs₁, t₁ = .adt id rs₁ ts₁ cs trs₁ ∧ (SymTy.adt id rs₁ ts₁ cs trs₁).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true := by
  have he := (eqUpToErasedRegions_iff t₁ (.adt id rs₂ ts₂ cs trs₂)).mp h
  cases t₁ with
  | adt id₁ rs₁ ts₁ cs₁ trs₁ => obtain ⟨rfl, rfl, heq⟩ := eqUpToErasedRegions_adt_inv h; exact ⟨rs₁, ts₁, trs₁, rfl, heq⟩
  | _ => simp [EqUpToRegions, SymTy.eraseAllRegions, SymTy.substRegion] at he

/-- Phase-2 plain-type alignment over `(ovsStripPatternsCore τ₁).eqUpToErasedRegions (ovsStripPatternsCore τ₂) = true`
    without `symValNoSlice`, `symTyNoSlice`, or `τ₁.hasBorrows = false` restrictions (`[P1-B107-4]`). -/
theorem ownValLoanFrac_plain_align_of_coh {sc : CharonStateCtx T GF Eff pc krate fd} (hbcoh : ExpandSymBEnvCoherent sc)
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {v : SymVal} {τ₁ τ₂ : SymTy} {F : BorShrFracMap} {v_llbc : LLBCVal} :
    v.isPlain = true → boxDerefPtrPlacesInVal v = [] →
    (ovsStripPatternsCore τ₁).eqUpToErasedRegions (ovsStripPatternsCore τ₂) = true →
    ((∀ σ τ', v ≠ .sym σ τ') ∨ τ₁.eqUpToErasedRegions τ₂ = true) →
    OwnValLoanFrac sc.env L Γ Γ_symB S γt F v τ₂ v_llbc ⊢@{IProp GF}
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F v τ₁ v_llbc := by
  have hlist_same :
      ∀ (fs : List SymVal),
        (∀ f ∈ fs, ∀ (τ₁ τ₂ : SymTy) (F : BorShrFracMap) (v_llbc : LLBCVal),
          f.isPlain = true → boxDerefPtrPlacesInVal f = [] →
          (ovsStripPatternsCore τ₁).eqUpToErasedRegions (ovsStripPatternsCore τ₂) = true →
          ((∀ σ τ', f ≠ .sym σ τ') ∨ τ₁.eqUpToErasedRegions τ₂ = true) →
          OwnValLoanFrac sc.env L Γ Γ_symB S γt F f τ₂ v_llbc ⊢@{IProp GF}
            OwnValLoanFrac sc.env L Γ Γ_symB S γt F f τ₁ v_llbc) →
        ∀ (F : BorShrFracMap) (k : Nat) (τs₁ τs₂ : List SymTy) (vs : List LLBCVal),
          (∀ f ∈ fs, f.isPlain = true ∧ boxDerefPtrPlacesInVal f = []) →
          τs₁.length = τs₂.length →
          (∀ i (h1 : i < τs₁.length) (h2 : i < τs₂.length), τs₁[i].eqUpToErasedRegions τs₂[i] = true) →
          OwnValLoanFracList sc.env L Γ Γ_symB S γt F k fs τs₂ vs ⊢@{IProp GF}
            OwnValLoanFracList sc.env L Γ Γ_symB S γt F k fs τs₁ vs := by
    intro fs ih_f; induction fs with
    | nil =>
      intro F k τs₁ τs₂ vs _ hlen _
      cases τs₁ with
      | cons _ _ => cases τs₂ with | nil => cases hlen | cons _ _ =>
        cases vs <;> (refine (OwnValLoanFracList_mismatch_len_false sc.env L Γ Γ_symB S γt F k [] (_ :: _) _ (by simp)).1.trans (by iintro %hf; cases hf))
      | nil => cases τs₂ with | cons _ _ => cases hlen | nil => exact .rfl
    | cons f fs ih =>
      intro F k τs₁ τs₂ vs hok hlen heqs
      cases τs₁ with
      | nil =>
        cases τs₂ with | cons _ _ => cases hlen | nil => exact .rfl
      | cons t₁ ts₁ =>
        cases τs₂ with | nil => cases hlen | cons t₂ ts₂ =>
          cases vs with
          | nil =>
            refine (OwnValLoanFracList_mismatch_len_false sc.env L Γ Γ_symB S γt F k (f :: fs) (t₂ :: ts₂) [] (by simp)).1.trans (by iintro %hf; cases hf)
          | cons v₀ vs =>
            refine (OwnValLoanFracList_cons_iff sc.env L Γ Γ_symB S γt F k f fs t₂ ts₂ v₀ vs).1.trans ?_
            refine .trans (BI.sep_mono
              (ih_f f (.head _) t₁ t₂ (F.atIdx k) v₀ (hok f (.head _)).1 (hok f (.head _)).2
                (eqUpToErasedRegions_stripPatterns_cong (heqs 0 (by simp) (by simp)))
                (Or.inr (heqs 0 (by simp) (by simp))))
              (ih (fun g hg => ih_f g (.tail _ hg)) F (k + 1) ts₁ ts₂ vs (fun g hg => hok g (.tail _ hg))
                (Nat.succ.inj hlen) fun i h1 h2 => heqs (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))) ?_
            exact (OwnValLoanFracList_cons_iff sc.env L Γ Γ_symB S γt F k f fs t₁ ts₁ v₀ vs).2
  have hmain : ∀ v (τ₁ τ₂ : SymTy) (F : BorShrFracMap) (v_llbc : LLBCVal),
      v.isPlain = true → boxDerefPtrPlacesInVal v = [] →
      (ovsStripPatternsCore τ₁).eqUpToErasedRegions (ovsStripPatternsCore τ₂) = true →
      ((∀ σ τ', v ≠ .sym σ τ') ∨ τ₁.eqUpToErasedRegions τ₂ = true) →
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F v τ₂ v_llbc ⊢@{IProp GF}
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F v τ₁ v_llbc := by
    intro v; induction v using SymVal.ind with
    | bool b =>
      intro τ₁ τ₂ F v_llbc _ _ heq _
      refine (ownValLoanFrac_stripPatterns_mp (.bool b) (by simp) τ₂ v_llbc).trans
        (.trans ?_ (ownValLoanFrac_stripPatterns_mpr (.bool b) (by simp) τ₁ v_llbc))
      cases h2 : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h2 (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | scalar sc₀ => cases sc₀ with | Bool => rw [h2] at heq; rw [eqUpToErasedRegions_scalar_right heq] | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | int it n =>
      intro τ₁ τ₂ F v_llbc _ _ heq _
      refine (ownValLoanFrac_stripPatterns_mp (.int it n) (by simp) τ₂ v_llbc).trans
        (.trans ?_ (ownValLoanFrac_stripPatterns_mpr (.int it n) (by simp) τ₁ v_llbc))
      cases h2 : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h2 (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | scalar sc₀ => cases sc₀ with | Integer it' => rw [h2] at heq; rw [eqUpToErasedRegions_scalar_right heq] | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | char c =>
      intro τ₁ τ₂ F v_llbc _ _ heq _
      refine (ownValLoanFrac_stripPatterns_mp (.char c) (by simp) τ₂ v_llbc).trans
        (.trans ?_ (ownValLoanFrac_stripPatterns_mpr (.char c) (by simp) τ₁ v_llbc))
      cases h2 : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h2 (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | scalar sc₀ => cases sc₀ with | Char => rw [h2] at heq; rw [eqUpToErasedRegions_scalar_right heq] | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | fnDef fp =>
      intro τ₁ τ₂ F v_llbc _ _ heq _
      refine (ownValLoanFrac_stripPatterns_mp (.fnDef fp) (by simp) τ₂ v_llbc).trans ?_
      refine .trans ?_ (ownValLoanFrac_stripPatterns_mpr (.fnDef fp) (by simp) τ₁ v_llbc)
      cases h2 : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h2 (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | fnDef fp' rs' =>
        rw [h2] at heq; obtain ⟨fp'', rs'', h1⟩ := eqUpToErasedRegions_fnDef_right heq
        rw [h1]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | boxDerefPtr _ _ => intro _ _ _ _ _ hnbd _ _; simp [boxDerefPtrPlacesInVal] at hnbd
    | sym σ τ' =>
      intro τ₁ τ₂ F v_llbc _ _ _ hsym_eq
      rcases hsym_eq with hns | heq_raw
      · exact absurd rfl (hns σ τ')
      · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
        rw [hbcoh.hEraseRes heq_raw]
    | box inner ih =>
      intro τ₁ τ₂ F v_llbc hpl hnbd heq _
      refine (ownValLoanFrac_stripPatterns_mp (.box inner) (by simp) τ₂ v_llbc).trans ?_
      refine .trans ?_ (ownValLoanFrac_stripPatterns_mpr (.box inner) (by simp) τ₁ v_llbc)
      cases h2 : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h2 (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | box inner₂ =>
        rw [h2] at heq; obtain ⟨inner₁, h1, heqi⟩ := eqUpToErasedRegions_box_right heq; rw [h1]
        cases v_llbc with
        | box p_heap inner_v =>
          exact (OwnValLoanFrac_box_iff sc.env L Γ Γ_symB S γt F inner inner₂ p_heap inner_v).1.trans
            ((ih inner₁ inner₂ F.atInner inner_v (by simpa [SymVal.isPlain] using hpl) (by simpa [boxDerefPtrPlacesInVal] using hnbd)
              (eqUpToErasedRegions_stripPatterns_cong heqi) (Or.inr heqi)).trans
              (OwnValLoanFrac_box_iff sc.env L Γ Γ_symB S γt F inner inner₁ p_heap inner_v).2)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | array el es ih =>
      intro τ₁ τ₂ F v_llbc hpl hnbd heq _
      refine (ownValLoanFrac_stripPatterns_mp (.array el es) (by simp) τ₂ v_llbc).trans ?_
      refine .trans ?_ (ownValLoanFrac_stripPatterns_mpr (.array el es) (by simp) τ₁ v_llbc)
      cases h2 : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h2 (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | array el₂ len =>
        rw [h2] at heq; obtain ⟨el₁, h1, heqe⟩ := eqUpToErasedRegions_array_right heq; rw [h1]
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_array_iff sc.env L Γ Γ_symB S γt F el el₂ es len vs).1.trans ?_
          iintro ⟨%hlens, Hlist⟩
          iapply (OwnValLoanFrac_array_iff sc.env L Γ Γ_symB S γt F el el₁ es len vs).2
          isplitr; · { ipureintro; exact hlens }
          iapply (hlist_same es ih F 0 (List.replicate es.length el₁) (List.replicate es.length el₂) vs
            (fun e he => ⟨by simp [SymVal.isPlain] at hpl; exact hpl e he,
              by simp [boxDerefPtrPlacesInVal] at hnbd; exact hnbd e he⟩)
            (by simp) fun i _ _ => by simp [heqe])
          iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | slice el es ih =>
      intro τ₁ τ₂ F v_llbc hpl hnbd heq _
      refine (ownValLoanFrac_stripPatterns_mp (.slice el es) (by simp) τ₂ v_llbc).trans ?_
      refine .trans ?_ (ownValLoanFrac_stripPatterns_mpr (.slice el es) (by simp) τ₁ v_llbc)
      have hok : ∀ e ∈ es, e.isPlain = true ∧ boxDerefPtrPlacesInVal e = [] := fun e he =>
        ⟨by simp [SymVal.isPlain] at hpl; exact hpl e he,
         by simp [boxDerefPtrPlacesInVal] at hnbd; exact hnbd e he⟩
      cases h2 : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h2 (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | slice el₂ =>
        rw [h2] at heq; obtain ⟨el₁, h1, heqe⟩ := eqUpToErasedRegions_slice_right heq; rw [h1]
        cases v_llbc with
        | slice vs =>
          refine (OwnValLoanFrac_slice_iff sc.env L Γ Γ_symB S γt F el el₂ es vs).1.trans ?_
          iintro ⟨%hlen, Hlist⟩
          iapply (OwnValLoanFrac_slice_iff sc.env L Γ Γ_symB S γt F el el₁ es vs).2
          isplitr; · { ipureintro; exact hlen }
          iapply (hlist_same es ih F 0 (List.replicate es.length el₁) (List.replicate es.length el₂) vs hok (by simp) fun i _ _ => by simp [heqe])
          iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | array el₂ len =>
        rw [h2] at heq; obtain ⟨el₁, h1, heqe⟩ := eqUpToErasedRegions_array_right heq; rw [h1]
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_slice_at_array_iff sc.env L Γ Γ_symB S γt F el el₂ es len vs).1.trans ?_
          iintro ⟨%hlens, Hlist⟩
          iapply (OwnValLoanFrac_slice_at_array_iff sc.env L Γ Γ_symB S γt F el el₁ es len vs).2
          isplitr; · { ipureintro; exact hlens }
          iapply (hlist_same es ih F 0 (List.replicate es.length el₁) (List.replicate es.length el₂) vs hok (by simp) fun i _ _ => by simp [heqe])
          iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | tuple fs ih =>
      intro τ₁ τ₂ F v_llbc hpl hnbd heq _
      refine (ownValLoanFrac_stripPatterns_mp (.tuple fs) (by simp) τ₂ v_llbc).trans ?_
      refine .trans ?_ (ownValLoanFrac_stripPatterns_mpr (.tuple fs) (by simp) τ₁ v_llbc)
      have hok : ∀ f ∈ fs, f.isPlain = true ∧ boxDerefPtrPlacesInVal f = [] := fun f hf =>
        ⟨by simp [SymVal.isPlain] at hpl; exact hpl f hf,
         by simp [boxDerefPtrPlacesInVal] at hnbd; exact hnbd f hf⟩
      cases h2 : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h2 (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | tuple τs₂ =>
        rw [h2] at heq; obtain ⟨τs₁, h1, hlen, heqs⟩ := eqUpToErasedRegions_tuple_right heq; rw [h1]
        cases v_llbc with
        | tuple lvs =>
          refine (OwnValLoanFrac_tuple_iff sc.env L Γ Γ_symB S γt F fs τs₂ lvs).1.trans ?_
          iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
          iapply (OwnValLoanFrac_tuple_iff sc.env L Γ Γ_symB S γt F fs τs₁ lvs).2
          isplitr; · { ipureintro; exact ⟨hl1.trans hlen.symm, hl2⟩ }
          iapply (hlist_same fs ih F 0 τs₁ τs₂ lvs hok hlen heqs); iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | adt id rs₂ ts₂ cs trs₂ =>
        rw [h2] at heq; obtain ⟨rs₁, ts₁, trs₁, h1, heq_adt⟩ := eqUpToErasedRegions_adt_right heq; rw [h1]
        have hst_eq := structFieldSymTys?_eqUpToErasedRegions (krateEnv := sc.env.krate) heq_adt
        cases v_llbc with
        | tuple lvs =>
          cases hst2 : structFieldSymTys? sc.env.krate id rs₂ ts₂ cs trs₂ with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hst2]; iintro %hf; cases hf
          | some fTys₂ =>
            rw [hst2] at hst_eq
            cases hst1 : structFieldSymTys? sc.env.krate id rs₁ ts₁ cs trs₁ with
            | none => simp [hst1] at hst_eq
            | some fTys₁ =>
              rw [hst1] at hst_eq; obtain ⟨hlen, heqs⟩ := hst_eq
              refine (OwnValLoanFrac_struct_iff sc.env L Γ Γ_symB S γt F fs id rs₂ ts₂ cs trs₂ lvs hst2).1.trans ?_
              iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
              iapply (OwnValLoanFrac_struct_iff sc.env L Γ Γ_symB S γt F fs id rs₁ ts₁ cs trs₁ lvs hst1).2
              isplitr; · { ipureintro; exact ⟨hl1.trans hlen.symm, hl2⟩ }
              iapply (hlist_same fs ih F 0 fTys₁ fTys₂ lvs hok hlen heqs); iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | variant id vid disc fs ih =>
      intro τ₁ τ₂ F v_llbc hpl hnbd heq _
      refine (ownValLoanFrac_stripPatterns_mp (.variant id vid disc fs) (by simp) τ₂ v_llbc).trans ?_
      refine .trans ?_ (ownValLoanFrac_stripPatterns_mpr (.variant id vid disc fs) (by simp) τ₁ v_llbc)
      have hok : ∀ f ∈ fs, f.isPlain = true ∧ boxDerefPtrPlacesInVal f = [] := fun f hf =>
        ⟨by simp [SymVal.isPlain] at hpl; exact hpl f hf,
         by simp [boxDerefPtrPlacesInVal] at hnbd; exact hnbd f hf⟩
      cases h2 : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h2 (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | adt id' rs₂ ts₂ cs trs₂ =>
        rw [h2] at heq; obtain ⟨rs₁, ts₁, trs₁, h1, heq_adt⟩ := eqUpToErasedRegions_adt_right heq; rw [h1]
        cases v_llbc with
        | variant d' lvs =>
          by_cases hc : id = id' ∧ disc = d'
          · rcases hc with ⟨rfl, rfl⟩
            have hen_eq := enumVariantFieldSymTys?_eqUpToErasedRegions (krateEnv := sc.env.krate) (vid := vid) (disc := disc) heq_adt
            cases hen2 : enumVariantFieldSymTys? sc.env.krate id vid disc rs₂ ts₂ cs trs₂ with
            | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen2]; iintro %hf; cases hf
            | some vTys₂ =>
              rw [hen2] at hen_eq
              cases hen1 : enumVariantFieldSymTys? sc.env.krate id vid disc rs₁ ts₁ cs trs₁ with
              | none => simp [hen1] at hen_eq
              | some vTys₁ =>
                rw [hen1] at hen_eq; obtain ⟨hlen, heqs⟩ := hen_eq
                refine (OwnValLoanFrac_variant_iff sc.env L Γ Γ_symB S γt F id vid disc fs rs₂ ts₂ cs trs₂ lvs hen2).1.trans ?_
                iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
                iapply (OwnValLoanFrac_variant_iff sc.env L Γ Γ_symB S γt F id vid disc fs rs₁ ts₁ cs trs₁ lvs hen1).2
                isplitr; · { ipureintro; exact ⟨hl1.trans hlen.symm, hl2⟩ }
                iapply (hlist_same fs ih F 0 vTys₁ vTys₂ lvs hok hlen heqs); iexact Hlist
          · have hf0 : (id == id' && disc == d') = false := by
              rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
              by_cases h1' : id = id'
              · right; exact fun h2' => hc ⟨h1', h2'⟩
              · left; exact h1'
            unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hf0]; iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => intro _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  exact hmain v τ₁ τ₂ F v_llbc

/-- Bridge a plain `EvalSymVal ... Ω_eval vals_symB v τ₁ a₁` and `OwnValLoanFrac ... v τ₂ v_llbc` directly
    to `(a_hi : H.HiTy)` using `SymBindingCoherent ... Γ vals_symB` (bypassing `SymStateContainsEnvSymTy`
    for retired `.sym` leaves inside `Γ_symB` entries, `[P1-B107-4]`). -/
theorem ownValLoanFrac_plain_evalSymVal_to_hiOwnRel_of_coh
    {sc : CharonStateCtx T GF Eff pc krate fd} (hbcoh : ExpandSymBEnvCoherent sc)
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω Ω_eval : SymState} {env_exec : SymExecEnv sc.ctx} {vals_symB : SymValEnv sc.ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {v : SymVal} {τ₁ τ₂ : SymTy} {a₁ : sc.ctx.carrier τ₁} {F : BorShrFracMap} {v_llbc : LLBCVal}
    {H : HiTyRel T GF Eff pc}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    (hBind : ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymBindingCoherent sc.env sc.ctx sc.bridge Γ vals_symB σ₀ τ₀)
    (hres : sc.env.resolve? τ₁ = some H)
    (hev : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_eval vals_symB v τ₁ a₁)
    (hpl : v.isPlain = true) (hnbd : boxDerefPtrPlacesInVal v = [])
    (heq_ty : (ovsStripPatternsCore τ₁).eqUpToErasedRegions (ovsStripPatternsCore τ₂) = true)
    (hsym_eq : (∀ σ τ', v ≠ .sym σ τ') ∨ τ₁.eqUpToErasedRegions τ₂ = true) :
    OwnValLoanFrac sc.env L Γ Γ_symB S γt F v τ₂ v_llbc ⊢@{IProp GF}
      ∃ a_hi : H.HiTy, ⌜sc.bridge.rel τ₁ H hres a₁ a_hi⌝ ∗ H.ownRel γt a_hi v_llbc := by
  have hno_br : ∀ ℓ, v.containsBorrowShrRes ℓ = false := fun ℓ => by
    clear hcoh hBind hev hnbd heq_ty hsym_eq
    induction v using SymVal.ind with
    | borrowShr _ _ | borrowRes _ _ => simp [SymVal.isPlain] at hpl
    | box _ ih => simp [SymVal.isPlain] at hpl; simpa [SymVal.containsBorrowShrRes] using ih hpl
    | borrowMut _ _ _ | loanShr _ _ _ => simp [SymVal.isPlain] at hpl
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.isPlain, List.all_eq_true] at hpl
      simp only [SymVal.containsBorrowShrRes, List.any_eq_false]; intro ⟨f, hf⟩ _; exact Bool.eq_false_iff.mp (ih f hf (hpl ⟨f, hf⟩ (List.mem_attach _ _)))
    | _ => simp [SymVal.containsBorrowShrRes]
  have hno_syB : ∀ s₀ τ₀, ¬ symValContainsSymBTy s₀ τ₀ v := fun s₀ τ₀ hs => by
    clear hcoh hBind hev hnbd heq_ty hsym_eq hno_br
    induction hs with
    | symB => simp [SymVal.isPlain] at hpl
    | box _ ih => simp only [SymVal.isPlain] at hpl; exact ih hpl
    | borrowMut _ _ | loanShr _ _ => simp [SymVal.isPlain] at hpl
    | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
      simp only [SymVal.isPlain, List.all_eq_true] at hpl
      exact ih (hpl ⟨_, hf⟩ (List.mem_attach _ _))
  have hno_syB_b : ∀ s₀, v.containsSymB s₀ = false := fun s₀ =>
    Bool.eq_false_iff.mpr fun hc => by
      have : ∃ τ₀, symValContainsSymBTy s₀ τ₀ v := by
        clear hcoh hBind hev heq_ty hsym_eq hno_br hno_syB hpl hnbd
        induction v using SymVal.ind with
        | symB _ τ => simp only [SymVal.containsSymB, beq_iff_eq] at hc; subst hc; exact ⟨τ, .symB⟩
        | box _ ih => exact (ih (by simpa [SymVal.containsSymB] using hc)).imp fun _ h => .box h
        | borrowMut _ _ ih => exact (ih (by simpa [SymVal.containsSymB] using hc)).imp fun _ h => .borrowMut h
        | loanShr _ _ ih => exact (ih (by simpa [SymVal.containsSymB] using hc)).imp fun _ h => .loanShr h
        | tuple fs ih =>
          simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
          obtain ⟨f, hf, hcf⟩ := hc; obtain ⟨τ, hτ⟩ := ih f hf hcf; exact ⟨τ, .tuple hf hτ⟩
        | variant _ _ _ fs ih =>
          simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
          obtain ⟨f, hf, hcf⟩ := hc; obtain ⟨τ, hτ⟩ := ih f hf hcf; exact ⟨τ, .variant hf hτ⟩
        | array _ fs ih =>
          simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
          obtain ⟨f, hf, hcf⟩ := hc; obtain ⟨τ, hτ⟩ := ih f hf hcf; exact ⟨τ, .array hf hτ⟩
        | slice _ fs ih =>
          simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
          obtain ⟨f, hf, hcf⟩ := hc; obtain ⟨τ, hτ⟩ := ih f hf hcf; exact ⟨τ, .slice hf hτ⟩
        | _ => simp [SymVal.containsSymB] at hc
      obtain ⟨τ₀, hτ⟩ := this; exact hno_syB s₀ τ₀ hτ
  have hno_shrTy : ∀ ℓ ty_b, ¬ symValContainsBorrowShrTy ℓ ty_b v := fun ℓ ty_b hs => by
    have h1 : v.containsBorrowShrRes ℓ = true := by
      clear hcoh hBind hev heq_ty hsym_eq hno_br hno_syB hno_syB_b hpl hnbd
      induction hs with
      | borrowShr => simp [SymVal.containsBorrowShrRes]
      | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsBorrowShrRes] using ih
      | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, hf, ih⟩
    rw [hno_br ℓ] at h1; cases h1
  have hno_resTy : ∀ ℓ ty_b, ¬ symValContainsBorrowResTy ℓ ty_b v := fun ℓ ty_b hs => by
    have h1 := SymVal.containsBorrowShrRes_of_containsBorrowRes (containsBorrowRes_eq_true_iff_exists_ty.mpr ⟨ty_b, hs⟩)
    rw [hno_br ℓ] at h1; cases h1
  have hno_loanShr : ∀ (ℓ : LLBC.Loan) (sn : SymVal) (C : SymValCtx), C.extract? v ≠ some (.loanShr ℓ sn) := fun ℓ sn C hex => by
    have hpl_plug : (C.plug (.loanShr ℓ sn)).isPlain = false := by
      clear hex; induction C with
      | hole => simp [SymValCtx.plug, SymVal.isPlain]
      | box _ ih => simpa [SymValCtx.plug, SymVal.isPlain] using ih
      | borrowMut _ _ | loanShr _ _ => simp [SymValCtx.plug, SymVal.isPlain]
      | tuple _ inner _ ih | variant _ _ _ _ inner _ ih | array _ _ inner _ ih | slice _ _ inner _ ih =>
        rw [SymValCtx.plug, SymVal.isPlain, List.all_eq_false]
        exact ⟨⟨inner.plug (.loanShr ℓ sn), by simp⟩, List.mem_attach _ _, by simpa using ih⟩
    rw [SymValCtx.extract?_eq_some_iff.mp hex] at hpl; rw [hpl_plug] at hpl; cases hpl
  let Ω_sub : SymState := { SymState.empty.setLocal 0 (.live v) with staticLoans := Ω.staticLoans }
  let env_sub : SymExecEnv sc.ctx :=
    { vals := vals_symB, backs := env_exec.backs, innerOrigin := env_exec.innerOrigin, usedOrigins := env_exec.usedOrigins }
  have hgetL_sub : ∀ x v', Ω_sub.getLocal? x = some (.live v') → x = 0 ∧ v' = v := fun x v' hx => by
    have hx_s : (SymState.empty.setLocal 0 (.live v)).getLocal? x = some (.live v') := hx
    by_cases hx0 : x = 0
    · subst hx0; rw [SymState.getLocal?_setLocal_self] at hx_s
      injection hx_s with h1; injection h1 with h2; exact ⟨rfl, h2.symm⟩
    · rw [SymState.getLocal?_setLocal_ne SymState.empty (.live v) (Ne.symm hx0)] at hx_s
      simp [SymState.empty, SymState.getLocal?] at hx_s
  have hcoh_sub : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω_sub Γ Γ_symB S L env_sub vals_symB ∅ :=
    { staticSigValid := hcoh.staticSigValid
      staticLoansWf := hcoh.staticLoansWf
      symCoherent := fun σ₀ τ₀ hc => by
        rcases hc with ⟨x, w, hx, hm⟩ | ⟨u, _, hu, _⟩ | ⟨A, hA, _⟩
        · obtain ⟨_, rfl⟩ := hgetL_sub x w hx; exact hBind σ₀ τ₀ hm
        · simp [Ω_sub, SymState.getAnon?, SymState.empty, SymState.setLocal] at hu
        · cases hA
      symBCoherent := fun σ₀ τ₀ hc => by
        exfalso; rcases hc with ⟨x, w, hx, hm⟩ | ⟨u, _, hu, _⟩ | ⟨A, hA, _⟩
        · obtain ⟨_, rfl⟩ := hgetL_sub x w hx; exact hno_syB σ₀ τ₀ hm
        · simp [Ω_sub, SymState.getAnon?, SymState.empty, SymState.setLocal] at hu
        · cases hA
      symBPlainSymCoherent := fun σ_b _ _ _ hc => by
        exfalso; rcases hc with ⟨x, w, hx, hm⟩ | ⟨u, _, hu, _⟩ | ⟨A, hA, _⟩
        · obtain ⟨_, rfl⟩ := hgetL_sub x w hx; rw [hno_syB_b σ_b] at hm; cases hm
        · simp [Ω_sub, SymState.getAnon?, SymState.empty, SymState.setLocal] at hu
        · cases hA
      symBInnerCoherent := fun σ_b _ hc => by
        exfalso; rcases hc with ⟨x, w, hx, hm⟩ | ⟨u, _, hu, _⟩ | ⟨A, hA, _⟩
        · obtain ⟨_, rfl⟩ := hgetL_sub x w hx; rw [hno_syB_b σ_b] at hm; cases hm
        · simp [Ω_sub, SymState.getAnon?, SymState.empty, SymState.setLocal] at hu
        · cases hA
      pinCoherent := fun ℓ_r sn _ _ _ _ ⟨h, hr⟩ => by
        exfalso; cases h with
        | localHole x C =>
          simp only [SymHole.read?] at hr; cases hx : Ω_sub.getLocal? x with | none => simp [hx] at hr | some sl =>
            cases sl with | dead _ => simp [hx] at hr | live w =>
              rw [hx] at hr; obtain ⟨_, rfl⟩ := hgetL_sub x w hx; exact hno_loanShr ℓ_r sn C hr
        | anonHole u C => simp [SymHole.read?, Ω_sub, SymState.getAnon?, SymState.empty, SymState.setLocal] at hr
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ ty_b _ hl => by
        exfalso; rcases hl with ⟨x, w, hx, hm⟩ | ⟨u, _, hu, _⟩ | ⟨A, hA, _⟩
        · obtain ⟨_, rfl⟩ := hgetL_sub x w hx; exact hno_shrTy ℓ ty_b hm
        · simp [Ω_sub, SymState.getAnon?, SymState.empty, SymState.setLocal] at hu
        · cases hA
      resLoanSnapEval := fun ℓ ty_b _ hl => by
        exfalso; rcases hl with ⟨x, w, hx, hm⟩ | ⟨u, _, hu, _⟩
        · obtain ⟨_, rfl⟩ := hgetL_sub x w hx; exact hno_resTy ℓ ty_b hm
        · simp [Ω_sub, SymState.getAnon?, SymState.empty, SymState.setLocal] at hu }
  have hev_sub : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_sub env_sub.vals v τ₁ a₁ :=
    evalSymVal_plain_congr_state hev hpl
  refine (ownValLoanFrac_plain_align_of_coh hbcoh hpl hnbd heq_ty hsym_eq).trans ?_
  refine OwnValLoanFrac_evalSymVal_to_hiOwnRel sc.opaqueAdts sc.env sc.ctx sc.bridge hbcoh.adtCoh
    sc.sglob sc.sglobSig Ω_sub Γ Γ_symB S L env_sub γt hcoh_sub
    hbcoh.hEraseRes hbcoh.hEraseCoh hbcoh.hPatternTy hbcoh.hTupResolves hbcoh.hStructResolves hbcoh.hEnumResolves
    hev_sub hpl hnbd (fun σ₀ τ₀ hs => Or.inl ⟨0, v, SymState.getLocal?_setLocal_self SymState.empty 0 (.live v), hs⟩)
    F v_llbc hres

theorem boxDerefPtrCoherence_congr_abs (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId) (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    {Ω₁ Ω₂ : SymState} (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₁ ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₂ := by
  have hres : ∀ {bp hb}, ResolvePlace Ω₁ bp hb → ResolvePlace Ω₂ bp hb := fun h => by
    induction h with
    | loc h => exact .loc (by simpa [SymState.getLocal?, hloc] using h)
    | fieldTuple _ hr hf ih => exact .fieldTuple ih (by cases ‹SymHole› <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hr ⊢ <;> exact hr) hf
    | fieldVariant _ hr hf ih => exact .fieldVariant ih (by cases ‹SymHole› <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hr ⊢ <;> exact hr) hf
    | indexArray _ hr hi ih => exact .indexArray ih (by cases ‹SymHole› <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hr ⊢ <;> exact hr) hi
    | indexSlice _ hr hi ih => exact .indexSlice ih (by cases ‹SymHole› <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hr ⊢ <;> exact hr) hi
    | derefMut _ hr ih => exact .derefMut ih (by cases ‹SymHole› <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hr ⊢ <;> exact hr)
    | derefBox _ hr ih => exact .derefBox ih (by cases ‹SymHole› <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hr ⊢ <;> exact hr)
    | derefBoxPtr _ hr _ hrb ih1 ih2 => exact .derefBoxPtr ih1 (by cases ‹SymHole› <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hr ⊢ <;> exact hr) ih2 (by cases ‹SymHole› <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hrb ⊢ <;> exact hrb)
  have hsub : Ω₂.allBoxDerefPtrPlaces = Ω₁.allBoxDerefPtrPlaces := by simp [SymState.allBoxDerefPtrPlaces, hloc, han]
  conv => lhs; unfold BoxDerefPtrCoherence
  iintro ⟨%hal, #Hl⟩
  iapply (BoxDerefPtrCoherence_of_preserve env (fr := fr) (fr' := fr) localPty?
    (llbcLoc := llbcLoc) (llbcAnon := llbcAnon) (llbcLoc' := llbcLoc) (llbcAnon' := llbcAnon)
    (halive' := fun bp hm => by
      obtain ⟨hb, inner, hrp, hrb⟩ := hal bp (hsub ▸ hm)
      exact ⟨hb, inner, hres hrp, by cases hb <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hrb ⊢ <;> exact hrb⟩)
    (fun bp hm => hsub ▸ hm) (fun bp hb inner p_heap inner_v _ hrp hrb hll hraw =>
      ⟨inner, inner_v, hres hrp, by cases hb <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hrb ⊢ <;> exact hrb, hll,
        fun h_src it hs => hraw h_src it (by cases h_src <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hs ⊢ <;> exact hs),
        fun _ _ _ => ⟨rfl, rfl⟩,
        fun u C hhb => by
          subst hhb; simp only [SymHole.read?] at hrb
          cases hget : Ω₁.getAnon? u with
          | none => simp [hget] at hrb | some v => simp only [SymState.getAnon?, ← han]; exact Option.isSome_iff_exists.mpr ⟨v, hget⟩⟩))
  unfold BoxDerefPtrCoherence; isplitr; · { ipureintro; exact hal }; iexact Hl

theorem projSlotTyCoherent_replaceTarget {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    {σs : List SymId} (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hw_uniq_symB : ∀ σ₀ τ₀, symValContainsSymBTy σ₀ τ₀ w → σ₀ ∈ σs)
    (hw_fun_symB : ∀ σ₀ τ₁ τ₂, symValContainsSymBTy σ₀ τ₁ w → symValContainsSymBTy σ₀ τ₂ w → τ₁ = τ₂)
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) (ht_noShr : t.insideLoanShr = false)
    (hupd : t.replaceWithVal? Ω w = some Ω₁) (hproj : ProjSlotTyCoherent Ω) :
    ProjSlotTyCoherent Ω₁ := by
  have hmem_plug : ∀ (C : SymValCtx) (v : SymVal) σ₀ τ₀,
      symValContainsSymBTy σ₀ τ₀ (C.plug v) → symValContainsSymBTy σ₀ τ₀ v ∨ symValContainsSymBTy σ₀ τ₀ (C.plug v_old) := by
    intro C v σ₀ τ₀ hm; induction C with
    | hole => exact Or.inl hm | box _ ih => cases hm with | box hcf => exact (ih hcf).imp id fun h => .box h
    | borrowMut _ _ ih => cases hm with | borrowMut hcf => exact (ih hcf).imp id fun h => .borrowMut h
    | loanShr _ _ ih => cases hm with | loanShr hcf => exact (ih hcf).imp id fun h => .loanShr h
    | tuple pre C post ih => cases hm with | tuple hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.tuple (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .tuple (by simp) h
      · exact Or.inr (.tuple (by simp [h2]) hcf)
    | variant _ _ _ pre C post ih => cases hm with | variant hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.variant (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .variant (by simp) h
      · exact Or.inr (.variant (by simp [h2]) hcf)
    | array _ pre C post ih => cases hm with | array hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.array (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .array (by simp) h
      · exact Or.inr (.array (by simp [h2]) hcf)
    | slice _ pre C post ih => cases hm with | slice hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.slice (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .slice (by simp) h
      · exact Or.inr (.slice (by simp [h2]) hcf)
  have hsymB_back : ∀ σ₀ τ₀, SymStateHasSymBTy Ω₁ σ₀ τ₀ →
      symValContainsSymBTy σ₀ τ₀ w ∨ SymStateHasSymBTy Ω σ₀ τ₀ := fun σ₀ τ₀ hs => by
    cases t with
    | symHole _ =>
      rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · rcases hs with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A, hA, e, he, hsub⟩
        · by_cases hxy : x = x₂
          · subst hxy; simp [SymState.getLocal?_setLocal_self] at hx'; subst hx'
            rcases hmem_plug C₂ w σ₀ τ₀ hm with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl ⟨x, v₀, hx, hrt ▸ h2⟩)
          · exact Or.inr (Or.inl ⟨x, v', by simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hm⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨A, hA, e, he, hsub⟩))
      · rcases hs with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A, hA, e, he, hsub⟩
        · exact Or.inr (Or.inl ⟨x, v', hx', hm⟩)
        · by_cases huv : u = u₂
          · subst huv; simp [SymState.getAnon?_setAnon_self] at hu'; subst hu'
            rcases hmem_plug C₂ w σ₀ τ₀ hm with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr (Or.inl ⟨u, v₀, hu, hrt ▸ h2⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨u, v', by simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hm⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨A, hA, e, he, hsub⟩))
    | absHole aid idx C =>
      obtain ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
      have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
      rcases hs with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A', hA', e', he', hsub⟩
      · exact Or.inr (Or.inl ⟨x, v', hx', hm⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hm⟩))
      · rcases List.mem_cons.mp (hpΩ₁.subset hA') with rfl | hrem
        · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
          rw [hset_eq] at he'; simp only [List.mem_append, List.mem_singleton] at he'
          rcases he' with (hl | rfl) | hr
          · exact Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl), hsub⟩))
          · rcases hsub with ⟨ℓ', v', heq, hm⟩ | ⟨ℓ', s', heq, _⟩
            · cases heq; rcases hmem_plug C_in w σ₀ τ₀ hm with h1 | h2; exact Or.inl h1
              exact Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, _, List.mem_of_getElem? he₀, Or.inl ⟨ℓ, C_in.plug v_old, rfl, h2⟩⟩))
            · cases heq
          · exact Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_right _ hr, hsub⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨A', hpΩ.symm.subset (.tail _ hrem), e', he', hsub⟩))
  have hnot_fresh : ∀ σ₀ r τ₀, SymStateProjTyAt Ω σ₀ r τ₀ → σ₀ ∈ Ω.allSyms := fun σ₀ r τ₀ hp => by
    rcases hp with ⟨A, hA, e, he, hm⟩ | ⟨hb, _⟩
    · refine (mem_allSyms_iff_containsSym Ω σ₀).mpr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩))
      cases e with | projLoans σ' τ' rs | projBorrows σ' τ' rs | symProj σ' τ' rs _ => rcases hm with ⟨rfl, _, _⟩; simp [AbsProjEntry.containsSym] | _ => cases hm
    · refine (mem_allSyms_iff_containsSym Ω σ₀).mpr ?_
      rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
      · exact Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB v (os_containsSymB_of_symValContains hv)⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB v (os_containsSymB_of_symValContains hv)⟩)
      · refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
        rcases hsub with ⟨ℓ, v, rfl, hv⟩ | ⟨ℓ, s, rfl, hs⟩
        · exact val_containsSym_of_containsSymB v (os_containsSymB_of_symValContains hv)
        · exact val_containsSym_of_containsSymB s (os_containsSymB_of_symValContains hs)
  have hstep : ∀ σ₀ r τ₀, SymStateProjTyAt Ω₁ σ₀ r τ₀ →
      (∃ hm : symValContainsSymBTy σ₀ τ₀ w, σ₀ ∈ σs) ∨ SymStateProjTyAt Ω σ₀ r τ₀ := fun σ₀ r τ₀ hp => by
    rcases hp with ⟨A', hA', e', he', hm⟩ | ⟨hb, hreg⟩
    · refine Or.inr (Or.inl ?_); cases t with
      | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA'; exact ⟨A', hA', e', he', hm⟩
      | absHole aid idx C =>
        obtain ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
        have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
        have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
        rcases List.mem_cons.mp (hpΩ₁.subset hA') with rfl | hrem
        · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
          rw [hset_eq] at he'; simp only [List.mem_append, List.mem_singleton] at he'
          rcases he' with (hl | rfl) | hr
          · exact ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl), hm⟩
          · cases hm
          · exact ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_right _ hr, hm⟩
        · exact ⟨A', hpΩ.symm.subset (.tail _ hrem), e', he', hm⟩
    · rcases hsymB_back σ₀ τ₀ hb with hw | hb0
      · exact Or.inl ⟨hw, hw_uniq_symB σ₀ τ₀ hw⟩
      · exact Or.inr (Or.inr ⟨hb0, hreg⟩)
  intro σ₀ r τ₁ τ₂ h1 h2
  rcases hstep σ₀ r τ₁ h1 with ⟨hw1, hm1⟩ | hp1 <;> rcases hstep σ₀ r τ₂ h2 with ⟨hw2, hm2⟩ | hp2
  · intro _; rw [hw_fun_symB σ₀ τ₁ τ₂ hw1 hw2]
  · exact absurd ((mem_allSyms_iff_containsSym Ω σ₀).mp (hnot_fresh σ₀ r τ₂ hp2)) (hfresh_σs σ₀ hm1)
  · exact absurd ((mem_allSyms_iff_containsSym Ω σ₀).mp (hnot_fresh σ₀ r τ₁ hp1)) (hfresh_σs σ₀ hm2)
  · exact hproj σ₀ r τ₁ τ₂ hp1 hp2

theorem mutLoanSlotTyCoherent_replaceTarget {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {U : LLBC.Loan → Option Nat} {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (_hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs)
    (hread : t.read? Ω = some v_old) (_ht_noShr : t.insideLoanShr = false)
    (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (hhas_m : ∀ ℓ ty, hasLoanMutAt { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } ℓ ty → hasLoanMutAt Ω ℓ ty)
    (hcompat_m : ∀ ℓ τ₂, loanMutEraseTyCompat Ω ℓ τ₂ = true →
      loanMutEraseTyCompat { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } ℓ τ₂ = true)
    (habs_ok : ∀ aid idx C, t = .absHole aid idx C →
      let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
      MutLoanSlotTyCoherent env L U Ω → MutLoanSlotTyCoherent env L U Ω') :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    MutLoanSlotTyCoherent env L U Ω → MutLoanSlotTyCoherent env L U Ω' := fun hmut => by
  cases t with
  | absHole aid idx C => exact habs_ok aid idx C rfl hmut
  | symHole h_u =>
    intro A₁ hA₁ e₁ he₁ ℓ v heq hnl
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA₁
    rw [SymHole.write?_abs_eq hupd] at hA₀
    have he₀ : e₁ ∈ A₀.entries := by
      obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he₁
      cases hp : pred e₀ with | false => simp [hp] at hm; exact hm ▸ he₀ | true =>
        simp [hp] at hm; obtain ⟨_, _, _, hno⟩ := hrep e₀ hp e₁ hm; subst heq; cases hno
    obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut A₀ hA₀ e₁ he₀ ℓ v heq hnl
    exact ⟨τ₂, hpt, hcompat_m ℓ τ₂ hcomp, hwf_sl, fun ty hty => hmatch ty (hhas_m ℓ ty hty)⟩

theorem mkSym_val_facts (σs : List SymId) (tys : List SymTy) (hlen : σs.length = tys.length) (hnodup : σs.Nodup) :
    let w := SymVal.tuple ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty)
    w.hasLoans = false ∧ (∀ ℓ, w.containsBorrowShrRes ℓ = false) ∧ (∀ ℓ, w.containsBorrowMut ℓ = false) ∧
    boxDerefPtrPlacesInVal w = [] ∧ (∀ τ, w ≠ .ignored τ) ∧
    (∀ σ₀ τ₀, symValContainsSymBTy σ₀ τ₀ w → σ₀ ∈ σs) ∧
    (∀ σ₀ τ₁ τ₂, symValContainsSymBTy σ₀ τ₁ w → symValContainsSymBTy σ₀ τ₂ w → τ₁ = τ₂) := by
  have hmk_f : ∀ s t, (SymVal.mkSym s t).hasLoans = false ∧ (∀ ℓ, (SymVal.mkSym s t).containsBorrowShrRes ℓ = false) ∧
      (∀ ℓ, (SymVal.mkSym s t).containsBorrowMut ℓ = false) ∧ boxDerefPtrPlacesInVal (SymVal.mkSym s t) = [] ∧
      (∀ σ₀ τ₀, symValContainsSymBTy σ₀ τ₀ (SymVal.mkSym s t) → σ₀ = s ∧ τ₀ = t ∧ t.hasBorrows = true) ∧
      (∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ (SymVal.mkSym s t) → σ₀ = s ∧ τ₀ = t ∧ t.hasBorrows = false) := fun s t => by
    cases hb : t.hasBorrows with
    | false =>
      simp [SymVal.mkSym, hb, SymVal.hasLoans, SymVal.containsBorrowShrRes, SymVal.containsBorrowMut, boxDerefPtrPlacesInVal]
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; exact ⟨rfl, rfl⟩)⟩
    | true =>
      simp [SymVal.mkSym, hb, SymVal.hasLoans, SymVal.containsBorrowShrRes, SymVal.containsBorrowMut, boxDerefPtrPlacesInVal]
      exact ⟨(fun _ _ h => by cases h; exact ⟨rfl, rfl⟩), (fun _ _ h => by cases h)⟩
  have hnd_symB : ∀ (ss : List SymId) (ts : List SymTy), ss.length = ts.length → ss.Nodup →
      ∀ σ₀ τ₁ τ₂, (∃ f ∈ (ss.zip ts).map (fun p => SymVal.mkSym p.1 p.2), symValContainsSymBTy σ₀ τ₁ f) →
        (∃ f ∈ (ss.zip ts).map (fun p => SymVal.mkSym p.1 p.2), symValContainsSymBTy σ₀ τ₂ f) → τ₁ = τ₂ := by
    intro ss; induction ss with
    | nil => intro ts hl _ σ₀ τ₁ τ₂ ⟨f, hf, _⟩; simp at hf
    | cons s ss ih =>
      intro ts hl hnd σ₀ τ₁ τ₂ ⟨f₁, hf₁, hc₁⟩ ⟨f₂, hf₂, hc₂⟩
      cases ts with | nil => simp at hl | cons t ts =>
        rw [List.nodup_cons] at hnd; simp only [List.zip_cons_cons, List.map_cons, List.mem_cons, List.mem_map, Prod.exists] at hf₁ hf₂
        rcases hf₁ with rfl | ⟨s₁, t₁, hm₁, rfl⟩ <;> rcases hf₂ with rfl | ⟨s₂, t₂, hm₂, rfl⟩
        · obtain ⟨_, ht1, _⟩ := (hmk_f s t).2.2.2.2.1 σ₀ τ₁ hc₁; obtain ⟨_, ht2, _⟩ := (hmk_f s t).2.2.2.2.1 σ₀ τ₂ hc₂; exact ht1.trans ht2.symm
        · obtain ⟨hs1, _, _⟩ := (hmk_f s t).2.2.2.2.1 σ₀ τ₁ hc₁; obtain ⟨hs2, _, _⟩ := (hmk_f s₂ t₂).2.2.2.2.1 σ₀ τ₂ hc₂
          exact absurd ((hs1.symm.trans hs2) ▸ (List.of_mem_zip hm₂).1) hnd.1
        · obtain ⟨hs1, _, _⟩ := (hmk_f s₁ t₁).2.2.2.2.1 σ₀ τ₁ hc₁; obtain ⟨hs2, _, _⟩ := (hmk_f s t).2.2.2.2.1 σ₀ τ₂ hc₂
          exact absurd ((hs2.symm.trans hs1) ▸ (List.of_mem_zip hm₁).1) hnd.1
        · exact ih ts (Nat.succ.inj hl) hnd.2 σ₀ τ₁ τ₂ ⟨_, List.mem_map.mpr ⟨(s₁, t₁), hm₁, rfl⟩, hc₁⟩ ⟨_, List.mem_map.mpr ⟨(s₂, t₂), hm₂, rfl⟩, hc₂⟩
  refine ⟨?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_, ?_⟩
  · simp [SymVal.hasLoans]; intro s t _; exact (hmk_f s t).1
  · intro ℓ; simp [SymVal.containsBorrowShrRes]; intro s t _; exact (hmk_f s t).2.1 ℓ
  · intro ℓ; simp [SymVal.containsBorrowMut]; intro s t _; exact (hmk_f s t).2.2.1 ℓ
  · simp [boxDerefPtrPlacesInVal]; intro _ s t _ hx; subst hx; exact (hmk_f s t).2.2.2.1
  · intro σ₀ τ₀ hc; cases hc with | tuple hf hc' =>
    obtain ⟨⟨s, t⟩, hm, rfl⟩ := List.mem_map.mp hf; obtain ⟨rfl, _, _⟩ := (hmk_f s t).2.2.2.2.1 σ₀ τ₀ hc'; exact (List.of_mem_zip hm).1
  · intro σ₀ τ₁ τ₂ hc1 hc2
    cases hc1 with | tuple hf₁ hc₁' => cases hc2 with | tuple hf₂ hc₂' =>
    exact hnd_symB σs tys hlen hnodup σ₀ τ₁ τ₂ ⟨_, hf₁, hc₁'⟩ ⟨_, hf₂, hc₂'⟩

theorem mkSym_variant_facts (id : TypeDeclId) (vid : VariantId) (disc : Int) (σs : List SymId) (tys : List SymTy)
    (hlen : σs.length = tys.length) (hnodup : σs.Nodup) :
    let w := SymVal.variant id vid disc ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty)
    w.hasLoans = false ∧ (∀ ℓ, w.containsBorrowShrRes ℓ = false) ∧ (∀ ℓ, w.containsBorrowMut ℓ = false) ∧
    boxDerefPtrPlacesInVal w = [] ∧ (∀ τ, w ≠ .ignored τ) ∧
    (∀ σ₀ τ₀, symValContainsSymBTy σ₀ τ₀ w → σ₀ ∈ σs) ∧
    (∀ σ₀ τ₁ τ₂, symValContainsSymBTy σ₀ τ₁ w → symValContainsSymBTy σ₀ τ₂ w → τ₁ = τ₂) := by
  have h := mkSym_val_facts σs tys hlen hnodup
  exact ⟨by simpa [SymVal.hasLoans] using h.1, fun ℓ => by simpa [SymVal.containsBorrowShrRes] using h.2.1 ℓ,
    fun ℓ => by simpa [SymVal.containsBorrowMut] using h.2.2.1 ℓ, by simpa [boxDerefPtrPlacesInVal] using h.2.2.2.1,
    (fun _ he => by cases he), fun σ₀ τ₀ hc => h.2.2.2.2.2.1 σ₀ τ₀ (by cases hc with | variant hf hcf => exact .tuple hf hcf),
    fun σ₀ τ₁ τ₂ hc1 hc2 => h.2.2.2.2.2.2 σ₀ τ₁ τ₂ (by cases hc1 with | variant hf hcf => exact .tuple hf hcf) (by cases hc2 with | variant hf hcf => exact .tuple hf hcf)⟩

theorem sym_list_facts (σs : List SymId) (tys : List SymTy) :
    let w := SymVal.tuple ((σs.zip tys).map fun (σ', ty) => SymVal.sym σ' ty)
    w.hasLoans = false ∧ (∀ ℓ, w.containsBorrowShrRes ℓ = false) ∧ (∀ ℓ, w.containsBorrowMut ℓ = false) ∧
    boxDerefPtrPlacesInVal w = [] ∧ (∀ τ, w ≠ .ignored τ) ∧
    (∀ σ₀ τ₀, ¬ symValContainsSymBTy σ₀ τ₀ w) := by
  refine ⟨?_, ?_, ?_, ?_, (fun _ h => by cases h), fun _ _ hc => ?_⟩
  · simp [SymVal.hasLoans]
  · intro ℓ; simp [SymVal.containsBorrowShrRes]
  · intro ℓ; simp [SymVal.containsBorrowMut]
  · simp [boxDerefPtrPlacesInVal]; intro _ _ _ _ hx; subst hx; simp [boxDerefPtrPlacesInVal]
  · cases hc with | tuple hf hcf =>
    obtain ⟨⟨s, t⟩, _, rfl⟩ := List.mem_map.mp hf; cases hcf

end ReorgSoundExpandAdtTargetCoreSec

/-! ## Section 4: `symValCtxHoleTy?`, `evalSymVal_ctx_extract`, & Plain-Rename Helpers -/

section HoleTyAndRenameHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Compute the deterministic hole type `τ_sub` reached by walking `C : SymValCtx` down `τ : SymTy`,
    matching both `EvalSymVal` and `OwnValLoanFrac`. -/
def symValCtxHoleTy? (krate : Crate) : SymValCtx → SymTy → Option SymTy
  | .hole, τ => some τ
  | .box C_i, τ =>
    match ovsStripPatternsCore τ with
    | .box innerTy => symValCtxHoleTy? krate C_i innerTy
    | _ => none
  | .borrowMut _ C_i, τ =>
    match ovsStripPatternsCore τ with
    | .ref _ innerTy .Mut => symValCtxHoleTy? krate C_i innerTy
    | _ => none
  | .loanShr _ C_i, τ => symValCtxHoleTy? krate C_i τ
  | .tuple pre C_i _, τ =>
    match ovsStripPatternsCore τ with
    | .tuple τs => τs[pre.length]?.bind (symValCtxHoleTy? krate C_i)
    | .adt id rs ts cs trs =>
      (structFieldSymTys? krate id rs ts cs trs).bind fun fTys =>
        fTys[pre.length]?.bind (symValCtxHoleTy? krate C_i)
    | _ => none
  | .variant tyId vid disc pre C_i _, τ =>
    match ovsStripPatternsCore τ with
    | .adt id rs ts cs trs =>
      if tyId == id then
        (enumVariantFieldSymTys? krate id vid disc rs ts cs trs).bind fun vTys =>
          vTys[pre.length]?.bind (symValCtxHoleTy? krate C_i)
      else none
    | _ => none
  | .array _ _ C_i _, τ | .slice _ _ C_i _, τ =>
    match ovsStripPatternsCore τ with
    | .array el _ | .slice el => symValCtxHoleTy? krate C_i el
    | _ => none

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem symValCtxHoleTy?_pattern_of_ne_hole (krate : Crate) {C : SymValCtx} (hne : C ≠ .hole)
    (hnl : ∀ ℓ C', C ≠ .loanShr ℓ C') (b : SymTy) (pat : TypePattern) :
    symValCtxHoleTy? krate C (.pattern b pat) = symValCtxHoleTy? krate C b := by
  cases C with
  | hole => exact absurd rfl hne
  | loanShr ℓ C' => exact absurd rfl (hnl ℓ C')
  | _ => simp [symValCtxHoleTy?, ovsStripPatternsCore]


omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem evalSymVal_unwrap_loanShr {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {vals : SymValEnv ctx}
    {ℓ : LLBC.Loan} {v : SymVal} :
    ∀ {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals (.loanShr ℓ v) τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals v τ a := by
  intro τ a h; cases h with
  | loanShr hs => exact hs
  | pattern hb he => exact .pattern (evalSymVal_unwrap_loanShr hb) he

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem evalSymValList_split_at {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {vals : SymValEnv ctx} :
    ∀ {pre : List SymVal} {mid : SymVal} {post : List SymVal} {el : SymTy} {as' : List (ctx.carrier el)},
      EvalSymValList krate opaqueAdts ctx sglobSig Ω vals (pre ++ mid :: post) el as' →
      ∃ a_m : ctx.carrier el, EvalSymVal krate opaqueAdts ctx sglobSig Ω vals mid el a_m
  | [], _, _, _, _, .cons hm _ => ⟨_, hm⟩
  | _ :: pre, mid, post, _el, _ :: _, .cons _ ht =>
      evalSymValList_split_at (pre := pre) (mid := mid) (post := post) ht

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem evalSymValTuple_len_eq {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {vals : SymValEnv ctx} :
    ∀ {fs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω vals fs τs tup → fs.length = τs.length
  | _, _, _, .nil => rfl
  | _, _, _, .single _ => rfl
  | _, _, _, .cons _ ht => congrArg Nat.succ (evalSymValTuple_len_eq ht)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem evalSymValTuple_split_at {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {vals : SymValEnv ctx} :
    ∀ {pre : List SymVal} {mid : SymVal} {post : List SymVal} {τs : List SymTy}
      {tup : rightProdType (τs.map ctx.carrier)},
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω vals (pre ++ mid :: post) τs tup →
      ∃ τ_m a_m, τs[pre.length]? = some τ_m ∧ EvalSymVal krate opaqueAdts ctx sglobSig Ω vals mid τ_m a_m
  | [], _, _, [], _, h => by cases h
  | [], _, _, [_], _, .single hm => ⟨_, _, rfl, hm⟩
  | [], _, _, _ :: _ :: _, _, .cons hm _ => ⟨_, _, rfl, hm⟩
  | _ :: _, _, _, [], _, h => by have hl := evalSymValTuple_len_eq h; simp at hl
  | _ :: _, _, _, [_], _, h => by have hl := evalSymValTuple_len_eq h; simp at hl
  | head :: pre, mid, post, _ :: _ :: _, _, h => by
    simp only [List.cons_append] at h
    rcases hhd : pre ++ mid :: post with _ | ⟨y, ys⟩
    · simp at hhd
    · rw [hhd] at h
      cases h with
      | cons _ ht =>
        rw [← hhd] at ht
        obtain ⟨τ_m, a_m, hget, hm⟩ := evalSymValTuple_split_at (pre := pre) (mid := mid) (post := post) ht
        exact ⟨τ_m, a_m, hget, hm⟩

/-- Extract the evaluated hole value witness from `EvalSymVal ... (C.plug v_hole) τ a`,
    matching `symValCtxHoleTy? sc.env.krate C τ = some τ_sub`. -/
theorem evalSymVal_ctx_extract {sc : CharonStateCtx T GF Eff pc krate fd} (hbcoh : ExpandSymBEnvCoherent sc)
    {Ω : SymState} {vals : SymValEnv sc.ctx} :
    ∀ (C : SymValCtx) (v_hole : SymVal) {τ τ_sub : SymTy} {a : sc.ctx.carrier τ},
      symValCtxHoleTy? sc.env.krate C τ = some τ_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω vals (C.plug v_hole) τ a →
      ∃ (a_sub : sc.ctx.carrier τ_sub),
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω vals v_hole τ_sub a_sub
  | .hole, _, _, _, _, hm, h => by simp [symValCtxHoleTy?] at hm; subst hm; exact ⟨_, h⟩
  | .loanShr _ C_i, v_hole, _, _, _, hm, h =>
    evalSymVal_ctx_extract hbcoh C_i v_hole hm (evalSymVal_unwrap_loanShr h)
  | .box C_i, v_hole, τ, _, a, hm, h => by
    induction τ with
    | pattern b pat ih =>
      cases h with | pattern hb _ =>
        rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (fun h0 => by cases h0) (fun _ _ h0 => by cases h0)] at hm
        exact ih _ hm hb
    | box innerTy =>
      cases h with | box hi =>
        simp only [symValCtxHoleTy?, ovsStripPatternsCore] at hm
        exact evalSymVal_ctx_extract hbcoh C_i v_hole hm hi
    | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _
    | ref _ _ _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => cases h
  | .borrowMut _ C_i, v_hole, τ, _, a, hm, h => by
    induction τ with
    | pattern b pat ih =>
      cases h with | pattern hb _ =>
        rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (fun h0 => by cases h0) (fun _ _ h0 => by cases h0)] at hm
        exact ih _ hm hb
    | ref _ innerTy rk =>
      cases rk with
      | Shared => cases h
      | Mut =>
        cases h with | borrowMut hi =>
          simp only [symValCtxHoleTy?, ovsStripPatternsCore] at hm
          exact evalSymVal_ctx_extract hbcoh C_i v_hole hm hi
    | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | box _
    | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => cases h
  | .tuple pre C_i post, v_hole, τ, _, a, hm, h => by
    induction τ with
    | pattern b pat ih =>
      cases h with | pattern hb _ =>
        rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (fun h0 => by cases h0) (fun _ _ h0 => by cases h0)] at hm
        exact ih _ hm hb
    | tuple τs =>
      cases h with | tuple ht _ _ =>
        simp only [symValCtxHoleTy?, ovsStripPatternsCore] at hm
        obtain ⟨τ_m, a_m, hget, hm_ev⟩ := evalSymValTuple_split_at ht
        rw [hget] at hm; exact evalSymVal_ctx_extract hbcoh C_i v_hole hm hm_ev
    | adt id rs ts cs trs =>
      cases h with | structAdt hf ht _ =>
        simp only [symValCtxHoleTy?, ovsStripPatternsCore] at hm
        cases h16 : structFieldSymTys? sc.env.krate id rs ts cs trs with
        | none => simp [h16] at hm
        | some fTys =>
          simp only [h16, Option.bind_some] at hm
          have hst := (structFieldSymTys?_eq_of_structAdtFields?_mono hbcoh.aliasFuel_le (beq_self_eq_true _) hf (sc.henv_krate ▸ h16)).1
          rw [← sc.henv_krate, h16] at hst; injection hst with hfeq; subst hfeq
          obtain ⟨τ_m, a_m, hget, hm_ev⟩ := evalSymValTuple_split_at ht
          rw [hget] at hm; exact evalSymVal_ctx_extract hbcoh C_i v_hole hm hm_ev
    | scalar _ | array _ _ | slice _ | box _ | ref _ _ _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _
    | typeVar _ | traitType _ _ | never => cases h
  | .variant tyId vid disc pre C_i post, v_hole, τ, _, a, hm, h => by
    induction τ with
    | pattern b pat ih =>
      cases h with | pattern hb _ =>
        rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (fun h0 => by cases h0) (fun _ _ h0 => by cases h0)] at hm
        exact ih _ hm hb
    | adt id rs ts cs trs =>
      cases h with | enumAdt hf ht _ =>
        simp only [symValCtxHoleTy?, ovsStripPatternsCore, beq_self_eq_true, ↓reduceIte] at hm
        cases h16 : enumVariantFieldSymTys? sc.env.krate tyId vid disc rs ts cs trs with
        | none => simp [h16] at hm
        | some vTys =>
          simp only [h16, Option.bind_some] at hm
          have hen := (enumVariantFieldSymTys?_eq_of_enumAdtVariantFields?_mono hbcoh.aliasFuel_le (beq_self_eq_true _) hf (sc.henv_krate ▸ h16)).1
          rw [← sc.henv_krate, h16] at hen; injection hen with hveq; subst hveq
          obtain ⟨τ_m, a_m, hget, hm_ev⟩ := evalSymValTuple_split_at ht
          rw [hget] at hm; exact evalSymVal_ctx_extract hbcoh C_i v_hole hm hm_ev
    | scalar _ | tuple _ | array _ _ | slice _ | box _ | ref _ _ _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _
    | typeVar _ | traitType _ _ | never => cases h
  | .array _ pre C_i post, v_hole, τ, _, a, hm, h => by
    induction τ with
    | pattern b pat ih =>
      cases h with | pattern hb _ =>
        rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (fun h0 => by cases h0) (fun _ _ h0 => by cases h0)] at hm
        exact ih _ hm hb
    | array el _ =>
      cases h with | array _ _ hl =>
        simp only [symValCtxHoleTy?, ovsStripPatternsCore] at hm
        obtain ⟨a_m, hm_ev⟩ := evalSymValList_split_at hl
        exact evalSymVal_ctx_extract hbcoh C_i v_hole hm hm_ev
    | slice el =>
      cases h with | arrayAsSlice _ hl =>
        simp only [symValCtxHoleTy?, ovsStripPatternsCore] at hm
        obtain ⟨a_m, hm_ev⟩ := evalSymValList_split_at hl
        exact evalSymVal_ctx_extract hbcoh C_i v_hole hm hm_ev
    | scalar _ | tuple _ | adt _ _ _ _ _ | box _ | ref _ _ _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _
    | typeVar _ | traitType _ _ | never => cases h
  | .slice _ pre C_i post, v_hole, τ, _, a, hm, h => by
    induction τ with
    | pattern b pat ih =>
      cases h with | pattern hb _ =>
        rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (fun h0 => by cases h0) (fun _ _ h0 => by cases h0)] at hm
        exact ih _ hm hb
    | slice el =>
      cases h with | slice _ hl =>
        simp only [symValCtxHoleTy?, ovsStripPatternsCore] at hm
        obtain ⟨a_m, hm_ev⟩ := evalSymValList_split_at hl
        exact evalSymVal_ctx_extract hbcoh C_i v_hole hm hm_ev
    | array el _ =>
      cases h with | sliceAsArray _ _ hl =>
        simp only [symValCtxHoleTy?, ovsStripPatternsCore] at hm
        obtain ⟨a_m, hm_ev⟩ := evalSymValList_split_at hl
        exact evalSymVal_ctx_extract hbcoh C_i v_hole hm hm_ev
    | scalar _ | tuple _ | adt _ _ _ _ _ | box _ | ref _ _ _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _
    | typeVar _ | traitType _ _ | never => cases h


omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private def tgtPatternDepth : SymTy → Nat
  | .pattern b _ => 1 + tgtPatternDepth b
  | _ => 0

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tgt_eraseAllRegions_patternDepth : ∀ τ : SymTy, tgtPatternDepth τ.eraseAllRegions = tgtPatternDepth τ
  | .pattern b _ => by
    simp only [SymTy.eraseAllRegions, SymTy.substRegion, tgtPatternDepth]
    exact congrArg (1 + ·) (tgt_eraseAllRegions_patternDepth b)
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _ | .box _
  | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => by
    simp [SymTy.eraseAllRegions, SymTy.substRegion, tgtPatternDepth]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tgt_eqUpToErasedRegions_patternDepth {τ₁ τ₂ : SymTy} (h : τ₁.eqUpToErasedRegions τ₂ = true) :
    tgtPatternDepth τ₁ = tgtPatternDepth τ₂ := by
  have heq := congrArg tgtPatternDepth ((eqUpToErasedRegions_iff τ₁ τ₂).mp h)
  rwa [tgt_eraseAllRegions_patternDepth, tgt_eraseAllRegions_patternDepth] at heq

-- (pattern_resolved / evalSymVal_sym_pack removed: `.sym` hole types align directly via `eqUpToErasedRegions`)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem symBInner_containsPlainSym_renamePlainSym_old_false {σ_new σ_old : SymId} (hne : σ_new ≠ σ_old) :
    ∀ s : SymBInnerSnap, (s.renamePlainSym σ_new σ_old).containsPlainSym σ_old = false := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => simp [SymBInnerSnap.renamePlainSym_none]
  | shr v_in _ _ hns _ _ ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def, SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_false_iff]
    exact ⟨osib_renamePlainSym_containsSym_old_false hne v_in hns, ih⟩
  | fields ss ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def, SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_false]
    dsimp only; rw [SymBInnerSnap.map_attach_renamePlainSym]
    intro ⟨f, hm⟩ _; rcases List.mem_map.mp hm with ⟨s₀, hs₀, rfl⟩
    exact Bool.eq_false_iff.mp (ih s₀ hs₀)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
mutual
  private theorem evalSymVal_renamePlainSym_aux {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
      {sglobSig : StaticGlobalSig Eff krate fd ctx} {extShr : Std.ExtTreeMap LLBC.Loan SymTy compare}
      {Γ₁ Γ₂ : SymValEnv ctx} (σ_new σ_old : SymId)
      (hnew : ∀ τ₀, Γ₂ σ_new τ₀ = Γ₁ σ_old τ₀)
      (hne : ∀ s, s ≠ σ_new → ∀ τ₀, Γ₂ s τ₀ = Γ₁ s τ₀)
      (hstat : ∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) Γ₁ v τ a →
        v.hasNoSymB = true → v.containsSym σ_new = false →
        EvalSymVal krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) Γ₂ (v.renamePlainSym σ_new σ_old) τ a
    | _, _, _, .bool b, _, _ => by rw [SymVal.renamePlainSym.eq_def]; exact .bool b
    | _, _, _, .uint uty n u h, _, _ => by rw [SymVal.renamePlainSym.eq_def]; exact .uint uty n u h
    | _, _, _, .sint ity n i h, _, _ => by rw [SymVal.renamePlainSym.eq_def]; exact .sint ity n i h
    | _, _, _, .char c, _, _ => by rw [SymVal.renamePlainSym.eq_def]; exact .char c
    | _, _, _, .fnDef h1 h2, _, _ => by rw [SymVal.renamePlainSym.eq_def]; exact .fnDef h1 h2
    | _, _, _, .boxDerefPtr h1 h2, _, _ => by rw [SymVal.renamePlainSym.eq_def]; exact .boxDerefPtr h1 h2
    | _, _, _, .sym (σ := σ) (τ' := τ') hg he hc, _, hfr => by
      rw [SymVal.renamePlainSym.eq_def]; dsimp only
      by_cases hso : σ = σ_old
      · subst hso; simp only [beq_self_eq_true, ↓reduceIte]; exact .sym (τ' := τ') (by rw [hnew]; exact hg) he hc
      · have hns : σ ≠ σ_new := fun h => by subst h; simp [SymVal.containsSym] at hfr
        simp only [beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte]; exact .sym (τ' := τ') (by rw [hne _ hns]; exact hg) he hc
    | _, _, _, .symSliceAsArray (σ := σ) (elemTy' := el') hg he hc, _, hfr => by
      rw [SymVal.renamePlainSym.eq_def]; dsimp only
      by_cases hso : σ = σ_old
      · subst hso; simp only [beq_self_eq_true, ↓reduceIte]; exact .symSliceAsArray (elemTy' := el') (by rw [hnew]; exact hg) he hc
      · have hns : σ ≠ σ_new := fun h => by subst h; simp [SymVal.containsSym] at hfr
        simp only [beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte]; exact .symSliceAsArray (elemTy' := el') (by rw [hne _ hns]; exact hg) he hc
    | _, _, _, .symB _ _ _, hno, _ | _, _, _, .symBSliceAsArray _ _ _, hno, _ => by simp [SymVal.hasNoSymB] at hno
    | _, _, _, .box hi, hno, hfr => by
      rw [SymVal.renamePlainSym.eq_def]
      exact .box (evalSymVal_renamePlainSym_aux σ_new σ_old hnew hne hstat hi (by simpa [SymVal.hasNoSymB] using hno) (by simpa [SymVal.containsSym] using hfr))
    | _, _, _, .borrowMut hi, hno, hfr => by
      rw [SymVal.renamePlainSym.eq_def]
      exact .borrowMut (evalSymVal_renamePlainSym_aux σ_new σ_old hnew hne hstat hi (by simpa [SymVal.hasNoSymB] using hno) (by simpa [SymVal.containsSym] using hfr))
    | _, _, _, .borrowShrLocal (t_loan := t_l) _ ht hr _, _, _ => by
      exfalso; cases t_l with
      | staticLoan _ _ _ | global _ _ => cases ht
      | symHole h => cases h <;> simp [SymReadTarget.read?, SymHole.read?, SymState.withGhostStaticLoans, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
      | absHole _ _ _ => simp [SymReadTarget.read?, SymState.withGhostStaticLoans, SymState.findAbs?, SymState.empty] at hr
    | _, _, _, .borrowRes (t_loan := t_l) _ ht hr _, _, _ => by
      exfalso; cases t_l with
      | staticLoan _ _ _ | global _ _ => cases ht
      | symHole h => cases h <;> simp [SymReadTarget.read?, SymHole.read?, SymState.withGhostStaticLoans, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
      | absHole _ _ _ => simp [SymReadTarget.read?, SymState.withGhostStaticLoans, SymState.findAbs?, SymState.empty] at hr
    | _, _, _, .borrowShrStatic h1 h2 h3 h4, _, _ => by rw [SymVal.renamePlainSym.eq_def]; exact .borrowShrStatic h1 h2 h3 h4
    | _, _, _, .borrowShrDynStatic h1 h2 h3 h4 h5, _, _ => by rw [SymVal.renamePlainSym.eq_def]; exact .borrowShrDynStatic h1 h2 (by rw [hstat]; exact h3) h4 h5
    | _, _, _, .loanShr hi, hno, hfr => by
      rw [SymVal.renamePlainSym.eq_def]
      exact .loanShr (evalSymVal_renamePlainSym_aux σ_new σ_old hnew hne hstat hi (by simpa [SymVal.hasNoSymB] using hno) (by simpa [SymVal.containsSym] using hfr))
    | _, _, _, .array h1 h2 he, hno, hfr => by
      rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
      refine .array h1 (by simpa using h2) (evalSymValList_renamePlainSym σ_new σ_old hnew hne hstat he (fun e hem => ?_) (fun e hem => ?_))
      · rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hno; cases hb : e.hasNoSymB with | true => rfl | false => exact absurd hb (by have := hno ⟨e, hem⟩ (List.mem_attach _ _); simpa using this)
      · rw [SymVal.containsSym, List.any_eq_false] at hfr; exact Bool.eq_false_iff.mpr (hfr ⟨e, hem⟩ (List.mem_attach _ _))
    | _, _, _, .slice h1 he, hno, hfr => by
      rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
      refine .slice h1 (evalSymValList_renamePlainSym σ_new σ_old hnew hne hstat he (fun e hem => ?_) (fun e hem => ?_))
      · rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hno; cases hb : e.hasNoSymB with | true => rfl | false => exact absurd hb (by have := hno ⟨e, hem⟩ (List.mem_attach _ _); simpa using this)
      · rw [SymVal.containsSym, List.any_eq_false] at hfr; exact Bool.eq_false_iff.mpr (hfr ⟨e, hem⟩ (List.mem_attach _ _))
    | _, _, _, .arrayAsSlice h1 he, hno, hfr => by
      rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
      refine .arrayAsSlice h1 (evalSymValList_renamePlainSym σ_new σ_old hnew hne hstat he (fun e hem => ?_) (fun e hem => ?_))
      · rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hno; cases hb : e.hasNoSymB with | true => rfl | false => exact absurd hb (by have := hno ⟨e, hem⟩ (List.mem_attach _ _); simpa using this)
      · rw [SymVal.containsSym, List.any_eq_false] at hfr; exact Bool.eq_false_iff.mpr (hfr ⟨e, hem⟩ (List.mem_attach _ _))
    | _, _, _, .sliceAsArray h1 h2 he, hno, hfr => by
      rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
      refine .sliceAsArray h1 (by simpa using h2) (evalSymValList_renamePlainSym σ_new σ_old hnew hne hstat he (fun e hem => ?_) (fun e hem => ?_))
      · rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hno; cases hb : e.hasNoSymB with | true => rfl | false => exact absurd hb (by have := hno ⟨e, hem⟩ (List.mem_attach _ _); simpa using this)
      · rw [SymVal.containsSym, List.any_eq_false] at hfr; exact Bool.eq_false_iff.mpr (hfr ⟨e, hem⟩ (List.mem_attach _ _))
    | _, _, _, .tuple ht h2 h3, hno, hfr => by
      rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
      refine .tuple (evalSymValTuple_renamePlainSym σ_new σ_old hnew hne hstat ht (fun f hf => ?_) (fun f hf => ?_)) h2 h3
      · rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hno; cases hb : f.hasNoSymB with | true => rfl | false => exact absurd hb (by have := hno ⟨f, hf⟩ (List.mem_attach _ _); simpa using this)
      · rw [SymVal.containsSym, List.any_eq_false] at hfr; exact Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach _ _))
    | _, _, _, .pattern hb h2, hno, hfr => .pattern (evalSymVal_renamePlainSym_aux σ_new σ_old hnew hne hstat hb hno hfr) h2
    | _, _, _, .structAdt h1 ht h3, hno, hfr => by
      rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
      refine .structAdt h1 (evalSymValTuple_renamePlainSym σ_new σ_old hnew hne hstat ht (fun f hf => ?_) (fun f hf => ?_)) h3
      · rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hno; cases hb : f.hasNoSymB with | true => rfl | false => exact absurd hb (by have := hno ⟨f, hf⟩ (List.mem_attach _ _); simpa using this)
      · rw [SymVal.containsSym, List.any_eq_false] at hfr; exact Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach _ _))
    | _, _, _, .enumAdt h1 ht h3, hno, hfr => by
      rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
      refine .enumAdt h1 (evalSymValTuple_renamePlainSym σ_new σ_old hnew hne hstat ht (fun f hf => ?_) (fun f hf => ?_)) h3
      · rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hno; cases hb : f.hasNoSymB with | true => rfl | false => exact absurd hb (by have := hno ⟨f, hf⟩ (List.mem_attach _ _); simpa using this)
      · rw [SymVal.containsSym, List.any_eq_false] at hfr; exact Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach _ _))

  private theorem evalSymValList_renamePlainSym {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
      {sglobSig : StaticGlobalSig Eff krate fd ctx} {extShr : Std.ExtTreeMap LLBC.Loan SymTy compare}
      {Γ₁ Γ₂ : SymValEnv ctx} (σ_new σ_old : SymId)
      (hnew : ∀ τ₀, Γ₂ σ_new τ₀ = Γ₁ σ_old τ₀)
      (hne : ∀ s, s ≠ σ_new → ∀ τ₀, Γ₂ s τ₀ = Γ₁ s τ₀)
      (hstat : ∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀) :
      ∀ {es : List SymVal} {el : SymTy} {as' : List (ctx.carrier el)},
        EvalSymValList krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) Γ₁ es el as' →
        (∀ e ∈ es, e.hasNoSymB = true) → (∀ e ∈ es, e.containsSym σ_new = false) →
        EvalSymValList krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) Γ₂ (es.map (SymVal.renamePlainSym σ_new σ_old)) el as'
    | _, _, _, .nil el, _, _ => .nil el
    | _, _, _, .cons h1 h2, hno, hfr =>
      .cons (evalSymVal_renamePlainSym_aux σ_new σ_old hnew hne hstat h1 (hno _ (.head _)) (hfr _ (.head _)))
        (evalSymValList_renamePlainSym σ_new σ_old hnew hne hstat h2 (fun g hg => hno g (.tail _ hg)) (fun g hg => hfr g (.tail _ hg)))

  private theorem evalSymValTuple_renamePlainSym {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
      {sglobSig : StaticGlobalSig Eff krate fd ctx} {extShr : Std.ExtTreeMap LLBC.Loan SymTy compare}
      {Γ₁ Γ₂ : SymValEnv ctx} (σ_new σ_old : SymId)
      (hnew : ∀ τ₀, Γ₂ σ_new τ₀ = Γ₁ σ_old τ₀)
      (hne : ∀ s, s ≠ σ_new → ∀ τ₀, Γ₂ s τ₀ = Γ₁ s τ₀)
      (hstat : ∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀) :
      ∀ {fs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) Γ₁ fs τs tup →
        (∀ f ∈ fs, f.hasNoSymB = true) → (∀ f ∈ fs, f.containsSym σ_new = false) →
        EvalSymValTuple krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) Γ₂ (fs.map (SymVal.renamePlainSym σ_new σ_old)) τs tup
    | _, _, _, .nil, _, _ => .nil
    | _, _, _, .single h1, hno, hfr =>
      .single (evalSymVal_renamePlainSym_aux σ_new σ_old hnew hne hstat h1 (hno _ (.head _)) (hfr _ (.head _)))
    | _, _, _, .cons h1 h2, hno, hfr =>
      .cons (evalSymVal_renamePlainSym_aux σ_new σ_old hnew hne hstat h1 (hno _ (.head _)) (hfr _ (.head _)))
        (evalSymValTuple_renamePlainSym σ_new σ_old hnew hne hstat h2 (fun g hg => hno g (.tail _ hg)) (fun g hg => hfr g (.tail _ hg)))
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem evalSymVal_renamePlainSym {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {extShr : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {Γ₁ Γ₂ : SymValEnv ctx} (σ_new σ_old : SymId)
    (hnew : ∀ τ₀, Γ₂ σ_new τ₀ = Γ₁ σ_old τ₀)
    (hne : ∀ s, s ≠ σ_new → ∀ τ₀, Γ₂ s τ₀ = Γ₁ s τ₀)
    (hstat : ∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀)
    {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}
    (hno : v.hasNoSymB = true) (hfr : v.containsSym σ_new = false)
    (hev : EvalSymVal krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) Γ₁ v τ a) :
    EvalSymVal krate opaqueAdts ctx sglobSig (SymState.empty.withGhostStaticLoans extShr) Γ₂ (v.renamePlainSym σ_new σ_old) τ a :=
  evalSymVal_renamePlainSym_aux σ_new σ_old hnew hne hstat hev hno hfr

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem evalSymVal_sym_get_some {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {vals : SymValEnv ctx}
    {σ : SymId} {τ_old : SymTy} (hns : ∀ el, τ_old ≠ .slice el) :
    ∀ {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals (.sym σ τ_old) τ a →
      ∃ a_old : ctx.carrier τ_old, vals σ τ_old = some a_old
  | .pattern _ _, _, .pattern hb _ => evalSymVal_sym_get_some hns hb
  | _, _, .sym hg _ _ => ⟨_, hg⟩
  | _, _, .symSliceAsArray _ _ _ => absurd rfl (hns _)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem evalSymVal_symB_get_eq {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {vals : SymValEnv ctx}
    {σ : SymId} {τ_old : SymTy} (hns : ∀ el, τ_old ≠ .slice el) :
    ∀ {a : ctx.carrier τ_old},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals (.symB σ τ_old) τ_old a →
      vals σ τ_old = some a := by
  have hge : ∀ (τ' : SymTy) (a' : ctx.carrier τ') (τ₀ : SymTy),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals (.symB σ τ₀) τ' a' →
      tgtPatternDepth τ₀ ≤ tgtPatternDepth τ' := by
    intro τ'; induction τ' with
    | pattern b' p' ih =>
      intro a' τ₀ h'; cases h' with
      | symB _ he _ => rw [tgt_eqUpToErasedRegions_patternDepth he]
      | pattern hb _ => exact Nat.le_trans (ih _ τ₀ hb) (by simp [tgtPatternDepth])
    | array _ _ =>
      intro a' τ₀ h'; cases h' with
      | symB _ he _ => rw [tgt_eqUpToErasedRegions_patternDepth he]
      | symBSliceAsArray _ _ _ => simp [tgtPatternDepth]
    | _ =>
      intro a' τ₀ h'; cases h' with
      | symB _ he _ => rw [tgt_eqUpToErasedRegions_patternDepth he]
  have hgen : ∀ (τ : SymTy) (a : ctx.carrier τ),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals (.symB σ τ_old) τ a →
      ∀ (hτ : τ = τ_old), vals σ τ_old = some (cast (congrArg ctx.carrier hτ) a) := by
    intro τ a hev hτ; subst hτ; cases hev with
    | symB hg _ hc => rw [cast_eq]; exact hg
    | pattern hb _ => exfalso; have := hge _ _ _ hb; dsimp only [tgtPatternDepth] at this; omega
  intro a h; exact hgen τ_old a h rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem symValContainsSymTy_plug_of_hole {s₀ : SymId} {τ₀ : SymTy} {v : SymVal} :
    ∀ C : SymValCtx, symValContainsSymTy s₀ τ₀ v → symValContainsSymTy s₀ τ₀ (C.plug v)
  | .hole, h => h
  | .box C, h => .box (symValContainsSymTy_plug_of_hole C h)
  | .borrowMut _ C, h => .borrowMut (symValContainsSymTy_plug_of_hole C h)
  | .loanShr _ C, h => .loanShr (symValContainsSymTy_plug_of_hole C h)
  | .tuple _ C _, h => .tuple (by simp) (symValContainsSymTy_plug_of_hole C h)
  | .variant _ _ _ _ C _, h => .variant (by simp) (symValContainsSymTy_plug_of_hole C h)
  | .array _ _ C _, h => .array (by simp) (symValContainsSymTy_plug_of_hole C h)
  | .slice _ _ C _, h => .slice (by simp) (symValContainsSymTy_plug_of_hole C h)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem symValContainsSymTy_plug_cases {s₀ : SymId} {τ₀ : SymTy} {v : SymVal} :
    ∀ C : SymValCtx, symValContainsSymTy s₀ τ₀ (C.plug v) →
      symValContainsSymTy s₀ τ₀ v ∨ (s₀ ∈ symsInCtx C ∧ ∀ v', symValContainsSymTy s₀ τ₀ (C.plug v'))
  | .hole, h => Or.inl h
  | .box C, h => by
    cases h with | box h' =>
      exact (symValContainsSymTy_plug_cases C h').imp id fun ⟨hm, hf⟩ =>
        ⟨by simpa [symsInCtx, collectInCtx] using hm, fun v' => .box (hf v')⟩
  | .borrowMut _ C, h => by
    cases h with | borrowMut h' =>
      exact (symValContainsSymTy_plug_cases C h').imp id fun ⟨hm, hf⟩ =>
        ⟨by simpa [symsInCtx, collectInCtx] using hm, fun v' => .borrowMut (hf v')⟩
  | .loanShr _ C, h => by
    cases h with | loanShr h' =>
      exact (symValContainsSymTy_plug_cases C h').imp id fun ⟨hm, hf⟩ =>
        ⟨by simpa [symsInCtx, collectInCtx] using hm, fun v' => .loanShr (hf v')⟩
  | .tuple pre C post, h => by
    cases h with | tuple hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symsInVal_iff s₀ _).mpr (tgt_containsSymTy_of_ty hcf)⟩, fun _ => .tuple (by simp [h1]) hcf⟩
      · exact (symValContainsSymTy_plug_cases C hcf).imp id fun ⟨hm, hall⟩ =>
          ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun v' => .tuple (by simp) (hall v')⟩
      · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symsInVal_iff s₀ _).mpr (tgt_containsSymTy_of_ty hcf)⟩), fun _ => .tuple (by simp [h2]) hcf⟩
  | .variant _ _ _ pre C post, h => by
    cases h with | variant hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symsInVal_iff s₀ _).mpr (tgt_containsSymTy_of_ty hcf)⟩, fun _ => .variant (by simp [h1]) hcf⟩
      · exact (symValContainsSymTy_plug_cases C hcf).imp id fun ⟨hm, hall⟩ =>
          ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun v' => .variant (by simp) (hall v')⟩
      · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symsInVal_iff s₀ _).mpr (tgt_containsSymTy_of_ty hcf)⟩), fun _ => .variant (by simp [h2]) hcf⟩
  | .array _ pre C post, h => by
    cases h with | array hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symsInVal_iff s₀ _).mpr (tgt_containsSymTy_of_ty hcf)⟩, fun _ => .array (by simp [h1]) hcf⟩
      · exact (symValContainsSymTy_plug_cases C hcf).imp id fun ⟨hm, hall⟩ =>
          ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun v' => .array (by simp) (hall v')⟩
      · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symsInVal_iff s₀ _).mpr (tgt_containsSymTy_of_ty hcf)⟩), fun _ => .array (by simp [h2]) hcf⟩
  | .slice _ pre C post, h => by
    cases h with | slice hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symsInVal_iff s₀ _).mpr (tgt_containsSymTy_of_ty hcf)⟩, fun _ => .slice (by simp [h1]) hcf⟩
      · exact (symValContainsSymTy_plug_cases C hcf).imp id fun ⟨hm, hall⟩ =>
          ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun v' => .slice (by simp) (hall v')⟩
      · exact Or.inr ⟨by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symsInVal_iff s₀ _).mpr (tgt_containsSymTy_of_ty hcf)⟩), fun _ => .slice (by simp [h2]) hcf⟩
where
  tgt_containsSymTy_of_ty {s : SymId} {t : SymTy} {u : SymVal} (h : symValContainsSymTy s t u) : u.containsSym s = true := by
    induction h with
    | sym => simp [SymVal.containsSym]
    | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
    | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hf, ih⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem symValContainsSymBTy_plug_cases {s₀ : SymId} {τ₀ : SymTy} {v : SymVal} :
    ∀ C : SymValCtx, symValContainsSymBTy s₀ τ₀ (C.plug v) →
      symValContainsSymBTy s₀ τ₀ v ∨ (s₀ ∈ symBsInCtx C ∧ ∀ v', symValContainsSymBTy s₀ τ₀ (C.plug v'))
  | .hole, h => Or.inl h
  | .box C, h => by
    cases h with | box h' =>
      exact (symValContainsSymBTy_plug_cases C h').imp id fun ⟨hm, hf⟩ =>
        ⟨by simpa [symBsInCtx, collectInCtx] using hm, fun v' => .box (hf v')⟩
  | .borrowMut _ C, h => by
    cases h with | borrowMut h' =>
      exact (symValContainsSymBTy_plug_cases C h').imp id fun ⟨hm, hf⟩ =>
        ⟨by simpa [symBsInCtx, collectInCtx] using hm, fun v' => .borrowMut (hf v')⟩
  | .loanShr _ C, h => by
    cases h with | loanShr h' =>
      exact (symValContainsSymBTy_plug_cases C h').imp id fun ⟨hm, hf⟩ =>
        ⟨by simpa [symBsInCtx, collectInCtx] using hm, fun v' => .loanShr (hf v')⟩
  | .tuple pre C post, h => by
    cases h with | tuple hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symBsInVal_iff s₀ _).mpr (os_containsSymB_of_symValContains hcf)⟩, fun _ => .tuple (by simp [h1]) hcf⟩
      · exact (symValContainsSymBTy_plug_cases C hcf).imp id fun ⟨hm, hall⟩ =>
          ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun v' => .tuple (by simp) (hall v')⟩
      · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symBsInVal_iff s₀ _).mpr (os_containsSymB_of_symValContains hcf)⟩), fun _ => .tuple (by simp [h2]) hcf⟩
  | .variant _ _ _ pre C post, h => by
    cases h with | variant hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symBsInVal_iff s₀ _).mpr (os_containsSymB_of_symValContains hcf)⟩, fun _ => .variant (by simp [h1]) hcf⟩
      · exact (symValContainsSymBTy_plug_cases C hcf).imp id fun ⟨hm, hall⟩ =>
          ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun v' => .variant (by simp) (hall v')⟩
      · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symBsInVal_iff s₀ _).mpr (os_containsSymB_of_symValContains hcf)⟩), fun _ => .variant (by simp [h2]) hcf⟩
  | .array _ pre C post, h => by
    cases h with | array hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symBsInVal_iff s₀ _).mpr (os_containsSymB_of_symValContains hcf)⟩, fun _ => .array (by simp [h1]) hcf⟩
      · exact (symValContainsSymBTy_plug_cases C hcf).imp id fun ⟨hm, hall⟩ =>
          ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun v' => .array (by simp) (hall v')⟩
      · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symBsInVal_iff s₀ _).mpr (os_containsSymB_of_symValContains hcf)⟩), fun _ => .array (by simp [h2]) hcf⟩
  | .slice _ pre C post, h => by
    cases h with | slice hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨_, h1, (mem_symBsInVal_iff s₀ _).mpr (os_containsSymB_of_symValContains hcf)⟩, fun _ => .slice (by simp [h1]) hcf⟩
      · exact (symValContainsSymBTy_plug_cases C hcf).imp id fun ⟨hm, hall⟩ =>
          ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hm), fun v' => .slice (by simp) (hall v')⟩
      · exact Or.inr ⟨by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨_, h2, (mem_symBsInVal_iff s₀ _).mpr (os_containsSymB_of_symValContains hcf)⟩), fun _ => .slice (by simp [h2]) hcf⟩

end HoleTyAndRenameHelpers

end Aeneas.IrisWP
