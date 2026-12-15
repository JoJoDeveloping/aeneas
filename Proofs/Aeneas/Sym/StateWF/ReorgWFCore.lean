import Proofs.Aeneas.Sym.StateWF.CountingWF

/-!
# Symbolic Reorganization Well-Formedness Preservation (`Aeneas.Sym.StateWF.ReorgWF`)

Proves preservation of symbolic state well-formedness (`PartialStateWF`, `CountingWF`, and
`StateWF := PartialStateWF ∧ CountingWF`) across `ReorgOne`, `Reorg`, and `runReorgTrace?`
(`Proofs.Aeneas.Sym.Reorg`):

1. **Section 1**: `valToAbsEntries?` unconditional mask/entry bridges and generic
   `PartialStateWF` preservation across `SymLoanTarget.replaceWithVal?`.
2. **Section 2**: `PartialStateWF` preservation across every `ReorgOne` constructor
   (unblocked for `endMutLoan`, `endShrLoan`, `endShrBorHole`, `activateResBor`,
   `expandSym{Tuple,Struct,Box}`, `expandSymBBox`, `expandSymRef{Mut,Shr}`,
   `splitPendingMutBorrow{,Multi}`, `endAbs{Flat,Dag}`; guarded for `expandSymB{Tuple,Struct}`).
3. **Section 3**: Unblocked `CountingWF` & `StateWF` preservation for borrow/loan lifecycle,
   borrows-free expansion, and flat/DAG region-abstraction ending (`endAbsFlat`, `endAbsDag`).
4. **Section 4**: Guarded `CountingWF` & `StateWF` preservation for the 7 `.symB` /
   `splitPendingMutBorrow*` constructors pending Pass B2-5 `Reorg.lean` mask-filtering.
5. **Section 5**: Bundled `ReorgOneWFGuard`, `PartialStateWF.reorgOne_of_guard`,
   `CountingWF.reorgOne_of_guard`, `StateWF.reorgOne_of_guard`, `StateWF.reorg_of_guard`,
   `StateWF.of_runReorgTrace?_of_guard`, and kernel-checked `private example` canaries.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym

open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg

/-! ## Section 1: `valToAbsEntries?` Bridges & Generic `replaceWithVal?` Preservation -/

section ValToAbsAndReplaceWithVal

def reorgWF_loanShrFree : SymVal → Bool
  | .loanShr _ _ => false
  | .box inner | .borrowMut _ inner => reorgWF_loanShrFree inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; reorgWF_loanShrFree f
  | _ => true
termination_by v => sizeOf v

theorem reorgWF_valListToAbsEntries?_maskWF
    {fs : List SymVal} {es : List AbsProjEntry}
    (hrec : ∀ f ∈ fs, ∀ es_f, valToAbsEntries? f = some es_f → ∀ e ∈ es_f, AbsEntryMaskWF e)
    (h : valListToAbsEntries? fs = some es) :
    ∀ e ∈ es, AbsEntryMaskWF e := by
  induction fs generalizing es with
  | nil => rw [valListToAbsEntries?] at h; injection h with h'; subst h'; intro _ hm; cases hm
  | cons f rest ih =>
    rw [valListToAbsEntries?] at h
    cases hf : valToAbsEntries? f with
    | none => simp [hf] at h
    | some es_f =>
      rw [hf] at h
      cases hr : valListToAbsEntries? rest with
      | none => simp [hr] at h
      | some es_r =>
        rw [hr] at h
        dsimp only [bind, pure, Option.bind] at h
        simp only [Option.some.injEq] at h
        subst h
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hrec f (.head _) es_f hf e h1
        · exact ih (fun z hz => hrec z (.tail _ hz)) hr e h2

/-- Unconditional `AbsEntryMaskWF` for every entry produced by `valToAbsEntries? v = some es`. -/
theorem valToAbsEntries?_maskWF_uncond {v : SymVal} {es : List AbsProjEntry}
    (h : valToAbsEntries? v = some es) : ∀ e ∈ es, AbsEntryMaskWF e := by
  induction v using SymVal.ind generalizing es with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ | borrowFake _ =>
    rw [valToAbsEntries?] at h; injection h with h'; subst h'; intro _ hm; cases hm
  | borrowRes _ _ => rw [valToAbsEntries?] at h; cases h
  | loanMut _ _ | borrowMut _ _ _ | loanShr _ _ _ | borrowShr _ _ =>
    rw [valToAbsEntries?] at h
    injection h with h'; subst h'
    intro e he; simp only [List.mem_singleton] at he; subst he; simp [AbsEntryMaskWF]
  | symB σ₀ ty₀ =>
    rw [valToAbsEntries?] at h
    split at h
    · injection h with h'; subst h'; intro _ hm; cases hm
    · rename_i hnotEmpty
      injection h with h'; subst h'
      intro e he; simp only [List.mem_singleton] at he; subst he
      refine ⟨by simpa using hnotEmpty, (cntNoDup_eraseDups _ _ (Nat.le_refl _)).filter _, ?_, ?_⟩
      · intro hm; simp at hm
      · intro ρ hρ
        rw [SymTy.containsRegion_iff_mem_allRegions]
        exact List.mem_eraseDups.mp (List.mem_filter.mp hρ).1
  | box _ ih => rw [valToAbsEntries?] at h; exact ih h
  | tuple _ ih | variant _ _ _ _ ih | array _ _ ih | slice _ _ ih =>
    rw [valToAbsEntries?] at h
    exact reorgWF_valListToAbsEntries?_maskWF (fun f hf es_f hf' => ih f hf hf') h

theorem reorgWF_valListToAbsEntries?_absEntryWF {krate : Crate}
    {fs : List SymVal} {es : List AbsProjEntry}
    (hrec : ∀ f ∈ fs, ∀ es_f, valToAbsEntries? f = some es_f → ∀ e ∈ es_f, AbsEntryWF krate e)
    (h : valListToAbsEntries? fs = some es) :
    ∀ e ∈ es, AbsEntryWF krate e := by
  induction fs generalizing es with
  | nil => rw [valListToAbsEntries?] at h; injection h with h'; subst h'; intro _ hm; cases hm
  | cons f rest ih =>
    rw [valListToAbsEntries?] at h
    cases hf : valToAbsEntries? f with
    | none => simp [hf] at h
    | some es_f =>
      rw [hf] at h
      cases hr : valListToAbsEntries? rest with
      | none => simp [hr] at h
      | some es_r =>
        rw [hr] at h
        dsimp only [bind, pure, Option.bind] at h
        simp only [Option.some.injEq] at h
        subst h
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hrec f (.head _) es_f hf e h1
        · exact ih (fun z hz => hrec z (.tail _ hz)) hr e h2

theorem valToAbsEntries?_absEntryWF {krate : Crate} {v : SymVal} {es : List AbsProjEntry}
    (h : valToAbsEntries? v = some es)
    (hvwf : ValWF krate true v false)
    (hls : reorgWF_loanShrFree v = true ∨ ValWF krate false v false) :
    ∀ e ∈ es, AbsEntryWF krate e := by
  induction v using SymVal.ind generalizing es with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ | borrowFake _ =>
    rw [valToAbsEntries?] at h; injection h with h'; subst h'; intro _ hm; cases hm
  | borrowRes _ _ => rw [valToAbsEntries?] at h; cases h
  | loanMut _ _ | borrowShr _ _ =>
    rw [valToAbsEntries?] at h; injection h with h'; subst h'
    intro e he; simp only [List.mem_singleton] at he; subst he; simp [AbsEntryWF]
  | borrowMut ℓ₀ val₀ _ =>
    rw [valToAbsEntries?] at h; injection h with h'; subst h'
    intro e he; simp only [List.mem_singleton] at he; subst he
    exact (ValWF.borrowMut_iff _ _).mp hvwf
  | loanShr ℓ₀ snap₀ _ =>
    rw [valToAbsEntries?] at h; injection h with h'; subst h'
    intro e he; simp only [List.mem_singleton] at he; subst he
    rcases hls with hls' | hfalse
    · rw [reorgWF_loanShrFree.eq_def] at hls'; cases hls'
    · exact hfalse
  | symB σ₀ ty₀ =>
    rw [valToAbsEntries?] at h
    have hbor := (ValWF.symB_iff σ₀ ty₀).mp hvwf
    split at h
    · injection h with h'; subst h'; intro _ hm; cases hm
    · injection h with h'; subst h'
      intro e he; simp only [List.mem_singleton] at he; subst he; exact hbor
  | box inner ih =>
    rw [valToAbsEntries?] at h
    exact ih h ((ValWF.box_iff inner).mp hvwf)
      (hls.imp (fun h1 => by rw [reorgWF_loanShrFree.eq_def] at h1; exact h1)
               (fun h2 => (ValWF.box_iff inner).mp h2))
  | tuple fs ih =>
    rw [valToAbsEntries?] at h
    refine reorgWF_valListToAbsEntries?_absEntryWF (fun f hf es_f hf' => ih f hf hf'
      ((ValWF.tuple_iff fs).mp hvwf f hf)
      (hls.imp (fun h1 => by
          rw [reorgWF_loanShrFree.eq_def] at h1
          exact List.all_eq_true.mp h1 ⟨f, hf⟩ (List.mem_attach _ _))
        (fun h2 => (ValWF.tuple_iff fs).mp h2 f hf))) h
  | variant tid vid disc fs ih =>
    rw [valToAbsEntries?] at h
    refine reorgWF_valListToAbsEntries?_absEntryWF (fun f hf es_f hf' => ih f hf hf'
      (((ValWF.variant_iff tid vid disc fs).mp hvwf).2 f hf)
      (hls.imp (fun h1 => by
          rw [reorgWF_loanShrFree.eq_def] at h1
          exact List.all_eq_true.mp h1 ⟨f, hf⟩ (List.mem_attach _ _))
        (fun h2 => ((ValWF.variant_iff tid vid disc fs).mp h2).2 f hf))) h
  | array et fs ih =>
    rw [valToAbsEntries?] at h
    refine reorgWF_valListToAbsEntries?_absEntryWF (fun f hf es_f hf' => ih f hf hf'
      ((ValWF.array_iff et fs).mp hvwf f hf)
      (hls.imp (fun h1 => by
          rw [reorgWF_loanShrFree.eq_def] at h1
          exact List.all_eq_true.mp h1 ⟨f, hf⟩ (List.mem_attach _ _))
        (fun h2 => (ValWF.array_iff et fs).mp h2 f hf))) h
  | slice et fs ih =>
    rw [valToAbsEntries?] at h
    refine reorgWF_valListToAbsEntries?_absEntryWF (fun f hf es_f hf' => ih f hf hf'
      ((ValWF.slice_iff et fs).mp hvwf f hf)
      (hls.imp (fun h1 => by
          rw [reorgWF_loanShrFree.eq_def] at h1
          exact List.all_eq_true.mp h1 ⟨f, hf⟩ (List.mem_attach _ _))
        (fun h2 => (ValWF.slice_iff et fs).mp h2 f hf))) h

theorem reorgWF_valListToAbsEntries?_valSyms (σ : SymId)
    {fs : List SymVal} {es : List AbsProjEntry}
    (hrec : ∀ f ∈ fs, ∀ es_f, valToAbsEntries? f = some es_f →
      (es_f.flatMap valSymsInAbsEntry).count σ ≤ (symsInVal f).count σ)
    (h : valListToAbsEntries? fs = some es) :
    (es.flatMap valSymsInAbsEntry).count σ ≤ (fs.flatMap symsInVal).count σ := by
  induction fs generalizing es with
  | nil => rw [valListToAbsEntries?] at h; injection h with h'; subst h'; simp
  | cons f rest ih =>
    rw [valListToAbsEntries?] at h
    cases hf : valToAbsEntries? f with
    | none => simp [hf] at h
    | some es_f =>
      rw [hf] at h
      cases hr : valListToAbsEntries? rest with
      | none => simp [hr] at h
      | some es_r =>
        rw [hr] at h
        dsimp only [bind, pure, Option.bind] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [List.flatMap_append, List.flatMap_cons, List.count_append]
        have h1 := hrec f (.head _) es_f hf
        have h2 := ih (fun z hz => hrec z (.tail _ hz)) hr
        omega

theorem valToAbsEntries?_valSyms_le {v : SymVal} {es : List AbsProjEntry}
    (h : valToAbsEntries? v = some es) (σ : SymId) :
    (es.flatMap valSymsInAbsEntry).count σ ≤ (symsInVal v).count σ := by
  induction v using SymVal.ind generalizing es with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ | borrowFake _ =>
    rw [valToAbsEntries?] at h; injection h with h'; subst h'; simp
  | borrowRes _ _ => rw [valToAbsEntries?] at h; cases h
  | loanMut _ _ | borrowShr _ _ =>
    rw [valToAbsEntries?] at h; injection h with h'; subst h'; simp [valSymsInAbsEntry]
  | borrowMut _ val₀ _ =>
    rw [valToAbsEntries?] at h; injection h with h'; subst h'
    simp [valSymsInAbsEntry, symsInVal, collectInVal_borrowMut]
  | loanShr _ snap₀ _ =>
    rw [valToAbsEntries?] at h; injection h with h'; subst h'
    simp [valSymsInAbsEntry, symsInVal, collectInVal_loanShr]
  | symB _ _ =>
    rw [valToAbsEntries?] at h; split at h
    · injection h with h'; subst h'; simp
    · injection h with h'; subst h'; simp [valSymsInAbsEntry]
  | box _ ih =>
    rw [valToAbsEntries?] at h
    simpa [symsInVal, collectInVal_box] using ih h
  | tuple _ ih =>
    rw [valToAbsEntries?] at h
    simpa [symsInVal, collectInVal_tuple] using reorgWF_valListToAbsEntries?_valSyms σ (fun f hf es_f hf' => ih f hf hf') h
  | variant _ _ _ _ ih =>
    rw [valToAbsEntries?] at h
    simpa [symsInVal, collectInVal_variant] using reorgWF_valListToAbsEntries?_valSyms σ (fun f hf es_f hf' => ih f hf hf') h
  | array _ _ ih =>
    rw [valToAbsEntries?] at h
    simpa [symsInVal, collectInVal_array] using reorgWF_valListToAbsEntries?_valSyms σ (fun f hf es_f hf' => ih f hf hf') h
  | slice _ _ ih =>
    rw [valToAbsEntries?] at h
    simpa [symsInVal, collectInVal_slice] using reorgWF_valListToAbsEntries?_valSyms σ (fun f hf es_f hf' => ih f hf hf') h

theorem reorgWF_absEntry_loanVal?_valSyms {e : AbsProjEntry} {v : SymVal}
    (hv : e.loanVal? = some v) :
    (∀ ℓ, (mutLoansInAbsEntry e).count ℓ = (mutLoansInVal v).count ℓ) ∧
    (∀ ℓ, (mutBorrowsInAbsEntry e).count ℓ = (mutBorrowsInVal v).count ℓ) ∧
    (∀ ℓ, (shrLoansInAbsEntry e).count ℓ = (shrLoansInVal v).count ℓ) ∧
    (∀ σ, (valSymsInAbsEntry e).count σ = (symsInVal v).count σ) := by
  cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> try contradiction
  all_goals injection hv with heq; subst heq
  · exact ⟨fun _ => by simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal],
           fun _ => by simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal],
           fun _ => by simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal],
           fun _ => by simp [valSymsInAbsEntry, symsInVal, collectInVal]⟩
  · exact ⟨fun _ => by simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal_borrowMut],
           fun _ => by simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal_borrowMut],
           fun _ => by simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal_borrowMut],
           fun _ => by simp [valSymsInAbsEntry, symsInVal, collectInVal_borrowMut]⟩
  · exact ⟨fun _ => by simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal_loanShr],
           fun _ => by simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal_loanShr],
           fun _ => by simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal_loanShr],
           fun _ => by simp [valSymsInAbsEntry, symsInVal, collectInVal_loanShr]⟩
  · exact ⟨fun _ => by simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal],
           fun _ => by simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal],
           fun _ => by simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal],
           fun _ => by simp [valSymsInAbsEntry, symsInVal, collectInVal]⟩

theorem reorgWF_absHole_read?_mem_abs {Ω : SymState} {aid : AbsId} {idx : Nat} {C : SymValCtx}
    {v : SymVal} (hread : (SymLoanTarget.absHole aid idx C).read? Ω = some v) :
    ∃ A e v_root, Ω.findAbs? aid = some A ∧ A ∈ Ω.abs ∧ A.entries[idx]? = some e ∧
      e.loanVal? = some v_root ∧ C.extract? v_root = some v := by
  simp only [SymLoanTarget.read?] at hread
  cases hfa : Ω.findAbs? aid with
  | none => simp [hfa] at hread
  | some A =>
    simp only [hfa] at hread
    cases he : A.entries[idx]? with
    | none => simp [he] at hread
    | some e =>
      simp only [he, Option.bind_eq_some_iff] at hread
      rcases hread with ⟨v_root, hv, hex⟩
      exact ⟨A, e, v_root, rfl, List.mem_of_find?_eq_some hfa, he, hv, hex⟩

theorem reorgWF_list_set_eq_take_drop {α : Type} :
    ∀ (xs : List α) (idx : Nat) (x y : α),
      xs[idx]? = some x →
      xs = xs.take idx ++ [x] ++ xs.drop (idx + 1) ∧
      xs.set idx y = xs.take idx ++ [y] ++ xs.drop (idx + 1)
  | [], _, _, _, h => by simp at h
  | _ :: xs, 0, _, _, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp
  | a :: xs, idx + 1, x, y, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨h1, h2⟩ := reorgWF_list_set_eq_take_drop xs idx x y h
    exact ⟨by simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]; rw [← h1],
           by simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]; rw [← h2]⟩

theorem reorgWF_noMixedLoans_of_sub {Ω Ω' : SymState} {Ps Pm Pb : LLBC.Loan → Prop}
    (hnm : Ω.NoMixedLoans)
    (hsub : ∀ ℓ, (Ω'.containsLoanShr ℓ → Ω.containsLoanShr ℓ ∨ Ps ℓ) ∧
                 (Ω'.containsLoanMut ℓ → Ω.containsLoanMut ℓ ∨ Pm ℓ) ∧
                 (Ω'.containsBorrowMut ℓ → Ω.containsBorrowMut ℓ ∨ Pb ℓ))
    (hnewS : ∀ ℓ, Ps ℓ → ¬ Pm ℓ ∧ ¬ Pb ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ)
    (hnewM : ∀ ℓ, Pm ℓ → ¬ Ω.containsLoanShr ℓ)
    (hnewB : ∀ ℓ, Pb ℓ → ¬ Ω.containsLoanShr ℓ) : Ω'.NoMixedLoans := by
  intro ℓ hls
  rcases (hsub ℓ).1 hls with hΩs | hps
  · have h := hnm ℓ hΩs
    exact ⟨fun hm => (hsub ℓ).2.1 hm |>.elim h.1 (fun hp => hnewM ℓ hp hΩs),
           fun hb => (hsub ℓ).2.2 hb |>.elim h.2 (fun hp => hnewB ℓ hp hΩs)⟩
  · have h := hnewS ℓ hps
    exact ⟨fun hm => (hsub ℓ).2.1 hm |>.elim h.2.2.1 h.1,
           fun hb => (hsub ℓ).2.2 hb |>.elim h.2.2.2 h.2.1⟩

theorem reorgWF_staticLoansWF_of_sub {Ω Ω' : SymState} {Pr : LLBC.Loan → Prop}
    (hst : Ω.StaticLoansWF) (hnm' : Ω'.NoMixedLoans)
    (heq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
    (hsubR : ∀ ℓ, Ω'.containsBorrowRes ℓ → Ω.containsBorrowRes ℓ ∨ Pr ℓ)
    (hnoR : ∀ ℓ ty, Ω.getStaticLoan? ℓ = some ty → ¬ Pr ℓ) : Ω'.StaticLoansWF := by
  intro ℓ ty hget; rw [heq] at hget; have hs0 := hst ℓ ty hget
  have hls : Ω'.containsLoanShr ℓ :=
    Or.inr (Or.inr (Or.inl (by change (Ω'.getStaticLoan? ℓ).isSome = true; rw [heq, hget]; rfl)))
  exact ⟨(hnm' ℓ hls).1, (hnm' ℓ hls).2, fun hr => (hsubR ℓ hr).elim hs0.2.2 (hnoR ℓ ty hget)⟩

theorem reorgWF_uniqueSym_of_delta {Ω Ω' : SymState} (h : Ω.UniqueSym)
    (hδ : ∀ σ, Ω'.allValSyms.count σ ≤ Ω.allValSyms.count σ ∨
      (¬ Ω.containsValSym σ ∧ Ω'.allValSyms.count σ ≤ 1)) : Ω'.UniqueSym := by
  rw [SymState.UniqueSym, nodup_iff_count_le_one] at h ⊢
  exact fun σ => (hδ σ).elim (fun hle => Nat.le_trans hle (h σ)) And.right

theorem reorgWF_uniqueLoanDefs_of_delta {Ω Ω' : SymState} (h : Ω.UniqueLoanDefs)
    (hδ : ∀ ℓ, Ω'.allLoanDefs.count ℓ ≤ Ω.allLoanDefs.count ℓ ∨
      (Ω.LoanFresh ℓ ∧ Ω'.allLoanDefs.count ℓ ≤ 1)) : Ω'.UniqueLoanDefs := by
  rw [SymState.UniqueLoanDefs, nodup_iff_count_le_one] at h ⊢
  exact fun ℓ => (hδ ℓ).elim (fun hle => Nat.le_trans hle (h ℓ)) And.right

theorem reorgWF_uniqueBorrowMut_of_delta {Ω Ω' : SymState} (h : Ω.UniqueBorrowMut)
    (hδ : ∀ ℓ, Ω'.allMutBorrows.count ℓ ≤ Ω.allMutBorrows.count ℓ ∨
      (¬ Ω.containsBorrowMut ℓ ∧ Ω'.allMutBorrows.count ℓ ≤ 1)) : Ω'.UniqueBorrowMut := by
  rw [SymState.uniqueBorrowMut_iff_nodup_allMutBorrows, nodup_iff_count_le_one] at h ⊢
  exact fun ℓ => (hδ ℓ).elim (fun hle => Nat.le_trans hle (h ℓ)) And.right

theorem reorgWF_allLoanDefs_count_eq_zero_of_fresh {Ω : SymState} {ℓ : LLBC.Loan}
    (hf : Ω.LoanFresh ℓ) : Ω.allLoanDefs.count ℓ = 0 :=
  List.count_eq_zero.mpr fun hm => (List.mem_append.mp hm).elim
    (fun hm' => hf (SymState.containsLoan_of_containsLoanMut ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp hm')))
    (fun hs' => hf (SymState.containsLoan_of_containsLoanShr ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp hs')))

/-- Preservation of `PartialStateWF` across an arbitrary `SymLoanTarget.replaceWithVal?`
    (covering both `symHole` and `absHole` with `.hole` or `C ≠ .hole`). -/
theorem PartialStateWF_replaceWithVal? {krate : Crate} {Ω Ω' : SymState}
    {t : SymLoanTarget} {v_old w : SymVal}
    (hwf : PartialStateWF krate Ω) (hread : t.read? Ω = some v_old)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hrep : t.replaceWithVal? Ω w = some Ω')
    (hw_hole : ∀ aid idx, t = .absHole aid idx .hole → ∀ es, valToAbsEntries? w = some es →
      ∀ e ∈ es, AbsEntryWF krate e)
    (hw_sym : ∀ h₀, t = .symHole h₀ → ValWF krate false w true)
    (hw_abs : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole →
      ∀ A e, Ω.findAbs? aid = some A → A.entries[idx]? = some e →
      match e with | .loanShr _ _ => ValWF krate false w false | _ => ValWF krate true w false)
    (hnoStack_sym : ∀ h₀, t = .symHole h₀ → h₀.ctx.endsInLoanShr = false ∨ w.isLoanShr = false)
    (hnoStack_abs : ∀ aid idx C, t = .absHole aid idx C → C.endsInLoanShr = false ∨ w.isLoanShr = false)
    (hsyms : ∀ σ, (symsInVal w).count σ ≤ (symsInVal v_old).count σ ∨
      (¬ Ω.containsValSym σ ∧ (symsInVal w).count σ ≤ 1))
    (hmutLoans : ∀ ℓ, (mutLoansInVal w).count ℓ ≤ (mutLoansInVal v_old).count ℓ ∨
      ((Ω.LoanFresh ℓ ∨ (t.insideAbs = true ∧ ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsLoanShr ℓ)) ∧
        (mutLoansInVal w).count ℓ ≤ 1))
    (hshrLoans : ∀ ℓ, (shrLoansInVal w).count ℓ ≤ (shrLoansInVal v_old).count ℓ ∨
      (Ω.LoanFresh ℓ ∧ (shrLoansInVal w).count ℓ ≤ 1))
    (hmutBor : ∀ ℓ, (mutBorrowsInVal w).count ℓ ≤ (mutBorrowsInVal v_old).count ℓ ∨
      (¬ Ω.containsBorrowMut ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ (mutBorrowsInVal w).count ℓ ≤ 1))
    (hnoMix : ∀ ℓ, w.containsLoanShr ℓ = true →
      w.containsLoanMut ℓ = false ∧ w.containsBorrowMut ℓ = false ∧
      (v_old.containsLoanShr ℓ = true ∨ (¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ)))
    (hnoMixMut : ∀ ℓ, (w.containsLoanMut ℓ = true ∨ w.containsBorrowMut ℓ = true) →
      v_old.containsLoanMut ℓ = true ∨ v_old.containsBorrowMut ℓ = true ∨ ¬ Ω.containsLoanShr ℓ)
    (hresStat : ∀ ℓ, w.containsBorrowRes ℓ = true → (Ω.getStaticLoan? ℓ).isNone = true) :
    PartialStateWF krate Ω' := by
  cases t with
  | symHole h =>
    exact PartialStateWF_write?_hole hwf hread hrep (hw_sym h rfl)
      (hnoStack_sym h rfl) hsyms
      (fun ℓ => (hmutLoans ℓ).imp id (fun ⟨hf, hm⟩ => ⟨hf.elim id (fun h0 => by cases h0.1), hm⟩))
      hshrLoans hmutBor hnoMix hnoMixMut hresStat
  | absHole aid idx C =>
    obtain ⟨A, e, v_root, hfa, hA_mem, he, hv, hex⟩ := reorgWF_absHole_read?_mem_abs hread
    have hu := huniq aid rfl
    have hAWF : AbsWF krate A := hwf.absWF A hA_mem
    have heWF : AbsEntryWF krate e := hAWF.entriesWF e (List.mem_of_getElem? he)
    rw [SymValCtx.extract?_eq_some_iff] at hex
    simp only [SymLoanTarget.replaceWithVal?, hfa, he, hv, SymValCtx.extract?_eq_some_iff.mpr hex,
      Option.isSome_some, ↓reduceIte] at hrep
    have step_slice : ∀ (es' : List AbsProjEntry),
        Ω' = Ω.updateAbsEntries aid (A.entries.take idx ++ es' ++ A.entries.drop (idx + 1)) →
        (∀ x ∈ es', AbsEntryWF krate x) →
        (∀ ℓ, (es'.flatMap mutLoansInAbsEntry).count ℓ ≤ (mutLoansInAbsEntry e).count ℓ ∨
          (¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ (es'.flatMap mutLoansInAbsEntry).count ℓ ≤ 1)) →
        (∀ ℓ, (es'.flatMap shrLoansInAbsEntry).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ ∨
          (Ω.LoanFresh ℓ ∧ (es'.flatMap shrLoansInAbsEntry).count ℓ ≤ 1)) →
        (∀ ℓ, (es'.flatMap mutBorrowsInAbsEntry).count ℓ ≤ (mutBorrowsInAbsEntry e).count ℓ ∨
          (¬ Ω.containsBorrowMut ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ (es'.flatMap mutBorrowsInAbsEntry).count ℓ ≤ 1)) →
        (∀ σ, (es'.flatMap valSymsInAbsEntry).count σ ≤ (valSymsInAbsEntry e).count σ ∨
          (¬ Ω.containsValSym σ ∧ (es'.flatMap valSymsInAbsEntry).count σ ≤ 1)) →
        (∀ ℓ, (es'.any (·.containsLoanShr ℓ) = true) →
          es'.any (·.containsLoanMut ℓ) = false ∧ es'.any (·.containsBorrowMut ℓ) = false ∧
          (e.containsLoanShr ℓ = true ∨ (¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ))) →
        (∀ ℓ, (es'.any (·.containsLoanMut ℓ) = true ∨ es'.any (·.containsBorrowMut ℓ) = true) →
          e.containsLoanMut ℓ = true ∨ e.containsBorrowMut ℓ = true ∨ ¬ Ω.containsLoanShr ℓ) →
        PartialStateWF krate Ω' := by
      intro es' rfl hesWF cML cSL cMB cSym cMixS cMixM
      obtain ⟨hA_eq, _⟩ := reorgWF_list_set_eq_take_drop A.entries idx e e he
      have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hfa hu
      have hpermΩ' := cntPerm_updateAbsEntries_of_findAbs? (A.entries.take idx ++ es' ++ A.entries.drop (idx + 1)) hfa hu
      let A' : RegionAbs := { A with entries := A.entries.take idx ++ es' ++ A.entries.drop (idx + 1) }
      have hA'WF : AbsWF krate A' := hAWF.withEntries fun x hx => by
        simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact hAWF.entriesWF x (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hx))
        · exact hesWF x hx
        · exact hAWF.entriesWF x (hA_eq ▸ List.mem_append_right _ hx)
      have hsplit_count : ∀ (g : AbsProjEntry → List Nat) (a : Nat),
          (A.entries.flatMap g).count a + (es'.flatMap g).count a =
          (A'.entries.flatMap g).count a + (g e).count a := fun g a => by
        dsimp only [A']
        conv => lhs; rw [hA_eq]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
        omega
      have habs_sub : ∀ (P : AbsProjEntry → Bool) (ℓ : LLBC.Loan),
          (∃ B ∈ (Ω.updateAbsEntries aid (A.entries.take idx ++ es' ++ A.entries.drop (idx + 1))).abs,
            B.entries.any P = true) →
          (∃ B ∈ Ω.abs, B.entries.any P = true) ∨ (es'.any P = true ∧ P e = false) := by
        intro P ℓ ⟨B, hB, hBP⟩
        rcases List.mem_cons.mp (hpermΩ'.subset hB) with rfl | hBrem
        · simp only [List.any_append, Bool.or_eq_true] at hBP
          rcases hBP with (hp | hp) | hp
          · exact Or.inl ⟨A, hA_mem, by rw [hA_eq]; simp [List.any_append, hp]⟩
          · by_cases hpe : P e = true
            · exact Or.inl ⟨A, hA_mem, by rw [hA_eq]; simp [List.any_append, hpe]⟩
            · exact Or.inr ⟨hp, Bool.eq_false_iff.mpr hpe⟩
          · exact Or.inl ⟨A, hA_mem, by rw [hA_eq]; simp [List.any_append, hp]⟩
        · exact Or.inl ⟨B, hpermΩ.symm.subset (.tail _ hBrem), hBP⟩
      have hsub_all : ∀ ℓ,
          ((Ω.updateAbsEntries aid (A.entries.take idx ++ es' ++ A.entries.drop (idx + 1))).containsLoanShr ℓ →
            Ω.containsLoanShr ℓ ∨ (es'.any (·.containsLoanShr ℓ) = true ∧ e.containsLoanShr ℓ = false)) ∧
          ((Ω.updateAbsEntries aid (A.entries.take idx ++ es' ++ A.entries.drop (idx + 1))).containsLoanMut ℓ →
            Ω.containsLoanMut ℓ ∨ (es'.any (·.containsLoanMut ℓ) = true ∧ e.containsLoanMut ℓ = false)) ∧
          ((Ω.updateAbsEntries aid (A.entries.take idx ++ es' ++ A.entries.drop (idx + 1))).containsBorrowMut ℓ →
            Ω.containsBorrowMut ℓ ∨ (es'.any (·.containsBorrowMut ℓ) = true ∧ e.containsBorrowMut ℓ = false)) := fun ℓ => by
        refine ⟨?_, ?_, ?_⟩
        · rintro (h1 | h2 | h3 | h4)
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr (Or.inl h2))
          · exact Or.inl (Or.inr (Or.inr (Or.inl h3)))
          · exact (habs_sub (·.containsLoanShr ℓ) ℓ h4).imp (fun h => Or.inr (Or.inr (Or.inr h))) id
        · rintro (h1 | h2 | h3)
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr (Or.inl h2))
          · exact (habs_sub (·.containsLoanMut ℓ) ℓ h3).imp (fun h => Or.inr (Or.inr h)) id
        · rintro (h1 | h2 | h3)
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr (Or.inl h2))
          · exact (habs_sub (·.containsBorrowMut ℓ) ℓ h3).imp (fun h => Or.inr (Or.inr h)) id
      have hnoMix' : (Ω.updateAbsEntries aid (A.entries.take idx ++ es' ++ A.entries.drop (idx + 1))).NoMixedLoans := by
        refine reorgWF_noMixedLoans_of_sub hwf.noMixedLoans hsub_all ?_ ?_ ?_
        · rintro ℓ ⟨hs, hne⟩
          obtain ⟨hm, hb, hor⟩ := cMixS ℓ hs
          rcases hor with he' | ⟨hnm, hnb⟩
          · rw [he'] at hne; cases hne
          · exact ⟨fun h => absurd h.1 (by simp [hm]), fun h => absurd h.1 (by simp [hb]), hnm, hnb⟩
        · rintro ℓ ⟨hm, hne⟩ hΩs
          rcases cMixM ℓ (Or.inl hm) with he' | he' | hn
          · rw [he'] at hne; cases hne
          · exact (hwf.noMixedLoans ℓ hΩs).2 (Or.inr (Or.inr ⟨A, hA_mem,
              List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, he'⟩⟩))
          · exact hn hΩs
        · rintro ℓ ⟨hb, hne⟩ hΩs
          rcases cMixM ℓ (Or.inr hb) with he' | he' | hn
          · exact (hwf.noMixedLoans ℓ hΩs).1 (Or.inr (Or.inr ⟨A, hA_mem,
              List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, he'⟩⟩))
          · rw [he'] at hne; cases hne
          · exact hn hΩs
      refine
        { localsWF := hwf.localsWF
          anonsWF := hwf.anonsWF
          absWF := fun B hB => by
            rcases List.mem_cons.mp (hpermΩ'.subset hB) with rfl | hBrem
            · exact hA'WF
            · exact hwf.absWF B (hpermΩ.symm.subset (.tail _ hBrem))
          allUniqueAbs := hwf.allUniqueAbs.updateAbsEntries aid _
          parentsWF := hwf.parentsWF.updateAbsEntries aid _
          noMixedLoans := hnoMix'
          staticLoansWF := reorgWF_staticLoansWF_of_sub hwf.staticLoansWF hnoMix' (fun _ => rfl)
            (fun ℓ hr => Or.inl hr) (fun _ _ _ h => h)
          uniqueSym := reorgWF_uniqueSym_of_delta hwf.uniqueSym fun σ => by
            rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
            have h1 := cntPerm_sum_map hpermΩ (fun B : RegionAbs => (valSymsInAbs B).count σ)
            have h2 := cntPerm_sum_map hpermΩ' (fun B : RegionAbs => (valSymsInAbs B).count σ)
            simp only [List.map_cons, List.sum_cons] at h1 h2
            have hs := hsplit_count valSymsInAbsEntry σ
            dsimp only [SymState.absCountValSym, valSymsInAbs, A'] at h1 h2 hs ⊢
            change _ + _ + ((Ω.updateAbsEntries aid _).abs.map fun B => (B.entries.flatMap valSymsInAbsEntry).count σ).sum ≤ _ ∨ _
            have hloc : (Ω.updateAbsEntries aid (List.take idx A.entries ++ es' ++ List.drop (idx + 1) A.entries)).locals = Ω.locals := rfl
            have han : (Ω.updateAbsEntries aid (List.take idx A.entries ++ es' ++ List.drop (idx + 1) A.entries)).anons = Ω.anons := rfl
            rw [hloc, han]
            rcases cSym σ with hle | ⟨hnf, hle1⟩
            · left; omega
            · right; refine ⟨hnf, ?_⟩
              have hz : Ω.allValSyms.count σ = 0 :=
                List.count_eq_zero.mpr (mt (Ω.mem_allValSyms_iff_containsValSym σ).mp hnf)
              rw [SymState.count_allValSyms_eq] at hz
              dsimp only [SymState.absCountValSym, valSymsInAbs] at hz
              have he0 : (valSymsInAbsEntry e).count σ = 0 := List.count_eq_zero.mpr fun hm => by
                have h1' : 1 ≤ (A.entries.flatMap valSymsInAbsEntry).count σ :=
                  List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨e, List.mem_of_getElem? he, hm⟩)
                have := ProjCoverageWF.cntLe_sum_of_mem (f := fun B : RegionAbs => (B.entries.flatMap valSymsInAbsEntry).count σ) hA_mem
                omega
              omega
          uniqueLoanDefs := by
            rw [SymState.UniqueLoanDefs, nodup_iff_count_le_one]; intro ℓ
            have hΩ := (nodup_iff_count_le_one Ω.allLoanDefs).mp hwf.uniqueLoanDefs ℓ
            rw [SymState.count_allLoanDefs_eq] at hΩ ⊢
            have hpM1 := (cntPerm_flatMap hpermΩ mutLoansInAbs).count_eq ℓ
            have hpM2 := (cntPerm_flatMap hpermΩ' mutLoansInAbs).count_eq ℓ
            have hpS1 := (cntPerm_flatMap hpermΩ shrLoansInAbs).count_eq ℓ
            have hpS2 := (cntPerm_flatMap hpermΩ' shrLoansInAbs).count_eq ℓ
            simp only [List.flatMap_cons, List.count_append] at hpM1 hpM2 hpS1 hpS2
            have hsM := hsplit_count mutLoansInAbsEntry ℓ
            have hsS := hsplit_count shrLoansInAbsEntry ℓ
            have hstat_eq : (Ω.updateAbsEntries aid (A.entries.take idx ++ es' ++ A.entries.drop (idx + 1))).getStaticLoan? ℓ =
                Ω.getStaticLoan? ℓ := rfl
            simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, hstat_eq]
            dsimp only [mutLoansInAbs, shrLoansInAbs, A'] at hpM1 hpM2 hpS1 hpS2 hsM hsS
            have hnotMS_zero : ¬ Ω.containsLoanMut ℓ → ¬ Ω.containsLoanShr ℓ →
                Ω.allLoanDefs.count ℓ = 0 ∧
                (mutLoansInAbsEntry e).count ℓ = 0 ∧ (shrLoansInAbsEntry e).count ℓ = 0 := fun hnm hns =>
              ⟨List.count_eq_zero.mpr fun hm => (List.mem_append.mp hm).elim
                 (fun hm' => hnm ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp hm'))
                 (fun hs' => hns ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp hs')),
               List.count_eq_zero.mpr fun hm => hnm (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr
                 ⟨e, List.mem_of_getElem? he, (mem_mutLoansInAbsEntry_iff ℓ e).mp hm⟩⟩)),
               List.count_eq_zero.mpr fun hs => hns (Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr
                 ⟨e, List.mem_of_getElem? he, (mem_shrLoansInAbsEntry_iff ℓ e).mp hs⟩⟩)))⟩
            rcases cML ℓ with hm1 | ⟨hnm1, hns1, hm2⟩ <;> rcases cSL ℓ with hs1 | ⟨hf2, hs2⟩
            · omega
            · obtain ⟨hz, hme, _⟩ := hnotMS_zero hf2.not_containsLoanMut hf2.not_containsLoanShr
              rw [SymState.count_allLoanDefs_eq] at hz; omega
            · obtain ⟨hz, _, hse⟩ := hnotMS_zero hnm1 hns1
              rw [SymState.count_allLoanDefs_eq] at hz; omega
            · obtain ⟨hz, hme, hse⟩ := hnotMS_zero hnm1 hns1
              rw [SymState.count_allLoanDefs_eq] at hz
              by_cases hes : es'.any (·.containsLoanShr ℓ) = true
              · have hem : (es'.flatMap mutLoansInAbsEntry).count ℓ = 0 := by
                  rw [List.count_eq_zero, List.mem_flatMap]
                  rintro ⟨x, hx, hxm⟩
                  rw [mem_mutLoansInAbsEntry_iff] at hxm
                  have hbm := (cMixS ℓ hes).1
                  rw [List.any_eq_false] at hbm
                  exact absurd hxm (by simp [hbm x hx])
                omega
              · have hes0 : (es'.flatMap shrLoansInAbsEntry).count ℓ = 0 := by
                  rw [List.count_eq_zero, List.mem_flatMap]
                  rintro ⟨x, hx, hxs⟩
                  rw [mem_shrLoansInAbsEntry_iff] at hxs
                  have hbs : es'.any (·.containsLoanShr ℓ) = true := List.any_eq_true.mpr ⟨x, hx, hxs⟩
                  exact hes hbs
                omega
          uniqueBorrowMut := reorgWF_uniqueBorrowMut_of_delta hwf.uniqueBorrowMut fun ℓ => by
            rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
            have hp1 := (cntPerm_flatMap hpermΩ mutBorrowsInAbs).count_eq ℓ
            have hp2 := (cntPerm_flatMap hpermΩ' mutBorrowsInAbs).count_eq ℓ
            simp only [List.flatMap_cons, List.count_append] at hp1 hp2
            have hs := hsplit_count mutBorrowsInAbsEntry ℓ
            simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
            dsimp only [mutBorrowsInAbs, A'] at hp1 hp2 hs
            rcases cMB ℓ with hle | ⟨hnb, _, hle1⟩
            · left; omega
            · right; refine ⟨hnb, ?_⟩
              have hz : Ω.allMutBorrows.count ℓ = 0 :=
                List.count_eq_zero.mpr (mt (mem_allMutBorrows_iff_containsBorrowMut Ω ℓ).mp hnb)
              rw [SymState.count_allMutBorrows_eq] at hz
              have he0 : (mutBorrowsInAbsEntry e).count ℓ = 0 := List.count_eq_zero.mpr fun hm =>
                hnb (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he,
                  (mem_mutBorrowsInAbsEntry_iff ℓ e).mp hm⟩⟩))
              omega }
    by_cases hCh : C = .hole
    · subst hCh
      simp only [SymValCtx.plug] at hex; subst hex
      simp only [Option.map_eq_some_iff] at hrep
      rcases hrep with ⟨es, hes, rfl⟩
      obtain ⟨c1, c2, c3, _, _, _, _⟩ := valToAbsEntries?_counts w es hes
      obtain ⟨e1, e2, e3, e4⟩ := reorgWF_absEntry_loanVal?_valSyms hv
      have hes_ls : ∀ ℓ, es.any (·.containsLoanShr ℓ) = true ↔ w.containsLoanShr ℓ = true := fun ℓ => by
        rw [List.any_eq_true]
        constructor
        · rintro ⟨x, hx, hcx⟩
          exact (mem_shrLoansInVal_iff ℓ w).mp (List.count_pos_iff.mp (c3 ℓ ▸ List.count_pos_iff.mpr
            (List.mem_flatMap.mpr ⟨x, hx, (mem_shrLoansInAbsEntry_iff ℓ x).mpr hcx⟩)))
        · intro hcw
          obtain ⟨x, hx, hxm⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp
            (c3 ℓ ▸ List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ w).mpr hcw)))
          exact ⟨x, hx, (mem_shrLoansInAbsEntry_iff ℓ x).mp hxm⟩
      have hes_lm : ∀ ℓ, es.any (·.containsLoanMut ℓ) = true ↔ w.containsLoanMut ℓ = true := fun ℓ => by
        rw [List.any_eq_true]
        constructor
        · rintro ⟨x, hx, hcx⟩
          exact (mem_mutLoansInVal_iff ℓ w).mp (List.count_pos_iff.mp (c1 ℓ ▸ List.count_pos_iff.mpr
            (List.mem_flatMap.mpr ⟨x, hx, (mem_mutLoansInAbsEntry_iff ℓ x).mpr hcx⟩)))
        · intro hcw
          obtain ⟨x, hx, hxm⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp
            (c1 ℓ ▸ List.count_pos_iff.mpr ((mem_mutLoansInVal_iff ℓ w).mpr hcw)))
          exact ⟨x, hx, (mem_mutLoansInAbsEntry_iff ℓ x).mp hxm⟩
      have hes_bm : ∀ ℓ, es.any (·.containsBorrowMut ℓ) = true ↔ w.containsBorrowMut ℓ = true := fun ℓ => by
        rw [List.any_eq_true]
        constructor
        · rintro ⟨x, hx, hcx⟩
          exact (mem_mutBorrowsInVal_iff ℓ w).mp (List.count_pos_iff.mp (c2 ℓ ▸ List.count_pos_iff.mpr
            (List.mem_flatMap.mpr ⟨x, hx, (mem_mutBorrowsInAbsEntry_iff ℓ x).mpr hcx⟩)))
        · intro hcw
          obtain ⟨x, hx, hxm⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp
            (c2 ℓ ▸ List.count_pos_iff.mpr ((mem_mutBorrowsInVal_iff ℓ w).mpr hcw)))
          exact ⟨x, hx, (mem_mutBorrowsInAbsEntry_iff ℓ x).mp hxm⟩
      have he_ls : ∀ ℓ, e.containsLoanShr ℓ = true ↔ v_root.containsLoanShr ℓ = true := fun ℓ => by
        rw [← mem_shrLoansInAbsEntry_iff, ← List.count_pos_iff, e3 ℓ, List.count_pos_iff, mem_shrLoansInVal_iff]
      have he_lm : ∀ ℓ, e.containsLoanMut ℓ = true ↔ v_root.containsLoanMut ℓ = true := fun ℓ => by
        rw [← mem_mutLoansInAbsEntry_iff, ← List.count_pos_iff, e1 ℓ, List.count_pos_iff, mem_mutLoansInVal_iff]
      have he_bm : ∀ ℓ, e.containsBorrowMut ℓ = true ↔ v_root.containsBorrowMut ℓ = true := fun ℓ => by
        rw [← mem_mutBorrowsInAbsEntry_iff, ← List.count_pos_iff, e2 ℓ, List.count_pos_iff, mem_mutBorrowsInVal_iff]
      refine step_slice es rfl (hw_hole aid idx rfl es hes)
        (fun ℓ => by
          rw [c1 ℓ, e1 ℓ]
          exact (hmutLoans ℓ).imp id (fun ⟨hf, hm⟩ =>
            ⟨hf.elim (fun h => h.not_containsLoanMut) (fun h => h.2.1),
             hf.elim (fun h => h.not_containsLoanShr) (fun h => h.2.2), hm⟩))
        (fun ℓ => by rw [c3 ℓ, e3 ℓ]; exact hshrLoans ℓ)
        (fun ℓ => by rw [c2 ℓ, e2 ℓ]; exact hmutBor ℓ)
        (fun σ => by
          have hv := valToAbsEntries?_valSyms_le hes σ
          rw [e4 σ]
          rcases hsyms σ with hle | ⟨hnf, hle1⟩
          · left; omega
          · right; exact ⟨hnf, by omega⟩)
        (fun ℓ h => by
          rw [hes_ls] at h
          obtain ⟨h1, h2, h3⟩ := hnoMix ℓ h
          refine ⟨Bool.eq_false_iff.mpr (mt (hes_lm ℓ).mp (by simp [h1])),
                  Bool.eq_false_iff.mpr (mt (hes_bm ℓ).mp (by simp [h2])),
                  h3.imp (he_ls ℓ).mpr id⟩)
        (fun ℓ h => by
          have hw' : w.containsLoanMut ℓ = true ∨ w.containsBorrowMut ℓ = true :=
            h.imp (hes_lm ℓ).mp (hes_bm ℓ).mp
          exact (hnoMixMut ℓ hw').imp (he_lm ℓ).mpr (fun h' => h'.imp (he_bm ℓ).mpr id))
    · have ⟨e', he', hΩ'⟩ : ∃ e', (match e, C.plug w with
          | .loanMut _ _, .loanMut ℓ' ty' => some (.loanMut ℓ' ty')
          | .borrowMut _ _, .borrowMut ℓ' val' => some (.borrowMut ℓ' val')
          | .loanShr _ _, .loanShr ℓ' snap' => some (.loanShr ℓ' snap')
          | .borrowShr _ _, .borrowShr ℓ' ty' => some (.borrowShr ℓ' ty')
          | _, _ => none) = some e' ∧ Ω.updateAbsEntries aid (A.entries.set idx e') = Ω' := by
        rcases C with _ | _ | _ | _ | _ | _ | _ | _
        · exact absurd rfl hCh
        all_goals (simp only [Option.map_eq_some_iff] at hrep; exact hrep)
      subst hΩ'
      have hv' : e'.loanVal? = some (C.plug w) := by
        cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> try contradiction
        all_goals (cases hpw : C.plug w <;> simp only [hpw] at he' <;> try contradiction)
        all_goals (injection he' with heq; subst heq; rfl)
      obtain ⟨_, hset_eq⟩ := reorgWF_list_set_eq_take_drop A.entries idx e e' he
      have hw_e := hw_abs aid idx C rfl hCh A e hfa he
      have he'WF : AbsEntryWF krate e' := by
        cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> try contradiction
        all_goals injection hv with hroot; subst hroot
        all_goals (cases hpw : C.plug w <;> simp only [hpw] at he' <;> try contradiction)
        all_goals (injection he' with heq; subst heq)
        · simp [AbsEntryWF]
        · have hv_rootWF : ValWF krate true (C.plug v_old) false := by
            rw [← hex]; exact (ValWF.borrowMut_iff _ _).mpr heWF
          have hplug := ValWF_plug hv_rootWF hw_e (hnoStack_abs aid idx C rfl)
          rw [hpw, ValWF.borrowMut_iff] at hplug
          exact hplug
        · have hv_rootWF : ValWF krate false (C.plug v_old) false := by
            rw [← hex]; exact heWF
          have hplug := ValWF_plug hv_rootWF hw_e (hnoStack_abs aid idx C rfl)
          rw [hpw] at hplug
          exact hplug
        · simp [AbsEntryWF]
      obtain ⟨e1, e2, e3, e4⟩ := reorgWF_absEntry_loanVal?_valSyms hv
      obtain ⟨e1', e2', e3', e4'⟩ := reorgWF_absEntry_loanVal?_valSyms hv'
      have hes_ls : ∀ ℓ, ([e'].any (·.containsLoanShr ℓ) = true) ↔ (C.plug w).containsLoanShr ℓ = true := fun ℓ => by
        rw [List.any_cons, List.any_nil, Bool.or_false, ← mem_shrLoansInAbsEntry_iff,
          ← List.count_pos_iff, e3' ℓ, List.count_pos_iff, mem_shrLoansInVal_iff]
      have hes_lm : ∀ ℓ, ([e'].any (·.containsLoanMut ℓ) = true) ↔ (C.plug w).containsLoanMut ℓ = true := fun ℓ => by
        rw [List.any_cons, List.any_nil, Bool.or_false, ← mem_mutLoansInAbsEntry_iff,
          ← List.count_pos_iff, e1' ℓ, List.count_pos_iff, mem_mutLoansInVal_iff]
      have hes_bm : ∀ ℓ, ([e'].any (·.containsBorrowMut ℓ) = true) ↔ (C.plug w).containsBorrowMut ℓ = true := fun ℓ => by
        rw [List.any_cons, List.any_nil, Bool.or_false, ← mem_mutBorrowsInAbsEntry_iff,
          ← List.count_pos_iff, e2' ℓ, List.count_pos_iff, mem_mutBorrowsInVal_iff]
      have he_ls : ∀ ℓ, e.containsLoanShr ℓ = true ↔ (C.plug v_old).containsLoanShr ℓ = true := fun ℓ => by
        rw [← mem_shrLoansInAbsEntry_iff, ← List.count_pos_iff, e3 ℓ, hex, List.count_pos_iff, mem_shrLoansInVal_iff]
      have he_lm : ∀ ℓ, e.containsLoanMut ℓ = true ↔ (C.plug v_old).containsLoanMut ℓ = true := fun ℓ => by
        rw [← mem_mutLoansInAbsEntry_iff, ← List.count_pos_iff, e1 ℓ, hex, List.count_pos_iff, mem_mutLoansInVal_iff]
      have he_bm : ∀ ℓ, e.containsBorrowMut ℓ = true ↔ (C.plug v_old).containsBorrowMut ℓ = true := fun ℓ => by
        rw [← mem_mutBorrowsInAbsEntry_iff, ← List.count_pos_iff, e2 ℓ, hex, List.count_pos_iff, mem_mutBorrowsInVal_iff]
      refine step_slice [e'] (by rw [hset_eq]) (fun x hx => by simp at hx; subst hx; exact he'WF)
        (fun ℓ => by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e1', e1, hex]
          have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C v_old ℓ
          rcases hmutLoans ℓ with hle | ⟨hf, hle1⟩
          · left; omega
          · have hnm : ¬ Ω.containsLoanMut ℓ := hf.elim (fun h => h.not_containsLoanMut) (fun h => h.2.1)
            have hns : ¬ Ω.containsLoanShr ℓ := hf.elim (fun h => h.not_containsLoanShr) (fun h => h.2.2)
            right; refine ⟨hnm, hns, ?_⟩
            have h0 : (mutLoansInVal (C.plug v_old)).count ℓ = 0 := List.count_eq_zero.mpr fun hm =>
              hnm (Or.inr (Or.inr ⟨A, hA_mem,
                List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, (he_lm ℓ).mpr ((mem_mutLoansInVal_iff ℓ _).mp hm)⟩⟩))
            omega)
        (fun ℓ => by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e3', e3, hex]
          have h1 := count_shrLoansInVal_plug C w ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ
          rcases hshrLoans ℓ with hle | ⟨hf, hle1⟩
          · left; omega
          · right; refine ⟨hf, ?_⟩
            have h0 : (shrLoansInVal (C.plug v_old)).count ℓ = 0 := List.count_eq_zero.mpr fun hm =>
              hf (SymState.containsLoan_of_containsLoanShr (Or.inr (Or.inr (Or.inr ⟨A, hA_mem,
                List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, (he_ls ℓ).mpr ((mem_shrLoansInVal_iff ℓ _).mp hm)⟩⟩))))
            omega)
        (fun ℓ => by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e2', e2, hex]
          have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C v_old ℓ
          rcases hmutBor ℓ with hle | ⟨hnb, hns, hle1⟩
          · left; omega
          · right; refine ⟨hnb, hns, ?_⟩
            have h0 : (mutBorrowsInVal (C.plug v_old)).count ℓ = 0 := List.count_eq_zero.mpr fun hm =>
              hnb (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he,
                (he_bm ℓ).mpr ((mem_mutBorrowsInVal_iff ℓ _).mp hm)⟩⟩))
            omega)
        (fun σ => by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e4', e4, hex]
          have h1 := count_symsInVal_plug C w σ; have h2 := count_symsInVal_plug C v_old σ
          rcases hsyms σ with hle | ⟨hnf, hle1⟩
          · left; omega
          · right; refine ⟨hnf, ?_⟩
            have h0 : (symsInVal (C.plug v_old)).count σ = 0 := List.count_eq_zero.mpr fun hm => by
              have hvs : (valSymsInAbsEntry e).count σ = 0 := List.count_eq_zero.mpr fun hm' =>
                hnf (Or.inr (Or.inr ⟨A, hA_mem, (mem_valSymsInAbs_iff σ A).mp
                  (List.mem_flatMap.mpr ⟨e, List.mem_of_getElem? he, hm'⟩)⟩))
              rw [e4 σ, hex] at hvs
              have hp := List.count_pos_iff.mpr hm
              omega
            omega)
        (fun ℓ h => by
          rw [hes_ls, ← mem_shrLoansInVal_iff, mem_shrLoansInVal_plug] at h
          have hctx_notM : Ω.containsLoanShr ℓ → (C.plug w).containsLoanMut ℓ = false := fun hΩs => by
            cases hcM : (C.plug w).containsLoanMut ℓ with
            | false => rfl
            | true =>
              exfalso
              rw [← mem_mutLoansInVal_iff, mem_mutLoansInVal_plug] at hcM
              rcases hcM with hCm | hwm
              · exact (hwf.noMixedLoans ℓ hΩs).1 (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr
                  ⟨e, List.mem_of_getElem? he, (he_lm ℓ).mpr ((mem_mutLoansInVal_iff ℓ _).mp
                    ((mem_mutLoansInVal_plug C v_old ℓ).mpr (Or.inl hCm)))⟩⟩))
              · rcases hnoMixMut ℓ (Or.inl ((mem_mutLoansInVal_iff ℓ _).mp hwm)) with h1 | h2 | h3
                · exact (hwf.noMixedLoans ℓ hΩs).1 (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr
                    ⟨e, List.mem_of_getElem? he, (he_lm ℓ).mpr ((mem_mutLoansInVal_iff ℓ _).mp
                      ((mem_mutLoansInVal_plug C v_old ℓ).mpr (Or.inr ((mem_mutLoansInVal_iff ℓ _).mpr h1))))⟩⟩))
                · exact (hwf.noMixedLoans ℓ hΩs).2 (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr
                    ⟨e, List.mem_of_getElem? he, (he_bm ℓ).mpr ((mem_mutBorrowsInVal_iff ℓ _).mp
                      ((mem_mutBorrowsInVal_plug C v_old ℓ).mpr (Or.inr ((mem_mutBorrowsInVal_iff ℓ _).mpr h2))))⟩⟩))
                · exact h3 hΩs
          have hctx_notB : Ω.containsLoanShr ℓ → (C.plug w).containsBorrowMut ℓ = false := fun hΩs => by
            cases hcB : (C.plug w).containsBorrowMut ℓ with
            | false => rfl
            | true =>
              exfalso
              rw [← mem_mutBorrowsInVal_iff, mem_mutBorrowsInVal_plug] at hcB
              rcases hcB with hCb | hwb
              · exact (hwf.noMixedLoans ℓ hΩs).2 (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr
                  ⟨e, List.mem_of_getElem? he, (he_bm ℓ).mpr ((mem_mutBorrowsInVal_iff ℓ _).mp
                    ((mem_mutBorrowsInVal_plug C v_old ℓ).mpr (Or.inl hCb)))⟩⟩))
              · rcases hnoMixMut ℓ (Or.inr ((mem_mutBorrowsInVal_iff ℓ _).mp hwb)) with h1 | h2 | h3
                · exact (hwf.noMixedLoans ℓ hΩs).1 (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr
                    ⟨e, List.mem_of_getElem? he, (he_lm ℓ).mpr ((mem_mutLoansInVal_iff ℓ _).mp
                      ((mem_mutLoansInVal_plug C v_old ℓ).mpr (Or.inr ((mem_mutLoansInVal_iff ℓ _).mpr h1))))⟩⟩))
                · exact (hwf.noMixedLoans ℓ hΩs).2 (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr
                    ⟨e, List.mem_of_getElem? he, (he_bm ℓ).mpr ((mem_mutBorrowsInVal_iff ℓ _).mp
                      ((mem_mutBorrowsInVal_plug C v_old ℓ).mpr (Or.inr ((mem_mutBorrowsInVal_iff ℓ _).mpr h2))))⟩⟩))
                · exact h3 hΩs
          rcases h with hc | hw_s
          · have hce : e.containsLoanShr ℓ = true := (he_ls ℓ).mpr ((mem_shrLoansInVal_iff ℓ _).mp
              ((mem_shrLoansInVal_plug C v_old ℓ).mpr (Or.inl hc)))
            have hΩs : Ω.containsLoanShr ℓ := Or.inr (Or.inr (Or.inr ⟨A, hA_mem,
              List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, hce⟩⟩))
            exact ⟨Bool.eq_false_iff.mpr (mt (hes_lm ℓ).mp (by simp [hctx_notM hΩs])),
                   Bool.eq_false_iff.mpr (mt (hes_bm ℓ).mp (by simp [hctx_notB hΩs])),
                   Or.inl hce⟩
          · obtain ⟨hwm, hwb, hor⟩ := hnoMix ℓ ((mem_shrLoansInVal_iff ℓ _).mp hw_s)
            rcases hor with hvo | ⟨hnm, hnb⟩
            · have hce : e.containsLoanShr ℓ = true := (he_ls ℓ).mpr ((mem_shrLoansInVal_iff ℓ _).mp
                ((mem_shrLoansInVal_plug C v_old ℓ).mpr (Or.inr ((mem_shrLoansInVal_iff ℓ _).mpr hvo))))
              have hΩs : Ω.containsLoanShr ℓ := Or.inr (Or.inr (Or.inr ⟨A, hA_mem,
                List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, hce⟩⟩))
              exact ⟨Bool.eq_false_iff.mpr (mt (hes_lm ℓ).mp (by simp [hctx_notM hΩs])),
                     Bool.eq_false_iff.mpr (mt (hes_bm ℓ).mp (by simp [hctx_notB hΩs])),
                     Or.inl hce⟩
            · have hmF : (C.plug w).containsLoanMut ℓ = false := by
                cases hcM : (C.plug w).containsLoanMut ℓ with
                | false => rfl
                | true =>
                  exfalso; rw [← mem_mutLoansInVal_iff, mem_mutLoansInVal_plug] at hcM
                  rcases hcM with hCm | hwm'
                  · exact hnm (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he,
                      (he_lm ℓ).mpr ((mem_mutLoansInVal_iff ℓ _).mp ((mem_mutLoansInVal_plug C v_old ℓ).mpr (Or.inl hCm)))⟩⟩))
                  · rw [mem_mutLoansInVal_iff, hwm] at hwm'; cases hwm'
              have hbF : (C.plug w).containsBorrowMut ℓ = false := by
                cases hcB : (C.plug w).containsBorrowMut ℓ with
                | false => rfl
                | true =>
                  exfalso; rw [← mem_mutBorrowsInVal_iff, mem_mutBorrowsInVal_plug] at hcB
                  rcases hcB with hCb | hwb'
                  · exact hnb (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he,
                      (he_bm ℓ).mpr ((mem_mutBorrowsInVal_iff ℓ _).mp ((mem_mutBorrowsInVal_plug C v_old ℓ).mpr (Or.inl hCb)))⟩⟩))
                  · rw [mem_mutBorrowsInVal_iff, hwb] at hwb'; cases hwb'
              exact ⟨Bool.eq_false_iff.mpr (mt (hes_lm ℓ).mp (by simp [hmF])),
                     Bool.eq_false_iff.mpr (mt (hes_bm ℓ).mp (by simp [hbF])),
                     Or.inr ⟨hnm, hnb⟩⟩)
        (fun ℓ h => by
          rcases h with hlm | hbm
          · rw [hes_lm, ← mem_mutLoansInVal_iff, mem_mutLoansInVal_plug] at hlm
            rcases hlm with hCm | hwm
            · exact Or.inl ((he_lm ℓ).mpr ((mem_mutLoansInVal_iff ℓ _).mp
                ((mem_mutLoansInVal_plug C v_old ℓ).mpr (Or.inl hCm))))
            · rcases hnoMixMut ℓ (Or.inl ((mem_mutLoansInVal_iff ℓ _).mp hwm)) with h1 | h2 | h3
              · exact Or.inl ((he_lm ℓ).mpr ((mem_mutLoansInVal_iff ℓ _).mp
                  ((mem_mutLoansInVal_plug C v_old ℓ).mpr (Or.inr ((mem_mutLoansInVal_iff ℓ _).mpr h1)))))
              · exact Or.inr (Or.inl ((he_bm ℓ).mpr ((mem_mutBorrowsInVal_iff ℓ _).mp
                  ((mem_mutBorrowsInVal_plug C v_old ℓ).mpr (Or.inr ((mem_mutBorrowsInVal_iff ℓ _).mpr h2))))))
              · exact Or.inr (Or.inr h3)
          · rw [hes_bm, ← mem_mutBorrowsInVal_iff, mem_mutBorrowsInVal_plug] at hbm
            rcases hbm with hCb | hwb
            · exact Or.inr (Or.inl ((he_bm ℓ).mpr ((mem_mutBorrowsInVal_iff ℓ _).mp
                ((mem_mutBorrowsInVal_plug C v_old ℓ).mpr (Or.inl hCb)))))
            · rcases hnoMixMut ℓ (Or.inr ((mem_mutBorrowsInVal_iff ℓ _).mp hwb)) with h1 | h2 | h3
              · exact Or.inl ((he_lm ℓ).mpr ((mem_mutLoansInVal_iff ℓ _).mp
                  ((mem_mutLoansInVal_plug C v_old ℓ).mpr (Or.inr ((mem_mutLoansInVal_iff ℓ _).mpr h1)))))
              · exact Or.inr (Or.inl ((he_bm ℓ).mpr ((mem_mutBorrowsInVal_iff ℓ _).mp
                  ((mem_mutBorrowsInVal_plug C v_old ℓ).mpr (Or.inr ((mem_mutBorrowsInVal_iff ℓ _).mpr h2))))))
              · exact Or.inr (Or.inr h3))

end ValToAbsAndReplaceWithVal

/-! ## Section 2: `PartialStateWF` Preservation Across `ReorgOne` -/

section PartialStateWFReorg

theorem reorgWF_hole_erase_uniqueSym {krate : Crate} {Ω Ω₁ : SymState}
    {h : SymHole} {v_old v_bot : SymVal}
    (hwf : PartialStateWF krate Ω) (hread : h.read? Ω = some v_old)
    (hwrite : h.write? Ω v_bot = some Ω₁) (hbot : symsInVal v_bot = [])
    {σ : SymId} (hmem : σ ∈ symsInVal v_old) :
    ¬ Ω₁.containsValSym σ ∧ (symsInVal v_old).count σ ≤ 1 := by
  have hbal := cntWrite?_hole_count_bal hread hwrite LocalSlot.syms symsInVal σ (fun _ => rfl)
    (fun C v => by have h1 := count_symsInVal_plug C v σ; have h2 := count_symsInVal_plug C v_old σ; omega)
  have hcΩ : Ω.allValSyms.count σ ≤ 1 := (nodup_iff_count_le_one Ω.allValSyms).mp hwf.uniqueSym σ
  have hc1 := SymState.count_allValSyms_eq Ω₁ σ
  have hc0 := SymState.count_allValSyms_eq Ω σ
  have habs : Ω₁.absCountValSym σ = Ω.absCountValSym σ := by
    simp [SymState.absCountValSym, SymHole.write?_abs_eq hwrite]
  rw [hbot, List.count_nil] at hbal
  have hpos := List.count_pos_iff.mpr hmem
  have hzero : Ω₁.allValSyms.count σ = 0 := by omega
  refine ⟨fun hc => ?_, by omega⟩
  have hmem' := (Ω₁.mem_allValSyms_iff_containsValSym σ).mpr hc
  have := List.count_pos_iff.mpr hmem'
  omega

theorem reorgWF_hole_erase_uniqueBorrowMut {krate : Crate} {Ω Ω₁ : SymState}
    {h : SymHole} {v_old v_bot : SymVal}
    (hwf : PartialStateWF krate Ω) (hread : h.read? Ω = some v_old)
    (hwrite : h.write? Ω v_bot = some Ω₁)
    (hbotB : mutBorrowsInVal v_bot = []) (hbotS : shrLoansInVal v_bot = [])
    {ℓ : LLBC.Loan} (hmem : ℓ ∈ mutBorrowsInVal v_old) :
    ¬ Ω₁.containsBorrowMut ℓ ∧ ¬ Ω₁.containsLoanShr ℓ ∧ (mutBorrowsInVal v_old).count ℓ ≤ 1 := by
  have hbalB := cntWrite?_hole_count_bal hread hwrite LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl)
    (fun C v => by have h1 := count_mutBorrowsInVal_plug C v ℓ; have h2 := count_mutBorrowsInVal_plug C v_old ℓ; omega)
  have hbalS := cntWrite?_hole_count_bal hread hwrite LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
    (fun C v => by have h1 := count_shrLoansInVal_plug C v ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ; omega)
  have hcΩ : Ω.allMutBorrows.count ℓ ≤ 1 :=
    (nodup_iff_count_le_one Ω.allMutBorrows).mp
      ((SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω).mp hwf.uniqueBorrowMut) ℓ
  have hc1 := SymState.count_allMutBorrows_eq Ω₁ ℓ
  have hc0 := SymState.count_allMutBorrows_eq Ω ℓ
  have habs : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hwrite
  have hstat : Ω₁.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hwrite
  rw [hbotB, List.count_nil] at hbalB
  have hpos := List.count_pos_iff.mpr hmem
  have hzeroB : Ω₁.allMutBorrows.count ℓ = 0 := by
    change ((Ω₁.locals.toList.flatMap fun p => p.2.mutBorrows).count ℓ +
      (Ω₁.anons.toList.flatMap fun p => mutBorrowsInVal p.2).count ℓ) + _ = _ at hbalB
    rw [habs] at hc1
    omega
  have hbmΩ : Ω.containsBorrowMut ℓ := by
    rcases cntWrite?_root_replace hread hwrite with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact Or.inl ⟨x, _, hx, (mem_mutBorrowsInVal_iff ℓ _).mp ((mem_mutBorrowsInVal_plug h.ctx v_old ℓ).mpr (Or.inr hmem))⟩
    · exact Or.inr (Or.inl ⟨u, _, hu, (mem_mutBorrowsInVal_iff ℓ _).mp ((mem_mutBorrowsInVal_plug h.ctx v_old ℓ).mpr (Or.inr hmem))⟩)
  have hnsΩ : ¬ Ω.containsLoanShr ℓ := (hwf.noMixedLoans ℓ · |>.2 hbmΩ)
  have hzeroS0 : Ω.allShrLoans.count ℓ = 0 :=
    List.count_eq_zero.mpr (mt (mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp hnsΩ)
  have hs1 := count_allShrLoans_eq Ω₁ ℓ
  have hs0 := count_allShrLoans_eq Ω ℓ
  rw [hbotS, List.count_nil] at hbalS
  have hzeroS1 : Ω₁.allShrLoans.count ℓ = 0 := by
    change ((Ω₁.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ +
      (Ω₁.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ) + _ = _ at hbalS
    rw [habs, hstat] at hs1; omega
  refine ⟨fun hc => ?_, fun hc => ?_, by omega⟩
  · have := List.count_pos_iff.mpr ((mem_allMutBorrows_iff_containsBorrowMut Ω₁ ℓ).mpr hc); omega
  · have := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω₁ ℓ).mpr hc); omega

theorem reorgWF_write?_bot_PartialStateWF {krate : Crate} {Ω Ω₁ : SymState}
    {h : SymHole} {v_old : SymVal} {ty : SymTy}
    (hwf : PartialStateWF krate Ω) (hread : h.read? Ω = some v_old)
    (hwrite : h.write? Ω (.bot ty) = some Ω₁) :
    PartialStateWF krate Ω₁ :=
  PartialStateWF_write?_hole hwf hread hwrite (ValWF.bot ty) (Or.inr rfl)
    (fun _ => Or.inl (by simp [symsInVal, collectInVal]))
    (fun _ => Or.inl (by simp [mutLoansInVal, collectInVal]))
    (fun _ => Or.inl (by simp [shrLoansInVal, collectInVal]))
    (fun _ => Or.inl (by simp [mutBorrowsInVal, collectInVal]))
    (fun _ hc => by simp [SymVal.containsLoanShr] at hc)
    (fun _ hc => by simp [SymVal.containsLoanMut, SymVal.containsBorrowMut] at hc)
    (fun _ hc => by simp [SymVal.containsBorrowRes] at hc)

theorem reorgWF_symFresh_not_containsValSym {Ω : SymState} {σ : SymId}
    (hf : Ω.SymFresh σ) : ¬ Ω.containsValSym σ :=
  fun hc => hf (Ω.containsValSym_imp_containsSym hc)

theorem reorgWF_mapAbs_PartialStateWF {krate : Crate} {Ω : SymState}
    (hwf : PartialStateWF krate Ω) (f : RegionAbs → List AbsProjEntry)
    (hWF : ∀ A ∈ Ω.abs, ∀ e ∈ f A, AbsEntryWF krate e)
    (hML : ∀ A ∈ Ω.abs, ∀ ℓ, ((f A).flatMap mutLoansInAbsEntry).count ℓ = (mutLoansInAbs A).count ℓ)
    (hSL : ∀ A ∈ Ω.abs, ∀ ℓ, ((f A).flatMap shrLoansInAbsEntry).count ℓ = (shrLoansInAbs A).count ℓ)
    (hMB : ∀ A ∈ Ω.abs, ∀ ℓ, ((f A).flatMap mutBorrowsInAbsEntry).count ℓ = (mutBorrowsInAbs A).count ℓ)
    (hVS : ∀ A ∈ Ω.abs, ∀ σ, ((f A).flatMap valSymsInAbsEntry).count σ = (valSymsInAbs A).count σ) :
    PartialStateWF krate { Ω with abs := Ω.abs.map fun A => { A with entries := f A } } := by
  let Ω' : SymState := { Ω with abs := Ω.abs.map fun A => { A with entries := f A } }
  have heq_list : ∀ (g : AbsProjEntry → List Nat) (a : Nat) (As : List RegionAbs),
      (∀ A ∈ As, ((f A).flatMap g).count a = (A.entries.flatMap g).count a) →
      ((As.map fun A => { A with entries := f A }).flatMap (fun A => A.entries.flatMap g)).count a =
      (As.flatMap (fun A => A.entries.flatMap g)).count a := by
    intro g a As hg
    induction As with
    | nil => simp
    | cons B Bs ih =>
      simp only [List.map_cons, List.flatMap_cons, List.count_append]
      have h1 := hg B (.head _)
      have h2 := ih (fun C hC => hg C (.tail _ hC))
      omega
  have hML_all : ∀ ℓ, Ω'.allMutLoans.count ℓ = Ω.allMutLoans.count ℓ := fun ℓ => by
    rw [count_allMutLoans_eq, count_allMutLoans_eq]
    have h1 := heq_list mutLoansInAbsEntry ℓ Ω.abs (fun A hA => hML A hA ℓ)
    change (Ω.locals.toList.flatMap fun p => p.2.mutLoans).count ℓ +
      (Ω.anons.toList.flatMap fun p => mutLoansInVal p.2).count ℓ +
      ((Ω.abs.map fun A => { A with entries := f A }).flatMap (fun A => A.entries.flatMap mutLoansInAbsEntry)).count ℓ = _
    rw [h1]; rfl
  have hSL_all : ∀ ℓ, Ω'.allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq]
    have h1 := heq_list shrLoansInAbsEntry ℓ Ω.abs (fun A hA => hSL A hA ℓ)
    change (Ω.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ +
      (Ω.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ +
      (Ω.staticLoans.toList.map Prod.fst).count ℓ +
      ((Ω.abs.map fun A => { A with entries := f A }).flatMap (fun A => A.entries.flatMap shrLoansInAbsEntry)).count ℓ = _
    rw [h1]; rfl
  have hMB_all : ∀ ℓ, Ω'.allMutBorrows.count ℓ = Ω.allMutBorrows.count ℓ := fun ℓ => by
    rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
    have h1 := heq_list mutBorrowsInAbsEntry ℓ Ω.abs (fun A hA => hMB A hA ℓ)
    change (Ω.locals.toList.flatMap fun p => p.2.mutBorrows).count ℓ +
      (Ω.anons.toList.flatMap fun p => mutBorrowsInVal p.2).count ℓ +
      ((Ω.abs.map fun A => { A with entries := f A }).flatMap (fun A => A.entries.flatMap mutBorrowsInAbsEntry)).count ℓ = _
    rw [h1]; rfl
  have hLS_iff : ∀ ℓ, Ω'.containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := fun ℓ => by
    rw [← mem_allShrLoans_iff_containsLoanShr, ← List.count_pos_iff, hSL_all ℓ,
      List.count_pos_iff, mem_allShrLoans_iff_containsLoanShr]
  have hLM_iff : ∀ ℓ, Ω'.containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ := fun ℓ => by
    rw [← mem_allMutLoans_iff_containsLoanMut, ← List.count_pos_iff, hML_all ℓ,
      List.count_pos_iff, mem_allMutLoans_iff_containsLoanMut]
  have hBM_iff : ∀ ℓ, Ω'.containsBorrowMut ℓ ↔ Ω.containsBorrowMut ℓ := fun ℓ => by
    rw [← mem_allMutBorrows_iff_containsBorrowMut, ← List.count_pos_iff, hMB_all ℓ,
      List.count_pos_iff, mem_allMutBorrows_iff_containsBorrowMut]
  have hnoMix' : Ω'.NoMixedLoans := fun ℓ hs => by
    rw [hLS_iff] at hs; rw [hLM_iff, hBM_iff]; exact hwf.noMixedLoans ℓ hs
  exact
    { localsWF := hwf.localsWF
      anonsWF := hwf.anonsWF
      absWF := fun B hB => by
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
        exact (hwf.absWF A hA).withEntries (hWF A hA)
      allUniqueAbs := hwf.allUniqueAbs.of_abs_map_id_eq (by simp [List.map_map, Function.comp_def])
      parentsWF := hwf.parentsWF.of_map_abs (fun _ => rfl) (fun _ => rfl)
      noMixedLoans := hnoMix'
      staticLoansWF := reorgWF_staticLoansWF_of_sub hwf.staticLoansWF hnoMix' (fun _ => rfl)
        (fun _ hr => Or.inl hr) (fun _ _ _ h => h)
      uniqueSym := reorgWF_uniqueSym_of_delta hwf.uniqueSym fun σ => by
        left; rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
        have heq_list_s : ∀ (As : List RegionAbs),
            (∀ A ∈ As, ((f A).flatMap valSymsInAbsEntry).count σ = (valSymsInAbs A).count σ) →
            ((As.map fun A => { A with entries := f A }).map fun B => (valSymsInAbs B).count σ).sum =
            (As.map fun B => (valSymsInAbs B).count σ).sum := fun As hg => by
          induction As with
          | nil => simp
          | cons B Bs ih =>
            simp only [List.map_cons, List.sum_cons]
            have h1 := hg B (.head _)
            have h2 := ih (fun C hC => hg C (.tail _ hC))
            dsimp only [valSymsInAbs] at h1 h2 ⊢; omega
        have heq_s := heq_list_s Ω.abs (fun A hA => hVS A hA σ)
        change (Ω.locals.toList.flatMap fun p => p.2.syms).count σ +
          (Ω.anons.toList.flatMap fun p => symsInVal p.2).count σ +
          ((Ω.abs.map fun A => { A with entries := f A }).map fun B => (valSymsInAbs B).count σ).sum ≤ _
        rw [heq_s]; rfl
      uniqueLoanDefs := reorgWF_uniqueLoanDefs_of_delta hwf.uniqueLoanDefs fun ℓ => by
        left; rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq]
        have heqM := heq_list mutLoansInAbsEntry ℓ Ω.abs (fun A hA => hML A hA ℓ)
        have heqS := heq_list shrLoansInAbsEntry ℓ Ω.abs (fun A hA => hSL A hA ℓ)
        change (Ω.locals.toList.flatMap fun p => p.2.mutLoans).count ℓ +
          (Ω.anons.toList.flatMap fun p => mutLoansInVal p.2).count ℓ +
          ((Ω.abs.map fun A => { A with entries := f A }).flatMap (fun A => A.entries.flatMap mutLoansInAbsEntry)).count ℓ +
          ((Ω.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ +
           (Ω.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ +
           (if (Ω.getStaticLoan? ℓ).isSome then 1 else 0) +
           ((Ω.abs.map fun A => { A with entries := f A }).flatMap (fun A => A.entries.flatMap shrLoansInAbsEntry)).count ℓ) ≤ _
        rw [heqM, heqS]; rfl
      uniqueBorrowMut := reorgWF_uniqueBorrowMut_of_delta hwf.uniqueBorrowMut fun ℓ => by
        left; rw [hMB_all ℓ] }

theorem reorgWF_valWF_allowRes_false {krate : Crate} {allowIgnored : Bool} {v : SymVal}
    (hv : ValWF krate allowIgnored v true) (hnoRes : v.hasResBorrow = false) :
    ValWF krate allowIgnored v false := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp [ValWF, SymVal.wf] at hv ⊢; try exact hv
  | borrowRes _ _ => simp [SymVal.hasResBorrow] at hnoRes
  | box _ ih => exact (ValWF.box_iff _).mpr (ih ((ValWF.box_iff _).mp hv) (by simpa [SymVal.hasResBorrow] using hnoRes))
  | borrowMut _ _ ih => exact (ValWF.borrowMut_iff _ _).mpr (ih ((ValWF.borrowMut_iff _ _).mp hv) (by simpa [SymVal.hasResBorrow] using hnoRes))
  | loanShr _ _ ih =>
    have h := (ValWF.loanShr_iff _ _).mp hv
    exact (ValWF.loanShr_iff _ _).mpr ⟨h.1, ih h.2 (by simpa [SymVal.hasResBorrow] using hnoRes)⟩
  | tuple _ ih | array _ _ ih | slice _ _ ih =>
    simp only [ValWF.tuple_iff, ValWF.array_iff, ValWF.slice_iff] at hv ⊢
    simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnoRes
    exact fun f hf => ih f hf (hv f hf) (hnoRes ⟨f, hf⟩)
  | variant _ _ _ _ ih =>
    simp only [ValWF.variant_iff] at hv ⊢
    simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnoRes
    exact ⟨hv.1, fun f hf => ih f hf (hv.2 f hf) (hnoRes ⟨f, hf⟩)⟩

theorem reorgWF_isPlain_valToAbsEntries?_nil {v : SymVal} (hp : v.isPlain = true) :
    valToAbsEntries? v = some [] := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => simp [valToAbsEntries?]
  | bot _ | loanMut _ _ | borrowMut _ _ _ | loanShr _ _ _ | borrowShr _ _
  | borrowRes _ _ | borrowFake _ | symB _ _ | ignored _ => simp [SymVal.isPlain] at hp
  | box _ ih =>
    rw [valToAbsEntries?]
    exact ih (by simpa [SymVal.isPlain] using hp)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [valToAbsEntries?]
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    suffices hlist : ∀ gs : List SymVal, (∀ g ∈ gs, valToAbsEntries? g = some []) →
        valListToAbsEntries? gs = some [] from hlist fs (fun f hf => ih f hf (hp ⟨f, hf⟩))
    intro gs hgs
    induction gs with
    | nil => simp [valListToAbsEntries?]
    | cons g rest ihr =>
      rw [valListToAbsEntries?, hgs g (.head _), ihr (fun z hz => hgs z (.tail _ hz))]
      rfl

theorem reorgWF_loanTarget_containsLoanShr {Ω : SymState} {t : SymLoanTarget} {v : SymVal}
    (hread : t.read? Ω = some v) {ℓ : LLBC.Loan} (hv : v.containsLoanShr ℓ = true) :
    Ω.containsLoanShr ℓ := by
  cases t with
  | symHole h =>
    rcases cntWrite?_root_replace hread (SymHole.write?_read?_self hread) with
      ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact Or.inl ⟨x, _, hx, (mem_shrLoansInVal_iff ℓ _).mp
        ((mem_shrLoansInVal_plug h.ctx v ℓ).mpr (Or.inr ((mem_shrLoansInVal_iff ℓ v).mpr hv)))⟩
    · exact Or.inr (Or.inl ⟨u, _, hu, (mem_shrLoansInVal_iff ℓ _).mp
        ((mem_shrLoansInVal_plug h.ctx v ℓ).mpr (Or.inr ((mem_shrLoansInVal_iff ℓ v).mpr hv)))⟩)
  | absHole aid idx C =>
    obtain ⟨A, e, v_root, _, hA_mem, he, hv_root, hex⟩ := reorgWF_absHole_read?_mem_abs hread
    rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex
    have hvr : (C.plug v).containsLoanShr ℓ = true := (mem_shrLoansInVal_iff ℓ _).mp
      ((mem_shrLoansInVal_plug C v ℓ).mpr (Or.inr ((mem_shrLoansInVal_iff ℓ v).mpr hv)))
    refine Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩))
    cases e <;> simp only [AbsProjEntry.loanVal?] at hv_root <;> try contradiction
    all_goals injection hv_root with hr; rw [← hr] at hvr
    · simp [SymVal.containsLoanShr] at hvr
    · simpa [SymVal.containsLoanShr, AbsProjEntry.containsLoanShr] using hvr
    · simpa [SymVal.containsLoanShr, AbsProjEntry.containsLoanShr] using hvr
    · simp [SymVal.containsLoanShr] at hvr

theorem reorgWF_loanTarget_containsLoanMut {Ω : SymState} {t : SymLoanTarget} {v : SymVal}
    (hread : t.read? Ω = some v) {ℓ : LLBC.Loan} (hv : v.containsLoanMut ℓ = true) :
    Ω.containsLoanMut ℓ := by
  cases t with
  | symHole h =>
    rcases cntWrite?_root_replace hread (SymHole.write?_read?_self hread) with
      ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact Or.inl ⟨x, _, hx, (mem_mutLoansInVal_iff ℓ _).mp
        ((mem_mutLoansInVal_plug h.ctx v ℓ).mpr (Or.inr ((mem_mutLoansInVal_iff ℓ v).mpr hv)))⟩
    · exact Or.inr (Or.inl ⟨u, _, hu, (mem_mutLoansInVal_iff ℓ _).mp
        ((mem_mutLoansInVal_plug h.ctx v ℓ).mpr (Or.inr ((mem_mutLoansInVal_iff ℓ v).mpr hv)))⟩)
  | absHole aid idx C =>
    obtain ⟨A, e, v_root, _, hA_mem, he, hv_root, hex⟩ := reorgWF_absHole_read?_mem_abs hread
    rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex
    have hvr : (C.plug v).containsLoanMut ℓ = true := (mem_mutLoansInVal_iff ℓ _).mp
      ((mem_mutLoansInVal_plug C v ℓ).mpr (Or.inr ((mem_mutLoansInVal_iff ℓ v).mpr hv)))
    refine Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
    cases e <;> simp only [AbsProjEntry.loanVal?] at hv_root <;> try contradiction
    all_goals injection hv_root with hr; rw [← hr] at hvr
    · simpa [SymVal.containsLoanMut, AbsProjEntry.containsLoanMut] using hvr
    · simpa [SymVal.containsLoanMut, AbsProjEntry.containsLoanMut] using hvr
    · simpa [SymVal.containsLoanMut, AbsProjEntry.containsLoanMut] using hvr
    · simp [SymVal.containsLoanMut] at hvr

theorem reorgWF_loanTarget_containsBorrowMut {Ω : SymState} {t : SymLoanTarget} {v : SymVal}
    (hread : t.read? Ω = some v) {ℓ : LLBC.Loan} (hv : v.containsBorrowMut ℓ = true) :
    Ω.containsBorrowMut ℓ := by
  cases t with
  | symHole h =>
    rcases cntWrite?_root_replace hread (SymHole.write?_read?_self hread) with
      ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact Or.inl ⟨x, _, hx, (mem_mutBorrowsInVal_iff ℓ _).mp
        ((mem_mutBorrowsInVal_plug h.ctx v ℓ).mpr (Or.inr ((mem_mutBorrowsInVal_iff ℓ v).mpr hv)))⟩
    · exact Or.inr (Or.inl ⟨u, _, hu, (mem_mutBorrowsInVal_iff ℓ _).mp
        ((mem_mutBorrowsInVal_plug h.ctx v ℓ).mpr (Or.inr ((mem_mutBorrowsInVal_iff ℓ v).mpr hv)))⟩)
  | absHole aid idx C =>
    obtain ⟨A, e, v_root, _, hA_mem, he, hv_root, hex⟩ := reorgWF_absHole_read?_mem_abs hread
    rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex
    have hvr : (C.plug v).containsBorrowMut ℓ = true := (mem_mutBorrowsInVal_iff ℓ _).mp
      ((mem_mutBorrowsInVal_plug C v ℓ).mpr (Or.inr ((mem_mutBorrowsInVal_iff ℓ v).mpr hv)))
    refine Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
    cases e <;> simp only [AbsProjEntry.loanVal?] at hv_root <;> try contradiction
    all_goals injection hv_root with hr; rw [← hr] at hvr
    · simp [SymVal.containsBorrowMut] at hvr
    · simpa [SymVal.containsBorrowMut, AbsProjEntry.containsBorrowMut] using hvr
    · simpa [SymVal.containsBorrowMut, AbsProjEntry.containsBorrowMut] using hvr
    · simp [SymVal.containsBorrowMut] at hvr

theorem reorgWF_hole_containsBorrowRes {Ω : SymState} {h : SymHole} {v : SymVal}
    (hread : h.read? Ω = some v) {ℓ : LLBC.Loan} (hv : v.containsBorrowRes ℓ = true) :
    Ω.containsBorrowRes ℓ := by
  rcases cntWrite?_root_replace hread (SymHole.write?_read?_self hread) with
    ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
  · exact Or.inl ⟨x, _, hx, (mem_resBorrowsInVal_iff ℓ _).mp
      ((mem_resBorrowsInVal_plug h.ctx v ℓ).mpr (Or.inr ((mem_resBorrowsInVal_iff ℓ v).mpr hv)))⟩
  · exact Or.inr ⟨u, _, hu, (mem_resBorrowsInVal_iff ℓ _).mp
      ((mem_resBorrowsInVal_plug h.ctx v ℓ).mpr (Or.inr ((mem_resBorrowsInVal_iff ℓ v).mpr hv)))⟩

theorem reorgWF_coerceEndedMutVal_props {krate : Crate} {ty : SymTy} {v_in v_out : SymVal}
    (h : coerceEndedMutVal ty v_in = some v_out) :
    (∀ allowIgnored allowRes, ValWF krate allowIgnored v_out allowRes ↔ ValWF krate allowIgnored v_in allowRes) ∧
    v_out.isPlain = v_in.isPlain ∧
    v_out.hasLoans = v_in.hasLoans ∧
    v_out.hasResBorrow = v_in.hasResBorrow ∧
    symsInVal v_out = symsInVal v_in ∧
    mutLoansInVal v_out = mutLoansInVal v_in ∧
    shrLoansInVal v_out = shrLoansInVal v_in ∧
    mutBorrowsInVal v_out = mutBorrowsInVal v_in ∧
    shrBorrowsInVal v_out = shrBorrowsInVal v_in ∧
    resBorrowsInVal v_out = resBorrowsInVal v_in ∧
    (∀ σ ρ, v_out.countSymBRegion σ ρ = v_in.countSymBRegion σ ρ) := by
  cases ty with
  | array elemTy len =>
    cases v_in with
    | slice elemTy' es =>
      simp only [coerceEndedMutVal] at h
      split at h <;> try contradiction
      injection h with hEq; subst hEq
      refine ⟨fun a r => by simp [ValWF.array_iff, ValWF.slice_iff],
        by simp [SymVal.isPlain], by simp [SymVal.hasLoans], by simp [SymVal.hasResBorrow],
        by simp [symsInVal, collectInVal_array, collectInVal_slice],
        by simp [mutLoansInVal, collectInVal_array, collectInVal_slice],
        by simp [shrLoansInVal, collectInVal_array, collectInVal_slice],
        by simp [mutBorrowsInVal, collectInVal_array, collectInVal_slice],
        by simp [shrBorrowsInVal, collectInVal_array, collectInVal_slice],
        by simp [resBorrowsInVal, collectInVal_array, collectInVal_slice],
        fun σ ρ => by rw [SymVal.countSymBRegion.eq_def, SymVal.countSymBRegion.eq_def]⟩
    | _ => simp only [coerceEndedMutVal, Option.some.injEq] at h; subst h; simp
  | _ => simp only [coerceEndedMutVal, Option.some.injEq] at h; subst h; simp

theorem PartialStateWF.endMutLoan {krate : Crate} {Ω Ω₁ Ω' : SymState}
    {h_loan : SymLoanTarget} {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    (hwf : PartialStateWF krate Ω)
    (hloan : h_loan.read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hnotInShrLoan : h_loan.insideLoanShr = false)
    (hvalid : v_in.canEndMutBor = true)
    (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hplainAbs : h_loan.insideAbs = true → v_in.isPlain = true)
    (hcoerce : coerceEndedMutVal ty v_in = some v_out)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hupd₂ : h_loan.replaceWithVal? Ω₁ v_out = some Ω') :
    PartialStateWF krate Ω' := by
  have hwf₁ := reorgWF_write?_bot_PartialStateWF hwf hbor hupd₁
  have hnoLoans : v_in.hasLoans = false := SymVal.canEndMutBor_imp_hasLoans_false v_in hvalid
  have hnoRes : v_in.hasResBorrow = false := SymVal.canEndMutBor_imp_hasResBorrow_false v_in hvalid
  obtain ⟨hv_wf_iff, hv_plain, _, hv_res, hv_syms, hv_ml, hv_sl, hv_mb, _, hv_rb, _⟩ :=
    reorgWF_coerceEndedMutVal_props (krate := krate) hcoerce
  have hl_in := (SymVal.hasLoans_false_iff v_in).mp hnoLoans
  have hloan₁ := SymLoanTarget.read?_loanMut_write?_borrowMut hloan hbor hnoLoans hupd₁ hupd₂
  have huniq₁ : ∀ aid, h_loan.absId? = some aid → Ω₁.UniqueAbsAt aid := fun aid ha => by
    simpa [SymState.UniqueAbsAt, SymHole.write?_abs_eq hupd₁] using huniqLoan aid ha
  have hvWF : ValWF krate false v_in :=
    (ValWF.borrowMut_iff ℓ v_in).mp (PartialStateWF_read?_hole hwf hbor)
  have hvWF_out : ValWF krate false v_out := (hv_wf_iff false true).mpr hvWF
  have hvWF_false : ValWF krate false v_out false :=
    reorgWF_valWF_allowRes_false hvWF_out (hv_res.trans hnoRes)
  have hbotSyms : symsInVal (.bot (.ref .erased ty .Mut)) = [] := by simp [symsInVal, collectInVal]
  have hbotMB : mutBorrowsInVal (.bot (.ref .erased ty .Mut)) = [] := by simp [mutBorrowsInVal, collectInVal]
  have hbotSL : shrLoansInVal (.bot (.ref .erased ty .Mut)) = [] := by simp [shrLoansInVal, collectInVal]
  refine PartialStateWF_replaceWithVal? hwf₁ hloan₁ huniq₁ hupd₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro aid idx heq es hes
    subst heq
    rw [reorgWF_isPlain_valToAbsEntries?_nil (hv_plain.trans (hplainAbs rfl)), Option.some.injEq] at hes
    subst hes; intro _ hm; cases hm
  · intro _ _; exact hvWF_out
  · intro aid idx C heq _ A e _ _
    subst heq
    cases e <;> first | exact hvWF_false | exact hvWF_false.mono (fun h => by cases h) id
  · intro h₀ heq; subst heq
    exact Or.inl (SymValCtx.endsInLoanShr_eq_false_of_not_insideLoanShr hnotInShrLoan)
  · intro aid idx C heq; subst heq
    exact Or.inl (SymValCtx.endsInLoanShr_eq_false_of_not_insideLoanShr hnotInShrLoan)
  · intro σ
    rw [hv_syms]
    by_cases hm : σ ∈ symsInVal v_in
    · right
      have hm' : σ ∈ symsInVal (.borrowMut ℓ v_in) := by simpa [symsInVal, collectInVal_borrowMut] using hm
      obtain ⟨hnf, hle⟩ := reorgWF_hole_erase_uniqueSym hwf hbor hupd₁ hbotSyms hm'
      refine ⟨hnf, ?_⟩
      simpa [symsInVal, collectInVal_borrowMut] using hle
    · left; simp [List.count_eq_zero.mpr hm]
  · intro ℓ'; left; simp [hv_ml, hl_in.1]
  · intro ℓ'; left; simp [hv_sl, hl_in.2]
  · intro ℓ'
    rw [hv_mb]
    by_cases hm : ℓ' ∈ mutBorrowsInVal v_in
    · right
      have hm' : ℓ' ∈ mutBorrowsInVal (.borrowMut ℓ v_in) := by
        simp [mutBorrowsInVal, collectInVal_borrowMut, hm]
      obtain ⟨hnb, hns, hle⟩ := reorgWF_hole_erase_uniqueBorrowMut hwf hbor hupd₁ hbotMB hbotSL hm'
      refine ⟨hnb, hns, ?_⟩
      simp only [cntMutBorrowsInVal_borrowMut, List.count_cons] at hle
      split at hle <;> omega
    · left; simp [List.count_eq_zero.mpr hm]
  · intro ℓ' hc; exfalso; rw [← mem_shrLoansInVal_iff, hv_sl, hl_in.2] at hc; cases hc
  · intro ℓ' hc
    rcases hc with hm | hb
    · exfalso; rw [← mem_mutLoansInVal_iff, hv_ml, hl_in.1] at hm; cases hm
    · right; right
      have hm' : ℓ' ∈ mutBorrowsInVal (.borrowMut ℓ v_in) := by
        simp [mutBorrowsInVal, collectInVal_borrowMut, ← hv_mb, (mem_mutBorrowsInVal_iff ℓ' v_out).mpr hb]
      exact (reorgWF_hole_erase_uniqueBorrowMut hwf hbor hupd₁ hbotMB hbotSL hm').2.1
  · intro ℓ' hc
    exfalso; have := SymVal.hasResBorrow_false_imp v_in hnoRes
    rw [← mem_resBorrowsInVal_iff, hv_rb, this] at hc; cases hc

theorem PartialStateWF.endShrLoan {krate : Crate} {Ω Ω' : SymState}
    {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (hwf : PartialStateWF krate Ω)
    (hloan : h_loan.read? Ω = some (.loanShr ℓ snap))
    (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hupd : h_loan.replaceWithVal? Ω snap = some Ω') :
    PartialStateWF krate Ω' := by
  have hv_loan : ValWF krate h_loan.insideAbs (.loanShr ℓ snap) (!h_loan.insideAbs) :=
    PartialStateWF_read?_loanTarget hwf hloan
  have hsnap_wf := (ValWF.loanShr_iff ℓ snap).mp hv_loan
  refine PartialStateWF_replaceWithVal? hwf hloan huniqLoan hupd ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro aid idx heq es hes
    subst heq
    obtain ⟨A, e, v_root, _, hA_mem, he, hv, hex⟩ := reorgWF_absHole_read?_mem_abs hloan
    simp only [SymValCtx.extract?_hole, Option.some.injEq] at hex; subst hex
    have heWF := (hwf.absWF A hA_mem).entriesWF e (List.mem_of_getElem? he)
    cases e <;> simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hv <;> try contradiction
    cases hv
    exact valToAbsEntries?_absEntryWF hes hsnap_wf.2
      (Or.inr ((ValWF.loanShr_iff ℓ snap).mp heWF).2)
  · intro h₀ heq; subst heq; exact hsnap_wf.2
  · intro aid idx C heq hne A e hfa he
    subst heq
    have heWF := (hwf.absWF A (List.mem_of_find?_eq_some hfa)).entriesWF e (List.mem_of_getElem? he)
    obtain ⟨A', e', v_root, hfa', _, he', hv, hex⟩ := reorgWF_absHole_read?_mem_abs hloan
    rw [hfa] at hfa'; injection hfa' with hAeq; subst hAeq
    rw [he] at he'; injection he' with heEq; subst heEq
    cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> try contradiction
    · exact hsnap_wf.2
    · exact hsnap_wf.2
    · injection hv with hr; subst hr
      exact ((ValWF.loanShr_iff ℓ snap).mp (ValWF_of_extract? heWF hex)).2
    · exact hsnap_wf.2
  · intro _ _; exact Or.inr hsnap_wf.1
  · intro _ _ _ _; exact Or.inr hsnap_wf.1
  · intro σ; left; simp [symsInVal, collectInVal_loanShr]
  · intro ℓ'; left; simp [mutLoansInVal, collectInVal_loanShr]
  · intro ℓ'; left; rw [shrLoansInVal, collectInVal_loanShr]; simp [List.count_cons]
  · intro ℓ'; left; simp [mutBorrowsInVal, collectInVal_loanShr]
  · intro ℓ' hc
    have hΩs : Ω.containsLoanShr ℓ' := reorgWF_loanTarget_containsLoanShr hloan
      (by simpa [SymVal.containsLoanShr] using Or.inr hc)
    have hnm := hwf.noMixedLoans ℓ' hΩs
    refine ⟨?_, ?_, Or.inl (by simpa [SymVal.containsLoanShr] using Or.inr hc)⟩
    · cases hm : snap.containsLoanMut ℓ' with
      | false => rfl
      | true => exact absurd (reorgWF_loanTarget_containsLoanMut hloan (by simpa [SymVal.containsLoanMut] using hm)) hnm.1
    · cases hb : snap.containsBorrowMut ℓ' with
      | false => rfl
      | true => exact absurd (reorgWF_loanTarget_containsBorrowMut hloan (by simpa [SymVal.containsBorrowMut] using hb)) hnm.2
  · intro ℓ' hc
    rcases hc with hm | hb
    · exact Or.inl (by simpa [SymVal.containsLoanMut] using hm)
    · exact Or.inr (Or.inl (by simpa [SymVal.containsBorrowMut] using hb))
  · intro ℓ' hc
    cases h_loan with
    | symHole h =>
      have hbr : Ω.containsBorrowRes ℓ' := reorgWF_hole_containsBorrowRes hloan (by simpa [SymVal.containsBorrowRes] using hc)
      cases hg : Ω.getStaticLoan? ℓ' with
      | none => rfl
      | some ty => exact absurd hbr (hwf.staticLoansWF ℓ' ty hg).2.2
    | absHole aid idx C =>
      exfalso
      have hnr := hsnap_wf.2.hasResBorrow_false
      have hnil := SymVal.hasResBorrow_false_imp snap hnr
      have hm := (mem_resBorrowsInVal_iff ℓ' snap).mpr hc
      rw [hnil] at hm; cases hm

theorem PartialStateWF.endShrBorHole {krate : Crate} {Ω Ω' : SymState}
    {h_bor : SymHole} {v v_bot : SymVal}
    (hwf : PartialStateWF krate Ω)
    (hlook : h_bor.read? Ω = some v)
    (hv : (∃ ℓ ty, v = .borrowShr ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Shared)) ∨
          (∃ ℓ ty, v = .borrowRes ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Mut)) ∨
          (∃ ty, v = .borrowFake ty ∧ v_bot = .bot (.ref .erased ty .Shared)))
    (hupd : h_bor.write? Ω v_bot = some Ω') :
    PartialStateWF krate Ω' := by
  rcases hv with ⟨ℓ, ty, _, _, rfl⟩ | ⟨ℓ, ty, _, _, rfl⟩ | ⟨ty, _, rfl⟩ <;>
    exact reorgWF_write?_bot_PartialStateWF hwf hlook hupd

theorem reorgWF_list_append_cons_eq_cases {α : Type} :
    ∀ {pre₁ pre₂ post₁ post₂ : List α} {a b : α},
      pre₁ ++ a :: post₁ = pre₂ ++ b :: post₂ →
      (pre₁ = pre₂ ∧ a = b ∧ post₁ = post₂) ∨
      (∃ k, pre₂ = pre₁ ++ a :: k ∧ post₁ = k ++ b :: post₂) ∨
      (∃ k, pre₁ = pre₂ ++ b :: k ∧ post₂ = k ++ a :: post₁)
  | [], [], _, _, _, _, h => by simp only [List.nil_append, List.cons.injEq] at h; exact Or.inl ⟨rfl, h.1, h.2⟩
  | [], y :: pre₂, _, _, _, _, h => by simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact Or.inr (Or.inl ⟨pre₂, by simp [h.1], h.2⟩)
  | x :: pre₁, [], _, _, _, _, h => by simp only [List.cons_append, List.nil_append, List.cons.injEq] at h; exact Or.inr (Or.inr ⟨pre₁, by simp [h.1], h.2.symm⟩)
  | x :: pre₁, y :: pre₂, _, _, _, _, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases reorgWF_list_append_cons_eq_cases h.2 with ⟨rfl, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
    · exact Or.inl ⟨by rw [h.1], rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨k, by simp [h.1], rfl⟩)
    · exact Or.inr (Or.inr ⟨k, by simp [h.1], rfl⟩)

theorem reorgWF_list_extract?_ne {pre₁ pre₂ post₁ post₂ : List SymVal}
    {v₁' v₂' w' m : SymVal}
    (heq : pre₁ ++ v₁' :: post₁ = pre₂ ++ v₂' :: post₂)
    (hm : pre₂ ++ w' :: post₂ = pre₁ ++ m :: post₁)
    (hw : w' ≠ v₂') :
    pre₁ = pre₂ ∧ v₁' = v₂' ∧ post₁ = post₂ := by
  rcases reorgWF_list_append_cons_eq_cases heq with ⟨rfl, h1, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
  · exact ⟨rfl, h1, rfl⟩
  · exfalso; simp only [List.append_assoc, List.cons_append] at hm
    have hc := (List.cons.inj (List.append_cancel_left hm)).2
    exact hw (List.cons.inj (List.append_cancel_left hc)).1
  · exfalso; simp only [List.append_assoc, List.cons_append] at hm
    exact hw (List.cons.inj (List.append_cancel_left hm)).1

theorem reorgWF_ctx_no_overlap_same_root {C₁ C₂ : SymValCtx} {v₁ v₂ w : SymVal}
    (heq : C₁.plug v₁ = C₂.plug v₂)
    (hnot1in2 : ∀ C : SymValCtx, C ≠ .hole → C.extract? v₂ = some v₁ → False)
    (hnot2in1 : ∀ C : SymValCtx, C ≠ .hole → C.extract? v₁ = some v₂ → False)
    (hne : v₁ ≠ v₂) (hw : w ≠ v₂)
    (hsome : (C₁.extract? (C₂.plug w)).isSome = true) : False := by
  induction C₁ generalizing C₂ with
  | hole =>
    simp only [SymValCtx.plug] at heq
    cases C₂ with
    | hole => exact hne heq
    | _ => exact hnot2in1 _ (by intro h; cases h) (SymValCtx.extract?_eq_some_iff.mpr heq)
  | tuple pre₁ C₁ post₁ ih =>
    cases C₂ with
    | hole =>
      simp only [SymValCtx.plug] at heq
      exact hnot1in2 (.tuple pre₁ C₁ post₁) (by intro h; cases h) (SymValCtx.extract?_eq_some_iff.mpr heq.symm)
    | tuple pre₂ C₂ post₂ =>
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
      rw [SymValCtx.extract?_eq_some_iff] at hm
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at hm
      have hne' : C₂.plug w ≠ C₂.plug v₂ := fun hc => hw (SymValCtx.plug_inj C₂ hc)
      obtain ⟨rfl, hinner, rfl⟩ := reorgWF_list_extract?_ne heq hm hne'
      have hsome' : (C₁.extract? (C₂.plug w)).isSome = true := by
        simp only [SymValCtx.extract?, SymValCtx.plug, matchListAround?_plug, Option.bind_some] at hsome
        exact hsome
      exact ih hinner hsome'
    | _ => simp [SymValCtx.plug] at heq
  | variant t₁ v₁' d₁ pre₁ C₁ post₁ ih =>
    cases C₂ with
    | hole =>
      simp only [SymValCtx.plug] at heq
      exact hnot1in2 (.variant t₁ v₁' d₁ pre₁ C₁ post₁) (by intro h; cases h) (SymValCtx.extract?_eq_some_iff.mpr heq.symm)
    | variant t₂ v₂' d₂ pre₂ C₂ post₂ =>
      simp only [SymValCtx.plug, SymVal.variant.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, heq⟩
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
      rw [SymValCtx.extract?_eq_some_iff] at hm
      simp only [SymValCtx.plug, SymVal.variant.injEq] at hm
      have hne' : C₂.plug w ≠ C₂.plug v₂ := fun hc => hw (SymValCtx.plug_inj C₂ hc)
      obtain ⟨rfl, hinner, rfl⟩ := reorgWF_list_extract?_ne heq hm.2.2.2 hne'
      have hsome' : (C₁.extract? (C₂.plug w)).isSome = true := by
        simp only [SymValCtx.extract?, SymValCtx.plug, beq_self_eq_true, Bool.and_self,
          ↓reduceIte, matchListAround?_plug, Option.bind_some] at hsome
        exact hsome
      exact ih hinner hsome'
    | _ => simp [SymValCtx.plug] at heq
  | array et₁ pre₁ C₁ post₁ ih =>
    cases C₂ with
    | hole =>
      simp only [SymValCtx.plug] at heq
      exact hnot1in2 (.array et₁ pre₁ C₁ post₁) (by intro h; cases h) (SymValCtx.extract?_eq_some_iff.mpr heq.symm)
    | array et₂ pre₂ C₂ post₂ =>
      simp only [SymValCtx.plug, SymVal.array.injEq] at heq
      rcases heq with ⟨rfl, heq⟩
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
      rw [SymValCtx.extract?_eq_some_iff] at hm
      simp only [SymValCtx.plug, SymVal.array.injEq] at hm
      have hne' : C₂.plug w ≠ C₂.plug v₂ := fun hc => hw (SymValCtx.plug_inj C₂ hc)
      obtain ⟨rfl, hinner, rfl⟩ := reorgWF_list_extract?_ne heq hm.2 hne'
      have hsome' : (C₁.extract? (C₂.plug w)).isSome = true := by
        simp only [SymValCtx.extract?, SymValCtx.plug, beq_self_eq_true, ↓reduceIte,
          matchListAround?_plug, Option.bind_some] at hsome
        exact hsome
      exact ih hinner hsome'
    | _ => simp [SymValCtx.plug] at heq
  | slice et₁ pre₁ C₁ post₁ ih =>
    cases C₂ with
    | hole =>
      simp only [SymValCtx.plug] at heq
      exact hnot1in2 (.slice et₁ pre₁ C₁ post₁) (by intro h; cases h) (SymValCtx.extract?_eq_some_iff.mpr heq.symm)
    | slice et₂ pre₂ C₂ post₂ =>
      simp only [SymValCtx.plug, SymVal.slice.injEq] at heq
      rcases heq with ⟨rfl, heq⟩
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
      rw [SymValCtx.extract?_eq_some_iff] at hm
      simp only [SymValCtx.plug, SymVal.slice.injEq] at hm
      have hne' : C₂.plug w ≠ C₂.plug v₂ := fun hc => hw (SymValCtx.plug_inj C₂ hc)
      obtain ⟨rfl, hinner, rfl⟩ := reorgWF_list_extract?_ne heq hm.2 hne'
      have hsome' : (C₁.extract? (C₂.plug w)).isSome = true := by
        simp only [SymValCtx.extract?, SymValCtx.plug, beq_self_eq_true, ↓reduceIte,
          matchListAround?_plug, Option.bind_some] at hsome
        exact hsome
      exact ih hinner hsome'
    | _ => simp [SymValCtx.plug] at heq
  | box C₁ ih =>
    cases C₂ with
    | hole =>
      simp only [SymValCtx.plug] at heq
      exact hnot1in2 (.box C₁) (by intro h; cases h) (SymValCtx.extract?_eq_some_iff.mpr heq.symm)
    | box C₂ =>
      simp only [SymValCtx.plug, SymVal.box.injEq] at heq
      simp only [SymValCtx.extract?, SymValCtx.plug] at hsome
      exact ih heq hsome
    | _ => simp [SymValCtx.plug] at heq
  | borrowMut ℓ₁ C₁ ih =>
    cases C₂ with
    | hole =>
      simp only [SymValCtx.plug] at heq
      exact hnot1in2 (.borrowMut ℓ₁ C₁) (by intro h; cases h) (SymValCtx.extract?_eq_some_iff.mpr heq.symm)
    | borrowMut ℓ₂ C₂ =>
      simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq
      rcases heq with ⟨rfl, heq⟩
      simp only [SymValCtx.extract?, SymValCtx.plug, beq_self_eq_true, ↓reduceIte] at hsome
      exact ih heq hsome
    | _ => simp [SymValCtx.plug] at heq
  | loanShr ℓ₁ C₁ ih =>
    cases C₂ with
    | hole =>
      simp only [SymValCtx.plug] at heq
      exact hnot1in2 (.loanShr ℓ₁ C₁) (by intro h; cases h) (SymValCtx.extract?_eq_some_iff.mpr heq.symm)
    | loanShr ℓ₂ C₂ =>
      simp only [SymValCtx.plug, SymVal.loanShr.injEq] at heq
      rcases heq with ⟨rfl, heq⟩
      simp only [SymValCtx.extract?, SymValCtx.plug, beq_self_eq_true, ↓reduceIte] at hsome
      exact ih heq hsome
    | _ => simp [SymValCtx.plug] at heq

theorem PartialStateWF.activateResBor {krate : Crate} {Ω Ω₁ Ω₂ Ω₃ Ω' : SymState}
    {h_loan h_bor : SymHole} {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal}
    (hwf : PartialStateWF krate Ω)
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
    (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
    (hcompat : (ty_loan = ty_bor ∧ v_bor = v) ∨
      ∃ elemTy elemTy' elemTy₀ es,
        ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
        v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧
        elemTy'.eqUpToRegions elemTy = true)
    (hnotInShrLoan : h_loan.insideLoanShr = false)
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hvalid : v.canEndMutBor = true)
    (hclear₁ : h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) = some Ω₁)
    (hclear₂ : h_loan.write? Ω₁ v = some Ω₂)
    (hfresh : Ω₂.LoanFresh ℓ)
    (hupd₁ : h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃)
    (hupd₂ : h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω') :
    PartialStateWF krate Ω' := by
  have hnoLoans : v.hasLoans = false := SymVal.canEndMutBor_imp_hasLoans_false v hvalid
  have hnoRes : v.hasResBorrow = false := SymVal.canEndMutBor_imp_hasResBorrow_false v hvalid
  have hl_v := (SymVal.hasLoans_false_iff v).mp hnoLoans
  have hr_v := SymVal.hasResBorrow_false_imp v hnoRes
  have hwf₁ := reorgWF_write?_bot_PartialStateWF hwf hbor hclear₁
  have hloan₁ := SymHole.read?_loanShr_write?_borrowRes hloan hbor hnoRes hclear₁ hclear₂
  have hvWF : ValWF krate false v := (ValWF.loanShr_iff ℓ v).mp (PartialStateWF_read?_hole hwf hloan) |>.2
  have hv_bor_rel : ValWF krate false v_bor ∧ symsInVal v_bor = symsInVal v ∧
      mutLoansInVal v_bor = mutLoansInVal v ∧ shrLoansInVal v_bor = shrLoansInVal v ∧
      mutBorrowsInVal v_bor = mutBorrowsInVal v ∧
      (∀ ℓ', v_bor.containsLoanMut ℓ' = v.containsLoanMut ℓ') ∧
      (∀ ℓ', v_bor.containsLoanShr ℓ' = v.containsLoanShr ℓ') ∧
      (∀ ℓ', v_bor.containsBorrowMut ℓ' = v.containsBorrowMut ℓ') ∧
      (∀ ℓ', v_bor.containsBorrowRes ℓ' = v.containsBorrowRes ℓ') := by
    rcases hcompat with ⟨_, rfl⟩ | ⟨_, _, _, es, _, _, rfl, rfl, _⟩
    · exact ⟨hvWF, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨by simpa [ValWF.array_iff, ValWF.slice_iff] using hvWF,
        by simp [symsInVal], by simp [mutLoansInVal],
        by simp [shrLoansInVal], by simp [mutBorrowsInVal],
        fun _ => by simp [SymVal.containsLoanMut], fun _ => by simp [SymVal.containsLoanShr],
        fun _ => by simp [SymVal.containsBorrowMut], fun _ => by simp [SymVal.containsBorrowRes]⟩
  obtain ⟨hvBorWF, hsyms_eq, hml_eq, hsl_eq, hmb_eq, hcLM_eq, hcLS_eq, hcBM_eq, hcBR_eq⟩ := hv_bor_rel
  have hwf₂ : PartialStateWF krate Ω₂ := by
    refine PartialStateWF_write?_hole hwf₁ hloan₁ hclear₂ hvWF
      (Or.inl (SymValCtx.endsInLoanShr_eq_false_of_not_insideLoanShr hnotInShrLoan))
      (fun _ => Or.inl (by simp [symsInVal, collectInVal_loanShr]))
      (fun _ => Or.inl (by simp [mutLoansInVal, collectInVal_loanShr]))
      (fun ℓ' => Or.inl (by rw [shrLoansInVal, collectInVal_loanShr, List.count_append]; omega))
      (fun _ => Or.inl (by simp [mutBorrowsInVal, collectInVal_loanShr]))
      (fun ℓ' hc => by exfalso; rw [← mem_shrLoansInVal_iff, hl_v.2] at hc; cases hc)
      (fun ℓ' hc => by
        rcases hc with hm | hb
        · exfalso; rw [← mem_mutLoansInVal_iff, hl_v.1] at hm; cases hm
        · exact Or.inr (Or.inl (by simpa [SymVal.containsBorrowMut] using hb)))
      (fun ℓ' hc => by exfalso; rw [← mem_resBorrowsInVal_iff, hr_v] at hc; cases hc)
  have hnot1in2 : ∀ C : SymValCtx, C ≠ .hole → C.extract? (.borrowRes ℓ ty_bor) = some (.loanShr ℓ v) → False := by
    intro C hne hex; cases C with | hole => exact hne rfl | _ => simp [SymValCtx.extract?] at hex
  have hnot2in1 : ∀ C : SymValCtx, C ≠ .hole → C.extract? (.loanShr ℓ v) = some (.borrowRes ℓ ty_bor) → False := by
    intro C _ hex; rw [SymValCtx.extract?_eq_some_iff] at hex
    have hm : ℓ ∈ resBorrowsInVal (.loanShr ℓ v) := by
      rw [hex, mem_resBorrowsInVal_plug]; exact Or.inr (by simp [resBorrowsInVal, collectInVal])
    simp [resBorrowsInVal, collectInVal_loanShr, hr_v] at hm
  have hdiffRoot : (∀ x₁ x₂ C₁ C₂, h_loan = .localHole x₁ C₁ → h_bor = .localHole x₂ C₂ → x₁ ≠ x₂) ∧
                   (∀ u₁ u₂ C₁ C₂, h_loan = .anonHole u₁ C₁ → h_bor = .anonHole u₂ C₂ → u₁ ≠ u₂) := by
    refine ⟨fun x₁ x₂ C₁ C₂ heq₁ heq₂ hxx => ?_, fun u₁ u₂ C₁ C₂ heq₁ heq₂ huu => ?_⟩
    · subst heq₁ heq₂ hxx
      rcases cntWrite?_root_replace hloan (SymHole.write?_read?_self hloan) with ⟨_, _, hL, hx1, h1, _⟩ | ⟨_, _, hL, _, _, _⟩
      · cases hL
        rcases cntWrite?_root_replace hbor hupd₁ with ⟨_, _, hB, hx2, h2, hΩ₃⟩ | ⟨_, _, hB, _, _, _⟩
        · cases hB; rw [hx1] at hx2; injection hx2 with hx'; cases hx'
          dsimp only [SymHole.ctx] at h1 h2
          obtain ⟨_, hsome⟩ := SymHole.read?_isSome_of_write? hupd₂
          simp only [SymHole.read?, hΩ₃, SymState.getLocal?_setLocal_self] at hsome
          dsimp only [SymHole.ctx] at hsome
          exact reorgWF_ctx_no_overlap_same_root (w := .borrowMut ℓ v_bor) (h1.symm.trans h2) hnot1in2 hnot2in1
            (by intro h; cases h) (by intro h; cases h) (Option.isSome_iff_exists.mpr ⟨_, hsome⟩)
        · cases hB
      · cases hL
    · subst heq₁ heq₂ huu
      rcases cntWrite?_root_replace hloan (SymHole.write?_read?_self hloan) with ⟨_, _, hL, _, _, _⟩ | ⟨_, _, hL, hu1, h1, _⟩
      · cases hL
      · cases hL
        rcases cntWrite?_root_replace hbor hupd₁ with ⟨_, _, hB, _, _, _⟩ | ⟨_, _, hB, hu2, h2, hΩ₃⟩
        · cases hB
        · cases hB; rw [hu1] at hu2; injection hu2 with hu'; subst hu'
          dsimp only [SymHole.ctx] at h1 h2
          obtain ⟨_, hsome⟩ := SymHole.read?_isSome_of_write? hupd₂
          simp only [SymHole.read?, hΩ₃, SymState.getAnon?_setAnon_self] at hsome
          dsimp only [SymHole.ctx] at hsome
          exact reorgWF_ctx_no_overlap_same_root (w := .borrowMut ℓ v_bor) (h1.symm.trans h2) hnot1in2 hnot2in1
            (by intro h; cases h) (by intro h; cases h) (Option.isSome_iff_exists.mpr ⟨_, hsome⟩)
  have hread_other : ∀ (S₀ S₁ : SymState) (w₁ w_b : SymVal),
      h_loan.write? S₀ w₁ = some S₁ → h_bor.read? S₀ = some w_b → h_bor.read? S₁ = some w_b := by
    intro S₀ S₁ w₁ w_b hw hb₀
    cases hl : h_loan <;> cases hb : h_bor <;> rw [← hb₀, hb]
    · exact SymHole.read?_write?_ne_local (hdiffRoot.1 _ _ _ _ hl hb) (hl ▸ hw)
    · exact SymHole.read?_write?_anon_of_local (hl ▸ hw)
    · exact SymHole.read?_write?_local_of_anon (hl ▸ hw)
    · exact SymHole.read?_write?_ne_anon (hdiffRoot.2 _ _ _ _ hl hb) (hl ▸ hw)
  have hbor₂ : h_bor.read? Ω₂ = some (.bot (.ref .erased ty_bor .Mut)) :=
    hread_other Ω₁ Ω₂ v _ hclear₂ (SymHole.read?_write?_same hclear₁)
  have hloan₂ : h_loan.read? Ω₂ = some v := SymHole.read?_write?_same hclear₂
  obtain ⟨Ω₂', hloan_w⟩ := SymHole.write?_isSome_of_read? hloan₂ (.loanMut ℓ ty_loan)
  have hbor₂' : h_bor.read? Ω₂' = some (.bot (.ref .erased ty_bor .Mut)) :=
    hread_other Ω₂ Ω₂' (.loanMut ℓ ty_loan) _ hloan_w hbor₂
  obtain ⟨Ω'', hbor_w⟩ := SymHole.write?_isSome_of_read? hbor₂' (.borrowMut ℓ v_bor)
  have hEqΩ' : Ω'' = Ω' := by
    have hcomm : ∀ {h₁ h₂ : SymHole} {w₁ w₂ : SymVal} {S₀ S₁ S₂ S₃ S₄ : SymState},
        (∀ x₁ x₂ C₁ C₂, h₁ = .localHole x₁ C₁ → h₂ = .localHole x₂ C₂ → x₁ ≠ x₂) →
        (∀ u₁ u₂ C₁ C₂, h₁ = .anonHole u₁ C₁ → h₂ = .anonHole u₂ C₂ → u₁ ≠ u₂) →
        h₁.write? S₀ w₁ = some S₁ → h₂.write? S₁ w₂ = some S₂ →
        h₂.write? S₀ w₂ = some S₃ → h₁.write? S₃ w₁ = some S₄ → S₂ = S₄ := by
      intro h₁ h₂ w₁ w₂ S₀ S₁ S₂ S₃ S₄ hdl hda hw1 hw2 hw3 hw4
      rcases SymHole.read?_isSome_of_write? hw1 with ⟨v₁, hr1⟩
      rcases SymHole.read?_isSome_of_write? hw3 with ⟨v₂, hr2⟩
      cases he1 : h₁ <;> cases he2 : h₂ <;> rw [he1] at hr1 hw1 hw4 <;> rw [he2] at hr2 hw2 hw3
      · rename_i x₁ C₁ x₂ C₂
        have hne := hdl x₁ x₂ C₁ C₂ he1 he2
        rcases cntWrite?_root_replace hr1 hw1 with ⟨_, _, hL1, hx1, _, rfl⟩ | ⟨_, _, hL1, _, _, _⟩ <;> try cases hL1
        rcases cntWrite?_root_replace hr2 hw3 with ⟨_, _, hL2, hx2, _, rfl⟩ | ⟨_, _, hL2, _, _, _⟩ <;> try cases hL2
        have hr2' : (SymHole.localHole x₂ C₂).read? (S₀.setLocal x₁ (.live (C₁.plug w₁))) = some v₂ :=
          (SymHole.read?_write?_ne_local hne hw1).trans hr2
        have hr1' : (SymHole.localHole x₁ C₁).read? (S₀.setLocal x₂ (.live (C₂.plug w₂))) = some v₁ :=
          (SymHole.read?_write?_ne_local hne.symm hw3).trans hr1
        rcases cntWrite?_root_replace hr2' hw2 with ⟨_, _, hL3, _, _, rfl⟩ | ⟨_, _, hL3, _, _, _⟩ <;> try cases hL3
        rcases cntWrite?_root_replace hr1' hw4 with ⟨_, _, hL4, _, _, rfl⟩ | ⟨_, _, hL4, _, _, _⟩ <;> try cases hL4
        refine SymState.ext (Std.ExtTreeMap.ext_getElem? fun k => ?_) rfl rfl rfl
        change ((S₀.setLocal x₁ (.live (C₁.plug w₁))).setLocal x₂ (.live (C₂.plug w₂))).getLocal? k =
               ((S₀.setLocal x₂ (.live (C₂.plug w₂))).setLocal x₁ (.live (C₁.plug w₁))).getLocal? k
        by_cases hk1 : x₁ = k
        · subst hk1; rw [SymState.getLocal?_setLocal_ne _ _ hne.symm, SymState.getLocal?_setLocal_self, SymState.getLocal?_setLocal_self]
        · by_cases hk2 : x₂ = k
          · subst hk2; rw [SymState.getLocal?_setLocal_self, SymState.getLocal?_setLocal_ne _ _ hne, SymState.getLocal?_setLocal_self]
          · rw [SymState.getLocal?_setLocal_ne _ _ hk2, SymState.getLocal?_setLocal_ne _ _ hk1,
                SymState.getLocal?_setLocal_ne _ _ hk1, SymState.getLocal?_setLocal_ne _ _ hk2]
      · rename_i x₁ C₁ u₂ C₂
        rcases cntWrite?_root_replace hr1 hw1 with ⟨_, _, hL1, _, _, rfl⟩ | ⟨_, _, hL1, _, _, _⟩ <;> try cases hL1
        rcases cntWrite?_root_replace hr2 hw3 with ⟨_, _, hL2, _, _, _⟩ | ⟨_, _, hL2, _, _, rfl⟩ <;> try cases hL2
        have hr2' := (SymHole.read?_write?_anon_of_local hw1).trans hr2
        have hr1' := (SymHole.read?_write?_local_of_anon hw3).trans hr1
        rcases cntWrite?_root_replace hr2' hw2 with ⟨_, _, hL3, _, _, _⟩ | ⟨_, _, hL3, _, _, rfl⟩ <;> try cases hL3
        rcases cntWrite?_root_replace hr1' hw4 with ⟨_, _, hL4, _, _, rfl⟩ | ⟨_, _, hL4, _, _, _⟩ <;> try cases hL4
        rfl
      · rename_i u₁ C₁ x₂ C₂
        rcases cntWrite?_root_replace hr1 hw1 with ⟨_, _, hL1, _, _, _⟩ | ⟨_, _, hL1, _, _, rfl⟩ <;> try cases hL1
        rcases cntWrite?_root_replace hr2 hw3 with ⟨_, _, hL2, _, _, rfl⟩ | ⟨_, _, hL2, _, _, _⟩ <;> try cases hL2
        have hr2' := (SymHole.read?_write?_local_of_anon hw1).trans hr2
        have hr1' := (SymHole.read?_write?_anon_of_local hw3).trans hr1
        rcases cntWrite?_root_replace hr2' hw2 with ⟨_, _, hL3, _, _, rfl⟩ | ⟨_, _, hL3, _, _, _⟩ <;> try cases hL3
        rcases cntWrite?_root_replace hr1' hw4 with ⟨_, _, hL4, _, _, _⟩ | ⟨_, _, hL4, _, _, rfl⟩ <;> try cases hL4
        rfl
      · rename_i u₁ C₁ u₂ C₂
        have hne := hda u₁ u₂ C₁ C₂ he1 he2
        rcases cntWrite?_root_replace hr1 hw1 with ⟨_, _, hL1, _, _, _⟩ | ⟨_, _, hL1, _, _, rfl⟩ <;> try cases hL1
        rcases cntWrite?_root_replace hr2 hw3 with ⟨_, _, hL2, _, _, _⟩ | ⟨_, _, hL2, _, _, rfl⟩ <;> try cases hL2
        have hr2' := (SymHole.read?_write?_ne_anon hne hw1).trans hr2
        have hr1' := (SymHole.read?_write?_ne_anon hne.symm hw3).trans hr1
        rcases cntWrite?_root_replace hr2' hw2 with ⟨_, _, hL3, _, _, _⟩ | ⟨_, _, hL3, _, _, rfl⟩ <;> try cases hL3
        rcases cntWrite?_root_replace hr1' hw4 with ⟨_, _, hL4, _, _, _⟩ | ⟨_, _, hL4, _, _, rfl⟩ <;> try cases hL4
        refine SymState.ext rfl (Std.ExtTreeMap.ext_getElem? fun k => ?_) rfl rfl
        change ((S₀.setAnon u₁ (C₁.plug w₁)).setAnon u₂ (C₂.plug w₂)).getAnon? k =
               ((S₀.setAnon u₂ (C₂.plug w₂)).setAnon u₁ (C₁.plug w₁)).getAnon? k
        by_cases hk1 : u₁ = k
        · subst hk1; rw [SymState.getAnon?_setAnon_ne _ _ hne.symm, SymState.getAnon?_setAnon_self, SymState.getAnon?_setAnon_self]
        · by_cases hk2 : u₂ = k
          · subst hk2; rw [SymState.getAnon?_setAnon_self, SymState.getAnon?_setAnon_ne _ _ hne, SymState.getAnon?_setAnon_self]
          · rw [SymState.getAnon?_setAnon_ne _ _ hk2, SymState.getAnon?_setAnon_ne _ _ hk1,
                SymState.getAnon?_setAnon_ne _ _ hk1, SymState.getAnon?_setAnon_ne _ _ hk2]
    have hclear_eq : h_loan.write? Ω₁ (.loanMut ℓ ty_loan) = some Ω₂' := by
      rw [← SymHole.write?_write?_same hclear₂]; exact hloan_w
    have hbor_l_w : h_bor.write? Ω₁ (.borrowMut ℓ v_bor) = some Ω₃ := by
      rw [SymHole.write?_write?_same hclear₁]; exact hupd₁
    exact (hcomm (fun x₁ x₂ C₁ C₂ hb hl => (hdiffRoot.1 x₂ x₁ C₂ C₁ hl hb).symm)
      (fun u₁ u₂ C₁ C₂ hb hl => (hdiffRoot.2 u₂ u₁ C₂ C₁ hl hb).symm)
      hbor_l_w hupd₂ hclear_eq hbor_w).symm
  subst hEqΩ'
  have hwf₂' : PartialStateWF krate Ω₂' := by
    refine PartialStateWF_write?_hole hwf₂ hloan₂ hloan_w (ValWF.loanMut ℓ ty_loan) (Or.inr rfl)
      (fun _ => Or.inl (by simp [symsInVal, collectInVal]))
      (fun ℓ' => by
        by_cases h1 : ℓ' = ℓ
        · subst h1; right; exact ⟨hfresh, by simp [mutLoansInVal, collectInVal]⟩
        · left; simp [mutLoansInVal, collectInVal, Ne.symm h1])
      (fun _ => Or.inl (by simp [shrLoansInVal, collectInVal]))
      (fun _ => Or.inl (by simp [mutBorrowsInVal, collectInVal]))
      (fun _ hc => by simp [SymVal.containsLoanShr] at hc)
      (fun ℓ' hc => by
        rcases hc with hm | hb
        · simp only [SymVal.containsLoanMut, beq_iff_eq] at hm; subst hm
          exact Or.inr (Or.inr hfresh.not_containsLoanShr)
        · simp [SymVal.containsBorrowMut] at hb)
      (fun _ hc => by simp [SymVal.containsBorrowRes] at hc)
  have hv_fresh_syms : ∀ σ ∈ symsInVal v, ¬ Ω₂'.containsValSym σ ∧ (symsInVal v).count σ ≤ 1 :=
    fun _ hm => reorgWF_hole_erase_uniqueSym hwf₂ hloan₂ hloan_w (by simp [symsInVal, collectInVal]) hm
  have hv_fresh_mb : ∀ ℓ' ∈ mutBorrowsInVal v, ¬ Ω₂'.containsBorrowMut ℓ' ∧ ¬ Ω₂'.containsLoanShr ℓ' ∧ (mutBorrowsInVal v).count ℓ' ≤ 1 :=
    fun _ hm => reorgWF_hole_erase_uniqueBorrowMut hwf₂ hloan₂ hloan_w
      (by simp [mutBorrowsInVal, collectInVal]) (by simp [shrLoansInVal, collectInVal]) hm
  have hℓ_not_mb₂' : ¬ Ω₂'.containsBorrowMut ℓ := fun hm => by
    have hbal := cntWrite?_hole_count_bal hloan₂ hloan_w LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl)
      (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C v ℓ; omega)
    have h1 := SymState.count_allMutBorrows_eq Ω₂' ℓ; have h0 := SymState.count_allMutBorrows_eq Ω₂ ℓ
    have hm' := List.count_pos_iff.mpr ((mem_allMutBorrows_iff_containsBorrowMut Ω₂' ℓ).mpr hm)
    have hz0 : Ω₂.allMutBorrows.count ℓ = 0 :=
      List.count_eq_zero.mpr (mt (mem_allMutBorrows_iff_containsBorrowMut Ω₂ ℓ).mp hfresh.not_containsBorrowMut)
    have hbotM : mutBorrowsInVal (.loanMut ℓ ty_loan) = [] := by rw [mutBorrowsInVal, collectInVal.eq_def]
    dsimp only [mutBorrowsInVal] at h1 h0 hbal hbotM
    rw [hbotM, List.count_nil] at hbal
    rw [SymHole.write?_abs_eq hloan_w] at h1; omega
  have hℓ_not_ls₂' : ¬ Ω₂'.containsLoanShr ℓ := fun hm => by
    have hbal := cntWrite?_hole_count_bal hloan₂ hloan_w LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
      (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ; have h2 := count_shrLoansInVal_plug C v ℓ; omega)
    have h1 := count_allShrLoans_eq Ω₂' ℓ; have h0 := count_allShrLoans_eq Ω₂ ℓ
    have hm' := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω₂' ℓ).mpr hm)
    have hz0 : Ω₂.allShrLoans.count ℓ = 0 :=
      List.count_eq_zero.mpr (mt (mem_allShrLoans_iff_containsLoanShr Ω₂ ℓ).mp hfresh.not_containsLoanShr)
    have hbotS : shrLoansInVal (.loanMut ℓ ty_loan) = [] := by rw [shrLoansInVal, collectInVal.eq_def]
    dsimp only [shrLoansInVal] at h1 h0 hbal hbotS
    rw [hbotS, List.count_nil] at hbal
    rw [SymHole.write?_abs_eq hloan_w, SymHole.write?_staticLoans_eq hloan_w] at h1; omega
  exact PartialStateWF_write?_hole hwf₂' hbor₂' hbor_w ((ValWF.borrowMut_iff ℓ v_bor).mpr hvBorWF)
    (Or.inl (SymValCtx.endsInLoanShr_eq_false_of_not_insideLoanShr hnotInBor.2))
    (fun σ => by
      simp only [symsInVal, collectInVal_borrowMut, hsyms_eq]
      by_cases hm : σ ∈ symsInVal v
      · right; exact hv_fresh_syms σ hm
      · left; simp [List.count_eq_zero.mpr hm])
    (fun ℓ' => by left; simp [mutLoansInVal, collectInVal_borrowMut, hml_eq, hl_v.1])
    (fun ℓ' => by left; simp [shrLoansInVal, collectInVal_borrowMut, hsl_eq, hl_v.2])
    (fun ℓ' => by
      rw [cntMutBorrowsInVal_borrowMut, hmb_eq]
      by_cases h1 : ℓ' = ℓ
      · subst h1
        have hnot_v : ℓ' ∉ mutBorrowsInVal v := fun hm => hfresh (SymState.containsLoan_of_containsBorrowMut
          (reorgWF_loanTarget_containsBorrowMut (t := .symHole h_loan) hloan₂ ((mem_mutBorrowsInVal_iff ℓ' v).mp hm)))
        right; refine ⟨hℓ_not_mb₂', hℓ_not_ls₂', ?_⟩
        rw [List.count_cons_self, List.count_eq_zero.mpr hnot_v]
      · by_cases hm : ℓ' ∈ mutBorrowsInVal v
        · right; obtain ⟨hnb, hns, hle⟩ := hv_fresh_mb ℓ' hm
          refine ⟨hnb, hns, ?_⟩
          rw [List.count_cons, beq_false_of_ne (Ne.symm h1)]; simpa using hle
        · left; rw [List.count_cons, beq_false_of_ne (Ne.symm h1),
            List.count_eq_zero.mpr hm]; simp)
    (fun ℓ' hc => by exfalso; simp only [SymVal.containsLoanShr] at hc; rw [hcLS_eq, ← mem_shrLoansInVal_iff, hl_v.2] at hc; cases hc)
    (fun ℓ' hc => by
      rcases hc with hm | hb
      · exfalso; simp only [SymVal.containsLoanMut] at hm; rw [hcLM_eq, ← mem_mutLoansInVal_iff, hl_v.1] at hm; cases hm
      · right; right
        simp only [SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at hb
        rcases hb with rfl | hb'
        · exact hℓ_not_ls₂'
        · rw [hcBM_eq] at hb'; exact (hv_fresh_mb ℓ' ((mem_mutBorrowsInVal_iff ℓ' v).mpr hb')).2.1)
    (fun ℓ' hc => by exfalso; simp only [SymVal.containsBorrowRes] at hc; rw [hcBR_eq, ← mem_resBorrowsInVal_iff, hr_v] at hc; cases hc)

theorem reorgWF_symsInVal_zip_mkSym (σs : List SymId) (tys : List SymTy) (mk : SymId → SymTy → SymVal)
    (hmk : ∀ σ ty, symsInVal (mk σ ty) = [σ]) :
    ((σs.zip tys).map (fun (σ', ty) => mk σ' ty)).flatMap symsInVal =
    σs.take (min σs.length tys.length) := by
  induction σs generalizing tys with
  | nil => simp
  | cons σ σs ih =>
    cases tys with
    | nil => simp
    | cons ty tys =>
      simp only [List.zip_cons_cons, List.map_cons, List.flatMap_cons, hmk σ ty,
        List.length_cons, Nat.succ_min_succ, List.take_succ_cons, List.cons_append, List.nil_append]
      exact congrArg (σ :: ·) (ih tys)

theorem reorgWF_zip_hasNoLoansOrBorrows (σs : List SymId) (tys : List SymTy)
    (mk : SymId → SymTy → SymVal)
    (hmkL : ∀ σ ty, mutLoansInVal (mk σ ty) = [] ∧ shrLoansInVal (mk σ ty) = [])
    (hmkB : ∀ σ ty, mutBorrowsInVal (mk σ ty) = [] ∧ shrBorrowsInVal (mk σ ty) = [] ∧ resBorrowsInVal (mk σ ty) = []) :
    let vs := (σs.zip tys).map (fun (σ', ty) => mk σ' ty)
    vs.flatMap mutLoansInVal = [] ∧ vs.flatMap shrLoansInVal = [] ∧
    vs.flatMap mutBorrowsInVal = [] ∧ vs.flatMap shrBorrowsInVal = [] ∧
    vs.flatMap resBorrowsInVal = [] := by
  refine ⟨List.flatMap_eq_nil_iff.mpr fun v hv => ?_,
          List.flatMap_eq_nil_iff.mpr fun v hv => ?_,
          List.flatMap_eq_nil_iff.mpr fun v hv => ?_,
          List.flatMap_eq_nil_iff.mpr fun v hv => ?_,
          List.flatMap_eq_nil_iff.mpr fun v hv => ?_⟩
  all_goals (obtain ⟨⟨σ, ty⟩, _, rfl⟩ := List.mem_map.mp hv)
  · exact (hmkL σ ty).1
  · exact (hmkL σ ty).2
  · exact (hmkB σ ty).1
  · exact (hmkB σ ty).2.1
  · exact (hmkB σ ty).2.2

theorem reorgWF_replaceWithVal?_freshSymList {krate : Crate} {Ω Ω' : SymState}
    {t : SymLoanTarget} {v_old w : SymVal} (σs : List SymId)
    (hwf : PartialStateWF krate Ω) (hread : t.read? Ω = some v_old)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hrep : t.replaceWithVal? Ω w = some Ω')
    (hw_sym : ValWF krate false w false) (hw_notLS : w.isLoanShr = false)
    (hsyms_sub : ∀ σ, (symsInVal w).count σ ≤ if σ ∈ σs then 1 else 0)
    (hfresh : ∀ σ ∈ σs, Ω.SymFresh σ)
    (hnoLB : mutLoansInVal w = [] ∧ shrLoansInVal w = [] ∧ mutBorrowsInVal w = [] ∧ resBorrowsInVal w = []) :
    PartialStateWF krate Ω' := by
  refine PartialStateWF_replaceWithVal? hwf hread huniq hrep
    (fun aid idx heq => absurd rfl (hnonHole aid idx .hole heq))
    (fun _ _ => hw_sym.mono id (fun _ => rfl))
    (fun _ _ _ _ _ _ e _ _ => by cases e <;> exact hw_sym.mono (fun h => by cases h) id)
    (fun _ _ => Or.inr hw_notLS) (fun _ _ _ _ => Or.inr hw_notLS)
    (fun σ => by
      by_cases hm : σ ∈ σs
      · right; refine ⟨reorgWF_symFresh_not_containsValSym (hfresh σ hm), ?_⟩
        have := hsyms_sub σ; simp [hm] at this; exact this
      · left; have := hsyms_sub σ; simp [hm] at this; omega)
    (fun _ => by left; simp [hnoLB.1]) (fun _ => by left; simp [hnoLB.2.1]) (fun _ => by left; simp [hnoLB.2.2.1])
    (fun _ hc => by exfalso; rw [← mem_shrLoansInVal_iff, hnoLB.2.1] at hc; cases hc)
    (fun _ hc => by
      exfalso; rcases hc with hm | hb
      · rw [← mem_mutLoansInVal_iff, hnoLB.1] at hm; cases hm
      · rw [← mem_mutBorrowsInVal_iff, hnoLB.2.2.1] at hb; cases hb)
    (fun _ hc => by exfalso; rw [← mem_resBorrowsInVal_iff, hnoLB.2.2.2] at hc; cases hc)

theorem reorgWF_replaceWithVal?_nonTop_absInfo {Ω Ω₁ : SymState}
    {t : SymLoanTarget} {v_old w : SymVal}
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hrep : t.replaceWithVal? Ω w = some Ω₁) :
    (∀ aid, Ω.AbsIdFresh aid → Ω₁.AbsIdFresh aid) ∧
    (∀ σ A, A ∈ Ω₁.abs → ∃ A₀ ∈ Ω.abs, ∀ e ∈ A.entries,
      e.symId? = some σ → e.isActiveLoan = true → e ∈ A₀.entries) := by
  cases t with
  | symHole h =>
    have habs := SymHole.write?_abs_eq hrep
    exact ⟨fun _ hf hc => hf (by simpa [SymState.containsAbsId, habs] using hc),
           fun _ A hA => ⟨A, habs ▸ hA, fun _ he _ _ => he⟩⟩
  | absHole aid idx C =>
    obtain ⟨A₀, e₀, v_root, hfa, hA₀_mem, he₀, hv₀, hex⟩ := reorgWF_absHole_read?_mem_abs hread
    have hCh := hnonHole aid idx C rfl
    have ⟨e', he', hΩ₁⟩ : ∃ e', (match e₀, C.plug w with
          | .loanMut _ _, .loanMut ℓ' ty' => some (.loanMut ℓ' ty')
          | .borrowMut _ _, .borrowMut ℓ' val' => some (.borrowMut ℓ' val')
          | .loanShr _ _, .loanShr ℓ' snap' => some (.loanShr ℓ' snap')
          | .borrowShr _ _, .borrowShr ℓ' ty' => some (.borrowShr ℓ' ty')
          | _, _ => none) = some e' ∧ Ω.updateAbsEntries aid (A₀.entries.set idx e') = Ω₁ := by
      simp only [SymLoanTarget.replaceWithVal?, hfa, he₀, hv₀, hex, Option.isSome_some, ↓reduceIte] at hrep
      cases C with | hole => exact absurd rfl hCh | _ => simp only [Option.map_eq_some_iff] at hrep; exact hrep
    subst hΩ₁
    have he'_noSym : e'.symId? = none := by
      cases e₀ <;> cases hpw : C.plug w <;> simp only [hpw] at he' <;> try contradiction
      all_goals (injection he' with h; subst h; rfl)
    refine ⟨fun _ hf => SymState.absIdFresh_updateAbsEntries hf, fun σ A hA => ?_⟩
    have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
    have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx e') hfa (huniq aid rfl)
    rcases List.mem_cons.mp (hpΩ₁.subset hA) with rfl | hBrem
    · refine ⟨A₀, hA₀_mem, fun e he hsym hact => ?_⟩
      obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx e₀ e' he₀
      rw [hset_eq] at he; simp only [List.mem_append, List.mem_singleton] at he
      rcases he with (h1 | rfl) | h2
      · exact hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ h1)
      · rw [he'_noSym] at hsym; cases hsym
      · exact hA_eq ▸ List.mem_append_right _ h2
    · exact ⟨A, hpΩ.symm.subset (.tail _ hBrem), fun _ he _ _ => he⟩

theorem reorgWF_mapAbs_projOnly_counts {Ω : SymState} (step : AbsProjEntry → List AbsProjEntry)
    (hproj : ∀ e, ((e.kind = .projLoans ∨ e.kind = .symProj) ∧
      ∀ x ∈ step e, x.kind = .projLoans ∨ x.kind = .symProj) ∨ step e = [e]) :
    let Ω' := { Ω with abs := Ω.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap step } }
    (∀ (g : AbsProjEntry → List Nat) (a : Nat),
      (∀ x, (x.kind = .projLoans ∨ x.kind = .symProj) → g x = []) →
      ∀ A : RegionAbs, ((A.entries.flatMap step).flatMap g).count a = (A.entries.flatMap g).count a) ∧
    (∀ ℓ, Ω'.allMutLoans.count ℓ = Ω.allMutLoans.count ℓ) ∧
    (∀ ℓ, Ω'.allShrLoans.count ℓ = Ω.allShrLoans.count ℓ) ∧
    (∀ ℓ, Ω'.allMutBorrows.count ℓ = Ω.allMutBorrows.count ℓ) ∧
    (∀ σ, Ω'.allValSyms.count σ = Ω.allValSyms.count σ) := by
  have hpres : ∀ (g : AbsProjEntry → List Nat) (a : Nat),
      (∀ x, (x.kind = .projLoans ∨ x.kind = .symProj) → g x = []) →
      ∀ A : RegionAbs, ((A.entries.flatMap step).flatMap g).count a = (A.entries.flatMap g).count a := by
    intro g a hg A
    induction A.entries with
    | nil => simp
    | cons e es ih =>
      simp only [List.flatMap_cons, List.flatMap_append, List.count_append]
      rcases hproj e with ⟨he, hxs⟩ | heq
      · have h1 : ((step e).flatMap g).count a = 0 := List.count_eq_zero.mpr fun hm => by
          obtain ⟨x, hx, hxm⟩ := List.mem_flatMap.mp hm; rw [hg x (hxs x hx)] at hxm; cases hxm
        rw [h1, hg e he]; simp [ih]
      · rw [heq]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega
  have hflat : ∀ (g : AbsProjEntry → List Nat) (a : Nat),
      (∀ x, (x.kind = .projLoans ∨ x.kind = .symProj) → g x = []) →
      ((Ω.abs.map fun A => { A with entries := A.entries.flatMap step }).flatMap
        (fun A => A.entries.flatMap g)).count a =
      (Ω.abs.flatMap (fun A => A.entries.flatMap g)).count a := by
    intro g a hg
    induction Ω.abs with
    | nil => simp
    | cons B Bs ih => simp only [List.map_cons, List.flatMap_cons, List.count_append, hpres g a hg B, ih]
  refine ⟨hpres, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun σ => ?_⟩
  · rw [count_allMutLoans_eq, count_allMutLoans_eq]
    exact congrArg _ (hflat mutLoansInAbsEntry ℓ (fun x hx => by rcases hx with h | h <;> cases x <;> simp [AbsProjEntry.kind] at h <;> rfl))
  · rw [count_allShrLoans_eq, count_allShrLoans_eq]
    exact congrArg _ (hflat shrLoansInAbsEntry ℓ (fun x hx => by rcases hx with h | h <;> cases x <;> simp [AbsProjEntry.kind] at h <;> rfl))
  · rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
    exact congrArg _ (hflat mutBorrowsInAbsEntry ℓ (fun x hx => by rcases hx with h | h <;> cases x <;> simp [AbsProjEntry.kind] at h <;> rfl))
  · rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
    refine congrArg _ ?_
    dsimp only [SymState.absCountValSym]
    induction Ω.abs with
    | nil => simp
    | cons B Bs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have h1 := hpres valSymsInAbsEntry σ (fun x hx => by rcases hx with h | h <;> cases x <;> simp [AbsProjEntry.kind] at h <;> rfl) B
      dsimp only [valSymsInAbs]; omega

theorem reorgWF_mapAbs_projOnly_PartialStateWF {krate : Crate} {Ω : SymState}
    (hwf : PartialStateWF krate Ω) (step : AbsProjEntry → List AbsProjEntry)
    (hproj : ∀ e, ((e.kind = .projLoans ∨ e.kind = .symProj) ∧
      ∀ x ∈ step e, x.kind = .projLoans ∨ x.kind = .symProj) ∨ step e = [e])
    (hWF : ∀ A ∈ Ω.abs, ∀ x ∈ A.entries.flatMap step, AbsEntryWF krate x) :
    PartialStateWF krate { Ω with abs := Ω.abs.map fun A => { A with entries := A.entries.flatMap step } } := by
  have hpres := (reorgWF_mapAbs_projOnly_counts (Ω := Ω) step hproj).1
  refine reorgWF_mapAbs_PartialStateWF hwf (fun A => A.entries.flatMap step) hWF ?_ ?_ ?_ ?_
  · exact fun A _ ℓ => hpres mutLoansInAbsEntry ℓ (fun x hx => by rcases hx with h | h <;> cases x <;> simp [AbsProjEntry.kind] at h <;> rfl) A
  · exact fun A _ ℓ => hpres shrLoansInAbsEntry ℓ (fun x hx => by rcases hx with h | h <;> cases x <;> simp [AbsProjEntry.kind] at h <;> rfl) A
  · exact fun A _ ℓ => hpres mutBorrowsInAbsEntry ℓ (fun x hx => by rcases hx with h | h <;> cases x <;> simp [AbsProjEntry.kind] at h <;> rfl) A
  · exact fun A _ σ => hpres valSymsInAbsEntry σ (fun x hx => by rcases hx with h | h <;> cases x <;> simp [AbsProjEntry.kind] at h <;> rfl) A

theorem PartialStateWF.expandSymTuple {krate : Crate} {Ω Ω' : SymState}
    {t : SymLoanTarget} {σ : SymId} {elemTys : List SymTy} {σs : List SymId}
    (hwf : PartialStateWF krate Ω)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlook : t.read? Ω = some (.sym σ (.tuple elemTys)))
    (hlen : σs.length = elemTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (hupd : t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)) = some Ω') :
    PartialStateWF krate Ω' := by
  have hwWF : ValWF krate false (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)) false := by
    rw [ValWF.tuple_iff]; intro v hv
    obtain ⟨⟨σ', ty⟩, _, rfl⟩ := List.mem_map.mp hv; exact ValWF.sym σ' ty
  have hsy := reorgWF_symsInVal_zip_mkSym σs elemTys SymVal.sym (fun _ _ => by simp [symsInVal, collectInVal])
  have hlb := reorgWF_zip_hasNoLoansOrBorrows σs elemTys SymVal.sym
    (fun _ _ => ⟨by simp [mutLoansInVal, collectInVal], by simp [shrLoansInVal, collectInVal]⟩)
    (fun _ _ => ⟨by simp [mutBorrowsInVal, collectInVal], by simp [shrBorrowsInVal, collectInVal], by simp [resBorrowsInVal, collectInVal]⟩)
  refine reorgWF_replaceWithVal?_freshSymList σs hwf hlook huniq hnonHole hupd hwWF rfl (fun σ' => ?_) hfresh ?_
  · rw [symsInVal, collectInVal_tuple, hsy, hlen, Nat.min_self, ← hlen, List.take_length]
    by_cases hm : σ' ∈ σs
    · simp only [hm, ↓reduceIte]; exact (nodup_iff_count_le_one σs).mp hnodup σ'
    · simp [hm, List.count_eq_zero.mpr hm]
  · simp [mutLoansInVal, shrLoansInVal, mutBorrowsInVal, resBorrowsInVal,
      collectInVal_tuple, hlb.1, hlb.2.1, hlb.2.2.1, hlb.2.2.2.2]

theorem PartialStateWF.expandSymBTuple {krate : Crate} {Ω Ω₁ : SymState}
    {t : SymLoanTarget} {σ : SymId} {elemTys : List SymTy} {σs : List SymId}
    (hwf : PartialStateWF krate Ω)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlook : t.read? Ω = some (.symB σ (.tuple elemTys)))
    (hlen : σs.length = elemTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (hupd : t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) = some Ω₁) :
    PartialStateWF krate { Ω₁ with abs := Ω₁.abs.map fun A =>
      { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } } := by
  have hwWF : ValWF krate false (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) false := by
    rw [ValWF.tuple_iff]; intro v hv
    obtain ⟨⟨σ', ty⟩, _, rfl⟩ := List.mem_map.mp hv; exact ValWF.mkSym σ' ty
  have hsy := reorgWF_symsInVal_zip_mkSym σs elemTys SymVal.mkSym (fun σ' ty => by
    dsimp only [SymVal.mkSym]; split <;> simp [symsInVal, collectInVal])
  have hlb := reorgWF_zip_hasNoLoansOrBorrows σs elemTys SymVal.mkSym
    (fun _ ty => by dsimp only [SymVal.mkSym]; split <;> exact ⟨by simp [mutLoansInVal, collectInVal], by simp [shrLoansInVal, collectInVal]⟩)
    (fun _ ty => by dsimp only [SymVal.mkSym]; split <;> exact ⟨by simp [mutBorrowsInVal, collectInVal], by simp [shrBorrowsInVal, collectInVal], by simp [resBorrowsInVal, collectInVal]⟩)
  have hwf₁ : PartialStateWF krate Ω₁ := by
    refine reorgWF_replaceWithVal?_freshSymList σs hwf hlook huniq hnonHole hupd hwWF rfl (fun σ' => ?_) hfresh ?_
    · rw [symsInVal, collectInVal_tuple, hsy, hlen, Nat.min_self, ← hlen, List.take_length]
      by_cases hm : σ' ∈ σs
      · simp only [hm, ↓reduceIte]; exact (nodup_iff_count_le_one σs).mp hnodup σ'
      · simp [hm, List.count_eq_zero.mpr hm]
    · simp [mutLoansInVal, shrLoansInVal, mutBorrowsInVal, resBorrowsInVal,
        collectInVal_tuple, hlb.1, hlb.2.1, hlb.2.2.1, hlb.2.2.2.2]
  refine reorgWF_mapAbs_projOnly_PartialStateWF hwf₁ _ ?_ ?_
  · intro e
    cases e with
    | projLoans σ' ty' R =>
      cases ty' with
      | tuple ts' =>
        left; refine ⟨Or.inl rfl, fun x hx => ?_⟩
        dsimp only at hx; split at hx
        · obtain ⟨⟨σᵢ, tᵢ⟩, _, hres⟩ := List.mem_filterMap.mp hx
          split at hres <;> try contradiction
          injection hres with heq; subst heq; exact Or.inl rfl
        · simp only [List.mem_singleton] at hx; subst hx; exact Or.inl rfl
      | _ => exact Or.inr rfl
    | _ => exact Or.inr rfl
  · intro A hA x hx
    obtain ⟨e₀, he₀, hmem⟩ := List.mem_flatMap.mp hx
    have he₀WF := (hwf₁.absWF A hA).entriesWF e₀ he₀
    cases e₀ with
    | projLoans σ' ty' R =>
      cases ty' with
      | tuple ts' =>
        dsimp only at hmem; split at hmem
        · obtain ⟨⟨σᵢ, tᵢ⟩, _, hres⟩ := List.mem_filterMap.mp hmem
          split at hres <;> try contradiction
          injection hres with heq; subst heq
          exact ((Bool.and_eq_true _ _).mp ‹_›).1
        · simp only [List.mem_singleton] at hmem; subst hmem; exact he₀WF
      | _ => simp only [List.mem_singleton] at hmem; subst hmem; exact he₀WF
    | _ => simp only [List.mem_singleton] at hmem; subst hmem; exact he₀WF

theorem PartialStateWF.expandSymBTuple_guarded {krate : Crate} {Ω Ω₁ : SymState}
    {t : SymLoanTarget} {σ : SymId} {elemTys : List SymTy} {σs : List SymId}
    (hwf : PartialStateWF krate Ω)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlook : t.read? Ω = some (.symB σ (.tuple elemTys)))
    (hlen : σs.length = elemTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (hupd : t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) = some Ω₁)
    (_hguard : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      ∀ tᵢ ∈ elemTys, tᵢ.containsAnyRegion e.regions = true → tᵢ.hasBorrows = true) :
    PartialStateWF krate { Ω₁ with abs := Ω₁.abs.map fun A =>
      { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } } :=
  hwf.expandSymBTuple huniq hnonHole hlook hlen hnodup hfresh hupd

theorem PartialStateWF.expandSymStruct_guarded {krate : Crate}
    {Ω Ω' : SymState} {t : SymLoanTarget} {σ : SymId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
    {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
    {σs : List SymId}
    (hwf : PartialStateWF krate Ω)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlook : t.read? Ω = some (.sym σ (.adt id rs ts cs trs)))
    (hlen : σs.length = fieldTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (hvarOk : ∀ vid disc, var? = some (vid, disc) → variantShapeOk krate id vid disc fieldTys.length = true)
    (hupd : t.replaceWithVal? Ω
      (let fs := (σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty
       match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs) = some Ω') :
    PartialStateWF krate Ω' := by
  have hfs_wf : ∀ v ∈ (σs.zip fieldTys).map fun (σ', ty) => SymVal.sym σ' ty, ValWF krate false v false := by
    intro v hv; obtain ⟨⟨σ', ty⟩, _, rfl⟩ := List.mem_map.mp hv; exact ValWF.sym σ' ty
  have hsy := reorgWF_symsInVal_zip_mkSym σs fieldTys SymVal.sym (fun _ _ => by simp [symsInVal, collectInVal])
  have hlb := reorgWF_zip_hasNoLoansOrBorrows σs fieldTys SymVal.sym
    (fun _ _ => ⟨by simp [mutLoansInVal, collectInVal], by simp [shrLoansInVal, collectInVal]⟩)
    (fun _ _ => ⟨by simp [mutBorrowsInVal, collectInVal], by simp [shrBorrowsInVal, collectInVal], by simp [resBorrowsInVal, collectInVal]⟩)
  revert hvarOk hupd
  cases hvar : var? with
  | none =>
    intro _ hupd
    refine reorgWF_replaceWithVal?_freshSymList σs hwf hlook huniq hnonHole hupd
      ((ValWF.tuple_iff _).mpr hfs_wf) rfl (fun σ' => ?_) hfresh ?_
    · dsimp only; rw [symsInVal, collectInVal_tuple, hsy, hlen, Nat.min_self, ← hlen, List.take_length]
      by_cases hm : σ' ∈ σs
      · simp only [hm, ↓reduceIte]; exact (nodup_iff_count_le_one σs).mp hnodup σ'
      · simp [hm, List.count_eq_zero.mpr hm]
    · simp [mutLoansInVal, shrLoansInVal, mutBorrowsInVal, resBorrowsInVal,
        collectInVal_tuple, hlb.1, hlb.2.1, hlb.2.2.1, hlb.2.2.2.2]
  | some p =>
    intro hvarOk hupd
    rcases p with ⟨vid, disc⟩
    have hwWF : ValWF krate false (.variant id vid disc ((σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty)) false := by
      rw [ValWF.variant_iff]; refine ⟨?_, hfs_wf⟩
      simpa [List.length_map, List.length_zip, hlen] using hvarOk vid disc rfl
    refine reorgWF_replaceWithVal?_freshSymList σs hwf hlook huniq hnonHole hupd hwWF rfl (fun σ' => ?_) hfresh ?_
    · dsimp only; rw [symsInVal, collectInVal_variant, hsy, hlen, Nat.min_self, ← hlen, List.take_length]
      by_cases hm : σ' ∈ σs
      · simp only [hm, ↓reduceIte]; exact (nodup_iff_count_le_one σs).mp hnodup σ'
      · simp [hm, List.count_eq_zero.mpr hm]
    · simp [mutLoansInVal, shrLoansInVal, mutBorrowsInVal, resBorrowsInVal,
        collectInVal_variant, hlb.1, hlb.2.1, hlb.2.2.1, hlb.2.2.2.2]

theorem PartialStateWF.expandSymBStruct {krate : Crate}
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ : SymId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
    {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
    {σs : List SymId}
    (hwf : PartialStateWF krate Ω)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlook : t.read? Ω = some (.symB σ (.adt id rs ts cs trs)))
    (hlen : σs.length = fieldTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (hvarOk : ∀ vid disc, var? = some (vid, disc) → variantShapeOk krate id vid disc fieldTys.length = true)
    (hupd : t.replaceWithVal? Ω
      (let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
       match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs) = some Ω₁) :
    PartialStateWF krate { Ω₁ with abs := Ω₁.abs.map fun A =>
      { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } } := by
  have hfs_wf : ∀ v ∈ (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty, ValWF krate false v false := by
    intro v hv; obtain ⟨⟨σ', ty⟩, _, rfl⟩ := List.mem_map.mp hv; exact ValWF.mkSym σ' ty
  have hsy := reorgWF_symsInVal_zip_mkSym σs fieldTys SymVal.mkSym (fun σ' ty => by
    dsimp only [SymVal.mkSym]; split <;> simp [symsInVal, collectInVal])
  have hlb := reorgWF_zip_hasNoLoansOrBorrows σs fieldTys SymVal.mkSym
    (fun _ ty => by dsimp only [SymVal.mkSym]; split <;> exact ⟨by simp [mutLoansInVal, collectInVal], by simp [shrLoansInVal, collectInVal]⟩)
    (fun _ ty => by dsimp only [SymVal.mkSym]; split <;> exact ⟨by simp [mutBorrowsInVal, collectInVal], by simp [shrBorrowsInVal, collectInVal], by simp [resBorrowsInVal, collectInVal]⟩)
  have hwf₁ : PartialStateWF krate Ω₁ := by
    revert hvarOk hupd
    cases hvar : var? with
    | none =>
      intro _ hupd
      refine reorgWF_replaceWithVal?_freshSymList σs hwf hlook huniq hnonHole hupd
        ((ValWF.tuple_iff _).mpr hfs_wf) rfl (fun σ' => ?_) hfresh ?_
      · dsimp only; rw [symsInVal, collectInVal_tuple, hsy, hlen, Nat.min_self, ← hlen, List.take_length]
        by_cases hm : σ' ∈ σs
        · simp only [hm, ↓reduceIte]; exact (nodup_iff_count_le_one σs).mp hnodup σ'
        · simp [hm, List.count_eq_zero.mpr hm]
      · simp [mutLoansInVal, shrLoansInVal, mutBorrowsInVal, resBorrowsInVal,
          collectInVal_tuple, hlb.1, hlb.2.1, hlb.2.2.1, hlb.2.2.2.2]
    | some p =>
      intro hvarOk hupd
      rcases p with ⟨vid, disc⟩
      have hwWF : ValWF krate false (.variant id vid disc ((σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) false := by
        rw [ValWF.variant_iff]; refine ⟨?_, hfs_wf⟩
        simpa [List.length_map, List.length_zip, hlen] using hvarOk vid disc rfl
      refine reorgWF_replaceWithVal?_freshSymList σs hwf hlook huniq hnonHole hupd hwWF rfl (fun σ' => ?_) hfresh ?_
      · dsimp only; rw [symsInVal, collectInVal_variant, hsy, hlen, Nat.min_self, ← hlen, List.take_length]
        by_cases hm : σ' ∈ σs
        · simp only [hm, ↓reduceIte]; exact (nodup_iff_count_le_one σs).mp hnodup σ'
        · simp [hm, List.count_eq_zero.mpr hm]
      · simp [mutLoansInVal, shrLoansInVal, mutBorrowsInVal, resBorrowsInVal,
          collectInVal_variant, hlb.1, hlb.2.1, hlb.2.2.1, hlb.2.2.2.2]
  refine reorgWF_mapAbs_projOnly_PartialStateWF hwf₁ _ ?_ ?_
  · intro e
    cases e with
    | projLoans σ' ty' R =>
      cases ty' with
      | adt id' rs' ts' cs' trs' =>
        left; refine ⟨Or.inl rfl, fun x hx => ?_⟩
        dsimp only at hx; split at hx
        · obtain ⟨⟨σᵢ, tᵢ⟩, _, hres⟩ := List.mem_filterMap.mp hx
          split at hres <;> try contradiction
          injection hres with heq; subst heq; exact Or.inl rfl
        · simp only [List.mem_singleton] at hx; subst hx; exact Or.inl rfl
      | _ => exact Or.inr rfl
    | _ => exact Or.inr rfl
  · intro A hA x hx
    obtain ⟨e₀, he₀, hmem⟩ := List.mem_flatMap.mp hx
    have he₀WF := (hwf₁.absWF A hA).entriesWF e₀ he₀
    cases e₀ with
    | projLoans σ' ty' R =>
      cases ty' with
      | adt id' rs' ts' cs' trs' =>
        dsimp only at hmem; split at hmem
        · obtain ⟨⟨σᵢ, tᵢ⟩, _, hres⟩ := List.mem_filterMap.mp hmem
          split at hres <;> try contradiction
          injection hres with heq; subst heq
          exact ((Bool.and_eq_true _ _).mp ‹_›).1
        · simp only [List.mem_singleton] at hmem; subst hmem; exact he₀WF
      | _ => simp only [List.mem_singleton] at hmem; subst hmem; exact he₀WF
    | _ => simp only [List.mem_singleton] at hmem; subst hmem; exact he₀WF

theorem PartialStateWF.expandSymBStruct_guarded {krate : Crate}
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ : SymId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
    {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
    {σs : List SymId}
    (hwf : PartialStateWF krate Ω)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlook : t.read? Ω = some (.symB σ (.adt id rs ts cs trs)))
    (hlen : σs.length = fieldTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (hvarOk : ∀ vid disc, var? = some (vid, disc) → variantShapeOk krate id vid disc fieldTys.length = true)
    (hupd : t.replaceWithVal? Ω
      (let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
       match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs) = some Ω₁)
    (_hguard : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      ∀ tᵢ ∈ fieldTys, tᵢ.containsAnyRegion e.regions = true → tᵢ.hasBorrows = true) :
    PartialStateWF krate { Ω₁ with abs := Ω₁.abs.map fun A =>
      { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } } :=
  hwf.expandSymBStruct huniq hnonHole hlook hlen hnodup hfresh hvarOk hupd

theorem PartialStateWF.expandSymBox {krate : Crate} {Ω Ω' : SymState}
    {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy}
    (hwf : PartialStateWF krate Ω)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlook : t.read? Ω = some (.sym σ (.box innerTy)))
    (hfresh : Ω.SymFresh σ')
    (hupd : t.replaceWithVal? Ω (.box (.sym σ' innerTy)) = some Ω') :
    PartialStateWF krate Ω' := by
  refine reorgWF_replaceWithVal?_freshSymList [σ'] hwf hlook huniq hnonHole hupd
    (ValWF.box_iff _ |>.mpr (ValWF.sym σ' innerTy)) rfl
    (fun s => by
      simp only [symsInVal, collectInVal.eq_def, List.count_cons, List.count_nil,
        List.mem_singleton]
      by_cases h : s = σ' <;> simp [h, Ne.symm])
    (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; exact hfresh)
    ⟨by simp [mutLoansInVal, collectInVal_box, collectInVal],
     by simp [shrLoansInVal, collectInVal_box, collectInVal],
     by simp [mutBorrowsInVal, collectInVal_box, collectInVal],
     by simp [resBorrowsInVal, collectInVal_box, collectInVal]⟩

theorem PartialStateWF.expandSymBBox {krate : Crate} {Ω Ω₁ : SymState}
    {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy}
    (hwf : PartialStateWF krate Ω)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlook : t.read? Ω = some (.symB σ (.box innerTy)))
    (hfresh : Ω.SymFresh σ')
    (hupd : t.replaceWithVal? Ω (.box (SymVal.mkSym σ' innerTy)) = some Ω₁) :
    PartialStateWF krate { Ω₁ with abs := Ω₁.abs.map fun A =>
      { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } } := by
  have hbor : innerTy.hasBorrows = true := by
    have hv := PartialStateWF_read?_loanTarget hwf hlook
    simpa [ValWF.symB_iff, SymTy.hasBorrows] using hv
  have hwf₁ : PartialStateWF krate Ω₁ := by
    refine reorgWF_replaceWithVal?_freshSymList [σ'] hwf hlook huniq hnonHole hupd
      (ValWF.box_iff _ |>.mpr (ValWF.mkSym σ' innerTy)) rfl
      (fun s => by
        simp only [symsInVal, SymVal.mkSym, hbor, ↓reduceIte, collectInVal.eq_def,
          List.count_cons, List.count_nil, List.mem_singleton]
        by_cases h : s = σ' <;> simp [h, Ne.symm])
      (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; exact hfresh)
      (by simp [SymVal.mkSym, hbor, mutLoansInVal, shrLoansInVal, mutBorrowsInVal, resBorrowsInVal,
        collectInVal_box, collectInVal])
  refine reorgWF_mapAbs_projOnly_PartialStateWF hwf₁ _ ?_ ?_
  · intro e
    cases e with
    | projLoans σ₀ ty₀ R =>
      cases ty₀ with
      | box bt =>
        left; refine ⟨Or.inl rfl, fun x hx => ?_⟩
        dsimp only at hx; split at hx
        · split at hx
          · simp only [List.mem_singleton] at hx; subst hx; exact Or.inl rfl
          · cases hx
        · simp only [List.mem_singleton] at hx; subst hx; exact Or.inl rfl
      | _ => exact Or.inr rfl
    | _ => exact Or.inr rfl
  · intro A hA x hx
    obtain ⟨e₀, he₀, hmem⟩ := List.mem_flatMap.mp hx
    have he₀WF := (hwf₁.absWF A hA).entriesWF e₀ he₀
    cases e₀ with
    | projLoans σ₀ ty₀ R =>
      cases ty₀ with
      | box bt =>
        dsimp only at hmem; split at hmem
        · split at hmem
          · simp only [List.mem_singleton] at hmem; subst hmem; exact hbor
          · cases hmem
        · simp only [List.mem_singleton] at hmem; subst hmem; exact he₀WF
      | _ => simp only [List.mem_singleton] at hmem; subst hmem; exact he₀WF
    | _ => simp only [List.mem_singleton] at hmem; subst hmem; exact he₀WF

theorem reorgWF_pushAbs_loanDisj_PartialStateWF {krate : Crate} {Ω : SymState}
    (hwf : PartialStateWF krate Ω) {A : RegionAbs}
    (hAWF : AbsWF krate A) (hfreshAbs : Ω.AbsIdFresh A.id)
    (htarg : ∀ p ∈ A.parents, ∃ B ∈ Ω.abs, B.id = p) (hirr : A.id ∉ A.parents)
    (hsyms : ∀ σ ∈ valSymsInAbs A, ¬ Ω.containsValSym σ) (hsymNodup : (valSymsInAbs A).Nodup)
    (hloanMut : ∀ ℓ ∈ mutLoansInAbs A, ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsLoanShr ℓ)
    (hloanShr : ∀ ℓ ∈ shrLoansInAbs A, ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsBorrowMut ℓ)
    (hloanMutNodup : (mutLoansInAbs A).Nodup) (hloanShrNodup : (shrLoansInAbs A).Nodup)
    (hloanDisj : ∀ ℓ ∈ mutLoansInAbs A, ℓ ∉ shrLoansInAbs A)
    (hborMutNodup : (mutBorrowsInAbs A).Nodup)
    (hborMut : ∀ ℓ ∈ mutBorrowsInAbs A, ¬ Ω.containsBorrowMut ℓ ∧ ¬ Ω.containsLoanShr ℓ)
    (hmix : ∀ ℓ ∈ shrLoansInAbs A, ℓ ∉ mutBorrowsInAbs A) :
    PartialStateWF krate (Ω.pushAbs A) := by
  have hnoMix' : (Ω.pushAbs A).NoMixedLoans := by
    refine reorgWF_noMixedLoans_of_sub (Ps := fun ℓ => ℓ ∈ shrLoansInAbs A)
      (Pm := fun ℓ => ℓ ∈ mutLoansInAbs A) (Pb := fun ℓ => ℓ ∈ mutBorrowsInAbs A) hwf.noMixedLoans
      (fun ℓ => ⟨?_, ?_, ?_⟩) ?_ ?_ (fun ℓ hb => (hborMut ℓ hb).2)
    · rintro (h1 | h2 | h3 | ⟨B, hB, hBc⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (Or.inl h2))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h3)))
      · exact (List.mem_append.mp hB).elim (fun hB₀ => Or.inl (Or.inr (Or.inr (Or.inr ⟨B, hB₀, hBc⟩))))
          (fun hB₁ => Or.inr ((mem_shrLoansInAbs_iff ℓ A).mpr (List.mem_singleton.mp hB₁ ▸ hBc)))
    · rintro (h1 | h2 | ⟨B, hB, hBc⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (Or.inl h2))
      · exact (List.mem_append.mp hB).elim (fun hB₀ => Or.inl (Or.inr (Or.inr ⟨B, hB₀, hBc⟩)))
          (fun hB₁ => Or.inr ((mem_mutLoansInAbs_iff ℓ A).mpr (List.mem_singleton.mp hB₁ ▸ hBc)))
    · rintro (h1 | h2 | ⟨B, hB, hBc⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (Or.inl h2))
      · exact (List.mem_append.mp hB).elim (fun hB₀ => Or.inl (Or.inr (Or.inr ⟨B, hB₀, hBc⟩)))
          (fun hB₁ => Or.inr ((mem_mutBorrowsInAbs_iff ℓ A).mpr (List.mem_singleton.mp hB₁ ▸ hBc)))
    · intro ℓ hs
      obtain ⟨hnm, _, hnb⟩ := hloanShr ℓ hs
      exact ⟨fun hm => hloanDisj ℓ hm hs, hmix ℓ hs, hnm, hnb⟩
    · exact fun ℓ hm => (hloanMut ℓ hm).2
  refine
    { localsWF := hwf.localsWF
      anonsWF := hwf.anonsWF
      absWF := fun B hB => (List.mem_append.mp hB).elim (hwf.absWF B) (fun hm => by rw [List.mem_singleton.mp hm]; exact hAWF)
      allUniqueAbs := hwf.allUniqueAbs.pushAbs hfreshAbs
      parentsWF := hwf.parentsWF.pushAbs hfreshAbs htarg hirr hAWF.parentsNodup
      noMixedLoans := hnoMix'
      staticLoansWF := reorgWF_staticLoansWF_of_sub hwf.staticLoansWF hnoMix' (fun _ => rfl) (fun _ hr => Or.inl hr) (fun _ _ _ h => h)
      uniqueSym := reorgWF_uniqueSym_of_delta hwf.uniqueSym fun σ => by
        rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
        have habs : (Ω.pushAbs A).absCountValSym σ = Ω.absCountValSym σ + (valSymsInAbs A).count σ := by
          simp [SymState.absCountValSym, SymState.pushAbs]
        rw [habs]
        by_cases hm : σ ∈ valSymsInAbs A
        · right; refine ⟨hsyms σ hm, ?_⟩
          have hz : Ω.allValSyms.count σ = 0 := List.count_eq_zero.mpr (mt (Ω.mem_allValSyms_iff_containsValSym σ).mp (hsyms σ hm))
          rw [SymState.count_allValSyms_eq] at hz; have hc1 := (nodup_iff_count_le_one _).mp hsymNodup σ; simp only [SymState.pushAbs] at *; omega
        · left; have hc0 := List.count_eq_zero.mpr hm; simp only [SymState.pushAbs] at *; omega
      uniqueLoanDefs := by
        rw [SymState.UniqueLoanDefs, nodup_iff_count_le_one]; intro ℓ
        have hΩ := (nodup_iff_count_le_one Ω.allLoanDefs).mp hwf.uniqueLoanDefs ℓ
        rw [SymState.count_allLoanDefs_eq] at hΩ ⊢
        have hloc : (Ω.pushAbs A).locals = Ω.locals := rfl
        have han : (Ω.pushAbs A).anons = Ω.anons := rfl
        have hst : (Ω.pushAbs A).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
        rw [hloc, han, hst]
        simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.count_append]
        by_cases hm : ℓ ∈ mutLoansInAbs A
        · have hnotS : ℓ ∉ shrLoansInAbs A := hloanDisj ℓ hm
          have hzM : Ω.allMutLoans.count ℓ = 0 := List.count_eq_zero.mpr (mt (mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (hloanMut ℓ hm).1)
          have hzS : Ω.allShrLoans.count ℓ = 0 := List.count_eq_zero.mpr (mt (mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (hloanMut ℓ hm).2)
          have hst0 : (Ω.getStaticLoan? ℓ).isSome = false := by
            cases hg : Ω.getStaticLoan? ℓ with
            | none => rfl
            | some ty => exact absurd (Or.inr (Or.inr (Or.inl (by change (Ω.getStaticLoan? ℓ).isSome = true; rw [hg]; rfl)))) (hloanMut ℓ hm).2
          have hc1 := (nodup_iff_count_le_one _).mp hloanMutNodup ℓ
          have hc0 := List.count_eq_zero.mpr hnotS
          rw [count_allMutLoans_eq] at hzM; rw [count_allShrLoans_eq] at hzS; simp [hst0] at *; omega
        · have hcm0 := List.count_eq_zero.mpr hm
          by_cases hs : ℓ ∈ shrLoansInAbs A
          · have hzM : Ω.allMutLoans.count ℓ = 0 := List.count_eq_zero.mpr (mt (mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (hloanShr ℓ hs).1)
            have hzS : Ω.allShrLoans.count ℓ = 0 := List.count_eq_zero.mpr (mt (mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (hloanShr ℓ hs).2.1)
            have hst0 : (Ω.getStaticLoan? ℓ).isSome = false := by
              cases hg : Ω.getStaticLoan? ℓ with
              | none => rfl
              | some ty => exact absurd (Or.inr (Or.inr (Or.inl (by change (Ω.getStaticLoan? ℓ).isSome = true; rw [hg]; rfl)))) (hloanShr ℓ hs).2.1
            have hc1 := (nodup_iff_count_le_one _).mp hloanShrNodup ℓ
            rw [count_allMutLoans_eq] at hzM; rw [count_allShrLoans_eq] at hzS; simp [hst0] at *; omega
          · have hcs0 := List.count_eq_zero.mpr hs; omega
      uniqueBorrowMut := reorgWF_uniqueBorrowMut_of_delta hwf.uniqueBorrowMut fun ℓ => by
        rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
        have habs : ((Ω.pushAbs A).abs.flatMap mutBorrowsInAbs).count ℓ = (Ω.abs.flatMap mutBorrowsInAbs).count ℓ + (mutBorrowsInAbs A).count ℓ := by
          simp [SymState.pushAbs, List.flatMap_append, List.count_append]
        rw [habs]
        by_cases hm : ℓ ∈ mutBorrowsInAbs A
        · right; refine ⟨(hborMut ℓ hm).1, ?_⟩
          have hz : Ω.allMutBorrows.count ℓ = 0 := List.count_eq_zero.mpr (mt (mem_allMutBorrows_iff_containsBorrowMut Ω ℓ).mp (hborMut ℓ hm).1)
          rw [SymState.count_allMutBorrows_eq] at hz; have hc1 := (nodup_iff_count_le_one _).mp hborMutNodup ℓ; simp only [SymState.pushAbs] at *; omega
        · left; have hc0 := List.count_eq_zero.mpr hm; simp only [SymState.pushAbs] at *; omega }

theorem reorgWF_replaceWithVal?_counts_le {Ω Ω' : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    (hread : t.read? Ω = some v_old)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hrep : t.replaceWithVal? Ω w = some Ω')
    (hML : ∀ ℓ, (mutLoansInVal w).count ℓ ≤ (mutLoansInVal v_old).count ℓ)
    (hSL : ∀ ℓ, (shrLoansInVal w).count ℓ ≤ (shrLoansInVal v_old).count ℓ) :
    (∀ ℓ, Ω'.allMutLoans.count ℓ ≤ Ω.allMutLoans.count ℓ) ∧
    (∀ ℓ, Ω'.allShrLoans.count ℓ ≤ Ω.allShrLoans.count ℓ) ∧
    ((∀ ℓ, (mutBorrowsInVal w).count ℓ ≤ (mutBorrowsInVal v_old).count ℓ) →
      ∀ ℓ, Ω'.allMutBorrows.count ℓ ≤ Ω.allMutBorrows.count ℓ) := by
  cases t with
  | symHole h =>
    have habs := SymHole.write?_abs_eq hrep; have hstat := SymHole.write?_staticLoans_eq hrep
    refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun hMB ℓ => ?_⟩
    · have hb := cntWrite?_hole_count_bal hread hrep LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
        (fun C v => by have h1 := count_mutLoansInVal_plug C v ℓ; have h2 := count_mutLoansInVal_plug C v_old ℓ; omega)
      rw [count_allMutLoans_eq, count_allMutLoans_eq, habs]; have := hML ℓ; omega
    · have hb := cntWrite?_hole_count_bal hread hrep LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
        (fun C v => by have h1 := count_shrLoansInVal_plug C v ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ; omega)
      rw [count_allShrLoans_eq, count_allShrLoans_eq, habs, hstat]; have := hSL ℓ; omega
    · have hb := cntWrite?_hole_count_bal hread hrep LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl)
        (fun C v => by have h1 := count_mutBorrowsInVal_plug C v ℓ; have h2 := count_mutBorrowsInVal_plug C v_old ℓ; omega)
      rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, habs]; have := hMB ℓ; omega
  | absHole aid idx C =>
    obtain ⟨A, e, v_root, hfa, _, he, hv, hex⟩ := reorgWF_absHole_read?_mem_abs hread
    have hu := huniq aid rfl
    rw [SymValCtx.extract?_eq_some_iff] at hex
    simp only [SymLoanTarget.replaceWithVal?, hfa, he, hv, SymValCtx.extract?_eq_some_iff.mpr hex,
      Option.isSome_some, ↓reduceIte] at hrep
    have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hfa hu
    obtain ⟨hA_eq, _⟩ := reorgWF_list_set_eq_take_drop A.entries idx e e he
    obtain ⟨e1, e2, e3, _⟩ := reorgWF_absEntry_loanVal?_valSyms hv
    have step_slice : ∀ (es' : List AbsProjEntry),
        Ω' = Ω.updateAbsEntries aid (A.entries.take idx ++ es' ++ A.entries.drop (idx + 1)) →
        (∀ ℓ, (es'.flatMap mutLoansInAbsEntry).count ℓ ≤ (mutLoansInAbsEntry e).count ℓ) →
        (∀ ℓ, (es'.flatMap shrLoansInAbsEntry).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ) →
        (∀ ℓ, Ω'.allMutLoans.count ℓ ≤ Ω.allMutLoans.count ℓ) ∧
        (∀ ℓ, Ω'.allShrLoans.count ℓ ≤ Ω.allShrLoans.count ℓ) ∧
        ((∀ ℓ, (es'.flatMap mutBorrowsInAbsEntry).count ℓ ≤ (mutBorrowsInAbsEntry e).count ℓ) →
          ∀ ℓ, Ω'.allMutBorrows.count ℓ ≤ Ω.allMutBorrows.count ℓ) := by
      intro es' rfl c1 c2
      have hpermΩ' := cntPerm_updateAbsEntries_of_findAbs? (A.entries.take idx ++ es' ++ A.entries.drop (idx + 1)) hfa hu
      have hsplit : ∀ (g : AbsProjEntry → List Nat) (a : Nat),
          (A.entries.flatMap g).count a + (es'.flatMap g).count a =
          ((A.entries.take idx ++ es' ++ A.entries.drop (idx + 1)).flatMap g).count a + (g e).count a := by
        intro g a; conv => lhs; rw [hA_eq]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]; omega
      refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun c3 ℓ => ?_⟩
      · rw [count_allMutLoans_eq, count_allMutLoans_eq]
        have hp1 := (cntPerm_flatMap hpermΩ mutLoansInAbs).count_eq ℓ
        have hp2 := (cntPerm_flatMap hpermΩ' mutLoansInAbs).count_eq ℓ
        simp only [List.flatMap_cons, List.count_append, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hp1 hp2 ⊢
        dsimp only [mutLoansInAbs] at hp1 hp2
        have hs := hsplit mutLoansInAbsEntry ℓ; have hc := c1 ℓ; omega
      · rw [count_allShrLoans_eq, count_allShrLoans_eq]
        have hp1 := (cntPerm_flatMap hpermΩ shrLoansInAbs).count_eq ℓ
        have hp2 := (cntPerm_flatMap hpermΩ' shrLoansInAbs).count_eq ℓ
        simp only [List.flatMap_cons, List.count_append, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, cntUpdateAbsEntries_staticLoans] at hp1 hp2 ⊢
        dsimp only [shrLoansInAbs] at hp1 hp2
        have hs := hsplit shrLoansInAbsEntry ℓ; have hc := c2 ℓ; omega
      · rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
        have hp1 := (cntPerm_flatMap hpermΩ mutBorrowsInAbs).count_eq ℓ
        have hp2 := (cntPerm_flatMap hpermΩ' mutBorrowsInAbs).count_eq ℓ
        simp only [List.flatMap_cons, List.count_append, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hp1 hp2 ⊢
        dsimp only [mutBorrowsInAbs] at hp1 hp2
        have hs := hsplit mutBorrowsInAbsEntry ℓ; have hc := c3 ℓ; omega
    by_cases hCh : C = .hole
    · subst hCh; simp only [SymValCtx.plug] at hex; subst hex
      simp only [Option.map_eq_some_iff] at hrep
      rcases hrep with ⟨es, hes, rfl⟩
      obtain ⟨c1, c2, c3, _, _, _, _⟩ := valToAbsEntries?_counts w es hes
      obtain ⟨s1, s2, s3⟩ := step_slice es rfl
        (fun ℓ => by rw [c1 ℓ, e1 ℓ]; exact hML ℓ) (fun ℓ => by rw [c3 ℓ, e3 ℓ]; exact hSL ℓ)
      exact ⟨s1, s2, fun hMB => s3 (fun ℓ => by rw [c2 ℓ, e2 ℓ]; exact hMB ℓ)⟩
    · have ⟨e', he', hΩ'⟩ : ∃ e', (match e, C.plug w with
          | .loanMut _ _, .loanMut ℓ' ty' => some (.loanMut ℓ' ty')
          | .borrowMut _ _, .borrowMut ℓ' val' => some (.borrowMut ℓ' val')
          | .loanShr _ _, .loanShr ℓ' snap' => some (.loanShr ℓ' snap')
          | .borrowShr _ _, .borrowShr ℓ' ty' => some (.borrowShr ℓ' ty')
          | _, _ => none) = some e' ∧ Ω.updateAbsEntries aid (A.entries.set idx e') = Ω' := by
        rcases C with _ | _ | _ | _ | _ | _ | _ | _
        · exact absurd rfl hCh
        all_goals (simp only [Option.map_eq_some_iff] at hrep; exact hrep)
      subst hΩ'
      have hv' : e'.loanVal? = some (C.plug w) := by
        cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> try contradiction
        all_goals (cases hpw : C.plug w <;> simp only [hpw] at he' <;> try contradiction)
        all_goals (injection he' with heq; subst heq; rfl)
      obtain ⟨_, hset_eq⟩ := reorgWF_list_set_eq_take_drop A.entries idx e e' he
      obtain ⟨e1', e2', e3', _⟩ := reorgWF_absEntry_loanVal?_valSyms hv'
      obtain ⟨s1, s2, s3⟩ := step_slice [e'] (by rw [hset_eq])
        (fun ℓ => by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e1', e1, hex]
                     have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C v_old ℓ; have := hML ℓ; omega)
        (fun ℓ => by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e3', e3, hex]
                     have h1 := count_shrLoansInVal_plug C w ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ; have := hSL ℓ; omega)
      refine ⟨s1, s2, fun hMB => s3 (fun ℓ => ?_)⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e2', e2, hex]
      have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C v_old ℓ; have := hMB ℓ; omega

theorem PartialStateWF.expandSymRefMut {krate : Crate} {Ω Ω₁ : SymState}
    {h : SymHole} {σ σ_in : SymId} {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hwf : PartialStateWF krate Ω)
    (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
    (hreg : ρ ≠ .erased) (hfreshLoan : Ω.LoanFresh ℓ) (hfreshSym : Ω.SymFresh σ_in)
    (hfreshAbs : Ω.AbsIdFresh aid)
    (hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁) :
    PartialStateWF krate (Ω₁.pushAbs
      { id := aid, regions := [ρ], parents := []
        entries := [.projBorrows σ (.ref ρ innerTy .Mut) [ρ], .loanMut ℓ innerTy], canEnd := true }) := by
  have hwf₁ : PartialStateWF krate Ω₁ := by
    refine PartialStateWF_write?_hole hwf hlook hupd
      ((ValWF.borrowMut_iff ℓ (.sym σ_in innerTy)).mpr (ValWF.sym σ_in innerTy)) (Or.inr rfl)
      (fun s => by
        by_cases h1 : s = σ_in
        · subst h1; right; refine ⟨reorgWF_symFresh_not_containsValSym hfreshSym, ?_⟩
          simp [symsInVal, collectInVal_borrowMut, collectInVal]
        · left; simp [symsInVal, collectInVal_borrowMut, collectInVal, Ne.symm h1])
      (fun _ => Or.inl (by simp [mutLoansInVal, collectInVal_borrowMut, collectInVal]))
      (fun _ => Or.inl (by simp [shrLoansInVal, collectInVal_borrowMut, collectInVal]))
      (fun ℓ' => by
        by_cases h1 : ℓ' = ℓ
        · subst h1; right; refine ⟨hfreshLoan.not_containsBorrowMut, hfreshLoan.not_containsLoanShr, ?_⟩
          simp [mutBorrowsInVal, collectInVal_borrowMut, collectInVal]
        · left; simp [mutBorrowsInVal, collectInVal_borrowMut, collectInVal, Ne.symm h1])
      (fun _ hc => by simp [SymVal.containsLoanShr] at hc)
      (fun ℓ' hc => by
        rcases hc with hm | hb
        · simp [SymVal.containsLoanMut] at hm
        · simp only [SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at hb
          rcases hb with rfl | hb'
          · exact Or.inr (Or.inr hfreshLoan.not_containsLoanShr)
          · simp at hb')
      (fun _ hc => by simp [SymVal.containsBorrowRes] at hc)
  obtain ⟨hcML, hcSL, _⟩ := reorgWF_replaceWithVal?_counts_le (t := .symHole h) hlook
    (fun _ hc => by cases hc) hupd
    (fun _ => by simp [mutLoansInVal, collectInVal_borrowMut, collectInVal])
    (fun _ => by simp [shrLoansInVal, collectInVal_borrowMut, collectInVal])
  have hnotML : ¬ Ω₁.containsLoanMut ℓ := fun hm =>
    hfreshLoan.not_containsLoanMut ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp
      (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω₁ ℓ).mpr hm)) (hcML ℓ))))
  have hnotSL : ¬ Ω₁.containsLoanShr ℓ := fun hs =>
    hfreshLoan.not_containsLoanShr ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp
      (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω₁ ℓ).mpr hs)) (hcSL ℓ))))
  refine reorgWF_pushAbs_loanDisj_PartialStateWF hwf₁
    { noErasedRegions := by simp [hreg]
      parentsNodup := .nil
      entriesWF := fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp [AbsEntryWF, SymTy.hasBorrows] }
    (fun hc => hfreshAbs (by simpa [SymState.containsAbsId, SymHole.write?_abs_eq hupd] using hc))
    (fun _ h => by cases h) (by simp)
    (fun _ hs => by simp [valSymsInAbs, valSymsInAbsEntry] at hs) (by simp [valSymsInAbs, valSymsInAbsEntry])
    (fun ℓ' hl => by
      simp only [mutLoansInAbs, mutLoansInAbsEntry, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nil_append, List.mem_singleton] at hl
      subst hl; exact ⟨hnotML, hnotSL⟩)
    (fun _ hs => by simp [shrLoansInAbs, shrLoansInAbsEntry] at hs)
    (by simp [mutLoansInAbs, mutLoansInAbsEntry]) (by simp [shrLoansInAbs, shrLoansInAbsEntry])
    (fun _ _ hs => by simp [shrLoansInAbs, shrLoansInAbsEntry] at hs)
    (by simp [mutBorrowsInAbs, mutBorrowsInAbsEntry])
    (fun _ hb => by simp [mutBorrowsInAbs, mutBorrowsInAbsEntry] at hb)
    (fun _ hs => by simp [shrLoansInAbs, shrLoansInAbsEntry] at hs)

theorem PartialStateWF.expandSymRefShr {krate : Crate} {Ω Ω₁ : SymState}
    {t : SymLoanTarget} {σ σ_in : SymId} {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hwf : PartialStateWF krate Ω)
    (huniq : ∀ aid₀, t.absId? = some aid₀ → Ω.UniqueAbsAt aid₀)
    (hnonHole : ∀ aid₀ idx C, t = .absHole aid₀ idx C → C ≠ .hole)
    (hlook : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared)))
    (hreg : ρ ≠ .erased) (hfreshLoan : Ω.LoanFresh ℓ) (hfreshSym : Ω.SymFresh σ_in)
    (hfreshAbs : Ω.AbsIdFresh aid)
    (hupd : t.replaceWithVal? Ω (.borrowShr ℓ innerTy) = some Ω₁) :
    PartialStateWF krate (SymState.pushAbs
      { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
          { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
      { id := aid, regions := [ρ], parents := []
        entries := [.projBorrows σ (.ref ρ innerTy .Shared) [ρ],
                    .loanShr ℓ (SymVal.mkSym σ_in innerTy)], canEnd := true }) := by
  have hwf₁ : PartialStateWF krate Ω₁ := by
    refine PartialStateWF_replaceWithVal? hwf hlook huniq hupd
      (fun aid₀ idx heq => absurd rfl (hnonHole aid₀ idx .hole heq))
      (fun _ _ => ValWF.borrowShr ℓ innerTy)
      (fun _ _ _ _ _ _ e _ _ => by cases e <;> exact ValWF.borrowShr ℓ innerTy)
      (fun _ _ => Or.inr rfl) (fun _ _ _ _ => Or.inr rfl)
      (fun _ => Or.inl (by simp [symsInVal, collectInVal]))
      (fun _ => Or.inl (by simp [mutLoansInVal, collectInVal]))
      (fun _ => Or.inl (by simp [shrLoansInVal, collectInVal]))
      (fun _ => Or.inl (by simp [mutBorrowsInVal, collectInVal]))
      (fun _ hc => by simp [SymVal.containsLoanShr] at hc)
      (fun _ hc => by
        rcases hc with hm | hb
        · simp [SymVal.containsLoanMut] at hm
        · simp [SymVal.containsBorrowMut] at hb)
      (fun _ hc => by simp [SymVal.containsBorrowRes] at hc)
  obtain ⟨hcML, hcSL, hcMB⟩ := reorgWF_replaceWithVal?_counts_le hlook huniq hupd
    (fun _ => by simp [mutLoansInVal, collectInVal])
    (fun _ => by simp [shrLoansInVal, collectInVal])
  have hcMB' := hcMB (fun _ => by simp [mutBorrowsInVal, collectInVal])
  have hfreshAbs₁ := (reorgWF_replaceWithVal?_nonTop_absInfo hlook huniq hnonHole hupd).1 aid hfreshAbs
  let step : AbsProjEntry → List AbsProjEntry
    | .projLoans σ' ty_e R =>
      if σ' == σ then
        (if R.contains ρ then [.projLoans σ ty_e [ρ]] else []) ++
        (if innerTy.hasBorrows then
          let R_in := R.filter (fun r => innerTy.containsRegion r)
          if R_in.isEmpty then [] else [.projLoans σ_in innerTy R_in] else [])
      else [.projLoans σ' ty_e R]
    | .symProj σ' ty_e R true =>
      if σ' == σ then
        (if R.contains ρ then [.symProj σ ty_e [ρ] true] else []) ++
        (if innerTy.hasBorrows then
          let R_in := R.filter (fun r => innerTy.containsRegion r)
          if R_in.isEmpty then [] else [.symProj σ_in innerTy R_in true] else [])
      else [.symProj σ' ty_e R true]
    | e => [e]
  have hstep_eq : ∀ es, expandSymRefShrInEntries σ σ_in ρ innerTy es = es.flatMap step := fun _ => rfl
  have hproj : ∀ e, ((e.kind = .projLoans ∨ e.kind = .symProj) ∧
      ∀ x ∈ step e, x.kind = .projLoans ∨ x.kind = .symProj) ∨ step e = [e] := by
    intro e
    cases e with
    | projLoans σ' ty_e R =>
      left; refine ⟨Or.inl rfl, fun x hx => ?_⟩
      dsimp only [step] at hx; split at hx
      · rcases List.mem_append.mp hx with h1 | h2
        · split at h1 <;> simp at h1; subst h1; exact Or.inl rfl
        · split at h2
          · split at h2 <;> simp at h2; subst h2; exact Or.inl rfl
          · cases h2
      · simp at hx; subst hx; exact Or.inl rfl
    | symProj σ' ty_e R il =>
      cases il
      · exact Or.inr rfl
      · left; refine ⟨Or.inr rfl, fun x hx => ?_⟩
        dsimp only [step] at hx; split at hx
        · rcases List.mem_append.mp hx with h1 | h2
          · split at h1 <;> simp at h1; subst h1; exact Or.inr rfl
          · split at h2
            · split at h2 <;> simp at h2; subst h2; exact Or.inr rfl
            · cases h2
        · simp at hx; subst hx; exact Or.inr rfl
    | _ => exact Or.inr rfl
  have hwf₂ : PartialStateWF krate { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
      { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } } := by
    refine reorgWF_mapAbs_projOnly_PartialStateWF hwf₁ step hproj ?_
    intro A hA x hx
    obtain ⟨e₀, he₀, hmem⟩ := List.mem_flatMap.mp hx
    have he₀WF := (hwf₁.absWF A hA).entriesWF e₀ he₀
    cases e₀ with
    | projLoans σ' ty_e R =>
      dsimp only [step] at hmem; split at hmem
      · rcases List.mem_append.mp hmem with h1 | h2
        · split at h1 <;> simp at h1; subst h1; exact he₀WF
        · split at h2
          · split at h2 <;> simp at h2; subst h2; assumption
          · cases h2
      · simp only [List.mem_singleton] at hmem; subst hmem; exact he₀WF
    | symProj σ' ty_e R il =>
      cases il
      · dsimp only [step] at hmem; simp only [List.mem_singleton] at hmem; subst hmem; exact he₀WF
      · dsimp only [step] at hmem; split at hmem
        · rcases List.mem_append.mp hmem with h1 | h2
          · split at h1 <;> simp at h1; subst h1; exact he₀WF
          · split at h2
            · split at h2 <;> simp at h2; subst h2; assumption
            · cases h2
        · simp only [List.mem_singleton] at hmem; subst hmem; exact he₀WF
    | _ => dsimp only [step] at hmem; simp only [List.mem_singleton] at hmem; subst hmem; exact he₀WF
  let Ω₂ : SymState := { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
    { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
  obtain ⟨_, hcML₂, hcSL₂, hcMB₂, hcSy₂⟩ := reorgWF_mapAbs_projOnly_counts (Ω := Ω₁) step hproj
  have hnotML₂ : ¬ Ω₂.containsLoanMut ℓ := fun hm =>
    hfreshLoan.not_containsLoanMut ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp
      (Nat.lt_of_lt_of_le (by rw [← hcML₂ ℓ]; exact List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω₂ ℓ).mpr hm)) (hcML ℓ))))
  have hnotSL₂ : ¬ Ω₂.containsLoanShr ℓ := fun hs =>
    hfreshLoan.not_containsLoanShr ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp
      (Nat.lt_of_lt_of_le (by rw [← hcSL₂ ℓ]; exact List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω₂ ℓ).mpr hs)) (hcSL ℓ))))
  have hnotBM₂ : ¬ Ω₂.containsBorrowMut ℓ := fun hb =>
    hfreshLoan.not_containsBorrowMut ((mem_allMutBorrows_iff_containsBorrowMut Ω ℓ).mp (List.count_pos_iff.mp
      (Nat.lt_of_lt_of_le (by rw [← hcMB₂ ℓ]; exact List.count_pos_iff.mpr ((mem_allMutBorrows_iff_containsBorrowMut Ω₂ ℓ).mpr hb)) (hcMB' ℓ))))
  have hnotVS₁ : ¬ Ω₁.containsValSym σ_in := fun hs => by
    cases t with
    | symHole h =>
      have hbal := cntWrite?_hole_count_bal hlook hupd LocalSlot.syms symsInVal σ_in (fun _ => rfl)
        (fun C v => by have h1 := count_symsInVal_plug C v σ_in; have h2 := count_symsInVal_plug C (.symB σ (.ref ρ innerTy .Shared)) σ_in; omega)
      have hc1 := SymState.count_allValSyms_eq Ω₁ σ_in; have hc0 := SymState.count_allValSyms_eq Ω σ_in
      have habs : Ω₁.absCountValSym σ_in = Ω.absCountValSym σ_in := by simp [SymState.absCountValSym, SymHole.write?_abs_eq hupd]
      have hz0 : Ω.allValSyms.count σ_in = 0 := List.count_eq_zero.mpr (mt (Ω.mem_allValSyms_iff_containsValSym σ_in).mp (reorgWF_symFresh_not_containsValSym hfreshSym))
      have hs' := List.count_pos_iff.mpr ((Ω₁.mem_allValSyms_iff_containsValSym σ_in).mpr hs)
      have hs_s : symsInVal (.borrowShr ℓ innerTy) = [] := by simp [symsInVal, collectInVal]
      rw [hs_s, List.count_nil] at hbal
      dsimp only [symsInVal] at hc1 hc0 hbal
      rw [habs] at hc1; omega
    | absHole aid₀ idx C =>
      obtain ⟨A, e, v_root, hfa, hA_mem, he, hv, hex⟩ := reorgWF_absHole_read?_mem_abs hlook
      have hCh := hnonHole aid₀ idx C rfl
      have ⟨e', he', hΩ₁⟩ : ∃ e', (match e, C.plug (.borrowShr ℓ innerTy) with
            | .loanMut _ _, .loanMut ℓ' ty' => some (.loanMut ℓ' ty')
            | .borrowMut _ _, .borrowMut ℓ' val' => some (.borrowMut ℓ' val')
            | .loanShr _ _, .loanShr ℓ' snap' => some (.loanShr ℓ' snap')
            | .borrowShr _ _, .borrowShr ℓ' ty' => some (.borrowShr ℓ' ty')
            | _, _ => none) = some e' ∧ Ω.updateAbsEntries aid₀ (A.entries.set idx e') = Ω₁ := by
        simp only [SymLoanTarget.replaceWithVal?, hfa, he, hv, hex, Option.isSome_some, ↓reduceIte] at hupd
        cases C with | hole => exact absurd rfl hCh | _ => simp only [Option.map_eq_some_iff] at hupd; exact hupd
      subst hΩ₁
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid₀ rfl)
      have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A.entries.set idx e') hfa (huniq aid₀ rfl)
      have hv' : e'.loanVal? = some (C.plug (.borrowShr ℓ innerTy)) := by
        cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> try contradiction
        all_goals (cases hpw : C.plug (.borrowShr ℓ innerTy) <;> simp only [hpw] at he' <;> try contradiction)
        all_goals (injection he' with heq; subst heq; rfl)
      have e4 := (reorgWF_absEntry_loanVal?_valSyms hv).2.2.2 σ_in
      have e4' := (reorgWF_absEntry_loanVal?_valSyms hv').2.2.2 σ_in
      rw [SymValCtx.extract?_eq_some_iff] at hex; rw [hex] at e4
      have h1 := count_symsInVal_plug C (.borrowShr ℓ innerTy) σ_in
      have h2 := count_symsInVal_plug C (.symB σ (.ref ρ innerTy .Shared)) σ_in
      have hp1 := cntPerm_sum_map hpΩ (fun B : RegionAbs => (valSymsInAbs B).count σ_in)
      have hp2 := cntPerm_sum_map hpΩ₁ (fun B : RegionAbs => (valSymsInAbs B).count σ_in)
      obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A.entries idx e e' he
      have hc1 := SymState.count_allValSyms_eq (Ω.updateAbsEntries aid₀ (A.entries.set idx e')) σ_in
      have hc0 := SymState.count_allValSyms_eq Ω σ_in
      have hz0 : Ω.allValSyms.count σ_in = 0 := List.count_eq_zero.mpr (mt (Ω.mem_allValSyms_iff_containsValSym σ_in).mp (reorgWF_symFresh_not_containsValSym hfreshSym))
      have hs' := List.count_pos_iff.mpr (((Ω.updateAbsEntries aid₀ (A.entries.set idx e')).mem_allValSyms_iff_containsValSym σ_in).mpr hs)
      dsimp only [SymState.absCountValSym, valSymsInAbs, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hp1 hp2 hc1 hc0
      simp only [List.map_cons, List.sum_cons] at hp1 hp2
      have hsA : (A.entries.flatMap valSymsInAbsEntry).count σ_in =
          (A.entries.take idx |>.flatMap valSymsInAbsEntry).count σ_in + (valSymsInAbsEntry e).count σ_in +
          (A.entries.drop (idx + 1) |>.flatMap valSymsInAbsEntry).count σ_in := by
        have hA' : A.entries.flatMap valSymsInAbsEntry =
            (A.entries.take idx).flatMap valSymsInAbsEntry ++ valSymsInAbsEntry e ++
            (A.entries.drop (idx + 1)).flatMap valSymsInAbsEntry := by
          conv => lhs; rw [hA_eq]
          simp [List.flatMap_append]
        rw [hA']; simp only [List.count_append]
      have hsA' : ((A.entries.set idx e').flatMap valSymsInAbsEntry).count σ_in =
          (A.entries.take idx |>.flatMap valSymsInAbsEntry).count σ_in + (valSymsInAbsEntry e').count σ_in +
          (A.entries.drop (idx + 1) |>.flatMap valSymsInAbsEntry).count σ_in := by
        rw [hset_eq]; simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
      have hs_s : symsInVal (.borrowShr ℓ innerTy) = [] := by simp [symsInVal, collectInVal]
      rw [hs_s, List.count_nil] at h1
      dsimp only [symsInVal] at e4 e4' h1 h2; omega
  have hnotVS₂ : ¬ Ω₂.containsValSym σ_in := fun hs => by
    have hz₁ : Ω₁.allValSyms.count σ_in = 0 := List.count_eq_zero.mpr (mt (Ω₁.mem_allValSyms_iff_containsValSym σ_in).mp hnotVS₁)
    have hs' := List.count_pos_iff.mpr ((Ω₂.mem_allValSyms_iff_containsValSym σ_in).mpr hs)
    dsimp only [Ω₂] at hs'; simp only [hstep_eq] at hs'; rw [hcSy₂ σ_in] at hs'; omega
  have hfreshAbs₂ : Ω₂.AbsIdFresh aid :=
    SymState.AbsIdFresh.of_abs_map_eq (by simp [Ω₂, List.map_map, Function.comp_def]) hfreshAbs₁
  have hmk_notLS : (SymVal.mkSym σ_in innerTy).isLoanShr = false := by dsimp only [SymVal.mkSym]; split <;> rfl
  have hmk_syms : symsInVal (SymVal.mkSym σ_in innerTy) = [σ_in] := by
    dsimp only [SymVal.mkSym]; split <;> simp [symsInVal, collectInVal]
  have hmk_ml : mutLoansInVal (SymVal.mkSym σ_in innerTy) = [] := by
    dsimp only [SymVal.mkSym]; split <;> simp [mutLoansInVal, collectInVal]
  have hmk_sl : shrLoansInVal (SymVal.mkSym σ_in innerTy) = [] := by
    dsimp only [SymVal.mkSym]; split <;> simp [shrLoansInVal, collectInVal]
  have hmk_mb : mutBorrowsInVal (SymVal.mkSym σ_in innerTy) = [] := by
    dsimp only [SymVal.mkSym]; split <;> simp [mutBorrowsInVal, collectInVal]
  refine reorgWF_pushAbs_loanDisj_PartialStateWF hwf₂
    { noErasedRegions := by simp [hreg]
      parentsNodup := .nil
      entriesWF := fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · simp [AbsEntryWF, SymTy.hasBorrows]
        · exact (AbsEntryWF.loanShr_iff _ _ _).mpr ⟨hmk_notLS, ValWF.mkSym σ_in innerTy⟩ }
    hfreshAbs₂ (fun _ h => by cases h) (by simp)
    (fun s hs => by
      simp only [valSymsInAbs, valSymsInAbsEntry, hmk_syms, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.mem_singleton] at hs
      subst hs; exact hnotVS₂)
    (by simp [valSymsInAbs, valSymsInAbsEntry, hmk_syms])
    (fun _ hm => by simp [mutLoansInAbs, mutLoansInAbsEntry, hmk_ml] at hm)
    (fun ℓ' hs => by
      simp only [shrLoansInAbs, shrLoansInAbsEntry, hmk_sl, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.mem_singleton] at hs
      subst hs; exact ⟨hnotML₂, hnotSL₂, hnotBM₂⟩)
    (by simp [mutLoansInAbs, mutLoansInAbsEntry, hmk_ml])
    (by simp [shrLoansInAbs, shrLoansInAbsEntry, hmk_sl])
    (fun _ hm => by simp [mutLoansInAbs, mutLoansInAbsEntry, hmk_ml] at hm)
    (by simp [mutBorrowsInAbs, mutBorrowsInAbsEntry, hmk_mb])
    (fun _ hb => by simp [mutBorrowsInAbs, mutBorrowsInAbsEntry, hmk_mb] at hb)
    (fun _ _ hb => by simp [mutBorrowsInAbs, mutBorrowsInAbsEntry, hmk_mb] at hb)

end PartialStateWFReorg

end Aeneas.Sym
