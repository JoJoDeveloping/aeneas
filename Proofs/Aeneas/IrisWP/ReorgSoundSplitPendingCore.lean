/-
  Wave-3B Pure Preservation, `CountingWF` & `InterpAbsDag` Helpers for Pending Mutable-Borrow Splitting
  (`Aeneas.IrisWP.ReorgSoundSplitPendingCore`, companion to `M50` `ReorgSoundSplitPending`).

  Pre-staged for Barrier `B3a` (`OwnState.olean`) promotion into
  `Proofs/Aeneas/IrisWP/ReorgSoundSplitPendingCore.lean`:
  - Pure `SymHole.write?` / `SymLoanTarget.replaceWithVal?` / `updateAbsListMultiSplit`
    decomposition & loan-subset preservation (`Ω_fin.allLoans ⊆ Ω.allLoans`),
  - `hasLoanMutAt` & `ProjSlotTyCoherent` backwards preservation,
  - `CountingWF` discharge of `hne_pre_suf`, `hm_outer_disj`, and `hdisj_out`,
  - `CharonWireCoherent` derivation of `hwire_perm` (single & multi),
  - `InterpAbsDag` `.bot`-write lifting (`splitPending_interpAbsDag_of_write_bot`).
-/
import Proofs.Aeneas.IrisWP.OwnState
import Proofs.Aeneas.IrisWP.OwnStateDagSplitPending
import Proofs.Aeneas.IrisWP.OwnStatePlaceAndAnon
import Proofs.Aeneas.IrisWP.OwnStateSlotRes
import Proofs.Aeneas.Sym.SemanticsITreeStmts
import Proofs.Aeneas.Sym.StateWF.ReorgWF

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

/-! ## Section 1: Pure Preservation Helpers & `InterpAbsDag` `.bot`-Write Lifting -/

section PureSplitPendingCoreHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem sp_findAbs?_mem {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (h : Ω.findAbs? aid = some A) : A ∈ Ω.abs := by
  dsimp only [SymState.findAbs?] at h; exact List.mem_of_find?_eq_some h

private theorem sp_findAbs?_map_preserve {xs : List RegionAbs} {f : RegionAbs → RegionAbs}
    (hf : ∀ B, (f B).id = B.id) (aid : AbsId) :
    (xs.map f).find? (fun B => B.id == aid) = (xs.find? (fun B => B.id == aid)).map f := by
  induction xs with
  | nil => rfl
  | cons B Bs ih => simp only [List.map_cons, List.find?_cons, hf B]; cases B.id == aid <;> simp [ih]

private theorem sp_updateAbsEntries_find_ne {Ω : SymState} {aid bid : AbsId}
    {es' : List AbsProjEntry} (hne : bid ≠ aid) :
    (Ω.updateAbsEntries aid es').findAbs? bid = Ω.findAbs? bid := by
  dsimp only [SymState.findAbs?, SymState.updateAbsEntries]
  rw [sp_findAbs?_map_preserve (fun B => by split <;> rfl)]
  cases hf : Ω.abs.find? (fun B => B.id == bid) with
  | none => rfl
  | some B =>
    have hBid : B.id = bid := os_findAbs?_id (by simpa [SymState.findAbs?] using hf)
    have hne_b : (B.id == aid) = false := beq_false_of_ne (hBid ▸ hne)
    simp only [Option.map_some, hne_b, Bool.false_eq_true, ↓reduceIte]

private theorem sp_updateAbsEntries_find_self {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    {es' : List AbsProjEntry} (hfa : Ω.findAbs? aid = some A) :
    (Ω.updateAbsEntries aid es').findAbs? aid = some { A with entries := es' } := by
  have hid : A.id = aid := os_findAbs?_id hfa
  dsimp only [SymState.findAbs?, SymState.updateAbsEntries] at hfa ⊢
  rw [sp_findAbs?_map_preserve (fun B => by split <;> rfl), hfa]
  simp [hid]

/-- Decompose `absHole outerId idx .hole` read and replacement into `A_o` and `outerEs`. -/
theorem splitPending_absHole_read_replace
    {Ω₁ Ω₂ : SymState} {outerId : AbsId} {idx : Nat} {ℓ : LLBC.Loan} {ty_in : SymTy} {w : SymVal}
    (hread : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in))
    (hupd : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁ w = some Ω₂) :
    ∃ (A_o : RegionAbs) (outerEs : List AbsProjEntry),
      Ω₁.findAbs? outerId = some A_o ∧ A_o.entries[idx]? = some (.loanMut ℓ ty_in) ∧
      A_o.entries = A_o.entries.take idx ++ [.loanMut ℓ ty_in] ++ A_o.entries.drop (idx + 1) ∧
      (A_o.entries.take idx).length = idx ∧ valToAbsEntries? w = some outerEs ∧
      Ω₂ = Ω₁.updateAbsEntries outerId (A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1)) := by
  dsimp only [SymLoanTarget.read?] at hread; dsimp only [SymLoanTarget.replaceWithVal?] at hupd
  cases hf : Ω₁.findAbs? outerId with
  | none => simp [hf] at hread
  | some A_o =>
    simp only [hf] at hread hupd
    cases hget : A_o.entries[idx]? with
    | none => simp [hget] at hread
    | some e =>
      simp only [hget] at hread hupd
      cases e with
      | loanMut ℓ' ty' =>
        simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.bind_some, Option.some.injEq, SymVal.loanMut.injEq] at hread
        obtain ⟨rfl, rfl⟩ := hread
        simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.isSome_some, ↓reduceIte, Option.map_eq_some_iff] at hupd
        rcases hupd with ⟨outerEs, hve, hΩ⟩
        have ⟨hlt, hget_eq⟩ := List.getElem?_eq_some_iff.mp hget
        have hsplit : A_o.entries = A_o.entries.take idx ++ [.loanMut ℓ' ty'] ++ A_o.entries.drop (idx + 1) := by
          have h1 := List.take_append_drop idx A_o.entries
          have h2 : A_o.entries.drop idx = AbsProjEntry.loanMut ℓ' ty' :: A_o.entries.drop (idx + 1) := by
            rw [List.drop_eq_getElem_cons hlt, hget_eq]
          rw [h2] at h1; simpa [List.append_assoc] using h1.symm
        exact ⟨A_o, outerEs, rfl, hget, hsplit, by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)], hve, hΩ.symm⟩
      | _ => simp [AbsProjEntry.loanVal?] at hread

private theorem sp_containsLoan_plug {C : SymValCtx} {v : SymVal} {ℓ : LLBC.Loan} :
    (C.plug v).containsLoan ℓ = true ↔ (C.plug (.bot .unit)).containsLoan ℓ = true ∨ v.containsLoan ℓ = true := by
  induction C with
  | hole => simp [SymValCtx.plug, SymVal.containsLoan]
  | box _ ih => simpa [SymValCtx.plug, SymVal.containsLoan] using ih
  | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [SymValCtx.plug, SymVal.containsLoan, Bool.or_eq_true, beq_iff_eq]
    exact ⟨fun h => h.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => (ih.mp h2).imp Or.inr id),
      fun h => h.elim (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (ih.mpr (Or.inl h2)))) (fun h2 => Or.inr (ih.mpr (Or.inr h2)))⟩
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    simp only [SymValCtx.plug, SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists,
      List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨f, hf | rfl | hf, hfc⟩
      · exact Or.inl ⟨f, Or.inl hf, hfc⟩
      · exact (ih.mp hfc).imp (fun h1 => ⟨_, Or.inr (Or.inl rfl), h1⟩) id
      · exact Or.inl ⟨f, Or.inr (Or.inr hf), hfc⟩
    · rintro (⟨f, hf | rfl | hf, hfc⟩ | h2)
      · exact ⟨f, Or.inl hf, hfc⟩
      · exact ⟨_, Or.inr (Or.inl rfl), ih.mpr (Or.inl hfc)⟩
      · exact ⟨f, Or.inr (Or.inr hf), hfc⟩
      · exact ⟨_, Or.inr (Or.inl rfl), ih.mpr (Or.inr h2)⟩

private theorem sp_containsLoan_of_write_bot {Ω Ω₁ : SymState} {h : SymHole} {v_old : SymVal}
    {ty_b : SymTy} (hr : h.read? Ω = some v_old) (hw : h.write? Ω (.bot ty_b) = some Ω₁) :
    (∀ ℓ, Ω₁.containsLoan ℓ → Ω.containsLoan ℓ) ∧ (∀ ℓ, v_old.containsLoan ℓ = true → Ω.containsLoan ℓ) := by
  have hbot_plug : ∀ (C : SymValCtx) ℓ, (C.plug (.bot ty_b)).containsLoan ℓ = true →
      (C.plug v_old).containsLoan ℓ = true := fun C ℓ hc =>
    sp_containsLoan_plug.mpr (Or.inl ((sp_containsLoan_plug.mp hc).elim id (fun hb => by simp [SymVal.containsLoan] at hb)))
  rcases cntWrite?_root_replace hr hw with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
  · refine ⟨fun ℓ hℓ => ?_, fun ℓ hℓ => Or.inl ⟨x, _, hx, sp_containsLoan_plug.mpr (Or.inr hℓ)⟩⟩
    rcases hℓ with ⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩ | hst | ⟨A, hA, hAc⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
        subst hy; exact Or.inl ⟨y, _, hx, hbot_plug h.ctx ℓ hvy⟩
      · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
    · exact Or.inr (Or.inl ⟨u', vu, hu', hvu⟩)
    · exact Or.inr (Or.inr (Or.inl hst))
    · exact Or.inr (Or.inr (Or.inr ⟨A, hA, hAc⟩))
  · refine ⟨fun ℓ hℓ => ?_, fun ℓ hℓ => Or.inr (Or.inl ⟨u, _, hu, sp_containsLoan_plug.mpr (Or.inr hℓ)⟩)⟩
    rcases hℓ with ⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩ | hst | ⟨A, hA, hAc⟩
    · exact Or.inl ⟨y, vy, hy, hvy⟩
    · by_cases huu : u' = u
      · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'
        subst hu'; exact Or.inr (Or.inl ⟨u', _, hu, hbot_plug h.ctx ℓ hvu⟩)
      · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'; exact Or.inr (Or.inl ⟨u', vu, hu', hvu⟩)
    · exact Or.inr (Or.inr (Or.inl hst))
    · exact Or.inr (Or.inr (Or.inr ⟨A, hA, hAc⟩))

private theorem sp_containsLoan_iff_or (ℓ : LLBC.Loan) (v : SymVal) :
    v.containsLoan ℓ = true ↔
      v.containsLoanMut ℓ = true ∨ v.containsLoanShr ℓ = true ∨
      v.containsBorrowMut ℓ = true ∨ v.containsBorrowShrRes ℓ = true := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp [SymVal.containsLoan, SymVal.containsLoanMut, SymVal.containsLoanShr, SymVal.containsBorrowMut, SymVal.containsBorrowShrRes]
  | loanMut _ _ =>
    simp only [SymVal.containsLoan, SymVal.containsLoanMut, SymVal.containsLoanShr,
      SymVal.containsBorrowMut, SymVal.containsBorrowShrRes, Bool.false_eq_true]
    exact ⟨Or.inl, fun h => h.elim id (fun h => h.elim False.elim (fun h => h.elim False.elim False.elim))⟩
  | borrowShr _ _ | borrowRes _ _ =>
    simp only [SymVal.containsLoan, SymVal.containsLoanMut, SymVal.containsLoanShr,
      SymVal.containsBorrowMut, SymVal.containsBorrowShrRes, Bool.false_eq_true]
    exact ⟨Or.inr ∘ Or.inr ∘ Or.inr, fun h => h.elim False.elim (fun h => h.elim False.elim (fun h => h.elim False.elim id))⟩
  | loanShr _ _ ih =>
    simp only [SymVal.containsLoan, SymVal.containsLoanMut, SymVal.containsLoanShr,
      SymVal.containsBorrowMut, SymVal.containsBorrowShrRes, Bool.or_eq_true, ih]
    exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl (Or.inl h1)))
        (fun h => h.elim (Or.inl) (fun h => h.elim (Or.inr ∘ Or.inl ∘ Or.inr) (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)))),
      fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => h.elim Or.inl (fun h' => Or.inr (Or.inr (Or.inl h'))))
        (fun h => h.elim (fun h' => Or.inr (Or.inr (Or.inr (Or.inl h')))) (fun h' => Or.inr (Or.inr (Or.inr (Or.inr h'))))))⟩
  | borrowMut _ _ ih =>
    simp only [SymVal.containsLoan, SymVal.containsLoanMut, SymVal.containsLoanShr,
      SymVal.containsBorrowMut, SymVal.containsBorrowShrRes, Bool.or_eq_true, ih]
    exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inr (Or.inl (Or.inl h1))))
        (fun h => h.elim (Or.inl) (fun h => h.elim (Or.inr ∘ Or.inl) (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl ∘ Or.inr) (Or.inr ∘ Or.inr ∘ Or.inr)))),
      fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h' => Or.inr (Or.inr (Or.inl h')))
        (fun h => h.elim (fun h => h.elim Or.inl (fun h' => Or.inr (Or.inr (Or.inr (Or.inl h'))))) (fun h' => Or.inr (Or.inr (Or.inr (Or.inr h'))))))⟩
  | box _ ih =>
    simp only [SymVal.containsLoan, SymVal.containsLoanMut, SymVal.containsLoanShr,
      SymVal.containsBorrowMut, SymVal.containsBorrowShrRes, ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsLoan, SymVal.containsLoanMut, SymVal.containsLoanShr,
      SymVal.containsBorrowMut, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    constructor
    · rintro ⟨f, hf, hfc⟩; rcases (ih f hf).mp hfc with h | h | h | h
      · exact Or.inl ⟨f, hf, h⟩
      · exact Or.inr (Or.inl ⟨f, hf, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨f, hf, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨f, hf, h⟩))
    · rintro (⟨f, hf, h⟩ | ⟨f, hf, h⟩ | ⟨f, hf, h⟩ | ⟨f, hf, h⟩)
      · exact ⟨f, hf, (ih f hf).mpr (Or.inl h)⟩
      · exact ⟨f, hf, (ih f hf).mpr (Or.inr (Or.inl h))⟩
      · exact ⟨f, hf, (ih f hf).mpr (Or.inr (Or.inr (Or.inl h)))⟩
      · exact ⟨f, hf, (ih f hf).mpr (Or.inr (Or.inr (Or.inr h)))⟩

private theorem sp_val_containsLoan_iff_lists (ℓ : LLBC.Loan) (v : SymVal) :
    v.containsLoan ℓ = true ↔
      ℓ ∈ mutLoansInVal v ∨ ℓ ∈ shrLoansInVal v ∨ ℓ ∈ mutBorrowsInVal v ∨
      ℓ ∈ shrBorrowsInVal v ∨ ℓ ∈ resBorrowsInVal v := by
  rw [sp_containsLoan_iff_or, ← mem_mutLoansInVal_iff, ← mem_shrLoansInVal_iff,
    ← mem_mutBorrowsInVal_iff, ← mem_shrOrResBorrowsInVal_iff]

private theorem sp_absEntry_containsLoan_iff_lists (ℓ : LLBC.Loan) (e : AbsProjEntry) :
    e.containsLoan ℓ = true ↔
      ℓ ∈ mutLoansInAbsEntry e ∨ ℓ ∈ shrLoansInAbsEntry e ∨ ℓ ∈ mutBorrowsInAbsEntry e ∨
      ℓ ∈ shrBorrowsInAbsEntry e ∨ ℓ ∈ resBorrowsInAbsEntry e := by
  cases e with
  | loanMut ℓ' _ =>
    simp only [AbsProjEntry.containsLoan, mutLoansInAbsEntry, shrLoansInAbsEntry, mutBorrowsInAbsEntry,
      shrBorrowsInAbsEntry, resBorrowsInAbsEntry, List.mem_singleton, List.not_mem_nil, beq_iff_eq]
    exact ⟨Or.inl, fun h => h.elim id (fun h => h.elim False.elim (fun h => h.elim False.elim (fun h => h.elim False.elim False.elim)))⟩
  | borrowShr ℓ' _ =>
    simp only [AbsProjEntry.containsLoan, mutLoansInAbsEntry, shrLoansInAbsEntry, mutBorrowsInAbsEntry,
      shrBorrowsInAbsEntry, resBorrowsInAbsEntry, List.mem_singleton, List.not_mem_nil, beq_iff_eq]
    exact ⟨Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl, fun h => h.elim False.elim (fun h => h.elim False.elim (fun h => h.elim False.elim (fun h => h.elim id False.elim)))⟩
  | borrowMut _ v =>
    simp only [AbsProjEntry.containsLoan, Bool.or_eq_true, beq_iff_eq, mutLoansInAbsEntry, shrLoansInAbsEntry,
      mutBorrowsInAbsEntry, shrBorrowsInAbsEntry, resBorrowsInAbsEntry, List.mem_cons, sp_val_containsLoan_iff_lists]
    exact ⟨fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl ∘ Or.inl)
        (fun h => h.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl ∘ Or.inr) (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr))))),
      fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl h)))
        (fun h => h.elim (fun h => h.elim Or.inl (fun h' => Or.inr (Or.inr (Or.inr (Or.inl h')))))
          (fun h => h.elim (fun h' => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))) (fun h' => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))))))⟩
  | loanShr _ snap =>
    simp only [AbsProjEntry.containsLoan, Bool.or_eq_true, beq_iff_eq, mutLoansInAbsEntry, shrLoansInAbsEntry,
      mutBorrowsInAbsEntry, shrBorrowsInAbsEntry, resBorrowsInAbsEntry, List.mem_cons, sp_val_containsLoan_iff_lists]
    exact ⟨fun h => h.elim (Or.inr ∘ Or.inl ∘ Or.inl)
        (fun h => h.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl ∘ Or.inr) (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl) (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr))))),
      fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => h.elim Or.inl (fun h' => Or.inr (Or.inr (Or.inl h'))))
        (fun h => h.elim (fun h' => Or.inr (Or.inr (Or.inr (Or.inl h'))))
          (fun h => h.elim (fun h' => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))) (fun h' => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))))))⟩
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    simp [AbsProjEntry.containsLoan, mutLoansInAbsEntry, shrLoansInAbsEntry, mutBorrowsInAbsEntry,
      shrBorrowsInAbsEntry, resBorrowsInAbsEntry]

private theorem sp_valToAbsEntries?_containsLoan {w : SymVal} {es : List AbsProjEntry}
    (hve : valToAbsEntries? w = some es) (ℓ : LLBC.Loan) :
    (∃ e ∈ es, e.containsLoan ℓ = true) → w.containsLoan ℓ = true := by
  intro ⟨e, he, hce⟩
  have h1 := valToAbsEntries?_counts w es hve
  rw [sp_absEntry_containsLoan_iff_lists] at hce; rw [sp_val_containsLoan_iff_lists]
  rcases hce with h | h | h | h | h
  · have hc := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨e, he, h⟩); rw [h1.1] at hc; exact Or.inl (List.count_pos_iff.mp hc)
  · have hc := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨e, he, h⟩); rw [h1.2.2.1] at hc; exact Or.inr (Or.inl (List.count_pos_iff.mp hc))
  · have hc := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨e, he, h⟩); rw [h1.2.1] at hc; exact Or.inr (Or.inr (Or.inl (List.count_pos_iff.mp hc)))
  · have hc := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨e, he, h⟩); rw [h1.2.2.2.1] at hc; exact Or.inr (Or.inr (Or.inr (Or.inl (List.count_pos_iff.mp hc))))
  · have hc := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨e, he, h⟩); rw [h1.2.2.2.2.1] at hc; exact Or.inr (Or.inr (Or.inr (Or.inr (List.count_pos_iff.mp hc))))

private def spSymBMatchesArgTy : SymVal → SymTy → Bool
  | .symB _ ty_s, τ => ty_s == τ
  | .box w, .box τ => spSymBMatchesArgTy w τ
  | .borrowMut _ w, .ref _ τ .Mut => spSymBMatchesArgTy w τ
  | .tuple vs, .tuple ts =>
      vs.length == ts.length &&
      (vs.attach.zip ts).all fun (⟨vᵢ, hv⟩, tᵢ) =>
        have : sizeOf vᵢ < sizeOf vs := list_mem_sizeOf_lt hv
        spSymBMatchesArgTy vᵢ tᵢ
  | .array _ vs, .array τ _ =>
      vs.attach.all fun ⟨vᵢ, hv⟩ =>
        have : sizeOf vᵢ < sizeOf vs := list_mem_sizeOf_lt hv
        spSymBMatchesArgTy vᵢ τ
  | .slice _ vs, .slice τ =>
      vs.attach.all fun ⟨vᵢ, hv⟩ =>
        have : sizeOf vᵢ < sizeOf vs := list_mem_sizeOf_lt hv
        spSymBMatchesArgTy vᵢ τ
  | _, _ => true
termination_by v _ => sizeOf v

private theorem sp_symBMatchesArgTy_of_argOK (R : List RegionVar) :
    ∀ (v : SymVal) (ty : SymTy),
      (splitPendingArgOK R v ty = true ∨ splitPendingArgOKDag R v ty = true) →
      spSymBMatchesArgTy v ty = true := by
  intro v; induction v using SymVal.ind with
  | symB σ ty_s =>
    intro ty hok; rw [spSymBMatchesArgTy]; rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h <;> exact h.1
  | box w ih =>
    intro ty hok; cases ty with
    | box ty' =>
      rw [spSymBMatchesArgTy]; refine ih ty' ?_
      rcases hok with h | h
      · left; simpa [splitPendingArgOK] using h
      · right; simpa [splitPendingArgOKDag] using h
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowMut ℓ w ih =>
    intro ty hok; cases ty with
    | ref ρ ty' rk => cases rk with
      | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
      | Mut =>
        rw [spSymBMatchesArgTy]; refine ih ty' ?_
        rcases hok with h | h
        · left; simp only [splitPendingArgOK, Bool.and_eq_true] at h; exact h.2
        · right; simp only [splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple vs ih =>
    intro ty hok; cases ty with
    | tuple ts =>
      have hl : vs.length = ts.length := by rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
      rw [spSymBMatchesArgTy]; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      refine ⟨hl, fun ⟨⟨vᵢ, hv⟩, tᵢ⟩ hm => ih vᵢ hv tᵢ ?_⟩
      rcases hok with h | h
      · left; simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hm
      · right; simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hm
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | array et vs ih =>
    intro ty hok; cases ty with
    | array ty' len =>
      rw [spSymBMatchesArgTy]; simp only [List.all_eq_true]; intro ⟨vᵢ, hv⟩ hm
      refine ih vᵢ hv ty' ?_
      rcases hok with h | h
      · left; simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hm
      · right; simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hm
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | slice et vs ih =>
    intro ty hok; cases ty with
    | slice ty' =>
      rw [spSymBMatchesArgTy]; simp only [List.all_eq_true]; intro ⟨vᵢ, hv⟩ hm
      refine ih vᵢ hv ty' ?_
      rcases hok with h | h
      · left; simp only [splitPendingArgOK, List.all_eq_true] at h; exact h _ hm
      · right; simp only [splitPendingArgOKDag, List.all_eq_true] at h; exact h _ hm
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | _ =>
    intro ty _; cases ty <;> simp [spSymBMatchesArgTy]

private theorem sp_pipeEntries_elem_cases (isDag : Bool) (R : List RegionVar)
    (v : SymVal) (ty : SymTy) {e : AbsProjEntry}
    (hsm : spSymBMatchesArgTy v ty = true)
    (he : e ∈ (if isDag then (splitPendingByTyDag R v ty).2 else (splitPendingByTy R v ty).2)) :
    (∃ ℓ τ, e = .borrowShr ℓ τ ∧ v.containsLoan ℓ = true) ∨
    (∃ ℓ ty_m, e = .borrowMut ℓ (.ignored ty_m) ∧ ℓ ∈ mutBorrowsInVal v ∧ v.containsLoan ℓ = true) ∨
    (∃ σ τ_s R_f, e = .projBorrows σ τ_s R_f ∧ R_f = R.filter τ_s.containsRegion ∧ symValContainsSymBTy σ τ_s v) := by
  induction v using SymVal.ind generalizing ty with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | loanShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ | variant _ _ _ _ =>
    cases ty <;> cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at he
  | borrowShr ℓ τ =>
    cases ty with
    | ref ρ' inner rk =>
      cases rk with
      | Mut => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at he
      | Shared =>
        by_cases hρ : ρ' ∈ R <;> cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, hρ] at he
        · subst he; exact Or.inl ⟨ℓ, τ, rfl, by simp [SymVal.containsLoan]⟩
        · subst he; exact Or.inl ⟨ℓ, τ, rfl, by simp [SymVal.containsLoan]⟩
    | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at he
  | symB σ ty_s =>
    have hty_eq : ty_s = ty := by simpa [spSymBMatchesArgTy] using hsm
    subst hty_eq
    by_cases hca : ty_s.containsAnyRegion R = true <;> cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, hca] at he
    · subst he; exact Or.inr (Or.inr ⟨σ, ty_s, R.filter ty_s.containsRegion, rfl, rfl, .symB⟩)
    · subst he; exact Or.inr (Or.inr ⟨σ, ty_s, R.filter ty_s.containsRegion, rfl, rfl, .symB⟩)
  | box w ih =>
    cases ty with
    | box ty' =>
      have hsm' : spSymBMatchesArgTy w ty' = true := by simpa [spSymBMatchesArgTy] using hsm
      rcases ih ty' hsm' (by cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag] using he) with
        ⟨ℓ, τ, h1, h2⟩ | ⟨ℓ, tm, h1, h2, h3⟩ | ⟨σ, τ, Rf, h1, h2, h3⟩
      · exact Or.inl ⟨ℓ, τ, h1, by simpa [SymVal.containsLoan] using h2⟩
      · exact Or.inr (Or.inl ⟨ℓ, tm, h1, by rw [mem_mutBorrowsInVal_iff] at h2 ⊢; simpa [SymVal.containsBorrowMut] using h2,
          by simpa [SymVal.containsLoan] using h3⟩)
      · exact Or.inr (Or.inr ⟨σ, τ, Rf, h1, h2, .box h3⟩)
    | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at he
  | borrowMut ℓ₀ w ih =>
    cases ty with
    | ref ρ' ty' rk =>
      cases rk with
      | Shared => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at he
      | Mut =>
        have hsm' : spSymBMatchesArgTy w ty' = true := by rw [spSymBMatchesArgTy] at hsm; exact hsm
        have lift_ih : e ∈ (if isDag then (splitPendingByTyDag R w ty').2 else (splitPendingByTy R w ty').2) →
            (∃ ℓ τ, e = .borrowShr ℓ τ ∧ (SymVal.borrowMut ℓ₀ w).containsLoan ℓ = true) ∨
            (∃ ℓ ty_m, e = .borrowMut ℓ (.ignored ty_m) ∧ ℓ ∈ mutBorrowsInVal (SymVal.borrowMut ℓ₀ w) ∧ (SymVal.borrowMut ℓ₀ w).containsLoan ℓ = true) ∨
            (∃ σ τ_s R_f, e = .projBorrows σ τ_s R_f ∧ R_f = R.filter τ_s.containsRegion ∧ symValContainsSymBTy σ τ_s (SymVal.borrowMut ℓ₀ w)) := fun hsub => by
          rcases ih ty' hsm' hsub with ⟨ℓ, τ, h1, h2⟩ | ⟨ℓ, tm, h1, h2, h3⟩ | ⟨σ, τ, Rf, h1, h2, h3⟩
          · exact Or.inl ⟨ℓ, τ, h1, by simp only [SymVal.containsLoan, Bool.or_eq_true, beq_iff_eq]; exact Or.inr h2⟩
          · exact Or.inr (Or.inl ⟨ℓ, tm, h1, by rw [mem_mutBorrowsInVal_iff] at h2 ⊢; simp only [SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq]; exact Or.inr h2,
              by simp only [SymVal.containsLoan, Bool.or_eq_true, beq_iff_eq]; exact Or.inr h3⟩)
          · exact Or.inr (Or.inr ⟨σ, τ, Rf, h1, h2, .borrowMut h3⟩)
        by_cases hρ : ρ' ∈ R <;> cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, hρ] at he
        · subst he; exact Or.inr (Or.inl ⟨ℓ₀, ty', rfl, by rw [mem_mutBorrowsInVal_iff]; simp [SymVal.containsBorrowMut], by simp [SymVal.containsLoan]⟩)
        · rcases he with rfl | htl
          · exact Or.inr (Or.inl ⟨ℓ₀, ty', rfl, by rw [mem_mutBorrowsInVal_iff]; simp [SymVal.containsBorrowMut], by simp [SymVal.containsLoan]⟩)
          · exact lift_ih (by simpa using htl)
        · exact lift_ih (by simpa using he)
        · exact lift_ih (by simpa using he)
    | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at he
  | tuple vs ih =>
    cases ty with
    | tuple ts =>
      simp only [spSymBMatchesArgTy, Bool.and_eq_true, List.all_eq_true] at hsm
      have he' : ∃ p ∈ vs.attach.zip ts, e ∈ (if isDag then (splitPendingByTyDag R p.1.1 p.2).2 else (splitPendingByTy R p.1.1 p.2).2) := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag,
          List.mem_flatten, List.mem_map, List.map_map, Function.comp_def] at he
        all_goals (rcases he with ⟨_, ⟨p, hp, rfl⟩, hp'⟩; exact ⟨p, hp, hp'⟩)
      rcases he' with ⟨⟨⟨vᵢ, hv⟩, tᵢ⟩, hmem_z, heᵢ⟩
      rcases ih vᵢ hv tᵢ (hsm.2 _ hmem_z) heᵢ with ⟨ℓ, τ, h1, h2⟩ | ⟨ℓ, tm, h1, h2, h3⟩ | ⟨σ, τ, Rf, h1, h2, h3⟩
      · exact Or.inl ⟨ℓ, τ, h1, by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨vᵢ, hv, h2⟩⟩
      · exact Or.inr (Or.inl ⟨ℓ, tm, h1,
          by rw [mem_mutBorrowsInVal_iff] at h2 ⊢; simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨vᵢ, hv, h2⟩,
          by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨vᵢ, hv, h3⟩⟩)
      · exact Or.inr (Or.inr ⟨σ, τ, Rf, h1, h2, .tuple hv h3⟩)
    | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at he
  | array _ vs ih =>
    cases ty with
    | array ty' _ =>
      simp only [spSymBMatchesArgTy, List.all_eq_true] at hsm
      have he' : ∃ vᵢ ∈ vs, e ∈ (if isDag then (splitPendingByTyDag R vᵢ ty').2 else (splitPendingByTy R vᵢ ty').2) := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag,
          List.mem_flatten, List.mem_map, List.map_map, Function.comp_def] at he
        all_goals (rcases he with ⟨_, ⟨⟨vᵢ, hv⟩, _, rfl⟩, hp'⟩; exact ⟨vᵢ, hv, hp'⟩)
      rcases he' with ⟨vᵢ, hv, heᵢ⟩
      rcases ih vᵢ hv ty' (hsm ⟨vᵢ, hv⟩ (List.mem_attach _ _)) heᵢ with ⟨ℓ, τ, h1, h2⟩ | ⟨ℓ, tm, h1, h2, h3⟩ | ⟨σ, τ, Rf, h1, h2, h3⟩
      · exact Or.inl ⟨ℓ, τ, h1, by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨vᵢ, hv, h2⟩⟩
      · exact Or.inr (Or.inl ⟨ℓ, tm, h1,
          by rw [mem_mutBorrowsInVal_iff] at h2 ⊢; simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨vᵢ, hv, h2⟩,
          by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨vᵢ, hv, h3⟩⟩)
      · exact Or.inr (Or.inr ⟨σ, τ, Rf, h1, h2, .array hv h3⟩)
    | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at he
  | slice _ vs ih =>
    cases ty with
    | slice ty' =>
      simp only [spSymBMatchesArgTy, List.all_eq_true] at hsm
      have he' : ∃ vᵢ ∈ vs, e ∈ (if isDag then (splitPendingByTyDag R vᵢ ty').2 else (splitPendingByTy R vᵢ ty').2) := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag,
          List.mem_flatten, List.mem_map, List.map_map, Function.comp_def] at he
        all_goals (rcases he with ⟨_, ⟨⟨vᵢ, hv⟩, _, rfl⟩, hp'⟩; exact ⟨vᵢ, hv, hp'⟩)
      rcases he' with ⟨vᵢ, hv, heᵢ⟩
      rcases ih vᵢ hv ty' (hsm ⟨vᵢ, hv⟩ (List.mem_attach _ _)) heᵢ with ⟨ℓ, τ, h1, h2⟩ | ⟨ℓ, tm, h1, h2, h3⟩ | ⟨σ, τ, Rf, h1, h2, h3⟩
      · exact Or.inl ⟨ℓ, τ, h1, by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨vᵢ, hv, h2⟩⟩
      · exact Or.inr (Or.inl ⟨ℓ, tm, h1,
          by rw [mem_mutBorrowsInVal_iff] at h2 ⊢; simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨vᵢ, hv, h2⟩,
          by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨vᵢ, hv, h3⟩⟩)
      · exact Or.inr (Or.inr ⟨σ, τ, Rf, h1, h2, .slice hv h3⟩)
    | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at he

private theorem sp_pipeEntries_containsLoan (isDag : Bool) (R : List RegionVar) (v : SymVal) (ty : SymTy)
    (hsm : spSymBMatchesArgTy v ty = true)
    {e : AbsProjEntry} (he : e ∈ (if isDag then (splitPendingByTyDag R v ty).2 else (splitPendingByTy R v ty).2))
    {ℓ' : LLBC.Loan} (hce : e.containsLoan ℓ' = true) : v.containsLoan ℓ' = true := by
  rcases sp_pipeEntries_elem_cases isDag R v ty hsm he with ⟨ℓ, τ, rfl, hv⟩ | ⟨ℓ, tm, rfl, _, hv⟩ | ⟨_, _, _, rfl, _⟩
  · simp [AbsProjEntry.containsLoan] at hce; rwa [hce]
  · simp [AbsProjEntry.containsLoan, SymVal.containsLoan] at hce; rwa [hce]
  · simp [AbsProjEntry.containsLoan] at hce

private theorem sp_pipeEntries_no_hasLoanMutAt (isDag : Bool) (R : List RegionVar)
    (v : SymVal) (ty : SymTy) (hsm : spSymBMatchesArgTy v ty = true) (ℓ' : LLBC.Loan) (ty' : SymTy) :
    ∀ e ∈ (if isDag then (splitPendingByTyDag R v ty).2 else (splitPendingByTy R v ty).2),
      ¬ (e = .loanMut ℓ' ty' ∨ (∃ ℓ₀ v₀, e = .borrowMut ℓ₀ v₀ ∧ SymValHasLoanMutAt ℓ' ty' v₀) ∨
        (∃ ℓ₀ v₀, e = .loanShr ℓ₀ v₀ ∧ SymValHasLoanMutAt ℓ' ty' v₀)) := by
  intro e he hsub
  rcases sp_pipeEntries_elem_cases isDag R v ty hsm he with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩
  · rcases hsub with h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
  · rcases hsub with h | ⟨_, _, h, h1⟩ | ⟨_, _, h, _⟩
    · cases h
    · cases h; cases h1
    · cases h
  · rcases hsub with h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h

private theorem sp_pipeEntries_symB (isDag : Bool) (R : List RegionVar)
    (v : SymVal) (ty : SymTy) (hsm : spSymBMatchesArgTy v ty = true) {σ : SymId} {r : RegionVar} {τ_s : SymTy} {e : AbsProjEntry}
    (he : e ∈ (if isDag then (splitPendingByTyDag R v ty).2 else (splitPendingByTy R v ty).2)) :
    ((∃ rs, e = .projLoans σ τ_s rs ∧ r ∈ rs ∨ e = .projBorrows σ τ_s rs ∧ r ∈ rs ∨
        ∃ il, e = .symProj σ τ_s rs il ∧ r ∈ rs) → symValContainsSymBTy σ τ_s v ∧ τ_s.containsRegion r = true) ∧
    (¬ ((∃ ℓ w, e = .borrowMut ℓ w ∧ symValContainsSymBTy σ τ_s w) ∨
        (∃ ℓ s, e = .loanShr ℓ s ∧ symValContainsSymBTy σ τ_s s))) := by
  rcases sp_pipeEntries_elem_cases isDag R v ty hsm he with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨σ', τ', Rf, rfl, hRf, hsb⟩
  · refine ⟨fun ⟨_, h⟩ => ?_, fun h => ?_⟩
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> cases h
    · rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
  · refine ⟨fun ⟨_, h⟩ => ?_, fun h => ?_⟩
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ <;> cases h
    · rcases h with ⟨_, _, h, h1⟩ | ⟨_, _, h, _⟩
      · cases h; cases h1
      · cases h
  · refine ⟨fun ⟨rs, h⟩ => ?_, fun h => by rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h⟩
    rcases h with ⟨h, _⟩ | ⟨h, hr⟩ | ⟨_, h, _⟩
    · cases h
    · cases h; rw [hRf, List.mem_filter] at hr; exact ⟨hsb, hr.2⟩
    · cases h

private theorem sp_allLoans_sub_core {Ω Ω₁ Ω₂ Ω_fin : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} (isDag : Bool) (R_all : List RegionVar)
    (hsm : spSymBMatchesArgTy v_inner ty_in = true)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (if isDag then (splitPendingByTyDag R_all v_inner ty_in).1 else (splitPendingByTy R_all v_inner ty_in).1) = some Ω₂)
    (hvo_sub : ∀ ℓ', (if isDag then (splitPendingByTyDag R_all v_inner ty_in).1 else (splitPendingByTy R_all v_inner ty_in).1).containsLoan ℓ' = true →
      v_inner.containsLoan ℓ' = true)
    (habs_fin : ∀ B ∈ Ω_fin.abs, ∀ e ∈ B.entries, (∃ C ∈ Ω₂.abs, e ∈ C.entries) ∨
      (∃ R_t, e ∈ (if isDag then (splitPendingByTyDag R_t v_inner ty_in).2 else (splitPendingByTy R_t v_inner ty_in).2)))
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons) (hst_fin : Ω_fin.staticLoans = Ω₁.staticLoans) :
    ∀ ℓ' ∈ Ω_fin.allLoans, ℓ' ∈ Ω.allLoans := by
  have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
  obtain ⟨A_o, outerEs, hfa_o, _, _, _, hve, rfl⟩ := splitPending_absHole_read_replace hloan₁ hupd₂
  have ⟨hΩ₁_sub, hvin_sub⟩ := sp_containsLoan_of_write_bot hbor hupd₁
  have hmem_Ω₂ : ∀ A ∈ (Ω₁.updateAbsEntries outerId (A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1))).abs,
      ∀ e ∈ A.entries, ∀ ℓ', e.containsLoan ℓ' = true → Ω.containsLoan ℓ' := by
    intro A hA e he ℓ' hce; simp only [SymState.updateAbsEntries, List.mem_map] at hA; rcases hA with ⟨B, hB, rfl⟩
    by_cases hBo : B.id = outerId
    · simp only [beq_iff_eq.mpr hBo, ↓reduceIte, List.mem_append] at he
      rcases he with (hpre | hout) | hsuf
      · exact hΩ₁_sub ℓ' (Or.inr (Or.inr (Or.inr ⟨A_o, sp_findAbs?_mem hfa_o, List.any_eq_true.mpr ⟨e, List.mem_of_mem_take hpre, hce⟩⟩)))
      · exact hvin_sub ℓ' (by simp [SymVal.containsLoan, hvo_sub ℓ' (sp_valToAbsEntries?_containsLoan hve ℓ' ⟨e, hout, hce⟩)])
      · exact hΩ₁_sub ℓ' (Or.inr (Or.inr (Or.inr ⟨A_o, sp_findAbs?_mem hfa_o, List.any_eq_true.mpr ⟨e, List.mem_of_mem_drop hsuf, hce⟩⟩)))
    · simp only [beq_false_of_ne hBo, Bool.false_eq_true, ↓reduceIte] at he
      exact hΩ₁_sub ℓ' (Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, hce⟩⟩)))
  intro ℓ' hℓ'; rw [mem_allLoans_iff_containsLoan] at hℓ' ⊢
  rcases hℓ' with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hst | ⟨B, hB, hBc⟩
  · exact hΩ₁_sub ℓ' (Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc_fin] using hx, hv⟩)
  · exact hΩ₁_sub ℓ' (Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, han_fin] using hu, hv⟩))
  · exact hΩ₁_sub ℓ' (Or.inr (Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hst_fin] using hst))))
  · rw [RegionAbs.containsLoan, List.any_eq_true] at hBc; rcases hBc with ⟨e, he, hce⟩
    rcases habs_fin B hB e he with ⟨C, hC, heC⟩ | ⟨R_t, heP⟩
    · exact hmem_Ω₂ C hC e heC ℓ' hce
    · exact hvin_sub ℓ' (by simp [SymVal.containsLoan, sp_pipeEntries_containsLoan isDag R_t v_inner ty_in hsm heP hce])

private theorem sp_abs_fin_single {Ω₂ : SymState} {pipeId : AbsId} {A_pipe : RegionAbs}
    {pipeEs : List AbsProjEntry} (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (v_inner : SymVal) (ty_in : SymTy) (R_reg : List RegionVar)
    (e_eq : pipeEs = (splitPendingByTy R_reg v_inner ty_in).2) :
    ∀ B ∈ (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ pipeEs)).abs, ∀ e ∈ B.entries,
      (∃ C ∈ Ω₂.abs, e ∈ C.entries) ∨ (∃ R_t, e ∈ (splitPendingByTy R_t v_inner ty_in).2) := by
  intro B hB e he; simp only [SymState.updateAbsEntries, List.mem_map] at hB; rcases hB with ⟨C, hC, rfl⟩
  by_cases hCp : C.id = pipeId
  · simp only [beq_iff_eq.mpr hCp, ↓reduceIte, List.mem_append, e_eq] at he
    exact he.elim (fun h1 => Or.inl ⟨A_pipe, sp_findAbs?_mem hpipe, h1⟩) (fun h2 => Or.inr ⟨R_reg, h2⟩)
  · simp only [beq_false_of_ne hCp, Bool.false_eq_true, ↓reduceIte] at he; exact Or.inl ⟨C, hC, he⟩

private theorem sp_abs_fin_multi {Ω₂ : SymState} (targets : List SplitPendingTarget) (v_inner : SymVal) (ty_in : SymTy) :
    ∀ B ∈ (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).abs, ∀ e ∈ B.entries,
      (∃ C ∈ Ω₂.abs, e ∈ C.entries) ∨ (∃ R_t, e ∈ (splitPendingByTyDag R_t v_inner ty_in).2) := by
  intro B hB e he; simp only [updateAbsListMultiSplit, List.mem_map] at hB; rcases hB with ⟨C, hC, rfl⟩
  cases hfind : targets.find? (fun t => t.pipeId == C.id) with
  | none => simp only [hfind] at he; exact Or.inl ⟨C, hC, he⟩
  | some t => simp only [hfind, List.mem_append] at he; exact he.elim (fun h1 => Or.inl ⟨C, hC, h1⟩) (fun h2 => Or.inr ⟨t.R_reg, h2⟩)

/-- Active-loan monotonicity `Ω_fin.allLoans ⊆ Ω.allLoans` for `splitPendingMutBorrow`. -/
theorem splitPending_allLoans_sub_single
    {Ω Ω₁ Ω₂ : SymState} {outerId pipeId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} {R_reg : List RegionVar} {A_pipe : RegionAbs}
    (hwf : PartialStateWF krate Ω) (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner)) (hvalid : v_inner.canSplitPendingMut = true)
    (hsplitOK : splitPendingArgOK R_reg v_inner ty_in = true) (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁ (splitPendingByTy R_reg v_inner ty_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe) :
    ∀ ℓ' ∈ (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)).allLoans, ℓ' ∈ Ω.allLoans := by
  have hvWF := reorgWF_valWF_allowRes_false ((ValWF.borrowMut_iff ℓ v_inner).mp (PartialStateWF_read?_hole hwf hbor))
    (reorgWF_canSplitPendingMut_imp hvalid).1
  obtain ⟨hvo_wf, _, _, _, _, _, hvo_mb, hvo_sb, _, hvo_ml, hvo_sl⟩ := reorgWF_splitPendingByTy_spec R_reg v_inner ty_in hvWF hvalid hsplitOK
  have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
  obtain ⟨_, _, _, _, _, _, _, hΩ₂⟩ := splitPending_absHole_read_replace hloan₁ hupd₂
  refine sp_allLoans_sub_core false R_reg (sp_symBMatchesArgTy_of_argOK R_reg v_inner ty_in (Or.inl hsplitOK))
    hloan hbor hupd₁ hupd₂ (fun ℓ' hℓ' => ?_) (sp_abs_fin_single hpipe v_inner ty_in R_reg rfl)
    (by rw [hΩ₂]; rfl) (by rw [hΩ₂]; rfl) (by rw [hΩ₂]; rfl)
  simp only [Bool.false_eq_true, ↓reduceIte] at hℓ' ⊢
  rw [sp_val_containsLoan_iff_lists] at hℓ' ⊢
  rcases hℓ' with h | h | h | h | h
  · have hc := List.count_pos_iff.mpr h; rw [hvo_ml] at hc; exact Or.inl (List.count_pos_iff.mp hc)
  · have hc := List.count_pos_iff.mpr h; rw [hvo_sl] at hc; exact Or.inr (Or.inl (List.count_pos_iff.mp hc))
  · have hc := List.count_pos_iff.mpr h; have := hvo_mb ℓ'; exact Or.inr (Or.inr (Or.inl (List.count_pos_iff.mp (by omega))))
  · have hc := List.count_pos_iff.mpr h; have := hvo_sb ℓ'; exact Or.inr (Or.inr (Or.inr (Or.inl (List.count_pos_iff.mp (by omega)))))
  · rw [hvo_wf.resBorrowsInVal_eq_nil] at h; cases h

/-- Active-loan monotonicity `Ω_fin.allLoans ⊆ Ω.allLoans` for `splitPendingMutBorrowMulti`. -/
theorem splitPending_allLoans_sub_multi
    {Ω Ω₁ Ω₂ : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} {targets : List SplitPendingTarget}
    (hwf : PartialStateWF krate Ω) (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner)) (hvalid : v_inner.canSplitPendingMut = true)
    (hsplitOK : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some Ω₂) :
    ∀ ℓ' ∈ (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).allLoans, ℓ' ∈ Ω.allLoans := by
  let R_all := targets.flatMap SplitPendingTarget.R_reg
  have hvWF := reorgWF_valWF_allowRes_false ((ValWF.borrowMut_iff ℓ v_inner).mp (PartialStateWF_read?_hole hwf hbor))
    (reorgWF_canSplitPendingMut_imp hvalid).1
  obtain ⟨hvo_wf, _, _, _, _, _, hvo_mb, hvo_sb, _, hvo_ml, hvo_sl⟩ := reorgWF_splitPendingByTyDag_spec R_all v_inner ty_in hvWF hvalid hsplitOK
  have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
  obtain ⟨_, _, _, _, _, _, _, hΩ₂⟩ := splitPending_absHole_read_replace hloan₁ hupd₂
  refine sp_allLoans_sub_core true R_all (sp_symBMatchesArgTy_of_argOK R_all v_inner ty_in (Or.inr hsplitOK))
    hloan hbor hupd₁ hupd₂ (fun ℓ' hℓ' => ?_) (sp_abs_fin_multi targets v_inner ty_in)
    (by rw [hΩ₂]; rfl) (by rw [hΩ₂]; rfl) (by rw [hΩ₂]; rfl)
  simp only [↓reduceIte] at hℓ' ⊢
  rw [sp_val_containsLoan_iff_lists] at hℓ' ⊢
  rcases hℓ' with h | h | h | h | h
  · have hc := List.count_pos_iff.mpr h; rw [hvo_ml] at hc; exact Or.inl (List.count_pos_iff.mp hc)
  · have hc := List.count_pos_iff.mpr h; rw [hvo_sl] at hc; exact Or.inr (Or.inl (List.count_pos_iff.mp hc))
  · have hc := List.count_pos_iff.mpr h; have := hvo_mb ℓ'; exact Or.inr (Or.inr (Or.inl (List.count_pos_iff.mp (by omega))))
  · have hc := List.count_pos_iff.mpr h; have := hvo_sb ℓ'; exact Or.inr (Or.inr (Or.inr (Or.inl (List.count_pos_iff.mp (by omega)))))
  · rw [hvo_wf.resBorrowsInVal_eq_nil] at h; cases h

private def spEntryElemProp (w : SymVal) (e : AbsProjEntry) : Prop :=
  match e with
  | .loanMut ℓ τ => SymValHasLoanMutAt ℓ τ w
  | .borrowMut _ v =>
      (∀ ℓ' ty', SymValHasLoanMutAt ℓ' ty' v → SymValHasLoanMutAt ℓ' ty' w) ∧
      (∀ σ τ_s, symValContainsSymBTy σ τ_s v → symValContainsSymBTy σ τ_s w)
  | .loanShr _ s =>
      (∀ ℓ' ty', SymValHasLoanMutAt ℓ' ty' s → SymValHasLoanMutAt ℓ' ty' w) ∧
      (∀ σ τ_s, symValContainsSymBTy σ τ_s s → symValContainsSymBTy σ τ_s w)
  | .borrowShr _ _ => True
  | .projBorrows σ τ_s rs => symValContainsSymBTy σ τ_s w ∧ ∀ r ∈ rs, τ_s.containsRegion r = true
  | .projLoans _ _ _ | .symProj _ _ _ _ => False

private theorem sp_valToAbsEntries?_elem_cases :
    ∀ (w : SymVal) (es : List AbsProjEntry), valToAbsEntries? w = some es → ∀ e ∈ es, spEntryElemProp w e := by
  intro w
  induction w using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ | borrowFake _ =>
    intro es hve e he; rw [valToAbsEntries?] at hve; injection hve with h'; subst h'; cases he
  | borrowRes _ _ =>
    intro es hve e he; rw [valToAbsEntries?] at hve; cases hve
  | borrowShr _ _ =>
    intro es hve e he; rw [valToAbsEntries?] at hve; injection hve with h'; subst h'; simp only [List.mem_singleton] at he; subst he; trivial
  | loanMut _ _ =>
    intro es hve e he; rw [valToAbsEntries?] at hve; injection hve with h'; subst h'; simp only [List.mem_singleton] at he; subst he; exact .loanMut
  | borrowMut _ _ _ =>
    intro es hve e he; rw [valToAbsEntries?] at hve; injection hve with h'; subst h'; simp only [List.mem_singleton] at he; subst he
    exact ⟨fun _ _ => .borrowMut, fun _ _ => .borrowMut⟩
  | loanShr _ _ _ =>
    intro es hve e he; rw [valToAbsEntries?] at hve; injection hve with h'; subst h'; simp only [List.mem_singleton] at he; subst he
    exact ⟨fun _ _ => .loanShr, fun _ _ => .loanShr⟩
  | symB _ _ =>
    intro es hve e he; rw [valToAbsEntries?] at hve; split at hve <;> injection hve with h' <;> subst h'
    · cases he
    · simp only [List.mem_singleton] at he; subst he
      exact ⟨.symB, fun r hr => (SymTy.containsRegion_iff_mem_allRegions r _).mpr (List.mem_eraseDups.mp (List.mem_filter.mp hr).1)⟩
  | box _ ih =>
    intro es hve e he; rw [valToAbsEntries?] at hve; have h := ih es hve e he
    cases e with
    | loanMut _ _ => exact .box h
    | borrowMut _ _ | loanShr _ _ => exact ⟨fun ℓ' ty' hm => .box (h.1 ℓ' ty' hm), fun σ τ_s hs => .box (h.2 σ τ_s hs)⟩
    | projBorrows _ _ _ => exact ⟨.box h.1, h.2⟩
    | borrowShr _ _ => trivial
    | projLoans _ _ _ | symProj _ _ _ _ => exact False.elim h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro es hve e he; rw [valToAbsEntries?] at hve
    have aux : ∀ gs es', (∀ g ∈ gs, ∀ es_g, valToAbsEntries? g = some es_g → e ∈ es_g → spEntryElemProp g e) →
        valListToAbsEntries? gs = some es' → e ∈ es' → ∃ g ∈ gs, spEntryElemProp g e := by
      intro gs es' hrec hlist he'; induction gs generalizing es' with
      | nil => rw [valListToAbsEntries?] at hlist; injection hlist with h'; subst h'; cases he'
      | cons g rest ihg =>
        rw [valListToAbsEntries?] at hlist
        cases hg : valToAbsEntries? g with | none => simp [hg] at hlist | some es_g =>
          rw [hg] at hlist; cases hr : valListToAbsEntries? rest with | none => simp [hr] at hlist | some es_r =>
            rw [hr] at hlist; injection hlist with h'; subst h'
            rcases List.mem_append.mp he' with h1 | h2
            · exact ⟨g, .head _, hrec g (.head _) es_g hg h1⟩
            · obtain ⟨g', hg', hsub⟩ := ihg es_r (fun z hz => hrec z (.tail _ hz)) hr h2; exact ⟨g', .tail _ hg', hsub⟩
    obtain ⟨f, hf, h⟩ := aux fs es (fun g hg es_g hvg heg => ih g hg es_g hvg e heg) hve he
    cases e with
    | loanMut _ _ => first | exact .tuple hf h | exact .variant hf h | exact .array hf h | exact .slice hf h
    | borrowMut _ _ | loanShr _ _ =>
      refine ⟨fun ℓ' ty' hm => ?_, fun σ τ_s hs => ?_⟩
      · first | exact .tuple hf (h.1 ℓ' ty' hm) | exact .variant hf (h.1 ℓ' ty' hm) | exact .array hf (h.1 ℓ' ty' hm) | exact .slice hf (h.1 ℓ' ty' hm)
      · first | exact .tuple hf (h.2 σ τ_s hs) | exact .variant hf (h.2 σ τ_s hs) | exact .array hf (h.2 σ τ_s hs) | exact .slice hf (h.2 σ τ_s hs)
    | projBorrows _ _ _ => refine ⟨?_, h.2⟩; first | exact .tuple hf h.1 | exact .variant hf h.1 | exact .array hf h.1 | exact .slice hf h.1
    | borrowShr _ _ => trivial
    | projLoans _ _ _ | symProj _ _ _ _ => exact False.elim h

private theorem sp_valToAbsEntries?_hasLoanMutAt {ℓ' : LLBC.Loan} {ty' : SymTy}
    {w : SymVal} {es : List AbsProjEntry} (hve : valToAbsEntries? w = some es) :
    (∃ e ∈ es, e = .loanMut ℓ' ty' ∨ (∃ ℓ₀ v₀, e = .borrowMut ℓ₀ v₀ ∧ SymValHasLoanMutAt ℓ' ty' v₀) ∨
      (∃ ℓ₀ v₀, e = .loanShr ℓ₀ v₀ ∧ SymValHasLoanMutAt ℓ' ty' v₀)) → SymValHasLoanMutAt ℓ' ty' w := by
  rintro ⟨e, he, hsub⟩; have hc := sp_valToAbsEntries?_elem_cases w es hve e he
  rcases hsub with rfl | ⟨_, _, rfl, h1⟩ | ⟨_, _, rfl, h1⟩ <;> first | exact hc | exact hc.1 ℓ' ty' h1

private theorem sp_split_out_rev (isDag : Bool) (R : List RegionVar) :
    ∀ (v : SymVal) (ty : SymTy),
      spSymBMatchesArgTy v ty = true →
      let vo := if isDag then (splitPendingByTyDag R v ty).1 else (splitPendingByTy R v ty).1
      (∀ ℓ' ty', SymValHasLoanMutAt ℓ' ty' vo → SymValHasLoanMutAt ℓ' ty' v) ∧
      (∀ σ τ_s, symValContainsSymBTy σ τ_s vo → symValContainsSymBTy σ τ_s v) ∧
      (∀ ℓ', ℓ' ∈ mutBorrowsInVal vo → ℓ' ∈ mutBorrowsInVal v) := by
  intro v; induction v using SymVal.ind with
  | symB σ ty_s =>
    intro ty hsm
    have hty_eq : ty_s = ty := by simpa [spSymBMatchesArgTy] using hsm
    subst hty_eq
    refine ⟨fun _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩
    · cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at h <;> split at h <;> cases h
    · cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at h <;> split at h <;> (cases h; try exact .symB)
    · cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at h <;> split at h
      · rw [mem_mutBorrowsInVal_iff] at h; simp [SymVal.containsBorrowMut] at h
      · exact h
      · rw [mem_mutBorrowsInVal_iff] at h; simp [SymVal.containsBorrowMut] at h
      · exact h
  | loanMut ℓ₀ τ₀ =>
    intro ty _
    have hsp : (if isDag then (splitPendingByTyDag R (.loanMut ℓ₀ τ₀) ty).1 else (splitPendingByTy R (.loanMut ℓ₀ τ₀) ty).1) = .loanMut ℓ₀ τ₀ := by
      cases isDag <;> cases ty <;> simp [splitPendingByTy, splitPendingByTyDag]
    dsimp only; rw [hsp]; exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩
  | box w ih =>
    intro ty hsm; cases hty : ty with
    | box ty_in =>
      have hih := ih ty_in (by simpa [spSymBMatchesArgTy, hty] using hsm)
      have hsp : (if isDag then (splitPendingByTyDag R (.box w) (.box ty_in)).1 else (splitPendingByTy R (.box w) (.box ty_in)).1) =
          .box (if isDag then (splitPendingByTyDag R w ty_in).1 else (splitPendingByTy R w ty_in).1) := by
        cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag]
      dsimp only; rw [hsp]; refine ⟨fun _ _ h => by cases h with | box h' => exact .box (hih.1 _ _ h'),
        fun _ _ h => by cases h with | box h' => exact .box (hih.2.1 _ _ h'),
        fun _ h => by rw [mem_mutBorrowsInVal_iff] at h ⊢; simpa [SymVal.containsBorrowMut] using
          (mem_mutBorrowsInVal_iff _ _).mp (hih.2.2 _ ((mem_mutBorrowsInVal_iff _ _).mpr (by simpa [SymVal.containsBorrowMut] using h)))⟩
    | _ =>
      dsimp only; cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] <;>
        exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩
  | borrowMut ℓ₀ w ih =>
    intro ty hsm; cases hty : ty with
    | ref ρ' ty_in rk =>
      cases rk with
      | Shared =>
        dsimp only; cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] <;>
          exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩
      | Mut =>
        have hih := ih ty_in (by simpa [spSymBMatchesArgTy, hty] using hsm)
        have hsp : (if isDag then (splitPendingByTyDag R (.borrowMut ℓ₀ w) (.ref ρ' ty_in .Mut)).1
            else (splitPendingByTy R (.borrowMut ℓ₀ w) (.ref ρ' ty_in .Mut)).1) =
            if R.contains ρ' then (if isDag then (splitPendingByTyDag R w ty_in).1 else (splitPendingByTy R w ty_in).1)
            else .borrowMut ℓ₀ (if isDag then (splitPendingByTyDag R w ty_in).1 else (splitPendingByTy R w ty_in).1) := by
          cases isDag
          · simp only [Bool.false_eq_true, ↓reduceIte, splitPendingByTy]; split <;> rfl
          · simp only [↓reduceIte, splitPendingByTyDag]; split <;> rfl
        dsimp only; rw [hsp]; split
        · exact ⟨fun _ _ h => .borrowMut (hih.1 _ _ h), fun _ _ h => .borrowMut (hih.2.1 _ _ h),
            fun _ h => by rw [mem_mutBorrowsInVal_iff] at h ⊢; simp [SymVal.containsBorrowMut, (mem_mutBorrowsInVal_iff _ _).mp (hih.2.2 _ ((mem_mutBorrowsInVal_iff _ _).mpr h))]⟩
        · exact ⟨fun _ _ h => by cases h with | borrowMut h' => exact .borrowMut (hih.1 _ _ h'),
            fun _ _ h => by cases h with | borrowMut h' => exact .borrowMut (hih.2.1 _ _ h'),
            fun _ h => by
              rw [mem_mutBorrowsInVal_iff] at h ⊢; simp only [SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at h ⊢
              exact Or.elim h Or.inl (fun hm => Or.inr ((mem_mutBorrowsInVal_iff _ _).mp (hih.2.2 _ ((mem_mutBorrowsInVal_iff _ _).mpr hm))))⟩
    | _ =>
      dsimp only; cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] <;>
        exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩
  | tuple vs ih =>
    intro ty hsm; cases hty : ty with
    | tuple ts =>
      simp only [spSymBMatchesArgTy, hty, Bool.and_eq_true, List.all_eq_true] at hsm
      have hsp : (if isDag then (splitPendingByTyDag R (.tuple vs) (.tuple ts)).1 else (splitPendingByTy R (.tuple vs) (.tuple ts)).1) =
          .tuple ((vs.attach.zip ts).map fun p => if isDag then (splitPendingByTyDag R p.1.1 p.2).1 else (splitPendingByTy R p.1.1 p.2).1) := by
        cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, List.map_map, Function.comp_def]
      dsimp only; rw [hsp]; refine ⟨fun _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩
      · cases h with | tuple hm h' =>
          simp only [List.mem_map] at hm; rcases hm with ⟨⟨⟨vᵢ, hv⟩, tᵢ⟩, hmem_z, rfl⟩
          exact .tuple hv ((ih vᵢ hv tᵢ (hsm.2 _ hmem_z)).1 _ _ h')
      · cases h with | tuple hm h' =>
          simp only [List.mem_map] at hm; rcases hm with ⟨⟨⟨vᵢ, hv⟩, tᵢ⟩, hmem_z, rfl⟩
          exact .tuple hv ((ih vᵢ hv tᵢ (hsm.2 _ hmem_z)).2.1 _ _ h')
      · rw [mem_mutBorrowsInVal_iff] at h ⊢
        simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h ⊢
        rcases h with ⟨_, ⟨⟨⟨vᵢ, hv⟩, tᵢ⟩, hmem_z, rfl⟩, hm⟩
        exact ⟨vᵢ, hv, (mem_mutBorrowsInVal_iff _ _).mp ((ih vᵢ hv tᵢ (hsm.2 _ hmem_z)).2.2 _ ((mem_mutBorrowsInVal_iff _ _).mpr hm))⟩
    | _ =>
      dsimp only; cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] <;>
        exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩
  | array elem vs ih =>
    intro ty hsm; cases hty : ty with
    | array ty_in len =>
      simp only [spSymBMatchesArgTy, hty, List.all_eq_true] at hsm
      have hsp : (if isDag then (splitPendingByTyDag R (.array elem vs) (.array ty_in len)).1 else (splitPendingByTy R (.array elem vs) (.array ty_in len)).1) =
          .array elem (vs.attach.map fun vᵢ => if isDag then (splitPendingByTyDag R vᵢ.1 ty_in).1 else (splitPendingByTy R vᵢ.1 ty_in).1) := by
        cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, List.map_map, Function.comp_def]
      dsimp only; rw [hsp]; refine ⟨fun _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩
      · cases h with | array hm h' =>
          simp only [List.mem_map] at hm; rcases hm with ⟨⟨vᵢ, hv⟩, _, rfl⟩
          exact .array hv ((ih vᵢ hv ty_in (hsm ⟨vᵢ, hv⟩ (List.mem_attach _ _))).1 _ _ h')
      · cases h with | array hm h' =>
          simp only [List.mem_map] at hm; rcases hm with ⟨⟨vᵢ, hv⟩, _, rfl⟩
          exact .array hv ((ih vᵢ hv ty_in (hsm ⟨vᵢ, hv⟩ (List.mem_attach _ _))).2.1 _ _ h')
      · rw [mem_mutBorrowsInVal_iff] at h ⊢
        simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h ⊢
        rcases h with ⟨_, ⟨vᵢ, hv, rfl⟩, hm⟩
        exact ⟨vᵢ, hv, (mem_mutBorrowsInVal_iff _ _).mp ((ih vᵢ hv ty_in (hsm ⟨vᵢ, hv⟩ (List.mem_attach _ _))).2.2 _ ((mem_mutBorrowsInVal_iff _ _).mpr hm))⟩
    | _ =>
      dsimp only; cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] <;>
        exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩
  | slice elem vs ih =>
    intro ty hsm; cases hty : ty with
    | slice ty_in =>
      simp only [spSymBMatchesArgTy, hty, List.all_eq_true] at hsm
      have hsp : (if isDag then (splitPendingByTyDag R (.slice elem vs) (.slice ty_in)).1 else (splitPendingByTy R (.slice elem vs) (.slice ty_in)).1) =
          .slice elem (vs.attach.map fun vᵢ => if isDag then (splitPendingByTyDag R vᵢ.1 ty_in).1 else (splitPendingByTy R vᵢ.1 ty_in).1) := by
        cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, List.map_map, Function.comp_def]
      dsimp only; rw [hsp]; refine ⟨fun _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩
      · cases h with | slice hm h' =>
          simp only [List.mem_map] at hm; rcases hm with ⟨⟨vᵢ, hv⟩, _, rfl⟩
          exact .slice hv ((ih vᵢ hv ty_in (hsm ⟨vᵢ, hv⟩ (List.mem_attach _ _))).1 _ _ h')
      · cases h with | slice hm h' =>
          simp only [List.mem_map] at hm; rcases hm with ⟨⟨vᵢ, hv⟩, _, rfl⟩
          exact .slice hv ((ih vᵢ hv ty_in (hsm ⟨vᵢ, hv⟩ (List.mem_attach _ _))).2.1 _ _ h')
      · rw [mem_mutBorrowsInVal_iff] at h ⊢
        simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h ⊢
        rcases h with ⟨_, ⟨vᵢ, hv, rfl⟩, hm⟩
        exact ⟨vᵢ, hv, (mem_mutBorrowsInVal_iff _ _).mp ((ih vᵢ hv ty_in (hsm ⟨vᵢ, hv⟩ (List.mem_attach _ _))).2.2 _ ((mem_mutBorrowsInVal_iff _ _).mpr hm))⟩
    | _ =>
      dsimp only; cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] <;>
        exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩
  | variant _ _ _ _ _ =>
    intro ty _; cases ty <;> cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] <;>
      exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩
  | borrowShr ℓ₀ ty₀ =>
    intro ty _; cases ty with
    | ref ρ' inner rk =>
      cases rk with
      | Mut => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] <;> exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩
      | Shared =>
        refine ⟨fun _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩
        all_goals cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at h <;> split at h <;>
          first | cases h | (rw [mem_mutBorrowsInVal_iff] at h; simp [SymVal.containsBorrowMut] at h)
    | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] <;> exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩
  | _ =>
    intro ty _; cases ty <;> cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] <;>
      exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩

private theorem sp_valPred_plug (P : SymVal → Prop)
    (hbox : ∀ w, P (.box w) ↔ P w) (hbm : ∀ ℓ w, P (.borrowMut ℓ w) ↔ P w)
    (hls : ∀ ℓ w, P (.loanShr ℓ w) ↔ P w) (htup : ∀ fs, P (.tuple fs) ↔ ∃ f ∈ fs, P f)
    (hvar : ∀ id vid disc fs, P (.variant id vid disc fs) ↔ ∃ f ∈ fs, P f)
    (harr : ∀ t fs, P (.array t fs) ↔ ∃ f ∈ fs, P f) (hsli : ∀ t fs, P (.slice t fs) ↔ ∃ f ∈ fs, P f)
    (hbot : ∀ ty_b, ¬ P (.bot ty_b)) {v_old : SymVal} {ty_b : SymTy} :
    ∀ (C : SymValCtx), (P v_old → P (C.plug v_old)) ∧ (P (C.plug (.bot ty_b)) → P (C.plug v_old)) := by
  intro C; induction C with
  | hole => exact ⟨id, fun h => False.elim (hbot ty_b h)⟩
  | box C' ih => simp only [SymValCtx.plug, hbox]; exact ih
  | borrowMut _ C' ih => simp only [SymValCtx.plug, hbm]; exact ih
  | loanShr _ C' ih => simp only [SymValCtx.plug, hls]; exact ih
  | tuple _ C' _ ih =>
    simp only [SymValCtx.plug, htup, List.mem_append, List.mem_cons]
    exact ⟨fun h => ⟨_, Or.inr (Or.inl rfl), ih.1 h⟩, fun ⟨f, hf, pf⟩ => by
      rcases hf with h1 | rfl | h2
      · exact ⟨f, Or.inl h1, pf⟩
      · exact ⟨_, Or.inr (Or.inl rfl), ih.2 pf⟩
      · exact ⟨f, Or.inr (Or.inr h2), pf⟩⟩
  | variant _ _ _ _ C' _ ih =>
    simp only [SymValCtx.plug, hvar, List.mem_append, List.mem_cons]
    exact ⟨fun h => ⟨_, Or.inr (Or.inl rfl), ih.1 h⟩, fun ⟨f, hf, pf⟩ => by
      rcases hf with h1 | rfl | h2
      · exact ⟨f, Or.inl h1, pf⟩
      · exact ⟨_, Or.inr (Or.inl rfl), ih.2 pf⟩
      · exact ⟨f, Or.inr (Or.inr h2), pf⟩⟩
  | array _ _ C' _ ih =>
    simp only [SymValCtx.plug, harr, List.mem_append, List.mem_cons]
    exact ⟨fun h => ⟨_, Or.inr (Or.inl rfl), ih.1 h⟩, fun ⟨f, hf, pf⟩ => by
      rcases hf with h1 | rfl | h2
      · exact ⟨f, Or.inl h1, pf⟩
      · exact ⟨_, Or.inr (Or.inl rfl), ih.2 pf⟩
      · exact ⟨f, Or.inr (Or.inr h2), pf⟩⟩
  | slice _ _ C' _ ih =>
    simp only [SymValCtx.plug, hsli, List.mem_append, List.mem_cons]
    exact ⟨fun h => ⟨_, Or.inr (Or.inl rfl), ih.1 h⟩, fun ⟨f, hf, pf⟩ => by
      rcases hf with h1 | rfl | h2
      · exact ⟨f, Or.inl h1, pf⟩
      · exact ⟨_, Or.inr (Or.inl rfl), ih.2 pf⟩
      · exact ⟨f, Or.inr (Or.inr h2), pf⟩⟩

private theorem sp_hasLoanMutAt_plug_bot_or_val {ℓ' : LLBC.Loan} {ty' ty_b : SymTy} {v_old : SymVal} (C : SymValCtx) :
    (SymValHasLoanMutAt ℓ' ty' v_old → SymValHasLoanMutAt ℓ' ty' (C.plug v_old)) ∧
    (SymValHasLoanMutAt ℓ' ty' (C.plug (.bot ty_b)) → SymValHasLoanMutAt ℓ' ty' (C.plug v_old)) :=
  sp_valPred_plug (SymValHasLoanMutAt ℓ' ty')
    (fun _ => ⟨fun h => by cases h with | box h => exact h, .box⟩)
    (fun _ _ => ⟨fun h => by cases h with | borrowMut h => exact h, .borrowMut⟩)
    (fun _ _ => ⟨fun h => by cases h with | loanShr h => exact h, .loanShr⟩)
    (fun _ => ⟨fun h => by cases h with | tuple hm h => exact ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .tuple hm h⟩)
    (fun _ _ _ _ => ⟨fun h => by cases h with | variant hm h => exact ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .variant hm h⟩)
    (fun _ _ => ⟨fun h => by cases h with | array hm h => exact ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .array hm h⟩)
    (fun _ _ => ⟨fun h => by cases h with | slice hm h => exact ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .slice hm h⟩)
    (fun _ h => by cases h) C

private theorem sp_symValContainsSymBTy_plug_bot_or_val {σ : SymId} {τ_s ty_b : SymTy} {v_old : SymVal} (C : SymValCtx) :
    (symValContainsSymBTy σ τ_s v_old → symValContainsSymBTy σ τ_s (C.plug v_old)) ∧
    (symValContainsSymBTy σ τ_s (C.plug (.bot ty_b)) → symValContainsSymBTy σ τ_s (C.plug v_old)) :=
  sp_valPred_plug (symValContainsSymBTy σ τ_s)
    (fun _ => ⟨fun h => by cases h with | box h => exact h, .box⟩)
    (fun _ _ => ⟨fun h => by cases h with | borrowMut h => exact h, .borrowMut⟩)
    (fun _ _ => ⟨fun h => by cases h with | loanShr h => exact h, .loanShr⟩)
    (fun _ => ⟨fun h => by cases h with | tuple hm h => exact ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .tuple hm h⟩)
    (fun _ _ _ _ => ⟨fun h => by cases h with | variant hm h => exact ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .variant hm h⟩)
    (fun _ _ => ⟨fun h => by cases h with | array hm h => exact ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .array hm h⟩)
    (fun _ _ => ⟨fun h => by cases h with | slice hm h => exact ⟨_, hm, h⟩, fun ⟨_, hm, h⟩ => .slice hm h⟩)
    (fun _ h => by cases h) C

private theorem sp_hasLoanMutAt_of_write_bot {Ω Ω₁ : SymState} {h : SymHole} {v_old : SymVal}
    {ty_b : SymTy} (hr : h.read? Ω = some v_old) (hw : h.write? Ω (.bot ty_b) = some Ω₁) :
    (∀ ℓ' ty', hasLoanMutAt Ω₁ ℓ' ty' → hasLoanMutAt Ω ℓ' ty') ∧
    (∀ ℓ' ty', SymValHasLoanMutAt ℓ' ty' v_old → hasLoanMutAt Ω ℓ' ty') := by
  rcases cntWrite?_root_replace hr hw with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
  · refine ⟨fun ℓ' ty' hl => ?_, fun ℓ' ty' hl => Or.inl ⟨x, _, hx, (sp_hasLoanMutAt_plug_bot_or_val (ty_b := ty_b) h.ctx).1 hl⟩⟩
    rcases hl with ⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩ | ⟨A, hA, e, he, hsub⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
        subst hy; exact Or.inl ⟨y, _, hx, (sp_hasLoanMutAt_plug_bot_or_val (ty_b := ty_b) h.ctx).2 hvy⟩
      · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
    · exact Or.inr (Or.inl ⟨u', vu, hu', hvu⟩)
    · exact Or.inr (Or.inr ⟨A, hA, e, he, hsub⟩)
  · refine ⟨fun ℓ' ty' hl => ?_, fun ℓ' ty' hl => Or.inr (Or.inl ⟨u, _, hu, (sp_hasLoanMutAt_plug_bot_or_val (ty_b := ty_b) h.ctx).1 hl⟩)⟩
    rcases hl with ⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩ | ⟨A, hA, e, he, hsub⟩
    · exact Or.inl ⟨y, vy, hy, hvy⟩
    · by_cases huu : u' = u
      · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'
        subst hu'; exact Or.inr (Or.inl ⟨u', _, hu, (sp_hasLoanMutAt_plug_bot_or_val (ty_b := ty_b) h.ctx).2 hvu⟩)
      · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'; exact Or.inr (Or.inl ⟨u', vu, hu', hvu⟩)
    · exact Or.inr (Or.inr ⟨A, hA, e, he, hsub⟩)

private theorem sp_hasLoanMutAt_sub_core {Ω Ω₁ Ω₂ Ω_fin : SymState}
    {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} (isDag : Bool) (R_all : List RegionVar)
    (hsm : spSymBMatchesArgTy v_inner ty_in = true)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (if isDag then (splitPendingByTyDag R_all v_inner ty_in).1 else (splitPendingByTy R_all v_inner ty_in).1) = some Ω₂)
    (habs_fin : ∀ B ∈ Ω_fin.abs, ∀ e ∈ B.entries, (∃ C ∈ Ω₂.abs, e ∈ C.entries) ∨
      (∃ R_t, e ∈ (if isDag then (splitPendingByTyDag R_t v_inner ty_in).2 else (splitPendingByTy R_t v_inner ty_in).2)))
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons) :
    ∀ ℓ' ty', hasLoanMutAt Ω_fin ℓ' ty' → hasLoanMutAt Ω ℓ' ty' := by
  have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
  obtain ⟨A_o, outerEs, hfa_o, _, _, _, hve, rfl⟩ := splitPending_absHole_read_replace hloan₁ hupd₂
  have ⟨hΩ₁_sub, hvin_sub⟩ := sp_hasLoanMutAt_of_write_bot hbor hupd₁
  have hΩ₂_sub : ∀ C ∈ (Ω₁.updateAbsEntries outerId (A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1))).abs,
      ∀ e ∈ C.entries, ∀ ℓ' ty',
      (e = .loanMut ℓ' ty' ∨ (∃ ℓ₀ v₀, e = .borrowMut ℓ₀ v₀ ∧ SymValHasLoanMutAt ℓ' ty' v₀) ∨
        (∃ ℓ₀ v₀, e = .loanShr ℓ₀ v₀ ∧ SymValHasLoanMutAt ℓ' ty' v₀)) → hasLoanMutAt Ω ℓ' ty' := by
    intro C hC e he ℓ' ty' hsub; simp only [SymState.updateAbsEntries, List.mem_map] at hC; rcases hC with ⟨B, hB, rfl⟩
    by_cases hBo : B.id = outerId
    · simp only [beq_iff_eq.mpr hBo, ↓reduceIte, List.mem_append] at he
      rcases he with (hpre | hout) | hsuf
      · exact hΩ₁_sub ℓ' ty' (Or.inr (Or.inr ⟨A_o, sp_findAbs?_mem hfa_o, e, List.mem_of_mem_take hpre, hsub⟩))
      · exact hvin_sub ℓ' ty' (.borrowMut ((sp_split_out_rev isDag R_all v_inner ty_in hsm).1 _ _
          (sp_valToAbsEntries?_hasLoanMutAt hve ⟨e, hout, hsub⟩)))
      · exact hΩ₁_sub ℓ' ty' (Or.inr (Or.inr ⟨A_o, sp_findAbs?_mem hfa_o, e, List.mem_of_mem_drop hsuf, hsub⟩))
    · simp only [beq_false_of_ne hBo, Bool.false_eq_true, ↓reduceIte] at he
      exact hΩ₁_sub ℓ' ty' (Or.inr (Or.inr ⟨B, hB, e, he, hsub⟩))
  intro ℓ' ty' hl; rcases hl with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
  · exact hΩ₁_sub ℓ' ty' (Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc_fin] using hx, hv⟩)
  · exact hΩ₁_sub ℓ' ty' (Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, han_fin] using hu, hv⟩))
  · rcases habs_fin A hA e he with ⟨C, hC, heC⟩ | ⟨R_t, heP⟩
    · exact hΩ₂_sub C hC e heC ℓ' ty' hsub
    · exact False.elim (sp_pipeEntries_no_hasLoanMutAt isDag R_t v_inner ty_in hsm ℓ' ty' e heP hsub)

/-- `hasLoanMutAt` backwards monotonicity `Ω_fin → Ω` across `splitPendingMutBorrow`. -/
theorem splitPending_hasLoanMutAt_sub_single
    {Ω Ω₁ Ω₂ : SymState} {outerId pipeId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} {R_reg : List RegionVar} {A_pipe : RegionAbs}
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hsplitOK : splitPendingArgOK R_reg v_inner ty_in = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁ (splitPendingByTy R_reg v_inner ty_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe) :
    ∀ ℓ' ty', hasLoanMutAt (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)) ℓ' ty' →
      hasLoanMutAt Ω ℓ' ty' := by
  have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
  obtain ⟨_, _, _, _, _, _, _, hΩ₂⟩ := splitPending_absHole_read_replace hloan₁ hupd₂
  exact sp_hasLoanMutAt_sub_core false R_reg (sp_symBMatchesArgTy_of_argOK R_reg v_inner ty_in (Or.inl hsplitOK))
    hloan hbor hupd₁ hupd₂ (sp_abs_fin_single hpipe v_inner ty_in R_reg rfl) (by rw [hΩ₂]; rfl) (by rw [hΩ₂]; rfl)

/-- `hasLoanMutAt` backwards monotonicity `Ω_fin → Ω` across `splitPendingMutBorrowMulti`. -/
theorem splitPending_hasLoanMutAt_sub_multi
    {Ω Ω₁ Ω₂ : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} {targets : List SplitPendingTarget}
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hsplitOK : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some Ω₂) :
    ∀ ℓ' ty', hasLoanMutAt (updateAbsListMultiSplit Ω₂ targets v_inner ty_in) ℓ' ty' → hasLoanMutAt Ω ℓ' ty' := by
  have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
  obtain ⟨_, _, _, _, _, _, _, hΩ₂⟩ := splitPending_absHole_read_replace hloan₁ hupd₂
  exact sp_hasLoanMutAt_sub_core true (targets.flatMap SplitPendingTarget.R_reg)
    (sp_symBMatchesArgTy_of_argOK _ v_inner ty_in (Or.inr hsplitOK))
    hloan hbor hupd₁ hupd₂ (sp_abs_fin_multi targets v_inner ty_in) (by rw [hΩ₂]; rfl) (by rw [hΩ₂]; rfl)

/-! ### 1.2 `ProjSlotTyCoherent`, `hne_pre_suf`, `hm_outer_disj`, & `hdisj_out` -/

private theorem sp_valToAbsEntries?_proj_symB {σ : SymId} {r : RegionVar} {τ_s : SymTy}
    {w : SymVal} {es : List AbsProjEntry} (hve : valToAbsEntries? w = some es) (e : AbsProjEntry) (he : e ∈ es) :
    (∃ rs, e = .projLoans σ τ_s rs ∧ r ∈ rs ∨ e = .projBorrows σ τ_s rs ∧ r ∈ rs ∨
      ∃ il, e = .symProj σ τ_s rs il ∧ r ∈ rs) → symValContainsSymBTy σ τ_s w ∧ τ_s.containsRegion r = true := by
  intro hm; have hc := sp_valToAbsEntries?_elem_cases w es hve e he
  rcases hm with ⟨rs, ⟨rfl, _⟩ | ⟨rfl, hr⟩ | ⟨_, rfl, _⟩⟩ <;> first | exact False.elim hc | exact ⟨hc.1, hc.2 r hr⟩

private theorem sp_valToAbsEntries?_borrow_symB {σ : SymId} {τ_s : SymTy}
    {w : SymVal} {es : List AbsProjEntry} (hve : valToAbsEntries? w = some es) (e : AbsProjEntry) (he : e ∈ es) :
    ((∃ ℓ v, e = .borrowMut ℓ v ∧ symValContainsSymBTy σ τ_s v) ∨
      (∃ ℓ s, e = .loanShr ℓ s ∧ symValContainsSymBTy σ τ_s s)) → symValContainsSymBTy σ τ_s w := by
  intro hm; have hc := sp_valToAbsEntries?_elem_cases w es hve e he
  rcases hm with ⟨_, _, rfl, h1⟩ | ⟨_, _, rfl, h1⟩ <;> exact hc.2 σ τ_s h1

private theorem sp_projTyAt_of_write_bot {Ω Ω₁ : SymState} {h : SymHole} {v_old : SymVal}
    {ty_b : SymTy} (hr : h.read? Ω = some v_old) (hw : h.write? Ω (.bot ty_b) = some Ω₁) :
    (∀ σ r τ, SymStateProjTyAt Ω₁ σ r τ → SymStateProjTyAt Ω σ r τ) ∧
    (∀ σ r τ, symValContainsSymBTy σ τ v_old → τ.containsRegion r = true → SymStateProjTyAt Ω σ r τ) := by
  rcases cntWrite?_root_replace hr hw with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
  · refine ⟨fun σ r τ hp => ?_, fun σ r τ hsb hreg => Or.inr ⟨Or.inl ⟨x, _, hx, (sp_symValContainsSymBTy_plug_bot_or_val (ty_b := ty_b) h.ctx).1 hsb⟩, hreg⟩⟩
    rcases hp with hA | ⟨hb, hreg⟩
    · exact Or.inl hA
    · refine Or.inr ⟨?_, hreg⟩
      rcases hb with ⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩ | hA
      · by_cases hyx : y = x
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
          subst hy; exact Or.inl ⟨y, _, hx, (sp_symValContainsSymBTy_plug_bot_or_val (ty_b := ty_b) h.ctx).2 hvy⟩
        · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
      · exact Or.inr (Or.inl ⟨u', vu, hu', hvu⟩)
      · exact Or.inr (Or.inr hA)
  · refine ⟨fun σ r τ hp => ?_, fun σ r τ hsb hreg => Or.inr ⟨Or.inr (Or.inl ⟨u, _, hu, (sp_symValContainsSymBTy_plug_bot_or_val (ty_b := ty_b) h.ctx).1 hsb⟩), hreg⟩⟩
    rcases hp with hA | ⟨hb, hreg⟩
    · exact Or.inl hA
    · refine Or.inr ⟨?_, hreg⟩
      rcases hb with ⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩ | hA
      · exact Or.inl ⟨y, vy, hy, hvy⟩
      · by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'
          subst hu'; exact Or.inr (Or.inl ⟨u', _, hu, (sp_symValContainsSymBTy_plug_bot_or_val (ty_b := ty_b) h.ctx).2 hvu⟩)
        · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'; exact Or.inr (Or.inl ⟨u', vu, hu', hvu⟩)
      · exact Or.inr (Or.inr hA)

private theorem sp_projSlotTyCoherent_aux {Ω Ω₁ Ω₂ Ω_fin : SymState}
    {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} (isDag : Bool) (R_all : List RegionVar)
    (hsm : spSymBMatchesArgTy v_inner ty_in = true)
    (hcoh : ProjSlotTyCoherent Ω)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (if isDag then (splitPendingByTyDag R_all v_inner ty_in).1 else (splitPendingByTy R_all v_inner ty_in).1) = some Ω₂)
    (habs_fin : ∀ B ∈ Ω_fin.abs, ∀ e ∈ B.entries, (∃ C ∈ Ω₂.abs, e ∈ C.entries) ∨
      (∃ R_t, e ∈ (if isDag then (splitPendingByTyDag R_t v_inner ty_in).2 else (splitPendingByTy R_t v_inner ty_in).2)))
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons) :
    ProjSlotTyCoherent Ω_fin := by
  have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
  obtain ⟨A_o, outerEs, hfa_o, _, _, _, hve, rfl⟩ := splitPending_absHole_read_replace hloan₁ hupd₂
  have ⟨hΩ₁_pr, hvin_pr⟩ := sp_projTyAt_of_write_bot hbor hupd₁
  have hmem : ∀ σ r τ, SymStateProjTyAt Ω_fin σ r τ → SymStateProjTyAt Ω σ r τ := by
    intro σ r τ hp
    have hΩ₂_abs : ∀ C ∈ (Ω₁.updateAbsEntries outerId (A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1))).abs,
        ∀ e ∈ C.entries,
          ((∃ rs, e = .projLoans σ τ rs ∧ r ∈ rs ∨ e = .projBorrows σ τ rs ∧ r ∈ rs ∨
              ∃ il, e = .symProj σ τ rs il ∧ r ∈ rs) → SymStateProjTyAt Ω σ r τ) ∧
          (τ.containsRegion r = true → ((∃ ℓ₀ v₀, e = .borrowMut ℓ₀ v₀ ∧ symValContainsSymBTy σ τ v₀) ∨
              (∃ ℓ₀ s₀, e = .loanShr ℓ₀ s₀ ∧ symValContainsSymBTy σ τ s₀)) → SymStateProjTyAt Ω σ r τ) := by
      intro C hC e he; simp only [SymState.updateAbsEntries, List.mem_map] at hC; rcases hC with ⟨D, hD, rfl⟩
      by_cases hDo : D.id = outerId
      · simp only [beq_iff_eq.mpr hDo, ↓reduceIte, List.mem_append] at he
        rcases he with (hpre | hout) | hsuf
        · exact ⟨fun hm => hΩ₁_pr σ r τ (Or.inl ⟨A_o, sp_findAbs?_mem hfa_o, e, List.mem_of_mem_take hpre, by
              rcases hm with ⟨rs, ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨il, rfl, hr⟩⟩ <;> exact ⟨rfl, hr, rfl⟩⟩),
            fun hreg hm => hΩ₁_pr σ r τ (Or.inr ⟨Or.inr (Or.inr ⟨A_o, sp_findAbs?_mem hfa_o, e, List.mem_of_mem_take hpre, hm⟩), hreg⟩)⟩
        · exact ⟨fun hm => by
              obtain ⟨h1, h2⟩ := sp_valToAbsEntries?_proj_symB hve e hout hm
              exact hvin_pr σ r τ (.borrowMut ((sp_split_out_rev isDag R_all v_inner ty_in hsm).2.1 _ _ h1)) h2,
            fun hreg hm => hvin_pr σ r τ (.borrowMut ((sp_split_out_rev isDag R_all v_inner ty_in hsm).2.1 _ _
              (sp_valToAbsEntries?_borrow_symB hve e hout hm))) hreg⟩
        · exact ⟨fun hm => hΩ₁_pr σ r τ (Or.inl ⟨A_o, sp_findAbs?_mem hfa_o, e, List.mem_of_mem_drop hsuf, by
              rcases hm with ⟨rs, ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨il, rfl, hr⟩⟩ <;> exact ⟨rfl, hr, rfl⟩⟩),
            fun hreg hm => hΩ₁_pr σ r τ (Or.inr ⟨Or.inr (Or.inr ⟨A_o, sp_findAbs?_mem hfa_o, e, List.mem_of_mem_drop hsuf, hm⟩), hreg⟩)⟩
      · simp only [beq_false_of_ne hDo, Bool.false_eq_true, ↓reduceIte] at he
        exact ⟨fun hm => hΩ₁_pr σ r τ (Or.inl ⟨D, hD, e, he, by
            rcases hm with ⟨rs, ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨il, rfl, hr⟩⟩ <;> exact ⟨rfl, hr, rfl⟩⟩),
          fun hreg hm => hΩ₁_pr σ r τ (Or.inr ⟨Or.inr (Or.inr ⟨D, hD, e, he, hm⟩), hreg⟩)⟩
    rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hreg⟩
    · have hm' : ∃ rs, e = .projLoans σ τ rs ∧ r ∈ rs ∨ e = .projBorrows σ τ rs ∧ r ∈ rs ∨
          ∃ il, e = .symProj σ τ rs il ∧ r ∈ rs := by
        cases e with
        | projLoans _ _ rs => rcases hm with ⟨rfl, hr, rfl⟩; exact ⟨rs, Or.inl ⟨rfl, hr⟩⟩
        | projBorrows _ _ rs => rcases hm with ⟨rfl, hr, rfl⟩; exact ⟨rs, Or.inr (Or.inl ⟨rfl, hr⟩)⟩
        | symProj _ _ rs il => rcases hm with ⟨rfl, hr, rfl⟩; exact ⟨rs, Or.inr (Or.inr ⟨il, rfl, hr⟩)⟩
        | _ => cases hm
      rcases habs_fin B hB e he with ⟨C, hC, heC⟩ | ⟨R_t, heP⟩
      · exact (hΩ₂_abs C hC e heC).1 hm'
      · obtain ⟨h1, h2⟩ := (sp_pipeEntries_symB isDag R_t v_inner ty_in hsm heP).1 hm'
        exact hvin_pr σ r τ (.borrowMut h1) h2
    · rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, e, he, hsub⟩
      · exact hΩ₁_pr σ r τ (Or.inr ⟨Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc_fin] using hx, hv⟩, hreg⟩)
      · exact hΩ₁_pr σ r τ (Or.inr ⟨Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, han_fin] using hu, hv⟩), hreg⟩)
      · rcases habs_fin B hB e he with ⟨C, hC, heC⟩ | ⟨R_t, heP⟩
        · exact (hΩ₂_abs C hC e heC).2 hreg hsub
        · exact False.elim ((sp_pipeEntries_symB isDag R_t v_inner ty_in hsm (r := .erased) heP).2 hsub)
  intro σ r τ₁ τ₂ h1 h2; exact hcoh σ r τ₁ τ₂ (hmem σ r τ₁ h1) (hmem σ r τ₂ h2)

/-- `ProjSlotTyCoherent` preservation across `splitPendingMutBorrow`. -/
theorem splitPending_projSlotTyCoherent_single
    {Ω Ω₁ Ω₂ : SymState} {outerId pipeId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} {R_reg : List RegionVar} {A_pipe : RegionAbs}
    (hcoh : ProjSlotTyCoherent Ω) (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hsplitOK : splitPendingArgOK R_reg v_inner ty_in = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁ (splitPendingByTy R_reg v_inner ty_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe) :
    ProjSlotTyCoherent (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)) := by
  have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
  obtain ⟨_, _, _, _, _, _, _, hΩ₂⟩ := splitPending_absHole_read_replace hloan₁ hupd₂
  exact sp_projSlotTyCoherent_aux false R_reg (sp_symBMatchesArgTy_of_argOK R_reg v_inner ty_in (Or.inl hsplitOK))
    hcoh hloan hbor hupd₁ hupd₂ (sp_abs_fin_single hpipe v_inner ty_in R_reg rfl) (by rw [hΩ₂]; rfl) (by rw [hΩ₂]; rfl)

/-- `ProjSlotTyCoherent` preservation across `splitPendingMutBorrowMulti`. -/
theorem splitPending_projSlotTyCoherent_multi
    {Ω Ω₁ Ω₂ : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} {targets : List SplitPendingTarget}
    (hcoh : ProjSlotTyCoherent Ω) (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hsplitOK : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some Ω₂) :
    ProjSlotTyCoherent (updateAbsListMultiSplit Ω₂ targets v_inner ty_in) := by
  have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
  obtain ⟨_, _, _, _, _, _, _, hΩ₂⟩ := splitPending_absHole_read_replace hloan₁ hupd₂
  exact sp_projSlotTyCoherent_aux true (targets.flatMap SplitPendingTarget.R_reg)
    (sp_symBMatchesArgTy_of_argOK _ v_inner ty_in (Or.inr hsplitOK))
    hcoh hloan hbor hupd₁ hupd₂ (sp_abs_fin_multi targets v_inner ty_in) (by rw [hΩ₂]; rfl) (by rw [hΩ₂]; rfl)

/-- `hne_pre_suf` from `CountingWF.mutCons.loanCountLe` and `hloan`. -/
theorem splitPending_hne_pre_suf {ext : ExtSigEnv} {Ω Ω₁ : SymState} {h_bor : SymHole}
    {outerId : AbsId} {idx : Nat} {ℓ : LLBC.Loan} {ty_in : SymTy}
    (hc : CountingWF ext Ω) (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁) :
    ∀ A_o, Ω₁.findAbs? outerId = some A_o →
      ∀ p ∈ (A_o.entries.take idx ++ A_o.entries.drop (idx + 1)).flatMap absInKeysOfEntry, p.1 ≠ BackSlotKey.loan ℓ := by
  intro A_o hfa p hp heq
  have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
  cases hfa_eq : Ω₁.findAbs? outerId with
  | none => simp [SymLoanTarget.read?, hfa_eq] at hloan₁
  | some A_o' =>
    rw [hfa] at hfa_eq; cases hfa_eq
    cases hget : A_o.entries[idx]? with
    | none => simp [SymLoanTarget.read?, hfa, hget] at hloan₁
    | some e_o =>
      simp only [SymLoanTarget.read?, hfa, hget] at hloan₁
      cases e_o with
    | loanMut ℓ' ty' =>
      simp only [AbsProjEntry.loanVal?, Option.bind_some, SymValCtx.extract?_hole, Option.some.injEq, SymVal.loanMut.injEq] at hloan₁
      obtain ⟨rfl, rfl⟩ := hloan₁; rw [List.mem_flatMap] at hp; rcases hp with ⟨e, he_mem, hp_in⟩
      have he_lm : ∃ t₂, e = .loanMut ℓ' t₂ := by
        cases e with
        | loanMut _ t₂ =>
          simp only [absInKeysOfEntry, List.mem_cons, List.not_mem_nil, or_false] at hp_in; subst hp_in; cases heq; exact ⟨t₂, rfl⟩
        | projLoans _ _ _ =>
          simp only [absInKeysOfEntry, List.mem_filterMap] at hp_in
          rcases hp_in with ⟨_, _, hmp⟩; simp only [Option.map_eq_some_iff] at hmp
          rcases hmp with ⟨_, _, h⟩; rw [← h] at heq; cases heq
        | symProj _ _ _ il =>
          cases il <;> simp only [absInKeysOfEntry, List.mem_filterMap, List.not_mem_nil] at hp_in
          rcases hp_in with ⟨_, _, hmp⟩; simp only [Option.map_eq_some_iff] at hmp
          rcases hmp with ⟨_, _, h⟩; rw [← h] at heq; cases heq
        | _ => simp [absInKeysOfEntry] at hp_in
      rcases he_lm with ⟨t₂, rfl⟩; have ⟨hlt, hget_eq⟩ := List.getElem?_eq_some_iff.mp hget
      have hsplit : A_o.entries = A_o.entries.take idx ++ [.loanMut ℓ' ty'] ++ A_o.entries.drop (idx + 1) := by
        have h1 := List.take_append_drop idx A_o.entries
        have h2 : A_o.entries.drop idx = AbsProjEntry.loanMut ℓ' ty' :: A_o.entries.drop (idx + 1) := by
          rw [List.drop_eq_getElem_cons hlt, hget_eq]
        rw [h2] at h1; simpa [List.append_assoc] using h1.symm
      have hA_mem : A_o ∈ Ω.abs := by rw [← SymHole.write?_abs_eq hupd₁]; exact sp_findAbs?_mem hfa
      have hcnt_A : 2 ≤ (A_o.entries.flatMap mutLoansInAbsEntry).count ℓ' := by
        have hm1 : AbsProjEntry.loanMut ℓ' t₂ ∈ A_o.entries.take idx ∨
            AbsProjEntry.loanMut ℓ' t₂ ∈ A_o.entries.drop (idx + 1) := List.mem_append.mp he_mem
        rw [hsplit, List.flatMap_append, List.flatMap_append, List.count_append, List.count_append]
        have hmid : (([AbsProjEntry.loanMut ℓ' ty']).flatMap mutLoansInAbsEntry).count ℓ' = 1 := by
          simp [mutLoansInAbsEntry]
        rcases hm1 with h1 | h2
        · have hpos := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨AbsProjEntry.loanMut ℓ' t₂, h1, show ℓ' ∈ mutLoansInAbsEntry (AbsProjEntry.loanMut ℓ' t₂) from List.mem_singleton.mpr rfl⟩); omega
        · have hpos := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨AbsProjEntry.loanMut ℓ' t₂, h2, show ℓ' ∈ mutLoansInAbsEntry (AbsProjEntry.loanMut ℓ' t₂) from List.mem_singleton.mpr rfl⟩); omega
      have hle_Ω : (A_o.entries.flatMap mutLoansInAbsEntry).count ℓ' ≤ mutLoanCount Ω ext.mutLoans ℓ' := by
        have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun B : RegionAbs => (B.entries.flatMap mutLoansInAbsEntry).count ℓ') hA_mem
        have hsum : (Ω.abs.flatMap mutLoansInAbs).count ℓ' = (Ω.abs.map fun B => (B.entries.flatMap mutLoansInAbsEntry).count ℓ').sum := by
          induction Ω.abs with | nil => simp | cons B Bs ih => simp [List.flatMap_cons, List.count_append, ih]; rfl
        have htot := count_allMutLoans_eq Ω ℓ'; dsimp only [mutLoanCount]; rw [htot, hsum]; omega
      have hle1 := hc.mutCons.loanCountLe ℓ'; omega
    | _ => simp [AbsProjEntry.loanVal?] at hloan₁

private theorem sp_absOutKeysOfEntry_mem {k : BackSlotKey} {e : AbsProjEntry} :
    k ∈ (absOutKeysOfEntry e).map Prod.fst →
      (∃ ℓ v, e = .borrowMut ℓ v ∧ k = .loan ℓ) ∨
      (∃ σ τ R r, e = .projBorrows σ τ R ∧ r ∈ R ∧ k = .proj σ r) ∨
      (∃ σ τ R r, e = .symProj σ τ R false ∧ r ∈ R ∧ k = .proj σ r) := by
  intro hk; cases e with
  | borrowMut ℓ v =>
    simp only [absOutKeysOfEntry] at hk; cases hpt : v.absBorrowMutPointeeTy? with
    | none => simp [hpt] at hk
    | some _ => simp only [hpt, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hk; exact Or.inl ⟨ℓ, v, rfl, hk⟩
  | projBorrows σ τ R =>
    simp only [absOutKeysOfEntry, List.mem_map, List.mem_filterMap, Option.map_eq_some_iff] at hk
    rcases hk with ⟨⟨_, _⟩, ⟨r, hr, _, _, heq⟩, rfl⟩; cases heq; exact Or.inr (Or.inl ⟨σ, τ, R, r, rfl, hr, rfl⟩)
  | symProj σ τ R isLoan =>
    cases isLoan
    · simp only [absOutKeysOfEntry, List.mem_map, List.mem_filterMap, Option.map_eq_some_iff] at hk
      rcases hk with ⟨⟨_, _⟩, ⟨r, hr, _, _, heq⟩, rfl⟩; cases heq; exact Or.inr (Or.inr ⟨σ, τ, R, r, rfl, hr, rfl⟩)
    · simp [absOutKeysOfEntry] at hk
  | _ => simp [absOutKeysOfEntry] at hk

private theorem sp_pipeEntries_outKey_source (isDag : Bool) (R : List RegionVar)
    (v : SymVal) (ty : SymTy) (hsm : spSymBMatchesArgTy v ty = true) {k : BackSlotKey}
    (hk : k ∈ ((if isDag then (splitPendingByTyDag R v ty).2 else (splitPendingByTy R v ty).2).flatMap
      absOutKeysOfEntry).map Prod.fst) :
    (∃ ℓ_in, k = .loan ℓ_in ∧ ℓ_in ∈ mutBorrowsInVal v) ∨
    (∃ σ_in r τ_s, k = .proj σ_in r ∧ r ∈ R ∧ symValContainsSymBTy σ_in τ_s v ∧ τ_s.containsRegion r = true) := by
  rw [List.mem_map] at hk; rcases hk with ⟨⟨k', _⟩, hm, rfl⟩
  rw [List.mem_flatMap] at hm; rcases hm with ⟨e, he, hk'⟩
  rcases sp_pipeEntries_elem_cases isDag R v ty hsm he with
    ⟨_, _, rfl, _⟩ | ⟨ℓ_in, ty_m, rfl, hmem, _⟩ | ⟨σ_in, τ_s, R_f, rfl, hRf, hsb⟩
  · simp [absOutKeysOfEntry] at hk'
  · rcases sp_absOutKeysOfEntry_mem (List.mem_map_of_mem (f := Prod.fst) hk') with
      ⟨_, _, heq, hkl⟩ | ⟨_, _, _, _, heq, _⟩ | ⟨_, _, _, _, heq, _⟩ <;> first | (cases heq; exact Or.inl ⟨ℓ_in, hkl, hmem⟩) | cases heq
  · rcases sp_absOutKeysOfEntry_mem (List.mem_map_of_mem (f := Prod.fst) hk') with
      ⟨_, _, heq, _⟩ | ⟨_, _, _, r, heq, hr, hkp⟩ | ⟨_, _, _, _, heq, _⟩
    · cases heq
    · cases heq; rw [hRf, List.mem_filter] at hr; exact Or.inr ⟨σ_in, r, τ_s, hkp, hr.1, hsb, hr.2⟩
    · cases heq

private theorem sp_countingWF_hole_mutBorrow_not_in_abs {ext : ExtSigEnv} {Ω : SymState}
    {h_bor : SymHole} {ℓ : LLBC.Loan} {v_inner : SymVal}
    (hc : CountingWF ext Ω) (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    {ℓ_in : LLBC.Loan} (hmem : ℓ_in ∈ mutBorrowsInVal v_inner) :
    ∀ B ∈ Ω.abs, ∀ w_b, .borrowMut ℓ_in w_b ∉ B.entries := by
  intro B hB w_b hwb
  have h1 := hc.mutCons.countEq ℓ_in; have h2 := hc.mutCons.loanCountLe ℓ_in
  have hhole_cnt : 1 ≤ (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => (mutBorrowsInVal v).count ℓ_in).sum +
      (Ω.anons.toList.map fun p => (mutBorrowsInVal p.2).count ℓ_in).sum := by
    have hpos : 1 ≤ (mutBorrowsInVal (h_bor.ctx.plug (.borrowMut ℓ v_inner))).count ℓ_in := List.count_pos_iff.mpr
      ((mem_mutBorrowsInVal_plug h_bor.ctx (.borrowMut ℓ v_inner) ℓ_in).mpr (Or.inr (by simp [mutBorrowsInVal, collectInVal_borrowMut, hmem])))
    rcases cntWrite?_root_replace hbor (SymHole.write?_read?_self hbor) with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · have hle := ProjCoverageWF.cntLe_sum_of_mem
        (f := fun p : LocalId × LocalSlot => match p.2 with | .dead _ => 0 | .live v => (mutBorrowsInVal v).count ℓ_in)
        ((Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx)
      dsimp only at hle; omega
    · have hle := ProjCoverageWF.cntLe_sum_of_mem
        (f := fun p : LLBC.Unnamed × SymVal => (mutBorrowsInVal p.2).count ℓ_in) ((Ω.getAnon?_eq_some_iff_mem_toList u _).mp hu)
      dsimp only at hle; omega
  have habs_cnt : 1 ≤ (Ω.abs.flatMap mutBorrowsInAbs).count ℓ_in := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨B, hB,
    List.mem_flatMap.mpr ⟨.borrowMut ℓ_in w_b, hwb, by simp [mutBorrowsInAbsEntry, mutBorrowsInVal]⟩⟩)
  have hsum_loc : (Ω.locals.toList.flatMap fun p => p.2.mutBorrows).count ℓ_in =
      (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => (mutBorrowsInVal v).count ℓ_in).sum := by
    induction Ω.locals.toList with | nil => simp | cons p ps ih =>
      simp only [LocalSlot.mutBorrows] at ih
      rcases p with ⟨k, s⟩; cases s
      · simp [LocalSlot.mutBorrows, ih]
      · simp [LocalSlot.mutBorrows, List.count_append, ih]
  have hsum_an : (Ω.anons.toList.flatMap fun p => mutBorrowsInVal p.2).count ℓ_in =
      (Ω.anons.toList.map fun p => (mutBorrowsInVal p.2).count ℓ_in).sum := by
    induction Ω.anons.toList with | nil => simp | cons p ps ih => simp [List.count_append, ih]
  have htot := SymState.count_allMutBorrows_eq Ω ℓ_in
  dsimp only [mutBorrowCount, mutLoanCount] at h1 h2; rw [htot, hsum_loc, hsum_an] at h1; omega

private theorem sp_countSymBRegion_pos_of_containsSymBTy {σ_in : SymId} {τ_s : SymTy} {r : RegionVar}
    (hne : r ≠ .erased) (hcon : τ_s.containsRegion r = true) :
    ∀ {v : SymVal}, symValContainsSymBTy σ_in τ_s v → 1 ≤ v.countSymBRegion σ_in r := by
  have hsum_eq : ∀ (fs : List SymVal) (f : SymVal → Nat),
      (fs.attach.map fun x => f x.val).sum = (fs.map f).sum := by
    intro fs f; induction fs with | nil => rfl | cons x xs ih =>
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.sum_cons] at ih ⊢; exact congrArg (f x + ·) ih
  intro v; induction v using SymVal.ind with
  | symB _ _ => intro hsb; cases hsb; simp [SymVal.countSymBRegion, bne_iff_ne.mpr hne, hcon]
  | box _ ih => intro hsb; rw [SymVal.countSymBRegion.eq_def]; cases hsb with | box h => exact ih h
  | borrowMut _ _ ih => intro hsb; rw [SymVal.countSymBRegion.eq_def]; cases hsb with | borrowMut h => exact ih h
  | loanShr _ _ ih => intro hsb; rw [SymVal.countSymBRegion.eq_def]; cases hsb with | loanShr h => exact ih h
  | tuple fs ih =>
    intro hsb; cases hsb with | tuple hf h =>
      rw [SymVal.countSymBRegion.eq_def]; dsimp only
      have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun v => v.countSymBRegion σ_in r) hf
      have := ih _ hf h; rw [hsum_eq fs (fun v => v.countSymBRegion σ_in r)]; omega
  | variant _ _ _ fs ih =>
    intro hsb; cases hsb with | variant hf h =>
      rw [SymVal.countSymBRegion.eq_def]; dsimp only
      have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun v => v.countSymBRegion σ_in r) hf
      have := ih _ hf h; rw [hsum_eq fs (fun v => v.countSymBRegion σ_in r)]; omega
  | array _ fs ih =>
    intro hsb; cases hsb with | array hf h =>
      rw [SymVal.countSymBRegion.eq_def]; dsimp only
      have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun v => v.countSymBRegion σ_in r) hf
      have := ih _ hf h; rw [hsum_eq fs (fun v => v.countSymBRegion σ_in r)]; omega
  | slice _ fs ih =>
    intro hsb; cases hsb with | slice hf h =>
      rw [SymVal.countSymBRegion.eq_def]; dsimp only
      have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun v => v.countSymBRegion σ_in r) hf
      have := ih _ hf h; rw [hsum_eq fs (fun v => v.countSymBRegion σ_in r)]; omega
  | _ => intro hsb; cases hsb

private theorem sp_countingWF_hole_symB_not_in_abs {ext : ExtSigEnv} {Ω : SymState}
    {h_bor : SymHole} {ℓ : LLBC.Loan} {v_inner : SymVal}
    (hc : CountingWF ext Ω) (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    {σ_in : SymId} {τ_s : SymTy} {r : RegionVar}
    (hsb : symValContainsSymBTy σ_in τ_s v_inner) (hne : r ≠ .erased) (hcon : τ_s.containsRegion r = true) :
    ∀ B ∈ Ω.abs, ∀ τ' R', .projBorrows σ_in τ' R' ∈ B.entries → r ∉ R' := by
  intro B hB τ' R' hmem hrR
  have hcons := hc.projCov.conservation σ_in r hne; dsimp only [ProjRegionConservation] at hcons
  have hpos_v : 1 ≤ (h_bor.ctx.plug (.borrowMut ℓ v_inner)).countSymBRegion σ_in r := by
    rw [SymVal.countSymBRegion_plug, @SymVal.countSymBRegion.eq_def σ_in r (.borrowMut ℓ v_inner)]
    have := sp_countSymBRegion_pos_of_containsSymBTy (σ_in := σ_in) hne hcon hsb; dsimp only; omega
  have hhole_pos : 1 ≤ (Ω.locals.toList.map fun p => p.2.countSymBRegion σ_in r).sum +
      (Ω.anons.toList.map fun p => p.2.countSymBRegion σ_in r).sum := by
    rcases cntWrite?_root_replace hbor (SymHole.write?_read?_self hbor) with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.countSymBRegion σ_in r)
        ((Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx)
      change (h_bor.ctx.plug (.borrowMut ℓ v_inner)).countSymBRegion σ_in r ≤ _ at hle; omega
    · have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => p.2.countSymBRegion σ_in r)
        ((Ω.getAnon?_eq_some_iff_mem_toList u _).mp hu)
      dsimp only at hle; omega
  have habs_pos : 1 ≤ (Ω.abs.map (RegionAbs.countProjBorrowRegion σ_in r)).sum := by
    have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ_in r) hmem
    simp only [AbsProjEntry.countProjBorrowRegion, beq_self_eq_true, List.contains_iff_mem.mpr hrR, Bool.and_self, ↓reduceIte] at h1
    have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := RegionAbs.countProjBorrowRegion σ_in r) hB
    dsimp only [RegionAbs.countProjBorrowRegion] at h2; omega
  dsimp only [projBorrowRegionCount] at hcons; omega

/-- `hm_outer_disj` from `CountingWF` for both `splitPendingByTy` and `splitPendingByTyDag`. -/
theorem splitPending_hm_outer_disj {ext : ExtSigEnv} {Ω Ω₁ : SymState} {h_bor : SymHole}
    {outerId : AbsId} {idx : Nat} {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    (isDag : Bool) (R : List RegionVar) (hc : CountingWF ext Ω)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hsplitOK : (if isDag then splitPendingArgOKDag R v_inner ty_in else splitPendingArgOK R v_inner ty_in) = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁) :
    ∀ A_o, Ω₁.findAbs? outerId = some A_o → ∀ outerEs,
      valToAbsEntries? (if isDag then (splitPendingByTyDag R v_inner ty_in).1 else (splitPendingByTy R v_inner ty_in).1) = some outerEs →
      ∀ k ∈ ((A_o.entries.take idx ++ A_o.entries.drop (idx + 1)).flatMap absOutKeysOfEntry).map Prod.fst,
        k ∉ (outerEs.flatMap absOutKeysOfEntry).map Prod.fst := by
  have hsm : spSymBMatchesArgTy v_inner ty_in = true :=
    sp_symBMatchesArgTy_of_argOK R v_inner ty_in (by
      cases isDag
      · exact Or.inl (by simpa using hsplitOK)
      · exact Or.inr (by simpa using hsplitOK))
  intro A_o hfa outerEs hve k hk_pre hk_out
  have hAo_mem : A_o ∈ Ω.abs := by rw [← SymHole.write?_abs_eq hupd₁]; exact sp_findAbs?_mem hfa
  rw [List.mem_map] at hk_pre hk_out; rcases hk_pre with ⟨⟨_, _⟩, hm_pre, rfl⟩; rcases hk_out with ⟨⟨_, _⟩, hm_out, heq⟩
  rw [List.mem_flatMap] at hm_pre hm_out; rcases hm_pre with ⟨e_pre, he_pre, hk_e⟩; rcases hm_out with ⟨e_out, he_out, hk_o⟩
  have h_e_pre : e_pre ∈ A_o.entries := (List.mem_append.mp he_pre).elim List.mem_of_mem_take List.mem_of_mem_drop
  rcases sp_absOutKeysOfEntry_mem (List.mem_map_of_mem (f := Prod.fst) hk_e) with
    ⟨ℓ₁, w₁, rfl, hk1⟩ | ⟨σ₁, τ₁, R₁, r₁, rfl, hr₁, hk1⟩ | ⟨σ₁, τ₁, R₁, r₁, rfl, hr₁, hk1⟩
  · rcases sp_absOutKeysOfEntry_mem (heq.symm ▸ List.mem_map_of_mem (f := Prod.fst) hk_o) with
      ⟨ℓ₂, w₂, rfl, hk2⟩ | ⟨_, _, _, _, rfl, _, hk2⟩ | ⟨_, _, _, _, rfl, _, hk2⟩
    · rw [hk1] at hk2; cases hk2
      have hc_out : 0 < (outerEs.flatMap mutBorrowsInAbsEntry).count ℓ₁ :=
        List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨.borrowMut ℓ₁ w₂, he_out, by simp [mutBorrowsInAbsEntry, mutBorrowsInVal]⟩)
      rw [(valToAbsEntries?_counts _ _ hve).2.1] at hc_out
      exact sp_countingWF_hole_mutBorrow_not_in_abs hc hbor
        ((sp_split_out_rev isDag R v_inner ty_in hsm).2.2 _ (List.count_pos_iff.mp hc_out)) A_o hAo_mem w₁ h_e_pre
    · rw [hk1] at hk2; cases hk2
    · rw [hk1] at hk2; cases hk2
  · rcases sp_absOutKeysOfEntry_mem (heq.symm ▸ List.mem_map_of_mem (f := Prod.fst) hk_o) with
      ⟨_, _, rfl, hk2⟩ | ⟨σ₂, _, R₂, r₂, rfl, hr₂, hk2⟩ | ⟨_, _, _, _, rfl, _, hk2⟩
    · rw [hk1] at hk2; cases hk2
    · rw [hk1] at hk2; cases hk2
      obtain ⟨h1, h2⟩ := sp_valToAbsEntries?_proj_symB hve _ he_out ⟨R₂, Or.inr (Or.inl ⟨rfl, hr₂⟩)⟩
      have hr_ne : r₁ ≠ .erased := fun h => (hc.projCov.maskWF A_o hAo_mem (.projBorrows σ₁ τ₁ R₁) h_e_pre).2.2.1 (h ▸ hr₁)
      exact sp_countingWF_hole_symB_not_in_abs hc hbor ((sp_split_out_rev isDag R v_inner ty_in hsm).2.1 _ _ h1) hr_ne h2 A_o hAo_mem τ₁ R₁ h_e_pre hr₁
    · rw [hk1] at hk2; cases hk2
      have hc_out := sp_valToAbsEntries?_elem_cases _ _ hve _ he_out; simp [spEntryElemProp] at hc_out
  · rcases sp_absOutKeysOfEntry_mem (heq.symm ▸ List.mem_map_of_mem (f := Prod.fst) hk_o) with
      ⟨_, _, rfl, hk2⟩ | ⟨σ₂, _, R₂, r₂, rfl, hr₂, hk2⟩ | ⟨_, _, _, _, rfl, _, hk2⟩
    · rw [hk1] at hk2; cases hk2
    · rw [hk1] at hk2; cases hk2
      obtain ⟨h1, h2⟩ := sp_valToAbsEntries?_proj_symB hve _ he_out ⟨R₂, Or.inr (Or.inl ⟨rfl, hr₂⟩)⟩
      have hr_ne : r₁ ≠ .erased := fun h => (hc.projCov.maskWF A_o hAo_mem (.symProj σ₁ τ₁ R₁ false) h_e_pre).2.2.1 (h ▸ hr₁)
      have hsb := (sp_split_out_rev isDag R v_inner ty_in hsm).2.1 _ _ h1
      have hcons := hc.projCov.conservation σ₁ r₁ hr_ne; dsimp only [ProjRegionConservation] at hcons
      have hpos_v : 1 ≤ (h_bor.ctx.plug (.borrowMut ℓ v_inner)).countSymBRegion σ₁ r₁ := by
        rw [SymVal.countSymBRegion_plug, @SymVal.countSymBRegion.eq_def σ₁ r₁ (.borrowMut ℓ v_inner)]
        have := sp_countSymBRegion_pos_of_containsSymBTy (σ_in := σ₁) hr_ne h2 hsb; dsimp only; omega
      have hhole_pos : 1 ≤ (Ω.locals.toList.map fun p => p.2.countSymBRegion σ₁ r₁).sum +
          (Ω.anons.toList.map fun p => p.2.countSymBRegion σ₁ r₁).sum := by
        rcases cntWrite?_root_replace hbor (SymHole.write?_read?_self hbor) with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
        · have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.countSymBRegion σ₁ r₁)
            ((Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx)
          change (h_bor.ctx.plug (.borrowMut ℓ v_inner)).countSymBRegion σ₁ r₁ ≤ _ at hle; omega
        · have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => p.2.countSymBRegion σ₁ r₁)
            ((Ω.getAnon?_eq_some_iff_mem_toList u _).mp hu)
          dsimp only at hle; omega
      have habs_pos : 1 ≤ (Ω.abs.map (RegionAbs.countProjBorrowRegion σ₁ r₁)).sum := by
        have h1' := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ₁ r₁) h_e_pre
        simp only [AbsProjEntry.countProjBorrowRegion, beq_self_eq_true, List.contains_iff_mem.mpr hr₁, Bool.and_self, ↓reduceIte] at h1'
        have h2' := ProjCoverageWF.cntLe_sum_of_mem (f := RegionAbs.countProjBorrowRegion σ₁ r₁) hAo_mem
        dsimp only [RegionAbs.countProjBorrowRegion] at h2'; omega
      dsimp only [projBorrowRegionCount] at hcons; omega
    · rw [hk1] at hk2; cases hk2
      have hc_out := sp_valToAbsEntries?_elem_cases _ _ hve _ he_out; simp [spEntryElemProp] at hc_out

omit [LLBCBaseGS GF] in
/-- `hdisj_out` from `CountingWF` + `EdgeResCtxWF` for both `splitPendingByTy` and `splitPendingByTyDag`. -/
theorem splitPending_hdisj_out {ctx : PolyTyCtx Eff krate fd} {ext : ExtSigEnv}
    {Ω Ω₁ Ω₂ : SymState} {h_bor : SymHole} {outerId pipeId : AbsId} {idx : Nat} {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    (isDag : Bool) (R_reg R_all : List RegionVar) (ectx : EdgeResCtx ctx GF) (ℓ_orig : LLBC.Loan) (ts : List SplitPendingTarget)
    {A_p : RegionAbs} (hc : CountingWF ext Ω) (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hsplitOK : (if isDag then splitPendingArgOKDag R_all v_inner ty_in else splitPendingArgOK R_all v_inner ty_in) = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (if isDag then (splitPendingByTyDag R_all v_inner ty_in).1 else (splitPendingByTy R_all v_inner ty_in).1) = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_p) (hreg : .erased ∉ R_reg) (hne : outerId ≠ pipeId)
    (ty_in? : Option SymTy := some ty_in) :
    ∀ k ∈ (absOutKeys A_p ++ (dagSplitPending_ectx_removeInner ectx ℓ_orig ts ty_in?).outWiresOf pipeId).map Prod.fst,
      k ∉ ((if isDag then (splitPendingByTyDag R_reg v_inner ty_in).2 else (splitPendingByTy R_reg v_inner ty_in).2).flatMap
        absOutKeysOfEntry).map Prod.fst := by
  have hsm : spSymBMatchesArgTy v_inner ty_in = true :=
    sp_symBMatchesArgTy_of_argOK R_all v_inner ty_in (by
      cases isDag
      · exact Or.inl (by simpa using hsplitOK)
      · exact Or.inr (by simpa using hsplitOK))
  intro k hk_l hk_r
  have hAp_mem_Ω : A_p ∈ Ω.abs := by
    have hΩ₂ : ∃ es', Ω₂ = Ω₁.updateAbsEntries outerId es' := by
      dsimp only [SymLoanTarget.replaceWithVal?] at hupd₂
      cases hfa : Ω₁.findAbs? outerId with
      | none => simp [hfa] at hupd₂
      | some Ao =>
        simp only [hfa] at hupd₂
        cases he : Ao.entries[idx]? with
        | none => simp [he] at hupd₂
        | some eo =>
          simp only [he] at hupd₂
          cases hv : eo.loanVal? with
          | none => simp [hv] at hupd₂
          | some v_r =>
            simp only [hv] at hupd₂
            split at hupd₂
            · rw [Option.map_eq_some_iff] at hupd₂; rcases hupd₂ with ⟨es', _, heq⟩; exact ⟨_, heq.symm⟩
            · cases hupd₂
    rcases hΩ₂ with ⟨es', rfl⟩
    rw [sp_updateAbsEntries_find_ne hne.symm] at hpipe; rw [← SymHole.write?_abs_eq hupd₁]; exact sp_findAbs?_mem hpipe
  rw [List.map_append, List.mem_append] at hk_l
  rcases hk_l with hk_abs | hk_wire
  · rcases sp_pipeEntries_outKey_source isDag R_reg v_inner ty_in hsm hk_r with
      ⟨_, rfl, hvin_mut⟩ | ⟨σ_in, r, _, rfl, hrR, hsb, hcon⟩
    · rw [List.mem_map] at hk_abs; rcases hk_abs with ⟨⟨_, _⟩, hm, heq⟩
      dsimp only [absOutKeys] at hm; rw [List.mem_flatMap] at hm; rcases hm with ⟨e_p, he_p, hk_e⟩
      rcases sp_absOutKeysOfEntry_mem (heq.symm ▸ List.mem_map_of_mem (f := Prod.fst) hk_e) with
        ⟨_, w_p, rfl, hkl⟩ | ⟨_, _, _, _, rfl, _, hkp⟩ | ⟨_, _, _, _, rfl, _, hkp⟩
      · cases hkl; exact sp_countingWF_hole_mutBorrow_not_in_abs hc hbor hvin_mut A_p hAp_mem_Ω w_p he_p
      · cases hkp
      · cases hkp
    · have hr_ne : r ≠ .erased := fun h => hreg (h ▸ hrR)
      rw [List.mem_map] at hk_abs; rcases hk_abs with ⟨⟨_, _⟩, hm, heq⟩
      dsimp only [absOutKeys] at hm; rw [List.mem_flatMap] at hm; rcases hm with ⟨e_p, he_p, hk_e⟩
      rcases sp_absOutKeysOfEntry_mem (heq.symm ▸ List.mem_map_of_mem (f := Prod.fst) hk_e) with
        ⟨_, _, rfl, hkl⟩ | ⟨_, τ_p, R_p, _, rfl, hr_p, hkp⟩ | ⟨_, τ_p, R_p, _, rfl, hr_p, hkp⟩
      · cases hkl
      · cases hkp; exact sp_countingWF_hole_symB_not_in_abs hc hbor hsb hr_ne hcon A_p hAp_mem_Ω τ_p R_p he_p hr_p
      · cases hkp
        have hcons := hc.projCov.conservation σ_in r hr_ne; dsimp only [ProjRegionConservation] at hcons
        have hpos_v : 1 ≤ (h_bor.ctx.plug (.borrowMut ℓ v_inner)).countSymBRegion σ_in r := by
          rw [SymVal.countSymBRegion_plug, @SymVal.countSymBRegion.eq_def σ_in r (.borrowMut ℓ v_inner)]
          have := sp_countSymBRegion_pos_of_containsSymBTy (σ_in := σ_in) hr_ne hcon hsb; dsimp only; omega
        have hhole_pos : 1 ≤ (Ω.locals.toList.map fun p => p.2.countSymBRegion σ_in r).sum +
            (Ω.anons.toList.map fun p => p.2.countSymBRegion σ_in r).sum := by
          rcases cntWrite?_root_replace hbor (SymHole.write?_read?_self hbor) with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
          · have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.countSymBRegion σ_in r)
              ((Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx)
            change (h_bor.ctx.plug (.borrowMut ℓ v_inner)).countSymBRegion σ_in r ≤ _ at hle; omega
          · have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => p.2.countSymBRegion σ_in r)
              ((Ω.getAnon?_eq_some_iff_mem_toList u _).mp hu)
            dsimp only at hle; omega
        have habs_pos : 1 ≤ (Ω.abs.map (RegionAbs.countProjBorrowRegion σ_in r)).sum := by
          have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ_in r) he_p
          simp only [AbsProjEntry.countProjBorrowRegion, beq_self_eq_true, List.contains_iff_mem.mpr hr_p, Bool.and_self, ↓reduceIte] at h1
          have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := RegionAbs.countProjBorrowRegion σ_in r) hAp_mem_Ω
          dsimp only [RegionAbs.countProjBorrowRegion] at h2; omega
        dsimp only [projBorrowRegionCount] at hcons; omega
  · simp only [dagSplitPending_ectx_removeInner, EdgeResCtx.outWiresOf, List.mem_map, List.mem_append] at hk_wire
    rcases hk_wire with ⟨_, ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩, hke⟩ <;>
      rcases sp_pipeEntries_outKey_source isDag R_reg v_inner ty_in hsm hk_r with ⟨_, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;>
      cases hke

private theorem sp_eq_of_countP_eq_one {α : Type _} (p : α → Bool) :
    ∀ {xs : List α}, xs.countP p = 1 → ∀ {a b : α}, a ∈ xs → b ∈ xs → p a = true → p b = true → a = b
  | [], h, _, _, ha, _, _, _ => by cases ha
  | x :: xs, h, a, b, ha, hb, hpa, hpb => by
    simp only [List.countP_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · simp only [hpa, ↓reduceIte] at h
      have h0 : xs.countP p = 0 := by omega
      have hf := List.countP_eq_zero.mp h0 b hb'
      exact False.elim (by simp [hpb] at hf)
    · simp only [hpb, ↓reduceIte] at h
      have h0 : xs.countP p = 0 := by omega
      have hf := List.countP_eq_zero.mp h0 a ha'
      exact False.elim (by simp [hpa] at hf)
    · cases hpx : p x
      · simp only [hpx, Bool.false_eq_true, ↓reduceIte] at h
        exact sp_eq_of_countP_eq_one p h ha' hb' hpa hpb
      · simp only [hpx, ↓reduceIte] at h
        have h0 : xs.countP p = 0 := by omega
        have hf := List.countP_eq_zero.mp h0 a ha'
        exact False.elim (by simp [hpa] at hf)

private theorem sp_dagSplitPending_wireKeys_nodup (o : LLBC.Loan) :
    ∀ (R_reg : List RegionVar) (ty_in : SymTy), R_reg.Nodup →
      (dagSplitPending_wireKeys o R_reg ty_in).Nodup
  | [], _, _ => by simp [dagSplitPending_wireKeys]
  | r :: rs, ty_in, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [dagSplitPending_wireKeys, List.filterMap_cons]
    cases hgb : ty_in.giveBackSlotTy? [r] with
    | none => exact sp_dagSplitPending_wireKeys_nodup o rs ty_in hnd.2
    | some τ_s =>
      change ((BackSlotKey.loanInner o r, τ_s) :: dagSplitPending_wireKeys o rs ty_in).Nodup
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, sp_dagSplitPending_wireKeys_nodup o rs ty_in hnd.2⟩
      dsimp only [dagSplitPending_wireKeys] at hm
      rw [List.mem_filterMap] at hm; rcases hm with ⟨r', hr', hmp⟩
      simp only [Option.map_eq_some_iff] at hmp
      rcases hmp with ⟨τ', _, heq⟩; injection heq with hk _; cases hk; exact hnd.1 hr'

omit [LLBCBaseGS GF] in
/-- Phase-2 derivation of `hwire_perm` for `splitPendingMutBorrow{,Multi}` directly from
    `EdgeResCtxWF` + `CharonWireCoherent.innerOut_unsplit_complete_exact` + `hcount_pipe`
    (without `SplitPendingWireExact`, filtering by `(ty_in.giveBackSlotTy? [p.2.1]).isSome`). -/
theorem splitPending_charonWire_hwire_perm {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {innerOrigin : LLBC.Loan → LLBC.Loan} {ectx : EdgeResCtx ctx GF}
    (hwf_c : EdgeResCtxWF Ω ectx) (hwire : CharonWireCoherent Ω innerOrigin ectx)
    {outerId pipeId : AbsId} {idx : Nat} {ℓ : LLBC.Loan} {ty_in : SymTy} {R_reg : List RegionVar} {A_pipe : RegionAbs}
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (htb : ty_in.hasBorrows = true) (hpipe : Ω.findAbs? pipeId = some A_pipe)
    (hpar : outerId ∈ A_pipe.parents) (hpipe_regs : ∀ r ∈ R_reg, r ∈ A_pipe.regions)
    (hreg : R_reg.Nodup ∧ .erased ∉ R_reg)
    (hcount_pipe : ∀ r ∈ R_reg, Ω.abs.countP (fun A_c => A_c.parents.contains outerId && A_c.regions.contains r) == 1) :
    (((ectx.innerOut pipeId).filter
      (fun p => p.1 == innerOrigin ℓ && R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome)).map
      (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).Perm (dagSplitPending_wireKeys (innerOrigin ℓ) R_reg ty_in) := by
  dsimp only [SymLoanTarget.read?] at hloan
  cases hfa : Ω.findAbs? outerId with
  | none => simp [hfa] at hloan
  | some A_outer =>
    simp only [hfa] at hloan; cases hent : A_outer.entries[idx]? with
    | none => simp [hent] at hloan
    | some e_o =>
      simp only [hent] at hloan; cases e_o with
      | loanMut ℓ' ty' =>
        simp only [AbsProjEntry.loanVal?, Option.bind_some, SymValCtx.extract?_hole, Option.some.injEq, SymVal.loanMut.injEq] at hloan
        obtain ⟨hℓeq, htyeq⟩ := hloan
        have hAo_mem := sp_findAbs?_mem hfa; have hAo_id := os_findAbs?_id hfa
        have he_o_mem : AbsProjEntry.loanMut ℓ ty_in ∈ A_outer.entries := by
          rw [← hℓeq, ← htyeq]; exact List.mem_of_getElem? hent
        have hAp_mem := sp_findAbs?_mem hpipe; have hAp_id := os_findAbs?_id hpipe
        have hnd_outW : ((ectx.outWiresOf pipeId).map Prod.fst).Nodup := by
          obtain ⟨as₁, as₂, hsp⟩ := List.append_of_mem hAp_mem; have hnd := hwf_c.2.2.2.2.2.1
          simp only [hsp, List.flatMap_append, List.flatMap_cons, List.map_append, hAp_id] at hnd
          exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
        have hnd_inOut_k : ((ectx.innerOut pipeId).map (fun (o, r, _) => BackSlotKey.loanInner o r)).Nodup := by
          dsimp only [EdgeResCtx.outWiresOf] at hnd_outW; rw [List.map_append, List.map_map, Function.comp_def] at hnd_outW
          simpa [Function.comp_def] using (List.nodup_append.mp hnd_outW).1
        have hnd_lhs_k : ((((ectx.innerOut pipeId).filter
            (fun p => p.1 == innerOrigin ℓ && R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome)).map
            (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).map Prod.fst).Nodup := by
          rw [List.map_map, Function.comp_def]; simpa [Function.comp_def] using hnd_inOut_k.sublist (List.filter_sublist.map _)
        have hnd_lhs : ((((ectx.innerOut pipeId).filter
            (fun p => p.1 == innerOrigin ℓ && R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome)).map
            (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ)))).Nodup := by
          have hnod_of_map : ∀ {α β : Type _} {f : α → β} {xs : List α}, (xs.map f).Nodup → xs.Nodup := by
            intro α β f xs; induction xs with | nil => intro _; exact .nil | cons x xs ih =>
              intro h; rw [List.map_cons, List.nodup_cons] at h
              exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map_of_mem hm), ih h.2⟩
          exact hnod_of_map hnd_lhs_k
        have hnd_rhs : (dagSplitPending_wireKeys (innerOrigin ℓ) R_reg ty_in).Nodup :=
          sp_dagSplitPending_wireKeys_nodup (innerOrigin ℓ) R_reg ty_in hreg.1
        refine (List.perm_ext_iff_of_nodup hnd_lhs hnd_rhs).mpr fun ⟨k, τ⟩ => ?_; constructor
        · intro hm; rw [List.mem_map] at hm; rcases hm with ⟨⟨o, r, τ₀⟩, hfm, heq⟩; cases heq
          rw [List.mem_filter] at hfm; rcases hfm with ⟨hm_out, hc⟩
          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc; rcases hc with ⟨⟨rfl, hr_reg⟩, hgb_some⟩
          obtain ⟨τ', hgb⟩ := Option.isSome_iff_exists.mp hgb_some
          have hr_ne : r ≠ .erased := fun h => hreg.2 (h ▸ hr_reg)
          obtain ⟨P_t, hPt_mem, hPt_par, hPt_reg, _, hex_t⟩ :=
            hwire.innerOut_unsplit_complete_exact A_outer hAo_mem ℓ ty_in he_o_mem htb r τ' hr_ne
              (os_containsRegion_of_giveBackSlotTy?_some r hgb) hgb
              ⟨A_pipe, hAp_mem, hAo_id ▸ hpar, hpipe_regs r hr_reg⟩
          have hPt_eq : P_t = A_pipe := sp_eq_of_countP_eq_one
            (fun A_c : RegionAbs => A_c.parents.contains outerId && A_c.regions.contains r)
            (beq_iff_eq.mp (hcount_pipe r hr_reg)) hPt_mem hAp_mem
            (by simp [hAo_id ▸ hPt_par, hPt_reg])
            (by simp [hpar, hpipe_regs r hr_reg])
          rw [hPt_eq] at hex_t
          have hτ_eq : τ = τ' := hex_t τ (hAp_id ▸ hm_out)
          subst hτ_eq
          dsimp only [dagSplitPending_wireKeys]; rw [List.mem_filterMap]; exact ⟨r, hr_reg, by simp [hgb]⟩
        · intro hm; dsimp only [dagSplitPending_wireKeys] at hm; rw [List.mem_filterMap] at hm
          rcases hm with ⟨r, hr_reg, hmp⟩; simp only [Option.map_eq_some_iff] at hmp; rcases hmp with ⟨τ_s, hgb, heq⟩
          injection heq with hk hτ; subst hk hτ
          have hr_ne : r ≠ .erased := fun h => hreg.2 (h ▸ hr_reg)
          obtain ⟨P_t, hPt_mem, hPt_par, hPt_reg, hm_out, _⟩ :=
            hwire.innerOut_unsplit_complete_exact A_outer hAo_mem ℓ ty_in he_o_mem htb r τ_s hr_ne
              (os_containsRegion_of_giveBackSlotTy?_some r hgb) hgb
              ⟨A_pipe, hAp_mem, hAo_id ▸ hpar, hpipe_regs r hr_reg⟩
          have hPt_eq : P_t = A_pipe := sp_eq_of_countP_eq_one
            (fun A_c : RegionAbs => A_c.parents.contains outerId && A_c.regions.contains r)
            (beq_iff_eq.mp (hcount_pipe r hr_reg)) hPt_mem hAp_mem
            (by simp [hAo_id ▸ hPt_par, hPt_reg])
            (by simp [hpar, hpipe_regs r hr_reg])
          rw [hPt_eq] at hm_out
          rw [List.mem_map]; refine ⟨(innerOrigin ℓ, r, τ_s), List.mem_filter.mpr ⟨hAp_id ▸ hm_out, ?_⟩, rfl⟩
          simp [hr_reg, hgb]
      | _ => simp [AbsProjEntry.loanVal?] at hloan

/-- Lifting `InterpAbsDag` across `hupd₁ : h_bor.write? Ω (.bot ...) = some Ω₁`. -/
theorem splitPending_interpAbsDag_of_write_bot
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω Ω₁ : SymState} {env_exec : SymExecEnv ctx} {h_bor : SymHole} {ℓ : LLBC.Loan}
    {ty_in : SymTy} {v_inner : SymVal}
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω₁ env_exec := by
  have habs : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hupd₁
  have ⟨hΩ₁_loan, _⟩ := sp_containsLoan_of_write_bot hbor hupd₁
  have hloans_sub : ∀ ℓ', ℓ' ∈ Ω₁.allLoans → ℓ' ∈ Ω.allLoans := fun ℓ' hℓ' => by
    rw [mem_allLoans_iff_containsLoan] at hℓ' ⊢; exact hΩ₁_loan ℓ' hℓ'
  have ⟨hΩ₁_pr, _⟩ := sp_projTyAt_of_write_bot hbor hupd₁
  have ⟨hΩ₁_hm, _⟩ := sp_hasLoanMutAt_of_write_bot hbor hupd₁
  have hcomp_plug : ∀ (ℓ₀ : LLBC.Loan) (τ₂ : SymTy) (C : SymValCtx),
      valLoanMutCompat ℓ₀ τ₂ (C.plug (.borrowMut ℓ v_inner)) = true →
      valLoanMutCompat ℓ₀ τ₂ (C.plug (.bot (.ref .erased ty_in .Mut))) = true := by
    intro ℓ₀ τ₂ C h0; induction C with
    | hole => simp [valLoanMutCompat]
    | box _ ih => simpa [SymValCtx.plug, valLoanMutCompat] using ih h0
    | borrowMut _ _ ih => simpa [SymValCtx.plug, valLoanMutCompat] using ih h0
    | loanShr _ _ ih => simpa [SymValCtx.plug, valLoanMutCompat] using ih h0
    | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
      have hall : ∀ xs : List SymVal, valListLoanMutCompat ℓ₀ τ₂ xs = true ↔ ∀ f ∈ xs, valLoanMutCompat ℓ₀ τ₂ f = true := by
        intro xs; induction xs with | nil => simp [valListLoanMutCompat] | cons z zs ihz => simp [valListLoanMutCompat, ihz]
      simp only [SymValCtx.plug, valLoanMutCompat] at h0 ⊢; rw [hall] at h0 ⊢
      intro f hf; simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with hp | rfl | hp
      · exact h0 f (List.mem_append_left _ hp)
      · exact ih (h0 _ (by simp))
      · exact h0 f (List.mem_append_right _ (.tail _ hp))
  unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwu, hru⟩, Hlist⟩
  isplitr
  · ipureintro; refine ⟨?_, ?_, hEnv, fun σ r τ₁ τ₂ h1 h2 => hcoh σ r τ₁ τ₂ (hΩ₁_pr σ r τ₁ h1) (hΩ₁_pr σ r τ₂ h2),
      fun A₁ hA₁ e₁ he₁ ℓ₀ v₀ heq hv => ?_, hsr.mono_active hloans_sub,
      fun aid haid => hfr aid (by simpa [SymState.AbsIdFresh, SymState.containsAbsId, habs] using haid),
      fun ℓ' hℓ' => hio ℓ' (hloans_sub ℓ' hℓ'), by simpa [habs] using hwu, by simpa [habs] using hru⟩
    · have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hwf_c
      exact ⟨by simpa [habs] using h1, h2, by simpa [habs] using h3, by simpa [habs] using h4,
        by simpa [habs] using h5, by simpa [habs] using h6, by simpa [habs] using h7,
        fun aid haid => h8 aid (by simpa [SymState.AbsIdFresh, SymState.containsAbsId, habs] using haid)⟩
    · simpa [HandoffEdgesWF, habs] using hwf_e
    · rw [habs] at hA₁; obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut A₁ hA₁ e₁ he₁ ℓ₀ v₀ heq hv
      refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty (hΩ₁_hm ℓ₀ ty hty)⟩
      unfold loanMutEraseTyCompat at hcomp ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
      refine ⟨⟨fun ⟨y, sy⟩ hy => ?_, fun ⟨u', vu'⟩ hu' => ?_⟩, by simpa [habs] using hcomp.2⟩
      · rw [← SymState.getLocal?_eq_some_iff_mem_toList] at hy
        rcases cntWrite?_root_replace hbor hupd₁ with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩
        · by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy; subst hy
            exact hcomp_plug ℓ₀ τ₂ h_bor.ctx (hcomp.1.1 (y, .live (h_bor.ctx.plug (.borrowMut ℓ v_inner)))
              ((Ω.getLocal?_eq_some_iff_mem_toList y _).mp hx))
          · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
            exact hcomp.1.1 (y, sy) ((Ω.getLocal?_eq_some_iff_mem_toList y sy).mp hy)
        · exact hcomp.1.1 (y, sy) ((Ω.getLocal?_eq_some_iff_mem_toList y sy).mp hy)
      · rw [← SymState.getAnon?_eq_some_iff_mem_toList] at hu'
        rcases cntWrite?_root_replace hbor hupd₁ with ⟨_, _, _, _, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
        · exact hcomp.1.2 (u', vu') ((Ω.getAnon?_eq_some_iff_mem_toList u' vu').mp hu')
        · by_cases huu : u' = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
            exact hcomp_plug ℓ₀ τ₂ h_bor.ctx (hcomp.1.2 (u', h_bor.ctx.plug (.borrowMut ℓ v_inner))
              ((Ω.getAnon?_eq_some_iff_mem_toList u' _).mp hu))
          · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'
            exact hcomp.1.2 (u', vu') ((Ω.getAnon?_eq_some_iff_mem_toList u' vu').mp hu')
  · rw [habs]; iexact Hlist

end PureSplitPendingCoreHelpers

end Aeneas.IrisWP
