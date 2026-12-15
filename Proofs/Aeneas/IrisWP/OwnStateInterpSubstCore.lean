/-
  Wave-3A `substLoan` Renaming Core (`Aeneas.IrisWP.OwnStateInterpSubstCore`,
  Milestone `M47a3` companion to `OwnStateInterpBase`).
-/
import Proofs.Aeneas.IrisWP.OwnStateInterpBase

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

/-! ### 2.4 `substLoan` / Virtual-Alias Renaming Helper Bundle -/

section SubstLoanBundle

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem osib_substLoan_containsSymTy_iff (ℓ_new ℓ_old : LLBC.Loan) (σ : SymId) (τ' : SymTy) :
    ∀ v : SymVal, symValContainsSymTy σ τ' (v.substLoan ℓ_new ℓ_old) ↔ symValContainsSymTy σ τ' v := by
  intro v; constructor
  · induction v using SymVal.ind with
    | sym _ _ => intro h; simp only [SymVal.substLoan] at h; cases h; exact .sym
    | box _ ih => intro h; simp only [SymVal.substLoan] at h; cases h; exact .box (ih ‹_›)
    | borrowMut _ _ ih => intro h; simp only [SymVal.substLoan] at h; cases h; exact .borrowMut (ih ‹_›)
    | loanShr _ _ ih => intro h; simp only [SymVal.substLoan] at h; cases h; exact .loanShr (ih ‹_›)
    | tuple _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | tuple hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; exact .tuple hg (ih g hg hc)
    | variant _ _ _ _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | variant hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; exact .variant hg (ih g hg hc)
    | array _ _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | array hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; exact .array hg (ih g hg hc)
    | slice _ _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | slice hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; exact .slice hg (ih g hg hc)
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | symB _ _ | ignored _ =>
      intro h; simp only [SymVal.substLoan] at h; cases h
  · intro h; induction h with
    | sym => simp only [SymVal.substLoan]; exact .sym
    | box _ ih => simp only [SymVal.substLoan]; exact .box ih
    | borrowMut _ ih => simp only [SymVal.substLoan]; exact .borrowMut ih
    | loanShr _ ih => simp only [SymVal.substLoan]; exact .loanShr ih
    | tuple hf _ ih => simp only [SymVal.substLoan, osib_map_attach_substLoan]; exact .tuple (List.mem_map_of_mem hf) ih
    | variant hf _ ih => simp only [SymVal.substLoan, osib_map_attach_substLoan]; exact .variant (List.mem_map_of_mem hf) ih
    | array hf _ ih => simp only [SymVal.substLoan, osib_map_attach_substLoan]; exact .array (List.mem_map_of_mem hf) ih
    | slice hf _ ih => simp only [SymVal.substLoan, osib_map_attach_substLoan]; exact .slice (List.mem_map_of_mem hf) ih

theorem osib_substLoan_containsSymBTy_iff (ℓ_new ℓ_old : LLBC.Loan) (σ : SymId) (τ' : SymTy) :
    ∀ v : SymVal, symValContainsSymBTy σ τ' (v.substLoan ℓ_new ℓ_old) ↔ symValContainsSymBTy σ τ' v := by
  intro v; constructor
  · induction v using SymVal.ind with
    | symB _ _ => intro h; simp only [SymVal.substLoan] at h; cases h; exact .symB
    | box _ ih => intro h; simp only [SymVal.substLoan] at h; cases h; exact .box (ih ‹_›)
    | borrowMut _ _ ih => intro h; simp only [SymVal.substLoan] at h; cases h; exact .borrowMut (ih ‹_›)
    | loanShr _ _ ih => intro h; simp only [SymVal.substLoan] at h; cases h; exact .loanShr (ih ‹_›)
    | tuple _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | tuple hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; exact .tuple hg (ih g hg hc)
    | variant _ _ _ _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | variant hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; exact .variant hg (ih g hg hc)
    | array _ _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | array hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; exact .array hg (ih g hg hc)
    | slice _ _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | slice hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; exact .slice hg (ih g hg hc)
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
      intro h; simp only [SymVal.substLoan] at h; cases h
  · intro h; induction h with
    | symB => simp only [SymVal.substLoan]; exact .symB
    | box _ ih => simp only [SymVal.substLoan]; exact .box ih
    | borrowMut _ ih => simp only [SymVal.substLoan]; exact .borrowMut ih
    | loanShr _ ih => simp only [SymVal.substLoan]; exact .loanShr ih
    | tuple hf _ ih => simp only [SymVal.substLoan, osib_map_attach_substLoan]; exact .tuple (List.mem_map_of_mem hf) ih
    | variant hf _ ih => simp only [SymVal.substLoan, osib_map_attach_substLoan]; exact .variant (List.mem_map_of_mem hf) ih
    | array hf _ ih => simp only [SymVal.substLoan, osib_map_attach_substLoan]; exact .array (List.mem_map_of_mem hf) ih
    | slice hf _ ih => simp only [SymVal.substLoan, osib_map_attach_substLoan]; exact .slice (List.mem_map_of_mem hf) ih

theorem osib_substLoan_containsBorrowShrLeaf (ℓ_new ℓ_old ℓ' : LLBC.Loan) :
    ∀ v : SymVal, symValContainsBorrowShrLeaf ℓ' (v.substLoan ℓ_new ℓ_old) →
      ∃ ℓ₀, symValContainsBorrowShrLeaf ℓ₀ v ∧ ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
  intro v; induction v using SymVal.ind with
  | borrowShr ℓ₀ _ => intro h; simp only [SymVal.substLoan] at h; cases h; exact ⟨ℓ₀, .borrowShr, rfl⟩
  | box _ ih => intro h; simp only [SymVal.substLoan] at h; cases h; obtain ⟨ℓ₀, h0, he⟩ := ih ‹_›; exact ⟨ℓ₀, .box h0, he⟩
  | borrowMut _ _ ih => intro h; simp only [SymVal.substLoan] at h; cases h; obtain ⟨ℓ₀, h0, he⟩ := ih ‹_›; exact ⟨ℓ₀, .borrowMut h0, he⟩
  | loanShr _ _ ih => intro h; simp only [SymVal.substLoan] at h; cases h; obtain ⟨ℓ₀, h0, he⟩ := ih ‹_›; exact ⟨ℓ₀, .loanShr h0, he⟩
  | tuple _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | tuple hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; obtain ⟨ℓ₀, h0, he⟩ := ih g hg hc; exact ⟨ℓ₀, .tuple hg h0, he⟩
  | variant _ _ _ _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | variant hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; obtain ⟨ℓ₀, h0, he⟩ := ih g hg hc; exact ⟨ℓ₀, .variant hg h0, he⟩
  | array _ _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | array hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; obtain ⟨ℓ₀, h0, he⟩ := ih g hg hc; exact ⟨ℓ₀, .array hg h0, he⟩
  | slice _ _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | slice hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; obtain ⟨ℓ₀, h0, he⟩ := ih g hg hc; exact ⟨ℓ₀, .slice hg h0, he⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro h; simp only [SymVal.substLoan] at h; cases h

theorem osib_containsBorrowShrLeaf_substLoan (ℓ_new ℓ_old ℓ₀ : LLBC.Loan)
    {v : SymVal} (h : symValContainsBorrowShrLeaf ℓ₀ v) :
    symValContainsBorrowShrLeaf (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) (v.substLoan ℓ_new ℓ_old) := by
  induction h with
  | borrowShr => simp only [SymVal.substLoan]; exact .borrowShr
  | box _ ih => simp only [SymVal.substLoan]; exact .box ih
  | borrowMut _ ih => simp only [SymVal.substLoan]; exact .borrowMut ih
  | loanShr _ ih => simp only [SymVal.substLoan]; exact .loanShr ih
  | tuple hf _ ih => simp only [SymVal.substLoan, osib_map_attach_substLoan]; exact .tuple (List.mem_map_of_mem hf) ih
  | variant hf _ ih => simp only [SymVal.substLoan, osib_map_attach_substLoan]; exact .variant (List.mem_map_of_mem hf) ih
  | array hf _ ih => simp only [SymVal.substLoan, osib_map_attach_substLoan]; exact .array (List.mem_map_of_mem hf) ih
  | slice hf _ ih => simp only [SymVal.substLoan, osib_map_attach_substLoan]; exact .slice (List.mem_map_of_mem hf) ih

theorem osib_substLoan_containsBorrowShrTy (ℓ_new ℓ_old ℓ' : LLBC.Loan) (ty_b : SymTy) :
    ∀ v : SymVal, symValContainsBorrowShrTy ℓ' ty_b (v.substLoan ℓ_new ℓ_old) →
      ∃ ℓ₀, symValContainsBorrowShrTy ℓ₀ ty_b v ∧ ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
  intro v; induction v using SymVal.ind with
  | borrowShr ℓ₀ _ => intro h; simp only [SymVal.substLoan] at h; cases h; exact ⟨ℓ₀, .borrowShr, rfl⟩
  | box _ ih => intro h; simp only [SymVal.substLoan] at h; cases h; obtain ⟨ℓ₀, h0, he⟩ := ih ‹_›; exact ⟨ℓ₀, .box h0, he⟩
  | borrowMut _ _ ih => intro h; simp only [SymVal.substLoan] at h; cases h; obtain ⟨ℓ₀, h0, he⟩ := ih ‹_›; exact ⟨ℓ₀, .borrowMut h0, he⟩
  | loanShr _ _ ih => intro h; simp only [SymVal.substLoan] at h; cases h; obtain ⟨ℓ₀, h0, he⟩ := ih ‹_›; exact ⟨ℓ₀, .loanShr h0, he⟩
  | tuple _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | tuple hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; obtain ⟨ℓ₀, h0, he⟩ := ih g hg hc; exact ⟨ℓ₀, .tuple hg h0, he⟩
  | variant _ _ _ _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | variant hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; obtain ⟨ℓ₀, h0, he⟩ := ih g hg hc; exact ⟨ℓ₀, .variant hg h0, he⟩
  | array _ _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | array hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; obtain ⟨ℓ₀, h0, he⟩ := ih g hg hc; exact ⟨ℓ₀, .array hg h0, he⟩
  | slice _ _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | slice hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; obtain ⟨ℓ₀, h0, he⟩ := ih g hg hc; exact ⟨ℓ₀, .slice hg h0, he⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro h; simp only [SymVal.substLoan] at h; cases h

theorem osib_substLoan_containsBorrowResTy (ℓ_new ℓ_old ℓ' : LLBC.Loan) (ty_b : SymTy) :
    ∀ v : SymVal, symValContainsBorrowResTy ℓ' ty_b (v.substLoan ℓ_new ℓ_old) →
      ∃ ℓ₀, symValContainsBorrowResTy ℓ₀ ty_b v ∧ ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
  intro v; induction v using SymVal.ind with
  | borrowRes ℓ₀ _ => intro h; simp only [SymVal.substLoan] at h; cases h; exact ⟨ℓ₀, .borrowRes, rfl⟩
  | box _ ih => intro h; simp only [SymVal.substLoan] at h; cases h; obtain ⟨ℓ₀, h0, he⟩ := ih ‹_›; exact ⟨ℓ₀, .box h0, he⟩
  | borrowMut _ _ ih => intro h; simp only [SymVal.substLoan] at h; cases h; obtain ⟨ℓ₀, h0, he⟩ := ih ‹_›; exact ⟨ℓ₀, .borrowMut h0, he⟩
  | loanShr _ _ ih => intro h; simp only [SymVal.substLoan] at h; cases h; obtain ⟨ℓ₀, h0, he⟩ := ih ‹_›; exact ⟨ℓ₀, .loanShr h0, he⟩
  | tuple _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | tuple hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; obtain ⟨ℓ₀, h0, he⟩ := ih g hg hc; exact ⟨ℓ₀, .tuple hg h0, he⟩
  | variant _ _ _ _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | variant hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; obtain ⟨ℓ₀, h0, he⟩ := ih g hg hc; exact ⟨ℓ₀, .variant hg h0, he⟩
  | array _ _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | array hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; obtain ⟨ℓ₀, h0, he⟩ := ih g hg hc; exact ⟨ℓ₀, .array hg h0, he⟩
  | slice _ _ ih => intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | slice hf hc => rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩; obtain ⟨ℓ₀, h0, he⟩ := ih g hg hc; exact ⟨ℓ₀, .slice hg h0, he⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro h; simp only [SymVal.substLoan] at h; cases h

private theorem osib_containsLoan_plug {C : SymValCtx} {v : SymVal} {ℓ : LLBC.Loan}
    (hc : v.containsLoan ℓ = true) : (C.plug v).containsLoan ℓ = true := by
  induction C with
  | hole => exact hc
  | box _ ih => simpa [SymValCtx.plug, SymVal.containsLoan] using ih
  | borrowMut _ _ ih | loanShr _ _ ih => simp only [SymValCtx.plug, SymVal.containsLoan, Bool.or_eq_true]; exact Or.inr ih
  | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
    simp only [SymValCtx.plug, SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, by simp, ih⟩

private theorem osib_matchListAround_substLoan_rev (ℓ_new ℓ_old : LLBC.Loan)
    (pre' post' fs : List SymVal) {mid' : SymVal}
    (hm' : matchListAround? pre' (fs.map (SymVal.substLoan ℓ_new ℓ_old)) post' = some mid') :
    ∃ pre mid post, fs = pre ++ mid :: post ∧
      pre' = pre.map (SymVal.substLoan ℓ_new ℓ_old) ∧
      post' = post.map (SymVal.substLoan ℓ_new ℓ_old) ∧
      mid' = mid.substLoan ℓ_new ℓ_old := by
  rw [matchListAround?_eq_some_iff] at hm'
  have hlen : fs.length = pre'.length + 1 + post'.length := by
    have hc := congrArg List.length hm'; simp at hc; omega
  obtain ⟨pre, mid, post, rfl, hpre, hpost⟩ := ovs_list_split_append hlen
  simp only [List.map_append, List.map_cons] at hm'
  obtain ⟨hp1, hmid, hp2⟩ := append_cons_inj_of_length_eq (by simp [hpre]) hm'
  exact ⟨pre, mid, post, rfl, hp1.symm, hp2.symm, hmid.symm⟩

private theorem osib_extract?_substLoan_rev (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ (C' : SymValCtx) (v w : SymVal),
      C'.extract? (v.substLoan ℓ_new ℓ_old) = some w →
      ∃ (C : SymValCtx) (u : SymVal),
        C.extract? v = some u ∧ C' = C.substLoan ℓ_new ℓ_old ∧ w = u.substLoan ℓ_new ℓ_old
  | .hole, v, w, h => by
    simp only [SymValCtx.extract?_hole, Option.some.injEq] at h
    subst h; exact ⟨SymValCtx.hole, v, rfl, rfl, rfl⟩
  | .box C', v, w, h => by
    cases v <;> simp only [SymVal.substLoan, SymValCtx.extract?] at h <;> try contradiction
    rename_i inner; obtain ⟨C, u, hex, rfl, rfl⟩ := osib_extract?_substLoan_rev ℓ_new ℓ_old C' inner w h
    exact ⟨.box C, u, hex, rfl, rfl⟩
  | .borrowMut ℓ' C', v, w, h => by
    cases v <;> simp only [SymVal.substLoan, SymValCtx.extract?] at h <;> try contradiction
    rename_i ℓ₀ inner
    by_cases hEq : ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀)
    · simp only [hEq, beq_self_eq_true, ↓reduceIte] at h
      obtain ⟨C, u, hex, rfl, rfl⟩ := osib_extract?_substLoan_rev ℓ_new ℓ_old C' inner w h
      exact ⟨.borrowMut ℓ₀ C, u, by simp [SymValCtx.extract?, hex], by simp [SymValCtx.substLoan, hEq], rfl⟩
    · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | .loanShr ℓ' C', v, w, h => by
    cases v <;> simp only [SymVal.substLoan, SymValCtx.extract?] at h <;> try contradiction
    rename_i ℓ₀ snap
    by_cases hEq : ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀)
    · simp only [hEq, beq_self_eq_true, ↓reduceIte] at h
      obtain ⟨C, u, hex, rfl, rfl⟩ := osib_extract?_substLoan_rev ℓ_new ℓ_old C' snap w h
      exact ⟨.loanShr ℓ₀ C, u, by simp [SymValCtx.extract?, hex], by simp [SymValCtx.substLoan, hEq], rfl⟩
    · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | .tuple pre' C' post', v, w, h => by
    cases v <;> simp only [SymVal.substLoan, osib_map_attach_substLoan, SymValCtx.extract?] at h <;> try contradiction
    rename_i fs; simp only [Option.bind_eq_some_iff] at h; rcases h with ⟨mid', hm', hex'⟩
    obtain ⟨pre, mid, post, rfl, rfl, rfl, rfl⟩ := osib_matchListAround_substLoan_rev ℓ_new ℓ_old pre' post' fs hm'
    obtain ⟨C, u, hex, rfl, rfl⟩ := osib_extract?_substLoan_rev ℓ_new ℓ_old C' mid w hex'
    exact ⟨.tuple pre C post, u, by simp [SymValCtx.extract?, hex], rfl, rfl⟩
  | .variant tyId vid disc pre' C' post', v, w, h => by
    cases v <;> simp only [SymVal.substLoan, osib_map_attach_substLoan, SymValCtx.extract?] at h <;> try contradiction
    rename_i tyId₀ vid₀ disc₀ fs; split at h <;> try contradiction
    rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [Option.bind_eq_some_iff] at h; rcases h with ⟨mid', hm', hex'⟩
    obtain ⟨pre, mid, post, rfl, rfl, rfl, rfl⟩ := osib_matchListAround_substLoan_rev ℓ_new ℓ_old pre' post' fs hm'
    obtain ⟨C, u, hex, rfl, rfl⟩ := osib_extract?_substLoan_rev ℓ_new ℓ_old C' mid w hex'
    exact ⟨.variant tyId vid disc pre C post, u, by simp [SymValCtx.extract?, hex], rfl, rfl⟩
  | .array et' pre' C' post', v, w, h => by
    cases v <;> simp only [SymVal.substLoan, osib_map_attach_substLoan, SymValCtx.extract?] at h <;> try contradiction
    rename_i et fs; split at h <;> try contradiction
    rename_i hEq; simp only [beq_iff_eq] at hEq
    simp only [Option.bind_eq_some_iff] at h; rcases h with ⟨mid', hm', hex'⟩
    obtain ⟨pre, mid, post, rfl, rfl, rfl, rfl⟩ := osib_matchListAround_substLoan_rev ℓ_new ℓ_old pre' post' fs hm'
    obtain ⟨C, u, hex, rfl, rfl⟩ := osib_extract?_substLoan_rev ℓ_new ℓ_old C' mid w hex'
    exact ⟨.array et pre C post, u, by simp [SymValCtx.extract?, hex], by simp [SymValCtx.substLoan, hEq], rfl⟩
  | .slice et' pre' C' post', v, w, h => by
    cases v <;> simp only [SymVal.substLoan, osib_map_attach_substLoan, SymValCtx.extract?] at h <;> try contradiction
    rename_i et fs; split at h <;> try contradiction
    rename_i hEq; simp only [beq_iff_eq] at hEq
    simp only [Option.bind_eq_some_iff] at h; rcases h with ⟨mid', hm', hex'⟩
    obtain ⟨pre, mid, post, rfl, rfl, rfl, rfl⟩ := osib_matchListAround_substLoan_rev ℓ_new ℓ_old pre' post' fs hm'
    obtain ⟨C, u, hex, rfl, rfl⟩ := osib_extract?_substLoan_rev ℓ_new ℓ_old C' mid w hex'
    exact ⟨.slice et pre C post, u, by simp [SymValCtx.extract?, hex], by simp [SymValCtx.substLoan, hEq], rfl⟩

def osib_holeSubstLoan (ℓ_new ℓ_old : LLBC.Loan) : SymHole → SymHole
  | .localHole x C => .localHole x (C.substLoan ℓ_new ℓ_old)
  | .anonHole u C => .anonHole u (C.substLoan ℓ_new ℓ_old)

private def osib_readTargetSubstLoan (ℓ_new ℓ_old : LLBC.Loan) : SymReadTarget → SymReadTarget
  | .symHole h => .symHole (osib_holeSubstLoan ℓ_new ℓ_old h)
  | .absHole aid idx C => .absHole aid idx (C.substLoan ℓ_new ℓ_old)
  | t => t

theorem osib_hole_read?_fresh {Ω : SymState} {ℓ_new : LLBC.Loan} {h : SymHole} {w : SymVal}
    (hfresh : Ω.LoanFresh ℓ_new) (hr : h.read? Ω = some w) : w.containsLoan ℓ_new = false := by
  refine Bool.eq_false_iff.mpr fun hc => ?_
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hr
    cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
    rename_i s; cases s <;> simp only at hr <;> try contradiction
    rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
    exact hfresh (Or.inl ⟨x, _, hx, osib_containsLoan_plug hc⟩)
  | anonHole u C =>
    simp only [SymHole.read?] at hr
    cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
    rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
    exact hfresh (Or.inr (Or.inl ⟨u, _, hu, osib_containsLoan_plug hc⟩))

theorem osib_hole_read?_substLoan (Ω : SymState) (ℓ_new ℓ_old : LLBC.Loan)
    (h : SymHole) (w : SymVal) (hr : h.read? Ω = some w) :
    (osib_holeSubstLoan ℓ_new ℓ_old h).read? (Ω.substLoan ℓ_new ℓ_old) =
      some (w.substLoan ℓ_new ℓ_old) := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hr
    cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
    rename_i slot; cases slot <;> simp only at hr <;> try contradiction
    rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
    simp only [osib_holeSubstLoan, SymHole.read?, SymState.substLoan_getLocal?, hx,
      Option.map_some, LocalSlot.substLoan]
    rw [SymValCtx.substLoan_plug, SymValCtx.extract?_plug]
  | anonHole u C =>
    simp only [SymHole.read?] at hr
    cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
    rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
    simp only [osib_holeSubstLoan, SymHole.read?, SymState.substLoan_getAnon?, hu, Option.map_some]
    rw [SymValCtx.substLoan_plug, SymValCtx.extract?_plug]

theorem osib_hole_read?_substLoan_rev {Ω : SymState} {ℓ_new ℓ_old : LLBC.Loan}
    {h' : SymHole} {w' : SymVal}
    (hr : h'.read? (Ω.substLoan ℓ_new ℓ_old) = some w') :
    ∃ h w, h.read? Ω = some w ∧ h' = osib_holeSubstLoan ℓ_new ℓ_old h ∧ w' = w.substLoan ℓ_new ℓ_old := by
  cases h' with
  | localHole x C' =>
    simp only [SymHole.read?, SymState.substLoan_getLocal?] at hr
    cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
    rename_i slot; cases slot <;> simp only [Option.map_some, LocalSlot.substLoan] at hr <;> try contradiction
    rename_i v; obtain ⟨C, u, hex, rfl, rfl⟩ := osib_extract?_substLoan_rev ℓ_new ℓ_old C' v w' hr
    exact ⟨.localHole x C, u, by simp [SymHole.read?, hx, hex], rfl, rfl⟩
  | anonHole u C' =>
    simp only [SymHole.read?, SymState.substLoan_getAnon?] at hr
    cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
    rename_i v; obtain ⟨C, w, hex, rfl, rfl⟩ := osib_extract?_substLoan_rev ℓ_new ℓ_old C' v w' hr
    exact ⟨.anonHole u C, w, by simp [SymHole.read?, hu, hex], rfl, rfl⟩

private theorem osib_abs_containsBorrowMut_substLoan_rev {ℓ_new ℓ_old ℓ : LLBC.Loan}
    {A : RegionAbs} (hfresh : A.containsLoan ℓ_new = false)
    (hbm : (A.substLoan ℓ_new ℓ_old).containsBorrowMut ℓ = true) :
    ∃ ℓ₀, A.containsBorrowMut ℓ₀ = true ∧ ℓ = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
  have hbm_val : ∀ v : SymVal, v.containsLoan ℓ_new = false →
      (v.substLoan ℓ_new ℓ_old).containsBorrowMut ℓ = true →
      ∃ ℓ₀, v.containsBorrowMut ℓ₀ = true ∧ ℓ = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
    intro v; induction v using SymVal.ind with
    | borrowMut ℓ₀ inner ih =>
      intro hfr hc; simp only [SymVal.substLoan, SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at hc
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr
      rcases hc with heq | hin
      · exact ⟨ℓ₀, by simp [SymVal.containsBorrowMut], by by_cases h0 : ℓ₀ = ℓ_old <;> simp_all⟩
      · obtain ⟨ℓ₁, h1, he⟩ := ih hfr.2 hin; exact ⟨ℓ₁, by simp [SymVal.containsBorrowMut, h1], he⟩
    | loanShr _ inner ih =>
      intro hfr hc; simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr
      obtain ⟨ℓ₁, h1, he⟩ := ih hfr.2 (by simpa [SymVal.substLoan, SymVal.containsBorrowMut] using hc)
      exact ⟨ℓ₁, by simpa [SymVal.containsBorrowMut] using h1, he⟩
    | box inner ih =>
      intro hfr hc
      obtain ⟨ℓ₁, h1, he⟩ := ih (by simpa [SymVal.containsLoan] using hfr)
        (by simpa [SymVal.substLoan, SymVal.containsBorrowMut] using hc)
      exact ⟨ℓ₁, by simpa [SymVal.containsBorrowMut] using h1, he⟩
    | tuple fs ih => intro hfr hc; simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at hc; rcases hc with ⟨_, ⟨f, hf, rfl⟩, hcf⟩; rw [SymVal.containsLoan, List.any_eq_false] at hfr; obtain ⟨ℓ₁, h1, he⟩ := ih f hf (Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))) hcf; exact ⟨ℓ₁, by simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h1⟩, he⟩
    | variant _ _ _ fs ih => intro hfr hc; simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at hc; rcases hc with ⟨_, ⟨f, hf, rfl⟩, hcf⟩; rw [SymVal.containsLoan, List.any_eq_false] at hfr; obtain ⟨ℓ₁, h1, he⟩ := ih f hf (Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))) hcf; exact ⟨ℓ₁, by simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h1⟩, he⟩
    | array _ fs ih => intro hfr hc; simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at hc; rcases hc with ⟨_, ⟨f, hf, rfl⟩, hcf⟩; rw [SymVal.containsLoan, List.any_eq_false] at hfr; obtain ⟨ℓ₁, h1, he⟩ := ih f hf (Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))) hcf; exact ⟨ℓ₁, by simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h1⟩, he⟩
    | slice _ fs ih => intro hfr hc; simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at hc; rcases hc with ⟨_, ⟨f, hf, rfl⟩, hcf⟩; rw [SymVal.containsLoan, List.any_eq_false] at hfr; obtain ⟨ℓ₁, h1, he⟩ := ih f hf (Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))) hcf; exact ⟨ℓ₁, by simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h1⟩, he⟩
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
    | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      intro _ hc; simp [SymVal.substLoan, SymVal.containsBorrowMut] at hc
  simp only [RegionAbs.substLoan, RegionAbs.containsBorrowMut, List.any_eq_true, List.mem_map] at hbm
  rcases hbm with ⟨_, ⟨e, he, rfl⟩, hce⟩
  rw [RegionAbs.containsLoan, List.any_eq_false] at hfresh
  have hfr_e : e.containsLoan ℓ_new = false := Bool.eq_false_iff.mpr (hfresh e he)
  cases e with
  | borrowMut ℓ₀ v =>
    simp only [AbsProjEntry.substLoan, AbsProjEntry.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at hce
    simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at hfr_e
    rcases hce with heq | hv
    · exact ⟨ℓ₀, List.any_eq_true.mpr ⟨.borrowMut ℓ₀ v, he, by simp [AbsProjEntry.containsBorrowMut]⟩,
        by by_cases h0 : ℓ₀ = ℓ_old <;> simp_all⟩
    · obtain ⟨ℓ₁, h1, heq⟩ := hbm_val v hfr_e.2 hv
      exact ⟨ℓ₁, List.any_eq_true.mpr ⟨.borrowMut ℓ₀ v, he, by simp [AbsProjEntry.containsBorrowMut, h1]⟩, heq⟩
  | loanShr ℓ₀ snap =>
    simp only [AbsProjEntry.substLoan, AbsProjEntry.containsBorrowMut] at hce
    simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at hfr_e
    obtain ⟨ℓ₁, h1, heq⟩ := hbm_val snap hfr_e.2 hce
    exact ⟨ℓ₁, List.any_eq_true.mpr ⟨.loanShr ℓ₀ snap, he, by simp [AbsProjEntry.containsBorrowMut, h1]⟩, heq⟩
  | _ => simp [AbsProjEntry.substLoan, AbsProjEntry.containsBorrowMut] at hce

/-- `RootLoanMapInj` preservation across `Ω.substLoan ℓ_new ℓ_old` and virtual-alias extension `L'`. -/
theorem RootLoanMapInj_substLoan {ext : ExtSigEnv} {Ω : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    (hinj : RootLoanMapInj ext Ω sglob L) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : Ω.LoanFresh ℓ_new) (hnot_ext : ℓ_new ∉ ext.mutLoans)
    (hno_old_static_if_hosted : (Ω.getStaticLoan? ℓ_old).isSome = true ∨ ℓ_old ∈ ext.mutLoans →
      ¬ SymHoleHostedLoanShr Ω ℓ_old ∧ ¬ SymHoleHostedLoanMut Ω ℓ_old) :
    RootLoanMapInj ext (Ω.substLoan ℓ_new ℓ_old) sglob L' := by
  have hrev_hole : ∀ {P : SymVal → LLBC.Loan → Prop},
      (∀ w ℓ', P (w.substLoan ℓ_new ℓ_old) ℓ' → ∃ ℓ₀, P w ℓ₀ ∧ ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀)) →
      (∀ w ℓ, P w ℓ → w.containsLoan ℓ = true) →
      ∀ ℓ, (∃ (h' : SymHole) (w' : SymVal), h'.read? (Ω.substLoan ℓ_new ℓ_old) = some w' ∧ P w' ℓ) →
      ∃ (ℓ₀ : LLBC.Loan) (h : SymHole) (w : SymVal), h.read? Ω = some w ∧ P w ℓ₀ ∧ L' ℓ = L ℓ₀ ∧
        (ℓ ≠ ℓ_new → ℓ₀ = ℓ) ∧ (ℓ = ℓ_new → ℓ₀ = ℓ_old) := by
    intro P hsub hcl ℓ ⟨h', w', hr', hp'⟩
    obtain ⟨h, w, hr, _, rfl⟩ := osib_hole_read?_substLoan_rev hr'
    obtain ⟨ℓ₀, hpw, heq⟩ := hsub w ℓ hp'
    have hfr := osib_hole_read?_fresh hfresh hr
    have hne₀ : ℓ₀ ≠ ℓ_new := fun h0 => by subst h0; rw [hcl w ℓ₀ hpw] at hfr; cases hfr
    by_cases hℓ_eq : ℓ = ℓ_new
    · have h₀_eq : ℓ₀ = ℓ_old := Classical.byContradiction fun hn =>
        hne₀ (by rw [beq_false_of_ne hn] at heq; exact heq.symm.trans hℓ_eq)
      rw [h₀_eq] at hpw; subst hℓ_eq
      exact ⟨ℓ_old, h, w, hr, hpw, hL_new, fun hn => absurd rfl hn, fun _ => rfl⟩
    · have h₀_eq : ℓ₀ = ℓ := by
        by_cases ho : ℓ₀ = ℓ_old
        · subst ho; simp only [beq_self_eq_true, ↓reduceIte] at heq; exact absurd heq hℓ_eq
        · simpa [beq_false_of_ne ho] using heq.symm
      rw [h₀_eq] at hpw
      exact ⟨ℓ, h, w, hr, hpw, hL_ne ℓ hℓ_eq, fun _ => rfl, fun he => absurd he hℓ_eq⟩
  have hrev_shr : ∀ ℓ, SymHoleHostedLoanShr (Ω.substLoan ℓ_new ℓ_old) ℓ →
      ∃ ℓ₀, SymHoleHostedLoanShr Ω ℓ₀ ∧ L' ℓ = L ℓ₀ ∧ (ℓ ≠ ℓ_new → ℓ₀ = ℓ) ∧
        (ℓ = ℓ_new → ℓ₀ = ℓ_old) := by
    intro ℓ ⟨h', snap', hr'⟩
    obtain ⟨ℓ₀, h, w, hr, ⟨snap, rfl⟩, hL0, hne, he⟩ := hrev_hole
      (P := fun v ℓ' => ∃ s, v = .loanShr ℓ' s)
      (fun w ℓ' ⟨s, hw⟩ => by
        cases w <;> simp only [SymVal.substLoan] at hw <;> try contradiction
        exact ⟨_, ⟨_, rfl⟩, (SymVal.loanShr.inj hw).1.symm⟩)
      (fun w ℓ ⟨s, hw⟩ => by subst hw; simp [SymVal.containsLoan])
      ℓ ⟨h', .loanShr ℓ snap', hr', snap', rfl⟩
    exact ⟨ℓ₀, ⟨h, snap, hr⟩, hL0, hne, he⟩
  have hrev_mut : ∀ ℓ, SymHoleHostedLoanMut (Ω.substLoan ℓ_new ℓ_old) ℓ →
      ∃ ℓ₀, SymHoleHostedLoanMut Ω ℓ₀ ∧ L' ℓ = L ℓ₀ ∧ (ℓ ≠ ℓ_new → ℓ₀ = ℓ) ∧
        (ℓ = ℓ_new → ℓ₀ = ℓ_old) := by
    intro ℓ ⟨h', ty', hr'⟩
    obtain ⟨ℓ₀, h, w, hr, ⟨ty₀, rfl⟩, hL0, hne, he⟩ := hrev_hole
      (P := fun v ℓ' => ∃ t, v = .loanMut ℓ' t)
      (fun w ℓ' ⟨t, hw⟩ => by
        cases w <;> simp only [SymVal.substLoan] at hw <;> try contradiction
        exact ⟨_, ⟨_, rfl⟩, (SymVal.loanMut.inj hw).1.symm⟩)
      (fun w ℓ ⟨t, hw⟩ => by subst hw; simp [SymVal.containsLoan])
      ℓ ⟨h', .loanMut ℓ ty', hr', ty', rfl⟩
    exact ⟨ℓ₀, ⟨h, ty₀, hr⟩, hL0, hne, he⟩
  have hrev_ext : ∀ ℓ, ExtMutInNonEndAbs ext (Ω.substLoan ℓ_new ℓ_old) ℓ →
      ℓ ≠ ℓ_new ∧ ExtMutInNonEndAbs ext Ω ℓ ∧ L' ℓ = L ℓ := by
    intro ℓ ⟨hext, A', hA', hcan', hbm'⟩
    have hne : ℓ ≠ ℓ_new := fun heq => hnot_ext (heq ▸ hext)
    simp only [SymState.substLoan] at hA'; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
    have hfrA : A.containsLoan ℓ_new = false := Bool.eq_false_iff.mpr fun hc =>
      hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, hc⟩)))
    obtain ⟨ℓ₀, hbm₀, heq⟩ := osib_abs_containsBorrowMut_substLoan_rev hfrA hbm'
    have h₀_eq : ℓ₀ = ℓ := by
      by_cases ho : ℓ₀ = ℓ_old
      · rw [ho] at heq; simp only [beq_self_eq_true, ↓reduceIte] at heq; exact absurd heq hne
      · have hb : (ℓ₀ == ℓ_old) = false := beq_false_of_ne ho
        rw [hb] at heq; exact heq.symm
    rw [h₀_eq] at hbm₀
    exact ⟨hne, ⟨hext, A, hA, hcan', hbm₀⟩, hL_ne ℓ hne⟩
  have hrev_root : ∀ ℓ, IsPhysicalRootLoan ext (Ω.substLoan ℓ_new ℓ_old) ℓ →
      ∃ ℓ₀, IsPhysicalRootLoan ext Ω ℓ₀ ∧ L' ℓ = L ℓ₀ ∧ (ℓ ≠ ℓ_new → ℓ₀ = ℓ) ∧
        (ℓ = ℓ_new → ℓ₀ = ℓ_old ∧ (SymHoleHostedLoanShr Ω ℓ_old ∨ SymHoleHostedLoanMut Ω ℓ_old)) := by
    intro ℓ hr
    rcases hr with h1 | h2 | h3 | h4
    · obtain ⟨ℓ₀, hs, hL0, hne, he⟩ := hrev_shr ℓ h1
      exact ⟨ℓ₀, Or.inl hs, hL0, hne, fun h => ⟨he h, Or.inl (he h ▸ hs)⟩⟩
    · simp only [SymState.substLoan_getStaticLoan?] at h2
      have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; exact hfresh (Or.inr (Or.inr (Or.inl h2)))
      exact ⟨ℓ, Or.inr (Or.inl h2), hL_ne ℓ hne, fun _ => rfl, fun he => absurd he hne⟩
    · obtain ⟨ℓ₀, hm, hL0, hne, he⟩ := hrev_mut ℓ h3
      exact ⟨ℓ₀, Or.inr (Or.inr (Or.inl hm)), hL0, hne, fun h => ⟨he h, Or.inr (he h ▸ hm)⟩⟩
    · obtain ⟨hne, hext, hL0⟩ := hrev_ext ℓ h4
      exact ⟨ℓ, Or.inr (Or.inr (Or.inr hext)), hL0, fun _ => rfl, fun he => absurd he hne⟩
  have hno_old_sub : ℓ_old ≠ ℓ_new → (SymHoleHostedLoanShr Ω ℓ_old ∨ SymHoleHostedLoanMut Ω ℓ_old) →
      IsPhysicalRootLoan ext (Ω.substLoan ℓ_new ℓ_old) ℓ_old → False := by
    intro hne_on hhost hr
    rcases hr with ⟨h', s', hr'⟩ | hstat | ⟨h', t', hr'⟩ | hext
    · obtain ⟨h, w, hr0, _, hw⟩ := osib_hole_read?_substLoan_rev hr'
      cases w <;> simp only [SymVal.substLoan] at hw <;> try contradiction
      rename_i ℓₓ _; have hc := (SymVal.loanShr.inj hw).1
      by_cases hx : ℓₓ = ℓ_old
      · simp [hx] at hc; exact hne_on hc
      · simp [beq_false_of_ne hx] at hc; exact hx hc.symm
    · simp only [SymState.substLoan_getStaticLoan?] at hstat
      exact hhost.elim (hno_old_static_if_hosted (Or.inl hstat)).1 (hno_old_static_if_hosted (Or.inl hstat)).2
    · obtain ⟨h, w, hr0, _, hw⟩ := osib_hole_read?_substLoan_rev hr'
      cases w <;> simp only [SymVal.substLoan] at hw <;> try contradiction
      rename_i ℓₓ _; have hc := (SymVal.loanMut.inj hw).1
      by_cases hx : ℓₓ = ℓ_old
      · simp [hx] at hc; exact hne_on hc
      · simp [beq_false_of_ne hx] at hc; exact hx hc.symm
    · exact hhost.elim (hno_old_static_if_hosted (Or.inr hext.1)).1 (hno_old_static_if_hosted (Or.inr hext.1)).2
  refine
    { staticId := fun ℓ ty h => ?_
      rootInj := fun ℓ₁ ℓ₂ h1 h2 heq => ?_
      nonStaticDisj := fun ℓ hns e he => ?_ }
  · simp only [SymState.substLoan_getStaticLoan?] at h
    have hne : ℓ ≠ ℓ_new := fun heq => hfresh (heq ▸ Or.inr (Or.inr (Or.inl (by simp [h]))))
    rw [hL_ne ℓ hne]; exact hinj.staticId ℓ ty h
  · obtain ⟨ℓ₀₁, hr1, hL1, hne1, he1⟩ := hrev_root ℓ₁ h1
    obtain ⟨ℓ₀₂, hr2, hL2, hne2, he2⟩ := hrev_root ℓ₂ h2
    have h0 : ℓ₀₁ = ℓ₀₂ := hinj.rootInj ℓ₀₁ ℓ₀₂ hr1 hr2 (hL1.symm.trans (heq.trans hL2))
    by_cases h1n : ℓ₁ = ℓ_new <;> by_cases h2n : ℓ₂ = ℓ_new
    · exact h1n.trans h2n.symm
    · have ⟨he1a, hhost⟩ := he1 h1n; have he2a := hne2 h2n
      have hℓ2_eq : ℓ₂ = ℓ_old := he2a.symm.trans (h0.symm.trans he1a)
      exact False.elim (hno_old_sub (hℓ2_eq ▸ h2n) hhost (hℓ2_eq ▸ h2))
    · have ⟨he2a, hhost⟩ := he2 h2n; have he1a := hne1 h1n
      have hℓ1_eq : ℓ₁ = ℓ_old := he1a.symm.trans (h0.trans he2a)
      exact False.elim (hno_old_sub (hℓ1_eq ▸ h1n) hhost (hℓ1_eq ▸ h1))
    · exact (hne1 h1n).symm.trans (h0.trans (hne2 h2n))
  · rcases hns with h1 | h2 | h3
    · obtain ⟨ℓ₀, hs, hL0, _, _⟩ := hrev_shr ℓ h1; rw [hL0]; exact hinj.nonStaticDisj ℓ₀ (Or.inl hs) e he
    · obtain ⟨ℓ₀, hm, hL0, _, _⟩ := hrev_mut ℓ h2; rw [hL0]; exact hinj.nonStaticDisj ℓ₀ (Or.inr (Or.inl hm)) e he
    · obtain ⟨_, hext, hL0⟩ := hrev_ext ℓ h3; rw [hL0]; exact hinj.nonStaticDisj ℓ (Or.inr (Or.inr hext)) e he

theorem osib_containsLoan_list_false {ℓ : LLBC.Loan} {fs : List SymVal}
    (hfr : (fs.attach.any fun ⟨f, _⟩ => f.containsLoan ℓ) = false) :
    ∀ f ∈ fs, f.containsLoan ℓ = false := by
  rw [List.any_eq_false] at hfr
  intro f hf; exact Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))

private theorem osib_findLoanShrInVal?_substLoan (ℓ_new ℓ_old : LLBC.Loan)
    (v : SymVal) (ℓ : LLBC.Loan) (hfr : v.containsLoan ℓ_new = false) (hne : ℓ ≠ ℓ_new) :
    findLoanShrInVal? (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old) =
      (findLoanShrInVal? ℓ v).map (SymValCtx.substLoan ℓ_new ℓ_old) := by
  induction v using SymVal.ind generalizing ℓ with
  | loanShr ℓ₀ snap ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
    have hne₀ : ℓ₀ ≠ ℓ_new := hfr.1.symm
    have hbeq : ((if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) == (if ℓ == ℓ_old then ℓ_new else ℓ)) = (ℓ₀ == ℓ) := by
      by_cases h1 : ℓ₀ = ℓ_old <;> by_cases h2 : ℓ = ℓ_old
      · subst h1 h2; simp
      · simp [h1, beq_false_of_ne h2, beq_false_of_ne (Ne.symm h2), beq_false_of_ne hne.symm]
      · simp [beq_false_of_ne h1, h2, beq_false_of_ne hne₀]
      · simp [beq_false_of_ne h1, beq_false_of_ne h2]
    simp only [SymVal.substLoan, findLoanShrInVal?, hbeq]
    split
    · rfl
    · rw [ih ℓ hfr.2 hne]
      cases findLoanShrInVal? ℓ snap <;> simp [SymValCtx.substLoan]
  | borrowMut ℓ₀ inner ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr
    simp only [SymVal.substLoan, findLoanShrInVal?, ih ℓ hfr.2 hne]
    cases findLoanShrInVal? ℓ inner <;> simp [SymValCtx.substLoan]
  | box inner ih =>
    simp only [SymVal.substLoan, findLoanShrInVal?, ih ℓ (by simpa [SymVal.containsLoan] using hfr) hne]
    cases findLoanShrInVal? ℓ inner <;> simp [SymValCtx.substLoan]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.containsLoan] at hfr; have hm := osib_containsLoan_list_false hfr; clear hfr
    have hlist : findLoanShrInList? (if ℓ == ℓ_old then ℓ_new else ℓ) (fs.map (SymVal.substLoan ℓ_new ℓ_old)) =
        (findLoanShrInList? ℓ fs).map fun (pre, C, post) =>
          (pre.map (SymVal.substLoan ℓ_new ℓ_old), C.substLoan ℓ_new ℓ_old, post.map (SymVal.substLoan ℓ_new ℓ_old)) := by
      induction fs with
      | nil => simp [findLoanShrInList?]
      | cons x xs ih_xs =>
        simp only [List.map_cons, findLoanShrInList?]
        rw [ih x (.head _) ℓ (hm x (.head _)) hne]
        cases hfx : findLoanShrInVal? ℓ x with
        | some C_x => simp only [Option.map_some, List.map_nil]
        | none =>
          simp only [Option.map_none]
          rw [ih_xs (fun f hf => ih f (.tail _ hf)) (fun g hg => hm g (.tail _ hg))]
          simp only [Option.map_map, Function.comp_def, List.map_cons]
    simp only [SymVal.substLoan, osib_map_attach_substLoan, findLoanShrInVal?, hlist]
    cases findLoanShrInList? ℓ fs <;> simp [SymValCtx.substLoan]
  | bool _ | int _ _ | char _ | fnDef _
  | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _
  | sym _ _ | symB _ _ | ignored _ =>
    simp [SymVal.substLoan, findLoanShrInVal?]

private theorem osib_count_shrLoansInVal_extract?_pos {C : SymValCtx} {v : SymVal} {ℓ : LLBC.Loan} {snap : SymVal}
    (h : C.extract? v = some (.loanShr ℓ snap)) : 1 ≤ (shrLoansInVal v).count ℓ := by
  rw [SymValCtx.extract?_eq_some_iff] at h; subst h
  rw [count_shrLoansInVal_plug]
  have h1 : (shrLoansInVal (.loanShr ℓ snap)).count ℓ = 1 + (shrLoansInVal snap).count ℓ := by
    simp [shrLoansInVal, collectInVal_loanShr]; omega
  omega

private theorem osib_sum_list_append_cons_ge {α : Type _} (f : α → Nat)
    (pre₁ pre₂ post₁ post₂ : List α) (m₁ m₂ : α)
    (heq : pre₁ ++ m₁ :: post₁ = pre₂ ++ m₂ :: post₂) (hlt : pre₁.length < pre₂.length) :
    f m₁ + f m₂ ≤ ((pre₂ ++ m₂ :: post₂).map f).sum := by
  have hget := congrArg (·[pre₁.length]?) heq
  simp only [List.getElem?_append_left hlt, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero] at hget
  obtain ⟨a, b, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hget.symm)
  simp only [List.append_assoc, List.cons_append, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

private theorem osib_extract?_list_unique {ℓ : LLBC.Loan} {fs : List SymVal}
    (hc : (shrLoansInVal (.tuple fs)).count ℓ ≤ 1)
    {pre₁ pre₂ post₁ post₂ : List SymVal} {mid₁ mid₂ snap₁ snap₂ : SymVal} {C₁ C₂ : SymValCtx}
    (heq : pre₁ ++ mid₁ :: post₁ = pre₂ ++ mid₂ :: post₂) (hfs : fs = pre₁ ++ mid₁ :: post₁)
    (h1 : C₁.extract? mid₁ = some (.loanShr ℓ snap₁)) (h2 : C₂.extract? mid₂ = some (.loanShr ℓ snap₂)) :
    mid₁ = mid₂ ∧ (shrLoansInVal mid₁).count ℓ ≤ 1 := by
  subst hfs
  have hsum : ((pre₁ ++ mid₁ :: post₁).map fun f => (shrLoansInVal f).count ℓ).sum ≤ 1 := by
    simpa [shrLoansInVal, collectInVal_tuple, count_flatMap_eq_sum, List.map_attach_eq_pmap, List.pmap_eq_map] using hc
  have hm1 := osib_count_shrLoansInVal_extract?_pos h1
  have hm2 := osib_count_shrLoansInVal_extract?_pos h2
  have hlen : pre₁.length = pre₂.length := by
    by_cases hlt : pre₁.length < pre₂.length
    · have := osib_sum_list_append_cons_ge (fun f => (shrLoansInVal f).count ℓ) pre₁ pre₂ post₁ post₂ mid₁ mid₂ heq hlt
      rw [← heq] at this; omega
    · by_cases hgt : pre₂.length < pre₁.length
      · have := osib_sum_list_append_cons_ge (fun f => (shrLoansInVal f).count ℓ) pre₂ pre₁ post₂ post₁ mid₂ mid₁ heq.symm hgt
        omega
      · omega
  obtain ⟨_, rfl, _⟩ := append_cons_inj_of_length_eq hlen heq
  refine ⟨rfl, ?_⟩
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum; omega

private theorem osib_extract?_loanShr_unique {ℓ : LLBC.Loan} :
    ∀ (C₁ C₂ : SymValCtx) (v snap₁ snap₂ : SymVal),
      (shrLoansInVal v).count ℓ ≤ 1 →
      C₁.extract? v = some (.loanShr ℓ snap₁) →
      C₂.extract? v = some (.loanShr ℓ snap₂) →
      snap₁ = snap₂
  | .hole, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    simp only [SymValCtx.extract?_hole, Option.some.injEq] at h1; subst h1
    cases C₂ with
    | hole => simp only [SymValCtx.extract?_hole, Option.some.injEq, SymVal.loanShr.injEq] at h2; exact h2.2
    | loanShr ℓ' C₂' =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      have hp := osib_count_shrLoansInVal_extract?_pos h2
      have hcnt : (shrLoansInVal (.loanShr ℓ snap₁)).count ℓ = 1 + (shrLoansInVal snap₁).count ℓ := by
        simp [shrLoansInVal, collectInVal_loanShr]; omega
      omega
    | _ => simp [SymValCtx.extract?] at h2
  | .box C₁', C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i inner
    cases C₂ with
    | box C₂' =>
      exact osib_extract?_loanShr_unique C₁' C₂' inner snap₁ snap₂
        (by simpa [shrLoansInVal, collectInVal_box] using hc) h1 h2
    | _ => simp [SymValCtx.extract?] at h2
  | .borrowMut ℓ' C₁', C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i ℓ₀ inner; split at h1 <;> try contradiction
    cases C₂ with
    | borrowMut ℓ'' C₂' =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      exact osib_extract?_loanShr_unique C₁' C₂' inner snap₁ snap₂
        (by simpa [shrLoansInVal, collectInVal_borrowMut] using hc) h1 h2
    | _ => simp [SymValCtx.extract?] at h2
  | .loanShr ℓ' C₁', C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i ℓ₀ snap; split at h1 <;> try contradiction
    rename_i hEq; simp only [beq_iff_eq] at hEq; subst hEq
    have hp := osib_count_shrLoansInVal_extract?_pos h1
    have hcnt : (shrLoansInVal (.loanShr ℓ' snap)).count ℓ =
        (if ℓ' = ℓ then 1 else 0) + (shrLoansInVal snap).count ℓ := by
      have hplug := count_shrLoansInVal_plug (.loanShr ℓ' .hole) snap ℓ
      have hctx : (shrLoansInCtx (.loanShr ℓ' .hole)).count ℓ = if ℓ' = ℓ then 1 else 0 := by
        change ([ℓ']).count ℓ = _
        simp only [List.count_cons, List.count_nil, beq_iff_eq]; split <;> omega
      rw [SymValCtx.plug, SymValCtx.plug_hole] at hplug; omega
    have hne : ℓ' ≠ ℓ := by
      intro h0; subst h0; simp only [↓reduceIte] at hcnt; omega
    cases C₂ with
    | hole => simp only [SymValCtx.extract?_hole, Option.some.injEq, SymVal.loanShr.injEq] at h2; exact absurd h2.1 hne
    | loanShr ℓ'' C₂' =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      exact osib_extract?_loanShr_unique C₁' C₂' snap snap₁ snap₂ (by omega) h1 h2
    | _ => simp [SymValCtx.extract?] at h2
  | .tuple pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i fs; simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1
    rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | tuple pre₂ C₂' post₂ =>
      simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2
      rcases h2 with ⟨mid₂, heq, h2'⟩
      obtain ⟨hm, hc'⟩ := osib_extract?_list_unique hc heq rfl h1' h2'
      subst hm; exact osib_extract?_loanShr_unique C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2
  | .variant tid vid d pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i tid₀ vid₀ d₀ fs; split at h1 <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1
    rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | variant tid₂ vid₂ d₂ pre₂ C₂' post₂ =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2
      rcases h2 with ⟨mid₂, heq, h2'⟩
      have hc_tup : (shrLoansInVal (.tuple (pre₁ ++ mid₁ :: post₁))).count ℓ ≤ 1 := by
        simpa [shrLoansInVal, collectInVal_variant, collectInVal_tuple] using hc
      obtain ⟨hm, hc'⟩ := osib_extract?_list_unique hc_tup heq rfl h1' h2'
      subst hm; exact osib_extract?_loanShr_unique C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2
  | .array et pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i et₀ fs; split at h1 <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1
    rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | array et₂ pre₂ C₂' post₂ =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2
      rcases h2 with ⟨mid₂, heq, h2'⟩
      have hc_tup : (shrLoansInVal (.tuple (pre₁ ++ mid₁ :: post₁))).count ℓ ≤ 1 := by
        simpa [shrLoansInVal, collectInVal_array, collectInVal_tuple] using hc
      obtain ⟨hm, hc'⟩ := osib_extract?_list_unique hc_tup heq rfl h1' h2'
      subst hm; exact osib_extract?_loanShr_unique C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2
  | .slice et pre₁ C₁' post₁, C₂, v, snap₁, snap₂, hc, h1, h2 => by
    cases v <;> simp only [SymValCtx.extract?] at h1 <;> try contradiction
    rename_i et₀ fs; split at h1 <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h1
    rcases h1 with ⟨mid₁, rfl, h1'⟩
    cases C₂ with
    | slice et₂ pre₂ C₂' post₂ =>
      simp only [SymValCtx.extract?] at h2; split at h2 <;> try contradiction
      simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h2
      rcases h2 with ⟨mid₂, heq, h2'⟩
      have hc_tup : (shrLoansInVal (.tuple (pre₁ ++ mid₁ :: post₁))).count ℓ ≤ 1 := by
        simpa [shrLoansInVal, collectInVal_slice, collectInVal_tuple] using hc
      obtain ⟨hm, hc'⟩ := osib_extract?_list_unique hc_tup heq rfl h1' h2'
      subst hm; exact osib_extract?_loanShr_unique C₁' C₂' mid₁ snap₁ snap₂ hc' h1' h2'
    | _ => simp [SymValCtx.extract?] at h2

private theorem osib_readTarget_read?_fresh {Ω : SymState} {ℓ_new : LLBC.Loan} {t : SymReadTarget}
    {w : SymVal} (hfresh : Ω.LoanFresh ℓ_new) (ht : t.isHoleTarget = true) (hr : t.read? Ω = some w) :
    w.containsLoan ℓ_new = false := by
  cases t with
  | symHole h => exact osib_hole_read?_fresh hfresh hr
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v_root, hv, hex⟩
    rw [SymValCtx.extract?_eq_some_iff] at hex
    refine Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa,
      List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)))
    have hcp := osib_containsLoan_plug (C := C) hc; rw [← hex] at hcp
    cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;>
      simpa [AbsProjEntry.containsLoan, SymVal.containsLoan] using hcp
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

private theorem osib_readTarget_read?_substLoan_rev {Ω : SymState} {ℓ_new ℓ_old : LLBC.Loan}
    {t' : SymReadTarget} {w' : SymVal} (ht' : t'.isHoleTarget = true)
    (hr' : t'.read? (Ω.substLoan ℓ_new ℓ_old) = some w') :
    ∃ (t : SymReadTarget) (w : SymVal),
      t.isHoleTarget = true ∧ t.read? Ω = some w ∧ w' = w.substLoan ℓ_new ℓ_old := by
  cases t' with
  | symHole h' =>
    obtain ⟨h, w, hr, _, rfl⟩ := osib_hole_read?_substLoan_rev hr'
    exact ⟨SymReadTarget.symHole h, w, rfl, hr, rfl⟩
  | absHole aid idx C' =>
    simp only [SymReadTarget.read?, SymState.findAbs?_substLoan] at hr'
    cases hfa : Ω.findAbs? aid <;> simp only [hfa, Option.map_none, Option.map_some] at hr' <;> try contradiction
    rename_i A; simp only [RegionAbs.substLoan, List.getElem?_map] at hr'
    cases he : A.entries[idx]? <;> simp only [he, Option.map_none, Option.map_some] at hr' <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr'; rcases hr' with ⟨v', hv', hex'⟩
    have hv_eq : ∃ v, e.val? = some v ∧ v' = v.substLoan ℓ_new ℓ_old := by
      cases e with
      | borrowMut ℓ₀ v₀ =>
        simp only [AbsProjEntry.substLoan, AbsProjEntry.val?, Option.some.injEq] at hv'
        exact ⟨.borrowMut ℓ₀ v₀, rfl, by simpa [SymVal.substLoan] using hv'.symm⟩
      | loanShr ℓ₀ v₀ =>
        simp only [AbsProjEntry.substLoan, AbsProjEntry.val?, Option.some.injEq] at hv'
        exact ⟨.loanShr ℓ₀ v₀, rfl, by simpa [SymVal.substLoan] using hv'.symm⟩
      | _ => simp [AbsProjEntry.substLoan, AbsProjEntry.val?] at hv'
    rcases hv_eq with ⟨v, hv, rfl⟩
    obtain ⟨C, u, hex, _, rfl⟩ := osib_extract?_substLoan_rev ℓ_new ℓ_old C' v w' hex'
    exact ⟨SymReadTarget.absHole aid idx C, u, rfl, by simp [SymReadTarget.read?, hfa, he, hv, hex], rfl⟩
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht'

private theorem osib_extTreeMap_two_keys_sum {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) (cnt : β → Nat) {k₁ k₂ : α} {v₁ v₂ : β}
    (hne : k₁ ≠ k₂) (h1 : m[k₁]? = some v₁) (h2 : m[k₂]? = some v₂) :
    cnt v₁ + cnt v₂ ≤ (m.toList.map fun p => cnt p.2).sum := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem ((Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr h1)
  have hmem2 := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr h2
  rw [hsplit, List.mem_append, List.mem_cons] at hmem2
  rcases hmem2 with hp | heq | hq
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem hp
    rw [hsplit]; simp [List.map_append, List.sum_append]; omega
  · exact absurd (congrArg Prod.fst heq).symm hne
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem hq
    rw [hsplit]; simp [List.map_append, List.sum_append]; omega

private theorem osib_uniqueLoanShr_readTarget {Ω : SymState} {ℓ : LLBC.Loan}
    (huniq : Ω.UniqueLoanDefs) {t₁ t₂ : SymReadTarget} {snap₁ snap₂ : SymVal}
    (ht₁ : t₁.isHoleTarget = true) (ht₂ : t₂.isHoleTarget = true)
    (hr₁ : t₁.read? Ω = some (.loanShr ℓ snap₁)) (hr₂ : t₂.read? Ω = some (.loanShr ℓ snap₂)) :
    snap₁ = snap₂ := by
  have h1 := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp huniq ℓ
  rw [SymState.AtMostOneLoanDef, SymState.count_allLoanDefs_eq] at h1
  simp only [count_flatMap_eq_sum] at h1
  have habs_val : ∀ (e : AbsProjEntry) (v : SymVal), e.val? = some v →
      (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := by
    intro e v hv; cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv
    · simp [shrLoansInAbsEntry]
    · simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal_loanShr]
  have habs_idx : ∀ (es : List AbsProjEntry) (idx : Nat) (e : AbsProjEntry), es[idx]? = some e →
      (shrLoansInAbsEntry e).count ℓ ≤ (es.flatMap shrLoansInAbsEntry).count ℓ := by
    intro es idx e he; obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_getElem? he)
    rw [hsp, List.flatMap_append, List.flatMap_cons]; simp [List.count_append]; omega
  cases t₁ with
  | symHole sh₁ =>
    cases sh₁ with
    | localHole x₁ C₁ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr₁
      cases hx₁ : Ω.getLocal? x₁ <;> simp only [hx₁] at hr₁ <;> try contradiction
      rename_i s₁; cases s₁ <;> simp only at hr₁ <;> try contradiction
      rename_i v₁; have hp₁ := osib_count_shrLoansInVal_extract?_pos hr₁
      have hloc_le : (shrLoansInVal v₁).count ℓ ≤ (Ω.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum := by
        obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getLocal?_eq_some_iff_mem_toList x₁ _).mp hx₁)
        rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        have hcv : (LocalSlot.live v₁).shrLoans.count ℓ = (shrLoansInVal v₁).count ℓ := rfl
        dsimp only; rw [hcv]; omega
      cases t₂ with
      | symHole sh₂ =>
        cases sh₂ with
        | localHole x₂ C₂ =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₂
          cases hx₂ : Ω.getLocal? x₂ <;> simp only [hx₂] at hr₂ <;> try contradiction
          rename_i s₂; cases s₂ <;> simp only at hr₂ <;> try contradiction
          rename_i v₂; have hp₂ := osib_count_shrLoansInVal_extract?_pos hr₂
          by_cases hxx : x₁ = x₂
          · subst hxx; rw [hx₁] at hx₂; injection hx₂ with hs; injection hs with hv; subst hv
            exact osib_extract?_loanShr_unique C₁ C₂ v₁ snap₁ snap₂ (by omega) hr₁ hr₂
          · have h2 := osib_extTreeMap_two_keys_sum Ω.locals (fun s => s.shrLoans.count ℓ) hxx hx₁ hx₂
            have hcv₁ : (LocalSlot.live v₁).shrLoans.count ℓ = (shrLoansInVal v₁).count ℓ := rfl
            have hcv₂ : (LocalSlot.live v₂).shrLoans.count ℓ = (shrLoansInVal v₂).count ℓ := rfl
            rw [hcv₁, hcv₂] at h2; omega
        | anonHole u₂ C₂ =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₂
          cases hu₂ : Ω.getAnon? u₂ <;> simp only [hu₂] at hr₂ <;> try contradiction
          rename_i v₂; have hp₂ := osib_count_shrLoansInVal_extract?_pos hr₂
          obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getAnon?_eq_some_iff_mem_toList u₂ _).mp hu₂)
          rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1
          omega
      | absHole aid₂ idx₂ C₂ =>
        simp only [SymReadTarget.read?] at hr₂
        cases hfa : Ω.findAbs? aid₂ <;> simp only [hfa] at hr₂ <;> try contradiction
        rename_i A₂; cases he₂ : A₂.entries[idx₂]? <;> simp only [he₂] at hr₂ <;> try contradiction
        rename_i e₂; simp only [Option.bind_eq_some_iff] at hr₂; rcases hr₂ with ⟨v₂, hv₂, hr₂'⟩
        have hp₂ := Nat.le_trans (Nat.le_trans (osib_count_shrLoansInVal_extract?_pos hr₂') (habs_val e₂ v₂ hv₂))
          (habs_idx A₂.entries idx₂ e₂ he₂)
        obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa)
        rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1
        dsimp only [shrLoansInAbs] at h1; omega
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₂
    | anonHole u₁ C₁ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr₁
      cases hu₁ : Ω.getAnon? u₁ <;> simp only [hu₁] at hr₁ <;> try contradiction
      rename_i v₁; have hp₁ := osib_count_shrLoansInVal_extract?_pos hr₁
      have han_le : (shrLoansInVal v₁).count ℓ ≤ (Ω.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum := by
        obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getAnon?_eq_some_iff_mem_toList u₁ _).mp hu₁)
        rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; dsimp only; omega
      cases t₂ with
      | symHole sh₂ =>
        cases sh₂ with
        | localHole x₂ C₂ =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₂
          cases hx₂ : Ω.getLocal? x₂ <;> simp only [hx₂] at hr₂ <;> try contradiction
          rename_i s₂; cases s₂ <;> simp only at hr₂ <;> try contradiction
          rename_i v₂; have hp₂ := osib_count_shrLoansInVal_extract?_pos hr₂
          obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getLocal?_eq_some_iff_mem_toList x₂ _).mp hx₂)
          rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1
          have hcv₂ : (LocalSlot.live v₂).shrLoans.count ℓ = (shrLoansInVal v₂).count ℓ := rfl
          rw [hcv₂] at h1; omega
        | anonHole u₂ C₂ =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₂
          cases hu₂ : Ω.getAnon? u₂ <;> simp only [hu₂] at hr₂ <;> try contradiction
          rename_i v₂; have hp₂ := osib_count_shrLoansInVal_extract?_pos hr₂
          by_cases huu : u₁ = u₂
          · subst huu; rw [hu₁] at hu₂; cases hu₂
            exact osib_extract?_loanShr_unique C₁ C₂ v₁ snap₁ snap₂ (by omega) hr₁ hr₂
          · have h2 := osib_extTreeMap_two_keys_sum Ω.anons (fun v => (shrLoansInVal v).count ℓ) huu hu₁ hu₂
            omega
      | absHole aid₂ idx₂ C₂ =>
        simp only [SymReadTarget.read?] at hr₂
        cases hfa : Ω.findAbs? aid₂ <;> simp only [hfa] at hr₂ <;> try contradiction
        rename_i A₂; cases he₂ : A₂.entries[idx₂]? <;> simp only [he₂] at hr₂ <;> try contradiction
        rename_i e₂; simp only [Option.bind_eq_some_iff] at hr₂; rcases hr₂ with ⟨v₂, hv₂, hr₂'⟩
        have hp₂ := Nat.le_trans (Nat.le_trans (osib_count_shrLoansInVal_extract?_pos hr₂') (habs_val e₂ v₂ hv₂))
          (habs_idx A₂.entries idx₂ e₂ he₂)
        obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa)
        rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1
        dsimp only [shrLoansInAbs] at h1; omega
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₂
  | absHole aid₁ idx₁ C₁ =>
    simp only [SymReadTarget.read?] at hr₁
    cases hfa₁ : Ω.findAbs? aid₁ <;> simp only [hfa₁] at hr₁ <;> try contradiction
    rename_i A₁; cases he₁ : A₁.entries[idx₁]? <;> simp only [he₁] at hr₁ <;> try contradiction
    rename_i e₁; simp only [Option.bind_eq_some_iff] at hr₁; rcases hr₁ with ⟨v₁, hv₁, hr₁'⟩
    have he1_pos : 1 ≤ (shrLoansInAbsEntry e₁).count ℓ :=
      Nat.le_trans (osib_count_shrLoansInVal_extract?_pos hr₁') (habs_val e₁ v₁ hv₁)
    have hp₁ := Nat.le_trans he1_pos (habs_idx A₁.entries idx₁ e₁ he₁)
    have habs_le : (shrLoansInAbs A₁).count ℓ ≤ (Ω.abs.map fun A => (shrLoansInAbs A).count ℓ).sum := by
      obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa₁)
      rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
    rw [shrLoansInAbs] at habs_le
    cases t₂ with
    | symHole sh₂ =>
      cases sh₂ with
      | localHole x₂ C₂ =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr₂
        cases hx₂ : Ω.getLocal? x₂ <;> simp only [hx₂] at hr₂ <;> try contradiction
        rename_i s₂; cases s₂ <;> simp only at hr₂ <;> try contradiction
        rename_i v₂; have hp₂ := osib_count_shrLoansInVal_extract?_pos hr₂
        obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getLocal?_eq_some_iff_mem_toList x₂ _).mp hx₂)
        rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1
        have hcv₂ : (LocalSlot.live v₂).shrLoans.count ℓ = (shrLoansInVal v₂).count ℓ := rfl
        rw [hcv₂] at h1; omega
      | anonHole u₂ C₂ =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr₂
        cases hu₂ : Ω.getAnon? u₂ <;> simp only [hu₂] at hr₂ <;> try contradiction
        rename_i v₂; have hp₂ := osib_count_shrLoansInVal_extract?_pos hr₂
        obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getAnon?_eq_some_iff_mem_toList u₂ _).mp hu₂)
        rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1
        omega
    | absHole aid₂ idx₂ C₂ =>
      simp only [SymReadTarget.read?] at hr₂
      cases hfa₂ : Ω.findAbs? aid₂ <;> simp only [hfa₂] at hr₂ <;> try contradiction
      rename_i A₂; cases he₂ : A₂.entries[idx₂]? <;> simp only [he₂] at hr₂ <;> try contradiction
      rename_i e₂; simp only [Option.bind_eq_some_iff] at hr₂; rcases hr₂ with ⟨v₂, hv₂, hr₂'⟩
      have he2_pos : 1 ≤ (shrLoansInAbsEntry e₂).count ℓ :=
        Nat.le_trans (osib_count_shrLoansInVal_extract?_pos hr₂') (habs_val e₂ v₂ hv₂)
      have hp₂ := Nat.le_trans he2_pos (habs_idx A₂.entries idx₂ e₂ he₂)
      by_cases haid : aid₁ = aid₂
      · subst haid; rw [hfa₁] at hfa₂; injection hfa₂ with hA; subst hA
        have hc_abs : (A₁.entries.flatMap shrLoansInAbsEntry).count ℓ ≤ 1 := by omega
        by_cases hidx : idx₁ = idx₂
        · subst hidx; rw [he₁] at he₂; injection he₂ with heq; subst heq
          rw [hv₁] at hv₂; injection hv₂ with hv; subst hv
          exact osib_extract?_loanShr_unique C₁ C₂ v₁ snap₁ snap₂
            (Nat.le_trans (Nat.le_trans (habs_val e₁ v₁ hv₁) (habs_idx A₁.entries idx₁ e₁ he₁)) hc_abs) hr₁' hr₂'
        · have aux : ∀ (es : List AbsProjEntry) (i j : Nat) (x y : AbsProjEntry), i < j →
              es[i]? = some x → es[j]? = some y → (shrLoansInAbsEntry x).count ℓ + (shrLoansInAbsEntry y).count ℓ ≤ (es.flatMap shrLoansInAbsEntry).count ℓ := by
            intro es i j x y hlt hxi hxj
            induction es generalizing i j with
            | nil => simp at hxi
            | cons e es ih =>
              cases i with
              | zero =>
                cases j with
                | zero => omega
                | succ j' =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hxi; subst hxi
                  simp only [List.getElem?_cons_succ] at hxj
                  have := habs_idx es j' y hxj
                  simp only [List.flatMap_cons, List.count_append]; omega
              | succ i' =>
                cases j with
                | zero => omega
                | succ j' =>
                  have := ih i' j' (by omega) hxi hxj
                  simp only [List.flatMap_cons, List.count_append]; omega
          by_cases hlt : idx₁ < idx₂
          · have := aux A₁.entries idx₁ idx₂ e₁ e₂ hlt he₁ he₂; omega
          · have hgt : idx₂ < idx₁ := by omega
            have := aux A₁.entries idx₂ idx₁ e₂ e₁ hgt he₂ he₁; omega
      · obtain ⟨a, b, hsp⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa₁)
        have hmem₂ := List.mem_of_find?_eq_some hfa₂
        have hid₁ : (A₁.id == aid₁) = true := (List.find?_eq_some_iff_append.mp hfa₁).1
        have hid₂ : (A₂.id == aid₂) = true := (List.find?_eq_some_iff_append.mp hfa₂).1
        have hneA : A₁ ≠ A₂ := fun heq => by subst heq; simp only [beq_iff_eq] at hid₁ hid₂; exact haid (hid₁.symm.trans hid₂)
        rw [hsp, List.mem_append, List.mem_cons] at hmem₂
        simp only [shrLoansInAbs] at h1 habs_le
        rcases hmem₂ with hp | heq | hq
        · obtain ⟨c, d, rfl⟩ := List.append_of_mem hp
          rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1; omega
        · exact absurd heq.symm hneA
        · obtain ⟨c, d, rfl⟩ := List.append_of_mem hq
          rw [hsp] at h1; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1; omega
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₂
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₁

private theorem osib_findLoanShr?_substLoan {Ω : SymState} {ℓ_new ℓ_old ℓ : LLBC.Loan}
    {t : SymReadTarget} {snap : SymVal}
    (huniq : Ω.UniqueLoanDefs) (hfresh : Ω.LoanFresh ℓ_new) (hne : ℓ ≠ ℓ_new)
    (hfind : findLoanShr? Ω ℓ = some t) (ht : t.isHoleTarget = true)
    (hread : t.read? Ω = some (.loanShr ℓ snap)) :
    let ℓ' := if ℓ == ℓ_old then ℓ_new else ℓ
    ∃ t' : SymReadTarget,
      findLoanShr? (Ω.substLoan ℓ_new ℓ_old) ℓ' = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? (Ω.substLoan ℓ_new ℓ_old) = some (.loanShr ℓ' (snap.substLoan ℓ_new ℓ_old)) := by
  intro ℓ'
  have hfr_loc : ∀ x v, Ω.getLocal? x = some (.live v) → v.containsLoan ℓ_new = false := fun x v hx =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inl ⟨x, v, hx, hc⟩)
  have hfr_an : ∀ u v, Ω.getAnon? u = some v → v.containsLoan ℓ_new = false := fun u v hu =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
  let fl1 : LocalId × LocalSlot → Option SymReadTarget := fun (x, _) =>
    match Ω.getLocal? x with | some (.live v') => (findLoanShrInVal? ℓ v').map fun C => .symHole (.localHole x C) | _ => none
  let fl2 : LocalId × LocalSlot → Option SymReadTarget := fun (x, _) =>
    match (Ω.substLoan ℓ_new ℓ_old).getLocal? x with
    | some (.live v') => (findLoanShrInVal? ℓ' v').map fun C => .symHole (.localHole x C) | _ => none
  let fa1 : LLBC.Unnamed × SymVal → Option SymReadTarget := fun (u, _) =>
    match Ω.getAnon? u with | some v' => (findLoanShrInVal? ℓ v').map fun C => .symHole (.anonHole u C) | _ => none
  let fa2 : LLBC.Unnamed × SymVal → Option SymReadTarget := fun (u, _) =>
    match (Ω.substLoan ℓ_new ℓ_old).getAnon? u with
    | some v' => (findLoanShrInVal? ℓ' v').map fun C => .symHole (.anonHole u C) | _ => none
  have hfl_step : ∀ x s, fl2 (x, s.substLoan ℓ_new ℓ_old) = (fl1 (x, s)).map (osib_readTargetSubstLoan ℓ_new ℓ_old) := by
    intro x _; dsimp only [fl1, fl2, ℓ']; simp only [SymState.substLoan_getLocal?]
    cases hx : Ω.getLocal? x with
    | none => rfl
    | some s' => cases s' with | dead _ => rfl | live v =>
      simp only [Option.map_some, LocalSlot.substLoan, osib_findLoanShrInVal?_substLoan ℓ_new ℓ_old v ℓ (hfr_loc x v hx) hne]
      cases findLoanShrInVal? ℓ v <;> simp [osib_readTargetSubstLoan, osib_holeSubstLoan]
  have hfa_step : ∀ u v, fa2 (u, v.substLoan ℓ_new ℓ_old) = (fa1 (u, v)).map (osib_readTargetSubstLoan ℓ_new ℓ_old) := by
    intro u _; dsimp only [fa1, fa2, ℓ']; simp only [SymState.substLoan_getAnon?]
    cases hu : Ω.getAnon? u with
    | none => rfl
    | some v' =>
      simp only [Option.map_some, osib_findLoanShrInVal?_substLoan ℓ_new ℓ_old v' ℓ (hfr_an u v' hu) hne]
      cases findLoanShrInVal? ℓ v' <;> simp [osib_readTargetSubstLoan, osib_holeSubstLoan]
  have hperm_loc := cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substLoan ℓ_new ℓ_old)
  have hperm_an := cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substLoan ℓ_new ℓ_old)
  have hloc_none : Ω.locals.toList.findSome? fl1 = none →
      (Ω.substLoan ℓ_new ℓ_old).locals.toList.findSome? fl2 = none := by
    intro hn; rw [List.findSome?_eq_none_iff] at hn ⊢; intro ⟨x, s'⟩ hm
    obtain ⟨⟨x₀, s₀⟩, hm₀, heq⟩ := List.mem_map.mp (hperm_loc.subset hm)
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rw [hfl_step x₀ s₀, hn _ hm₀]; rfl
  have han_none : Ω.anons.toList.findSome? fa1 = none →
      (Ω.substLoan ℓ_new ℓ_old).anons.toList.findSome? fa2 = none := by
    intro hn; rw [List.findSome?_eq_none_iff] at hn ⊢; intro ⟨u, v'⟩ hm
    obtain ⟨⟨u₀, v₀⟩, hm₀, heq⟩ := List.mem_map.mp (hperm_an.subset hm)
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rw [hfa_step u₀ v₀, hn _ hm₀]; rfl
  have hex_find : ∃ t', findLoanShr? (Ω.substLoan ℓ_new ℓ_old) ℓ' = some t' ∧ t'.isHoleTarget = true := by
    have hmem_fl : ∀ {a : LocalId × LocalSlot} {xs : List (LocalId × LocalSlot)} {f : LocalId × LocalSlot → Option SymReadTarget} {b : SymReadTarget},
        a ∈ xs → f a = some b → (xs.findSome? f).isSome = true := by
      intro a xs f b hm hf; cases h : xs.findSome? f with | some _ => rfl | none => rw [List.findSome?_eq_none_iff] at h; rw [h a hm] at hf; cases hf
    have hmem_fa : ∀ {a : LLBC.Unnamed × SymVal} {xs : List (LLBC.Unnamed × SymVal)} {f : LLBC.Unnamed × SymVal → Option SymReadTarget} {b : SymReadTarget},
        a ∈ xs → f a = some b → (xs.findSome? f).isSome = true := by
      intro a xs f b hm hf; cases h : xs.findSome? f with | some _ => rfl | none => rw [List.findSome?_eq_none_iff] at h; rw [h a hm] at hf; cases hf
    have hfindSome?_mem : ∀ {α β : Type} {xs : List α} {f : α → Option β} {b : β},
        xs.findSome? f = some b → ∃ a ∈ xs, f a = some b := by
      intro α β xs f b h; induction xs with
      | nil => simp at h
      | cons x xs ih =>
        simp only [List.findSome?_cons] at h
        cases fx : f x with
        | some y => simp [fx] at h; subst h; exact ⟨x, .head _, fx⟩
        | none => simp [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩
    cases hl1 : Ω.locals.toList.findSome? fl1 with
    | some t₁ =>
      obtain ⟨⟨x, s⟩, hm, hfx⟩ := hfindSome?_mem hl1
      have hm' : (x, s.substLoan ℓ_new ℓ_old) ∈ (Ω.substLoan ℓ_new ℓ_old).locals.toList :=
        hperm_loc.symm.subset (List.mem_map_of_mem hm)
      have hfx' : fl2 (x, s.substLoan ℓ_new ℓ_old) = some (osib_readTargetSubstLoan ℓ_new ℓ_old t₁) := by
        rw [hfl_step x s, hfx]; rfl
      obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp (hmem_fl hm' hfx')
      obtain ⟨⟨x', s'⟩, _, hfx''⟩ := hfindSome?_mem ht'
      dsimp only [fl2] at hfx''
      cases hx' : (Ω.substLoan ℓ_new ℓ_old).getLocal? x' <;> simp only [hx'] at hfx'' <;> try contradiction
      rename_i sl'; cases sl' <;> simp only [Option.map_eq_some_iff] at hfx'' <;> try contradiction
      rcases hfx'' with ⟨C', _, rfl⟩
      refine ⟨.symHole (.localHole x' C'), ?_, rfl⟩
      unfold findLoanShr?
      change (match (Ω.substLoan ℓ_new ℓ_old).locals.toList.findSome? fl2 with | some u => some u | none => _) = _
      rw [ht']
    | none =>
      cases ha1 : Ω.anons.toList.findSome? fa1 with
      | some t₂ =>
        obtain ⟨⟨u, v⟩, hm, hfx⟩ := hfindSome?_mem ha1
        have hm' : (u, v.substLoan ℓ_new ℓ_old) ∈ (Ω.substLoan ℓ_new ℓ_old).anons.toList :=
          hperm_an.symm.subset (List.mem_map_of_mem hm)
        have hfx' : fa2 (u, v.substLoan ℓ_new ℓ_old) = some (osib_readTargetSubstLoan ℓ_new ℓ_old t₂) := by
          rw [hfa_step u v, hfx]; rfl
        obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp (hmem_fa hm' hfx')
        obtain ⟨⟨u', v'⟩, _, hfx''⟩ := hfindSome?_mem ht'
        dsimp only [fa2] at hfx''
        cases hu' : (Ω.substLoan ℓ_new ℓ_old).getAnon? u' <;> simp only [hu'] at hfx'' <;> try contradiction
        simp only [Option.map_eq_some_iff] at hfx''; rcases hfx'' with ⟨C', _, rfl⟩
        refine ⟨.symHole (.anonHole u' C'), ?_, rfl⟩
        unfold findLoanShr?
        split
        · rename_i t₁ heq₁
          have h1 : (Ω.substLoan ℓ_new ℓ_old).locals.toList.findSome? fl2 = some t₁ := heq₁
          rw [hloc_none hl1] at h1; cases h1
        · split
          · rename_i t₂' heq₂
            have h_eq : (Ω.substLoan ℓ_new ℓ_old).anons.toList.findSome? fa2 = some t₂' := by
              rw [← heq₂]; congr 1; funext ⟨u, _⟩; dsimp only [fa2]; cases (Ω.substLoan ℓ_new ℓ_old).getAnon? u <;> rfl
            rw [ht'] at h_eq; exact h_eq.symm
          · rename_i heq₂
            have h_eq : (Ω.substLoan ℓ_new ℓ_old).anons.toList.findSome? fa2 = none := by
              rw [← heq₂]; congr 1; funext ⟨u, _⟩; dsimp only [fa2]; cases (Ω.substLoan ℓ_new ℓ_old).getAnon? u <;> rfl
            rw [ht'] at h_eq; cases h_eq
      | none =>
        unfold findLoanShr? at hfind
        split at hfind
        · rename_i t₁ heq₁
          have h1 : Ω.locals.toList.findSome? fl1 = some t₁ := heq₁
          rw [hl1] at h1; cases h1
        · split at hfind
          · rename_i t₂ heq₂
            have h_eq : Ω.anons.toList.findSome? fa1 = some t₂ := by
              rw [← heq₂]; congr 1; funext ⟨u, _⟩; dsimp only [fa1]; cases Ω.getAnon? u <;> rfl
            rw [ha1] at h_eq; cases h_eq
          · split at hfind
            · rename_i t₃ hab
              obtain ⟨A, hA, hfA⟩ := hfindSome?_mem hab
              cases hfa : Ω.findAbs? A.id <;> simp only [hfa] at hfA <;> try contradiction
              rename_i A'
              simp only [Option.map_eq_some_iff] at hfA
              rcases hfA with ⟨⟨idx₀, C₀⟩, hent, heq_t₃⟩
              clear heq_t₃
              have hA' : A' ∈ Ω.abs := List.mem_of_find?_eq_some hfa
              have hfr_es : ∀ e ∈ A'.entries, e.containsLoan ℓ_new = false := fun e he =>
                Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inr (Or.inr ⟨A', hA',
                  List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
              unfold findLoanShr?
              split
              · rename_i t₁ heq₁
                obtain ⟨⟨x, _⟩, _, hfx⟩ := hfindSome?_mem heq₁
                cases hx' : (Ω.substLoan ℓ_new ℓ_old).getLocal? x <;> simp only [hx'] at hfx <;> try contradiction
                rename_i sl'; cases sl' <;> simp only [Option.map_eq_some_iff] at hfx <;> try contradiction
                rcases hfx with ⟨C', _, rfl⟩; exact ⟨_, rfl, rfl⟩
              · split
                · rename_i t₂ heq₂
                  obtain ⟨⟨u, _⟩, _, hfx⟩ := hfindSome?_mem heq₂
                  cases hu' : (Ω.substLoan ℓ_new ℓ_old).getAnon? u <;> simp only [hu'] at hfx <;> try contradiction
                  simp only [Option.map_eq_some_iff] at hfx; rcases hfx with ⟨C', _, rfl⟩
                  exact ⟨_, rfl, rfl⟩
                · split
                  · rename_i t₃' heq₃
                    obtain ⟨B, _, hfb⟩ := hfindSome?_mem heq₃
                    cases hfbA : (Ω.substLoan ℓ_new ℓ_old).findAbs? B.id <;> simp only [hfbA] at hfb <;> try contradiction
                    simp only [Option.map_eq_some_iff] at hfb; rcases hfb with ⟨⟨idx', C'⟩, _, rfl⟩
                    exact ⟨_, rfl, rfl⟩
                  · rename_i heq₃
                    exfalso
                    have hnone_sub := List.findSome?_eq_none_iff.mp heq₃ (A.substLoan ℓ_new ℓ_old)
                      (by simp only [SymState.substLoan]; exact List.mem_map_of_mem hA)
                    have hid_eq : (A.substLoan ℓ_new ℓ_old).id = A.id := rfl
                    have hfa' : (Ω.substLoan ℓ_new ℓ_old).findAbs? (A.substLoan ℓ_new ℓ_old).id =
                        some (A'.substLoan ℓ_new ℓ_old) := by
                      rw [hid_eq, SymState.findAbs?_substLoan, hfa]; rfl
                    rw [hfa'] at hnone_sub
                    simp only [Option.map_eq_none_iff, RegionAbs.substLoan] at hnone_sub
                    generalize A'.entries = es at hent hfr_es hnone_sub
                    revert hent hnone_sub
                    generalize (0 : Nat) = k₀
                    intro hent hnone_sub
                    induction es generalizing k₀ idx₀ C₀ with
                    | nil =>
                      conv at hent => lhs; whnf
                      cases hent
                    | cons e es ih =>
                      have he_fr := hfr_es e (.head _)
                      have htl_fr : ∀ g ∈ es, g.containsLoan ℓ_new = false := fun g hg => hfr_es g (.tail _ hg)
                      rw [List.map_cons] at hnone_sub
                      cases e with
                      | loanMut _ _ | borrowShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
                        conv at hent => lhs; whnf
                        conv at hnone_sub => lhs; whnf
                        exact ih idx₀ C₀ htl_fr (k₀ + 1) hent hnone_sub
                      | borrowMut ℓ₀ v₀ =>
                        simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he_fr
                        conv at hent => lhs; whnf
                        conv at hnone_sub => lhs; whnf
                        dsimp only [AbsProjEntry.substLoan, AbsProjEntry.val?, Option.bind] at hent hnone_sub
                        have h_eq := osib_findLoanShrInVal?_substLoan ℓ_new ℓ_old (.borrowMut ℓ₀ v₀) ℓ
                          (by simp [SymVal.containsLoan, he_fr.1, he_fr.2]) hne
                        rw [SymVal.substLoan.eq_def] at h_eq
                        dsimp only [ℓ'] at h_eq hnone_sub
                        rw [h_eq] at hnone_sub
                        cases hfv : findLoanShrInVal? ℓ (.borrowMut ℓ₀ v₀) with
                        | none =>
                          simp only [hfv] at hent hnone_sub
                          exact ih idx₀ C₀ htl_fr (k₀ + 1) hent hnone_sub
                        | some C₁ => simp [hfv] at hnone_sub
                      | loanShr ℓ₀ snap₀ =>
                        simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he_fr
                        conv at hent => lhs; whnf
                        conv at hnone_sub => lhs; whnf
                        dsimp only [AbsProjEntry.substLoan, AbsProjEntry.val?, Option.bind] at hent hnone_sub
                        have h_eq := osib_findLoanShrInVal?_substLoan ℓ_new ℓ_old (.loanShr ℓ₀ snap₀) ℓ
                          (by simp [SymVal.containsLoan, he_fr.1, he_fr.2]) hne
                        rw [SymVal.substLoan.eq_def] at h_eq
                        dsimp only [ℓ'] at h_eq hnone_sub
                        rw [h_eq] at hnone_sub
                        cases hfv : findLoanShrInVal? ℓ (.loanShr ℓ₀ snap₀) with
                        | none =>
                          simp only [hfv] at hent hnone_sub
                          exact ih idx₀ C₀ htl_fr (k₀ + 1) hent hnone_sub
                        | some C₁ => simp [hfv] at hnone_sub
            · simp only [Option.map_eq_some_iff] at hfind; rcases hfind with ⟨_, _, rfl⟩
              simp [SymReadTarget.isHoleTarget] at ht
  obtain ⟨t', hfind', ht'⟩ := hex_find
  rcases findLoanShr?_sound hfind' with ⟨_, snap', hread'⟩ | ⟨_, hstat', heq'⟩
  · obtain ⟨t₀, w₀, ht₀, hr₀, hw₀⟩ := osib_readTarget_read?_substLoan_rev ht' hread'
    cases w₀ <;> simp only [SymVal.substLoan] at hw₀ <;> try contradiction
    rename_i ℓ₀ snap₀
    have hfr₀ := osib_readTarget_read?_fresh hfresh ht₀ hr₀
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr₀
    have hne₀ : ℓ₀ ≠ ℓ_new := hfr₀.1.symm
    have hℓ_eq : ℓ₀ = ℓ := by
      have hc := (SymVal.loanShr.inj hw₀).1
      dsimp only [ℓ'] at hc
      by_cases h1 : ℓ₀ = ℓ_old <;> by_cases h2 : ℓ = ℓ_old
      · exact h1.trans h2.symm
      · simp [h1, h2] at hc; exact absurd hc hne
      · simp [h1, h2] at hc; exact absurd hc.symm hne₀
      · simpa [h1, h2] using hc.symm
    subst hℓ_eq
    have hsn := osib_uniqueLoanShr_readTarget huniq ht ht₀ hread hr₀
    subst hsn; exact ⟨t', hfind', ht', by rw [← (SymVal.loanShr.inj hw₀).2]; exact hread'⟩
  · subst heq'; simp [SymReadTarget.isHoleTarget] at ht'

theorem osib_substLoan_eq_self (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ (v : SymVal), v.containsLoan ℓ_new = false → v.containsLoan ℓ_old = false →
      v.substLoan ℓ_new ℓ_old = v := by
  intro v; induction v using SymVal.ind with
  | loanMut ℓ _ | borrowShr ℓ _ | borrowRes ℓ _ =>
    intro _ h2; simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at h2
    simp [SymVal.substLoan, beq_false_of_ne h2.symm]
  | borrowMut ℓ _ ih | loanShr ℓ _ ih =>
    intro h1 h2
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h1 h2
    simp [SymVal.substLoan, beq_false_of_ne h2.1.symm, ih h1.2 h2.2]
  | box _ ih =>
    intro h1 h2; simp [SymVal.substLoan, ih (by simpa [SymVal.containsLoan] using h1) (by simpa [SymVal.containsLoan] using h2)]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h1 h2
    rw [SymVal.containsLoan] at h1 h2
    have hm1 := osib_containsLoan_list_false h1
    have hm2 := osib_containsLoan_list_false h2
    clear h1 h2
    simp only [SymVal.substLoan, osib_map_attach_substLoan]
    congr 1; induction fs with
    | nil => rfl
    | cons f gs ih_g =>
      simp only [List.map_cons, ih f (.head _) (hm1 f (.head _)) (hm2 f (.head _)),
        ih_g (fun g hg => ih g (.tail _ hg)) (fun g hg => hm1 g (.tail _ hg)) (fun g hg => hm2 g (.tail _ hg))]
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro _ _; simp [SymVal.substLoan]

private theorem osib_substLoan_containsBorrowRes (ℓ_new ℓ_old ℓ' : LLBC.Loan) :
    ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).containsBorrowRes ℓ' = true →
      ∃ ℓ₀, v.containsBorrowRes ℓ₀ = true ∧ ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
  intro v; induction v using SymVal.ind with
  | borrowRes ℓ₀ _ =>
    intro h
    have hc : ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
      simpa [SymVal.substLoan, SymVal.containsBorrowRes] using h.symm
    exact ⟨ℓ₀, by simp [SymVal.containsBorrowRes], hc⟩
  | box _ ih =>
    intro h; obtain ⟨ℓ₀, h0, he⟩ := ih (by simpa [SymVal.substLoan, SymVal.containsBorrowRes] using h)
    exact ⟨ℓ₀, by simpa [SymVal.containsBorrowRes] using h0, he⟩
  | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; obtain ⟨ℓ₀, h0, he⟩ := ih (by simpa [SymVal.substLoan, SymVal.containsBorrowRes] using h)
    exact ⟨ℓ₀, by simpa [SymVal.containsBorrowRes] using h0, he⟩
  | tuple _ ih | variant _ _ _ _ ih | array _ _ ih | slice _ _ ih =>
    intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsBorrowRes,
      List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h
    rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩
    obtain ⟨ℓ₀, h0, he⟩ := ih f hf hc
    exact ⟨ℓ₀, by simp only [SymVal.containsBorrowRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h0⟩, he⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro h; simp [SymVal.substLoan, SymVal.containsBorrowRes] at h

theorem osib_containsBorrowRes_substLoan (ℓ_new ℓ_old ℓ₀ : LLBC.Loan) :
    ∀ v : SymVal, v.containsBorrowRes ℓ₀ = true →
      (v.substLoan ℓ_new ℓ_old).containsBorrowRes (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) = true := by
  intro v; induction v using SymVal.ind with
  | borrowRes ℓ₁ _ =>
    intro h; simp only [SymVal.containsBorrowRes, beq_iff_eq] at h; subst h
    simp [SymVal.substLoan, SymVal.containsBorrowRes]
  | box _ ih => intro h; simpa [SymVal.substLoan, SymVal.containsBorrowRes] using ih (by simpa [SymVal.containsBorrowRes] using h)
  | borrowMut _ _ ih | loanShr _ _ ih => intro h; simpa [SymVal.substLoan, SymVal.containsBorrowRes] using ih (by simpa [SymVal.containsBorrowRes] using h)
  | tuple _ ih | variant _ _ _ _ ih | array _ _ ih | slice _ _ ih =>
    intro h; simp only [SymVal.containsBorrowRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hc⟩
    simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsBorrowRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
    exact ⟨_, ⟨f, hf, rfl⟩, ih f hf hc⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro h; simp [SymVal.containsBorrowRes] at h

mutual
  theorem EvalSymVal_substLoan {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
      {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {Γ : SymValEnv ctx}
      (ℓ_new ℓ_old : LLBC.Loan) (huniq : Ω.UniqueLoanDefs) (hfresh : Ω.LoanFresh ℓ_new)
      (hstat : StaticGlobalSigValid Ω sglob) (hno_old_stat : Ω.getStaticLoan? ℓ_old = none) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ v τ a →
        v.containsLoanShr ℓ_new = false ∧ v.containsBorrowShrRes ℓ_new = false →
        EvalSymVal krate opaqueAdts ctx sglob (Ω.substLoan ℓ_new ℓ_old) Γ
          (v.substLoan ℓ_new ℓ_old) τ a
    | _, _, _, .bool b, _ => by simp only [SymVal.substLoan]; exact .bool b
    | _, _, _, .uint uty n u hu, _ => by simp only [SymVal.substLoan]; exact .uint uty n u hu
    | _, _, _, .sint ity n i hi, _ => by simp only [SymVal.substLoan]; exact .sint ity n i hi
    | _, _, _, .char c, _ => by simp only [SymVal.substLoan]; exact .char c
    | _, _, _, .fnDef hfp heq, _ => by simp only [SymVal.substLoan]; exact .fnDef hfp heq
    | _, _, _, .boxDerefPtr heqTy heq, _ => by simp only [SymVal.substLoan]; exact .boxDerefPtr heqTy heq
    | _, _, _, .sym hget heqTy heq, _ => by simp only [SymVal.substLoan]; exact .sym hget heqTy heq
    | _, _, _, .symB hget heqTy heq, _ => by simp only [SymVal.substLoan]; exact .symB hget heqTy heq
    | _, _, _, .symSliceAsArray hget heqTy heq, _ => by
      simp only [SymVal.substLoan]; exact .symSliceAsArray hget heqTy heq
    | _, _, _, .symBSliceAsArray hget heqTy heq, _ => by
      simp only [SymVal.substLoan]; exact .symBSliceAsArray hget heqTy heq
    | _, _, _, .box hinner, hfr => by
      simp only [SymVal.substLoan]
      exact .box (EvalSymVal_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hinner
        ⟨by simpa [SymVal.containsLoanShr] using hfr.1, by simpa [SymVal.containsBorrowShrRes] using hfr.2⟩)
    | _, _, _, .borrowMut hinner, hfr => by
      simp only [SymVal.substLoan]
      exact .borrowMut (EvalSymVal_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hinner
        ⟨by simpa [SymVal.containsLoanShr] using hfr.1, by simpa [SymVal.containsBorrowShrRes] using hfr.2⟩)
    | _, _, _, .borrowShrLocal (ℓ := ℓ) hfind ht hread hsnap, hfr => by
      have hne : ℓ ≠ ℓ_new := by
        have hb := hfr.2; simp only [SymVal.containsBorrowShrRes, beq_eq_false_iff_ne] at hb; exact hb.symm
      obtain ⟨t', hfind', ht', hread'⟩ := osib_findLoanShr?_substLoan huniq hfresh hne hfind ht hread
      have hfr_t := osib_readTarget_read?_fresh hfresh ht hread
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr_t
      simp only [SymVal.substLoan]
      exact .borrowShrLocal hfind' ht' hread'
        (EvalSymVal_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsnap
          ⟨Bool.eq_false_iff.mpr (fun h => by have hc := SymVal.containsLoan_of_containsLoanShr h; rw [hfr_t.2] at hc; cases hc),
           Bool.eq_false_iff.mpr (fun h => by have hc := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hfr_t.2] at hc; cases hc)⟩)
    | _, _, _, .borrowRes (ℓ := ℓ) hfind ht hread hsnap, hfr => by
      have hne : ℓ ≠ ℓ_new := by
        have hb := hfr.2; simp only [SymVal.containsBorrowShrRes, beq_eq_false_iff_ne] at hb; exact hb.symm
      obtain ⟨t', hfind', ht', hread'⟩ := osib_findLoanShr?_substLoan huniq hfresh hne hfind ht hread
      have hfr_t := osib_readTarget_read?_fresh hfresh ht hread
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr_t
      simp only [SymVal.substLoan]
      exact .borrowRes hfind' ht' hread'
        (EvalSymVal_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsnap
          ⟨Bool.eq_false_iff.mpr (fun h => by have hc := SymVal.containsLoan_of_containsLoanShr h; rw [hfr_t.2] at hc; cases hc),
           Bool.eq_false_iff.mpr (fun h => by have hc := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hfr_t.2] at hc; cases hc)⟩)
    | _, _, _, .borrowShrStatic (ℓ := ℓ) hsglob hloan heqTy heq, _ => by
      have ⟨hst_get, _⟩ := hstat _ _ hsglob
      rw [hloan] at hst_get
      have hne : ℓ ≠ ℓ_old := fun heq => by subst heq; rw [hno_old_stat] at hst_get; cases hst_get
      simp only [SymVal.substLoan, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact .borrowShrStatic hsglob hloan heqTy heq
    | _, _, _, .borrowShrDynStatic (ℓ := ℓ) hst hnotGlob hget heqTy heq, _ => by
      have hne : ℓ ≠ ℓ_old := fun heq0 => by subst heq0; rw [hno_old_stat] at hst; cases hst
      simp only [SymVal.substLoan, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact .borrowShrDynStatic (by simpa [SymState.substLoan_getStaticLoan?] using hst) hnotGlob hget heqTy heq
    | _, _, _, .loanShr hsnap, hfr => by
      have h1 := hfr.1; have h2 := hfr.2
      simp only [SymVal.containsLoanShr, Bool.or_eq_false_iff] at h1
      simp only [SymVal.containsBorrowShrRes] at h2
      simp only [SymVal.substLoan]
      exact .loanShr (EvalSymVal_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsnap ⟨h1.2, h2⟩)
    | _, _, _, .array heqTy hlen helems, hfr => by
      have h1 := hfr.1; have h2 := hfr.2
      rw [SymVal.containsLoanShr] at h1; rw [SymVal.containsBorrowShrRes] at h2
      have hm1 := osib_containsLoanShr_list_false h1
      have hm2 := osib_containsBorrowShrRes_list_false h2
      simp only [SymVal.substLoan, osib_map_attach_substLoan]
      exact .array heqTy (by simp [hlen])
        (EvalSymValList_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat helems fun e he => ⟨hm1 e he, hm2 e he⟩)
    | _, _, _, .slice heqTy helems, hfr => by
      have h1 := hfr.1; have h2 := hfr.2
      rw [SymVal.containsLoanShr] at h1; rw [SymVal.containsBorrowShrRes] at h2
      have hm1 := osib_containsLoanShr_list_false h1
      have hm2 := osib_containsBorrowShrRes_list_false h2
      simp only [SymVal.substLoan, osib_map_attach_substLoan]
      exact .slice heqTy
        (EvalSymValList_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat helems fun e he => ⟨hm1 e he, hm2 e he⟩)
    | _, _, _, .arrayAsSlice heqTy helems, hfr => by
      have h1 := hfr.1; have h2 := hfr.2
      rw [SymVal.containsLoanShr] at h1; rw [SymVal.containsBorrowShrRes] at h2
      have hm1 := osib_containsLoanShr_list_false h1
      have hm2 := osib_containsBorrowShrRes_list_false h2
      simp only [SymVal.substLoan, osib_map_attach_substLoan]
      exact .arrayAsSlice heqTy
        (EvalSymValList_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat helems fun e he => ⟨hm1 e he, hm2 e he⟩)
    | _, _, _, .sliceAsArray heqTy hlen helems, hfr => by
      have h1 := hfr.1; have h2 := hfr.2
      rw [SymVal.containsLoanShr] at h1; rw [SymVal.containsBorrowShrRes] at h2
      have hm1 := osib_containsLoanShr_list_false h1
      have hm2 := osib_containsBorrowShrRes_list_false h2
      simp only [SymVal.substLoan, osib_map_attach_substLoan]
      exact .sliceAsArray heqTy (by simp [hlen])
        (EvalSymValList_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat helems fun e he => ⟨hm1 e he, hm2 e he⟩)
    | _, _, _, .tuple htup heq ha, hfr => by
      have h1 := hfr.1; have h2 := hfr.2
      rw [SymVal.containsLoanShr] at h1; rw [SymVal.containsBorrowShrRes] at h2
      have hm1 := osib_containsLoanShr_list_false h1
      have hm2 := osib_containsBorrowShrRes_list_false h2
      simp only [SymVal.substLoan, osib_map_attach_substLoan]
      exact .tuple (EvalSymValTuple_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat htup
        fun v hv => ⟨hm1 v hv, hm2 v hv⟩) heq ha
    | _, _, _, .pattern hbase heq, hfr =>
      .pattern (EvalSymVal_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hbase hfr) heq
    | _, _, _, .structAdt hfields htup hpack, hfr => by
      have h1 := hfr.1; have h2 := hfr.2
      rw [SymVal.containsLoanShr] at h1; rw [SymVal.containsBorrowShrRes] at h2
      have hm1 := osib_containsLoanShr_list_false h1
      have hm2 := osib_containsBorrowShrRes_list_false h2
      simp only [SymVal.substLoan, osib_map_attach_substLoan]
      exact .structAdt hfields
        (EvalSymValTuple_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat htup
          fun v hv => ⟨hm1 v hv, hm2 v hv⟩) hpack
    | _, _, _, .enumAdt hfields htup hpack, hfr => by
      have h1 := hfr.1; have h2 := hfr.2
      rw [SymVal.containsLoanShr] at h1; rw [SymVal.containsBorrowShrRes] at h2
      have hm1 := osib_containsLoanShr_list_false h1
      have hm2 := osib_containsBorrowShrRes_list_false h2
      simp only [SymVal.substLoan, osib_map_attach_substLoan]
      exact .enumAdt hfields
        (EvalSymValTuple_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat htup
          fun v hv => ⟨hm1 v hv, hm2 v hv⟩) hpack

  theorem EvalSymValList_substLoan {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
      {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {Γ : SymValEnv ctx}
      (ℓ_new ℓ_old : LLBC.Loan) (huniq : Ω.UniqueLoanDefs) (hfresh : Ω.LoanFresh ℓ_new)
      (hstat : StaticGlobalSigValid Ω sglob) (hno_old_stat : Ω.getStaticLoan? ℓ_old = none) :
      ∀ {es : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
        EvalSymValList krate opaqueAdts ctx sglob Ω Γ es elemTy as' →
        (∀ e ∈ es, e.containsLoanShr ℓ_new = false ∧ e.containsBorrowShrRes ℓ_new = false) →
        EvalSymValList krate opaqueAdts ctx sglob (Ω.substLoan ℓ_new ℓ_old) Γ
          (es.map (SymVal.substLoan ℓ_new ℓ_old)) elemTy as'
    | _, _, _, .nil elemTy, _ => .nil elemTy
    | _, _, _, .cons hhd htl, hfr =>
      .cons (EvalSymVal_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hhd (hfr _ (.head _)))
        (EvalSymValList_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat htl
          fun g hg => hfr g (.tail _ hg))

  theorem EvalSymValTuple_substLoan {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
      {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {Γ : SymValEnv ctx}
      (ℓ_new ℓ_old : LLBC.Loan) (huniq : Ω.UniqueLoanDefs) (hfresh : Ω.LoanFresh ℓ_new)
      (hstat : StaticGlobalSigValid Ω sglob) (hno_old_stat : Ω.getStaticLoan? ℓ_old = none) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ vs τs tup →
        (∀ v ∈ vs, v.containsLoanShr ℓ_new = false ∧ v.containsBorrowShrRes ℓ_new = false) →
        EvalSymValTuple krate opaqueAdts ctx sglob (Ω.substLoan ℓ_new ℓ_old) Γ
          (vs.map (SymVal.substLoan ℓ_new ℓ_old)) τs tup
    | _, _, _, .nil, _ => .nil
    | _, _, _, .single ha, hfr =>
      .single (EvalSymVal_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat ha (hfr _ (.head _)))
    | _, _, _, .cons hhd htl, hfr =>
      .cons (EvalSymVal_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hhd (hfr _ (.head _)))
        (EvalSymValTuple_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat htl
          fun g hg => hfr g (.tail _ hg))
end

theorem osib_findLoanShr?_substLoan_withGhost {Ω : SymState}
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) {ℓ_new ℓ_old ℓ : LLBC.Loan}
    {t : SymReadTarget} {snap : SymVal}
    (huniq : Ω.UniqueLoanDefs) (hfresh : Ω.LoanFresh ℓ_new) (hne : ℓ ≠ ℓ_new)
    (hfind : findLoanShr? (Ω.withGhostStaticLoans ext) ℓ = some t) (ht : t.isHoleTarget = true)
    (hread : t.read? (Ω.withGhostStaticLoans ext) = some (.loanShr ℓ snap)) :
    let ℓ' := if ℓ == ℓ_old then ℓ_new else ℓ
    ∃ t' : SymReadTarget,
      findLoanShr? ((Ω.withGhostStaticLoans ext).substLoan ℓ_new ℓ_old) ℓ' = some t' ∧
      t'.isHoleTarget = true ∧
      t'.read? ((Ω.withGhostStaticLoans ext).substLoan ℓ_new ℓ_old) =
        some (.loanShr ℓ' (snap.substLoan ℓ_new ℓ_old)) := by
  have hfind₀ := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω ext ℓ ht).mp hfind
  have hread₀ : t.read? Ω = some (.loanShr ℓ snap) :=
    (SymState.withGhostStaticLoans_readTarget_read? Ω ext ht).symm.trans hread
  obtain ⟨t', hfind', ht', hread'⟩ := osib_findLoanShr?_substLoan huniq hfresh hne hfind₀ ht hread₀
  rw [SymState.withGhostStaticLoans_substLoan]
  refine ⟨t', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff (Ω.substLoan ℓ_new ℓ_old) ext _ ht').mpr hfind',
    ht', (SymState.withGhostStaticLoans_readTarget_read? (Ω.substLoan ℓ_new ℓ_old) ext ht').trans hread'⟩

/-- Rename `ℓ_old ↦ ℓ_new` in a ghost retired-shared-loan map `ext` (`[P1-3a]`). -/
def osibExtRenameLoan (ext : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (ℓ_new ℓ_old : LLBC.Loan) : Std.ExtTreeMap LLBC.Loan SymTy compare :=
  match ext[ℓ_old]? with
  | none => ext
  | some τ => (ext.erase ℓ_old).insert ℓ_new τ

theorem osibExtRenameLoan_getElem?_of_ne (ext : Std.ExtTreeMap LLBC.Loan SymTy compare)
    {ℓ_new ℓ_old ℓ : LLBC.Loan} (hne_new : ℓ ≠ ℓ_new) (hne_old : ℓ ≠ ℓ_old) :
    (osibExtRenameLoan ext ℓ_new ℓ_old)[ℓ]? = ext[ℓ]? := by
  unfold osibExtRenameLoan
  cases ext[ℓ_old]? with
  | none => rfl
  | some τ =>
    simp [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase,
      Ne.symm hne_new, Ne.symm hne_old]

theorem osibExtRenameLoan_getElem?_self_of_some (ext : Std.ExtTreeMap LLBC.Loan SymTy compare)
    {ℓ_new ℓ_old : LLBC.Loan} {τ : SymTy} (hold : ext[ℓ_old]? = some τ) :
    (osibExtRenameLoan ext ℓ_new ℓ_old)[ℓ_new]? = some τ := by
  simp [osibExtRenameLoan, hold]

/-- Rename `ℓ_old ↦ ℓ_new` in `Γ.stat` (`Γ.sym` unchanged, `[P1-3a]`). -/
def _root_.Aeneas.Sym.SymValEnv.renameStatLoan {Eff : _root_.ITree.Effect.{0}}
    {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (Γ : SymValEnv ctx) (ℓ_new ℓ_old : LLBC.Loan) : SymValEnv ctx :=
  { Γ with
    stat := fun ℓ =>
      if ℓ == ℓ_new then Γ.stat ℓ_old
      else if ℓ == ℓ_old then (fun _ => none)
      else Γ.stat ℓ }

@[simp] theorem SymValEnv.renameStatLoan_sym {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx) (ℓ_new ℓ_old : LLBC.Loan) :
    (Γ.renameStatLoan ℓ_new ℓ_old).sym = Γ.sym := rfl

theorem SymValEnv.StatTypeUniq.renameStatLoan {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Γ : SymValEnv ctx}
    (h : Γ.StatTypeUniq) (ℓ_new ℓ_old : LLBC.Loan) :
    (Γ.renameStatLoan ℓ_new ℓ_old).StatTypeUniq := by
  intro ℓ τ₁ τ₂ h₁ h₂
  dsimp only [SymValEnv.renameStatLoan] at h₁ h₂
  by_cases hn : ℓ == ℓ_new
  · simp only [hn, ↓reduceIte] at h₁ h₂; exact h ℓ_old τ₁ τ₂ h₁ h₂
  · simp only [hn, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
    by_cases ho : ℓ == ℓ_old
    · simp only [ho, ↓reduceIte] at h₁; exact absurd rfl h₁
    · simp only [ho, Bool.false_eq_true, ↓reduceIte] at h₁ h₂; exact h ℓ τ₁ τ₂ h₁ h₂

mutual
  theorem EvalSymVal_substLoan_withGhost_gen {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
      {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
      (ext ext' : Std.ExtTreeMap LLBC.Loan SymTy compare) {Γ Γ' : SymValEnv ctx}
      (ℓ_new ℓ_old : LLBC.Loan) (huniq : Ω.UniqueLoanDefs) (hfresh : Ω.LoanFresh ℓ_new)
      (hstat : StaticGlobalSigValid Ω sglob) (hno_old_stat : Ω.getStaticLoan? ℓ_old = none)
      (hsym : Γ'.sym = Γ.sym)
      (hdyn : ∀ ℓ ty_s a_s, ℓ ≠ ℓ_new →
        (Ω.withGhostStaticLoans ext).getStaticLoan? ℓ = some ty_s →
        (∀ gid entry, sglob gid = some entry → entry.loanId ≠ ℓ) →
        Γ.stat ℓ ty_s = some a_s →
        let ℓ' := if ℓ == ℓ_old then ℓ_new else ℓ
        ((Ω.substLoan ℓ_new ℓ_old).withGhostStaticLoans ext').getStaticLoan? ℓ' = some ty_s ∧
        (∀ gid entry, sglob gid = some entry → entry.loanId ≠ ℓ') ∧
        Γ'.stat ℓ' ty_s = some a_s) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans ext) Γ v τ a →
        v.containsLoanShr ℓ_new = false ∧ v.containsBorrowShrRes ℓ_new = false →
        EvalSymVal krate opaqueAdts ctx sglob ((Ω.substLoan ℓ_new ℓ_old).withGhostStaticLoans ext') Γ'
          (v.substLoan ℓ_new ℓ_old) τ a
    | _, _, _, .bool b, _ => by simp only [SymVal.substLoan]; exact .bool b
    | _, _, _, .uint uty n u hu, _ => by simp only [SymVal.substLoan]; exact .uint uty n u hu
    | _, _, _, .sint ity n i hi, _ => by simp only [SymVal.substLoan]; exact .sint ity n i hi
    | _, _, _, .char c, _ => by simp only [SymVal.substLoan]; exact .char c
    | _, _, _, .fnDef hfp heq, _ => by simp only [SymVal.substLoan]; exact .fnDef hfp heq
    | _, _, _, .boxDerefPtr heqTy heq, _ => by simp only [SymVal.substLoan]; exact .boxDerefPtr heqTy heq
    | _, _, _, .sym hget heqTy heq, _ => by
      simp only [SymVal.substLoan]
      exact .sym (by change Γ'.sym _ _ = _; rw [hsym]; exact hget) heqTy heq
    | _, _, _, .symB hget heqTy heq, _ => by
      simp only [SymVal.substLoan]
      exact .symB (by change Γ'.sym _ _ = _; rw [hsym]; exact hget) heqTy heq
    | _, _, _, .symSliceAsArray hget heqTy heq, _ => by
      simp only [SymVal.substLoan]
      exact .symSliceAsArray (by change Γ'.sym _ _ = _; rw [hsym]; exact hget) heqTy heq
    | _, _, _, .symBSliceAsArray hget heqTy heq, _ => by
      simp only [SymVal.substLoan]
      exact .symBSliceAsArray (by change Γ'.sym _ _ = _; rw [hsym]; exact hget) heqTy heq
    | _, _, _, .box hinner, hfr => by
      simp only [SymVal.substLoan]
      exact .box (EvalSymVal_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn hinner
        ⟨by simpa [SymVal.containsLoanShr] using hfr.1, by simpa [SymVal.containsBorrowShrRes] using hfr.2⟩)
    | _, _, _, .borrowMut hinner, hfr => by
      simp only [SymVal.substLoan]
      exact .borrowMut (EvalSymVal_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn hinner
        ⟨by simpa [SymVal.containsLoanShr] using hfr.1, by simpa [SymVal.containsBorrowShrRes] using hfr.2⟩)
    | _, _, _, .borrowShrLocal (ℓ := ℓ) (t_loan := t) (snap := snap) hfind ht hread hsnap, hfr => by
      have hne : ℓ ≠ ℓ_new := by
        have hb := hfr.2; simp only [SymVal.containsBorrowShrRes, beq_eq_false_iff_ne] at hb; exact hb.symm
      have hfind₀ := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω ext ℓ ht).mp hfind
      have hread₀ : t.read? Ω = some (.loanShr ℓ snap) :=
        (SymState.withGhostStaticLoans_readTarget_read? Ω ext ht).symm.trans hread
      obtain ⟨t', hfind', ht', hread'⟩ := osib_findLoanShr?_substLoan huniq hfresh hne hfind₀ ht hread₀
      have hfr_t := osib_readTarget_read?_fresh hfresh ht hread₀
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr_t
      simp only [SymVal.substLoan]
      exact .borrowShrLocal
        ((SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff (Ω.substLoan ℓ_new ℓ_old) ext' _ ht').mpr hfind')
        ht'
        ((SymState.withGhostStaticLoans_readTarget_read? (Ω.substLoan ℓ_new ℓ_old) ext' ht').trans hread')
        (EvalSymVal_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn hsnap
          ⟨Bool.eq_false_iff.mpr (fun h => by have hc := SymVal.containsLoan_of_containsLoanShr h; rw [hfr_t.2] at hc; cases hc),
           Bool.eq_false_iff.mpr (fun h => by have hc := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hfr_t.2] at hc; cases hc)⟩)
    | _, _, _, .borrowRes (ℓ := ℓ) (t_loan := t) (snap := snap) hfind ht hread hsnap, hfr => by
      have hne : ℓ ≠ ℓ_new := by
        have hb := hfr.2; simp only [SymVal.containsBorrowShrRes, beq_eq_false_iff_ne] at hb; exact hb.symm
      have hfind₀ := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω ext ℓ ht).mp hfind
      have hread₀ : t.read? Ω = some (.loanShr ℓ snap) :=
        (SymState.withGhostStaticLoans_readTarget_read? Ω ext ht).symm.trans hread
      obtain ⟨t', hfind', ht', hread'⟩ := osib_findLoanShr?_substLoan huniq hfresh hne hfind₀ ht hread₀
      have hfr_t := osib_readTarget_read?_fresh hfresh ht hread₀
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr_t
      simp only [SymVal.substLoan]
      exact .borrowRes
        ((SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff (Ω.substLoan ℓ_new ℓ_old) ext' _ ht').mpr hfind')
        ht'
        ((SymState.withGhostStaticLoans_readTarget_read? (Ω.substLoan ℓ_new ℓ_old) ext' ht').trans hread')
        (EvalSymVal_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn hsnap
          ⟨Bool.eq_false_iff.mpr (fun h => by have hc := SymVal.containsLoan_of_containsLoanShr h; rw [hfr_t.2] at hc; cases hc),
           Bool.eq_false_iff.mpr (fun h => by have hc := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hfr_t.2] at hc; cases hc)⟩)
    | _, _, _, .borrowShrStatic (ℓ := ℓ) hsglob hloan heqTy heq, _ => by
      have ⟨hst_get, _⟩ := hstat _ _ hsglob
      rw [hloan] at hst_get
      have hne : ℓ ≠ ℓ_old := fun heq => by subst heq; rw [hno_old_stat] at hst_get; cases hst_get
      simp only [SymVal.substLoan, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact .borrowShrStatic hsglob hloan heqTy heq
    | _, _, _, .borrowShrDynStatic (ℓ := ℓ) hst hnotGlob hget heqTy heq, hfr => by
      have hne_new : ℓ ≠ ℓ_new := by
        have hb := hfr.2; simp only [SymVal.containsBorrowShrRes, beq_eq_false_iff_ne] at hb; exact hb.symm
      obtain ⟨hst', hnotGlob', hget'⟩ := hdyn ℓ _ _ hne_new hst hnotGlob hget
      simp only [SymVal.substLoan]
      exact .borrowShrDynStatic hst' hnotGlob' hget' heqTy heq
    | _, _, _, .loanShr hsnap, hfr => by
      have h1 := hfr.1; have h2 := hfr.2
      simp only [SymVal.containsLoanShr, Bool.or_eq_false_iff] at h1
      simp only [SymVal.containsBorrowShrRes] at h2
      simp only [SymVal.substLoan]
      exact .loanShr (EvalSymVal_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn hsnap ⟨h1.2, h2⟩)
    | _, _, _, .array heqTy hlen helems, hfr => by
      have h1 := hfr.1; have h2 := hfr.2
      rw [SymVal.containsLoanShr] at h1; rw [SymVal.containsBorrowShrRes] at h2
      have hm1 := osib_containsLoanShr_list_false h1
      have hm2 := osib_containsBorrowShrRes_list_false h2
      simp only [SymVal.substLoan, osib_map_attach_substLoan]
      exact .array heqTy (by simp [hlen])
        (EvalSymValList_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn
          helems fun e he => ⟨hm1 e he, hm2 e he⟩)
    | _, _, _, .slice heqTy helems, hfr => by
      have h1 := hfr.1; have h2 := hfr.2
      rw [SymVal.containsLoanShr] at h1; rw [SymVal.containsBorrowShrRes] at h2
      have hm1 := osib_containsLoanShr_list_false h1
      have hm2 := osib_containsBorrowShrRes_list_false h2
      simp only [SymVal.substLoan, osib_map_attach_substLoan]
      exact .slice heqTy
        (EvalSymValList_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn
          helems fun e he => ⟨hm1 e he, hm2 e he⟩)
    | _, _, _, .arrayAsSlice heqTy helems, hfr => by
      have h1 := hfr.1; have h2 := hfr.2
      rw [SymVal.containsLoanShr] at h1; rw [SymVal.containsBorrowShrRes] at h2
      have hm1 := osib_containsLoanShr_list_false h1
      have hm2 := osib_containsBorrowShrRes_list_false h2
      simp only [SymVal.substLoan, osib_map_attach_substLoan]
      exact .arrayAsSlice heqTy
        (EvalSymValList_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn
          helems fun e he => ⟨hm1 e he, hm2 e he⟩)
    | _, _, _, .sliceAsArray heqTy hlen helems, hfr => by
      have h1 := hfr.1; have h2 := hfr.2
      rw [SymVal.containsLoanShr] at h1; rw [SymVal.containsBorrowShrRes] at h2
      have hm1 := osib_containsLoanShr_list_false h1
      have hm2 := osib_containsBorrowShrRes_list_false h2
      simp only [SymVal.substLoan, osib_map_attach_substLoan]
      exact .sliceAsArray heqTy (by simp [hlen])
        (EvalSymValList_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn
          helems fun e he => ⟨hm1 e he, hm2 e he⟩)
    | _, _, _, .tuple htup heq ha, hfr => by
      have h1 := hfr.1; have h2 := hfr.2
      rw [SymVal.containsLoanShr] at h1; rw [SymVal.containsBorrowShrRes] at h2
      have hm1 := osib_containsLoanShr_list_false h1
      have hm2 := osib_containsBorrowShrRes_list_false h2
      simp only [SymVal.substLoan, osib_map_attach_substLoan]
      exact .tuple (EvalSymValTuple_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn
        htup fun v hv => ⟨hm1 v hv, hm2 v hv⟩) heq ha
    | _, _, _, .pattern hbase heq, hfr =>
      .pattern (EvalSymVal_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn hbase hfr) heq
    | _, _, _, .structAdt hfields htup hpack, hfr => by
      have h1 := hfr.1; have h2 := hfr.2
      rw [SymVal.containsLoanShr] at h1; rw [SymVal.containsBorrowShrRes] at h2
      have hm1 := osib_containsLoanShr_list_false h1
      have hm2 := osib_containsBorrowShrRes_list_false h2
      simp only [SymVal.substLoan, osib_map_attach_substLoan]
      exact .structAdt hfields
        (EvalSymValTuple_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn
          htup fun v hv => ⟨hm1 v hv, hm2 v hv⟩) hpack
    | _, _, _, .enumAdt hfields htup hpack, hfr => by
      have h1 := hfr.1; have h2 := hfr.2
      rw [SymVal.containsLoanShr] at h1; rw [SymVal.containsBorrowShrRes] at h2
      have hm1 := osib_containsLoanShr_list_false h1
      have hm2 := osib_containsBorrowShrRes_list_false h2
      simp only [SymVal.substLoan, osib_map_attach_substLoan]
      exact .enumAdt hfields
        (EvalSymValTuple_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn
          htup fun v hv => ⟨hm1 v hv, hm2 v hv⟩) hpack

  theorem EvalSymValList_substLoan_withGhost_gen {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
      {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
      (ext ext' : Std.ExtTreeMap LLBC.Loan SymTy compare) {Γ Γ' : SymValEnv ctx}
      (ℓ_new ℓ_old : LLBC.Loan) (huniq : Ω.UniqueLoanDefs) (hfresh : Ω.LoanFresh ℓ_new)
      (hstat : StaticGlobalSigValid Ω sglob) (hno_old_stat : Ω.getStaticLoan? ℓ_old = none)
      (hsym : Γ'.sym = Γ.sym)
      (hdyn : ∀ ℓ ty_s a_s, ℓ ≠ ℓ_new →
        (Ω.withGhostStaticLoans ext).getStaticLoan? ℓ = some ty_s →
        (∀ gid entry, sglob gid = some entry → entry.loanId ≠ ℓ) →
        Γ.stat ℓ ty_s = some a_s →
        let ℓ' := if ℓ == ℓ_old then ℓ_new else ℓ
        ((Ω.substLoan ℓ_new ℓ_old).withGhostStaticLoans ext').getStaticLoan? ℓ' = some ty_s ∧
        (∀ gid entry, sglob gid = some entry → entry.loanId ≠ ℓ') ∧
        Γ'.stat ℓ' ty_s = some a_s) :
      ∀ {es : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
        EvalSymValList krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans ext) Γ es elemTy as' →
        (∀ e ∈ es, e.containsLoanShr ℓ_new = false ∧ e.containsBorrowShrRes ℓ_new = false) →
        EvalSymValList krate opaqueAdts ctx sglob ((Ω.substLoan ℓ_new ℓ_old).withGhostStaticLoans ext') Γ'
          (es.map (SymVal.substLoan ℓ_new ℓ_old)) elemTy as'
    | _, _, _, .nil elemTy, _ => .nil elemTy
    | _, _, _, .cons hhd htl, hfr =>
      .cons (EvalSymVal_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn hhd (hfr _ (.head _)))
        (EvalSymValList_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn htl
          fun g hg => hfr g (.tail _ hg))

  theorem EvalSymValTuple_substLoan_withGhost_gen {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
      {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
      (ext ext' : Std.ExtTreeMap LLBC.Loan SymTy compare) {Γ Γ' : SymValEnv ctx}
      (ℓ_new ℓ_old : LLBC.Loan) (huniq : Ω.UniqueLoanDefs) (hfresh : Ω.LoanFresh ℓ_new)
      (hstat : StaticGlobalSigValid Ω sglob) (hno_old_stat : Ω.getStaticLoan? ℓ_old = none)
      (hsym : Γ'.sym = Γ.sym)
      (hdyn : ∀ ℓ ty_s a_s, ℓ ≠ ℓ_new →
        (Ω.withGhostStaticLoans ext).getStaticLoan? ℓ = some ty_s →
        (∀ gid entry, sglob gid = some entry → entry.loanId ≠ ℓ) →
        Γ.stat ℓ ty_s = some a_s →
        let ℓ' := if ℓ == ℓ_old then ℓ_new else ℓ
        ((Ω.substLoan ℓ_new ℓ_old).withGhostStaticLoans ext').getStaticLoan? ℓ' = some ty_s ∧
        (∀ gid entry, sglob gid = some entry → entry.loanId ≠ ℓ') ∧
        Γ'.stat ℓ' ty_s = some a_s) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans ext) Γ vs τs tup →
        (∀ v ∈ vs, v.containsLoanShr ℓ_new = false ∧ v.containsBorrowShrRes ℓ_new = false) →
        EvalSymValTuple krate opaqueAdts ctx sglob ((Ω.substLoan ℓ_new ℓ_old).withGhostStaticLoans ext') Γ'
          (vs.map (SymVal.substLoan ℓ_new ℓ_old)) τs tup
    | _, _, _, .nil, _ => .nil
    | _, _, _, .single ha, hfr =>
      .single (EvalSymVal_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn ha (hfr _ (.head _)))
    | _, _, _, .cons hhd htl, hfr =>
      .cons (EvalSymVal_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn hhd (hfr _ (.head _)))
        (EvalSymValTuple_substLoan_withGhost_gen ext ext' ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hsym hdyn htl
          fun g hg => hfr g (.tail _ hg))
end

theorem EvalSymVal_substLoan_withGhost {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) {Γ : SymValEnv ctx}
    (ℓ_new ℓ_old : LLBC.Loan) (huniq : Ω.UniqueLoanDefs) (hfresh : Ω.LoanFresh ℓ_new)
    (hstat : StaticGlobalSigValid Ω sglob) (hno_old_stat : Ω.getStaticLoan? ℓ_old = none)
    (_hext_new : ext[ℓ_new]? = none) (hext_old : ext[ℓ_old]? = none)
    {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}
    (hev : EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans ext) Γ v τ a)
    (hfr : v.containsLoanShr ℓ_new = false ∧ v.containsBorrowShrRes ℓ_new = false) :
    EvalSymVal krate opaqueAdts ctx sglob ((Ω.withGhostStaticLoans ext).substLoan ℓ_new ℓ_old) Γ
      (v.substLoan ℓ_new ℓ_old) τ a := by
  refine EvalSymVal_substLoan_withGhost_gen ext ext ℓ_new ℓ_old huniq hfresh hstat hno_old_stat rfl ?_ hev hfr
  intro ℓ ty_s a_s _ hst hnotGlob hget
  have hno_g := SymState.withGhostStaticLoans_getStaticLoan?_none Ω ext hno_old_stat hext_old
  have hne : ℓ ≠ ℓ_old := fun heq => by subst heq; rw [hno_g] at hst; cases hst
  simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by simpa [← SymState.withGhostStaticLoans_substLoan, SymState.substLoan_getStaticLoan?] using hst, hnotGlob, hget⟩

theorem EvalSymVal_substLoan_withGhost_renameExt {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) {Γ : SymValEnv ctx}
    (ℓ_new ℓ_old : LLBC.Loan) (huniq : Ω.UniqueLoanDefs) (hfresh : Ω.LoanFresh ℓ_new)
    (hstat : StaticGlobalSigValid Ω sglob) (hno_old_stat : Ω.getStaticLoan? ℓ_old = none)
    {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}
    (hev : EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans ext) Γ v τ a)
    (hfr : v.containsLoanShr ℓ_new = false ∧ v.containsBorrowShrRes ℓ_new = false) :
    EvalSymVal krate opaqueAdts ctx sglob
      ((Ω.substLoan ℓ_new ℓ_old).withGhostStaticLoans (osibExtRenameLoan ext ℓ_new ℓ_old))
      (Γ.renameStatLoan ℓ_new ℓ_old)
      (v.substLoan ℓ_new ℓ_old) τ a := by
  refine EvalSymVal_substLoan_withGhost_gen ext (osibExtRenameLoan ext ℓ_new ℓ_old)
    (Γ := Γ) (Γ' := Γ.renameStatLoan ℓ_new ℓ_old)
    ℓ_new ℓ_old huniq hfresh hstat hno_old_stat rfl ?_ hev hfr
  intro ℓ ty_s a_s hne_new hst hnotGlob hget
  have hno_new_stat : Ω.getStaticLoan? ℓ_new = none := hfresh.getStaticLoan?_eq_none
  by_cases ho : ℓ = ℓ_old
  · subst ho
    simp only [beq_self_eq_true, ↓reduceIte]
    have hext_old : ext[ℓ]? = some ty_s := by
      cases hx : ext[ℓ]? with
      | none =>
        have hn := SymState.withGhostStaticLoans_getStaticLoan?_none Ω ext hno_old_stat hx
        rw [hn] at hst; cases hst
      | some τ₀ =>
        have hs := SymState.withGhostStaticLoans_getStaticLoan?_of_mem Ω ext hno_old_stat hx
        rw [hs] at hst; exact hst
    refine ⟨SymState.withGhostStaticLoans_getStaticLoan?_of_mem (Ω.substLoan ℓ_new ℓ) _
      (by simpa [SymState.substLoan_getStaticLoan?] using hno_new_stat)
      (osibExtRenameLoan_getElem?_self_of_some ext hext_old), ?_, ?_⟩
    · intro gid entry hsg heq
      have hst_g := (hstat gid entry hsg).1
      rw [heq, hno_new_stat] at hst_g; cases hst_g
    · dsimp only [SymValEnv.renameStatLoan]; simp [hget]
  · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, hnotGlob, ?_⟩
    · cases hΩ : Ω.getStaticLoan? ℓ with
      | some τ₀ =>
        have hs := SymState.withGhostStaticLoans_getStaticLoan?_preserved Ω ext hΩ
        rw [hs] at hst; injection hst with hEq; subst hEq
        exact SymState.withGhostStaticLoans_getStaticLoan?_preserved (Ω.substLoan ℓ_new ℓ_old) _
          (by simpa [SymState.substLoan_getStaticLoan?] using hΩ)
      | none =>
        have hext_ℓ : ext[ℓ]? = some ty_s := by
          cases hx : ext[ℓ]? with
          | none =>
            have hn := SymState.withGhostStaticLoans_getStaticLoan?_none Ω ext hΩ hx
            rw [hn] at hst; cases hst
          | some τ₀ =>
            have hs := SymState.withGhostStaticLoans_getStaticLoan?_of_mem Ω ext hΩ hx
            rw [hs] at hst; exact hst
        exact SymState.withGhostStaticLoans_getStaticLoan?_of_mem (Ω.substLoan ℓ_new ℓ_old) _
          (by simpa [SymState.substLoan_getStaticLoan?] using hΩ)
          (by rw [osibExtRenameLoan_getElem?_of_ne ext hne_new ho, hext_ℓ])
    · dsimp only [SymValEnv.renameStatLoan]; simp [beq_false_of_ne hne_new, beq_false_of_ne ho, hget]

private theorem osib_inner_substLoan_containsSymTy_rev (ℓ_new ℓ_old : LLBC.Loan) (σ : SymId) (τ₀ : SymTy) :
    ∀ s : SymBInnerSnap, SymBInnerContainsSymTy σ τ₀ (s.substLoan ℓ_new ℓ_old) →
      SymBInnerContainsSymTy σ τ₀ s
  | .none, h => by simp [SymBInnerSnap.substLoan_none, SymBInnerContainsSymTy] at h
  | .shr v_in F_in sub _ _ _, h => by
    rw [SymBInnerSnap.substLoan.eq_def, SymBInnerContainsSymTy] at h
    rw [SymBInnerContainsSymTy]
    rcases h with hv | hs
    · exact Or.inl ((osib_substLoan_containsSymTy_iff ℓ_new ℓ_old σ τ₀ v_in).mp hv)
    · exact Or.inr (osib_inner_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ sub hs)
  | .fields ss, h => by
    rw [SymBInnerSnap.substLoan.eq_def] at h; dsimp only at h
    have hmap := SymBInnerSnap.map_attach_substLoan ℓ_new ℓ_old ss
    rw [hmap, SymBInnerContainsSymTy] at h
    rw [SymBInnerContainsSymTy]
    rcases h with ⟨s', hs', hcs'⟩; rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩
    have _hsz : sizeOf s < sizeOf ss := list_mem_sizeOf_lt hs
    exact ⟨s, hs, osib_inner_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ s hcs'⟩
termination_by s => sizeOf s
decreasing_by all_goals simp_wf; all_goals omega

private theorem osib_containsLoanShr_false_of_hasLoans_false {ℓ : LLBC.Loan} :
    ∀ {v : SymVal}, v.hasLoans = false → v.containsLoanShr ℓ = false
  | .loanMut _ _, h | .loanShr _ _, h => by
    simp [SymVal.hasLoans] at h
  | .box inner, h | .borrowMut _ inner, h => by
    have h' : inner.hasLoans = false := by simpa [SymVal.hasLoans] using h
    simpa [SymVal.containsLoanShr] using osib_containsLoanShr_false_of_hasLoans_false h'
  | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
    rw [SymVal.hasLoans, List.any_eq_false] at h
    rw [SymVal.containsLoanShr, List.any_eq_false]
    rintro ⟨f, hf⟩ _; dsimp only; simp only [Bool.not_eq_true]
    have _hsz : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
    have hf_nl : f.hasLoans = false :=
      Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) (by simp [ht])
    exact osib_containsLoanShr_false_of_hasLoans_false hf_nl
  | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _
  | .bot _, _ | .borrowShr _ _, _ | .borrowRes _ _, _ | .borrowFake _, _
  | .sym _ _, _ | .symB _ _, _ | .ignored _, _ => by
    simp [SymVal.containsLoanShr]
termination_by v => sizeOf v
decreasing_by all_goals simp_wf; all_goals omega

private theorem osib_substLoan_containsSymB_rev (ℓ_new ℓ_old : LLBC.Loan) {Ω : SymState} {σ_b : SymId}
    (hΩ' : (Ω.substLoan ℓ_new ℓ_old).containsSymB σ_b) : Ω.containsSymB σ_b := by
  rcases hΩ' with ⟨x, v', hx, hs⟩ | ⟨u, v', hu, hs⟩ | ⟨A', hA', hc⟩
  · simp only [SymState.substLoan_getLocal?] at hx
    cases hx₀ : Ω.getLocal? x <;> simp only [hx₀] at hx <;> try contradiction
    rename_i s₀; cases s₀ with | dead _ => simp [LocalSlot.substLoan] at hx | live v₀ =>
      simp only [Option.map_some, LocalSlot.substLoan, Option.some.injEq, LocalSlot.live.injEq] at hx; subst hx
      exact Or.inl ⟨x, v₀, hx₀, by rwa [← osib_substLoan_containsSymB_iff ℓ_new ℓ_old σ_b v₀]⟩
  · simp only [SymState.substLoan_getAnon?] at hu
    cases hu₀ : Ω.getAnon? u <;> simp only [hu₀] at hu <;> try contradiction
    rename_i v₀; injection hu with hEq; subst hEq
    exact Or.inr (Or.inl ⟨u, v₀, hu₀, by rwa [← osib_substLoan_containsSymB_iff ℓ_new ℓ_old σ_b v₀]⟩)
  · simp only [SymState.substLoan] at hA'
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
    rw [RegionAbs.containsSymB, List.any_eq_true] at hc
    rcases hc with ⟨en', hen', hce'⟩
    simp only [RegionAbs.substLoan, List.mem_map] at hen'
    rcases hen' with ⟨en, hen, rfl⟩
    refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨en, hen, ?_⟩⟩)
    cases en with
    | borrowMut _ v₀ | loanShr _ v₀ =>
      simpa [AbsProjEntry.substLoan, AbsProjEntry.containsSymB,
        osib_substLoan_containsSymB_iff ℓ_new ℓ_old σ_b v₀] using hce'
    | loanMut _ _ | borrowShr _ _ =>
      simp [AbsProjEntry.substLoan, AbsProjEntry.containsSymB] at hce'
    | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
      simp [AbsProjEntry.substLoan, AbsProjEntry.containsSymB] at hce' ⊢; exact hce'

mutual
  private theorem osib_symBInnerCoherent_substLoan_gen {krate : Crate} {fd : FunDecl}
      {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
      {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
      (ext ext' : Std.ExtTreeMap LLBC.Loan SymTy compare) {vals vals' : SymValEnv ctx}
      (ℓ_new ℓ_old : LLBC.Loan)
      (heval_tr : ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans ext) vals v τ a →
        v.containsLoanShr ℓ_new = false ∧ v.containsBorrowShrRes ℓ_new = false →
        EvalSymVal krate opaqueAdts ctx sglob ((Ω.substLoan ℓ_new ℓ_old).withGhostStaticLoans ext') vals'
          (v.substLoan ℓ_new ℓ_old) τ a) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        SymBInnerCoherent opaqueAdts ctx sglob (Ω.withGhostStaticLoans ext) vals snap v_sym τ →
        snap.containsLoanShr ℓ_new = false → snap.containsBorrowShrRes ℓ_new = false →
        SymBInnerCoherent opaqueAdts ctx sglob ((Ω.substLoan ℓ_new ℓ_old).withGhostStaticLoans ext') vals'
          (snap.substLoan ℓ_new ℓ_old) (v_sym.substLoan ℓ_new ℓ_old) τ
    | .none, _, _, _, _, _ => by simp [SymBInnerSnap.substLoan_none, SymBInnerCoherent.eq_def]
    | .shr v_in F_in sub _ hnl _, _, τ, hcoh, hls, hbs => by
      rw [SymBInnerSnap.containsLoanShr.eq_def, Bool.or_eq_false_iff] at hls
      rw [SymBInnerSnap.containsBorrowShrRes.eq_def, Bool.or_eq_false_iff] at hbs
      rw [SymBInnerSnap.substLoan.eq_def, SymBInnerCoherent.eq_def]
      rw [SymBInnerCoherent.eq_def] at hcoh
      dsimp only at hcoh ⊢
      cases hs : ovsStripPatternsCore τ with
      | ref _ innerTy k =>
        rw [hs] at hcoh
        cases k with
        | Mut => trivial
        | Shared =>
          dsimp only at hcoh ⊢
          obtain ⟨⟨a_in, hev_in⟩, hsub⟩ := hcoh
          refine ⟨⟨a_in, heval_tr hev_in ⟨osib_containsLoanShr_false_of_hasLoans_false hnl, hbs.1⟩⟩,
            osib_symBInnerCoherent_substLoan_gen ext ext' ℓ_new ℓ_old heval_tr sub v_in innerTy hsub hls.2 hbs.2⟩
      | _ => trivial
    | .fields ss, v_sym, τ, hcoh, hls, hbs => by
      have hls_ss := SymBInnerSnap.containsLoanShr_fields_false hls
      have hbs_ss := SymBInnerSnap.containsBorrowShrRes_fields_false hbs
      rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
      have hmap := SymBInnerSnap.map_attach_substLoan ℓ_new ℓ_old ss
      rw [hmap, SymBInnerCoherent.eq_def]
      rw [SymBInnerCoherent.eq_def] at hcoh; dsimp only at hcoh ⊢
      cases v_sym with
      | tuple fs =>
        simp only [SymVal.substLoan, osib_map_attach_substLoan]
        cases hs : ovsStripPatternsCore τ with
        | tuple τs =>
          rw [hs] at hcoh; dsimp only at hcoh ⊢; simp only [List.length_map]
          cases hc : (ss.length == fs.length && fs.length == τs.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hc, ↓reduceIte] at hcoh ⊢
            exact osib_symBInnerCoherentList_substLoan_gen ext ext' ℓ_new ℓ_old heval_tr ss fs τs hcoh hls_ss hbs_ss
        | adt id rs ts cs trs =>
          rw [hs] at hcoh; dsimp only at hcoh ⊢
          cases hst : structFieldSymTys? krate id rs ts cs trs with
          | none => trivial
          | some fTys =>
            rw [hst] at hcoh; dsimp only at hcoh ⊢; simp only [List.length_map]
            cases hc : (ss.length == fs.length && fs.length == fTys.length)
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · simp only [hc, ↓reduceIte] at hcoh ⊢
              exact osib_symBInnerCoherentList_substLoan_gen ext ext' ℓ_new ℓ_old heval_tr ss fs fTys hcoh hls_ss hbs_ss
        | _ => trivial
      | variant tyId vid disc fs =>
        simp only [SymVal.substLoan, osib_map_attach_substLoan]
        cases hs : ovsStripPatternsCore τ with
        | adt tyId' rs ts cs trs =>
          rw [hs] at hcoh; dsimp only at hcoh ⊢
          by_cases hty : tyId == tyId'
          · simp only [hty, ↓reduceIte] at hcoh ⊢
            cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
            | none => trivial
            | some vTys =>
              rw [hen] at hcoh; dsimp only at hcoh ⊢; simp only [List.length_map]
              cases hc : (ss.length == fs.length && fs.length == vTys.length)
              · simp only [Bool.false_eq_true, ↓reduceIte]
              · simp only [hc, ↓reduceIte] at hcoh ⊢
                exact osib_symBInnerCoherentList_substLoan_gen ext ext' ℓ_new ℓ_old heval_tr ss fs vTys hcoh hls_ss hbs_ss
          · simp only [hty, Bool.false_eq_true, ↓reduceIte]
        | _ => trivial
      | array _ es =>
        simp only [SymVal.substLoan, osib_map_attach_substLoan]
        cases hs : ovsStripPatternsCore τ with
        | array elemTy' _ =>
          rw [hs] at hcoh; dsimp only at hcoh ⊢; simp only [List.length_map]
          cases hc : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hc, ↓reduceIte] at hcoh ⊢
            exact osib_symBInnerCoherentList_substLoan_gen ext ext' ℓ_new ℓ_old heval_tr ss es _ hcoh hls_ss hbs_ss
        | _ => trivial
      | slice _ es =>
        simp only [SymVal.substLoan, osib_map_attach_substLoan]
        cases hs : ovsStripPatternsCore τ with
        | slice elemTy' =>
          rw [hs] at hcoh; dsimp only at hcoh ⊢; simp only [List.length_map]
          cases hc : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hc, ↓reduceIte] at hcoh ⊢
            exact osib_symBInnerCoherentList_substLoan_gen ext ext' ℓ_new ℓ_old heval_tr ss es _ hcoh hls_ss hbs_ss
        | array elemTy' _ =>
          rw [hs] at hcoh; dsimp only at hcoh ⊢; simp only [List.length_map]
          cases hc : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hc, ↓reduceIte] at hcoh ⊢
            exact osib_symBInnerCoherentList_substLoan_gen ext ext' ℓ_new ℓ_old heval_tr ss es _ hcoh hls_ss hbs_ss
        | _ => trivial
      | box inner =>
        simp only [SymVal.substLoan]
        cases hs : ovsStripPatternsCore τ with
        | box innerTy =>
          rw [hs] at hcoh; dsimp only at hcoh ⊢
          cases h1 : ss with
          | nil => trivial
          | cons s ss' =>
            cases h2 : ss' with
            | nil =>
              have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
              rw [h1, h2] at hcoh; dsimp only [List.map] at hcoh ⊢
              exact osib_symBInnerCoherent_substLoan_gen ext ext' ℓ_new ℓ_old heval_tr s inner innerTy hcoh
                (hls_ss s (by subst h2 h1; exact .head _)) (hbs_ss s (by subst h2 h1; exact .head _))
            | cons _ _ => trivial
        | _ => trivial
      | borrowMut _ inner =>
        simp only [SymVal.substLoan]
        cases hs : ovsStripPatternsCore τ with
        | ref _ innerTy k =>
          rw [hs] at hcoh
          cases k with
          | Shared => trivial
          | Mut =>
            dsimp only at hcoh ⊢
            cases h1 : ss with
            | nil => trivial
            | cons s ss' =>
              cases h2 : ss' with
              | nil =>
                have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
                rw [h1, h2] at hcoh; dsimp only [List.map] at hcoh ⊢
                exact osib_symBInnerCoherent_substLoan_gen ext ext' ℓ_new ℓ_old heval_tr s inner innerTy hcoh
                  (hls_ss s (by subst h2 h1; exact .head _)) (hbs_ss s (by subst h2 h1; exact .head _))
              | cons _ _ => trivial
        | _ => trivial
      | _ => rw [SymVal.substLoan.eq_def]; cases ovsStripPatternsCore τ <;> exact True.intro
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem osib_symBInnerCoherentList_substLoan_gen {krate : Crate} {fd : FunDecl}
      {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
      {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
      (ext ext' : Std.ExtTreeMap LLBC.Loan SymTy compare) {vals vals' : SymValEnv ctx}
      (ℓ_new ℓ_old : LLBC.Loan)
      (heval_tr : ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglob (Ω.withGhostStaticLoans ext) vals v τ a →
        v.containsLoanShr ℓ_new = false ∧ v.containsBorrowShrRes ℓ_new = false →
        EvalSymVal krate opaqueAdts ctx sglob ((Ω.substLoan ℓ_new ℓ_old).withGhostStaticLoans ext') vals'
          (v.substLoan ℓ_new ℓ_old) τ a) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        SymBInnerCoherentList opaqueAdts ctx sglob (Ω.withGhostStaticLoans ext) vals ss fs τs →
        (∀ s ∈ ss, s.containsLoanShr ℓ_new = false) → (∀ s ∈ ss, s.containsBorrowShrRes ℓ_new = false) →
        SymBInnerCoherentList opaqueAdts ctx sglob ((Ω.substLoan ℓ_new ℓ_old).withGhostStaticLoans ext') vals'
          (ss.map (SymBInnerSnap.substLoan ℓ_new ℓ_old)) (fs.map (SymVal.substLoan ℓ_new ℓ_old)) τs
    | [], [], [], _, _, _ => by simp [SymBInnerCoherentList.eq_def]
    | s :: ss, f :: fs, t :: ts, hcoh, hls, hbs => by
      simp only [List.map_cons]
      rw [SymBInnerCoherentList.eq_def]; rw [SymBInnerCoherentList.eq_def] at hcoh
      exact ⟨osib_symBInnerCoherent_substLoan_gen ext ext' ℓ_new ℓ_old heval_tr s f t hcoh.1 (hls s (.head _)) (hbs s (.head _)),
        osib_symBInnerCoherentList_substLoan_gen ext ext' ℓ_new ℓ_old heval_tr ss fs ts hcoh.2
          (fun z hz => hls z (.tail _ hz)) (fun z hz => hbs z (.tail _ hz))⟩
    | [], _ :: _, _, _, _, _ | [], [], _ :: _, _, _, _
    | _ :: _, [], _, _, _, _ | _ :: _, _ :: _, [], _, _, _ => by
      simp only [List.map_nil, List.map_cons]; rw [SymBInnerCoherentList.eq_def]; trivial
  termination_by ss _ _ => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem SymEnvCoherence_substLoan_gen {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv ctx} {vals_symB vals_symB' : SymValEnv ctx}
    {extShrLoans extShrLoans' : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    (ℓ_new ℓ_old : LLBC.Loan) (huniq : Ω.UniqueLoanDefs) (hfresh : Ω.LoanFresh ℓ_new)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hno_old_stat : Ω.getStaticLoan? ℓ_old = none)
    (hfresh_symB : ∀ σ e, Ω.containsSymB σ → Γ_symB.get? σ = some e →
      (e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false) ∧
      (e.inner.containsLoanShr ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false))
    (hsym : vals_symB'.sym = vals_symB.sym)
    (heval_tr : ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB v τ a →
      v.containsLoanShr ℓ_new = false ∧ v.containsBorrowShrRes ℓ_new = false →
      EvalSymVal krate opaqueAdts ctx sglobSig ((Ω.substLoan ℓ_new ℓ_old).withGhostStaticLoans extShrLoans') vals_symB'
        (v.substLoan ℓ_new ℓ_old) τ a) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig
      (Ω.substLoan ℓ_new ℓ_old) Γ (Γ_symB.substLoan ℓ_new ℓ_old) S L' env_exec vals_symB' extShrLoans' where
  staticSigValid := fun gid entry hsg => by
    simp only [SymState.substLoan_getStaticLoan?]; exact coh.staticSigValid gid entry hsg
  staticLoansWf := by
    simp only [SymState.substLoan]; exact coh.staticLoansWf
  symCoherent := fun σ τ' hc => by
    apply coh.symCoherent σ τ'
    rcases hc with ⟨x, v', hx, hs⟩ | ⟨u, v', hu, hs⟩ | ⟨A', hA', ⟨ℓ', v', hbm', hs⟩ | ⟨ℓ', snap', hsn', hs⟩⟩
    · simp only [SymState.substLoan_getLocal?] at hx
      cases hx₀ : Ω.getLocal? x <;> simp only [hx₀] at hx <;> try contradiction
      rename_i s₀; cases s₀ with | dead _ => simp [LocalSlot.substLoan] at hx | live v₀ =>
        simp only [Option.map_some, LocalSlot.substLoan, Option.some.injEq, LocalSlot.live.injEq] at hx; subst hx
        exact Or.inl ⟨x, v₀, hx₀, (osib_substLoan_containsSymTy_iff ℓ_new ℓ_old σ τ' v₀).mp hs⟩
    · simp only [SymState.substLoan_getAnon?] at hu
      cases hu₀ : Ω.getAnon? u <;> simp only [hu₀] at hu <;> try contradiction
      rename_i v₀; injection hu with hEq; subst hEq
      exact Or.inr (Or.inl ⟨u, v₀, hu₀, (osib_substLoan_containsSymTy_iff ℓ_new ℓ_old σ τ' v₀).mp hs⟩)
    · simp only [SymState.substLoan] at hA'
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      simp only [RegionAbs.substLoan, List.mem_map] at hbm'
      obtain ⟨e, he, heq⟩ := hbm'
      cases e with
      | borrowMut ℓ₀ v₀ =>
        simp only [AbsProjEntry.substLoan, AbsProjEntry.borrowMut.injEq] at heq
        rcases heq with ⟨_, rfl⟩
        exact Or.inr (Or.inr ⟨A, hA, Or.inl ⟨ℓ₀, v₀, he, (osib_substLoan_containsSymTy_iff ℓ_new ℓ_old σ τ' v₀).mp hs⟩⟩)
      | _ => simp [AbsProjEntry.substLoan] at heq
    · simp only [SymState.substLoan] at hA'
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      simp only [RegionAbs.substLoan, List.mem_map] at hsn'
      obtain ⟨e, he, heq⟩ := hsn'
      cases e with
      | loanShr ℓ₀ snap₀ =>
        simp only [AbsProjEntry.substLoan, AbsProjEntry.loanShr.injEq] at heq
        rcases heq with ⟨_, rfl⟩
        exact Or.inr (Or.inr ⟨A, hA, Or.inr ⟨ℓ₀, snap₀, he, (osib_substLoan_containsSymTy_iff ℓ_new ℓ_old σ τ' snap₀).mp hs⟩⟩)
      | _ => simp [AbsProjEntry.substLoan] at heq
  symBCoherent := fun σ τ' hc => by
    have hin : SymStateContainsEnvSymBTy Ω σ τ' := by
      rcases hc with ⟨x, v', hx, hs⟩ | ⟨u, v', hu, hs⟩ | ⟨A', hA', ⟨ℓ', v', hbm', hs⟩ | ⟨ℓ', snap', hsn', hs⟩⟩
      · simp only [SymState.substLoan_getLocal?] at hx
        cases hx₀ : Ω.getLocal? x <;> simp only [hx₀] at hx <;> try contradiction
        rename_i s₀; cases s₀ with | dead _ => simp [LocalSlot.substLoan] at hx | live v₀ =>
          simp only [Option.map_some, LocalSlot.substLoan, Option.some.injEq, LocalSlot.live.injEq] at hx; subst hx
          exact Or.inl ⟨x, v₀, hx₀, (osib_substLoan_containsSymBTy_iff ℓ_new ℓ_old σ τ' v₀).mp hs⟩
      · simp only [SymState.substLoan_getAnon?] at hu
        cases hu₀ : Ω.getAnon? u <;> simp only [hu₀] at hu <;> try contradiction
        rename_i v₀; injection hu with hEq; subst hEq
        exact Or.inr (Or.inl ⟨u, v₀, hu₀, (osib_substLoan_containsSymBTy_iff ℓ_new ℓ_old σ τ' v₀).mp hs⟩)
      · simp only [SymState.substLoan] at hA'
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
        simp only [RegionAbs.substLoan, List.mem_map] at hbm'
        obtain ⟨e, he, heq⟩ := hbm'
        cases e with
        | borrowMut ℓ₀ v₀ =>
          simp only [AbsProjEntry.substLoan, AbsProjEntry.borrowMut.injEq] at heq
          rcases heq with ⟨_, rfl⟩
          exact Or.inr (Or.inr ⟨A, hA, Or.inl ⟨ℓ₀, v₀, he, (osib_substLoan_containsSymBTy_iff ℓ_new ℓ_old σ τ' v₀).mp hs⟩⟩)
        | _ => simp [AbsProjEntry.substLoan] at heq
      · simp only [SymState.substLoan] at hA'
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
        simp only [RegionAbs.substLoan, List.mem_map] at hsn'
        obtain ⟨e, he, heq⟩ := hsn'
        cases e with
        | loanShr ℓ₀ snap₀ =>
          simp only [AbsProjEntry.substLoan, AbsProjEntry.loanShr.injEq] at heq
          rcases heq with ⟨_, rfl⟩
          exact Or.inr (Or.inr ⟨A, hA, Or.inr ⟨ℓ₀, snap₀, he, (osib_substLoan_containsSymBTy_iff ℓ_new ℓ_old σ τ' snap₀).mp hs⟩⟩)
        | _ => simp [AbsProjEntry.substLoan] at heq
    have hΩ_sb : Ω.containsSymB σ := by
      rcases hin with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩ | ⟨A, hA, ⟨ℓ₀, v₀, he, hs⟩ | ⟨ℓ₀, snap₀, he, hs⟩⟩
      · exact Or.inl ⟨x, v, hx, osib_containsSymB_of_containsSymBTy hs⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, osib_containsSymB_of_containsSymBTy hs⟩)
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr
          ⟨.borrowMut ℓ₀ v₀, he, by simpa [AbsProjEntry.containsSymB] using osib_containsSymB_of_containsSymBTy hs⟩⟩)
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr
          ⟨.loanShr ℓ₀ snap₀, he, by simpa [AbsProjEntry.containsSymB] using osib_containsSymB_of_containsSymBTy hs⟩⟩)
    rcases coh.symBCoherent σ τ' hin with
      ⟨e, a_l1, heq, hget, heq_orig, hvis, heval⟩ |
      ⟨elemTy', len, e, a_sl, a_arr, heq, rfl, heq_orig, hget, hsl, harr, hlen, hca, heval⟩
    · have hsb_fr : e.valSym.containsLoanShr ℓ_new = false ∧
          e.valSym.containsBorrowShrRes ℓ_new = false := (hfresh_symB σ e hΩ_sb hget).1
      refine Or.inl ⟨e.substLoan ℓ_new ℓ_old, a_l1, heq, ?_, heq_orig, hvis, heval_tr heval hsb_fr⟩
      simp only [SymBValEnv.get?_substLoan, hget, Option.map_some]
    · have hsb_fr : e.valSym.containsLoanShr ℓ_new = false ∧
          e.valSym.containsBorrowShrRes ℓ_new = false := (hfresh_symB σ e hΩ_sb hget).1
      refine Or.inr ⟨elemTy', len, e.substLoan ℓ_new ℓ_old, a_sl, a_arr, heq, rfl, heq_orig, ?_,
        hsl, harr, hlen, hca, heval_tr heval hsb_fr⟩
      simp only [SymBValEnv.get?_substLoan, hget, Option.map_some]
  symBPlainSymCoherent := fun σ_b e' σ τ₀ hΩ' hget' hcs' => by
    have hΩ := osib_substLoan_containsSymB_rev ℓ_new ℓ_old hΩ'
    rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hget'
    rcases hget' with ⟨e, hget, rfl⟩
    have hres := coh.symBPlainSymCoherent σ_b e σ τ₀ hΩ hget (hcs'.imp
      (osib_substLoan_containsSymTy_iff ℓ_new ℓ_old σ τ₀ e.valSym).mp
      (osib_inner_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ e.inner))
    rcases hres with ⟨H, hr, a_hi, a_l1, hb, hv, hrel⟩ |
      ⟨elemTy', len, H, hr, a_hi, a_sl, a_arr, rfl, hb, hsl, harr, hlen, hca, hrel⟩
    · exact Or.inl ⟨H, hr, a_hi, a_l1, hb, by change vals_symB'.sym _ _ = _; rw [hsym]; exact hv, hrel⟩
    · exact Or.inr ⟨elemTy', len, H, hr, a_hi, a_sl, a_arr, rfl, hb,
        by change vals_symB'.sym _ _ = _; rw [hsym]; exact hsl,
        by change vals_symB'.sym _ _ = _; rw [hsym]; exact harr, hlen, hca, hrel⟩
  symBInnerCoherent := fun σ_b e' hΩ' hget' => by
    have hΩ := osib_substLoan_containsSymB_rev ℓ_new ℓ_old hΩ'
    rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hget'
    rcases hget' with ⟨e, hget, rfl⟩
    have hfr := (hfresh_symB σ_b e hΩ hget).2
    exact osib_symBInnerCoherent_substLoan_gen extShrLoans extShrLoans' ℓ_new ℓ_old heval_tr
      e.inner e.valSym e.origTy (coh.symBInnerCoherent σ_b e hΩ hget) hfr.1 hfr.2
  pinCoherent := fun ℓ_root' snap' H a_hi w u ⟨h', hr'⟩ hpin => by
    obtain ⟨h, v, hr, _, hw⟩ := osib_hole_read?_substLoan_rev hr'
    cases v <;> simp only [SymVal.substLoan] at hw <;> try contradiction
    rename_i ℓ₀ snap₀
    have hfr := osib_hole_read?_fresh hfresh hr
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
    have hne₀ : ℓ₀ ≠ ℓ_new := hfr.1.symm
    obtain ⟨hℓ_eq, hsn_eq⟩ := SymVal.loanShr.inj hw
    rw [hℓ_eq, osib_substLoan_loan_eq hL_new hL_ne hne₀] at hpin
    obtain ⟨τ_s, hres, a_l1, hrel, heval⟩ := coh.pinCoherent ℓ₀ snap₀ H a_hi w u ⟨h, hr⟩ hpin
    exact ⟨τ_s, hres, a_l1, hrel, by
      rw [hsn_eq]
      exact EvalSymVal_substLoan ℓ_new ℓ_old huniq hfresh coh.staticSigValid hno_old_stat heval
        ⟨Bool.eq_false_iff.mpr (fun h => by have hc := SymVal.containsLoan_of_containsLoanShr h; rw [hfr.2] at hc; cases hc),
         Bool.eq_false_iff.mpr (fun h => by have hc := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hfr.2] at hc; cases hc)⟩⟩
  sglobCoherent := fun gid entry hsg => by
    obtain ⟨eg, hsym, hlook, hloan, hL, hbr⟩ := coh.sglobCoherent gid entry hsg
    have hst := (coh.staticSigValid gid entry hsg).1
    rw [hloan] at hst
    have hne : eg.staticLoan ≠ ℓ_new := fun heq => by subst heq; exact hfresh (Or.inr (Or.inr (Or.inl (by simp [hst]))))
    exact ⟨eg, hsym, hlook, hloan, by rw [hL_ne eg.staticLoan hne, hL], hbr⟩
  shrLoanSnapEval := fun ℓ' ty_b τ hor heqTyB hcar => by
    have hex0 : ∃ ℓ₀, ℓ₀ ≠ ℓ_new ∧ ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) ∧
        ((∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ₀ ty_b v) ∨
         (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ₀ ty_b v) ∨
         (∃ A ∈ Ω.abs,
           (.borrowShr ℓ₀ ty_b ∈ A.entries) ∨
           (∃ ℓ_e v, .loanShr ℓ_e v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ₀ ty_b v) ∨
           (∃ ℓ_e v, .borrowMut ℓ_e v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ₀ ty_b v))) := by
      rcases hor with ⟨x, v', hx, hs⟩ | ⟨u, v', hu, hs⟩ | ⟨A', hA', hm'⟩
      · simp only [SymState.substLoan_getLocal?] at hx
        cases hx₀ : Ω.getLocal? x <;> simp only [hx₀] at hx <;> try contradiction
        rename_i s₀; cases s₀ with | dead _ => simp [LocalSlot.substLoan] at hx | live v₀ =>
          simp only [Option.map_some, LocalSlot.substLoan, Option.some.injEq, LocalSlot.live.injEq] at hx; subst hx
          obtain ⟨ℓ₀, hs₀, heq⟩ := osib_substLoan_containsBorrowShrTy ℓ_new ℓ_old ℓ' ty_b v₀ hs
          have hne₀ : ℓ₀ ≠ ℓ_new := fun h0 => by
            subst h0; exact hfresh (Or.inl ⟨x, v₀, hx₀,
              osib_containsBorrowShrTy_implies_containsLoan hs₀⟩)
          exact ⟨ℓ₀, hne₀, heq, Or.inl ⟨x, v₀, hx₀, hs₀⟩⟩
      · simp only [SymState.substLoan_getAnon?] at hu
        cases hu₀ : Ω.getAnon? u <;> simp only [hu₀] at hu <;> try contradiction
        rename_i v₀; injection hu with hEq; subst hEq
        obtain ⟨ℓ₀, hs₀, heq⟩ := osib_substLoan_containsBorrowShrTy ℓ_new ℓ_old ℓ' ty_b v₀ hs
        have hne₀ : ℓ₀ ≠ ℓ_new := fun h0 => by
          subst h0; exact hfresh (Or.inr (Or.inl ⟨u, v₀, hu₀,
            osib_containsBorrowShrTy_implies_containsLoan hs₀⟩))
        exact ⟨ℓ₀, hne₀, heq, Or.inr (Or.inl ⟨u, v₀, hu₀, hs₀⟩)⟩
      · simp only [SymState.substLoan] at hA'
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
        rcases hm' with hm' | ⟨ℓ_e, v', hm_ls, hs'⟩ | ⟨ℓ_e, v', hm_bm, hs'⟩
        · simp only [RegionAbs.substLoan, List.mem_map] at hm'
          obtain ⟨e, he, heq_e⟩ := hm'
          cases e with
          | borrowShr ℓ₀ ty₀ =>
            simp only [AbsProjEntry.substLoan] at heq_e
            injection heq_e with hℓ hty; subst hty
            have hne₀ : ℓ₀ ≠ ℓ_new := fun h0 => by
              subst h0
              exact hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA,
                List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
            exact ⟨ℓ₀, hne₀, hℓ.symm, Or.inr (Or.inr ⟨A, hA, Or.inl he⟩)⟩
          | loanMut _ _ | borrowMut _ _ | loanShr _ _
          | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
            simp [AbsProjEntry.substLoan] at heq_e
        · simp only [RegionAbs.substLoan, List.mem_map] at hm_ls
          obtain ⟨e, he, heq_e⟩ := hm_ls
          cases e with
          | loanShr ℓ_0 v₀ =>
            simp only [AbsProjEntry.substLoan] at heq_e
            injection heq_e with _ hv_eq; subst hv_eq
            obtain ⟨ℓ₀, hs₀, heq⟩ := osib_substLoan_containsBorrowShrTy ℓ_new ℓ_old ℓ' ty_b v₀ hs'
            have hne₀ : ℓ₀ ≠ ℓ_new := fun h0 => by
              subst h0
              exact hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA,
                List.any_eq_true.mpr ⟨_, he, by
                  simp [AbsProjEntry.containsLoan, osib_containsBorrowShrTy_implies_containsLoan hs₀]⟩⟩)))
            exact ⟨ℓ₀, hne₀, heq, Or.inr (Or.inr ⟨A, hA, Or.inr (Or.inl ⟨ℓ_0, v₀, he, hs₀⟩)⟩)⟩
          | loanMut _ _ | borrowMut _ _ | borrowShr _ _
          | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
            simp [AbsProjEntry.substLoan] at heq_e
        · simp only [RegionAbs.substLoan, List.mem_map] at hm_bm
          obtain ⟨e, he, heq_e⟩ := hm_bm
          cases e with
          | borrowMut ℓ_0 v₀ =>
            simp only [AbsProjEntry.substLoan] at heq_e
            injection heq_e with _ hv_eq; subst hv_eq
            obtain ⟨ℓ₀, hs₀, heq⟩ := osib_substLoan_containsBorrowShrTy ℓ_new ℓ_old ℓ' ty_b v₀ hs'
            have hne₀ : ℓ₀ ≠ ℓ_new := fun h0 => by
              subst h0
              exact hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA,
                List.any_eq_true.mpr ⟨_, he, by
                  simp [AbsProjEntry.containsLoan, osib_containsBorrowShrTy_implies_containsLoan hs₀]⟩⟩)))
            exact ⟨ℓ₀, hne₀, heq, Or.inr (Or.inr ⟨A, hA, Or.inr (Or.inr ⟨ℓ_0, v₀, he, hs₀⟩)⟩)⟩
          | loanMut _ _ | loanShr _ _ | borrowShr _ _
          | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
            simp [AbsProjEntry.substLoan] at heq_e
    obtain ⟨ℓ₀, hne₀, rfl, hor₀⟩ := hex0
    rcases coh.shrLoanSnapEval ℓ₀ ty_b τ hor₀ heqTyB hcar with
      ⟨t_loan, snap, hfind, ht, hread, a_snap, heval⟩ |
      ⟨gid, entry, hsg, hloan, heqTy, heqC⟩ |
      ⟨ty_s, a_st, hst, hnotGlob, hget, heqTy, heqC⟩
    · obtain ⟨t', hfind', ht', hread'⟩ := osib_findLoanShr?_substLoan huniq hfresh hne₀ hfind ht hread
      have hfr_t := osib_readTarget_read?_fresh hfresh ht hread
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr_t
      exact Or.inl ⟨t', snap.substLoan ℓ_new ℓ_old, hfind', ht', hread', a_snap,
        EvalSymVal_substLoan ℓ_new ℓ_old huniq hfresh coh.staticSigValid hno_old_stat heval
          ⟨Bool.eq_false_iff.mpr (fun h => by have hc := SymVal.containsLoan_of_containsLoanShr h; rw [hfr_t.2] at hc; cases hc),
           Bool.eq_false_iff.mpr (fun h => by have hc := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hfr_t.2] at hc; cases hc)⟩⟩
    · have hst := (coh.staticSigValid gid entry hsg).1
      rw [hloan] at hst
      have hne_old : ℓ₀ ≠ ℓ_old := fun heq => by subst heq; rw [hno_old_stat] at hst; cases hst
      simp only [beq_false_of_ne hne_old, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr (Or.inl ⟨gid, entry, hsg, hloan, heqTy, heqC⟩)
    · have hne_old : ℓ₀ ≠ ℓ_old := fun heq0 => by subst heq0; rw [hno_old_stat] at hst; cases hst
      simp only [beq_false_of_ne hne_old, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.substLoan_getStaticLoan?] using hst, hnotGlob, hget, heqTy, heqC⟩)
  resLoanSnapEval := fun ℓ' ty_b τ hor heqTyB hcar => by
    have hex0 : ∃ ℓ₀, ℓ₀ ≠ ℓ_new ∧ ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) ∧
        ((∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ₀ ty_b v) ∨
         (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ₀ ty_b v)) := by
      rcases hor with ⟨x, v', hx, hs⟩ | ⟨u, v', hu, hs⟩
      · simp only [SymState.substLoan_getLocal?] at hx
        cases hx₀ : Ω.getLocal? x <;> simp only [hx₀] at hx <;> try contradiction
        rename_i s₀; cases s₀ with | dead _ => simp [LocalSlot.substLoan] at hx | live v₀ =>
          simp only [Option.map_some, LocalSlot.substLoan, Option.some.injEq, LocalSlot.live.injEq] at hx; subst hx
          obtain ⟨ℓ₀, hs₀, heq⟩ := osib_substLoan_containsBorrowResTy ℓ_new ℓ_old ℓ' ty_b v₀ hs
          have hne₀ : ℓ₀ ≠ ℓ_new := fun h0 => by
            subst h0; exact hfresh (Or.inl ⟨x, v₀, hx₀,
              osib_containsBorrowResTy_implies_containsLoan hs₀⟩)
          exact ⟨ℓ₀, hne₀, heq, Or.inl ⟨x, v₀, hx₀, hs₀⟩⟩
      · simp only [SymState.substLoan_getAnon?] at hu
        cases hu₀ : Ω.getAnon? u <;> simp only [hu₀] at hu <;> try contradiction
        rename_i v₀; injection hu with hEq; subst hEq
        obtain ⟨ℓ₀, hs₀, heq⟩ := osib_substLoan_containsBorrowResTy ℓ_new ℓ_old ℓ' ty_b v₀ hs
        have hne₀ : ℓ₀ ≠ ℓ_new := fun h0 => by
          subst h0; exact hfresh (Or.inr (Or.inl ⟨u, v₀, hu₀,
            osib_containsBorrowResTy_implies_containsLoan hs₀⟩))
        exact ⟨ℓ₀, hne₀, heq, Or.inr ⟨u, v₀, hu₀, hs₀⟩⟩
    obtain ⟨ℓ₀, hne₀, rfl, hor₀⟩ := hex0
    obtain ⟨t_loan, snap, hfind, ht, hread, a_snap, heval⟩ := coh.resLoanSnapEval ℓ₀ ty_b τ hor₀ heqTyB hcar
    obtain ⟨t', hfind', ht', hread'⟩ := osib_findLoanShr?_substLoan huniq hfresh hne₀ hfind ht hread
    have hfr_t := osib_readTarget_read?_fresh hfresh ht hread
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr_t
    exact ⟨t', snap.substLoan ℓ_new ℓ_old, hfind', ht', hread', a_snap,
      EvalSymVal_substLoan ℓ_new ℓ_old huniq hfresh coh.staticSigValid hno_old_stat heval
        ⟨Bool.eq_false_iff.mpr (fun h => by have hc := SymVal.containsLoan_of_containsLoanShr h; rw [hfr_t.2] at hc; cases hc),
         Bool.eq_false_iff.mpr (fun h => by have hc := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hfr_t.2] at hc; cases hc)⟩⟩
where
  osib_containsSymB_of_containsSymBTy :
      ∀ {σ : SymId} {τ' : SymTy} {v : SymVal}, symValContainsSymBTy σ τ' v → v.containsSymB σ = true
    | _, _, _, .symB => by simp [SymVal.containsSymB]
    | _, _, _, .box h | _, _, _, .borrowMut h | _, _, _, .loanShr h => by
      simpa [SymVal.containsSymB] using osib_containsSymB_of_containsSymBTy h
    | _, _, _, .tuple hf h | _, _, _, .variant hf h | _, _, _, .array hf h | _, _, _, .slice hf h => by
      simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hf, osib_containsSymB_of_containsSymBTy h⟩
  osib_containsBorrowShrTy_implies_containsLoan :
      ∀ {ℓ : LLBC.Loan} {ty_b : SymTy} {v : SymVal}, symValContainsBorrowShrTy ℓ ty_b v → v.containsLoan ℓ = true
    | _, _, _, .borrowShr => by simp [SymVal.containsLoan]
    | _, _, _, .box h => by simpa [SymVal.containsLoan] using osib_containsBorrowShrTy_implies_containsLoan h
    | _, _, _, .borrowMut h => by simp [SymVal.containsLoan, osib_containsBorrowShrTy_implies_containsLoan h]
    | _, _, _, .loanShr h => by simp [SymVal.containsLoan, osib_containsBorrowShrTy_implies_containsLoan h]
    | _, _, _, .tuple hf h | _, _, _, .variant hf h | _, _, _, .array hf h | _, _, _, .slice hf h => by
      simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hf, osib_containsBorrowShrTy_implies_containsLoan h⟩
  osib_containsBorrowResTy_implies_containsLoan :
      ∀ {ℓ : LLBC.Loan} {ty_b : SymTy} {v : SymVal}, symValContainsBorrowResTy ℓ ty_b v → v.containsLoan ℓ = true
    | _, _, _, .borrowRes => by simp [SymVal.containsLoan]
    | _, _, _, .box h => by simpa [SymVal.containsLoan] using osib_containsBorrowResTy_implies_containsLoan h
    | _, _, _, .borrowMut h => by simp [SymVal.containsLoan, osib_containsBorrowResTy_implies_containsLoan h]
    | _, _, _, .loanShr h => by simp [SymVal.containsLoan, osib_containsBorrowResTy_implies_containsLoan h]
    | _, _, _, .tuple hf h | _, _, _, .variant hf h | _, _, _, .array hf h | _, _, _, .slice hf h => by
      simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hf, osib_containsBorrowResTy_implies_containsLoan h⟩

/-- `SymEnvCoherence` preservation across `Ω.substLoan ℓ_new ℓ_old`, `Γ_symB.substLoan ℓ_new ℓ_old`,
    and virtual-alias `L'` (when neither `ℓ_new` nor `ℓ_old` is in `extShrLoans`). -/
theorem SymEnvCoherence_substLoan {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv ctx} {vals_symB : SymValEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    (ℓ_new ℓ_old : LLBC.Loan) (huniq : Ω.UniqueLoanDefs) (hfresh : Ω.LoanFresh ℓ_new)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hno_old_stat : Ω.getStaticLoan? ℓ_old = none)
    (hfresh_symB : ∀ σ e, Ω.containsSymB σ → Γ_symB.get? σ = some e →
      (e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false) ∧
      (e.inner.containsLoanShr ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false))
    (hext_new : extShrLoans[ℓ_new]? = none := by simp)
    (hext_old : extShrLoans[ℓ_old]? = none := by simp) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig
      (Ω.substLoan ℓ_new ℓ_old) Γ (Γ_symB.substLoan ℓ_new ℓ_old) S L' env_exec vals_symB extShrLoans :=
  SymEnvCoherence_substLoan_gen coh ℓ_new ℓ_old huniq hfresh hL_new hL_ne hno_old_stat hfresh_symB rfl
    fun hev hfr => by
      rw [← SymState.withGhostStaticLoans_substLoan]
      exact EvalSymVal_substLoan_withGhost extShrLoans ℓ_new ℓ_old huniq hfresh coh.staticSigValid
        hno_old_stat hext_new hext_old hev hfr

/-- `SymEnvCoherence` preservation across `Ω.substLoan ℓ_new ℓ_old`, renaming `ℓ_old ↦ ℓ_new`
    in `(extShrLoans, vals_symB.stat)` so retired local shared loans in `extShrLoans` survive
    loan substitution (`[P1-3a]`). -/
theorem SymEnvCoherence_substLoan_renameExt {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv ctx} {vals_symB : SymValEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    (ℓ_new ℓ_old : LLBC.Loan) (huniq : Ω.UniqueLoanDefs) (hfresh : Ω.LoanFresh ℓ_new)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hno_old_stat : Ω.getStaticLoan? ℓ_old = none)
    (hfresh_symB : ∀ σ e, Ω.containsSymB σ → Γ_symB.get? σ = some e →
      (e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false) ∧
      (e.inner.containsLoanShr ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false)) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig
      (Ω.substLoan ℓ_new ℓ_old) Γ (Γ_symB.substLoan ℓ_new ℓ_old) S L' env_exec
      (vals_symB.renameStatLoan ℓ_new ℓ_old) (osibExtRenameLoan extShrLoans ℓ_new ℓ_old) :=
  SymEnvCoherence_substLoan_gen coh ℓ_new ℓ_old huniq hfresh hL_new hL_ne hno_old_stat hfresh_symB rfl
    fun hev hfr =>
      EvalSymVal_substLoan_withGhost_renameExt extShrLoans ℓ_new ℓ_old huniq hfresh coh.staticSigValid
        hno_old_stat hev hfr

theorem osib_boxDerefPtrPlacesInVal_substLoan (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ v : SymVal, boxDerefPtrPlacesInVal (v.substLoan ℓ_new ℓ_old) = boxDerefPtrPlacesInVal v := by
  intro v; induction v using SymVal.ind with
  | boxDerefPtr _ _ => simp [SymVal.substLoan]
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih => simpa [SymVal.substLoan, boxDerefPtrPlacesInVal] using ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.substLoan, osib_map_attach_substLoan, boxDerefPtrPlacesInVal]
    have hflat : ∀ gs : List SymVal,
        (gs.attach.flatMap fun x => boxDerefPtrPlacesInVal x.val) = gs.flatMap boxDerefPtrPlacesInVal := by
      intro gs; induction gs with
      | nil => rfl
      | cons g gs ihg => simp [List.attach_cons, List.flatMap_map, ihg]
    rw [hflat, hflat, List.flatMap_map]
    clear hflat
    induction fs with
    | nil => rfl
    | cons x xs ih_xs =>
      simp only [List.flatMap_cons, ih x (.head _), ih_xs (fun y hy => ih y (.tail _ hy))]
  | bool _ | int _ _ | char _ | fnDef _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp [SymVal.substLoan, boxDerefPtrPlacesInVal]

theorem osib_substLoan_hasBorrows (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).hasBorrows = v.hasBorrows := by
  intro v; induction v using SymVal.ind with
  | borrowMut _ _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ => simp [SymVal.substLoan, SymVal.hasBorrows]
  | loanShr _ _ ih | box _ ih => simpa [SymVal.substLoan, SymVal.hasBorrows] using ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.hasBorrows]
    have hany : ∀ gs : List SymVal, (gs.attach.any fun x => x.val.hasBorrows) = gs.any SymVal.hasBorrows := by
      intro gs; induction gs with | nil => rfl | cons g gs _ => simp [List.attach_cons]
    rw [hany, hany]
    induction fs with
    | nil => rfl
    | cons x xs ih_xs =>
      simp only [List.map_cons, List.any_cons, ih x (.head _), ih_xs (fun y hy => ih y (.tail _ hy))]
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [SymVal.substLoan, SymVal.hasBorrows]

private theorem osib_ctx_substLoan_comp (ℓ_new ℓ_old : LLBC.Loan) (C₁ C₂ : SymValCtx) :
    (C₁.comp C₂).substLoan ℓ_new ℓ_old = (C₁.substLoan ℓ_new ℓ_old).comp (C₂.substLoan ℓ_new ℓ_old) := by
  induction C₁ with
  | hole => rfl
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [SymValCtx.comp, SymValCtx.substLoan, ih]

private theorem osib_holeSubstLoan_comp (ℓ_new ℓ_old : LLBC.Loan) (h : SymHole) (C : SymValCtx) :
    osib_holeSubstLoan ℓ_new ℓ_old (h.comp C) = (osib_holeSubstLoan ℓ_new ℓ_old h).comp (C.substLoan ℓ_new ℓ_old) := by
  cases h <;> simp [osib_holeSubstLoan, SymHole.comp, osib_ctx_substLoan_comp]

private theorem osib_resolvePlace_substLoan {Ω : SymState} (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ {p : SymPlace} {h : SymHole}, ResolvePlace Ω p h →
      ResolvePlace (Ω.substLoan ℓ_new ℓ_old) p (osib_holeSubstLoan ℓ_new ℓ_old h)
  | _, _, .loc (v := v) hx =>
    .loc (v := v.substLoan ℓ_new ℓ_old) (by simp [SymState.substLoan_getLocal?, hx, LocalSlot.substLoan])
  | _, _, .fieldTuple (pre := pre) (post := post) (f := f) hp hread hfid => by
    have hr' := osib_hole_read?_substLoan Ω ℓ_new ℓ_old _ (.tuple (pre ++ f :: post)) hread
    simp only [SymVal.substLoan, osib_map_attach_substLoan, List.map_append, List.map_cons] at hr'
    rw [osib_holeSubstLoan_comp]
    exact .fieldTuple (osib_resolvePlace_substLoan ℓ_new ℓ_old hp) hr' (by simp [hfid])
  | _, _, .fieldVariant (tyId := tyId) (vid := vid) (disc := disc) (pre := pre) (post := post) (f := f) hp hread hfid => by
    have hr' := osib_hole_read?_substLoan Ω ℓ_new ℓ_old _ (.variant tyId vid disc (pre ++ f :: post)) hread
    simp only [SymVal.substLoan, osib_map_attach_substLoan, List.map_append, List.map_cons] at hr'
    rw [osib_holeSubstLoan_comp]
    exact .fieldVariant (osib_resolvePlace_substLoan ℓ_new ℓ_old hp) hr' (by simp [hfid])
  | _, _, .indexArray (elemTy := elemTy) (pre := pre) (post := post) (e := e) hp hread hidx => by
    have hr' := osib_hole_read?_substLoan Ω ℓ_new ℓ_old _ (.array elemTy (pre ++ e :: post)) hread
    simp only [SymVal.substLoan, osib_map_attach_substLoan, List.map_append, List.map_cons] at hr'
    rw [osib_holeSubstLoan_comp]
    exact .indexArray (osib_resolvePlace_substLoan ℓ_new ℓ_old hp) hr' (by simpa using hidx)
  | _, _, .indexSlice (elemTy := elemTy) (pre := pre) (post := post) (e := e) hp hread hidx => by
    have hr' := osib_hole_read?_substLoan Ω ℓ_new ℓ_old _ (.slice elemTy (pre ++ e :: post)) hread
    simp only [SymVal.substLoan, osib_map_attach_substLoan, List.map_append, List.map_cons] at hr'
    rw [osib_holeSubstLoan_comp]
    exact .indexSlice (osib_resolvePlace_substLoan ℓ_new ℓ_old hp) hr' (by simpa using hidx)
  | _, _, .derefMut (ℓ := ℓ) (inner := inner) hp hread => by
    have hr' := osib_hole_read?_substLoan Ω ℓ_new ℓ_old _ (.borrowMut ℓ inner) hread
    simp only [SymVal.substLoan] at hr'
    rw [osib_holeSubstLoan_comp]
    exact .derefMut (osib_resolvePlace_substLoan ℓ_new ℓ_old hp) hr'
  | _, _, .derefBox (inner := inner) hp hread => by
    have hr' := osib_hole_read?_substLoan Ω ℓ_new ℓ_old _ (.box inner) hread
    simp only [SymVal.substLoan] at hr'
    rw [osib_holeSubstLoan_comp]
    exact .derefBox (osib_resolvePlace_substLoan ℓ_new ℓ_old hp) hr'
  | _, _, .derefBoxPtr (boxPlace := bp) (innerTy := innerTy) (inner := inner) hp hread hbox hreadBox => by
    have hr1 := osib_hole_read?_substLoan Ω ℓ_new ℓ_old _ (.boxDerefPtr bp innerTy) hread
    have hr2 := osib_hole_read?_substLoan Ω ℓ_new ℓ_old _ (.box inner) hreadBox
    simp only [SymVal.substLoan] at hr1 hr2
    rw [osib_holeSubstLoan_comp]
    exact .derefBoxPtr (osib_resolvePlace_substLoan ℓ_new ℓ_old hp) hr1
      (osib_resolvePlace_substLoan ℓ_new ℓ_old hbox) hr2

private theorem osib_holeLLBCVal?_substLoan (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (ℓ_new ℓ_old : LLBC.Loan) (h : SymHole) :
    holeLLBCVal? llbcLoc llbcAnon (osib_holeSubstLoan ℓ_new ℓ_old h) = holeLLBCVal? llbcLoc llbcAnon h := by
  have hctx : ∀ (C : SymValCtx) (v : LLBCVal), symValCtxLLBC? (C.substLoan ℓ_new ℓ_old) v = symValCtxLLBC? C v := by
    intro C; induction C with
    | hole => intro _; rfl
    | tuple pre C post ih =>
      intro v; cases v with
      | tuple vs => simp only [SymValCtx.substLoan, symValCtxLLBC?, List.length_map]; cases vs[pre.length]? <;> simp [ih]
      | _ => rfl
    | variant _ _ disc pre C post ih =>
      intro v; cases v with
      | variant disc' vs =>
        simp only [SymValCtx.substLoan, symValCtxLLBC?, List.length_map]
        split
        · cases vs[pre.length]? <;> simp [ih]
        · rfl
      | _ => rfl
    | array _ pre C post ih =>
      intro v; cases v with
      | array vs => simp only [SymValCtx.substLoan, symValCtxLLBC?, List.length_map]; cases vs[pre.length]? <;> simp [ih]
      | _ => rfl
    | slice _ pre C post ih =>
      intro v; cases v with
      | slice vs => simp only [SymValCtx.substLoan, symValCtxLLBC?, List.length_map]; cases vs[pre.length]? <;> simp [ih]
      | _ => rfl
    | box C ih | borrowMut _ C ih | loanShr _ C ih =>
      intro v; cases v <;> (simp only [SymValCtx.substLoan, symValCtxLLBC?]; try exact ih _)
  cases h <;> exact hctx _ _

private theorem osib_perm_flatMap {α β : Type} {xs ys : List α} (f : α → List β) (h : xs.Perm ys) :
    (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons]; exact ih.append_left _
  | swap _ _ _ => simp [List.flatMap_cons, ← List.append_assoc]; exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Unconditional preservation of `BoxDerefPtrCoherence` across `Ω.substLoan ℓ_new ℓ_old`. -/
theorem BoxDerefPtrCoherence_substLoan (env : HiTypeEnv T GF Eff pc)
    (fr : StackFrame (BasicMem T)) (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) (ℓ_new ℓ_old : LLBC.Loan) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon (Ω.substLoan ℓ_new ℓ_old) := by
  have hperm_loc := cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substLoan ℓ_new ℓ_old)
  have hperm_an := cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substLoan ℓ_new ℓ_old)
  have hperm_all : (Ω.substLoan ℓ_new ℓ_old).allBoxDerefPtrPlaces.Perm Ω.allBoxDerefPtrPlaces := by
    unfold SymState.allBoxDerefPtrPlaces
    refine List.Perm.append ?_ ?_
    · refine (osib_perm_flatMap _ hperm_loc).trans ?_
      rw [List.flatMap_map]; apply List.Perm.of_eq; congr 1; funext ⟨x, s⟩
      cases s with
      | dead _ => rfl
      | live v => exact osib_boxDerefPtrPlacesInVal_substLoan ℓ_new ℓ_old v
    · refine (osib_perm_flatMap _ hperm_an).trans ?_
      rw [List.flatMap_map]; apply List.Perm.of_eq; congr 1; funext ⟨u, v⟩
      exact osib_boxDerefPtrPlacesInVal_substLoan ℓ_new ℓ_old v
  unfold BoxDerefPtrCoherence
  iintro ⟨%halive, #Hlist⟩
  isplitr
  · ipureintro; intro bp hmem
    obtain ⟨hb, inner, hres, hread⟩ := halive bp (hperm_all.subset hmem)
    have hread' := osib_hole_read?_substLoan Ω ℓ_new ℓ_old hb (.box inner) hread
    simp only [SymVal.substLoan] at hread'
    exact ⟨osib_holeSubstLoan ℓ_new ℓ_old hb, inner.substLoan ℓ_new ℓ_old,
      osib_resolvePlace_substLoan ℓ_new ℓ_old hres, hread'⟩
  · iapply (BigSepL.bigSepL_perm hperm_all.symm).mp
    iapply (BigSepL.bigSepL_mono ?_) $$ Hlist
    intro _ bp _; unfold BoxDerefPtrTargetCoh
    iintro ⟨%hb, %inner, %p_heap, %inner_v, %⟨hres, hread, hll_hb, hraw⟩, #Hbak⟩
    have hread' := osib_hole_read?_substLoan Ω ℓ_new ℓ_old hb (.box inner) hread
    simp only [SymVal.substLoan] at hread'
    iexists osib_holeSubstLoan ℓ_new ℓ_old hb, inner.substLoan ℓ_new ℓ_old, p_heap, inner_v; isplitr
    · ipureintro; refine ⟨osib_resolvePlace_substLoan ℓ_new ℓ_old hres, hread', by rw [osib_holeLLBCVal?_substLoan]; exact hll_hb, fun h_src it hread_src => ?_⟩
      obtain ⟨h₀, w₀, hr₀, rfl, hw₀⟩ := osib_hole_read?_substLoan_rev hread_src
      cases w₀ <;> simp only [SymVal.substLoan] at hw₀ <;> try contradiction
      cases hw₀; rw [osib_holeLLBCVal?_substLoan]; exact hraw h₀ it hr₀
    · cases hb with
      | localHole x C => dsimp only [boxTargetBak, osib_holeSubstLoan]; iexact Hbak
      | anonHole u C => dsimp only [boxTargetBak, osib_holeSubstLoan, SymState.substLoan_getAnon?]; icases Hbak with %ha; ipureintro; cases hu : Ω.getAnon? u <;> simp_all

private theorem osib_containsSymB_false_of_hasNoSymB :
    ∀ (v : SymVal) (_ : v.hasNoSymB = true) (σ : SymId), v.containsSymB σ = false
  | .symB _ _, h, _ => by simp [SymVal.hasNoSymB] at h
  | .borrowMut _ inner, h, σ => by
    simpa [SymVal.containsSymB] using
      osib_containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .loanShr _ inner, h, σ => by
    simpa [SymVal.containsSymB] using
      osib_containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .box inner, h, σ => by
    simpa [SymVal.containsSymB] using
      osib_containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .tuple fs, h, σ | .variant _ _ _ fs, h, σ | .array _ fs, h, σ | .slice _ fs, h, σ => by
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
    simp only [SymVal.containsSymB, List.any_eq_false]
    intro ⟨f, hf⟩ _
    have hno : f.hasNoSymB = true := by
      cases hb : f.hasNoSymB with
      | true => rfl
      | false => have := h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩); simp [hb] at this
    rw [osib_containsSymB_false_of_hasNoSymB f hno σ]; decide
  | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _
  | .boxDerefPtr _ _, _, _ | .bot _, _, _ | .loanMut _ _, _, _
  | .borrowShr _ _, _, _ | .borrowRes _ _, _, _ | .borrowFake _, _, _
  | .sym _ _, _, _ | .ignored _, _, _ => by simp [SymVal.containsSymB]
termination_by v => sizeOf v

private theorem osib_substLoan_slice_match_iff (ℓ_new ℓ_old : LLBC.Loan) (v : SymVal) (N : Nat) :
    (match v.substLoan ℓ_new ℓ_old with
      | .slice _ es => es.length = N | _ => True) ↔
      (match v with
      | .slice _ es => es.length = N | _ => True) := by
  cases v <;> simp [SymVal.substLoan]

private theorem osib_ownVal_substLoan_noSymB (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (allowSymB : Bool) (γt : LLBCThreadId)
    {F F' : BorShrFracMap} (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : v_sym.containsLoan ℓ_new = false) (hno : v_sym.hasNoSymB = true)
    (hF : ∀ p ℓ, ℓ ≠ ℓ_new → F'.get? p (if ℓ == ℓ_old then ℓ_new else ℓ) = F.get? p ℓ) :
    ownValLoanFracCore env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt allowSymB F'
        (v_sym.substLoan ℓ_new ℓ_old) τ v_llbc ⊣⊢@{IProp GF}
      ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F v_sym τ v_llbc := by
  have hno' := osib_substLoan_hasNoSymB ℓ_new ℓ_old v_sym hno
  refine (ownValLoanFracCore_congr_ctx env
    (L₁ := L') (L₂ := L') (Γ₁ := Γ) (Γ₂ := Γ)
    (Γ_symB₁ := Γ_symB.substLoan ℓ_new ℓ_old) (Γ_symB₂ := Γ_symB) (S₁ := S) (S₂ := S)
    γt allowSymB (F₁ := F') (F₂ := F') (v_sym := v_sym.substLoan ℓ_new ℓ_old) (τ := τ) (v_llbc := v_llbc)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun σ hs => False.elim (by have hc := osib_containsSymB_false_of_hasNoSymB _ hno' σ; rw [hc] at hs; cases hs))
    (fun σ _ hs _ => False.elim (by have hc := osib_containsSymB_false_of_hasNoSymB _ hno' σ; rw [hc] at hs; cases hs))
    (fun _ _ => rfl) (fun _ _ => rfl)).trans ?_
  exact ownValLoanFracCore_substLoan env Γ Γ_symB S γt allowSymB v_sym τ v_llbc ℓ_new ℓ_old hL_new hL_ne hfresh
    (fun σ _ hs _ => False.elim (by have hc := osib_containsSymB_false_of_hasNoSymB v_sym hno σ; rw [hc] at hs; cases hs)) hF

mutual
  private theorem osib_ownVal_substLoan_symB_aux (env : HiTypeEnv T GF Eff pc)
      (L L' : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (ℓ_new ℓ_old : LLBC.Loan)
      (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
      ∀ (F F' : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        v_sym.containsLoan ℓ_new = false →
        (∀ σ e, v_sym.containsSymB σ = true → Γ_symB.get? σ = some e →
          e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) →
        (∀ p ℓ, ℓ ≠ ℓ_new → F'.get? p (if ℓ == ℓ_old then ℓ_new else ℓ) = F.get? p ℓ) →
        OwnValLoanFrac env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F'
            (v_sym.substLoan ℓ_new ℓ_old) τ v_llbc ⊣⊢@{IProp GF}
          OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc
    | _, _, .bool b, τ, v_llbc, hfresh, _, hF => by
      unfold OwnValLoanFrac; exact osib_ownVal_substLoan_noSymB env Γ Γ_symB S true γt (.bool b) τ v_llbc ℓ_new ℓ_old hL_new hL_ne hfresh (by simp [SymVal.hasNoSymB]) hF
    | _, _, .int it n, τ, v_llbc, hfresh, _, hF => by
      unfold OwnValLoanFrac; exact osib_ownVal_substLoan_noSymB env Γ Γ_symB S true γt (.int it n) τ v_llbc ℓ_new ℓ_old hL_new hL_ne hfresh (by simp [SymVal.hasNoSymB]) hF
    | _, _, .char c, τ, v_llbc, hfresh, _, hF => by
      unfold OwnValLoanFrac; exact osib_ownVal_substLoan_noSymB env Γ Γ_symB S true γt (.char c) τ v_llbc ℓ_new ℓ_old hL_new hL_ne hfresh (by simp [SymVal.hasNoSymB]) hF
    | _, _, .fnDef fp, τ, v_llbc, hfresh, _, hF => by
      unfold OwnValLoanFrac; exact osib_ownVal_substLoan_noSymB env Γ Γ_symB S true γt (.fnDef fp) τ v_llbc ℓ_new ℓ_old hL_new hL_ne hfresh (by simp [SymVal.hasNoSymB]) hF
    | _, _, .boxDerefPtr bp it, τ, v_llbc, hfresh, _, hF => by
      unfold OwnValLoanFrac; exact osib_ownVal_substLoan_noSymB env Γ Γ_symB S true γt (.boxDerefPtr bp it) τ v_llbc ℓ_new ℓ_old hL_new hL_ne hfresh (by simp [SymVal.hasNoSymB]) hF
    | _, _, .bot ty_b, τ, v_llbc, hfresh, _, hF => by
      unfold OwnValLoanFrac; exact osib_ownVal_substLoan_noSymB env Γ Γ_symB S true γt (.bot ty_b) τ v_llbc ℓ_new ℓ_old hL_new hL_ne hfresh (by simp [SymVal.hasNoSymB]) hF
    | _, _, .loanMut ℓ ty_b, τ, v_llbc, hfresh, _, hF => by
      unfold OwnValLoanFrac; exact osib_ownVal_substLoan_noSymB env Γ Γ_symB S true γt (.loanMut ℓ ty_b) τ v_llbc ℓ_new ℓ_old hL_new hL_ne hfresh (by simp [SymVal.hasNoSymB]) hF
    | _, _, .borrowShr ℓ ty_b, τ, v_llbc, hfresh, _, hF => by
      unfold OwnValLoanFrac; exact osib_ownVal_substLoan_noSymB env Γ Γ_symB S true γt (.borrowShr ℓ ty_b) τ v_llbc ℓ_new ℓ_old hL_new hL_ne hfresh (by simp [SymVal.hasNoSymB]) hF
    | _, _, .borrowRes ℓ ty_b, τ, v_llbc, hfresh, _, hF => by
      unfold OwnValLoanFrac; exact osib_ownVal_substLoan_noSymB env Γ Γ_symB S true γt (.borrowRes ℓ ty_b) τ v_llbc ℓ_new ℓ_old hL_new hL_ne hfresh (by simp [SymVal.hasNoSymB]) hF
    | _, _, .borrowFake ty_b, τ, v_llbc, hfresh, _, hF => by
      unfold OwnValLoanFrac; exact osib_ownVal_substLoan_noSymB env Γ Γ_symB S true γt (.borrowFake ty_b) τ v_llbc ℓ_new ℓ_old hL_new hL_ne hfresh (by simp [SymVal.hasNoSymB]) hF
    | _, _, .sym σ ty_b, τ, v_llbc, hfresh, _, hF => by
      unfold OwnValLoanFrac; exact osib_ownVal_substLoan_noSymB env Γ Γ_symB S true γt (.sym σ ty_b) τ v_llbc ℓ_new ℓ_old hL_new hL_ne hfresh (by simp [SymVal.hasNoSymB]) hF
    | _, _, .ignored ty_b, τ, v_llbc, hfresh, _, hF => by
      unfold OwnValLoanFrac; exact osib_ownVal_substLoan_noSymB env Γ Γ_symB S true γt (.ignored ty_b) τ v_llbc ℓ_new ℓ_old hL_new hL_ne hfresh (by simp [SymVal.hasNoSymB]) hF
    | F, F', .symB σ τ_b, τ, v_llbc, _, hfresh_symB, _ => by
      simp only [SymVal.substLoan]
      refine (OwnValLoanFrac_symB_iff env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F' σ τ_b τ v_llbc).trans ?_
      refine .trans ?_ (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ τ_b τ v_llbc).symm
      simp only [SymBValEnv.get?_substLoan]
      isplit
      · iintro ⟨%e', %he', H, Hin⟩
        rcases Option.map_eq_some_iff.mp he' with ⟨e, hget, rfl⟩
        irevert H Hin; dsimp only [SymBValEntry.substLoan]; iintro H Hin
        have hfr := hfresh_symB σ e (by simp [SymVal.containsSymB]) hget
        iexists e; isplitr; · { ipureintro; exact hget }
        have hstep := osib_ownVal_substLoan_noSymB env Γ Γ_symB S false γt
          (F := e.fracMap) (F' := e.fracMap.renameLoan ℓ_new ℓ_old) e.valSym τ v_llbc ℓ_new ℓ_old hL_new hL_ne
          hfr.1 e.noSymB fun p ℓ hne => by
            by_cases h0 : ℓ = ℓ_old
            · subst h0; simp
            · simp [beq_false_of_ne h0, beq_false_of_ne hne]
        isplitl [H]
        · iapply hstep.mp; iexact H
        · iapply (OwnSymBInner_substLoan env Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
            e.inner e.valSym e.origTy hfr.2).mp
          iapply (OwnSymBInner_congr_ctx env (L₁ := L') (L₂ := L') (Γ₁ := Γ) (Γ₂ := Γ)
            (Γ_symB₁ := Γ_symB.substLoan ℓ_new ℓ_old) (Γ_symB₂ := Γ_symB) (S₁ := S) (S₂ := S) γt
            (e.inner.substLoan ℓ_new ℓ_old) (e.valSym.substLoan ℓ_new ℓ_old) e.origTy
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).mp
          iexact Hin
      · iintro ⟨%e, %hget, H, Hin⟩
        have hfr := hfresh_symB σ e (by simp [SymVal.containsSymB]) hget
        iexists e.substLoan ℓ_new ℓ_old; isplitr; · { ipureintro; simp [hget] }
        have hstep := osib_ownVal_substLoan_noSymB env Γ Γ_symB S false γt
          (F := e.fracMap) (F' := e.fracMap.renameLoan ℓ_new ℓ_old) e.valSym τ v_llbc ℓ_new ℓ_old hL_new hL_ne
          hfr.1 e.noSymB fun p ℓ hne => by
            by_cases h0 : ℓ = ℓ_old
            · subst h0; simp
            · simp [beq_false_of_ne h0, beq_false_of_ne hne]
        dsimp only [SymBValEntry.substLoan]
        isplitl [H]
        · iapply hstep.mpr; iexact H
        · iapply (OwnSymBInner_congr_ctx env (L₁ := L') (L₂ := L') (Γ₁ := Γ) (Γ₂ := Γ)
            (Γ_symB₁ := Γ_symB.substLoan ℓ_new ℓ_old) (Γ_symB₂ := Γ_symB) (S₁ := S) (S₂ := S) γt
            (e.inner.substLoan ℓ_new ℓ_old) (e.valSym.substLoan ℓ_new ℓ_old) e.origTy
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).mpr
          iapply (OwnSymBInner_substLoan env Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
            e.inner e.valSym e.origTy hfr.2).mpr
          iexact Hin
    | F, F', .box inner, τ, v_llbc, hfresh, hfresh_symB, hF => by
      have hnot₁ : ∀ t ℓ σ snap, (SymVal.box inner).substLoan ℓ_new ℓ_old ≠ .bot t ∧
          (SymVal.box inner).substLoan ℓ_new ℓ_old ≠ .loanMut ℓ t ∧
          (SymVal.box inner).substLoan ℓ_new ℓ_old ≠ .ignored t ∧
          (SymVal.box inner).substLoan ℓ_new ℓ_old ≠ .sym σ t ∧
          (SymVal.box inner).substLoan ℓ_new ℓ_old ≠ .symB σ t ∧
          (SymVal.box inner).substLoan ℓ_new ℓ_old ≠ .loanShr ℓ snap := by
        intro _ _ _ _; simp [SymVal.substLoan]
      have hnot₂ : ∀ t ℓ σ snap, SymVal.box inner ≠ .bot t ∧ SymVal.box inner ≠ .loanMut ℓ t ∧
          SymVal.box inner ≠ .ignored t ∧ SymVal.box inner ≠ .sym σ t ∧
          SymVal.box inner ≠ .symB σ t ∧ SymVal.box inner ≠ .loanShr ℓ snap := by
        intro _ _ _ _; simp
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F' _ v_llbc hnot₁ τ).trans ?_
      refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box inner) v_llbc hnot₂ τ).symm
      rw [SymVal.substLoan.eq_def]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy =>
        cases v_llbc with
        | box p_heap inner_v =>
          refine (OwnValLoanFrac_box_iff env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F'
            (inner.substLoan ℓ_new ℓ_old) innerTy p_heap inner_v).trans ?_
          refine .trans ?_ (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).symm
          exact osib_ownVal_substLoan_symB_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
            F.atInner F'.atInner inner innerTy inner_v
            (by simpa [SymVal.containsLoan] using hfresh)
            (fun σ e hs => hfresh_symB σ e (by simpa [SymVal.containsSymB] using hs))
            (fun p ℓ hne => hF (0 :: p) ℓ hne)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, F', .borrowMut ℓ inner, τ, v_llbc, hfresh, hfresh_symB, hF => by
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfresh
      have hne : ℓ ≠ ℓ_new := hfresh.1.symm
      have hnot₁ : ∀ t ℓ' σ snap, (SymVal.borrowMut ℓ inner).substLoan ℓ_new ℓ_old ≠ .bot t ∧
          (SymVal.borrowMut ℓ inner).substLoan ℓ_new ℓ_old ≠ .loanMut ℓ' t ∧
          (SymVal.borrowMut ℓ inner).substLoan ℓ_new ℓ_old ≠ .ignored t ∧
          (SymVal.borrowMut ℓ inner).substLoan ℓ_new ℓ_old ≠ .sym σ t ∧
          (SymVal.borrowMut ℓ inner).substLoan ℓ_new ℓ_old ≠ .symB σ t ∧
          (SymVal.borrowMut ℓ inner).substLoan ℓ_new ℓ_old ≠ .loanShr ℓ' snap := by
        intro _ _ _ _; simp [SymVal.substLoan]
      have hnot₂ : ∀ t ℓ' σ snap, SymVal.borrowMut ℓ inner ≠ .bot t ∧
          SymVal.borrowMut ℓ inner ≠ .loanMut ℓ' t ∧ SymVal.borrowMut ℓ inner ≠ .ignored t ∧
          SymVal.borrowMut ℓ inner ≠ .sym σ t ∧ SymVal.borrowMut ℓ inner ≠ .symB σ t ∧
          SymVal.borrowMut ℓ inner ≠ .loanShr ℓ' snap := by
        intro _ _ _ _; simp
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F' _ v_llbc hnot₁ τ).trans ?_
      refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowMut ℓ inner) v_llbc hnot₂ τ).symm
      rw [SymVal.substLoan.eq_def]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        cases k with
        | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
        | Mut =>
          have hL_eq := osib_substLoan_loan_eq hL_new hL_ne hne
          have hfr_sb' : ∀ σ e, inner.containsSymB σ = true → Γ_symB.get? σ = some e →
              e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false :=
            fun σ e hs => hfresh_symB σ e (by simp [SymVal.containsSymB, hs])
          have ih := fun v_in => osib_ownVal_substLoan_symB_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
            F.atInner F'.atInner inner innerTy v_in hfresh.2 hfr_sb' (fun p ℓ' hne' => hF (0 :: p) ℓ' hne')
          cases huns : isUnsizedTarget env innerTy with
          | false =>
            refine (OwnValLoanFrac_borrowMut_sized_iff env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F'
              (if ℓ == ℓ_old then ℓ_new else ℓ) (inner.substLoan ℓ_new ℓ_old) ρ innerTy v_llbc huns).trans ?_
            refine .trans ?_ (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc huns).symm
            rw [hL_eq]
            isplit <;> iintro ⟨%v_in, %hv, H⟩ <;> iexists v_in <;> (isplitr; · { ipureintro; exact hv })
            · iapply (ih v_in).mp; iexact H
            · iapply (ih v_in).mpr; iexact H
          | true =>
            cases hsem : env.resolveSem? innerTy with
            | none =>
              unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
              simp only [huns, ↓reduceIte, hsem]; exact .rfl
            | some I =>
              have hunsized : I.resolvedTy.pointee.layout.isSized = false := by
                simpa [isUnsizedTarget, hsem] using huns
              refine (OwnValLoanFrac_borrowMut_unsized_iff env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F'
                (if ℓ == ℓ_old then ℓ_new else ℓ) (inner.substLoan ℓ_new ℓ_old) ρ innerTy v_llbc hsem hunsized).trans ?_
              refine .trans ?_ (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc hsem hunsized).symm
              rw [hL_eq]
              isplit <;> iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hrec⟩ <;>
                iexists ℓ_w, p', v_in <;> (isplitr; · { ipureintro; exact hv }) <;> (isplitr; · iexact Ha)
              · isplitl [Hdisj]
                · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %⟨hmeta, hw, hal, hlen, harrTy⟩⟩⟩
                  · ileft; ipureintro; exact heq
                  · iright; iexists p_thin, N, arrMiniTy, id, off
                    isplitr; · iexact Ht
                    isplitr; · iexact Hpm
                    ipureintro; exact ⟨hmeta, hw, hal, (osib_substLoan_slice_match_iff ℓ_new ℓ_old inner N).mp hlen, harrTy⟩
                isplitl [Hpl]; · iexact Hpl
                iapply (ih v_in).mp; iexact Hrec
              · isplitl [Hdisj]
                · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %⟨hmeta, hw, hal, hlen, harrTy⟩⟩⟩
                  · ileft; ipureintro; exact heq
                  · iright; iexists p_thin, N, arrMiniTy, id, off
                    isplitr; · iexact Ht
                    isplitr; · iexact Hpm
                    ipureintro; exact ⟨hmeta, hw, hal, (osib_substLoan_slice_match_iff ℓ_new ℓ_old inner N).mpr hlen, harrTy⟩
                isplitl [Hpl]; · iexact Hpl
                iapply (ih v_in).mpr; iexact Hrec
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, F', .loanShr ℓ snap, τ, v_llbc, hfresh, hfresh_symB, hF => by
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfresh
      have hne : ℓ ≠ ℓ_new := hfresh.1.symm
      have hL_eq := osib_substLoan_loan_eq hL_new hL_ne hne
      have hfr_sb' : ∀ σ e, snap.containsSymB σ = true → Γ_symB.get? σ = some e →
          e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false :=
        fun σ e hs => hfresh_symB σ e (by simp [SymVal.containsSymB, hs])
      rw [SymVal.substLoan.eq_def]
      cases hp : S.get? (L ℓ) with
      | none =>
        have hp' : S.get? (L' (if ℓ == ℓ_old then ℓ_new else ℓ)) = none := by rw [hL_eq, hp]
        refine (OwnValLoanFrac_loanShr_unfolded_iff env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F'
          (if ℓ == ℓ_old then ℓ_new else ℓ) (snap.substLoan ℓ_new ℓ_old) τ v_llbc hp').trans ?_
        refine .trans ?_ (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp).symm
        rw [hL_eq]
        have ih := fun u_snap => osib_ownVal_substLoan_symB_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
          F.atInner F'.atInner snap τ u_snap hfresh.2 hfr_sb' (fun p ℓ' hne' => hF (0 :: p) ℓ' hne')
        isplit <;> iintro ⟨%u_s, %hv, H⟩ <;> iexists u_s <;> (isplitr; · { ipureintro; exact hv })
        · iapply (ih u_s).mp; iexact H
        · iapply (ih u_s).mpr; iexact H
      | some e =>
        have hp' : S.get? (L' (if ℓ == ℓ_old then ℓ_new else ℓ)) = some e := by rw [hL_eq, hp]
        cases hos : e.ownsSnap with
        | true =>
          refine (OwnValLoanFrac_loanShr_pinned_iff env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F'
            (if ℓ == ℓ_old then ℓ_new else ℓ) (snap.substLoan ℓ_new ℓ_old) τ v_llbc hp' hos).trans ?_
          refine .trans ?_ (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm
          rw [hL_eq]; exact .rfl
        | false =>
          refine (OwnValLoanFrac_loanShr_compound_iff env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F'
            (if ℓ == ℓ_old then ℓ_new else ℓ) (snap.substLoan ℓ_new ℓ_old) τ v_llbc hp' hos).trans ?_
          refine .trans ?_ (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm
          rw [hL_eq]
          exact BI.sep_congr .rfl (osib_ownVal_substLoan_symB_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
            F.atInner F'.atInner snap τ e.valLlbc hfresh.2 hfr_sb' (fun p ℓ' hne' => hF (0 :: p) ℓ' hne'))
    | F, F', .tuple fs, τ, v_llbc, hfresh, hfresh_symB, hF => by
      rw [SymVal.containsLoan] at hfresh
      have hm := osib_containsLoan_list_false hfresh
      have hfrB : ∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e →
          e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false :=
        fun f hf σ e hs => hfresh_symB σ e (by
          simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨f, hf, hs⟩)
      have hnot₁ : ∀ t ℓ σ snap, (SymVal.tuple fs).substLoan ℓ_new ℓ_old ≠ .bot t ∧
          (SymVal.tuple fs).substLoan ℓ_new ℓ_old ≠ .loanMut ℓ t ∧
          (SymVal.tuple fs).substLoan ℓ_new ℓ_old ≠ .ignored t ∧
          (SymVal.tuple fs).substLoan ℓ_new ℓ_old ≠ .sym σ t ∧
          (SymVal.tuple fs).substLoan ℓ_new ℓ_old ≠ .symB σ t ∧
          (SymVal.tuple fs).substLoan ℓ_new ℓ_old ≠ .loanShr ℓ snap := by
        intro _ _ _ _; rw [SymVal.substLoan.eq_def]; simp
      have hnot₂ : ∀ t ℓ σ snap, SymVal.tuple fs ≠ .bot t ∧ SymVal.tuple fs ≠ .loanMut ℓ t ∧
          SymVal.tuple fs ≠ .ignored t ∧ SymVal.tuple fs ≠ .sym σ t ∧
          SymVal.tuple fs ≠ .symB σ t ∧ SymVal.tuple fs ≠ .loanShr ℓ snap := by
        intro _ _ _ _; simp
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F' _ v_llbc hnot₁ τ).trans ?_
      refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.tuple fs) v_llbc hnot₂ τ).symm
      rw [SymVal.substLoan.eq_def]; simp only [osib_map_attach_substLoan]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | tuple τs =>
        cases v_llbc with
        | tuple vs =>
          refine (OwnValLoanFrac_tuple_iff env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F'
            (fs.map (SymVal.substLoan ℓ_new ℓ_old)) τs vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).symm
          simp only [List.length_map]
          exact BI.sep_congr .rfl (osib_ownValList_substLoan_symB_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
            hL_new hL_ne F F' 0 fs τs vs hm hfrB hF)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          cases hst : structFieldSymTys? env.krate id rs ts cs trs with
          | none =>
            unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
            simp only [hst]; exact .rfl
          | some fTys =>
            refine (OwnValLoanFrac_struct_iff env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F'
              (fs.map (SymVal.substLoan ℓ_new ℓ_old)) id rs ts cs trs vs hst).trans ?_
            refine .trans ?_ (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).symm
            simp only [List.length_map]
            exact BI.sep_congr .rfl (osib_ownValList_substLoan_symB_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
              hL_new hL_ne F F' 0 fs fTys vs hm hfrB hF)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, F', .variant tyId vid disc fs, τ, v_llbc, hfresh, hfresh_symB, hF => by
      rw [SymVal.containsLoan] at hfresh
      have hm := osib_containsLoan_list_false hfresh
      have hfrB : ∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e →
          e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false :=
        fun f hf σ e hs => hfresh_symB σ e (by
          simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨f, hf, hs⟩)
      have hnot₁ : ∀ t ℓ σ snap, (SymVal.variant tyId vid disc fs).substLoan ℓ_new ℓ_old ≠ .bot t ∧
          (SymVal.variant tyId vid disc fs).substLoan ℓ_new ℓ_old ≠ .loanMut ℓ t ∧
          (SymVal.variant tyId vid disc fs).substLoan ℓ_new ℓ_old ≠ .ignored t ∧
          (SymVal.variant tyId vid disc fs).substLoan ℓ_new ℓ_old ≠ .sym σ t ∧
          (SymVal.variant tyId vid disc fs).substLoan ℓ_new ℓ_old ≠ .symB σ t ∧
          (SymVal.variant tyId vid disc fs).substLoan ℓ_new ℓ_old ≠ .loanShr ℓ snap := by
        intro _ _ _ _; rw [SymVal.substLoan.eq_def]; simp
      have hnot₂ : ∀ t ℓ σ snap, SymVal.variant tyId vid disc fs ≠ .bot t ∧
          SymVal.variant tyId vid disc fs ≠ .loanMut ℓ t ∧ SymVal.variant tyId vid disc fs ≠ .ignored t ∧
          SymVal.variant tyId vid disc fs ≠ .sym σ t ∧ SymVal.variant tyId vid disc fs ≠ .symB σ t ∧
          SymVal.variant tyId vid disc fs ≠ .loanShr ℓ snap := by
        intro _ _ _ _; simp
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F' _ v_llbc hnot₁ τ).trans ?_
      refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.variant tyId vid disc fs) v_llbc hnot₂ τ).symm
      rw [SymVal.substLoan.eq_def]; simp only [osib_map_attach_substLoan]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          by_cases h1 : tyId = tyId'
          · by_cases h2 : disc = d'
            · subst h1 h2
              cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
              | none =>
                unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
                simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hen]; exact .rfl
              | some vTys =>
                refine (OwnValLoanFrac_variant_iff env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F'
                  tyId vid disc (fs.map (SymVal.substLoan ℓ_new ℓ_old)) rs ts cs trs vs hen).trans ?_
                refine .trans ?_ (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F
                  tyId vid disc fs rs ts cs trs vs hen).symm
                simp only [List.length_map]
                exact BI.sep_congr .rfl (osib_ownValList_substLoan_symB_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
                  hL_new hL_ne F F' 0 fs vTys vs hm hfrB hF)
            · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
              simp only [beq_false_of_ne h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact .rfl
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
            simp only [beq_false_of_ne h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact .rfl
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, F', .array elemTy es, τ, v_llbc, hfresh, hfresh_symB, hF => by
      rw [SymVal.containsLoan] at hfresh
      have hm := osib_containsLoan_list_false hfresh
      have hfrB : ∀ f ∈ es, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e →
          e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false :=
        fun f hf σ e hs => hfresh_symB σ e (by
          simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨f, hf, hs⟩)
      have hnot₁ : ∀ t ℓ σ snap, (SymVal.array elemTy es).substLoan ℓ_new ℓ_old ≠ .bot t ∧
          (SymVal.array elemTy es).substLoan ℓ_new ℓ_old ≠ .loanMut ℓ t ∧
          (SymVal.array elemTy es).substLoan ℓ_new ℓ_old ≠ .ignored t ∧
          (SymVal.array elemTy es).substLoan ℓ_new ℓ_old ≠ .sym σ t ∧
          (SymVal.array elemTy es).substLoan ℓ_new ℓ_old ≠ .symB σ t ∧
          (SymVal.array elemTy es).substLoan ℓ_new ℓ_old ≠ .loanShr ℓ snap := by
        intro _ _ _ _; rw [SymVal.substLoan.eq_def]; simp
      have hnot₂ : ∀ t ℓ σ snap, SymVal.array elemTy es ≠ .bot t ∧
          SymVal.array elemTy es ≠ .loanMut ℓ t ∧ SymVal.array elemTy es ≠ .ignored t ∧
          SymVal.array elemTy es ≠ .sym σ t ∧ SymVal.array elemTy es ≠ .symB σ t ∧
          SymVal.array elemTy es ≠ .loanShr ℓ snap := by
        intro _ _ _ _; simp
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F' _ v_llbc hnot₁ τ).trans ?_
      refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.array elemTy es) v_llbc hnot₂ τ).symm
      rw [SymVal.substLoan.eq_def]; simp only [osib_map_attach_substLoan]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_array_iff env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F'
            elemTy elemTy' (es.map (SymVal.substLoan ℓ_new ℓ_old)) len vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm
          simp only [List.length_map]
          exact BI.sep_congr .rfl (osib_ownValList_substLoan_symB_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
            hL_new hL_ne F F' 0 es (List.replicate es.length elemTy') vs hm hfrB hF)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, F', .slice elemTy es, τ, v_llbc, hfresh, hfresh_symB, hF => by
      rw [SymVal.containsLoan] at hfresh
      have hm := osib_containsLoan_list_false hfresh
      have hfrB : ∀ f ∈ es, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e →
          e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false :=
        fun f hf σ e hs => hfresh_symB σ e (by
          simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨f, hf, hs⟩)
      have hnot₁ : ∀ t ℓ σ snap, (SymVal.slice elemTy es).substLoan ℓ_new ℓ_old ≠ .bot t ∧
          (SymVal.slice elemTy es).substLoan ℓ_new ℓ_old ≠ .loanMut ℓ t ∧
          (SymVal.slice elemTy es).substLoan ℓ_new ℓ_old ≠ .ignored t ∧
          (SymVal.slice elemTy es).substLoan ℓ_new ℓ_old ≠ .sym σ t ∧
          (SymVal.slice elemTy es).substLoan ℓ_new ℓ_old ≠ .symB σ t ∧
          (SymVal.slice elemTy es).substLoan ℓ_new ℓ_old ≠ .loanShr ℓ snap := by
        intro _ _ _ _; rw [SymVal.substLoan.eq_def]; simp
      have hnot₂ : ∀ t ℓ σ snap, SymVal.slice elemTy es ≠ .bot t ∧
          SymVal.slice elemTy es ≠ .loanMut ℓ t ∧ SymVal.slice elemTy es ≠ .ignored t ∧
          SymVal.slice elemTy es ≠ .sym σ t ∧ SymVal.slice elemTy es ≠ .symB σ t ∧
          SymVal.slice elemTy es ≠ .loanShr ℓ snap := by
        intro _ _ _ _; simp
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F' _ v_llbc hnot₁ τ).trans ?_
      refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.slice elemTy es) v_llbc hnot₂ τ).symm
      rw [SymVal.substLoan.eq_def]; simp only [osib_map_attach_substLoan]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | slice elemTy' =>
        cases v_llbc with
        | slice vs =>
          refine (OwnValLoanFrac_slice_iff env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F'
            elemTy elemTy' (es.map (SymVal.substLoan ℓ_new ℓ_old)) vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' es vs).symm
          simp only [List.length_map]
          exact BI.sep_congr .rfl (osib_ownValList_substLoan_symB_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
            hL_new hL_ne F F' 0 es (List.replicate es.length elemTy') vs hm hfrB hF)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_slice_at_array_iff env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F'
            elemTy elemTy' (es.map (SymVal.substLoan ℓ_new ℓ_old)) len vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm
          simp only [List.length_map]
          exact BI.sep_congr .rfl (osib_ownValList_substLoan_symB_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
            hL_new hL_ne F F' 0 es (List.replicate es.length elemTy') vs hm hfrB hF)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  termination_by _ _ v_sym _ _ => (sizeOf v_sym, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem osib_ownValList_substLoan_symB_aux (env : HiTypeEnv T GF Eff pc)
      (L L' : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (ℓ_new ℓ_old : LLBC.Loan)
      (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
      ∀ (F F' : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.containsLoan ℓ_new = false) →
        (∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e →
          e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) →
        (∀ p ℓ, ℓ ≠ ℓ_new → F'.get? p (if ℓ == ℓ_old then ℓ_new else ℓ) = F.get? p ℓ) →
        OwnValLoanFracList env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F' k
            (fs.map (SymVal.substLoan ℓ_new ℓ_old)) τs vs ⊣⊢@{IProp GF}
          OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs
    | _, _, _, [], [], [], _, _, _ => by
      simp only [List.map_nil]
      unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
    | F, F', k, [], [], _ :: _, _, _, _ =>
      (OwnValLoanFracList_mismatch_len_false env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F' k [] [] (_ :: _) (by simp)).trans
        (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] [] (_ :: _) (by simp)).symm
    | F, F', k, [], _ :: _, vs, _, _, _ =>
      (OwnValLoanFracList_mismatch_len_false env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F' k [] (_ :: _) vs (by simp)).trans
        (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] (_ :: _) vs (by simp)).symm
    | F, F', k, f :: fs', [], vs, _, _, _ =>
      (OwnValLoanFracList_mismatch_len_false env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F' k (_ :: _) [] vs (by simp)).trans
        (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (_ :: _) [] vs (by simp)).symm
    | F, F', k, f :: fs', t :: ts, [], _, _, _ =>
      (OwnValLoanFracList_mismatch_len_false env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F' k (_ :: _) (_ :: _) [] (by simp)).trans
        (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (_ :: _) (_ :: _) [] (by simp)).symm
    | F, F', k, f :: fs', t :: ts, v :: vs', hfresh, hfresh_symB, hF => by
      simp only [List.map_cons]
      refine (OwnValLoanFracList_cons_iff env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F' k
        (f.substLoan ℓ_new ℓ_old) (fs'.map (SymVal.substLoan ℓ_new ℓ_old)) t ts v vs').trans ?_
      refine .trans ?_ (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs' t ts v vs').symm
      exact BI.sep_congr
        (osib_ownVal_substLoan_symB_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
          (F.atIdx k) (F'.atIdx k) f t v (hfresh f (.head _)) (hfresh_symB f (.head _))
          (fun p ℓ hne => hF (k :: p) ℓ hne))
        (osib_ownValList_substLoan_symB_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
          F F' (k + 1) fs' ts vs' (fun g hg => hfresh g (.tail _ hg))
          (fun g hg => hfresh_symB g (.tail _ hg)) hF)
  termination_by _ _ _ fs _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- `substLoan ℓ_new ℓ_old` preservation for `OwnValLoanFrac` updating `Γ_symB` to `Γ_symB.substLoan ℓ_new ℓ_old`,
    requiring `e.valSym.containsLoan ℓ_new = false` only on active `σ` in `v_sym`. -/
theorem OwnValLoanFrac_substLoan_symB (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {F F' : BorShrFracMap} (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : v_sym.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ σ e, v_sym.containsSymB σ = true → Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false)
    (hF : ∀ p ℓ, ℓ ≠ ℓ_new → F'.get? p (if ℓ == ℓ_old then ℓ_new else ℓ) = F.get? p ℓ) :
    OwnValLoanFrac env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F'
        (v_sym.substLoan ℓ_new ℓ_old) τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc :=
  osib_ownVal_substLoan_symB_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
    F F' v_sym τ v_llbc hfresh hfresh_symB hF

theorem OwnValLoanFracList_substLoan_symB (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (F F' : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal)
    (hfresh : ∀ f ∈ fs, f.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false)
    (hF : ∀ p ℓ, ℓ ≠ ℓ_new → F'.get? p (if ℓ == ℓ_old then ℓ_new else ℓ) = F.get? p ℓ) :
    OwnValLoanFracList env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt F' k
        (fs.map (SymVal.substLoan ℓ_new ℓ_old)) τs vs ⊣⊢@{IProp GF}
      OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs :=
  osib_ownValList_substLoan_symB_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
    F F' k fs τs vs hfresh hfresh_symB hF

theorem OwnValLoanFrac_substLoan_rename_symB (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : v_sym.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ σ e, v_sym.containsSymB σ = true → Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) :
    OwnValLoanFrac env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt (F.renameLoan ℓ_new ℓ_old)
        (v_sym.substLoan ℓ_new ℓ_old) τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc :=
  OwnValLoanFrac_substLoan_symB env Γ Γ_symB S γt (F := F) (F' := F.renameLoan ℓ_new ℓ_old)
    v_sym τ v_llbc ℓ_new ℓ_old hL_new hL_ne hfresh hfresh_symB fun p ℓ hne => by
      by_cases h : ℓ = ℓ_old
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne hne]

theorem DropGlueRootSlot_substLoan (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (F_1 : BorShrFracMap) (cfg : DropGlueRootSlotCfg env) (slot : LocalSlot)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hptr_ne_old : cfg.ptrLoan ≠ ℓ_old) (hptr_ne_new : cfg.ptrLoan ≠ ℓ_new)
    (hfresh : slot.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ σ e v, slot = .live v → v.containsSymB σ = true →
      Γ_symB.get? σ = some e → e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) :
    DropGlueRootSlot env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt γf fr (F_1.renameLoan ℓ_new ℓ_old) cfg
        (slot.substLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      DropGlueRootSlot env L Γ Γ_symB S γt γf fr F_1 cfg slot := by
  unfold DropGlueRootSlot; rw [hL_ne cfg.ptrLoan hptr_ne_new]
  refine BI.sep_congr .rfl (BI.sep_congr .rfl ?_)
  cases slot with
  | dead _ => exact .rfl
  | live v =>
    cases v with
    | borrowMut ℓ v_in =>
      simp only [LocalSlot.substLoan, SymVal.substLoan]
      by_cases hℓ_eq : ℓ = cfg.ptrLoan
      · subst hℓ_eq; simp only [beq_false_of_ne hptr_ne_old, Bool.false_eq_true, ↓reduceIte]
        have hfr_in : v_in.containsLoan ℓ_new = false := by
          simpa [LocalSlot.containsLoan, SymVal.containsLoan, beq_false_of_ne hptr_ne_new.symm] using hfresh
        have hfr_sb : ∀ σ e, v_in.containsSymB σ = true → Γ_symB.get? σ = some e →
            e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false :=
          fun σ e hs hg => hfresh_symB σ e (.borrowMut cfg.ptrLoan v_in) rfl (by simpa [SymVal.containsSymB] using hs) hg
        exact BI.sep_congr .rfl (BI.exists_congr fun v_llbc => BI.sep_congr .rfl
          (OwnValLoanFrac_substLoan_rename_symB env Γ Γ_symB S γt F_1.atInner v_in cfg.innerSymTy v_llbc
            ℓ_new ℓ_old hL_new hL_ne hfr_in hfr_sb))
      · have hne_sub : (if ℓ == ℓ_old then ℓ_new else ℓ) ≠ cfg.ptrLoan := by
          split; exact hptr_ne_new.symm; exact hℓ_eq
        isplit <;> iintro ⟨%heq, _⟩
        · exact absurd heq hne_sub
        · exact absurd heq hℓ_eq
    | bot _ | bool _ | int _ _ | char _ | fnDef _ | tuple _ | variant _ _ _ _ | array _ _
    | slice _ _ | box _ | boxDerefPtr _ _ | loanMut _ _ | loanShr _ _
    | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      simp only [LocalSlot.substLoan, SymVal.substLoan]; exact .rfl

theorem OwnLocalSlot_substLoan (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal)
    (x : LocalId) (slot : LocalSlot) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hptr_ne : ∀ cfg, dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new)
    (hfresh : slot.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ σ e v, slot = .live v → v.containsSymB σ = true →
      Γ_symB.get? σ = some e → e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) :
    OwnLocalSlot env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt γf fr localTy? localPty? argCount
        (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) dropRoot? llbcLoc x (slot.substLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc x slot := by
  unfold OwnLocalSlot
  by_cases hdg : x = 1 ∧ dropRoot?.isSome
  · simp only [ite_eq_left hdg]
    cases hdr : dropRoot? with
    | none => simp [hdr] at hdg
    | some cfg =>
      obtain ⟨hne1, hne2⟩ := hptr_ne cfg hdr
      have hx1 : x = 1 := hdg.1; subst hx1
      exact BI.sep_congr .rfl (DropGlueRootSlot_substLoan env Γ Γ_symB S γt γf fr (F_loc 1) cfg slot
        ℓ_new ℓ_old hL_new hL_ne hne1 hne2 hfresh hfresh_symB)
  · simp only [ite_eq_right hdg]
    cases localTy? x with
    | none => exact .rfl
    | some τ_x =>
      cases localPty? x with
      | none => exact .rfl
      | some pty =>
        cases slot with
        | dead _ => exact .rfl
        | live v =>
          simp only [LocalSlot.substLoan]
          refine BI.exists_congr fun id => BI.exists_congr fun ba => BI.exists_congr fun sz =>
            BI.exists_congr fun al => BI.exists_congr fun rty =>
            BI.sep_congr .rfl (BI.sep_congr .rfl (BI.sep_congr .rfl ?_))
          exact OwnValLoanFrac_substLoan_rename_symB env Γ Γ_symB S γt (F_loc x) v _ (llbcLoc x)
            ℓ_new ℓ_old hL_new hL_ne (by simpa [LocalSlot.containsLoan] using hfresh)
            (fun σ e hs => hfresh_symB σ e v rfl hs)

theorem OwnLocalSlots_substLoan (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal) (Ω : SymState)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hptr_ne : ∀ cfg, dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new)
    (hfresh : ∀ x s, Ω.getLocal? x = some s → s.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ x v, Ω.getLocal? x = some (.live v) →
      ∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e →
        e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) :
    OwnLocalSlots env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt γf fr localTy? localPty? argCount
        (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) dropRoot? llbcLoc (Ω.substLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω := by
  unfold OwnLocalSlots; simp only [SymState.substLoan]
  refine (BigSepL.bigSepL_perm (PROP := IProp GF) (cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substLoan ℓ_new ℓ_old))).trans ?_
  rw [BigSepL.bigSepL_map]
  constructor <;> apply BigSepL.bigSepL_mono <;> intro _ ⟨x, s⟩ hmem <;>
    have hx := (Ω.getLocal?_eq_some_iff_mem_toList x s).mpr (List.mem_of_getElem? hmem)
  · exact (OwnLocalSlot_substLoan env Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc
      dropRoot? llbcLoc x s ℓ_new ℓ_old hL_new hL_ne hptr_ne (hfresh x s hx)
      (fun σ e v hv => hfresh_symB x v (hv ▸ hx) σ e)).1
  · exact (OwnLocalSlot_substLoan env Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc
      dropRoot? llbcLoc x s ℓ_new ℓ_old hL_new hL_ne hptr_ne (hfresh x s hx)
      (fun σ e v hv => hfresh_symB x v (hv ▸ hx) σ e)).2

theorem OwnAnonSlot_substLoan (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (u : LLBC.Unnamed) (v_sym : SymVal)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : v_sym.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ σ e, v_sym.containsSymB σ = true → Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) :
    OwnAnonSlot env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt anonTy?
        (fun w => (F_anon w).renameLoan ℓ_new ℓ_old) llbcAnon u (v_sym.substLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      OwnAnonSlot env L Γ Γ_symB S γt anonTy? F_anon llbcAnon u v_sym := by
  unfold OwnAnonSlot
  cases anonTy? u with
  | none => exact .rfl
  | some τ_a =>
    exact OwnValLoanFrac_substLoan_rename_symB env Γ Γ_symB S γt (F_anon u) v_sym τ_a (llbcAnon u)
      ℓ_new ℓ_old hL_new hL_ne hfresh hfresh_symB

theorem OwnAnonSlots_substLoan (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : ∀ u v, Ω.getAnon? u = some v → v.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ u v, Ω.getAnon? u = some v →
      ∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e →
        e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) :
    OwnAnonSlots env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt anonTy?
        (fun w => (F_anon w).renameLoan ℓ_new ℓ_old) llbcAnon (Ω.substLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω := by
  unfold OwnAnonSlots; simp only [SymState.substLoan]
  refine (BigSepL.bigSepL_perm (PROP := IProp GF) (cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substLoan ℓ_new ℓ_old))).trans ?_
  rw [BigSepL.bigSepL_map]
  constructor <;> apply BigSepL.bigSepL_mono <;> intro _ ⟨u, v⟩ hmem <;>
    have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem)
  · exact (OwnAnonSlot_substLoan env Γ Γ_symB S γt anonTy? F_anon llbcAnon u v
      ℓ_new ℓ_old hL_new hL_ne (hfresh u v hu) (hfresh_symB u v hu)).1
  · exact (OwnAnonSlot_substLoan env Γ Γ_symB S γt anonTy? F_anon llbcAnon u v
      ℓ_new ℓ_old hL_new hL_ne (hfresh u v hu) (hfresh_symB u v hu)).2

end SubstLoanBundle

/-! ## Section 3: Silent Kernel Sanity Canaries -/

section SubstCoreCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (ctx : CharonStateCtx T GF Eff pc krate fd) (fr : StackFrame (BasicMem T))
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) (ℓ_new ℓ_old : LLBC.Loan) :
    BoxDerefPtrCoherence ctx.env fr ctx.localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence ctx.env fr ctx.localPty? llbcLoc llbcAnon (Ω.substLoan ℓ_new ℓ_old) :=
  BoxDerefPtrCoherence_substLoan ctx.env fr ctx.localPty? llbcLoc llbcAnon Ω ℓ_new ℓ_old

private example {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValEnv ctx} (ℓ_new ℓ_old ℓ : LLBC.Loan) (ρ : RegionVar)
    (ty_b τ ty_s : SymTy) {a' : ctx.carrier ty_s}
    (huniq : Ω.UniqueLoanDefs) (hfresh : Ω.LoanFresh ℓ_new)
    (hstat : StaticGlobalSigValid Ω sglob) (hno_old_stat : Ω.getStaticLoan? ℓ_old = none)
    (hst : Ω.getStaticLoan? ℓ = some ty_s)
    (hnotGlob : ∀ gid entry, sglob gid = some entry → entry.loanId ≠ ℓ)
    (hget : Γ.stat ℓ ty_s = some a') (heqTy : ty_s.eqUpToRegions τ = true)
    (heq : ctx.carrier ty_s = ctx.carrier τ) :
    EvalSymVal krate opaqueAdts ctx sglob (Ω.substLoan ℓ_new ℓ_old) Γ
      ((SymVal.borrowShr ℓ ty_b).substLoan ℓ_new ℓ_old) (.ref ρ τ .Shared)
      (cast ((ctx.carrier_ref ρ τ .Shared).trans heq.symm).symm a') :=
  EvalSymVal_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat
    (.borrowShrDynStatic hst hnotGlob hget heqTy heq)
    ⟨by simp [SymVal.containsLoanShr], by simp [SymVal.containsBorrowShrRes]; intro heq0; subst heq0; exact hfresh (Or.inr (Or.inr (Or.inl (by simp [hst]))))⟩

end SubstCoreCanaries

end Aeneas.IrisWP