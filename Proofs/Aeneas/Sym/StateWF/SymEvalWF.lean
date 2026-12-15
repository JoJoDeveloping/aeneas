import Proofs.Aeneas.Sym.StateWF.SymEvalWFPending

/-!
# Operational Symbolic Execution `StateWF` Preservation (`Aeneas.Sym.StateWF.SymEvalWF`)

Proves `StateWF krate opaqueAdts ext` preservation across `SemanticsITreeCore` and
`SemanticsITreeStmts` (`M26b`), using `StateWFWithPending` from `SymEvalWFPending.lean`:

1. **Section 1 (`SymEvalWF` §1 — `EvalPlaceExpr`, `EvalOperand`, `EvalOperands`, & `EvalRval`)**:
   - Unconditional `StateWF.evalPlaceExpr`, `StateWF.evalOperand_scalar`, `StateWFWithPending.evalOperand`,
     `StateWFWithPending.evalOperands`, and `StateWFWithPending.evalRval`.
2. **Section 2 (`SymEvalWF` §2 — `ReorgWithEnv` & `StateRelWithEnv` `StateWF` Bridges)**:
   - Direct 1-liners via `ReorgOneWithEnv.to_reorgOne`, `ReorgWithEnv.to_reorg`,
     `StateRelStepWithEnv.to_stepRel`, and `StateRelWithEnv.to_stateRel`.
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
open Aeneas.Std
open Aeneas.ITree
open _root_.ITree (Effect ITree)
open _root_.MiniRust.Iris (termE)

/-! ## Section 1: `EvalPlaceExpr`, `EvalOperand`, `EvalOperands`, & `EvalRval` `StateWF` Preservation -/

section PlaceOperandRvalWF

theorem ResolvePlace.place_isLocal {Ω : SymState} {p : SymPlace} {h : SymHole}
    (hres : ResolvePlace Ω p h) : p.isLocal = true := by
  induction hres with
  | loc _ => rfl
  | _ => simpa [SymPlace.push, SymPlace.isLocal] using ‹_›

theorem ResolvePlace.hole_isLocal {Ω : SymState} {p : SymPlace} {h : SymHole}
    (hres : ResolvePlace Ω p h) : h.isLocal = true := by
  induction hres with
  | loc _ => rfl
  | derefBoxPtr _ _ _ _ _ ihBox => simpa using ihBox
  | _ => simpa using ‹_›

theorem SymVal.countSymBRegion_eq_zero_of_hasNoSymB {v : SymVal}
    (h : v.hasNoSymB = true) (σ : SymId) (ρ : RegionVar) :
    v.countSymBRegion σ ρ = 0 := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    exact symVal_countSymBRegion_leaf _ trivial σ ρ
  | symB _ _ => simp [SymVal.hasNoSymB] at h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rw [SymVal.countSymBRegion.eq_def]; exact ih (by simpa [SymVal.hasNoSymB] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies,
      Bool.not_eq_false] at h
    rw [SymVal.countSymBRegion.eq_def]; dsimp only
    induction fs with
    | nil => simp
    | cons f fs ihf =>
      simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
      have h1 := ih f (.head _) (h ⟨f, .head _⟩)
      have h2 := ihf (fun x hx => ih x (.tail _ hx)) (fun ⟨x, hx⟩ => h ⟨x, .tail _ hx⟩)
      omega

private theorem scalar_eqErased_symTy {t : SymTy} {s : ScalarTy}
    (h : (t.substRegion (fun _ => .erased) == SymTy.scalar s) = true) :
    t.hasBorrows = false := by
  cases t <;> simp [SymTy.substRegion, SymTy.hasBorrows] at h ⊢

theorem SymVal.scalar_valMatches_hasNoLoansOrBorrows {krate : Crate} {opaqueAdts : List TypeDeclId}
    {v : SymVal} {s : ScalarTy}
    (hvWF : ValWF krate false v) (hnoLoans : v.hasLoans = false)
    (hm : valMatchesErasedTy krate opaqueAdts v (.scalar s) = true) :
    v.hasLoans = false ∧ v.hasBorrows = false := by
  refine ⟨hnoLoans, ?_⟩
  cases v with
  | bool _ | int _ _ | char _ | bot _ | sym _ _ => simp [SymVal.hasBorrows]
  | symB σ t =>
    simp only [ValWF.symB_iff] at hvWF
    change (t.substRegion (fun _ => .erased) == (SymTy.scalar s).substRegion (fun _ => .erased)) = true at hm
    cases t <;> simp [SymTy.hasBorrows] at hvWF <;> simp [SymTy.substRegion] at hm
  | ignored _ => simp at hvWF
  | loanMut _ _ | loanShr _ _ => simp [SymVal.hasLoans] at hnoLoans
  | fnDef _ | tuple _ | variant _ _ _ _ | array _ _ | slice _ _ | box _ | boxDerefPtr _ _
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ =>
    rw [valMatchesErasedTy.eq_def] at hm; simp at hm

private theorem ValWF.stripLoans {krate : Crate} {a r : Bool} :
    ∀ {v : SymVal}, ValWF krate a v r → ValWF krate a v.stripLoans r := by
  intro v hv
  induction v using SymVal.ind with
  | loanShr _ _ ih => exact ih ((ValWF.loanShr_iff _ _).mp hv).2
  | _ => simp [SymVal.stripLoans, hv]

private theorem shrBorrowsInVal_stripLoans (v : SymVal) :
    shrBorrowsInVal v.stripLoans = shrBorrowsInVal v := by
  induction v using SymVal.ind with
  | loanShr ℓ snap ih => simp [SymVal.stripLoans, shrBorrowsInVal, collectInVal_loanShr, ih]
  | _ => simp [SymVal.stripLoans]

theorem symTy_ofLLBCTyList?_length {krate : Crate} {fuel : Nat} {tys : List Ty} {depth : Nat} {out : List SymTy}
    (h : SymTy.ofLLBCTyList? krate fuel tys depth = some out) : out.length = tys.length := by
  induction tys generalizing out with
  | nil => simp [SymTy.ofLLBCTyList?] at h; subst h; rfl
  | cons t ts ih =>
    simp only [SymTy.ofLLBCTyList?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    rcases h with ⟨_, _, _, hts, rfl⟩
    simp [ih hts]

theorem EvalOperandsRange.length_eq {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {ops : List Operand} {vs : List SymVal} {τs : List SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))}
    (h : EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs τs Ω' it) :
    vs.length = τs.length ∧ vs.length = ops.length := by
  induction h with
  | nil _ => simp
  | single _ _ _ => simp
  | cons _ _ _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩

theorem EvalOperands.length_eq {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {ops : List Operand} {vs : List SymVal} {τs : List SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))}
    (h : EvalOperands krate opaqueAdts ctx sglob Ω ops vs τs Ω' it) :
    vs.length = τs.length ∧ vs.length = ops.length :=
  let ⟨_, _, _, hr⟩ := h; hr.length_eq

private theorem leafPlain_copy_props {krate : Crate} (v : SymVal)
    (hl : (match v with
      | .bool _ | .int _ _ | .char _ | .fnDef _
      | .borrowShr _ _ | .borrowFake _ => true
      | _ => false) = true) :
    symsInVal v = [] ∧ ([] : List SymId).Nodup ∧ (∀ σ ∈ ([] : List SymId), False) ∧
    v.hasLoans = false ∧ v.hasMutOrResBorrows = false ∧
    (∀ σ ρ, v.countSymBRegion σ ρ = 0) ∧
    shrBorrowsInVal v = shrBorrowsInVal v ∧
    (ValWF krate false v → ValWF krate false v) := by
  cases v <;> simp only at hl <;> try contradiction
  all_goals
    exact ⟨symsInVal_leaf _ trivial, List.nodup_nil, (fun _ hm => by cases hm),
      by simp [SymVal.hasLoans], by simp [SymVal.hasMutOrResBorrows],
      symVal_countSymBRegion_leaf _ trivial, rfl, id⟩

mutual
  theorem refreshCopyValRange_props {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
      {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {s₀ s₁ : SymId}
      {v v' : SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
      (h : RefreshCopyValRange krate ctx Ω s₀ s₁ v v' newSyms upd) :
      symsInVal v' = newSyms ∧ newSyms.Nodup ∧ (∀ σ ∈ newSyms, Ω.SymFresh σ) ∧
      v'.hasLoans = false ∧ v'.hasMutOrResBorrows = false ∧
      (∀ σ ρ, v'.countSymBRegion σ ρ = 0) ∧
      shrBorrowsInVal v' = shrBorrowsInVal v ∧
      (ValWF krate false v → ValWF krate false v') := by
    match h with
    | .leafPlain _ hl =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := leafPlain_copy_props (krate := krate) _ hl
      exact ⟨h1, h2, (fun σ hm => False.elim (h3 σ hm)), h4, h5, h6, h7, h8⟩
    | .sym hfr _ =>
      exact ⟨symsInVal_sym _ _, by simp, (fun σ' hm => by simp only [List.mem_singleton] at hm; subst hm; exact hfr),
        by simp [SymVal.hasLoans], by simp [SymVal.hasMutOrResBorrows],
        symVal_countSymBRegion_leaf _ trivial,
        by rw [shrBorrowsInVal_leaf _ trivial, shrBorrowsInVal_leaf _ trivial],
        fun _ => ValWF.sym _ _⟩
    | .tuple hl =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := refreshCopyValListRange_props hl
      exact ⟨by simp [symsInVal, collectInVal_tuple, h1], h2, h3,
        by simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]; exact fun ⟨x, hx⟩ => h4 x hx,
        by simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]; exact fun ⟨x, hx⟩ => h5 x hx,
        (fun σ ρ => by rw [symVal_countSymBRegion_tuple]; exact h6 σ ρ),
        by simp [shrBorrowsInVal, collectInVal_tuple, h7],
        fun hv => (ValWF.tuple_iff _).mpr (h8 ((ValWF.tuple_iff _).mp hv))⟩
    | .variant hlist =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := refreshCopyValListRange_props hlist
      have hlen := refreshCopyValListRange_length hlist
      exact ⟨by simp [symsInVal, collectInVal_variant, h1], h2, h3,
        by simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]; exact fun ⟨x, hx⟩ => h4 x hx,
        by simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]; exact fun ⟨x, hx⟩ => h5 x hx,
        (fun σ ρ => by rw [symVal_countSymBRegion_variant]; exact h6 σ ρ),
        by simp [shrBorrowsInVal, collectInVal_variant, h7],
        fun hv => by
          obtain ⟨hsh, hfs⟩ := (ValWF.variant_iff _ _ _ _).mp hv
          exact (ValWF.variant_iff _ _ _ _).mpr ⟨hlen ▸ hsh, h8 hfs⟩⟩
    | .array hl =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := refreshCopyValListRange_props hl
      exact ⟨by simp [symsInVal, collectInVal_array, h1], h2, h3,
        by simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]; exact fun ⟨x, hx⟩ => h4 x hx,
        by simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]; exact fun ⟨x, hx⟩ => h5 x hx,
        (fun σ ρ => by rw [symVal_countSymBRegion_array]; exact h6 σ ρ),
        by simp [shrBorrowsInVal, collectInVal_array, h7],
        fun hv => (ValWF.array_iff _ _).mpr (h8 ((ValWF.array_iff _ _).mp hv))⟩

  theorem refreshCopyValListRange_length {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
      {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {s₀ s₁ : SymId}
      {vs vs' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
      (h : RefreshCopyValListRange krate ctx Ω s₀ s₁ vs vs' newSyms upd) :
      vs'.length = vs.length := by
    match h with | .nil _ => rfl | .cons _ htl => simp [refreshCopyValListRange_length htl]

  theorem refreshCopyValListRange_props {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
      {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {s₀ s₁ : SymId}
      {vs vs' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
      (h : RefreshCopyValListRange krate ctx Ω s₀ s₁ vs vs' newSyms upd) :
      vs'.flatMap symsInVal = newSyms ∧ newSyms.Nodup ∧ (∀ σ ∈ newSyms, Ω.SymFresh σ) ∧
      (∀ v' ∈ vs', v'.hasLoans = false) ∧ (∀ v' ∈ vs', v'.hasMutOrResBorrows = false) ∧
      (∀ σ ρ, (vs'.map fun v' => v'.countSymBRegion σ ρ).sum = 0) ∧
      vs'.flatMap shrBorrowsInVal = vs.flatMap shrBorrowsInVal ∧
      ((∀ v ∈ vs, ValWF krate false v) → ∀ v' ∈ vs', ValWF krate false v') := by
    match h with
    | .nil _ =>
      exact ⟨rfl, List.nodup_nil, (fun _ hm => by cases hm),
        (fun _ hm => by cases hm), (fun _ hm => by cases hm),
        (fun _ _ => rfl), rfl, (fun _ _ hm => by cases hm)⟩
    | .cons hhd htl =>
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := refreshCopyValRange_props hhd
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := refreshCopyValListRange_props htl
      have hb1 := hhd.bounds.2
      have hb2 := htl.bounds.2
      exact ⟨by simp [List.flatMap_cons, a1, b1],
        List.nodup_append.mpr ⟨a2, b2, fun s hs _ ht he => by
          subst he; exact Nat.not_le_of_gt (hb1 s hs).2 (hb2 s ht).1⟩,
        (fun σ hm => (List.mem_append.mp hm).elim (a3 σ) (b3 σ)),
        (fun x hx => (List.mem_cons.mp hx).elim (· ▸ a4) (b4 x)),
        (fun x hx => (List.mem_cons.mp hx).elim (· ▸ a5) (b5 x)),
        (fun σ ρ => by simp [List.map_cons, List.sum_cons, a6 σ ρ, b6 σ ρ]),
        by simp [List.flatMap_cons, a7, b7],
        fun hall x hx => (List.mem_cons.mp hx).elim (· ▸ a8 (hall _ (.head _)))
          (b8 (fun y hy => hall y (.tail _ hy)) x)⟩
end

theorem refreshCopyVal_props {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
    {v v' : SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
    (h : RefreshCopyVal krate ctx Ω v v' newSyms upd) :
    symsInVal v' = newSyms ∧ newSyms.Nodup ∧ (∀ σ ∈ newSyms, Ω.SymFresh σ) ∧
    v'.hasLoans = false ∧ v'.hasMutOrResBorrows = false ∧
    (∀ σ ρ, v'.countSymBRegion σ ρ = 0) ∧
    shrBorrowsInVal v' = shrBorrowsInVal v ∧
    (ValWF krate false v → ValWF krate false v') :=
  let ⟨_, _, _, hr⟩ := h; refreshCopyValRange_props hr

theorem refreshCopyValList_length {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
    {vs vs' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
    (h : RefreshCopyValList krate ctx Ω vs vs' newSyms upd) :
    vs'.length = vs.length :=
  let ⟨_, _, _, hr⟩ := h; refreshCopyValListRange_length hr

theorem refreshCopyValList_props {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
    {vs vs' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
    (h : RefreshCopyValList krate ctx Ω vs vs' newSyms upd) :
    vs'.flatMap symsInVal = newSyms ∧ newSyms.Nodup ∧ (∀ σ ∈ newSyms, Ω.SymFresh σ) ∧
    (∀ v' ∈ vs', v'.hasLoans = false) ∧ (∀ v' ∈ vs', v'.hasMutOrResBorrows = false) ∧
    (∀ σ ρ, (vs'.map fun v' => v'.countSymBRegion σ ρ).sum = 0) ∧
    vs'.flatMap shrBorrowsInVal = vs.flatMap shrBorrowsInVal ∧
    ((∀ v ∈ vs, ValWF krate false v) → ∀ v' ∈ vs', ValWF krate false v') :=
  let ⟨_, _, _, hr⟩ := h; refreshCopyValListRange_props hr

theorem scalar_refreshCopyValRange_noLoansOrBorrows {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {s₀ s₁ : SymId}
    {v v_copy : SymVal} {s : ScalarTy} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
    (hr : RefreshCopyValRange krate ctx Ω s₀ s₁ v v_copy newSyms upd)
    (hm : valMatchesErasedTy krate opaqueAdts v (.scalar s) = true) :
    v_copy.hasLoans = false ∧ v_copy.hasBorrows = false := by
  cases hr with
  | leafPlain _ hl =>
    cases v with
    | bool _ | int _ _ | char _ | bot _ | sym _ _ =>
      exact ⟨by simp [SymVal.hasLoans], by simp [SymVal.hasBorrows]⟩
    | fnDef _ | tuple _ | variant _ _ _ _ | array _ _ | slice _ _ | box _
    | boxDerefPtr _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ =>
      rw [valMatchesErasedTy.eq_def] at hm; simp at hm
    | loanMut _ _ | loanShr _ _ | ignored _ | symB _ _ => simp at hl
  | sym _ _ => simp [SymVal.hasLoans, SymVal.hasBorrows]
  | tuple _ | variant _ | array _ => rw [valMatchesErasedTy.eq_def] at hm; simp at hm

theorem scalar_refreshCopyVal_noLoansOrBorrows {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
    {v v_copy : SymVal} {s : ScalarTy} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
    (hr : RefreshCopyVal krate ctx Ω v v_copy newSyms upd)
    (hm : valMatchesErasedTy krate opaqueAdts v (.scalar s) = true) :
    v_copy.hasLoans = false ∧ v_copy.hasBorrows = false :=
  let ⟨_, _, _, hr'⟩ := hr; scalar_refreshCopyValRange_noLoansOrBorrows hr' hm

private theorem containsLoan_write?_hole_eq_of_noLoansOrBorrows {Ω Ω' : SymState} {h : SymHole}
    {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (ho : v_old.hasNoLoansOrBorrows = true) (hw : w.hasNoLoansOrBorrows = true) :
    ∀ ℓ, Ω'.containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  obtain ⟨ho_ml, ho_sl, ho_mb, ho_sb, ho_rb, _⟩ := SymVal.hasNoLoansOrBorrows_true_imp v_old ho
  obtain ⟨hw_ml, hw_sl, hw_mb, hw_sb, hw_rb, _⟩ := SymVal.hasNoLoansOrBorrows_true_imp w hw
  have habs := SymHole.write?_abs_eq hwrite
  have hstat := SymHole.write?_staticLoans_eq hwrite
  have hml : ∀ ℓ, Ω'.allMutLoans.count ℓ = Ω.allMutLoans.count ℓ := fun ℓ => by
    have hb := cntWrite?_hole_count_bal hread hwrite LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
      (fun C x => by have h1 := count_mutLoansInVal_plug C x ℓ; have h2 := count_mutLoansInVal_plug C v_old ℓ; omega)
    rw [ho_ml, hw_ml, List.count_nil] at hb
    rw [count_allMutLoans_eq, count_allMutLoans_eq, habs]; omega
  have hsl : ∀ ℓ, Ω'.allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    have hb := cntWrite?_hole_count_bal hread hwrite LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
      (fun C x => by have h1 := count_shrLoansInVal_plug C x ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ; omega)
    rw [ho_sl, hw_sl, List.count_nil] at hb
    rw [count_allShrLoans_eq, count_allShrLoans_eq, habs, hstat]; omega
  have hmb : ∀ ℓ, Ω'.allMutBorrows.count ℓ = Ω.allMutBorrows.count ℓ := fun ℓ => by
    have hb := cntWrite?_hole_count_bal hread hwrite LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl)
      (fun C x => by have h1 := count_mutBorrowsInVal_plug C x ℓ; have h2 := count_mutBorrowsInVal_plug C v_old ℓ; omega)
    rw [ho_mb, hw_mb, List.count_nil] at hb
    rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, habs]; omega
  have hsrb : ∀ ℓ, Ω'.allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := fun ℓ => by
    have hb := cntWrite?_hole_count_bal hread hwrite (fun s => s.shrBorrows ++ s.resBorrows)
      (fun x => shrBorrowsInVal x ++ resBorrowsInVal x) ℓ (fun _ => rfl)
      (fun C x => by
        have h1 := count_shrBorrowsInVal_plug C x ℓ; have h2 := count_resBorrowsInVal_plug C x ℓ
        have h3 := count_shrBorrowsInVal_plug C v_old ℓ; have h4 := count_resBorrowsInVal_plug C v_old ℓ
        simp only [List.count_append] at *; omega)
    rw [ho_sb, ho_rb, hw_sb, hw_rb, List.append_nil, List.count_nil] at hb
    rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq, habs]; omega
  have hcb_iff : ∀ (S : SymState) (ℓ : LLBC.Loan),
      S.containsBorrowShrRes ℓ ↔ 1 ≤ S.allShrResBorrows.count ℓ := fun S ℓ => by
    rw [count_allShrResBorrows_eq]
    constructor
    · rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hAc⟩)
      · have hm : ℓ ∈ S.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows) :=
          List.mem_flatMap.mpr ⟨(x, .live v), (S.getLocal?_eq_some_iff_mem_toList x _).mp hx,
            List.mem_append.mpr ((mem_shrOrResBorrowsInVal_iff ℓ v).mpr hv)⟩
        have := List.count_pos_iff.mpr hm; omega
      · have hm : ℓ ∈ S.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2) :=
          List.mem_flatMap.mpr ⟨(u, v), (S.getAnon?_eq_some_iff_mem_toList u v).mp hu,
            List.mem_append.mpr ((mem_shrOrResBorrowsInVal_iff ℓ v).mpr hv)⟩
        have := List.count_pos_iff.mpr hm; omega
      · have hm : ℓ ∈ S.abs.flatMap (fun A => shrBorrowsInAbs A ++ resBorrowsInAbs A) :=
          List.mem_flatMap.mpr ⟨A, hA, List.count_pos_iff.mp ((cntRegionAbs_containsBorrowShrRes_iff A ℓ).mp hAc)⟩
        have := List.count_pos_iff.mpr hm; omega
    · intro hp
      by_cases h1 : 1 ≤ (S.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ
      · obtain ⟨⟨x, s⟩, hm, ha⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h1)
        cases s with
        | dead _ => simp [LocalSlot.shrBorrows, LocalSlot.resBorrows] at ha
        | live v => exact Or.inl ⟨x, v, (S.getLocal?_eq_some_iff_mem_toList x _).mpr hm, (mem_shrOrResBorrowsInVal_iff ℓ v).mp (List.mem_append.mp ha)⟩
      · by_cases h2 : 1 ≤ (S.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ
        · obtain ⟨⟨u, v⟩, hm, ha⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h2)
          exact Or.inr (Or.inl ⟨u, v, (S.getAnon?_eq_some_iff_mem_toList u v).mpr hm, (mem_shrOrResBorrowsInVal_iff ℓ v).mp (List.mem_append.mp ha)⟩)
        · have h3 : 1 ≤ (S.abs.flatMap (fun A => shrBorrowsInAbs A ++ resBorrowsInAbs A)).count ℓ := by omega
          obtain ⟨A, hA, ha⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h3)
          exact Or.inr (Or.inr ⟨A, hA, (cntRegionAbs_containsBorrowShrRes_iff A ℓ).mpr (List.count_pos_iff.mpr ha)⟩)
  intro ℓ
  rw [Ω'.containsLoan_iff_five ℓ, Ω.containsLoan_iff_five ℓ,
    ← mem_allMutLoans_iff_containsLoanMut Ω' ℓ, ← mem_allMutLoans_iff_containsLoanMut Ω ℓ,
    ← mem_allShrLoans_iff_containsLoanShr Ω' ℓ, ← mem_allShrLoans_iff_containsLoanShr Ω ℓ,
    ← mem_allMutBorrows_iff_containsBorrowMut Ω' ℓ, ← mem_allMutBorrows_iff_containsBorrowMut Ω ℓ,
    ← List.count_pos_iff, ← List.count_pos_iff, ← List.count_pos_iff,
    ← List.count_pos_iff, ← List.count_pos_iff, ← List.count_pos_iff,
    hcb_iff Ω' ℓ, hcb_iff Ω ℓ, hml ℓ, hsl ℓ, hmb ℓ, hsrb ℓ]

private theorem stateWFWithPending_evalRangeAt {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} :
    ∀ n : Nat,
      (∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {pending : List SymVal} {pl sp it},
        EvalPlaceExprAtRange krate ctx sglob opaqueAdts n s₀ s₁ Ω pl sp Ω' it →
        StateWFWithPending krate opaqueAdts ext Ω pending →
        StateWFWithPending krate opaqueAdts ext Ω' pending ∧
        ∀ ℓ, Ω'.containsLoan ℓ ↔ Ω.containsLoan ℓ) ∧
      (∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {pending : List SymVal} {op v τ s it},
        EvalOperandAtRange krate opaqueAdts ctx sglob n s₀ s₁ Ω op v τ Ω' it →
        τ = .scalar s →
        StateWFWithPending krate opaqueAdts ext Ω pending →
        StateWFWithPending krate opaqueAdts ext Ω' pending ∧ v.hasLoans = false ∧ v.hasBorrows = false ∧
        ∀ ℓ, Ω'.containsLoan ℓ ↔ Ω.containsLoan ℓ)
  | 0 => ⟨(fun h => by cases h), (fun {s₀ s₁ Ω Ω' pending op v τ s it} h hτ hwf => by
      cases h with
      | copy _ hexpr _ _ _ _ _ _ _ _ _ _ => cases hexpr
      | copyStatic hexpr _ _ _ _ _ _ _ _ => cases hexpr
      | copyDynStatic hexpr _ _ _ _ _ _ _ _ => cases hexpr
      | move _ hexpr _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hexpr
      | constBool _ _ _ | constUInt _ _ _ _ _ _ | constSInt _ _ _ _ _ _ | constChar _ _ _ =>
        exact ⟨hwf, by simp [SymVal.hasLoans], by simp [SymVal.hasBorrows], fun _ => Iff.rfl⟩
      | constFn _ _ _ _ _ | constUnit _ _ | constRefGlobal _ _ _ _ _ _ _ => cases hτ
      | constStr _ _ _ _ _ _ _ _ _ => cases hτ)⟩
  | n + 1 =>
    have hPlace : ∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {pending : List SymVal} {pl sp it},
        EvalPlaceExprAtRange krate ctx sglob opaqueAdts (n + 1) s₀ s₁ Ω pl sp Ω' it →
        StateWFWithPending krate opaqueAdts ext Ω pending →
        StateWFWithPending krate opaqueAdts ext Ω' pending ∧
        ∀ ℓ, Ω'.containsLoan ℓ ↔ Ω.containsLoan ℓ := by
      intro s₀ s₁ Ω Ω' pending pl sp it hpl hwf
      induction hpl with
      | «local» _ _ _ _ | global _ _ _ _ _ => exact ⟨hwf, fun _ => Iff.rfl⟩
      | deref _ _ _ _ _ ih | field _ _ _ _ _ _ _ ih | ptrMetadata _ _ _ _ _ ih => exact ih hwf
      | index _ hidx _ ih =>
        obtain ⟨h1, hl1⟩ := ih hwf
        have hop_n : EvalOperandAtRange krate opaqueAdts ctx sglob n _ _ _ _ _ (.scalar (.Integer (.Unsigned .Usize))) _ _ := hidx
        obtain ⟨h2, _, _, hl2⟩ := (@stateWFWithPending_evalRangeAt Eff krate opaqueAdts fd ctx sglob ext n).2 hop_n rfl h1
        exact ⟨h2, fun ℓ => (hl2 ℓ).trans (hl1 ℓ)⟩
      | subslice _ hfrom hto _ _ ih =>
        obtain ⟨h1, hl1⟩ := ih hwf
        obtain ⟨h2, _, _, hl2⟩ := (@stateWFWithPending_evalRangeAt Eff krate opaqueAdts fd ctx sglob ext n).2 hfrom rfl h1
        obtain ⟨h3, _, _, hl3⟩ := (@stateWFWithPending_evalRangeAt Eff krate opaqueAdts fd ctx sglob ext n).2 hto rfl h2
        exact ⟨h3, fun ℓ => (hl3 ℓ).trans ((hl2 ℓ).trans (hl1 ℓ))⟩
    ⟨hPlace, (fun {s₀ s₁ Ω Ω' pending op v τ s it} hop hτ hwf => by
      cases hop with
      | copy _ hexpr _ _ hread _ _ _ _ _ hrefresh _ =>
        obtain ⟨hwf₁, hl₁⟩ := hPlace hexpr hwf
        cases hread with
        | hole _ _ _ hm =>
          rw [hτ] at hm
          have hm' := scalar_refreshCopyValRange_noLoansOrBorrows hrefresh (by simpa [semValMatchesErasedTy] using hm)
          exact ⟨hwf₁, hm'.1, hm'.2, hl₁⟩
        | staticLoan _ _ _ _ hm _ =>
          rw [hτ] at hm
          exact ⟨hwf₁, (scalar_refreshCopyValRange_noLoansOrBorrows hrefresh hm).1,
            (scalar_refreshCopyValRange_noLoansOrBorrows hrefresh hm).2, hl₁⟩
        | globalBase _ hm _ =>
          rw [hτ] at hm
          exact ⟨hwf₁, (scalar_refreshCopyValRange_noLoansOrBorrows hrefresh hm).1,
            (scalar_refreshCopyValRange_noLoansOrBorrows hrefresh hm).2, hl₁⟩
      | copyStatic hexpr _ _ _ _ _ _ _ _ =>
        obtain ⟨hwf₁, hl₁⟩ := hPlace hexpr hwf
        exact ⟨hwf₁, by simp [SymVal.hasLoans], by simp [SymVal.hasBorrows], hl₁⟩
      | copyDynStatic hexpr _ _ _ _ _ _ _ _ =>
        obtain ⟨hwf₁, hl₁⟩ := hPlace hexpr hwf
        exact ⟨hwf₁, by simp [SymVal.hasLoans], by simp [SymVal.hasBorrows], hl₁⟩
      | move _ hexpr _ _ _ _ hread hnoLoans _ _ _ _ htym hwrite _ =>
        obtain ⟨hwf₁, hl₁⟩ := hPlace hexpr hwf
        subst hτ
        have hrp := pushPendingAnons_read?_hole hread pending
        have hvWF := PartialStateWF_read?_hole hwf₁.partialWF hrp
        have hnlb := SymVal.scalar_valMatches_hasNoLoansOrBorrows hvWF hnoLoans
          (by simpa [semValMatchesErasedTy] using htym)
        have ho : v.hasNoLoansOrBorrows = true := by simp [SymVal.hasNoLoansOrBorrows, hnlb.1, hnlb.2]
        have hw : (SymVal.bot (.scalar s)).hasNoLoansOrBorrows = true := by simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]
        have hl_move := containsLoan_write?_hole_eq_of_noLoansOrBorrows hread hwrite ho hw
        exact ⟨(hwf₁.hole_move_out hread hwrite).drop_noBorrows hnlb.1 hnlb.2, hnlb.1, hnlb.2, fun ℓ => (hl_move ℓ).trans (hl₁ ℓ)⟩
      | constBool _ _ _ | constUInt _ _ _ _ _ _ | constSInt _ _ _ _ _ _ | constChar _ _ _ =>
        exact ⟨hwf, by simp [SymVal.hasLoans], by simp [SymVal.hasBorrows], fun _ => Iff.rfl⟩
      | constFn _ _ _ _ _ | constUnit _ _ | constRefGlobal _ _ _ _ _ _ _ => cases hτ
      | constStr _ _ _ _ _ _ _ _ _ => cases hτ)⟩

theorem StateWFWithPending.evalPlaceExprRange {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {s₀ s₁ : SymId} {Ω Ω' : SymState} {pending : List SymVal} {pl sp it}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (h : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω' it) :
    StateWFWithPending krate opaqueAdts ext Ω' pending :=
  let ⟨n, hn⟩ := h; ((stateWFWithPending_evalRangeAt n).1 hn hwf).1

theorem StateWFWithPending.evalPlaceExpr {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {pending : List SymVal} {pl sp it}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (h : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω' it) :
    StateWFWithPending krate opaqueAdts ext Ω' pending :=
  let ⟨_, _, _, hr⟩ := h; hwf.evalPlaceExprRange hr

theorem EvalPlaceExprRange.containsLoan_iff {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {s₀ s₁ : SymId} {Ω Ω' : SymState} {pl sp it}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (h : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω' it) (ℓ : LLBC.Loan) :
    Ω'.containsLoan ℓ ↔ Ω.containsLoan ℓ :=
  let ⟨n, hn⟩ := h; ((stateWFWithPending_evalRangeAt n).1 hn (pending := []) hwf).2 ℓ

theorem EvalPlaceExpr.containsLoan_iff {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {pl sp it}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (h : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω' it) (ℓ : LLBC.Loan) :
    Ω'.containsLoan ℓ ↔ Ω.containsLoan ℓ :=
  let ⟨_, _, _, hr⟩ := h; hr.containsLoan_iff hwf ℓ

theorem StateWF.evalPlaceExpr {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {pl sp it}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (h : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω' it) :
    StateWF krate opaqueAdts ext Ω' :=
  StateWFWithPending.evalPlaceExpr (pending := []) hwf h

theorem StateWFWithPending.evalOperandRange_scalar {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {s₀ s₁ : SymId} {Ω Ω' : SymState} {pending : List SymVal} {op v s it}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (h : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op v (.scalar s) Ω' it) :
    StateWFWithPending krate opaqueAdts ext Ω' pending ∧ v.hasLoans = false ∧ v.hasBorrows = false :=
  let ⟨n, hn⟩ := h
  have hr := (stateWFWithPending_evalRangeAt n).2 hn rfl hwf
  ⟨hr.1, hr.2.1, hr.2.2.1⟩

theorem StateWFWithPending.evalOperand_scalar {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {pending : List SymVal} {op v s it}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (h : EvalOperand krate opaqueAdts ctx sglob Ω op v (.scalar s) Ω' it) :
    StateWFWithPending krate opaqueAdts ext Ω' pending ∧ v.hasLoans = false ∧ v.hasBorrows = false :=
  let ⟨_, _, _, hr⟩ := h; hwf.evalOperandRange_scalar hr

theorem StateWF.evalOperand_scalar {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {op v s it}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (h : EvalOperand krate opaqueAdts ctx sglob Ω op v (.scalar s) Ω' it) :
    StateWF krate opaqueAdts ext Ω' ∧ v.hasLoans = false ∧ v.hasBorrows = false :=
  StateWFWithPending.evalOperand_scalar (pending := []) hwf h

/-- Minimal WF side-conditions for `EvalOperand` pushing into `pending` (trivial for `.move`/`.const*`
    and local/heap `.copy` with `pending = []`). -/
def EvalOperandWFHyp (krate : Crate) (ext : ExtSigEnv) (Ω_out : SymState)
    (pending : List SymVal) (op : Operand) (v : SymVal) : Prop :=
  match op with
  | .Copy _ =>
    (∀ σ ∈ symsInVal v, ∀ w ∈ pending, w.containsSym σ = false) ∧
    (∀ sp t, ResolvePlaceRead Ω_out sp t → (¬ ∃ h, t = .symHole h) →
      ValWF krate false v ∧ ∀ ℓ ∈ shrBorrowsInVal v, Ω_out.containsLoanShr ℓ ∧ ℓ ∉ ext.shrLoans)
  | _ => True

private theorem symFresh_pushPendingAnons {Ω : SymState} {pending : List SymVal} {σ : SymId}
    (hfΩ : Ω.SymFresh σ) (hpend : ∀ w ∈ pending, w.containsSym σ = false) :
    ¬ (pushPendingAnons Ω pending).containsValSym σ := by
  intro hcon
  have hsym : (pushPendingAnons Ω pending).containsSym σ := SymState.containsValSym_imp_containsSym hcon
  rcases hsym with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hAc⟩
  · rw [pushPendingAnons_getLocal?] at hx; exact hfΩ (Or.inl ⟨x, v, hx, hv⟩)
  · rcases (pushPendingAnons_exists_anon_iff Ω pending v).mp ⟨u, hu⟩ with ⟨u₀, hu₀⟩ | hw
    · exact hfΩ (Or.inr (Or.inl ⟨u₀, v, hu₀, hv⟩))
    · simp [hpend v hw] at hv
  · rw [pushPendingAnons_abs] at hA; exact hfΩ (Or.inr (Or.inr ⟨A, hA, hAc⟩))

private theorem shrBacked_from_hole_read {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {pending : List SymVal}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    {h : SymHole} {v_raw : SymVal} (hread : h.read? Ω = some v_raw) :
    ∀ ℓ ∈ shrBorrowsInVal v_raw, (pushPendingAnons Ω pending).containsLoanShr ℓ ∧ ℓ ∉ ext.shrLoans := by
  intro ℓ hm
  have hrp := pushPendingAnons_read?_hole hread pending
  have hres := srelWF_hole_read?_contains_env hrp (SymVal.containsBorrowShrRes ℓ)
    (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ
    (fun w => by simp [List.mem_append, mem_shrOrResBorrowsInVal_iff])
    (fun C hm' => (List.mem_append.mp hm').elim
      (fun h1 => List.mem_append_left _ ((mem_shrBorrowsInVal_plug C v_raw ℓ).mpr (Or.inr h1)))
      (fun h2 => List.mem_append_right _ ((mem_resBorrowsInVal_plug C v_raw ℓ).mpr (Or.inr h2))))
    ((mem_shrOrResBorrowsInVal_iff ℓ v_raw).mp (Or.inl hm))
  have hnot : ℓ ∉ ext.shrLoans := fun hl => by
    have hno := hwf.countingWF.shrBacked.extShrNotOutside ℓ hl
    rcases hres with ⟨x, w, hx, hcw⟩ | ⟨u, w, hu, hcw⟩
    · exact hno.1 ⟨x, w, hx, hcw⟩
    · exact hno.2.1 ⟨u, w, hu, hcw⟩
  have hpos : 1 ≤ (pushPendingAnons Ω pending).allShrResBorrows.count ℓ := by
    rw [count_allShrResBorrows_eq]
    rcases hres with ⟨x, w, hx, hcw⟩ | ⟨u, w, hu, hcw⟩
    · have hmem : ℓ ∈ (pushPendingAnons Ω pending).locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows) :=
        List.mem_flatMap.mpr ⟨(x, .live w), ((pushPendingAnons Ω pending).getLocal?_eq_some_iff_mem_toList x _).mp hx,
          (List.mem_append).mpr ((mem_shrOrResBorrowsInVal_iff ℓ w).mpr hcw)⟩
      have := List.count_pos_iff.mpr hmem; omega
    · have hmem : ℓ ∈ (pushPendingAnons Ω pending).anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2) :=
        List.mem_flatMap.mpr ⟨(u, w), ((pushPendingAnons Ω pending).getAnon?_eq_some_iff_mem_toList u w).mp hu,
          (List.mem_append).mpr ((mem_shrOrResBorrowsInVal_iff ℓ w).mpr hcw)⟩
      have := List.count_pos_iff.mpr hmem; omega
  have hback := (shrBorrowsBacked_backed_iff_count ext.shrLoans _).mp hwf.countingWF.shrBacked.backed ℓ hpos
  have hc0 : ext.shrLoans.count ℓ = 0 := List.count_eq_zero.mpr hnot
  have hcon : (pushPendingAnons Ω pending).containsLoanShr ℓ :=
    (mem_allShrLoans_iff_containsLoanShr _ ℓ).mp (List.count_pos_iff.mp (by omega))
  exact ⟨hcon, hnot⟩

private theorem ext_shr_not_of_staticLoan {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {ℓ : LLBC.Loan} {ty : SymTy}
    (hwf : StateWF krate opaqueAdts ext Ω) (hstat : Ω.getStaticLoan? ℓ = some ty) :
    ℓ ∉ ext.shrLoans := fun hl =>
  hwf.countingWF.shrBacked.extShrDisjShr ℓ hl (Or.inr (Or.inr (Or.inl (by simp [hstat]))))

theorem StateWFWithPending.evalOperandRange {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {s₀ s₁ : SymId} {Ω Ω' : SymState} {pending : List SymVal} {op v τ it}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op v τ Ω' it)
    (hhyp : EvalOperandWFHyp krate ext Ω' pending op v) :
    StateWFWithPending krate opaqueAdts ext Ω' (pending ++ [v]) := by
  rcases hop with ⟨n, hn⟩
  refine EvalOperandWithRange.rec
    (motive := fun _ Ω op v τ Ω' _ _ =>
      StateWFWithPending krate opaqueAdts ext Ω pending →
      EvalOperandWFHyp krate ext Ω' pending op v →
      StateWFWithPending krate opaqueAdts ext Ω' (pending ++ [v]))
    (fun {s_pl s₁ Ω Ω_pl pl sp it_pl t v v_copy τ newSyms upd} valOf hexpr hbounds hres hread htyPl
        hnoLoans hnoMut hnoBot hcopyTy hrefresh hval hwf hhyp => by
      dsimp only [EvalOperandWFHyp] at hhyp
      have hwf₁ := hwf.evalPlaceExprRange ⟨n, hexpr⟩
      obtain ⟨hsy, hnd, hfr, hnl, hnm, hsb, hsh, hwfv⟩ := refreshCopyValRange_props hrefresh
      refine hwf₁.push_copy ?_ hnl hnm hsb (hsy ▸ hnd)
        (fun σ hm => symFresh_pushPendingAnons (hfr σ (hsy ▸ hm)) (hhyp.1 σ (hsy ▸ hm))) ?_
      · by_cases hhole : ∃ h, t = .symHole h
        · obtain ⟨h, rfl⟩ := hhole
          cases hread with
          | hole _ hr hs _ =>
            have hv_raw := PartialStateWF_read?_hole hwf₁.partialWF (pushPendingAnons_read?_hole hr pending)
            exact hwfv (hs ▸ hv_raw.stripLoans)
        · exact (hhyp.2 sp t hres hhole).1
      · by_cases hhole : ∃ h, t = .symHole h
        · obtain ⟨h, rfl⟩ := hhole
          cases hread with
          | hole _ hr hs _ =>
            intro ℓ hm
            rw [hsh, ← hs, shrBorrowsInVal_stripLoans] at hm
            exact shrBacked_from_hole_read hwf₁ hr ℓ hm
        · exact fun ℓ hm => ⟨pushPendingAnons_containsLoanShr ((hhyp.2 sp t hres hhole).2 ℓ hm).1 pending,
            ((hhyp.2 sp t hres hhole).2 ℓ hm).2⟩)
    (fun {s_pl s₁ Ω Ω_pl pl sp it_pl t gid entry σ_new} hexpr hbounds hres ht hsglob htyPl hcopyTy hfresh _ hwf hhyp => by
      dsimp only [EvalOperandWFHyp] at hhyp
      have hwf₁ := hwf.evalPlaceExprRange ⟨n, hexpr⟩
      exact hwf₁.push_copy (ValWF.sym _ _)
        (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_sym]; simp)
        (fun σ hm => by
          rw [symsInVal_sym, List.mem_singleton] at hm
          rw [hm]; exact symFresh_pushPendingAnons hfresh (hhyp.1 σ_new (by simp [symsInVal_sym])))
        (fun _ hm => by rw [shrBorrowsInVal_leaf _ trivial] at hm; cases hm))
    (fun {s_pl s₁ Ω Ω_pl pl sp it_pl ℓ ty σ_new} hexpr hbounds hres hstat hnotGlob htyPl hcopyTy hfresh _ hwf hhyp => by
      dsimp only [EvalOperandWFHyp] at hhyp
      have hwf₁ := hwf.evalPlaceExprRange ⟨n, hexpr⟩
      exact hwf₁.push_copy (ValWF.sym _ _)
        (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_sym]; simp)
        (fun σ hm => by
          rw [symsInVal_sym, List.mem_singleton] at hm
          rw [hm]; exact symFresh_pushPendingAnons hfresh (hhyp.1 σ_new (by simp [symsInVal_sym])))
        (fun _ hm => by rw [shrBorrowsInVal_leaf _ trivial] at hm; cases hm))
    (fun {s₁ Ω Ω_pl Ω' pl sp it_pl h v τ} valOf hexpr hbounds hres hbox hnotInShr hread hnoLoans hnoBot hnoIgn _
        hty htym hwrite hval hwf _ =>
      (hwf.evalPlaceExprRange ⟨n, hexpr⟩).hole_move_out hread hwrite)
    (fun {s₁} _ {Ω} b ty _ hwf _ =>
      hwf.push_copy (ValWF.bool b) (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_leaf _ trivial]; exact .nil)
        (fun _ hm => by rw [symsInVal_leaf _ trivial] at hm; cases hm)
        (fun _ hm => by rw [shrBorrowsInVal_leaf _ trivial] at hm; cases hm))
    (fun {s₁} _ {Ω} uty m ty u hu hwf _ =>
      hwf.push_copy (ValWF.int _ _) (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_leaf _ trivial]; exact .nil)
        (fun _ hm => by rw [symsInVal_leaf _ trivial] at hm; cases hm)
        (fun _ hm => by rw [shrBorrowsInVal_leaf _ trivial] at hm; cases hm))
    (fun {s₁} _ {Ω} ity m ty i hi hwf _ =>
      hwf.push_copy (ValWF.int _ _) (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_leaf _ trivial]; exact .nil)
        (fun _ hm => by rw [symsInVal_leaf _ trivial] at hm; cases hm)
        (fun _ hm => by rw [shrBorrowsInVal_leaf _ trivial] at hm; cases hm))
    (fun {s₁} _ {Ω} c ty _ hwf _ =>
      hwf.push_copy (ValWF.char c) (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_leaf _ trivial]; exact .nil)
        (fun _ hm => by rw [symsInVal_leaf _ trivial] at hm; cases hm)
        (fun _ hm => by rw [shrBorrowsInVal_leaf _ trivial] at hm; cases hm))
    (fun {s₁} _ {Ω} fp ty rs heq hwf _ =>
      hwf.push_copy (ValWF.fnDef fp.erase) (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_leaf _ trivial]; exact .nil)
        (fun _ hm => by rw [symsInVal_leaf _ trivial] at hm; cases hm)
        (fun _ hm => by rw [shrBorrowsInVal_leaf _ trivial] at hm; cases hm))
    (fun {s₁} _ {Ω} ty hwf _ =>
      hwf.push_copy ((ValWF.tuple_iff _).mpr (fun _ hm => by cases hm))
        (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (fun σ ρ => by rw [symVal_countSymBRegion_tuple]; rfl)
        (by simp [symsInVal, collectInVal_tuple])
        (fun _ hm => by simp [symsInVal, collectInVal_tuple] at hm)
        (fun _ hm => by simp [shrBorrowsInVal, collectInVal_tuple] at hm))
    (fun {s₁} _ {Ω} gid gs ty entry hsglob hstat hwf _ =>
      hwf.push_copy (ValWF.borrowShr _ _)
        (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_leaf _ trivial]; exact .nil)
        (fun _ hm => by rw [symsInVal_leaf _ trivial] at hm; cases hm)
        (fun ℓ' hm => by
          rw [shrBorrowsInVal_borrowShr, List.mem_singleton] at hm
          subst hm
          have hst' : (pushPendingAnons Ω pending).getStaticLoan? entry.loanId = some entry.symTy := by
            rw [pushPendingAnons_getStaticLoan?]; exact hstat
          exact ⟨Or.inr (Or.inr (Or.inl (by simp [hst']))), ext_shr_not_of_staticLoan hwf hst'⟩))
    (fun {s₁} _ {Ω} s ty ℓ_s {gid entry} hsglob hloan hty hstat hbytes hwf _ =>
      hwf.push_copy (ValWF.borrowShr _ _)
        (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_leaf _ trivial]; exact .nil)
        (fun _ hm => by rw [symsInVal_leaf _ trivial] at hm; cases hm)
        (fun ℓ' hm => by
          rw [shrBorrowsInVal_borrowShr, List.mem_singleton] at hm
          have hst' : (pushPendingAnons Ω pending).getStaticLoan? ℓ_s = some (.slice (.scalar (.Integer (.Unsigned .U8)))) := by
            rw [pushPendingAnons_getStaticLoan?]; exact hstat
          rw [hm]
          exact ⟨Or.inr (Or.inr (Or.inl (by simp [hst']))), ext_shr_not_of_staticLoan hwf hst'⟩))
    hn hwf hhyp

theorem StateWFWithPending.evalOperand {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {pending : List SymVal} {op v τ it}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (hop : EvalOperand krate opaqueAdts ctx sglob Ω op v τ Ω' it)
    (hhyp : EvalOperandWFHyp krate ext Ω' pending op v) :
    StateWFWithPending krate opaqueAdts ext Ω' (pending ++ [v]) :=
  let ⟨_, _, _, hr⟩ := hop; hwf.evalOperandRange hr hhyp

/-- Minimal WF side-conditions for left-to-right `EvalOperands` pushing into `pending`. -/
inductive EvalOperandsWFHyp {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (ext : ExtSigEnv) :
    List SymVal → SymState → List Operand → List SymVal → SymState → Prop where
  | nil (pending : List SymVal) (Ω : SymState) :
      EvalOperandsWFHyp krate opaqueAdts ctx sglob ext pending Ω [] [] Ω
  | single {pending : List SymVal} {Ω Ω₁ : SymState} {op : Operand} {v : SymVal}
      (hop : EvalOperandWFHyp krate ext Ω₁ pending op v) :
      EvalOperandsWFHyp krate opaqueAdts ctx sglob ext pending Ω [op] [v] Ω₁
  | cons {pending : List SymVal} {Ω Ω₂ : SymState} {op₁ op₂ : Operand} {ops : List Operand}
      {v₁ v₂ : SymVal} {vs : List SymVal}
      (hhd : ∀ {Ω₁ τ₁ it₁}, EvalOperand krate opaqueAdts ctx sglob Ω op₁ v₁ τ₁ Ω₁ it₁ →
        EvalOperandWFHyp krate ext Ω₁ pending op₁ v₁)
      (htl : ∀ {Ω₁ τ₁ it₁}, EvalOperand krate opaqueAdts ctx sglob Ω op₁ v₁ τ₁ Ω₁ it₁ →
        EvalOperandsWFHyp krate opaqueAdts ctx sglob ext (pending ++ [v₁]) Ω₁ (op₂ :: ops) (v₂ :: vs) Ω₂) :
      EvalOperandsWFHyp krate opaqueAdts ctx sglob ext pending Ω (op₁ :: op₂ :: ops) (v₁ :: v₂ :: vs) Ω₂

private theorem listMaxNat_lt_of_forall {k : Nat} (hk : 0 < k) :
    ∀ xs : List Nat, (∀ x ∈ xs, x < k) → listMaxNat xs < k
  | [], _ => hk
  | x :: xs, hx =>
    Nat.max_lt.mpr ⟨hx x (.head _), listMaxNat_lt_of_forall hk xs fun y hy => hx y (.tail _ hy)⟩

private theorem symHole_write?_bot_freshSym_le {Ω Ω' : SymState} {h : SymHole} {v_old : SymVal} {ty : SymTy}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω (.bot ty) = some Ω') :
    Ω'.freshSym ≤ Ω.freshSym := by
  have habs := SymHole.write?_abs_eq hwrite
  refine listMaxNat_lt_of_forall (Nat.succ_pos _) _ fun σ hm => Ω.freshSym_gt_allSyms σ ?_
  have hcnt_pos : 1 ≤ Ω'.allSyms.count σ := List.count_pos_iff.mpr hm
  have hbal := cntWrite?_hole_count_bal hread hwrite LocalSlot.syms symsInVal σ (fun _ => rfl)
    (fun C v => by have h1 := count_symsInVal_plug C v σ; have h2 := count_symsInVal_plug C v_old σ; omega)
  have hbot0 : (symsInVal (.bot ty)).count σ = 0 := by rw [symsInVal_leaf _ trivial]; rfl
  simp only [SymState.allSyms, List.count_append, habs] at hcnt_pos
  have hpos : 1 ≤ Ω.allSyms.count σ := by
    simp only [SymState.allSyms, List.count_append]; omega
  exact List.count_pos_iff.mp hpos

private theorem evalRangeAt_freshSym_le {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} :
    ∀ n : Nat,
      (∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {pl sp it},
        EvalPlaceExprAtRange krate ctx sglob opaqueAdts n s₀ s₁ Ω pl sp Ω' it → Ω'.freshSym ≤ Ω.freshSym) ∧
      (∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {op v τ it},
        EvalOperandAtRange krate opaqueAdts ctx sglob n s₀ s₁ Ω op v τ Ω' it → Ω'.freshSym ≤ Ω.freshSym)
  | 0 => ⟨(fun h => by cases h), (fun {s₀ s₁ Ω Ω' op v τ it} h => by
      cases h with
      | copy _ hexpr | copyStatic hexpr | copyDynStatic hexpr | move _ hexpr => cases hexpr
      | _ => exact Nat.le_refl _)⟩
  | n + 1 =>
    have hPlace : ∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {pl sp it},
        EvalPlaceExprAtRange krate ctx sglob opaqueAdts (n + 1) s₀ s₁ Ω pl sp Ω' it → Ω'.freshSym ≤ Ω.freshSym := by
      intro s₀ s₁ Ω Ω' pl sp it hpl
      induction hpl with
      | «local» _ _ _ _ | global _ _ _ _ _ => exact Nat.le_refl _
      | deref _ _ _ _ _ ih | field _ _ _ _ _ _ _ ih | ptrMetadata _ _ _ _ _ ih => exact ih
      | index _ hidx _ ih =>
        exact Nat.le_trans ((evalRangeAt_freshSym_le n).2 hidx) ih
      | subslice _ hfrom hto _ _ ih =>
        exact Nat.le_trans ((evalRangeAt_freshSym_le n).2 hto) (Nat.le_trans ((evalRangeAt_freshSym_le n).2 hfrom) ih)
    ⟨hPlace, (fun {s₀ s₁ Ω Ω' op v τ it} hop => by
      cases hop with
      | copy _ hexpr | copyStatic hexpr | copyDynStatic hexpr => exact hPlace hexpr
      | move _ hexpr _ _ _ _ hread _ _ _ _ _ _ hwrite _ =>
        exact Nat.le_trans (symHole_write?_bot_freshSym_le hread hwrite) (hPlace hexpr)
      | _ => exact Nat.le_refl _)⟩

theorem EvalOperandRange.freshSym_le {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {op v τ it}
    (h : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op v τ Ω' it) :
    Ω'.freshSym ≤ Ω.freshSym :=
  let ⟨n, hn⟩ := h; (evalRangeAt_freshSym_le n).2 hn

theorem StateWFWithPending.evalOperandsRange {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {s₀ s₁ : SymId} {Ω Ω' : SymState} {pending : List SymVal} {ops vs τs it}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (hops : EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs τs Ω' it)
    (hhyp : EvalOperandsWFHyp krate opaqueAdts ctx sglob ext pending Ω ops vs Ω') :
    StateWFWithPending krate opaqueAdts ext Ω' (pending ++ vs) :=
  EvalOperandsRange.rec
    (motive := fun s₀ _ Ω ops vs τs Ω' it _ =>
      Ω.freshSym ≤ s₀ →
      ∀ pending,
        StateWFWithPending krate opaqueAdts ext Ω pending →
        EvalOperandsWFHyp krate opaqueAdts ctx sglob ext pending Ω ops vs Ω' →
        StateWFWithPending krate opaqueAdts ext Ω' (pending ++ vs))
    (fun _ _ _ pending hwf _ => by simpa using hwf)
    (fun {s₀ s₁ Ω Ω₁ op v τ' τ it} hop _ _ hs0 pending hwf hhyp => by
      cases hhyp with | single h1 => exact hwf.evalOperand ⟨s₀, s₁, hs0, hop⟩ h1)
    (fun {s₀ s₁ s₂ Ω Ω₁ Ω₂ op₁ op₂ ops v₁ v₂ vs τ₁' τ₁ τ₂ τs it₁ it₂} hop _ _ _ ihRest hs0 pending hwf hhyp => by
      cases hhyp with
      | cons h1 htl =>
        have hop' : EvalOperand krate opaqueAdts ctx sglob Ω op₁ v₁ τ₁' Ω₁ it₁ := ⟨s₀, s₁, hs0, hop⟩
        have hs1 : Ω₁.freshSym ≤ s₁ :=
          Nat.le_trans hop.freshSym_le (Nat.le_trans hs0 hop.le)
        simpa [List.append_assoc] using ihRest hs1 (pending ++ [v₁]) (hwf.evalOperand hop' (h1 hop')) (htl hop'))
    hops hs₀ pending hwf hhyp

theorem StateWFWithPending.evalOperands {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {pending : List SymVal} {ops vs τs it}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (hops : EvalOperands krate opaqueAdts ctx sglob Ω ops vs τs Ω' it)
    (hhyp : EvalOperandsWFHyp krate opaqueAdts ctx sglob ext pending Ω ops vs Ω') :
    StateWFWithPending krate opaqueAdts ext Ω' (pending ++ vs) :=
  let ⟨_, _, hs₀, hr⟩ := hops; hwf.evalOperandsRange hs₀ hr hhyp

/-- Minimal WF side-conditions for `EvalRval` pushing the result value into `pending`. -/
def EvalRvalWFHyp {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (ext : ExtSigEnv) (Ω_in Ω_out : SymState)
    (pending : List SymVal) (rv : Rvalue) (v : SymVal) : Prop :=
  match rv with
  | .Use op _ => EvalOperandWFHyp krate ext Ω_out pending op v
  | .Ref _ .Shared =>
    match v with
    | .borrowShr ℓ _ =>
      (Ω_in.LoanFresh ℓ → ∀ w ∈ pending, w.containsLoan ℓ = false) ∧
      (∀ sp t, ResolvePlaceRead Ω_out sp t → (¬ ∃ h, t = .symHole h) →
        Ω_out.containsLoanShr ℓ ∧ ℓ ∉ ext.shrLoans)
    | _ => True
  | .Ref _ .Mut | .Ref _ .UniqueImmutable | .Ref _ .TwoPhaseMut =>
    match v with
    | .borrowMut ℓ _ | .borrowRes ℓ _ => ∀ w ∈ pending, w.containsLoan ℓ = false
    | _ => True
  | .UnaryOp (.Cast (.Unsize _ _ _)) op =>
    match v with
    | .borrowShr ℓ (.slice elemTy) =>
      ∀ len, EvalOperandWFHyp krate ext Ω_out pending op (.borrowShr ℓ (.array elemTy len))
    | .borrowMut ℓ (.slice elemTy es) =>
      EvalOperandWFHyp krate ext Ω_out pending op (.borrowMut ℓ (.array elemTy es))
    | .borrowRes ℓ (.slice elemTy) =>
      ∀ len, EvalOperandWFHyp krate ext Ω_out pending op (.borrowRes ℓ (.array elemTy len))
    | _ => True
  | .UnaryOp _ _ | .BinaryOp _ _ _ | .Discriminant _ | .Len _ _ _ =>
    ∀ σ ∈ symsInVal v, ∀ w ∈ pending, w.containsSym σ = false
  | .Aggregate _ ops =>
    match v with
    | .tuple vs | .variant _ _ _ vs | .array _ vs =>
      EvalOperandsWFHyp krate opaqueAdts ctx sglob ext pending Ω_in ops vs Ω_out
    | _ => True
  | .Repeat op _ _ =>
    match v with
    | .array elemTy vs =>
      ∀ {v_op τ_op it_op},
        EvalOperand krate opaqueAdts ctx sglob Ω_in op v_op τ_op Ω_out it_op →
        EvalOperandWFHyp krate ext Ω_out pending op v_op ∧
        ((vs.length ≠ 1 ∨ elemTy.isCopyable krate opaqueAdts ctx = true) →
          v_op.hasLoans = false ∧ v_op.hasMutOrResBorrows = false ∧
          (∀ σ ρ, v_op.countSymBRegion σ ρ = 0) ∧
          (∀ σ ∈ symsInVal v, ∀ w ∈ pending, w.containsSym σ = false) ∧
          (∀ ℓ ∈ shrBorrowsInVal v_op, ℓ ∉ ext.shrLoans))
    | _ => True
  | _ => True

private theorem valsWF_from_pushPending {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {pending vs : List SymVal}
    (h1 : StateWFWithPending krate opaqueAdts ext Ω (pending ++ vs)) :
    ∀ w ∈ vs, ValWF krate false w := fun w hw => by
  rw [StateWFWithPending, pushPendingAnons_append] at h1
  obtain ⟨u, hu⟩ := (pushPendingAnons_exists_anon_iff (pushPendingAnons Ω pending) vs w).mpr (Or.inr hw)
  exact h1.partialWF.anonsWF u w hu

theorem StateWFWithPending.evalRvalRange {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {s₀ s₁ : SymId} {Ω Ω' : SymState} {pending : List SymVal} {rv v τ it}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (hrv : EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v τ Ω' it)
    (hhyp : EvalRvalWFHyp krate opaqueAdts ctx sglob ext Ω Ω' pending rv v) :
    StateWFWithPending krate opaqueAdts ext Ω' (pending ++ [v]) :=
  EvalRvalRange.rec
    (motive := fun _ Ω rv v τ Ω' _ _ =>
      Ω.freshSym ≤ s₀ →
      StateWFWithPending krate opaqueAdts ext Ω pending →
      EvalRvalWFHyp krate opaqueAdts ctx sglob ext Ω Ω' pending rv v →
      StateWFWithPending krate opaqueAdts ext Ω' (pending ++ [v]))
    (fun {s₁ Ω Ω' op wr v τ it} hop hs0 hwf hhyp =>
      hwf.evalOperandRange hop hhyp)
    (fun {s₁ Ω Ω₁ Ω' pl sp it_pl h v ty ρ ℓ} valOf hexpr hbounds hres hphys hnotInShr hread htyPl htym
        hnotLS hnoLoans hnoBot hnoRes hnoIgn hnoSymB hfresh hwrite hval _ hwf hhyp => by
      dsimp only [EvalRvalWFHyp] at hhyp
      have hwf₁ := hwf.evalPlaceExprRange hexpr
      have hfr₀ : Ω.LoanFresh ℓ := fun hc => hfresh (by
        let ⟨n, hn⟩ := hexpr
        exact (((stateWFWithPending_evalRangeAt n).1 hn hwf).2 ℓ).mpr hc)
      exact hwf₁.refSharedAlloc hread hnotLS hnoLoans hnoRes hnotInShr hfresh (hhyp.1 hfr₀) hwrite)
    (fun {s₁ Ω Ω₁ pl sp it_pl t ℓ snap ty ρ} valOf hexpr hbounds hres ht hread htyPl htym hval _ hwf hhyp => by
      dsimp only [EvalRvalWFHyp] at hhyp
      have hwf₁ := hwf.evalPlaceExprRange hexpr
      refine hwf₁.push_copy (ValWF.borrowShr _ _)
        (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_leaf _ trivial]; exact .nil)
        (fun _ hm => by rw [symsInVal_leaf _ trivial] at hm; cases hm)
        (fun ℓ' hm => by
          rw [shrBorrowsInVal_borrowShr, List.mem_singleton] at hm
          subst hm
          by_cases hhole : ∃ h, t = .symHole h
          · obtain ⟨h, rfl⟩ := hhole
            have hrp := pushPendingAnons_read?_hole hread pending
            have hmem := srelWF_hole_read?_contains_env hrp (SymVal.containsLoanShr ℓ') shrLoansInVal ℓ'
              (fun w => mem_shrLoansInVal_iff ℓ' w)
              (fun C hm' => (mem_shrLoansInVal_plug C (.loanShr ℓ' snap) ℓ').mpr (Or.inr hm'))
              (by simp [SymVal.containsLoanShr])
            have hcon : (pushPendingAnons Ω₁ pending).containsLoanShr ℓ' :=
              hmem.elim (fun ⟨x, w, hx, hc⟩ => Or.inl ⟨x, w, hx, hc⟩)
                (fun ⟨u, w, hu, hc⟩ => Or.inr (Or.inl ⟨u, w, hu, hc⟩))
            have hnot : ℓ' ∉ ext.shrLoans := fun hl =>
              hwf₁.countingWF.shrBacked.extShrDisjShr ℓ' hl hcon
            exact ⟨hcon, hnot⟩
          · obtain ⟨hc, hn⟩ := hhyp.2 sp t hres hhole
            exact ⟨pushPendingAnons_containsLoanShr hc pending, hn⟩))
    (fun {s₁ Ω Ω₁ pl sp it_pl gid entry} hexpr hbounds hres hsglob hstat _ hwf _ => by
      have hwf₁ := hwf.evalPlaceExprRange hexpr
      refine hwf₁.push_copy (ValWF.borrowShr _ _)
        (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_leaf _ trivial]; exact .nil)
        (fun _ hm => by rw [symsInVal_leaf _ trivial] at hm; cases hm)
        (fun ℓ' hm => by
          rw [shrBorrowsInVal_borrowShr, List.mem_singleton] at hm
          subst hm
          have hst' : (pushPendingAnons Ω₁ pending).getStaticLoan? entry.loanId = some entry.symTy := by
            rw [pushPendingAnons_getStaticLoan?]; exact hstat
          exact ⟨Or.inr (Or.inr (Or.inl (by simp [hst']))), ext_shr_not_of_staticLoan hwf₁ hst'⟩))
    (fun {s₁ Ω Ω₁ Ω' pl bk sp it_pl h v ty ρ ℓ} valOf hbk hexpr hbounds hres hbox hphys hnotInShr hread
        htyPl htym hnoLoans hnoBot hnoRes hnoIgn hfresh hwrite hval _ hwf hhyp => by
      rcases hbk with rfl | rfl <;> dsimp only [EvalRvalWFHyp] at hhyp <;>
        exact (hwf.evalPlaceExprRange hexpr).refMut hread hnoLoans hnoRes hnotInShr hfresh hhyp hwrite)
    (fun {s₁ Ω Ω₁ Ω' pl sp it_pl h v ty ρ ℓ} valOf hexpr hbounds hres hbox hphys hnotInShr hread htyPl htym
        hnotLS hnoLoans hnoBot hnoRes hnoIgn hfresh hwrite hval _ hwf hhyp => by
      dsimp only [EvalRvalWFHyp] at hhyp
      exact (hwf.evalPlaceExprRange hexpr).refTwoPhase hread hnotLS hnoLoans hnoRes hnotInShr hfresh hhyp hwrite)
    (fun {s₁ Ω Ω₁ pl bk sp it_pl t v ty} valOf hbk hexpr hbounds hres hread htyPl htym hinit hval _ hwf _ =>
      (hwf.evalPlaceExprRange hexpr).push_copy (ValWF.borrowFake _)
        (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_leaf _ trivial]; exact .nil)
        (fun _ hm => by rw [symsInVal_leaf _ trivial] at hm; cases hm)
        (fun _ hm => by rw [shrBorrowsInVal_leaf _ trivial] at hm; cases hm))
    (fun {s_op s₁ Ω Ω₁ unop op v s_in s_out σ_out it_op} hop hunop hs_eq hfresh _ _ hwf hhyp => by
      rcases hunop with rfl | ⟨m, rfl⟩ | rfl <;>
      · dsimp only [EvalRvalWFHyp] at hhyp
        have hwf₁ := (hwf.evalOperandRange_scalar hop).1
        exact hwf₁.push_copy (ValWF.sym _ _) (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
          (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_sym]; simp)
          (fun σ hm => by
            rw [symsInVal_sym, List.mem_singleton] at hm
            rw [hm]; exact symFresh_pushPendingAnons hfresh (hhyp σ_out (by simp [symsInVal_sym])))
          (fun _ hm => by rw [shrBorrowsInVal_leaf _ trivial] at hm; cases hm))
    (fun {s₁} _ {Ω kind op boxPl boxSp innerTy rk h_box inner} hkind hext hbounds hres hbox heq _ hwf _ =>
      hwf.push_copy ((ValWF.boxDerefPtr_iff _ _).mpr hres.place_isLocal)
        (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_leaf _ trivial]; exact .nil)
        (fun _ hm => by rw [symsInVal_leaf _ trivial] at hm; cases hm)
        (fun _ hm => by rw [shrBorrowsInVal_leaf _ trivial] at hm; cases hm))
    (fun {s₁ Ω Ω₁ target umeta path op ℓ ρ elemTy len it_op} hop _ _ _ hwf hhyp => by
      dsimp only [EvalRvalWFHyp] at hhyp
      have h1 := hwf.evalOperandRange hop (hhyp len)
      exact h1.repack_tail (ValWF.borrowShr _ _)
        (fun _ => by rw [mutLoansInVal_leaf _ trivial, List.flatMap_singleton, mutLoansInVal_leaf _ trivial])
        (fun _ => by rw [mutBorrowsInVal_leaf _ trivial, List.flatMap_singleton, mutBorrowsInVal_leaf _ trivial])
        (fun _ => by rw [shrLoansInVal_leaf _ trivial, List.flatMap_singleton, shrLoansInVal_leaf _ trivial])
        (fun _ => by rw [shrBorrowsInVal_borrowShr, List.flatMap_singleton, shrBorrowsInVal_borrowShr])
        (fun _ => by rw [resBorrowsInVal_leaf _ trivial, List.flatMap_singleton, resBorrowsInVal_leaf _ trivial])
        (fun _ => by rw [symsInVal_leaf _ trivial, List.flatMap_singleton, symsInVal_leaf _ trivial])
        (fun _ _ => by
          simp only [List.map_singleton, List.sum_singleton]
          rw [symVal_countSymBRegion_leaf (.borrowShr ℓ (.slice elemTy)) trivial,
            symVal_countSymBRegion_leaf (.borrowShr ℓ (.array elemTy len)) trivial]))
    (fun {s₁ Ω Ω₁ target umeta path op ℓ ρ elemTy len es it_op} hop _ _ _ hwf hhyp => by
      dsimp only [EvalRvalWFHyp] at hhyp
      have h1 := hwf.evalOperandRange hop hhyp
      have hv_arr : ValWF krate false (.borrowMut ℓ (.array elemTy es)) :=
        (valsWF_from_pushPending h1) _ (.head _)
      have hv_slc : ValWF krate false (.borrowMut ℓ (.slice elemTy es)) := by
        simpa [ValWF.borrowMut_iff, ValWF.array_iff, ValWF.slice_iff] using hv_arr
      exact h1.repack_tail hv_slc
        (fun _ => by simp [mutLoansInVal, collectInVal_borrowMut, collectInVal_slice, collectInVal_array])
        (fun _ => by simp [mutBorrowsInVal, collectInVal_borrowMut, collectInVal_slice, collectInVal_array])
        (fun _ => by simp [shrLoansInVal, collectInVal_borrowMut, collectInVal_slice, collectInVal_array])
        (fun _ => by simp [shrBorrowsInVal, collectInVal_borrowMut, collectInVal_slice, collectInVal_array])
        (fun _ => by simp [resBorrowsInVal, collectInVal_borrowMut, collectInVal_slice, collectInVal_array])
        (fun _ => by simp [symsInVal, collectInVal_borrowMut, collectInVal_slice, collectInVal_array])
        (fun σ ρ => by
          simp only [List.map_singleton, List.sum_singleton]
          rw [symVal_countSymBRegion_borrowMut, symVal_countSymBRegion_borrowMut,
            symVal_countSymBRegion_slice, symVal_countSymBRegion_array]))
    (fun {s₁ Ω Ω₁ target umeta path op ℓ ρ elemTy len it_op} hop _ _ _ hwf hhyp => by
      dsimp only [EvalRvalWFHyp] at hhyp
      have h1 := hwf.evalOperandRange hop (hhyp len)
      exact h1.repack_tail ((ValWF.borrowRes_iff ℓ (.slice elemTy)).mpr rfl)
        (fun _ => by rw [mutLoansInVal_leaf _ trivial, List.flatMap_singleton, mutLoansInVal_leaf _ trivial])
        (fun _ => by rw [mutBorrowsInVal_leaf _ trivial, List.flatMap_singleton, mutBorrowsInVal_leaf _ trivial])
        (fun _ => by rw [shrLoansInVal_leaf _ trivial, List.flatMap_singleton, shrLoansInVal_leaf _ trivial])
        (fun _ => by rw [shrBorrowsInVal_leaf _ trivial, List.flatMap_singleton, shrBorrowsInVal_leaf _ trivial])
        (fun _ => by simp [resBorrowsInVal, collectInVal])
        (fun _ => by rw [symsInVal_leaf _ trivial, List.flatMap_singleton, symsInVal_leaf _ trivial])
        (fun _ _ => by
          simp only [List.map_singleton, List.sum_singleton]
          rw [symVal_countSymBRegion_leaf (.borrowRes ℓ (.slice elemTy)) trivial,
            symVal_countSymBRegion_leaf (.borrowRes ℓ (.array elemTy len)) trivial]))
    (fun {s_l s_r s₁ Ω Ω₁ Ω₂ binop lhsOp rhsOp v_l v_r s_l_ty s_r_ty s_out σ_out it_l it_r}
        hlhs hrhs hnotChk hfresh _ _ hwf hhyp => by
      dsimp only [EvalRvalWFHyp] at hhyp
      have hwf₂ := ((hwf.evalOperandRange_scalar hlhs).1.evalOperandRange_scalar hrhs).1
      exact hwf₂.push_copy (ValWF.sym _ _) (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_sym]; simp)
        (fun σ hm => by
          rw [symsInVal_sym, List.mem_singleton] at hm
          rw [hm]; exact symFresh_pushPendingAnons hfresh (hhyp σ_out (by simp [symsInVal_sym])))
        (fun _ hm => by rw [shrBorrowsInVal_leaf _ trivial] at hm; cases hm))
    (fun {s_l s_r s₁ Ω Ω₁ Ω₂ binop lhsOp rhsOp v_l v_r ity σ_v σ_ov it_l it_r}
        hchk hlhs hrhs hfv hfov _ _ hne heqProd _ hwf hhyp => by
      dsimp only [EvalRvalWFHyp] at hhyp
      have hwf₂ := ((hwf.evalOperandRange_scalar hlhs).1.evalOperandRange_scalar hrhs).1
      refine hwf₂.push_copy ((ValWF.tuple_iff _).mpr fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> exact ValWF.sym _ _)
        (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (fun σ ρ => by
          rw [symVal_countSymBRegion_tuple, List.map_cons, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_cons, List.sum_nil,
            symVal_countSymBRegion_leaf (.sym σ_v _) trivial,
            symVal_countSymBRegion_leaf (.sym σ_ov _) trivial]; rfl)
        (by simp [symsInVal, collectInVal_tuple, symsInVal_sym, hne])
        (fun σ hm => by
          simp only [symsInVal, collectInVal_tuple, List.flatMap_cons, List.flatMap_nil,
            symsInVal_sym, List.append_nil, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm <;> rw [hm]
          · exact symFresh_pushPendingAnons hfv (hhyp σ_v (by simp [symsInVal, collectInVal_tuple, symsInVal_sym]))
          · exact symFresh_pushPendingAnons hfov (hhyp σ_ov (by simp [symsInVal, collectInVal_tuple, symsInVal_sym])))
        (fun _ hm => by
          simp only [shrBorrowsInVal, collectInVal_tuple, List.flatMap_cons, List.flatMap_nil,
            List.append_nil] at hm
          have h1 : shrBorrowsInVal (.sym σ_v (.scalar (.Integer ity))) = [] := shrBorrowsInVal_leaf _ trivial
          have h2 : shrBorrowsInVal (.sym σ_ov (.scalar .Bool)) = [] := shrBorrowsInVal_leaf _ trivial
          dsimp only [shrBorrowsInVal] at h1 h2
          rw [h1, h2] at hm; cases hm))
    (fun {s₁ Ω Ω' tref ops vs τs it_ops} htup hops heq hs0 hwf hhyp => by
      have h1 := hwf.evalOperandsRange hs0 hops hhyp
      exact h1.repack_tail ((ValWF.tuple_iff _).mpr (valsWF_from_pushPending h1))
        (fun _ => by simp [mutLoansInVal, collectInVal_tuple])
        (fun _ => by simp [mutBorrowsInVal, collectInVal_tuple])
        (fun _ => by simp [shrLoansInVal, collectInVal_tuple])
        (fun _ => by simp [shrBorrowsInVal, collectInVal_tuple])
        (fun _ => by simp [resBorrowsInVal, collectInVal_tuple])
        (fun _ => by simp [symsInVal, collectInVal_tuple])
        (fun σ ρ => symVal_countSymBRegion_tuple vs σ ρ))
    (fun {s₁ Ω Ω' tref ops rs ts cs trs fieldTys vs it_ops} hbuiltin hnotOp hadtTy hfields hops hs0 hwf hhyp => by
      have h1 := hwf.evalOperandsRange hs0 hops hhyp
      exact h1.repack_tail ((ValWF.tuple_iff _).mpr (valsWF_from_pushPending h1))
        (fun _ => by simp [mutLoansInVal, collectInVal_tuple])
        (fun _ => by simp [mutBorrowsInVal, collectInVal_tuple])
        (fun _ => by simp [shrLoansInVal, collectInVal_tuple])
        (fun _ => by simp [shrBorrowsInVal, collectInVal_tuple])
        (fun _ => by simp [resBorrowsInVal, collectInVal_tuple])
        (fun _ => by simp [symsInVal, collectInVal_tuple])
        (fun σ ρ => symVal_countSymBRegion_tuple vs σ ρ))
    (fun {s₁ Ω Ω' tref vid ops rs ts cs trs vd fieldTys vs it_ops} hbuiltin hnotOp hadtTy hfields hops hs0 hwf hhyp => by
      have h1 := hwf.evalOperandsRange hs0 hops hhyp
      have hvals := valsWF_from_pushPending h1
      have hshape : variantShapeOk krate tref.id vid vd.discriminant.value vs.length = true := by
        dsimp only [enumAdtVariantFields?] at hfields
        split at hfields <;> try contradiction
        cases htd : (krate.typeDecls[tref.id]?).join <;> simp only [htd, Option.bind_some, Option.bind_none, bind] at hfields <;> try contradiction
        rename_i td
        split at hfields <;> try contradiction
        split at hfields <;> try contradiction
        cases hkind : td.kind <;> simp only [hkind] at hfields <;> try contradiction
        rename_i variants
        cases hvd : variants[vid]? <;> simp only [hvd, Option.bind_some, Option.bind_none] at hfields <;> try contradiction
        rename_i vd'
        simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hfields
        rcases hfields with ⟨rawTys, hrawTys, rfl, rfl⟩
        have hlen1 := hops.length_eq.1
        have hlen2 := symTy_ofLLBCTyList?_length hrawTys
        simp only [List.length_map] at hlen1 hlen2
        simp only [variantShapeOk, htd, hkind, hvd, beq_self_eq_true, Bool.true_and, beq_iff_eq]
        omega
      exact h1.repack_tail ((ValWF.variant_iff _ _ _ _).mpr ⟨hshape, hvals⟩)
        (fun _ => by simp [mutLoansInVal, collectInVal_variant])
        (fun _ => by simp [mutBorrowsInVal, collectInVal_variant])
        (fun _ => by simp [shrLoansInVal, collectInVal_variant])
        (fun _ => by simp [shrBorrowsInVal, collectInVal_variant])
        (fun _ => by simp [resBorrowsInVal, collectInVal_variant])
        (fun _ => by simp [symsInVal, collectInVal_variant])
        (fun σ ρ => symVal_countSymBRegion_variant tref.id vid vd.discriminant.value vs σ ρ))
    (fun {s₁ Ω Ω' llbcElem lenConst ops vs elemTy len it_ops} hlen hops hs0 hwf hhyp => by
      have h1 := hwf.evalOperandsRange hs0 hops hhyp
      exact h1.repack_tail ((ValWF.array_iff _ _).mpr (valsWF_from_pushPending h1))
        (fun _ => by simp [mutLoansInVal, collectInVal_array])
        (fun _ => by simp [mutBorrowsInVal, collectInVal_array])
        (fun _ => by simp [shrLoansInVal, collectInVal_array])
        (fun _ => by simp [shrBorrowsInVal, collectInVal_array])
        (fun _ => by simp [resBorrowsInVal, collectInVal_array])
        (fun _ => by simp [symsInVal, collectInVal_array])
        (fun σ ρ => symVal_countSymBRegion_array elemTy vs σ ρ))
    (fun {s₁ Ω Ω₁ pl sp it_pl t tyId vid disc fs adtTy it a_d} hexpr hbounds hres hread hval _ hwf _ =>
      (hwf.evalPlaceExprRange hexpr).push_copy (ValWF.int _ _)
        (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_leaf _ trivial]; exact .nil)
        (fun _ hm => by rw [symsInVal_leaf _ trivial] at hm; cases hm)
        (fun _ hm => by rw [shrBorrowsInVal_leaf _ trivial] at hm; cases hm))
    (fun {s_pl s₁ Ω Ω₁ pl sp it_pl t v_s σ id rs ts cs trs it σ_d} hexpr hbounds hres hread hsym hfresh _ _ hwf hhyp => by
      dsimp only [EvalRvalWFHyp] at hhyp
      exact (hwf.evalPlaceExprRange hexpr).push_copy (ValWF.sym _ _)
        (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_sym]; simp)
        (fun σ' hm => by
          rw [symsInVal_sym, List.mem_singleton] at hm
          rw [hm]; exact symFresh_pushPendingAnons hfresh (hhyp σ_d (by simp [symsInVal_sym])))
        (fun _ hm => by rw [shrBorrowsInVal_leaf _ trivial] at hm; cases hm))
    (fun {s₁ Ω Ω₁ pl llbcTy sz? sp it_pl t v elemTy len} hexpr hbounds hres hread _ _ hwf _ =>
      (hwf.evalPlaceExprRange hexpr).push_copy (ValWF.int _ _)
        (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_leaf _ trivial]; exact .nil)
        (fun _ hm => by rw [symsInVal_leaf _ trivial] at hm; cases hm)
        (fun _ hm => by rw [shrBorrowsInVal_leaf _ trivial] at hm; cases hm))
    (fun {s_pl s₁ Ω Ω₁ pl llbcTy sz? sp it_pl t v elemTy σ_len} valOf hexpr hbounds hres hread hfresh _ hval _ _ hwf hhyp => by
      dsimp only [EvalRvalWFHyp] at hhyp
      exact (hwf.evalPlaceExprRange hexpr).push_copy (ValWF.sym _ _)
        (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
        (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_sym]; simp)
        (fun σ hm => by
          rw [symsInVal_sym, List.mem_singleton] at hm
          rw [hm]; exact symFresh_pushPendingAnons hfresh (hhyp σ_len (by simp [symsInVal_sym])))
        (fun _ hm => by rw [shrBorrowsInVal_leaf _ trivial] at hm; cases hm))
    (fun {s_op s₁ Ω Ω' op llbcElem cnt v_op elemTy n vs upd it_op} hop hcnt hcopy hs0 hwf hhyp => by
      dsimp only [EvalRvalWFHyp] at hhyp
      obtain ⟨hopH, hne1⟩ := hhyp ⟨s₀, s_op, hs0, hop⟩
      have h1 := hwf.evalOperandRange hop hopH
      have hv_op : ValWF krate false v_op := (valsWF_from_pushPending h1) _ (.head _)
      rcases hcopy with ⟨hn1, hrep, rfl, _⟩ | ⟨hcp, _, newSyms, hrc⟩
      · subst hn1; subst hrep
        exact h1.repack_tail ((ValWF.array_iff _ _).mpr fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx; exact hv_op)
          (fun _ => by simp [mutLoansInVal, collectInVal_array])
          (fun _ => by simp [mutBorrowsInVal, collectInVal_array])
          (fun _ => by simp [shrLoansInVal, collectInVal_array])
          (fun _ => by simp [shrBorrowsInVal, collectInVal_array])
          (fun _ => by simp [resBorrowsInVal, collectInVal_array])
          (fun _ => by simp [symsInVal, collectInVal_array])
          (fun σ ρ => symVal_countSymBRegion_array elemTy [v_op] σ ρ)
      · obtain ⟨hnl_v, hnm_v, hsb_v, hfrP, hshr_not⟩ := hne1 (Or.inr hcp)
        have hdrop := h1.drop_copyable hnl_v hnm_v hsb_v
        obtain ⟨hsy, hnd, hfr, hnl, hnm, hsb, hsh, hwfv⟩ := refreshCopyValListRange_props hrc
        have hrep_shr : ∀ ℓ ∈ vs.flatMap shrBorrowsInVal, (pushPendingAnons Ω' pending).containsLoanShr ℓ ∧ ℓ ∉ ext.shrLoans := by
          intro ℓ hm; rw [hsh] at hm
          obtain ⟨x, hx, hmx⟩ := List.mem_flatMap.mp hm
          rw [List.eq_of_mem_replicate hx] at hmx
          have hnot : ℓ ∉ ext.shrLoans := hshr_not ℓ hmx
          have hpos : 1 ≤ (pushPendingAnons Ω' (pending ++ [v_op])).allShrResBorrows.count ℓ := by
            rw [pushPendingAnons_append, pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon, count_allShrResBorrows_eq]
            have hfr_u := (pushPendingAnons Ω' pending).freshAnon_isFresh
            simp only [SymState.AnonFresh, SymState.getAnon?] at hfr_u
            have hins := count_flatMap_extTreeMap_insert (pushPendingAnons Ω' pending).anons
              (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) (pushPendingAnons Ω' pending).freshAnon v_op ℓ
            simp only [SymState.setAnon] at hins ⊢; rw [hfr_u] at hins; dsimp only at hins
            have := List.count_pos_iff.mpr (List.mem_append_left _ hmx : ℓ ∈ shrBorrowsInVal v_op ++ resBorrowsInVal v_op)
            omega
          have hback := (shrBorrowsBacked_backed_iff_count ext.shrLoans _).mp h1.countingWF.shrBacked.backed ℓ hpos
          have hc0 : ext.shrLoans.count ℓ = 0 := List.count_eq_zero.mpr hnot
          have hSL_eq : (pushPendingAnons Ω' pending).allShrLoans.count ℓ =
              (pushPendingAnons Ω' (pending ++ [v_op])).allShrLoans.count ℓ := by
            rw [pushPendingAnons_append, pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon,
              count_allShrLoans_eq, count_allShrLoans_eq]
            have hfr_u := (pushPendingAnons Ω' pending).freshAnon_isFresh
            simp only [SymState.AnonFresh, SymState.getAnon?] at hfr_u
            have hins := count_flatMap_extTreeMap_insert (pushPendingAnons Ω' pending).anons shrLoansInVal
              (pushPendingAnons Ω' pending).freshAnon v_op ℓ
            simp only [SymState.setAnon] at hins ⊢; rw [hfr_u, (SymVal.hasLoans_false_iff v_op).mp hnl_v |>.2] at hins
            dsimp only at hins; simp only [List.count_nil, Nat.add_zero] at hins; omega
          exact ⟨(mem_allShrLoans_iff_containsLoanShr _ ℓ).mp (List.count_pos_iff.mp (by omega)), hnot⟩
        refine hdrop.push_copy
          ((ValWF.array_iff _ _).mpr (hwfv fun x hx => (List.eq_of_mem_replicate hx) ▸ hv_op))
          (by simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
              exact fun ⟨x, hx⟩ => hnl x hx)
          (by simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
              exact fun ⟨x, hx⟩ => hnm x hx)
          (fun σ ρ => by rw [symVal_countSymBRegion_array]; exact hsb σ ρ)
          (by simp only [symsInVal, collectInVal_array]; rw [hsy]; exact hnd)
          (fun σ hm => by
            simp only [symsInVal, collectInVal_array, hsy] at hm
            exact symFresh_pushPendingAnons (hfr σ hm) (hfrP σ (by simp [symsInVal, collectInVal_array, hsy]; exact hm)))
          (fun ℓ hm => by simp only [shrBorrowsInVal, collectInVal_array] at hm; exact hrep_shr ℓ hm))
    hrv hs₀ hwf hhyp

theorem StateWFWithPending.evalRval {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {pending : List SymVal} {rv v τ it}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (hrv : EvalRval krate opaqueAdts ctx sglob Ω rv v τ Ω' it)
    (hhyp : EvalRvalWFHyp krate opaqueAdts ctx sglob ext Ω Ω' pending rv v) :
    StateWFWithPending krate opaqueAdts ext Ω' (pending ++ [v]) :=
  let ⟨_, _, hs₀, hr⟩ := hrv; hwf.evalRvalRange hs₀ hr hhyp

end PlaceOperandRvalWF

/-! ## Section 2: `ReorgWithEnv` & `StateRelWithEnv` `StateWF` Bridges -/

section ReorgAndStateRelBridges

theorem StateWF.reorgOneWithEnv {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω' : SymState}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (h : ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω' xf) :
    StateWF krate opaqueAdts ext Ω' :=
  hwf.reorgOne h.to_reorgOne

theorem StateWF.reorgWithEnv {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω' : SymState}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (h : ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf) :
    StateWF krate opaqueAdts ext Ω' :=
  hwf.reorg h.to_reorg.1

theorem StateWF.stateRelStepWithEnv {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {step : StateRelStep}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (h : StateRelStepWithEnv krate opaqueAdts ctx sglob Ω step Ω' xf) :
    StateWF krate opaqueAdts ext Ω' :=
  hwf.stateRelStep h.to_stepRel

theorem StateWF.stateRelWithEnv {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {Ω Ω' : SymState}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (h : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω' xf) :
    StateWF krate opaqueAdts ext Ω' :=
  hwf.stateRel h.to_stateRel.1

end ReorgAndStateRelBridges

/-! ## Section 3: `CallSiteAbsMatch` & `SymEval` `StateWF` Preservation -/

section CallSiteAndSymEvalWF

private theorem refreshCopyVal_hasLoans_false {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {v v' : SymVal} {newSyms : List SymId}
    {upd : SymValEnv ctx → SymValEnv ctx}
    (h : RefreshCopyVal krate ctx Ω v v' newSyms upd) : v'.hasLoans = false :=
  (refreshCopyVal_props h).2.2.2.1

theorem SymVal.hasLoans_false_imp_isLoanShr_false (v : SymVal) (h : v.hasLoans = false) :
    v.isLoanShr = false := by
  cases v <;> simp [SymVal.hasLoans, SymVal.isLoanShr] at h ⊢

theorem EvalOperandRange.hasLoans_false {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {op v τ it}
    (h : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op v τ Ω' it) :
    v.hasLoans = false := by
  rcases h with ⟨n, hn⟩
  refine EvalOperandWithRange.rec
    (motive := fun _ _ _ v _ _ _ _ => v.hasLoans = false)
    (fun _ _ _ _ _ _ _ _ _ _ hrefresh _ => (refreshCopyValRange_props hrefresh).2.2.2.1)
    (fun _ _ _ _ _ _ _ _ _ => by simp [SymVal.hasLoans])
    (fun _ _ _ _ _ _ _ _ _ => by simp [SymVal.hasLoans])
    (fun _ _ _ _ _ _ _ hnoLoans _ _ _ _ _ _ _ => hnoLoans)
    (fun _ _ _ => by simp [SymVal.hasLoans])
    (fun _ _ _ _ _ _ => by simp [SymVal.hasLoans])
    (fun _ _ _ _ _ _ => by simp [SymVal.hasLoans])
    (fun _ _ _ => by simp [SymVal.hasLoans])
    (fun _ _ _ _ _ => by simp [SymVal.hasLoans])
    (fun _ _ => by simp [SymVal.hasLoans])
    (fun _ _ _ _ _ _ _ => by simp [SymVal.hasLoans])
    (fun _ _ _ _ _ _ _ _ _ => by simp [SymVal.hasLoans])
    hn

theorem EvalOperand.hasLoans_false {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {op v τ it}
    (h : EvalOperand krate opaqueAdts ctx sglob Ω op v τ Ω' it) :
    v.hasLoans = false :=
  let ⟨_, _, _, hr⟩ := h; hr.hasLoans_false

theorem EvalOperands.hasLoans_false {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {ops vs τs it}
    (h : EvalOperands krate opaqueAdts ctx sglob Ω ops vs τs Ω' it) :
    ∀ v ∈ vs, v.hasLoans = false := by
  rcases h with ⟨_, _, _, hr⟩
  refine EvalOperandsRange.rec
    (motive := fun _ _ _ _ vs _ _ _ _ => ∀ v ∈ vs, v.hasLoans = false)
    (fun _ _ _ hm => by cases hm)
    (fun hop _ _ w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hop.hasLoans_false)
    (fun hop _ _ _ ih w hw => by
      rcases List.mem_cons.mp hw with rfl | htl
      · exact hop.hasLoans_false
      · exact ih w htl)
    hr

theorem EvalRvalRange.isLoanShr_false {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {rv v τ it}
    (h : EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v τ Ω' it) :
    v.isLoanShr = false := by
  cases h with
  | use hop => exact SymVal.hasLoans_false_imp_isLoanShr_false _ hop.hasLoans_false
  | _ => rfl

theorem EvalRval.isLoanShr_false {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {rv v τ it}
    (h : EvalRval krate opaqueAdts ctx sglob Ω rv v τ Ω' it) :
    v.isLoanShr = false :=
  let ⟨_, _, _, hr⟩ := h; hr.isLoanShr_false

theorem StateWF.hole_write_bot {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {h : SymHole} {v_old : SymVal} {ty : SymTy}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hread : h.read? Ω = some v_old)
    (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (hwrite : h.write? Ω (.bot ty) = some Ω') :
    StateWF krate opaqueAdts ext Ω' := by
  have h1 := StateWFWithPending.push_copy (StateWFWithPending.nil_iff.mpr hwf) (ValWF.bot ty)
    (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
    (symVal_countSymBRegion_leaf _ trivial) (by rw [symsInVal_leaf _ trivial]; exact .nil)
    (fun _ hm => by rw [symsInVal_leaf _ trivial] at hm; cases hm)
    (fun _ hm => by rw [shrBorrowsInVal_leaf _ trivial] at hm; cases hm)
  exact h1.hole_write_in hread hnoLB rfl hwrite

/-- Postcondition well-formedness: every populated exit state in `post` satisfies `StateWF`. -/
def SymPostWF (krate : Crate) (opaqueAdts : List TypeDeclId) (ext : ExtSigEnv) (post : SymPost) : Prop :=
  ∀ o Ω', post.get o = some Ω' → StateWF krate opaqueAdts ext Ω'

theorem SymPostWF.ofNormal {krate : Crate} {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv} {Ω : SymState}
    (hwf : StateWF krate opaqueAdts ext Ω) : SymPostWF krate opaqueAdts ext (SymPost.ofNormal Ω) := by
  intro o Ω' h; cases o <;> simp [SymPost.get, SymPost.ofNormal] at h; subst h; exact hwf

theorem SymPostWF.ofRet {krate : Crate} {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv} {Ω : SymState}
    (hwf : StateWF krate opaqueAdts ext Ω) : SymPostWF krate opaqueAdts ext (SymPost.ofRet Ω) := by
  intro o Ω' h; cases o <;> simp [SymPost.get, SymPost.ofRet] at h; subst h; exact hwf

theorem SymPostWF.withNormal {krate : Crate} {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv}
    {post : SymPost} {Ω : SymState}
    (hp : SymPostWF krate opaqueAdts ext post) (hwf : StateWF krate opaqueAdts ext Ω) :
    SymPostWF krate opaqueAdts ext (post.withNormal Ω) := by
  intro o Ω' h; cases o with
  | cont_normal => simp only [SymPost.get_withNormal_normal, Option.some.injEq] at h; subst h; exact hwf
  | ret => exact hp .ret Ω' h
  | brk d => exact hp (.brk d) Ω' h
  | cont_loop d => exact hp (.cont_loop d) Ω' h

theorem SymPostWF.enterLoop {krate : Crate} {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv}
    {post : SymPost} {Ω_inv : SymState}
    (hp : SymPostWF krate opaqueAdts ext post) (hwf : StateWF krate opaqueAdts ext Ω_inv) :
    SymPostWF krate opaqueAdts ext (post.enterLoop Ω_inv) := by
  intro o Ω' h; cases o with
  | cont_normal => simp only [SymPost.get_enterLoop_normal, Option.some.injEq] at h; subst h; exact hwf
  | ret => exact hp .ret Ω' h
  | brk d => cases d with
    | zero => exact hp .cont_normal Ω' h
    | succ d' => exact hp (.brk d') Ω' h
  | cont_loop d => cases d with
    | zero => simp only [SymPost.get_enterLoop_cont_zero, Option.some.injEq] at h; subst h; exact hwf
    | succ d' => exact hp (.cont_loop d') Ω' h

theorem SymPostWF.of_refines {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {ext : ExtSigEnv} {p₁ p₂ : SymPost}
    {xf : SymOutcome → SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hp₁ : SymPostWF krate opaqueAdts ext p₁)
    (href : SymPostRefines krate opaqueAdts ctx sglob p₁ p₂ xf)
    (hrest : ∀ o Ω₂, p₂.get o = some Ω₂ → p₁.get o = none → StateWF krate opaqueAdts ext Ω₂) :
    SymPostWF krate opaqueAdts ext p₂ := by
  intro o Ω₂ h₂
  cases h₁ : p₁.get o with
  | none => exact hrest o Ω₂ h₂ h₁
  | some Ω₁ =>
    obtain ⟨Ω₂', h₂', hrel⟩ := href o Ω₁ h₁
    rw [h₂] at h₂'; cases h₂'; exact (hp₁ o Ω₁ h₁).stateRelWithEnv hrel

private theorem parentsWF_append {Ω : SymState} {As : List RegionAbs}
    (h₁ : Ω.ParentsWF)
    (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (htarg : ∀ A ∈ As, ∀ p ∈ A.parents, ∃ B ∈ As, B.id = p)
    (hirr : ∀ A ∈ As, A.id ∉ A.parents)
    (hnd : ∀ A ∈ As, A.parents.Nodup)
    (hacyc : ∃ rank : AbsId → Nat, ∀ A ∈ As, ∀ p ∈ A.parents, rank p < rank A.id) :
    ({ Ω with abs := Ω.abs ++ As } : SymState).ParentsWF where
  targets_exist A hA p hp := by
    rcases List.mem_append.mp hA with h1 | h2
    · obtain ⟨B, hB, rfl⟩ := h₁.targets_exist A h1 p hp
      exact ⟨B, List.mem_append_left _ hB, rfl⟩
    · obtain ⟨B, hB, rfl⟩ := htarg A h2 p hp
      exact ⟨B, List.mem_append_right _ hB, rfl⟩
  irrefl A hA hc := (List.mem_append.mp hA).elim (h₁.irrefl A · hc) (hirr A · hc)
  nodup A hA := (List.mem_append.mp hA).elim (h₁.nodup A) (hnd A)
  acyclic := by
    obtain ⟨r₁, hr₁⟩ := h₁.acyclic
    obtain ⟨r₂, hr₂⟩ := hacyc
    let maxR := listMaxNat (Ω.abs.map (fun B => r₁ B.id))
    let rank : AbsId → Nat := fun aid =>
      if Ω.abs.any (fun B => B.id == aid) then r₁ aid else maxR + 1 + r₂ aid
    refine ⟨rank, fun A hA p hp => ?_⟩
    rcases List.mem_append.mp hA with hA₁ | hA₂
    · obtain ⟨B, hB, hBid⟩ := h₁.targets_exist A hA₁ p hp
      have ha1 : Ω.abs.any (fun C => C.id == A.id) = true := List.any_eq_true.mpr ⟨A, hA₁, beq_self_eq_true _⟩
      have hb1 : Ω.abs.any (fun C => C.id == p) = true := List.any_eq_true.mpr ⟨B, hB, beq_iff_eq.mpr hBid⟩
      simp only [rank, ha1, hb1, ↓reduceIte]; exact hr₁ A hA₁ p hp
    · obtain ⟨B, hB, hBid⟩ := htarg A hA₂ p hp
      have ha0 : Ω.abs.any (fun C => C.id == A.id) = false := by
        cases h : Ω.abs.any (fun C => C.id == A.id) with | false => rfl | true =>
        obtain ⟨C, hC, hCe⟩ := List.any_eq_true.mp h; exact absurd ⟨C, hC, beq_iff_eq.mp hCe⟩ (hfresh A hA₂)
      have hb0 : Ω.abs.any (fun C => C.id == p) = false := by
        cases h : Ω.abs.any (fun C => C.id == p) with | false => rfl | true =>
        obtain ⟨C, hC, hCe⟩ := List.any_eq_true.mp h
        exact absurd ⟨C, hC, (beq_iff_eq.mp hCe).trans hBid.symm⟩ (hfresh B hB)
      simp only [rank, ha0, hb0, Bool.false_eq_true, ↓reduceIte]
      have := hr₂ A hA₂ p hp; omega

private theorem pushPendingAnons_anons_perm :
    ∀ (vs : List SymVal) (Ω : SymState),
      ∃ xs : List (LLBC.Unnamed × SymVal),
        (pushPendingAnons Ω vs).anons.toList.Perm (xs ++ Ω.anons.toList) ∧
        (xs.map Prod.snd).Perm vs
  | [], Ω => ⟨[], by simp [pushPendingAnons], .nil⟩
  | v :: vs, Ω => by
    have hfr := Ω.freshAnon_isFresh
    simp only [SymState.AnonFresh, SymState.getAnon?] at hfr
    have h1 : (pushPendingAnon Ω v).anons.toList.Perm ((Ω.freshAnon, v) :: Ω.anons.toList) := by
      apply cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup _)
        (List.nodup_cons.mpr ⟨by simp [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, hfr], cntExtTreeMap_toList_nodup _⟩)
      intro ⟨k, w⟩
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, pushPendingAnon, SymState.setAnon,
        Std.ExtTreeMap.getElem?_insert, List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
      by_cases hk : Ω.freshAnon = k
      · subst hk; simp [Std.ReflCmp.compare_self, hfr, eq_comm]
      · simp [mt Std.LawfulEqCmp.eq_of_compare hk, Ne.symm hk]
    obtain ⟨xs, hxPerm, hxMap⟩ := pushPendingAnons_anons_perm vs (pushPendingAnon Ω v)
    refine ⟨xs ++ [(Ω.freshAnon, v)], ?_, ?_⟩
    · simp only [pushPendingAnons, List.foldl_cons] at hxPerm ⊢
      exact hxPerm.trans ((List.Perm.append_left xs h1).trans (by simp [List.append_assoc]))
    · rw [List.map_append]; exact (hxMap.append (.refl [v])).trans List.perm_append_comm

/-! ### 3.2 `ProjOutputDag`, `CallArgsToAbs`, & `StateWFWithPending.callSiteAbsMatch` -/

private theorem list_flatMap_congr_left {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, h x (.head _), ih (fun y hy => h y (.tail _ hy))]

private theorem staticLoans_count_eq_ite_call (Ω : SymState) (ℓ : LLBC.Loan) :
    (Ω.staticLoans.toList.map Prod.fst).count ℓ = if (Ω.getStaticLoan? ℓ).isSome then 1 else 0 := by
  have hnd : (Ω.staticLoans.toList.map Prod.fst).Nodup := by
    have hpw := cntExtTreeMap_toList_pairwise_ne Ω.staticLoans
    generalize Ω.staticLoans.toList = ps at hpw
    induction ps with | nil => exact .nil | cons p ps ih =>
      rw [List.pairwise_cons] at hpw; rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => let ⟨q, hq, heq⟩ := List.mem_map.mp hm; hpw.1 q hq heq.symm, ih hpw.2⟩
  cases hget : Ω.getStaticLoan? ℓ with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    apply List.count_eq_zero.mpr; intro hm
    obtain ⟨⟨ℓ', ty⟩, hmem, heq⟩ := List.mem_map.mp hm
    dsimp only at heq; subst heq
    have h1 := (Ω.getStaticLoan?_eq_some_iff_mem_toList ℓ' ty).mpr hmem
    rw [hget] at h1; cases h1
  | some ty =>
    simp only [Option.isSome_some, ↓reduceIte]
    have hmem : ℓ ∈ Ω.staticLoans.toList.map Prod.fst :=
      List.mem_map.mpr ⟨(ℓ, ty), (Ω.getStaticLoan?_eq_some_iff_mem_toList ℓ ty).mp hget, rfl⟩
    have hpos := List.count_pos_iff.mpr hmem
    have hle := (nodup_iff_count_le_one _).mp hnd ℓ
    omega

private theorem allLoanDefs_count_eq_mut_add_shr_call (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.allLoanDefs.count ℓ = Ω.allMutLoans.count ℓ + Ω.allShrLoans.count ℓ := by
  rw [SymState.count_allLoanDefs_eq, count_allMutLoans_eq, count_allShrLoans_eq, staticLoans_count_eq_ite_call]

private theorem flatMap_const_nil {α β : Type} (xs : List α) :
    xs.flatMap (fun _ => ([] : List β)) = [] :=
  List.flatMap_eq_nil_iff.mpr fun _ _ => rfl

private theorem mutBorrowsInVal_borrowMut (ℓ : LLBC.Loan) (v : SymVal) :
    mutBorrowsInVal (.borrowMut ℓ v) = ℓ :: mutBorrowsInVal v := by
  rw [mutBorrowsInVal, collectInVal_borrowMut]; rfl

private theorem shrLoansInVal_sym (σ : SymId) (τ : SymTy) :
    shrLoansInVal (.sym σ τ) = [] := shrLoansInVal_leaf (.sym σ τ) trivial

private theorem symsInVal_symB (σ : SymId) (τ : SymTy) :
    symsInVal (.symB σ τ) = [σ] := by
  rw [symsInVal, collectInVal.eq_def]

private theorem foldl_insert_static_perm :
    ∀ (xs : List (LLBC.Loan × SymTy)) (m : Std.ExtTreeMap LLBC.Loan SymTy compare),
      (xs.map Prod.fst).Nodup →
      (∀ p ∈ xs, m[p.1]? = none) →
      (xs.foldl (fun acc (p : LLBC.Loan × SymTy) => acc.insert p.1 p.2) m).toList.Perm (xs ++ m.toList)
  | [], m, _, _ => by simp
  | (ℓ, ty) :: rest, m, hnd, hdisj => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    have hdisj_rest : ∀ p ∈ rest, (m.insert ℓ ty)[p.1]? = none := fun p hp => by
      have hne : p.1 ≠ ℓ := fun he => hnd.1 (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [Std.ExtTreeMap.getElem?_insert]
      split
      · exact absurd (Std.LawfulEqCmp.eq_of_compare ‹_›).symm hne
      · exact hdisj p (.tail _ hp)
    have ih := foldl_insert_static_perm rest (m.insert ℓ ty) hnd.2 hdisj_rest
    have hnot : (ℓ, ty) ∉ m.toList := by
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, hdisj (ℓ, ty) (.head _)]; simp
    have h1 : (m.insert ℓ ty).toList.Perm ((ℓ, ty) :: m.toList) := by
      apply cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup _)
        (List.nodup_cons.mpr ⟨hnot, cntExtTreeMap_toList_nodup _⟩)
      intro ⟨k', v'⟩
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
        List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
      by_cases hkk : ℓ = k'
      · subst hkk
        simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
        rw [hdisj (ℓ, ty) (.head _)]
        exact ⟨fun h => Or.inl h.symm, fun h => h.elim Eq.symm (fun hc => by cases hc)⟩
      · simp only [mt Std.LawfulEqCmp.eq_of_compare hkk, ↓reduceIte, Prod.mk.injEq, Ne.symm hkk, false_and, false_or]
    exact ih.trans ((List.Perm.append_left rest h1).trans List.perm_middle)

private theorem nodup_filterMap_inj {α β : Type} {f : α → Option β} {xs : List α}
    (hnd : xs.Nodup) (hinj : ∀ a₁ ∈ xs, ∀ a₂ ∈ xs, ∀ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (xs.filterMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have iht := ih hnd.2 (fun a₁ ha₁ a₂ ha₂ => hinj a₁ (.tail _ ha₁) a₂ (.tail _ ha₂))
    simp only [List.filterMap_cons]
    cases hfx : f x with
    | none => exact iht
    | some b =>
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, iht⟩
      obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hm
      exact hnd.1 ((hinj x (.head _) y (.tail _ hy) b hfx hfy) ▸ hy)

private theorem flatMap_if_beq_perm {α β : Type} [DecidableEq α]
    (regs : List α) (hnd : regs.Nodup) (ρ : α) (hρ : ρ ∈ regs)
    (e₀ : β) (f : α → List β) :
    (regs.flatMap fun r => (if r == ρ then [e₀] else []) ++ f r).Perm (e₀ :: regs.flatMap f) := by
  induction regs with
  | nil => cases hρ
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hρ with heq | htl
    · subst heq
      have hnd_rs : ∀ y ∈ rs, y ≠ ρ := fun y hy he => hnd.1 (he ▸ hy)
      have hrest : (rs.flatMap fun r' => (if r' == ρ then [e₀] else []) ++ f r') = rs.flatMap f := by
        clear ih hnd hρ
        induction rs with | nil => rfl | cons y ys ihy =>
        simp only [List.flatMap_cons, beq_false_of_ne (hnd_rs y (.head _)), Bool.false_eq_true, ↓reduceIte,
          List.nil_append, ihy (fun a ha => hnd_rs a (.tail _ ha))]
      simp only [List.flatMap_cons, beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      rw [hrest]
    · have hne : r ≠ ρ := fun he => hnd.1 (he ▸ htl)
      simp only [List.flatMap_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact (List.Perm.append_left (f r) (ih hnd.2 htl)).trans List.perm_middle

private theorem flatMap_if_beq_map_perm {α β γ : Type} [DecidableEq α]
    (regs : List α) (hnd : regs.Nodup) (ρ : α) (hρ : ρ ∈ regs)
    (e₀ : β) (f : α → List β) (g : β → List γ) :
    (regs.flatMap fun r => ((if r == ρ then [e₀] else []) ++ f r).flatMap g).Perm
      (g e₀ ++ regs.flatMap fun r => (f r).flatMap g) := by
  have hp := cntPerm_flatMap (flatMap_if_beq_perm regs hnd ρ hρ e₀ f) g
  rw [List.flatMap_cons] at hp
  have hfm : ∀ {xs : List α} (h : α → List β), (xs.flatMap h).flatMap g = xs.flatMap (fun a => (h a).flatMap g) := by
    intro xs h; induction xs with | nil => rfl | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]
  rw [← hfm, ← hfm]; exact hp

private theorem flatMap_append_abs_perm_call {α : Type} (regs : List RegionVar)
    (A₁ A₂ : RegionVar → List AbsProjEntry) (f : AbsProjEntry → List α) :
    (regs.flatMap fun r => (A₁ r ++ A₂ r).flatMap f).Perm
      (regs.flatMap (fun r => (A₁ r).flatMap f) ++ regs.flatMap (fun r => (A₂ r).flatMap f)) := by
  induction regs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_cons]
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.trans (List.Perm.append_left _ ih)
      (List.perm_append_comm_assoc ((A₂ r).flatMap f) _ _))

private theorem flatMap_append_entries_perm_call (regs : List RegionVar)
    (A₁ A₂ : RegionVar → List AbsProjEntry) :
    (regs.flatMap fun r => A₁ r ++ A₂ r).Perm (regs.flatMap A₁ ++ regs.flatMap A₂) := by
  induction regs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons]
    refine (List.Perm.append_left (A₁ r ++ A₂ r) ih).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left (A₁ r) (List.perm_append_comm_assoc (A₂ r) _ _)

private theorem flatMap_map_sum_eq_call (F : RegionVar → List AbsProjEntry) (g : AbsProjEntry → Nat) :
    ∀ rs : List RegionVar, ((rs.flatMap F).map g).sum = (rs.map fun r => ((F r).map g).sum).sum
  | [] => rfl
  | r :: rs => by simp [List.flatMap_cons, List.map_append, List.sum_append, flatMap_map_sum_eq_call F g rs]

private theorem sum_region_ind_eq (r : RegionVar) (b : Bool) :
    ∀ {xs : List RegionVar}, xs.Nodup → (b = true → r ∈ xs) →
      (xs.map fun r₀ => if r₀ == r && b then 1 else 0).sum = if b then 1 else 0 := by
  intro xs hnd hcov
  by_cases hr : r ∈ xs
  · induction xs with
    | nil => cases hr
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hr with rfl | htl
      · have h0 : (xs.map fun r₀ => if r₀ == r && b then 1 else 0).sum = 0 :=
          cntList_sum_eq_zero_of_all fun r₀ hr₀ => by
            have hne0 : r₀ ≠ r := fun he => hnd.1 (he ▸ hr₀); simp [beq_false_of_ne hne0]
        rw [h0, Nat.add_zero]; cases b <;> simp
      · have hne_x : x ≠ r := fun he => hnd.1 (he ▸ htl)
        simp only [beq_false_of_ne hne_x, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih hnd.2 (fun _ => htl) htl
  · have hbf : b = false := by cases hb : b with | false => rfl | true => exact absurd (hcov hb) hr
    subst hbf; simp [cntList_sum_eq_zero_of_all (fun _ _ => rfl)]

private theorem symVal_containsLoan_of_ml {v : SymVal} {ℓ : LLBC.Loan} (h : ℓ ∈ mutLoansInVal v) :
    v.containsLoan ℓ = true := by
  rw [mem_mutLoansInVal_iff] at h; exact SymVal.containsLoan_of_containsLoanMut h
private theorem symVal_containsLoan_of_sl {v : SymVal} {ℓ : LLBC.Loan} (h : ℓ ∈ shrLoansInVal v) :
    v.containsLoan ℓ = true := by
  rw [mem_shrLoansInVal_iff] at h; exact SymVal.containsLoan_of_containsLoanShr h
private theorem symVal_containsLoan_of_mb {v : SymVal} {ℓ : LLBC.Loan} (h : ℓ ∈ mutBorrowsInVal v) :
    v.containsLoan ℓ = true := by
  rw [mem_mutBorrowsInVal_iff] at h; exact SymVal.containsLoan_of_containsBorrowMut h
private theorem symVal_containsLoan_of_sb {v : SymVal} {ℓ : LLBC.Loan} (h : ℓ ∈ shrBorrowsInVal v) :
    v.containsLoan ℓ = true :=
  SymVal.containsLoan_of_containsBorrowShrRes ((mem_shrOrResBorrowsInVal_iff ℓ v).mp (Or.inl h))

private theorem absEntry_containsLoan_of_ml {e : AbsProjEntry} {ℓ : LLBC.Loan}
    (h : ℓ ∈ mutLoansInAbsEntry e) : e.containsLoan ℓ = true := by
  cases e with
  | loanMut _ _ => simpa [mutLoansInAbsEntry, AbsProjEntry.containsLoan] using h
  | borrowMut _ v | loanShr _ v =>
    simp only [mutLoansInAbsEntry] at h; simp [AbsProjEntry.containsLoan, symVal_containsLoan_of_ml h]
  | _ => simp [mutLoansInAbsEntry] at h

private theorem absEntry_containsLoan_of_sl {e : AbsProjEntry} {ℓ : LLBC.Loan}
    (h : ℓ ∈ shrLoansInAbsEntry e) : e.containsLoan ℓ = true := by
  cases e with
  | loanShr _ v =>
    simp only [shrLoansInAbsEntry, List.mem_cons] at h
    rcases h with rfl | htl <;> simp [AbsProjEntry.containsLoan]
    exact Or.inr (symVal_containsLoan_of_sl htl)
  | borrowMut _ v =>
    simp only [shrLoansInAbsEntry] at h; simp [AbsProjEntry.containsLoan, symVal_containsLoan_of_sl h]
  | _ => simp [shrLoansInAbsEntry] at h

private theorem absEntry_containsLoan_of_mb {e : AbsProjEntry} {ℓ : LLBC.Loan}
    (h : ℓ ∈ mutBorrowsInAbsEntry e) : e.containsLoan ℓ = true := by
  cases e with
  | borrowMut _ v =>
    simp only [mutBorrowsInAbsEntry, List.mem_cons] at h
    rcases h with rfl | htl <;> simp [AbsProjEntry.containsLoan]
    exact Or.inr (symVal_containsLoan_of_mb htl)
  | loanShr _ v =>
    simp only [mutBorrowsInAbsEntry] at h; simp [AbsProjEntry.containsLoan, symVal_containsLoan_of_mb h]
  | _ => simp [mutBorrowsInAbsEntry] at h

private theorem absEntry_containsLoan_of_sb {e : AbsProjEntry} {ℓ : LLBC.Loan}
    (h : ℓ ∈ shrBorrowsInAbsEntry e) : e.containsLoan ℓ = true := by
  cases e with
  | borrowShr _ _ => simpa [shrBorrowsInAbsEntry, AbsProjEntry.containsLoan] using h
  | borrowMut _ v | loanShr _ v =>
    simp only [shrBorrowsInAbsEntry] at h; simp [AbsProjEntry.containsLoan, symVal_containsLoan_of_sb h]
  | _ => simp [shrBorrowsInAbsEntry] at h

private theorem symVal_containsLoan_of_bsr {v : SymVal} {ℓ : LLBC.Loan}
    (h : v.containsBorrowShrRes ℓ = true) : v.containsLoan ℓ = true :=
  SymVal.containsLoan_of_containsBorrowShrRes h

private theorem absEntry_containsLoan_of_bsr {e : AbsProjEntry} {ℓ : LLBC.Loan}
    (h : e.containsBorrowShrRes ℓ = true) : e.containsLoan ℓ = true := by
  cases e with
  | borrowShr _ _ => simpa [AbsProjEntry.containsBorrowShrRes, AbsProjEntry.containsLoan] using h
  | borrowMut _ _ | loanShr _ _ =>
    simp only [AbsProjEntry.containsBorrowShrRes] at h
    simp [AbsProjEntry.containsLoan, SymVal.containsLoan_of_containsBorrowShrRes h]
  | _ => simp [AbsProjEntry.containsBorrowShrRes] at h

private theorem absEntry_containsSym_of_vs {e : AbsProjEntry} {σ : SymId}
    (h : σ ∈ valSymsInAbsEntry e) : e.containsSym σ = true := by
  rw [mem_valSymsInAbsEntry_iff] at h; exact AbsProjEntry.containsSym_of_containsValSym h

private theorem absEntry_containsSym_of_projL {e : AbsProjEntry} {σ : SymId} {r : RegionVar}
    (h : 1 ≤ e.countProjLoanRegion σ r) : e.containsSym σ = true := by
  cases e with
  | projLoans σ' _ R =>
    simp only [AbsProjEntry.countProjLoanRegion] at h; split at h <;> try omega
    rename_i hc; rw [Bool.and_eq_true, beq_iff_eq] at hc; simp [AbsProjEntry.containsSym, hc.1]
  | symProj σ' _ R il =>
    cases il with
    | false => simp [AbsProjEntry.countProjLoanRegion] at h
    | true =>
      simp only [AbsProjEntry.countProjLoanRegion] at h; split at h <;> try omega
      rename_i hc; rw [Bool.and_eq_true, beq_iff_eq] at hc; simp [AbsProjEntry.containsSym, hc.1]
  | _ => simp [AbsProjEntry.countProjLoanRegion] at h

private theorem buildDagAbsList_entries_perm_pipeNil {α : Type} (info : InferredSigSlots)
    (mainPairs pipePairs : List (RegionVar × AbsId))
    (pipeEntries mainEntries : RegionVar → List AbsProjEntry) (canEnd : Bool)
    (hpipe : ∀ ρ, pipeEntries ρ = []) (g : AbsProjEntry → List α) :
    ((buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries canEnd).flatMap
        fun A => A.entries.flatMap g).Perm
      (info.outlivesDagOrder.flatMap fun ρ => (mainEntries ρ).flatMap g) := by
  dsimp only [buildDagAbsList]
  induction info.outlivesDagOrder with
  | nil => simp
  | cons ρ rs ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons]
    have hhd : ((if info.sig.nestedInnerRegions.contains ρ then
          [ ({ id := (lookupDagAbsId? pipePairs ρ).getD 0, regions := [ρ],
               parents := ((info.sig.outerRegionsOfInner ρ).filter (info.sig.activeRegions.contains ·)).filterMap
                 (lookupDagAbsId? mainPairs), entries := pipeEntries ρ, canEnd := canEnd } : RegionAbs),
            ({ id := (lookupDagAbsId? mainPairs ρ).getD 0, regions := [ρ],
               parents := (lookupDagAbsId? pipePairs ρ).getD 0 ::
                 (outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? mainPairs),
               entries := mainEntries ρ, canEnd := canEnd } : RegionAbs) ]
        else [ ({ id := (lookupDagAbsId? mainPairs ρ).getD 0, regions := [ρ],
                  parents := (outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? mainPairs),
                  entries := mainEntries ρ, canEnd := canEnd } : RegionAbs) ]).flatMap
            fun A => A.entries.flatMap g) = (mainEntries ρ).flatMap g := by
      cases info.sig.nestedInnerRegions.contains ρ <;> simp [hpipe ρ]
    rw [hhd]; exact List.Perm.append_left _ ih

private theorem buildDagAbsList_entries_sum_pipeNil (info : InferredSigSlots)
    (mainPairs pipePairs : List (RegionVar × AbsId))
    (pipeEntries mainEntries : RegionVar → List AbsProjEntry) (canEnd : Bool)
    (hpipe : ∀ ρ, pipeEntries ρ = []) (f : AbsProjEntry → Nat) :
    ((buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries canEnd).map
        fun A => (A.entries.map f).sum).sum =
      ((info.outlivesDagOrder.flatMap mainEntries).map f).sum := by
  classical
  have h1 : ∀ As : List RegionAbs,
      (As.flatMap fun A => A.entries.flatMap (fun e => List.replicate (f e) ())).count () =
      (As.map fun A => (A.entries.map f).sum).sum := fun As => by
    rw [count_flatMap_eq_sum]; congr 1; apply List.map_congr_left; intro A _
    rw [count_flatMap_eq_sum]; congr 1; apply List.map_congr_left; intro e _; simp
  have h2 : (info.outlivesDagOrder.flatMap fun ρ => (mainEntries ρ).flatMap (fun e => List.replicate (f e) ())).count () =
      ((info.outlivesDagOrder.flatMap mainEntries).map f).sum := by
    have ha : (info.outlivesDagOrder.flatMap fun ρ => (mainEntries ρ).flatMap (fun e => List.replicate (f e) ())) =
        (info.outlivesDagOrder.flatMap mainEntries).flatMap (fun e => List.replicate (f e) ()) := by
      generalize info.outlivesDagOrder = rs
      induction rs with | nil => rfl | cons r rs ih => simp [List.flatMap_cons, List.flatMap_append, ih]
    rw [ha, count_flatMap_eq_sum]; congr 1; apply List.map_congr_left; intro e _; simp
  have hp := (buildDagAbsList_entries_perm_pipeNil info mainPairs pipePairs pipeEntries mainEntries canEnd hpipe
    (fun e => List.replicate (f e) ())).count_eq ()
  rw [h1, h2] at hp; exact hp

mutual
  private theorem projOutputDag_wf_props (krate : Crate) (regs : List RegionVar) (hnd : regs.Nodup) :
      ∀ {Ω : SymState} {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry}
        {S : List (LLBC.Loan × SymTy)},
        ProjOutputDag Ω τ v A P S →
        (∀ r ∈ τ.allRegions, r ≠ .erased → r ∈ regs) →
        ValWF krate false v false ∧
        v.isLoanShr = false ∧ v.hasLoans = false ∧ v.hasResBorrow = false ∧
        (∀ r, P r = []) ∧
        (∀ r, ∀ e ∈ A r, AbsEntryWF krate e ∧ AbsEntryMaskWF e) ∧
        (∀ σ, (v.containsSym σ = true ∨ AbsMapDag.containsSym A σ) → Ω.SymFresh σ) ∧
        (∀ ℓ, (v.containsLoan ℓ = true ∨ AbsMapDag.containsLoan A ℓ ∨ ℓ ∈ S.map Prod.fst) → Ω.LoanFresh ℓ) ∧
        (symsInVal v ++ regs.flatMap (fun r => (A r).flatMap valSymsInAbsEntry)).Nodup ∧
        (regs.flatMap (fun r => (A r).flatMap mutLoansInAbsEntry)).Nodup ∧
        (mutBorrowsInVal v ++ regs.flatMap (fun r => (A r).flatMap mutBorrowsInAbsEntry)).Nodup ∧
        (∀ ℓ, (mutBorrowsInVal v).count ℓ + (regs.flatMap (fun r => (A r).flatMap mutBorrowsInAbsEntry)).count ℓ =
          (regs.flatMap (fun r => (A r).flatMap mutLoansInAbsEntry)).count ℓ) ∧
        (S.map Prod.fst ++ regs.flatMap (fun r => (A r).flatMap shrLoansInAbsEntry)).Nodup ∧
        (∀ ℓ, (shrBorrowsInVal v).count ℓ + (regs.flatMap (fun r => (A r).flatMap shrBorrowsInAbsEntry)).count ℓ =
          (S.map Prod.fst).count ℓ + (regs.flatMap (fun r => (A r).flatMap shrLoansInAbsEntry)).count ℓ) ∧
        (∀ ℓ, ℓ ∈ regs.flatMap (fun r => (A r).flatMap mutLoansInAbsEntry) →
          ℓ ∉ S.map Prod.fst ++ regs.flatMap (fun r => (A r).flatMap shrLoansInAbsEntry)) ∧
        (∀ σ r, r ≠ .erased →
          v.countSymBRegion σ r + ((regs.flatMap A).map (AbsProjEntry.countProjBorrowRegion σ r)).sum =
            ((regs.flatMap A).map (AbsProjEntry.countProjLoanRegion σ r)).sum ∧
          ((regs.flatMap A).map (AbsProjEntry.countProjLoanRegion σ r)).sum ≤ 1)
    | _, _, _, _, _, _, .symbolic (σ := σ₀) _ hfr, _ => by
      refine ⟨ValWF.sym _ _, rfl, by simp [SymVal.hasLoans], by simp [SymVal.hasResBorrow],
        fun _ => rfl, (fun _ _ hm => nomatch hm), ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_, fun _ => ?_, ?_, fun _ _ _ => ?_⟩
      · intro σ hor; rcases hor with h1 | ⟨_, _, hm, _⟩
        · simp only [SymVal.containsSym, beq_iff_eq] at h1; exact h1 ▸ hfr
        · cases hm
      · intro ℓ hor; rcases hor with h1 | ⟨_, _, hm, _⟩ | hm
        · simp [SymVal.containsLoan] at h1
        · cases hm
        · cases hm
      · simp [symsInVal_sym, flatMap_const_nil]
      · simp [flatMap_const_nil]
      · simp [mutBorrowsInVal_leaf (.sym _ _) trivial, flatMap_const_nil]
      · simp [mutBorrowsInVal_leaf (.sym _ _) trivial, flatMap_const_nil]
      · simp [flatMap_const_nil]
      · simp [shrBorrowsInVal_leaf (.sym _ _) trivial, flatMap_const_nil]
      · intro _ hm; simp [List.mem_flatMap] at hm
      · simp [symVal_countSymBRegion_leaf (.sym _ _) trivial, flatMap_const_nil]
    | _, _, _, _, _, _, .tuple hlist, hcov => by
      have ih := projOutputDagList_wf_props krate regs hnd hlist (fun r hr hne => by
        simp only [SymTy.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hcov
        obtain ⟨t, ht, hrt⟩ := List.mem_flatMap.mp hr
        exact hcov r ⟨t, ht, hrt⟩ hne)
      rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
      refine ⟨(ValWF.tuple_iff _).mpr h1, rfl, ?_, ?_, h3, h4, ?_, ?_, ?_, h8, ?_, fun ℓ => ?_, h11, fun ℓ => ?_, h13, fun σ r hne => ?_⟩
      · simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        exact fun ⟨f, hf⟩ => (h2 f hf).2.1
      · simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        exact fun ⟨f, hf⟩ => (h2 f hf).2.2
      · intro σ hor; rcases hor with hs | hA
        · simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hs
          obtain ⟨f, hf, hcf⟩ := hs; exact h5 σ (Or.inl (List.any_eq_true.mpr ⟨f, hf, hcf⟩))
        · exact h5 σ (Or.inr hA)
      · intro ℓ hor; rcases hor with hl | hA | hS
        · simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hl
          obtain ⟨f, hf, hcf⟩ := hl; exact h6 ℓ (Or.inl (List.any_eq_true.mpr ⟨f, hf, hcf⟩))
        · exact h6 ℓ (Or.inr (Or.inl hA))
        · exact h6 ℓ (Or.inr (Or.inr hS))
      · simpa [symsInVal, collectInVal_tuple] using h7
      · simpa [mutBorrowsInVal, collectInVal_tuple] using h9
      · simpa [mutBorrowsInVal, collectInVal_tuple] using h10 ℓ
      · simpa [shrBorrowsInVal, collectInVal_tuple] using h12 ℓ
      · have hsum := h14 σ r hne
        rw [symVal_countSymBRegion_tuple]; exact hsum
    | _, _, _, _, _, _, .box _ hinner, hcov => by
      have ih := projOutputDag_wf_props krate regs hnd hinner (fun r hr hne => hcov r (by simpa [SymTy.allRegions] using hr) hne)
      rcases ih with ⟨h1, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
      refine ⟨(ValWF.box_iff _).mpr h1, rfl, by simpa [SymVal.hasLoans] using h3,
        by simpa [SymVal.hasResBorrow] using h4, h5, h6,
        fun σ hor => h7 σ (hor.imp (fun h => by simpa [SymVal.containsSym] using h) id),
        fun ℓ hor => h8 ℓ (hor.imp (fun h => by simpa [SymVal.containsLoan] using h) id),
        by simpa [symsInVal, collectInVal_box] using h9, h10,
        by simpa [mutBorrowsInVal, collectInVal_box] using h11,
        fun ℓ => by simpa [mutBorrowsInVal, collectInVal_box] using h12 ℓ, h13,
        fun ℓ => by simpa [shrBorrowsInVal, collectInVal_box] using h14 ℓ, h15, fun σ r hne => ?_⟩
      have hsum := h16 σ r hne; rw [symVal_countSymBRegion_box]; exact hsum
    | _, _, _, _, _, _, .pattern _ hinner, hcov =>
      projOutputDag_wf_props krate regs hnd hinner (fun r hr hne => hcov r (by simpa [SymTy.allRegions] using hr) hne)
    | _, _, _, _, _, _, .sharedStatic (ℓ := ℓ₀) _ hfr, _ => by
      refine ⟨ValWF.borrowShr _ _, rfl, by simp [SymVal.hasLoans], by simp [SymVal.hasResBorrow],
        fun _ => rfl, (fun _ _ hm => nomatch hm), ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_, fun _ => ?_, ?_, fun _ _ _ => ?_⟩
      · intro σ hor; rcases hor with h1 | ⟨_, _, hm, _⟩
        · simp [SymVal.containsSym] at h1
        · cases hm
      · intro ℓ hor; rcases hor with h1 | ⟨_, _, hm, _⟩ | hm
        · simp only [SymVal.containsLoan, beq_iff_eq] at h1; exact h1 ▸ hfr
        · cases hm
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm; exact hm ▸ hfr
      · simp [symsInVal_leaf (.borrowShr _ _) trivial, flatMap_const_nil]
      · simp [flatMap_const_nil]
      · simp [mutBorrowsInVal_leaf (.borrowShr _ _) trivial, flatMap_const_nil]
      · simp [mutBorrowsInVal_leaf (.borrowShr _ _) trivial, flatMap_const_nil]
      · simp [flatMap_const_nil]
      · simp [shrBorrowsInVal_borrowShr, flatMap_const_nil]
      · intro _ hm; simp [List.mem_flatMap] at hm
      · simp [symVal_countSymBRegion_leaf (.borrowShr _ _) trivial, flatMap_const_nil]
    | _, _, _, _, _, _, .shared (ρ := ρ) (τ := τ) (σ := σ) (ℓ := ℓ) hne _ hfrS hfrL, hcov => by
      have hρ_reg : ρ ∈ regs := hcov ρ (by simp [SymTy.allRegions]) hne
      have hp_shr : (regs.flatMap fun r => ((if r == ρ then [.loanShr ℓ (.sym σ τ)] else ([] : List AbsProjEntry)).flatMap shrLoansInAbsEntry)).Perm [ℓ] := by
        have hp := flatMap_if_beq_map_perm regs hnd ρ hρ_reg (.loanShr ℓ (.sym σ τ)) (fun _ => []) shrLoansInAbsEntry
        simpa [shrLoansInAbsEntry, shrLoansInVal_sym, flatMap_const_nil] using hp
      have hp_sym : (regs.flatMap fun r => ((if r == ρ then [.loanShr ℓ (.sym σ τ)] else ([] : List AbsProjEntry)).flatMap valSymsInAbsEntry)).Perm [σ] := by
        have hp := flatMap_if_beq_map_perm regs hnd ρ hρ_reg (.loanShr ℓ (.sym σ τ)) (fun _ => []) valSymsInAbsEntry
        simpa [valSymsInAbsEntry, symsInVal_sym, flatMap_const_nil] using hp
      have hp_ml : (regs.flatMap fun r => ((if r == ρ then [.loanShr ℓ (.sym σ τ)] else ([] : List AbsProjEntry)).flatMap mutLoansInAbsEntry)) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by split <;> simp [mutLoansInAbsEntry, mutLoansInVal_leaf (.sym σ τ) trivial]
      have hp_mb : (regs.flatMap fun r => ((if r == ρ then [.loanShr ℓ (.sym σ τ)] else ([] : List AbsProjEntry)).flatMap mutBorrowsInAbsEntry)) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by split <;> simp [mutBorrowsInAbsEntry, mutBorrowsInVal_leaf (.sym σ τ) trivial]
      have hp_sb : (regs.flatMap fun r => ((if r == ρ then [.loanShr ℓ (.sym σ τ)] else ([] : List AbsProjEntry)).flatMap shrBorrowsInAbsEntry)) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by split <;> simp [shrBorrowsInAbsEntry, shrBorrowsInVal_leaf (.sym σ τ) trivial]
      have hp_abs : (regs.flatMap fun r => if r == ρ then [.loanShr ℓ (.sym σ τ)] else ([] : List AbsProjEntry)).Perm [.loanShr ℓ (.sym σ τ)] := by
        have hp := flatMap_if_beq_perm regs hnd ρ hρ_reg (.loanShr ℓ (.sym σ τ) : AbsProjEntry) (fun _ => [])
        simpa [flatMap_const_nil] using hp
      refine ⟨ValWF.borrowShr _ _, rfl, by simp [SymVal.hasLoans], by simp [SymVal.hasResBorrow],
        fun _ => rfl, fun r e he => ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_, fun ℓ' => ?_, ?_, fun σ' r' _ => ?_⟩
      · dsimp only at he; split at he <;> simp at he; subst he; exact ⟨by simp [AbsEntryWF, SymVal.isLoanShr], trivial⟩
      · intro σ' hor; rcases hor with h1 | ⟨_, e, he, hcs⟩
        · simp [SymVal.containsSym] at h1
        · dsimp only at he; split at he <;> simp at he; subst he
          simp only [AbsProjEntry.containsSym, SymVal.containsSym, beq_iff_eq] at hcs; exact hcs ▸ hfrS
      · intro ℓ' hor; rcases hor with h1 | ⟨_, e, he, hcl⟩ | hm
        · simp only [SymVal.containsLoan, beq_iff_eq] at h1; exact h1 ▸ hfrL
        · dsimp only at he; split at he <;> simp at he; subst he
          simp only [AbsProjEntry.containsLoan, SymVal.containsLoan, Bool.or_false, beq_iff_eq] at hcl; exact hcl ▸ hfrL
        · cases hm
      · rw [symsInVal_leaf (.borrowShr ℓ τ) trivial, List.nil_append]; exact hp_sym.nodup_iff.mpr (by simp)
      · rw [hp_ml]; exact .nil
      · rw [hp_mb, mutBorrowsInVal_leaf (.borrowShr ℓ τ) trivial, List.append_nil]; exact .nil
      · rw [hp_mb, hp_ml, mutBorrowsInVal_leaf (.borrowShr ℓ τ) trivial]; simp
      · simpa using hp_shr.nodup_iff.mpr (by simp)
      · rw [hp_sb, hp_shr.count_eq ℓ']; simp [shrBorrowsInVal_borrowShr]
      · intro _ hm; rw [hp_ml] at hm; cases hm
      · rw [cntPerm_sum_map hp_abs (AbsProjEntry.countProjBorrowRegion σ' r'),
          cntPerm_sum_map hp_abs (AbsProjEntry.countProjLoanRegion σ' r')]
        simp [symVal_countSymBRegion_leaf (.borrowShr ℓ τ) trivial, symVal_countSymBRegion_leaf (.sym σ τ) trivial,
          AbsProjEntry.countProjBorrowRegion, AbsProjEntry.countProjLoanRegion]
    | _, _, _, _, _, _, .sharedUnfold (ρ := ρ) (ℓ := ℓ) (v_in := v_in) (A_in := A_in) (S_in := S_in) hne _ _ hfrL hinner hdisj, hcov => by
      have hρ_reg : ρ ∈ regs := hcov ρ (by simp [SymTy.allRegions]) hne
      have ih := projOutputDag_wf_props krate regs hnd hinner (fun r hr hne' => hcov r (by simp [SymTy.allRegions, hr]) hne')
      rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
      have hp_sym := flatMap_if_beq_map_perm regs hnd ρ hρ_reg (.loanShr ℓ v_in) A_in valSymsInAbsEntry
      have hp_ml := flatMap_if_beq_map_perm regs hnd ρ hρ_reg (.loanShr ℓ v_in) A_in mutLoansInAbsEntry
      have hp_mb := flatMap_if_beq_map_perm regs hnd ρ hρ_reg (.loanShr ℓ v_in) A_in mutBorrowsInAbsEntry
      have hp_sl := flatMap_if_beq_map_perm regs hnd ρ hρ_reg (.loanShr ℓ v_in) A_in shrLoansInAbsEntry
      have hp_sb := flatMap_if_beq_map_perm regs hnd ρ hρ_reg (.loanShr ℓ v_in) A_in shrBorrowsInAbsEntry
      have hml_v : mutLoansInVal v_in = [] := ((SymVal.hasLoans_false_iff v_in).mp h3).1
      have hsl_v : shrLoansInVal v_in = [] := ((SymVal.hasLoans_false_iff v_in).mp h3).2
      have hdisj_ℓ_A : ℓ ∉ regs.flatMap (fun r => (A_in r).flatMap shrLoansInAbsEntry) := fun hm => by
        obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp hm; obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
        exact hdisj.2.1 ⟨r, e, he, absEntry_containsLoan_of_sl hmem⟩
      have hp_abs := flatMap_if_beq_perm regs hnd ρ hρ_reg (.loanShr ℓ v_in) A_in
      refine ⟨ValWF.borrowShr _ _, rfl, by simp [SymVal.hasLoans], by simp [SymVal.hasResBorrow],
        h5, fun r e he => ?_, ?_, ?_, ?_, ?_, ?_, fun ℓ' => ?_, ?_, fun ℓ' => ?_, fun ℓ' hm => ?_, fun σ' r' hne' => ?_⟩
      · rcases List.mem_append.mp he with h_if | h_in
        · split at h_if <;> simp at h_if; subst h_if; exact ⟨(AbsEntryWF.loanShr_iff krate ℓ v_in).mpr ⟨h2, h1⟩, trivial⟩
        · exact h6 r e h_in
      · intro σ' hor; rcases hor with h_v | ⟨r, e, he, hcs⟩
        · simp [SymVal.containsSym] at h_v
        · rcases List.mem_append.mp he with h_if | h_in
          · split at h_if <;> simp at h_if; subst h_if
            simp only [AbsProjEntry.containsSym] at hcs; exact h7 σ' (Or.inl hcs)
          · exact h7 σ' (Or.inr ⟨r, e, h_in, hcs⟩)
      · intro ℓ' hor; rcases hor with h_v | ⟨r, e, he, hcl⟩ | h_S
        · simp only [SymVal.containsLoan, beq_iff_eq] at h_v; exact h_v ▸ hfrL
        · rcases List.mem_append.mp he with h_if | h_in
          · split at h_if <;> simp at h_if; subst h_if
            simp only [AbsProjEntry.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcl
            rcases hcl with rfl | hcl; exact hfrL; exact h8 ℓ' (Or.inl hcl)
          · exact h8 ℓ' (Or.inr (Or.inl ⟨r, e, h_in, hcl⟩))
        · exact h8 ℓ' (Or.inr (Or.inr h_S))
      · rw [symsInVal_leaf (.borrowShr ℓ _) trivial, List.nil_append]
        exact hp_sym.nodup_iff.mpr (by simpa [valSymsInAbsEntry] using h9)
      · exact hp_ml.nodup_iff.mpr (by simpa [mutLoansInAbsEntry, hml_v] using h10)
      · rw [mutBorrowsInVal_leaf (.borrowShr ℓ _) trivial, List.nil_append]
        exact hp_mb.nodup_iff.mpr (by simpa [mutBorrowsInAbsEntry] using h11)
      · rw [hp_mb.count_eq ℓ', hp_ml.count_eq ℓ', mutBorrowsInVal_leaf (.borrowShr ℓ _) trivial, List.count_nil, Nat.zero_add]
        simp only [mutBorrowsInAbsEntry, mutLoansInAbsEntry, hml_v, List.count_append, List.count_nil]
        rw [Nat.zero_add]; exact h12 ℓ'
      · refine (List.Perm.append_left _ hp_sl).nodup_iff.mpr ?_
        simp only [shrLoansInAbsEntry, hsl_v, List.singleton_append]
        have hperm : (S_in.map Prod.fst ++ ℓ :: regs.flatMap (fun r => (A_in r).flatMap shrLoansInAbsEntry)).Perm
            (ℓ :: (S_in.map Prod.fst ++ regs.flatMap (fun r => (A_in r).flatMap shrLoansInAbsEntry))) :=
          List.perm_middle
        exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun hm =>
          (List.mem_append.mp hm).elim hdisj.2.2.2 hdisj_ℓ_A, h13⟩)
      · rw [hp_sb.count_eq ℓ', hp_sl.count_eq ℓ']
        simp only [shrBorrowsInVal_borrowShr, List.count_cons, List.count_nil,
          shrBorrowsInAbsEntry, shrLoansInAbsEntry, hsl_v, List.count_append, List.singleton_append]
        have := h14 ℓ'
        by_cases hℓ : ℓ' = ℓ
        · subst hℓ; simp only [beq_self_eq_true, ↓reduceIte] at this ⊢; omega
        · simp only [beq_false_of_ne (Ne.symm hℓ), Bool.false_eq_true, ↓reduceIte] at this ⊢; omega
      · rw [hp_ml.mem_iff, List.mem_append] at hm
        have hm' : ℓ' ∈ regs.flatMap (fun r => (A_in r).flatMap mutLoansInAbsEntry) := by
          rcases hm with h0 | h1'; simp [mutLoansInAbsEntry, hml_v] at h0; exact h1'
        rw [List.mem_append, hp_sl.mem_iff]
        intro hc
        rcases hc with hs | h_sl
        · exact h15 ℓ' hm' (List.mem_append_left _ hs)
        · simp only [shrLoansInAbsEntry, hsl_v, List.singleton_append, List.mem_cons] at h_sl
          rcases h_sl with rfl | hs
          · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp hm'; obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
            exact hdisj.2.1 ⟨r, e, he, absEntry_containsLoan_of_ml hmem⟩
          · exact h15 ℓ' hm' (List.mem_append_right _ hs)
      · rw [cntPerm_sum_map hp_abs (AbsProjEntry.countProjBorrowRegion σ' r'),
          cntPerm_sum_map hp_abs (AbsProjEntry.countProjLoanRegion σ' r')]
        simp only [List.map_cons, List.sum_cons, AbsProjEntry.countProjBorrowRegion,
          AbsProjEntry.countProjLoanRegion, SymVal.countSymBRegion]
        have hsum := h16 σ' r' hne'; omega
    | _, _, _, _, _, _, .«mut» (ρ := ρ) (τ := τ) (σ := σ) (ℓ := ℓ) hne _ hfrS hfrL, hcov => by
      have hρ_reg : ρ ∈ regs := hcov ρ (by simp [SymTy.allRegions]) hne
      have hp_ml : (regs.flatMap fun r => ((if r == ρ then [.loanMut ℓ τ] else ([] : List AbsProjEntry)).flatMap mutLoansInAbsEntry)).Perm [ℓ] := by
        have hp := flatMap_if_beq_map_perm regs hnd ρ hρ_reg (.loanMut ℓ τ) (fun _ => []) mutLoansInAbsEntry
        simpa [mutLoansInAbsEntry, flatMap_const_nil] using hp
      have hp_sl : (regs.flatMap fun r => ((if r == ρ then [.loanMut ℓ τ] else ([] : List AbsProjEntry)).flatMap shrLoansInAbsEntry)) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by split <;> simp [shrLoansInAbsEntry]
      have hp_mb : (regs.flatMap fun r => ((if r == ρ then [.loanMut ℓ τ] else ([] : List AbsProjEntry)).flatMap mutBorrowsInAbsEntry)) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by split <;> simp [mutBorrowsInAbsEntry]
      have hp_sb : (regs.flatMap fun r => ((if r == ρ then [.loanMut ℓ τ] else ([] : List AbsProjEntry)).flatMap shrBorrowsInAbsEntry)) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by split <;> simp [shrBorrowsInAbsEntry]
      have hp_sym : (regs.flatMap fun r => ((if r == ρ then [.loanMut ℓ τ] else ([] : List AbsProjEntry)).flatMap valSymsInAbsEntry)) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by split <;> simp [valSymsInAbsEntry]
      have hp_abs : (regs.flatMap fun r => if r == ρ then [.loanMut ℓ τ] else ([] : List AbsProjEntry)).Perm [.loanMut ℓ τ] := by
        have hp := flatMap_if_beq_perm regs hnd ρ hρ_reg (.loanMut ℓ τ : AbsProjEntry) (fun _ => [])
        simpa [flatMap_const_nil] using hp
      refine ⟨(ValWF.borrowMut_iff _ _).mpr (ValWF.sym _ _), rfl, by simp [SymVal.hasLoans],
        by simp [SymVal.hasResBorrow], fun _ => rfl, fun r e he => ?_, ?_, ?_, ?_, ?_, ?_, fun ℓ' => ?_, ?_, fun _ => ?_, fun _ _ hc => ?_, fun σ' r' _ => ?_⟩
      · dsimp only at he; split at he <;> simp at he; subst he; exact ⟨trivial, trivial⟩
      · intro σ' hor; rcases hor with h1 | ⟨_, e, he, hcs⟩
        · simp only [SymVal.containsSym, beq_iff_eq] at h1; exact h1 ▸ hfrS
        · dsimp only at he; split at he <;> simp at he; subst he; simp [AbsProjEntry.containsSym] at hcs
      · intro ℓ' hor; rcases hor with h1 | ⟨_, e, he, hcl⟩ | hm
        · simp only [SymVal.containsLoan, Bool.or_false, beq_iff_eq] at h1; exact h1 ▸ hfrL
        · dsimp only at he; split at he <;> simp at he; subst he; simp only [AbsProjEntry.containsLoan, beq_iff_eq] at hcl; exact hcl ▸ hfrL
        · cases hm
      · rw [hp_sym, List.append_nil, symsInVal_borrowMut]; simp [symsInVal_sym]
      · exact hp_ml.nodup_iff.mpr (by simp)
      · rw [hp_mb, List.append_nil, mutBorrowsInVal_borrowMut, mutBorrowsInVal_leaf (.sym σ τ) trivial]; simp
      · rw [hp_mb, hp_ml.count_eq ℓ', mutBorrowsInVal_borrowMut, mutBorrowsInVal_leaf (.sym σ τ) trivial]; simp
      · rw [hp_sl]; simp
      · rw [hp_sb, hp_sl, shrBorrowsInVal_borrowMut, shrBorrowsInVal_leaf (.sym σ τ) trivial]; simp
      · rw [hp_sl] at hc; simp at hc
      · rw [cntPerm_sum_map hp_abs (AbsProjEntry.countProjBorrowRegion σ' r'),
          cntPerm_sum_map hp_abs (AbsProjEntry.countProjLoanRegion σ' r')]
        rw [symVal_countSymBRegion_borrowMut, symVal_countSymBRegion_leaf (.sym σ τ) trivial]
        simp [AbsProjEntry.countProjBorrowRegion, AbsProjEntry.countProjLoanRegion]
    | _, _, _, _, _, _, .refMutNested (ρ' := ρ') (τ_in := τ_in) (ℓ := ℓ) (σ := σ) hne hbor _ _ _ hfrL hfrS _, hcov => by
      have hρ'_reg : ρ' ∈ regs := hcov ρ' (by simp [SymTy.allRegions]) hne
      let A_fn : RegionVar → List AbsProjEntry := fun r =>
        (if r == ρ' then [.loanMut ℓ τ_in] else []) ++
        (if r != .erased && τ_in.containsRegion r then [.projLoans σ τ_in [r]] else [])
      have hp_ml : (regs.flatMap fun r => (A_fn r).flatMap mutLoansInAbsEntry).Perm [ℓ] := by
        have h2 : (regs.flatMap fun r => (A_fn r).flatMap mutLoansInAbsEntry) =
            (regs.flatMap fun r => (if r == ρ' then [.loanMut ℓ τ_in] else ([] : List AbsProjEntry)).flatMap mutLoansInAbsEntry) := by
          apply list_flatMap_congr_left; intro r _; dsimp only [A_fn]; rw [List.flatMap_append]
          have h0 : (if r != .erased && τ_in.containsRegion r then [.projLoans σ τ_in [r]] else ([] : List AbsProjEntry)).flatMap mutLoansInAbsEntry = [] := by
            split <;> simp [mutLoansInAbsEntry]
          rw [h0, List.append_nil]
        rw [h2]
        have hp := flatMap_if_beq_map_perm regs hnd ρ' hρ'_reg (.loanMut ℓ τ_in) (fun _ => []) mutLoansInAbsEntry
        simpa [mutLoansInAbsEntry, flatMap_const_nil] using hp
      have hp_sl : (regs.flatMap fun r => (A_fn r).flatMap shrLoansInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by dsimp only [A_fn]; rw [List.flatMap_append]; split <;> split <;> simp [shrLoansInAbsEntry]
      have hp_mb : (regs.flatMap fun r => (A_fn r).flatMap mutBorrowsInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by dsimp only [A_fn]; rw [List.flatMap_append]; split <;> split <;> simp [mutBorrowsInAbsEntry]
      have hp_sb : (regs.flatMap fun r => (A_fn r).flatMap shrBorrowsInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by dsimp only [A_fn]; rw [List.flatMap_append]; split <;> split <;> simp [shrBorrowsInAbsEntry]
      have hp_sym : (regs.flatMap fun r => (A_fn r).flatMap valSymsInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by dsimp only [A_fn]; rw [List.flatMap_append]; split <;> split <;> simp [valSymsInAbsEntry]
      refine ⟨(ValWF.borrowMut_iff _ _).mpr ((ValWF.symB_iff _ _).mpr hbor), rfl, by simp [SymVal.hasLoans],
        by simp [SymVal.hasResBorrow], fun _ => rfl, fun r e he => ?_, ?_, ?_, ?_, ?_, ?_, fun ℓ' => ?_, ?_, fun _ => ?_, fun _ _ hc => ?_, fun σ' r' hne' => ?_⟩
      · rcases List.mem_append.mp he with h1 | h2
        · split at h1 <;> simp at h1; subst h1; exact ⟨trivial, trivial⟩
        · split at h2 <;> simp at h2; rename_i hc; subst h2
          simp only [Bool.and_eq_true, bne_iff_ne] at hc
          exact ⟨hbor, List.cons_ne_nil _ _, by simp, by simp [hc.1.symm], fun r₀ hr₀ => by simp at hr₀; subst hr₀; exact hc.2⟩
      · intro σ' hor; rcases hor with h1 | ⟨r, e, he, hcs⟩
        · simp only [SymVal.containsSym, beq_iff_eq] at h1; exact h1 ▸ hfrS
        · rcases List.mem_append.mp he with h1 | h2
          · split at h1 <;> simp at h1; subst h1; simp [AbsProjEntry.containsSym] at hcs
          · split at h2 <;> simp at h2; subst h2; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs ▸ hfrS
      · intro ℓ' hor; rcases hor with h1 | ⟨r, e, he, hcl⟩ | hm
        · simp only [SymVal.containsLoan, Bool.or_false, beq_iff_eq] at h1; exact h1 ▸ hfrL
        · rcases List.mem_append.mp he with h1 | h2
          · split at h1 <;> simp at h1; subst h1; simp only [AbsProjEntry.containsLoan, beq_iff_eq] at hcl; exact hcl ▸ hfrL
          · split at h2 <;> simp at h2; subst h2; simp [AbsProjEntry.containsLoan] at hcl
        · cases hm
      · rw [hp_sym, List.append_nil, symsInVal_borrowMut, symsInVal_symB]; simp
      · exact hp_ml.nodup_iff.mpr (by simp)
      · rw [hp_mb, List.append_nil, mutBorrowsInVal_borrowMut, mutBorrowsInVal_leaf (.symB σ τ_in) trivial]; simp
      · rw [hp_mb, hp_ml.count_eq ℓ', mutBorrowsInVal_borrowMut, mutBorrowsInVal_leaf (.symB σ τ_in) trivial]; simp
      · rw [hp_sl]; simp
      · rw [hp_sb, hp_sl, shrBorrowsInVal_borrowMut, shrBorrowsInVal_leaf (.symB σ τ_in) trivial]; simp
      · rw [hp_sl] at hc; simp at hc
      · have hB0 : ((regs.flatMap A_fn).map (AbsProjEntry.countProjBorrowRegion σ' r')).sum = 0 :=
          cntList_sum_eq_zero_of_all fun e he => by
            obtain ⟨r, _, hre⟩ := List.mem_flatMap.mp he
            rcases List.mem_append.mp hre with h1 | h2
            · split at h1 <;> simp at h1; subst h1; rfl
            · split at h2 <;> simp at h2; subst h2; rfl
        have hL_eq : ((regs.flatMap A_fn).map (AbsProjEntry.countProjLoanRegion σ' r')).sum =
            if σ' = σ && τ_in.containsRegion r' then 1 else 0 := by
          rw [flatMap_map_sum_eq_call]
          have hsum_single : ∀ r, ((A_fn r).map (AbsProjEntry.countProjLoanRegion σ' r')).sum =
              if r == r' && (σ' == σ && τ_in.containsRegion r') then 1 else 0 := fun r => by
            dsimp only [A_fn]; rw [List.map_append, List.sum_append]
            have h1 : ((if r == ρ' then [AbsProjEntry.loanMut ℓ τ_in] else []).map (AbsProjEntry.countProjLoanRegion σ' r')).sum = 0 := by
              split <;> simp [AbsProjEntry.countProjLoanRegion]
            rw [h1, Nat.zero_add]
            by_cases hcon : (r != .erased && τ_in.containsRegion r) = true
            · simp only [hcon, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
                AbsProjEntry.countProjLoanRegion, List.contains_eq_mem, List.mem_singleton]
              by_cases hr : r = r' <;> by_cases hσ : σ = σ' <;> by_cases htr : τ_in.containsRegion r' = true <;>
                simp [hr, hσ, htr, Ne.symm, hne'] at hcon ⊢
            · have hcf : (r != .erased && τ_in.containsRegion r) = false := Bool.eq_false_iff.mpr hcon
              simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]
              by_cases hr : r = r' <;> by_cases htr : τ_in.containsRegion r' = true
              · subst hr; simp [hne', htr] at hcf
              · simp [htr]
              · simp [hr, Ne.symm]
              · simp [hr, Ne.symm]
          rw [List.map_congr_left (fun r _ => hsum_single r)]
          have hcov_r' : (σ' == σ && τ_in.containsRegion r') = true → r' ∈ regs := fun hc =>
            hcov r' (by simp [SymTy.allRegions, (SymTy.containsRegion_iff_mem_allRegions r' τ_in).mp (Bool.and_eq_true _ _ |>.mp hc).2]) hne'
          simpa [beq_iff_eq] using sum_region_ind_eq r' (σ' == σ && τ_in.containsRegion r') hnd hcov_r'
        have hval : (SymVal.borrowMut ℓ (.symB σ τ_in)).countSymBRegion σ' r' =
            if σ' = σ && τ_in.containsRegion r' then 1 else 0 := by
          rw [symVal_countSymBRegion_borrowMut]; rw [SymVal.countSymBRegion.eq_def]
          by_cases hσ : σ = σ' <;> by_cases htr : τ_in.containsRegion r' = true <;> simp [hσ, htr, hne', Ne.symm]
        rw [hB0, Nat.add_zero, hL_eq, hval]; refine ⟨rfl, ?_⟩; split <;> omega
    | _, _, _, _, _, _, .symProj (τ := τ) (σ := σ) hbor _ hfrS _ _, hcov => by
      let A_fn : RegionVar → List AbsProjEntry := fun r =>
        if r != .erased && τ.containsRegion r then [.projLoans σ τ [r]] else []
      have hp_ml : (regs.flatMap fun r => (A_fn r).flatMap mutLoansInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by dsimp only [A_fn]; split <;> simp [mutLoansInAbsEntry]
      have hp_sl : (regs.flatMap fun r => (A_fn r).flatMap shrLoansInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by dsimp only [A_fn]; split <;> simp [shrLoansInAbsEntry]
      have hp_mb : (regs.flatMap fun r => (A_fn r).flatMap mutBorrowsInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by dsimp only [A_fn]; split <;> simp [mutBorrowsInAbsEntry]
      have hp_sb : (regs.flatMap fun r => (A_fn r).flatMap shrBorrowsInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by dsimp only [A_fn]; split <;> simp [shrBorrowsInAbsEntry]
      have hp_sym : (regs.flatMap fun r => (A_fn r).flatMap valSymsInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by dsimp only [A_fn]; split <;> simp [valSymsInAbsEntry]
      refine ⟨(ValWF.symB_iff _ _).mpr hbor, rfl, by simp [SymVal.hasLoans], by simp [SymVal.hasResBorrow],
        fun _ => rfl, fun r e he => ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_, fun _ => ?_, fun _ _ hc => ?_, fun σ' r' hne' => ?_⟩
      · dsimp only at he; split at he <;> simp at he; rename_i hc; subst he
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        exact ⟨hbor, List.cons_ne_nil _ _, by simp, by simp [hc.1.symm], fun r₀ hr₀ => by simp at hr₀; subst hr₀; exact hc.2⟩
      · intro σ' hor; rcases hor with h1 | ⟨r, e, he, hcs⟩
        · simp only [SymVal.containsSym, beq_iff_eq] at h1; exact h1 ▸ hfrS
        · dsimp only at he; split at he <;> simp at he; subst he; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs ▸ hfrS
      · intro ℓ' hor; rcases hor with h1 | ⟨r, e, he, hcl⟩ | hm
        · simp [SymVal.containsLoan] at h1
        · dsimp only at he; split at he <;> simp at he; subst he; simp [AbsProjEntry.containsLoan] at hcl
        · cases hm
      · rw [hp_sym, List.append_nil, symsInVal_symB]; simp
      · rw [hp_ml]; exact .nil
      · rw [hp_mb, List.append_nil, mutBorrowsInVal_leaf (.symB σ τ) trivial]; exact .nil
      · rw [hp_mb, hp_ml, mutBorrowsInVal_leaf (.symB σ τ) trivial]; simp
      · rw [hp_sl]; simp
      · rw [hp_sb, hp_sl, shrBorrowsInVal_leaf (.symB σ τ) trivial]; simp
      · rw [hp_sl] at hc; simp at hc
      · have hB0 : ((regs.flatMap A_fn).map (AbsProjEntry.countProjBorrowRegion σ' r')).sum = 0 :=
          cntList_sum_eq_zero_of_all fun e he => by
            obtain ⟨r, _, hre⟩ := List.mem_flatMap.mp he; dsimp only [A_fn] at hre; split at hre <;> simp at hre; subst hre; rfl
        have hL_eq : ((regs.flatMap A_fn).map (AbsProjEntry.countProjLoanRegion σ' r')).sum =
            if σ' = σ && τ.containsRegion r' then 1 else 0 := by
          rw [flatMap_map_sum_eq_call]
          have hsum_single : ∀ r, ((A_fn r).map (AbsProjEntry.countProjLoanRegion σ' r')).sum =
              if r == r' && (σ' == σ && τ.containsRegion r') then 1 else 0 := fun r => by
            dsimp only [A_fn]
            by_cases hcon : (r != .erased && τ.containsRegion r) = true
            · simp only [hcon, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
                AbsProjEntry.countProjLoanRegion, List.contains_eq_mem, List.mem_singleton]
              by_cases hr : r = r' <;> by_cases hσ : σ = σ' <;> by_cases htr : τ.containsRegion r' = true <;>
                simp [hr, hσ, htr, Ne.symm, hne'] at hcon ⊢
            · have hcf : (r != .erased && τ.containsRegion r) = false := Bool.eq_false_iff.mpr hcon
              simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]
              by_cases hr : r = r' <;> by_cases htr : τ.containsRegion r' = true
              · subst hr; simp [hne', htr] at hcf
              · simp [htr]
              · simp [hr, Ne.symm]
              · simp [hr, Ne.symm]
          rw [List.map_congr_left (fun r _ => hsum_single r)]
          have hcov_r' : (σ' == σ && τ.containsRegion r') = true → r' ∈ regs := fun hc =>
            hcov r' ((SymTy.containsRegion_iff_mem_allRegions r' τ).mp (Bool.and_eq_true _ _ |>.mp hc).2) hne'
          simpa [beq_iff_eq] using sum_region_ind_eq r' (σ' == σ && τ.containsRegion r') hnd hcov_r'
        have hval : (SymVal.symB σ τ).countSymBRegion σ' r' = if σ' = σ && τ.containsRegion r' then 1 else 0 := by
          rw [SymVal.countSymBRegion.eq_def]
          by_cases hσ : σ = σ' <;> by_cases htr : τ.containsRegion r' = true <;> simp [hσ, htr, hne', Ne.symm]
        rw [hB0, Nat.add_zero, hL_eq, hval]; refine ⟨rfl, ?_⟩; split <;> omega
  termination_by _ τ _ _ _ _ => sizeOf τ

  private theorem projOutputDagList_wf_props (krate : Crate) (regs : List RegionVar) (hnd : regs.Nodup) :
      ∀ {Ω : SymState} {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry}
        {S : List (LLBC.Loan × SymTy)},
        ProjOutputDagList Ω τs vs A P S →
        (∀ r ∈ τs.flatMap SymTy.allRegions, r ≠ .erased → r ∈ regs) →
        (∀ v ∈ vs, ValWF krate false v false) ∧
        (∀ v ∈ vs, v.isLoanShr = false ∧ v.hasLoans = false ∧ v.hasResBorrow = false) ∧
        (∀ r, P r = []) ∧
        (∀ r, ∀ e ∈ A r, AbsEntryWF krate e ∧ AbsEntryMaskWF e) ∧
        (∀ σ, (vs.any (·.containsSym σ) = true ∨ AbsMapDag.containsSym A σ) → Ω.SymFresh σ) ∧
        (∀ ℓ, (vs.any (·.containsLoan ℓ) = true ∨ AbsMapDag.containsLoan A ℓ ∨ ℓ ∈ S.map Prod.fst) → Ω.LoanFresh ℓ) ∧
        (vs.flatMap symsInVal ++ regs.flatMap (fun r => (A r).flatMap valSymsInAbsEntry)).Nodup ∧
        (regs.flatMap (fun r => (A r).flatMap mutLoansInAbsEntry)).Nodup ∧
        (vs.flatMap mutBorrowsInVal ++ regs.flatMap (fun r => (A r).flatMap mutBorrowsInAbsEntry)).Nodup ∧
        (∀ ℓ, (vs.flatMap mutBorrowsInVal).count ℓ + (regs.flatMap (fun r => (A r).flatMap mutBorrowsInAbsEntry)).count ℓ =
          (regs.flatMap (fun r => (A r).flatMap mutLoansInAbsEntry)).count ℓ) ∧
        (S.map Prod.fst ++ regs.flatMap (fun r => (A r).flatMap shrLoansInAbsEntry)).Nodup ∧
        (∀ ℓ, (vs.flatMap shrBorrowsInVal).count ℓ + (regs.flatMap (fun r => (A r).flatMap shrBorrowsInAbsEntry)).count ℓ =
          (S.map Prod.fst).count ℓ + (regs.flatMap (fun r => (A r).flatMap shrLoansInAbsEntry)).count ℓ) ∧
        (∀ ℓ, ℓ ∈ regs.flatMap (fun r => (A r).flatMap mutLoansInAbsEntry) →
          ℓ ∉ S.map Prod.fst ++ regs.flatMap (fun r => (A r).flatMap shrLoansInAbsEntry)) ∧
        (∀ σ r, r ≠ .erased →
          (vs.map (SymVal.countSymBRegion σ r)).sum + ((regs.flatMap A).map (AbsProjEntry.countProjBorrowRegion σ r)).sum =
            ((regs.flatMap A).map (AbsProjEntry.countProjLoanRegion σ r)).sum ∧
          ((regs.flatMap A).map (AbsProjEntry.countProjLoanRegion σ r)).sum ≤ 1)
    | _, _, _, _, _, _, .nil, _ => by
      refine ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun _ => rfl, (fun _ _ h => nomatch h),
        fun _ hor => ?_, fun _ hor => ?_, by simp [flatMap_const_nil], by simp [flatMap_const_nil],
        by simp [flatMap_const_nil], fun _ => by simp [flatMap_const_nil], by simp [flatMap_const_nil],
        fun _ => by simp [flatMap_const_nil], fun _ hm => ?_,
        fun _ _ _ => ⟨by simp [flatMap_const_nil], by simp [flatMap_const_nil]⟩⟩
      · rcases hor with h1 | ⟨_, _, hm, _⟩; simp at h1; cases hm
      · rcases hor with h1 | ⟨_, _, hm, _⟩ | hm; simp at h1; cases hm; cases hm
      · simp [flatMap_const_nil] at hm
    | _, t :: ts, v :: vs, _, _, _, .cons (A_head := Ah) (P_head := Ph) (A_tail := At) (P_tail := Pt)
        (S_head := Sh) (S_tail := St) hhead htail hdisj hdisjS, hcov => by
      have ih1 := projOutputDag_wf_props krate regs hnd hhead (fun r hr => hcov r (List.mem_append_left _ hr))
      have ih2 := projOutputDagList_wf_props krate regs hnd htail (fun r hr => hcov r (List.mem_append_right _ hr))
      rcases ih1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
      rcases ih2 with ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14⟩
      have hsym_disj : ∀ σ ∈ symsInVal v ++ regs.flatMap (fun r => (Ah r).flatMap valSymsInAbsEntry),
          σ ∉ vs.flatMap symsInVal ++ regs.flatMap (fun r => (At r).flatMap valSymsInAbsEntry) := fun σ hm1 hm2 => by
        have hc1 : v.containsSym σ = true ∨ AbsMapDag.containsSym Ah σ := by
          rcases List.mem_append.mp hm1 with h_v | h_A
          · exact Or.inl ((mem_symsInVal_iff σ v).mp h_v)
          · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
            obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
            exact Or.inr ⟨r, e, he, absEntry_containsSym_of_vs hmem⟩
        have d := hdisj.1 σ (hc1.imp id Or.inl)
        rcases List.mem_append.mp hm2 with h_vs | h_At
        · obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp h_vs
          have ha : vs.any (·.containsSym σ) = true := List.any_eq_true.mpr ⟨w, hw, (mem_symsInVal_iff σ w).mp hwm⟩
          rw [d.1] at ha; cases ha
        · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_At
          obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
          exact d.2.1 ⟨r, e, he, absEntry_containsSym_of_vs hmem⟩
      have hloan_disj_head : ∀ ℓ, (ℓ ∈ mutLoansInVal v ++ regs.flatMap (fun r => (Ah r).flatMap mutLoansInAbsEntry) ∨
          ℓ ∈ mutBorrowsInVal v ++ regs.flatMap (fun r => (Ah r).flatMap mutBorrowsInAbsEntry) ∨
          ℓ ∈ Sh.map Prod.fst ++ regs.flatMap (fun r => (Ah r).flatMap shrLoansInAbsEntry) ∨
          ℓ ∈ shrBorrowsInVal v ++ regs.flatMap (fun r => (Ah r).flatMap shrBorrowsInAbsEntry)) →
          ℓ ∉ vs.flatMap mutLoansInVal ++ regs.flatMap (fun r => (At r).flatMap mutLoansInAbsEntry) ∧
          ℓ ∉ vs.flatMap mutBorrowsInVal ++ regs.flatMap (fun r => (At r).flatMap mutBorrowsInAbsEntry) ∧
          ℓ ∉ St.map Prod.fst ++ regs.flatMap (fun r => (At r).flatMap shrLoansInAbsEntry) ∧
          ℓ ∉ vs.flatMap shrBorrowsInVal ++ regs.flatMap (fun r => (At r).flatMap shrBorrowsInAbsEntry) := fun ℓ hℓ => by
        have hc1 : v.containsLoan ℓ = true ∨ AbsMapDag.containsLoan Ah ℓ := by
          rcases hℓ with hm | hm | hm | hm
          · rcases List.mem_append.mp hm with h_v | h_A
            · exact Or.inl (symVal_containsLoan_of_ml h_v)
            · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
              obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
              exact Or.inr ⟨r, e, he, absEntry_containsLoan_of_ml hmem⟩
          · rcases List.mem_append.mp hm with h_v | h_A
            · exact Or.inl (symVal_containsLoan_of_mb h_v)
            · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
              obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
              exact Or.inr ⟨r, e, he, absEntry_containsLoan_of_mb hmem⟩
          · rcases List.mem_append.mp hm with h_S | h_A
            · have hcnt := h14 ℓ
              have hp1 : 1 ≤ (Sh.map Prod.fst).count ℓ := List.count_pos_iff.mpr h_S
              by_cases hvs : ℓ ∈ shrBorrowsInVal v
              · exact Or.inl (symVal_containsLoan_of_sb hvs)
              · have hvs0 : (shrBorrowsInVal v).count ℓ = 0 := List.count_eq_zero.mpr hvs
                have h_sb : 1 ≤ (regs.flatMap (fun r => (Ah r).flatMap shrBorrowsInAbsEntry)).count ℓ := by omega
                obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h_sb)
                obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
                exact Or.inr ⟨r, e, he, absEntry_containsLoan_of_sb hmem⟩
            · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
              obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
              exact Or.inr ⟨r, e, he, absEntry_containsLoan_of_sl hmem⟩
          · rcases List.mem_append.mp hm with h_v | h_A
            · exact Or.inl (symVal_containsLoan_of_sb h_v)
            · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
              obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
              exact Or.inr ⟨r, e, he, absEntry_containsLoan_of_sb hmem⟩
        have d := hdisj.2 ℓ (hc1.imp id Or.inl)
        refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
        · rcases List.mem_append.mp hm with h_v | h_A
          · obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp h_v
            have ha : vs.any (·.containsLoan ℓ) = true := List.any_eq_true.mpr ⟨w, hw, symVal_containsLoan_of_ml hwm⟩
            rw [d.1] at ha; cases ha
          · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
            obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
            exact d.2.1 ⟨r, e, he, absEntry_containsLoan_of_ml hmem⟩
        · rcases List.mem_append.mp hm with h_v | h_A
          · obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp h_v
            have ha : vs.any (·.containsLoan ℓ) = true := List.any_eq_true.mpr ⟨w, hw, symVal_containsLoan_of_mb hwm⟩
            rw [d.1] at ha; cases ha
          · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
            obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
            exact d.2.1 ⟨r, e, he, absEntry_containsLoan_of_mb hmem⟩
        · rcases List.mem_append.mp hm with h_S | h_A
          · have hcnt := t12 ℓ
            have hp1 : 1 ≤ (St.map Prod.fst).count ℓ := List.count_pos_iff.mpr h_S
            by_cases hvs : ℓ ∈ vs.flatMap shrBorrowsInVal
            · obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hvs
              have ha : vs.any (·.containsLoan ℓ) = true := List.any_eq_true.mpr ⟨w, hw, symVal_containsLoan_of_sb hwm⟩
              rw [d.1] at ha; cases ha
            · have hvs0 : (vs.flatMap shrBorrowsInVal).count ℓ = 0 := List.count_eq_zero.mpr hvs
              have h_sb : 1 ≤ (regs.flatMap (fun r => (At r).flatMap shrBorrowsInAbsEntry)).count ℓ := by omega
              obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h_sb)
              obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
              exact d.2.1 ⟨r, e, he, absEntry_containsLoan_of_sb hmem⟩
          · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
            obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
            exact d.2.1 ⟨r, e, he, absEntry_containsLoan_of_sl hmem⟩
        · rcases List.mem_append.mp hm with h_v | h_A
          · obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp h_v
            have ha : vs.any (·.containsLoan ℓ) = true := List.any_eq_true.mpr ⟨w, hw, symVal_containsLoan_of_sb hwm⟩
            rw [d.1] at ha; cases ha
          · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
            obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
            exact d.2.1 ⟨r, e, he, absEntry_containsLoan_of_sb hmem⟩
      have hp_sym := flatMap_append_abs_perm_call regs Ah At valSymsInAbsEntry
      have hp_ml := flatMap_append_abs_perm_call regs Ah At mutLoansInAbsEntry
      have hp_mb := flatMap_append_abs_perm_call regs Ah At mutBorrowsInAbsEntry
      have hp_sl := flatMap_append_abs_perm_call regs Ah At shrLoansInAbsEntry
      have hp_sb := flatMap_append_abs_perm_call regs Ah At shrBorrowsInAbsEntry
      have hp_abs := flatMap_append_entries_perm_call regs Ah At
      have perm4 : ∀ {γ : Type} (a b c d : List γ), ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
        intro γ a b c d; simp only [List.append_assoc]; exact List.Perm.append_left a (List.perm_append_comm_assoc b c d)
      refine ⟨fun w hw => (List.mem_cons.mp hw).elim (· ▸ h1) (t1 w),
        fun w hw => (List.mem_cons.mp hw).elim (· ▸ ⟨h2, h3, h4⟩) (t2 w),
        fun r => by dsimp only; rw [h5 r, t3 r]; rfl,
        fun r e he => (List.mem_append.mp he).elim (h6 r e) (t4 r e),
        fun σ hor => ?_, fun ℓ hor => ?_, ?_, ?_, ?_, fun ℓ => ?_, ?_, fun ℓ => ?_, fun ℓ hm => ?_, fun σ r hne => ?_⟩
      · rcases hor with h_v | ⟨r, e, he, hcs⟩
        · simp only [List.any_cons, Bool.or_eq_true] at h_v
          rcases h_v with h_1 | h_2; exact h7 σ (Or.inl h_1); exact t5 σ (Or.inl h_2)
        · rcases List.mem_append.mp he with he1 | he2
          · exact h7 σ (Or.inr ⟨r, e, he1, hcs⟩)
          · exact t5 σ (Or.inr ⟨r, e, he2, hcs⟩)
      · rcases hor with h_v | ⟨r, e, he, hcl⟩ | h_S
        · simp only [List.any_cons, Bool.or_eq_true] at h_v
          rcases h_v with h_1 | h_2; exact h8 ℓ (Or.inl h_1); exact t6 ℓ (Or.inl h_2)
        · rcases List.mem_append.mp he with he1 | he2
          · exact h8 ℓ (Or.inr (Or.inl ⟨r, e, he1, hcl⟩))
          · exact t6 ℓ (Or.inr (Or.inl ⟨r, e, he2, hcl⟩))
        · rw [List.map_append, List.mem_append] at h_S
          rcases h_S with h1' | h2'; exact h8 ℓ (Or.inr (Or.inr h1')); exact t6 ℓ (Or.inr (Or.inr h2'))
      · have hp : (List.flatMap symsInVal (v :: vs) ++ regs.flatMap (fun r => (Ah r ++ At r).flatMap valSymsInAbsEntry)).Perm
            ((symsInVal v ++ regs.flatMap (fun r => (Ah r).flatMap valSymsInAbsEntry)) ++
             (vs.flatMap symsInVal ++ regs.flatMap (fun r => (At r).flatMap valSymsInAbsEntry))) := by
          rw [List.flatMap_cons]; exact (List.Perm.append_left _ hp_sym).trans (perm4 _ _ _ _)
        exact hp.nodup_iff.mpr (List.nodup_append.mpr ⟨h9, t7, fun a ha b hb he => hsym_disj a ha (he ▸ hb)⟩)
      · exact hp_ml.nodup_iff.mpr (List.nodup_append.mpr ⟨h10, t8, fun ℓ hm1 b hm2 he =>
          (hloan_disj_head ℓ (Or.inl (List.mem_append_right _ hm1))).1 (List.mem_append_right _ (he ▸ hm2))⟩)
      · have hp : (List.flatMap mutBorrowsInVal (v :: vs) ++ regs.flatMap (fun r => (Ah r ++ At r).flatMap mutBorrowsInAbsEntry)).Perm
            ((mutBorrowsInVal v ++ regs.flatMap (fun r => (Ah r).flatMap mutBorrowsInAbsEntry)) ++
             (vs.flatMap mutBorrowsInVal ++ regs.flatMap (fun r => (At r).flatMap mutBorrowsInAbsEntry))) := by
          rw [List.flatMap_cons]; exact (List.Perm.append_left _ hp_mb).trans (perm4 _ _ _ _)
        exact hp.nodup_iff.mpr (List.nodup_append.mpr ⟨h11, t9, fun ℓ hm1 b hm2 he =>
          (hloan_disj_head ℓ (Or.inr (Or.inl hm1))).2.1 (he ▸ hm2)⟩)
      · rw [List.flatMap_cons, List.count_append, hp_mb.count_eq ℓ, List.count_append,
          hp_ml.count_eq ℓ, List.count_append]
        have := h12 ℓ; have := t10 ℓ; omega
      · have hp : ((Sh ++ St).map Prod.fst ++ regs.flatMap (fun r => (Ah r ++ At r).flatMap shrLoansInAbsEntry)).Perm
            ((Sh.map Prod.fst ++ regs.flatMap (fun r => (Ah r).flatMap shrLoansInAbsEntry)) ++
             (St.map Prod.fst ++ regs.flatMap (fun r => (At r).flatMap shrLoansInAbsEntry))) := by
          rw [List.map_append]; exact (List.Perm.append_left _ hp_sl).trans (perm4 _ _ _ _)
        exact hp.nodup_iff.mpr (List.nodup_append.mpr ⟨h13, t11, fun ℓ hm1 b hm2 he =>
          (hloan_disj_head ℓ (Or.inr (Or.inr (Or.inl hm1)))).2.2.1 (he ▸ hm2)⟩)
      · rw [List.flatMap_cons, List.count_append, hp_sb.count_eq ℓ, List.count_append,
          List.map_append, List.count_append, hp_sl.count_eq ℓ, List.count_append]
        have := h14 ℓ; have := t12 ℓ; omega
      · dsimp only at hm ⊢; rw [hp_ml.mem_iff, List.mem_append] at hm
        intro hc; rcases List.mem_append.mp hc with hS | hA
        · rw [List.map_append] at hS; rcases List.mem_append.mp hS with hS1 | hS2
          · rcases hm with hM1 | hM2
            · exact h15 ℓ hM1 (List.mem_append_left _ hS1)
            · exact (hloan_disj_head ℓ (Or.inr (Or.inr (Or.inl (List.mem_append_left _ hS1))))).1
                (List.mem_append_right _ hM2)
          · rcases hm with hM1 | hM2
            · exact (hloan_disj_head ℓ (Or.inl (List.mem_append_right _ hM1))).2.2.1 (List.mem_append_left _ hS2)
            · exact t13 ℓ hM2 (List.mem_append_left _ hS2)
        · rw [hp_sl.mem_iff, List.mem_append] at hA; rcases hA with hA1 | hA2
          · rcases hm with hM1 | hM2
            · exact h15 ℓ hM1 (List.mem_append_right _ hA1)
            · exact (hloan_disj_head ℓ (Or.inr (Or.inr (Or.inl (List.mem_append_right _ hA1))))).1
                (List.mem_append_right _ hM2)
          · rcases hm with hM1 | hM2
            · exact (hloan_disj_head ℓ (Or.inl (List.mem_append_right _ hM1))).2.2.1 (List.mem_append_right _ hA2)
            · exact t13 ℓ hM2 (List.mem_append_right _ hA2)
      · rw [List.map_cons, List.sum_cons, cntPerm_sum_map hp_abs (AbsProjEntry.countProjBorrowRegion σ r),
          cntPerm_sum_map hp_abs (AbsProjEntry.countProjLoanRegion σ r), List.map_append, List.sum_append,
          List.map_append, List.sum_append]
        have := h16 σ r hne; have := t14 σ r hne
        have hnotBoth : ¬ (1 ≤ ((regs.flatMap Ah).map (AbsProjEntry.countProjLoanRegion σ r)).sum ∧
            1 ≤ ((regs.flatMap At).map (AbsProjEntry.countProjLoanRegion σ r)).sum) := by
          rintro ⟨hp1, hp2⟩
          obtain ⟨e1, he1, hc1⟩ := ProjCoverageWF.cntExists_pos_of_sum_pos hp1
          obtain ⟨r1, _, he1'⟩ := List.mem_flatMap.mp he1
          obtain ⟨e2, he2, hc2⟩ := ProjCoverageWF.cntExists_pos_of_sum_pos hp2
          obtain ⟨r2, _, he2'⟩ := List.mem_flatMap.mp he2
          exact (hdisj.1 σ (Or.inr (Or.inl ⟨r1, e1, he1', absEntry_containsSym_of_projL hc1⟩))).2.1
            ⟨r2, e2, he2', absEntry_containsSym_of_projL hc2⟩
        omega
  termination_by _ τs _ _ _ _ => sizeOf τs
end

mutual
  private theorem callArgToAbs_canUnfoldShared_noMut {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry},
        τ.canUnfoldShared = true →
        CallArgToAbs krate opaqueAdts Ω_in τ v A P →
        (∀ r, ∀ e ∈ A r, ∃ ℓ ty, e = .borrowShr ℓ ty) ∧ (∀ r, P r = [])
    | _, _, _, _, _, .plain _ _ _ => ⟨(fun _ _ hm => nomatch hm), fun _ => rfl⟩
    | _, _, _, _, _, .sharedStatic _ _ => ⟨(fun _ _ hm => nomatch hm), fun _ => rfl⟩
    | _, _, _, _, _, .shared _ _ _ =>
      ⟨fun r e he => by dsimp only at he; split at he <;> simp at he; exact ⟨_, _, he⟩, fun _ => rfl⟩
    | _, _, _, _, _, .sharedUnfold _ _ hunf' _ _ _ _ hinner => by
      have ih := callArgToAbs_canUnfoldShared_noMut hunf' hinner
      refine ⟨fun r e he => ?_, ih.2⟩
      dsimp only [dagAppendDedupLoanShr] at he
      rw [List.mem_append] at he
      rcases he with h1 | h2
      · split at h1 <;> simp at h1; exact ⟨_, _, h1⟩
      · exact ih.1 r e (List.mem_filter.mp h2).1
    | _, _, _, _, hunf, .box _ hinner =>
      callArgToAbs_canUnfoldShared_noMut (by simpa [SymTy.canUnfoldShared] using hunf) hinner
    | _, _, _, _, hunf, .pattern _ hinner =>
      callArgToAbs_canUnfoldShared_noMut (by simpa [SymTy.canUnfoldShared] using hunf) hinner
    | .tuple τs, _, _, _, hunf, .tuple hlist => by
      have hall : ∀ t ∈ τs, t.canUnfoldShared = true := fun t ht => by
        simp only [SymTy.canUnfoldShared, List.all_eq_true, List.mem_attach, true_implies] at hunf
        exact hunf ⟨t, ht⟩
      exact callArgsToAbs_canUnfoldShared_noMut hall hlist
    | _, _, _, _, hunf, .«mut» _ _ _ _ | _, _, _, _, hunf, .refMutNestedSym _ _ _ _ _ _ _ => by
      simp [SymTy.canUnfoldShared] at hunf
    | τ₀, _, _, _, hunf, .symProj _ _ hhead _ _ => by
      cases τ₀ <;> simp [SymTy.isSymProjHeadDag] at hhead <;> simp [SymTy.canUnfoldShared] at hunf

  private theorem callArgsToAbs_canUnfoldShared_noMut {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry},
        (∀ t ∈ τs, t.canUnfoldShared = true) →
        CallArgsToAbs krate opaqueAdts Ω_in τs vs A P →
        (∀ r, ∀ e ∈ A r, ∃ ℓ ty, e = .borrowShr ℓ ty) ∧ (∀ r, P r = [])
    | _, _, _, _, _, .nil => ⟨(fun _ _ hm => nomatch hm), fun _ => rfl⟩
    | _ :: _, _, _, _, hts, .cons hhd htl => by
      have ih1 := callArgToAbs_canUnfoldShared_noMut (hts _ (.head _)) hhd
      have ih2 := callArgsToAbs_canUnfoldShared_noMut (fun t ht => hts t (.tail _ ht)) htl
      exact ⟨fun r e he => (List.mem_append.mp he).elim (ih1.1 r e) (ih2.1 r e),
        fun r => by simp [ih1.2 r, ih2.2 r]⟩
end

private theorem readTarget_loanShr_containsBorrowShrRes {Ω : SymState} {t : SymReadTarget}
    {ℓ₀ : LLBC.Loan} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hread : t.read? Ω = some (.loanShr ℓ₀ snap))
    {ℓ : LLBC.Loan} (hc : snap.containsBorrowShrRes ℓ = true) :
    Ω.containsBorrowShrRes ℓ := by
  have hc' : (SymVal.loanShr ℓ₀ snap).containsBorrowShrRes ℓ = true := by simpa [SymVal.containsBorrowShrRes] using hc
  cases t with
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
  | symHole h =>
    have hmem := srelWF_hole_read?_contains_env hread (SymVal.containsBorrowShrRes ℓ)
      (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ
      (fun w => by simp [List.mem_append, mem_shrOrResBorrowsInVal_iff])
      (fun C hm => (List.mem_append.mp hm).elim
        (fun h1 => List.mem_append_left _ ((mem_shrBorrowsInVal_plug C _ ℓ).mpr (Or.inr h1)))
        (fun h2 => List.mem_append_right _ ((mem_resBorrowsInVal_plug C _ ℓ).mpr (Or.inr h2)))) hc'
    exact hmem.elim (fun ⟨x, w, hx, hcw⟩ => Or.inl ⟨x, w, hx, hcw⟩)
      (fun ⟨u, w, hu, hcw⟩ => Or.inr (Or.inl ⟨u, w, hu, hcw⟩))
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hread
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hread <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hread <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hread
    rcases hread with ⟨v_root, hv, hex⟩; rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex
    have hv_mem : ℓ ∈ shrBorrowsInVal (C.plug (.loanShr ℓ₀ snap)) ++ resBorrowsInVal (C.plug (.loanShr ℓ₀ snap)) := by
      rcases (mem_shrOrResBorrowsInVal_iff ℓ (.loanShr ℓ₀ snap)).mpr hc' with h1 | h2
      · exact List.mem_append_left _ ((mem_shrBorrowsInVal_plug C _ ℓ).mpr (Or.inr h1))
      · exact List.mem_append_right _ ((mem_resBorrowsInVal_plug C _ ℓ).mpr (Or.inr h2))
    have hc_root : (C.plug (.loanShr ℓ₀ snap)).containsBorrowShrRes ℓ = true :=
      (mem_shrOrResBorrowsInVal_iff ℓ _).mp (List.mem_append.mp hv_mem)
    refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
    cases e with
    | borrowMut _ _ =>
      simp only [AbsProjEntry.val?, Option.some.injEq] at hv
      rw [← hv] at hc_root
      simpa [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes] using hc_root
    | loanShr _ _ =>
      simp only [AbsProjEntry.val?, Option.some.injEq] at hv
      rw [← hv] at hc_root
      simp only [SymVal.containsBorrowShrRes] at hc_root
      simp [AbsProjEntry.containsBorrowShrRes, hc_root]
    | _ => simp [AbsProjEntry.val?] at hv

mutual
  private theorem callArgToAbs_wf_props (krate : Crate) (opaqueAdts : List TypeDeclId)
      (regs : List RegionVar) (hnd : regs.Nodup) :
      ∀ {Ω_in : SymState} {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry},
        CallArgToAbs krate opaqueAdts Ω_in τ v A P →
        (∀ r, P r = []) →
        (∀ r ∈ τ.allRegions, r ≠ .erased → r ∈ regs) →
        (∀ r, ∀ e ∈ A r, AbsEntryWF krate e ∧ AbsEntryMaskWF e) ∧
        (∀ r, ∀ e ∈ A r, mutLoansInAbsEntry e = [] ∧ shrLoansInAbsEntry e = [] ∧
          valSymsInAbsEntry e = [] ∧ resBorrowsInAbsEntry e = [] ∧
          ∀ ℓ s, e ≠ .loanShr ℓ s) ∧
        (∀ ℓ, (regs.flatMap (fun r => (A r).flatMap mutBorrowsInAbsEntry)).count ℓ = (mutBorrowsInVal v).count ℓ) ∧
        (∀ r, ∀ e ∈ A r, ∀ ℓ, ℓ ∈ shrBorrowsInAbsEntry e →
          v.containsBorrowShrRes ℓ = true ∨ Ω_in.containsBorrowShrRes ℓ) ∧
        (∀ σ r, ((regs.flatMap A).map (AbsProjEntry.countProjLoanRegion σ r)).sum = 0)
    | _, _, _, _, _, .plain _ hnoLB _, _, _ => by
      obtain ⟨_, _, hmb, _, _, _⟩ := SymVal.hasNoLoansOrBorrows_true_imp _ hnoLB
      exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
        fun ℓ => by simp [hmb, flatMap_const_nil], (fun _ _ h => nomatch h),
        fun _ _ => by simp [flatMap_const_nil]⟩
    | _, _, _, _, _, .tuple hlist, hP, hcov => by
      have ih := callArgsToAbs_wf_props krate opaqueAdts regs hnd hlist hP (fun r hr hne => by
        simp only [SymTy.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hcov
        obtain ⟨t, ht, hrt⟩ := List.mem_flatMap.mp hr; exact hcov r ⟨t, ht, hrt⟩ hne)
      refine ⟨ih.1, ih.2.1, fun ℓ => by simpa [mutBorrowsInVal, collectInVal_tuple] using ih.2.2.1 ℓ,
        fun r e he ℓ hℓ => (ih.2.2.2.1 r e he ℓ hℓ).imp (fun h => by
          simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h ⊢
          obtain ⟨x, hx, hcx⟩ := h; exact ⟨x, hx, hcx⟩) id,
        ih.2.2.2.2⟩
    | _, _, _, _, _, .box _ hinner, hP, hcov => by
      have ih := callArgToAbs_wf_props krate opaqueAdts regs hnd hinner hP
        (fun r hr hne => hcov r (by simpa [SymTy.allRegions] using hr) hne)
      exact ⟨ih.1, ih.2.1, fun ℓ => by simpa [mutBorrowsInVal, collectInVal_box] using ih.2.2.1 ℓ,
        fun r e he ℓ hℓ => (ih.2.2.2.1 r e he ℓ hℓ).imp (fun h => by simpa [SymVal.containsBorrowShrRes] using h) id,
        ih.2.2.2.2⟩
    | _, _, _, _, _, .pattern _ hinner, hP, hcov =>
      callArgToAbs_wf_props krate opaqueAdts regs hnd hinner hP
        (fun r hr hne => hcov r (by simpa [SymTy.allRegions] using hr) hne)
    | _, _, _, _, _, .sharedStatic (ℓ := ℓ₀) (ty' := ty') _ _, _, _ =>
      ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
        fun ℓ => by rw [mutBorrowsInVal_leaf (.borrowShr ℓ₀ ty') trivial]; simp [flatMap_const_nil],
        (fun _ _ h => nomatch h), fun _ _ => by simp [flatMap_const_nil]⟩
    | _, _, _, _, _, .shared (ρ := ρ) (τ := τ₀) (ℓ := ℓ₀) (ty' := ty') _ _ _, _, _ => by
      refine ⟨fun r e he => ?_, fun r e he => ?_, fun ℓ => ?_, fun r e he ℓ hℓ => ?_, fun σ r => ?_⟩
      · dsimp only at he; split at he <;> simp at he; subst he; exact ⟨trivial, trivial⟩
      · dsimp only at he; split at he <;> simp at he; subst he; exact ⟨rfl, rfl, rfl, rfl, fun _ _ hc => by cases hc⟩
      · rw [mutBorrowsInVal_leaf (.borrowShr ℓ₀ ty') trivial, List.count_nil, List.count_eq_zero, List.mem_flatMap]
        rintro ⟨r', _, hr'⟩; obtain ⟨e, he, hmb⟩ := List.mem_flatMap.mp hr'
        dsimp only at he; split at he <;> simp at he; subst he; cases hmb
      · dsimp only at he; split at he <;> simp at he; subst he
        simp only [shrBorrowsInAbsEntry, List.mem_singleton] at hℓ; subst hℓ
        exact Or.inl (by simp [SymVal.containsBorrowShrRes])
      · apply cntList_sum_eq_zero_of_all; intro e he
        obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp he; split at hr' <;> simp at hr'; subst hr'; rfl
    | _, _, _, _, _, .sharedUnfold (ρ := ρ) (τ := τ) (ℓ := ℓ₀) (ty' := ty') (A_inner := A_in) (P_inner := P_in)
        hne _ hunf _ _ ht hread hinner, hP, hcov => by
      have ih_sh := callArgToAbs_canUnfoldShared_noMut hunf hinner
      have ih := callArgToAbs_wf_props krate opaqueAdts regs hnd hinner ih_sh.2
        (fun r hr hne' => hcov r (by simp [SymTy.allRegions, hr]) hne')
      have hdag : ∀ r, dagAppendDedupLoanShr (if r == ρ then [.borrowShr ℓ₀ τ] else []) (A_in r) =
          (if r == ρ then [.borrowShr ℓ₀ τ] else []) ++ A_in r := fun r => by
        dsimp only [dagAppendDedupLoanShr]; congr 1
        apply List.filter_eq_self.mpr; intro e he
        obtain ⟨ℓ', ty', rfl⟩ := ih_sh.1 r e he; rfl
      refine ⟨fun r e he => ?_, fun r e he => ?_, fun ℓ => ?_, fun r e he ℓ hℓ => ?_, fun σ r => ?_⟩
      · dsimp only at he; rw [hdag r, List.mem_append] at he
        rcases he with h1 | h2
        · split at h1 <;> simp at h1; subst h1; exact ⟨trivial, trivial⟩
        · exact ih.1 r e h2
      · dsimp only at he; rw [hdag r, List.mem_append] at he
        rcases he with h1 | h2
        · split at h1 <;> simp at h1; subst h1; exact ⟨rfl, rfl, rfl, rfl, fun _ _ hc => by cases hc⟩
        · exact ih.2.1 r e h2
      · rw [mutBorrowsInVal_leaf (.borrowShr ℓ₀ ty') trivial, List.count_nil, List.count_eq_zero, List.mem_flatMap]
        rintro ⟨r', _, hr'⟩; obtain ⟨e, he, hmb⟩ := List.mem_flatMap.mp hr'
        dsimp only at he; rw [hdag r', List.mem_append] at he
        rcases he with h1 | h2
        · split at h1 <;> simp at h1; subst h1; cases hmb
        · obtain ⟨_, _, rfl⟩ := ih_sh.1 r' e h2; cases hmb
      · dsimp only at he; rw [hdag r, List.mem_append] at he
        rcases he with h1 | h2
        · split at h1 <;> simp at h1; subst h1
          simp only [shrBorrowsInAbsEntry, List.mem_singleton] at hℓ; subst hℓ
          exact Or.inl (by simp [SymVal.containsBorrowShrRes])
        · obtain ⟨ℓ', ty', heq⟩ := ih_sh.1 r e h2
          subst heq
          simp only [shrBorrowsInAbsEntry, List.mem_singleton] at hℓ; subst hℓ
          rcases ih.2.2.2.1 r (.borrowShr ℓ ty') h2 ℓ (by simp [shrBorrowsInAbsEntry]) with hsnap | hΩ
          · exact Or.inr (readTarget_loanShr_containsBorrowShrRes ht hread hsnap)
          · exact Or.inr hΩ
      · apply cntList_sum_eq_zero_of_all; intro e he
        obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp he; rw [hdag r', List.mem_append] at hr'
        rcases hr' with h1 | h2
        · split at h1 <;> simp at h1; subst h1; rfl
        · obtain ⟨_, _, rfl⟩ := ih_sh.1 r' e h2; rfl
    | _, _, _, _, _, .«mut» (ρ := ρ) (τ := τ) (ℓ := ℓ₀) (v_in := v_in) hne _ hclean _, _, hcov => by
      have hρ_reg : ρ ∈ regs := hcov ρ (by simp [SymTy.allRegions]) hne
      have hmb_v : mutBorrowsInVal v_in = [] := (SymVal.hasBorrows_false_imp v_in hclean.2).1
      have hp_mb : (regs.flatMap fun r => ((if r == ρ then [.borrowMut ℓ₀ (.ignored τ)] else ([] : List AbsProjEntry)).flatMap mutBorrowsInAbsEntry)).Perm [ℓ₀] := by
        have hp := flatMap_if_beq_map_perm regs hnd ρ hρ_reg (.borrowMut ℓ₀ (.ignored τ)) (fun _ => []) mutBorrowsInAbsEntry
        simpa [mutBorrowsInAbsEntry, mutBorrowsInVal_leaf (.ignored τ) trivial, flatMap_const_nil] using hp
      refine ⟨fun r e he => ?_, fun r e he => ?_, fun ℓ => ?_, fun r e he ℓ hℓ => ?_, fun σ r => ?_⟩
      · dsimp only at he; split at he <;> simp at he; subst he
        exact ⟨by dsimp only [AbsEntryWF, ValWF]; rw [SymVal.wf.eq_def], trivial⟩
      · dsimp only at he; split at he <;> simp at he; subst he
        exact ⟨by simp [mutLoansInAbsEntry, mutLoansInVal_leaf (.ignored τ) trivial],
          by simp [shrLoansInAbsEntry, shrLoansInVal_leaf (.ignored τ) trivial],
          by simp [valSymsInAbsEntry, symsInVal_leaf (.ignored τ) trivial],
          by simp [resBorrowsInAbsEntry, resBorrowsInVal_leaf (.ignored τ) trivial],
          fun _ _ hc => by cases hc⟩
      · rw [hp_mb.count_eq ℓ, mutBorrowsInVal_borrowMut, hmb_v]
      · dsimp only at he; split at he <;> simp at he; subst he
        simp [shrBorrowsInAbsEntry, shrBorrowsInVal_leaf (.ignored τ) trivial] at hℓ
      · apply cntList_sum_eq_zero_of_all; intro e he
        obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp he; split at hr' <;> simp at hr'; subst hr'; rfl
    | _, _, _, _, _, .refMutNestedSym (ρ' := ρ') (τ_in := τ_in) (τ_sv := τ_sv) (ℓ := ℓ₀) (σ := σ₀)
        hne hbor _ _ _ _ _, _, hcov => by
      have hρ'_reg : ρ' ∈ regs := hcov ρ' (by simp [SymTy.allRegions]) hne
      have hmb_v : mutBorrowsInVal (.symB σ₀ τ_sv) = [] := mutBorrowsInVal_leaf (.symB σ₀ τ_sv) trivial
      let fA : RegionVar → List AbsProjEntry := fun r =>
        (if r == ρ' then [AbsProjEntry.borrowMut ℓ₀ (SymVal.ignored τ_in)] else []) ++
        (if r != RegionVar.erased && τ_in.containsRegion r then [AbsProjEntry.projBorrows σ₀ τ_in [r]] else [])
      have hfl_congr : (regs.flatMap fun r => (fA r).flatMap mutBorrowsInAbsEntry) =
          regs.flatMap fun r => ((if r == ρ' then [AbsProjEntry.borrowMut ℓ₀ (.ignored τ_in)] else []).flatMap mutBorrowsInAbsEntry) :=
        list_flatMap_congr_left fun r _ => by
          dsimp only [fA]; rw [List.flatMap_append]
          have hpb : ((if r != .erased && τ_in.containsRegion r then [AbsProjEntry.projBorrows σ₀ τ_in [r]] else []).flatMap
              mutBorrowsInAbsEntry) = [] := by split <;> simp [mutBorrowsInAbsEntry]
          rw [hpb, List.append_nil]
      have hp_mb : (regs.flatMap fun r => (fA r).flatMap mutBorrowsInAbsEntry).Perm [ℓ₀] := by
        rw [hfl_congr]
        have hp := flatMap_if_beq_map_perm regs hnd ρ' hρ'_reg (.borrowMut ℓ₀ (.ignored τ_in)) (fun _ => []) mutBorrowsInAbsEntry
        simpa [mutBorrowsInAbsEntry, mutBorrowsInVal_leaf (.ignored τ_in) trivial, flatMap_const_nil] using hp
      refine ⟨fun r e he => ?_, fun r e he => ?_, fun ℓ => ?_, fun r e he ℓ hℓ => ?_, fun σ r => ?_⟩
      · dsimp only at he; rcases List.mem_append.mp he with h1 | h2
        · split at h1 <;> simp at h1; subst h1
          exact ⟨by dsimp only [AbsEntryWF, ValWF]; rw [SymVal.wf.eq_def], trivial⟩
        · split at h2 <;> simp at h2; rename_i hc; subst h2
          simp only [Bool.and_eq_true, bne_iff_ne] at hc
          exact ⟨hbor, List.cons_ne_nil _ _, by simp, by simp [hc.1.symm], fun r₀ hr₀ => by simp at hr₀; subst hr₀; exact hc.2⟩
      · dsimp only at he; rcases List.mem_append.mp he with h1 | h2
        · split at h1 <;> simp at h1; subst h1
          exact ⟨by simp [mutLoansInAbsEntry, mutLoansInVal_leaf (.ignored τ_in) trivial],
            by simp [shrLoansInAbsEntry, shrLoansInVal_leaf (.ignored τ_in) trivial],
            by simp [valSymsInAbsEntry, symsInVal_leaf (.ignored τ_in) trivial],
            by simp [resBorrowsInAbsEntry, resBorrowsInVal_leaf (.ignored τ_in) trivial],
            fun _ _ hc => by cases hc⟩
        · split at h2 <;> simp at h2; subst h2; exact ⟨rfl, rfl, rfl, rfl, fun _ _ hc => by cases hc⟩
      · change (regs.flatMap fun r => (fA r).flatMap mutBorrowsInAbsEntry).count ℓ = _
        rw [hp_mb.count_eq ℓ, mutBorrowsInVal_borrowMut, hmb_v]
      · dsimp only at he; rcases List.mem_append.mp he with h1 | h2
        · split at h1 <;> simp at h1; subst h1
          simp [shrBorrowsInAbsEntry, shrBorrowsInVal_leaf (.ignored τ_in) trivial] at hℓ
        · split at h2 <;> simp at h2; subst h2; cases hℓ
      · apply cntList_sum_eq_zero_of_all; intro e he
        obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp he
        rcases List.mem_append.mp hr' with h1 | h2
        · split at h1 <;> simp at h1; subst h1; rfl
        · split at h2 <;> simp at h2; subst h2; rfl
    | _, _, _, _, _, .symProj (τ := τ) (τ_sv := τ_sv) (σ := σ₀) hbor _ _ _ _, _, _ => by
      refine ⟨fun r e he => ?_, fun r e he => ?_, fun ℓ => ?_, fun r e he ℓ hℓ => ?_, fun σ r => ?_⟩
      · dsimp only at he; split at he <;> simp at he; rename_i hc; subst he
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        exact ⟨hbor, List.cons_ne_nil _ _, by simp, by simp [hc.1.symm], fun r₀ hr₀ => by simp at hr₀; subst hr₀; exact hc.2⟩
      · dsimp only at he; split at he <;> simp at he; subst he; exact ⟨rfl, rfl, rfl, rfl, fun _ _ hc => by cases hc⟩
      · rw [mutBorrowsInVal_leaf (.symB σ₀ τ_sv) trivial, List.count_nil, List.count_eq_zero, List.mem_flatMap]
        rintro ⟨r', _, hr'⟩; obtain ⟨e, he, hmb⟩ := List.mem_flatMap.mp hr'
        dsimp only at he; split at he <;> simp at he; subst he; cases hmb
      · dsimp only at he; split at he <;> simp at he; subst he; cases hℓ
      · apply cntList_sum_eq_zero_of_all; intro e he
        obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp he; split at hr' <;> simp at hr'; subst hr'; rfl

  private theorem callArgsToAbs_wf_props (krate : Crate) (opaqueAdts : List TypeDeclId)
      (regs : List RegionVar) (hnd : regs.Nodup) :
      ∀ {Ω_in : SymState} {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry},
        CallArgsToAbs krate opaqueAdts Ω_in τs vs A P →
        (∀ r, P r = []) →
        (∀ r ∈ τs.flatMap SymTy.allRegions, r ≠ .erased → r ∈ regs) →
        (∀ r, ∀ e ∈ A r, AbsEntryWF krate e ∧ AbsEntryMaskWF e) ∧
        (∀ r, ∀ e ∈ A r, mutLoansInAbsEntry e = [] ∧ shrLoansInAbsEntry e = [] ∧
          valSymsInAbsEntry e = [] ∧ resBorrowsInAbsEntry e = [] ∧
          ∀ ℓ s, e ≠ .loanShr ℓ s) ∧
        (∀ ℓ, (regs.flatMap (fun r => (A r).flatMap mutBorrowsInAbsEntry)).count ℓ = (vs.flatMap mutBorrowsInVal).count ℓ) ∧
        (∀ r, ∀ e ∈ A r, ∀ ℓ, ℓ ∈ shrBorrowsInAbsEntry e →
          (vs.any (·.containsBorrowShrRes ℓ)) = true ∨ Ω_in.containsBorrowShrRes ℓ) ∧
        (∀ σ r, ((regs.flatMap A).map (AbsProjEntry.countProjLoanRegion σ r)).sum = 0)
    | _, _, _, _, _, .nil, _, _ => by
      exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
        fun _ => by simp [flatMap_const_nil], (fun _ _ h => nomatch h),
        fun _ _ => by simp [flatMap_const_nil]⟩
    | _, t :: ts, v :: vs, _, _, .cons (Ah := Ah) (Ph := Ph) (At := At) (Pt := Pt) hhd htl, hP, hcov => by
      have hPh : ∀ r, Ph r = [] := fun r => by have h := hP r; dsimp only at h; exact (List.append_eq_nil_iff.mp h).1
      have hPt : ∀ r, Pt r = [] := fun r => by have h := hP r; dsimp only at h; exact (List.append_eq_nil_iff.mp h).2
      have ih1 := callArgToAbs_wf_props krate opaqueAdts regs hnd hhd hPh (fun r hr => hcov r (List.mem_append_left _ hr))
      have ih2 := callArgsToAbs_wf_props krate opaqueAdts regs hnd htl hPt (fun r hr => hcov r (List.mem_append_right _ hr))
      have hp_mb := flatMap_append_abs_perm_call regs Ah At mutBorrowsInAbsEntry
      have hp_A := flatMap_append_entries_perm_call regs Ah At
      refine ⟨fun r e he => (List.mem_append.mp he).elim (ih1.1 r e) (ih2.1 r e),
        fun r e he => (List.mem_append.mp he).elim (ih1.2.1 r e) (ih2.2.1 r e),
        fun ℓ => by
          rw [hp_mb.count_eq ℓ, List.count_append, List.flatMap_cons, List.count_append, ih1.2.2.1 ℓ, ih2.2.2.1 ℓ],
        fun r e he ℓ hℓ => (List.mem_append.mp he).elim
          (fun h1 => (ih1.2.2.2.1 r e h1 ℓ hℓ).imp (fun hv => by simp [hv]) id)
          (fun h2 => (ih2.2.2.2.1 r e h2 ℓ hℓ).imp (fun hv => by simp [hv]) id),
        fun σ r => by
          rw [cntPerm_sum_map hp_A (AbsProjEntry.countProjLoanRegion σ r), List.map_append, List.sum_append,
            ih1.2.2.2.2 σ r, ih2.2.2.2.2 σ r]⟩
end

mutual
  private theorem callArgToAbs_resBorrows_nil {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {Ω_in : SymState} {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry},
        CallArgToAbs krate opaqueAdts Ω_in τ v A P → resBorrowsInVal v = []
    | _, _, _, _, _, .plain _ hnoLB _ => (SymVal.hasNoLoansOrBorrows_true_imp _ hnoLB).2.2.2.2.1
    | _, _, _, _, _, .tuple hlist => by
      simp [resBorrowsInVal, collectInVal_tuple, List.flatMap_eq_nil_iff]
      exact callArgsToAbs_resBorrows_nil hlist
    | _, _, _, _, _, .box _ hinner => by
      simpa [resBorrowsInVal, collectInVal_box] using callArgToAbs_resBorrows_nil hinner
    | _, _, _, _, _, .pattern _ hinner => callArgToAbs_resBorrows_nil hinner
    | _, _, _, _, _, .sharedStatic (ℓ := ℓ₀) (ty' := ty') _ _ =>
      resBorrowsInVal_leaf (.borrowShr ℓ₀ ty') trivial
    | _, _, _, _, _, .shared (ℓ := ℓ₀) (ty' := ty') _ _ _ =>
      resBorrowsInVal_leaf (.borrowShr ℓ₀ ty') trivial
    | _, _, _, _, _, .sharedUnfold (ℓ := ℓ₀) (ty' := ty') _ _ _ _ _ _ _ _ =>
      resBorrowsInVal_leaf (.borrowShr ℓ₀ ty') trivial
    | _, _, _, _, _, .«mut» _ _ hclean _ => by
      rw [resBorrowsInVal_borrowMut, (SymVal.hasBorrows_false_imp _ hclean.2).2.2.1]
    | _, _, _, _, _, .refMutNestedSym (σ := σ₀) (τ_sv := τ_sv) _ _ _ _ _ _ _ => by
      rw [resBorrowsInVal_borrowMut, resBorrowsInVal_leaf (.symB σ₀ τ_sv) trivial]
    | _, _, _, _, _, .symProj (σ := σ₀) (τ_sv := τ_sv) _ _ _ _ _ =>
      resBorrowsInVal_leaf (.symB σ₀ τ_sv) trivial

  private theorem callArgsToAbs_resBorrows_nil {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {Ω_in : SymState} {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry},
        CallArgsToAbs krate opaqueAdts Ω_in τs vs A P → ∀ v ∈ vs, resBorrowsInVal v = []
    | _, _, _, _, _, .nil => fun _ h => nomatch h
    | _, _, _, _, _, .cons hhd htl => fun v hv =>
      (List.mem_cons.mp hv).elim (· ▸ callArgToAbs_resBorrows_nil hhd) (callArgsToAbs_resBorrows_nil htl v)
end

/-- WF side-conditions for `CallSiteAbsMatch`:
    1. `info.sig` is a valid DAG signature with `info.outlivesDagOrder = outlivesDagOrder info.sig` and `Nodup`;
    2. all non-erased regions of `info.sig.inputs` and `info.sig.output` appear in `info.outlivesDagOrder`;
    3. `CallArgsToAbs` emits no active pipe loan (`P_in r = []`, i.e., no unmatched `.symProj ... true` from `refMutNestedSym`);
    4. `A_in` introduces no `ext.shrLoans` into `canEnd = true` abstractions;
    5. non-erased projector regions in `A_in` align with `SymVal.countSymBRegion` in `argVals`. -/
def CallSiteAbsMatchWFHyp {krate : Crate} {opaqueAdts : List TypeDeclId} {fd : FunDecl}
    {Ω_in Ω_mid : SymState} {info : InferredSigSlots} {argVals : List SymVal} {retVal : SymVal}
    (ext : ExtSigEnv) (m : CallSiteAbsMatch krate opaqueAdts fd Ω_in Ω_mid info argVals retVal) : Prop :=
  isDagSig info.sig = true ∧
  info.outlivesDagOrder = outlivesDagOrder info.sig ∧
  info.outlivesDagOrder.Nodup ∧
  (∀ r ∈ info.sig.inputs.flatMap SymTy.allRegions ++ info.sig.output.allRegions,
    r ≠ .erased → r ∈ info.outlivesDagOrder) ∧
  (∀ r, m.P_in r = []) ∧
  (∀ r, ∀ e ∈ m.A_in r, ∀ ℓ ∈ ext.shrLoans, e.containsBorrowShrRes ℓ = false) ∧
  (∀ σ r, r ≠ .erased →
    ((info.outlivesDagOrder.flatMap m.A_in).map (AbsProjEntry.countProjBorrowRegion σ r)).sum =
    (argVals.map (SymVal.countSymBRegion σ r)).sum)

theorem StateWFWithPending.callSiteAbsMatch {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ext : ExtSigEnv} {Ω_args Ω_mid : SymState}
    {info : InferredSigSlots} {argVals : List SymVal} {retVal : SymVal}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω_args argVals)
    (hnoLoans : ∀ v ∈ argVals, v.hasLoans = false)
    (m : CallSiteAbsMatch krate opaqueAdts fd Ω_args Ω_mid info argVals retVal)
    (hhyp : CallSiteAbsMatchWFHyp ext m) :
    StateWFWithPending krate opaqueAdts ext Ω_mid [retVal] := by
  obtain ⟨hdag, hord, hregs_nd, hcov_all, hP_in_nil, hA_in_noExt, hproj_align⟩ := hhyp
  let regs := info.outlivesDagOrder
  let As_call := buildDagAbsList info m.mainPairs m.pipePairs m.pipeEntries m.mainEntries true
  let Ω_pre := pushPendingAnons Ω_args argVals
  let Ω_post := pushPendingAnon Ω_mid retVal
  have hcov_in : ∀ r ∈ info.sig.inputs.flatMap SymTy.allRegions, r ≠ .erased → r ∈ regs :=
    fun r hr hne => hcov_all r (List.mem_append_left _ hr) hne
  have hcov_out : ∀ r ∈ info.sig.output.allRegions, r ≠ .erased → r ∈ regs :=
    fun r hr hne => hcov_all r (List.mem_append_right _ hr) hne
  obtain ⟨eh1, eh2, eh3, eh4, eh5⟩ :=
    callArgsToAbs_wf_props krate opaqueAdts regs hregs_nd m.hargs_abs hP_in_nil hcov_in
  obtain ⟨oh1, oh2, oh3, oh4, oh5, oh6, oh7, oh8, oh9, oh10, oh11, oh12, oh13, oh14, oh15, oh16⟩ :=
    projOutputDag_wf_props krate regs hregs_nd m.hret_proj hcov_out
  have hpipe_nil : ∀ ρ, m.pipeEntries ρ = [] := fun ρ => by
    rw [m.hpipe_ent ρ, hP_in_nil ρ, oh5 ρ]; rfl
  have hmain_eq : ∀ ρ, m.mainEntries ρ = m.A_in ρ ++ m.A_out ρ := fun ρ => by
    rw [m.hmain_ent ρ]; dsimp only [dagAppendDedupLoanShr]; congr 1
    apply List.filter_eq_self.mpr; intro e _
    cases e with
    | loanShr ℓ s =>
      cases hce : (m.A_in ρ).contains (.loanShr ℓ s) with
      | false => dsimp only; rw [hce]; rfl
      | true => exact False.elim ((eh2 ρ (.loanShr ℓ s) (List.contains_iff_mem.mp hce)).2.2.2.2 ℓ s rfl)
    | _ => rfl
  have hp_call : ∀ {α : Type} (g : AbsProjEntry → List α),
      (As_call.flatMap fun A => A.entries.flatMap g).Perm
        ((regs.flatMap fun ρ => (m.A_in ρ).flatMap g) ++ (regs.flatMap fun ρ => (m.A_out ρ).flatMap g)) := fun g => by
    have hp := buildDagAbsList_entries_perm_pipeNil info m.mainPairs m.pipePairs m.pipeEntries m.mainEntries true hpipe_nil g
    have hcongr : (regs.flatMap fun ρ => (m.mainEntries ρ).flatMap g) =
        regs.flatMap fun ρ => (m.A_in ρ ++ m.A_out ρ).flatMap g :=
      list_flatMap_congr_left fun ρ _ => by rw [hmain_eq ρ]
    rw [hcongr] at hp
    exact hp.trans (flatMap_append_abs_perm_call regs m.A_in m.A_out g)
  have hAin_sym0 : (regs.flatMap fun r => (m.A_in r).flatMap valSymsInAbsEntry) = [] :=
    List.flatMap_eq_nil_iff.mpr fun r _ => List.flatMap_eq_nil_iff.mpr fun e he => (eh2 r e he).2.2.1
  have hAin_ml0 : (regs.flatMap fun r => (m.A_in r).flatMap mutLoansInAbsEntry) = [] :=
    List.flatMap_eq_nil_iff.mpr fun r _ => List.flatMap_eq_nil_iff.mpr fun e he => (eh2 r e he).1
  have hAin_sl0 : (regs.flatMap fun r => (m.A_in r).flatMap shrLoansInAbsEntry) = [] :=
    List.flatMap_eq_nil_iff.mpr fun r _ => List.flatMap_eq_nil_iff.mpr fun e he => (eh2 r e he).2.1
  have hAin_rb0 : (regs.flatMap fun r => (m.A_in r).flatMap resBorrowsInAbsEntry) = [] :=
    List.flatMap_eq_nil_iff.mpr fun r _ => List.flatMap_eq_nil_iff.mpr fun e he => (eh2 r e he).2.2.2.1
  have harg_ml0 : argVals.flatMap mutLoansInVal = [] :=
    List.flatMap_eq_nil_iff.mpr fun v hv => ((SymVal.hasLoans_false_iff v).mp (hnoLoans v hv)).1
  have harg_sl0 : argVals.flatMap shrLoansInVal = [] :=
    List.flatMap_eq_nil_iff.mpr fun v hv => ((SymVal.hasLoans_false_iff v).mp (hnoLoans v hv)).2
  have harg_rb0 : argVals.flatMap resBorrowsInVal = [] :=
    List.flatMap_eq_nil_iff.mpr (callArgsToAbs_resBorrows_nil m.hargs_abs)
  obtain ⟨xs_arg, hxs_perm, hxs_map⟩ := pushPendingAnons_anons_perm argVals Ω_args
  have hpre_an_fm : ∀ {α : Type} (fv : SymVal → List α),
      (Ω_pre.anons.toList.flatMap fun p => fv p.2).Perm
        (argVals.flatMap fv ++ Ω_args.anons.toList.flatMap fun p => fv p.2) := fun fv => by
    have hp := cntPerm_flatMap hxs_perm (fun p : LLBC.Unnamed × SymVal => fv p.2)
    rw [List.flatMap_append] at hp
    have hfm : (xs_arg.flatMap fun p => fv p.2) = (xs_arg.map Prod.snd).flatMap fv := by
      clear hp hxs_perm hxs_map; induction xs_arg with | nil => rfl | cons p ps ih => simp only [List.flatMap_cons, List.map_cons, ih]
    rw [hfm] at hp
    exact hp.trans (List.Perm.append_right _ (cntPerm_flatMap hxs_map fv))
  have hfr_u : Ω_args.anons[Ω_mid.freshAnon]? = none := by
    have hfr := Ω_mid.freshAnon_isFresh
    simp only [SymState.AnonFresh, SymState.getAnon?, m.hpost_anon] at hfr
    exact hfr
  have hpost_an_perm : Ω_post.anons.toList.Perm ((Ω_mid.freshAnon, retVal) :: Ω_args.anons.toList) := by
    apply cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup _)
      (List.nodup_cons.mpr ⟨by simp [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, hfr_u],
        cntExtTreeMap_toList_nodup _⟩)
    intro ⟨k, w⟩
    dsimp only [Ω_post, pushPendingAnon]
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, SymState.setAnon,
      Std.ExtTreeMap.getElem?_insert, List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some,
      m.hpost_anon]
    by_cases hk : Ω_mid.freshAnon = k
    · subst hk; simp [Std.ReflCmp.compare_self, hfr_u, eq_comm]
    · simp [mt Std.LawfulEqCmp.eq_of_compare hk, Ne.symm hk]
  have hpost_an_fm : ∀ {α : Type} (fv : SymVal → List α),
      (Ω_post.anons.toList.flatMap fun p => fv p.2).Perm
        (fv retVal ++ Ω_args.anons.toList.flatMap fun p => fv p.2) := fun fv => by
    have hp := cntPerm_flatMap hpost_an_perm (fun p : LLBC.Unnamed × SymVal => fv p.2)
    simpa [List.flatMap_cons, m.hpost_anon] using hp
  have hS_disj : ∀ p ∈ m.S_ret, Ω_args.staticLoans[p.1]? = none := fun p hp => by
    cases hs : Ω_args.staticLoans[p.1]? with
    | none => rfl
    | some ty =>
      exfalso; exact m.hstat_fresh p hp (SymState.containsLoan_of_containsLoanShr (Or.inr (Or.inr (Or.inl (by simp [SymState.getStaticLoan?, hs])))))
  have hstat_perm : Ω_post.staticLoans.toList.Perm (m.S_ret ++ Ω_args.staticLoans.toList) := by
    change Ω_mid.staticLoans.toList.Perm _; rw [m.hpost_stat]
    exact foldl_insert_static_perm m.S_ret Ω_args.staticLoans m.hstat_nd hS_disj
  have hmain_keys_ok : ∀ ρ ∈ regs, (lookupDagAbsId? m.mainPairs ρ).isSome = true := fun ρ hρ => by
    have hmp : ρ ∈ m.mainPairs.map Prod.fst := m.hmain_keys.symm ▸ hρ
    obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hmp
    rw [← hpf, lookupDagAbsId?_mem (by rw [m.hmain_keys]; exact hregs_nd) hp]; rfl
  have hmain_act_ok : ∀ ρ ∈ info.sig.activeRegions, (lookupDagAbsId? m.mainPairs ρ).isSome = true := fun ρ hρ =>
    hmain_keys_ok ρ (by dsimp only [regs]; rw [hord]; exact outlivesDagOrder_complete_of_isDag hdag ρ hρ)
  have hpipe_keys_ok : ∀ ρ ∈ info.sig.nestedInnerRegions, (lookupDagAbsId? m.pipePairs ρ).isSome = true := fun ρ hρ => by
    have hmp : ρ ∈ m.pipePairs.map Prod.fst := m.hpipe_keys.symm ▸ hρ
    obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hmp
    rw [← hpf, lookupDagAbsId?_mem (by rw [m.hpipe_keys]; exact info.sig.nestedInnerRegions_nodup) hp]; rfl
  have hloc_post : Ω_post.locals = Ω_args.locals := m.hpost_loc
  have hloc_pre : Ω_pre.locals = Ω_args.locals := pushPendingAnons_locals Ω_args argVals
  have hstat_pre : Ω_pre.staticLoans = Ω_args.staticLoans := by simp [Ω_pre, pushPendingAnons_staticLoans]
  have habs_pre : Ω_pre.abs = Ω_args.abs := pushPendingAnons_abs Ω_args argVals
  have habs_post : Ω_post.abs = Ω_args.abs ++ As_call := m.hpost_abs
  have habs_wf : ∀ A ∈ Ω_post.abs, AbsWF krate A := fun A hA => by
    rw [habs_post, List.mem_append] at hA
    rcases hA with h1 | h2
    · exact hwf.partialWF.absWF A (habs_pre ▸ h1)
    · have hnoEr := buildDagAbsList_no_erased hord h2
      have hentries : ∀ e ∈ A.entries, AbsEntryWF krate e := fun e he => by
        rcases buildDagAbsList_mem_cases h2 with ⟨ρ, _, _, rfl⟩ | ⟨ρ, _, rfl⟩
        · rw [hpipe_nil ρ] at he; cases he
        · rw [hmain_eq ρ, List.mem_append] at he
          exact he.elim (fun h => (eh1 ρ e h).1) (fun h => (oh6 ρ e h).1)
      have hpar_nd : A.parents.Nodup := by
        have hm_id_nd := (List.nodup_append.mp m.hall_nd).1
        rcases buildDagAbsList_mem_cases h2 with ⟨ρ, _, _, rfl⟩ | ⟨ρ, _, rfl⟩
        · apply nodup_filterMap_inj
          · exact info.sig.outerRegionsOfInner_nodup ρ |>.filter _
          · intro _ _ _ _ _ hl1 hl2; exact lookupDagAbsId?_inj hm_id_nd hl1 hl2
        · have houtl_nd := nodup_filterMap_inj (outlivesChildrenFor_nodup info.sig ρ)
            (fun _ _ _ _ _ hl1 hl2 => lookupDagAbsId?_inj hm_id_nd hl1 hl2)
          dsimp only; split
          · rw [List.nodup_cons]; refine ⟨fun hm => ?_, houtl_nd⟩
            rw [List.mem_filterMap] at hm; obtain ⟨rs, _, hlk⟩ := hm
            obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp (hpipe_keys_ok ρ (List.contains_iff_mem.mp ‹_›))
            rw [ha] at hlk; dsimp only [Option.getD] at hlk
            exact (List.nodup_append.mp m.hall_nd).2.2 _ (List.mem_map_of_mem (lookupDagAbsId?_some_iff_mem hlk)) _
              (List.mem_map_of_mem (lookupDagAbsId?_some_iff_mem ha)) rfl
          · exact houtl_nd
      exact ⟨List.all_eq_true.mpr fun r hr => bne_iff_ne.mpr (hnoEr r hr), hpar_nd, hentries⟩
  have hcall_ids_nd : (As_call.map RegionAbs.id).Nodup :=
    buildDagAbsList_ids_nodup hregs_nd hmain_keys_ok hpipe_keys_ok m.hall_nd
  have hpar_ranked := buildDagAbsList_parents_ranked
    (pipeEntries := m.pipeEntries) (mainEntries := m.mainEntries) (canEnd := true)
    hdag hord hmain_act_ok hpipe_keys_ok m.hall_nd
  have hparents_post : Ω_post.ParentsWF := by
    have hp' : ({ Ω_args with abs := Ω_args.abs ++ As_call } : SymState).ParentsWF :=
      parentsWF_append (hwf.partialWF.parentsWF.of_abs_eq habs_pre.symm) m.habs_fresh hpar_ranked.1
        (fun A hA hc => let ⟨rank, hr⟩ := hpar_ranked.2; Nat.lt_irrefl _ (hr A hA A.id hc))
        (fun A hA => (habs_wf A (habs_post ▸ List.mem_append_right _ hA)).parentsNodup) hpar_ranked.2
    exact hp'.of_abs_eq habs_post
  have huniqAbs_post : Ω_post.AllUniqueAbs := by
    rw [SymState.AllUniqueAbs, habs_post, List.map_append, List.nodup_append]
    refine ⟨by rw [← habs_pre]; exact hwf.partialWF.allUniqueAbs, hcall_ids_nd, fun a ha b hb he => ?_⟩
    subst he; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hb; obtain ⟨A, hA, hAe⟩ := List.mem_map.mp ha
    exact m.habs_fresh B hB ⟨A, hA, hAe⟩
  -- Permutation of allValSyms, allMutLoans, allShrLoans, allMutBorrows, allShrResBorrows
  have hbase_syms_nd : (Ω_args.locals.toList.flatMap (fun p => p.2.syms) ++
      Ω_args.anons.toList.flatMap (fun p => symsInVal p.2) ++ Ω_args.abs.flatMap valSymsInAbs).Nodup := by
    have huni := hwf.partialWF.uniqueSym
    have hp : Ω_pre.allValSyms.Perm
        ((Ω_args.locals.toList.flatMap (fun p => p.2.syms) ++
          Ω_args.anons.toList.flatMap (fun p => symsInVal p.2) ++ Ω_args.abs.flatMap valSymsInAbs) ++
         argVals.flatMap symsInVal) := by
      dsimp only [SymState.allValSyms]
      rw [hloc_pre, habs_pre]
      have h1 := List.Perm.append_left (Ω_args.locals.toList.flatMap (fun p => p.2.syms)) (hpre_an_fm symsInVal)
      have h2 := List.Perm.append_right (Ω_args.abs.flatMap valSymsInAbs) h1
      refine h2.trans ?_
      apply List.perm_iff_count.mpr; intro a; simp only [List.count_append]; omega
    exact (List.nodup_append.mp (hp.nodup_iff.mp huni)).1
  have hpost_syms_perm : Ω_post.allValSyms.Perm
      ((Ω_args.locals.toList.flatMap (fun p => p.2.syms) ++
        Ω_args.anons.toList.flatMap (fun p => symsInVal p.2) ++ Ω_args.abs.flatMap valSymsInAbs) ++
       (symsInVal retVal ++ regs.flatMap (fun r => (m.A_out r).flatMap valSymsInAbsEntry))) := by
    dsimp only [SymState.allValSyms, valSymsInAbs]
    rw [hloc_post, habs_post, List.flatMap_append]
    have hp_c := hp_call valSymsInAbsEntry; rw [hAin_sym0, List.nil_append] at hp_c
    have hp_full : (Ω_args.locals.toList.flatMap (fun p => p.2.syms) ++
          Ω_post.anons.toList.flatMap (fun p => symsInVal p.2) ++
          (Ω_args.abs.flatMap (fun A => A.entries.flatMap valSymsInAbsEntry) ++
           As_call.flatMap (fun A => A.entries.flatMap valSymsInAbsEntry))).Perm
          (Ω_args.locals.toList.flatMap (fun p => p.2.syms) ++
           (symsInVal retVal ++ Ω_args.anons.toList.flatMap (fun p => symsInVal p.2)) ++
           (Ω_args.abs.flatMap (fun A => A.entries.flatMap valSymsInAbsEntry) ++
            regs.flatMap (fun r => (m.A_out r).flatMap valSymsInAbsEntry))) :=
        List.Perm.append (List.Perm.append (List.Perm.refl _) (hpost_an_fm symsInVal))
          (List.Perm.append (List.Perm.refl _) hp_c)
    refine hp_full.trans ?_
    apply List.perm_iff_count.mpr; intro a
    rw [show Ω_args.abs.flatMap valSymsInAbs =
      Ω_args.abs.flatMap (fun A => A.entries.flatMap valSymsInAbsEntry) from rfl]
    simp only [List.count_append]; omega
  have hfresh_sym_disj : ∀ σ ∈ symsInVal retVal ++ regs.flatMap (fun r => (m.A_out r).flatMap valSymsInAbsEntry),
      σ ∉ Ω_args.locals.toList.flatMap (fun p => p.2.syms) ++
        Ω_args.anons.toList.flatMap (fun p => symsInVal p.2) ++ Ω_args.abs.flatMap valSymsInAbs := by
    intro σ hm hin
    have hfr : Ω_args.SymFresh σ := oh7 σ (by
      rcases List.mem_append.mp hm with h1 | h2
      · exact Or.inl ((mem_symsInVal_iff σ retVal).mp h1)
      · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h2; obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
        exact Or.inr ⟨r, e, he, absEntry_containsSym_of_vs hmem⟩)
    apply hfr
    simp only [List.mem_append, List.mem_flatMap] at hin
    rcases hin with (⟨⟨x, s⟩, hm1, hm2⟩ | ⟨⟨u, w⟩, hm1, hm2⟩) | ⟨A, hA, hm2⟩
    · cases s with | dead _ => cases hm2 | live w =>
      exact Or.inl ⟨x, w, (Ω_args.getLocal?_eq_some_iff_mem_toList x (.live w)).mpr hm1, (mem_symsInVal_iff σ w).mp hm2⟩
    · exact Or.inr (Or.inl ⟨u, w, (Ω_args.getAnon?_eq_some_iff_mem_toList u w).mpr hm1, (mem_symsInVal_iff σ w).mp hm2⟩)
    · obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hm2
      exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, absEntry_containsSym_of_vs hmem⟩⟩)
  have huniqSym_post : Ω_post.UniqueSym :=
    hpost_syms_perm.nodup_iff.mpr (List.nodup_append.mpr ⟨hbase_syms_nd, oh9, fun a ha b hb he =>
      hfresh_sym_disj b hb (he ▸ ha)⟩)
  have hpre_ml_perm : Ω_pre.allMutLoans.Perm
      (Ω_args.locals.toList.flatMap (fun p => p.2.mutLoans) ++
       Ω_args.anons.toList.flatMap (fun p => mutLoansInVal p.2) ++ Ω_args.abs.flatMap mutLoansInAbs) := by
    dsimp only [SymState.allMutLoans]; rw [hloc_pre, habs_pre]
    have h1 := hpre_an_fm mutLoansInVal; rw [harg_ml0, List.nil_append] at h1
    exact List.Perm.append (List.Perm.append (List.Perm.refl _) h1) (List.Perm.refl _)
  have hpost_ml_perm : Ω_post.allMutLoans.Perm
      (Ω_pre.allMutLoans ++ regs.flatMap (fun r => (m.A_out r).flatMap mutLoansInAbsEntry)) := by
    have hret_ml0 : mutLoansInVal retVal = [] := ((SymVal.hasLoans_false_iff retVal).mp oh3).1
    dsimp only [SymState.allMutLoans, mutLoansInAbs]
    rw [hloc_post, habs_post, List.flatMap_append]
    have hp_c := hp_call mutLoansInAbsEntry; rw [hAin_ml0, List.nil_append] at hp_c
    have h1 := hpost_an_fm mutLoansInVal; rw [hret_ml0, List.nil_append] at h1
    have hp_full : (Ω_args.locals.toList.flatMap (fun p => p.2.mutLoans) ++
          Ω_post.anons.toList.flatMap (fun p => mutLoansInVal p.2) ++
          (Ω_args.abs.flatMap (fun A => A.entries.flatMap mutLoansInAbsEntry) ++
           As_call.flatMap (fun A => A.entries.flatMap mutLoansInAbsEntry))).Perm
        (Ω_args.locals.toList.flatMap (fun p => p.2.mutLoans) ++
         Ω_args.anons.toList.flatMap (fun p => mutLoansInVal p.2) ++
         (Ω_args.abs.flatMap (fun A => A.entries.flatMap mutLoansInAbsEntry) ++
          regs.flatMap (fun r => (m.A_out r).flatMap mutLoansInAbsEntry))) :=
      List.Perm.append (List.Perm.append (List.Perm.refl _) h1) (List.Perm.append (List.Perm.refl _) hp_c)
    refine hp_full.trans (List.Perm.trans ?_
      (List.Perm.append_right (regs.flatMap fun r => (m.A_out r).flatMap mutLoansInAbsEntry) hpre_ml_perm.symm))
    apply List.perm_iff_count.mpr; intro a
    rw [show Ω_args.abs.flatMap mutLoansInAbs =
      Ω_args.abs.flatMap (fun A => A.entries.flatMap mutLoansInAbsEntry) from rfl]
    simp only [List.count_append]; omega
  have hpre_sl_perm : Ω_pre.allShrLoans.Perm
      (Ω_args.locals.toList.flatMap (fun p => p.2.shrLoans) ++
       Ω_args.anons.toList.flatMap (fun p => shrLoansInVal p.2) ++
       Ω_args.staticLoans.toList.map Prod.fst ++ Ω_args.abs.flatMap shrLoansInAbs) := by
    dsimp only [SymState.allShrLoans]; rw [hloc_pre, hstat_pre, habs_pre]
    have h1 := hpre_an_fm shrLoansInVal; rw [harg_sl0, List.nil_append] at h1
    exact List.Perm.append (List.Perm.append (List.Perm.append (List.Perm.refl _) h1) (List.Perm.refl _)) (List.Perm.refl _)
  have hpost_sl_perm : Ω_post.allShrLoans.Perm
      (Ω_pre.allShrLoans ++ (m.S_ret.map Prod.fst ++ regs.flatMap (fun r => (m.A_out r).flatMap shrLoansInAbsEntry))) := by
    have hret_sl0 : shrLoansInVal retVal = [] := ((SymVal.hasLoans_false_iff retVal).mp oh3).2
    dsimp only [SymState.allShrLoans, shrLoansInAbs]
    rw [hloc_post, habs_post, List.flatMap_append]
    have hp_c := hp_call shrLoansInAbsEntry; rw [hAin_sl0, List.nil_append] at hp_c
    have h1 := hpost_an_fm shrLoansInVal; rw [hret_sl0, List.nil_append] at h1
    have hst : (Ω_post.staticLoans.toList.map Prod.fst).Perm (m.S_ret.map Prod.fst ++ Ω_args.staticLoans.toList.map Prod.fst) := by
      simpa [List.map_append] using hstat_perm.map Prod.fst
    have hp_full : (Ω_args.locals.toList.flatMap (fun p => p.2.shrLoans) ++
          Ω_post.anons.toList.flatMap (fun p => shrLoansInVal p.2) ++
          Ω_post.staticLoans.toList.map Prod.fst ++
          (Ω_args.abs.flatMap (fun A => A.entries.flatMap shrLoansInAbsEntry) ++
           As_call.flatMap (fun A => A.entries.flatMap shrLoansInAbsEntry))).Perm
        (Ω_args.locals.toList.flatMap (fun p => p.2.shrLoans) ++
         Ω_args.anons.toList.flatMap (fun p => shrLoansInVal p.2) ++
         (m.S_ret.map Prod.fst ++ Ω_args.staticLoans.toList.map Prod.fst) ++
         (Ω_args.abs.flatMap (fun A => A.entries.flatMap shrLoansInAbsEntry) ++
          regs.flatMap (fun r => (m.A_out r).flatMap shrLoansInAbsEntry))) :=
      List.Perm.append (List.Perm.append (List.Perm.append (List.Perm.refl _) h1) hst) (List.Perm.append (List.Perm.refl _) hp_c)
    refine hp_full.trans ?_
    refine List.Perm.trans ?_ (List.Perm.append_right _ hpre_sl_perm.symm)
    simp only [List.append_assoc]
    apply List.Perm.append_left; apply List.Perm.append_left
    refine List.Perm.trans (List.perm_append_comm_assoc (m.S_ret.map Prod.fst) _ _) ?_
    apply List.Perm.append_left
    exact List.perm_append_comm_assoc (m.S_ret.map Prod.fst) _ _
  have hfresh_pre_loans : ∀ ℓ, Ω_args.LoanFresh ℓ →
      ℓ ∉ Ω_pre.allMutLoans ∧ ℓ ∉ Ω_pre.allShrLoans := by
    intro ℓ hf
    refine ⟨fun hm => ?_, fun hs => ?_⟩
    · rw [hpre_ml_perm.mem_iff] at hm
      simp only [List.mem_append, List.mem_flatMap] at hm
      rcases hm with (⟨⟨x, s⟩, hx, hm1⟩ | ⟨⟨u, w⟩, hu, hm1⟩) | ⟨A, hA, hm1⟩
      · cases s with | dead _ => cases hm1 | live w =>
        exact hf (SymState.containsLoan_of_containsLoanMut (Or.inl ⟨x, w,
          (Ω_args.getLocal?_eq_some_iff_mem_toList x (.live w)).mpr hx,
          (mem_mutLoansInVal_iff ℓ w).mp hm1⟩))
      · exact hf (SymState.containsLoan_of_containsLoanMut (Or.inr (Or.inl ⟨u, w,
          (Ω_args.getAnon?_eq_some_iff_mem_toList u w).mpr hu,
          (mem_mutLoansInVal_iff ℓ w).mp hm1⟩)))
      · exact hf (SymState.containsLoan_of_containsLoanMut (Or.inr (Or.inr ⟨A, hA,
          (mem_mutLoansInAbs_iff ℓ A).mp hm1⟩)))
    · rw [hpre_sl_perm.mem_iff] at hs
      simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hs
      rcases hs with ((⟨⟨x, s⟩, hx, hm1⟩ | ⟨⟨u, w⟩, hu, hm1⟩) | ⟨⟨ℓ', ty⟩, hst, rfl⟩) | ⟨A, hA, hm1⟩
      · cases s with | dead _ => cases hm1 | live w =>
        exact hf (SymState.containsLoan_of_containsLoanShr (Or.inl ⟨x, w,
          (Ω_args.getLocal?_eq_some_iff_mem_toList x (.live w)).mpr hx,
          (mem_shrLoansInVal_iff ℓ w).mp hm1⟩))
      · exact hf (SymState.containsLoan_of_containsLoanShr (Or.inr (Or.inl ⟨u, w,
          (Ω_args.getAnon?_eq_some_iff_mem_toList u w).mpr hu,
          (mem_shrLoansInVal_iff ℓ w).mp hm1⟩)))
      · exact hf (SymState.containsLoan_of_containsLoanShr (Or.inr (Or.inr (Or.inl (by
          simp [(Ω_args.getStaticLoan?_eq_some_iff_mem_toList ℓ' ty).mpr hst])))))
      · exact hf (SymState.containsLoan_of_containsLoanShr (Or.inr (Or.inr (Or.inr ⟨A, hA,
          (mem_shrLoansInAbs_iff ℓ A).mp hm1⟩))))
  have hnew_loan_fresh : ∀ ℓ,
      (ℓ ∈ regs.flatMap (fun r => (m.A_out r).flatMap mutLoansInAbsEntry) ∨
       ℓ ∈ m.S_ret.map Prod.fst ++ regs.flatMap (fun r => (m.A_out r).flatMap shrLoansInAbsEntry)) →
      Ω_args.LoanFresh ℓ := by
    intro ℓ hℓ
    rcases hℓ with hm | hs
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hm; obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hr
      exact oh8 ℓ (Or.inr (Or.inl ⟨r, e, he, absEntry_containsLoan_of_ml hmem⟩))
    · rcases List.mem_append.mp hs with hS | hA
      · obtain ⟨⟨ℓ', ty⟩, hst, rfl⟩ := List.mem_map.mp hS
        exact m.hstat_fresh (ℓ', ty) hst
      · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hA; obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hr
        exact oh8 ℓ (Or.inr (Or.inl ⟨r, e, he, absEntry_containsLoan_of_sl hmem⟩))
  have hpre_mb_perm : Ω_pre.allMutBorrows.Perm
      (Ω_args.locals.toList.flatMap (fun p => p.2.mutBorrows) ++
       argVals.flatMap mutBorrowsInVal ++
       Ω_args.anons.toList.flatMap (fun p => mutBorrowsInVal p.2) ++
       Ω_args.abs.flatMap mutBorrowsInAbs) := by
    dsimp only [SymState.allMutBorrows]; rw [hloc_pre, habs_pre]
    have h1 := List.Perm.append_left (Ω_args.locals.toList.flatMap fun p => p.2.mutBorrows) (hpre_an_fm mutBorrowsInVal)
    simpa [List.append_assoc] using List.Perm.append h1 (List.Perm.refl _)
  have hpost_mb_count : ∀ ℓ, Ω_post.allMutBorrows.count ℓ =
      Ω_pre.allMutBorrows.count ℓ + (regs.flatMap fun r => (m.A_out r).flatMap mutLoansInAbsEntry).count ℓ := fun ℓ => by
    have hp_mb_c := hp_call mutBorrowsInAbsEntry
    have h_a := hpost_an_fm mutBorrowsInVal
    have hp1 : Ω_post.allMutBorrows.Perm
        ((mutBorrowsInVal retVal ++ regs.flatMap (fun r => (m.A_out r).flatMap mutBorrowsInAbsEntry)) ++
         (Ω_args.locals.toList.flatMap (fun p => p.2.mutBorrows) ++
          regs.flatMap (fun r => (m.A_in r).flatMap mutBorrowsInAbsEntry) ++
          Ω_args.anons.toList.flatMap (fun p => mutBorrowsInVal p.2) ++
          Ω_args.abs.flatMap mutBorrowsInAbs)) := by
      have hp_lhs : Ω_post.allMutBorrows.Perm
          (Ω_args.locals.toList.flatMap (fun p => p.2.mutBorrows) ++
           (mutBorrowsInVal retVal ++ Ω_args.anons.toList.flatMap (fun p => mutBorrowsInVal p.2)) ++
           (Ω_args.abs.flatMap (fun A => A.entries.flatMap mutBorrowsInAbsEntry) ++
            (regs.flatMap (fun ρ => (m.A_in ρ).flatMap mutBorrowsInAbsEntry) ++
             regs.flatMap (fun ρ => (m.A_out ρ).flatMap mutBorrowsInAbsEntry)))) := by
        dsimp only [SymState.allMutBorrows]
        rw [hloc_post, habs_post, List.flatMap_append]
        exact List.Perm.append
          (List.Perm.append (List.Perm.refl (Ω_args.locals.toList.flatMap fun p => p.2.mutBorrows)) h_a)
          (List.Perm.append (List.Perm.refl (Ω_args.abs.flatMap (fun A => A.entries.flatMap mutBorrowsInAbsEntry))) hp_mb_c)
      refine hp_lhs.trans (List.perm_iff_count.mpr fun a => ?_)
      rw [show Ω_args.abs.flatMap mutBorrowsInAbs =
        Ω_args.abs.flatMap (fun A => A.entries.flatMap mutBorrowsInAbsEntry) from rfl]
      simp only [List.count_append]; omega
    rw [hp1.count_eq ℓ, List.count_append, List.count_append, oh12 ℓ, hpre_mb_perm.count_eq ℓ]
    simp only [List.count_append, eh3 ℓ]; omega
  have hnoMixed_post : Ω_post.NoMixedLoans := by
    intro ℓ hshr
    rw [← mem_allShrLoans_iff_containsLoanShr, hpost_sl_perm.mem_iff, List.mem_append] at hshr
    refine ⟨fun hmut => ?_, fun hbor => ?_⟩
    · rw [← mem_allMutLoans_iff_containsLoanMut, hpost_ml_perm.mem_iff, List.mem_append] at hmut
      rcases hshr with hspre | hsnew <;> rcases hmut with hmpre | hmnew
      · exact (hwf.partialWF.noMixedLoans ℓ ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mp hspre)).1
          ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mp hmpre)
      · exact (hfresh_pre_loans ℓ (hnew_loan_fresh ℓ (Or.inl hmnew))).2 hspre
      · exact (hfresh_pre_loans ℓ (hnew_loan_fresh ℓ (Or.inr hsnew))).1 hmpre
      · exact oh15 ℓ hmnew hsnew
    · rw [← mem_allMutBorrows_iff_containsBorrowMut] at hbor
      have hp_bor := List.count_pos_iff.mpr hbor
      rw [hpost_mb_count ℓ] at hp_bor
      by_cases hnew_m : 1 ≤ (regs.flatMap fun r => (m.A_out r).flatMap mutLoansInAbsEntry).count ℓ
      · have hm := List.count_pos_iff.mp hnew_m
        rcases hshr with hspre | hsnew
        · exact (hfresh_pre_loans ℓ (hnew_loan_fresh ℓ (Or.inl hm))).2 hspre
        · exact oh15 ℓ hm hsnew
      · have hpre_b : 1 ≤ Ω_pre.allMutBorrows.count ℓ := by omega
        have hb_pre : Ω_pre.containsBorrowMut ℓ := (mem_allMutBorrows_iff_containsBorrowMut _ ℓ).mp (List.count_pos_iff.mp hpre_b)
        rcases hshr with hspre | hsnew
        · exact (hwf.partialWF.noMixedLoans ℓ ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mp hspre)).2 hb_pre
        · have hf := hnew_loan_fresh ℓ (Or.inr hsnew)
          rw [hpre_mb_perm.count_eq ℓ] at hpre_b
          by_cases harg : 1 ≤ (argVals.flatMap mutBorrowsInVal).count ℓ
          · rw [← eh3 ℓ] at harg
            obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp harg)
            obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hr
            have hAin : AbsMapDag.containsLoan m.A_in ℓ := ⟨r, e, he, absEntry_containsLoan_of_mb hmem⟩
            rcases List.mem_append.mp hsnew with hS | hA
            · exact (m.hdisjInRet.2 ℓ (Or.inl hAin)).2 hS
            · obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp hA; obtain ⟨e', he', hmem'⟩ := List.mem_flatMap.mp hr'
              exact (m.hdisjLoan ℓ (Or.inl hAin)).1 ⟨r', e', he', absEntry_containsLoan_of_sl hmem'⟩
          · have hpos : 1 ≤ (Ω_args.locals.toList.flatMap (fun p => p.2.mutBorrows) ++
                Ω_args.anons.toList.flatMap (fun p => mutBorrowsInVal p.2) ++
                Ω_args.abs.flatMap mutBorrowsInAbs).count ℓ := by
              simp only [List.count_append] at hpre_b ⊢; omega
            have hm : ℓ ∈ Ω_args.allMutBorrows := by
              dsimp only [SymState.allMutBorrows]; simpa [List.count_append] using List.count_pos_iff.mp hpos
            exact hf (SymState.containsLoan_of_containsBorrowMut ((mem_allMutBorrows_iff_containsBorrowMut Ω_args ℓ).mp hm))
  have huniqLoanDefs_post : Ω_post.UniqueLoanDefs := by
    rw [SymState.UniqueLoanDefs, nodup_iff_count_le_one]; intro ℓ
    rw [allLoanDefs_count_eq_mut_add_shr_call, hpost_ml_perm.count_eq ℓ, hpost_sl_perm.count_eq ℓ,
      List.count_append, List.count_append]
    have hpre_le := (nodup_iff_count_le_one _).mp hwf.partialWF.uniqueLoanDefs ℓ
    rw [allLoanDefs_count_eq_mut_add_shr_call] at hpre_le
    dsimp only [Ω_pre] at hpre_le ⊢
    have hnew_ml_le := (nodup_iff_count_le_one _).mp oh10 ℓ
    have hnew_sl_le := (nodup_iff_count_le_one _).mp oh13 ℓ
    by_cases h1 : 1 ≤ (regs.flatMap fun r => (m.A_out r).flatMap mutLoansInAbsEntry).count ℓ
    · have hm1 := List.count_pos_iff.mp h1
      have h0_sl : (m.S_ret.map Prod.fst ++ regs.flatMap fun r => (m.A_out r).flatMap shrLoansInAbsEntry).count ℓ = 0 :=
        List.count_eq_zero.mpr (oh15 ℓ hm1)
      have hf := hfresh_pre_loans ℓ (hnew_loan_fresh ℓ (Or.inl hm1))
      have hm0 := List.count_eq_zero.mpr hf.1
      have hs0 := List.count_eq_zero.mpr hf.2
      dsimp only [Ω_pre] at hm0 hs0
      rw [hm0, hs0, h0_sl]
      omega
    · by_cases h2 : 1 ≤ (m.S_ret.map Prod.fst ++ regs.flatMap fun r => (m.A_out r).flatMap shrLoansInAbsEntry).count ℓ
      · have hs1 := List.count_pos_iff.mp h2
        have hf := hfresh_pre_loans ℓ (hnew_loan_fresh ℓ (Or.inr hs1))
        have hm0 := List.count_eq_zero.mpr hf.1
        have hs0 := List.count_eq_zero.mpr hf.2
        dsimp only [Ω_pre] at hm0 hs0
        rw [hm0, hs0]
        omega
      · omega
  have hext_mut_not_new : ∀ ℓ ∈ ext.mutLoans,
      ℓ ∉ regs.flatMap (fun r => (m.A_out r).flatMap mutLoansInAbsEntry) ∧
      ℓ ∉ m.S_ret.map Prod.fst ++ regs.flatMap (fun r => (m.A_out r).flatMap shrLoansInAbsEntry) := fun ℓ hl => by
    have hc := hwf.countingWF.mutCons.extLoan_unique_borrow hl
    rw [hpre_mb_perm.count_eq ℓ] at hc
    by_cases harg : 1 ≤ (argVals.flatMap mutBorrowsInVal).count ℓ
    · rw [← eh3 ℓ] at harg
      obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp harg)
      obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hr
      have hAin : AbsMapDag.containsLoan m.A_in ℓ := ⟨r, e, he, absEntry_containsLoan_of_mb hmem⟩
      refine ⟨fun hml => ?_, fun hsl => ?_⟩
      · obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp hml; obtain ⟨e', he', hmem'⟩ := List.mem_flatMap.mp hr'
        exact (m.hdisjLoan ℓ (Or.inl hAin)).1 ⟨r', e', he', absEntry_containsLoan_of_ml hmem'⟩
      · rcases List.mem_append.mp hsl with hS | hA
        · exact (m.hdisjInRet.2 ℓ (Or.inl hAin)).2 hS
        · obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp hA; obtain ⟨e', he', hmem'⟩ := List.mem_flatMap.mp hr'
          exact (m.hdisjLoan ℓ (Or.inl hAin)).1 ⟨r', e', he', absEntry_containsLoan_of_sl hmem'⟩
    · have hnotFresh : ¬ Ω_args.LoanFresh ℓ := fun hf => by
        have hpos : 1 ≤ (Ω_args.locals.toList.flatMap (fun p => p.2.mutBorrows) ++
            Ω_args.anons.toList.flatMap (fun p => mutBorrowsInVal p.2) ++
            Ω_args.abs.flatMap mutBorrowsInAbs).count ℓ := by
          simp only [List.count_append] at hc ⊢; omega
        have hm : ℓ ∈ Ω_args.allMutBorrows := by
          dsimp only [SymState.allMutBorrows]
          simpa [List.count_append] using List.count_pos_iff.mp hpos
        exact hf (SymState.containsLoan_of_containsBorrowMut ((mem_allMutBorrows_iff_containsBorrowMut Ω_args ℓ).mp hm))
      exact ⟨fun hml => hnotFresh (hnew_loan_fresh ℓ (Or.inl hml)),
        fun hsl => hnotFresh (hnew_loan_fresh ℓ (Or.inr hsl))⟩
  have hmutCons_post : MutLoanConservation ext.mutLoans Ω_post :=
    MutLoanConservation.of_uniqueLoanDefs huniqLoanDefs_post hwf.countingWF.mutCons.extNodup
      (fun ℓ hl hm => by
        rw [← mem_allMutLoans_iff_containsLoanMut, hpost_ml_perm.mem_iff, List.mem_append] at hm
        rcases hm with hpre | hnew
        · exact hwf.countingWF.mutCons.extDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mp hpre)
        · exact (hext_mut_not_new ℓ hl).1 hnew)
      (fun ℓ hl hs => by
        rw [← mem_allShrLoans_iff_containsLoanShr, hpost_sl_perm.mem_iff, List.mem_append] at hs
        rcases hs with hpre | hnew
        · exact hwf.countingWF.mutCons.extDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mp hpre)
        · exact (hext_mut_not_new ℓ hl).2 hnew)
      (fun ℓ => by
        dsimp only [mutBorrowCount, mutLoanCount]
        rw [hpost_mb_count ℓ, hpost_ml_perm.count_eq ℓ, List.count_append]
        have heq := hwf.countingWF.mutCons.countEq ℓ
        dsimp only [mutBorrowCount, mutLoanCount, Ω_pre] at heq ⊢
        omega)
  have hext_shr_notFresh : ∀ ℓ ∈ ext.shrLoans, ¬ Ω_args.LoanFresh ℓ := fun ℓ hℓ hf => by
    obtain ⟨A, hA, _, hc⟩ := hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ hℓ
    exact hf (SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inr ⟨A, habs_pre ▸ hA, hc⟩)))
  have hshrBacked_post : ShrBorrowsBacked ext.shrLoans Ω_post :=
    { extShrNodup := hwf.countingWF.shrBacked.extShrNodup
      extShrDisjMut := fun ℓ hl hm => by
        rw [← mem_allMutLoans_iff_containsLoanMut, hpost_ml_perm.mem_iff, List.mem_append] at hm
        rcases hm with hpre | hnew
        · exact hwf.countingWF.shrBacked.extShrDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mp hpre)
        · exact hext_shr_notFresh ℓ hl (hnew_loan_fresh ℓ (Or.inl hnew))
      extShrDisjShr := fun ℓ hl hs => by
        rw [← mem_allShrLoans_iff_containsLoanShr, hpost_sl_perm.mem_iff, List.mem_append] at hs
        rcases hs with hpre | hnew
        · exact hwf.countingWF.shrBacked.extShrDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mp hpre)
        · exact hext_shr_notFresh ℓ hl (hnew_loan_fresh ℓ (Or.inr hnew))
      extShrInNonEndAbs := fun ℓ hl => by
        obtain ⟨A, hA, hcan, hc⟩ := hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ hl
        exact ⟨A, habs_post ▸ List.mem_append_left _ (habs_pre ▸ hA), hcan, hc⟩
      extShrNotOutside := fun ℓ hl => by
        have hno := hwf.countingWF.shrBacked.extShrNotOutside ℓ hl
        refine ⟨fun ⟨x, w, hx, hc⟩ => hno.1 ⟨x, w, by rwa [SymState.getLocal?, hloc_pre, ← hloc_post], hc⟩,
          fun ⟨u, w, hu, hc⟩ => ?_, fun ⟨A, hA, hcan, hc⟩ => ?_⟩
        · have hm := (Ω_post.getAnon?_eq_some_iff_mem_toList u w).mp hu
          rw [hpost_an_perm.mem_iff, List.mem_cons] at hm
          rcases hm with heq | h_old
          · injection heq with hk hw; subst hw
            exact hext_shr_notFresh ℓ hl (oh8 ℓ (Or.inl (symVal_containsLoan_of_bsr hc)))
          · exact hno.2.1 ⟨u, w, (Ω_pre.getAnon?_eq_some_iff_mem_toList u w).mpr
              (hxs_perm.symm.subset (List.mem_append_right _ h_old)), hc⟩
        · rw [habs_post, List.mem_append] at hA
          rcases hA with h_old | h_new
          · exact hno.2.2 ⟨A, habs_pre ▸ h_old, hcan, hc⟩
          · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc
            rcases buildDagAbsList_mem_cases h_new with ⟨ρ, _, _, rfl⟩ | ⟨ρ, _, rfl⟩
            · rw [hpipe_nil ρ] at he; cases he
            · dsimp only at he; rw [hmain_eq ρ, List.mem_append] at he
              rcases he with h1 | h2
              · have := hA_in_noExt ρ e h1 ℓ hl; rw [this] at hce; cases hce
              · exact hext_shr_notFresh ℓ hl (oh8 ℓ (Or.inr (Or.inl ⟨ρ, e, h2, absEntry_containsLoan_of_bsr hce⟩)))
      backed := fun ℓ hb => by
        have hpre_or_new : Ω_pre.containsBorrowShrRes ℓ ∨
            ℓ ∈ shrBorrowsInVal retVal ++ regs.flatMap (fun r => (m.A_out r).flatMap shrBorrowsInAbsEntry) := by
          rcases hb with ⟨x, w, hx, hc⟩ | ⟨u, w, hu, hc⟩ | ⟨A, hA, hAc⟩
          · exact Or.inl (Or.inl ⟨x, w, by rwa [SymState.getLocal?, hloc_pre, ← hloc_post], hc⟩)
          · have hm := (Ω_post.getAnon?_eq_some_iff_mem_toList u w).mp hu
            rw [hpost_an_perm.mem_iff, List.mem_cons] at hm
            rcases hm with heq | h_old
            · injection heq with hk hw
              rw [hw] at hc
              rcases (mem_shrOrResBorrowsInVal_iff ℓ retVal).mpr hc with hs | hr
              · exact Or.inr (List.mem_append_left _ hs)
              · have hrb := SymVal.hasResBorrow_false_imp _ oh4; rw [hrb] at hr; cases hr
            · exact Or.inl (Or.inr (Or.inl ⟨u, w, (Ω_pre.getAnon?_eq_some_iff_mem_toList u w).mpr
                (hxs_perm.symm.subset (List.mem_append_right _ h_old)), hc⟩))
          · rw [habs_post, List.mem_append] at hA
            rcases hA with h_old | h_new
            · exact Or.inl (Or.inr (Or.inr ⟨A, habs_pre ▸ h_old, hAc⟩))
            · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hAc
              rcases buildDagAbsList_mem_cases h_new with ⟨ρ, _, _, rfl⟩ | ⟨ρ, hρ, rfl⟩
              · rw [hpipe_nil ρ] at he; cases he
              · dsimp only at he; rw [hmain_eq ρ, List.mem_append] at he
                rcases he with h1 | h2
                · rcases (mem_shrOrResBorrowsInAbsEntry_iff ℓ e).mpr hce with hs | hr
                  · rcases eh4 ρ e h1 ℓ hs with hv | hΩ
                    · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hv
                      obtain ⟨⟨u', w'⟩, hu', heq⟩ := List.mem_map.mp (hxs_map.symm.subset hw)
                      dsimp only at heq; subst heq
                      exact Or.inl (Or.inr (Or.inl ⟨u', w', (Ω_pre.getAnon?_eq_some_iff_mem_toList u' w').mpr
                        (hxs_perm.symm.subset (List.mem_append_left _ hu')), hcw⟩))
                    · exact Or.inl (by
                        rcases hΩ with ⟨x, w, hx, hcw⟩ | ⟨u', w, hu', hcw⟩ | ⟨B, hB, hBc⟩
                        · exact Or.inl ⟨x, w, by rwa [SymState.getLocal?, hloc_pre], hcw⟩
                        · exact Or.inr (Or.inl ⟨u', w, (Ω_pre.getAnon?_eq_some_iff_mem_toList u' w).mpr
                            (hxs_perm.symm.subset (List.mem_append_right _ ((Ω_args.getAnon?_eq_some_iff_mem_toList u' w).mp hu'))), hcw⟩)
                        · exact Or.inr (Or.inr ⟨B, habs_pre ▸ hB, hBc⟩))
                  · rw [(eh2 ρ e h1).2.2.2.1] at hr; cases hr
                · rcases (mem_shrOrResBorrowsInAbsEntry_iff ℓ e).mpr hce with hs | hr
                  · exact Or.inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ρ, hρ, List.mem_flatMap.mpr ⟨e, h2, hs⟩⟩))
                  · rw [(oh6 ρ e h2).1.resBorrowsInAbsEntry_eq_nil] at hr; cases hr
        rcases hpre_or_new with hpre | hnew
        · rcases hwf.countingWF.shrBacked.backed ℓ hpre with hs | he
          · exact Or.inl ((mem_allShrLoans_iff_containsLoanShr Ω_post ℓ).mp
              (hpost_sl_perm.symm.subset (List.mem_append_left _ ((mem_allShrLoans_iff_containsLoanShr Ω_pre ℓ).mpr hs))))
          · exact Or.inr he
        · have hcnt := oh14 ℓ
          have hpos : 1 ≤ (shrBorrowsInVal retVal).count ℓ +
              (regs.flatMap fun r => (m.A_out r).flatMap shrBorrowsInAbsEntry).count ℓ := by
            rw [← List.count_append]; exact List.count_pos_iff.mpr hnew
          have hpos_sl : 1 ≤ (m.S_ret.map Prod.fst ++ regs.flatMap fun r => (m.A_out r).flatMap shrLoansInAbsEntry).count ℓ := by
            rw [List.count_append]; omega
          exact Or.inl ((mem_allShrLoans_iff_containsLoanShr Ω_post ℓ).mp
            (hpost_sl_perm.symm.subset (List.mem_append_right _ (List.count_pos_iff.mp hpos_sl)))) }
  have hext_proj_notFresh : ∀ p ∈ ext.projs, ¬ Ω_args.SymFresh p.1 := fun p hp hf => by
    obtain ⟨A, hA, _, τ, R, he, _⟩ := hwf.countingWF.projCov.extProjInNonEndAbs p hp
    exact hf (Or.inr (Or.inr ⟨A, habs_pre ▸ hA, List.any_eq_true.mpr
      ⟨.projBorrows p.1 τ R, he, by simp [AbsProjEntry.containsSym]⟩⟩))
  have hprojCov_post : ProjCoverageWF ext.projs Ω_post :=
    { maskWF := fun A hA e he => by
        rw [habs_post, List.mem_append] at hA
        rcases hA with h_old | h_new
        · exact hwf.countingWF.projCov.maskWF A (habs_pre ▸ h_old) e he
        · rcases buildDagAbsList_mem_cases h_new with ⟨ρ, _, _, rfl⟩ | ⟨ρ, _, rfl⟩
          · rw [hpipe_nil ρ] at he; cases he
          · dsimp only at he; rw [hmain_eq ρ, List.mem_append] at he
            exact he.elim (fun h => (eh1 ρ e h).2) (fun h => (oh6 ρ e h).2)
      extProjNodup := hwf.countingWF.projCov.extProjNodup
      extProjNoErased := hwf.countingWF.projCov.extProjNoErased
      extProjDisjLoan := fun p hp => Classical.byContradiction fun hne0 => by
        have hpos : 1 ≤ projLoanRegionCount Ω_post p.1 p.2 := Nat.pos_of_ne_zero hne0
        obtain ⟨A, hA, e, he, hcases⟩ := ProjCoverageWF.exists_projLoan_of_pos hpos
        have hce : 1 ≤ e.countProjLoanRegion p.1 p.2 := by
          rcases hcases with ⟨τ, R, rfl, hmem⟩ | ⟨τ, R, rfl, hmem⟩ <;>
            simp [AbsProjEntry.countProjLoanRegion, hmem]
        rw [habs_post, List.mem_append] at hA
        rcases hA with h_old | h_new
        · have hpre_pos : 1 ≤ projLoanRegionCount Ω_pre p.1 p.2 :=
            Nat.le_trans hce (Nat.le_trans (ProjCoverageWF.cntLe_sum_of_mem he)
              (ProjCoverageWF.cntLe_sum_of_mem (f := RegionAbs.countProjLoanRegion p.1 p.2) (habs_pre ▸ h_old)))
          have hpre_zero : projLoanRegionCount Ω_pre p.1 p.2 = 0 := hwf.countingWF.projCov.extProjDisjLoan p hp
          omega
        · rcases buildDagAbsList_mem_cases h_new with ⟨ρ, _, _, rfl⟩ | ⟨ρ, hρ, rfl⟩
          · rw [hpipe_nil ρ] at he; cases he
          · dsimp only at he; rw [hmain_eq ρ, List.mem_append] at he
            rcases he with h1 | h2
            · have hin_pos : 1 ≤ ((regs.flatMap m.A_in).map (AbsProjEntry.countProjLoanRegion p.1 p.2)).sum :=
                Nat.le_trans hce (ProjCoverageWF.cntLe_sum_of_mem (List.mem_flatMap.mpr ⟨ρ, hρ, h1⟩))
              rw [eh5 p.1 p.2] at hin_pos; omega
            · exact hext_proj_notFresh p hp (oh7 p.1 (Or.inr ⟨ρ, e, h2, absEntry_containsSym_of_projL hce⟩))
      extProjInNonEndAbs := fun p hp => by
        obtain ⟨A, hA, hcan, τ, R, he, hmem⟩ := hwf.countingWF.projCov.extProjInNonEndAbs p hp
        exact ⟨A, habs_post ▸ List.mem_append_left _ (habs_pre ▸ hA), hcan, τ, R, he, hmem⟩
      conservation := fun σ ρ hne => by
        dsimp only [ProjRegionConservation]
        have hp_main : (regs.flatMap m.mainEntries).Perm (regs.flatMap m.A_in ++ regs.flatMap m.A_out) := by
          rw [show regs.flatMap m.mainEntries = regs.flatMap (fun r => m.A_in r ++ m.A_out r) from
            list_flatMap_congr_left fun r _ => hmain_eq r]
          exact flatMap_append_entries_perm_call regs m.A_in m.A_out
        have hloan_post : projLoanRegionCount Ω_post σ ρ =
            projLoanRegionCount Ω_pre σ ρ +
              ((regs.flatMap m.A_out).map (AbsProjEntry.countProjLoanRegion σ ρ)).sum := by
          dsimp only [projLoanRegionCount]
          rw [habs_post, List.map_append, List.sum_append, ← habs_pre]
          have hs1 := buildDagAbsList_entries_sum_pipeNil info m.mainPairs m.pipePairs m.pipeEntries
            m.mainEntries true hpipe_nil (AbsProjEntry.countProjLoanRegion σ ρ)
          rw [show (As_call.map (RegionAbs.countProjLoanRegion σ ρ)).sum =
              ((regs.flatMap m.mainEntries).map (AbsProjEntry.countProjLoanRegion σ ρ)).sum from hs1,
            cntPerm_sum_map hp_main _, List.map_append, List.sum_append, eh5 σ ρ, Nat.zero_add]
        have han_post : (Ω_post.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum =
            retVal.countSymBRegion σ ρ + (Ω_args.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum := by
          simpa [List.map_cons, List.sum_cons] using cntPerm_sum_map hpost_an_perm (fun p : LLBC.Unnamed × SymVal => p.2.countSymBRegion σ ρ)
        have han_pre : (Ω_pre.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum =
            (argVals.map (SymVal.countSymBRegion σ ρ)).sum +
              (Ω_args.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum := by
          have h1 := cntPerm_sum_map hxs_perm (fun p : LLBC.Unnamed × SymVal => p.2.countSymBRegion σ ρ)
          have h2 : (xs_arg.map fun p : LLBC.Unnamed × SymVal => p.2.countSymBRegion σ ρ).sum =
              (argVals.map (SymVal.countSymBRegion σ ρ)).sum := by
            have := cntPerm_sum_map hxs_map (SymVal.countSymBRegion σ ρ)
            simpa [List.map_map, Function.comp_def] using this
          rw [List.map_append, List.sum_append, h2] at h1; exact h1
        have hbor_post : projBorrowRegionCount Ω_post σ ρ =
            projBorrowRegionCount Ω_pre σ ρ +
              (retVal.countSymBRegion σ ρ +
               ((regs.flatMap m.A_out).map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum) := by
          dsimp only [projBorrowRegionCount]
          rw [hloc_post, hloc_pre, habs_post, List.map_append, List.sum_append, ← habs_pre]
          have hs1 := buildDagAbsList_entries_sum_pipeNil info m.mainPairs m.pipePairs m.pipeEntries
            m.mainEntries true hpipe_nil (AbsProjEntry.countProjBorrowRegion σ ρ)
          rw [show (As_call.map (RegionAbs.countProjBorrowRegion σ ρ)).sum =
              ((regs.flatMap m.mainEntries).map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum from hs1,
            cntPerm_sum_map hp_main _, List.map_append, List.sum_append,
            han_post, han_pre, hproj_align σ ρ hne]
          dsimp only [Ω_pre]; omega
        have hpre_cons := hwf.countingWF.projCov.conservation σ ρ hne
        dsimp only [ProjRegionConservation] at hpre_cons
        change projBorrowRegionCount Ω_pre σ ρ =
            projLoanRegionCount Ω_pre σ ρ + ext.projs.count (σ, ρ) ∧
          projLoanRegionCount Ω_pre σ ρ + ext.projs.count (σ, ρ) ≤ 1 at hpre_cons
        have hret_cons := oh16 σ ρ hne
        rw [hloan_post, hbor_post]
        refine ⟨by omega, ?_⟩
        by_cases h1 : 1 ≤ ((regs.flatMap m.A_out).map (AbsProjEntry.countProjLoanRegion σ ρ)).sum
        · obtain ⟨e, he, hc⟩ := ProjCoverageWF.cntExists_pos_of_sum_pos h1
          obtain ⟨r, _, her⟩ := List.mem_flatMap.mp he
          have hfr : Ω_args.SymFresh σ := oh7 σ (Or.inr ⟨r, e, her, absEntry_containsSym_of_projL hc⟩)
          have hl0 : projLoanRegionCount Ω_pre σ ρ = 0 := by
            rw [show projLoanRegionCount Ω_pre σ ρ = projLoanRegionCount Ω_args σ ρ from by
              simp [projLoanRegionCount, habs_pre]]
            exact projLoanRegionCount_eq_zero_of_symFresh ρ hfr
          have hext0 : ext.projs.count (σ, ρ) = 0 :=
            List.count_eq_zero.mpr fun hm => hext_proj_notFresh (σ, ρ) hm hfr
          omega
        · omega }
  have hstatic_post : Ω_post.StaticLoansWF := by
    intro ℓ ty hst
    have hno := hnoMixed_post ℓ (Or.inr (Or.inr (Or.inl (by simp [hst]))))
    refine ⟨hno.1, hno.2, fun hres => ?_⟩
    have hpre_res : Ω_pre.containsBorrowRes ℓ := by
      rcases hres with ⟨x, w, hx, hc⟩ | ⟨u, w, hu, hc⟩
      · exact Or.inl ⟨x, w, by rwa [SymState.getLocal?, hloc_pre, ← hloc_post], hc⟩
      · have hm := (Ω_post.getAnon?_eq_some_iff_mem_toList u w).mp hu
        rw [hpost_an_perm.mem_iff, List.mem_cons] at hm
        rcases hm with heq | h_old
        · injection heq with hk hw
          rw [hw] at hc
          have hnil := SymVal.hasResBorrow_false_imp retVal oh4
          have hmem := (mem_resBorrowsInVal_iff ℓ retVal).mpr hc
          rw [hnil] at hmem; cases hmem
        · exact Or.inr ⟨u, w, (Ω_pre.getAnon?_eq_some_iff_mem_toList u w).mpr
            (hxs_perm.symm.subset (List.mem_append_right _ h_old)), hc⟩
    have hm : (ℓ, ty) ∈ Ω_post.staticLoans.toList := (Ω_post.getStaticLoan?_eq_some_iff_mem_toList ℓ ty).mp hst
    rw [hstat_perm.mem_iff, List.mem_append] at hm
    rcases hm with h_S | h_old
    · have hf := m.hstat_fresh (ℓ, ty) h_S
      rcases hpre_res with ⟨x, w, hx, hc⟩ | ⟨u, w, hu, hc⟩
      · exact hf (SymState.containsLoan_of_containsBorrowShrRes
          (Or.inl ⟨x, w, by rwa [SymState.getLocal?, ← hloc_pre],
            (mem_shrOrResBorrowsInVal_iff ℓ w).mp (Or.inr ((mem_resBorrowsInVal_iff ℓ w).mpr hc))⟩))
      · rcases (pushPendingAnons_exists_anon_iff Ω_args argVals w).mp ⟨u, hu⟩ with ⟨u₀, hu₀⟩ | hw'
        · exact hf (SymState.containsLoan_of_containsBorrowShrRes
            (Or.inr (Or.inl ⟨u₀, w, hu₀, (mem_shrOrResBorrowsInVal_iff ℓ w).mp (Or.inr ((mem_resBorrowsInVal_iff ℓ w).mpr hc))⟩)))
        · have hmem := (mem_resBorrowsInVal_iff ℓ w).mpr hc
          rw [List.flatMap_eq_nil_iff.mp harg_rb0 w hw'] at hmem; cases hmem
    · have hst0 := (Ω_args.getStaticLoan?_eq_some_iff_mem_toList ℓ ty).mpr h_old
      have hst_pre : Ω_pre.getStaticLoan? ℓ = some ty := by
        rw [SymState.getStaticLoan?, pushPendingAnons_staticLoans]; exact hst0
      exact (hwf.partialWF.staticLoansWF ℓ ty hst_pre).2.2 hpre_res
  have hpartial_post : PartialStateWF krate Ω_post :=
    { localsWF := fun x s hx => by
        rw [SymState.getLocal?, hloc_post] at hx
        exact hwf.partialWF.localsWF x s (by rw [SymState.getLocal?, pushPendingAnons_locals]; exact hx)
      anonsWF := fun u w hu => by
        have hm := (Ω_post.getAnon?_eq_some_iff_mem_toList u w).mp hu
        rw [hpost_an_perm.mem_iff, List.mem_cons] at hm
        rcases hm with heq | h_old
        · injection heq with hk hw; subst hw; exact oh1.mono id (fun h => by cases h)
        · exact hwf.partialWF.anonsWF u w (by
            have h0 := (Ω_args.getAnon?_eq_some_iff_mem_toList u w).mpr h_old
            exact (Ω_pre.getAnon?_eq_some_iff_mem_toList u w).mpr
              (hxs_perm.symm.subset (List.mem_append_right _ ((Ω_args.getAnon?_eq_some_iff_mem_toList u w).mp h0))))
      absWF := habs_wf
      allUniqueAbs := huniqAbs_post
      parentsWF := hparents_post
      noMixedLoans := hnoMixed_post
      staticLoansWF := hstatic_post
      uniqueSym := huniqSym_post
      uniqueLoanDefs := huniqLoanDefs_post
      uniqueBorrowMut := hmutCons_post.uniqueBorrowMut }
  exact ⟨hpartial_post, ⟨hshrBacked_post, hmutCons_post, hprojCov_post, hwf.countingWF.extMutShrDisj⟩⟩

end CallSiteAndSymEvalWF

end Aeneas.Sym

