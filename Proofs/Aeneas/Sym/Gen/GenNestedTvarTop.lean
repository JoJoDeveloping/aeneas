import Proofs.Aeneas.Sym.Gen.SubstInstSigFanout
import Proofs.Aeneas.Sym.Gen.SubstReorgFanout
import Proofs.Aeneas.Sym.Gen.SubstStateRelFanout
import Proofs.Aeneas.Sym.Gen.SubstInitFinalDagFanout

/-!
# Top-Level & Tuple-Nested 2-Tier Mutable Reference Lowering (`Aeneas.Sym.Gen.GenNestedTvarTop`)

Implements `M35` (`AENEAS_LLBC_PORT_PLAN.md` `§5.4` item 4, Stage 4) over `M27..M32`:

1. **Section 1 — Nested-2 Value & 3-Abstraction Lowering (`innerSymOf := id`,
   `[main_{ρ_out}, pipe_{ρ_in}, main_{ρ_in}]`)**:
   - `Nested2ParamBinding`, `innerSymOf`, `Nested2ParamMap`, `substGNested2LeafVal`,
     `substGNested2Val`, and `mkNested2TripleAbs`.
   - Exact structural agreement with `ProjOutputDag.refMutNested`, `InitExternDag.refMutNested`,
     and `buildDagAbsList` (`mkInitSymResult?`) on `Nested2Spec` and arbitrary top-level /
     tuple mixes of `Mode2TyArgShape` (`.flat`, `.nested2`, `.tupleOf`), packaged in
     `InitSymNested2Bridge` / `mkInitSymNested2Bridge`.
2. **Section 2 — Nested-2 Move/Copy/Tuple Body Preservation & `FinalSymDag` Exit Lowering**:
   - `Nested2BodyStep` (`moveLocal`, `packTuple`, `projTupleField`), `applyNested2BodyStep?`,
     `runNested2BodyTrace?`, proving move/tuple body operations commute with `substGNested2Val`
     and leave `[main_{ρ_out}, pipe_{ρ_in}, main_{ρ_in}]` untouched.
   - `retProjDag_of_nested2`, `retProjDag_of_mode2Shape`, `finalSymDag_of_nested2`,
     `lowerNested2FinalSymDag?`, and `lowerNested2FinalSymDag?_sound`.
3. **Section 3 — Top-Level Certified Nested-2 Lowerer (`lowerNested2Cert?`) & Kernel `cbv` Canaries**:
   - `Nested2LoweredCert`, `lowerNested2Cert?`, and `lowerNested2Cert?_sound` certifying
     `ValidTySubstNested2 ∧ isDag ∧ InitSymDag ∧ Reorg ∧ StateRel ∧ FinalSymDag`.
   - Three kernel-checked `private example ... := by cbv` canaries (`id<T>`, `pair_swap<T, U>`,
     and negative outlives rejection).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym

namespace Gen

open Aeneas.Sym
open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg

/-! ## Internal Helpers (`nest2G*`) -/

section Nest2Helpers

private theorem nest2G_map_attach_eq {α β : Type} (xs : List α) (g : α → β) :
    xs.attach.map (fun x => g x.val) = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.map_cons, List.map_cons, List.map_map]
    exact congrArg (g x :: ·) ih

private theorem nest2G_all_attach_eq {α : Type} (xs : List α) (p : α → Bool) :
    xs.attach.all (fun x => p x.val) = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.all_cons, List.all_cons, List.all_map]
    exact congrArg (p x && ·) ih

private theorem nest2G_any_attach_eq {α : Type} (xs : List α) (p : α → Bool) :
    xs.attach.any (fun x => p x.val) = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.any_cons, List.any_cons, List.any_map]
    exact congrArg (p x || ·) ih

private theorem nest2G_mem_if_singleton {α : Type} {c : Bool} {x y : α}
    (h : y ∈ (if c then [x] else [])) : y = x := by
  split at h
  · simp only [List.mem_singleton] at h; exact h
  · cases h

private theorem nest2G_empty_symFresh (σ : SymId) : SymState.empty.SymFresh σ := by
  rintro (⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩); simp at hx; simp at hu; cases hA

private theorem nest2G_empty_loanFresh (ℓ : LLBC.Loan) : SymState.empty.LoanFresh ℓ := by
  rintro (⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | hstat | ⟨_, hA, _⟩)
  · simp at hx
  · simp at hu
  · simp at hstat
  · cases hA

private theorem nest2G_range_nil (st : InitGenState) :
    InitGenRange st st [] (fun _ => []) (fun _ => []) [] where
  symMono := Nat.le_refl _; loanMono := Nat.le_refl _
  symBound _ h := by rcases h with h | ⟨_, _, hm, _⟩ | ⟨_, _, hm, _⟩; simp at h; cases hm; cases hm
  loanBound _ h := by rcases h with h | ⟨_, _, hm, _⟩ | ⟨_, _, hm, _⟩ | hm; simp at h; cases hm; cases hm; cases hm
  staticNodup := .nil

private theorem nest2G_range_symLoan1 {st : InitGenState} {vs : List SymVal}
    {A P : RegionVar → List AbsProjEntry}
    (hs_v : ∀ v ∈ vs, ∀ σ, v.containsSym σ = true → σ = st.nextSym)
    (hs_A : ∀ ρ, ∀ e ∈ A ρ, ∀ σ, e.containsSym σ = true → σ = st.nextSym)
    (hs_P : ∀ ρ, ∀ e ∈ P ρ, ∀ σ, e.containsSym σ = true → σ = st.nextSym)
    (hl_v : ∀ v ∈ vs, ∀ ℓ, v.containsLoan ℓ = true → ℓ = st.nextLoan)
    (hl_A : ∀ ρ, ∀ e ∈ A ρ, ∀ ℓ, e.containsLoan ℓ = true → ℓ = st.nextLoan)
    (hl_P : ∀ ρ, ∀ e ∈ P ρ, ∀ ℓ, e.containsLoan ℓ = true → ℓ = st.nextLoan) :
    InitGenRange st { nextSym := st.nextSym + 1, nextLoan := st.nextLoan + 1 } vs A P [] where
  symMono := Nat.le_succ _; loanMono := Nat.le_succ _
  symBound σ hσ := by
    have heq : σ = st.nextSym := by
      rcases hσ with hs | ⟨ρ, e, he, hcs⟩ | ⟨ρ, e, he, hcs⟩
      · obtain ⟨v, hv, hcv⟩ := List.any_eq_true.mp hs; exact hs_v v hv σ hcv
      · exact hs_A ρ e he σ hcs
      · exact hs_P ρ e he σ hcs
    subst heq; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  loanBound ℓ hℓ := by
    have heq : ℓ = st.nextLoan := by
      rcases hℓ with hl | ⟨ρ, e, he, hcl⟩ | ⟨ρ, e, he, hcl⟩ | hS
      · obtain ⟨v, hv, hcl⟩ := List.any_eq_true.mp hl; exact hl_v v hv ℓ hcl
      · exact hl_A ρ e he ℓ hcl
      · exact hl_P ρ e he ℓ hcl
      · cases hS
    subst heq; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  staticNodup := .nil

private theorem nest2G_range_weaken {st₀ st₁ st₀' st₁' : InitGenState} {vs : List SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (h : InitGenRange st₀ st₁ vs A P S) (hs0 : st₀'.nextSym ≤ st₀.nextSym)
    (hl0 : st₀'.nextLoan ≤ st₀.nextLoan) (hs1 : st₁.nextSym ≤ st₁'.nextSym)
    (hl1 : st₁.nextLoan ≤ st₁'.nextLoan) : InitGenRange st₀' st₁' vs A P S where
  symMono := Nat.le_trans hs0 (Nat.le_trans h.symMono hs1)
  loanMono := Nat.le_trans hl0 (Nat.le_trans h.loanMono hl1)
  symBound σ hσ := let ⟨a, b⟩ := h.symBound σ hσ; ⟨Nat.le_trans hs0 a, Nat.lt_of_lt_of_le b hs1⟩
  loanBound ℓ hℓ := let ⟨a, b⟩ := h.loanBound ℓ hℓ; ⟨Nat.le_trans hl0 a, Nat.lt_of_lt_of_le b hl1⟩
  staticNodup := h.staticNodup

private theorem nest2G_range_disj_of_seq {st₀ st₁ st₂ : InitGenState} {vs₀ vs₁ : List SymVal}
    {A₀ P₀ A₁ P₁ : RegionVar → List AbsProjEntry} {S₀ S₁ : List (LLBC.Loan × SymTy)}
    (h₀ : InitGenRange st₀ st₁ vs₀ A₀ P₀ S₀) (h₁ : InitGenRange st₁ st₂ vs₁ A₁ P₁ S₁) :
    (∀ σ, (vs₀.any (·.containsSym σ) = true ∨ AbsMapDag.containsSym A₀ σ ∨ AbsMapDag.containsSym P₀ σ) →
      (vs₁.any (·.containsSym σ)) = false ∧ ¬ AbsMapDag.containsSym A₁ σ ∧ ¬ AbsMapDag.containsSym P₁ σ) ∧
    (∀ ℓ, (vs₀.any (·.containsLoan ℓ) = true ∨ AbsMapDag.containsLoan A₀ ℓ ∨ AbsMapDag.containsLoan P₀ ℓ ∨ ℓ ∈ S₀.map Prod.fst) →
      (vs₁.any (·.containsLoan ℓ)) = false ∧ ¬ AbsMapDag.containsLoan A₁ ℓ ∧ ¬ AbsMapDag.containsLoan P₁ ℓ ∧ ℓ ∉ S₁.map Prod.fst) := by
  refine ⟨fun σ hσ => ?_, fun ℓ hℓ => ?_⟩
  · have hb0 := (h₀.symBound σ hσ).2
    refine ⟨?_, ?_, ?_⟩
    · cases hv : vs₁.any (·.containsSym σ)
      · rfl
      · exact absurd (Nat.lt_of_lt_of_le hb0 (h₁.symBound σ (Or.inl hv)).1) (Nat.lt_irrefl _)
    · intro hm; exact absurd (Nat.lt_of_lt_of_le hb0 (h₁.symBound σ (Or.inr (Or.inl hm))).1) (Nat.lt_irrefl _)
    · intro hm; exact absurd (Nat.lt_of_lt_of_le hb0 (h₁.symBound σ (Or.inr (Or.inr hm))).1) (Nat.lt_irrefl _)
  · have hb0 := (h₀.loanBound ℓ hℓ).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases hv : vs₁.any (·.containsLoan ℓ)
      · rfl
      · exact absurd (Nat.lt_of_lt_of_le hb0 (h₁.loanBound ℓ (Or.inl hv)).1) (Nat.lt_irrefl _)
    · intro hm; exact absurd (Nat.lt_of_lt_of_le hb0 (h₁.loanBound ℓ (Or.inr (Or.inl hm))).1) (Nat.lt_irrefl _)
    · intro hm; exact absurd (Nat.lt_of_lt_of_le hb0 (h₁.loanBound ℓ (Or.inr (Or.inr (Or.inl hm)))).1) (Nat.lt_irrefl _)
    · intro hm; exact absurd (Nat.lt_of_lt_of_le hb0 (h₁.loanBound ℓ (Or.inr (Or.inr (Or.inr hm)))).1) (Nat.lt_irrefl _)

private theorem nest2G_range_append {st₀ st₁ st₂ : InitGenState} {vs₁ vs₂ : List SymVal}
    {A₁ P₁ A₂ P₂ : RegionVar → List AbsProjEntry} {S₁ S₂ : List (LLBC.Loan × SymTy)}
    (h₁ : InitGenRange st₀ st₁ vs₁ A₁ P₁ S₁) (h₂ : InitGenRange st₁ st₂ vs₂ A₂ P₂ S₂) :
    InitGenRange st₀ st₂ (vs₁ ++ vs₂) (fun ρ => A₁ ρ ++ A₂ ρ) (fun ρ => P₁ ρ ++ P₂ ρ) (S₁ ++ S₂) := by
  have w₁ := nest2G_range_weaken h₁ (Nat.le_refl _) (Nat.le_refl _) h₂.symMono h₂.loanMono
  have w₂ := nest2G_range_weaken h₂ h₁.symMono h₁.loanMono (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨Nat.le_trans h₁.symMono h₂.symMono, Nat.le_trans h₁.loanMono h₂.loanMono, ?_, ?_, ?_⟩
  · rintro σ (hs | ⟨ρ, e, he, hcs⟩ | ⟨ρ, e, he, hcs⟩)
    · simp only [List.any_append, Bool.or_eq_true] at hs
      rcases hs with h | h; exact w₁.symBound σ (Or.inl h); exact w₂.symBound σ (Or.inl h)
    · rcases List.mem_append.mp he with h | h
      · exact w₁.symBound σ (Or.inr (Or.inl ⟨ρ, e, h, hcs⟩))
      · exact w₂.symBound σ (Or.inr (Or.inl ⟨ρ, e, h, hcs⟩))
    · rcases List.mem_append.mp he with h | h
      · exact w₁.symBound σ (Or.inr (Or.inr ⟨ρ, e, h, hcs⟩))
      · exact w₂.symBound σ (Or.inr (Or.inr ⟨ρ, e, h, hcs⟩))
  · rintro ℓ (hl | ⟨ρ, e, he, hcl⟩ | ⟨ρ, e, he, hcl⟩ | hS)
    · simp only [List.any_append, Bool.or_eq_true] at hl
      rcases hl with h | h; exact w₁.loanBound ℓ (Or.inl h); exact w₂.loanBound ℓ (Or.inl h)
    · rcases List.mem_append.mp he with h | h
      · exact w₁.loanBound ℓ (Or.inr (Or.inl ⟨ρ, e, h, hcl⟩))
      · exact w₂.loanBound ℓ (Or.inr (Or.inl ⟨ρ, e, h, hcl⟩))
    · rcases List.mem_append.mp he with h | h
      · exact w₁.loanBound ℓ (Or.inr (Or.inr (Or.inl ⟨ρ, e, h, hcl⟩)))
      · exact w₂.loanBound ℓ (Or.inr (Or.inr (Or.inl ⟨ρ, e, h, hcl⟩)))
    · rw [List.map_append, List.mem_append] at hS
      rcases hS with h | h
      · exact w₁.loanBound ℓ (Or.inr (Or.inr (Or.inr h)))
      · exact w₂.loanBound ℓ (Or.inr (Or.inr (Or.inr h)))
  · rw [List.map_append, List.nodup_append]
    exact ⟨h₁.staticNodup, h₂.staticNodup, fun a ha b hb heq => by
      subst heq; exact absurd (Nat.lt_of_lt_of_le (h₁.loanBound a (Or.inr (Or.inr (Or.inr ha)))).2
        (h₂.loanBound a (Or.inr (Or.inr (Or.inr hb)))).1) (Nat.lt_irrefl _)⟩

private theorem nest2G_range_wrapTuple {st₀ st₁ : InitGenState} {vs : List SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (h : InitGenRange st₀ st₁ vs A P S) : InitGenRange st₀ st₁ [.tuple vs] A P S where
  symMono := h.symMono; loanMono := h.loanMono
  symBound σ hσ := by
    rcases hσ with hs | hA | hP
    · simp only [List.any_cons, List.any_nil, Bool.or_false, SymVal.containsSym, List.any_eq_true,
        List.mem_attach, true_and, Subtype.exists] at hs
      obtain ⟨x, hx, hcx⟩ := hs; exact h.symBound σ (Or.inl (List.any_eq_true.mpr ⟨x, hx, hcx⟩))
    · exact h.symBound σ (Or.inr (Or.inl hA))
    · exact h.symBound σ (Or.inr (Or.inr hP))
  loanBound ℓ hℓ := by
    rcases hℓ with hl | hA | hP | hS
    · simp only [List.any_cons, List.any_nil, Bool.or_false, SymVal.containsLoan, List.any_eq_true,
        List.mem_attach, true_and, Subtype.exists] at hl
      obtain ⟨x, hx, hcx⟩ := hl; exact h.loanBound ℓ (Or.inl (List.any_eq_true.mpr ⟨x, hx, hcx⟩))
    · exact h.loanBound ℓ (Or.inr (Or.inl hA))
    · exact h.loanBound ℓ (Or.inr (Or.inr (Or.inl hP)))
    · exact h.loanBound ℓ (Or.inr (Or.inr (Or.inr hS)))
  staticNodup := h.staticNodup

private theorem nest2G_hasBorrows_false_imp_noRefInRef (t : SymTy) (h : t.hasBorrows = false) :
    t.noRefInRef = true := by
  cases ht : t with
  | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never | traitType _ _ | adt _ _ _ _ _ =>
    simp [SymTy.noRefInRef]
  | ref _ _ _ => subst ht; simp [SymTy.hasBorrows] at h
  | array e _ | slice e | box e | pattern e _ =>
    subst ht
    simpa [SymTy.noRefInRef] using
      nest2G_hasBorrows_false_imp_noRefInRef e (by simpa [SymTy.hasBorrows] using h)
  | tuple elems =>
    subst ht
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [SymTy.noRefInRef, List.all_eq_true, List.mem_attach, true_implies]
    intro ⟨e, he⟩; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    exact nest2G_hasBorrows_false_imp_noRefInRef e (h ⟨e, he⟩)
termination_by sizeOf t

end Nest2Helpers

/-! ## Section 1: Nested-2 Value & 3-Abstraction Lowering (`innerSymOf := id`, `[main_{ρ_out}, pipe_{ρ_in}, main_{ρ_in}]`) -/

section Nested2EntryLowering

/-- Identity inner symbolic identifier map used when lowering polymorphic `.sym σ (.typeVar vid)`
    at Stage-4 `.nested2` type arguments (`innerSymOf := id`). -/
def innerSymOf : SymId → SymId := id

@[simp] theorem innerSymOf_eq (σ : SymId) : innerSymOf σ = σ := rfl

/-- Concrete entry/exit binding for a single Stage-4 `.nested2` leaf
    `&'ρ_out mut (&'ρ_in mut innerTy)` with 3-abstraction DAG triple
    `[main_{ρ_out}, pipe_{ρ_in}, main_{ρ_in}]`. -/
structure Nested2ParamBinding where
  spec        : Nested2Spec
  ℓ_out       : LLBC.Loan
  σ_in        : SymId
  ℓ_ext       : LLBC.Loan
  σ_ext       : SymId
  id_main_out : AbsId := 0
  id_pipe_in  : AbsId := 2
  id_main_in  : AbsId := 1
  deriving DecidableEq, Repr, Inhabited

/-- Inner pointee reference `&'ρ_in mut innerTy` of a `Nested2Spec`. -/
@[reducible] def Nested2Spec.innerRef (spec : Nested2Spec) : SymTy :=
  .ref spec.ρ_in spec.innerTy .Mut

/-- Lookup table mapping `(vid, σ_poly)` to an optional `Nested2ParamBinding`. -/
abbrev Nested2ParamMap := TypeVarId → SymId → Option Nested2ParamBinding

/-- Empty `Nested2ParamMap`. -/
def Nested2ParamMap.empty : Nested2ParamMap := fun _ _ => none

/-- Bind `(vid, σ_poly) ↦ b` in a `Nested2ParamMap`. -/
def Nested2ParamMap.insert (m : Nested2ParamMap) (vid : TypeVarId) (σ_poly : SymId)
    (b : Nested2ParamBinding) : Nested2ParamMap :=
  fun v s => if v == vid && s == σ_poly then some b else m v s

/-- Lower a Stage-4 `.nested2` leaf value via `innerSymOf`:
    `.borrowMut b.ℓ_out (.symB b.σ_in (.ref b.spec.ρ_in b.spec.innerTy .Mut))`. -/
def substGNested2LeafVal (b : Nested2ParamBinding) : SymVal :=
  .borrowMut b.ℓ_out (.symB b.σ_in b.spec.innerRef)

/-- Lower a polymorphic `SymVal` under `(gs, ntc)` with Stage-4 `.nested2` bindings `n2Map`:
    - Any `.sym σ (.typeVar vid)` or `.symB σ (.typeVar vid)` matching `n2Map vid σ = some b`
      lowers to `.borrowMut b.ℓ_out (.symB b.σ_in (.ref b.spec.ρ_in b.spec.innerTy .Mut))`;
    - Otherwise lowers via `substGSymVal` (`SymVal.mkSym σ (gs.substSymTy ntc τ)`). -/
def substGNested2Val (gs : GenSubst) (ntc : Nat) (n2Map : Nested2ParamMap) : SymVal → SymVal
  | .bool b => .bool b
  | .int it n => .int it n
  | .char c => .char c
  | .fnDef fp => .fnDef fp
  | .tuple fs =>
    .tuple (fs.attach.map fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      substGNested2Val gs ntc n2Map f)
  | .variant tyId vid disc fs =>
    .variant tyId vid disc (fs.attach.map fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      substGNested2Val gs ntc n2Map f)
  | .array elemTy es =>
    .array (gs.substSymTy ntc elemTy) (es.attach.map fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he
      substGNested2Val gs ntc n2Map e)
  | .slice elemTy es =>
    .slice (gs.substSymTy ntc elemTy) (es.attach.map fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he
      substGNested2Val gs ntc n2Map e)
  | .box inner => .box (substGNested2Val gs ntc n2Map inner)
  | .boxDerefPtr p ty => .boxDerefPtr p (gs.substSymTy ntc ty)
  | .bot ty => .bot (gs.substSymTy ntc ty)
  | .loanMut ℓ ty => .loanMut ℓ (gs.substSymTy ntc ty)
  | .borrowMut ℓ inner => .borrowMut ℓ (substGNested2Val gs ntc n2Map inner)
  | .loanShr ℓ snap => .loanShr ℓ (substGNested2Val gs ntc n2Map snap)
  | .borrowShr ℓ ty => .borrowShr ℓ (gs.substSymTy ntc ty)
  | .borrowRes ℓ ty => .borrowRes ℓ (gs.substSymTy ntc ty)
  | .borrowFake ty => .borrowFake (gs.substSymTy ntc ty)
  | .sym σ (.typeVar vid) =>
    match n2Map vid σ with
    | some b => substGNested2LeafVal b
    | none => SymVal.mkSym σ (gs.substSymTy ntc (.typeVar vid))
  | .sym σ ty => SymVal.mkSym σ (gs.substSymTy ntc ty)
  | .symB σ (.typeVar vid) =>
    match n2Map vid σ with
    | some b => substGNested2LeafVal b
    | none => SymVal.mkSym σ (gs.substSymTy ntc (.typeVar vid))
  | .symB σ ty => SymVal.mkSym σ (gs.substSymTy ntc ty)
  | .ignored ty => .ignored (gs.substSymTy ntc ty)
termination_by v => sizeOf v

@[simp] theorem substGNested2Val_bool (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap) (b : Bool) :
    substGNested2Val gs ntc m (.bool b) = .bool b := by rw [substGNested2Val]
@[simp] theorem substGNested2Val_int (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap) (it : IntegerTy) (n : Int) :
    substGNested2Val gs ntc m (.int it n) = .int it n := by rw [substGNested2Val]
@[simp] theorem substGNested2Val_char (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap) (c : Char) :
    substGNested2Val gs ntc m (.char c) = .char c := by rw [substGNested2Val]
@[simp] theorem substGNested2Val_fnDef (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap) (fp : TcbFnPtr) :
    substGNested2Val gs ntc m (.fnDef fp) = .fnDef fp := by rw [substGNested2Val]
@[simp] theorem substGNested2Val_tuple (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap) (fs : List SymVal) :
    substGNested2Val gs ntc m (.tuple fs) = .tuple (fs.map (substGNested2Val gs ntc m)) := by
  rw [substGNested2Val]; congr 1; exact nest2G_map_attach_eq fs _
@[simp] theorem substGNested2Val_variant (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap)
    (tyId : TypeDeclId) (vid : VariantId) (disc : Int) (fs : List SymVal) :
    substGNested2Val gs ntc m (.variant tyId vid disc fs) =
      .variant tyId vid disc (fs.map (substGNested2Val gs ntc m)) := by
  rw [substGNested2Val]; congr 1; exact nest2G_map_attach_eq fs _
@[simp] theorem substGNested2Val_array (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap)
    (elemTy : SymTy) (es : List SymVal) :
    substGNested2Val gs ntc m (.array elemTy es) =
      .array (gs.substSymTy ntc elemTy) (es.map (substGNested2Val gs ntc m)) := by
  rw [substGNested2Val]; congr 1; exact nest2G_map_attach_eq es _
@[simp] theorem substGNested2Val_slice (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap)
    (elemTy : SymTy) (es : List SymVal) :
    substGNested2Val gs ntc m (.slice elemTy es) =
      .slice (gs.substSymTy ntc elemTy) (es.map (substGNested2Val gs ntc m)) := by
  rw [substGNested2Val]; congr 1; exact nest2G_map_attach_eq es _
@[simp] theorem substGNested2Val_box (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap) (inner : SymVal) :
    substGNested2Val gs ntc m (.box inner) = .box (substGNested2Val gs ntc m inner) := by rw [substGNested2Val]
@[simp] theorem substGNested2Val_boxDerefPtr (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap)
    (p : SymPlace) (ty : SymTy) :
    substGNested2Val gs ntc m (.boxDerefPtr p ty) = .boxDerefPtr p (gs.substSymTy ntc ty) := by rw [substGNested2Val]
@[simp] theorem substGNested2Val_bot (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap) (ty : SymTy) :
    substGNested2Val gs ntc m (.bot ty) = .bot (gs.substSymTy ntc ty) := by rw [substGNested2Val]
@[simp] theorem substGNested2Val_loanMut (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap)
    (ℓ : LLBC.Loan) (ty : SymTy) :
    substGNested2Val gs ntc m (.loanMut ℓ ty) = .loanMut ℓ (gs.substSymTy ntc ty) := by rw [substGNested2Val]
@[simp] theorem substGNested2Val_borrowMut (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap)
    (ℓ : LLBC.Loan) (inner : SymVal) :
    substGNested2Val gs ntc m (.borrowMut ℓ inner) = .borrowMut ℓ (substGNested2Val gs ntc m inner) := by
  rw [substGNested2Val]
@[simp] theorem substGNested2Val_loanShr (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap)
    (ℓ : LLBC.Loan) (snap : SymVal) :
    substGNested2Val gs ntc m (.loanShr ℓ snap) = .loanShr ℓ (substGNested2Val gs ntc m snap) := by
  rw [substGNested2Val]
@[simp] theorem substGNested2Val_borrowShr (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap)
    (ℓ : LLBC.Loan) (ty : SymTy) :
    substGNested2Val gs ntc m (.borrowShr ℓ ty) = .borrowShr ℓ (gs.substSymTy ntc ty) := by rw [substGNested2Val]
@[simp] theorem substGNested2Val_borrowRes (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap)
    (ℓ : LLBC.Loan) (ty : SymTy) :
    substGNested2Val gs ntc m (.borrowRes ℓ ty) = .borrowRes ℓ (gs.substSymTy ntc ty) := by rw [substGNested2Val]
@[simp] theorem substGNested2Val_borrowFake (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap) (ty : SymTy) :
    substGNested2Val gs ntc m (.borrowFake ty) = .borrowFake (gs.substSymTy ntc ty) := by rw [substGNested2Val]
@[simp] theorem substGNested2Val_ignored (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap) (ty : SymTy) :
    substGNested2Val gs ntc m (.ignored ty) = .ignored (gs.substSymTy ntc ty) := by rw [substGNested2Val]

@[simp] theorem substGNested2Val_sym_typeVar (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap)
    (σ : SymId) (vid : TypeVarId) :
    substGNested2Val gs ntc m (.sym σ (.typeVar vid)) =
      match m vid σ with
      | some b => substGNested2LeafVal b
      | none => SymVal.mkSym σ (gs.substSymTy ntc (.typeVar vid)) := by
  rw [substGNested2Val]

theorem substGNested2Val_eq_substGSymVal_empty (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    substGNested2Val gs ntc Nested2ParamMap.empty v = substGSymVal gs ntc v := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
    simp
  | box _ ih => simp [ih]
  | borrowMut _ _ ih => simp [ih]
  | loanShr _ _ ih => simp [ih]
  | sym σ ty =>
    cases ty <;> simp [substGNested2Val, Nested2ParamMap.empty]
  | symB σ ty =>
    cases ty <;> simp [substGNested2Val, Nested2ParamMap.empty]
  | tuple fs ih =>
    simp only [substGNested2Val_tuple, substGSymVal_tuple]; exact congrArg SymVal.tuple (List.map_congr_left ih)
  | variant tyId vid disc fs ih =>
    simp only [substGNested2Val_variant, substGSymVal_variant]
    exact congrArg (SymVal.variant tyId vid disc) (List.map_congr_left ih)
  | array elemTy es ih =>
    simp only [substGNested2Val_array, substGSymVal_array]
    exact congrArg (SymVal.array _) (List.map_congr_left ih)
  | slice elemTy es ih =>
    simp only [substGNested2Val_slice, substGSymVal_slice]
    exact congrArg (SymVal.slice _) (List.map_congr_left ih)

/-- Construct the 3-abstraction DAG triple `[main_{ρ_out}, pipe_{ρ_in}, main_{ρ_in}]`
    matching `DagAndSig.buildDagAbsList` (`mkInitSymResult?`) for `b : Nested2ParamBinding`. -/
def mkNested2TripleAbs (b : Nested2ParamBinding)
    (outlParentsOfMainOut : List AbsId := []) (outlParentsOfMainIn : List AbsId := [])
    (extraPipeParents : List AbsId := []) (canEnd : Bool := false) : List RegionAbs :=
  let innerRef := b.spec.innerRef
  let A_main_out : RegionAbs :=
    { id := b.id_main_out
      regions := [b.spec.ρ_out]
      parents := outlParentsOfMainOut
      entries := [.borrowMut b.ℓ_ext (.ignored innerRef), .loanMut b.ℓ_out innerRef]
      canEnd := canEnd }
  let A_pipe_in : RegionAbs :=
    { id := b.id_pipe_in
      regions := [b.spec.ρ_in]
      parents := b.id_main_out :: extraPipeParents
      entries := [.symProj b.σ_ext innerRef [b.spec.ρ_in] true]
      canEnd := canEnd }
  let A_main_in : RegionAbs :=
    { id := b.id_main_in
      regions := [b.spec.ρ_in]
      parents := b.id_pipe_in :: outlParentsOfMainIn
      entries := [.projBorrows b.σ_ext innerRef [b.spec.ρ_in], .projLoans b.σ_in innerRef [b.spec.ρ_in]]
      canEnd := canEnd }
  [A_main_out, A_pipe_in, A_main_in]

/-! ### `Nested2Spec` & `Mode2TyArgShape` Shape Invariants and `InitSymDag` Agreement -/

theorem Nested2Spec.WF.innerRef_hasBorrows {s : Nested2Spec} (_hwf : s.WF) :
    s.innerRef.hasBorrows = true := by
  simp [Nested2Spec.innerRef, SymTy.hasBorrows]

theorem Nested2Spec.WF.innerRef_flatMut {s : Nested2Spec} (hwf : s.WF) :
    s.innerRef.flatMut = true := by
  simp [Nested2Spec.innerRef, SymTy.flatMut, hwf.2.2.2.2.2.2]

theorem Nested2Spec.WF.innerRef_nestedMutShapeOk {s : Nested2Spec} (hwf : s.WF) :
    s.innerRef.nestedMutShapeOk = true :=
  SymTy.flatMut_imp_nestedMutShapeOk _ hwf.innerRef_flatMut

theorem Nested2Spec.WF.innerRef_containsRegion_out_false {s : Nested2Spec} (hwf : s.WF) :
    s.innerRef.containsRegion s.ρ_out = false := by
  cases hc : s.innerRef.containsRegion s.ρ_out with
  | false => rfl
  | true =>
    have hm := (SymTy.containsRegion_iff_mem_allRegions _ _).mp hc
    have hno := (SymTy.hasNoRegions_iff_allRegions_nil _).mp hwf.2.2.2.2.2.1
    simp [Nested2Spec.innerRef, SymTy.allRegions, hno, hwf.2.2.1] at hm

theorem Nested2Spec.WF.innerRef_dagNoSelfNestedMut {s : Nested2Spec} (hwf : s.WF) :
    s.innerRef.dagNoSelfNestedMut = true := by
  have hno : s.innerTy.containsRegion s.ρ_in = false :=
    SymTy.hasNoRegions_imp_containsRegion_false hwf.2.2.2.2.2.1
  have hd : s.innerTy.dagNoSelfNestedMut = true :=
    SymTy.hasBorrows_false_imp_dagNoSelfNestedMut _ hwf.2.2.2.2.2.2
  simp [Nested2Spec.innerRef, SymTy.dagNoSelfNestedMut, hno, hd]

theorem Nested2Spec.WF.innerRef_noRefInRef {s : Nested2Spec} (hwf : s.WF) :
    s.innerRef.noRefInRef = true := by
  simp [Nested2Spec.innerRef, SymTy.noRefInRef,
    nest2G_hasBorrows_false_imp_noRefInRef _ hwf.2.2.2.2.2.2]

theorem Nested2Spec.WF.noRefInRef {s : Nested2Spec} (hwf : s.WF) :
    s.toSymTy.noRefInRef = true := by
  simpa [Nested2Spec.toSymTy, SymTy.noRefInRef] using hwf.innerRef_noRefInRef

theorem Nested2Spec.WF.nestedMutShapeOk {s : Nested2Spec} (hwf : s.WF) :
    s.toSymTy.nestedMutShapeOk = true := by
  simpa [Nested2Spec.toSymTy, SymTy.nestedMutShapeOk] using hwf.innerRef_nestedMutShapeOk

theorem Nested2Spec.WF.hasTypeVar_false {s : Nested2Spec} (_hwf : s.WF)
    (htv : s.innerTy.hasTypeVar = false) :
    s.toSymTy.hasTypeVar = false := by
  simpa [Nested2Spec.toSymTy, SymTy.hasTypeVar, SymTy.allTypeVars] using htv

theorem Mode2TyArgShape.Valid.no_erased_allRegions {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hv : ValidTyArgNested2 krate opaqueAdts τ) : .erased ∉ τ.allRegions := by
  induction hv with
  | flat hf => exact hf.no_erased_allRegions
  | nested2 hwf => exact hwf.no_erased_allRegions
  | tupleOf _ ih =>
    simp only [SymTy.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    rintro ⟨e, he, hm⟩; exact ih e he hm

theorem Mode2TyArgShape.Valid.nestedMutShapeOk {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hv : ValidTyArgNested2 krate opaqueAdts τ) : τ.nestedMutShapeOk = true := by
  induction hv with
  | flat hf => exact hf.nestedMutShapeOk
  | nested2 hwf => exact hwf.nestedMutShapeOk
  | tupleOf _ ih =>
    simp only [SymTy.nestedMutShapeOk, nest2G_all_attach_eq, List.all_eq_true]
    exact fun e he => ih e he

private theorem nest2G_hasBorrows_false_imp_hasTopRef_false (t : SymTy) (htb : t.hasBorrows = false) :
    t.hasTopRef = false := by
  cases ht : t with
  | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never
  | traitType _ _ | adt _ _ _ _ _ | array _ _ | slice _ =>
    simp [SymTy.hasTopRef]
  | ref _ _ _ => subst ht; simp [SymTy.hasBorrows] at htb
  | box e | pattern e _ =>
    subst ht
    simpa [SymTy.hasTopRef] using
      nest2G_hasBorrows_false_imp_hasTopRef_false e (by simpa [SymTy.hasBorrows] using htb)
  | tuple es =>
    subst ht; simp only [SymTy.hasBorrows, nest2G_any_attach_eq, List.any_eq_false, Bool.not_eq_true] at htb
    simp only [SymTy.hasTopRef, nest2G_any_attach_eq, List.any_eq_false, Bool.not_eq_true]
    intro e he; have := SymTy.mem_tuple_sizeOf_lt he
    exact nest2G_hasBorrows_false_imp_hasTopRef_false e (htb e he)
termination_by sizeOf t

private theorem nest2G_validTyArgFlat_noRefInRef {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hf : ValidTyArgFlat krate opaqueAdts τ) : τ.noRefInRef = true := by
  induction hf with
  | plain _ hnb => exact nest2G_hasBorrows_false_imp_noRefInRef _ hnb
  | mutRef _ _ hnb => simpa [SymTy.noRefInRef] using nest2G_hasBorrows_false_imp_noRefInRef _ hnb
  | shrRef _ _ hnb =>
    simp [SymTy.noRefInRef, nest2G_hasBorrows_false_imp_hasTopRef_false _ hnb,
      nest2G_hasBorrows_false_imp_noRefInRef _ hnb]
  | box _ ih => simpa [SymTy.noRefInRef] using ih
  | tuple _ ih => simp only [SymTy.noRefInRef, nest2G_all_attach_eq, List.all_eq_true]; exact ih
  | adt _ _ _ _ _ _ _ _ => simp [SymTy.noRefInRef]

theorem Mode2TyArgShape.Valid.noRefInRef {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hv : ValidTyArgNested2 krate opaqueAdts τ) : τ.noRefInRef = true := by
  induction hv with
  | flat hf => exact nest2G_validTyArgFlat_noRefInRef hf
  | nested2 hwf => exact hwf.noRefInRef
  | tupleOf _ ih =>
    simp only [SymTy.noRefInRef, nest2G_all_attach_eq, List.all_eq_true]
    exact fun e he => ih e he

/-- Structural well-formedness on `Mode2TyArgShape` (computable `wf` + `WF`). -/
def Mode2TyArgShape.WF (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (callerOutlives : List (RegionVar × RegionVar) := []) : Mode2TyArgShape → Prop
  | .flat τ => ValidTyArgFlat krate opaqueAdts τ
  | .nested2 spec => spec.WF ∧ spec.ValidOutlives callerOutlives
  | .tupleOf elems => ∀ e ∈ elems, Mode2TyArgShape.WF krate opaqueAdts callerOutlives e

def Mode2TyArgShape.wf (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (callerOutlives : List (RegionVar × RegionVar) := []) (fuel : Nat := 32) :
    Mode2TyArgShape → Bool
  | .flat τ => checkValidTyArgFlat krate opaqueAdts fuel τ
  | .nested2 spec => spec.wf && spec.checkOutlives callerOutlives
  | .tupleOf elems =>
    elems.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (Mode2TyArgShape.tupleOf elems) := by
        have := list_mem_sizeOf_lt he; simp_wf; omega
      e.wf krate opaqueAdts callerOutlives fuel
termination_by sh => sizeOf sh

theorem Mode2TyArgShape.wf_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {callerOutlives : List (RegionVar × RegionVar)} {fuel : Nat} {sh : Mode2TyArgShape}
    (h : sh.wf krate opaqueAdts callerOutlives fuel = true) :
    sh.WF krate opaqueAdts callerOutlives := by
  cases hsh : sh with
  | flat τ =>
    subst hsh; simp only [Mode2TyArgShape.wf, Mode2TyArgShape.WF] at h ⊢
    exact checkValidTyArgFlat_sound h
  | nested2 spec =>
    subst hsh; simp only [Mode2TyArgShape.wf, Mode2TyArgShape.WF, Bool.and_eq_true] at h ⊢
    exact ⟨(Nested2Spec.wf_iff _).mp h.1, Nested2Spec.checkOutlives_sound h.2⟩
  | tupleOf elems =>
    subst hsh; simp only [Mode2TyArgShape.wf, Mode2TyArgShape.WF, nest2G_all_attach_eq, List.all_eq_true] at h ⊢
    intro e he
    have : sizeOf e < sizeOf (Mode2TyArgShape.tupleOf elems) := by
      have := list_mem_sizeOf_lt he; simp_wf; omega
    exact Mode2TyArgShape.wf_sound (h e he)
termination_by sizeOf sh

theorem Mode2TyArgShape.WF.toValidTyArgNested2WithOutlives {krate : Crate}
    {opaqueAdts : List TypeDeclId} {callerOutlives : List (RegionVar × RegionVar)}
    {sh : Mode2TyArgShape} (h : sh.WF krate opaqueAdts callerOutlives) :
    ValidTyArgNested2WithOutlives krate opaqueAdts callerOutlives sh.toSymTy := by
  cases sh with
  | flat τ =>
    simp only [Mode2TyArgShape.WF] at h; simp only [Mode2TyArgShape.toSymTy]
    exact .flat h
  | nested2 spec =>
    simp only [Mode2TyArgShape.WF] at h; simp only [Mode2TyArgShape.toSymTy]
    exact .nested2 h.1 h.2
  | tupleOf elems =>
    simp only [Mode2TyArgShape.WF] at h; simp only [Mode2TyArgShape.toSymTy]
    refine .tupleOf fun e he => ?_
    obtain ⟨sh_e, hmem, rfl⟩ := List.mem_map.mp he
    exact Mode2TyArgShape.WF.toValidTyArgNested2WithOutlives (h sh_e hmem)

/-- `Nested2Spec.toSymTy` succeeds in `initExternDagBuild?` and emits the exact
    `main_{ρ_out}` + `(pipe_{ρ_in}, main_{ρ_in})` extern entries of `InitExternDag.refMutNested`. -/
theorem Nested2Spec.initExternDagBuild?_spec {s : Nested2Spec} (hwf : s.WF) (st : InitGenState) :
    let innerRef := s.innerRef
    let A : RegionVar → List AbsProjEntry := fun ρ =>
      (if ρ == s.ρ_out then [.borrowMut st.nextLoan (.ignored innerRef)] else []) ++
      (if ρ != .erased && innerRef.containsRegion ρ then [.projBorrows st.nextSym innerRef [ρ]] else [])
    let P : RegionVar → List AbsProjEntry := fun ρ =>
      if ρ != .erased && innerRef.containsRegion ρ then [.symProj st.nextSym innerRef [ρ] true] else []
    let st' : InitGenState := { nextSym := st.nextSym + 1, nextLoan := st.nextLoan + 1 }
    initExternDagBuild? s.toSymTy st = some (A, P, st') ∧
    InitExternDag SymState.empty s.toSymTy A P ∧
    InitGenRange st st' [] A P [] := by
  have hbeq : (s.ρ_out == .erased) = false := beq_false_of_ne hwf.1
  have hbor := hwf.innerRef_hasBorrows
  have hshape := hwf.innerRef_nestedMutShapeOk
  have hnoSelf := hwf.innerRef_containsRegion_out_false
  have hrec := hwf.innerRef_dagNoSelfNestedMut
  have hnrr := hwf.innerRef_noRefInRef
  refine ⟨?_, .refMutNested hwf.1 hbor hshape hnoSelf hrec (nest2G_empty_loanFresh _) (nest2G_empty_symFresh _) hnrr, ?_⟩
  · rw [initExternDagBuild?.eq_def]
    simp [Nested2Spec.toSymTy, Nested2Spec.innerRef, SymTy.hasBorrows, hbeq, hshape, hnoSelf, hrec, hnrr]
  · exact nest2G_range_symLoan1 (fun _ h _ => by cases h)
      (fun _ _ he _ hcs => by
        rcases List.mem_append.mp he with he1 | he2
        · obtain rfl := nest2G_mem_if_singleton he1; simp [AbsProjEntry.containsSym, SymVal.containsSym] at hcs
        · obtain rfl := nest2G_mem_if_singleton he2; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
      (fun _ _ he _ hcs => by obtain rfl := nest2G_mem_if_singleton he; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
      (fun _ h _ => by cases h)
      (fun _ _ he _ hcl => by
        rcases List.mem_append.mp he with he1 | he2
        · obtain rfl := nest2G_mem_if_singleton he1
          simp only [AbsProjEntry.containsLoan, SymVal.containsLoan, Bool.or_false, beq_iff_eq] at hcl; exact hcl
        · obtain rfl := nest2G_mem_if_singleton he2; simp [AbsProjEntry.containsLoan] at hcl)
      (fun _ _ he _ hcl => by obtain rfl := nest2G_mem_if_singleton he; simp [AbsProjEntry.containsLoan] at hcl)

/-- `Nested2Spec.toSymTy` succeeds in `projOutputDagBuild?` and emits
    `.borrowMut st.nextLoan (.symB st.nextSym s.innerRef)` together with `.loanMut` at `ρ_out`
    and `.projLoans` at `ρ_in` (`ProjOutputDag.refMutNested`). -/
theorem Nested2Spec.projOutputDagBuild?_spec {s : Nested2Spec} (hwf : s.WF) (st : InitGenState) :
    let innerRef := s.innerRef
    let v : SymVal := .borrowMut st.nextLoan (.symB st.nextSym innerRef)
    let A : RegionVar → List AbsProjEntry := fun ρ =>
      (if ρ == s.ρ_out then [.loanMut st.nextLoan innerRef] else []) ++
      (if ρ != .erased && innerRef.containsRegion ρ then [.projLoans st.nextSym innerRef [ρ]] else [])
    let st' : InitGenState := { nextSym := st.nextSym + 1, nextLoan := st.nextLoan + 1 }
    projOutputDagBuild? s.toSymTy st = some (v, A, (fun _ => []), [], st') ∧
    ProjOutputDag SymState.empty s.toSymTy v A (fun _ => []) [] ∧
    InitGenRange st st' [v] A (fun _ => []) [] := by
  have hbeq : (s.ρ_out == .erased) = false := beq_false_of_ne hwf.1
  have hbor := hwf.innerRef_hasBorrows
  have hshape := hwf.innerRef_nestedMutShapeOk
  have hnoSelf := hwf.innerRef_containsRegion_out_false
  have hrec := hwf.innerRef_dagNoSelfNestedMut
  have hnrr := hwf.innerRef_noRefInRef
  refine ⟨?_, .refMutNested hwf.1 hbor hshape hnoSelf hrec (nest2G_empty_loanFresh _) (nest2G_empty_symFresh _) hnrr, ?_⟩
  · rw [projOutputDagBuild?.eq_def]
    simp [Nested2Spec.toSymTy, Nested2Spec.innerRef, SymTy.hasBorrows, hbeq, hshape, hnoSelf, hrec, hnrr]
  · exact nest2G_range_symLoan1
      (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
      (fun _ _ he _ hcs => by
        rcases List.mem_append.mp he with he1 | he2
        · obtain rfl := nest2G_mem_if_singleton he1; simp [AbsProjEntry.containsSym] at hcs
        · obtain rfl := nest2G_mem_if_singleton he2; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
      (fun _ _ hm => by cases hm)
      (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsLoan, Bool.or_false, beq_iff_eq] at hcl; exact hcl)
      (fun _ _ he _ hcl => by
        rcases List.mem_append.mp he with he1 | he2
        · obtain rfl := nest2G_mem_if_singleton he1; simp only [AbsProjEntry.containsLoan, beq_iff_eq] at hcl; exact hcl
        · obtain rfl := nest2G_mem_if_singleton he2; simp [AbsProjEntry.containsLoan] at hcl)
      (fun _ _ hm => by cases hm)

/-- Every `Mode2TyArgShape` (`flat`, `nested2`, `tupleOf`) with `sh.WF` succeeds in
    `initExternDagBuild?` and satisfies `InitExternDag SymState.empty sh.toSymTy A P`. -/
theorem Mode2TyArgShape.initExternDagBuild?_spec {krate : Crate} {opaqueAdts : List TypeDeclId}
    {callerOutlives : List (RegionVar × RegionVar)} {sh : Mode2TyArgShape}
    (hw : sh.WF krate opaqueAdts callerOutlives) (st : InitGenState) :
    ∃ A P st', initExternDagBuild? sh.toSymTy st = some (A, P, st') ∧
      InitExternDag SymState.empty sh.toSymTy A P ∧ InitGenRange st st' [] A P [] := by
  cases hsh : sh with
  | flat τ =>
    subst hsh; simp only [Mode2TyArgShape.WF] at hw; simp only [Mode2TyArgShape.toSymTy]
    exact ValidTyArgFlat.initExternDagBuild?_spec hw st
  | nested2 spec =>
    subst hsh; simp only [Mode2TyArgShape.WF] at hw; simp only [Mode2TyArgShape.toSymTy]
    obtain ⟨hb, hext, hr⟩ := spec.initExternDagBuild?_spec hw.1 st
    exact ⟨_, _, _, hb, hext, hr⟩
  | tupleOf elems =>
    subst hsh; simp only [Mode2TyArgShape.WF] at hw; simp only [Mode2TyArgShape.toSymTy]
    by_cases hbt : (SymTy.tuple (elems.map Mode2TyArgShape.toSymTy)).hasBorrows = true
    · have hlist : ∀ (es : List Mode2TyArgShape),
          (∀ e ∈ es, ∀ s, ∃ A P s', initExternDagBuild? e.toSymTy s = some (A, P, s') ∧
            InitExternDag SymState.empty e.toSymTy A P ∧ InitGenRange s s' [] A P []) →
          ∀ s, ∃ A P s', initExternDagListBuild? (es.map Mode2TyArgShape.toSymTy) s = some (A, P, s') ∧
            InitExternDagList SymState.empty (es.map Mode2TyArgShape.toSymTy) A P ∧ InitGenRange s s' [] A P [] := by
        intro es hes s
        induction es generalizing s with
        | nil =>
          refine ⟨fun _ => [], fun _ => [], s, ?_, .nil, nest2G_range_nil s⟩
          rw [initExternDagListBuild?.eq_def]; rfl
        | cons e es' ih_es =>
          obtain ⟨Ah, Ph, s1, hb1, hext1, hr1⟩ := hes e (.head _) s
          obtain ⟨At, Pt, s2, hb2, hext2, hr2⟩ := ih_es (fun x hx => hes x (.tail _ hx)) s1
          have hdisj := nest2G_range_disj_of_seq hr1 hr2
          refine ⟨fun ρ => Ah ρ ++ At ρ, fun ρ => Ph ρ ++ Pt ρ, s2, ?_,
            .cons hext1 hext2
              (fun ℓ hℓ => let d := hdisj.2 ℓ (by rcases hℓ with h | h <;> simp [h]); ⟨d.2.1, d.2.2.1⟩)
              (fun σ hσ => let d := hdisj.1 σ (by rcases hσ with h | h <;> simp [h]); ⟨d.2.1, d.2.2⟩),
            by simpa using nest2G_range_append hr1 hr2⟩
          rw [List.map_cons, initExternDagListBuild?.eq_def]; simp [hb1, hb2]
      have hsub : ∀ e ∈ elems, ∀ s, ∃ A P s', initExternDagBuild? e.toSymTy s = some (A, P, s') ∧
          InitExternDag SymState.empty e.toSymTy A P ∧ InitGenRange s s' [] A P [] := fun e he s => by
        have : sizeOf e < sizeOf (Mode2TyArgShape.tupleOf elems) := by
          have := list_mem_sizeOf_lt he; simp_wf; omega
        exact Mode2TyArgShape.initExternDagBuild?_spec (hw e he) s
      obtain ⟨A, P, st', hbuild, hextL, hr⟩ := hlist elems hsub st
      refine ⟨A, P, st', ?_, .tuple hextL, hr⟩
      rw [initExternDagBuild?.eq_def]; simp [hbt, hbuild]
    · have hnb : (SymTy.tuple (elems.map Mode2TyArgShape.toSymTy)).hasBorrows = false :=
        Bool.eq_false_iff.mpr hbt
      refine ⟨fun _ => [], fun _ => [], st, ?_, .symbolic hnb, nest2G_range_nil st⟩
      rw [initExternDagBuild?.eq_def]; simp [hnb]
termination_by sizeOf sh

/-- Every `Mode2TyArgShape` (`flat`, `nested2`, `tupleOf`) with `sh.WF` succeeds in
    `projOutputDagBuild?` and satisfies `ProjOutputDag SymState.empty sh.toSymTy v A P S`. -/
theorem Mode2TyArgShape.projOutputDagBuild?_spec {krate : Crate} {opaqueAdts : List TypeDeclId}
    {callerOutlives : List (RegionVar × RegionVar)} {sh : Mode2TyArgShape}
    (hw : sh.WF krate opaqueAdts callerOutlives) (st : InitGenState) :
    ∃ v A P S st', projOutputDagBuild? sh.toSymTy st = some (v, A, P, S, st') ∧
      ProjOutputDag SymState.empty sh.toSymTy v A P S ∧ InitGenRange st st' [v] A P S := by
  cases hsh : sh with
  | flat τ =>
    subst hsh; simp only [Mode2TyArgShape.WF] at hw; simp only [Mode2TyArgShape.toSymTy]
    exact ValidTyArgFlat.projOutputDagBuild?_spec hw st
  | nested2 spec =>
    subst hsh; simp only [Mode2TyArgShape.WF] at hw; simp only [Mode2TyArgShape.toSymTy]
    obtain ⟨hb, hp, hr⟩ := spec.projOutputDagBuild?_spec hw.1 st
    exact ⟨_, _, _, _, _, hb, hp, hr⟩
  | tupleOf elems =>
    subst hsh; simp only [Mode2TyArgShape.WF] at hw; simp only [Mode2TyArgShape.toSymTy]
    by_cases hbt : (SymTy.tuple (elems.map Mode2TyArgShape.toSymTy)).hasBorrows = true
    · have hlist : ∀ (es : List Mode2TyArgShape),
          (∀ e ∈ es, ∀ s, ∃ v A P S s', projOutputDagBuild? e.toSymTy s = some (v, A, P, S, s') ∧
            ProjOutputDag SymState.empty e.toSymTy v A P S ∧ InitGenRange s s' [v] A P S) →
          ∀ s, ∃ vs A P S s', projOutputDagListBuild? (es.map Mode2TyArgShape.toSymTy) s = some (vs, A, P, S, s') ∧
            ProjOutputDagList SymState.empty (es.map Mode2TyArgShape.toSymTy) vs A P S ∧ InitGenRange s s' vs A P S := by
        intro es hes s
        induction es generalizing s with
        | nil =>
          refine ⟨[], fun _ => [], fun _ => [], [], s, ?_, .nil, nest2G_range_nil s⟩
          rw [projOutputDagListBuild?.eq_def]; rfl
        | cons e es' ih_es =>
          obtain ⟨v, Ah, Ph, Sh, s1, hb1, hp1, hr1⟩ := hes e (.head _) s
          obtain ⟨vs, At, Pt, St, s2, hb2, hp2, hr2⟩ := ih_es (fun x hx => hes x (.tail _ hx)) s1
          have hdisj := nest2G_range_disj_of_seq hr1 hr2
          refine ⟨v :: vs, fun ρ => Ah ρ ++ At ρ, fun ρ => Ph ρ ++ Pt ρ, Sh ++ St, s2, ?_,
            .cons hp1 hp2
              ⟨fun σ hσ => hdisj.1 σ (by rcases hσ with h | h | h <;> simp [h]),
               fun ℓ hℓ => let d := hdisj.2 ℓ (by rcases hℓ with h | h | h <;> simp [h]); ⟨d.1, d.2.1, d.2.2.1⟩⟩
              (fun p hp => (hdisj.2 p.1 (Or.inr (Or.inr (Or.inr (List.mem_map_of_mem hp))))).2.2.2),
            by simpa [List.singleton_append] using nest2G_range_append hr1 hr2⟩
          rw [List.map_cons, projOutputDagListBuild?.eq_def]; simp [hb1, hb2]
      have hsub : ∀ e ∈ elems, ∀ s, ∃ v A P S s', projOutputDagBuild? e.toSymTy s = some (v, A, P, S, s') ∧
          ProjOutputDag SymState.empty e.toSymTy v A P S ∧ InitGenRange s s' [v] A P S := fun e he s => by
        have : sizeOf e < sizeOf (Mode2TyArgShape.tupleOf elems) := by
          have := list_mem_sizeOf_lt he; simp_wf; omega
        exact Mode2TyArgShape.projOutputDagBuild?_spec (hw e he) s
      obtain ⟨vs, A, P, S, st', hbuild, hpL, hr⟩ := hlist elems hsub st
      refine ⟨.tuple vs, A, P, S, st', ?_, .tuple hpL, nest2G_range_wrapTuple hr⟩
      rw [projOutputDagBuild?.eq_def]; simp [hbt, hbuild]
    · have hnb : (SymTy.tuple (elems.map Mode2TyArgShape.toSymTy)).hasBorrows = false :=
        Bool.eq_false_iff.mpr hbt
      refine ⟨.sym st.nextSym (.tuple (elems.map Mode2TyArgShape.toSymTy)), fun _ => [], fun _ => [], [],
        { st with nextSym := st.nextSym + 1 }, ?_, .symbolic hnb (nest2G_empty_symFresh _), ?_⟩
      · rw [projOutputDagBuild?.eq_def]; simp [hnb]
      · refine ⟨Nat.le_succ _, Nat.le_refl _, ?_, ?_, .nil⟩
        · rintro σ (hs | ⟨_, _, hm, _⟩ | ⟨_, _, hm, _⟩)
          · simp only [List.any_cons, List.any_nil, Bool.or_false, SymVal.containsSym, beq_iff_eq] at hs
            subst hs; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
          · cases hm
          · cases hm
        · rintro ℓ (hl | ⟨_, _, hm, _⟩ | ⟨_, _, hm, _⟩ | hm)
          · simp [SymVal.containsLoan] at hl
          · cases hm
          · cases hm
          · cases hm
termination_by sizeOf sh

private theorem nest2G_projOutputDag_of_typeVar {Ω : SymState} {vid : TypeVarId} {v : SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (hp : ProjOutputDag Ω (.typeVar vid) v A P S) :
    ∃ σ, v = .sym σ (.typeVar vid) := by
  generalize hτ : SymTy.typeVar vid = τ at hp
  cases hp with
  | symbolic _ _ => exact ⟨_, rfl⟩
  | symProj _ _ _ hhead _ => cases hτ; simp [SymTy.isSymProjHeadDag] at hhead
  | tuple _ | box _ _ | pattern _ _ | sharedStatic _ _ | shared _ _ _ _
  | sharedUnfold _ _ _ _ _ _ | «mut» _ _ _ _ | refMutNested _ _ _ _ _ _ _ _ => cases hτ

private theorem nest2G_projOutputDag_of_nested2 {Ω : SymState} {s : Nested2Spec} {v : SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (_hwf : s.WF) (hp : ProjOutputDag Ω s.toSymTy v A P S) :
    ∃ ℓ_out σ_in, v = .borrowMut ℓ_out (.symB σ_in s.innerRef) := by
  generalize hτ : s.toSymTy = τ at hp
  cases hp with
  | refMutNested _ _ _ _ _ _ _ _ =>
    cases hτ; exact ⟨_, _, rfl⟩
  | «mut» _ hnb _ _ =>
    cases hτ; simp [SymTy.hasBorrows] at hnb
  | symbolic hnb _ =>
    rw [← hτ] at hnb; simp [Nested2Spec.toSymTy, SymTy.hasBorrows] at hnb
  | symProj _ _ _ hhead _ =>
    rw [← hτ] at hhead; simp [Nested2Spec.toSymTy, SymTy.isSymProjHeadDag] at hhead
  | tuple _ | box _ _ | pattern _ _ | sharedStatic _ _ | shared _ _ _ _
  | sharedUnfold _ _ _ _ _ _ =>
    simp [Nested2Spec.toSymTy] at hτ

private theorem nest2G_initExternDag_of_nested2 {Ω : SymState} {s : Nested2Spec}
    {A P : RegionVar → List AbsProjEntry}
    (hwf : s.WF) (hext : InitExternDag Ω s.toSymTy A P) :
    ∃ ℓ_ext σ_ext,
      .borrowMut ℓ_ext (.ignored s.innerRef) ∈ A s.ρ_out ∧
      .projBorrows σ_ext s.innerRef [s.ρ_in] ∈ A s.ρ_in ∧
      .symProj σ_ext s.innerRef [s.ρ_in] true ∈ P s.ρ_in := by
  generalize hτ : s.toSymTy = τ at hext
  cases hext with
  | @refMutNested _ _ ℓ_ext σ_ext _ _ _ _ _ _ _ _ =>
    cases hτ
    have hi : s.ρ_in ≠ .erased := hwf.2.1
    have hcon : s.innerRef.containsRegion s.ρ_in = true := by
      simp [Nested2Spec.innerRef, SymTy.containsRegion, SymTy.allRegions]
    refine ⟨ℓ_ext, σ_ext, by simp, ?_, ?_⟩
    · simp [hi, hcon]
    · simp [hi, hcon]
  | «mut» _ hnb _ =>
    cases hτ; simp [SymTy.hasBorrows] at hnb
  | symbolic hnb =>
    rw [← hτ] at hnb; simp [Nested2Spec.toSymTy, SymTy.hasBorrows] at hnb
  | symProj _ _ _ hhead _ =>
    rw [← hτ] at hhead; simp [Nested2Spec.toSymTy, SymTy.isSymProjHeadDag] at hhead
  | tuple _ | box _ _ | pattern _ _ | sharedStatic _ | shared _ _ _
  | sharedUnfold _ _ _ _ _ _ =>
    simp [Nested2Spec.toSymTy] at hτ

/-- Entry bridge for Stage-4 `ValidTySubstNested2` (`Mode2TyArgShape`: `.plain`, `.flat`, `.nested2`,
    and `.tupleOf`), relating polymorphic `Ω₀_gen` and concrete `initResInst` (`mkInitSymResult?`).
    For every `.nested2` type-parameter input `.typeVar vid ↦ spec.toSymTy`, records the exact
    parameter value `.borrowMut ℓ_out (.symB σ_in spec.innerRef)` and 3-abstraction DAG triple
    `[main_{ρ_out}, pipe_{ρ_in}, main_{ρ_in}]` (`canEnd = false`). -/
structure InitSymNested2Bridge (krate : Crate) (opaqueAdts : List TypeDeclId)
    (generics : GenericParams) (callerOutlives : List (RegionVar × RegionVar))
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (carrierPairs : List (Nat × TypeVarId))
    (info_gen : InferredSigSlots) (paramVals_gen : List SymVal) (Ω₀_gen : SymState)
    (initResInst : InitSymResult) : Prop where
  validSubst    : ValidTySubstNested2 krate opaqueAdts generics callerOutlives gs carrierPairs
  sigInputsEq   : initResInst.info.sig.inputs = info_gen.sig.inputs.map (gs.substSymTy ntc)
  sigOutputEq   : initResInst.info.sig.output = gs.substSymTy ntc info_gen.sig.output
  sigOutlivesEq : initResInst.info.sig.outlives = callerOutlives
  isDagInst     : initResInst.info.isDag = true
  allCanEndFalse : ∀ A ∈ initResInst.state.abs, A.canEnd = false
  retBotMatch   : initResInst.state.getLocal? 0 =
                    (substGSymState gs ntc tyVarsOfReg Ω₀_gen).getLocal? 0
  paramLenEq    : initResInst.paramVals.length = paramVals_gen.length
  nested2Slots  : ∀ (i : Nat) (vid : TypeVarId) (spec : Nested2Spec),
                    info_gen.sig.inputs[i]? = some (.typeVar vid) →
                    vid < generics.numTypes →
                    gs.tySubst vid = spec.toSymTy →
                    spec.WF →
                    ∀ (v_gen v_inst : SymVal),
                      paramVals_gen[i]? = some v_gen →
                      initResInst.paramVals[i]? = some v_inst →
                      ∃ σ_g ℓ_out σ_in ℓ_ext σ_ext A_main_out A_pipe_in A_main_in,
                        v_gen = .sym σ_g (.typeVar vid) ∧
                        v_inst = .borrowMut ℓ_out (.symB σ_in spec.innerRef) ∧
                        A_main_out ∈ initResInst.state.abs ∧
                        A_pipe_in ∈ initResInst.state.abs ∧
                        A_main_in ∈ initResInst.state.abs ∧
                        A_main_out.regions = [spec.ρ_out] ∧ A_main_out.canEnd = false ∧
                        .borrowMut ℓ_ext (.ignored spec.innerRef) ∈ A_main_out.entries ∧
                        A_pipe_in.regions = [spec.ρ_in] ∧ A_pipe_in.canEnd = false ∧
                        A_main_out.id ∈ A_pipe_in.parents ∧
                        .symProj σ_ext spec.innerRef [spec.ρ_in] true ∈ A_pipe_in.entries ∧
                        A_main_in.regions = [spec.ρ_in] ∧ A_main_in.canEnd = false ∧
                        A_pipe_in.id ∈ A_main_in.parents ∧
                        .projBorrows σ_ext spec.innerRef [spec.ρ_in] ∈ A_main_in.entries

/-- Construct `InitSymNested2Bridge` from a polymorphic `InitSymDag` derivation on `fd_gen` and a
    concrete `mkInitSymResult?` on the instantiated `FunDecl` `fd_inst`. -/
theorem mkInitSymNested2Bridge {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd_gen fd_inst : FunDecl} {aliasFuel ntc : Nat}
    {callerOutlives : List (RegionVar × RegionVar)} {gs : GenSubst}
    {tyVarsOfReg : RegionVar → List TypeVarId} {carrierPairs : List (Nat × TypeVarId)}
    {info_gen : InferredSigSlots} {mainPairs_gen pipePairs_gen : List (RegionVar × AbsId)}
    {A_ext_gen P_ext_gen : RegionVar → List AbsProjEntry} {paramVals_gen : List SymVal}
    {Ω₀_gen : SymState} {initResInst : InitSymResult}
    (hval : ValidTySubstNested2 krate opaqueAdts fd_gen.generics callerOutlives gs carrierPairs)
    (hinit_gen : InitSymDag krate fd_gen aliasFuel info_gen mainPairs_gen pipePairs_gen
      A_ext_gen P_ext_gen paramVals_gen Ω₀_gen)
    (hinit_inst : mkInitSymResult? krate fd_inst aliasFuel = some initResInst)
    (hsig_in : initResInst.info.sig.inputs = info_gen.sig.inputs.map (gs.substSymTy ntc))
    (hsig_out : initResInst.info.sig.output = gs.substSymTy ntc info_gen.sig.output)
    (hsig_outl : initResInst.info.sig.outlives = callerOutlives) :
    InitSymNested2Bridge krate opaqueAdts fd_gen.generics callerOutlives gs ntc tyVarsOfReg
      carrierPairs info_gen paramVals_gen Ω₀_gen initResInst := by
  have hdag_inst := mkInitSymResult?_sound hinit_inst
  generalize hΩg : Ω₀_gen = Ω_g at hinit_gen
  generalize hΩi : initResInst.state = Ω_i at hdag_inst
  cases hinit_gen with
  | mk _ _ _ _ _ _ hpar_gen _ _ hextra_gen _ _ =>
    cases hdag_inst with
    | mk hsig_i hdag_i hmk_i hpk_i _ hext_i hpar_i _ _ hextra_i hscope_i _ =>
      have hallCanEnd : ∀ A ∈ initResInst.state.abs, A.canEnd = false := by
        intro A hA
        rw [hΩi] at hA; dsimp only [mkInitSymState] at hA
        rcases buildDagAbsList_mem_cases hA with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      have hretBot : initResInst.state.getLocal? 0 =
          (substGSymState gs ntc tyVarsOfReg Ω₀_gen).getLocal? 0 := by
        rw [hΩi, mkInitSymState_getLocal_zero _ _ _ _ _ _ _ _ (fun p hp => by
            dsimp only [extractExtraBodyLocals?] at hextra_i
            cases hb : fd_inst.body with
            | none => simp [hb] at hextra_i; subst hextra_i; cases hp
            | some body =>
              simp only [hb] at hextra_i; split at hextra_i; · cases hextra_i
              · have hgt : ∀ (ls : List LocalDecl) {ps : List (LocalId × SymTy)},
                    (∀ ld ∈ ls, ld.index > initResInst.info.sig.inputs.length) →
                    extractExtraBodyLocals?.go krate aliasFuel ls = some ps →
                    ∀ q ∈ ps, q.1 ≠ 0 := by
                  intro ls; induction ls with
                  | nil => intro ps _ hg q hq; simp [extractExtraBodyLocals?.go] at hg; subst hg; cases hq
                  | cons ld rs ih =>
                    intro ps hgtl hg q hq
                    dsimp only [extractExtraBodyLocals?.go] at hg
                    cases hty : SymTy.ofLLBCTy? krate aliasFuel ld.ty with
                    | none => simp [hty] at hg
                    | some ty =>
                      simp only [hty] at hg
                      cases hr : extractExtraBodyLocals?.go krate aliasFuel rs with
                      | none => simp [hr] at hg
                      | some rs' =>
                        simp only [hr, Option.some.injEq] at hg; subst hg
                        rcases List.mem_cons.mp hq with rfl | htl
                        · exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hgtl ld (.head _)))
                        · exact ih (fun x hx => hgtl x (.tail _ hx)) hr q htl
                change (match extractExtraBodyLocals?.go krate aliasFuel (body.locals.filter (fun ld => ld.index > initResInst.info.sig.inputs.length)) with
                  | some ps => if (ps.map Prod.fst).Nodup then some ps else none | none => none) = some _ at hextra_i
                cases hgo : extractExtraBodyLocals?.go krate aliasFuel (body.locals.filter (fun ld => ld.index > initResInst.info.sig.inputs.length)) with
                | none => rw [hgo] at hextra_i; cases hextra_i
                | some ps =>
                  rw [hgo] at hextra_i
                  by_cases hnd : (ps.map Prod.fst).Nodup
                  · simp only [hnd, ↓reduceIte, Option.some.injEq] at hextra_i; subst hextra_i
                    exact hgt _ (fun ld hld => by simpa using (List.mem_filter.mp hld).2) hgo p hp
                  · simp [hnd] at hextra_i)]
        rw [getLocal?_substGSymState, hΩg, mkInitSymState_getLocal_zero _ _ _ _ _ _ _ _ (fun p hp => by
          dsimp only [extractExtraBodyLocals?] at hextra_gen
          cases hb : fd_gen.body with
          | none => simp [hb] at hextra_gen; subst hextra_gen; cases hp
          | some body =>
            simp only [hb] at hextra_gen; split at hextra_gen; · cases hextra_gen
            · have hgt : ∀ (ls : List LocalDecl) {ps : List (LocalId × SymTy)},
                  (∀ ld ∈ ls, ld.index > info_gen.sig.inputs.length) →
                  extractExtraBodyLocals?.go krate aliasFuel ls = some ps →
                  ∀ q ∈ ps, q.1 ≠ 0 := by
                intro ls; induction ls with
                | nil => intro ps _ hg q hq; simp [extractExtraBodyLocals?.go] at hg; subst hg; cases hq
                | cons ld rs ih =>
                  intro ps hgtl hg q hq
                  dsimp only [extractExtraBodyLocals?.go] at hg
                  cases hty : SymTy.ofLLBCTy? krate aliasFuel ld.ty with
                  | none => simp [hty] at hg
                  | some ty =>
                    simp only [hty] at hg
                    cases hr : extractExtraBodyLocals?.go krate aliasFuel rs with
                    | none => simp [hr] at hg
                    | some rs' =>
                      simp only [hr, Option.some.injEq] at hg; subst hg
                      rcases List.mem_cons.mp hq with rfl | htl
                      · exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hgtl ld (.head _)))
                      · exact ih (fun x hx => hgtl x (.tail _ hx)) hr q htl
              change (match extractExtraBodyLocals?.go krate aliasFuel (body.locals.filter (fun ld => ld.index > info_gen.sig.inputs.length)) with
                | some ps => if (ps.map Prod.fst).Nodup then some ps else none | none => none) = some _ at hextra_gen
              cases hgo : extractExtraBodyLocals?.go krate aliasFuel (body.locals.filter (fun ld => ld.index > info_gen.sig.inputs.length)) with
              | none => rw [hgo] at hextra_gen; cases hextra_gen
              | some ps =>
                rw [hgo] at hextra_gen
                by_cases hnd : (ps.map Prod.fst).Nodup
                · simp only [hnd, ↓reduceIte, Option.some.injEq] at hextra_gen; subst hextra_gen
                  exact hgt _ (fun ld hld => by simpa using (List.mem_filter.mp hld).2) hgo p hp
                · simp [hnd] at hextra_gen)]
        simp [substGLocalSlot, hsig_out]
      have hlen : initResInst.paramVals.length = paramVals_gen.length := by
        rw [hpar_i.length_eq, hpar_gen.length_eq, hsig_in, List.length_map]
      refine ⟨hval, hsig_in, hsig_out, hsig_outl, hdag_i, hallCanEnd, hΩg ▸ hretBot, hlen, ?_⟩
      intro i vid spec hτ_g hvid hsub hwf v_gen v_inst hv_g hv_i
      have hlt_nt : vid < gs.numTypes := Nat.lt_of_lt_of_le hvid hval.2.1
      have hτ_inst : initResInst.info.sig.inputs[i]? = some spec.toSymTy := by
        rw [hsig_in, List.getElem?_map, hτ_g]
        simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, GenSubst.tyArgs, hlt_nt, hsub]
      obtain ⟨_, _, _, hp_gen, _, _⟩ := ProjOutputDagList.getElem? hpar_gen i hτ_g hv_g
      obtain ⟨_, _, _, hp_inst, _, _⟩ := ProjOutputDagList.getElem? hpar_i i hτ_inst hv_i
      obtain ⟨A_ext_i, P_ext_i, hext_el, hAext_i, hPext_i⟩ := InitExternDagList.getElem? hext_i i hτ_inst
      obtain ⟨σ_g, rfl⟩ := nest2G_projOutputDag_of_typeVar hp_gen
      obtain ⟨ℓ_out, σ_in, rfl⟩ := nest2G_projOutputDag_of_nested2 hwf hp_inst
      obtain ⟨ℓ_ext, σ_ext, houter_ext, hinner_bor, hinner_sym⟩ := nest2G_initExternDag_of_nested2 hwf hext_el
      have hord_eq : initResInst.info.outlivesDagOrder = outlivesDagOrder initResInst.info.sig := by
        simp only [inferSigSlots?, Option.map_eq_some_iff] at hsig_i
        rcases hsig_i with ⟨sig', _, hinf_eq⟩; rw [← hinf_eq]; rfl
      have hdag_sig : isDagSig initResInst.info.sig = true := by
        simp only [inferSigSlots?, Option.map_eq_some_iff] at hsig_i
        rcases hsig_i with ⟨sig', _, hinf_eq⟩
        have hsig_eq : initResInst.info.sig = sig' := by rw [← hinf_eq]; rfl
        rw [hsig_eq]; rw [← hinf_eq] at hdag_i; exact hdag_i
      have hcomplete : ∀ ρ ∈ initResInst.info.sig.activeRegions, ρ ∈ initResInst.info.outlivesDagOrder :=
        fun ρ hρ => by rw [hord_eq]; exact outlivesDagOrder_complete_of_isDag hdag_sig ρ hρ
      have hτ_mem : spec.toSymTy ∈ initResInst.info.sig.inputs := List.mem_of_getElem? hτ_inst
      have hsig_sc : ∀ τ ∈ initResInst.info.sig.inputs, ∀ ρ ∈ τ.allRegions, ρ ≠ .erased →
          ρ ∈ initResInst.info.sig.activeRegions := by
        intro τ hτ ρ hρ hne
        simp only [SymFunSig.dagWellScopedFor, Bool.and_eq_true, List.all_eq_true] at hscope_i
        have hreg := SymTy.dagWellScoped_allRegions τ (hscope_i.1.1.2 τ hτ) ρ hρ
        cases ρ with
        | erased => exact absurd rfl hne
        | free rid => simp only [Bool.and_eq_true] at hreg; exact List.contains_iff_mem.mp hreg.2
        | bound _ _ | body _ => simp at hreg
      have hρ_out_act : spec.ρ_out ∈ initResInst.info.sig.activeRegions :=
        hsig_sc spec.toSymTy hτ_mem spec.ρ_out (by simp [Nested2Spec.toSymTy, SymTy.allRegions]) hwf.1
      have hρ_in_act : spec.ρ_in ∈ initResInst.info.sig.activeRegions :=
        hsig_sc spec.toSymTy hτ_mem spec.ρ_in (by simp [Nested2Spec.toSymTy, SymTy.allRegions]) hwf.2.1
      have hcol : spec.ρ_out ∈ spec.toSymTy.collectNestedOuterRegions spec.ρ_in := by
        rw [Nested2Spec.toSymTy, SymTy.collectNestedOuterRegions.eq_def]
        have hcon : spec.innerRef.containsRegion spec.ρ_in = true := by
          simp [Nested2Spec.innerRef, SymTy.containsRegion, SymTy.allRegions]
        simp [hwf.1, hwf.2.2.1, hwf.innerRef_hasBorrows, hwf.innerRef_nestedMutShapeOk, hcon]
      have houter : spec.ρ_out ∈ initResInst.info.sig.outerRegionsOfInner spec.ρ_in := by
        simp only [SymFunSig.outerRegionsOfInner, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
        exact Or.inl ⟨spec.toSymTy, hτ_mem, hcol⟩
      have hni_in : spec.ρ_in ∈ initResInst.info.sig.nestedInnerRegions := by
        have hnem : (initResInst.info.sig.outerRegionsOfInner spec.ρ_in).isEmpty = false := by
          cases ho : initResInst.info.sig.outerRegionsOfInner spec.ρ_in with
          | nil => rw [ho] at houter; cases houter
          | cons _ _ => rfl
        simp only [SymFunSig.nestedInnerRegions, List.mem_filter, SymFunSig.isNestedInnerRegion,
          Bool.and_eq_true, bne_iff_ne]
        exact ⟨hρ_in_act, hwf.2.1, by simp [hnem]⟩
      have hord_out := hcomplete spec.ρ_out hρ_out_act
      have hord_in := hcomplete spec.ρ_in hρ_in_act
      have hmain_key_out : ∃ id_m, lookupDagAbsId? initResInst.mainAbsIds spec.ρ_out = some id_m := by
        have hm : spec.ρ_out ∈ initResInst.mainAbsIds.map Prod.fst := by rw [hmk_i]; exact hord_out
        obtain ⟨⟨r, id_m⟩, hmem, heq⟩ := List.mem_map.mp hm; dsimp only at heq; subst heq
        have hnd_m : (initResInst.mainAbsIds.map Prod.fst).Nodup := by
          rw [hmk_i, hord_eq]; exact _root_.Aeneas.Sym.outlivesDagOrder_nodup _
        exact ⟨id_m, lookupDagAbsId?_mem hnd_m hmem⟩
      rw [hΩi]; dsimp only [mkInitSymState]
      refine ⟨σ_g, ℓ_out, σ_in, ℓ_ext, σ_ext, _, _, _, rfl, rfl,
        buildDagAbsList_mem_main hord_out,
        buildDagAbsList_mem_pipe hord_in hni_in,
        buildDagAbsList_mem_main hord_in,
        rfl, rfl, List.mem_append_left _ (hAext_i spec.ρ_out _ houter_ext),
        rfl, rfl, ?_, List.mem_append_left _ (hPext_i spec.ρ_in _ hinner_sym),
        rfl, rfl, ?_, List.mem_append_left _ (hAext_i spec.ρ_in _ hinner_bor)⟩
      · obtain ⟨id_m, hid_m⟩ := hmain_key_out
        have hgetd : (lookupDagAbsId? initResInst.mainAbsIds spec.ρ_out).getD 0 = id_m := by simp [hid_m]
        rw [hgetd]
        exact List.mem_filterMap.mpr ⟨spec.ρ_out, List.mem_filter.mpr ⟨houter, List.contains_iff_mem.mpr hρ_out_act⟩, hid_m⟩
      · simp [hni_in]

end Nested2EntryLowering

/-! ## Section 2: Nested-2 Move/Copy/Tuple Body Preservation & `FinalSymDag` Exit Lowering -/

section Nested2BodyAndExit

/-! ### Structural Preservation & Body Move/Tuple Commutation -/

theorem substGNested2Val_isOwnedReturned_of_valid (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap)
    {v : SymVal} (h : v.isOwnedReturned = true) :
    (substGNested2Val gs ntc m v).isOwnedReturned = true := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ => simp [SymVal.isOwnedReturned]
  | sym σ ty =>
    cases ty with
    | typeVar vid =>
      rw [substGNested2Val_sym_typeVar]
      cases m vid σ with
      | some b => simp [substGNested2LeafVal, SymVal.isOwnedReturned]
      | none => dsimp only [SymVal.mkSym]; split <;> simp [SymVal.isOwnedReturned]
    | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
    | rawPtr _ _ | pattern _ _ | fnDef _ _ | fnPtr _ _ | traitType _ _ | never =>
      rw [substGNested2Val.eq_def]; dsimp only [SymVal.mkSym]; split <;> simp [SymVal.isOwnedReturned]
  | symB σ ty =>
    cases ty with
    | typeVar vid =>
      rw [substGNested2Val.eq_def]
      cases hm : m vid σ with
      | some b => simp [hm, substGNested2LeafVal, SymVal.isOwnedReturned]
      | none => simp only [hm, SymVal.mkSym]; split <;> simp [SymVal.isOwnedReturned]
    | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
    | rawPtr _ _ | pattern _ _ | fnDef _ _ | fnPtr _ _ | traitType _ _ | never =>
      rw [substGNested2Val.eq_def]; dsimp only [SymVal.mkSym]; split <;> simp [SymVal.isOwnedReturned]
  | box _ ih =>
    simpa [SymVal.isOwnedReturned] using ih (by simpa [SymVal.isOwnedReturned] using h)
  | borrowMut _ _ ih =>
    simpa [SymVal.isOwnedReturned] using ih (by simpa [SymVal.isOwnedReturned] using h)
  | borrowShr _ _ => simp [SymVal.isOwnedReturned]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.isOwnedReturned, nest2G_all_attach_eq, List.all_eq_true] at h
    first
    | (rw [substGNested2Val_tuple]; simpa [SymVal.isOwnedReturned, nest2G_all_attach_eq] using fun f hf => ih f hf (h f hf))
    | (rw [substGNested2Val_variant]; simpa [SymVal.isOwnedReturned, nest2G_all_attach_eq] using fun f hf => ih f hf (h f hf))
    | (rw [substGNested2Val_array]; simpa [SymVal.isOwnedReturned, nest2G_all_attach_eq] using fun f hf => ih f hf (h f hf))
    | (rw [substGNested2Val_slice]; simpa [SymVal.isOwnedReturned, nest2G_all_attach_eq] using fun f hf => ih f hf (h f hf))
  | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
    simp [SymVal.isOwnedReturned] at h

/-- Lightweight operational body-step descriptor for move, copy, tuple-pack, and tuple-projection
    steps that commute with `substGNested2Val` without touching region abstractions `Ω.abs`. -/
inductive Nested2BodyStep where
  | moveLocal      (dst src : LocalId) (srcTy : SymTy)
  | copyLocal      (dst src : LocalId)
  | packTuple      (dst : LocalId) (srcs : List (LocalId × SymTy))
  | projTupleField (dst src : LocalId) (idx : Nat) (srcTy : SymTy)
  deriving DecidableEq, Repr, Inhabited

private def nest2GCollectLocals : SymState → List (LocalId × SymTy) → Option (List SymVal × SymState)
  | st, [] => some ([], st)
  | st, (loc, ty) :: rest =>
    match st.getLocal? loc with
    | some (.live v) =>
      let st₁ := st.setLocal loc (.live (.bot ty))
      (nest2GCollectLocals st₁ rest).map fun (vs, st₂) => (v :: vs, st₂)
    | _ => none

/-- Execute a single `Nested2BodyStep` on `Ω` (leaving `Ω.abs`, `Ω.anons`, and `Ω.staticLoans` invariant). -/
def applyNested2BodyStep? (Ω : SymState) : Nested2BodyStep → Option SymState
  | .moveLocal dst src srcTy =>
    match Ω.getLocal? src with
    | some (.live v) => some ((Ω.setLocal dst (.live v)).setLocal src (.live (.bot srcTy)))
    | _ => none
  | .copyLocal dst src =>
    match Ω.getLocal? src with
    | some (.live v) => some (Ω.setLocal dst (.live v))
    | _ => none
  | .packTuple dst srcs =>
    (nest2GCollectLocals Ω srcs).map fun (vs, Ω₁) => Ω₁.setLocal dst (.live (.tuple vs))
  | .projTupleField dst src idx srcTy =>
    match Ω.getLocal? src with
    | some (.live (.tuple vs)) =>
      match vs[idx]? with
      | some v => some ((Ω.setLocal dst (.live v)).setLocal src (.live (.bot srcTy)))
      | none => none
    | _ => none

/-- Execute a sequence of `Nested2BodyStep`s on `Ω`. -/
def runNested2BodyTrace? (Ω : SymState) : List Nested2BodyStep → Option SymState
  | [] => some Ω
  | s :: rest => (applyNested2BodyStep? Ω s).bind (runNested2BodyTrace? · rest)

theorem applyNested2BodyStep?_abs_eq {Ω Ω' : SymState} {step : Nested2BodyStep}
    (h : applyNested2BodyStep? Ω step = some Ω') : Ω'.abs = Ω.abs := by
  cases step with
  | moveLocal dst src srcTy =>
    dsimp only [applyNested2BodyStep?] at h
    cases hl : Ω.getLocal? src with
    | none => simp [hl] at h
    | some sl => cases sl with
      | dead _ => simp [hl] at h
      | live v => simp only [hl, Option.some.injEq] at h; subst h; rfl
  | copyLocal dst src =>
    dsimp only [applyNested2BodyStep?] at h
    cases hl : Ω.getLocal? src with
    | none => simp [hl] at h
    | some sl => cases sl with
      | dead _ => simp [hl] at h
      | live v => simp only [hl, Option.some.injEq] at h; subst h; rfl
  | packTuple dst srcs =>
    dsimp only [applyNested2BodyStep?] at h
    have hcol : ∀ (xs : List (LocalId × SymTy)) (st st' : SymState) (vs : List SymVal),
        nest2GCollectLocals st xs = some (vs, st') → st'.abs = st.abs := by
      intro xs; induction xs with
      | nil =>
        intro st st' vs hc; simp only [nest2GCollectLocals, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨_, rfl⟩; rfl
      | cons p rest ih =>
        intro st st' vs hc
        dsimp only [nest2GCollectLocals] at hc
        cases hl : st.getLocal? p.1 with
        | none => simp [hl] at hc
        | some sl => cases sl with
          | dead _ => simp [hl] at hc
          | live v =>
            simp only [hl, Option.map_eq_some_iff, Prod.exists] at hc
            rcases hc with ⟨vs', st_end, hc', hEq⟩; cases hEq
            exact ih (st.setLocal p.1 (.live (.bot p.2))) st' vs' hc'
    simp only [Option.map_eq_some_iff, Prod.exists] at h
    rcases h with ⟨vs, Ω₁, hc, rfl⟩
    exact hcol srcs Ω Ω₁ vs hc
  | projTupleField dst src idx srcTy =>
    dsimp only [applyNested2BodyStep?] at h
    cases hl : Ω.getLocal? src with
    | none => simp [hl] at h
    | some sl => cases sl with
      | dead _ => simp [hl] at h
      | live v => cases v with
        | tuple vs =>
          simp only [hl] at h
          cases hg : vs[idx]? with
          | none => simp [hg] at h
          | some w => simp only [hg, Option.some.injEq] at h; subst h; rfl
        | _ => simp [hl] at h

theorem runNested2BodyTrace?_abs_eq {Ω Ω' : SymState} {steps : List Nested2BodyStep}
    (h : runNested2BodyTrace? Ω steps = some Ω') : Ω'.abs = Ω.abs := by
  induction steps generalizing Ω with
  | nil => simp only [runNested2BodyTrace?, Option.some.injEq] at h; subst h; rfl
  | cons s rest ih =>
    simp only [runNested2BodyTrace?, Option.bind_eq_some_iff] at h
    rcases h with ⟨Ω₁, hs, hrest⟩
    exact (ih hrest).trans (applyNested2BodyStep?_abs_eq hs)

/-- Instantiate a `Nested2BodyStep` under `(gs, ntc)`. -/
def substGNested2BodyStep (gs : GenSubst) (ntc : Nat) : Nested2BodyStep → Nested2BodyStep
  | .moveLocal dst src srcTy => .moveLocal dst src (gs.substSymTy ntc srcTy)
  | .copyLocal dst src => .copyLocal dst src
  | .packTuple dst srcs => .packTuple dst (srcs.map fun (l, ty) => (l, gs.substSymTy ntc ty))
  | .projTupleField dst src idx srcTy => .projTupleField dst src idx (gs.substSymTy ntc srcTy)

/-- Instantiate a `SymState`'s locals/anons/staticLoans via `substGNested2Val` while preserving `abs`. -/
def substGNested2LocalsState (gs : GenSubst) (ntc : Nat) (n2Map : Nested2ParamMap)
    (Ω : SymState) (abs' : List RegionAbs) : SymState :=
  { locals := Ω.locals.map fun _ => fun
      | .dead ty => .dead (gs.substSymTy ntc ty)
      | .live v => .live (substGNested2Val gs ntc n2Map v)
    anons := Ω.anons.map fun _ v => substGNested2Val gs ntc n2Map v
    staticLoans := Ω.staticLoans.map fun _ ty => gs.substSymTy ntc ty
    abs := abs' }

private theorem getLocal?_substGNested2LocalsState (gs : GenSubst) (ntc : Nat) (n2Map : Nested2ParamMap)
    (Ω : SymState) (abs' : List RegionAbs) (x : LocalId) :
    (substGNested2LocalsState gs ntc n2Map Ω abs').getLocal? x =
      (Ω.getLocal? x).map (fun | .dead ty => .dead (gs.substSymTy ntc ty)
                                | .live v => .live (substGNested2Val gs ntc n2Map v)) := by
  simp [substGNested2LocalsState, SymState.getLocal?]

private theorem setLocal_substGNested2LocalsState (gs : GenSubst) (ntc : Nat) (n2Map : Nested2ParamMap)
    (Ω : SymState) (abs' : List RegionAbs) (x : LocalId) (s : LocalSlot) :
    (substGNested2LocalsState gs ntc n2Map Ω abs').setLocal x
        (match s with | .dead ty => .dead (gs.substSymTy ntc ty)
                      | .live v => .live (substGNested2Val gs ntc n2Map v)) =
      substGNested2LocalsState gs ntc n2Map (Ω.setLocal x s) abs' := by
  refine SymState.ext ?_ rfl rfl rfl
  apply Std.ExtTreeMap.ext_getElem?; intro k
  change ((substGNested2LocalsState gs ntc n2Map Ω abs').setLocal x _).getLocal? k =
    (substGNested2LocalsState gs ntc n2Map (Ω.setLocal x s) abs').getLocal? k
  by_cases hkx : x = k
  · subst hkx; simp [SymState.getLocal?_setLocal_self, getLocal?_substGNested2LocalsState]
  · simp [SymState.getLocal?_setLocal_ne _ _ hkx, getLocal?_substGNested2LocalsState]

theorem applyNested2BodyStep?_comm_substGNested2 (gs : GenSubst) (ntc : Nat) (m : Nested2ParamMap)
    (abs' : List RegionAbs) {Ω Ω' : SymState} {step : Nested2BodyStep}
    (h : applyNested2BodyStep? Ω step = some Ω') :
    applyNested2BodyStep? (substGNested2LocalsState gs ntc m Ω abs') (substGNested2BodyStep gs ntc step) =
      some (substGNested2LocalsState gs ntc m Ω' abs') := by
  cases step with
  | moveLocal dst src srcTy =>
    dsimp only [applyNested2BodyStep?] at h
    cases hl : Ω.getLocal? src with
    | none => simp [hl] at h
    | some sl => cases sl with
      | dead _ => simp [hl] at h
      | live v =>
        simp only [hl, Option.some.injEq] at h; subst h
        simp only [substGNested2BodyStep, applyNested2BodyStep?, getLocal?_substGNested2LocalsState, hl,
          Option.map_some, Option.some.injEq]
        have h1 := setLocal_substGNested2LocalsState gs ntc m Ω abs' dst (.live v)
        have h2 := setLocal_substGNested2LocalsState gs ntc m (Ω.setLocal dst (.live v)) abs' src (.live (.bot srcTy))
        simp only [substGNested2Val_bot] at h2
        rw [← h1] at h2; exact h2
  | copyLocal dst src =>
    dsimp only [applyNested2BodyStep?] at h
    cases hl : Ω.getLocal? src with
    | none => simp [hl] at h
    | some sl => cases sl with
      | dead _ => simp [hl] at h
      | live v =>
        simp only [hl, Option.some.injEq] at h; subst h
        simp only [substGNested2BodyStep, applyNested2BodyStep?, getLocal?_substGNested2LocalsState, hl,
          Option.map_some, Option.some.injEq]
        exact setLocal_substGNested2LocalsState gs ntc m Ω abs' dst (.live v)
  | packTuple dst srcs =>
    dsimp only [applyNested2BodyStep?] at h
    have hcol : ∀ (xs : List (LocalId × SymTy)) (st st' : SymState) (vs : List SymVal),
        nest2GCollectLocals st xs = some (vs, st') →
        nest2GCollectLocals (substGNested2LocalsState gs ntc m st abs')
          (xs.map fun (l, ty) => (l, gs.substSymTy ntc ty)) =
          some (vs.map (substGNested2Val gs ntc m), substGNested2LocalsState gs ntc m st' abs') := by
      intro xs; induction xs with
      | nil =>
        intro st st' vs hc; simp only [nest2GCollectLocals, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; simp [nest2GCollectLocals]
      | cons p rest ih =>
        intro st st' vs hc
        dsimp only [nest2GCollectLocals] at hc
        cases hl : st.getLocal? p.1 with
        | none => simp [hl] at hc
        | some sl => cases sl with
          | dead _ => simp [hl] at hc
          | live v =>
            simp only [hl, Option.map_eq_some_iff, Prod.exists] at hc
            rcases hc with ⟨vs', st_end, hc', hEq⟩; cases hEq
            simp only [List.map_cons, nest2GCollectLocals, getLocal?_substGNested2LocalsState, hl,
              Option.map_some]
            have hset := setLocal_substGNested2LocalsState gs ntc m st abs' p.1 (.live (.bot p.2))
            simp only [substGNested2Val_bot] at hset
            rw [hset, ih (st.setLocal p.1 (.live (.bot p.2))) st' vs' hc']; simp
    simp only [Option.map_eq_some_iff, Prod.exists] at h
    rcases h with ⟨vs, Ω₁, hc, rfl⟩
    simp only [substGNested2BodyStep, applyNested2BodyStep?, hcol srcs Ω Ω₁ vs hc,
      Option.map_some, Option.some.injEq]
    have hset := setLocal_substGNested2LocalsState gs ntc m Ω₁ abs' dst (.live (.tuple vs))
    simp only [substGNested2Val_tuple] at hset
    exact hset
  | projTupleField dst src idx srcTy =>
    dsimp only [applyNested2BodyStep?] at h
    cases hl : Ω.getLocal? src with
    | none => simp [hl] at h
    | some sl => cases sl with
      | dead _ => simp [hl] at h
      | live v => cases v with
        | tuple vs =>
          simp only [hl] at h
          cases hg : vs[idx]? with
          | none => simp [hg] at h
          | some w =>
            simp only [hg, Option.some.injEq] at h; subst h
            simp only [substGNested2BodyStep, applyNested2BodyStep?, getLocal?_substGNested2LocalsState, hl,
              Option.map_some, substGNested2Val_tuple, List.getElem?_map, hg, Option.some.injEq]
            have h1 := setLocal_substGNested2LocalsState gs ntc m Ω abs' dst (.live w)
            have h2 := setLocal_substGNested2LocalsState gs ntc m (Ω.setLocal dst (.live w)) abs' src (.live (.bot srcTy))
            simp only [substGNested2Val_bot] at h2
            rw [← h1] at h2; exact h2
        | _ => simp [hl] at h

/-! ### `RetProjDag` & `FinalSymDag` Exit Lowering for Stage-4 `.nested2` -/

/-- For a Stage-4 `.nested2` return value `v_ret = .borrowMut ℓ_ret (.symB σ_ret spec.innerRef)`,
    `RetProjDag` succeeds via `RetProjDag.refMutNestedSym`, emitting `[.loanMut ℓ_ret spec.innerRef]`
    at `spec.ρ_out` and `[.projLoans σ_ret spec.innerRef [spec.ρ_in]]` at `spec.ρ_in`. -/
theorem retProjDag_of_nested2 {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω' : SymState} {spec : Nested2Spec} (hwf : spec.WF) (ℓ_ret : LLBC.Loan) (σ_ret : SymId) :
    let innerRef := spec.innerRef
    let v_ret : SymVal := .borrowMut ℓ_ret (.symB σ_ret innerRef)
    let A_ret : RegionVar → List AbsProjEntry := fun ρ =>
      (if ρ == spec.ρ_out then [.loanMut ℓ_ret innerRef] else []) ++
      (if ρ != .erased && innerRef.containsRegion ρ then [.projLoans σ_ret innerRef [ρ]] else [])
    RetProjDag krate opaqueAdts Ω' spec.toSymTy v_ret A_ret (fun _ => []) [] :=
  .refMutNestedSym hwf.1 hwf.innerRef_hasBorrows hwf.innerRef_nestedMutShapeOk
    hwf.innerRef_containsRegion_out_false hwf.innerRef_dagNoSelfNestedMut hwf.innerRef_noRefInRef

/-- Pairwise-disjoint `RetProjDag` tuple combination for mixed `.flat`, `.nested2`, and `.tupleOf`
    return components (`RetProjDag.tuple (.cons ...)`). -/
theorem retProjDag_pair_of_disj {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω' : SymState} {τ₁ τ₂ : SymTy} {v₁ v₂ : SymVal}
    {A₁ P₁ A₂ P₂ : RegionVar → List AbsProjEntry} {S₁ S₂ : List (LLBC.Loan × SymTy)}
    (h₁ : RetProjDag krate opaqueAdts Ω' τ₁ v₁ A₁ P₁ S₁)
    (h₂ : RetProjDag krate opaqueAdts Ω' τ₂ v₂ A₂ P₂ S₂)
    (hcompat : dagAbsEntriesCrossDisj A₁ A₂) :
    RetProjDag krate opaqueAdts Ω' (.tuple [τ₁, τ₂]) (.tuple [v₁, v₂])
      (fun ρ => dagAppendDedupLoanShr (A₁ ρ) (dagAppendDedupLoanShr (A₂ ρ) []))
      (fun ρ => P₁ ρ ++ (P₂ ρ ++ [])) (S₁ ++ (S₂ ++ [])) :=
  .tuple (.cons h₁ (.cons h₂ .nil (fun _ _ _ _ _ h => by cases h))
    (fun ρ₁ ρ₂ e₁ he₁ e₂ he₂ => by
      dsimp only [dagAppendDedupLoanShr] at he₂
      have he₂' : e₂ ∈ A₂ ρ₂ := by
        rcases List.mem_append.mp he₂ with h | h
        · exact h
        · cases h
      exact hcompat ρ₁ ρ₂ e₁ he₁ e₂ he₂'))

/-- Certify `FinalSymDag` exit for a Stage-4 `.nested2` instantiation (e.g. `id<T>`,
    `pair_swap<T, U>`, `nested_pair<T>`), optionally executing a `StateRelStep` cleanup/permutation
    trace (`runStateRelTrace?`, e.g. `absPerm` reordering `A_ext ++ A_out` to `A_out_ret ++ A_ext`)
    before running `checkFinalSymDag?`. -/
def lowerNested2FinalSymDag? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (generics : GenericParams) (callerOutlives : List (RegionVar × RegionVar))
    (gs : GenSubst) (carrierPairs : List (Nat × TypeVarId) := [])
    (initResInst : InitSymResult) (Ω_body : SymState)
    (exitRelTrace : List StateRelStep := []) (fuel : Nat := 32) :
    Option (SymState × SymState × FinalSymContract) :=
  if !checkValidTySubstNested2 krate opaqueAdts generics callerOutlives gs carrierPairs fuel then none
  else match runStateRelTrace? krate opaqueAdts Ω_body exitRelTrace with
    | none => none
    | some Ω_exit =>
      if !Ω_exit.abs.all (fun A => !A.canEnd) then none
      else (checkFinalSymDag? krate initResInst Ω_exit opaqueAdts).map fun (Ω_fin, contract) =>
        (Ω_exit, Ω_fin, contract)

theorem lowerNested2FinalSymDag?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {generics : GenericParams} {callerOutlives : List (RegionVar × RegionVar)}
    {gs : GenSubst} {carrierPairs : List (Nat × TypeVarId)}
    {initResInst : InitSymResult} {Ω_body Ω_exit Ω_fin : SymState}
    {exitRelTrace : List StateRelStep} {fuel : Nat} {contract : FinalSymContract}
    (h : lowerNested2FinalSymDag? krate opaqueAdts generics callerOutlives gs carrierPairs
      initResInst Ω_body exitRelTrace fuel = some (Ω_exit, Ω_fin, contract)) :
    ValidTySubstNested2 krate opaqueAdts generics callerOutlives gs carrierPairs ∧
    StateRel krate opaqueAdts Ω_body Ω_exit ∧
    (∀ A ∈ Ω_exit.abs, A.canEnd = false) ∧
    (∀ A ∈ Ω_fin.abs, A.canEnd = false) ∧
    FinalSymDag krate initResInst Ω_exit opaqueAdts Ω_fin contract := by
  dsimp only [lowerNested2FinalSymDag?] at h
  cases hv : checkValidTySubstNested2 krate opaqueAdts generics callerOutlives gs carrierPairs fuel with
  | false => simp [hv] at h
  | true =>
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases htr : runStateRelTrace? krate opaqueAdts Ω_body exitRelTrace with
    | none => simp [htr] at h
    | some Ω_e =>
      simp only [htr] at h
      cases hce : Ω_e.abs.all (fun A => !A.canEnd) with
      | false => simp [hce] at h
      | true =>
        simp only [hce, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
          Prod.mk.injEq] at h
        rcases h with ⟨⟨Ω_f, c⟩, hchk, rfl, rfl, rfl⟩
        have hfin := checkFinalSymDag?_sound hchk
        have hcanFin : ∀ A ∈ Ω_f.abs, A.canEnd = false := by
          cases hfin with
          | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfin_eq _ =>
            intro A hA; rw [hfin_eq] at hA; dsimp only [mkFinalSymState] at hA
            rcases buildDagAbsList_mem_cases hA with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
        exact ⟨checkValidTySubstNested2_sound hv, runStateRelTrace?_sound htr,
          fun A hA => by simpa using List.all_eq_true.mp hce A hA, hcanFin, hfin⟩

/-- Direct alias for `FinalSymDag` certification under `ValidTySubstNested2`. -/
theorem finalSymDag_of_nested2 {krate : Crate} {opaqueAdts : List TypeDeclId}
    {generics : GenericParams} {callerOutlives : List (RegionVar × RegionVar)}
    {gs : GenSubst} {carrierPairs : List (Nat × TypeVarId)}
    {initResInst : InitSymResult} {Ω_body Ω_exit Ω_fin : SymState}
    {exitRelTrace : List StateRelStep} {fuel : Nat} {contract : FinalSymContract}
    (h : lowerNested2FinalSymDag? krate opaqueAdts generics callerOutlives gs carrierPairs
      initResInst Ω_body exitRelTrace fuel = some (Ω_exit, Ω_fin, contract)) :
    StateRel krate opaqueAdts Ω_body Ω_exit ∧
    FinalSymDag krate initResInst Ω_exit opaqueAdts Ω_fin contract :=
  let hs := lowerNested2FinalSymDag?_sound h
  ⟨hs.2.1, hs.2.2.2.2⟩

end Nested2BodyAndExit

/-! ## Section 3: Top-Level Certified Nested-2 Lowerer (`lowerNested2Cert?`) & Kernel `cbv` Canaries -/

section TopLevelCertAndCanaries

/-- Certified bundle witnessing an end-to-end Stage-4 `.nested2` instantiation across
    `ValidTySubstNested2`, `isDag`, `InitSymDag`, `Reorg`, body move/tuple execution,
    `StateRel`, and `FinalSymDag`. -/
structure Nested2LoweredCert where
  initRes    : InitSymResult
  reorgTrace : List ReorgStep
  midState   : SymState
  bodyState  : SymState
  relTrace   : List StateRelStep
  exitState  : SymState
  finalState : SymState
  contract   : FinalSymContract

/-- Top-level computable certified Stage-4 `.nested2` lowerer:
    1. Checks `checkValidTySubstNested2`;
    2. Checks `checkSubstGSigIsDag` (`isDag = true` and `dagWellScopedFor`);
    3. Runs concrete `mkInitSymResult? krate fd_inst aliasFuel` and verifies signature agreement;
    4. Lowers & runs `polyReorgTrace` via `substGReorgTraceState?` (if non-empty) or keeps `initRes.state`;
    5. Runs `runNested2BodyTrace?` (`Move` / `Copy` / `TupleAggregate` / `TupleFieldProj`);
    6. Runs `runStateRelTrace?` (`absPerm` / cleanup) and certifies `checkFinalSymDag?`! -/
def lowerNested2Cert? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (fd_poly fd_inst : FunDecl) (aliasFuel : Nat := 64) (ntc : Nat := 0)
    (callerOutlives : List (RegionVar × RegionVar) := [])
    (gs : GenSubst) (carrierPairs : List (Nat × TypeVarId) := [])
    (info_gen : InferredSigSlots) (extraLocals_poly : List (LocalId × SymTy) := [])
    (tyVarsOfReg : RegionVar → List TypeVarId := fun _ => [])
    (pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan := fun _ _ => none)
    (polyReorgTrace : List ReorgStep := [])
    (bodySteps : List Nested2BodyStep := [])
    (exitRelTrace : List StateRelStep := [])
    (fuel : Nat := 32) : Option Nested2LoweredCert :=
  if !checkValidTySubstNested2 krate opaqueAdts fd_poly.generics callerOutlives gs carrierPairs fuel then none
  else if !checkSubstGSigIsDag fd_inst info_gen.sig gs ntc callerOutlives extraLocals_poly then none
  else match mkInitSymResult? krate fd_inst aliasFuel with
    | none => none
    | some initRes =>
      if initRes.info.sig.inputs != info_gen.sig.inputs.map (gs.substSymTy ntc) ||
         initRes.info.sig.output != gs.substSymTy ntc info_gen.sig.output ||
         initRes.info.sig.outlives != callerOutlives then none
      else match substGReorgTraceState? krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? initRes.state polyReorgTrace none with
        | none => none
        | some (reorgTrace', midState) =>
          match runNested2BodyTrace? midState bodySteps with
          | none => none
          | some bodyState =>
            match lowerNested2FinalSymDag? krate opaqueAdts fd_poly.generics callerOutlives gs carrierPairs
                initRes bodyState exitRelTrace fuel with
            | none => none
            | some (exitState, finalState, contract) =>
              some { initRes, reorgTrace := reorgTrace', midState, bodyState,
                     relTrace := exitRelTrace, exitState, finalState, contract }

/-- Soundness of `lowerNested2Cert?`: certifies `ValidTySubstNested2`, `isDag = true`,
    `InitSymDag`, `Reorg`, body abstraction preservation, `StateRel`, and `FinalSymDag`. -/
theorem lowerNested2Cert?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd_poly fd_inst : FunDecl} {aliasFuel ntc : Nat}
    {callerOutlives : List (RegionVar × RegionVar)}
    {gs : GenSubst} {carrierPairs : List (Nat × TypeVarId)}
    {info_gen : InferredSigSlots} {extraLocals_poly : List (LocalId × SymTy)}
    {tyVarsOfReg : RegionVar → List TypeVarId}
    {pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan}
    {polyReorgTrace : List ReorgStep} {bodySteps : List Nested2BodyStep}
    {exitRelTrace : List StateRelStep} {fuel : Nat} {cert : Nested2LoweredCert}
    (h : lowerNested2Cert? krate opaqueAdts fd_poly fd_inst aliasFuel ntc callerOutlives gs carrierPairs
      info_gen extraLocals_poly tyVarsOfReg pipeOfOuter? polyReorgTrace bodySteps exitRelTrace fuel = some cert) :
    ValidTySubstNested2 krate opaqueAdts fd_poly.generics callerOutlives gs carrierPairs ∧
    (inferSigSlots (substGSymFunSig info_gen.sig gs ntc callerOutlives)).isDag = true ∧
    SymFunSig.dagWellScopedFor fd_inst (substGSymFunSig info_gen.sig gs ntc callerOutlives)
      ((substGExtraLocals gs ntc extraLocals_poly).map Prod.snd) = true ∧
    InitSymDag krate fd_inst aliasFuel cert.initRes.info cert.initRes.mainAbsIds cert.initRes.pipeAbsIds
      cert.initRes.extEntries cert.initRes.extEntriesPipe cert.initRes.paramVals cert.initRes.state ∧
    Reorg krate opaqueAdts cert.initRes.state cert.midState ∧
    cert.bodyState.abs = cert.midState.abs ∧
    StateRel krate opaqueAdts cert.bodyState cert.exitState ∧
    FinalSymDag krate cert.initRes cert.exitState opaqueAdts cert.finalState cert.contract := by
  dsimp only [lowerNested2Cert?] at h
  cases hv : checkValidTySubstNested2 krate opaqueAdts fd_poly.generics callerOutlives gs carrierPairs fuel with
  | false => simp [hv] at h
  | true =>
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hsig : checkSubstGSigIsDag fd_inst info_gen.sig gs ntc callerOutlives extraLocals_poly with
    | false => simp [hsig] at h
    | true =>
      simp only [hsig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hinit : mkInitSymResult? krate fd_inst aliasFuel with
      | none => simp [hinit] at h
      | some initRes =>
        simp only [hinit] at h
        cases hchkSig : (initRes.info.sig.inputs != info_gen.sig.inputs.map (gs.substSymTy ntc) ||
            initRes.info.sig.output != gs.substSymTy ntc info_gen.sig.output ||
            initRes.info.sig.outlives != callerOutlives) with
        | true => simp [hchkSig] at h
        | false =>
          simp only [hchkSig, Bool.false_eq_true, ↓reduceIte] at h
          cases hreorg : substGReorgTraceState? krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter?
              initRes.state polyReorgTrace none with
          | none => simp [hreorg] at h
          | some r =>
            rcases r with ⟨reorgTrace', midState⟩; simp only [hreorg] at h
            cases hbody : runNested2BodyTrace? midState bodySteps with
            | none => simp [hbody] at h
            | some bodyState =>
              simp only [hbody] at h
              cases hfin : lowerNested2FinalSymDag? krate opaqueAdts fd_poly.generics callerOutlives gs
                  carrierPairs initRes bodyState exitRelTrace fuel with
              | none => simp [hfin] at h
              | some resFin =>
                rcases resFin with ⟨exitState, finalState, contract⟩
                simp only [hfin, Option.some.injEq] at h; subst h
                have hdag := checkSubstGSigIsDag_sound hsig
                have hfin_s := lowerNested2FinalSymDag?_sound hfin
                exact ⟨checkValidTySubstNested2_sound hv, hdag.1, hdag.2,
                  mkInitSymResult?_sound hinit, substGReorgTraceState?_sound hreorg,
                  runNested2BodyTrace?_abs_eq hbody, hfin_s.2.1, hfin_s.2.2.2.2⟩

/-! ### Kernel-Checked `private example` Canaries (`by cbv`) -/

section Nested2Canaries

private def n2TestCrate : Crate :=
  { crateName := "m35_nested2_canary", targets := [], typeDecls := #[],
    funDecls := #[], globalDecls := #[], traitDecls := #[], traitImpls := #[] }

private abbrev nU32 : SymTy := .scalar (.Integer (.Unsigned .U32))
private abbrev nU64 : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev nU32LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U32))
private abbrev nU64LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U64))
private abbrev nr2 : RegionVar := .free 2
private abbrev nr3 : RegionVar := .free 3
private abbrev nr4 : RegionVar := .free 4
private abbrev r0LLBC : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 0, isFree := true }
private abbrev r1LLBC : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 1, isFree := true }
private abbrev r2LLBC : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 2, isFree := true }
private abbrev tvar0LLBC : MiniRust.LLBC.Reg.Ty := .TypeVar { depth := 0, id := 0 }
private abbrev tvar1LLBC : MiniRust.LLBC.Reg.Ty := .TypeVar { depth := 0, id := 1 }

private def idPolyFd : FunDecl :=
  { id := 0, itemMeta := { name := "id", shortName := "id" }
    generics := { numTypes := 1 }
    signature := { inputs := [tvar0LLBC], output := tvar0LLBC } }

private def idInstNested2Fd : FunDecl :=
  let innerLLBC : MiniRust.LLBC.Reg.Ty := .Ref nU32LLBC .Mut r1LLBC
  let outerLLBC : MiniRust.LLBC.Reg.Ty := .Ref innerLLBC .Mut r0LLBC
  { id := 1, itemMeta := { name := "id_nested2", shortName := "id_nested2" }
    generics := { numRegions := 2, regionsOutlive := [(r1LLBC, r0LLBC)] }
    signature := { inputs := [outerLLBC], output := outerLLBC } }

private def pairSwapPolyFd : FunDecl :=
  let pairLLBC : MiniRust.LLBC.Reg.Ty :=
    .Adt ⟨0, ⟨[tvar1LLBC, tvar0LLBC], [], [], []⟩, some (.Tuple 2)⟩
  { id := 2, itemMeta := { name := "pair_swap", shortName := "pair_swap" }
    generics := { numTypes := 2 }
    signature := { inputs := [tvar0LLBC, tvar1LLBC], output := pairLLBC } }

private def pairSwapInstFd : FunDecl :=
  let innerLLBC : MiniRust.LLBC.Reg.Ty := .Ref nU32LLBC .Mut r1LLBC
  let tLLBC : MiniRust.LLBC.Reg.Ty := .Ref innerLLBC .Mut r0LLBC
  let uLLBC : MiniRust.LLBC.Reg.Ty := .Ref nU64LLBC .Mut r2LLBC
  let outPairLLBC : MiniRust.LLBC.Reg.Ty := .Adt ⟨0, ⟨[uLLBC, tLLBC], [], [], []⟩, some (.Tuple 2)⟩
  { id := 3, itemMeta := { name := "pair_swap_inst", shortName := "pair_swap_inst" }
    generics := { numRegions := 3, regionsOutlive := [(r1LLBC, r0LLBC)] }
    signature := { inputs := [tLLBC, uLLBC], output := outPairLLBC } }

/-- Canary 1: `id<T>(x: T) -> T` instantiated at `T = &'0 mut (&'1 mut u32)` with `callerOutlives = [(.free 1, .free 0)]`:
    verifies `mkInitSymResult?` creates `[main_'0, pipe_'1, main_'1]` (`abs.length = 3`, `canEnd = false`),
    `moveLocal` preserves abstractions, and `lowerNested2Cert?` / `checkFinalSymDag?` succeeds! -/
private example :
    let rOut : RegionVar := .free 0
    let rIn : RegionVar := .free 1
    let spec : Nested2Spec := { ρ_out := rOut, ρ_in := rIn, innerTy := nU32 }
    let T : SymTy := spec.toSymTy
    let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => T }
    let infoGen : InferredSigSlots := inferSigSlots { regions := [], inputs := [.typeVar 0], output := .typeVar 0, outlives := [] }
    let exitRel : List StateRelStep :=
      [ .absPerm 0 [.loanMut 2 spec.innerRef, .borrowMut 1 (.ignored spec.innerRef)]
      , .absPerm 1 [.projLoans 2 spec.innerRef [rIn], .projBorrows 1 spec.innerRef [rIn]] ]
    (match lowerNested2Cert? n2TestCrate [] idPolyFd idInstNested2Fd 64 0 [(rIn, rOut)] gs []
        infoGen [] (fun _ => []) (fun _ _ => none) [] [.moveLocal 0 1 T] exitRel with
    | some cert =>
      cert.initRes.state.abs.length == 3 &&
      cert.initRes.state.abs.all (fun A => !A.canEnd) &&
      cert.initRes.paramVals == [.borrowMut 2 (.symB 2 spec.innerRef)] &&
      (match cert.initRes.state.findAbs? 0, cert.initRes.state.findAbs? 2, cert.initRes.state.findAbs? 1 with
       | some aOut, some aPipe, some aIn =>
         aOut.parents == [] && aPipe.parents == [0] && aIn.parents == [2]
       | _, _, _ => false) &&
      cert.contract.retVal == .borrowMut 2 (.symB 2 spec.innerRef) &&
      cert.contract.backClosures.length == 3
    | none => false) = true := by cbv

/-- Canary 2: `pair_swap<T, U>(x: T, y: U) -> (U, T)` instantiated at
    `T = &'0 mut (&'1 mut u32)` (`.nested2`) and `U = &'2 mut u64` (`.flat`),
    `callerOutlives = [(.free 1, .free 0)]`:
    verifies mixed `.nested2` + `.flat` 2-parameter lowering (`abs.length = 4`),
    tuple swap body (`packTuple 0 [(2, U), (1, T)]`), `absPerm`, & `FinalSymDag`! -/
private example :
    let rOut : RegionVar := .free 0
    let rIn : RegionVar := .free 1
    let rU : RegionVar := .free 2
    let specT : Nested2Spec := { ρ_out := rOut, ρ_in := rIn, innerTy := nU32 }
    let T : SymTy := specT.toSymTy
    let U : SymTy := .ref rU nU64 .Mut
    let gs : GenSubst := { numRegions := 0, numTypes := 2, tySubst := fun | 0 => T | _ => U }
    let infoGen : InferredSigSlots := inferSigSlots
      { regions := [], inputs := [.typeVar 0, .typeVar 1], output := .tuple [.typeVar 1, .typeVar 0], outlives := [] }
    let exitRel : List StateRelStep :=
      [ .absPerm 0 [.loanMut 3 specT.innerRef, .borrowMut 1 (.ignored specT.innerRef)]
      , .absPerm 1 [.projLoans 2 specT.innerRef [rIn], .projBorrows 1 specT.innerRef [rIn]]
      , .absPerm 2 [.loanMut 4 nU64, .borrowMut 2 (.ignored nU64)] ]
    (match lowerNested2Cert? n2TestCrate [] pairSwapPolyFd pairSwapInstFd 64 0 [(rIn, rOut)] gs []
        infoGen [] (fun _ => []) (fun _ _ => none) [] [.packTuple 0 [(2, U), (1, T)]] exitRel with
    | some cert =>
      cert.initRes.state.abs.length == 4 &&
      cert.initRes.state.abs.all (fun A => !A.canEnd) &&
      cert.contract.retVal == .tuple [.borrowMut 4 (.sym 3 nU64), .borrowMut 3 (.symB 2 specT.innerRef)] &&
      cert.contract.backClosures.length == 4
    | none => false) = true := by cbv

/-- Canary 3 (Negative outlives): `lowerNested2Cert?` rejects `id<&'0 mut (&'1 mut u32)>` when
    `callerOutlives = []` or inverted `[(rOut, rIn)]` (`= none`). -/
private example :
    let rOut : RegionVar := .free 0
    let rIn : RegionVar := .free 1
    let spec : Nested2Spec := { ρ_out := rOut, ρ_in := rIn, innerTy := nU32 }
    let T : SymTy := spec.toSymTy
    let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => T }
    let infoGen : InferredSigSlots := inferSigSlots { regions := [], inputs := [.typeVar 0], output := .typeVar 0, outlives := [] }
    (lowerNested2Cert? n2TestCrate [] idPolyFd idInstNested2Fd 64 0 [] gs [] infoGen).isNone = true ∧
    (lowerNested2Cert? n2TestCrate [] idPolyFd idInstNested2Fd 64 0 [(rOut, rIn)] gs [] infoGen).isNone = true := by cbv

end Nested2Canaries

end TopLevelCertAndCanaries

end Gen

end Aeneas.Sym
