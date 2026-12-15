/-
  Single-Wand DAG Backward-Closure Core (`Aeneas.IrisWP.OwnStateDagCore`, Hybrid Approach C Seam 2).

  Replaces the retired 47k-LoC `BackTree` stack with direct consuming-polarity `wpWith` wands
  paired with `EdgeResCtx` (`.edge` / `.loanInner` / `.outerToPipe` channels), `HandoffEdge`s,
  and `OutputKeyDom`:
  - **Section 1**: `EdgeResCtx`, `EdgeResScoped`, `HandoffEdge`, `HandoffEdgeScoped`,
      `edgesExtraIn` / `edgesExtraOut`, `EdgeResCtxWF`, `HandoffEdgesWF`, and `inWiresOf` / `outWiresOf`.
  - **Section 2**: `OutputKeyDom` (`empty`, `insert`, `erase`, `none_of_not_mem`, `mergeEdgeOut`).
  - **Section 3**: `InterpAbsDagWand`, `OwnAbsDagEntry`, and `InterpAbsDag` (`F_abs : AbsId → List AbsEntryFrac`).
  - **Section 4**: Congruence, framing, permutation, and focusing lemmas (`_frame_held`, `_congr_back`,
      `_congr_loan`, `_congr_ectx`, `_congr_edges`, `_entries_perm`, `_parents_perm`,
      `InterpAbsDag_focus_abs`, `_pushAbs`, `_pushAbsList`, `_absPerm`, `_F_abs_len_eq`).
  - **Section 5**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.OwnStateAbsBase
import Proofs.Aeneas.IrisWP.OwnStateSpecs
import Proofs.Aeneas.IrisWP.OwnStateInterpSubstCore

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

/-! ## Section 1: `EdgeResCtx`, `HandoffEdge`, & Well-Formedness -/

section EdgeAndHandoffDefs

variable {GF : BundledGFunctors} {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}

/-- Per-DAG edge & nested-channel resource context (lives in `Type 0` so `CharonStateInterp`
    can existentially quantify over it), storing already-resolved canonical origins `o` (`[P1-5]`)
    and `retiredWires` (`[P1-3]`). -/
structure EdgeResCtx (ctx : PolyTyCtx Eff krate fd) (GF : BundledGFunctors) : Type where
  consumers        : AbsId → List AbsId := fun _ => []
  edgeRes          : AbsId → AbsId → SlotValMap ctx → IProp GF := fun _ _ _ => iprop(emp)
  innerIn          : AbsId → List (LLBC.Loan × RegionVar × SymTy) := fun _ => []
  innerOut         : AbsId → List (LLBC.Loan × RegionVar × SymTy) := fun _ => []
  outerPipeIn      : AbsId → List (LLBC.Loan × RegionVar × SymTy) := fun _ => []
  outerPipeOut     : AbsId → List (LLBC.Loan × RegionVar × SymTy) := fun _ => []
  retiredWires     : AbsId → List BackSlotKey := fun _ => []
  spWireActiveAids : List AbsId := []
  spWireCellInv    : LLBC.Loan → RegionVar → IProp GF := fun _ _ => iprop(emp)

instance {ctx : PolyTyCtx Eff krate fd} : Inhabited (EdgeResCtx ctx GF) := ⟨{}⟩

noncomputable def EdgeResCtx.spWireInv {ctx : PolyTyCtx Eff krate fd} (ectx : EdgeResCtx ctx GF) : IProp GF :=
  iprop([∗list] aid ∈ ectx.spWireActiveAids,
    [∗list] p ∈ ectx.innerOut aid, ectx.spWireCellInv p.1 p.2.1)

@[simp] theorem EdgeResCtx.spWireInv_empty {ctx : PolyTyCtx Eff krate fd} :
    ({} : EdgeResCtx ctx GF).spWireInv ⊣⊢@{IProp GF} iprop(emp) := by
  unfold spWireInv; exact BigSepL.bigSepL_nil

/-- Every `edgeRes p c` is monotone under extensions on `.edge p c _` keys (crucial for O(1)
    parity remapping and `m_out₂.union ...` without `hedge_int`). -/
def EdgeResScoped {ctx : PolyTyCtx Eff krate fd} (ectx : EdgeResCtx ctx GF) : Prop :=
  ∀ p c (m₁ m₂ : SlotValMap ctx),
    (∀ k v, m₁ (.edge p c k) = some v → m₂ (.edge p c k) = some v) →
    ectx.edgeRes p c m₁ ⊢@{IProp GF} ectx.edgeRes p c m₂

theorem EdgeResScoped.equiv_of_eq {ctx : PolyTyCtx Eff krate fd}
    {ectx : EdgeResCtx ctx GF} (hs : EdgeResScoped ectx)
    {p c : AbsId} {m₁ m₂ : SlotValMap ctx}
    (heq : ∀ k, m₁ (.edge p c k) = m₂ (.edge p c k)) :
    ectx.edgeRes p c m₁ ⊣⊢@{IProp GF} ectx.edgeRes p c m₂ :=
  ⟨hs p c m₁ m₂ (fun k _ h => heq k ▸ h),
   hs p c m₂ m₁ (fun k _ h => (heq k).symm ▸ h)⟩

theorem EdgeResScoped.empty {ctx : PolyTyCtx Eff krate fd} :
    EdgeResScoped ({} : EdgeResCtx ctx GF) :=
  fun _ _ _ _ _ => .rfl

/-- Paired linear handoff obligation `(prodId → consId, pred)` discharged when `prodId` ends
    into `consId` or merges with `consId`. -/
structure HandoffEdge (ctx : PolyTyCtx Eff krate fd) (GF : BundledGFunctors) : Type where
  prodId : AbsId
  consId : AbsId
  pred   : SlotValMap ctx → IProp GF

/-- Every `HandoffEdge` predicate is monotone under extensions on `.edge e.prodId e.consId _` keys. -/
def HandoffEdgeScoped {ctx : PolyTyCtx Eff krate fd} (e : HandoffEdge ctx GF) : Prop :=
  ∀ (m₁ m₂ : SlotValMap ctx),
    (∀ k v, m₁ (.edge e.prodId e.consId k) = some v → m₂ (.edge e.prodId e.consId k) = some v) →
    e.pred m₁ ⊢@{IProp GF} e.pred m₂

theorem HandoffEdgeScoped.equiv_of_eq {ctx : PolyTyCtx Eff krate fd}
    {e : HandoffEdge ctx GF} (hs : HandoffEdgeScoped e)
    {m₁ m₂ : SlotValMap ctx}
    (heq : ∀ k, m₁ (.edge e.prodId e.consId k) = m₂ (.edge e.prodId e.consId k)) :
    e.pred m₁ ⊣⊢@{IProp GF} e.pred m₂ :=
  ⟨hs m₁ m₂ (fun k _ h => heq k ▸ h),
   hs m₂ m₁ (fun k _ h => (heq k).symm ▸ h)⟩

def edgesExtraIn {ctx : PolyTyCtx Eff krate fd}
    (edges : List (HandoffEdge ctx GF)) (aid : AbsId) :
    List (AbsId × (SlotValMap ctx → IProp GF)) :=
  (edges.filter (fun e => e.consId == aid)).map (fun e => (e.prodId, e.pred))

def edgesExtraOut {ctx : PolyTyCtx Eff krate fd}
    (edges : List (HandoffEdge ctx GF)) (aid : AbsId) :
    List (AbsId × (SlotValMap ctx → IProp GF)) :=
  (edges.filter (fun e => e.prodId == aid)).map (fun e => (e.consId, e.pred))

def HandoffEdgesWF {ctx : PolyTyCtx Eff krate fd}
    (Ω : SymState) (edges : List (HandoffEdge ctx GF)) : Prop :=
  ∀ e ∈ edges,
    HandoffEdgeScoped e ∧
    (∃ P ∈ Ω.abs, P.id = e.prodId) ∧
    (∃ C ∈ Ω.abs, C.id = e.consId ∧ e.prodId ∈ C.parents)

def EdgeResCtx.inWiresOf {ctx : PolyTyCtx Eff krate fd}
    (ectx : EdgeResCtx ctx GF) (aid : AbsId) : List (BackSlotKey × SymTy) :=
  (ectx.innerIn aid).map (fun (o, r, τ) => (.loanInner o r, τ)) ++
  (ectx.outerPipeIn aid).map (fun (o, r, τ) => (.outerToPipe o r, τ))

def EdgeResCtx.outWiresOf {ctx : PolyTyCtx Eff krate fd}
    (ectx : EdgeResCtx ctx GF) (aid : AbsId) : List (BackSlotKey × SymTy) :=
  (ectx.innerOut aid).map (fun (o, r, τ) => (.loanInner o r, τ)) ++
  (ectx.outerPipeOut aid).map (fun (o, r, τ) => (.outerToPipe o r, τ))

def EdgeResCtx.isClearedAt {ctx : PolyTyCtx Eff krate fd}
    (ectx : EdgeResCtx ctx GF) (aid : AbsId) : Prop :=
  ectx.consumers aid = [] ∧
  ectx.innerIn aid = [] ∧ ectx.innerOut aid = [] ∧
  ectx.outerPipeIn aid = [] ∧ ectx.outerPipeOut aid = [] ∧
  ectx.retiredWires aid = []

def EdgeResCtx.clearAbs {ctx : PolyTyCtx Eff krate fd}
    (ectx : EdgeResCtx ctx GF) (aid : AbsId) : EdgeResCtx ctx GF :=
  { ectx with
    consumers := fun id => if id == aid then [] else (ectx.consumers id).filter (· != aid)
    innerIn := fun id => if id == aid then [] else ectx.innerIn id
    innerOut := fun id => if id == aid then [] else ectx.innerOut id
    outerPipeIn := fun id => if id == aid then [] else ectx.outerPipeIn id
    outerPipeOut := fun id => if id == aid then [] else ectx.outerPipeOut id
    retiredWires := fun id => if id == aid then [] else ectx.retiredWires id }

theorem EdgeResCtx.clearAbs_isClearedAt_self {ctx : PolyTyCtx Eff krate fd}
    (ectx : EdgeResCtx ctx GF) (aid : AbsId) :
    (ectx.clearAbs aid).isClearedAt aid := by
  simp [EdgeResCtx.isClearedAt, EdgeResCtx.clearAbs]

theorem EdgeResCtx.spWireInv_clearAbs {ctx : PolyTyCtx Eff krate fd}
    (ectx : EdgeResCtx ctx GF) (aid : AbsId) :
    ectx.spWireInv ⊢@{IProp GF} (ectx.clearAbs aid).spWireInv := by
  unfold EdgeResCtx.spWireInv; dsimp only [EdgeResCtx.clearAbs]
  apply BigSepL.bigSepL_mono; intro _ bid _
  by_cases h : (bid == aid) = true
  · simp only [h, ↓reduceIte]; iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact .rfl

theorem EdgeResCtx.inWiresOf_eq_nil_of_isClearedAt {ctx : PolyTyCtx Eff krate fd}
    {ectx : EdgeResCtx ctx GF} {aid : AbsId} (hc : ectx.isClearedAt aid) :
    ectx.inWiresOf aid = [] := by
  simp [EdgeResCtx.inWiresOf, hc.2.1, hc.2.2.2.1]

theorem EdgeResCtx.outWiresOf_eq_nil_of_isClearedAt {ctx : PolyTyCtx Eff krate fd}
    {ectx : EdgeResCtx ctx GF} {aid : AbsId} (hc : ectx.isClearedAt aid) :
    ectx.outWiresOf aid = [] := by
  simp [EdgeResCtx.outWiresOf, hc.2.2.1, hc.2.2.2.2.1]

def EdgeResCtxWF {ctx : PolyTyCtx Eff krate fd}
    (Ω : SymState) (ectx : EdgeResCtx ctx GF) : Prop :=
  (Ω.abs.map RegionAbs.id).Nodup ∧
  EdgeResScoped ectx ∧
  (∀ P ∈ Ω.abs,
    (ectx.consumers P.id).Nodup ∧
    (∀ cid, cid ∈ ectx.consumers P.id ↔ ∃ C ∈ Ω.abs, C.id = cid ∧ P.id ∈ C.parents)) ∧
  (∀ P ∈ Ω.abs, ∀ k ∈ ectx.retiredWires P.id,
    (∃ o r, k = .loanInner o r ∨ k = .outerToPipe o r) ∧
    (∀ B ∈ Ω.abs, ∀ p ∈ ectx.inWiresOf B.id, p.1 ≠ k) ∧
    (∀ B ∈ Ω.abs, ∀ p ∈ ectx.outWiresOf B.id, p.1 ≠ k)) ∧
  ((Ω.abs.flatMap fun A => ectx.inWiresOf A.id).map Prod.fst).Nodup ∧
  ((Ω.abs.flatMap fun A => ectx.outWiresOf A.id).map Prod.fst).Nodup ∧
  (∀ A ∈ Ω.abs, ∀ B ∈ Ω.abs, ∀ p₁ ∈ ectx.inWiresOf A.id, ∀ p₂ ∈ ectx.outWiresOf B.id,
    p₁.1 = p₂.1 → p₁.2 = p₂.2) ∧
  (∀ aid, Ω.AbsIdFresh aid → ectx.isClearedAt aid)

theorem EdgeResCtxWF.wireTyAgree {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {ectx : EdgeResCtx ctx GF} (hwf : EdgeResCtxWF Ω ectx) :
    ∀ A ∈ Ω.abs, ∀ B ∈ Ω.abs, ∀ p₁ ∈ ectx.inWiresOf A.id, ∀ p₂ ∈ ectx.outWiresOf B.id,
      p₁.1 = p₂.1 → p₁.2 = p₂.2 :=
  hwf.2.2.2.2.2.2.1

theorem EdgeResCtxWF.fresh_isClearedAt {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {ectx : EdgeResCtx ctx GF} (hwf : EdgeResCtxWF Ω ectx) :
    ∀ aid, Ω.AbsIdFresh aid → ectx.isClearedAt aid :=
  hwf.2.2.2.2.2.2.2

@[simp] theorem EdgeResCtx.inWiresOf_empty {ctx : PolyTyCtx Eff krate fd} (aid : AbsId) :
    ({} : EdgeResCtx ctx GF).inWiresOf aid = [] := rfl

@[simp] theorem EdgeResCtx.outWiresOf_empty {ctx : PolyTyCtx Eff krate fd} (aid : AbsId) :
    ({} : EdgeResCtx ctx GF).outWiresOf aid = [] := rfl

@[simp] theorem edgesExtraIn_nil {ctx : PolyTyCtx Eff krate fd} (aid : AbsId) :
    edgesExtraIn (ctx := ctx) (GF := GF) [] aid = [] := rfl

@[simp] theorem edgesExtraOut_nil {ctx : PolyTyCtx Eff krate fd} (aid : AbsId) :
    edgesExtraOut (ctx := ctx) (GF := GF) [] aid = [] := rfl

theorem edgesExtraIn_append {ctx : PolyTyCtx Eff krate fd}
    (xs ys : List (HandoffEdge ctx GF)) (aid : AbsId) :
    edgesExtraIn (xs ++ ys) aid = edgesExtraIn xs aid ++ edgesExtraIn ys aid := by
  simp [edgesExtraIn, List.filter_append]

theorem edgesExtraOut_append {ctx : PolyTyCtx Eff krate fd}
    (xs ys : List (HandoffEdge ctx GF)) (aid : AbsId) :
    edgesExtraOut (xs ++ ys) aid = edgesExtraOut xs aid ++ edgesExtraOut ys aid := by
  simp [edgesExtraOut, List.filter_append]

private theorem abs_eq_of_id_eq {xs : List RegionAbs} (hnd : (xs.map RegionAbs.id).Nodup) :
    ∀ {a b : RegionAbs}, a ∈ xs → b ∈ xs → a.id = b.id → a = b := by
  induction xs with
  | nil => intro _ _ ha; cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    intro a b ha hb hab
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exfalso; exact hnd.1 ⟨b, hb', hab.symm⟩
    · exfalso; exact hnd.1 ⟨a, ha', hab⟩
    · exact ih hnd.2 ha' hb' hab

theorem edgesExtraIn_nil_of_parents_nil {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {edges : List (HandoffEdge ctx GF)}
    (hwf : HandoffEdgesWF Ω edges) (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    {C : RegionAbs} (hC : C ∈ Ω.abs) (hpar : C.parents = []) :
    edgesExtraIn edges C.id = [] := by
  dsimp only [edgesExtraIn]
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro e he hc
  obtain ⟨_, _, ⟨C', hC', hid, hmem⟩⟩ := hwf e he
  have hCeq : C' = C := abs_eq_of_id_eq hnd hC' hC (hid.trans (beq_iff_eq.mp hc))
  subst hCeq; rw [hpar] at hmem; cases hmem

theorem edgesExtraOut_nil_of_consumers_nil {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    (hwf_e : HandoffEdgesWF Ω edges) (hwf_c : EdgeResCtxWF Ω ectx)
    {P : RegionAbs} (hP : P ∈ Ω.abs) (hcons : ectx.consumers P.id = []) :
    edgesExtraOut edges P.id = [] := by
  dsimp only [edgesExtraOut]
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro e he hp
  obtain ⟨_, _, ⟨C, hC, hid, hmem⟩⟩ := hwf_e e he
  have hpeq : P.id = e.prodId := (beq_iff_eq.mp hp).symm
  have hcid := ((hwf_c.2.2.1 P hP).2 e.consId).mpr ⟨C, hC, hid, hpeq ▸ hmem⟩
  rw [hcons] at hcid; cases hcid

theorem edgesExtraIn_filter_prod {ctx : PolyTyCtx Eff krate fd}
    (edges : List (HandoffEdge ctx GF)) (p : HandoffEdge ctx GF → Bool) (aid : AbsId)
    (hp : ∀ e ∈ edges, e.consId = aid → p e = true) :
    edgesExtraIn (edges.filter p) aid = edgesExtraIn edges aid := by
  dsimp only [edgesExtraIn]; congr 1
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have ih' := ih fun x hx => hp x (.tail _ hx)
    by_cases hpe : p e = true
    · simp only [List.filter_cons, hpe, ↓reduceIte]
      split <;> simp [ih']
    · have hne : (e.consId == aid) = false :=
        Bool.eq_false_iff.mpr fun h => hpe (hp e (.head _) (beq_iff_eq.mp h))
      simp [hpe, hne, ih']

theorem edgesExtraOut_filter_prod {ctx : PolyTyCtx Eff krate fd}
    (edges : List (HandoffEdge ctx GF)) (p : HandoffEdge ctx GF → Bool) (aid : AbsId)
    (hp : ∀ e ∈ edges, e.prodId = aid → p e = true) :
    edgesExtraOut (edges.filter p) aid = edgesExtraOut edges aid := by
  dsimp only [edgesExtraOut]; congr 1
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have ih' := ih fun x hx => hp x (.tail _ hx)
    by_cases hpe : p e = true
    · simp only [List.filter_cons, hpe, ↓reduceIte]
      split <;> simp [ih']
    · have hne : (e.prodId == aid) = false :=
        Bool.eq_false_iff.mpr fun h => hpe (hp e (.head _) (beq_iff_eq.mp h))
      simp [hpe, hne, ih']

theorem edgesExtraIn_filter_ne_prod {ctx : PolyTyCtx Eff krate fd}
    (edges : List (HandoffEdge ctx GF)) (prodId aid : AbsId) :
    edgesExtraIn (edges.filter (fun e => e.prodId != prodId)) aid =
      (edgesExtraIn edges aid).filter (fun q => q.1 != prodId) := by
  dsimp only [edgesExtraIn]
  induction edges with
  | nil => rfl
  | cons e es ih =>
    by_cases hp : (e.prodId != prodId) = true <;> by_cases hc : (e.consId == aid) = true
    · simp only [List.filter_cons, hp, hc, ↓reduceIte, List.map_cons]
      exact congrArg ((e.prodId, e.pred) :: ·) ih
    · simp only [List.filter_cons, hp, hc, ↓reduceIte, Bool.false_eq_true]
      exact ih
    · simp only [List.filter_cons, hp, hc, ↓reduceIte, Bool.false_eq_true, List.map_cons]
      exact ih
    · simp only [List.filter_cons, hp, hc, ↓reduceIte, Bool.false_eq_true]
      exact ih

theorem edgesExtraOut_filter_ne_prod {ctx : PolyTyCtx Eff krate fd}
    (edges : List (HandoffEdge ctx GF)) (prodId aid : AbsId) (hne : aid ≠ prodId) :
    edgesExtraOut (edges.filter (fun e => e.prodId != prodId)) aid = edgesExtraOut edges aid :=
  edgesExtraOut_filter_prod edges _ aid fun _ _ he => bne_iff_ne.mpr (he ▸ hne)

private theorem dag_perm_flatMap {α β : Type} {xs ys : List α} (f : α → List β)
    (hp : xs.Perm ys) : (xs.flatMap f).Perm (ys.flatMap f) := by
  induction hp with
  | nil => exact .nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact .append_left (f x) ih
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact .append_right (l.flatMap f) List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem EdgeResCtxWF.empty {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (hnoPar : ∀ C ∈ Ω.abs, C.parents = []) :
    EdgeResCtxWF Ω ({} : EdgeResCtx ctx GF) := by
  refine ⟨hnd, EdgeResScoped.empty, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P _; refine ⟨List.nodup_nil, fun _ =>
      ⟨(fun h => by cases h), (fun ⟨C, hC, _, hmem⟩ => by rw [hnoPar C hC] at hmem; cases hmem)⟩⟩
  · intro _ _ _ hk; cases hk
  · have hnil : (Ω.abs.flatMap fun A => ({} : EdgeResCtx ctx GF).inWiresOf A.id) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro _ _; rfl
    rw [hnil]; simp
  · have hnil : (Ω.abs.flatMap fun A => ({} : EdgeResCtx ctx GF).outWiresOf A.id) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro _ _; rfl
    rw [hnil]; simp
  · intro _ _ _ _ p₁ hp₁; cases hp₁
  · intro _ _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem EdgeResCtxWF.abs_unique {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {ectx : EdgeResCtx ctx GF} (hwf : EdgeResCtxWF Ω ectx)
    {A B : RegionAbs} (hA : A ∈ Ω.abs) (hB : B ∈ Ω.abs) (hid : A.id = B.id) : A = B :=
  abs_eq_of_id_eq hwf.1 hA hB hid

theorem EdgeResCtxWF.consumers_eq_nil_of_no_child {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {ectx : EdgeResCtx ctx GF} (hwf : EdgeResCtxWF Ω ectx)
    {P : RegionAbs} (hP : P ∈ Ω.abs) (hno : ∀ C ∈ Ω.abs, P.id ∉ C.parents) :
    ectx.consumers P.id = [] := by
  cases h : ectx.consumers P.id with
  | nil => rfl
  | cons cid _ =>
    obtain ⟨C, hC, _, hmem⟩ := ((hwf.2.2.1 P hP).2 cid).mp (h ▸ .head _)
    exact absurd hmem (hno C hC)

theorem EdgeResCtxWF.perm {ctx : PolyTyCtx Eff krate fd}
    {Ω₁ Ω₂ : SymState} {ectx : EdgeResCtx ctx GF}
    (hperm : Ω₁.abs.Perm Ω₂.abs) (hwf : EdgeResCtxWF Ω₁ ectx) :
    EdgeResCtxWF Ω₂ ectx := by
  refine ⟨(hperm.map RegionAbs.id).nodup_iff.mp hwf.1, hwf.2.1, fun P hP => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ⟨hnd, hiff⟩ := hwf.2.2.1 P (hperm.symm.subset hP)
    refine ⟨hnd, fun cid => (hiff cid).trans ?_⟩
    exact ⟨fun ⟨C, hC, hid, hmem⟩ => ⟨C, hperm.subset hC, hid, hmem⟩,
           fun ⟨C, hC, hid, hmem⟩ => ⟨C, hperm.symm.subset hC, hid, hmem⟩⟩
  · intro P hP k hk
    have ⟨hk_t, hk_in, hk_out⟩ := hwf.2.2.2.1 P (hperm.symm.subset hP) k hk
    exact ⟨hk_t, fun B hB => hk_in B (hperm.symm.subset hB), fun B hB => hk_out B (hperm.symm.subset hB)⟩
  · exact ((dag_perm_flatMap (fun A => ectx.inWiresOf A.id) hperm).map Prod.fst).nodup_iff.mp hwf.2.2.2.2.1
  · exact ((dag_perm_flatMap (fun A => ectx.outWiresOf A.id) hperm).map Prod.fst).nodup_iff.mp hwf.2.2.2.2.2.1
  · intro A hA B hB p₁ hp₁ p₂ hp₂ heq
    exact hwf.2.2.2.2.2.2.1 A (hperm.symm.subset hA) B (hperm.symm.subset hB) p₁ hp₁ p₂ hp₂ heq
  · intro aid haid
    exact hwf.2.2.2.2.2.2.2 aid fun ⟨A, hA, hid⟩ => haid ⟨A, hperm.subset hA, hid⟩

theorem HandoffEdgesWF.nil {ctx : PolyTyCtx Eff krate fd} (Ω : SymState) :
    HandoffEdgesWF Ω ([] : List (HandoffEdge ctx GF)) := fun _ h => by cases h

theorem HandoffEdgesWF.append {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
    {e₁ e₂ : List (HandoffEdge ctx GF)}
    (h1 : HandoffEdgesWF Ω e₁) (h2 : HandoffEdgesWF Ω e₂) :
    HandoffEdgesWF Ω (e₁ ++ e₂) := fun e he =>
  (List.mem_append.mp he).elim (h1 e) (h2 e)

theorem HandoffEdgesWF.filter {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
    {edges : List (HandoffEdge ctx GF)} (p : HandoffEdge ctx GF → Bool)
    (hwf : HandoffEdgesWF Ω edges) :
    HandoffEdgesWF Ω (edges.filter p) := fun e he =>
  hwf e (List.mem_filter.mp he).1

theorem HandoffEdgesWF.perm {ctx : PolyTyCtx Eff krate fd}
    {Ω₁ Ω₂ : SymState} {edges : List (HandoffEdge ctx GF)}
    (hperm : Ω₁.abs.Perm Ω₂.abs) (hwf : HandoffEdgesWF Ω₁ edges) :
    HandoffEdgesWF Ω₂ edges := fun e he =>
  let ⟨hs, ⟨P, hP, hp⟩, ⟨C, hC, hc, hmem⟩⟩ := hwf e he
  ⟨hs, ⟨P, hperm.subset hP, hp⟩, ⟨C, hperm.subset hC, hc, hmem⟩⟩

end EdgeAndHandoffDefs

/-! ## Section 2: `OutputKeyDom` & Output-Domain Algebra -/

section OutputKeyDomAlgebra

variable {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
  {ctx : PolyTyCtx Eff krate fd}

/-- Output-domain scoping invariant for `m_out`:
    1. Every populated `.edge p c k` belongs to producer `A.id` (`p = A.id`).
    2. Every populated non-edge key belongs to `(absOutKeys A ++ outWires).map Prod.fst ++ retired`. -/
def OutputKeyDom (A : RegionAbs) (outWires : List (BackSlotKey × SymTy))
    (retired : List BackSlotKey) (m_out : SlotValMap ctx) : Prop :=
  (∀ p c k, (m_out (.edge p c k)).isSome = true → p = A.id) ∧
  (∀ k, (∀ p c i, k ≠ .edge p c i) → (m_out k).isSome = true →
    k ∈ (absOutKeys A ++ outWires).map Prod.fst ++ retired)

theorem OutputKeyDom_empty (A : RegionAbs) (outWires : List (BackSlotKey × SymTy))
    (retired : List BackSlotKey) :
    OutputKeyDom A outWires retired (SlotValMap.empty ctx) :=
  ⟨fun _ _ _ h => by simp [SlotValMap.empty] at h,
   fun _ _ h => by simp [SlotValMap.empty] at h⟩

theorem OutputKeyDom_insert {A : RegionAbs} {outWires : List (BackSlotKey × SymTy)}
    {retired : List BackSlotKey}
    {m : SlotValMap ctx} {k : BackSlotKey} (τ : SymTy) (a : ctx.carrier τ)
    (hedge : ∀ p c i, k = .edge p c i → p = A.id)
    (hnon : (∀ p c i, k ≠ .edge p c i) → k ∈ (absOutKeys A ++ outWires).map Prod.fst ++ retired)
    (hm : OutputKeyDom A outWires retired m) :
    OutputKeyDom A outWires retired (m.insert k τ a) := by
  refine ⟨fun p c i hs => ?_, fun k' hk' hs => ?_⟩
  · by_cases heq : .edge p c i = k
    · exact hedge p c i heq.symm
    · simp only [SlotValMap.insert, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hs
      exact hm.1 p c i hs
  · by_cases heq : k' = k
    · subst heq; exact hnon hk'
    · simp only [SlotValMap.insert, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hs
      exact hm.2 k' hk' hs

theorem OutputKeyDom_insert_nonEdge {A : RegionAbs} {outWires : List (BackSlotKey × SymTy)}
    {retired : List BackSlotKey}
    {m : SlotValMap ctx} {k : BackSlotKey} (τ : SymTy) (a : ctx.carrier τ)
    (hne : ∀ p c i, k ≠ .edge p c i)
    (hmem : k ∈ (absOutKeys A ++ outWires).map Prod.fst ++ retired)
    (hm : OutputKeyDom A outWires retired m) :
    OutputKeyDom A outWires retired (m.insert k τ a) :=
  OutputKeyDom_insert τ a (fun p c i hk => absurd hk (hne p c i)) (fun _ => hmem) hm

theorem OutputKeyDom_insert_edge {A : RegionAbs} {outWires : List (BackSlotKey × SymTy)}
    {retired : List BackSlotKey}
    {m : SlotValMap ctx} (c : AbsId) (i : Nat) (τ : SymTy) (a : ctx.carrier τ)
    (hm : OutputKeyDom A outWires retired m) :
    OutputKeyDom A outWires retired (m.insert (.edge A.id c i) τ a) :=
  OutputKeyDom_insert τ a (fun _ _ _ hk => by cases hk; rfl)
    (fun h => absurd rfl (h A.id c i)) hm

theorem OutputKeyDom_erase {A : RegionAbs} {outWires : List (BackSlotKey × SymTy)}
    {retired : List BackSlotKey}
    {m : SlotValMap ctx} (k : BackSlotKey) (hm : OutputKeyDom A outWires retired m) :
    OutputKeyDom A outWires retired (m.erase k) := by
  refine ⟨fun p c i hs => ?_, fun k' hk' hs => ?_⟩
  · by_cases heq : .edge p c i = k
    · simp [SlotValMap.erase, heq] at hs
    · simp only [SlotValMap.erase, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hs
      exact hm.1 p c i hs
  · by_cases heq : k' = k
    · simp [SlotValMap.erase, heq] at hs
    · simp only [SlotValMap.erase, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hs
      exact hm.2 k' hk' hs

theorem OutputKeyDom_none_of_not_mem {A : RegionAbs} {outWires : List (BackSlotKey × SymTy)}
    {retired : List BackSlotKey}
    {m : SlotValMap ctx} (hm : OutputKeyDom A outWires retired m) {k : BackSlotKey}
    (hne : ∀ p c i, k ≠ .edge p c i)
    (hnot : k ∉ (absOutKeys A ++ outWires).map Prod.fst ++ retired) :
    m k = none := by
  cases hmk : m k with
  | none => rfl
  | some _ =>
    exfalso; exact hnot (hm.2 k hne (by simp [hmk]))

theorem OutputKeyDom_edge_none_of_ne {A : RegionAbs} {outWires : List (BackSlotKey × SymTy)}
    {retired : List BackSlotKey}
    {m : SlotValMap ctx} (hm : OutputKeyDom A outWires retired m) {p c : AbsId} {k : Nat}
    (hne : p ≠ A.id) :
    m (.edge p c k) = none := by
  cases hmk : m (.edge p c k) with
  | none => rfl
  | some _ => exact absurd (hm.1 p c k (by simp [hmk])) hne

theorem OutputKeyDom_mono {A A' : RegionAbs} {w₁ w₂ : List (BackSlotKey × SymTy)}
    {ret₁ ret₂ : List BackSlotKey} {m : SlotValMap ctx}
    (hid : A'.id = A.id)
    (hsub : ∀ k ∈ (absOutKeys A ++ w₁).map Prod.fst ++ ret₁,
      k ∈ (absOutKeys A' ++ w₂).map Prod.fst ++ ret₂)
    (hm : OutputKeyDom A w₁ ret₁ m) :
    OutputKeyDom A' w₂ ret₂ m :=
  ⟨fun p c k hs => hid ▸ hm.1 p c k hs, fun k hk hs => hsub k (hm.2 k hk hs)⟩

theorem OutputKeyDom_mergeEdgeOut {A₁ A₂ A_merged : RegionAbs}
    {w₁ w₂ w_m : List (BackSlotKey × SymTy)} {ret₁ ret₂ ret_m : List BackSlotKey}
    {newId : AbsId} {m₁ m₂ : SlotValMap ctx}
    (keepNonEdge : BackSlotKey → Bool := fun _ => true)
    (hid : A_merged.id = newId)
    (hm₁ : OutputKeyDom A₁ w₁ ret₁ m₁) (hm₂ : OutputKeyDom A₂ w₂ ret₂ m₂)
    (hsub : ∀ k, (∀ p c i, k ≠ .edge p c i) → keepNonEdge k = true →
      (k ∈ (absOutKeys A₁ ++ w₁).map Prod.fst ++ ret₁ ∨
       k ∈ (absOutKeys A₂ ++ w₂).map Prod.fst ++ ret₂) →
      k ∈ (absOutKeys A_merged ++ w_m).map Prod.fst ++ ret_m) :
    OutputKeyDom A_merged w_m ret_m (SlotValMap.mergeEdgeOut A₁.id A₂.id newId m₁ m₂ keepNonEdge) := by
  refine ⟨fun p c i hs => ?_, fun k hk hs => ?_⟩
  · dsimp only [SlotValMap.mergeEdgeOut] at hs
    by_cases hp : (p == newId && c != A₁.id && c != A₂.id && c != newId) = true
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hp
      exact hid ▸ hp.1.1.1
    · simp [hp] at hs
  · rw [SlotValMap.mergeEdgeOut_nonEdge A₁.id A₂.id newId m₁ m₂ k hk keepNonEdge] at hs
    cases hkeep : keepNonEdge k
    · simp [hkeep] at hs
    · simp only [hkeep, ↓reduceIte] at hs
      dsimp only [SlotValMap.union] at hs
      cases h1 : m₁ k with
      | some _ => exact hsub k hk hkeep (Or.inl (hm₁.2 k hk (by simp [h1])))
      | none => rw [h1] at hs; exact hsub k hk hkeep (Or.inr (hm₂.2 k hk hs))

end OutputKeyDomAlgebra

/-! ## Section 3: `InterpAbsDagWand`, `OwnAbsDagEntry`, & `InterpAbsDag` -/

section CoherencePreds

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private def absProjEntryMentionsProj (σ : SymId) (r : RegionVar) (τ : SymTy) : AbsProjEntry → Prop
  | .projLoans σ' τ' rs | .projBorrows σ' τ' rs | .symProj σ' τ' rs _ =>
    σ' = σ ∧ r ∈ rs ∧ τ' = τ
  | _ => False

def SymStateHasSymBTy (Ω : SymState) (σ : SymId) (τ : SymTy) : Prop :=
  (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsSymBTy σ τ v) ∨
  (∃ u v, Ω.getAnon? u = some v ∧ symValContainsSymBTy σ τ v) ∨
  (∃ A ∈ Ω.abs, ∃ e ∈ A.entries,
    (∃ ℓ v, e = .borrowMut ℓ v ∧ symValContainsSymBTy σ τ v) ∨
    (∃ ℓ s, e = .loanShr ℓ s ∧ symValContainsSymBTy σ τ s))

def SymStateProjTyAt (Ω : SymState) (σ : SymId) (r : RegionVar) (τ : SymTy) : Prop :=
  (∃ A ∈ Ω.abs, ∃ e ∈ A.entries, absProjEntryMentionsProj σ r τ e) ∨
  (SymStateHasSymBTy Ω σ τ ∧ τ.containsRegion r = true)

/-- Any two projector entries in `Ω.abs` or `.symB σ τ_v` in `Ω` mentioning `(σ, r)`
    with `τ₁.eqUpToRegions τ₂ = true` agree on `τ.giveBackSlotTy? [r]`
    (`[P1-2]` / `[P1-B2(i)]`, `r`-unrestricted, `splitProjAdt`-compatible). -/
def ProjSlotTyCoherent (Ω : SymState) : Prop :=
  ∀ (σ : SymId) (r : RegionVar) (τ₁ τ₂ : SymTy),
    SymStateProjTyAt Ω σ r τ₁ → SymStateProjTyAt Ω σ r τ₂ →
    τ₁.eqUpToRegions τ₂ = true →
    τ₁.giveBackSlotTy? [r] = τ₂.giveBackSlotTy? [r]

theorem ProjSlotTyCoherent.perm {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons)
    (hperm : Ω₁.abs.Perm Ω₂.abs) (h : ProjSlotTyCoherent Ω₁) :
    ProjSlotTyCoherent Ω₂ := by
  have hmem : ∀ σ r τ, SymStateProjTyAt Ω₂ σ r τ → SymStateProjTyAt Ω₁ σ r τ := by
    intro σ r τ hp
    rcases hp with ⟨A, hA, e, he, hm⟩ | ⟨hb, hreg⟩
    · exact Or.inl ⟨A, hperm.symm.subset hA, e, he, hm⟩
    · refine Or.inr ⟨?_, hreg⟩
      rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
      · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
      · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
      · exact Or.inr (Or.inr ⟨A, hperm.symm.subset hA, e, he, hsub⟩)
  intro σ r τ₁ τ₂ h1 h2
  exact h σ r τ₁ τ₂ (hmem σ r τ₁ h1) (hmem σ r τ₂ h2)

/-- Occurrence predicate asserting `.loanMut ℓ ty` occurs inside `SymVal`. -/
inductive SymValHasLoanMutAt (ℓ : LLBC.Loan) (ty : SymTy) : SymVal → Prop where
  | loanMut : SymValHasLoanMutAt ℓ ty (.loanMut ℓ ty)
  | borrowMut {ℓ' inner} : SymValHasLoanMutAt ℓ ty inner → SymValHasLoanMutAt ℓ ty (.borrowMut ℓ' inner)
  | loanShr {ℓ' inner} : SymValHasLoanMutAt ℓ ty inner → SymValHasLoanMutAt ℓ ty (.loanShr ℓ' inner)
  | box {inner} : SymValHasLoanMutAt ℓ ty inner → SymValHasLoanMutAt ℓ ty (.box inner)
  | tuple {fs f} : f ∈ fs → SymValHasLoanMutAt ℓ ty f → SymValHasLoanMutAt ℓ ty (.tuple fs)
  | variant {tid vid d fs f} : f ∈ fs → SymValHasLoanMutAt ℓ ty f → SymValHasLoanMutAt ℓ ty (.variant tid vid d fs)
  | array {et es e} : e ∈ es → SymValHasLoanMutAt ℓ ty e → SymValHasLoanMutAt ℓ ty (.array et es)
  | slice {et es e} : e ∈ es → SymValHasLoanMutAt ℓ ty e → SymValHasLoanMutAt ℓ ty (.slice et es)

/-- Any `.loanMut ℓ ty` anywhere in `Ω` (`locals`, `anons`, or `abs` entries). -/
def hasLoanMutAt (Ω : SymState) (ℓ : LLBC.Loan) (ty : SymTy) : Prop :=
  (∃ x v, Ω.getLocal? x = some (.live v) ∧ SymValHasLoanMutAt ℓ ty v) ∨
  (∃ u v, Ω.getAnon? u = some v ∧ SymValHasLoanMutAt ℓ ty v) ∨
  (∃ A ∈ Ω.abs, ∃ e ∈ A.entries,
    e = .loanMut ℓ ty ∨
    (∃ ℓ' v, e = .borrowMut ℓ' v ∧ SymValHasLoanMutAt ℓ ty v) ∨
    (∃ ℓ' v, e = .loanShr ℓ' v ∧ SymValHasLoanMutAt ℓ ty v))

/-- Full-state mutable-loan compatibility invariant covering all `.loanMut ℓ ty` anywhere
    in `Ω` (`locals`, `anons`, and `abs`) together with `U`-pinned unsized `.slice` metadata. -/
def MutLoanSlotTyCoherent (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (U : LLBC.Loan → Option Nat) (Ω : SymState) : Prop :=
  ∀ A₁ ∈ Ω.abs, ∀ e₁ ∈ A₁.entries, ∀ ℓ v,
    e₁ = .borrowMut ℓ v → v.hasNoLoansOrBorrows = true →
    ∃ τ₂, v.absBorrowMutPointeeTy? = some τ₂ ∧
      loanMutEraseTyCompat Ω ℓ τ₂ = true ∧
      (∀ e_sl, ovsStripPatternsCore τ₂ = .slice e_sl → U (L ℓ) = none ∨
        ∃ len, U (L ℓ) = some len ∧
          ∀ H_elem, env.resolve? e_sl = some H_elem →
            (_root_.MiniRust.Ty.Array H_elem.semInterp.resolvedTy.ty (Int.ofNat len)).Wf T pc.env.prog) ∧
      (∀ ty, hasLoanMutAt Ω ℓ ty →
        (τ₂.eqUpToRegions ty = true ∧ τ₂.eraseSlotTy = ty.eraseSlotTy) ∨
        (∃ e₁ e₂ len, τ₂ = .slice e₁ ∧ ty = .array e₂ len ∧
          e₁.eqUpToRegions e₂ = true ∧ e₁.eraseSlotTy = e₂.eraseSlotTy ∧
          e₂.hasBorrows = false ∧ U (L ℓ) = some len))

theorem MutLoanSlotTyCoherent.perm {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons)
    (hperm : Ω₁.abs.Perm Ω₂.abs) (h : MutLoanSlotTyCoherent env L U Ω₁) :
    MutLoanSlotTyCoherent env L U Ω₂ := by
  have hhas : ∀ ℓ ty, hasLoanMutAt Ω₂ ℓ ty → hasLoanMutAt Ω₁ ℓ ty := fun ℓ ty hl => by
    rcases hl with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
    · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
    · exact Or.inr (Or.inr ⟨A, hperm.symm.subset hA, e, he, hsub⟩)
  intro A₁ hA₁ e₁ he₁ ℓ v he hv
  obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := h A₁ (hperm.symm.subset hA₁) e₁ he₁ ℓ v he hv
  refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty (hhas ℓ ty hty)⟩
  unfold loanMutEraseTyCompat at hcomp ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
  refine ⟨⟨?_, ?_⟩, fun A₂ hA₂ => hcomp.2 A₂ (hperm.symm.subset hA₂)⟩
  · simpa only [hloc] using hcomp.1.1
  · simpa only [hanon] using hcomp.1.2

theorem MutLoanSlotTyCoherent.congr_LU {env : HiTypeEnv T GF Eff pc}
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {U₁ U₂ : LLBC.Loan → Option Nat} {Ω : SymState}
    (hU : ∀ A ∈ Ω.abs, ∀ ℓ v τ, .borrowMut ℓ v ∈ A.entries → v.absBorrowMutPointeeTy? = some τ →
      (∃ e_sl, ovsStripPatternsCore τ = .slice e_sl) → U₁ (L₁ ℓ) = U₂ (L₂ ℓ))
    (h : MutLoanSlotTyCoherent env L₁ U₁ Ω) :
    MutLoanSlotTyCoherent env L₂ U₂ Ω := by
  intro A₁ hA₁ e₁ he₁ ℓ v he hv
  obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := h A₁ hA₁ e₁ he₁ ℓ v he hv
  refine ⟨τ₂, hpt, hcomp, ?_, ?_⟩
  · intro e_sl hsl
    have hUeq := hU A₁ hA₁ ℓ v τ₂ (he ▸ he₁) hpt ⟨e_sl, hsl⟩
    simpa only [← hUeq] using hwf_sl e_sl hsl
  · intro ty hty
    rcases hmatch ty hty with h1 | ⟨e₁', e₂', len, rfl, rfl, heq, her, hnb, hU_some⟩
    · exact Or.inl h1
    · have hUeq := hU A₁ hA₁ ℓ v (.slice e₁') (he ▸ he₁) hpt ⟨e₁', rfl⟩
      exact Or.inr ⟨e₁', e₂', len, rfl, rfl, heq, her, hnb, hUeq ▸ hU_some⟩

end CoherencePreds

section DagModel

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Single consuming-polarity `wpWith` backward-closure contract for `A : RegionAbs`. -/
noncomputable def InterpAbsDagWand {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat := fun _ => none)
    (ectx : EdgeResCtx ctx GF)
    (A : RegionAbs) (fs : List AbsEntryFrac) (back : LocalBackClosure ctx)
    (held : IProp GF)
    (extraIn extraOut : List (AbsId × (SlotValMap ctx → IProp GF))) : IProp GF :=
  iprop(
    ⌜A.entries.length = fs.length⌝ ∗
    ∀ (m_in : SlotValMap ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SlotValMap ctx → IProp GF),
      held -∗
      NaPool γt (↑unsyncN) -∗
      InterpAbsInEntries env ctx bridge L γt slotRes U m_in A.entries -∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) m_in -∗
      ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id m_in) -∗
      ([∗list] p ∈ extraIn, p.2 m_in) -∗
      Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (back m_in) Ψ -∗
      |={⊤}=> ∃ (m_out : SlotValMap ctx),
        ⌜OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out⌝ ∗
        NaPool γt (↑unsyncN) ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ∗
        WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) m_out ∗
        ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ∗
        ([∗list] p ∈ extraOut, p.2 m_out) ∗
        Ψ m_out)

/-- Per-abstraction ownership entry pairing existential `held` resource with `InterpAbsDagWand`. -/
noncomputable def OwnAbsDagEntry {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat := fun _ => none)
    (ectx : EdgeResCtx ctx GF)
    (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (A : RegionAbs) (fs : List AbsEntryFrac) : IProp GF :=
  iprop(∃ held : IProp GF,
    held ∗
    InterpAbsDagWand env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx
      A fs (env_exec.backs A.id) held (edgesExtraIn edges A.id) (edgesExtraOut edges A.id))

/-- Whole-DAG backward-closure invariant over `Ω.abs` (`F_abs : AbsId → List AbsEntryFrac`),
    bundling all Seam-2 coherence invariants (`[P1-2..P1-5]`, `[d1cdfc44]`, `HiEnvEraseCoherent`, `MutLoanSlotTyCoherent`). -/
noncomputable def InterpAbsDag {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat := fun _ => none)
    (ectx : EdgeResCtx ctx GF)
    (edges : List (HandoffEdge ctx GF)) (F_abs : AbsId → List AbsEntryFrac)
    (Ω : SymState) (env_exec : SymExecEnv ctx) : IProp GF :=
  iprop(
    ⌜EdgeResCtxWF Ω ectx ∧
     HandoffEdgesWF Ω edges ∧
     HiEnvEraseCoherent env ctx bridge ∧
     ProjSlotTyCoherent Ω ∧
     MutLoanSlotTyCoherent env L U Ω ∧
     SlotResEraseCoherent ctx slotRes L U (· ∈ Ω.allLoans) ∧
     (∀ aid, Ω.AbsIdFresh aid → env_exec.backs aid = fun _ => pure (SlotValMap.empty ctx)) ∧
     (∀ ℓ ∈ Ω.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) ∧
     (∀ A ∈ Ω.abs, ∀ o r τ,
       (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id →
       o ∈ env_exec.usedOrigins) ∧
     (∀ A ∈ Ω.abs, ∀ k ∈ ectx.retiredWires A.id, ∀ o r,
       (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env_exec.usedOrigins)⌝ ∗
    ([∗list] A ∈ Ω.abs,
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs A.id)))

/-! ### Separate Companion `OwnAbsShrEntry` / `InterpAbsShrDag` (`d1cdfc44` Compose `[P1-2]`) -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_bigSepL_congr {α : Type} {xs : List α} {Φ Ψ : α → IProp GF}
    (h : ∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) :
    ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x) := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans
      (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
    exact BI.sep_mono (h x (.head _)) (ih fun y hy => h y (.tail _ hy))

/-- Shared-borrow pin token bag required when releasing `.loanShr` entries inside `OwnAbsShrEntry`. -/
noncomputable def InterpAbsLoanShrIn
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (reqs : List (LLBC.Loan × Qp)) : IProp GF :=
  [∗list] p ∈ reqs,
    match S.get? (L p.1) with
    | some pin => pin.tokOf γt p.2 (L p.1)
    | none => iprop(emp)

@[simp] theorem InterpAbsLoanShrIn_nil
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) :
    InterpAbsLoanShrIn S L γt [] = iprop(emp) := by
  simp [InterpAbsLoanShrIn]

theorem InterpAbsLoanShrIn_cons
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (p : LLBC.Loan × Qp) (reqs : List (LLBC.Loan × Qp)) :
    InterpAbsLoanShrIn S L γt (p :: reqs) ⊣⊢@{IProp GF}
      (match S.get? (L p.1) with | some pin => pin.tokOf γt p.2 (L p.1) | none => iprop(emp)) ∗
        InterpAbsLoanShrIn S L γt reqs := by
  unfold InterpAbsLoanShrIn; exact BigSepL.bigSepL_cons (PROP := IProp GF)

theorem InterpAbsLoanShrIn_append
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (xs ys : List (LLBC.Loan × Qp)) :
    InterpAbsLoanShrIn S L γt (xs ++ ys) ⊣⊢@{IProp GF}
      InterpAbsLoanShrIn S L γt xs ∗ InterpAbsLoanShrIn S L γt ys :=
  BigSepL.bigSepL_append (PROP := IProp GF)

theorem InterpAbsLoanShrIn_congr_ctx
    {S₁ S₂ : ShrLoanPin T GF Eff pc} {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (reqs : List (LLBC.Loan × Qp))
    (hL : ∀ p ∈ reqs, L₁ p.1 = L₂ p.1)
    (hS : ∀ p ∈ reqs, S₁.get? (L₁ p.1) = S₂.get? (L₂ p.1)) :
    InterpAbsLoanShrIn S₁ L₁ γt reqs ⊣⊢@{IProp GF} InterpAbsLoanShrIn S₂ L₂ γt reqs := by
  induction reqs with
  | nil => simp only [InterpAbsLoanShrIn_nil]; exact .rfl
  | cons p reqs ih =>
    refine (InterpAbsLoanShrIn_cons S₁ L₁ γt p reqs).trans ?_
    refine .trans ?_ (InterpAbsLoanShrIn_cons S₂ L₂ γt p reqs).symm
    have hLhd := hL p (.head _)
    have hShd := hS p (.head _)
    rw [hShd, hLhd]
    exact BI.sep_congr .rfl (ih (fun q hq => hL q (.tail _ hq)) (fun q hq => hS q (.tail _ hq)))

/-- Per-abstraction companion shared-fraction entry (kept separate from `InterpAbsDagWand` so
    `canEnd = false` external abstractions never trap shared fractions across `MergeAbs`). -/
noncomputable def OwnAbsShrEntry
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (shrReqs : List (LLBC.Loan × Qp)) (A : RegionAbs) (fs : List AbsEntryFrac) : IProp GF :=
  match shrReqs with
  | [] => InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs
  | reqs =>
    iprop(NaPool γt (↑unsyncN) -∗
      InterpAbsLoanShrIn S L γt reqs -∗
      |={⊤}=> NaPool γt (↑unsyncN) ∗ InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs)

theorem OwnAbsShrEntry_nil
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (A : RegionAbs) (fs : List AbsEntryFrac) :
    OwnAbsShrEntry env L Γ Γ_symB S γt [] A fs =
      InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs := rfl

theorem OwnAbsShrEntry_fire
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (shrReqs : List (LLBC.Loan × Qp)) (A : RegionAbs) (fs : List AbsEntryFrac) :
    NaPool γt (↑unsyncN) -∗
    InterpAbsLoanShrIn S L γt shrReqs -∗
    OwnAbsShrEntry env L Γ Γ_symB S γt shrReqs A fs -∗
    |={⊤}=> NaPool γt (↑unsyncN) ∗ InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs := by
  cases shrReqs with
  | nil =>
    rw [OwnAbsShrEntry_nil]
    iintro Hpool _ Hent
    imodintro; iframe Hpool Hent
  | cons p reqs =>
    unfold OwnAbsShrEntry
    iintro Hpool Hreqs Hent
    ihave Hgo := Hent $$ Hpool Hreqs
    iexact Hgo

theorem OwnAbsShrEntry_congr_ctx
    (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) (shrReqs : List (LLBC.Loan × Qp))
    (A : RegionAbs) (fs : List AbsEntryFrac)
    (hL : ∀ e ∈ A.entries, ∀ ℓ, e.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ e ∈ A.entries, ∀ σ, e.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ e ∈ A.entries, ∀ σ, ovsAbsEntryContainsSymB e σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ e ∈ A.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB₁.get? σ = some entry →
      (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
      (∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) →
        Γ₁.get? σ' = Γ₂.get? σ') ∧
      (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true ∨
          entry.inner.containsLoanShr ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ e ∈ A.entries, ∀ ℓ, (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) →
      S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ))
    (hL_req : ∀ p ∈ shrReqs, L₁ p.1 = L₂ p.1)
    (hS_req : ∀ p ∈ shrReqs, S₁.get? (L₁ p.1) = S₂.get? (L₂ p.1)) :
    OwnAbsShrEntry env L₁ Γ₁ Γ_symB₁ S₁ γt shrReqs A fs ⊣⊢@{IProp GF}
      OwnAbsShrEntry env L₂ Γ₂ Γ_symB₂ S₂ γt shrReqs A fs := by
  have hent := InterpAbsEntriesF_congr_ctx env γt fs hL hΓ hΓ_symB hSymB_ext hS
  cases shrReqs with
  | nil => exact hent
  | cons p reqs =>
    have hreq := InterpAbsLoanShrIn_congr_ctx γt (p :: reqs) hL_req hS_req
    unfold OwnAbsShrEntry
    isplit <;> iintro H Hpool Hreqs
    · ihave Hreqs' := hreq.2 $$ Hreqs
      imod H $$ Hpool Hreqs' with ⟨Hpool', Hent'⟩
      imodintro; isplitl [Hpool']; · iexact Hpool'
      iapply hent.1; iexact Hent'
    · ihave Hreqs' := hreq.1 $$ Hreqs
      imod H $$ Hpool Hreqs' with ⟨Hpool', Hent'⟩
      imodintro; isplitl [Hpool']; · iexact Hpool'
      iapply hent.2; iexact Hent'

theorem OwnAbsShrEntry_entries_perm
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (shrReqs : List (LLBC.Loan × Qp)) {A A' : RegionAbs} {fs fs' : List AbsEntryFrac}
    (hlen_e : A.entries.length = A'.entries.length) (hlen_f : fs.length = fs'.length)
    (hp_zip : (A.entries.zip fs).Perm (A'.entries.zip fs')) :
    OwnAbsShrEntry env L Γ Γ_symB S γt shrReqs A fs ⊣⊢@{IProp GF}
      OwnAbsShrEntry env L Γ Γ_symB S γt shrReqs A' fs' := by
  have hent : InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs ⊣⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt A'.entries fs' := by
    unfold InterpAbsEntriesF
    exact BI.sep_congr (by rw [hlen_e, hlen_f]; exact .rfl) (BigSepL.bigSepL_perm hp_zip)
  cases shrReqs with
  | nil => exact hent
  | cons p reqs =>
    unfold OwnAbsShrEntry
    isplit <;> iintro H Hpool Hreqs
    · imod H $$ Hpool Hreqs with ⟨Hpool', Hent'⟩
      imodintro; isplitl [Hpool']; · iexact Hpool'
      iapply hent.1; iexact Hent'
    · imod H $$ Hpool Hreqs with ⟨Hpool', Hent'⟩
      imodintro; isplitl [Hpool']; · iexact Hpool'
      iapply hent.2; iexact Hent'

/-- Whole-DAG companion invariant over shared-fraction witness maps `F_abs` and `shrReqs`. -/
noncomputable def InterpAbsShrDag
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (shrReqs : AbsId → List (LLBC.Loan × Qp))
    (F_abs : AbsId → List AbsEntryFrac) (Ω : SymState) : IProp GF :=
  iprop(
    ⌜((Ω.abs.flatMap fun A => shrReqs A.id).map Prod.fst).Nodup ∧
     (∀ A ∈ Ω.abs, ∀ p ∈ shrReqs A.id, ∃ snap, .loanShr p.1 snap ∈ A.entries) ∧
     (∀ aid, Ω.AbsIdFresh aid → shrReqs aid = [])⌝ ∗
    ([∗list] A ∈ Ω.abs, OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs A.id) A (F_abs A.id)))

theorem InterpAbsShrDag_empty
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (F_abs : AbsId → List AbsEntryFrac) {Ω : SymState} (hnil : Ω.abs = []) :
    ⊢@{IProp GF} InterpAbsShrDag env L Γ Γ_symB S γt (fun _ => []) F_abs Ω := by
  unfold InterpAbsShrDag
  isplitr
  · ipureintro; rw [hnil]; simp
  · rw [hnil]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial

theorem InterpAbsShrDag_absPerm
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω₁ Ω₂ : SymState} (hperm : Ω₁.abs.Perm Ω₂.abs) :
    InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω₁ ⊢@{IProp GF}
      InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω₂ := by
  unfold InterpAbsShrDag
  iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩
  isplitr
  · ipureintro
    refine ⟨((dag_perm_flatMap (fun A => shrReqs A.id) hperm).map Prod.fst).nodup_iff.mp hnd,
      fun A hA => hmem A (hperm.symm.subset hA),
      fun aid haid => hfr aid fun ⟨A, hA, hid⟩ => haid ⟨A, hperm.subset hA, hid⟩⟩
  · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).1; iexact Hlist

theorem InterpAbsShrDag_congr_ctx
    {env : HiTypeEnv T GF Eff pc}
    {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc) (Γ_symB₁ Γ_symB₂ : SymBValEnv)
    (S₁ S₂ : ShrLoanPin T GF Eff pc) {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState}
    (hL : ∀ ℓ ∈ Ω.allLoans, L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ, e.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB₁.get? σ = some entry →
      (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
      (∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) →
        Γ₁.get? σ' = Γ₂.get? σ') ∧
      (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true ∨
          entry.inner.containsLoanShr ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ,
      (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) →
      S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) :
    InterpAbsShrDag env L₁ Γ₁ Γ_symB₁ S₁ γt shrReqs F_abs Ω ⊣⊢@{IProp GF}
      InterpAbsShrDag env L₂ Γ₂ Γ_symB₂ S₂ γt shrReqs F_abs Ω := by
  have hdir : ∀ (La Lb : LLBC.Loan → LLBC.Loan) (Γa Γb : SymValTypedEnv T GF Eff pc)
      (Γba Γbb : SymBValEnv) (Sa Sb : ShrLoanPin T GF Eff pc),
      (∀ ℓ ∈ Ω.allLoans, La ℓ = Lb ℓ) →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ, e.containsSym σ = true → Γa.get? σ = Γb.get? σ) →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ, ovsAbsEntryContainsSymB e σ = true → Γba.get? σ = Γbb.get? σ) →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
        Γba.get? σ = some entry →
        (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) → La ℓ = Lb ℓ) ∧
        (∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) →
          Γa.get? σ' = Γb.get? σ') ∧
        (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true ∨
            entry.inner.containsLoanShr ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) →
          Sa.get? (La ℓ) = Sb.get? (Lb ℓ))) →
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ,
        (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) →
        Sa.get? (La ℓ) = Sb.get? (Lb ℓ)) →
      InterpAbsShrDag env La Γa Γba Sa γt shrReqs F_abs Ω ⊢@{IProp GF}
        InterpAbsShrDag env Lb Γb Γbb Sb γt shrReqs F_abs Ω := by
    intro La Lb Γa Γb Γba Γbb Sa Sb hLab hΓab hΓbab hExtab hSab
    unfold InterpAbsShrDag
    iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩
    isplitr; · ipureintro; exact ⟨hnd, hmem, hfr⟩
    have hcongr : ∀ A ∈ Ω.abs,
        OwnAbsShrEntry env La Γa Γba Sa γt (shrReqs A.id) A (F_abs A.id) ⊢@{IProp GF}
          OwnAbsShrEntry env Lb Γb Γbb Sb γt (shrReqs A.id) A (F_abs A.id) := fun A hA => by
      refine (OwnAbsShrEntry_congr_ctx env γt (shrReqs A.id) A (F_abs A.id)
        (fun e he ℓ hcl => hLab ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr
          (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hcl⟩⟩)))))
        (hΓab A hA) (hΓbab A hA) (hExtab A hA) (hSab A hA)
        (fun p hp => by
          obtain ⟨snap, hsn⟩ := hmem A hA p hp
          exact hLab p.1 ((mem_allLoans_iff_containsLoan Ω p.1).mpr
            (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr p.1 snap, hsn, by simp [AbsProjEntry.containsLoan]⟩⟩)))))
        (fun p hp => by
          obtain ⟨snap, hsn⟩ := hmem A hA p hp
          exact hSab A hA (.loanShr p.1 snap) hsn p.1 (Or.inl (by simp [AbsProjEntry.containsLoanShr])))).1
    iapply (dag_bigSepL_congr hcongr)
    iexact Hlist
  exact ⟨hdir L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ hL hΓ hΓ_symB hSymB_ext hS,
    hdir L₂ L₁ Γ₂ Γ₁ Γ_symB₂ Γ_symB₁ S₂ S₁
      (fun ℓ hℓ => (hL ℓ hℓ).symm)
      (fun A hA e he σ hs => (hΓ A hA e he σ hs).symm)
      (fun A hA e he σ hs => (hΓ_symB A hA e he σ hs).symm)
      (fun A hA e he σ entry hs hget₂ => by
        have hget₁ : Γ_symB₁.get? σ = some entry := (hΓ_symB A hA e he σ hs).symm ▸ hget₂
        have hext := hSymB_ext A hA e he σ entry hs hget₁
        exact ⟨fun ℓ h => (hext.1 ℓ h).symm, fun σ' h => (hext.2.1 σ' h).symm, fun ℓ h => (hext.2.2 ℓ h).symm⟩)
      (fun A hA e he ℓ h => (hS A hA e he ℓ h).symm)⟩

/-! ## Section 4: Structural, Congruence, Permutation, & Focusing Lemmas -/

theorem WireSlotBag_inWiresOf_congr_loan_U {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U₁ U₂ : LLBC.Loan → Option Nat} (ectx : EdgeResCtx ctx GF)
    (aid : AbsId) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L₁ γt slotRes U₁ (ectx.inWiresOf aid) m ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L₂ γt slotRes U₂ (ectx.inWiresOf aid) m := by
  refine WireSlotBag_congr_loan_U env ctx bridge γt slotRes (ectx.inWiresOf aid) m ?_ ?_
  · intro p hp ℓ hk
    simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hk
  · intro p hp ℓ hk
    simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hk

theorem WireSlotBag_inWiresOf_congr_loan {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat} (ectx : EdgeResCtx ctx GF)
    (aid : AbsId) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L₁ γt slotRes U (ectx.inWiresOf aid) m ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L₂ γt slotRes U (ectx.inWiresOf aid) m :=
  WireSlotBag_inWiresOf_congr_loan_U env ctx bridge γt slotRes ectx aid m

theorem WireSlotBag_outWiresOf_congr_loan_U {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U₁ U₂ : LLBC.Loan → Option Nat} (ectx : EdgeResCtx ctx GF)
    (aid : AbsId) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L₁ γt slotRes U₁ (ectx.outWiresOf aid) m ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L₂ γt slotRes U₂ (ectx.outWiresOf aid) m := by
  refine WireSlotBag_congr_loan_U env ctx bridge γt slotRes (ectx.outWiresOf aid) m ?_ ?_
  · intro p hp ℓ hk
    simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hk
  · intro p hp ℓ hk
    simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hk

theorem WireSlotBag_outWiresOf_congr_loan {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat} (ectx : EdgeResCtx ctx GF)
    (aid : AbsId) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L₁ γt slotRes U (ectx.outWiresOf aid) m ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L₂ γt slotRes U (ectx.outWiresOf aid) m :=
  WireSlotBag_outWiresOf_congr_loan_U env ctx bridge γt slotRes ectx aid m

theorem WireSlotBag_congr_slotRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    (ks : List (BackSlotKey × SymTy)) (m : SlotValMap ctx)
    (hslot : ∀ p ∈ ks, ∀ a : ctx.carrier p.2,
      slotRes₁ p.1 p.2 a ⊣⊢@{IProp GF} slotRes₂ p.1 p.2 a) :
    WireSlotBag env ctx bridge L γt slotRes₁ U ks m ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes₂ U ks m := by
  induction ks with
  | nil => simp only [WireSlotBag_nil]; exact .rfl
  | cons p ks ih =>
    refine (WireSlotBag_cons env ctx bridge L γt slotRes₁ p ks m).trans ?_
    refine .trans ?_ (WireSlotBag_cons env ctx bridge L γt slotRes₂ p ks m).symm
    have hhd : SlotResEntry env ctx bridge L γt slotRes₁ U p.1 p.2 m ⊣⊢@{IProp GF}
        SlotResEntry env ctx bridge L γt slotRes₂ U p.1 p.2 m := by
      rcases p with ⟨k, τ⟩
      dsimp only at *
      have hp := hslot (k, τ) (.head _)
      dsimp only at hp
      unfold SlotResEntry LoanMutSlotPayload
      cases k with
      | loan ℓ =>
        dsimp only
        split
        · exact .rfl
        · isplit
          · iintro ⟨%a, %hg, %hlg, Hpay⟩; iexists a
            isplitr; · { ipureintro; exact hg }
            isplitr; · { ipureintro; exact hlg }
            iapply (hp a).1; iexact Hpay
          · iintro ⟨%a, %hg, %hlg, Hpay⟩; iexists a
            isplitr; · { ipureintro; exact hg }
            isplitr; · { ipureintro; exact hlg }
            iapply (hp a).2; iexact Hpay
      | _ =>
        isplit
        · iintro ⟨%a, %hg, Hpay⟩; iexists a; isplitr; · { ipureintro; exact hg }; iapply (hp a).1; iexact Hpay
        · iintro ⟨%a, %hg, Hpay⟩; iexists a; isplitr; · { ipureintro; exact hg }; iapply (hp a).2; iexact Hpay
    exact BI.sep_congr hhd (ih fun q hq => hslot q (.tail _ hq))

theorem InterpAbsDagWand_weaken_held {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {A : RegionAbs} {fs : List AbsEntryFrac} {back : LocalBackClosure ctx}
    {held held' : IProp GF}
    {extraIn extraOut : List (AbsId × (SlotValMap ctx → IProp GF))} :
    (held' -∗ held) -∗
    InterpAbsDagWand env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx
      A fs back held extraIn extraOut -∗
    InterpAbsDagWand env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx
      A fs back held' extraIn extraOut := by
  unfold InterpAbsDagWand
  iintro Hw ⟨%hlen, Hwand⟩
  isplitr; · ipureintro; exact hlen
  iintro %m_in %TermPost %Ψ Hheld' Hpool Hin Hwin Hpar HexIn Hwp
  ihave Hheld := Hw $$ Hheld'
  ihave Hout := Hwand $$ %m_in %TermPost %Ψ Hheld Hpool Hin Hwin Hpar HexIn Hwp
  iexact Hout

theorem OwnAbsDagEntry_frame_held {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx ectx' : EdgeResCtx ctx GF}
    {env_exec env_exec' : SymExecEnv ctx} {edges edges' : List (HandoffEdge ctx GF)}
    {A A' : RegionAbs} {fs fs' : List AbsEntryFrac}
    (P : IProp GF)
    (hw : ∀ held : IProp GF,
      InterpAbsDagWand env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx
        A fs (env_exec.backs A.id) held (edgesExtraIn edges A.id) (edgesExtraOut edges A.id) -∗
      InterpAbsDagWand env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx'
        A' fs' (env_exec'.backs A'.id) iprop(P ∗ held)
        (edgesExtraIn edges' A'.id) (edgesExtraOut edges' A'.id)) :
    P -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env_exec' edges' A' fs' := by
  unfold OwnAbsDagEntry
  iintro HP ⟨%held, Hheld, Hwand⟩
  let held' : IProp GF := iprop(P ∗ held)
  iexists held'
  isplitl [HP Hheld]; · dsimp only [held']; iframe HP Hheld
  ihave Hw' := hw held $$ Hwand
  iexact Hw'

theorem OwnAbsDagEntry_congr_back {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env₁ env₂ : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs : List AbsEntryFrac}
    (hback : env₁.backs A.id = env₂.backs A.id) :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₁ edges A fs ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₂ edges A fs := by
  unfold OwnAbsDagEntry InterpAbsDagWand
  rw [hback]

theorem OwnAbsDagEntry_congr_back_iff {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env₁ env₂ : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs : List AbsEntryFrac}
    (hback : env₁.backs A.id = env₂.backs A.id) :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₁ edges A fs ⊣⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₂ edges A fs :=
  ⟨OwnAbsDagEntry_congr_back hback, OwnAbsDagEntry_congr_back hback.symm⟩

theorem OwnAbsDagEntry_congr_loan_U {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U₁ U₂ : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs : List AbsEntryFrac}
    (hLin : ∀ ℓ ty, AbsProjEntry.loanMut ℓ ty ∈ A.entries → L₁ ℓ = L₂ ℓ)
    (hLout : ∀ ℓ v, AbsProjEntry.borrowMut ℓ v ∈ A.entries → L₁ ℓ = L₂ ℓ)
    (hUin : ∀ ℓ ty, AbsProjEntry.loanMut ℓ ty ∈ A.entries →
      (∃ e_sl, ovsStripPatternsCore ty = .slice e_sl) → U₁ (L₁ ℓ) = U₂ (L₂ ℓ))
    (hUout : ∀ ℓ v τ, AbsProjEntry.borrowMut ℓ v ∈ A.entries → v.absBorrowMutPointeeTy? = some τ →
      (∃ e_sl, ovsStripPatternsCore τ = .slice e_sl) → U₁ (L₁ ℓ) = U₂ (L₂ ℓ)) :
    OwnAbsDagEntry env ctx bridge MSpecs L₁ Γ Γ_symB S γt slotRes U₁ ectx env_exec edges A fs ⊣⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L₂ Γ Γ_symB S γt slotRes U₂ ectx env_exec edges A fs := by
  have h1 : ∀ m_in, InterpAbsInEntries env ctx bridge L₁ γt slotRes U₁ m_in A.entries ⊣⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L₂ γt slotRes U₂ m_in A.entries := fun m_in =>
    InterpAbsInEntries_congr_loan_U env ctx bridge γt slotRes m_in A.entries hLin hUin
  have h2 : ∀ m_out, A.entries.length = fs.length →
      InterpAbsOutEntries env ctx bridge L₁ Γ Γ_symB S γt slotRes U₁ m_out A.entries fs ⊣⊢@{IProp GF}
        InterpAbsOutEntries env ctx bridge L₂ Γ Γ_symB S γt slotRes U₂ m_out A.entries fs := fun m_out hlen =>
    InterpAbsOutEntries_congr_loan_U env ctx bridge Γ Γ_symB S γt slotRes m_out A.entries fs hlen hLout hUout
  have h3 : ∀ m_in, WireSlotBag env ctx bridge L₁ γt slotRes U₁ (ectx.inWiresOf A.id) m_in ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L₂ γt slotRes U₂ (ectx.inWiresOf A.id) m_in := fun m_in =>
    WireSlotBag_inWiresOf_congr_loan_U env ctx bridge γt slotRes ectx A.id m_in
  have h4 : ∀ m_out, WireSlotBag env ctx bridge L₁ γt slotRes U₁ (ectx.outWiresOf A.id) m_out ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L₂ γt slotRes U₂ (ectx.outWiresOf A.id) m_out := fun m_out =>
    WireSlotBag_outWiresOf_congr_loan_U env ctx bridge γt slotRes ectx A.id m_out
  unfold OwnAbsDagEntry InterpAbsDagWand
  have hdir : ∀ (La Lb : LLBC.Loan → LLBC.Loan) (Ua Ub : LLBC.Loan → Option Nat),
      (∀ m, InterpAbsInEntries env ctx bridge Lb γt slotRes Ub m A.entries ⊢@{IProp GF}
        InterpAbsInEntries env ctx bridge La γt slotRes Ua m A.entries) →
      (A.entries.length = fs.length → ∀ m,
        InterpAbsOutEntries env ctx bridge La Γ Γ_symB S γt slotRes Ua m A.entries fs ⊢@{IProp GF}
          InterpAbsOutEntries env ctx bridge Lb Γ Γ_symB S γt slotRes Ub m A.entries fs) →
      (∀ m, WireSlotBag env ctx bridge Lb γt slotRes Ub (ectx.inWiresOf A.id) m ⊢@{IProp GF}
        WireSlotBag env ctx bridge La γt slotRes Ua (ectx.inWiresOf A.id) m) →
      (∀ m, WireSlotBag env ctx bridge La γt slotRes Ua (ectx.outWiresOf A.id) m ⊢@{IProp GF}
        WireSlotBag env ctx bridge Lb γt slotRes Ub (ectx.outWiresOf A.id) m) →
      iprop(∃ held : IProp GF, held ∗ ⌜A.entries.length = fs.length⌝ ∗
        ∀ m_in TermPost Ψ, held -∗ NaPool γt (↑unsyncN) -∗
          InterpAbsInEntries env ctx bridge La γt slotRes Ua m_in A.entries -∗
          WireSlotBag env ctx bridge La γt slotRes Ua (ectx.inWiresOf A.id) m_in -∗
          ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id m_in) -∗
          ([∗list] p ∈ edgesExtraIn edges A.id, p.2 m_in) -∗
          Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (env_exec.backs A.id m_in) Ψ -∗
          |={⊤}=> ∃ m_out, ⌜OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out⌝ ∗
            NaPool γt (↑unsyncN) ∗
            InterpAbsOutEntries env ctx bridge La Γ Γ_symB S γt slotRes Ua m_out A.entries fs ∗
            WireSlotBag env ctx bridge La γt slotRes Ua (ectx.outWiresOf A.id) m_out ∗
            ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ∗
            ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out) ∗ Ψ m_out) ⊢@{IProp GF}
      iprop(∃ held : IProp GF, held ∗ ⌜A.entries.length = fs.length⌝ ∗
        ∀ m_in TermPost Ψ, held -∗ NaPool γt (↑unsyncN) -∗
          InterpAbsInEntries env ctx bridge Lb γt slotRes Ub m_in A.entries -∗
          WireSlotBag env ctx bridge Lb γt slotRes Ub (ectx.inWiresOf A.id) m_in -∗
          ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id m_in) -∗
          ([∗list] p ∈ edgesExtraIn edges A.id, p.2 m_in) -∗
          Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (env_exec.backs A.id m_in) Ψ -∗
          |={⊤}=> ∃ m_out, ⌜OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out⌝ ∗
            NaPool γt (↑unsyncN) ∗
            InterpAbsOutEntries env ctx bridge Lb Γ Γ_symB S γt slotRes Ub m_out A.entries fs ∗
            WireSlotBag env ctx bridge Lb γt slotRes Ub (ectx.outWiresOf A.id) m_out ∗
            ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ∗
            ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out) ∗ Ψ m_out) := by
    intro La Lb Ua Ub ha hb hc hd
    iintro ⟨%held, Hh, %hl, Hw⟩
    iexists held; isplitl [Hh]; · iexact Hh
    isplitr; · ipureintro; exact hl
    iintro %m_in %TermPost %Ψ Hh' Hpool Hin Hwin Hpar HexIn Hwp
    ihave Hin' := ha m_in $$ Hin
    ihave Hwin' := hc m_in $$ Hwin
    imod Hw $$ %m_in %TermPost %Ψ Hh' Hpool Hin' Hwin' Hpar HexIn Hwp with
      ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hψ⟩
    imodintro; iexists m_out
    isplitr; · ipureintro; exact hdom
    iframe Hpool' Hcons HexOut Hψ
    isplitl [Hout]; · iapply (hb hl m_out); iexact Hout
    · iapply hd; iexact Hwout
  exact ⟨hdir L₁ L₂ U₁ U₂ (fun m => (h1 m).2) (fun hl m => (h2 m hl).1) (fun m => (h3 m).2) (fun m => (h4 m).1),
         hdir L₂ L₁ U₂ U₁ (fun m => (h1 m).1) (fun hl m => (h2 m hl).2) (fun m => (h3 m).1) (fun m => (h4 m).2)⟩

theorem OwnAbsDagEntry_congr_loan {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs : List AbsEntryFrac}
    (hLin : ∀ ℓ ty, AbsProjEntry.loanMut ℓ ty ∈ A.entries → L₁ ℓ = L₂ ℓ)
    (hLout : ∀ ℓ v, AbsProjEntry.borrowMut ℓ v ∈ A.entries → L₁ ℓ = L₂ ℓ) :
    OwnAbsDagEntry env ctx bridge MSpecs L₁ Γ Γ_symB S γt slotRes U ectx env_exec edges A fs ⊣⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L₂ Γ Γ_symB S γt slotRes U ectx env_exec edges A fs :=
  OwnAbsDagEntry_congr_loan_U hLin hLout
    (fun ℓ ty he _ => congrArg U (hLin ℓ ty he))
    (fun ℓ v _ he _ _ => congrArg U (hLout ℓ v he))

theorem OwnAbsDagEntry_congr_ctx {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc} {Γ_symB₁ Γ_symB₂ : SymBValEnv}
    {S₁ S₂ : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U₁ U₂ : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs : List AbsEntryFrac}
    (hLin : ∀ ℓ ty, AbsProjEntry.loanMut ℓ ty ∈ A.entries → L₁ ℓ = L₂ ℓ)
    (hLout : ∀ ℓ v, AbsProjEntry.borrowMut ℓ v ∈ A.entries → L₁ ℓ = L₂ ℓ)
    (hUin : ∀ ℓ ty, AbsProjEntry.loanMut ℓ ty ∈ A.entries →
      (∃ e_sl, ovsStripPatternsCore ty = .slice e_sl) → U₁ (L₁ ℓ) = U₂ (L₂ ℓ))
    (hUout : ∀ ℓ v τ, AbsProjEntry.borrowMut ℓ v ∈ A.entries → v.absBorrowMutPointeeTy? = some τ →
      (∃ e_sl, ovsStripPatternsCore τ = .slice e_sl) → U₁ (L₁ ℓ) = U₂ (L₂ ℓ)) :
    OwnAbsDagEntry env ctx bridge MSpecs L₁ Γ₁ Γ_symB₁ S₁ γt slotRes U₁ ectx env_exec edges A fs ⊣⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L₂ Γ₂ Γ_symB₂ S₂ γt slotRes U₂ ectx env_exec edges A fs := by
  have heq :
      OwnAbsDagEntry env ctx bridge MSpecs L₂ Γ₁ Γ_symB₁ S₁ γt slotRes U₂ ectx env_exec edges A fs =
        OwnAbsDagEntry env ctx bridge MSpecs L₂ Γ₂ Γ_symB₂ S₂ γt slotRes U₂ ectx env_exec edges A fs := by
    unfold OwnAbsDagEntry InterpAbsDagWand InterpAbsOutEntries InterpAbsOutEntry
    rfl
  rw [← heq]
  exact OwnAbsDagEntry_congr_loan_U hLin hLout hUin hUout

private theorem dag_interpAbsOutEntries_congr_len {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    (m : SlotValMap ctx) :
    ∀ (es : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac),
      fs₁.length = fs₂.length →
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m es fs₁ ⊣⊢@{IProp GF}
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m es fs₂
  | [], [], [], _ => (InterpAbsOutEntries_nil ..).trans (InterpAbsOutEntries_nil ..).symm
  | [], _ :: _, [], h | [], [], _ :: _, h => by simp at h
  | [], _ :: _, _ :: _, _ => by
    unfold InterpAbsOutEntries; isplit <;> iintro ⟨%hl, _⟩ <;> simp at hl
  | _ :: _, [], [], _ => by
    unfold InterpAbsOutEntries; isplit <;> iintro ⟨%hl, _⟩ <;> simp at hl
  | _ :: _, _ :: _, [], h | _ :: _, [], _ :: _, h => by simp at h
  | e :: es, f₁ :: fs₁, f₂ :: fs₂, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    refine (InterpAbsOutEntries_cons ..).trans ?_
    refine .trans ?_ (InterpAbsOutEntries_cons ..).symm
    have heq : InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes U m e f₁ =
        InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes U m e f₂ := by
      unfold InterpAbsOutEntry; rfl
    rw [heq]
    exact BI.sep_congr .rfl (dag_interpAbsOutEntries_congr_len m es fs₁ fs₂ h)

theorem OwnAbsDagEntry_congr_F_len {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs₁ fs₂ : List AbsEntryFrac}
    (hlen : fs₁.length = fs₂.length) :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs₁ ⊣⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs₂ := by
  have hdir : ∀ (fa fb : List AbsEntryFrac), fa.length = fb.length →
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fa ⊢@{IProp GF}
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fb := by
    intro fa fb hfab
    unfold OwnAbsDagEntry InterpAbsDagWand
    iintro ⟨%held, Hh, %hl, Hw⟩
    iexists held; isplitl [Hh]; · iexact Hh
    isplitr; · ipureintro; exact hl.trans hfab
    iintro %m_in %TermPost %Ψ Hh' Hpool Hin Hwin Hpar HexIn Hwp
    imod Hw $$ %m_in %TermPost %Ψ Hh' Hpool Hin Hwin Hpar HexIn Hwp with
      ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hψ⟩
    imodintro; iexists m_out
    isplitr; · ipureintro; exact hdom
    iframe Hpool' Hwout Hcons HexOut Hψ
    iapply (dag_interpAbsOutEntries_congr_len m_out A.entries fa fb hfab).1
    iexact Hout
  exact ⟨hdir fs₁ fs₂ hlen, hdir fs₂ fs₁ hlen.symm⟩

theorem OwnAbsDagEntry_congr_slotRes {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes₁ slotRes₂ : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs : List AbsEntryFrac}
    (hslot : ∀ p ∈ absInKeys A ++ ectx.inWiresOf A.id ++ absOutKeys A ++ ectx.outWiresOf A.id,
      ∀ a : ctx.carrier p.2, slotRes₁ p.1 p.2 a ⊣⊢@{IProp GF} slotRes₂ p.1 p.2 a) :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₁ U ectx env_exec edges A fs ⊣⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₂ U ectx env_exec edges A fs := by
  have hsub1 : ∀ p ∈ absInKeys A, ∀ a : ctx.carrier p.2,
      slotRes₁ p.1 p.2 a ⊣⊢@{IProp GF} slotRes₂ p.1 p.2 a := fun p hp =>
    hslot p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp)))
  have hsub2 : ∀ p ∈ ectx.inWiresOf A.id, ∀ a : ctx.carrier p.2,
      slotRes₁ p.1 p.2 a ⊣⊢@{IProp GF} slotRes₂ p.1 p.2 a := fun p hp =>
    hslot p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)))
  have hsub3 : ∀ p ∈ absOutKeys A, ∀ a : ctx.carrier p.2,
      slotRes₁ p.1 p.2 a ⊣⊢@{IProp GF} slotRes₂ p.1 p.2 a := fun p hp =>
    hslot p (List.mem_append_left _ (List.mem_append_right _ hp))
  have hsub4 : ∀ p ∈ ectx.outWiresOf A.id, ∀ a : ctx.carrier p.2,
      slotRes₁ p.1 p.2 a ⊣⊢@{IProp GF} slotRes₂ p.1 p.2 a := fun p hp =>
    hslot p (List.mem_append_right _ hp)
  have h1 : ∀ m, InterpAbsInEntries env ctx bridge L γt slotRes₁ U m A.entries ⊣⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes₂ U m A.entries := fun m =>
    (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes₁ m A.entries).trans
      ((WireSlotBag_congr_slotRes env ctx bridge L γt (absInKeys A) m hsub1).trans
        (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes₂ m A.entries).symm)
  have h2 : ∀ m, A.entries.length = fs.length →
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes₁ U m A.entries fs ⊣⊢@{IProp GF}
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes₂ U m A.entries fs := fun m hlen =>
    (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes₁ m A.entries fs hlen).trans
      ((WireSlotBag_congr_slotRes env ctx bridge L γt (absOutKeys A) m hsub3).trans
        (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes₂ m A.entries fs hlen).symm)
  have h3 : ∀ m, WireSlotBag env ctx bridge L γt slotRes₁ U (ectx.inWiresOf A.id) m ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes₂ U (ectx.inWiresOf A.id) m := fun m =>
    WireSlotBag_congr_slotRes env ctx bridge L γt (ectx.inWiresOf A.id) m hsub2
  have h4 : ∀ m, WireSlotBag env ctx bridge L γt slotRes₁ U (ectx.outWiresOf A.id) m ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes₂ U (ectx.outWiresOf A.id) m := fun m =>
    WireSlotBag_congr_slotRes env ctx bridge L γt (ectx.outWiresOf A.id) m hsub4
  unfold OwnAbsDagEntry InterpAbsDagWand
  have hdir : ∀ (srA srB : SlotResMap ctx GF),
      (∀ m, InterpAbsInEntries env ctx bridge L γt srB U m A.entries ⊢@{IProp GF}
        InterpAbsInEntries env ctx bridge L γt srA U m A.entries) →
      (A.entries.length = fs.length → ∀ m,
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt srA U m A.entries fs ⊢@{IProp GF}
          InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt srB U m A.entries fs) →
      (∀ m, WireSlotBag env ctx bridge L γt srB U (ectx.inWiresOf A.id) m ⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt srA U (ectx.inWiresOf A.id) m) →
      (∀ m, WireSlotBag env ctx bridge L γt srA U (ectx.outWiresOf A.id) m ⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt srB U (ectx.outWiresOf A.id) m) →
      iprop(∃ held : IProp GF, held ∗ ⌜A.entries.length = fs.length⌝ ∗
        ∀ m_in TermPost Ψ, held -∗ NaPool γt (↑unsyncN) -∗
          InterpAbsInEntries env ctx bridge L γt srA U m_in A.entries -∗
          WireSlotBag env ctx bridge L γt srA U (ectx.inWiresOf A.id) m_in -∗
          ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id m_in) -∗
          ([∗list] p ∈ edgesExtraIn edges A.id, p.2 m_in) -∗
          Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (env_exec.backs A.id m_in) Ψ -∗
          |={⊤}=> ∃ m_out, ⌜OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out⌝ ∗
            NaPool γt (↑unsyncN) ∗
            InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt srA U m_out A.entries fs ∗
            WireSlotBag env ctx bridge L γt srA U (ectx.outWiresOf A.id) m_out ∗
            ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ∗
            ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out) ∗ Ψ m_out) ⊢@{IProp GF}
      iprop(∃ held : IProp GF, held ∗ ⌜A.entries.length = fs.length⌝ ∗
        ∀ m_in TermPost Ψ, held -∗ NaPool γt (↑unsyncN) -∗
          InterpAbsInEntries env ctx bridge L γt srB U m_in A.entries -∗
          WireSlotBag env ctx bridge L γt srB U (ectx.inWiresOf A.id) m_in -∗
          ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id m_in) -∗
          ([∗list] p ∈ edgesExtraIn edges A.id, p.2 m_in) -∗
          Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (env_exec.backs A.id m_in) Ψ -∗
          |={⊤}=> ∃ m_out, ⌜OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out⌝ ∗
            NaPool γt (↑unsyncN) ∗
            InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt srB U m_out A.entries fs ∗
            WireSlotBag env ctx bridge L γt srB U (ectx.outWiresOf A.id) m_out ∗
            ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ∗
            ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out) ∗ Ψ m_out) := by
    intro srA srB ha hb hc hd
    iintro ⟨%held, Hh, %hl, Hw⟩
    iexists held; isplitl [Hh]; · iexact Hh
    isplitr; · ipureintro; exact hl
    iintro %m_in %TermPost %Ψ Hh' Hpool Hin Hwin Hpar HexIn Hwp
    ihave Hin' := ha m_in $$ Hin
    ihave Hwin' := hc m_in $$ Hwin
    imod Hw $$ %m_in %TermPost %Ψ Hh' Hpool Hin' Hwin' Hpar HexIn Hwp with
      ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hψ⟩
    imodintro; iexists m_out
    isplitr; · ipureintro; exact hdom
    iframe Hpool' Hcons HexOut Hψ
    isplitl [Hout]; · iapply (hb hl m_out); iexact Hout
    · iapply hd; iexact Hwout
  exact ⟨hdir slotRes₁ slotRes₂ (fun m => (h1 m).2) (fun hl m => (h2 m hl).1) (fun m => (h3 m).2) (fun m => (h4 m).1),
         hdir slotRes₂ slotRes₁ (fun m => (h1 m).1) (fun hl m => (h2 m hl).2) (fun m => (h3 m).1) (fun m => (h4 m).2)⟩

theorem OwnAbsDagEntry_congr_ectx {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx₁ ectx₂ : EdgeResCtx ctx GF}
    {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs : List AbsEntryFrac}
    (hwin : ectx₁.inWiresOf A.id = ectx₂.inWiresOf A.id)
    (hwout : ectx₁.outWiresOf A.id = ectx₂.outWiresOf A.id)
    (hret : ectx₁.retiredWires A.id = ectx₂.retiredWires A.id)
    (hcons : ectx₁.consumers A.id = ectx₂.consumers A.id)
    (hpar : ∀ pid ∈ A.parents, ∀ m, ectx₂.edgeRes pid A.id m ⊢@{IProp GF} ectx₁.edgeRes pid A.id m)
    (hcres : ∀ cid ∈ ectx₁.consumers A.id, ∀ m, ectx₁.edgeRes A.id cid m ⊢@{IProp GF} ectx₂.edgeRes A.id cid m) :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx₁ env_exec edges A fs ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx₂ env_exec edges A fs := by
  unfold OwnAbsDagEntry InterpAbsDagWand
  iintro ⟨%held, Hh, %hl, Hw⟩
  iexists held; isplitl [Hh]; · iexact Hh
  isplitr; · ipureintro; exact hl
  iintro %m_in %TermPost %Ψ Hh' Hpool Hin Hwin Hpar HexIn Hwp
  irevert Hwin; rw [← hwin]; iintro Hwin
  ihave Hpar' := (dag_bigSepL_congr fun pid hp => hpar pid hp m_in) $$ Hpar
  imod Hw $$ %m_in %TermPost %Ψ Hh' Hpool Hin Hwin Hpar' HexIn Hwp with
    ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hψ⟩
  imodintro; iexists m_out
  isplitr; · ipureintro; rw [← hwout, ← hret]; exact hdom
  rw [← hwout, ← hcons]
  iframe Hpool' Hout Hwout HexOut Hψ
  iapply (dag_bigSepL_congr fun cid hc => hcres cid hc m_out)
  iexact Hcons

theorem OwnAbsDagEntry_congr_edges {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env_exec : SymExecEnv ctx} {edges₁ edges₂ : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs : List AbsEntryFrac}
    (hin : ∀ m, ([∗list] p ∈ edgesExtraIn edges₂ A.id, p.2 m) ⊢@{IProp GF}
      ([∗list] p ∈ edgesExtraIn edges₁ A.id, p.2 m))
    (hout : ∀ m, ([∗list] p ∈ edgesExtraOut edges₁ A.id, p.2 m) ⊢@{IProp GF}
      ([∗list] p ∈ edgesExtraOut edges₂ A.id, p.2 m)) :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges₁ A fs ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges₂ A fs := by
  unfold OwnAbsDagEntry InterpAbsDagWand
  iintro ⟨%held, Hh, %hl, Hw⟩
  iexists held; isplitl [Hh]; · iexact Hh
  isplitr; · ipureintro; exact hl
  iintro %m_in %TermPost %Ψ Hh' Hpool Hin Hwin Hpar HexIn Hwp
  ihave HexIn' := hin m_in $$ HexIn
  imod Hw $$ %m_in %TermPost %Ψ Hh' Hpool Hin Hwin Hpar HexIn' Hwp with
    ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hψ⟩
  imodintro; iexists m_out
  isplitr; · ipureintro; exact hdom
  iframe Hpool' Hout Hwout Hcons Hψ
  iapply (hout m_out); iexact HexOut

theorem OwnAbsDagEntry_congr_edges_eq {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env_exec : SymExecEnv ctx} {edges₁ edges₂ : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs : List AbsEntryFrac}
    (hin : edgesExtraIn edges₁ A.id = edgesExtraIn edges₂ A.id)
    (hout : edgesExtraOut edges₁ A.id = edgesExtraOut edges₂ A.id) :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges₁ A fs =
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges₂ A fs := by
  unfold OwnAbsDagEntry; rw [hin, hout]

theorem OwnAbsDagEntry_entries_perm {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A A' : RegionAbs} {fs fs' : List AbsEntryFrac}
    (hid : A'.id = A.id) (hpar : A'.parents = A.parents)
    (hp_e : A.entries.Perm A'.entries)
    (hlen_f : fs.length = fs'.length)
    (hp_zip : (A.entries.zip fs).Perm (A'.entries.zip fs')) :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs ⊣⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A' fs' := by
  have hlen_e : A.entries.length = A'.entries.length := hp_e.length_eq
  have hdom_iff : ∀ m_out : SlotValMap ctx,
      OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out ↔
        OutputKeyDom A' (ectx.outWiresOf A'.id) (ectx.retiredWires A'.id) m_out := fun m_out => by
    constructor <;> intro hm
    · refine OutputKeyDom_mono hid (fun k hk => ?_) hm
      simp only [List.map_append, List.mem_append, List.mem_map] at hk ⊢
      rcases hk with (⟨q, hq, rfl⟩ | h) | hr
      · rw [hid] at *
        have hq' : q ∈ absOutKeys A' := by
          unfold absOutKeys at hq ⊢; rw [List.mem_flatMap] at hq ⊢
          rcases hq with ⟨e, he, hqe⟩; exact ⟨e, hp_e.subset he, hqe⟩
        exact Or.inl (Or.inl ⟨q, hq', rfl⟩)
      · exact Or.inl (Or.inr (hid ▸ h))
      · exact Or.inr (hid ▸ hr)
    · refine OutputKeyDom_mono hid.symm (fun k hk => ?_) hm
      simp only [List.map_append, List.mem_append, List.mem_map] at hk ⊢
      rcases hk with (⟨q, hq, rfl⟩ | h) | hr
      · have hq' : q ∈ absOutKeys A := by
          unfold absOutKeys at hq ⊢; rw [List.mem_flatMap] at hq ⊢
          rcases hq with ⟨e, he, hqe⟩; exact ⟨e, hp_e.symm.subset he, hqe⟩
        exact Or.inl (Or.inl ⟨q, hq', rfl⟩)
      · exact Or.inl (Or.inr (hid ▸ h))
      · exact Or.inr (hid ▸ hr)
  have h_in_iff : ∀ m_in,
      InterpAbsInEntries env ctx bridge L γt slotRes U m_in A.entries ⊣⊢@{IProp GF}
        InterpAbsInEntries env ctx bridge L γt slotRes U m_in A'.entries := fun m_in => by
    unfold InterpAbsInEntries; exact BigSepL.bigSepL_perm hp_e
  have h_out_iff : ∀ m_out,
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ⊣⊢@{IProp GF}
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A'.entries fs' := fun m_out => by
    unfold InterpAbsOutEntries
    exact BI.sep_congr (by rw [hlen_e, hlen_f]; exact .rfl) (BigSepL.bigSepL_perm hp_zip)
  unfold OwnAbsDagEntry InterpAbsDagWand
  have hdir : ∀ (X Y : RegionAbs) (fx fy : List AbsEntryFrac),
      X.id = Y.id → X.parents = Y.parents → X.entries.length = Y.entries.length → fx.length = fy.length →
      (∀ m : SlotValMap ctx, OutputKeyDom X (ectx.outWiresOf X.id) (ectx.retiredWires X.id) m →
        OutputKeyDom Y (ectx.outWiresOf Y.id) (ectx.retiredWires Y.id) m) →
      (∀ m : SlotValMap ctx, InterpAbsInEntries env ctx bridge L γt slotRes U m Y.entries ⊢@{IProp GF}
        InterpAbsInEntries env ctx bridge L γt slotRes U m X.entries) →
      (∀ m : SlotValMap ctx, InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m X.entries fx ⊢@{IProp GF}
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m Y.entries fy) →
      iprop(∃ held : IProp GF, held ∗ ⌜X.entries.length = fx.length⌝ ∗
        ∀ m_in TermPost Ψ, held -∗ NaPool γt (↑unsyncN) -∗
          InterpAbsInEntries env ctx bridge L γt slotRes U m_in X.entries -∗
          WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf X.id) m_in -∗
          ([∗list] pid ∈ X.parents, ectx.edgeRes pid X.id m_in) -∗
          ([∗list] p ∈ edgesExtraIn edges X.id, p.2 m_in) -∗
          Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (env_exec.backs X.id m_in) Ψ -∗
          |={⊤}=> ∃ m_out, ⌜OutputKeyDom X (ectx.outWiresOf X.id) (ectx.retiredWires X.id) m_out⌝ ∗
            NaPool γt (↑unsyncN) ∗
            InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out X.entries fx ∗
            WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf X.id) m_out ∗
            ([∗list] cid ∈ ectx.consumers X.id, ectx.edgeRes X.id cid m_out) ∗
            ([∗list] p ∈ edgesExtraOut edges X.id, p.2 m_out) ∗ Ψ m_out) ⊢@{IProp GF}
      iprop(∃ held : IProp GF, held ∗ ⌜Y.entries.length = fy.length⌝ ∗
        ∀ m_in TermPost Ψ, held -∗ NaPool γt (↑unsyncN) -∗
          InterpAbsInEntries env ctx bridge L γt slotRes U m_in Y.entries -∗
          WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf Y.id) m_in -∗
          ([∗list] pid ∈ Y.parents, ectx.edgeRes pid Y.id m_in) -∗
          ([∗list] p ∈ edgesExtraIn edges Y.id, p.2 m_in) -∗
          Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (env_exec.backs Y.id m_in) Ψ -∗
          |={⊤}=> ∃ m_out, ⌜OutputKeyDom Y (ectx.outWiresOf Y.id) (ectx.retiredWires Y.id) m_out⌝ ∗
            NaPool γt (↑unsyncN) ∗
            InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out Y.entries fy ∗
            WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf Y.id) m_out ∗
            ([∗list] cid ∈ ectx.consumers Y.id, ectx.edgeRes Y.id cid m_out) ∗
            ([∗list] p ∈ edgesExtraOut edges Y.id, p.2 m_out) ∗ Ψ m_out) := by
    intro X Y fx fy hxy_id hxy_par hxy_le hxy_lf hdm ha hb
    iintro ⟨%held, Hh, %hl, Hw⟩
    iexists held; isplitl [Hh]; · iexact Hh
    isplitr; · ipureintro; exact hxy_le.symm.trans (hl.trans hxy_lf)
    iintro %m_in %TermPost %Ψ Hh' Hpool Hin Hwin Hpar HexIn Hwp
    rw [← hxy_id, ← hxy_par]
    ihave Hin' := ha m_in $$ Hin
    imod Hw $$ %m_in %TermPost %Ψ Hh' Hpool Hin' Hwin Hpar HexIn Hwp with
      ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hψ⟩
    imodintro; iexists m_out
    isplitr; · ipureintro; have hdom' := hdm m_out hdom; rwa [← hxy_id] at hdom'
    iframe Hpool' Hwout Hcons HexOut Hψ
    iapply hb; iexact Hout
  exact ⟨hdir A A' fs fs' hid.symm hpar.symm hlen_e hlen_f
      (fun m => (hdom_iff m).mp) (fun m => (h_in_iff m).2) (fun m => (h_out_iff m).1),
    hdir A' A fs' fs hid hpar hlen_e.symm hlen_f.symm
      (fun m => (hdom_iff m).mpr) (fun m => (h_in_iff m).1) (fun m => (h_out_iff m).2)⟩

theorem OwnAbsDagEntry_parents_perm {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A A' : RegionAbs} {fs : List AbsEntryFrac}
    (hid : A'.id = A.id) (hent : A'.entries = A.entries)
    (hp : A.parents.Perm A'.parents) :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs ⊣⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A' fs := by
  have hdir : ∀ (X Y : RegionAbs),
      X.id = Y.id → X.entries = Y.entries → X.parents.Perm Y.parents →
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges X fs ⊢@{IProp GF}
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges Y fs := by
    intro X Y hxy_id hxy_ent hxy_p
    unfold OwnAbsDagEntry InterpAbsDagWand
    iintro ⟨%held, Hh, %hl, Hw⟩
    iexists held; isplitl [Hh]; · iexact Hh
    isplitr; · ipureintro; rw [← hxy_ent]; exact hl
    iintro %m_in %TermPost %Ψ Hh' Hpool Hin Hwin Hpar HexIn Hwp
    have Hpar_x := (BigSepL.bigSepL_perm (PROP := IProp GF)
      (Φ := fun pid => ectx.edgeRes pid X.id m_in) hxy_p).2
    irevert Hpar; rw [← hxy_id]; iintro Hpar
    ihave Hpar' := Hpar_x $$ Hpar
    rw [← hxy_ent]
    imod Hw $$ %m_in %TermPost %Ψ Hh' Hpool Hin Hwin Hpar' HexIn Hwp with
      ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hψ⟩
    imodintro; iexists m_out
    isplitr
    · ipureintro
      have hdom' : OutputKeyDom Y (ectx.outWiresOf Y.id) (ectx.retiredWires Y.id) m_out :=
        OutputKeyDom_mono hxy_id.symm
          (fun k hk => by simp only [absOutKeys, hxy_ent, hxy_id] at hk ⊢; exact hk) hdom
      rwa [← hxy_id] at hdom'
    · iframe Hpool' Hout Hwout Hcons HexOut Hψ
  exact ⟨hdir A A' hid.symm hent.symm hp, hdir A' A hid hent hp.symm⟩

private theorem updateAbs_abs_perm_aux (xs : List RegionAbs) (aid : AbsId) (A : RegionAbs)
    (f : RegionAbs → RegionAbs)
    (hfind : xs.find? (fun B => B.id == aid) = some A)
    (huniq : xs.countP (fun B => B.id == aid) ≤ 1) :
    (xs.map fun B => if B.id == aid then f B else B).Perm
      (f A :: xs.filter (fun B => B.id != aid)) := by
  induction xs with
  | nil => simp at hfind
  | cons B Bs ih =>
    simp only [List.find?_cons] at hfind
    simp only [List.map_cons, List.filter_cons, List.countP_cons] at huniq ⊢
    cases h : B.id == aid
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hfind huniq ⊢
      have hne : (B.id != aid) = true := by simp [bne_iff_ne] at h ⊢; exact h
      simp only [hne, ↓reduceIte]
      exact (List.Perm.cons B (ih hfind huniq)).trans (List.Perm.swap (f A) B _)
    · rw [h] at hfind
      simp only [Option.some.injEq] at hfind
      subst hfind
      simp only [h, ↓reduceIte] at huniq
      have hne : (B.id != aid) = false := by simp [bne, h]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hzero : Bs.countP (fun C => C.id == aid) = 0 := by omega
      have hC_ne : ∀ C ∈ Bs, (C.id == aid) = false := fun C hC => by
        cases hc : C.id == aid
        · rfl
        · exfalso; have hpos := (List.countP_pos_iff (p := fun C => C.id == aid)).mpr ⟨C, hC, hc⟩; omega
      have hmap : Bs.map (fun C => if C.id == aid then f C else C) = Bs := by
        have h1 : Bs.map (fun C => if C.id == aid then f C else C) = Bs.map id :=
          List.map_congr_left fun C hC => by simp [hC_ne C hC]
        rwa [List.map_id] at h1
      have hfilt : Bs.filter (fun C => C.id != aid) = Bs := by
        apply List.filter_eq_self.mpr; intro C hC
        simp [bne, hC_ne C hC]
      rw [hmap, hfilt]

theorem InterpAbsDag_absPerm {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω₁ Ω₂ : SymState} {env_exec : SymExecEnv ctx}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons)
    (hstat : Ω₁.staticLoans = Ω₂.staticLoans) (hperm : Ω₁.abs.Perm Ω₂.abs) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω₁ env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω₂ env_exec := by
  unfold InterpAbsDag
  iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
  have hloans : ∀ ℓ ∈ Ω₂.allLoans, ℓ ∈ Ω₁.allLoans := fun ℓ hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hst | ⟨A, hA, hAc⟩
    · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
    · exact Or.inr (Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hstat] using hst)))
    · exact Or.inr (Or.inr (Or.inr ⟨A, hperm.symm.subset hA, hAc⟩))
  have hfr' : ∀ aid, Ω₂.AbsIdFresh aid → env_exec.backs aid = fun _ => pure (SlotValMap.empty ctx) :=
    fun aid haid => hfr aid fun ⟨A, hA, hid⟩ => haid ⟨A, hperm.subset hA, hid⟩
  isplitr
  · ipureintro
    exact ⟨hwf_c.perm hperm, hwf_e.perm hperm, hEnv, hcoh.perm hloc hanon hperm,
      hmut.perm hloc hanon hperm, hsr.mono_active hloans, hfr', fun ℓ hℓ => hio ℓ (hloans ℓ hℓ),
      fun A hA => hwire_u A (hperm.symm.subset hA),
      fun A hA => hret_u A (hperm.symm.subset hA)⟩
  · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).1; iexact Hlist

theorem InterpAbsDag_congr_ctx {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc) (Γ_symB₁ Γ_symB₂ : SymBValEnv)
    (S₁ S₂ : ShrLoanPin T GF Eff pc) {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U₁ U₂ : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (hL : ∀ ℓ ∈ Ω.allLoans, L₁ ℓ = L₂ ℓ)
    (hsr₂ : SlotResEraseCoherent ctx slotRes L₂ U₂ (· ∈ Ω.allLoans))
    (hU : ∀ A ∈ Ω.abs, ∀ ℓ τ,
      (.loanMut ℓ τ ∈ A.entries ∨ (∃ v, .borrowMut ℓ v ∈ A.entries ∧ v.absBorrowMutPointeeTy? = some τ)) →
      (∃ e_sl, ovsStripPatternsCore τ = .slice e_sl) → U₁ (L₁ ℓ) = U₂ (L₂ ℓ) := by intros; rfl) :
    InterpAbsDag env ctx bridge MSpecs L₁ Γ₁ Γ_symB₁ S₁ γt slotRes U₁ ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L₂ Γ₂ Γ_symB₂ S₂ γt slotRes U₂ ectx edges F_abs Ω env_exec := by
  unfold InterpAbsDag
  iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, _hsr₁, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
  isplitr
  · ipureintro
    exact ⟨hwf_c, hwf_e, hEnv, hcoh,
      hmut.congr_LU (fun A hA ℓ v τ he hpt hsl => hU A hA ℓ τ (Or.inr ⟨v, he, hpt⟩) hsl),
      hsr₂, hfr, hio, hwire_u, hret_u⟩
  · iapply (dag_bigSepL_congr fun A hA => (OwnAbsDagEntry_congr_ctx (Γ₂ := Γ₂) (Γ_symB₂ := Γ_symB₂) (S₂ := S₂)
      (fun ℓ ty hm => hL ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA,
        List.any_eq_true.mpr ⟨.loanMut ℓ ty, hm, by simp [AbsProjEntry.containsLoan]⟩⟩)))))
      (fun ℓ v hm => hL ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA,
        List.any_eq_true.mpr ⟨.borrowMut ℓ v, hm, by simp [AbsProjEntry.containsLoan]⟩⟩)))))
      (fun ℓ ty hm hsl => hU A hA ℓ ty (Or.inl hm) hsl)
      (fun ℓ v τ hm hpt hsl => hU A hA ℓ τ (Or.inr ⟨v, hm, hpt⟩) hsl)).1)
    iexact Hlist

theorem InterpAbsDag_congr_F_len {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs₁ F_abs₂ : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (hlen : ∀ A ∈ Ω.abs, (F_abs₁ A.id).length = (F_abs₂ A.id).length) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs₁ Ω env_exec ⊣⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs₂ Ω env_exec := by
  unfold InterpAbsDag
  have h1 : ∀ (Fa Fb : AbsId → List AbsEntryFrac),
      (∀ A ∈ Ω.abs, (Fa A.id).length = (Fb A.id).length) →
      ([∗list] A ∈ Ω.abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (Fa A.id)) ⊢@{IProp GF}
      ([∗list] A ∈ Ω.abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (Fb A.id)) :=
    fun Fa Fb hl => dag_bigSepL_congr fun A hA => (OwnAbsDagEntry_congr_F_len (hl A hA)).1
  exact BI.sep_congr .rfl ⟨h1 F_abs₁ F_abs₂ hlen, h1 F_abs₂ F_abs₁ fun A hA => (hlen A hA).symm⟩

theorem InterpAbsDag_F_abs_len_eq {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx} :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ⌜∀ A ∈ Ω.abs, A.entries.length = (F_abs A.id).length⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec := by
  have haux : ∀ (xs : List RegionAbs),
      ([∗list] A ∈ xs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs A.id)) ⊢@{IProp GF}
        ⌜∀ A ∈ xs, A.entries.length = (F_abs A.id).length⌝ ∗
        ([∗list] A ∈ xs,
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs A.id)) := by
    intro xs; induction xs with
    | nil =>
      iintro H; isplitr; · ipureintro; intro _ h; cases h
      · iexact H
    | cons A xs ih =>
      refine (BigSepL.bigSepL_cons (PROP := IProp GF)
        (Φ := fun _ A => OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs A.id))).1.trans ?_
      iintro ⟨Hhd, Htl⟩
      icases ih $$ Htl with ⟨%htl, Htl'⟩
      irevert Hhd; unfold OwnAbsDagEntry InterpAbsDagWand; iintro ⟨%held, Hh, %hlen, Hw⟩
      isplitr
      · ipureintro; intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact hlen
        · exact htl B hB
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitr [Htl']
        · iexists held; isplitl [Hh]; · iexact Hh
          isplitr; · ipureintro; exact hlen
          iexact Hw
        · iexact Htl'
  unfold InterpAbsDag
  iintro ⟨%hp, Hlist⟩
  icases haux Ω.abs $$ Hlist with ⟨%hlen, Hlist'⟩
  isplitr; · ipureintro; exact hlen
  isplitr; · ipureintro; exact hp
  iexact Hlist'

private theorem dag_findAbs?_id {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (h : Ω.findAbs? aid = some A) : A.id = aid := by
  dsimp only [SymState.findAbs?] at h
  generalize Ω.abs = xs at h
  induction xs with
  | nil => simp at h
  | cons B Bs ih =>
    simp only [List.find?_cons] at h
    cases hb : B.id == aid
    · simp only [hb] at h; exact ih h
    · simp only [hb, Option.some.injEq] at h; subst h; exact beq_iff_eq.mp hb

theorem InterpAbsDag_split_abs {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ⌜EdgeResCtxWF Ω ectx ∧
       HandoffEdgesWF Ω edges ∧
       HiEnvEraseCoherent env ctx bridge ∧
       ProjSlotTyCoherent Ω ∧
       MutLoanSlotTyCoherent env L U Ω ∧
       SlotResEraseCoherent ctx slotRes L U (· ∈ Ω.allLoans) ∧
       (∀ aid', Ω.AbsIdFresh aid' → env_exec.backs aid' = fun _ => pure (SlotValMap.empty ctx)) ∧
       (∀ ℓ ∈ Ω.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) ∧
       (∀ B ∈ Ω.abs, ∀ o r τ,
         (o, r, τ) ∈ ectx.innerIn B.id ++ ectx.innerOut B.id ++ ectx.outerPipeIn B.id ++ ectx.outerPipeOut B.id →
         o ∈ env_exec.usedOrigins) ∧
       (∀ B ∈ Ω.abs, ∀ k ∈ ectx.retiredWires B.id, ∀ o r,
         (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env_exec.usedOrigins)⌝ ∗
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs aid) ∗
      ([∗list] B ∈ (Ω.removeAbs aid).abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) := by
  have hid : A.id = aid := dag_findAbs?_id hA
  have hperm := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  unfold InterpAbsDag
  iintro ⟨%hp, Hlist⟩
  isplitr; · ipureintro; exact hp
  ihave Hcons := (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).1 $$ Hlist
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hcons with ⟨HA, Hrest⟩
  irevert HA; rw [hid]; iintro HA
  iframe HA Hrest

theorem InterpAbsDag_focus_abs_update_F {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs aid) ∗
      (∀ (A' : RegionAbs) (fs' : List AbsEntryFrac) (env' : SymExecEnv ctx),
        ⌜A'.id = aid ∧ A'.parents = A.parents ∧
          ProjSlotTyCoherent (Ω.updateAbs aid (fun _ => A')) ∧
          MutLoanSlotTyCoherent env L U (Ω.updateAbs aid (fun _ => A')) ∧
          (∀ ℓ ∈ loansInAbs A', ℓ ∈ Ω.allLoans) ∧
          (∀ ℓ ∈ (Ω.updateAbs aid (fun _ => A')).allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins) ∧
          (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
          (∀ bid, bid ≠ aid → env'.backs bid = env_exec.backs bid)⌝ -∗
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env' edges A' fs' -∗
        InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges
          (fun id => if id == aid then fs' else F_abs id)
          (Ω.updateAbs aid (fun _ => A')) env') := by
  have hAid : A.id = aid := dag_findAbs?_id hA
  have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  refine (InterpAbsDag_split_abs hA huniq).trans ?_
  iintro ⟨%⟨hwf_c, hwf_e, hEnv, _, _, hsr, hfr, _, hwire_u, hret_u⟩, HA, Hrest⟩
  isplitl [HA]; · iexact HA
  iintro %A' %fs' %env' %⟨hid', hpar', hcoh', hmut', hloans_sub', hio', hused', hbacks'⟩ HA'
  have hperm' := updateAbs_abs_perm_aux Ω.abs aid A (fun _ => A') hA huniq
  have hsr' : SlotResEraseCoherent ctx slotRes L U (· ∈ (Ω.updateAbs aid (fun _ => A')).allLoans) := by
    refine hsr.mono_active fun ℓ hℓ => ?_
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hst | ⟨B, hB, hBc⟩
    · exact Or.inl ⟨x, v, hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
    · exact Or.inr (Or.inr (Or.inl hst))
    · rcases List.mem_cons.mp (hperm'.subset hB) with rfl | hrem
      · have hm : ℓ ∈ loansInAbs B := (mem_loansInAbs_iff ℓ B).mpr hBc
        exact (mem_allLoans_iff_containsLoan Ω ℓ).mp (hloans_sub' ℓ hm)
      · exact Or.inr (Or.inr (Or.inr ⟨B, hpermΩ.symm.subset (.tail _ hrem), hBc⟩))
  have hne_rem : ∀ B ∈ (Ω.removeAbs aid).abs, B.id ≠ aid := fun B hB => by
    have hb := (List.mem_filter.mp hB).2; simpa using hb
  have hexists_orig : ∀ P ∈ (Ω.updateAbs aid (fun _ => A')).abs,
      ∃ Q ∈ Ω.abs, Q.id = P.id ∧ Q.parents = P.parents := by
    intro P hP
    rcases List.mem_cons.mp (hperm'.subset hP) with rfl | hrem
    · exact ⟨A, hpermΩ.symm.subset (.head _), hAid.trans hid'.symm, hpar'.symm⟩
    · exact ⟨P, hpermΩ.symm.subset (.tail _ hrem), rfl, rfl⟩
  have hexists_upd : ∀ Q ∈ Ω.abs, ∃ P ∈ (Ω.updateAbs aid (fun _ => A')).abs, P.id = Q.id := by
    intro Q hQ
    rcases List.mem_cons.mp (hpermΩ.subset hQ) with rfl | hrem
    · exact ⟨A', hperm'.symm.subset (.head _), hid'.trans hAid.symm⟩
    · exact ⟨Q, hperm'.symm.subset (.tail _ hrem), rfl⟩
  have hperm_inW : ((Ω.updateAbs aid (fun _ => A')).abs.flatMap fun B => ectx.inWiresOf B.id).Perm
      (Ω.abs.flatMap fun B => ectx.inWiresOf B.id) := by
    have h1 := dag_perm_flatMap (fun B => ectx.inWiresOf B.id) hperm'
    have h2 := dag_perm_flatMap (fun B => ectx.inWiresOf B.id) hpermΩ
    have h12 : (A' :: (Ω.removeAbs aid).abs).flatMap (fun B => ectx.inWiresOf B.id) =
        (A :: (Ω.removeAbs aid).abs).flatMap (fun B => ectx.inWiresOf B.id) := by
      simp only [List.flatMap_cons, hid', hAid]
    exact h1.trans (h12 ▸ h2.symm)
  have hperm_outW : ((Ω.updateAbs aid (fun _ => A')).abs.flatMap fun B => ectx.outWiresOf B.id).Perm
      (Ω.abs.flatMap fun B => ectx.outWiresOf B.id) := by
    have h1 := dag_perm_flatMap (fun B => ectx.outWiresOf B.id) hperm'
    have h2 := dag_perm_flatMap (fun B => ectx.outWiresOf B.id) hpermΩ
    have h12 : (A' :: (Ω.removeAbs aid).abs).flatMap (fun B => ectx.outWiresOf B.id) =
        (A :: (Ω.removeAbs aid).abs).flatMap (fun B => ectx.outWiresOf B.id) := by
      simp only [List.flatMap_cons, hid', hAid]
    exact h1.trans (h12 ▸ h2.symm)
  have hwf_c' : EdgeResCtxWF (Ω.updateAbs aid (fun _ => A')) ectx := by
    refine ⟨(hperm'.map RegionAbs.id).nodup_iff.mpr ?_, hwf_c.2.1, fun P hP => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hnd := (hpermΩ.map RegionAbs.id).nodup_iff.mp hwf_c.1
      simp only [List.map_cons, List.nodup_cons] at hnd ⊢
      have h1 : aid ∉ List.map RegionAbs.id (Ω.removeAbs aid).abs := by
        have := hnd.1; rwa [hAid] at this
      exact ⟨by rwa [hid'], hnd.2⟩
    · obtain ⟨Q, hQ, hqid, _⟩ := hexists_orig P hP
      have ⟨hnd_q, hiff_q⟩ := hwf_c.2.2.1 Q hQ
      refine ⟨hqid ▸ hnd_q, fun cid => ?_⟩
      rw [← hqid]; refine (hiff_q cid).trans ⟨?_, ?_⟩
      · rintro ⟨C, hC, hcid, hcpar⟩
        rcases List.mem_cons.mp (hpermΩ.subset hC) with hCA | hrem
        · subst hCA
          exact ⟨A', hperm'.symm.subset (.head _), hid'.trans (hAid.symm.trans hcid), by rw [hpar']; exact hcpar⟩
        · exact ⟨C, hperm'.symm.subset (.tail _ hrem), hcid, hcpar⟩
      · rintro ⟨C, hC, hcid, hcpar⟩
        rcases List.mem_cons.mp (hperm'.subset hC) with hCA' | hrem
        · subst hCA'
          exact ⟨A, hpermΩ.symm.subset (.head _), hAid.trans (hid'.symm.trans hcid), by rw [← hpar']; exact hcpar⟩
        · exact ⟨C, hpermΩ.symm.subset (.tail _ hrem), hcid, hcpar⟩
    · intro P hP k hk
      obtain ⟨Q, hQ, hqid, _⟩ := hexists_orig P hP
      have ⟨hk_t, hk_in, hk_out⟩ := hwf_c.2.2.2.1 Q hQ k (hqid ▸ hk)
      refine ⟨hk_t, fun B hB p hp => ?_, fun B hB p hp => ?_⟩
      · obtain ⟨Q_B, hQ_B, hqid_B, _⟩ := hexists_orig B hB
        exact hk_in Q_B hQ_B p (hqid_B ▸ hp)
      · obtain ⟨Q_B, hQ_B, hqid_B, _⟩ := hexists_orig B hB
        exact hk_out Q_B hQ_B p (hqid_B ▸ hp)
    · exact (hperm_inW.map Prod.fst).nodup_iff.mpr hwf_c.2.2.2.2.1
    · exact (hperm_outW.map Prod.fst).nodup_iff.mpr hwf_c.2.2.2.2.2.1
    · intro A₁ hA₁ B₁ hB₁ p₁ hp₁ p₂ hp₂ heq
      obtain ⟨Q₁, hQ₁, hqid₁, _⟩ := hexists_orig A₁ hA₁
      obtain ⟨Q₂, hQ₂, hqid₂, _⟩ := hexists_orig B₁ hB₁
      exact hwf_c.2.2.2.2.2.2.1 Q₁ hQ₁ Q₂ hQ₂ p₁ (hqid₁ ▸ hp₁) p₂ (hqid₂ ▸ hp₂) heq
    · intro bid hfb
      exact hwf_c.2.2.2.2.2.2.2 bid fun ⟨Q, hQ, hqid⟩ => by
        obtain ⟨P, hP, hpid⟩ := hexists_upd Q hQ
        exact hfb ⟨P, hP, hpid.trans hqid⟩
  have hwf_e' : HandoffEdgesWF (Ω.updateAbs aid (fun _ => A')) edges := by
    intro e he
    obtain ⟨hs, ⟨P, hP, hp⟩, ⟨C, hC, hc, hmem⟩⟩ := hwf_e e he
    refine ⟨hs, ?_, ?_⟩
    · rcases List.mem_cons.mp (hpermΩ.subset hP) with hPA | hrem
      · subst hPA; exact ⟨A', hperm'.symm.subset (.head _), hid'.trans (hAid.symm.trans hp)⟩
      · exact ⟨P, hperm'.symm.subset (.tail _ hrem), hp⟩
    · rcases List.mem_cons.mp (hpermΩ.subset hC) with hCA | hrem
      · subst hCA; exact ⟨A', hperm'.symm.subset (.head _), hid'.trans (hAid.symm.trans hc), hpar'.symm ▸ hmem⟩
      · exact ⟨C, hperm'.symm.subset (.tail _ hrem), hc, hmem⟩
  have hfr' : ∀ bid, (Ω.updateAbs aid (fun _ => A')).AbsIdFresh bid →
      env'.backs bid = fun _ => pure (SlotValMap.empty ctx) := by
    intro bid hfb
    have hne : bid ≠ aid := by
      rintro rfl
      exact hfb ⟨A', hperm'.symm.subset (.head _), hid'⟩
    have hfr_orig : Ω.AbsIdFresh bid := by
      rintro ⟨Q, hQ, hqid⟩
      obtain ⟨P, hP, hpid⟩ := hexists_upd Q hQ
      exact hfb ⟨P, hP, hpid.trans hqid⟩
    rw [hbacks' bid hne, hfr bid hfr_orig]
  have hwire_u' : ∀ B ∈ (Ω.updateAbs aid (fun _ => A')).abs, ∀ o r τ,
      (o, r, τ) ∈ ectx.innerIn B.id ++ ectx.innerOut B.id ++ ectx.outerPipeIn B.id ++ ectx.outerPipeOut B.id →
      o ∈ env'.usedOrigins := fun B hB o r τ hm => by
    obtain ⟨Q, hQ, hqid, _⟩ := hexists_orig B hB
    exact hused' o (hwire_u Q hQ o r τ (hqid ▸ hm))
  have hret_u' : ∀ B ∈ (Ω.updateAbs aid (fun _ => A')).abs, ∀ k ∈ ectx.retiredWires B.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins := fun B hB k hk o r hko => by
    obtain ⟨Q, hQ, hqid, _⟩ := hexists_orig B hB
    exact hused' o (hret_u Q hQ k (hqid ▸ hk) o r hko)
  unfold InterpAbsDag
  isplitr
  · ipureintro; exact ⟨hwf_c', hwf_e', hEnv, hcoh', hmut', hsr', hfr', hio', hwire_u', hret_u'⟩
  · dsimp only [SymState.updateAbs]
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm').2
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [HA']; · simp only [hid', beq_self_eq_true, ↓reduceIte]; iexact HA'
    have hcongr : ([∗list] B ∈ (Ω.removeAbs aid).abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) ⊢@{IProp GF}
        ([∗list] B ∈ (Ω.removeAbs aid).abs,
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env' edges B
            (if B.id == aid then fs' else F_abs B.id)) :=
      dag_bigSepL_congr fun B hB => by
        have hne : B.id ≠ aid := hne_rem B hB
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact OwnAbsDagEntry_congr_back (ectx := ectx) (hbacks' B.id hne).symm
    dsimp only [SymState.removeAbs] at hcongr
    iapply hcongr
    irevert Hrest; dsimp only [SymState.removeAbs]; iintro Hrest
    iexact Hrest

theorem InterpAbsDag_focus_abs {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs aid) ∗
      (∀ (A' : RegionAbs) (env' : SymExecEnv ctx),
        ⌜A'.id = aid ∧ A'.parents = A.parents ∧
          ProjSlotTyCoherent (Ω.updateAbs aid (fun _ => A')) ∧
          MutLoanSlotTyCoherent env L U (Ω.updateAbs aid (fun _ => A')) ∧
          (∀ ℓ ∈ loansInAbs A', ℓ ∈ Ω.allLoans) ∧
          (∀ ℓ ∈ (Ω.updateAbs aid (fun _ => A')).allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins) ∧
          (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
          (∀ bid, bid ≠ aid → env'.backs bid = env_exec.backs bid)⌝ -∗
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env' edges A' (F_abs aid) -∗
        InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs
          (Ω.updateAbs aid (fun _ => A')) env') := by
  refine (InterpAbsDag_focus_abs_update_F hA huniq).trans ?_
  iintro ⟨HA, Hw⟩; isplitl [HA]; · iexact HA
  iintro %A' %env' Hhp HA'
  ihave Hdag := Hw $$ %A' %(F_abs aid) %env' Hhp HA'
  have hfeq : (fun id => if id == aid then F_abs aid else F_abs id) = F_abs := by
    funext id; by_cases h : id = aid <;> simp [h]
  have hent :
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges
        (fun id => if id == aid then F_abs aid else F_abs id) (Ω.updateAbs aid (fun _ => A')) env' ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges
        F_abs (Ω.updateAbs aid (fun _ => A')) env' := by
    rw [hfeq]
  iapply hent
  iexact Hdag

theorem InterpAbsDag_pushAbs {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx} {A : RegionAbs}
    (hf : Ω.AbsIdFresh A.id)
    (hpar : A.parents = [])
    (hno_child : ∀ C ∈ Ω.abs, A.id ∉ C.parents)
    (hcoh' : ProjSlotTyCoherent (Ω.pushAbs A))
    (hmut' : MutLoanSlotTyCoherent env L U (Ω.pushAbs A))
    (hsr' : SlotResEraseCoherent ctx slotRes L U (· ∈ (Ω.pushAbs A).allLoans))
    (hloans' : ∀ ℓ ∈ loansInAbs A, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs A.id) -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs (Ω.pushAbs A) env_exec := by
  unfold InterpAbsDag
  iintro ⟨%⟨hwf_c, hwf_e, hEnv, _, _, _hsr, hfr, hio, hwire_u, hret_u⟩, Hlist⟩ HA
  have hclr := hwf_c.fresh_isClearedAt A.id hf
  have hcons : ectx.consumers A.id = [] := hclr.1
  have hin_nil : ectx.inWiresOf A.id = [] := ectx.inWiresOf_eq_nil_of_isClearedAt hclr
  have hout_nil : ectx.outWiresOf A.id = [] := ectx.outWiresOf_eq_nil_of_isClearedAt hclr
  have hwf_c' : EdgeResCtxWF (Ω.pushAbs A) ectx := by
    refine ⟨?_, hwf_c.2.1, fun P hP => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [SymState.pushAbs, List.map_append, List.map_singleton]
      exact List.nodup_append.mpr ⟨hwf_c.1, by simp, fun id₁ h1 id₂ h2 heq => by
        simp only [List.mem_map] at h1; simp only [List.mem_singleton] at h2
        rcases h1 with ⟨B, hB, rfl⟩; subst h2; exact hf ⟨B, hB, heq⟩⟩
    · simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hP
      rcases hP with hP | rfl
      · have ⟨hnd, hiff⟩ := hwf_c.2.2.1 P hP
        refine ⟨hnd, fun cid => (hiff cid).trans ⟨?_, ?_⟩⟩
        · rintro ⟨C, hC, hid, hmem⟩
          exact ⟨C, by simp [SymState.pushAbs, hC], hid, hmem⟩
        · rintro ⟨C, hC, hid, hmem⟩
          simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hC
          rcases hC with hC | rfl
          · exact ⟨C, hC, hid, hmem⟩
          · rw [hpar] at hmem; cases hmem
      · refine ⟨hcons ▸ List.nodup_nil, fun cid => ⟨(fun hc => by rw [hcons] at hc; cases hc), ?_⟩⟩
        rintro ⟨C, hC, _, hmem⟩
        simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hC
        rcases hC with hC | rfl
        · exact absurd hmem (hno_child C hC)
        · rw [hpar] at hmem; cases hmem
    · intro P hP k hk
      simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hP
      rcases hP with hP | rfl
      · have ⟨hk_t, hk_in, hk_out⟩ := hwf_c.2.2.2.1 P hP k hk
        refine ⟨hk_t, fun B hB p hp => ?_, fun B hB p hp => ?_⟩
        · simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB | rfl
          · exact hk_in B hB p hp
          · rw [hin_nil] at hp; cases hp
        · simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB | rfl
          · exact hk_out B hB p hp
          · rw [hout_nil] at hp; cases hp
      · rw [hclr.2.2.2.2.2] at hk; cases hk
    · simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hin_nil]
      exact hwf_c.2.2.2.2.1
    · simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hout_nil]
      exact hwf_c.2.2.2.2.2.1
    · intro A₁ hA₁ B₁ hB₁ p₁ hp₁ p₂ hp₂ heq
      simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hA₁ hB₁
      rcases hA₁ with hA₁ | rfl
      · rcases hB₁ with hB₁ | rfl
        · exact hwf_c.2.2.2.2.2.2.1 A₁ hA₁ B₁ hB₁ p₁ hp₁ p₂ hp₂ heq
        · rw [hout_nil] at hp₂; cases hp₂
      · rw [hin_nil] at hp₁; cases hp₁
    · intro bid hfb
      exact hwf_c.2.2.2.2.2.2.2 bid fun ⟨B, hB, hid⟩ => hfb ⟨B, by simp [SymState.pushAbs, hB], hid⟩
  have hwf_e' : HandoffEdgesWF (Ω.pushAbs A) edges := fun e he => by
    obtain ⟨hs, ⟨P, hP, hp⟩, ⟨C, hC, hc, hmem⟩⟩ := hwf_e e he
    exact ⟨hs, ⟨P, by simp [SymState.pushAbs, hP], hp⟩, ⟨C, by simp [SymState.pushAbs, hC], hc, hmem⟩⟩
  have hfr' : ∀ aid, (Ω.pushAbs A).AbsIdFresh aid → env_exec.backs aid = fun _ => pure (SlotValMap.empty ctx) :=
    fun aid haid => hfr aid fun ⟨B, hB, hid⟩ => haid ⟨B, by simp [SymState.pushAbs, hB], hid⟩
  have hio' : ∀ ℓ ∈ (Ω.pushAbs A).allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins := by
    intro ℓ hℓ
    simp only [SymState.allLoans, SymState.pushAbs, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_append] at hℓ
    by_cases h_new : ℓ ∈ loansInAbs A
    · exact hloans' ℓ h_new
    · apply hio ℓ
      simp only [SymState.allLoans, List.mem_append, h_new, or_false] at hℓ ⊢
      exact hℓ
  have hwire_u' : ∀ B ∈ (Ω.pushAbs A).abs, ∀ o r τ,
      (o, r, τ) ∈ ectx.innerIn B.id ++ ectx.innerOut B.id ++ ectx.outerPipeIn B.id ++ ectx.outerPipeOut B.id →
      o ∈ env_exec.usedOrigins := by
    intro B hB o r τ hm
    simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hwire_u B hB o r τ hm
    · simp [hclr.2.1, hclr.2.2.1, hclr.2.2.2.1, hclr.2.2.2.2.1] at hm
  have hret_u' : ∀ B ∈ (Ω.pushAbs A).abs, ∀ k ∈ ectx.retiredWires B.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env_exec.usedOrigins := by
    intro B hB k hk o r hko
    simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hret_u B hB k hk o r hko
    · rw [hclr.2.2.2.2.2] at hk; cases hk
  isplitr; · ipureintro; exact ⟨hwf_c', hwf_e', hEnv, hcoh', hmut', hsr', hfr', hio', hwire_u', hret_u'⟩
  simp only [SymState.pushAbs]
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
  isplitl [Hlist]; · iexact Hlist
  iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
  iexact HA

theorem InterpAbsDag_pushAbs_with_ectx {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx ectx' : EdgeResCtx ctx GF}
    {edges edges' : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec env' : SymExecEnv ctx} {A : RegionAbs}
    (hwf_c' : EdgeResCtxWF (Ω.pushAbs A) ectx')
    (hwf_e' : HandoffEdgesWF (Ω.pushAbs A) edges')
    (hcoh' : ProjSlotTyCoherent (Ω.pushAbs A))
    (hmut' : MutLoanSlotTyCoherent env L U (Ω.pushAbs A))
    (hsr' : SlotResEraseCoherent ctx slotRes L U (· ∈ (Ω.pushAbs A).allLoans))
    (hfr' : ∀ aid, (Ω.pushAbs A).AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty ctx))
    (hio' : ∀ ℓ ∈ (Ω.pushAbs A).allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins)
    (hwire_u' : ∀ B ∈ (Ω.pushAbs A).abs, ∀ o r τ,
      (o, r, τ) ∈ ectx'.innerIn B.id ++ ectx'.innerOut B.id ++ ectx'.outerPipeIn B.id ++ ectx'.outerPipeOut B.id →
      o ∈ env'.usedOrigins)
    (hret_u' : ∀ B ∈ (Ω.pushAbs A).abs, ∀ k ∈ ectx'.retiredWires B.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins)
    (hpres : ∀ B ∈ Ω.abs,
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id) ⊢@{IProp GF}
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env' edges' B (F_abs B.id)) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env' edges' A (F_abs A.id) -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' edges' F_abs (Ω.pushAbs A) env' := by
  unfold InterpAbsDag
  iintro ⟨%⟨_, _, hEnv, _, _, _hsr, _, _, _, _⟩, Hlist⟩ HA
  isplitr; · ipureintro; exact ⟨hwf_c', hwf_e', hEnv, hcoh', hmut', hsr', hfr', hio', hwire_u', hret_u'⟩
  simp only [SymState.pushAbs]
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
  isplitl [Hlist]
  · iapply (dag_bigSepL_congr hpres); iexact Hlist
  · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; iexact HA

theorem InterpAbsDag_pushAbsList {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx ectx' : EdgeResCtx ctx GF}
    {edges edges' : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec env' : SymExecEnv ctx} {As : List RegionAbs}
    (hwf_c' : EdgeResCtxWF (Ω.pushAbsList As) ectx')
    (hwf_e' : HandoffEdgesWF (Ω.pushAbsList As) edges')
    (hcoh' : ProjSlotTyCoherent (Ω.pushAbsList As))
    (hmut' : MutLoanSlotTyCoherent env L U (Ω.pushAbsList As))
    (hsr' : SlotResEraseCoherent ctx slotRes L U (· ∈ (Ω.pushAbsList As).allLoans))
    (hfr' : ∀ aid, (Ω.pushAbsList As).AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty ctx))
    (hio' : ∀ ℓ ∈ (Ω.pushAbsList As).allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins)
    (hwire_u' : ∀ B ∈ (Ω.pushAbsList As).abs, ∀ o r τ,
      (o, r, τ) ∈ ectx'.innerIn B.id ++ ectx'.innerOut B.id ++ ectx'.outerPipeIn B.id ++ ectx'.outerPipeOut B.id →
      o ∈ env'.usedOrigins)
    (hret_u' : ∀ B ∈ (Ω.pushAbsList As).abs, ∀ k ∈ ectx'.retiredWires B.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins)
    (hpres : ∀ B ∈ Ω.abs,
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id) ⊢@{IProp GF}
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env' edges' B (F_abs B.id)) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec -∗
    ([∗list] A ∈ As,
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env' edges' A (F_abs A.id)) -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' edges' F_abs (Ω.pushAbsList As) env' := by
  unfold InterpAbsDag
  iintro ⟨%⟨_, _, hEnv, _, _, _hsr, _, _, _, _⟩, Hlist⟩ HAs
  isplitr; · ipureintro; exact ⟨hwf_c', hwf_e', hEnv, hcoh', hmut', hsr', hfr', hio', hwire_u', hret_u'⟩
  simp only [SymState.pushAbsList]
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
  isplitl [Hlist]
  · iapply (dag_bigSepL_congr hpres); iexact Hlist
  · iexact HAs

/-- Ready-to-call `SlotResEntry (.loan ℓ) τ₂ m ⊢ SlotResEntry (.loan ℓ) ty m` bridge discharged
    directly from `HiEnvEraseCoherent`, `SlotResEraseCoherent`, and `MutLoanSlotTyCoherent` (`Compose` & `End`). -/
theorem MutLoanSlotTyCoherent_slotResEntry_compat {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {Ω : SymState} {A₁ : RegionAbs} {ℓ : LLBC.Loan} {v : SymVal} {ty : SymTy} {m : SlotValMap ctx}
    (hEnv : HiEnvEraseCoherent env ctx bridge)
    (hRes : SlotResEraseCoherent ctx slotRes L U (· ∈ Ω.allLoans))
    (hmut : MutLoanSlotTyCoherent env L U Ω)
    (hA₁ : A₁ ∈ Ω.abs) (he₁ : .borrowMut ℓ v ∈ A₁.entries)
    (hv : v.hasNoLoansOrBorrows = true)
    (hloan : hasLoanMutAt Ω ℓ ty) :
    ∃ τ₂, v.absBorrowMutPointeeTy? = some τ₂ ∧
      (SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ) τ₂ m ⊢@{IProp GF}
        SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ) ty m) := by
  obtain ⟨τ₂, hτ₂, _, hwf_sl, hmatch⟩ := hmut A₁ hA₁ (.borrowMut ℓ v) he₁ ℓ v rfl hv
  have hℓ : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr
    (Or.inr (Or.inr (Or.inr ⟨A₁, hA₁, List.any_eq_true.mpr ⟨.borrowMut ℓ v, he₁, by simp [AbsProjEntry.containsLoan]⟩⟩)))
  refine ⟨τ₂, hτ₂, SlotResEntry_mutLoan_compat hEnv hRes ?_ hℓ⟩
  rcases hmatch ty hloan with ⟨heq, her⟩ | ⟨e₁, e₂, len, rfl, rfl, heq_e, her_e, hnb_e, hU_some⟩
  · exact Or.inl ⟨heq, her⟩
  · refine Or.inr ⟨e₁, e₂, len, rfl, rfl, heq_e, her_e, hnb_e, hU_some, fun H_elem he2 => ?_⟩
    rcases hwf_sl e₁ rfl with hnone | ⟨len', hlen', hwf⟩
    · rw [hU_some] at hnone; cases hnone
    · rw [hU_some] at hlen'; cases hlen'
      exact hwf H_elem ((hEnv heq_e her_e).1.trans he2)

theorem InterpAbsShrDag_focus_abs_update_F_reqs
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs aid) A (F_abs aid) ∗
      (∀ (A' : RegionAbs) (fs' : List AbsEntryFrac) (reqs' : List (LLBC.Loan × Qp)),
        ⌜A'.id = aid ∧
          (∀ p ∈ reqs', ∃ snap, .loanShr p.1 snap ∈ A'.entries) ∧
          (reqs'.map Prod.fst).Nodup ∧
          (∀ p ∈ reqs', ∀ B ∈ (Ω.removeAbs aid).abs, ∀ q ∈ shrReqs B.id, p.1 ≠ q.1)⌝ -∗
        OwnAbsShrEntry env L Γ Γ_symB S γt reqs' A' fs' -∗
        InterpAbsShrDag env L Γ Γ_symB S γt
          (fun id => if id == aid then reqs' else shrReqs id)
          (fun id => if id == aid then fs' else F_abs id)
          (Ω.updateAbs aid (fun _ => A'))) := by
  have hAid : A.id = aid := dag_findAbs?_id hA
  have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  unfold InterpAbsShrDag
  iintro ⟨%⟨hnd_r, hmem_r, hfr_r⟩, Hlist⟩
  ihave Hcons := (BigSepL.bigSepL_perm (PROP := IProp GF) hpermΩ).1 $$ Hlist
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hcons with ⟨HA, Hrest⟩
  irevert HA; rw [hAid]; iintro HA
  isplitl [HA]; · iexact HA
  iintro %A' %fs' %reqs' %⟨hid', hmem', hnd_reqs', hdisj_reqs'⟩ HA'
  let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id => if id == aid then reqs' else shrReqs id
  have hperm' := updateAbs_abs_perm_aux Ω.abs aid A (fun _ => A') hA huniq
  have hne_rem : ∀ B ∈ (Ω.removeAbs aid).abs, B.id ≠ aid := fun B hB => by
    have hb := (List.mem_filter.mp hB).2; simpa using hb
  have hfm_rem_eq : ∀ xs : List RegionAbs, (∀ B ∈ xs, B.id ≠ aid) →
      (xs.flatMap fun B => shrReqs' B.id) = (xs.flatMap fun B => shrReqs B.id) := by
    intro xs hne
    induction xs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.flatMap_cons, shrReqs', beq_false_of_ne (hne B (.head _)),
        Bool.false_eq_true, ↓reduceIte, ih fun X hX => hne X (.tail _ hX)]
  have hperm_orig_reqs : (Ω.abs.flatMap fun B => shrReqs B.id).Perm
      (shrReqs A.id ++ ((Ω.removeAbs aid).abs.flatMap fun B => shrReqs B.id)) := by
    have h1 := dag_perm_flatMap (fun B => shrReqs B.id) hpermΩ
    simpa only [List.flatMap_cons] using h1
  have hnd_rem_reqs : (((Ω.removeAbs aid).abs.flatMap fun B => shrReqs B.id).map Prod.fst).Nodup := by
    have hnd1 := ((hperm_orig_reqs.map Prod.fst).nodup_iff).mp hnd_r
    simp only [List.map_append] at hnd1
    exact (List.nodup_append.mp hnd1).2.1
  have hperm_new_reqs : ((Ω.updateAbs aid (fun _ => A')).abs.flatMap fun B => shrReqs' B.id).Perm
      (reqs' ++ ((Ω.removeAbs aid).abs.flatMap fun B => shrReqs B.id)) := by
    have h1 := dag_perm_flatMap (fun B => shrReqs' B.id) hperm'
    dsimp only [SymState.updateAbs, SymState.removeAbs] at h1 ⊢
    simpa only [List.flatMap_cons, shrReqs', hid', beq_self_eq_true, ↓reduceIte,
      hfm_rem_eq (Ω.abs.filter fun B => B.id != aid) hne_rem] using h1
  isplitr
  · ipureintro
    refine ⟨?_, fun B hB p hp => ?_, fun bid hfb => ?_⟩
    · refine ((hperm_new_reqs.map Prod.fst).nodup_iff).mpr ?_
      simp only [List.map_append]
      refine List.nodup_append.mpr ⟨hnd_reqs', hnd_rem_reqs, fun ℓ h1 ℓ' h2 heq => ?_⟩
      subst heq
      rw [List.mem_map] at h1 h2
      rcases h1 with ⟨p, hp, rfl⟩
      rcases h2 with ⟨q, hq, hqeq⟩
      rw [List.mem_flatMap] at hq
      rcases hq with ⟨B, hB, hqB⟩
      exact hdisj_reqs' p hp B hB q hqB hqeq.symm
    · rcases List.mem_cons.mp (hperm'.subset hB) with rfl | hrem
      · dsimp only [shrReqs'] at hp
        simp only [hid', beq_self_eq_true, ↓reduceIte] at hp
        exact hmem' p hp
      · dsimp only [shrReqs'] at hp
        simp only [beq_false_of_ne (hne_rem B hrem), Bool.false_eq_true, ↓reduceIte] at hp
        exact hmem_r B (hpermΩ.symm.subset (.tail _ hrem)) p hp
    · have hne_bid : bid ≠ aid := by
        rintro rfl
        exact hfb ⟨A', hperm'.symm.subset (.head _), hid'⟩
      dsimp only [shrReqs']
      simp only [beq_false_of_ne hne_bid, Bool.false_eq_true, ↓reduceIte]
      apply hfr_r bid; rintro ⟨Q, hQ, hqid⟩
      rcases List.mem_cons.mp (hpermΩ.subset hQ) with rfl | hrem
      · exact hfb ⟨A', hperm'.symm.subset (.head _), hid'.trans (hAid.symm.trans hqid)⟩
      · exact hfb ⟨Q, hperm'.symm.subset (.tail _ hrem), hqid⟩
  · dsimp only [SymState.updateAbs]
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm').2
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [HA']; · simp only [hid', beq_self_eq_true, ↓reduceIte]; iexact HA'
    have hcongr : ([∗list] B ∈ (Ω.removeAbs aid).abs,
        OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs B.id) B (F_abs B.id)) ⊢@{IProp GF}
        ([∗list] B ∈ (Ω.removeAbs aid).abs,
          OwnAbsShrEntry env L Γ Γ_symB S γt
            (if B.id == aid then reqs' else shrReqs B.id) B
            (if B.id == aid then fs' else F_abs B.id)) :=
      dag_bigSepL_congr fun B hB => by
        have hne : B.id ≠ aid := hne_rem B hB
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact .rfl
    dsimp only [SymState.removeAbs] at hcongr
    iapply hcongr
    irevert Hrest; dsimp only [SymState.removeAbs]; iintro Hrest; iexact Hrest

theorem InterpAbsShrDag_focus_abs_update_F
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs aid) A (F_abs aid) ∗
      (∀ (A' : RegionAbs) (fs' : List AbsEntryFrac),
        ⌜A'.id = aid ∧ ∀ p ∈ shrReqs aid, ∃ snap, .loanShr p.1 snap ∈ A'.entries⌝ -∗
        OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs aid) A' fs' -∗
        InterpAbsShrDag env L Γ Γ_symB S γt shrReqs
          (fun id => if id == aid then fs' else F_abs id) (Ω.updateAbs aid (fun _ => A'))) := by
  have hAid : A.id = aid := dag_findAbs?_id hA
  have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  have hpeek : InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      ⌜((Ω.abs.flatMap fun B => shrReqs B.id).map Prod.fst).Nodup⌝ ∗
        InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω := by
    unfold InterpAbsShrDag
    iintro ⟨#%⟨hnd, hmem, hfr⟩, Hlist⟩
    isplitr; · ipureintro; exact hnd
    isplitr; · ipureintro; exact ⟨hnd, hmem, hfr⟩
    iexact Hlist
  refine hpeek.trans ?_
  iintro ⟨%hnd_r, Hdag⟩
  have hperm_orig : (Ω.abs.flatMap fun B => shrReqs B.id).Perm
      (shrReqs aid ++ ((Ω.removeAbs aid).abs.flatMap fun B => shrReqs B.id)) := by
    have h1 := dag_perm_flatMap (fun B => shrReqs B.id) hpermΩ
    simpa only [List.flatMap_cons, hAid] using h1
  have hnd_split := (List.nodup_append.mp (by
    simpa only [List.map_append] using ((hperm_orig.map Prod.fst).nodup_iff).mp hnd_r))
  have hnd_aid : ((shrReqs aid).map Prod.fst).Nodup := hnd_split.1
  have hdisj_aid : ∀ p ∈ shrReqs aid, ∀ B ∈ (Ω.removeAbs aid).abs, ∀ q ∈ shrReqs B.id, p.1 ≠ q.1 := by
    intro p hp B hB q hq heq
    exact hnd_split.2.2 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      q.1 (List.mem_map.mpr ⟨q, List.mem_flatMap.mpr ⟨B, hB, hq⟩, rfl⟩) heq
  icases (InterpAbsShrDag_focus_abs_update_F_reqs hA huniq) $$ Hdag with ⟨HA, Hw⟩
  isplitl [HA]; · iexact HA
  iintro %A' %fs' %⟨hid', hmem'⟩ HA'
  ihave Hdag' := Hw $$ %A' %fs' %(shrReqs aid) %⟨hid', hmem', hnd_aid, hdisj_aid⟩ HA'
  have hreq_eq : (fun id => if id == aid then shrReqs aid else shrReqs id) = shrReqs := by
    funext id; by_cases h : id = aid <;> simp [h]
  have hent :
      InterpAbsShrDag env L Γ Γ_symB S γt
        (fun id => if id == aid then shrReqs aid else shrReqs id)
        (fun id => if id == aid then fs' else F_abs id) (Ω.updateAbs aid (fun _ => A')) ⊢@{IProp GF}
      InterpAbsShrDag env L Γ Γ_symB S γt shrReqs
        (fun id => if id == aid then fs' else F_abs id) (Ω.updateAbs aid (fun _ => A')) := by
    rw [hreq_eq]
  iapply hent; iexact Hdag'

theorem InterpAbsShrDag_focus_abs
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs aid) A (F_abs aid) ∗
      (∀ A' : RegionAbs,
        ⌜A'.id = aid ∧ ∀ p ∈ shrReqs aid, ∃ snap, .loanShr p.1 snap ∈ A'.entries⌝ -∗
        OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs aid) A' (F_abs aid) -∗
        InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs (Ω.updateAbs aid (fun _ => A'))) := by
  refine (InterpAbsShrDag_focus_abs_update_F hA huniq).trans ?_
  iintro ⟨HA, Hw⟩; isplitl [HA]; · iexact HA
  iintro %A' Hhp HA'
  ihave Hdag := Hw $$ %A' %(F_abs aid) Hhp HA'
  have hfeq : (fun id => if id == aid then F_abs aid else F_abs id) = F_abs := by
    funext id; by_cases h : id = aid <;> simp [h]
  have hent :
      InterpAbsShrDag env L Γ Γ_symB S γt shrReqs
        (fun id => if id == aid then F_abs aid else F_abs id) (Ω.updateAbs aid (fun _ => A')) ⊢@{IProp GF}
      InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs (Ω.updateAbs aid (fun _ => A')) := by
    rw [hfeq]
  iapply hent; iexact Hdag

theorem InterpAbsShrDag_pushAbs
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {A : RegionAbs}
    (hf : Ω.AbsIdFresh A.id)
    (reqs : List (LLBC.Loan × Qp) := [])
    (hnd_reqs : (reqs.map Prod.fst).Nodup := by simp)
    (hdisj_reqs : ∀ p ∈ reqs, ∀ B ∈ Ω.abs, ∀ q ∈ shrReqs B.id, p.1 ≠ q.1 := by intro _ hp; cases hp)
    (hmem_reqs : ∀ p ∈ reqs, ∃ snap, .loanShr p.1 snap ∈ A.entries := by intro _ hp; cases hp) :
    InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω -∗
    OwnAbsShrEntry env L Γ Γ_symB S γt reqs A (F_abs A.id) -∗
    InterpAbsShrDag env L Γ Γ_symB S γt
      (fun id => if id == A.id then reqs else shrReqs id) F_abs (Ω.pushAbs A) := by
  let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id => if id == A.id then reqs else shrReqs id
  unfold InterpAbsShrDag
  iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩ HA
  have hne_old : ∀ B ∈ Ω.abs, B.id ≠ A.id := fun B hB he => hf ⟨B, hB, he⟩
  have hfm_old : (Ω.abs.flatMap fun B => shrReqs' B.id) = Ω.abs.flatMap fun B => shrReqs B.id := by
    have haux : ∀ xs : List RegionAbs, (∀ B ∈ xs, B.id ≠ A.id) →
        (xs.flatMap fun B => shrReqs' B.id) = xs.flatMap fun B => shrReqs B.id := by
      intro xs hne; induction xs with
      | nil => rfl
      | cons B Bs ih =>
        simp only [List.flatMap_cons, shrReqs', beq_false_of_ne (hne B (.head _)),
          Bool.false_eq_true, ↓reduceIte, ih fun X hX => hne X (.tail _ hX)]
    exact haux Ω.abs hne_old
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hfm_old, shrReqs', beq_self_eq_true, ↓reduceIte, List.map_append]
      refine List.nodup_append.mpr ⟨hnd, hnd_reqs, fun ℓ h1 ℓ' h2 heq => ?_⟩
      subst heq
      rw [List.mem_map] at h1 h2
      rcases h1 with ⟨q, hq, rfl⟩
      rcases h2 with ⟨p, hp, hpeq⟩
      rw [List.mem_flatMap] at hq
      rcases hq with ⟨B, hB, hqB⟩
      exact hdisj_reqs p hp B hB q hqB hpeq
    · intro B hB p hp
      simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · dsimp only [shrReqs'] at hp
        simp only [beq_false_of_ne (hne_old B hB), Bool.false_eq_true, ↓reduceIte] at hp
        exact hmem B hB p hp
      · dsimp only [shrReqs'] at hp
        simp only [beq_self_eq_true, ↓reduceIte] at hp
        exact hmem_reqs p hp
    · intro bid hfb
      have hne_bid : bid ≠ A.id := fun he => hfb ⟨A, by simp [SymState.pushAbs], he.symm⟩
      dsimp only [shrReqs']
      simp only [beq_false_of_ne hne_bid, Bool.false_eq_true, ↓reduceIte]
      exact hfr bid fun ⟨B, hB, hid⟩ => hfb ⟨B, by simp [SymState.pushAbs, hB], hid⟩
  · simp only [SymState.pushAbs]
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hlist]
    · iapply (dag_bigSepL_congr fun B hB => by
        simp only [beq_false_of_ne (hne_old B hB), Bool.false_eq_true, ↓reduceIte]
        exact .rfl)
      iexact Hlist
    · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)
        (Φ := fun _ x => OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs' x.id) x (F_abs x.id))).mpr
      dsimp only [shrReqs']
      simp only [beq_self_eq_true, ↓reduceIte]
      iexact HA

private theorem dag_substLoan_inj_of_ne_new (ℓ_new ℓ_old : LLBC.Loan)
    {ℓ₁ ℓ₂ : LLBC.Loan} (h1 : ℓ₁ ≠ ℓ_new) (h2 : ℓ₂ ≠ ℓ_new)
    (heq : (if ℓ₁ == ℓ_old then ℓ_new else ℓ₁) = (if ℓ₂ == ℓ_old then ℓ_new else ℓ₂)) :
    ℓ₁ = ℓ₂ := by
  by_cases ha : ℓ₁ = ℓ_old <;> by_cases hb : ℓ₂ = ℓ_old
  · exact ha.trans hb.symm
  · simp [ha, hb] at heq; exact absurd heq.symm h2
  · simp [ha, hb] at heq; exact absurd heq h1
  · simpa [ha, hb] using heq

private theorem dag_interpAbsEntryF_substLoan_symB (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (e : AbsProjEntry) (f : AbsEntryFrac) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : e.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false) :
    InterpAbsEntryF env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt (e.substLoan ℓ_new ℓ_old)
        (f.substLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      InterpAbsEntryF env L Γ Γ_symB S γt e f := by
  cases e with
  | borrowShr ℓ ty =>
    dsimp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, InterpAbsEntryF]
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; simp [AbsProjEntry.containsLoan] at hfresh
    rw [ovs_substLoan_loan_eq hL_new hL_ne hne]
    cases f with
    | sub _ => dsimp only [AbsEntryFrac.substLoan]; cases S.get? (L ℓ) <;> exact .rfl
    | _ => dsimp only [AbsEntryFrac.substLoan]; exact .rfl
  | borrowMut ℓ val =>
    dsimp only [AbsProjEntry.substLoan]
    by_cases hig : ∃ t, val = .ignored t
    · obtain ⟨t, rfl⟩ := hig
      simp only [SymVal.substLoan, InterpAbsEntryF]
      cases f with
      | sub _ => isplit <;> iintro %hf <;> cases hf
      | _ => dsimp only [AbsEntryFrac.substLoan]; exact .rfl
    · have hne_ig : ∀ t, val ≠ .ignored t := fun t h => hig ⟨t, h⟩
      have hne_sub : ∀ t, val.substLoan ℓ_new ℓ_old ≠ .ignored t := fun t heq => by
        rw [ovs_substLoan_eq_ignored_iff] at heq; exact hne_ig t heq
      have hrwL (val' : SymVal) (hne' : ∀ t, val' ≠ .ignored t)
          (L'' : LLBC.Loan → LLBC.Loan) (ΓB'' : SymBValEnv) (f' : AbsEntryFrac) (ℓ' : LLBC.Loan) :
          InterpAbsEntryF env L'' Γ ΓB'' S γt (.borrowMut ℓ' val') f' =
            match f' with
            | .sub F_in => iprop(∃ (τ_v : SymTy) (v_llbc : LLBCVal),
                OwnValLoanFrac env L'' Γ ΓB'' S γt F_in val' τ_v v_llbc)
            | _ => iprop(⌜False⌝) := by
        cases val' <;> try rfl
        exact absurd rfl (hne' _)
      rw [hrwL (val.substLoan ℓ_new ℓ_old) hne_sub L' (Γ_symB.substLoan ℓ_new ℓ_old) (f.substLoan ℓ_new ℓ_old),
          hrwL val hne_ig L Γ_symB f]
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfresh
      have hfr_symB : ∀ σ entry, val.containsSymB σ = true →
          Γ_symB.get? σ = some entry →
          entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false :=
        fun σ entry hs => hfresh_symB σ entry (by simpa [ovsAbsEntryContainsSymB] using hs)
      cases f with
      | sub F_in =>
        dsimp only [AbsEntryFrac.substLoan]
        isplit <;> iintro ⟨%τ_v, %v_llbc, H⟩ <;> iexists τ_v, v_llbc
        · iapply (OwnValLoanFrac_substLoan_rename_symB env Γ Γ_symB S γt F_in val τ_v v_llbc ℓ_new ℓ_old
            hL_new hL_ne hfresh.2 hfr_symB).mp
          iexact H
        · iapply (OwnValLoanFrac_substLoan_rename_symB env Γ Γ_symB S γt F_in val τ_v v_llbc ℓ_new ℓ_old
            hL_new hL_ne hfresh.2 hfr_symB).mpr
          iexact H
      | _ => dsimp only [AbsEntryFrac.substLoan]; exact .rfl
  | loanShr ℓ snap =>
    dsimp only [AbsProjEntry.substLoan, InterpAbsEntryF]
    simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfresh
    have hL_eq := ovs_substLoan_loan_eq hL_new hL_ne hfresh.1.symm
    have hfr_symB : ∀ σ entry, snap.containsSymB σ = true →
        Γ_symB.get? σ = some entry →
        entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false :=
      fun σ entry hs => hfresh_symB σ entry (by simpa [ovsAbsEntryContainsSymB] using hs)
    rw [hL_eq]
    cases S.get? (L ℓ) with
    | none =>
      cases f with
      | sub F_in =>
        dsimp only [AbsEntryFrac.substLoan]
        isplit <;> iintro ⟨%τ_s, %u_s, H⟩ <;> iexists τ_s, u_s
        · iapply (OwnValLoanFrac_substLoan_rename_symB env Γ Γ_symB S γt F_in snap τ_s u_s ℓ_new ℓ_old
            hL_new hL_ne hfresh.2 hfr_symB).mp; iexact H
        · iapply (OwnValLoanFrac_substLoan_rename_symB env Γ Γ_symB S γt F_in snap τ_s u_s ℓ_new ℓ_old
            hL_new hL_ne hfresh.2 hfr_symB).mpr; iexact H
      | _ => dsimp only [AbsEntryFrac.substLoan]; exact .rfl
    | some pin =>
      cases hos : pin.ownsSnap with
      | true =>
        simp only [hos, ↓reduceIte]
        cases f with
        | sub _ => isplit <;> iintro %hf <;> cases hf
        | _ => dsimp only [AbsEntryFrac.substLoan]; exact .rfl
      | false =>
        simp only [hos, Bool.false_eq_true, ↓reduceIte]
        cases f with
        | sub F_in =>
          dsimp only [AbsEntryFrac.substLoan]
          isplit <;> iintro ⟨%τ_s, H⟩ <;> iexists τ_s
          · iapply (OwnValLoanFrac_substLoan_rename_symB env Γ Γ_symB S γt F_in snap τ_s pin.valLlbc
              ℓ_new ℓ_old hL_new hL_ne hfresh.2 hfr_symB).mp; iexact H
          · iapply (OwnValLoanFrac_substLoan_rename_symB env Γ Γ_symB S γt F_in snap τ_s pin.valLlbc
              ℓ_new ℓ_old hL_new hL_ne hfresh.2 hfr_symB).mpr; iexact H
        | _ => dsimp only [AbsEntryFrac.substLoan]; exact .rfl
  | projBorrows σ ty R =>
    dsimp only [AbsProjEntry.substLoan, InterpAbsEntryF]
    cases f with
    | none =>
      dsimp only [AbsEntryFrac.substLoan, InterpAbsEntry]
      rw [SymBValEnv.get?_substLoan]
      cases hget : Γ_symB.get? σ with
      | none => exact .rfl
      | some entry =>
        dsimp only [Option.map_some]
        have hfr_e := hfresh_symB σ entry (by simp [ovsAbsEntryContainsSymB]) hget
        rw [symBInnerTokBag_substLoan env.krate S γt R entry ℓ_new ℓ_old hL_new hL_ne
          (Bool.eq_false_iff.mpr fun hc => by
            have := SymBInnerSnap.containsLoan_of_containsBorrowShrRes hc
            rw [hfr_e.2] at this; cases this)]
        dsimp only [SymBValEntry.substLoan]
        rw [typedValShrTokBag_substLoan env.krate S γt R entry.fracMap ℓ_new ℓ_old hL_new hL_ne
          entry.valSym entry.origTy (Bool.eq_false_iff.mpr fun hc => by
            have hl := SymVal.containsLoan_of_containsBorrowShrRes hc
            rw [hfr_e.1] at hl; cases hl)]
        exact .rfl
    | parked | shr _ | sub _ => dsimp only [AbsEntryFrac.substLoan]; isplit <;> iintro ⟨%hf, _⟩ <;> cases hf
  | loanMut _ _ | projLoans _ _ _ | symProj _ _ _ _ =>
    dsimp only [AbsProjEntry.substLoan, InterpAbsEntryF, InterpAbsEntry]
    cases f with
    | sub _ => isplit <;> iintro ⟨%hf, _⟩ <;> cases hf
    | _ => dsimp only [AbsEntryFrac.substLoan]; exact .rfl

private theorem dag_interpAbsEntriesF_substLoan_symB (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (es : List AbsProjEntry) (fs : List AbsEntryFrac) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : ∀ e ∈ es, e.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ e ∈ es, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false) :
    InterpAbsEntriesF env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
        (es.map (AbsProjEntry.substLoan ℓ_new ℓ_old))
        (fs.map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) ⊣⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt es fs := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => simp only [List.map_nil]; exact .rfl
    | cons _ _ => simp only [List.map_nil]; unfold InterpAbsEntriesF; isplit <;> iintro ⟨%hl, _⟩ <;> simp at hl
  | cons e es ih =>
    cases fs with
    | nil => simp only [List.map_cons]; unfold InterpAbsEntriesF; isplit <;> iintro ⟨%hl, _⟩ <;> simp at hl
    | cons f fs =>
      simp only [List.map_cons]
      refine (InterpAbsEntriesF_cons ..).trans ?_
      refine BI.BiEntails.trans (BI.sep_congr
        (dag_interpAbsEntryF_substLoan_symB env Γ Γ_symB S γt e f ℓ_new ℓ_old hL_new hL_ne
          (hfresh e (.head _)) (hfresh_symB e (.head _)))
        (ih fs (fun g hg => hfresh g (.tail _ hg)) (fun g hg => hfresh_symB g (.tail _ hg)))) ?_
      exact (InterpAbsEntriesF_cons ..).symm

theorem InterpAbsShrDag_substLoan
    {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh_symB : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false) :
    InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      InterpAbsShrDag env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
        (fun aid => (shrReqs aid).map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q))
        (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old))
        (Ω.substLoan ℓ_new ℓ_old) := by
  let shrReqs' : AbsId → List (LLBC.Loan × Qp) :=
    fun aid => (shrReqs aid).map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q)
  let F_abs' : AbsId → List AbsEntryFrac :=
    fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
  unfold InterpAbsShrDag
  iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩
  have hfr_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.containsLoan ℓ_new = false := fun A hA e he => by
    cases hc : e.containsLoan ℓ_new
    · rfl
    · exact absurd (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩))) hfresh
  have hmem_ne : ∀ A ∈ Ω.abs, ∀ p ∈ shrReqs A.id, p.1 ≠ ℓ_new := fun A hA p hp heq => by
    obtain ⟨snap, hsn⟩ := hmem A hA p hp
    have hc := hfr_abs A hA (.loanShr p.1 snap) hsn
    simp [AbsProjEntry.containsLoan, heq] at hc
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · have hmap_eq :
          (((Ω.substLoan ℓ_new ℓ_old).abs.flatMap fun A => shrReqs' A.id).map Prod.fst) =
            ((Ω.abs.flatMap fun A => shrReqs A.id).map Prod.fst).map
              (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) := by
        simp only [SymState.substLoan, List.flatMap_map, RegionAbs.substLoan]
        clear hnd hmem hfr hfr_abs hmem_ne
        induction Ω.abs with
        | nil => rfl
        | cons A As ih =>
          simp only [List.flatMap_cons, List.map_append, shrReqs', List.map_map, Function.comp_def] at ih ⊢
          rw [ih]
      rw [hmap_eq]
      have hinj : ∀ a ∈ (Ω.abs.flatMap fun A => shrReqs A.id).map Prod.fst,
          ∀ b ∈ (Ω.abs.flatMap fun A => shrReqs A.id).map Prod.fst,
          (if a == ℓ_old then ℓ_new else a) = (if b == ℓ_old then ℓ_new else b) → a = b := by
        intro a ha b hb heq
        rw [List.mem_map] at ha hb
        rcases ha with ⟨pa, hpa, rfl⟩
        rcases hb with ⟨pb, hpb, rfl⟩
        rw [List.mem_flatMap] at hpa hpb
        rcases hpa with ⟨Aa, hAa, hpaA⟩
        rcases hpb with ⟨Ab, hAb, hpbA⟩
        exact dag_substLoan_inj_of_ne_new ℓ_new ℓ_old
          (hmem_ne Aa hAa pa hpaA) (hmem_ne Ab hAb pb hpbA) heq
      clear hmap_eq
      have nodup_map_on : ∀ (l : List LLBC.Loan), l.Nodup →
          (∀ a ∈ l, ∀ b ∈ l, (if a == ℓ_old then ℓ_new else a) = (if b == ℓ_old then ℓ_new else b) → a = b) →
          (l.map fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ).Nodup := by
        intro l hl hi; induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hl; rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hl.2 fun a ha b hb => hi a (.tail _ ha) b (.tail _ hb)⟩
          rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
          exact hl.1 ((hi y (.tail _ hy) x (.head _) heq) ▸ hy)
      exact nodup_map_on _ hnd hinj
    · intro B hB p' hp'
      simp only [SymState.substLoan, List.mem_map] at hB
      rcases hB with ⟨A, hA, rfl⟩
      dsimp only [shrReqs', RegionAbs.substLoan] at hp'
      rw [List.mem_map] at hp'
      rcases hp' with ⟨p, hp, rfl⟩
      obtain ⟨snap, hsn⟩ := hmem A hA p hp
      exact ⟨snap.substLoan ℓ_new ℓ_old,
        List.mem_map.mpr ⟨.loanShr p.1 snap, hsn, rfl⟩⟩
    · intro bid hfb
      have hfb₀ : Ω.AbsIdFresh bid := fun ⟨A, hA, hid⟩ =>
        hfb ⟨A.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨A, hA, rfl⟩, hid⟩
      dsimp only [shrReqs']
      simp only [hfr bid hfb₀, List.map_nil]
  · simp only [SymState.substLoan]
    rw [BigSepL.bigSepL_map]
    have hstep : ∀ A ∈ Ω.abs,
        OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs A.id) A (F_abs A.id) ⊢@{IProp GF}
          OwnAbsShrEntry env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
            (shrReqs' (A.substLoan ℓ_new ℓ_old).id) (A.substLoan ℓ_new ℓ_old)
            (F_abs' (A.substLoan ℓ_new ℓ_old).id) := by
      intro A hA
      have hent : InterpAbsEntriesF env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
          (A.substLoan ℓ_new ℓ_old).entries (F_abs' A.id) ⊣⊢@{IProp GF}
          InterpAbsEntriesF env L Γ Γ_symB S γt A.entries (F_abs A.id) :=
        dag_interpAbsEntriesF_substLoan_symB env Γ Γ_symB S γt A.entries (F_abs A.id) ℓ_new ℓ_old
          hL_new hL_ne (hfr_abs A hA) (hfresh_symB A hA)
      have hreq : ∀ reqs : List (LLBC.Loan × Qp),
          (∀ p ∈ reqs, p.1 ≠ ℓ_new) →
          InterpAbsLoanShrIn S L' γt (reqs.map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q)) ⊣⊢@{IProp GF}
            InterpAbsLoanShrIn S L γt reqs := fun reqs hne_r => by
        induction reqs with
        | nil => simp only [List.map_nil]; exact .rfl
        | cons p reqs ih =>
          simp only [List.map_cons]
          refine (InterpAbsLoanShrIn_cons S L' γt _ _).trans ?_
          refine .trans ?_ (InterpAbsLoanShrIn_cons S L γt p reqs).symm
          rw [ovs_substLoan_loan_eq hL_new hL_ne (hne_r p (.head _))]
          exact BI.sep_congr .rfl (ih fun q hq => hne_r q (.tail _ hq))
      have hid_eq : (A.substLoan ℓ_new ℓ_old).id = A.id := rfl
      dsimp only [F_abs']
      rw [hid_eq]
      cases hr : shrReqs A.id with
      | nil =>
        rw [OwnAbsShrEntry_nil]
        have hr' : shrReqs' A.id = [] := by
          dsimp only [shrReqs']; rw [hr]; rfl
        rw [hr', OwnAbsShrEntry_nil]
        exact hent.2
      | cons p rest =>
        have hreq_eq := hreq (p :: rest) (fun q hq => hmem_ne A hA q (hr ▸ hq))
        have hr' : shrReqs' A.id =
            (if p.1 == ℓ_old then ℓ_new else p.1, p.2) ::
              rest.map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q) := by
          dsimp only [shrReqs']; rw [hr]; rfl
        unfold OwnAbsShrEntry
        dsimp only; rw [hr']
        iintro H Hpool Hreqs
        have hreq_eq' : InterpAbsLoanShrIn S L' γt
            ((if p.1 == ℓ_old then ℓ_new else p.1, p.2) ::
              rest.map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q)) ⊢@{IProp GF}
            InterpAbsLoanShrIn S L γt (p :: rest) := hreq_eq.1
        ihave Hreqs0 := hreq_eq' $$ Hreqs
        imod H $$ Hpool Hreqs0 with ⟨Hpool', Hent⟩
        imodintro; isplitl [Hpool']; · iexact Hpool'
        iapply hent.2; iexact Hent
    iapply (dag_bigSepL_congr hstep); iexact Hlist

private theorem dag_containsSymB_false_of_hasNoSymB :
    ∀ (v : SymVal), v.hasNoSymB = true → ∀ σ, v.containsSymB σ = false
  | .symB _ _, h, _ => by simp [SymVal.hasNoSymB] at h
  | .borrowMut _ inner, h, σ | .loanShr _ inner, h, σ | .box inner, h, σ => by
    simpa [SymVal.containsSymB] using
      dag_containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .tuple fs, h, σ | .variant _ _ _ fs, h, σ | .array _ fs, h, σ | .slice _ fs, h, σ => by
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
    simp only [SymVal.containsSymB, List.any_eq_false]
    intro ⟨f, hf⟩ _
    have hno : f.hasNoSymB = true := by
      cases hb : f.hasNoSymB with
      | true => rfl
      | false => have := h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩); simp [hb] at this
    rw [dag_containsSymB_false_of_hasNoSymB f hno σ]; decide
  | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _
  | .boxDerefPtr _ _, _, _ | .bot _, _, _ | .loanMut _ _, _, _
  | .borrowShr _ _, _, _ | .borrowRes _ _, _, _ | .borrowFake _, _, _
  | .sym _ _, _, _ | .ignored _, _, _ => by simp [SymVal.containsSymB]
termination_by v => sizeOf v

private theorem dag_map_attach_substSymB (σ_new σ_old : SymId) (fs : List SymVal) :
    (fs.attach.map fun x => x.val.substSymB σ_new σ_old) = fs.map (SymVal.substSymB σ_new σ_old) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (f.substSymB σ_new σ_old :: ·) ih

private theorem dag_containsSym_list_false {σ : SymId} {fs : List SymVal}
    (h : (fs.attach.any fun f => f.val.containsSym σ) = false) :
    ∀ f ∈ fs, f.containsSym σ = false := by
  rw [List.any_eq_false] at h
  intro f hf; exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))

private theorem dag_substSymB_slice_match_iff (σ_new σ_old : SymId) (v : SymVal) (N : Nat) :
    (match v.substSymB σ_new σ_old with
      | .slice _ es => es.length = N | _ => True) ↔
      (match v with
      | .slice _ es => es.length = N | _ => True) := by
  cases v <;> simp [SymVal.substSymB]

private theorem dag_substSymB_eq_ignored_iff (σ_new σ_old : SymId) (v : SymVal) (t : SymTy) :
    v.substSymB σ_new σ_old = .ignored t ↔ v = .ignored t := by
  cases v <;> simp [SymVal.substSymB]

private theorem dag_stripPatterns_substSymB (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB' : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (v : SymVal) (v_llbc : LLBCVal) (σ_new σ_old : SymId) (τ : SymTy)
    (hnot₁ : ∀ t ℓ σ snap, v.substSymB σ_new σ_old ≠ .bot t ∧
      v.substSymB σ_new σ_old ≠ .loanMut ℓ t ∧ v.substSymB σ_new σ_old ≠ .ignored t ∧
      v.substSymB σ_new σ_old ≠ .sym σ t ∧ v.substSymB σ_new σ_old ≠ .symB σ t ∧
      v.substSymB σ_new σ_old ≠ .loanShr ℓ snap)
    (hnot₂ : ∀ t ℓ σ snap, v ≠ .bot t ∧ v ≠ .loanMut ℓ t ∧ v ≠ .ignored t ∧
      v ≠ .sym σ t ∧ v ≠ .symB σ t ∧ v ≠ .loanShr ℓ snap)
    (hcore : OwnValLoanFrac env L Γ Γ_symB' S γt F (v.substSymB σ_new σ_old) (ovsStripPatterns τ) v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v (ovsStripPatterns τ) v_llbc) :
    OwnValLoanFrac env L Γ Γ_symB' S γt F (v.substSymB σ_new σ_old) τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc :=
  (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB' S γt F _ v_llbc hnot₁ τ).trans
    (hcore.trans (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F v v_llbc hnot₂ τ).symm)

mutual
  private theorem dag_ownValLoanFrac_substSymB_aux (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (σ_new σ_old : SymId)
      (hΓB_new : Γ_symB'.get? σ_new = Γ_symB.get? σ_old)
      (hΓB_ne : ∀ σ, σ ≠ σ_new → Γ_symB'.get? σ = Γ_symB.get? σ) :
      ∀ (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        v_sym.containsSym σ_new = false →
        OwnValLoanFrac env L Γ Γ_symB' S γt F (v_sym.substSymB σ_new σ_old) τ v_llbc ⊣⊢@{IProp GF}
          OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc
    | F, .bool _, τ, v_llbc, _ | F, .int _ _, τ, v_llbc, _ | F, .char _, τ, v_llbc, _
    | F, .fnDef _, τ, v_llbc, _ | F, .boxDerefPtr _ _, τ, v_llbc, _ | F, .bot _, τ, v_llbc, _
    | F, .loanMut _ _, τ, v_llbc, _ | F, .borrowShr _ _, τ, v_llbc, _ | F, .borrowRes _ _, τ, v_llbc, _
    | F, .borrowFake _, τ, v_llbc, _ | F, .sym _ _, τ, v_llbc, _ | F, .ignored _, τ, v_llbc, _ => by
      simp only [SymVal.substSymB]
      exact OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ hs => by simp [SymVal.containsSymB] at hs)
        (fun _ _ hs _ => by simp [SymVal.containsSymB] at hs) (fun _ _ => rfl) (fun _ _ => rfl)
    | F, .symB σ τ_b, τ, v_llbc, hfresh => by
      simp only [SymVal.containsSym, beq_eq_false_iff_ne] at hfresh
      rw [SymVal.substSymB.eq_def]
      refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB' S γt F (if σ == σ_old then σ_new else σ) τ_b τ v_llbc).trans ?_
      refine .trans ?_ (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ τ_b τ v_llbc).symm
      have hget_eq : Γ_symB'.get? (if σ == σ_old then σ_new else σ) = Γ_symB.get? σ := by
        by_cases h : σ = σ_old
        · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact hΓB_new
        · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]; exact hΓB_ne σ hfresh.symm
      rw [hget_eq]
      isplit <;> iintro ⟨%e, %hg, H, Hin⟩ <;> iexists e <;> (isplitr; · { ipureintro; exact hg })
      · isplitl [H]
        · iapply (ownValLoanFracCore_congr_ctx (Γ_symB₁ := Γ_symB') (Γ_symB₂ := Γ_symB) env γt false (fun _ _ => rfl) (fun _ _ => rfl)
            (fun σ' hs' => False.elim (by rw [dag_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
            (fun σ' _ hs' _ => False.elim (by rw [dag_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
            (fun _ _ => rfl) (fun _ _ => rfl)).1
          iexact H
        · iapply (OwnSymBInner_congr_ctx (Γ_symB₁ := Γ_symB') (Γ_symB₂ := Γ_symB) env γt e.inner e.valSym e.origTy
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).1
          iexact Hin
      · isplitl [H]
        · iapply (ownValLoanFracCore_congr_ctx (Γ_symB₁ := Γ_symB') (Γ_symB₂ := Γ_symB) env γt false (fun _ _ => rfl) (fun _ _ => rfl)
            (fun σ' hs' => False.elim (by rw [dag_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
            (fun σ' _ hs' _ => False.elim (by rw [dag_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
            (fun _ _ => rfl) (fun _ _ => rfl)).2
          iexact H
        · iapply (OwnSymBInner_congr_ctx (Γ_symB₁ := Γ_symB') (Γ_symB₂ := Γ_symB) env γt e.inner e.valSym e.origTy
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).2
          iexact Hin
    | F, .box inner, τ, v_llbc, hfresh => by
      refine dag_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.box inner) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by simp [SymVal.substSymB])
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy =>
        cases v_llbc with
        | box p_heap inner_v =>
          refine (OwnValLoanFrac_box_iff env L Γ Γ_symB' S γt F (inner.substSymB σ_new σ_old) innerTy p_heap inner_v).trans ?_
          refine .trans ?_ (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).symm
          exact dag_ownValLoanFrac_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓB_new hΓB_ne
            F.atInner inner innerTy inner_v (by simpa [SymVal.containsSym] using hfresh)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .borrowMut ℓ inner, τ, v_llbc, hfresh => by
      refine dag_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.borrowMut ℓ inner) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by simp [SymVal.substSymB])
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        cases k with
        | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
        | Mut =>
          have ih := fun v_in => dag_ownValLoanFrac_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
            hΓB_new hΓB_ne F.atInner inner innerTy v_in (by simpa [SymVal.containsSym] using hfresh)
          cases huns : isUnsizedTarget env innerTy with
          | false =>
            refine (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB' S γt F ℓ
              (inner.substSymB σ_new σ_old) ρ innerTy v_llbc huns).trans ?_
            refine .trans ?_ (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc huns).symm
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
              refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB' S γt F ℓ
                (inner.substSymB σ_new σ_old) ρ innerTy v_llbc hsem hunsized).trans ?_
              refine .trans ?_ (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc hsem hunsized).symm
              isplit <;> iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hrec⟩ <;>
                iexists ℓ_w, p', v_in <;> (isplitr; · { ipureintro; exact hv }) <;> (isplitr; · iexact Ha)
              · isplitl [Hdisj]
                · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %⟨hmeta, hw, hal, hlen, harrTy⟩⟩⟩
                  · ileft; ipureintro; exact heq
                  · iright; iexists p_thin, N, arrMiniTy, id, off; isplitr; · iexact Ht
                    isplitr; · iexact Hpm
                    ipureintro; exact ⟨hmeta, hw, hal, (dag_substSymB_slice_match_iff σ_new σ_old inner N).mp hlen, harrTy⟩
                isplitl [Hpl]; · iexact Hpl
                iapply (ih v_in).mp; iexact Hrec
              · isplitl [Hdisj]
                · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %⟨hmeta, hw, hal, hlen, harrTy⟩⟩⟩
                  · ileft; ipureintro; exact heq
                  · iright; iexists p_thin, N, arrMiniTy, id, off; isplitr; · iexact Ht
                    isplitr; · iexact Hpm
                    ipureintro; exact ⟨hmeta, hw, hal, (dag_substSymB_slice_match_iff σ_new σ_old inner N).mpr hlen, harrTy⟩
                isplitl [Hpl]; · iexact Hpl
                iapply (ih v_in).mpr; iexact Hrec
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .loanShr ℓ snap, τ, v_llbc, hfresh => by
      rw [SymVal.substSymB.eq_def]
      cases hp : S.get? (L ℓ) with
      | none =>
        refine (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB' S γt F ℓ (snap.substSymB σ_new σ_old) τ v_llbc hp).trans ?_
        refine .trans ?_ (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp).symm
        have ih := fun u_s => dag_ownValLoanFrac_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓB_new hΓB_ne F.atInner snap τ u_s (by simpa [SymVal.containsSym] using hfresh)
        isplit <;> iintro ⟨%u_s, %hv, H⟩ <;> iexists u_s <;> (isplitr; · { ipureintro; exact hv })
        · iapply (ih u_s).mp; iexact H
        · iapply (ih u_s).mpr; iexact H
      | some e =>
        cases hos : e.ownsSnap with
        | true =>
          exact (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB' S γt F ℓ (snap.substSymB σ_new σ_old) τ v_llbc hp hos).trans
            (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm
        | false =>
          refine (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB' S γt F ℓ (snap.substSymB σ_new σ_old) τ v_llbc hp hos).trans ?_
          refine .trans ?_ (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm
          exact BI.sep_congr .rfl (dag_ownValLoanFrac_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
            hΓB_new hΓB_ne F.atInner snap τ e.valLlbc (by simpa [SymVal.containsSym] using hfresh))
    | F, .tuple fs, τ, v_llbc, hfresh => by
      rw [SymVal.containsSym] at hfresh; have hm := dag_containsSym_list_false hfresh
      refine dag_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.tuple fs) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp)
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; simp only [dag_map_attach_substSymB]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | tuple τs =>
        cases v_llbc with
        | tuple vs =>
          refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB' S γt F (fs.map (SymVal.substSymB σ_new σ_old)) τs vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).symm
          simp only [List.length_map]
          exact BI.sep_congr .rfl (dag_ownValLoanFracList_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓB_new hΓB_ne F 0 fs τs vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          cases hst : structFieldSymTys? env.krate id rs ts cs trs with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [hst]; exact .rfl
          | some fTys =>
            refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB' S γt F (fs.map (SymVal.substSymB σ_new σ_old)) id rs ts cs trs vs hst).trans ?_
            refine .trans ?_ (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).symm
            simp only [List.length_map]
            exact BI.sep_congr .rfl (dag_ownValLoanFracList_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓB_new hΓB_ne F 0 fs fTys vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .variant tyId vid disc fs, τ, v_llbc, hfresh => by
      rw [SymVal.containsSym] at hfresh; have hm := dag_containsSym_list_false hfresh
      refine dag_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.variant tyId vid disc fs) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp)
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; simp only [dag_map_attach_substSymB]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          by_cases h1 : tyId = tyId'
          · by_cases h2 : disc = d'
            · subst h1 h2
              cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
              | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hen]; exact .rfl
              | some vTys =>
                refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB' S γt F tyId vid disc (fs.map (SymVal.substSymB σ_new σ_old)) rs ts cs trs vs hen).trans ?_
                refine .trans ?_ (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs vs hen).symm
                simp only [List.length_map]
                exact BI.sep_congr .rfl (dag_ownValLoanFracList_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓB_new hΓB_ne F 0 fs vTys vs hm)
            · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_false_of_ne h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact .rfl
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_false_of_ne h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact .rfl
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .array elemTy es, τ, v_llbc, hfresh => by
      rw [SymVal.containsSym] at hfresh; have hm := dag_containsSym_list_false hfresh
      refine dag_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.array elemTy es) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp)
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; simp only [dag_map_attach_substSymB]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_array_iff env L Γ Γ_symB' S γt F elemTy elemTy' (es.map (SymVal.substSymB σ_new σ_old)) len vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm
          simp only [List.length_map]
          exact BI.sep_congr .rfl (dag_ownValLoanFracList_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓB_new hΓB_ne F 0 es (List.replicate es.length elemTy') vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .slice elemTy es, τ, v_llbc, hfresh => by
      rw [SymVal.containsSym] at hfresh; have hm := dag_containsSym_list_false hfresh
      refine dag_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.slice elemTy es) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp)
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; simp only [dag_map_attach_substSymB]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | slice elemTy' =>
        cases v_llbc with
        | slice vs =>
          refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB' S γt F elemTy elemTy' (es.map (SymVal.substSymB σ_new σ_old)) vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' es vs).symm
          simp only [List.length_map]
          exact BI.sep_congr .rfl (dag_ownValLoanFracList_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓB_new hΓB_ne F 0 es (List.replicate es.length elemTy') vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB' S γt F elemTy elemTy' (es.map (SymVal.substSymB σ_new σ_old)) len vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm
          simp only [List.length_map]
          exact BI.sep_congr .rfl (dag_ownValLoanFracList_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓB_new hΓB_ne F 0 es (List.replicate es.length elemTy') vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  termination_by _ v_sym _ _ => (sizeOf v_sym, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem dag_ownValLoanFracList_substSymB_aux (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (σ_new σ_old : SymId)
      (hΓB_new : Γ_symB'.get? σ_new = Γ_symB.get? σ_old)
      (hΓB_ne : ∀ σ, σ ≠ σ_new → Γ_symB'.get? σ = Γ_symB.get? σ) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.containsSym σ_new = false) →
        OwnValLoanFracList env L Γ Γ_symB' S γt F k (fs.map (SymVal.substSymB σ_new σ_old)) τs vs ⊣⊢@{IProp GF}
          OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs
    | _, _, [], [], [], _ => by
      simp only [List.map_nil]
      unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
    | F, k, [], [], _ :: _, _ | F, k, [], _ :: _, _, _
    | F, k, _ :: _, [], _, _ | F, k, _ :: _, _ :: _, [], _ =>
      (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB' S γt F k _ _ _ (by simp)).trans
        (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k _ _ _ (by simp)).symm
    | F, k, f :: fs', t :: ts, v :: vs', hfresh => by
      simp only [List.map_cons]
      refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB' S γt F k
        (f.substSymB σ_new σ_old) (fs'.map (SymVal.substSymB σ_new σ_old)) t ts v vs').trans ?_
      refine .trans ?_ (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs' t ts v vs').symm
      exact BI.sep_congr
        (dag_ownValLoanFrac_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓB_new hΓB_ne
          (F.atIdx k) f t v (hfresh f (.head _)))
        (dag_ownValLoanFracList_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓB_new hΓB_ne
          F (k + 1) fs' ts vs' (fun g hg => hfresh g (.tail _ hg)))
  termination_by _ _ fs _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem dag_interpAbsEntryF_substSymB (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (e : AbsProjEntry) (f : AbsEntryFrac) (σ_new σ_old : SymId)
    (hfresh : e.containsSym σ_new = false)
    (hΓB_new : Γ_symB'.get? σ_new = Γ_symB.get? σ_old)
    (hΓB_ne : ∀ σ, σ ≠ σ_new → Γ_symB'.get? σ = Γ_symB.get? σ) :
    InterpAbsEntryF env L Γ Γ_symB' S γt (e.substSymB σ_new σ_old) f ⊣⊢@{IProp GF}
      InterpAbsEntryF env L Γ Γ_symB S γt e f := by
  cases e with
  | borrowShr _ _ | loanMut _ _ | projLoans _ _ _ | symProj _ _ _ _ =>
    dsimp only [AbsProjEntry.substSymB, InterpAbsEntryF, InterpAbsEntry]; exact .rfl
  | projBorrows σ ty R =>
    simp only [AbsProjEntry.containsSym, beq_eq_false_iff_ne] at hfresh
    dsimp only [AbsProjEntry.substSymB, InterpAbsEntryF]
    cases f with
    | none =>
      dsimp only [InterpAbsEntry]
      have hget_eq : Γ_symB'.get? (if σ == σ_old then σ_new else σ) = Γ_symB.get? σ := by
        by_cases h : σ = σ_old
        · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact hΓB_new
        · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]; exact hΓB_ne σ hfresh.symm
      rw [hget_eq]; exact .rfl
    | parked | shr _ | sub _ => isplit <;> iintro ⟨%hf, _⟩ <;> cases hf
  | borrowMut ℓ val =>
    dsimp only [AbsProjEntry.substSymB]
    by_cases hig : ∃ t, val = .ignored t
    · obtain ⟨t, rfl⟩ := hig
      simp only [SymVal.substSymB, InterpAbsEntryF]; exact .rfl
    · have hne_ig : ∀ t, val ≠ .ignored t := fun t h => hig ⟨t, h⟩
      have hne_sub : ∀ t, val.substSymB σ_new σ_old ≠ .ignored t := fun t heq => by
        rw [dag_substSymB_eq_ignored_iff] at heq; exact hne_ig t heq
      have hrw (val' : SymVal) (hne' : ∀ t, val' ≠ .ignored t)
          (ΓB'' : SymBValEnv) (f' : AbsEntryFrac) :
          InterpAbsEntryF env L Γ ΓB'' S γt (.borrowMut ℓ val') f' =
            match f' with
            | .sub F_in => iprop(∃ (τ_v : SymTy) (v_llbc : LLBCVal),
                OwnValLoanFrac env L Γ ΓB'' S γt F_in val' τ_v v_llbc)
            | _ => iprop(⌜False⌝) := by
        cases val' <;> try rfl
        exact absurd rfl (hne' _)
      rw [hrw (val.substSymB σ_new σ_old) hne_sub Γ_symB' f, hrw val hne_ig Γ_symB f]
      cases f with
      | sub F_in =>
        have hfr_v : val.containsSym σ_new = false := by simpa [AbsProjEntry.containsSym] using hfresh
        isplit <;> iintro ⟨%τ_v, %v_llbc, H⟩ <;> iexists τ_v, v_llbc
        · iapply (dag_ownValLoanFrac_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
            hΓB_new hΓB_ne F_in val τ_v v_llbc hfr_v).mp; iexact H
        · iapply (dag_ownValLoanFrac_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
            hΓB_new hΓB_ne F_in val τ_v v_llbc hfr_v).mpr; iexact H
      | _ => exact .rfl
  | loanShr ℓ snap =>
    dsimp only [AbsProjEntry.substSymB, InterpAbsEntryF]
    have hfr_s : snap.containsSym σ_new = false := by simpa [AbsProjEntry.containsSym] using hfresh
    cases S.get? (L ℓ) with
    | none =>
      cases f with
      | sub F_in =>
        isplit <;> iintro ⟨%τ_s, %u_s, H⟩ <;> iexists τ_s, u_s
        · iapply (dag_ownValLoanFrac_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
            hΓB_new hΓB_ne F_in snap τ_s u_s hfr_s).mp; iexact H
        · iapply (dag_ownValLoanFrac_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
            hΓB_new hΓB_ne F_in snap τ_s u_s hfr_s).mpr; iexact H
      | _ => exact .rfl
    | some pin =>
      cases hos : pin.ownsSnap with
      | true => simp only [hos, ↓reduceIte]; exact .rfl
      | false =>
        simp only [hos, Bool.false_eq_true, ↓reduceIte]
        cases f with
        | sub F_in =>
          isplit <;> iintro ⟨%τ_s, H⟩ <;> iexists τ_s
          · iapply (dag_ownValLoanFrac_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
              hΓB_new hΓB_ne F_in snap τ_s pin.valLlbc hfr_s).mp; iexact H
          · iapply (dag_ownValLoanFrac_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
              hΓB_new hΓB_ne F_in snap τ_s pin.valLlbc hfr_s).mpr; iexact H
        | _ => exact .rfl

private theorem dag_interpAbsEntriesF_substSymB (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (es : List AbsProjEntry) (fs : List AbsEntryFrac) (σ_new σ_old : SymId)
    (hfresh : ∀ e ∈ es, e.containsSym σ_new = false)
    (hΓB_new : Γ_symB'.get? σ_new = Γ_symB.get? σ_old)
    (hΓB_ne : ∀ σ, σ ≠ σ_new → Γ_symB'.get? σ = Γ_symB.get? σ) :
    InterpAbsEntriesF env L Γ Γ_symB' S γt (es.map (AbsProjEntry.substSymB σ_new σ_old)) fs ⊣⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt es fs := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => simp only [List.map_nil]; exact .rfl
    | cons _ _ => simp only [List.map_nil]; unfold InterpAbsEntriesF; isplit <;> iintro ⟨%hl, _⟩ <;> simp at hl
  | cons e es ih =>
    cases fs with
    | nil => simp only [List.map_cons]; unfold InterpAbsEntriesF; isplit <;> iintro ⟨%hl, _⟩ <;> simp at hl
    | cons f fs =>
      simp only [List.map_cons]
      refine (InterpAbsEntriesF_cons ..).trans ?_
      refine BI.BiEntails.trans (BI.sep_congr
        (dag_interpAbsEntryF_substSymB env L Γ Γ_symB Γ_symB' S γt e f σ_new σ_old
          (hfresh e (.head _)) hΓB_new hΓB_ne)
        (ih fs (fun g hg => hfresh g (.tail _ hg)))) ?_
      exact (InterpAbsEntriesF_cons ..).symm

theorem InterpAbsShrDag_substSymB
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} (σ_new σ_old : SymId)
    (hfresh : Ω.SymFresh σ_new)
    (hΓB_new : Γ_symB'.get? σ_new = Γ_symB.get? σ_old)
    (hΓB_ne : ∀ σ, σ ≠ σ_new → Γ_symB'.get? σ = Γ_symB.get? σ) :
    InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω ⊣⊢@{IProp GF}
      InterpAbsShrDag env L Γ Γ_symB' S γt shrReqs F_abs (Ω.substSymB σ_new σ_old) := by
  have hfr_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.containsSym σ_new = false := fun A hA e he => by
    cases hc : e.containsSym σ_new
    · rfl
    · exact absurd (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)) hfresh
  have hfm_eq : ((Ω.substSymB σ_new σ_old).abs.flatMap fun A => shrReqs A.id) =
      Ω.abs.flatMap fun A => shrReqs A.id := by
    simp only [SymState.substSymB, List.flatMap_map]; rfl
  have hfr_iff : ∀ aid, (Ω.substSymB σ_new σ_old).AbsIdFresh aid ↔ Ω.AbsIdFresh aid := fun aid => by
    constructor <;> intro ha ⟨A, hA, hid⟩
    · exact ha ⟨A.substSymB σ_new σ_old, List.mem_map.mpr ⟨A, hA, rfl⟩, hid⟩
    · simp only [SymState.substSymB, List.mem_map] at hA
      rcases hA with ⟨A₀, hA₀, rfl⟩
      exact ha ⟨A₀, hA₀, hid⟩
  have hmem_iff :
      (∀ B ∈ (Ω.substSymB σ_new σ_old).abs, ∀ p ∈ shrReqs B.id, ∃ snap, .loanShr p.1 snap ∈ B.entries) ↔
      (∀ A ∈ Ω.abs, ∀ p ∈ shrReqs A.id, ∃ snap, .loanShr p.1 snap ∈ A.entries) := by
    constructor
    · intro hm A hA p hp
      obtain ⟨snap', hsn'⟩ := hm (A.substSymB σ_new σ_old) (List.mem_map.mpr ⟨A, hA, rfl⟩) p hp
      simp only [RegionAbs.substSymB, List.mem_map] at hsn'
      rcases hsn' with ⟨e, he, hsub⟩
      cases e with
      | loanShr ℓ₀ s₀ =>
        simp only [AbsProjEntry.substSymB, AbsProjEntry.loanShr.injEq] at hsub
        exact ⟨s₀, hsub.1 ▸ he⟩
      | _ => simp [AbsProjEntry.substSymB] at hsub
    · intro hm B hB p hp
      simp only [SymState.substSymB, List.mem_map] at hB
      rcases hB with ⟨A, hA, rfl⟩
      obtain ⟨snap, hsn⟩ := hm A hA p hp
      exact ⟨snap.substSymB σ_new σ_old, List.mem_map.mpr ⟨.loanShr p.1 snap, hsn, rfl⟩⟩
  have hpure :
      (((Ω.substSymB σ_new σ_old).abs.flatMap fun A => shrReqs A.id).map Prod.fst).Nodup ∧
      (∀ B ∈ (Ω.substSymB σ_new σ_old).abs, ∀ p ∈ shrReqs B.id, ∃ snap, .loanShr p.1 snap ∈ B.entries) ∧
      (∀ aid, (Ω.substSymB σ_new σ_old).AbsIdFresh aid → shrReqs aid = []) ↔
      ((Ω.abs.flatMap fun A => shrReqs A.id).map Prod.fst).Nodup ∧
      (∀ A ∈ Ω.abs, ∀ p ∈ shrReqs A.id, ∃ snap, .loanShr p.1 snap ∈ A.entries) ∧
      (∀ aid, Ω.AbsIdFresh aid → shrReqs aid = []) := by
    rw [hfm_eq, hmem_iff]
    exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, fun aid h => c aid ((hfr_iff aid).mpr h)⟩,
           fun ⟨a, b, c⟩ => ⟨a, b, fun aid h => c aid ((hfr_iff aid).mp h)⟩⟩
  have hentry : ∀ A ∈ Ω.abs,
      OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs A.id) A (F_abs A.id) ⊣⊢@{IProp GF}
        OwnAbsShrEntry env L Γ Γ_symB' S γt (shrReqs (A.substSymB σ_new σ_old).id)
          (A.substSymB σ_new σ_old) (F_abs (A.substSymB σ_new σ_old).id) := fun A hA => by
    have hent := dag_interpAbsEntriesF_substSymB env L Γ Γ_symB Γ_symB' S γt A.entries (F_abs A.id)
      σ_new σ_old (hfr_abs A hA) hΓB_new hΓB_ne
    dsimp only [RegionAbs.substSymB]
    cases hr : shrReqs A.id with
    | nil =>
      rw [OwnAbsShrEntry_nil, OwnAbsShrEntry_nil]
      exact hent.symm
    | cons p rest =>
      unfold OwnAbsShrEntry
      dsimp only
      isplit <;> iintro H Hpool Hreqs
      · imod H $$ Hpool Hreqs with ⟨Hpool', Hent⟩
        imodintro; isplitl [Hpool']; · iexact Hpool'
        iapply hent.2; iexact Hent
      · imod H $$ Hpool Hreqs with ⟨Hpool', Hent⟩
        imodintro; isplitl [Hpool']; · iexact Hpool'
        iapply hent.1; iexact Hent
  unfold InterpAbsShrDag
  simp only [SymState.substSymB, BigSepL.bigSepL_map]
  isplit
  · iintro ⟨%hp, Hlist⟩
    isplitr; · ipureintro; exact hpure.mpr hp
    iapply (dag_bigSepL_congr fun A hA => (hentry A hA).1); iexact Hlist
  · iintro ⟨%hp, Hlist⟩
    isplitr; · ipureintro; exact hpure.mp hp
    iapply (dag_bigSepL_congr fun A hA => (hentry A hA).2); iexact Hlist

end DagModel

/-! ## Section 5: Silent Kernel Sanity Canaries -/

section SilentCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example (ctx : PolyTyCtx Eff krate fd) (Ω : SymState)
    (hnd : (Ω.abs.map RegionAbs.id).Nodup) (hno : ∀ C ∈ Ω.abs, C.parents = []) :
    EdgeResCtxWF Ω ({} : EdgeResCtx ctx GF) :=
  EdgeResCtxWF.empty hnd hno

private example (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (ectx : EdgeResCtx ctx GF) (edges : List (HandoffEdge ctx GF))
    (F_abs : AbsId → List AbsEntryFrac) (Ω : SymState) (env_exec : SymExecEnv ctx) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ⌜∀ A ∈ Ω.abs, A.entries.length = (F_abs A.id).length⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec :=
  InterpAbsDag_F_abs_len_eq

private theorem canary_interpAbsDag_empty (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (U : LLBC.Loan → Option Nat)
    (hEnv : HiEnvEraseCoherent env ctx bridge) :
    ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt
        (fun _ _ _ => iprop(emp)) U ({} : EdgeResCtx ctx GF) [] (fun _ => [])
        SymState.empty (SymExecEnv.empty ctx) := by
  unfold InterpAbsDag
  isplitr
  · ipureintro
    refine ⟨EdgeResCtxWF.empty (by simp [SymState.empty]) (fun _ h => by simp [SymState.empty] at h),
      HandoffEdgesWF.nil SymState.empty, hEnv, ?_, ?_,
      SlotResEraseCoherent_emp ctx L U _, (fun _ _ => rfl), ?_, ?_, ?_⟩
    · intro _ _ _ _ hp1
      rcases hp1 with ⟨_, hA, _⟩ | ⟨hb, _⟩
      · simp [SymState.empty] at hA
      · rcases hb with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩
        · simp at hx
        · simp at hu
        · simp [SymState.empty] at hA
    · intro _ hA; simp [SymState.empty] at hA
    · intro ℓ hℓ
      rw [mem_allLoans_iff_containsLoan] at hℓ
      rcases hℓ with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | hstat | ⟨_, hA, _⟩
      · simp at hx
      · simp at hu
      · simp at hstat
      · simp [SymState.empty] at hA
    · intro _ hA; simp [SymState.empty] at hA
    · intro _ hA; simp [SymState.empty] at hA
  · simp only [SymState.empty]
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
    itrivial

end SilentCanaries

end Aeneas.IrisWP