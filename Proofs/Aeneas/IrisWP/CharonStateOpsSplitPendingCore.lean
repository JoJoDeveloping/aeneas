/-
  Phase-2 Core Operational Transport & Relay Infrastructure for Pending Mutable-Borrow Splitting
  (`Aeneas.IrisWP.CharonStateOpsSplitPendingCore`, Milestone `M50` / Phase 2). -/
import Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsHole
import Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsInst
import Proofs.Aeneas.IrisWP.ReorgSoundSplitPending

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Pure Invariants (`SplitPendingStaticWf`, `SplitPendingSlotResCoherent`),
    `spComplSyms`, & `.symB` Fraction Conservation -/

section SplitPendingPureAndSymB

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

mutual
  /-- Structural shape alignment between `v : SymVal` and `τ : SymTy` matching
      `typedValShrFracSum` (`OwnValSplitFrac.lean`). -/
  def SpValShapeAligned (krate : Crate) (v : SymVal) (τ : SymTy) : Prop :=
    match v with
    | .borrowShr _ _ => ∃ ρ innerTy, ovsStripPatternsCore τ = .ref ρ innerTy .Shared
    | .box inner => ∃ innerTy, ovsStripPatternsCore τ = .box innerTy ∧ SpValShapeAligned krate inner innerTy
    | .borrowMut _ inner => ∃ ρ innerTy, ovsStripPatternsCore τ = .ref ρ innerTy .Mut ∧ SpValShapeAligned krate inner innerTy
    | .tuple fs =>
      match ovsStripPatternsCore τ with
      | .tuple τs => fs.length = τs.length ∧ SpValShapeAlignedList krate fs τs
      | .adt id rs ts cs trs =>
        ∃ fTys, structFieldSymTys? krate id rs ts cs trs = some fTys ∧
          fs.length = fTys.length ∧ SpValShapeAlignedList krate fs fTys
      | _ => False
    | .variant tyId vid disc fs =>
      ∃ rs ts cs trs vTys,
        ovsStripPatternsCore τ = .adt tyId rs ts cs trs ∧
        enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs = some vTys ∧
        fs.length = vTys.length ∧ SpValShapeAlignedList krate fs vTys
    | .array _ es =>
      ∃ elemTy len, ovsStripPatternsCore τ = .array elemTy len ∧
        SpValShapeAlignedList krate es (List.replicate es.length elemTy)
    | .slice _ es =>
      (∃ elemTy, ovsStripPatternsCore τ = .slice elemTy ∧
        SpValShapeAlignedList krate es (List.replicate es.length elemTy)) ∨
      (∃ elemTy len, ovsStripPatternsCore τ = .array elemTy len ∧
        SpValShapeAlignedList krate es (List.replicate es.length elemTy))
    | _ => True
  termination_by (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  def SpValShapeAlignedList (krate : Crate) : List SymVal → List SymTy → Prop
    | [], [] => True
    | f :: fs, t :: ts => SpValShapeAligned krate f t ∧ SpValShapeAlignedList krate fs ts
    | _, _ => False
  termination_by fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  /-- Structural shape and plain-mut/no-loan alignment between `snap : SymBInnerSnap`,
      `v_sym : SymVal`, and `τ : SymTy` matching `symBInnerFracSumCore`. -/
  def SpInnerShapeAligned (krate : Crate) (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy) : Prop :=
    match snap with
    | .none => True
    | .shr v_in _ sub _ _ _ =>
      ∃ ρ innerTy, ovsStripPatternsCore τ = .ref ρ innerTy .Shared ∧
        v_in.hasLoans = false ∧ v_in.mutBorrowPayloadsPlain = true ∧ v_in.hasResBorrow = false ∧
        SpValShapeAligned krate v_in innerTy ∧ SpInnerShapeAligned krate sub v_in innerTy
    | .fields ss =>
      match v_sym, ovsStripPatternsCore τ with
      | .box inner, .box innerTy =>
        ∃ s, ss = [s] ∧ SpInnerShapeAligned krate s inner innerTy
      | .borrowMut _ inner, .ref _ innerTy .Mut =>
        ∃ s, ss = [s] ∧ SpInnerShapeAligned krate s inner innerTy
      | .tuple fs, .tuple τs =>
        ss.length = fs.length ∧ fs.length = τs.length ∧ SpInnerShapeAlignedList krate ss fs τs
      | .tuple fs, .adt id rs ts cs trs =>
        ∃ fTys, structFieldSymTys? krate id rs ts cs trs = some fTys ∧
          ss.length = fs.length ∧ fs.length = fTys.length ∧ SpInnerShapeAlignedList krate ss fs fTys
      | .variant tyId vid disc fs, .adt tyId' rs ts cs trs =>
        tyId = tyId' ∧ ∃ vTys, enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs = some vTys ∧
          ss.length = fs.length ∧ fs.length = vTys.length ∧ SpInnerShapeAlignedList krate ss fs vTys
      | .array _ es, .array elemTy' _ =>
        ss.length = es.length ∧ SpInnerShapeAlignedList krate ss es (List.replicate es.length elemTy')
      | .slice _ es, .slice elemTy' | .slice _ es, .array elemTy' _ =>
        ss.length = es.length ∧ SpInnerShapeAlignedList krate ss es (List.replicate es.length elemTy')
      | _, _ => False
  termination_by (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  def SpInnerShapeAlignedList (krate : Crate) : List SymBInnerSnap → List SymVal → List SymTy → Prop
    | [], [], [] => True
    | s :: ss, f :: fs, t :: ts =>
      SpInnerShapeAligned krate s f t ∧ SpInnerShapeAlignedList krate ss fs ts
    | _, _, _ => False
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- Plainness & shape alignment for a `.symB σ _` binding in `Γ_symB`. -/
def SymBEntryMutPlainOk (krate : Crate) (Γ_symB : SymBValEnv) (σ : SymId) : Prop :=
  ∀ e : SymBValEntry, Γ_symB.get? σ = some e →
    e.valSym.mutBorrowPayloadsPlain = true ∧
    e.valSym.hasResBorrow = false ∧
    boxDerefPtrPlacesInVal e.valSym = [] ∧
    (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
    SpValShapeAligned krate e.valSym e.origTy ∧
    SpInnerShapeAligned krate e.inner e.valSym e.origTy

/-- Ensures no active `bp ∈ Ω.allBoxDerefPtrPlaces` resolves to a `.box` inside mutable hole `h_bor`. -/
def NoBoxDerefIntoMutHole (Ω : SymState) (h_bor : SymHole) : Prop :=
  ∀ bp ∈ Ω.allBoxDerefPtrPlaces, ∀ hb inner,
    ResolvePlace Ω bp hb → hb.read? Ω = some (.box inner) → ¬ ∃ C_tail, hb = h_bor.comp C_tail

/-- Structural occurrence of a `.symB σ_in ty_s` leaf along `splitPendingByTy{,Dag}`. -/
inductive SpNestedSymBAt (σ_in : SymId) (ty_s : SymTy) : SymVal → SymTy → Prop where
  | here : SpNestedSymBAt σ_in ty_s (.symB σ_in ty_s) ty_s
  | borrowMut {ρ ℓ₀ w_in ty₀} :
    SpNestedSymBAt σ_in ty_s w_in ty₀ →
    SpNestedSymBAt σ_in ty_s (.borrowMut ℓ₀ w_in) (.ref ρ ty₀ .Mut)
  | box {w_in ty₀} :
    SpNestedSymBAt σ_in ty_s w_in ty₀ →
    SpNestedSymBAt σ_in ty_s (.box w_in) (.box ty₀)
  | tuple {vs ts vᵢ tᵢ} :
    (vᵢ, tᵢ) ∈ vs.zip ts →
    SpNestedSymBAt σ_in ty_s vᵢ tᵢ →
    SpNestedSymBAt σ_in ty_s (.tuple vs) (.tuple ts)
  | array {et es len eᵢ ty₀} :
    eᵢ ∈ es →
    SpNestedSymBAt σ_in ty_s eᵢ ty₀ →
    SpNestedSymBAt σ_in ty_s (.array et es) (.array ty₀ len)
  | slice {et es eᵢ ty₀} :
    eᵢ ∈ es →
    SpNestedSymBAt σ_in ty_s eᵢ ty₀ →
    SpNestedSymBAt σ_in ty_s (.slice et es) (.slice ty₀)

mutual
  /-- ADT-aware structural nested-`borrowMut` relation for unexpanded `.symB` entries (`e.valSym`, `e.origTy`). -/
  def SpSymBNestedBorrowMutAt (krate : Crate) (ℓ_in : LLBC.Loan) (ty' : SymTy) : SymVal → SymTy → Prop
    | v, .pattern b _ => SpSymBNestedBorrowMutAt krate ℓ_in ty' v b
    | .box w, .box inner => SpSymBNestedBorrowMutAt krate ℓ_in ty' w inner
    | .borrowMut ℓ₀ w, .ref _ inner .Mut =>
      (ℓ₀ = ℓ_in ∧ inner = ty') ∨ SpSymBNestedBorrowMutAt krate ℓ_in ty' w inner
    | .tuple vs, .tuple ts =>
      vs.length = ts.length ∧ ∃ p ∈ vs.zip ts, SpSymBNestedBorrowMutAt krate ℓ_in ty' p.1 p.2
    | .tuple vs, .adt id rs ts cs trs =>
      ∃ fTys, structFieldSymTys? krate id rs ts cs trs = some fTys ∧
        vs.length = fTys.length ∧ ∃ p ∈ vs.zip fTys, SpSymBNestedBorrowMutAt krate ℓ_in ty' p.1 p.2
    | .variant tyId vid disc vs, .adt tyId' rs ts cs trs =>
      tyId = tyId' ∧ ∃ vTys, enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs = some vTys ∧
        vs.length = vTys.length ∧ ∃ p ∈ vs.zip vTys, SpSymBNestedBorrowMutAt krate ℓ_in ty' p.1 p.2
    | .array _ es, .array el _ | .slice _ es, .slice el =>
      ∃ e ∈ es, SpSymBNestedBorrowMutAt krate ℓ_in ty' e el
    | _, _ => False
  termination_by v τ => (sizeOf v, sizeOf τ)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.right; omega)
      | (apply Prod.Lex.left; try (have := list_mem_sizeOf_lt (Prod.mem_zip_left ‹_›); omega);
          try (have := list_mem_sizeOf_lt ‹_›; omega); omega)
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Number of nested `.borrowMut` leaves at region `r` inside `(v, τ)`, matching `NestedInnerAddrPinsStep`. -/
def spNestedMutCount (r : RegionVar) : SymVal → SymTy → Nat
  | v, .pattern b _ => spNestedMutCount r v b
  | .box w, .box inner => spNestedMutCount r w inner
  | .borrowMut _ w, .ref ρ inner .Mut =>
    (if ρ == r then 1 else 0) + (if inner.hasBorrows then spNestedMutCount r w inner else 0)
  | .tuple vs, .tuple ts =>
    ((vs.attach.zip ts).map fun p => spNestedMutCount r p.1.1 p.2).sum
  | .array _ vs, .array el _ | .slice _ vs, .slice el =>
    (vs.attach.map fun p => spNestedMutCount r p.1 el).sum
  | _, _ => 0
termination_by v τ => (sizeOf v, sizeOf τ)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Number of wire-slot leaves traversed by `OwnWireOrigAtStep` at region `r` across any ADT-free
    and borrow-slice-free `SymTy` (including `.symB` subtrees matching `e.origTy`). -/
def spWireOrigLeafCount (r : RegionVar) : SymTy → Nat
  | .pattern b _ | .box b => spWireOrigLeafCount r b
  | .ref ρ inner .Mut => if ρ != .erased && ρ == r then 1 else spWireOrigLeafCount r inner
  | .tuple elems => (elems.attach.map fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf elems := list_mem_sizeOf_lt he
      spWireOrigLeafCount r e).sum
  | .array elem len => len * spWireOrigLeafCount r elem
  | _ => 0
termination_by τ => sizeOf τ

/-- Exact leaf index `(r, j)` of a nested `.borrowMut ℓ_in _` matching `NestedInnerAddrPinsStep`. -/
def SpNestedBorrowMutLeafAt (ℓ_in : LLBC.Loan) (r : RegionVar) (j : Nat) (ty' : SymTy) :
    SymVal → SymTy → Prop
  | v, .pattern b _ => SpNestedBorrowMutLeafAt ℓ_in r j ty' v b
  | .box w, .box inner => SpNestedBorrowMutLeafAt ℓ_in r j ty' w inner
  | .borrowMut ℓ₀ w, .ref ρ inner .Mut =>
    (ℓ₀ = ℓ_in ∧ ρ = r ∧ inner = ty' ∧ j = 0) ∨
    (inner.hasBorrows = true ∧
      let d := if ρ == r then 1 else 0
      d ≤ j ∧ SpNestedBorrowMutLeafAt ℓ_in r (j - d) ty' w inner)
  | .tuple vs, .tuple ts =>
    ∃ k (hlt : k < vs.length) (hlt2 : k < ts.length),
      let preSum := (((vs.take k).attach.zip (ts.take k)).map fun p => spNestedMutCount r p.1.1 p.2).sum
      preSum ≤ j ∧ SpNestedBorrowMutLeafAt ℓ_in r (j - preSum) ty' (vs[k]) (ts[k])
  | .array _ vs, .array el _ | .slice _ vs, .slice el =>
    ∃ k (hlt : k < vs.length),
      let preSum := ((vs.take k).attach.map fun p => spNestedMutCount r p.1 el).sum
      preSum ≤ j ∧ SpNestedBorrowMutLeafAt ℓ_in r (j - preSum) ty' (vs[k]) el
  | _, _ => False
termination_by v τ => (sizeOf v, sizeOf τ)

/-- Structural occurrence of a nested `.borrowShr ℓ_s _` leaf inside `splitPendingArgOK{,Dag}`. -/
inductive SpNestedBorrowShrAt (ℓ_s : LLBC.Loan) (ρ : RegionVar) (innerSh : SymTy) : SymVal → SymTy → Prop where
  | here {ty_v} : SpNestedBorrowShrAt ℓ_s ρ innerSh (.borrowShr ℓ_s ty_v) (.ref ρ innerSh .Shared)
  | borrowMut {ρ₀ ℓ₀ w_in ty₀} :
    SpNestedBorrowShrAt ℓ_s ρ innerSh w_in ty₀ →
    SpNestedBorrowShrAt ℓ_s ρ innerSh (.borrowMut ℓ₀ w_in) (.ref ρ₀ ty₀ .Mut)
  | box {w_in ty₀} :
    SpNestedBorrowShrAt ℓ_s ρ innerSh w_in ty₀ →
    SpNestedBorrowShrAt ℓ_s ρ innerSh (.box w_in) (.box ty₀)
  | tuple {vs ts vᵢ tᵢ} :
    (vᵢ, tᵢ) ∈ vs.zip ts →
    SpNestedBorrowShrAt ℓ_s ρ innerSh vᵢ tᵢ →
    SpNestedBorrowShrAt ℓ_s ρ innerSh (.tuple vs) (.tuple ts)
  | array {et es len eᵢ ty₀} :
    eᵢ ∈ es →
    SpNestedBorrowShrAt ℓ_s ρ innerSh eᵢ ty₀ →
    SpNestedBorrowShrAt ℓ_s ρ innerSh (.array et es) (.array ty₀ len)
  | slice {et es eᵢ ty₀} :
    eᵢ ∈ es →
    SpNestedBorrowShrAt ℓ_s ρ innerSh eᵢ ty₀ →
    SpNestedBorrowShrAt ℓ_s ρ innerSh (.slice et es) (.slice ty₀)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Every borrow-free leaf/subterm encountered along `(v, τ)` resolves in `env` and is plain or `.symB`. -/
def SpSubPlainResolveOk (env : HiTypeEnv T GF Eff pc) : SymVal → SymTy → Prop
  | v, τ =>
    if !τ.hasBorrows then (∃ H, env.resolve? τ = some H) ∧ (v.isPlain = true ∨ ∃ σ τ_s, v = .symB σ τ_s)
    else match v, ovsStripPatternsCore τ with
      | .box w, .box inner => SpSubPlainResolveOk env w inner
      | .borrowMut _ w, .ref _ inner .Mut => SpSubPlainResolveOk env w inner
      | .tuple vs, .tuple ts => vs.length = ts.length ∧ ∀ p ∈ vs.zip ts, SpSubPlainResolveOk env p.1 p.2
      | .array _ vs, .array el _ | .slice _ vs, .slice el => ∀ e ∈ vs, SpSubPlainResolveOk env e el
      | _, _ => True
termination_by v _ => sizeOf v

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Ensures every mutable borrow along `(v, τ)` carries a non-erased region variable. -/
def SpNoErasedMutRegion : SymVal → SymTy → Prop
  | v, .pattern b _ => SpNoErasedMutRegion v b
  | .box w, .box inner => SpNoErasedMutRegion w inner
  | .borrowMut _ w, .ref ρ inner .Mut => ρ ≠ .erased ∧ SpNoErasedMutRegion w inner
  | .tuple vs, .tuple ts => vs.length = ts.length ∧ ∀ p ∈ vs.zip ts, SpNoErasedMutRegion p.1 p.2
  | .array _ es, .array el _ | .slice _ es, .slice el => ∀ e ∈ es, SpNoErasedMutRegion e el
  | _, _ => True
termination_by v τ => (sizeOf v, sizeOf τ)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Forbids borrow-bearing `.slice` containers along `(v, τ)` (`OwnState`/`Sym` `[P0-UNSIZE-GUARDS]`). -/
def SpNoBorrowSlice : SymVal → SymTy → Prop
  | v, .pattern b _ => SpNoBorrowSlice v b
  | .box w, .box inner => SpNoBorrowSlice w inner
  | .borrowMut _ w, .ref _ inner .Mut => SpNoBorrowSlice w inner
  | .tuple vs, .tuple ts => vs.length = ts.length ∧ ∀ p ∈ vs.zip ts, SpNoBorrowSlice p.1 p.2
  | .array _ es, .array el _ => ∀ e ∈ es, SpNoBorrowSlice e el
  | .slice _ _, .slice el => el.hasBorrows = false
  | _, _ => True
termination_by v τ => (sizeOf v, sizeOf τ)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Structural agreement of `.fnDef fp` leaf pointers and scalar integer bounds. -/
def SpPlainLitOk : SymVal → SymTy → Prop
  | v, .pattern b _ => SpPlainLitOk v b
  | .fnDef fp, .fnDef fp' _ => fp = fp'
  | .int (.Unsigned uty) n, .scalar (.Integer (.Unsigned uty')) =>
    uty = uty' ∧ (_root_.Aeneas.Std.UScalar.ofInt? 64 uty n).isSome = true
  | .int (.Signed ity) n, .scalar (.Integer (.Signed ity')) =>
    ity = ity' ∧ (_root_.Aeneas.Std.IScalar.ofInt? 64 ity n).isSome = true
  | .box w, .box inner => SpPlainLitOk w inner
  | .borrowMut _ w, .ref _ inner .Mut => SpPlainLitOk w inner
  | .tuple vs, .tuple ts => vs.length = ts.length ∧ ∀ p ∈ vs.zip ts, SpPlainLitOk p.1 p.2
  | .array et es, .array el _ | .slice et es, .slice el
  | .array et es, .slice el | .slice et es, .array el _ =>
    et.eqUpToRegions el = true ∧ ∀ e ∈ es, SpPlainLitOk e el
  | _, _ => True
termination_by v τ => (sizeOf v, sizeOf τ)

mutual
  /-- ADT-aware structural/plainness invariant for unexpanded `.symB` entries `(e.valSym, e.origTy)`. -/
  def SpSymBSubOk (env : HiTypeEnv T GF Eff pc) : SymVal → SymTy → Prop
    | v, .pattern b _ =>
      (if !SymTy.hasBorrows b then ∃ H, env.resolve? b = some H else True) ∧ SpSymBSubOk env v b
    | .bool _, .scalar .Bool | .char _, .scalar .Char | .never, .never =>
      True
    | .int (.Unsigned uty) n, .scalar (.Integer (.Unsigned uty')) =>
      uty = uty' ∧ (_root_.Aeneas.Std.UScalar.ofInt? 64 uty n).isSome = true
    | .int (.Signed ity) n, .scalar (.Integer (.Signed ity')) =>
      ity = ity' ∧ (_root_.Aeneas.Std.IScalar.ofInt? 64 ity n).isSome = true
    | .fnDef fp, .fnDef fp' _ => fp = fp'
    | .sym _ _, τ => !τ.hasBorrows = true ∧ ∃ H, env.resolve? τ = some H
    | .borrowShr _ _, .ref ρ inner .Shared =>
      !inner.hasBorrows = true ∧ ∃ H, env.resolve? (.ref ρ inner .Shared) = some H
    | .box w, .box inner =>
      (if !(SymTy.box inner).hasBorrows then ∃ H, env.resolve? (.box inner) = some H else True) ∧ SpSymBSubOk env w inner
    | .borrowMut _ w, .ref ρ inner .Mut => ρ ≠ .erased ∧ SpSymBSubOk env w inner
    | .tuple vs, .tuple ts =>
      (if !(SymTy.tuple ts).hasBorrows then ∃ H, env.resolve? (.tuple ts) = some H else True) ∧
      vs.length = ts.length ∧ SpSymBSubOkList env vs ts
    | .tuple vs, .adt id rs ts cs trs =>
      (if !(SymTy.adt id rs ts cs trs).hasBorrows then ∃ H, env.resolve? (.adt id rs ts cs trs) = some H else True) ∧
      ∃ fTys, structFieldSymTys? env.krate id rs ts cs trs = some fTys ∧
        vs.length = fTys.length ∧ SpSymBSubOkList env vs fTys
    | .variant tyId vid disc vs, .adt tyId' rs ts cs trs =>
      (if !(SymTy.adt tyId' rs ts cs trs).hasBorrows then ∃ H, env.resolve? (.adt tyId' rs ts cs trs) = some H else True) ∧
      tyId = tyId' ∧ ∃ vTys, enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs = some vTys ∧
        vs.length = vTys.length ∧ SpSymBSubOkList env vs vTys
    | .array et es, .array el len =>
      (if !(SymTy.array el len).hasBorrows then ∃ H, env.resolve? (.array el len) = some H else True) ∧
      es.length = len ∧ et.eqUpToRegions el = true ∧ SpSymBSubOkList env es (List.replicate es.length el)
    | .slice et es, .slice el =>
      (∃ H, env.resolve? (.slice el) = some H) ∧
      !el.hasBorrows = true ∧ et.eqUpToRegions el = true ∧ SpSymBSubOkList env es (List.replicate es.length el)
    | _, _ => False
  termination_by v τ => (sizeOf v, 1, sizeOf τ)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.right; omega)
      | (apply Prod.Lex.left; omega)

  def SpSymBSubOkList (env : HiTypeEnv T GF Eff pc) : List SymVal → List SymTy → Prop
    | [], [] => True
    | v :: vs, t :: ts => SpSymBSubOk env v t ∧ SpSymBSubOkList env vs ts
    | _, _ => False
  termination_by vs _ => (sizeOf vs, 0, 0)
  decreasing_by
    all_goals simp_wf
    all_goals (apply Prod.Lex.left; omega)
end

/-- Leaf loan-type coherence for borrow-free `.borrowMut ℓ_in` (`ty'`),
    supporting both thin pointers (`U = none`) and unsize-coerced slices (`U = some N`). -/
def SpLeafLoanTyOk (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (L : LLBC.Loan → LLBC.Loan) (U : LLBC.Loan → Option Nat) (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty)
    (ℓ_in : LLBC.Loan) (ty' : SymTy) : Prop :=
  ∃ H_u : HiTyRel T GF Eff pc, sc.env.resolve? ty' = some H_u ∧
    (∀ x_sl N, ovsStripPatternsCore ty' = .slice x_sl → U (L ℓ_in) = some N →
      ∃ elemMiniTy elemSz elemAl, H_u.semInterp.resolvedTy.ty = .Slice elemMiniTy ∧
        elemMiniTy.layout? T = some (.Sized elemSz elemAl) ∧
        SpecInt.inBounds (elemSz.bytes * Int.ofNat N) .Signed (Target.ptrSize T) = true ∧
        loanTy? (L ℓ_in) = some (.Array elemMiniTy (Int.ofNat N)) ∧
        (∀ p_thin, ((L ℓ_in) ↦addr p_thin) ⊢@{IProp GF} ⌜p_thin.ptr.metadata = none⌝) ∧
        (∀ p_wide vs, H_u.semInterp.ownPlace γt p_wide (.slice vs) ⊢@{IProp GF}
          ⌜p_wide.ptr.metadata = some (.ElementCount (Int.ofNat vs.length)) ∧ elemAl.isAligned p_wide.ptr.thin_pointer.addr = true⌝) ∧
        (∀ ℓ_w p_thin p_wide id off vs, ((L ℓ_in) ↦addr p_thin) -∗ (ℓ_w ↦addr p_wide) -∗
          place_meta T p_thin (.Array elemMiniTy (Int.ofNat vs.length)) id off -∗
          H_u.semInterp.ownPlace γt p_wide (.slice vs) -∗ ⌜vs.length = N⌝)) ∧
    ((∀ x_sl, ovsStripPatternsCore ty' ≠ .slice x_sl) ∨ U (L ℓ_in) = none →
      loanTy? (L ℓ_in) = some H_u.semInterp.resolvedTy.ty)

/-- Static crate/resolver invariants on `sc` required for `SplitPending` (`M50`). -/
structure SplitPendingStaticWf
    (sc : CharonStateCtx T GF Eff pc krate fd) : Prop where
  hiEnvPoly : HiEnvPolyCoherent sc.env
  adtClosed : AdtFieldRegionsClosed sc.env.krate
  borrowsResolveNone : ∀ τ H, τ.hasBorrows = true → sc.env.resolve? τ = none
  hSemResNone : ∀ τ, τ.hasBorrows = true → sc.env.semResolver? τ = none
  localCompat :
    ∀ (x : LocalId) (τ_x : SymTy) (pty : PolyTyId),
      sc.localTy? x = some τ_x → sc.localPty? x = some pty →
      SymTyAppCompat sc.env τ_x (TyApp.ofPoly sc.env.hκ.toInstCtx pty)
  dropRootExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans
  adtCoh : AdtCodecBridgeCoh sc.opaqueAdts sc.env sc.ctx sc.bridge
  hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → sc.env.resolve? τ₁ = sc.env.resolve? τ₂
  hEraseCoh : ∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true)
    (hcar : sc.ctx.carrier τ₁ = sc.ctx.carrier τ₂) (H : HiTyRel T GF Eff pc)
    (h₁ : sc.env.resolve? τ₁ = some H) (h₂ : sc.env.resolve? τ₂ = some H)
    (a₁ : sc.ctx.carrier τ₁) (b : H.HiTy),
    sc.bridge.rel τ₁ H h₁ a₁ b → sc.bridge.rel τ₂ H h₂ (cast hcar a₁) b
  hPatternTy : ∀ (base : SymTy) (pat : TypePattern) (H_b H_p : HiTyRel T GF Eff pc),
    sc.env.resolve? base = some H_b → sc.env.resolve? (.pattern base pat) = some H_p →
    H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty
  hTupResolves : ∀ elems H, elems ≠ [] → sc.env.resolve? (.tuple elems) = some H →
    ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
      (br : TupleSemBridge pc fs tupSem),
      H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved sc.env elems fs
  hStructResolves : ∀ id rs ts cs trs fieldTys H,
    structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (none, fieldTys) →
    sc.env.resolve? (.adt id rs ts cs trs) = some H →
    ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
      (br : TupleSemBridge pc fs tupSem),
      structFieldSymTys? sc.env.krate id rs ts cs trs = some fieldTys ∧
      H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved sc.env fieldTys fs
  hEnumResolves : ∀ id vid disc rs ts cs trs vd fieldTys H,
    enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid (some disc) sc.ctx.aliasFuel = some (vd, fieldTys) →
    sc.env.resolve? (.adt id rs ts cs trs) = some H →
    ∃ (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
      (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length),
      (vars[vidFin]).disc = disc ∧
      enumVariantFieldSymTys? sc.env.krate id vid disc rs ts cs trs = some fieldTys ∧
      H = enumHiTyRelWithSem vars hne enumSem br ∧ FieldHiListResolved sc.env fieldTys (vars[vidFin]).fields
  hSliceResolves : ∀ elemTy I, elemTy.hasBorrows = false → sc.env.semResolver? (.slice elemTy) = some I →
    ∃ (H_elem : HiTyRel T GF Eff pc) (br : SliceSemBridge pc H_elem.semInterp I), sc.env.resolve? elemTy = some H_elem
  hRefPointee : ∀ id tyApps cArgs trArgs rk inner rty τ H_U,
    TyApp.resolve? T pc sc.env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
    getPolyTy? pc.bundle id = .ok (.Ref rk inner) →
    SymTyAppCompat sc.env τ (.poly inner tyApps cArgs trArgs) →
    sc.env.resolve? τ = some H_U →
    rty.ty = .Ptr (.Ref rk H_U.semInterp.resolvedTy.pointee)
  hRefLayout : ∀ id tyApps cArgs trArgs rk inner rty_ref rty_in,
    TyApp.resolve? T pc sc.env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty_ref →
    getPolyTy? pc.bundle id = .ok (.Ref rk inner) →
    TyApp.resolve? T pc sc.env.hκ.toInstCtx (.poly inner tyApps cArgs trArgs) false 64 = .ok rty_in →
    ∃ pt, rty_ref.ty = .Ptr (.Ref rk pt) ∧ rty_in.ty.layout? T = some pt.layout
  aliasFuel_eq : sc.ctx.aliasFuel = 16
  variant_disc_eq :
    ∀ {id rs ts cs trs vid disc_u fieldTys tup a td variants vd},
      sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a = some (vid, disc_u, ⟨fieldTys, tup⟩) →
      (krate.typeDecls[id]?).join = some td → td.kind = .Enum variants →
      variants[vid]? = some vd → disc_u = vd.discriminant.value

theorem sp_fieldHiListCarrierRel_of_all
    {sc : CharonStateCtx T GF Eff pc krate fd} :
    ∀ (elems : List SymTy) (fs : FieldHiList T GF Eff pc)
      (hres : FieldHiListResolved sc.env elems fs)
      (xs : List (Σ τ, sc.ctx.carrier τ)),
      xs.length = elems.length →
      xs = unpackRightProd sc.ctx elems (packRightProd sc.ctx elems xs) →
      (∀ (p : SymTy × (Σ τ, sc.ctx.carrier τ)), p ∈ elems.zip xs →
        ∀ h : p.2.1 = p.1, SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p.1 (cast (congrArg sc.ctx.carrier h) p.2.2)) →
      ∃ b : fs.HiTy,
        FieldHiListCarrierRel sc.env sc.ctx sc.bridge.rel elems fs hres (packRightProd sc.ctx elems xs) b := by
  intro elems; induction elems with
  | nil =>
    intro fs hres xs hl _ _
    cases fs with
    | nil => cases xs with | nil => exact ⟨(), trivial⟩ | cons _ _ => simp at hl
    | cons _ _ => cases hres
  | cons e es ih =>
    intro fs hres xs hl _ hbr
    cases fs with
    | nil => cases hres
    | cons H rest =>
      cases xs with
      | nil => simp at hl
      | cons p ps =>
        have heq_p : p.1 = e := by
          have hp := hbr (e, p) (.head _)
          -- `unpackRightProd` preserves element types at each position; handle both `es = []` and `_ :: _`
          cases es with
          | nil =>
            cases ps with
            | cons _ _ => simp at hl
            | nil =>
              have hu := congrArg List.head? ‹_›
              simp [unpackRightProd, packRightProd] at hu; cases hu; rfl
          | cons _ _ =>
            have hu := congrArg List.head? ‹_›
            simp [unpackRightProd, packRightProd] at hu; cases hu; rfl
        have hrel_e := hbr (e, p) (.head _) heq_p H hres.1
        obtain ⟨b_hd, hb_hd⟩ := hrel_e
        cases es with
        | nil =>
          cases ps with
          | cons _ _ => simp at hl
          | nil =>
            cases rest with
            | cons _ _ => cases hres.2
            | nil =>
              refine ⟨b_hd, ?_⟩
              dsimp only [packRightProd]; exact hb_hd
        | cons e₂ es₂ =>
          have hps_eq : ps = unpackRightProd sc.ctx (e₂ :: es₂) (packRightProd sc.ctx (e₂ :: es₂) ps) := by
            have hu := congrArg List.tail ‹_›
            cases ps with
            | nil => simp at hl
            | cons q qs =>
              simpa [unpackRightProd, packRightProd] using hu
          obtain ⟨b_tl, hb_tl⟩ := ih rest hres.2 ps (Nat.succ.inj hl) hps_eq fun q hq => hbr q (.tail _ hq)
          refine ⟨(b_hd, b_tl), ?_⟩
          dsimp only [packRightProd]; exact ⟨hb_hd, hb_tl⟩

/-- `SlotCarrierBridgeRel` on `.tuple elems` derived automatically from `SplitPendingStaticWf`
    (`hTupResolves`, `adtCoh.tuple_pack_rel`, `bridge.rel_unit`). -/
theorem sp_staticWf_tupBridge {sc : CharonStateCtx T GF Eff pc krate fd}
    (hstaticWf : SplitPendingStaticWf sc) :
    ∀ (elems : List SymTy) (a : sc.ctx.carrier (.tuple elems)),
      (∀ (p : SymTy × (Σ τ, sc.ctx.carrier τ)),
        p ∈ elems.zip (unpackRightProd sc.ctx elems (cast (sc.ctx.carrier_tuple elems) a)) →
        ∀ (h : p.2.1 = p.1), SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p.1 (cast (congrArg sc.ctx.carrier h) p.2.2)) →
      SlotCarrierBridgeRel sc.env sc.ctx sc.bridge (.tuple elems) a := by
  intro elems a hfields H hres
  cases elems with
  | nil =>
    dsimp only [HiTypeEnv.resolve?] at hres
    change resolveSymHiTyRel? sc.env .unit = some H at hres
    rw [resolveSymHiTyRel?_unit] at hres; injection hres with hEq; subst hEq
    exact ⟨(), (sc.bridge.rel_unit hres a ()).mpr trivial⟩
  | cons e rest =>
    obtain ⟨fs, tupSem, br, rfl, hres_fs⟩ := hstaticWf.hTupResolves (e :: rest) H (by simp) hres
    have hpack := sc.ctx.pack_unpackRightProd (e :: rest) (cast (sc.ctx.carrier_tuple (e :: rest)) a)
    let xs := unpackRightProd sc.ctx (e :: rest) (cast (sc.ctx.carrier_tuple (e :: rest)) a)
    have hlen : xs.length = (e :: rest).length := sc.ctx.unpackRightProd_length (e :: rest) _
    have hxs_eq : xs = unpackRightProd sc.ctx (e :: rest) (packRightProd sc.ctx (e :: rest) xs) := by
      rw [hpack]
    obtain ⟨b, hb⟩ := sp_fieldHiListCarrierRel_of_all (e :: rest) fs hres_fs xs hlen hxs_eq hfields
    rw [hpack] at hb
    exact ⟨b, hstaticWf.adtCoh.tuple_pack_rel (e :: rest) fs tupSem br hres_fs hres a b hb⟩

/-- `SlotCarrierBridgeRel` on `.pattern base pat` derived automatically from `sc.bridge.rel_eq_of_eraseSlotTy_eq`. -/
theorem sp_staticWf_patBridge {sc : CharonStateCtx T GF Eff pc krate fd} :
    ∀ (base : SymTy) (pat : TypePattern) (a : sc.ctx.carrier (.pattern base pat)),
      SlotCarrierBridgeRel sc.env sc.ctx sc.bridge base (cast (sc.ctx.carrier_pattern base pat) a) →
      SlotCarrierBridgeRel sc.env sc.ctx sc.bridge (.pattern base pat) a := by
  intro base pat a hbase H_p hres_p
  have hres_cp := hres_p
  rw [HiTypeEnv.resolve?, resolveSymHiTyRel?_pattern] at hres_cp
  cases hres_b : sc.env.resolve? base with
  | none => simp [HiTypeEnv.resolve?, hres_b] at hres_cp
  | some H_b =>
    obtain ⟨b_hi, hrel_b⟩ := hbase H_b hres_b
    have hrel := sc.bridge.rel_eq_of_eraseSlotTy_eq hres_b hres_p rfl (cast (sc.ctx.carrier_pattern base pat) a) b_hi hrel_b
    have hcast : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (rfl : base.eraseSlotTy = (SymTy.pattern base pat).eraseSlotTy))
        (cast (sc.ctx.carrier_pattern base pat) a) = a := by
      apply eq_of_heq; exact (cast_heq _ _).trans (cast_heq _ _)
    rw [hcast] at hrel; exact hrel

/-- Concrete `SplitPendingStaticWf` constructor from `CharonCtxPolyOk` and `HiTypeEnv` / `Crate`
    resolver properties (deriving `borrowsResolveNone` by structural induction on `SymTy`). -/
theorem mkSplitPendingStaticWf
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (hctx : CharonCtxPolyOk sc)
    (hiEnvPoly : HiEnvPolyCoherent sc.env)
    (adtClosed : AdtFieldRegionsClosed sc.env.krate)
    (dropRootExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans)
    (adtCoh : AdtCodecBridgeCoh sc.opaqueAdts sc.env sc.ctx sc.bridge)
    (hTupleNone : ∀ elems hs, (∃ e ∈ elems, sc.env.resolve? e = none) →
      elems ≠ [] → sc.env.tupleResolver elems hs = none)
    (hAdtNone : ∀ id rs ts hs cs trs, (SymTy.adt id rs ts cs trs).hasBorrows = true →
      sc.env.adtResolver id rs ts hs cs trs = none)
    (hPatNone : ∀ base pat H_b, base.hasBorrows = true → sc.env.resolve? base = none →
      sc.env.patternResolver base pat H_b = none)
    (hTraitNone : ∀ tr aid, tr.hasBorrows = true →
      sc.env.assocResolver tr aid = none ∧
      (∀ cid, tr ≠ .clause cid) ∧
      (∀ b cid, tr ≠ .parentClause b cid) ∧
      (∀ b aid' cid, tr ≠ .itemClause b aid' cid) ∧
      (∀ tid aTys aid' t, tr = .builtinOrAuto tid aTys → (aid', t) ∈ aTys → t.hasBorrows = true))
    (hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → sc.env.resolve? τ₁ = sc.env.resolve? τ₂)
    (hEraseCoh : ∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true)
      (hcar : sc.ctx.carrier τ₁ = sc.ctx.carrier τ₂) (H : HiTyRel T GF Eff pc)
      (h₁ : sc.env.resolve? τ₁ = some H) (h₂ : sc.env.resolve? τ₂ = some H)
      (a₁ : sc.ctx.carrier τ₁) (b : H.HiTy),
      sc.bridge.rel τ₁ H h₁ a₁ b → sc.bridge.rel τ₂ H h₂ (cast hcar a₁) b)
    (hPatternTy : ∀ (base : SymTy) (pat : TypePattern) (H_b H_p : HiTyRel T GF Eff pc),
      sc.env.resolve? base = some H_b → sc.env.resolve? (.pattern base pat) = some H_p →
      H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty)
    (hTupResolves : ∀ elems H, elems ≠ [] → sc.env.resolve? (.tuple elems) = some H →
      ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
        (br : TupleSemBridge pc fs tupSem),
        H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved sc.env elems fs)
    (hStructResolves : ∀ id rs ts cs trs fieldTys H,
      structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (none, fieldTys) →
      sc.env.resolve? (.adt id rs ts cs trs) = some H →
      ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
        (br : TupleSemBridge pc fs tupSem),
        structFieldSymTys? sc.env.krate id rs ts cs trs = some fieldTys ∧
        H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved sc.env fieldTys fs)
    (hEnumResolves : ∀ id vid disc rs ts cs trs vd fieldTys H,
      enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid (some disc) sc.ctx.aliasFuel = some (vd, fieldTys) →
      sc.env.resolve? (.adt id rs ts cs trs) = some H →
      ∃ (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
        (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length),
        (vars[vidFin]).disc = disc ∧
        enumVariantFieldSymTys? sc.env.krate id vid disc rs ts cs trs = some fieldTys ∧
        H = enumHiTyRelWithSem vars hne enumSem br ∧ FieldHiListResolved sc.env fieldTys (vars[vidFin]).fields)
    (hRefPointee : ∀ id tyApps cArgs trArgs rk inner rty τ H_U,
      TyApp.resolve? T pc sc.env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      getPolyTy? pc.bundle id = .ok (.Ref rk inner) →
      SymTyAppCompat sc.env τ (.poly inner tyApps cArgs trArgs) →
      sc.env.resolve? τ = some H_U →
      rty.ty = .Ptr (.Ref rk H_U.semInterp.resolvedTy.pointee))
    (hRefLayout : ∀ id tyApps cArgs trArgs rk inner rty_ref rty_in,
      TyApp.resolve? T pc sc.env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty_ref →
      getPolyTy? pc.bundle id = .ok (.Ref rk inner) →
      TyApp.resolve? T pc sc.env.hκ.toInstCtx (.poly inner tyApps cArgs trArgs) false 64 = .ok rty_in →
      ∃ pt, rty_ref.ty = .Ptr (.Ref rk pt) ∧ rty_in.ty.layout? T = some pt.layout
  aliasFuel_eq : sc.ctx.aliasFuel = 16
  variant_disc_eq :
    ∀ {id rs ts cs trs vid disc_u fieldTys tup a td variants vd},
      sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a = some (vid, disc_u, ⟨fieldTys, tup⟩) →
      (krate.typeDecls[id]?).join = some td → td.kind = .Enum variants →
      variants[vid]? = some vd → disc_u = vd.discriminant.value)
    (hSemResNone : ∀ τ, τ.hasBorrows = true → sc.env.semResolver? τ = none := fun _ _ => rfl)
    (hSliceResolves : ∀ elemTy I, elemTy.hasBorrows = false → sc.env.semResolver? (.slice elemTy) = some I →
      ∃ (H_elem : HiTyRel T GF Eff pc) (br : SliceSemBridge pc H_elem.semInterp I),
        sc.env.resolve? elemTy = some H_elem := fun _ _ _ h => by cases h)
    (hAliasFuel : sc.ctx.aliasFuel = 16 := rfl)
    (hVariantDisc : ∀ {id rs ts cs trs vid disc_u fieldTys tup a td variants vd},
      sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a = some (vid, disc_u, ⟨fieldTys, tup⟩) →
      (krate.typeDecls[id]?).join = some td → td.kind = .Enum variants →
      variants[vid]? = some vd → disc_u = vd.discriminant.value) :
    SplitPendingStaticWf sc := by
  have hborNone : ∀ τ : SymTy, τ.hasBorrows = true → sc.env.resolve? τ = none := by
    intro τ hτ
    have hrec : ∀ (n : Nat) (τ₀ : SymTy), sizeOf τ₀ ≤ n → τ₀.hasBorrows = true → sc.env.resolve? τ₀ = none := by
      intro n; induction n using Nat.strongRecOn with
      | _ n ih =>
        intro τ₀ hsz hhb
        cases τ₀ with
        | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never =>
          simp [SymTy.hasBorrows] at hhb
        | ref _ _ _ => simp [HiTypeEnv.resolve?]
        | box inner =>
          have hb : inner.hasBorrows = true := by simpa [SymTy.hasBorrows] using hhb
          rw [HiTypeEnv.resolve?, resolveSymHiTyRel?_box, ih (sizeOf inner) (by simp_wf at *; omega) inner (Nat.le_refl _) hb]
        | array elem len =>
          have hb : elem.hasBorrows = true := by simpa [SymTy.hasBorrows] using hhb
          rw [HiTypeEnv.resolve?, resolveSymHiTyRel?_array, ih (sizeOf elem) (by simp_wf at *; omega) elem (Nat.le_refl _) hb]
        | slice elem =>
          have hb : elem.hasBorrows = true := by simpa [SymTy.hasBorrows] using hhb
          rw [HiTypeEnv.resolve?, resolveSymHiTyRel?_slice, ih (sizeOf elem) (by simp_wf at *; omega) elem (Nat.le_refl _) hb]
        | pattern base pat =>
          have hb : base.hasBorrows = true := by simpa [SymTy.hasBorrows] using hhb
          rw [HiTypeEnv.resolve?, resolveSymHiTyRel?_pattern, ih (sizeOf base) (by simp_wf at *; omega) base (Nat.le_refl _) hb]; rfl
        | adt id rs ts cs trs =>
          rw [HiTypeEnv.resolve?, resolveSymHiTyRel?_adt]; exact hAdtNone id rs ts _ cs trs hhb
        | tuple elems =>
          cases elems with
          | nil => simp [SymTy.hasBorrows] at hhb
          | cons e rest =>
            simp only [SymTy.hasBorrows, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hhb
            rcases hhb with ⟨f, hf, hfb⟩
            have hlt : sizeOf f < n := by
              have hfm := SymTy.mem_tuple_sizeOf_lt hf
              omega
            rw [HiTypeEnv.resolve?, resolveSymHiTyRel?_tuple_cons]
            exact hTupleNone (e :: rest) _ ⟨f, hf, ih (sizeOf f) hlt f (Nat.le_refl _) hfb⟩ (by simp)
        | traitType tr aid =>
          have htr : tr.hasBorrows = true := by simpa [SymTy.hasBorrows] using hhb
          obtain ⟨h_ass, hn1, hn2, hn3, h_ba⟩ := hTraitNone tr aid htr
          dsimp only [HiTypeEnv.resolve?]; rw [resolveSymHiTyRel?.eq_def]; dsimp only
          cases tr with
          | builtinOrAuto tid assocTys =>
            suffices hfs : (assocTys.attach.findSome? fun ⟨⟨aid', t⟩, ht⟩ =>
                if aid' == aid then resolveSymHiTyRel? sc.env t else none) = none by
              rw [hfs, Option.none_orElse]; exact h_ass
            apply List.findSome?_eq_none.mpr; intro ⟨⟨aid', t⟩, ht⟩ _
            split
            · have ht_hb := h_ba tid assocTys aid' t rfl ht
              have hlt : sizeOf t < n := by
                have htm := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
                simp only [SymTy.traitType.sizeOf_spec] at hsz; omega
              exact ih (sizeOf t) hlt t (Nat.le_refl _) ht_hb
            · rfl
          | clause cid => exact False.elim (hn1 cid rfl)
          | parentClause b cid => exact False.elim (hn2 b cid rfl)
          | itemClause b aid' cid => exact False.elim (hn3 b aid' cid rfl)
          | selfId => simp [SymTraitRef.hasBorrows] at htr
          | traitImpl _ _ _ _ _ =>
            simp only [HiTypeEnv.resolveTraitSpec?]; cases sc.env.traitImplResolver _ _ _ _ _ <;> simp [h_ass]
    exact hrec (sizeOf τ) τ (Nat.le_refl _) hτ
  exact ⟨hiEnvPoly, adtClosed, fun τ _ h => hborNone τ h, hSemResNone, hctx.localCompat, dropRootExt, adtCoh,
    hEraseRes, hEraseCoh, hPatternTy, hTupResolves, hStructResolves, hEnumResolves, hSliceResolves, hRefPointee, hRefLayout, hAliasFuel, hVariantDisc⟩

mutual
  /-- Carrier-evaluated shared-borrow pool agreement at nested `.borrowShr ℓ_s _` leaves inside
      `(v, τ, a)` against `srWit.shrPoolOf (.loan ℓ)`, using the exact evaluated `a_u` (`[P1-2c]`). -/
  def SpNestedBorrowShrEvalRel
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
      (bridge : HiCarrierBridge env ctx) (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)) :
      (v : SymVal) → (τ : SymTy) → ctx.carrier τ → Prop
    | v, .pattern b pat, a =>
      SpNestedBorrowShrEvalRel env ctx bridge S L shrPool v b (cast (ctx.carrier_pattern b pat) a)
    | .box w, .box inner, a =>
      SpNestedBorrowShrEvalRel env ctx bridge S L shrPool w inner (cast (ctx.carrier_box inner) a)
    | .borrowMut _ w, .ref ρ inner .Mut, a =>
      SpNestedBorrowShrEvalRel env ctx bridge S L shrPool w inner (cast (ctx.carrier_ref ρ inner .Mut) a)
    | .borrowShr ℓ_s _, .ref ρ innerSh .Shared, a =>
      !innerSh.hasBorrows = true ∧
      ∃ (H_s : HiTyRel T GF Eff pc) (b_shr : ShrPlaceBind T GF Eff pc)
        (hres : env.resolve? innerSh = some H_s) (hH : b_shr.H_in = H_s),
        b_shr ∈ shrPool ρ ∧
        bridge.rel innerSh H_s hres (cast (ctx.carrier_ref ρ innerSh .Shared) a) (hH ▸ b_shr.a_hi) ∧
        (isUnsizedTarget env innerSh = true →
          (∃ num, b_shr.place.ptr.metadata = some (.ElementCount num)) ∧
          H_s.semInterp.resolvedTy.pointee.layout.metaKind = .ElementCount) ∧
        (∀ p_shr, ((L ℓ_s) ↦addr p_shr) ⊢@{IProp GF}
          ⌜p_shr = b_shr.place⌝ ∨
            ∃ (N : Nat) (vs : List LLBCVal) (pin : ShrLoanPinEntry T GF Eff pc),
              ⌜isUnsizedTarget env innerSh = true ∧
                S.get? (L ℓ_s) = some pin ∧ pin.valLlbc = .array vs ∧ vs.length = N ∧
                p_shr.ptr.metadata = none ∧
                b_shr.place.ptr = ThinPointer.widen p_shr.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                b_shr.place.aligned = p_shr.aligned⌝)
    | .tuple vs, .tuple τs, a =>
      if vs.length = τs.length then
        SpNestedBorrowShrEvalRelList env ctx bridge S L shrPool vs
          (unpackRightProd ctx τs (cast (ctx.carrier_tuple τs) a))
      else True
    | .tuple vs, .adt id rs ts cs trs, a =>
      match structFieldSymTys? env.krate id rs ts cs trs with
      | some fieldTys =>
        if vs.length = fieldTys.length then
          match ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a with
          | some tup => SpNestedBorrowShrEvalRelList env ctx bridge S L shrPool vs (unpackRightProd ctx fieldTys tup)
          | none => True
        else True
      | none => True
    | .variant tyId vid disc vs, .adt id rs ts cs trs, a =>
      if tyId == id then
        match enumVariantFieldSymTys? env.krate id vid disc rs ts cs trs with
        | some vFieldTys =>
          if vs.length = vFieldTys.length then
            match ctx.adtCodec.unpackVariant? id rs ts cs trs a with
            | some (vid', _, ⟨fts, tup⟩) =>
              if h : vid' = vid ∧ fts = vFieldTys then
                SpNestedBorrowShrEvalRelList env ctx bridge S L shrPool vs
                  (unpackRightProd ctx vFieldTys (cast (congrArg (fun l => rightProdType (l.map ctx.carrier)) h.2) tup))
              else True
            | none => True
          else True
        | none => True
      else True
    | .array _ es, .array elemTy len, a =>
      if es.length = len then
        SpNestedBorrowShrEvalRelElem env ctx bridge S L shrPool elemTy
          (es.zip (cast (ctx.carrier_array elemTy len) a))
      else True
    | .slice _ es, .slice elemTy, a =>
      SpNestedBorrowShrEvalRelElem env ctx bridge S L shrPool elemTy
        (es.zip (cast (ctx.carrier_slice elemTy) a))
    | _, _, _ => True
  termination_by v τ _ => (sizeOf v, sizeOf τ)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

  def SpNestedBorrowShrEvalRelList
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
      (bridge : HiCarrierBridge env ctx) (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)) :
      (vs : List SymVal) → List (Σ τ, ctx.carrier τ) → Prop
    | v :: vs, ⟨τ, a⟩ :: rest =>
      SpNestedBorrowShrEvalRel env ctx bridge S L shrPool v τ a ∧
      SpNestedBorrowShrEvalRelList env ctx bridge S L shrPool vs rest
    | _, _ => True
  termination_by vs _ => (sizeOf vs, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)

  def SpNestedBorrowShrEvalRelElem
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
      (bridge : HiCarrierBridge env ctx) (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)) (elemTy : SymTy) :
      (ps : List (SymVal × ctx.carrier elemTy)) → Prop
    | (e, a) :: ps =>
      SpNestedBorrowShrEvalRel env ctx bridge S L shrPool e elemTy a ∧
      SpNestedBorrowShrEvalRelElem env ctx bridge S L shrPool elemTy ps
    | [] => True
  termination_by ps => (sizeOf ps, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Compatibility of the mutable-borrow hole type along context `C` starting at `τ` against `ty_in`. -/
def spHoleMutBorrowCompat (krate : Crate) (ty_in : SymTy) : SymValCtx → SymTy → Prop
  | .hole, τ => ∃ ρ_m τ_m, ovsStripPatternsCore τ = .ref ρ_m τ_m .Mut ∧ mutBorrowLoanTyCompat τ_m ty_in = true
  | C, .pattern base _ => spHoleMutBorrowCompat krate ty_in C base
  | .box C_i, .box inner => spHoleMutBorrowCompat krate ty_in C_i inner
  | .tuple pre C_i _, .tuple τs => ∃ τ_m, τs[pre.length]? = some τ_m ∧ spHoleMutBorrowCompat krate ty_in C_i τ_m
  | .tuple pre C_i _, .adt id rs ts cs trs =>
    ∃ fs τ_m, structFieldSymTys? krate id rs ts cs trs = some fs ∧ fs[pre.length]? = some τ_m ∧
      spHoleMutBorrowCompat krate ty_in C_i τ_m
  | .variant tid vid disc pre C_i _, .adt tid' rs ts cs trs =>
    tid = tid' ∧ ∃ fs τ_m, enumVariantFieldSymTys? krate tid vid disc rs ts cs trs = some fs ∧
      fs[pre.length]? = some τ_m ∧ spHoleMutBorrowCompat krate ty_in C_i τ_m
  | .array _ _ C_i _, .array elem _ => spHoleMutBorrowCompat krate ty_in C_i elem
  | .slice _ _ C_i _, .slice elem | .slice _ _ C_i _, .array elem _ => spHoleMutBorrowCompat krate ty_in C_i elem
  | _, _ => False
termination_by C τ => (sizeOf C, sizeOf τ)

/-- Persistent per-leaf agreement token recorded on a wire cell `(io ℓ, r)` at slot leaf index `j`
    when detaching an unpinned nested mutable borrow (`srWit.placePin (.loanInner o r) [j]? = none`). -/
noncomputable def spWireAgreed {GF : BundledGFunctors} [LLBCBaseGS GF]
    (γ_w : GName) (j : Nat) (p_in : MrPlace) : IProp GF :=
  frameMapFrag (GF := GF) γ_w (.anon j) DFrac.discard { pty := 0, val := .box p_in .bot }

mutual
  /-- Mirror of `NestedInnerAddrPinsStep` carrying persistent `spWireAgreed γ_w j p_wire` tokens
      alongside `(L ℓ_in) ↦addr p_in` (and wide unsize-coerced `ℓ_w ↦addr p_wire` + `place_meta`
      when `U (L ℓ_in) = some N` on `.slice`) for every unpinned leaf where `γMap r = some γ_w`. -/
  noncomputable def NestedInnerWireAgreedPinsStep (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
      (U : LLBC.Loan → Option Nat) (sliceElemOf : SymTy → Option _root_.MiniRust.Ty)
      (placePin : BackSlotKey → List MrPlace) (γMap : RegionVar → Option GName) (ℓ_outer : LLBC.Loan)
      (nextIdx : RegionVar → Nat) (v : SymVal) (τ : SymTy) : IProp GF × (RegionVar → Nat) :=
    match τ with
    | .pattern τ_in _ => NestedInnerWireAgreedPinsStep krate L io U sliceElemOf placePin γMap ℓ_outer nextIdx v τ_in
    | .box τ_in =>
      match v with
      | .symB _ _ => (iprop(emp), fun ρ => nextIdx ρ + spWireOrigLeafCount ρ τ)
      | .box w => NestedInnerWireAgreedPinsStep krate L io U sliceElemOf placePin γMap ℓ_outer nextIdx w τ_in
      | _ => (iprop(emp), nextIdx)
    | .ref r τ_in .Mut =>
      match v with
      | .symB _ _ => (iprop(emp), fun ρ => nextIdx ρ + spWireOrigLeafCount ρ τ)
      | .borrowMut ℓ_in w_in =>
        let P_here : IProp GF :=
          match (placePin (.loanInner (io ℓ_outer) r))[nextIdx r]? with
          | some p_in => iprop((L ℓ_in) ↦addr p_in)
          | none =>
            match U (L ℓ_in), ovsStripPatternsCore τ_in with
            | some N, .slice _ =>
              iprop(∃ (p_wire : MrPlace) (ℓ_w : LLBC.Loan) (p_thin : MrPlace)
                  (arrMiniTy : _root_.MiniRust.Ty) (id : AllocId) (off : Offset),
                ((L ℓ_in) ↦addr p_thin) ∗ (ℓ_w ↦addr p_wire) ∗ place_meta T p_thin arrMiniTy id off ∗
                ⌜p_thin.ptr.metadata = none ∧
                  p_wire.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                  p_wire.aligned = p_thin.aligned ∧
                  (∀ el, sliceElemOf τ_in = some el → arrMiniTy = .Array el (Int.ofNat N))⌝ ∗
                match γMap r with
                | some γ_w => spWireAgreed (GF := GF) γ_w (nextIdx r) p_wire
                | none => iprop(emp))
            | _, _ =>
              iprop(∃ p_in : MrPlace, (L ℓ_in) ↦addr p_in ∗
                match γMap r with
                | some γ_w => spWireAgreed (GF := GF) γ_w (nextIdx r) p_in
                | none => iprop(emp))
        let next₁ : RegionVar → Nat := fun ρ => if ρ == r then nextIdx ρ + 1 else nextIdx ρ
        if τ_in.hasBorrows then
          let (P_sub, next₂) := NestedInnerWireAgreedPinsStep krate L io U sliceElemOf placePin γMap ℓ_outer next₁ w_in τ_in
          (iprop(P_here ∗ P_sub), next₂)
        else (P_here, next₁)
      | _ => (iprop(emp), nextIdx)
    | .tuple τs =>
      match v with
      | .symB _ _ => (iprop(emp), fun ρ => nextIdx ρ + spWireOrigLeafCount ρ τ)
      | .tuple vs => NestedInnerWireAgreedPinsList krate L io U sliceElemOf placePin γMap ℓ_outer nextIdx vs τs
      | _ => (iprop(emp), nextIdx)
    | .adt id rs ts cs trs =>
      match v with
      | .symB _ _ => (iprop(emp), fun ρ => nextIdx ρ + spWireOrigLeafCount ρ τ)
      | .tuple vs =>
        match structFieldSymTys? krate id rs ts cs trs with
        | some fTys => NestedInnerWireAgreedPinsList krate L io U sliceElemOf placePin γMap ℓ_outer nextIdx vs fTys
        | none => (iprop(emp), nextIdx)
      | .variant tyId vid disc vs =>
        if tyId == id then
          match enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | some vTys => NestedInnerWireAgreedPinsList krate L io U sliceElemOf placePin γMap ℓ_outer nextIdx vs vTys
          | none => (iprop(emp), nextIdx)
        else (iprop(emp), nextIdx)
      | _ => (iprop(emp), nextIdx)
    | .array elemTy _ | .slice elemTy =>
      match v with
      | .symB _ _ => (iprop(emp), fun ρ => nextIdx ρ + spWireOrigLeafCount ρ τ)
      | .array _ es | .slice _ es => NestedInnerWireAgreedPinsList krate L io U sliceElemOf placePin γMap ℓ_outer nextIdx es (es.map fun _ => elemTy)
      | _ => (iprop(emp), nextIdx)
    | _ => (iprop(emp), nextIdx)
  termination_by (sizeOf v, sizeOf τ)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

  noncomputable def NestedInnerWireAgreedPinsList (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
      (U : LLBC.Loan → Option Nat) (sliceElemOf : SymTy → Option _root_.MiniRust.Ty)
      (placePin : BackSlotKey → List MrPlace) (γMap : RegionVar → Option GName) (ℓ_outer : LLBC.Loan) :
      (RegionVar → Nat) → List SymVal → List SymTy → IProp GF × (RegionVar → Nat)
    | nextIdx, v :: vs, τ :: τs =>
      let (P_hd, next₁) := NestedInnerWireAgreedPinsStep krate L io U sliceElemOf placePin γMap ℓ_outer nextIdx v τ
      let (P_tl, next₂) := NestedInnerWireAgreedPinsList krate L io U sliceElemOf placePin γMap ℓ_outer next₁ vs τs
      (iprop(P_hd ∗ P_tl), next₂)
    | nextIdx, _, _ => (iprop(emp), nextIdx)
  termination_by _ vs _ => (sizeOf vs, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

noncomputable def NestedInnerWireAgreedPins (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (U : LLBC.Loan → Option Nat) (sliceElemOf : SymTy → Option _root_.MiniRust.Ty)
    (placePin : BackSlotKey → List MrPlace) (γMap : RegionVar → Option GName) (ℓ_outer : LLBC.Loan)
    (nextIdx : RegionVar → Nat) (v : SymVal) (τ : SymTy) : IProp GF :=
  (NestedInnerWireAgreedPinsStep krate L io U sliceElemOf placePin γMap ℓ_outer nextIdx v τ).1

noncomputable def spSliceElemOf (env : HiTypeEnv T GF Eff pc) (τ : SymTy) : Option _root_.MiniRust.Ty :=
  match env.resolve? τ with
  | some H => match H.semInterp.resolvedTy.ty with | .Slice el => some el | _ => none
  | none => none

/-- Redex-scoped `CharonSlotResWit` coherence invariant maintained inside `CharonStateInterpBody`
    (`OwnStateLedgerCore`):
    - Synchronizes `srWit.placePin = wit.placePin`, `wit.anonApp?` `TraitRefsWf`, `.symB` plain/slice
      coherence, and `findLoanShr?` snapshot determinism (`[P1-2]`).
    - Scopes ALL `SplitPending` wire/pin/pool/kind checks strictly to actual active redexes
      `((SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in),
        h_bor.read? Ω = some (.borrowMut ℓ v_inner))` without `↔ False` universal traps (`[P1-2a..c]`):
      * supports `wireOuterLoanOf` distinct from nested `wit.L ℓ_in` (`subTicketOf ⊢ loanTicketOf`),
      * supports `&mut [T]` (`ossIsSliceOrArray`) and `mutBorrowLoanTyCompat` (erased regions / coerced arrays),
      * supports `&mut Box<&'a mut T>` (no `SpNoBorrowBox`),
      * ties `shrPoolOf (.loan ℓ)` `b_shr.a_hi` to the evaluated carrier `a` (never `∀ a_u`), and
      * only inspects `(wit.L ℓ_in) ↦addr p_in` conditionally (never `⊢ ↦addr` from `emp`). -/
structure CharonSlotResWitCoherent
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes) : Prop where
  placePin_eq : srWit.placePin = wit.placePin
  anonApp_wf : ∀ u t_u, wit.anonApp? u = some t_u → TyApp.TraitRefsWf T pc.env.prog t_u
  symB_ok : ∀ σ, Ω.containsSymB σ → SymBEntryMutPlainOk sc.env.krate wit.Γ_symB σ
  symB_slice_orig : ∀ σ el e,
    SymStateContainsEnvSymBTy Ω σ (.slice el) → wit.Γ_symB.get? σ = some e → e.origTy = .slice el
  complSyms_ok : ∀ σ ∈ wit.complSyms, SymBEntryMutPlainOk sc.env.krate wit.Γ_symB σ
  shrSnap_det : ∀ ℓ' snap (τ₁ τ₂ : SymTy) (a₁ : sc.ctx.carrier τ₁) (a₂ : sc.ctx.carrier τ₂) t,
    findLoanShr? Ω ℓ' = some t → t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ' snap) →
    EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB snap τ₁ a₁ →
    EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB snap τ₂ a₂ →
    τ₁.eqUpToRegions τ₂ = true ∧ HEq a₁ a₂
  shrSnap_disjStat : ∀ ℓ' t snap, findLoanShr? Ω ℓ' = some t → t.isHoleTarget = true →
    t.read? Ω = some (.loanShr ℓ' snap) → wit.extShrLoans[ℓ']? = none
  innerOut_noAlias : ∀ A_outer ∈ Ω.abs, ∀ idx h_bor ℓ ty_in v_inner,
    (SymLoanTarget.absHole A_outer.id idx .hole).read? Ω = some (.loanMut ℓ ty_in) →
    h_bor.read? Ω = some (.borrowMut ℓ v_inner) →
    ty_in.hasBorrows = true → v_inner.canSplitPendingMut = true →
    ∀ B_outer ∈ Ω.abs, ∀ ℓ₁ ty₁, .loanMut ℓ₁ ty₁ ∈ B_outer.entries → ℓ₁ ≠ ℓ →
      ∀ P_t ∈ Ω.abs, A_outer.id ∈ P_t.parents → B_outer.id ∈ P_t.parents →
        ∀ r ∈ P_t.regions, ∀ τ, (env_exec.innerOrigin ℓ₁, r, τ) ∈ wit.ectx.innerOut P_t.id →
          env_exec.innerOrigin ℓ₁ ≠ env_exec.innerOrigin ℓ
  symHoleBorrowMut_origin_inj : ∀ (h₁ h₂ : SymHole) (ℓ₁ ℓ₂ : LLBC.Loan) (v₁ v₂ : SymVal),
    h₁.read? Ω = some (.borrowMut ℓ₁ v₁) →
    h₂.read? Ω = some (.borrowMut ℓ₂ v₂) →
    ℓ₁ ≠ ℓ₂ → env_exec.innerOrigin ℓ₁ ≠ env_exec.innerOrigin ℓ₂
  innerOut_childFresh : ∀ outerId idx ℓ ty_in A_outer,
    (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in) →
    Ω.findAbs? outerId = some A_outer →
    ∀ P ∈ Ω.abs, outerId ∈ P.parents →
    ∀ r τ, (env_exec.innerOrigin ℓ, r, τ) ∈ wit.ectx.innerOut P.id →
      r ∉ A_outer.regions
  splitPending_redex_coh : ∀ (outerId : AbsId) (idx : Nat) (h_bor : SymHole)
      (ℓ : LLBC.Loan) (ty_in : SymTy) (v_inner : SymVal),
    (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in) →
    h_bor.read? Ω = some (.borrowMut ℓ v_inner) →
    ty_in.hasBorrows = true →
    v_inner.canSplitPendingMut = true →
    (∃ R, splitPendingArgOK R v_inner ty_in = true ∨ splitPendingArgOKDag R v_inner ty_in = true) →
    (∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m v_inner) ∧
    SpPlainLitOk v_inner ty_in ∧
    SpNoErasedMutRegion v_inner ty_in ∧
    SpNoBorrowSlice v_inner ty_in ∧
    (∀ σ τ_s e, SpNestedSymBAt σ τ_s v_inner ty_in → τ_s.hasBorrows = true →
      wit.Γ_symB.get? σ = some e → SpSymBSubOk sc.env e.valSym e.origTy) ∧
    SpInnerBorrowMutCoherent sc wit.L wit.U Ω v_inner ty_in ∧
    ((∀ x C τ_x, h_bor = .localHole x C → sc.localTy? x = some τ_x →
        spHoleMutBorrowCompat sc.env.krate ty_in C τ_x) ∧
      (∀ u C τ_u, h_bor = .anonHole u C → wit.anonTy? u = some τ_u →
        spHoleMutBorrowCompat sc.env.krate ty_in C τ_u) ∧
      (ossIsSliceOrArray ty_in = false →
        srWit.loanResKind ℓ = .none ∨
        (srWit.loanResKind ℓ = .full ty_in) ∨
        (∃ ℓ_sh ty_mr pt, srWit.loanResKind ℓ = .nestedShell ℓ_sh ty_mr pt ∧
          ∃ ρ inner_t w_sh, ovsStripPatternsCore ty_in = .ref ρ inner_t .Mut ∧
            (isUnsizedTarget sc.env inner_t = false ∨ wit.U (wit.L ℓ_sh) = none) ∧
            v_inner = .borrowMut ℓ_sh w_sh ∧ wit.loanTy? (wit.L ℓ) = some ty_mr ∧
            ty_mr.layout? T = some pt.layout ∧
            ∀ t_m (rty : ResolvedTy), TyApp.resolve? T pc sc.env.hκ.toInstCtx t_m false 64 = .ok rty →
              SymTyAppCompat sc.env ty_in t_m → ty_mr = rty.ty))) ∧
    ((h_bor.isLocal = true ∨ ∃ u C, h_bor = .anonHole u C ∧ (wit.anonApp? u).isSome = true) →
      (∀ u C, h_bor = .anonHole u C → (wit.anonApp? u).isSome = true → C ≠ .hole → C.hasBoxHop = true) ∧
      (∀ x_sl n, ovsStripPatternsCore ty_in = .slice x_sl → wit.U (wit.L ℓ) = some n →
        match v_inner with | .slice _ es => es.length = n | _ => True) ∧
      (srWit.loanResKind ℓ = .full ty_in →
        (∀ (t_m : TyApp) (rty : ResolvedTy), SymTyAppCompat sc.env ty_in t_m →
          TyApp.resolve? T pc sc.env.hκ.toInstCtx t_m false 64 = .ok rty →
          wit.loanTy? (wit.L ℓ) = some rty.ty) ∧
        (∀ ρ_m j p_in, ⊢@{IProp GF} srWit.loanTicketOf ℓ ρ_m (wit.L ℓ) j p_in) ∧
        SpSubPlainResolveOk sc.env v_inner ty_in ∧
        (∀ a : sc.ctx.carrier ty_in,
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_inner ty_in a →
          SpNestedBorrowShrEvalRel sc.env sc.ctx sc.bridge wit.S wit.L (srWit.shrPoolOf (.loan ℓ)) v_inner ty_in a) ∧
        (∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' v_inner ty_in →
          (!ty'.hasBorrows = true → SpLeafLoanTyOk sc γt wit.L wit.U wit.loanTy? ℓ_in ty') ∧
          (ty'.hasBorrows = true →
            (∀ (t_n : TyApp) (rty_n : ResolvedTy), SymTyAppCompat sc.env ty' t_n →
              TyApp.resolve? T pc sc.env.hκ.toInstCtx t_n false 64 = .ok rty_n →
              wit.loanTy? (wit.L ℓ_in) = some rty_n.ty) ∧
            ∃ H_pt : HiTyRel T GF Eff pc, ∀ ty_l, wit.loanTy? (wit.L ℓ_in) = some ty_l →
              H_pt.semInterp.resolvedTy.ty.layout? T = ty_l.layout? T)) ∧
        (∀ σ τ_s e, SpNestedSymBAt σ τ_s v_inner ty_in → τ_s.hasBorrows = true →
          wit.Γ_symB.get? σ = some e →
          SpSymBSubOk sc.env e.valSym e.origTy ∧
          (∀ a_e : sc.ctx.carrier e.origTy,
            EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB e.valSym e.origTy a_e →
            SpNestedBorrowShrEvalRel sc.env sc.ctx sc.bridge wit.S wit.L (srWit.shrPoolOf (.loan ℓ)) e.valSym e.origTy a_e) ∧
          (∀ ℓ_in ty', SpSymBNestedBorrowMutAt sc.env.krate ℓ_in ty' e.valSym e.origTy →
            (!ty'.hasBorrows = true → SpLeafLoanTyOk sc γt wit.L wit.U wit.loanTy? ℓ_in ty') ∧
            (ty'.hasBorrows = true →
              (∀ (t_n : TyApp) (rty_n : ResolvedTy), SymTyAppCompat sc.env ty' t_n →
                TyApp.resolve? T pc sc.env.hκ.toInstCtx t_n false 64 = .ok rty_n →
                wit.loanTy? (wit.L ℓ_in) = some rty_n.ty) ∧
              ∃ H_pt : HiTyRel T GF Eff pc, ∀ ty_l, wit.loanTy? (wit.L ℓ_in) = some ty_l →
                H_pt.semInterp.resolvedTy.ty.layout? T = ty_l.layout? T)) ∧
          (∀ s τ₀, symValContainsSymTy s τ₀ e.valSym → wit.vals_symB s τ₀ = env_exec.vals s τ₀)))) ∧
      ((symBsInVal v_inner).Nodup ∧
        ∀ ℓ_s ρ_s innerSh, SpNestedBorrowShrAt ℓ_s ρ_s innerSh v_inner ty_in →
          ∀ ty_v, symValContainsBorrowShrTy ℓ_s ty_v v_inner → ty_v.eqUpToErasedRegions innerSh = true) ∧
      (∀ ℓ_in r j ty' p_in p₀, SpNestedBorrowMutLeafAt ℓ_in r j ty' v_inner ty_in →
        wit.U (wit.L ℓ_in) = none →
        (wit.placePin (.loanInner (env_exec.innerOrigin ℓ) r))[j]? = some p₀ →
        ((wit.L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝) ∧
      (∀ r, (ty_in.giveBackSlotTy? [r]).isSome = true →
        srWit.wireOrig? (.loanInner (env_exec.innerOrigin ℓ) r) = some (r, ty_in) ∧
        symTyFuelSize ty_in ≤ 32 ∧
        (∀ σ_in ty_s, SpNestedSymBAt σ_in ty_s v_inner ty_in → ty_s.containsRegion r = true →
          srWit.wireOrig? (.proj σ_in r) = some (r, ty_s) ∧
          srWit.shrPoolOf (.proj σ_in r) = srWit.shrPoolOf (.loanInner (env_exec.innerOrigin ℓ) r) ∧
          srWit.wireOuterLoanOf (.proj σ_in r) = srWit.wireOuterLoanOf (.loanInner (env_exec.innerOrigin ℓ) r) ∧
          (∀ ρ' o' k p', srWit.subTicketOf (.loanInner (env_exec.innerOrigin ℓ) r) ρ' o' k p' ⊢@{IProp GF}
            srWit.subTicketOf (.proj σ_in r) ρ' o' k p') ∧
          (∀ j_base j p_s, srWit.ticketOf (.loanInner (env_exec.innerOrigin ℓ) r) (j_base + j) p_s ⊢@{IProp GF}
            srWit.ticketOf (.proj σ_in r) j p_s) ∧
          srWit.placePin (.proj σ_in r) = [] ∧
          srWit.placePin (.loanInner (env_exec.innerOrigin ℓ) r) = []) ∧
        ((∃ ℓ_in ty' j, SpNestedBorrowMutLeafAt ℓ_in r j ty' v_inner ty_in ∧
            (srWit.placePin (.loanInner (env_exec.innerOrigin ℓ) r))[j]? = none) →
          (∀ P ∈ Ω.abs, outerId ∈ P.parents → r ∈ P.regions → P.id ∈ wit.ectx.spWireActiveAids) ∧
          ∃ γ_w : GName,
            (wit.ectx.spWireCellInv (env_exec.innerOrigin ℓ) r ⊢@{IProp GF} frameMapAuth (GF := GF) γ_w ∅) ∧
            (∀ j p_in, srWit.ticketOf (.loanInner (env_exec.innerOrigin ℓ) r) j p_in ⊢@{IProp GF} spWireAgreed (GF := GF) γ_w j p_in)) ∧
        (∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' v_inner ty_in →
          (∀ x_sl N, ovsStripPatternsCore ty' = .slice x_sl → wit.U (wit.L ℓ_in) = some N →
            srWit.placePin (.loanInner (env_exec.innerOrigin ℓ) r) = [] ∨
            ∀ j p₀, SpNestedBorrowMutLeafAt ℓ_in r j ty' v_inner ty_in →
              (wit.placePin (.loanInner (env_exec.innerOrigin ℓ) r))[j]? = some p₀ → False) ∧
          (!ty'.hasBorrows = true → SpLeafLoanTyOk sc γt wit.L wit.U wit.loanTy? ℓ_in ty') ∧
          (ty'.hasBorrows = true → ossIsSliceOrArray ty' = false →
            srWit.loanResKind ℓ_in = .full ty' ∧
            srWit.shrPoolOf (.loan ℓ_in) = srWit.shrPoolOf (.loanInner (env_exec.innerOrigin ℓ) r) ∧
            (∀ ρ' j p',
              srWit.subTicketOf (.loanInner (env_exec.innerOrigin ℓ) r) ρ'
                (srWit.wireOuterLoanOf (.loanInner (env_exec.innerOrigin ℓ) r)) j p' ⊢@{IProp GF}
                srWit.loanTicketOf ℓ_in ρ' (wit.L ℓ_in) j p')))) ∧
      (∀ ℓ₁ ty₁ ℓ₂ ty₂, SpNestedBorrowMutAt ℓ₁ ty₁ v_inner ty_in → ty₁.hasBorrows = true →
        SpNestedBorrowMutAt ℓ₂ ty₂ v_inner ty_in → ty₂.hasBorrows = true →
        ℓ₁ ≠ ℓ₂ → env_exec.innerOrigin ℓ₁ ≠ env_exec.innerOrigin ℓ₂) ∧
      (∀ P ∈ Ω.abs, P.canEnd = true → outerId ∈ P.parents →
        ∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' v_inner ty_in → ty'.hasBorrows = true →
        (∀ ℓ₁ v₁ ty₁, .borrowMut ℓ₁ v₁ ∈ P.entries → v₁.absBorrowMutPointeeTy? = some ty₁ →
          ty₁.hasBorrows = true → ℓ₁ ≠ ℓ_in → env_exec.innerOrigin ℓ₁ ≠ env_exec.innerOrigin ℓ_in) ∧
        (∀ r τ, r ≠ .erased → ty'.containsRegion r = true → ty'.giveBackSlotTy? [r] = some τ →
          (∃ C₀ ∈ Ω.abs, P.id ∈ C₀.parents ∧ r ∈ C₀.regions) →
          ∃ C_t ∈ Ω.abs, P.id ∈ C_t.parents ∧ r ∈ C_t.regions ∧
            (env_exec.innerOrigin ℓ_in, r, τ) ∈ wit.ectx.innerIn C_t.id ∧
            (∀ τ₀, (env_exec.innerOrigin ℓ_in, r, τ₀) ∈ wit.ectx.innerIn C_t.id → τ₀ = τ))))

/-- Empty-state satisfaction of `CharonSlotResWitCoherent` at `charonDefaultSlotRes_wit`
    (`OwnState.lean:init_empty`, zero unproved assumptions). -/
theorem CharonSlotResWitCoherent_empty
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt SymState.empty env_exec)
    (hpin : wit.placePin = fun _ => [])
    (han : ∀ u, wit.anonApp? u = none)
    (hcomp : wit.complSyms = [])
    (hsr : wit.slotRes = charonDefaultSlotRes sc.env sc.ctx sc.bridge OpaqueBorrowAdtSpec.empty wit.L γt
      (fun _ => []) (fun _ => none) (fun _ => none) (fun _ _ => [])
      (fun _ _ _ _ _ => iprop(emp)) (fun _ _ _ => iprop(emp)) (fun _ _ _ _ _ => iprop(emp))
      (fun _ _ _ _ => iprop(emp))) :
    CharonSlotResWitCoherent sc γt SymState.empty env_exec wit
      (hsr ▸ charonDefaultSlotRes_wit sc.env sc.ctx sc.bridge wit.L γt) where
  placePin_eq := by subst hsr; simp [charonDefaultSlotRes_wit, hpin]; rfl
  anonApp_wf u t_u hu := by rw [han u] at hu; cases hu
  symB_ok σ h := by
    rcases h with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨A, hA, _⟩
    · simp [SymState.getLocal?, SymState.empty] at hx
    · simp [SymState.getAnon?, SymState.empty] at hu
    · cases hA
  symB_slice_orig σ el e h := by
    rcases h with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨A, hA, _⟩
    · simp [SymState.getLocal?, SymState.empty] at hx
    · simp [SymState.getAnon?, SymState.empty] at hu
    · cases hA
  complSyms_ok σ h := by rw [hcomp] at h; cases h
  shrSnap_det ℓ' _ _ _ _ _ t hf ht _ _ _ := by
    exfalso; unfold findLoanShr? at hf
    simp [SymState.empty, cntExtTreeMap_empty_toList] at hf
    cases hst : (SymState.empty.getStaticLoan? ℓ') with
    | some _ => simp [hst] at hf; rw [← hf] at ht; cases ht
    | none => simp [hst] at hf
  shrSnap_disjStat ℓ' t _ hf ht _ := by
    exfalso; unfold findLoanShr? at hf
    simp [SymState.empty, cntExtTreeMap_empty_toList] at hf
    cases hst : (SymState.empty.getStaticLoan? ℓ') with
    | some _ => simp [hst] at hf; rw [← hf] at ht; cases ht
    | none => simp [hst] at hf
  innerOut_noAlias _ hA := by cases hA
  symHoleBorrowMut_origin_inj h₁ _ _ _ _ _ hr := by
    exfalso; cases h₁ <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
  innerOut_childFresh _ _ _ _ _ _ hfa := by simp [SymState.findAbs?, SymState.empty] at hfa
  splitPending_redex_coh _ _ _ _ _ _ hloan := by
    exfalso; simp [SymLoanTarget.read?, SymState.findAbs?, SymState.empty] at hloan

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Extract all `.symB` IDs in traversal order matching `symValErasedComplBagWith true`. -/
def spComplSyms : SymVal → List SymId
  | .symB σ _ => [σ]
  | .box inner | .borrowMut _ inner => spComplSyms inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    (fs.attach.map fun ⟨f, _⟩ => spComplSyms f).flatten
  | _ => []

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem spComplSyms_tuple_cons (v : SymVal) (vs : List SymVal) :
    spComplSyms (.tuple (v :: vs)) = spComplSyms v ++ spComplSyms (.tuple vs) := by
  simp [spComplSyms]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem spComplSyms_array_cons (et : SymTy) (v : SymVal) (vs : List SymVal) :
    spComplSyms (.array et (v :: vs)) = spComplSyms v ++ spComplSyms (.array et vs) := by
  simp [spComplSyms]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem spComplSyms_slice_cons (et : SymTy) (v : SymVal) (vs : List SymVal) :
    spComplSyms (.slice et (v :: vs)) = spComplSyms v ++ spComplSyms (.slice et vs) := by
  simp [spComplSyms]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem spComplSyms_mem_containsSymB {σ : SymId} :
    ∀ {v : SymVal}, σ ∈ spComplSyms v → v.containsSymB σ = true := by
  intro v hm; induction v using SymVal.ind with
  | symB _ _ => simp only [spComplSyms, List.mem_singleton] at hm; subst hm; simp [SymVal.containsSymB]
  | box _ ih | borrowMut _ _ ih => simp only [spComplSyms] at hm; simpa [SymVal.containsSymB] using ih hm
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [spComplSyms, List.mem_flatten, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hm
    rcases hm with ⟨_, ⟨f, hf, rfl⟩, hmf⟩
    simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨f, hf, ih f hf hmf⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _
  | sym _ _ | ignored _ => simp [spComplSyms] at hm

/-- Convert `symValErasedComplBag krate L S γt Γ_symB v` into `ComplSymsTokBag ... (spComplSyms v)`. -/
theorem sp_symValErasedComplBag_to_ComplSymsTokBag
    (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Γ_symB : SymBValEnv) :
    ∀ v : SymVal,
      symValErasedComplBag krate L S γt Γ_symB v ⊢@{IProp GF}
        ComplSymsTokBag krate L Γ_symB S γt (spComplSyms v) := by
  intro v; induction v using SymVal.ind with
  | symB σ _ =>
    rw [symValErasedComplBag, symValErasedComplBagWith.eq_def, spComplSyms,
      ComplSymsTokBag_cons, ComplSymsTokBag_nil]
    cases hget : Γ_symB.get? σ with
    | none => dsimp only; iintro %hf; exact False.elim hf
    | some e =>
      dsimp only; unfold ComplSymTokEntry; rw [hget]; dsimp only
      iintro H; isplitl [H]; · iexact H; · itrivial
  | box inner ih =>
    rw [symValErasedComplBag, symValErasedComplBagWith.eq_def, spComplSyms]; exact ih
  | borrowMut _ inner ih =>
    rw [symValErasedComplBag, symValErasedComplBagWith.eq_def, spComplSyms]; exact ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hlist : ∀ gs : List SymVal,
        (∀ g ∈ gs, symValErasedComplBag krate L S γt Γ_symB g ⊢@{IProp GF}
          ComplSymsTokBag krate L Γ_symB S γt (spComplSyms g)) →
        symValErasedComplBagList krate L S γt Γ_symB gs ⊢@{IProp GF}
          ComplSymsTokBag krate L Γ_symB S γt (gs.attach.map fun ⟨f, _⟩ => spComplSyms f).flatten := by
      intro gs hrec; induction gs with
      | nil =>
        rw [symValErasedComplBagList, symValErasedComplBagListWith.eq_def]; simp [ComplSymsTokBag_nil]
      | cons g gs' ihg =>
        rw [symValErasedComplBagList, symValErasedComplBagListWith.eq_def]; simp only [List.attach_cons,
          List.map_cons, List.map_map, Function.comp_def, List.flatten_cons]
        iintro ⟨Hg, Hgs⟩
        iapply (ComplSymsTokBag_append krate L Γ_symB S γt _ _).2
        isplitl [Hg]; · { iapply (hrec g (.head _)); iexact Hg }
        · iapply (ihg fun z hz => hrec z (.tail _ hz)); iexact Hgs
    rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; dsimp only
    exact hlist fs ih
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _
  | sym _ _ | ignored _ =>
    rw [symValErasedComplBag, symValErasedComplBagWith.eq_def, spComplSyms, ComplSymsTokBag_nil]; exact .rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sp_complSymsShrFracSum_app (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (cs₁ cs₂ : List SymId) :
    complSymsShrFracSum krate Γ_symB L ℓ_phys (cs₁ ++ cs₂) =
      complSymsShrFracSum krate Γ_symB L ℓ_phys cs₁ + complSymsShrFracSum krate Γ_symB L ℓ_phys cs₂ := by
  simp [complSymsShrFracSum, List.map_append, List.sum_append]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sp_allRegions_stripPatternsCore : ∀ τ : SymTy, (ovsStripPatternsCore τ).allRegions = τ.allRegions
  | .pattern base _ => by simpa [ovsStripPatternsCore, SymTy.allRegions] using sp_allRegions_stripPatternsCore base
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _
  | .box _ | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _
  | .typeVar _ | .traitType _ _ | .never => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sp_ovsStripPatterns_eq_core : ∀ τ : SymTy, ovsStripPatterns τ = ovsStripPatternsCore τ
  | .pattern base _ => by rw [ovsStripPatterns, ovsStripPatternsCore]; exact sp_ovsStripPatterns_eq_core base
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _
  | .box _ | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _
  | .typeVar _ | .traitType _ _ | .never => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sp_valShrFracSum_zero_of_isPlain (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (v : SymVal) (F : BorShrFracMap), v.isPlain = true → valShrFracSum ownsSnap L F ℓ_phys v = 0
  | .bool _, _ , _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _ | .boxDerefPtr _ _, _, _ | .sym _ _, _, _ => by
    rw [valShrFracSum.eq_def]
  | .box _, F, hp => by rw [valShrFracSum.eq_def]; exact sp_valShrFracSum_zero_of_isPlain ownsSnap L ℓ_phys _ F.atInner (by simpa [SymVal.isPlain] using hp)
  | .tuple fs, F, hp | .variant _ _ _ fs, F, hp | .array _ fs, F, hp | .slice _ fs, F, hp => by
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    have hl : ∀ (k : Nat) (gs : List SymVal), (∀ g ∈ gs, g.isPlain = true) →
        valShrFracSumList ownsSnap L F ℓ_phys k gs = 0 := by
      intro k gs hg; induction gs generalizing k with
      | nil => rw [valShrFracSumList.eq_def]
      | cons g gs ih => rw [valShrFracSumList.eq_def]; simp [sp_valShrFracSum_zero_of_isPlain ownsSnap L ℓ_phys g (F.atIdx k) (hg g (.head _)), ih (k + 1) (fun z hz => hg z (.tail _ hz))]
    rw [valShrFracSum.eq_def]; exact hl 0 fs (fun f hf => hp ⟨f, hf⟩)
  | .symB _ _, _, hp | .bot _, _, hp | .loanMut _ _, _, hp | .borrowMut _ _, _, hp
  | .loanShr _ _, _, hp | .borrowShr _ _, _, hp | .borrowRes _ _, _, hp | .borrowFake _, _, hp
  | .ignored _, _, hp => by simp [SymVal.isPlain] at hp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sp_valShrFracSum_eq_typed_pure
    (krate : Crate) (hadt : AdtFieldRegionsClosed krate)
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (hEr : R.contains .erased = true) (ℓ_phys : LLBC.Loan) :
    ∀ (v : SymVal) (τ : SymTy) (F : BorShrFracMap),
      v.hasLoans = false → v.mutBorrowPayloadsPlain = true → v.hasResBorrow = false →
      SpValShapeAligned krate v τ → (∀ ρ ∈ τ.allRegions, R.contains ρ = true) →
      valShrFracSum ownsSnap L F ℓ_phys v = typedValShrFracSum krate L R F ℓ_phys v τ := by
  have hlist : ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (F₀ : BorShrFracMap),
      (∀ f ∈ fs, ∀ t F', f.hasLoans = false → f.mutBorrowPayloadsPlain = true → f.hasResBorrow = false →
        SpValShapeAligned krate f t → (∀ ρ ∈ t.allRegions, R.contains ρ = true) →
        valShrFracSum ownsSnap L F' ℓ_phys f = typedValShrFracSum krate L R F' ℓ_phys f t) →
      (∀ f ∈ fs, f.hasLoans = false) → (∀ f ∈ fs, f.mutBorrowPayloadsPlain = true) →
      (∀ f ∈ fs, f.hasResBorrow = false) → SpValShapeAlignedList krate fs τs →
      (∀ t ∈ τs, ∀ ρ ∈ t.allRegions, R.contains ρ = true) →
      valShrFracSumList ownsSnap L F₀ ℓ_phys k fs = typedValShrFracSumList krate L R F₀ ℓ_phys k fs τs := by
    intro k fs; induction fs generalizing k with
    | nil => intro τs F₀ _ _ _ _ hs _; cases τs; rw [valShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; cases hs
    | cons f fs ih =>
      intro τs F₀ hih hnl hpl hnr hs hcov; cases τs with
      | nil => cases hs
      | cons t ts =>
        rw [SpValShapeAlignedList.eq_def] at hs
        rw [valShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; dsimp only
        rw [hih f (.head _) t (F₀.atIdx k) (hnl f (.head _)) (hpl f (.head _)) (hnr f (.head _)) hs.1 (hcov t (.head _)),
          ih (k + 1) ts F₀ (fun g hg => hih g (.tail _ hg)) (fun g hg => hnl g (.tail _ hg))
            (fun g hg => hpl g (.tail _ hg)) (fun g hg => hnr g (.tail _ hg)) hs.2 (fun s hs' => hcov s (.tail _ hs'))]
  intro v τ F hnl hpl hnr hsh hcov
  induction v using SymVal.ind generalizing τ F with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | sym _ _ | symB _ _ | ignored _ | borrowFake _ =>
    rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]
  | loanMut _ _ | loanShr _ _ => simp [SymVal.hasLoans] at hnl
  | borrowRes _ _ => simp [SymVal.hasResBorrow] at hnr
  | borrowMut _ inner =>
    rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
    exact sp_valShrFracSum_zero_of_isPlain ownsSnap L ℓ_phys inner F.atInner (by simpa [SymVal.mutBorrowPayloadsPlain] using hpl)
  | borrowShr ℓ _ =>
    rw [SpValShapeAligned.eq_def] at hsh; rcases hsh with ⟨ρ, innerTy, hst⟩
    have hst' : ovsStripPatterns τ = .ref ρ innerTy .Shared := (sp_ovsStripPatterns_eq_core τ).trans hst
    have hR : R.contains ρ = true := hcov ρ (by rw [← sp_allRegions_stripPatternsCore τ, hst]; simp [SymTy.allRegions])
    rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only; rw [hst']; dsimp only; rw [hR]
  | box inner ih =>
    rw [SpValShapeAligned.eq_def] at hsh; rcases hsh with ⟨innerTy, hst, hsh_i⟩
    have hst' : ovsStripPatterns τ = .box innerTy := (sp_ovsStripPatterns_eq_core τ).trans hst
    rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only; rw [hst']; dsimp only
    exact ih innerTy F.atInner (by simpa [SymVal.hasLoans] using hnl)
      (by simpa [SymVal.mutBorrowPayloadsPlain] using hpl)
      (by simpa [SymVal.hasResBorrow] using hnr) hsh_i
      fun ρ hρ => hcov ρ (by rw [← sp_allRegions_stripPatternsCore τ, hst]; simpa [SymTy.allRegions] using hρ)
  | tuple fs ih =>
    have hnl' : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
      simp only [SymVal.hasLoans, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hnl
      exact Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf, ht⟩
    have hpl' : ∀ f ∈ fs, f.mutBorrowPayloadsPlain = true := fun f hf => by
      simp only [SymVal.mutBorrowPayloadsPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
      exact hpl ⟨f, hf⟩
    have hnr' : ∀ f ∈ fs, f.hasResBorrow = false := fun f hf => by
      simp only [SymVal.hasResBorrow, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hnr
      exact Bool.eq_false_iff.mpr fun ht => hnr ⟨f, hf, ht⟩
    rw [SpValShapeAligned.eq_def] at hsh
    rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def, sp_ovsStripPatterns_eq_core]
    cases hst : ovsStripPatternsCore τ with
    | tuple τs =>
      simp only [hst] at hsh
      exact hlist 0 fs τs F ih hnl' hpl' hnr' hsh.2 fun t ht ρ hρ =>
        hcov ρ (by rw [← sp_allRegions_stripPatternsCore τ, hst, SymTy.allRegions, List.mem_flatMap]; exact ⟨⟨t, ht⟩, List.mem_attach _ _, hρ⟩)
    | adt id rs ts cs trs =>
      simp only [hst] at hsh ⊢
      rcases hsh with ⟨fTys, hsf, _, hsh_l⟩; rw [hsf]
      exact hlist 0 fs fTys F ih hnl' hpl' hnr' hsh_l fun ft hft ρ hρ =>
        (hadt.1 id rs ts cs trs fTys hsf ft hft ρ hρ).elim (· ▸ hEr)
          fun hm => hcov ρ (by rw [← sp_allRegions_stripPatternsCore τ, hst]; exact hm)
    | _ => simp only [hst] at hsh; cases hsh
  | variant tyId vid disc fs ih =>
    have hnl' : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
      simp only [SymVal.hasLoans, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hnl
      exact Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf, ht⟩
    have hpl' : ∀ f ∈ fs, f.mutBorrowPayloadsPlain = true := fun f hf => by
      simp only [SymVal.mutBorrowPayloadsPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
      exact hpl ⟨f, hf⟩
    have hnr' : ∀ f ∈ fs, f.hasResBorrow = false := fun f hf => by
      simp only [SymVal.hasResBorrow, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hnr
      exact Bool.eq_false_iff.mpr fun ht => hnr ⟨f, hf, ht⟩
    rw [SpValShapeAligned.eq_def] at hsh
    rcases hsh with ⟨rs, ts, cs, trs, vTys, hst, hen, _, hsh_l⟩
    rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def, sp_ovsStripPatterns_eq_core, hst]
    simp only [beq_self_eq_true, ↓reduceIte, hen]
    exact hlist 0 fs vTys F ih hnl' hpl' hnr' hsh_l fun vt hvt ρ hρ =>
      (hadt.2 tyId vid disc rs ts cs trs vTys hen vt hvt ρ hρ).elim (· ▸ hEr)
        fun hm => hcov ρ (by rw [← sp_allRegions_stripPatternsCore τ, hst]; exact hm)
  | array _ es ih =>
    have hnl' : ∀ f ∈ es, f.hasLoans = false := fun f hf => by
      simp only [SymVal.hasLoans, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hnl
      exact Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf, ht⟩
    have hpl' : ∀ f ∈ es, f.mutBorrowPayloadsPlain = true := fun f hf => by
      simp only [SymVal.mutBorrowPayloadsPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
      exact hpl ⟨f, hf⟩
    have hnr' : ∀ f ∈ es, f.hasResBorrow = false := fun f hf => by
      simp only [SymVal.hasResBorrow, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hnr
      exact Bool.eq_false_iff.mpr fun ht => hnr ⟨f, hf, ht⟩
    rw [SpValShapeAligned.eq_def] at hsh; rcases hsh with ⟨elemTy, len, hst, hsh_l⟩
    rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def, sp_ovsStripPatterns_eq_core, hst]
    exact hlist 0 es (List.replicate es.length elemTy) F ih hnl' hpl' hnr' hsh_l fun t ht ρ hρ => by
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht
      exact hcov ρ (by rw [← sp_allRegions_stripPatternsCore τ, hst]; simpa [SymTy.allRegions] using hρ)
  | slice _ es ih =>
    have hnl' : ∀ f ∈ es, f.hasLoans = false := fun f hf => by
      simp only [SymVal.hasLoans, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hnl
      exact Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf, ht⟩
    have hpl' : ∀ f ∈ es, f.mutBorrowPayloadsPlain = true := fun f hf => by
      simp only [SymVal.mutBorrowPayloadsPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
      exact hpl ⟨f, hf⟩
    have hnr' : ∀ f ∈ es, f.hasResBorrow = false := fun f hf => by
      simp only [SymVal.hasResBorrow, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hnr
      exact Bool.eq_false_iff.mpr fun ht => hnr ⟨f, hf, ht⟩
    rw [SpValShapeAligned.eq_def] at hsh
    rcases hsh with ⟨elemTy, hst, hsh_l⟩ | ⟨elemTy, len, hst, hsh_l⟩ <;>
    · rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def, sp_ovsStripPatterns_eq_core, hst]
      exact hlist 0 es (List.replicate es.length elemTy) F ih hnl' hpl' hnr' hsh_l fun t ht ρ hρ => by
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht
        exact hcov ρ (by rw [← sp_allRegions_stripPatternsCore τ, hst]; simpa [SymTy.allRegions] using hρ)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sp_inner_shrFracSum_eq_symBInnerFracSum_pure
    (krate : Crate) (hadt : AdtFieldRegionsClosed krate)
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (hEr : R.contains .erased = true) (ℓ_phys : LLBC.Loan) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      SpInnerShapeAligned krate snap v_sym τ →
      (∀ ρ ∈ τ.allRegions, R.contains ρ = true) →
      snap.shrFracSum ownsSnap L ℓ_phys = symBInnerFracSumCore krate L R ℓ_phys snap v_sym τ := by
  have hlist : ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
      (∀ s ∈ ss, ∀ f t, SpInnerShapeAligned krate s f t → (∀ ρ ∈ t.allRegions, R.contains ρ = true) →
        s.shrFracSum ownsSnap L ℓ_phys = symBInnerFracSumCore krate L R ℓ_phys s f t) →
      SpInnerShapeAlignedList krate ss fs τs →
      (∀ t ∈ τs, ∀ ρ ∈ t.allRegions, R.contains ρ = true) →
      SymBInnerSnap.shrFracSumList ownsSnap L ℓ_phys ss = symBInnerFracSumListCore krate L R ℓ_phys ss fs τs := by
    intro ss; induction ss with
    | nil =>
      intro fs τs _ hsh _
      cases fs with | cons _ _ => cases hsh | nil => cases τs with
      | cons _ _ => cases hsh
      | nil => rw [SymBInnerSnap.shrFracSumList.eq_def, symBInnerFracSumListCore.eq_def]
    | cons s ss ih =>
      intro fs τs hrec hsh hcov; cases fs with | nil => cases hsh | cons f fs => cases τs with
      | nil => cases hsh
      | cons t ts =>
        rw [SpInnerShapeAlignedList.eq_def] at hsh
        rw [SymBInnerSnap.shrFracSumList.eq_def, symBInnerFracSumListCore.eq_def]
        rw [hrec s (.head _) f t hsh.1 (hcov t (.head _)),
          ih fs ts (fun z hz => hrec z (.tail _ hz)) hsh.2 (fun u hu => hcov u (.tail _ hu))]
  intro snap; induction snap using SymBInnerSnap.ind with
  | none =>
    intro v_sym τ _ _; rw [SymBInnerSnap.shrFracSum.eq_def, symBInnerFracSumCore.eq_def]
  | shr v_in F_in sub _ _ _ ih =>
    intro v_sym τ hsh hcov
    rw [SpInnerShapeAligned.eq_def] at hsh
    rcases hsh with ⟨ρ, innerTy, hst, hnl, hpl, hnr, hsh_v, hsh_s⟩
    have hcov_in : ∀ ρ' ∈ innerTy.allRegions, R.contains ρ' = true := fun ρ' hρ' =>
      hcov ρ' (by rw [← sp_allRegions_stripPatternsCore τ, hst]; simpa [SymTy.allRegions] using hρ')
    rw [SymBInnerSnap.shrFracSum.eq_def, symBInnerFracSumCore.eq_def, sp_ovsStripPatterns_eq_core, hst]
    dsimp only
    rw [sp_valShrFracSum_eq_typed_pure krate hadt ownsSnap L R hEr ℓ_phys v_in innerTy F_in hnl hpl hnr hsh_v hcov_in,
      ih v_in innerTy hsh_s hcov_in]
  | fields ss ih =>
    intro v_sym τ hsh hcov
    rw [SpInnerShapeAligned.eq_def] at hsh
    rw [SymBInnerSnap.shrFracSum.eq_def, symBInnerFracSumCore.eq_def, sp_ovsStripPatterns_eq_core]
    cases v_sym <;> cases hst : ovsStripPatternsCore τ <;> try (simp only [hst] at hsh; exact False.elim hsh)
    · simp only [hst] at hsh; rcases hsh with ⟨s, rfl, hsh_s⟩
      rw [SymBInnerSnap.shrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def, Rat.add_zero]
      exact ih s (.head _) _ _ hsh_s fun ρ hρ => hcov ρ (by rw [← sp_allRegions_stripPatternsCore τ, hst]; simpa [SymTy.allRegions] using hρ)
    · rename_i rk; cases rk with
      | Shared => simp only [hst] at hsh; exact False.elim hsh
      | Mut =>
        simp only [hst] at hsh; rcases hsh with ⟨s, rfl, hsh_s⟩
        rw [SymBInnerSnap.shrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def, Rat.add_zero]
        exact ih s (.head _) _ _ hsh_s fun ρ hρ => hcov ρ (by rw [← sp_allRegions_stripPatternsCore τ, hst]; simpa [SymTy.allRegions] using hρ)
    · simp only [hst] at hsh ⊢
      rcases hsh with ⟨hl1, hl2, hsh_l⟩
      simp only [hl1, hl2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      exact hlist ss _ _ ih hsh_l fun t ht ρ hρ =>
        hcov ρ (by rw [← sp_allRegions_stripPatternsCore τ, hst, SymTy.allRegions, List.mem_flatMap]; exact ⟨⟨t, ht⟩, List.mem_attach _ _, hρ⟩)
    · rename_i fs id rs ts cs trs
      simp only [hst] at hsh ⊢
      rcases hsh with ⟨fTys, hsf, hl1, hl2, hsh_l⟩; rw [hsf]
      simp only [hl1, hl2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      exact hlist ss fs fTys ih hsh_l fun ft hft ρ hρ =>
        (hadt.1 id rs ts cs trs fTys hsf ft hft ρ hρ).elim (· ▸ hEr)
          fun hm => hcov ρ (by rw [← sp_allRegions_stripPatternsCore τ, hst]; exact hm)
    · rename_i tyId vid disc fs tyId' rs ts cs trs
      simp only [hst] at hsh ⊢
      rcases hsh with ⟨rfl, vTys, hen, hl1, hl2, hsh_l⟩
      simp only [beq_self_eq_true, ↓reduceIte, hen, hl1, hl2, Bool.and_self]
      exact hlist ss fs vTys ih hsh_l fun vt hvt ρ hρ =>
        (hadt.2 tyId vid disc rs ts cs trs vTys hen vt hvt ρ hρ).elim (· ▸ hEr)
          fun hm => hcov ρ (by rw [← sp_allRegions_stripPatternsCore τ, hst]; exact hm)
    · rename_i _ es _ _
      simp only [hst] at hsh ⊢
      rcases hsh with ⟨hl, hsh_l⟩
      simp only [hl, beq_self_eq_true, ↓reduceIte]
      exact hlist ss es (List.replicate es.length _) ih hsh_l fun t ht ρ hρ => by
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht
        exact hcov ρ (by rw [← sp_allRegions_stripPatternsCore τ, hst]; simpa [SymTy.allRegions] using hρ)
    · rename_i _ es _
      simp only [hst] at hsh ⊢
      rcases hsh with ⟨hl, hsh_l⟩
      simp only [hl, beq_self_eq_true, ↓reduceIte]
      exact hlist ss es (List.replicate es.length _) ih hsh_l fun t ht ρ hρ => by
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht
        exact hcov ρ (by rw [← sp_allRegions_stripPatternsCore τ, hst]; simpa [SymTy.allRegions] using hρ)
    · rename_i _ es _ _
      simp only [hst] at hsh ⊢
      rcases hsh with ⟨hl, hsh_l⟩
      simp only [hl, beq_self_eq_true, ↓reduceIte]
      exact hlist ss es (List.replicate es.length _) ih hsh_l fun t ht ρ hρ => by
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht
        exact hcov ρ (by rw [← sp_allRegions_stripPatternsCore τ, hst]; simpa [SymTy.allRegions] using hρ)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sp_disjoint_symB_regions_split
    (krate : Crate) (hadt : AdtFieldRegionsClosed krate)
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (e : SymBValEntry) (hok_b : e.valSym.mutBorrowPayloadsPlain = true ∧ e.valSym.hasResBorrow = false ∧
      SpValShapeAligned krate e.valSym e.origTy ∧ SpInnerShapeAligned krate e.inner e.valSym e.origTy)
    (Rs : List (List RegionVar))
    (hdisj : Rs.Pairwise List.Disjoint)
    (hnoEr : ∀ R ∈ Rs, .erased ∉ R)
    (hcov : ∀ ρ ∈ e.origTy.allRegions, ρ = .erased ∨ ∃ R ∈ Rs, ρ ∈ R) :
    valShrFracSum ownsSnap L e.fracMap ℓ_phys e.valSym + e.inner.shrFracSum ownsSnap L ℓ_phys =
      (typedValShrFracSum krate L [.erased] e.fracMap ℓ_phys e.valSym e.origTy +
        symBInnerFracSum krate L [.erased] ℓ_phys e) +
      (Rs.map fun R => typedValShrFracSum krate L R e.fracMap ℓ_phys e.valSym e.origTy +
        symBInnerFracSum krate L R ℓ_phys e).sum := by
  let R_all := [RegionVar.erased] :: Rs
  have hp_all : R_all.Pairwise List.Disjoint := by
    rw [List.pairwise_cons]
    refine ⟨fun R hR x hx1 hx2 => (hnoEr R hR) ((List.mem_singleton.mp hx1) ▸ hx2), hdisj⟩
  have hcov_all : ∀ ρ ∈ e.origTy.allRegions, R_all.flatten.contains ρ = true := fun ρ hρ => by
    rw [List.contains_iff_mem, List.mem_flatten]
    rcases hcov ρ hρ with rfl | ⟨R, hR, hm⟩
    · exact ⟨[RegionVar.erased], .head _, .head _⟩
    · exact ⟨R, .tail _ hR, hm⟩
  have hEr_all : R_all.flatten.contains .erased = true := by simp [R_all]
  rw [sp_valShrFracSum_eq_typed_pure krate hadt ownsSnap L R_all.flatten hEr_all ℓ_phys
      e.valSym e.origTy e.fracMap e.noLoans hok_b.1 hok_b.2.1 hok_b.2.2.1 hcov_all,
    sp_inner_shrFracSum_eq_symBInnerFracSum_pure krate hadt ownsSnap L R_all.flatten hEr_all ℓ_phys
      e.inner e.valSym e.origTy hok_b.2.2.2 hcov_all]
  change typedValShrFracSum krate L R_all.flatten e.fracMap ℓ_phys e.valSym e.origTy +
      symBInnerFracSum krate L R_all.flatten ℓ_phys e = _
  rw [typedValShrFracSum_split_pairwise krate L e.fracMap ℓ_phys e.valSym e.origTy R_all hp_all,
    symBInnerFracSum_split_pairwise krate L ℓ_phys e R_all hp_all]
  dsimp only [R_all]; simp only [List.map_cons, List.sum_cons]
  have hsum_add : ∀ (xs : List (List RegionVar)) (f g : List RegionVar → Rat),
      (xs.map fun R => f R + g R).sum = (xs.map f).sum + (xs.map g).sum := by
    intro xs f g; induction xs with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; grind
  rw [hsum_add Rs (fun R => typedValShrFracSum krate L R e.fracMap ℓ_phys e.valSym e.origTy)
      (fun R => symBInnerFracSum krate L R ℓ_phys e)]
  grind

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Unified `.symB` + `.projBorrows` fraction conservation across `splitPendingByTy{,Dag}`
    (`isDag = false` and `isDag = true`, arbitrary `ownsSnap` and `L`). -/
theorem sp_splitPending_symB_frac_eq
    (krate : Crate) (hadt : AdtFieldRegionsClosed krate)
    (Γ_symB : SymBValEnv) (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (isDag : Bool) (ts : List SplitPendingTarget)
    (htargets_disj : ts.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hR_ne : ∀ t ∈ ts, .erased ∉ t.R_reg)
    (ℓ_phys : LLBC.Loan) :
    ∀ (v : SymVal) (ty : SymTy) (outerEs : List AbsProjEntry),
      v.canSplitPendingMut = true →
      (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v ty
        else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v ty) = true →
      SymBOrigTyOk krate Γ_symB v ty →
      (∀ σ τ_s, symValContainsSymBTy σ τ_s v → SymBEntryMutPlainOk krate Γ_symB σ) →
      valToAbsEntries?
        (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v ty).1
          else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) v ty).1) = some outerEs →
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v =
        complSymsShrFracSum krate Γ_symB L ℓ_phys (spComplSyms v) +
        absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys outerEs +
        (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
          (if isDag then (splitPendingByTyDag t.R_reg v ty).2
            else (splitPendingByTy t.R_reg v ty).2)).sum := by
  have hzero_list_sum : ∀ {α : Type _} (xs : List α) (f : α → Rat), (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0 := by
    intro α xs f hf; induction xs with | nil => rfl | cons _ _ ih => simp [hf _ (.head _), ih fun z hz => hf z (.tail _ hz)]
  have hsum_add : ∀ {α : Type _} (xs : List α) (f g : α → Rat),
      (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
    intro α xs f g; induction xs with | nil => simp | cons _ _ ih => simp [ih]; grind
  intro v ty outerEs hcan hok hOrig hPlain hve
  induction v using SymVal.ind generalizing ty outerEs with
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ => simp [SymVal.canSplitPendingMut] at hcan
  | variant _ _ _ _ | boxDerefPtr _ _ | borrowFake _ =>
    cases ty <;> cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | bool b =>
    have hve' : valToAbsEntries? (.bool b) = some outerEs := by
      cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag] using hve
    have hout0 : outerEs = [] := by rw [valToAbsEntries?] at hve'; exact hve'.symm
    subst hout0
    have hp0 : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
        (if isDag then (splitPendingByTyDag t.R_reg (.bool b) ty).2 else (splitPendingByTy t.R_reg (.bool b) ty).2)).sum = 0 :=
      hzero_list_sum ts _ fun t _ => by cases isDag <;> cases ty <;> simp [splitPendingByTy, splitPendingByTyDag, absProjBorrowsShrFracSum]
    rw [valSymBShrFracSum.eq_def, spComplSyms, complSymsShrFracSum]; simp [absProjBorrowsShrFracSum, hp0]
  | int ik x =>
    have hve' : valToAbsEntries? (.int ik x) = some outerEs := by
      cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag] using hve
    have hout0 : outerEs = [] := by rw [valToAbsEntries?] at hve'; exact hve'.symm
    subst hout0
    have hp0 : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
        (if isDag then (splitPendingByTyDag t.R_reg (.int ik x) ty).2 else (splitPendingByTy t.R_reg (.int ik x) ty).2)).sum = 0 :=
      hzero_list_sum ts _ fun t _ => by cases isDag <;> cases ty <;> simp [splitPendingByTy, splitPendingByTyDag, absProjBorrowsShrFracSum]
    rw [valSymBShrFracSum.eq_def, spComplSyms, complSymsShrFracSum]; simp [absProjBorrowsShrFracSum, hp0]
  | char c =>
    have hve' : valToAbsEntries? (.char c) = some outerEs := by
      cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag] using hve
    have hout0 : outerEs = [] := by rw [valToAbsEntries?] at hve'; exact hve'.symm
    subst hout0
    have hp0 : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
        (if isDag then (splitPendingByTyDag t.R_reg (.char c) ty).2 else (splitPendingByTy t.R_reg (.char c) ty).2)).sum = 0 :=
      hzero_list_sum ts _ fun t _ => by cases isDag <;> cases ty <;> simp [splitPendingByTy, splitPendingByTyDag, absProjBorrowsShrFracSum]
    rw [valSymBShrFracSum.eq_def, spComplSyms, complSymsShrFracSum]; simp [absProjBorrowsShrFracSum, hp0]
  | fnDef fp =>
    have hve' : valToAbsEntries? (.fnDef fp) = some outerEs := by
      cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag] using hve
    have hout0 : outerEs = [] := by rw [valToAbsEntries?] at hve'; exact hve'.symm
    subst hout0
    have hp0 : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
        (if isDag then (splitPendingByTyDag t.R_reg (.fnDef fp) ty).2 else (splitPendingByTy t.R_reg (.fnDef fp) ty).2)).sum = 0 :=
      hzero_list_sum ts _ fun t _ => by cases isDag <;> cases ty <;> simp [splitPendingByTy, splitPendingByTyDag, absProjBorrowsShrFracSum]
    rw [valSymBShrFracSum.eq_def, spComplSyms, complSymsShrFracSum]; simp [absProjBorrowsShrFracSum, hp0]
  | sym σ ty_s =>
    have hsp : ∀ R', (if isDag then (splitPendingByTyDag R' (.sym σ ty_s) ty).1 else (splitPendingByTy R' (.sym σ ty_s) ty).1) = .sym σ ty_s ∧
        (if isDag then (splitPendingByTyDag R' (.sym σ ty_s) ty).2 else (splitPendingByTy R' (.sym σ ty_s) ty).2) = [] := by
      intro R'; cases isDag <;> cases ty <;> simp [splitPendingByTy, splitPendingByTyDag]
    have hve' : valToAbsEntries? (.sym σ ty_s) = some outerEs := by
      rw [← (hsp (ts.flatMap SplitPendingTarget.R_reg)).1]; exact hve
    have hout0 : outerEs = [] := by rw [valToAbsEntries?] at hve'; exact hve'.symm
    subst hout0
    have hp0 : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
        (if isDag then (splitPendingByTyDag t.R_reg (.sym σ ty_s) ty).2 else (splitPendingByTy t.R_reg (.sym σ ty_s) ty).2)).sum = 0 :=
      hzero_list_sum ts _ fun t _ => by rw [(hsp t.R_reg).2]; simp [absProjBorrowsShrFracSum]
    rw [valSymBShrFracSum.eq_def, spComplSyms, complSymsShrFracSum]; simp [absProjBorrowsShrFracSum, hp0]
  | loanMut ℓ ty_r =>
    have hsp : ∀ R', (if isDag then (splitPendingByTyDag R' (.loanMut ℓ ty_r) ty).1 else (splitPendingByTy R' (.loanMut ℓ ty_r) ty).1) = .loanMut ℓ ty_r ∧
        (if isDag then (splitPendingByTyDag R' (.loanMut ℓ ty_r) ty).2 else (splitPendingByTy R' (.loanMut ℓ ty_r) ty).2) = [] := by
      intro R'; cases isDag <;> cases ty <;> simp [splitPendingByTy, splitPendingByTyDag]
    have hve' : valToAbsEntries? (.loanMut ℓ ty_r) = some outerEs := by
      rw [← (hsp (ts.flatMap SplitPendingTarget.R_reg)).1]; exact hve
    have hout0 : outerEs = [.loanMut ℓ ty_r] := by rw [valToAbsEntries?] at hve'; exact hve'.symm
    subst hout0
    have hp0 : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
        (if isDag then (splitPendingByTyDag t.R_reg (.loanMut ℓ ty_r) ty).2 else (splitPendingByTy t.R_reg (.loanMut ℓ ty_r) ty).2)).sum = 0 :=
      hzero_list_sum ts _ fun t _ => by rw [(hsp t.R_reg).2]; simp [absProjBorrowsShrFracSum]
    rw [valSymBShrFracSum.eq_def, spComplSyms, complSymsShrFracSum]; simp [absProjBorrowsShrFracSum, hp0]
  | borrowShr ℓ ty_v =>
    cases ty with
    | ref ρ' ty' rk =>
      cases rk with
      | Mut => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
      | Shared =>
        have hok' : (ts.flatMap SplitPendingTarget.R_reg).contains ρ' = true := by
          cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok <;> exact hok.1.1
        have hout0 : outerEs = [] := by
          cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, hok', valToAbsEntries?] at hve; exact hve.symm; exact hve.symm
        subst hout0
        have hp0 : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
            (if isDag then (splitPendingByTyDag t.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2
              else (splitPendingByTy t.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2)).sum = 0 :=
          hzero_list_sum ts _ fun t _ => by
            cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] <;>
              split <;> simp [absProjBorrowsShrFracSum]
        rw [valSymBShrFracSum.eq_def, spComplSyms, complSymsShrFracSum]; simp [absProjBorrowsShrFracSum, hp0]
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | symB σ ty_s =>
    have hty_eq : ty_s = ty := by
      cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag,
        Bool.and_eq_true, beq_iff_eq] at hok <;> exact hok.1
    subst hty_eq
    have hreg_cond : ty_s.allRegions.all (fun r => r == .erased || (ts.flatMap SplitPendingTarget.R_reg).contains r) = true ∨
        ty_s.containsAnyRegion (ts.flatMap SplitPendingTarget.R_reg) = false := by
      cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag,
        Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
      · exact hok.2.imp id Prod.fst
      · exact hok.2.imp id Prod.fst
    rw [valSymBShrFracSum.eq_def, spComplSyms, complSymsShrFracSum]; dsimp only; simp only [List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
    cases hget : Γ_symB.get? σ with
    | none =>
      have hout0 : absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys outerEs = 0 := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;>
          split at hve <;> simp only [valToAbsEntries?] at hve
        all_goals (try (split at hve <;> cases hve <;> simp [absProjBorrowsShrFracSum, hget]))
        all_goals (cases hve; simp [absProjBorrowsShrFracSum, hget])
      have hp0 : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
          (if isDag then (splitPendingByTyDag t.R_reg (.symB σ ty_s) ty_s).2
            else (splitPendingByTy t.R_reg (.symB σ ty_s) ty_s).2)).sum = 0 :=
        hzero_list_sum ts _ fun t _ => by
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] <;>
            split <;> simp [absProjBorrowsShrFracSum, hget]
      simp [hout0, hp0]
    | some e =>
      dsimp only
      rw [SymBOrigTyOk] at hOrig
      have horig_e : e.origTy = ty_s := hOrig e hget
      have hok_e := hPlain σ ty_s .symB e hget
      by_cases hca : ty_s.containsAnyRegion (ts.flatMap SplitPendingTarget.R_reg) = true
      · have hall_cov : ∀ ρ ∈ ty_s.allRegions, ρ = .erased ∨
            ∃ R ∈ ts.map (fun t => t.R_reg.filter ty_s.containsRegion), ρ ∈ R := by
          intro ρ hρ
          have hrc := List.all_eq_true.mp (hreg_cond.resolve_right (by simp [hca])) ρ hρ
          simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, List.mem_flatMap] at hrc
          exact hrc.elim Or.inl fun ⟨t, ht, hm⟩ => Or.inr ⟨t.R_reg.filter ty_s.containsRegion,
            List.mem_map_of_mem ht, List.mem_filter.mpr ⟨hm, (SymTy.containsRegion_iff_mem_allRegions ρ ty_s).mpr hρ⟩⟩
        have hdisj_f : (ts.map fun t => t.R_reg.filter ty_s.containsRegion).Pairwise List.Disjoint :=
          List.pairwise_map.mpr (htargets_disj.imp fun h x hx1 hx2 => h (List.mem_filter.mp hx1).1 (List.mem_filter.mp hx2).1)
        have hnoEr_f : ∀ R ∈ ts.map (fun t => t.R_reg.filter ty_s.containsRegion), .erased ∉ R := by
          rintro _ ⟨t, ht, rfl⟩ hm; exact hR_ne t ht (List.mem_filter.mp hm).1
        have hout0 : outerEs = [] := by
          cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, hca, valToAbsEntries?] at hve <;> exact hve.symm
        subst hout0; simp only [absProjBorrowsShrFracSum, List.map_nil, List.sum_nil, Rat.add_zero]
        have hsp_eq := sp_disjoint_symB_regions_split krate hadt ownsSnap L ℓ_phys e hok_e
          (ts.map fun t => t.R_reg.filter ty_s.containsRegion) hdisj_f hnoEr_f (horig_e ▸ hall_cov)
        have hmap_p : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
            (if isDag then (splitPendingByTyDag t.R_reg (.symB σ ty_s) ty_s).2
              else (splitPendingByTy t.R_reg (.symB σ ty_s) ty_s).2)) =
            ((ts.map fun t => t.R_reg.filter ty_s.containsRegion).map fun R =>
              typedValShrFracSum krate L R e.fracMap ℓ_phys e.valSym e.origTy +
              symBInnerFracSum krate L R ℓ_phys e) := by
          rw [List.map_map]; apply List.map_congr_left; intro t _
          dsimp only [Function.comp_def]
          have hsp_t : (if isDag then (splitPendingByTyDag t.R_reg (.symB σ ty_s) ty_s).2
              else (splitPendingByTy t.R_reg (.symB σ ty_s) ty_s).2) =
              if ty_s.containsAnyRegion t.R_reg then [.projBorrows σ ty_s (t.R_reg.filter ty_s.containsRegion)] else [] := by
            cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag]
          rw [hsp_t]; by_cases hct : ty_s.containsAnyRegion t.R_reg = true
          · simp [hct, absProjBorrowsShrFracSum, hget, horig_e]
          · have hcf : ty_s.containsAnyRegion t.R_reg = false := Bool.eq_false_iff.mpr hct
            have hfil0 : t.R_reg.filter ty_s.containsRegion = [] := List.filter_eq_nil_iff.mpr fun r hr hcon =>
              hct (List.any_eq_true.mpr ⟨r, hr, hcon⟩)
            simp [hcf, absProjBorrowsShrFracSum, hfil0, typedValShrFracSum_empty, symBInnerFracSum_empty]
        rw [hmap_p]; exact hsp_eq
      · have hcf : ty_s.containsAnyRegion (ts.flatMap SplitPendingTarget.R_reg) = false := Bool.eq_false_iff.mpr hca
        let R_ne := ty_s.allRegions.eraseDups.filter (· != .erased)
        have hp0 : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
            (if isDag then (splitPendingByTyDag t.R_reg (.symB σ ty_s) ty_s).2
              else (splitPendingByTy t.R_reg (.symB σ ty_s) ty_s).2)).sum = 0 :=
          hzero_list_sum ts _ fun t ht => by
            have hct : ty_s.containsAnyRegion t.R_reg = false := by
              cases hb : ty_s.containsAnyRegion t.R_reg with
              | false => rfl
              | true =>
                simp only [SymTy.containsAnyRegion, List.any_eq_true, List.contains_eq_mem] at hb
                rcases hb with ⟨r, hr, hrm⟩
                exfalso; exact hca (List.any_eq_true.mpr ⟨r, List.mem_flatMap.mpr ⟨t, ht, hrm⟩, hr⟩)
            cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, hct, absProjBorrowsShrFracSum]
        rw [hp0, Rat.add_zero]
        by_cases hem : R_ne.isEmpty = true
        · have hout0 : outerEs = [] := by
            cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, hcf, valToAbsEntries?] at hve <;>
              (dsimp only [R_ne] at hem; rw [hem] at hve; exact hve.symm)
          subst hout0; simp only [absProjBorrowsShrFracSum, List.map_nil, List.sum_nil, Rat.add_zero]
          have hall_er : ∀ ρ ∈ e.origTy.allRegions, ρ = .erased ∨ ∃ R ∈ ([] : List (List RegionVar)), ρ ∈ R := by
            intro ρ hρ; rw [horig_e] at hρ
            by_cases hre : ρ = .erased; · exact Or.inl hre
            · exfalso; have hmem : ρ ∈ R_ne := List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hρ, by simp [hre]⟩
              rw [List.isEmpty_iff.mp hem] at hmem; cases hmem
          simpa using sp_disjoint_symB_regions_split krate hadt ownsSnap L ℓ_phys e hok_e [] .nil (fun _ h => by cases h) hall_er
        · have hne : R_ne.isEmpty = false := Bool.eq_false_iff.mpr hem
          have hout1 : outerEs = [.projBorrows σ ty_s R_ne] := by
            cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, hcf, valToAbsEntries?] at hve <;>
              (dsimp only [R_ne] at hne; rw [hne] at hve; exact hve.symm)
          subst hout1
          have hall_ne : ∀ ρ ∈ e.origTy.allRegions, ρ = .erased ∨ ∃ R ∈ [R_ne], ρ ∈ R := by
            intro ρ hρ; rw [horig_e] at hρ
            by_cases hre : ρ = .erased; · exact Or.inl hre
            · exact Or.inr ⟨R_ne, .head _, List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hρ, by simp [hre]⟩⟩
          have hsp := sp_disjoint_symB_regions_split krate hadt ownsSnap L ℓ_phys e hok_e [R_ne]
            (List.pairwise_singleton _ _) (fun R hR hm => by rw [List.mem_singleton.mp hR] at hm; simp [R_ne] at hm) hall_ne
          simpa [absProjBorrowsShrFracSum, hget, horig_e] using hsp
  | box w ih =>
    cases ty with
    | box ty' =>
      have hok' : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) w ty'
          else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) w ty') = true := by
        cases isDag <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using hok
      have hOrig' : SymBOrigTyOk krate Γ_symB w ty' := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
      have hPlain' : ∀ σ τ_s, symValContainsSymBTy σ τ_s w → SymBEntryMutPlainOk krate Γ_symB σ :=
        fun σ τ_s hs => hPlain σ τ_s (.box hs)
      have hve' : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) w ty').1
          else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) w ty').1) = some outerEs := by
        cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag, valToAbsEntries?] using hve
      have hpipes_eq : (fun t : SplitPendingTarget => if isDag then (splitPendingByTyDag t.R_reg (.box w) (.box ty')).2
          else (splitPendingByTy t.R_reg (.box w) (.box ty')).2) =
          (fun t : SplitPendingTarget => if isDag then (splitPendingByTyDag t.R_reg w ty').2
          else (splitPendingByTy t.R_reg w ty').2) := by
        funext t; cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag]
      rw [valSymBShrFracSum.eq_def, spComplSyms, hpipes_eq]
      exact ih ty' outerEs (by simpa [SymVal.canSplitPendingMut] using hcan) hok' hOrig' hPlain' hve'
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | borrowMut ℓ w ih =>
    cases ty with
    | ref ρ' ty' rk =>
      cases rk with
      | Shared => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
      | Mut =>
        have hok' : (ts.flatMap SplitPendingTarget.R_reg).contains ρ' = true ∧
            (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) w ty'
              else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) w ty') = true := by
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at hok <;>
            exact ⟨hok.1.1, hok.2⟩
        have hOrig' : SymBOrigTyOk krate Γ_symB w ty' := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
        have hPlain' : ∀ σ τ_s, symValContainsSymBTy σ τ_s w → SymBEntryMutPlainOk krate Γ_symB σ :=
          fun σ τ_s hs => hPlain σ τ_s (.borrowMut hs)
        have hve' : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) w ty').1
            else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) w ty').1) = some outerEs := by
          cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag, hok'.1] using hve
        have hpipes_eq : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
              (if isDag then (splitPendingByTyDag t.R_reg (.borrowMut ℓ w) (.ref ρ' ty' .Mut)).2
                else (splitPendingByTy t.R_reg (.borrowMut ℓ w) (.ref ρ' ty' .Mut)).2)) =
            (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
              (if isDag then (splitPendingByTyDag t.R_reg w ty').2
                else (splitPendingByTy t.R_reg w ty').2)) := by
          apply List.map_congr_left; intro t _
          cases isDag <;> dsimp only <;> rw [splitPendingByTy, splitPendingByTyDag] <;> split <;> try rfl
          · have hok_f : splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) w ty' = true := hok'.2
            simp [absProjBorrowsShrFracSum]
          · simp [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons]
        rw [valSymBShrFracSum.eq_def, spComplSyms, hpipes_eq]
        exact ih ty' outerEs (by simpa [SymVal.canSplitPendingMut] using hcan) hok'.2 hOrig' hPlain' hve'
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | tuple vs ih =>
    cases ty with
    | tuple ts_t =>
      have hcan' : ∀ vᵢ ∈ vs, vᵢ.canSplitPendingMut = true := fun vᵢ hv => by
        rw [SymVal.canSplitPendingMut] at hcan; exact List.all_eq_true.mp hcan ⟨vᵢ, hv⟩ (List.mem_attach _ _)
      have hlen_vt : vs.length = ts_t.length := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag,
          Bool.and_eq_true, beq_iff_eq] at hok <;> exact hok.1
      have hOrig_l : SymBOrigTyOkList krate Γ_symB vs ts_t := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
      have hPlain' : ∀ vᵢ ∈ vs, ∀ σ τ_s, symValContainsSymBTy σ τ_s vᵢ → SymBEntryMutPlainOk krate Γ_symB σ :=
        fun vᵢ hv σ τ_s hs => hPlain σ τ_s (.tuple hv hs)
      have hok_list : ∀ p ∈ vs.attach.zip ts_t,
          (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) p.1.1 p.2
            else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) p.1.1 p.2) = true := fun p hp => by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag,
          Bool.and_eq_true, List.all_eq_true] at hok <;> exact hok.2 p hp
      have hve_l : valListToAbsEntries? ((vs.attach.zip ts_t).map fun p =>
          if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) p.1.1 p.2).1
            else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) p.1.1 p.2).1) = some outerEs := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;>
          (rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve)
      have aux : ∀ (us : List SymVal) (us_tys : List SymTy) (es : List AbsProjEntry),
          us.length = us_tys.length →
          (∀ u ∈ us, ∀ ty' oEs, u.canSplitPendingMut = true →
            (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) u ty'
              else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) u ty') = true →
            SymBOrigTyOk krate Γ_symB u ty' →
            (∀ σ τ_s, symValContainsSymBTy σ τ_s u → SymBEntryMutPlainOk krate Γ_symB σ) →
            valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) u ty').1
              else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) u ty').1) = some oEs →
            valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys u =
              complSymsShrFracSum krate Γ_symB L ℓ_phys (spComplSyms u) +
              absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys oEs +
              (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
                (if isDag then (splitPendingByTyDag t.R_reg u ty').2 else (splitPendingByTy t.R_reg u ty').2)).sum) →
          (∀ u ∈ us, u.canSplitPendingMut = true) →
          (∀ p ∈ us.attach.zip us_tys, (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) p.1.1 p.2
              else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) p.1.1 p.2) = true) →
          SymBOrigTyOkList krate Γ_symB us us_tys →
          (∀ u ∈ us, ∀ σ τ_s, symValContainsSymBTy σ τ_s u → SymBEntryMutPlainOk krate Γ_symB σ) →
          valListToAbsEntries? ((us.attach.zip us_tys).map fun p =>
            if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) p.1.1 p.2).1
              else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) p.1.1 p.2).1) = some es →
          valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys us =
            complSymsShrFracSum krate Γ_symB L ℓ_phys (us.attach.map fun ⟨f, _⟩ => spComplSyms f).flatten +
            absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es +
            (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
              ((us.attach.zip us_tys).map fun p =>
                if isDag then (splitPendingByTyDag t.R_reg p.1.1 p.2).2 else (splitPendingByTy t.R_reg p.1.1 p.2).2).flatten).sum := by
        intro us; induction us with
        | nil =>
          intro us_tys es hl _ _ _ _ _ hve_u
          cases us_tys with | cons _ _ => simp at hl | nil =>
            simp [valListToAbsEntries?] at hve_u; subst hve_u
            rw [valSymBShrFracSumList.eq_def]; simp [complSymsShrFracSum, absProjBorrowsShrFracSum, hzero_list_sum]
        | cons u us' ihu =>
          intro us_tys es hl hih hcu hoku hOu hPu hve_u
          cases us_tys with | nil => simp at hl | cons tu tus' =>
            simp only [List.length_cons, Nat.succ.injEq] at hl
            rw [SymBOrigTyOkList.eq_def] at hOu
            simp only [List.attach_cons, List.zip_cons_cons, List.map_cons, List.zip_map_left] at hoku hve_u
            rw [valListToAbsEntries?.eq_def] at hve_u
            cases hu1 : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) u tu).1
                else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) u tu).1) with
            | none => simp [hu1] at hve_u
            | some es1 =>
              rw [hu1] at hve_u
              cases hu2 : valListToAbsEntries? ((us'.attach.zip tus').map fun p =>
                  if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) p.1.1 p.2).1
                    else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) p.1.1 p.2).1) with
              | none => simp only [List.map_map, Function.comp_def] at hve_u; simp [hu2] at hve_u
              | some es2 =>
                simp only [List.map_map, Function.comp_def] at hve_u
                simp only [hu2, Option.bind_some, Pure.pure, Option.pure_def, Option.some.injEq] at hve_u
                subst hve_u
                have hhd := hih u (.head _) tu es1 (hcu u (.head _)) (hoku _ (.head _)) hOu.1 (hPu u (.head _)) hu1
                have htl := ihu tus' es2 hl (fun z hz => hih z (.tail _ hz)) (fun z hz => hcu z (.tail _ hz))
                  (fun q hq => by
                    obtain ⟨⟨⟨x, hx⟩, y⟩, rfl⟩ := by
                      rcases q with ⟨⟨x, hx⟩, y⟩; exact ⟨(⟨x, hx⟩, y), rfl⟩
                    exact hoku _ (.tail _ (List.mem_map.mpr ⟨(⟨x, hx⟩, y), hq, rfl⟩)))
                  hOu.2 (fun z hz => hPu z (.tail _ hz)) hu2
                rw [valSymBShrFracSumList.eq_def, hhd, htl]
                simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.flatten_cons,
                  sp_complSyms_shrFracSum_app]
                have h_app_p : absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (es1 ++ es2) =
                    absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es1 +
                    absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es2 := by
                  simp [absProjBorrowsShrFracSum, List.map_append, List.sum_append]
                have h_pipes_add : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
                    (((⟨u, .head _⟩, tu) :: (us'.attach.zip tus').map fun p => (⟨p.1.1, .tail _ p.1.2⟩, p.2)).map
                      fun p => if isDag then (splitPendingByTyDag t.R_reg p.1.1 p.2).2
                        else (splitPendingByTy t.R_reg p.1.1 p.2).2).flatten).sum =
                    (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
                      (if isDag then (splitPendingByTyDag t.R_reg u tu).2 else (splitPendingByTy t.R_reg u tu).2)).sum +
                    (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
                      ((us'.attach.zip tus').map fun p =>
                        if isDag then (splitPendingByTyDag t.R_reg p.1.1 p.2).2
                          else (splitPendingByTy t.R_reg p.1.1 p.2).2).flatten).sum := by
                  rw [← hsum_add ts]; congr 1; apply List.map_congr_left; intro t _
                  simp [List.map_cons, List.map_map, Function.comp_def, List.flatten_cons,
                    absProjBorrowsShrFracSum, List.map_append, List.sum_append]
                rw [h_app_p, h_pipes_add]; grind
      have hres := aux vs ts_t outerEs hlen_vt (fun u hu ty' oEs => ih u hu ty' oEs) hcan' hok_list hOrig_l hPlain' hve_l
      rw [valSymBShrFracSum.eq_def, spComplSyms]; dsimp only
      have h_map_t : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
          (if isDag then (splitPendingByTyDag t.R_reg (.tuple vs) (.tuple ts_t)).2
            else (splitPendingByTy t.R_reg (.tuple vs) (.tuple ts_t)).2)) =
          (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
            ((vs.attach.zip ts_t).map fun p =>
              if isDag then (splitPendingByTyDag t.R_reg p.1.1 p.2).2
                else (splitPendingByTy t.R_reg p.1.1 p.2).2).flatten) := by
        apply List.map_congr_left; intro t _; cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag]
      rw [h_map_t]; exact hres
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | array elemTy vs ih =>
    cases ty with
    | array ty' len =>
      have hcan' : ∀ vᵢ ∈ vs, vᵢ.canSplitPendingMut = true := fun vᵢ hv => by
        rw [SymVal.canSplitPendingMut] at hcan; exact List.all_eq_true.mp hcan ⟨vᵢ, hv⟩ (List.mem_attach _ _)
      have hOrig_l : SymBOrigTyOkList krate Γ_symB vs (List.replicate vs.length ty') := by
        simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
      have hPlain' : ∀ vᵢ ∈ vs, ∀ σ τ_s, symValContainsSymBTy σ τ_s vᵢ → SymBEntryMutPlainOk krate Γ_symB σ :=
        fun vᵢ hv σ τ_s hs => hPlain σ τ_s (.array hv hs)
      have hok_list : ∀ p ∈ vs.attach,
          (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) p.1 ty'
            else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) p.1 ty') = true := fun p hp => by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag,
          Bool.and_eq_true, List.all_eq_true] at hok <;> exact hok.2 p hp
      have hve_l : valListToAbsEntries? (vs.attach.map fun p =>
          if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) p.1 ty').1
            else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) p.1 ty').1) = some outerEs := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;>
          (rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve)
      have aux : ∀ (us : List SymVal) (es : List AbsProjEntry),
          (∀ u ∈ us, ∀ ty'₀ oEs, u.canSplitPendingMut = true →
            (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) u ty'₀
              else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) u ty'₀) = true →
            SymBOrigTyOk krate Γ_symB u ty'₀ →
            (∀ σ τ_s, symValContainsSymBTy σ τ_s u → SymBEntryMutPlainOk krate Γ_symB σ) →
            valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) u ty'₀).1
              else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) u ty'₀).1) = some oEs →
            valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys u =
              complSymsShrFracSum krate Γ_symB L ℓ_phys (spComplSyms u) +
              absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys oEs +
              (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
                (if isDag then (splitPendingByTyDag t.R_reg u ty'₀).2 else (splitPendingByTy t.R_reg u ty'₀).2)).sum) →
          (∀ u ∈ us, u.canSplitPendingMut = true) →
          (∀ p ∈ us.attach, (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) p.1 ty'
              else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) p.1 ty') = true) →
          SymBOrigTyOkList krate Γ_symB us (List.replicate us.length ty') →
          (∀ u ∈ us, ∀ σ τ_s, symValContainsSymBTy σ τ_s u → SymBEntryMutPlainOk krate Γ_symB σ) →
          valListToAbsEntries? (us.attach.map fun p =>
            if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) p.1 ty').1
              else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) p.1 ty').1) = some es →
          valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys us =
            complSymsShrFracSum krate Γ_symB L ℓ_phys (us.attach.map fun ⟨f, _⟩ => spComplSyms f).flatten +
            absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es +
            (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
              (us.attach.map fun p =>
                if isDag then (splitPendingByTyDag t.R_reg p.1 ty').2 else (splitPendingByTy t.R_reg p.1 ty').2).flatten).sum := by
        intro us; induction us with
        | nil =>
          intro es _ _ _ _ _ hve_u
          simp [valListToAbsEntries?] at hve_u; subst hve_u
          rw [valSymBShrFracSumList.eq_def]; simp [complSymsShrFracSum, absProjBorrowsShrFracSum, hzero_list_sum]
        | cons u us' ihu =>
          intro es hih hcu hoku hOu hPu hve_u
          rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hOu
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def] at hoku hve_u
          rw [valListToAbsEntries?.eq_def] at hve_u
          cases hu1 : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) u ty').1
              else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) u ty').1) with
          | none => simp [hu1] at hve_u
          | some es1 =>
            rw [hu1] at hve_u
            cases hu2 : valListToAbsEntries? (us'.attach.map fun p =>
                if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) p.1 ty').1
                  else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) p.1 ty').1) with
            | none => simp only [List.map_map, Function.comp_def] at hve_u; simp [hu2] at hve_u
            | some es2 =>
              simp only [List.map_map, Function.comp_def] at hve_u
              simp only [hu2, Option.bind_some, Pure.pure, Option.pure_def, Option.some.injEq] at hve_u
              subst hve_u
              have hhd := hih u (.head _) ty' es1 (hcu u (.head _)) (hoku _ (.head _)) hOu.1 (hPu u (.head _)) hu1
              have htl := ihu es2 (fun z hz => hih z (.tail _ hz)) (fun z hz => hcu z (.tail _ hz))
                (fun ⟨x, hx⟩ _ => hoku ⟨x, .tail _ hx⟩ (List.mem_map.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, rfl⟩))
                hOu.2 (fun z hz => hPu z (.tail _ hz)) hu2
              rw [valSymBShrFracSumList.eq_def, hhd, htl]
              simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.flatten_cons,
                sp_complSyms_shrFracSum_app]
              have h_app_p : absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (es1 ++ es2) =
                  absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es1 +
                  absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es2 := by
                simp [absProjBorrowsShrFracSum, List.map_append, List.sum_append]
              have h_pipes_add : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
                  (if isDag then (splitPendingByTyDag t.R_reg u ty').2 else (splitPendingByTy t.R_reg u ty').2) +
                    absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
                      (us'.attach.map fun p => if isDag then (splitPendingByTyDag t.R_reg p.1 ty').2
                        else (splitPendingByTy t.R_reg p.1 ty').2).flatten) =
                  (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
                    ((⟨u, .head _⟩ :: us'.attach.map fun x => ⟨x.1, .tail _ x.2⟩).map
                      fun p => if isDag then (splitPendingByTyDag t.R_reg p.1 ty').2
                        else (splitPendingByTy t.R_reg p.1 ty').2).flatten) := by
                apply List.map_congr_left; intro t _
                simp [List.map_cons, List.map_map, Function.comp_def, List.flatten_cons,
                  absProjBorrowsShrFracSum, List.map_append, List.sum_append]
              rw [h_app_p, ← h_pipes_add, hsum_add]; grind
      have hres := aux vs outerEs (fun u hu ty'₀ oEs => ih u hu ty'₀ oEs) hcan' hok_list hOrig_l hPlain' hve_l
      rw [valSymBShrFracSum.eq_def, spComplSyms]; dsimp only
      have h_map_t : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
          (if isDag then (splitPendingByTyDag t.R_reg (.array elemTy vs) (.array ty' len)).2
            else (splitPendingByTy t.R_reg (.array elemTy vs) (.array ty' len)).2)) =
          (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
            (vs.attach.map fun p =>
              if isDag then (splitPendingByTyDag t.R_reg p.1 ty').2
                else (splitPendingByTy t.R_reg p.1 ty').2).flatten) := by
        apply List.map_congr_left; intro t _; cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag]
      rw [h_map_t]; exact hres
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
  | slice elemTy vs ih =>
    cases ty with
    | slice ty' =>
      have hcan' : ∀ vᵢ ∈ vs, vᵢ.canSplitPendingMut = true := fun vᵢ hv => by
        rw [SymVal.canSplitPendingMut] at hcan; exact List.all_eq_true.mp hcan ⟨vᵢ, hv⟩ (List.mem_attach _ _)
      have hOrig_l : SymBOrigTyOkList krate Γ_symB vs (List.replicate vs.length ty') := by
        simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
      have hPlain' : ∀ vᵢ ∈ vs, ∀ σ τ_s, symValContainsSymBTy σ τ_s vᵢ → SymBEntryMutPlainOk krate Γ_symB σ :=
        fun vᵢ hv σ τ_s hs => hPlain σ τ_s (.slice hv hs)
      have hok_list : ∀ p ∈ vs.attach,
          (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) p.1 ty'
            else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) p.1 ty') = true := fun p hp => by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag,
          List.all_eq_true] at hok <;> exact hok p hp
      have hve_l : valListToAbsEntries? (vs.attach.map fun p =>
          if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) p.1 ty').1
            else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) p.1 ty').1) = some outerEs := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;>
          (rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def] using hve)
      have aux : ∀ (us : List SymVal) (es : List AbsProjEntry),
          (∀ u ∈ us, ∀ ty'₀ oEs, u.canSplitPendingMut = true →
            (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) u ty'₀
              else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) u ty'₀) = true →
            SymBOrigTyOk krate Γ_symB u ty'₀ →
            (∀ σ τ_s, symValContainsSymBTy σ τ_s u → SymBEntryMutPlainOk krate Γ_symB σ) →
            valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) u ty'₀).1
              else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) u ty'₀).1) = some oEs →
            valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys u =
              complSymsShrFracSum krate Γ_symB L ℓ_phys (spComplSyms u) +
              absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys oEs +
              (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
                (if isDag then (splitPendingByTyDag t.R_reg u ty'₀).2 else (splitPendingByTy t.R_reg u ty'₀).2)).sum) →
          (∀ u ∈ us, u.canSplitPendingMut = true) →
          (∀ p ∈ us.attach, (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) p.1 ty'
              else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) p.1 ty') = true) →
          SymBOrigTyOkList krate Γ_symB us (List.replicate us.length ty') →
          (∀ u ∈ us, ∀ σ τ_s, symValContainsSymBTy σ τ_s u → SymBEntryMutPlainOk krate Γ_symB σ) →
          valListToAbsEntries? (us.attach.map fun p =>
            if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) p.1 ty').1
              else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) p.1 ty').1) = some es →
          valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys us =
            complSymsShrFracSum krate Γ_symB L ℓ_phys (us.attach.map fun ⟨f, _⟩ => spComplSyms f).flatten +
            absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es +
            (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
              (us.attach.map fun p =>
                if isDag then (splitPendingByTyDag t.R_reg p.1 ty').2 else (splitPendingByTy t.R_reg p.1 ty').2).flatten).sum := by
        intro us; induction us with
        | nil =>
          intro es _ _ _ _ _ hve_u
          simp [valListToAbsEntries?] at hve_u; subst hve_u
          rw [valSymBShrFracSumList.eq_def]; simp [complSymsShrFracSum, absProjBorrowsShrFracSum, hzero_list_sum]
        | cons u us' ihu =>
          intro es hih hcu hoku hOu hPu hve_u
          rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hOu
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def] at hoku hve_u
          rw [valListToAbsEntries?.eq_def] at hve_u
          cases hu1 : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) u ty').1
              else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) u ty').1) with
          | none => simp [hu1] at hve_u
          | some es1 =>
            rw [hu1] at hve_u
            cases hu2 : valListToAbsEntries? (us'.attach.map fun p =>
                if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) p.1 ty').1
                  else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) p.1 ty').1) with
            | none => simp only [List.map_map, Function.comp_def] at hve_u; simp [hu2] at hve_u
            | some es2 =>
              simp only [List.map_map, Function.comp_def] at hve_u
              simp only [hu2, Option.bind_some, Pure.pure, Option.pure_def, Option.some.injEq] at hve_u
              subst hve_u
              have hhd := hih u (.head _) ty' es1 (hcu u (.head _)) (hoku _ (.head _)) hOu.1 (hPu u (.head _)) hu1
              have htl := ihu es2 (fun z hz => hih z (.tail _ hz)) (fun z hz => hcu z (.tail _ hz))
                (fun ⟨x, hx⟩ _ => hoku ⟨x, .tail _ hx⟩ (List.mem_map.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, rfl⟩))
                hOu.2 (fun z hz => hPu z (.tail _ hz)) hu2
              rw [valSymBShrFracSumList.eq_def, hhd, htl]
              simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.flatten_cons,
                sp_complSyms_shrFracSum_app]
              have h_app_p : absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (es1 ++ es2) =
                  absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es1 +
                  absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es2 := by
                simp [absProjBorrowsShrFracSum, List.map_append, List.sum_append]
              have h_pipes_add : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
                  (if isDag then (splitPendingByTyDag t.R_reg u ty').2 else (splitPendingByTy t.R_reg u ty').2) +
                    absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
                      (us'.attach.map fun p => if isDag then (splitPendingByTyDag t.R_reg p.1 ty').2
                        else (splitPendingByTy t.R_reg p.1 ty').2).flatten) =
                  (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
                    ((⟨u, .head _⟩ :: us'.attach.map fun x => ⟨x.1, .tail _ x.2⟩).map
                      fun p => if isDag then (splitPendingByTyDag t.R_reg p.1 ty').2
                        else (splitPendingByTy t.R_reg p.1 ty').2).flatten) := by
                apply List.map_congr_left; intro t _
                simp [List.map_cons, List.map_map, Function.comp_def, List.flatten_cons,
                  absProjBorrowsShrFracSum, List.map_append, List.sum_append]
              rw [h_app_p, ← h_pipes_add, hsum_add]; grind
      have hres := aux vs outerEs (fun u hu ty'₀ oEs => ih u hu ty'₀ oEs) hcan' hok_list hOrig_l hPlain' hve_l
      rw [valSymBShrFracSum.eq_def, spComplSyms]; dsimp only
      have h_map_t : (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
          (if isDag then (splitPendingByTyDag t.R_reg (.slice elemTy vs) (.slice ty')).2
            else (splitPendingByTy t.R_reg (.slice elemTy vs) (.slice ty')).2)) =
          (ts.map fun t => absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys
            (vs.attach.map fun p =>
              if isDag then (splitPendingByTyDag t.R_reg p.1 ty').2
                else (splitPendingByTy t.R_reg p.1 ty').2).flatten) := by
        apply List.map_congr_left; intro t _; cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag]
      rw [h_map_t]; exact hres
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok

end SplitPendingPureAndSymB

/-! ## Section 2: `finishSplitPending` & Unconditional `splitPending_mutLoanCoherentFin` (`M50`) -/

section FinishSplitPendingTransport

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem sp_list_mem_find? {α : Type _} {p : α → Bool} {l : List α} {a : α}
    (h : l.find? p = some a) : a ∈ l := List.mem_of_find?_eq_some h

theorem sp_absEntriesResFracSum_zero_of_no_mutOrShr
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_sym : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, (∀ ℓ v, e = .borrowMut ℓ v → ∃ ty_i, v = .ignored ty_i) ∧ (∀ ℓ s, e ≠ .loanShr ℓ s)) →
      absEntriesResFracSum ownsSnap L es fs ℓ_sym = 0 := by
  intro es; induction es with
  | nil => intro _ _; simp [absEntriesResFracSum]
  | cons e es ih =>
    intro fs h; cases fs with
    | nil => simp [absEntriesResFracSum]
    | cons f fs =>
      rw [absEntriesResFracSum_cons]
      have hz_e : absEntryResFracVal ownsSnap L ℓ_sym e f = 0 := by
        cases e with
        | borrowMut ℓ v =>
          obtain ⟨ty_i, rfl⟩ := (h (.borrowMut ℓ v) (.head _)).1 ℓ v rfl
          cases f <;> rfl
        | loanShr ℓ s => exact absurd rfl ((h (.loanShr ℓ s) (.head _)).2 ℓ s)
        | _ => cases f <;> rfl
      rw [hz_e, ih fs (fun z hz => h z (.tail _ hz)), Rat.add_zero]

theorem sp_absEntriesSymBShrFracSum_zero_of_no_mutOrShr
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, (∀ ℓ v, e = .borrowMut ℓ v → ∃ ty_i, v = .ignored ty_i) ∧ (∀ ℓ s, e ≠ .loanShr ℓ s)) →
      absEntriesSymBShrFracSum ownsSnap Γ_symB L es fs ℓ_phys = 0 := by
  intro es; induction es with
  | nil => intro _ _; simp [absEntriesSymBShrFracSum]
  | cons e es ih =>
    intro fs h; cases fs with
    | nil => simp [absEntriesSymBShrFracSum]
    | cons f fs =>
      rw [absEntriesSymBShrFracSum_cons]
      have hz_e : absEntrySymBShrFracVal ownsSnap Γ_symB L ℓ_phys e f = 0 := by
        cases e with
        | borrowMut ℓ v =>
          obtain ⟨ty_i, rfl⟩ := (h (.borrowMut ℓ v) (.head _)).1 ℓ v rfl
          cases f <;> rfl
        | loanShr ℓ s => exact absurd rfl ((h (.loanShr ℓ s) (.head _)).2 ℓ s)
        | _ => cases f <;> rfl
      rw [hz_e, ih fs (fun z hz => h z (.tail _ hz)), Rat.add_zero]

private theorem sp_list_mem_find?_of_id {xs : List RegionAbs} {A : RegionAbs}
    (hnd : (xs.map RegionAbs.id).Nodup) (hA : A ∈ xs) :
    xs.find? (fun B => B.id == A.id) = some A := by
  induction xs with
  | nil => cases hA
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hA with rfl | htl
    · simp
    · have hne : (x.id == A.id) = false := beq_false_of_ne fun he => hnd.1 (he ▸ List.mem_map_of_mem htl)
      simp only [hne]; exact ih hnd.2 htl

theorem sp_abs_map_sum_split
    (entryVal : AbsProjEntry → AbsEntryFrac → Rat)
    (projVal : AbsProjEntry → Rat)
    (hproj_none : ∀ ℓ ty, projVal (.loanMut ℓ ty) = 0)
    (hval_none : ∀ ℓ ty f, entryVal (.loanMut ℓ ty) f = 0)
    {Ω Ω_fin : SymState} {outerId : AbsId} {idx : Nat}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {outerEs : List AbsProjEntry}
    {fs_out : List AbsEntryFrac} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (hF_len : ∀ A ∈ Ω.abs, A.entries.length = (F_abs A.id).length)
    (hout_len : outerEs.length = fs_out.length)
    (hp_len : ∀ p ∈ pipes, p.2.1.length = p.2.2.length)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hpipes_nd : (pipes.map Prod.fst).Nodup) (hpipes_ne : ∀ p ∈ pipes, outerId ≠ p.1)
    (hpipe_ex : ∀ p ∈ pipes, ∃ A_p, Ω.findAbs? p.1 = some A_p)
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
    (hF_outer : F_abs' outerId = (F_abs outerId).take idx ++ fs_out ++ (F_abs outerId).drop (idx + 1))
    (hF_pipes : ∀ p ∈ pipes, F_abs' p.1 = F_abs p.1 ++ p.2.2)
    (hF_other : ∀ bid, bid ≠ outerId → (∀ p ∈ pipes, bid ≠ p.1) → F_abs' bid = F_abs bid) :
    let blockSum : List AbsProjEntry → List AbsEntryFrac → Rat := fun es fs =>
      ((es.zip fs).map fun q => entryVal q.1 q.2).sum + (es.map projVal).sum
    (Ω_fin.abs.map fun B => blockSum B.entries (F_abs' B.id)).sum =
      (Ω.abs.map fun B => blockSum B.entries (F_abs B.id)).sum +
      blockSum outerEs fs_out +
      (pipes.map fun p => blockSum p.2.1 p.2.2).sum := by
  intro blockSum
  have hnd_fin : (Ω_fin.abs.map RegionAbs.id).Nodup := hΩ_fin_ids ▸ hnd
  have hzip_add : ∀ {α β : Type _} (xs₁ xs₂ : List α) (ys₁ ys₂ : List β) (g : α → β → Rat),
      xs₁.length = ys₁.length →
      (((xs₁ ++ xs₂).zip (ys₁ ++ ys₂)).map fun q => g q.1 q.2).sum =
      ((xs₁.zip ys₁).map fun q => g q.1 q.2).sum + ((xs₂.zip ys₂).map fun q => g q.1 q.2).sum := by
    intro α β xs₁ xs₂ ys₁ ys₂ g hl
    rw [List.zip_append hl, List.map_append, List.sum_append]
  have hblk_app : ∀ (es₁ es₂ : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac),
      es₁.length = fs₁.length →
      blockSum (es₁ ++ es₂) (fs₁ ++ fs₂) = blockSum es₁ fs₁ + blockSum es₂ fs₂ := by
    intro es₁ es₂ fs₁ fs₂ hl
    dsimp only [blockSum]; rw [hzip_add es₁ es₂ fs₁ fs₂ entryVal hl, List.map_append, List.sum_append]; grind
  have hblk_outer : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      es[idx]? = some (.loanMut ℓ ty_in) → es.length = fs.length →
      blockSum (es.take idx ++ outerEs ++ es.drop (idx + 1)) (fs.take idx ++ fs_out ++ fs.drop (idx + 1)) =
      blockSum es fs + blockSum outerEs fs_out := by
    intro es fs hget hlen
    have ⟨hlt, hget_eq⟩ := List.getElem?_eq_some_iff.mp hget
    have hlt_f : idx < fs.length := hlen ▸ hlt
    have hsplit_e : es = es.take idx ++ [.loanMut ℓ ty_in] ++ es.drop (idx + 1) := by
      have h1 := List.take_append_drop idx es
      have h2 : es.drop idx = .loanMut ℓ ty_in :: es.drop (idx + 1) := by rw [List.drop_eq_getElem_cons hlt, hget_eq]
      rw [h2] at h1; simpa [List.append_assoc] using h1.symm
    have hsplit_f : fs = fs.take idx ++ [fs[idx]'hlt_f] ++ fs.drop (idx + 1) := by
      have h1 := List.take_append_drop idx fs
      have h2 : fs.drop idx = fs[idx]'hlt_f :: fs.drop (idx + 1) := List.drop_eq_getElem_cons hlt_f
      rw [h2] at h1; simpa [List.append_assoc] using h1.symm
    have hlen_t : (es.take idx).length = (fs.take idx).length := by
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt), Nat.min_eq_left (Nat.le_of_lt hlt_f)]
    have hblk_mid : blockSum [.loanMut ℓ ty_in] [fs[idx]'hlt_f] = 0 := by
      dsimp only [blockSum]; simp [hval_none, hproj_none]
    conv => rhs; lhs; rw [hsplit_e, hsplit_f]
    rw [hblk_app (es.take idx ++ [.loanMut ℓ ty_in]) (es.drop (idx + 1)) (fs.take idx ++ [fs[idx]'hlt_f]) (fs.drop (idx + 1)) (by simp [hlen_t])]
    rw [hblk_app (es.take idx) [.loanMut ℓ ty_in] (fs.take idx) [fs[idx]'hlt_f] hlen_t, hblk_mid, Rat.add_zero]
    rw [hblk_app (es.take idx ++ outerEs) (es.drop (idx + 1)) (fs.take idx ++ fs_out) (fs.drop (idx + 1)) (by simp [hlen_t, hout_len])]
    rw [hblk_app (es.take idx) outerEs (fs.take idx) fs_out hlen_t]; grind
  have hblk_pipe_eq : ∀ p ∈ pipes, ∀ A_p ∈ Ω.abs, A_p.id = p.1 →
      blockSum (A_p.entries ++ p.2.1) (F_abs p.1 ++ p.2.2) - blockSum A_p.entries (F_abs p.1) =
      blockSum p.2.1 p.2.2 := by
    intro p hp A_p hAp hid
    have hl : A_p.entries.length = (F_abs p.1).length := hid ▸ hF_len A_p hAp
    rw [hblk_app A_p.entries p.2.1 (F_abs p.1) p.2.2 hl]; grind
  -- Match `Ω_fin.abs` and `Ω.abs` pointwise by `id` via `hΩ_fin_ids`
  have houter_fa : ∃ A_o, Ω.findAbs? outerId = some A_o ∧ A_o.entries[idx]? = some (.loanMut ℓ ty_in) := by
    dsimp only [SymLoanTarget.read?] at houter_loan
    cases hfa : Ω.findAbs? outerId with
    | none => simp [hfa] at houter_loan
    | some A_o =>
      rw [hfa] at houter_loan
      cases he : A_o.entries[idx]? with
      | none => simp [he] at houter_loan
      | some e =>
        rw [he] at houter_loan; cases e with
        | loanMut ℓ' ty' =>
          simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.bind_some, Option.some.injEq, SymVal.loanMut.injEq] at houter_loan
          obtain ⟨rfl, rfl⟩ := houter_loan; exact ⟨A_o, rfl, he⟩
        | _ => simp [AbsProjEntry.loanVal?] at houter_loan
  obtain ⟨A_o, hfa_o, hget_o⟩ := houter_fa
  have hAo_mem : A_o ∈ Ω.abs := List.mem_of_find?_eq_some hfa_o
  have hAo_id : A_o.id = outerId := os_findAbs?_id hfa_o
  have hdiff_id : ∀ B ∈ Ω_fin.abs, ∀ A ∈ Ω.abs, B.id = A.id →
      blockSum B.entries (F_abs' B.id) - blockSum A.entries (F_abs A.id) =
        (if A.id == outerId then blockSum outerEs fs_out else 0) +
        (pipes.map fun p => if p.1 == A.id then blockSum p.2.1 p.2.2 else 0).sum := by
    intro B hB A hA hid
    have hfin_B : Ω_fin.findAbs? A.id = some B := hid ▸ sp_list_mem_find?_of_id hnd_fin hB
    have h_A : Ω.findAbs? A.id = some A := sp_list_mem_find?_of_id hnd hA
    by_cases hao : A.id = outerId
    · subst hao; have hA_eq : A = A_o := by rw [hAo_id, hfa_o] at h_A; injection h_A
      subst hA_eq; have hB_f := hΩ_fin_outer A_o hfa_o; rw [hAo_id, hfin_B] at hB_f; injection hB_f with rfl
      dsimp only; rw [← hid, hAo_id, hF_outer]
      have hlen_o : A_o.entries.length = (F_abs outerId).length := hAo_id ▸ hF_len A_o hAo_mem
      rw [hblk_outer A_o.entries (F_abs outerId) hget_o hlen_o]
      have h0 : (pipes.map fun p => if p.1 == outerId then blockSum p.2.1 p.2.2 else 0).sum = 0 :=
        hzero_list_sum pipes _ fun p hp => by simp [beq_false_of_ne (hpipes_ne p hp).symm]
      simp [h0]
    · simp only [beq_false_of_ne hao, Bool.false_eq_true, ↓reduceIte, Rat.zero_add]
      cases hfind : pipes.find? (fun p => p.1 == A.id) with
      | none =>
        have hnot : ∀ p ∈ pipes, A.id ≠ p.1 := fun p hp heq => by
          have hf := List.find?_eq_none.mp hfind p hp; simp [heq] at hf
        have hfin_eq := hΩ_fin_other A.id hao hnot
        rw [hfin_B, h_A] at hfin_eq; injection hfin_eq with rfl
        rw [← hid, hF_other A.id hao hnot]
        have h0 : (pipes.map fun p => if p.1 == A.id then blockSum p.2.1 p.2.2 else 0).sum = 0 :=
          hzero_list_sum pipes _ fun p hp => by simp [beq_false_of_ne (hnot p hp).symm]
        rw [h0]; grind
      | some p =>
        have hp_mem := sp_list_mem_find? hfind
        have hpid : p.1 = A.id := beq_iff_eq.mp (List.find?_some hfind)
        have hfin_eq := hΩ_fin_pipe p hp_mem A (hpid.symm ▸ h_A)
        rw [hpid, hfin_B] at hfin_eq; injection hfin_eq with rfl
        dsimp only; rw [← hid, ← hpid, hF_pipes p hp_mem]
        rw [hblk_app A.entries p.2.1 (F_abs p.1) p.2.2 (hpid ▸ hF_len A hA)]
        have hsum_hit : (pipes.map fun q => if q.1 == p.1 then blockSum q.2.1 q.2.2 else 0).sum =
            blockSum p.2.1 p.2.2 := by
          obtain ⟨q1, q2, hsp_q⟩ := List.append_of_mem hp_mem
          have hnd_q := hpipes_nd; rw [hsp_q, List.map_append, List.map_cons] at hnd_q
          have hpm := List.perm_middle.nodup_iff.mp hnd_q
          have hnin : ∀ z ∈ q1 ++ q2, z.1 ≠ p.1 := fun z hz he =>
            (List.nodup_cons.mp hpm).1 (he ▸ List.mem_map_of_mem hz)
          rw [hsp_q, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
            beq_self_eq_true, ↓reduceIte,
            hzero_list_sum q1 _ (fun z hz => by simp [beq_false_of_ne (hnin z (List.mem_append_left _ hz))]),
            hzero_list_sum q2 _ (fun z hz => by simp [beq_false_of_ne (hnin z (List.mem_append_right _ hz))])]
          grind
        rw [hpid, hsum_hit]; grind
  have hsum_diff : ∀ (bs as : List RegionAbs), bs.map RegionAbs.id = as.map RegionAbs.id →
      (∀ b ∈ bs, ∀ a ∈ as, b.id = a.id →
        blockSum b.entries (F_abs' b.id) - blockSum a.entries (F_abs a.id) =
          (if a.id == outerId then blockSum outerEs fs_out else 0) +
          (pipes.map fun p => if p.1 == a.id then blockSum p.2.1 p.2.2 else 0).sum) →
      (bs.map fun B => blockSum B.entries (F_abs' B.id)).sum - (as.map fun A => blockSum A.entries (F_abs A.id)).sum =
      (as.map fun A => (if A.id == outerId then blockSum outerEs fs_out else 0) +
        (pipes.map fun p => if p.1 == A.id then blockSum p.2.1 p.2.2 else 0).sum).sum := by
    intro bs; induction bs with
    | nil => intro as heq _; cases as with | nil => simp | cons _ _ => simp at heq
    | cons b bs ih =>
      intro as heq hd; cases as with | nil => simp at heq | cons a as =>
        simp only [List.map_cons, List.cons.injEq] at heq
        have hhd := hd b (.head _) a (.head _) heq.1
        have htl := ih as heq.2 fun x hx y hy => hd x (.tail _ hx) y (.tail _ hy)
        simp only [List.map_cons, List.sum_cons]; grind
  have hsum_ind : (Ω.abs.map fun A => if A.id == outerId then blockSum outerEs fs_out else 0).sum =
      blockSum outerEs fs_out := by
    obtain ⟨q1, q2, hsp_o⟩ := List.append_of_mem hAo_mem
    have hnd_o := hnd; rw [hsp_o, List.map_append, List.map_cons] at hnd_o
    have hpm := List.perm_middle.nodup_iff.mp hnd_o
    have hnin : ∀ z ∈ q1 ++ q2, z.id ≠ outerId := fun z hz he =>
      (List.nodup_cons.mp hpm).1 (hAo_id ▸ he ▸ List.mem_map_of_mem hz)
    rw [hsp_o, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      hAo_id, beq_self_eq_true, ↓reduceIte,
      hzero_list_sum q1 _ (fun z hz => by simp [beq_false_of_ne (hnin z (List.mem_append_left _ hz))]),
      hzero_list_sum q2 _ (fun z hz => by simp [beq_false_of_ne (hnin z (List.mem_append_right _ hz))])]
    grind
  have hsum_p_swap : (Ω.abs.map fun A => (pipes.map fun p => if p.1 == A.id then blockSum p.2.1 p.2.2 else 0).sum).sum =
      (pipes.map fun p => blockSum p.2.1 p.2.2).sum := by
    have hgen : ∀ (ps : List (AbsId × List AbsProjEntry × List AbsEntryFrac)),
        (∀ p ∈ ps, p.1 ∈ Ω.abs.map RegionAbs.id) →
        (Ω.abs.map fun A => (ps.map fun p => if p.1 == A.id then blockSum p.2.1 p.2.2 else 0).sum).sum =
        (ps.map fun p => blockSum p.2.1 p.2.2).sum := by
      intro ps hps; induction ps with
      | nil => simp [hzero_list_sum]
      | cons p ps ihp =>
        have hmem_id := hps p (.head _)
        rw [List.mem_map] at hmem_id; rcases hmem_id with ⟨A_p, hAp_m, hAp_id⟩
        obtain ⟨q1, q2, hsp_p⟩ := List.append_of_mem hAp_m
        have hnd_p := hnd; rw [hsp_p, List.map_append, List.map_cons] at hnd_p
        have hpm := List.perm_middle.nodup_iff.mp hnd_p
        have hnin : ∀ z ∈ q1 ++ q2, p.1 ≠ z.id := fun z hz he =>
          (List.nodup_cons.mp hpm).1 (hAp_id ▸ he ▸ List.mem_map_of_mem hz)
        have hadd : (Ω.abs.map fun A => (if p.1 == A.id then blockSum p.2.1 p.2.2 else 0) +
            (ps.map fun q => if q.1 == A.id then blockSum q.2.1 q.2.2 else 0).sum).sum =
            (Ω.abs.map fun A => if p.1 == A.id then blockSum p.2.1 p.2.2 else 0).sum +
            (Ω.abs.map fun A => (ps.map fun q => if q.1 == A.id then blockSum q.2.1 q.2.2 else 0).sum).sum := by
          clear hps hnd hnd_p hpm hnin hsp_p hAp_m hAp_id ihp
          induction Ω.abs with | nil => simp | cons _ _ ih => simp [ih]; grind
        simp only [List.map_cons, List.sum_cons] at hadd ⊢
        rw [hadd, ihp fun q hq => hps q (.tail _ hq)]
        rw [hsp_p, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hAp_id, beq_self_eq_true, ↓reduceIte,
          hzero_list_sum q1 _ (fun z hz => by simp [beq_false_of_ne (hnin z (List.mem_append_left _ hz))]),
          hzero_list_sum q2 _ (fun z hz => by simp [beq_false_of_ne (hnin z (List.mem_append_right _ hz))])]
        grind
    exact hgen pipes fun p hp =>
      let ⟨A_p, hAp⟩ := hpipe_ex p hp
      List.mem_map.mpr ⟨A_p, List.mem_of_find?_eq_some hAp, os_findAbs?_id hAp⟩
  have hd := hsum_diff Ω_fin.abs Ω.abs hΩ_fin_ids hdiff_id
  rw [hsum_add Ω.abs, hsum_ind, hsum_p_swap] at hd
  grind

/-- Remap `CallShrWandsBag` active parked entries on `outerId` when `A_o.entries[idx]?` is
    replaced by `outerEs` (`p.idx > idx ↦ p.idx - 1 + outerEs.length`), preserving `inv` and
    `cancelledFracSym` definitionally. -/
def spRemapBag {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (outerId : AbsId) (idx newLen : Nat) :
    CallShrWandsBag T GF Eff pc S L γt :=
  { bag with
    wands := bag.wands.map fun w =>
      { w with
        parkedIn := w.parkedIn.map fun p =>
          if !p.isCancelled && (p.aid == outerId) && (idx < p.idx) then
            { p with idx := p.idx - 1 + newLen }
          else p
        hinTokens := by
          have hmap : (w.parkedIn.map fun p =>
              if !p.isCancelled && (p.aid == outerId) && (idx < p.idx) then
                { p with idx := p.idx - 1 + newLen }
              else p).map (fun p => (p.ℓ_in, p.q_in)) =
              w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
            rw [List.map_map]; apply List.map_congr_left; intro p _
            dsimp only [Function.comp_def]; split <;> rfl
          rw [hmap]; exact w.hinTokens } }

theorem spRemapBag_inv {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (outerId : AbsId) (idx newLen : Nat) :
    (spRemapBag bag outerId idx newLen).inv ⊣⊢@{IProp GF} bag.inv := by
  unfold CallShrWandsBag.inv spRemapBag; dsimp only
  refine BI.sep_congr ?_ .rfl
  rw [BigSepL.bigSepL_map]
  exact ⟨BigSepL.bigSepL_mono (fun {_} {_} _ => .rfl), BigSepL.bigSepL_mono (fun {_} {_} _ => .rfl)⟩

theorem spRemapBag_cancelledFracSym {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (outerId : AbsId) (idx newLen : Nat) (ℓ_root : LLBC.Loan) :
    (spRemapBag bag outerId idx newLen).cancelledFracSym ℓ_root = bag.cancelledFracSym ℓ_root := by
  unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs spRemapBag; dsimp only
  congr 1; induction bag.wands with | nil => rfl | cons w ws ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
    rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]; split <;> rfl

theorem spRemapBag_symBFreeCoherent {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Γ_symB Γ_symB_free : SymBValEnv} {bag : CallShrWandsBag T GF Eff pc S L γt}
    (h : CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free bag) (outerId : AbsId) (idx newLen : Nat) :
    CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free (spRemapBag bag outerId idx newLen) := h

theorem spRemapBag_fAbsFreeCoherent {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω Ω_fin : SymState} {F_abs F_abs_free F_abs' F_abs_free' : AbsId → List AbsEntryFrac}
    {bag : CallShrWandsBag T GF Eff pc S L γt}
    {outerId : AbsId} {idx : Nat} {ℓ : LLBC.Loan} {ty_in : SymTy}
    {outerEs : List AbsProjEntry} {fs_out : List AbsEntryFrac}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    (hcoh : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag)
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (hloans_sub : ∀ ℓ' ∈ Ω_fin.allLoans, ℓ' ∈ Ω.allLoans)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hout_len : outerEs.length = fs_out.length)
    (hp_len : ∀ p ∈ pipes, p.2.1.length = p.2.2.length)
    (hnp_out : ∀ f ∈ fs_out, f ≠ .parked)
    (hnp_pipes : ∀ p ∈ pipes, ∀ f ∈ p.2.2, f ≠ .parked)
    (hpipes_nd : (pipes.map Prod.fst).Nodup) (hpipes_ne : ∀ p ∈ pipes, outerId ≠ p.1)
    (hpipe_ex : ∀ p ∈ pipes, ∃ A_p, Ω.findAbs? p.1 = some A_p)
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
    (hF_outer : F_abs' outerId = (F_abs outerId).take idx ++ fs_out ++ (F_abs outerId).drop (idx + 1))
    (hF_pipes : ∀ p ∈ pipes, F_abs' p.1 = F_abs p.1 ++ p.2.2)
    (hF_other : ∀ bid, bid ≠ outerId → (∀ p ∈ pipes, bid ≠ p.1) → F_abs' bid = F_abs bid)
    (hFf_outer : F_abs_free' outerId = (F_abs_free outerId).take idx ++ fs_out ++ (F_abs_free outerId).drop (idx + 1))
    (hFf_pipes : ∀ p ∈ pipes, F_abs_free' p.1 = F_abs_free p.1 ++ p.2.2)
    (hFf_other : ∀ bid, bid ≠ outerId → (∀ p ∈ pipes, bid ≠ p.1) → F_abs_free' bid = F_abs_free bid) :
    CallShrWandsBag.fAbsFreeCoherent Ω_fin F_abs' F_abs_free' (spRemapBag bag outerId idx outerEs.length) := by
  have houter_fa : ∃ A_o, Ω.findAbs? outerId = some A_o ∧ A_o.entries[idx]? = some (.loanMut ℓ ty_in) := by
    dsimp only [SymLoanTarget.read?] at houter_loan
    cases hfa : Ω.findAbs? outerId with
    | none => simp [hfa] at houter_loan
    | some A_o =>
      rw [hfa] at houter_loan
      cases he : A_o.entries[idx]? with
      | none => simp [he] at houter_loan
      | some e =>
        rw [he] at houter_loan; cases e with
        | loanMut ℓ' ty' =>
          simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.bind_some, Option.some.injEq, SymVal.loanMut.injEq] at houter_loan
          obtain ⟨rfl, rfl⟩ := houter_loan; exact ⟨A_o, rfl, he⟩
        | _ => simp [AbsProjEntry.loanVal?] at houter_loan
  obtain ⟨A_o, hfa_o, hget_o⟩ := houter_fa
  have hAo_mem : A_o ∈ Ω.abs := List.mem_of_find?_eq_some hfa_o
  have hAo_id : A_o.id = outerId := os_findAbs?_id hfa_o
  have hlt_o : idx < A_o.entries.length := (List.getElem?_eq_some_iff.mp hget_o).1
  have hnd_fin : (Ω_fin.abs.map RegionAbs.id).Nodup := hΩ_fin_ids ▸ hnd
  obtain ⟨hp_in, hrel, hfr_abs, hwl⟩ := hcoh
  have hidx_ne : ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, p.isCancelled = false → p.aid = outerId → p.idx ≠ idx := by
    intro w hw p hp hnc ha heq
    obtain ⟨A, hA, hAid, ty_s, hget_p⟩ := hp_in w hw p hp hnc
    have hA_eq : A = A_o := by
      have h1 := sp_list_mem_find?_of_id hnd hA; rw [hAid, ← hAo_id, sp_list_mem_find?_of_id hnd hAo_mem] at h1
      cases h1; rfl
    subst hA_eq; rw [heq, hget_o] at hget_p; cases hget_p
  have hmap_idx_lt : ∀ {n : Nat} {es : List AbsProjEntry}, idx < es.length → n < es.length → n ≠ idx →
      (es.take idx ++ outerEs ++ es.drop (idx + 1))[if idx < n then n - 1 + outerEs.length else n]? = es[n]? := by
    intro n es hlt hn hne; by_cases hlt_n : idx < n
    · simp only [hlt_n, ↓reduceIte, List.append_assoc, List.getElem?_append_right (by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]; omega)]
      have hsub : n - 1 + outerEs.length - (es.take idx).length = outerEs.length + (n - idx - 1) := by
        simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]; omega
      rw [hsub, List.getElem?_append_right (by omega), show outerEs.length + (n - idx - 1) - outerEs.length = n - idx - 1 by omega,
        List.getElem?_drop, show idx + 1 + (n - idx - 1) = n by omega]
    · have hlt2 : n < idx := by omega
      simp only [hlt_n, ↓reduceIte, List.append_assoc, List.getElem?_append_left (by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt), hlt2])]
      rw [List.getElem?_take_of_lt hlt2]
  have hmap_frac_lt : ∀ {n : Nat} {fs : List AbsEntryFrac}, fs.length = A_o.entries.length → n < A_o.entries.length → n ≠ idx →
      (fs.take idx ++ fs_out ++ fs.drop (idx + 1))[if idx < n then n - 1 + outerEs.length else n]? = fs[n]? := by
    intro n fs hlen hn hne
    have hlt_f : idx < fs.length := hlen ▸ hlt_o
    by_cases hlt_n : idx < n
    · simp only [hlt_n, ↓reduceIte, List.append_assoc, List.getElem?_append_right (by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt_f)]; omega)]
      have hsub : n - 1 + outerEs.length - (fs.take idx).length = fs_out.length + (n - idx - 1) := by
        rw [hout_len]; simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt_f)]; omega
      rw [hsub, List.getElem?_append_right (by omega), show fs_out.length + (n - idx - 1) - fs_out.length = n - idx - 1 by omega,
        List.getElem?_drop, show idx + 1 + (n - idx - 1) = n by omega]
    · have hlt2 : n < idx := by omega
      simp only [hlt_n, ↓reduceIte, List.append_assoc, List.getElem?_append_left (by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt_f), hlt2])]
      rw [List.getElem?_take_of_lt hlt2]
  have hpark_eq_outer : ∀ j : Nat, j < A_o.entries.length → j ≠ idx →
      (spRemapBag bag outerId idx outerEs.length).parkedActiveFracAt outerId
        (if idx < j then j - 1 + outerEs.length else j) = bag.parkedActiveFracAt outerId j := by
    intro j hj hne
    dsimp only [CallShrWandsBag.parkedActiveFracAt, spRemapBag]
    have hflat : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt)),
        (∀ w ∈ ws, w ∈ bag.wands) →
        (ws.flatMap fun w => (w.parkedIn.map fun p =>
          if !p.isCancelled && (p.aid == outerId) && (idx < p.idx) then { p with idx := p.idx - 1 + outerEs.length } else p).map fun p =>
            if !p.isCancelled && (p.aid == outerId) && (p.idx == if idx < j then j - 1 + outerEs.length else j) then p.q_in.val else (0 : Rat)) =
        (ws.flatMap fun w => w.parkedIn.map fun p =>
          if !p.isCancelled && (p.aid == outerId) && (p.idx == j) then p.q_in.val else (0 : Rat)) := by
      intro ws hsub; induction ws with | nil => rfl | cons w ws ih =>
        simp only [List.flatMap_cons, List.map_map, Function.comp_def, ih fun u hu => hsub u (.tail _ hu)]
        congr 1; apply List.map_congr_left; intro p hp
        have hw := hsub w (.head _)
        cases hc : p.isCancelled <;> simp only [hc, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        by_cases ha : p.aid = outerId
        · have hne_p : p.idx ≠ idx := hidx_ne w hw p hp hc ha
          simp only [ha, beq_self_eq_true, Bool.true_and]
          by_cases hp_gt : idx < p.idx <;> by_cases hj_gt : idx < j <;> simp only [hp_gt, hj_gt, ↓reduceIte]
          · simp [show (p.idx - 1 + outerEs.length == j - 1 + outerEs.length) = (p.idx == j) by
              apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega]
          · have hneq1 : p.idx - 1 + outerEs.length ≠ j := by
              by_cases h0 : outerEs.length = 0 <;> omega
            have hneq2 : p.idx ≠ j := by omega
            simp [beq_false_of_ne hneq1, beq_false_of_ne hneq2]
          · have hlt_p : p.idx < idx := by omega
            have hneq1 : p.idx ≠ j - 1 + outerEs.length := by omega
            have hneq2 : p.idx ≠ j := by omega
            simp [beq_false_of_ne hneq1, beq_false_of_ne hneq2]
          · rfl
        · simp [beq_false_of_ne ha]
    rw [List.flatMap_map]; dsimp only [Function.comp_def]; rw [hflat bag.wands fun _ h => h]
  have hpark_zero_outer_mid : ∀ k : Nat, idx ≤ k → k < idx + outerEs.length →
      (spRemapBag bag outerId idx outerEs.length).parkedActiveFracAt outerId k = 0 ∧
      ∀ w ∈ (spRemapBag bag outerId idx outerEs.length).wands, ∀ p ∈ w.parkedIn,
        p.isCancelled = false → p.aid = outerId → p.idx ≠ k := by
    intro k hk1 hk2
    have hno : ∀ w ∈ (spRemapBag bag outerId idx outerEs.length).wands, ∀ p ∈ w.parkedIn,
        p.isCancelled = false → p.aid = outerId → p.idx ≠ k := by
      intro w hw p hp hnc ha heq
      dsimp only [spRemapBag] at hw; rw [List.mem_map] at hw; rcases hw with ⟨w₀, hw₀, rfl⟩
      dsimp only at hp; rw [List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
      by_cases hcond : (!p₀.isCancelled && (p₀.aid == outerId) && (idx < p₀.idx)) = true
      · simp only [hcond, ↓reduceIte] at hnc ha heq
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond; omega
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hnc ha heq
        have hne₀ := hidx_ne w₀ hw₀ p₀ hp₀ hnc ha
        have hle : p₀.idx < idx := by
          apply Classical.byContradiction; intro hnot
          have hgt : idx < p₀.idx := by omega
          exact hcond (by simp [hnc, ha, hgt])
        omega
    refine ⟨?_, hno⟩
    dsimp only [CallShrWandsBag.parkedActiveFracAt]
    have h0 : ∀ w ∈ (spRemapBag bag outerId idx outerEs.length).wands,
        (w.parkedIn.map fun p => if !p.isCancelled && (p.aid == outerId) && (p.idx == k) then p.q_in.val else (0 : Rat)).sum = 0 := by
      intro w hw; induction w.parkedIn with | nil => rfl | cons p ps ihp =>
        simp only [List.map_cons, List.sum_cons, ihp fun q hq => by
          intro h1 h2; exfalso; exact hno w hw q (.tail _ hq) h1 h2 rfl]
        by_cases hc : p.isCancelled = false <;> by_cases ha : p.aid = outerId
        · simp [hc, ha, beq_false_of_ne (hno w hw p (.head _) hc ha)]
        · simp [hc, beq_false_of_ne ha]
        · simp [show p.isCancelled = true by cases p.isCancelled <;> simp_all]
        · simp [show p.isCancelled = true by cases p.isCancelled <;> simp_all]
    clear hrel hfr_abs hwl hp_in hAo_mem hAo_id hfa_o hget_o
    induction (spRemapBag bag outerId idx outerEs.length).wands with
    | nil => rfl
    | cons w ws ih => simp [List.flatMap_cons, List.sum_append, h0 w (.head _), ih fun u hu => h0 u (.tail _ hu)]
  have hpark_eq_ne : ∀ aid, aid ≠ outerId → ∀ j : Nat,
      (spRemapBag bag outerId idx outerEs.length).parkedActiveFracAt aid j = bag.parkedActiveFracAt aid j := by
    intro aid hne j; dsimp only [CallShrWandsBag.parkedActiveFracAt, spRemapBag]
    rw [List.flatMap_map]; congr 1; apply List.flatMap_congr_left; intro w _
    rw [List.map_map]; apply List.map_congr_left; intro p _
    dsimp only [Function.comp_def]; by_cases ha : p.aid = outerId
    · have hne2 : (p.aid == aid) = false := beq_false_of_ne (ha ▸ hne.symm)
      split <;> simp [ha, hne2]
    · simp [beq_false_of_ne ha]
  have hmem_loanShr_pres : ∀ aid ℓ₀ sn₀,
      (∃ A ∈ Ω.abs, A.id = aid ∧ AbsProjEntry.loanShr ℓ₀ sn₀ ∈ A.entries) →
      (∃ A ∈ Ω_fin.abs, A.id = aid ∧ AbsProjEntry.loanShr ℓ₀ sn₀ ∈ A.entries) := by
    rintro aid ℓ₀ sn₀ ⟨A, hA, rfl, hmem⟩
    have hfa := sp_list_mem_find?_of_id hnd hA
    by_cases hao : A.id = outerId
    · have hB := hΩ_fin_outer A (hao ▸ hfa)
      obtain ⟨B, hB_m, hB_id⟩ := List.exists_of_mem_find?_eq_some (hΩ_fin_outer A (hao ▸ hfa))
      refine ⟨{ A with entries := A.entries.take idx ++ outerEs ++ A.entries.drop (idx + 1) },
        List.mem_of_find?_eq_some hB, rfl, ?_⟩
      have hA_eq : A = A_o := by rw [hao, hfa_o] at hfa; injection hfa
      subst hA_eq
      have hsplit : A_o.entries = A_o.entries.take idx ++ [.loanMut ℓ ty_in] ++ A_o.entries.drop (idx + 1) := by
        have h1 := List.take_append_drop idx A_o.entries
        have h2 : A_o.entries.drop idx = .loanMut ℓ ty_in :: A_o.entries.drop (idx + 1) := by
          rw [List.drop_eq_getElem_cons hlt_o, (List.getElem?_eq_some_iff.mp hget_o).2]
        rw [h2] at h1; simpa [List.append_assoc] using h1.symm
      rw [hsplit, List.mem_append, List.mem_append] at hmem
      simp only [List.mem_append]
      rcases hmem with (h1 | h2) | h3
      · exact Or.inl (Or.inl h1)
      · simp at h2
      · exact Or.inr h3
    · cases hfp : pipes.find? (fun p => p.1 == A.id) with
      | none =>
        have hnot : ∀ p ∈ pipes, A.id ≠ p.1 := fun p hp he => by
          have hf := List.find?_eq_none.mp hfp p hp; simp [he] at hf
        exact ⟨A, List.mem_of_find?_eq_some ((hΩ_fin_other A.id hao hnot).trans hfa), rfl, hmem⟩
      | some p =>
        have hp_m := sp_list_mem_find? hfp
        have hpid : p.1 = A.id := beq_iff_eq.mp (List.find?_some hfp)
        exact ⟨{ A with entries := A.entries ++ p.2.1 },
          List.mem_of_find?_eq_some (hpid ▸ hΩ_fin_pipe p hp_m A (hpid.symm ▸ hfa)), rfl, List.mem_append_left _ hmem⟩
  have hwl_trans : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt),
      CallShrWandsBag.WandListWf Ω ws bag.relays →
      CallShrWandsBag.WandListWf Ω_fin (ws.map fun w =>
        { w with
          parkedIn := w.parkedIn.map fun p =>
            if !p.isCancelled && (p.aid == outerId) && (idx < p.idx) then { p with idx := p.idx - 1 + outerEs.length } else p
          hinTokens := by
            have hm : (w.parkedIn.map fun p =>
                if !p.isCancelled && (p.aid == outerId) && (idx < p.idx) then { p with idx := p.idx - 1 + outerEs.length } else p).map
                  (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
              rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]; split <;> rfl
            rw [hm]; exact w.hinTokens }) bag.relays := by
    intro ws hwf_w; induction ws with
    | nil => trivial
    | cons w ws ih =>
      refine ⟨hwf_w.1, fun p hp w' hw' => ?_, fun p hp => ?_, fun p hp hnc => ?_, fun p hp hnc => ?_,
        hwf_w.2.2.2.2.2.1, hwf_w.2.2.2.2.2.2.1, fun p hp hnc => ?_, ih hwf_w.2.2.2.2.2.2.2.2⟩
      · rw [List.mem_map] at hw'; rcases hw' with ⟨u, hu, rfl⟩; exact hwf_w.2.1 p hp u hu
      · refine ⟨fun q hq => ?_, fun w' hw' q hq => ?_⟩
        · rw [List.mem_map] at hq; rcases hq with ⟨q₀, hq₀, rfl⟩
          have hq_l : (if !q₀.isCancelled && (q₀.aid == outerId) && (idx < q₀.idx) then { q₀ with idx := q₀.idx - 1 + outerEs.length } else q₀).ℓ_in = q₀.ℓ_in := by
            split <;> rfl
          rw [hq_l]; exact (hwf_w.2.2.1 p hp).1 q₀ hq₀
        · rw [List.mem_map] at hw'; rcases hw' with ⟨u, hu, rfl⟩
          rw [List.mem_map] at hq; rcases hq with ⟨q₀, hq₀, rfl⟩
          have hq_l : (if !q₀.isCancelled && (q₀.aid == outerId) && (idx < q₀.idx) then { q₀ with idx := q₀.idx - 1 + outerEs.length } else q₀).ℓ_in = q₀.ℓ_in := by
            split <;> rfl
          rw [hq_l]; exact (hwf_w.2.2.1 p hp).2 u hu q₀ hq₀
      · rw [List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
        by_cases hcond : (!p₀.isCancelled && (p₀.aid == outerId) && (idx < p₀.idx)) = true
        · simp only [hcond, ↓reduceIte] at hnc ⊢; exact hwf_w.2.2.2.1 p₀ hp₀ hnc
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hnc ⊢; exact hwf_w.2.2.2.1 p₀ hp₀ hnc
      · rw [List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
        have hpk_fields : (if !p₀.isCancelled && (p₀.aid == outerId) && (idx < p₀.idx) then { p₀ with idx := p₀.idx - 1 + outerEs.length } else p₀).isCancelled = p₀.isCancelled ∧
            (if !p₀.isCancelled && (p₀.aid == outerId) && (idx < p₀.idx) then { p₀ with idx := p₀.idx - 1 + outerEs.length } else p₀).ℓ_in = p₀.ℓ_in := by
          split <;> exact ⟨rfl, rfl⟩
        rw [hpk_fields.1] at hnc; rw [hpk_fields.2]
        refine ⟨(hwf_w.2.2.2.2.1 p₀ hp₀ hnc).1.elim (fun h => Or.inl (hmem_loanShr_pres w.ownerAid p₀.ℓ_in _ h)) Or.inr, ?_⟩
        intro w' hw' pr hpr hpr_nc heq
        rw [List.mem_map] at hw'; rcases hw' with ⟨u, hu, rfl⟩
        exact (hwf_w.2.2.2.2.1 p₀ hp₀ hnc).2 u hu pr hpr hpr_nc heq
      · exact (hwf_w.2.2.2.2.2.2.2.1 p hp hnc).elim (fun h => Or.inl (hmem_loanShr_pres w.ownerAid p.1 _ h)) Or.inr
  refine ⟨?_, ⟨hrel.1, fun r hr => ?_⟩, fun A hA => ?_, hwl_trans bag.wands hwl⟩
  · intro w hw p hp hnc
    dsimp only [spRemapBag] at hw; rw [List.mem_map] at hw; rcases hw with ⟨w₀, hw₀, rfl⟩
    dsimp only at hp; rw [List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
    have hnc₀ : p₀.isCancelled = false := by
      by_cases hcond : (!p₀.isCancelled && (p₀.aid == outerId) && (idx < p₀.idx)) = true <;> simp_all
    obtain ⟨A, hA, rfl, ty_s, hget_p⟩ := hp_in w₀ hw₀ p₀ hp₀ hnc₀
    have hfa := sp_list_mem_find?_of_id hnd hA
    by_cases hao : A.id = outerId
    · have hA_eq : A = A_o := by rw [hao, hfa_o] at hfa; injection hfa
      subst hA_eq; have hne_o := hidx_ne w₀ hw₀ p₀ hp₀ hnc₀ hao
      have hlt_p : p₀.idx < A_o.entries.length := (List.getElem?_eq_some_iff.mp hget_p).1
      have hcond_eq : (!p₀.isCancelled && (A_o.id == outerId) && (idx < p₀.idx)) = (idx < p₀.idx) := by
        simp [hnc₀, hao]
      refine ⟨{ A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) },
        List.mem_of_find?_eq_some (hΩ_fin_outer A_o hfa_o), by simp [hcond_eq, hao], ty_s, ?_⟩
      simp only [hcond_eq]; split
      · simp only [hao, hmap_idx_lt hlt_o hlt_p hne_o]; rw [if_pos ‹idx < p₀.idx›] at hget_p ⊢; exact hget_p
      · simp only [hao, hmap_idx_lt hlt_o hlt_p hne_o]; simp only [if_neg ‹¬ idx < p₀.idx›]; exact hget_p
    · have hcond_f : (!p₀.isCancelled && (A.id == outerId) && (idx < p₀.idx)) = false := by simp [beq_false_of_ne hao]
      simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
      cases hfp : pipes.find? (fun q => q.1 == A.id) with
      | none =>
        have hnot : ∀ q ∈ pipes, A.id ≠ q.1 := fun q hq he => by
          have hf := List.find?_eq_none.mp hfp q hq; simp [he] at hf
        exact ⟨A, List.mem_of_find?_eq_some ((hΩ_fin_other A.id hao hnot).trans hfa), rfl, ty_s, hget_p⟩
      | some q =>
        have hq_m := sp_list_mem_find? hfp
        have hqid : q.1 = A.id := beq_iff_eq.mp (List.find?_some hfp)
        refine ⟨{ A with entries := A.entries ++ q.2.1 },
          List.mem_of_find?_eq_some (hqid ▸ hΩ_fin_pipe q hq_m A (hqid.symm ▸ hfa)), rfl, ty_s, ?_⟩
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hget_p).1]; exact hget_p
  · obtain ⟨hnot_l, hsum_r⟩ := hrel.2 r hr
    refine ⟨fun hm => hnot_l (hloans_sub r.ℓ_root ((mem_allLoans_iff_containsLoan Ω_fin r.ℓ_root).mpr hm)), ?_⟩
    rw [spRemapBag_cancelledFracSym]; exact hsum_r
  · have hfin_B := sp_list_mem_find?_of_id hnd_fin hA
    by_cases hao : A.id = outerId
    · have hA_eq : A = { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) } := by
        rw [hao, hΩ_fin_outer A_o hfa_o] at hfin_B; injection hfin_B
      subst hA_eq
      obtain ⟨hnp_o, hlen_F, hlen_Ff, hidx_o⟩ := hfr_abs A_o hAo_mem
      rw [hAo_id] at hlen_F hlen_Ff hidx_o
      have hlt_Fo : idx < (F_abs outerId).length := hlen_F ▸ hlt_o
      have hlt_Ffo : idx < (F_abs_free outerId).length := hlen_Ff ▸ hlt_o
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hAo_id, hF_outer]; intro f hf
        simp only [List.mem_append] at hf
        rcases hf with (h1 | h2) | h3
        · exact hnp_o f (List.take_subset idx _ h1)
        · exact hnp_out f h2
        · exact hnp_o f (List.drop_subset (idx + 1) _ h3)
      · rw [hAo_id, hF_outer]
        simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt_o), Nat.min_eq_left (Nat.le_of_lt hlt_Fo),
          hlen_F, hout_len]
      · rw [hAo_id, hFf_outer]
        simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt_o), Nat.min_eq_left (Nat.le_of_lt hlt_Ffo),
          hlen_Ff, hout_len]
      · intro j e hj
        rw [hAo_id, hF_outer, hFf_outer]
        by_cases hj1 : j < idx
        · have hj_lt : j < A_o.entries.length := by omega
          have hget_j : (A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1))[j]? = A_o.entries[j]? := by
            simpa [hj1] using (hmap_idx_lt (n := j) hlt_o hj_lt (by omega))
          have hj_e : e ∈ A_o.entries[j]? := by rw [← hget_j]; exact hj
          have hFj : ((F_abs outerId).take idx ++ fs_out ++ (F_abs outerId).drop (idx + 1))[j]? = (F_abs outerId)[j]? := by
            simpa [hj1] using (hmap_frac_lt (n := j) hlen_F.symm hj_lt (by omega))
          have hFfj : ((F_abs_free outerId).take idx ++ fs_out ++ (F_abs_free outerId).drop (idx + 1))[j]? = (F_abs_free outerId)[j]? := by
            simpa [hj1] using (hmap_frac_lt (n := j) hlen_Ff.symm hj_lt (by omega))
          cases e with
          | borrowShr ℓ_in _ =>
            have hpk_j := hpark_eq_outer j hj_lt (by omega)
            simp only [show ¬ idx < j by omega, ↓reduceIte] at hpk_j
            obtain ⟨hw_old, hdisj⟩ := hidx_o j (.borrowShr ℓ_in _) hj_e
            refine ⟨fun w hw p hp hnc ha hpi => ?_, ?_⟩
            · dsimp only [spRemapBag] at hw; rw [List.mem_map] at hw; rcases hw with ⟨w₀, hw₀, rfl⟩
              dsimp only at hp; rw [List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
              by_cases hc : (!p₀.isCancelled && (p₀.aid == outerId) && (idx < p₀.idx)) = true
              · simp only [hc, ↓reduceIte] at hnc ha hpi
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc; omega
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hnc ha hpi
                exact hw_old w₀ hw₀ p₀ hp₀ hnc ha hpi
            · simpa only [hpk_j, hFj, hFfj] using hdisj
          | _ =>
            have heq_j := hidx_o j e hj_e; simpa only [hFj, hFfj] using heq_j
        · by_cases hj2 : j < idx + outerEs.length
          · have hlt_take : (A_o.entries.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hlt_o)
            have hlt_ftake : ((F_abs outerId).take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hlt_Fo)
            have hlt_fftake : ((F_abs_free outerId).take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hlt_Ffo)
            have hj_le : idx ≤ j := by omega
            have hge_idx : (A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1))[j]? = outerEs[j - idx]? := by
              rw [List.append_assoc, List.getElem?_append_right (by omega), hlt_take,
                List.getElem?_append_left (by omega)]
            have hF_idx : ((F_abs outerId).take idx ++ fs_out ++ (F_abs outerId).drop (idx + 1))[j]? = fs_out[j - idx]? := by
              rw [List.append_assoc, List.getElem?_append_right (by omega), hlt_ftake,
                List.getElem?_append_left (by rw [← hout_len]; omega)]
            have hFf_idx : ((F_abs_free outerId).take idx ++ fs_out ++ (F_abs_free outerId).drop (idx + 1))[j]? = fs_out[j - idx]? := by
              rw [List.append_assoc, List.getElem?_append_right (by omega), hlt_fftake,
                List.getElem?_append_left (by rw [← hout_len]; omega)]
            have ⟨hpk0, hno_mid⟩ := hpark_zero_outer_mid j hj_le hj2
            cases e with
            | borrowShr _ _ =>
              refine ⟨fun w hw p hp hnc ha hpi => absurd hpi (hno_mid w hw p hp hnc ha), Or.inl ⟨hpk0, ?_⟩⟩
              rw [hF_idx, hFf_idx]
            | _ => rw [hF_idx, hFf_idx]
          · have hj_orig_lt : j - outerEs.length + 1 < A_o.entries.length := by
              have hlen_j : j < (A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1)).length :=
                (List.getElem?_eq_some_iff.mp hj).1
              simp only [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_of_lt hlt_o)] at hlen_j
              omega
            let j₀ := j - outerEs.length + 1
            have hj₀_gt : idx < j₀ := by omega
            have hj_eq : (if idx < j₀ then j₀ - 1 + outerEs.length else j₀) = j := by simp only [hj₀_gt, ↓reduceIte]; omega
            have hget_j : (A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1))[j]? = A_o.entries[j₀]? := by
              rw [← hj_eq]; exact hmap_idx_lt hlt_o hj_orig_lt (by omega)
            have hj_e : e ∈ A_o.entries[j₀]? := by rw [← hget_j]; exact hj
            have hFj : ((F_abs outerId).take idx ++ fs_out ++ (F_abs outerId).drop (idx + 1))[j]? = (F_abs outerId)[j₀]? := by
              rw [← hj_eq]; exact hmap_frac_lt hlen_F.symm hj_orig_lt (by omega)
            have hFfj : ((F_abs_free outerId).take idx ++ fs_out ++ (F_abs_free outerId).drop (idx + 1))[j]? = (F_abs_free outerId)[j₀]? := by
              rw [← hj_eq]; exact hmap_frac_lt hlen_Ff.symm hj_orig_lt (by omega)
            cases e with
            | borrowShr ℓ_in _ =>
              have hpk_j := hpark_eq_outer j₀ hj_orig_lt (by omega)
              rw [hj_eq] at hpk_j
              obtain ⟨hw_old, hdisj⟩ := hidx_o j₀ (.borrowShr ℓ_in _) hj_e
              refine ⟨fun w hw p hp hnc ha hpi => ?_, ?_⟩
              · dsimp only [spRemapBag] at hw; rw [List.mem_map] at hw; rcases hw with ⟨w₀, hw₀, rfl⟩
                dsimp only at hp; rw [List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
                by_cases hc : (!p₀.isCancelled && (p₀.aid == outerId) && (idx < p₀.idx)) = true
                · simp only [hc, ↓reduceIte] at hnc ha hpi
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
                  have hp_eq : p₀.idx = j₀ := by omega
                  exact hw_old w₀ hw₀ p₀ hp₀ hc.1.1 hc.1.2 hp_eq
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hnc ha hpi
                  exfalso; have := hidx_ne w₀ hw₀ p₀ hp₀ hnc ha
                  have hlt_p : p₀.idx < idx := by
                    apply Classical.byContradiction; intro hnot; exact hc (by simp [hnc, ha, show idx < p₀.idx by omega])
                  omega
              · simpa only [hpk_j, hFj, hFfj] using hdisj
            | _ => have heq_j := hidx_o j₀ e hj_e; simpa only [hFj, hFfj] using heq_j
    · cases hfp : pipes.find? (fun p => p.1 == A.id) with
      | none =>
        have hnot : ∀ p ∈ pipes, A.id ≠ p.1 := fun p hp he => by
          have hf := List.find?_eq_none.mp hfp p hp; simp [he] at hf
        have hfa := (hΩ_fin_other A.id hao hnot).symm.trans hfin_B
        have hA_Ω : A ∈ Ω.abs := List.mem_of_find?_eq_some hfa
        obtain ⟨hnp, hlF, hlFf, hidx_a⟩ := hfr_abs A hA_Ω
        rw [hF_other A.id hao hnot, hFf_other A.id hao hnot]
        refine ⟨hnp, hlF, hlFf, fun j e hj => ?_⟩
        cases e with
        | borrowShr ℓ_in _ =>
          rw [hpark_eq_ne A.id hao j]
          obtain ⟨hw_old, hdisj⟩ := hidx_a j (.borrowShr ℓ_in _) hj
          refine ⟨fun w hw p hp hnc ha hpi => ?_, hdisj⟩
          dsimp only [spRemapBag] at hw; rw [List.mem_map] at hw; rcases hw with ⟨w₀, hw₀, rfl⟩
          dsimp only at hp; rw [List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
          by_cases hc : (!p₀.isCancelled && (p₀.aid == outerId) && (idx < p₀.idx)) = true
          · simp only [hc, ↓reduceIte] at ha; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact absurd (ha.symm.trans hc.1.2) hao
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hnc ha hpi; exact hw_old w₀ hw₀ p₀ hp₀ hnc ha hpi
        | _ => exact hidx_a j e hj
      | some q =>
        have hq_m := sp_list_mem_find? hfp
        have hqid : q.1 = A.id := beq_iff_eq.mp (List.find?_some hfp)
        obtain ⟨A_p, hfa_p⟩ := hpipe_ex q hq_m
        have hAp_mem := List.mem_of_find?_eq_some hfa_p
        have hAp_id : A_p.id = q.1 := os_findAbs?_id hfa_p
        have hA_eq : A = { A_p with entries := A_p.entries ++ q.2.1 } := by
          have hb := hΩ_fin_pipe q hq_m A_p hfa_p; rw [hqid, hfin_B] at hb; injection hb
        subst hA_eq
        obtain ⟨hnp, hlF, hlFf, hidx_a⟩ := hfr_abs A_p hAp_mem
        rw [hAp_id] at hlen_F hlF hlFf hidx_a ⊢
        rw [hF_pipes q hq_m, hFf_pipes q hq_m]
        have hq_len := hp_len q hq_m
        refine ⟨fun f hf => (List.mem_append.mp hf).elim (hnp f) (hnp_pipes q hq_m f),
          by simp [hlF, hq_len], by simp [hlFf, hq_len], fun j e hj => ?_⟩
        by_cases hj_old : j < A_p.entries.length
        · have hj_e : e ∈ A_p.entries[j]? := by rwa [List.getElem?_append_left hj_old] at hj
          have hFj : (F_abs q.1 ++ q.2.2)[j]? = (F_abs q.1)[j]? := List.getElem?_append_left (hlF ▸ hj_old)
          have hFfj : (F_abs_free q.1 ++ q.2.2)[j]? = (F_abs_free q.1)[j]? := List.getElem?_append_left (hlFf ▸ hj_old)
          have hpk_q : (spRemapBag bag outerId idx outerEs.length).parkedActiveFracAt q.1 j =
              bag.parkedActiveFracAt q.1 j := hpark_eq_ne q.1 (hpipes_ne q hq_m).symm j
          cases e with
          | borrowShr ℓ_in _ =>
            obtain ⟨hw_old, hdisj⟩ := hidx_a j (.borrowShr ℓ_in _) hj_e
            refine ⟨fun w hw p hp hnc ha hpi => ?_, ?_⟩
            · dsimp only [spRemapBag] at hw; rw [List.mem_map] at hw; rcases hw with ⟨w₀, hw₀, rfl⟩
              dsimp only at hp; rw [List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
              by_cases hc : (!p₀.isCancelled && (p₀.aid == outerId) && (idx < p₀.idx)) = true
              · simp only [hc, ↓reduceIte] at ha; simp only [Bool.and_eq_true, beq_iff_eq] at hc
                exact absurd (ha.symm.trans hc.1.2) (hpipes_ne q hq_m).symm
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hnc ha hpi; exact hw_old w₀ hw₀ p₀ hp₀ hnc ha hpi
            · simpa only [hpk_q, hFj, hFfj] using hdisj
          | _ => have heq_j := hidx_a j e hj_e; simpa only [hFj, hFfj] using heq_j
        · have hj_ge : A_p.entries.length ≤ j := Nat.le_of_not_lt hj_old
          have hno_q : ∀ w ∈ (spRemapBag bag outerId idx outerEs.length).wands, ∀ p ∈ w.parkedIn,
              p.isCancelled = false → p.aid = q.1 → p.idx ≠ j := by
            intro w hw p hp hnc ha heq
            dsimp only [spRemapBag] at hw; rw [List.mem_map] at hw; rcases hw with ⟨w₀, hw₀, rfl⟩
            dsimp only at hp; rw [List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
            by_cases hc : (!p₀.isCancelled && (p₀.aid == outerId) && (idx < p₀.idx)) = true
            · simp only [hc, ↓reduceIte] at ha; simp only [Bool.and_eq_true, beq_iff_eq] at hc
              exact absurd (ha.symm.trans hc.1.2) (hpipes_ne q hq_m).symm
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hnc ha heq
              obtain ⟨A', hA', hAid', _, hget'⟩ := hp_in w₀ hw₀ p₀ hp₀ hnc
              have hA'_eq : A' = A_p := by
                have h1 := sp_list_mem_find?_of_id hnd hA'; rw [hAid', ha, hfa_p] at h1; cases h1; rfl
              subst hA'_eq; have := (List.getElem?_eq_some_iff.mp hget').1; omega
          have hpk0 : (spRemapBag bag outerId idx outerEs.length).parkedActiveFracAt q.1 j = 0 := by
            dsimp only [CallShrWandsBag.parkedActiveFracAt]
            have h0 : ∀ w ∈ (spRemapBag bag outerId idx outerEs.length).wands,
                (w.parkedIn.map fun p => if !p.isCancelled && (p.aid == q.1) && (p.idx == j) then p.q_in.val else (0 : Rat)).sum = 0 := by
              intro w hw; induction w.parkedIn with | nil => rfl | cons p ps ihp =>
                simp only [List.map_cons, List.sum_cons, ihp fun q' hq' h1 h2 => hno_q w hw q' (.tail _ hq') h1 h2]
                by_cases hc : p.isCancelled = false <;> by_cases ha : p.aid = q.1
                · simp [hc, ha, beq_false_of_ne (hno_q w hw p (.head _) hc ha)]
                · simp [hc, beq_false_of_ne ha]
                · simp [show p.isCancelled = true by cases p.isCancelled <;> simp_all]
                · simp [show p.isCancelled = true by cases p.isCancelled <;> simp_all]
            clear hrel hfr_abs hwl hp_in hAo_mem hAo_id hfa_o hget_o
            induction (spRemapBag bag outerId idx outerEs.length).wands with
            | nil => rfl
            | cons w ws ih => simp [List.flatMap_cons, List.sum_append, h0 w (.head _), ih fun u hu => h0 u (.tail _ hu)]
          have hFj : (F_abs q.1 ++ q.2.2)[j]? = q.2.2[j - A_p.entries.length]? := by
            rw [List.getElem?_append_right (by omega), hlF]
          have hFfj : (F_abs_free q.1 ++ q.2.2)[j]? = q.2.2[j - A_p.entries.length]? := by
            rw [List.getElem?_append_right (by omega), hlFf]
          cases e with
          | borrowShr _ _ =>
            refine ⟨fun w hw p hp hnc ha hpi => absurd hpi (hno_q w hw p hp hnc ha), Or.inl ⟨hpk0, ?_⟩⟩
            rw [hFj, hFfj]
          | _ => rw [hFj, hFfj]

private theorem sp_list_perm_filter_not {α : Type _} (p : α → Bool) :
    ∀ xs : List α, xs.Perm (xs.filter p ++ xs.filter fun x => !p x)
  | [] => .nil
  | x :: xs => by
    have ih := sp_list_perm_filter_not p xs
    cases hx : p x <;> simp only [List.filter_cons, hx, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · exact (List.Perm.cons x ih).trans List.perm_middle.symm
    · exact List.Perm.cons x ih

theorem sp_interpAbsShrDagEager_fin
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {F_abs_free F_abs_free' : AbsId → List AbsEntryFrac}
    {Ω Ω_fin : SymState} {outerId : AbsId} {idx : Nat}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {outerEs : List AbsProjEntry}
    {fs_out : List AbsEntryFrac}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    (hreqs : ∀ aid, shrReqs aid = [])
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hpipes_nd : (pipes.map Prod.fst).Nodup) (hpipes_ne : ∀ p ∈ pipes, outerId ≠ p.1)
    (hpipe_ex : ∀ p ∈ pipes, ∃ A_p, Ω.findAbs? p.1 = some A_p)
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
    (hFf_outer : F_abs_free' outerId = (F_abs_free outerId).take idx ++ fs_out ++ (F_abs_free outerId).drop (idx + 1))
    (hFf_pipes : ∀ p ∈ pipes, F_abs_free' p.1 = F_abs_free p.1 ++ p.2.2)
    (hFf_other : ∀ bid, bid ≠ outerId → (∀ p ∈ pipes, bid ≠ p.1) → F_abs_free' bid = F_abs_free bid) :
    InterpAbsEntriesF env L Γ Γ_symB S γt outerEs fs_out -∗
    ([∗list] p ∈ pipes, InterpAbsEntriesF env L Γ Γ_symB S γt p.2.1 p.2.2) -∗
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs_free Ω -∗
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs_free' Ω_fin := by
  have heq_to_F : ∀ (A : RegionAbs) (fs : List AbsEntryFrac),
      OwnAbsShrEntryEager env L Γ Γ_symB S γt [] A fs ⊢@{IProp GF}
        InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs := by
    intro A fs; refine (OwnAbsShrEntryEager.to_OwnAbsShrEntry env L Γ Γ_symB S γt [] A fs).trans ?_
    rw [OwnAbsShrEntry_nil]; exact .rfl
  have heq_of_F : ∀ (A : RegionAbs) (fs : List AbsEntryFrac),
      InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs ⊢@{IProp GF}
        OwnAbsShrEntryEager env L Γ Γ_symB S γt [] A fs := by
    intro A fs
    have hp := sp_list_perm_filter_not (fun p : AbsProjEntry × AbsEntryFrac => p.1.isLoanShr) (A.entries.zip fs)
    unfold InterpAbsEntriesF OwnAbsShrEntryEager
    iintro ⟨%hl, Hzip⟩
    isplitr; · ipureintro; exact hl
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mp
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hp).1
    iexact Hzip
  have houter_fa : ∃ A_o, Ω.findAbs? outerId = some A_o ∧ A_o.entries[idx]? = some (.loanMut ℓ ty_in) := by
    dsimp only [SymLoanTarget.read?] at houter_loan
    cases hfa : Ω.findAbs? outerId with
    | none => simp [hfa] at houter_loan
    | some A_o =>
      rw [hfa] at houter_loan
      cases he : A_o.entries[idx]? with
      | none => simp [he] at houter_loan
      | some e =>
        rw [he] at houter_loan; cases e with
        | loanMut ℓ' ty' =>
          simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.bind_some, Option.some.injEq, SymVal.loanMut.injEq] at houter_loan
          obtain ⟨rfl, rfl⟩ := houter_loan; exact ⟨A_o, rfl, he⟩
        | _ => simp [AbsProjEntry.loanVal?] at houter_loan
  obtain ⟨A_o, hfa_o, hget_o⟩ := houter_fa
  have hAo_mem : A_o ∈ Ω.abs := List.mem_of_find?_eq_some hfa_o
  have hAo_id : A_o.id = outerId := os_findAbs?_id hfa_o
  have hlt_o : idx < A_o.entries.length := (List.getElem?_eq_some_iff.mp hget_o).1
  have hsplit_o : A_o.entries = A_o.entries.take idx ++ [.loanMut ℓ ty_in] ++ A_o.entries.drop (idx + 1) := by
    have h1 := List.take_append_drop idx A_o.entries
    have h2 : A_o.entries.drop idx = .loanMut ℓ ty_in :: A_o.entries.drop (idx + 1) := by
      rw [List.drop_eq_getElem_cons hlt_o, (List.getElem?_eq_some_iff.mp hget_o).2]
    rw [h2] at h1; simpa [List.append_assoc] using h1.symm
  iintro Hout Hpipes Hdag
  ihave %hout_len := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt outerEs fs_out $$ Hout
  unfold InterpAbsShrDagEager
  icases Hdag with ⟨%⟨_, _, hfr⟩, Hlist⟩
  isplitr
  · ipureintro
    refine ⟨by simp [hreqs], fun A _ p hp => by rw [hreqs] at hp; cases hp, fun aid _ => hreqs aid⟩
  have hfr_fresh : ∀ A ∈ Ω_fin.abs, shrReqs A.id = [] := fun A _ => hreqs A.id
  have hperm_fin_id : ∀ (bs as : List RegionAbs), bs.map RegionAbs.id = as.map RegionAbs.id →
      ([∗list] B ∈ bs, InterpAbsEntriesF env L Γ Γ_symB S γt B.entries (F_abs_free' B.id)) ⊢@{IProp GF}
        [∗list] B ∈ bs, OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs B.id) B (F_abs_free' B.id) := by
    intro bs _ _; iapply BigSepL.bigSepL_mono; intro _ B _
    rw [hreqs B.id]; exact heq_of_F B (F_abs_free' B.id)
  iapply (hperm_fin_id Ω_fin.abs Ω.abs hΩ_fin_ids)
  -- Convert `Hlist` to `InterpAbsEntriesF` and fold `Hout` + `Hpipes` into matching `A_o` and `A_p` slots
  have hlist_F : ([∗list] A ∈ Ω.abs, OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs A.id) A (F_abs_free A.id)) ⊢@{IProp GF}
      ([∗list] A ∈ Ω.abs, InterpAbsEntriesF env L Γ Γ_symB S γt A.entries (F_abs_free A.id)) := by
    iapply BigSepL.bigSepL_mono; intro _ A _; rw [hreqs A.id]; exact heq_to_F A (F_abs_free A.id)
  ihave HF_list := hlist_F $$ Hlist
  have hsplice : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      es[idx]? = some (.loanMut ℓ ty_in) →
      InterpAbsEntriesF env L Γ Γ_symB S γt es fs -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt outerEs fs_out -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt
        (es.take idx ++ outerEs ++ es.drop (idx + 1))
        (fs.take idx ++ fs_out ++ fs.drop (idx + 1)) := by
    intro es fs hget; iintro H1 H2
    ihave %hlen := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt es fs $$ H1
    ihave %hlen_o := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt outerEs fs_out $$ H2
    have ⟨hlt, hget_eq⟩ := List.getElem?_eq_some_iff.mp hget
    have hlt_f : idx < fs.length := hlen ▸ hlt
    have hsplit_e : es = es.take idx ++ [.loanMut ℓ ty_in] ++ es.drop (idx + 1) := by
      have h1 := List.take_append_drop idx es
      have h2 : es.drop idx = .loanMut ℓ ty_in :: es.drop (idx + 1) := by rw [List.drop_eq_getElem_cons hlt, hget_eq]
      rw [h2] at h1; simpa [List.append_assoc] using h1.symm
    have hsplit_f : fs = fs.take idx ++ [fs[idx]'hlt_f] ++ fs.drop (idx + 1) := by
      have h1 := List.take_append_drop idx fs
      have h2 : fs.drop idx = fs[idx]'hlt_f :: fs.drop (idx + 1) := List.drop_eq_getElem_cons hlt_f
      rw [h2] at h1; simpa [List.append_assoc] using h1.symm
    have hlen_t : (es.take idx).length = (fs.take idx).length := by
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt), Nat.min_eq_left (Nat.le_of_lt hlt_f)]
    irevert H1; rw [hsplit_e, hsplit_f]; iintro H1
    icases (InterpAbsEntriesF_extract_mid env L Γ Γ_symB S γt (es.take idx) (.loanMut ℓ ty_in)
      (es.drop (idx + 1)) (fs.take idx) (fs[idx]'hlt_f) (fs.drop (idx + 1)) hlen_t).mp $$ H1 with ⟨_, Hrest⟩
    icases (InterpAbsEntriesF_append env L Γ Γ_symB S γt (es.take idx) (es.drop (idx + 1))
      (fs.take idx) (fs.drop (idx + 1)) hlen_t).mp $$ Hrest with ⟨Hpre, Hsuf⟩
    iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt (es.take idx ++ outerEs) (es.drop (idx + 1))
      (fs.take idx ++ fs_out) (fs.drop (idx + 1)) (by simp [hlen_t, hlen_o])).mpr
    isplitr [Hsuf]; · { iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt (es.take idx) outerEs
      (fs.take idx) fs_out hlen_t).mpr; iframe Hpre H2 }; · iexact Hsuf
  have hstep : ∀ (bs as : List RegionAbs) (ps : List (AbsId × List AbsProjEntry × List AbsEntryFrac)),
      (as.map RegionAbs.id).Nodup → bs.map RegionAbs.id = as.map RegionAbs.id →
      (ps.map Prod.fst).Nodup → (∀ p ∈ ps, outerId ≠ p.1) →
      (∀ B ∈ bs, ∀ A ∈ as, B.id = A.id →
        (A.id = outerId ∧ A = A_o ∧ B = { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) }) ∨
        (∃ p ∈ ps, A.id = p.1 ∧ B = { A with entries := A.entries ++ p.2.1 } ∧ F_abs_free' p.1 = F_abs_free p.1 ++ p.2.2) ∨
        (A.id ≠ outerId ∧ (∀ p ∈ ps, A.id ≠ p.1) ∧ B = A ∧ F_abs_free' A.id = F_abs_free A.id)) →
      (∀ p ∈ ps, p.1 ∈ as.map RegionAbs.id) →
      (outerId ∈ as.map RegionAbs.id →
        InterpAbsEntriesF env L Γ Γ_symB S γt outerEs fs_out) -∗
      ([∗list] p ∈ ps, InterpAbsEntriesF env L Γ Γ_symB S γt p.2.1 p.2.2) -∗
      ([∗list] A ∈ as, InterpAbsEntriesF env L Γ Γ_symB S γt A.entries (F_abs_free A.id)) -∗
      [∗list] B ∈ bs, InterpAbsEntriesF env L Γ Γ_symB S γt B.entries (F_abs_free' B.id) := by
    intro bs; induction bs with
    | nil =>
      intro as ps _ heq _ _ _ _ _ _ _; cases as with | nil => exact .rfl | cons _ _ => simp at heq
    | cons B bs ih =>
      intro as ps hnd_a heq hnd_p hps_ne_o hmatch hps_mem
      cases as with | nil => simp at heq | cons A as =>
        simp only [List.map_cons, List.cons.injEq] at heq
        rw [List.map_cons, List.nodup_cons] at hnd_a
        iintro Hout_i Hps_i Has_i
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Has_i with ⟨HA, Has_tl⟩
        have hnotin_tl : A.id ∉ as.map RegionAbs.id := hnd_a.1
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        rcases hmatch B (.head _) A (.head _) heq.1 with ⟨hao, rfl, rfl⟩ | ⟨p, hp_m, hpa, rfl, hfp_eq⟩ | ⟨hne_o, hne_p, rfl, hfo_eq⟩
        · have Ho_in := Hout_i (heq.1 ▸ hao ▸ List.mem_cons_self _ _)
          have Hout_tl : (outerId ∈ as.map RegionAbs.id → InterpAbsEntriesF env L Γ Γ_symB S γt outerEs fs_out) :=
            fun hm => absurd (hao ▸ hm) hnotin_tl
          have hps_tl : ∀ p ∈ ps, p.1 ∈ as.map RegionAbs.id := fun p hp =>
            (List.mem_cons.mp (hps_mem p hp)).elim (fun h => absurd (h ▸ hao) (hps_ne_o p hp)) id
          isplitl [HA Ho_in]
          · dsimp only; rw [hAo_id, hFf_outer]
            iapply (hsplice A_o.entries (F_abs_free outerId) hget_o)
            · rw [← hAo_id]; iexact HA
            · iexact Ho_in
          · iapply (ih as ps hnd_a.2 heq.2 hnd_p hps_ne_o
              (fun b hb a ha => hmatch b (.tail _ hb) a (.tail _ ha)) hps_tl)
            · iexact Hout_tl
            · iexact Hps_i
            · iexact Has_tl
        · obtain ⟨ps₁, ps₂, rfl⟩ := List.append_of_mem hp_m
          have hnd_pm := hnd_p; rw [List.map_append, List.map_cons] at hnd_pm
          have hpm := List.perm_middle.nodup_iff.mp hnd_pm
          have hnd_rest : ((ps₁ ++ ps₂).map Prod.fst).Nodup := by
            simpa [List.map_append] using (List.nodup_cons.mp hpm).2
          have hne_p : ∀ q ∈ ps₁ ++ ps₂, q.1 ≠ p.1 := fun q hq he =>
            (List.nodup_cons.mp hpm).1 (he ▸ by simpa [List.map_append] using List.mem_map_of_mem hq)
          have hps_tl : ∀ q ∈ ps₁ ++ ps₂, q.1 ∈ as.map RegionAbs.id := fun q hq => by
            have hqm : q ∈ ps₁ ++ p :: ps₂ := (List.mem_append.mp hq).elim
              (fun h => List.mem_append_left _ h) (fun h => List.mem_append_right _ (.tail _ h))
            exact (List.mem_cons.mp (hps_mem q hqm)).elim (fun h => absurd (h.trans hpa) (hne_p q hq)) id
          have Hout_tl : (outerId ∈ as.map RegionAbs.id → InterpAbsEntriesF env L Γ Γ_symB S γt outerEs fs_out) :=
            fun hm => Hout_i (List.mem_cons_of_mem _ hm)
          icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hps_i with ⟨Hps1, Hps_mid⟩
          icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hps_mid with ⟨Hp, Hps2⟩
          ihave Hps_rest : [∗list] q ∈ ps₁ ++ ps₂, InterpAbsEntriesF env L Γ Γ_symB S γt q.2.1 q.2.2 $$ [Hps1 Hps2]
          · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hps1 Hps2
          ihave %hlen_a := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt A.entries (F_abs_free A.id) $$ HA
          isplitl [HA Hp]
          · dsimp only; rw [← hpa, hfp_eq]
            iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt A.entries p.2.1 (F_abs_free p.1) p.2.2 (hpa ▸ hlen_a)).mpr
            rw [← hpa]; iframe HA Hp
          · iapply (ih as (ps₁ ++ ps₂) hnd_a.2 heq.2 hnd_rest
              (fun q hq => hps_ne_o q ((List.mem_append.mp hq).elim (fun h => List.mem_append_left _ h) (fun h => List.mem_append_right _ (.tail _ h))))
              (fun b hb a ha hid => by
                rcases hmatch b (.tail _ hb) a (.tail _ ha) hid with h1 | ⟨q, hqm, hqa, hbq, hfq⟩ | ⟨h1, h2, h3⟩
                · exact Or.inl h1
                · have hqm' : q ∈ ps₁ ++ ps₂ := by
                    simp only [List.mem_append, List.mem_cons] at hqm ⊢
                    rcases hqm with h_l | rfl | h_r
                    · exact Or.inl h_l
                    · exfalso; exact hnotin_tl (hpa ▸ hqa.symm ▸ List.mem_map_of_mem ha)
                    · exact Or.inr h_r
                  exact Or.inr (Or.inl ⟨q, hqm', hqa, hbq, hfq⟩)
                · exact Or.inr (Or.inr ⟨h1, fun q hq => h2 q ((List.mem_append.mp hq).elim
                    (fun h => List.mem_append_left _ h) (fun h => List.mem_append_right _ (.tail _ h))), h3⟩))
              hps_tl)
            · iexact Hout_tl
            · iexact Hps_rest
            · iexact Has_tl
        · have Hout_tl : (outerId ∈ as.map RegionAbs.id → InterpAbsEntriesF env L Γ Γ_symB S γt outerEs fs_out) :=
            fun hm => Hout_i (List.mem_cons_of_mem _ hm)
          have hps_tl : ∀ p ∈ ps, p.1 ∈ as.map RegionAbs.id := fun p hp =>
            (List.mem_cons.mp (hps_mem p hp)).elim (fun h => absurd h (hne_p p hp).symm) id
          isplitl [HA]
          · rw [hfo_eq]; iexact HA
          · iapply (ih as ps hnd_a.2 heq.2 hnd_p hps_ne_o
              (fun b hb a ha => hmatch b (.tail _ hb) a (.tail _ ha)) hps_tl)
            · iexact Hout_tl
            · iexact Hps_i
            · iexact Has_tl
  have hnd_fin : (Ω_fin.abs.map RegionAbs.id).Nodup := hΩ_fin_ids ▸ hnd
  iapply (hstep Ω_fin.abs Ω.abs pipes hnd hΩ_fin_ids hpipes_nd hpipes_ne)
  · intro B hB A hA hid
    have hfin_B : Ω_fin.findAbs? A.id = some B := hid ▸ sp_list_mem_find?_of_id hnd_fin hB
    have hfa_A : Ω.findAbs? A.id = some A := sp_list_mem_find?_of_id hnd hA
    by_cases hao : A.id = outerId
    · have hA_eq : A = A_o := by rw [hao, hfa_o] at hfa_A; injection hfa_A
      subst hA_eq; have hB_eq := hΩ_fin_outer A_o hfa_o; rw [hAo_id, hfin_B] at hB_eq; injection hB_eq with hB_e
      exact Or.inl ⟨rfl, rfl, hB_e.symm⟩
    · cases hfp : pipes.find? (fun p => p.1 == A.id) with
      | some p =>
        have hp_m := sp_list_mem_find? hfp
        have hpid : p.1 = A.id := beq_iff_eq.mp (List.find?_some hfp)
        have hB_eq := hΩ_fin_pipe p hp_m A (hpid.symm ▸ hfa_A); rw [hpid, hfin_B] at hB_eq; injection hB_eq with hB_e
        exact Or.inr (Or.inl ⟨p, hp_m, hpid.symm, hB_e.symm, hFf_pipes p hp_m⟩)
      | none =>
        have hnot : ∀ p ∈ pipes, A.id ≠ p.1 := fun p hp he => by
          have hf := List.find?_eq_none.mp hfp p hp; simp [he] at hf
        have hB_eq := hΩ_fin_other A.id hao hnot; rw [hfin_B, hfa_A] at hB_eq; injection hB_eq with hB_e
        exact Or.inr (Or.inr ⟨hao, hnot, hB_e.symm, hFf_other A.id hao hnot⟩)
  · intro p hp; obtain ⟨A_p, hAp⟩ := hpipe_ex p hp
    exact List.mem_map.mpr ⟨A_p, List.mem_of_find?_eq_some hAp, os_findAbs?_id hAp⟩
  · intro _; iexact Hout
  · iexact Hpipes
  · iexact HF_list

theorem sp_splitPending_entries_props (isDag : Bool) (R_all R_sub : List RegionVar)
    (v : SymVal) (ty : SymTy) :
    ((if isDag then splitPendingArgOKDag R_all v ty else splitPendingArgOK R_all v ty) = true →
      ∀ outerEs, valToAbsEntries? (if isDag then (splitPendingByTyDag R_all v ty).1 else (splitPendingByTy R_all v ty).1) = some outerEs →
        ∀ e ∈ outerEs,
          ((∀ ℓ₀ v₀, e = .borrowMut ℓ₀ v₀ → ∃ ty_i, v₀ = .ignored ty_i) ∧ (∀ ℓ₀ s₀, e ≠ .loanShr ℓ₀ s₀)) ∧
          (v.hasLoans = false → ∀ ℓ₀ t₀, e ≠ .loanMut ℓ₀ t₀) ∧
          (∀ σ, e.containsSymB σ = true → v.containsSymB σ = true) ∧
          (∀ ℓ', e.containsBorrowShr ℓ' = true → ∃ ty_b, symValContainsBorrowShrTy ℓ' ty_b v) ∧
          (∀ ℓ', e.containsBorrowShrRes ℓ' = true → ∃ ty_b, symValContainsBorrowShrTy ℓ' ty_b v) ∧
          (∀ s, e.containsSym s = false) ∧ (∀ ℓ', e.containsLoanShr ℓ' = false) ∧
          (∀ ℓ' ty_b, e.val?.elim False (symValContainsBorrowResTy ℓ' ty_b) → False) ∧
          (∀ s τ₀, e.val?.elim False (symValContainsSymBTy s τ₀) → False)) ∧
    (∀ e ∈ (if isDag then (splitPendingByTyDag R_sub v ty).2 else (splitPendingByTy R_sub v ty).2),
      ((∀ ℓ₀ v₀, e = .borrowMut ℓ₀ v₀ → ∃ ty_i, v₀ = .ignored ty_i) ∧ (∀ ℓ₀ s₀, e ≠ .loanShr ℓ₀ s₀)) ∧
      (∀ ℓ₀ t₀, e ≠ .loanMut ℓ₀ t₀) ∧
      (∀ σ, e.containsSymB σ = true → v.containsSymB σ = true) ∧
      (∀ ℓ', e.containsBorrowShr ℓ' = true → ∃ ty_b, symValContainsBorrowShrTy ℓ' ty_b v) ∧
      (∀ ℓ', e.containsBorrowShrRes ℓ' = true → ∃ ty_b, symValContainsBorrowShrTy ℓ' ty_b v) ∧
      (∀ s, e.containsSym s = false) ∧ (∀ ℓ', e.containsLoanShr ℓ' = false) ∧
      (∀ ℓ' ty_b, e.val?.elim False (symValContainsBorrowResTy ℓ' ty_b) → False) ∧
      (∀ s τ₀, e.val?.elim False (symValContainsSymBTy s τ₀) → False)) := by
  have hleaf : ∀ e, (∃ ℓ_b ty_i, e = .borrowMut ℓ_b (.ignored ty_i)) ∨ (∃ σ_b τ_b R_b, e = .projBorrows σ_b τ_b R_b) ∨ (∃ ℓ_s ty_s, e = .borrowShr ℓ_s ty_s) ∨ (∃ ℓ_l ty_l, e = .loanMut ℓ_l ty_l) →
      ((∀ ℓ₀ v₀, e = .borrowMut ℓ₀ v₀ → ∃ ty_i, v₀ = .ignored ty_i) ∧ (∀ ℓ₀ s₀, e ≠ .loanShr ℓ₀ s₀)) ∧
      (∀ s, e.containsSym s = false) ∧ (∀ ℓ', e.containsLoanShr ℓ' = false) ∧
      (∀ ℓ' ty_b, e.val?.elim False (symValContainsBorrowResTy ℓ' ty_b) → False) ∧
      (∀ s τ₀, e.val?.elim False (symValContainsSymBTy s τ₀) → False) := by
    rintro e (⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;>
      refine ⟨⟨fun _ _ h => ?_, fun _ _ h => by cases h⟩, fun _ => rfl, fun _ => rfl,
        fun _ _ h => ?_, fun _ _ h => ?_⟩
    · injection h with _ h'; exact ⟨_, h'.symm⟩
    all_goals first | cases ‹Option.elim _ _ _› | (simp only [AbsProjEntry.val?, Option.elim_some] at *; cases ‹symValContainsBorrowResTy _ _ _›) | (simp only [AbsProjEntry.val?, Option.elim_some] at *; cases ‹symValContainsSymBTy _ _ _›)
  have hzip_attach_mem : ∀ {α β : Type _} {xs : List α} {ys : List β} {p : α × β},
      p ∈ xs.zip ys → ∃ hx : p.1 ∈ xs, (⟨p.1, hx⟩, p.2) ∈ xs.attach.zip ys := by
    intro α β xs; induction xs with
    | nil => intro _ _ hp; cases hp
    | cons x xs ih =>
      intro ys p hp; cases ys with | nil => cases hp | cons y ys =>
        simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
        rcases hp with rfl | htl
        · exact ⟨.head _, .head _⟩
        · obtain ⟨hx, hm⟩ := ih htl
          exact ⟨.tail _ hx, .tail _ (by
            have : (fun q : {a // a ∈ xs} × β => (⟨q.1.1, .tail _ q.1.2⟩, q.2)) (⟨p.1, hx⟩, p.2) ∈
                (xs.attach.map fun q => ⟨q.1, .tail _ q.2⟩).zip ys := by
              rw [List.zip_map_left]; exact List.mem_map_of_mem hm
            simpa using this)⟩
  have hvalList_mem : ∀ {xs : List (SymVal × SymTy)} {es : List AbsProjEntry},
      valListToAbsEntries? (xs.map fun p => if isDag then (splitPendingByTyDag R_all p.1 p.2).1 else (splitPendingByTy R_all p.1 p.2).1) = some es →
      ∀ e ∈ es, ∃ p ∈ xs, ∃ es_p,
        valToAbsEntries? (if isDag then (splitPendingByTyDag R_all p.1 p.2).1 else (splitPendingByTy R_all p.1 p.2).1) = some es_p ∧ e ∈ es_p := by
    intro xs; induction xs with
    | nil => intro es h e he; simp [valListToAbsEntries?] at h; subst h; cases he
    | cons p ps ih =>
      intro es h e he; simp only [List.map_cons] at h; rw [valListToAbsEntries?.eq_def] at h
      cases hx : valToAbsEntries? (if isDag then (splitPendingByTyDag R_all p.1 p.2).1 else (splitPendingByTy R_all p.1 p.2).1) with
      | none => simp [hx] at h
      | some ex =>
        cases hxs : valListToAbsEntries? _ with
        | none => simp [hx, hxs] at h
        | some exs =>
          simp only [hx, hxs, Option.bind_some, Pure.pure, Option.pure_def, Option.some.injEq] at h; subst h
          rcases List.mem_append.mp he with h1 | h2
          · exact ⟨p, .head _, ex, hx, h1⟩
          · obtain ⟨q, hq, es_q, hq_v, hq_m⟩ := ih hxs e h2; exact ⟨q, .tail _ hq, es_q, hq_v, hq_m⟩
  induction v using SymVal.ind generalizing ty with
  | bool _ | int _ _ | char _ | fnDef _ | sym _ _ =>
    refine ⟨fun _ outerEs hve e he => ?_, fun e he => ?_⟩
    · have hve' : valToAbsEntries? _ = some outerEs := by cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag] using hve
      cases ‹SymVal› <;> simp [valToAbsEntries?] at hve' <;> subst hve' <;> cases he
    · cases isDag <;> cases ty <;> simp [splitPendingByTy, splitPendingByTyDag] at he
  | loanMut ℓ_r ty_r =>
    refine ⟨fun _ outerEs hve e he => ?_, fun e he => ?_⟩
    · have hve' : valToAbsEntries? (.loanMut ℓ_r ty_r) = some outerEs := by
        cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag] using hve
      simp only [valToAbsEntries?, Option.some.injEq] at hve'; subst hve'; rcases he with rfl | h'
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hleaf _ (Or.inr (Or.inr (Or.inr ⟨ℓ_r, ty_r, rfl⟩)))
        exact ⟨h1, fun hn => by simp [SymVal.hasLoans] at hn, fun _ hb => by cases hb,
          fun _ hb => by cases hb, fun _ hb => by cases hb, h2, h3, h4, h5⟩
      · cases h'
    · cases isDag <;> cases ty <;> simp [splitPendingByTy, splitPendingByTyDag] at he
  | boxDerefPtr _ _ | bot _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
    refine ⟨fun hok => by cases ty <;> cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok, fun e he => ?_⟩
    cases isDag <;> cases ty <;> simp [splitPendingByTy, splitPendingByTyDag] at he
  | borrowShr ℓ_s ty_v =>
    refine ⟨fun hok outerEs hve e he => ?_, fun e he => ?_⟩
    · cases ty with
      | ref ρ' ty' rk =>
        cases rk <;> cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
        · simp only [splitPendingByTy, hok.1.1, ↓reduceIte, valToAbsEntries?, Option.some.injEq] at hve; subst hve; cases he
        · simp only [splitPendingByTyDag, hok.1.1, ↓reduceIte, valToAbsEntries?, Option.some.injEq] at hve; subst hve; cases he
      | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
    · cases ty with
      | ref ρ' ty' rk =>
        cases rk <;> cases isDag <;> simp only [splitPendingByTy, splitPendingByTyDag] at he
        · cases he
        · split at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he; subst he
          obtain ⟨h1, h2, h3, h4, h5⟩ := hleaf _ (Or.inr (Or.inr (Or.inl ⟨ℓ_s, ty_v, rfl⟩)))
          exact ⟨h1, fun _ _ h => by cases h, fun _ hb => by cases hb,
            fun ℓ' hb => by simp [AbsProjEntry.containsBorrowShr] at hb; subst hb; exact ⟨ty_v, .borrowShr⟩,
            fun ℓ' hb => by simp [AbsProjEntry.containsBorrowShrRes] at hb; subst hb; exact ⟨ty_v, .borrowShr⟩, h2, h3, h4, h5⟩
        · cases he
        · split at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he; subst he
          obtain ⟨h1, h2, h3, h4, h5⟩ := hleaf _ (Or.inr (Or.inr (Or.inl ⟨ℓ_s, ty_v, rfl⟩)))
          exact ⟨h1, fun _ _ h => by cases h, fun _ hb => by cases hb,
            fun ℓ' hb => by simp [AbsProjEntry.containsBorrowShr] at hb; subst hb; exact ⟨ty_v, .borrowShr⟩,
            fun ℓ' hb => by simp [AbsProjEntry.containsBorrowShrRes] at hb; subst hb; exact ⟨ty_v, .borrowShr⟩, h2, h3, h4, h5⟩
      | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at he
  | symB σ_b ty_s =>
    refine ⟨fun _ outerEs hve e he => ?_, fun e he => ?_⟩
    · have hmem : ∃ τ_b R_b, e = .projBorrows σ_b τ_b R_b := by
        cases isDag <;> simp only [splitPendingByTy, splitPendingByTyDag] at hve <;> split at hve <;>
          simp only [valToAbsEntries?] at hve
        · subst hve; cases he
        · split at hve <;> simp only [Option.some.injEq] at hve <;> subst hve
          · cases he
          · rcases he with rfl | h'; exact ⟨_, _, rfl⟩; cases h'
        · subst hve; cases he
        · split at hve <;> simp only [Option.some.injEq] at hve <;> subst hve
          · cases he
          · rcases he with rfl | h'; exact ⟨_, _, rfl⟩; cases h'
      rcases hmem with ⟨τ_b, R_b, rfl⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hleaf _ (Or.inr (Or.inl ⟨σ_b, τ_b, R_b, rfl⟩))
      exact ⟨h1, fun _ _ h => by cases h, fun σ hb => by simpa [AbsProjEntry.containsSymB, SymVal.containsSymB] using hb,
        fun _ hb => by cases hb, fun _ hb => by cases hb, h2, h3, h4, h5⟩
    · have hmem : ∃ τ_b R_b, e = .projBorrows σ_b τ_b R_b := by
        cases isDag <;> simp only [splitPendingByTy, splitPendingByTyDag] at he <;> split at he <;>
          simp only [List.mem_singleton, List.not_mem_nil] at he
        · exact ⟨_, _, he⟩
        · exact ⟨_, _, he⟩
      rcases hmem with ⟨τ_b, R_b, rfl⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hleaf _ (Or.inr (Or.inl ⟨σ_b, τ_b, R_b, rfl⟩))
      exact ⟨h1, fun _ _ h => by cases h, fun σ hb => by simpa [AbsProjEntry.containsSymB, SymVal.containsSymB] using hb,
        fun _ hb => by cases hb, fun _ hb => by cases hb, h2, h3, h4, h5⟩
  | box w ih =>
    refine ⟨fun hok outerEs hve e he => ?_, fun e he => ?_⟩
    · cases ty with
      | box ty' =>
        have hok' : (if isDag then splitPendingArgOKDag R_all w ty' else splitPendingArgOK R_all w ty') = true := by
          cases isDag <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using hok
        have hve' : valToAbsEntries? (if isDag then (splitPendingByTyDag R_all w ty').1 else (splitPendingByTy R_all w ty').1) = some outerEs := by
          cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag, valToAbsEntries?] using hve
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := (ih ty').1 hok' outerEs hve' e he
        exact ⟨h1, fun hn => h2 (by simpa [SymVal.hasLoans] using hn),
          fun σ hb => by simpa [SymVal.containsSymB] using h3 σ hb,
          fun ℓ' hb => let ⟨tb, htb⟩ := h4 ℓ' hb; ⟨tb, .box htb⟩,
          fun ℓ' hb => let ⟨tb, htb⟩ := h5 ℓ' hb; ⟨tb, .box htb⟩, h6, h7, h8, h9⟩
      | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
    · cases ty with
      | box ty' =>
        have he' : e ∈ (if isDag then (splitPendingByTyDag R_sub w ty').2 else (splitPendingByTy R_sub w ty').2) := by
          cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag] using he
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := (ih ty').2 e he'
        exact ⟨h1, h2, fun σ hb => by simpa [SymVal.containsSymB] using h3 σ hb,
          fun ℓ' hb => let ⟨tb, htb⟩ := h4 ℓ' hb; ⟨tb, .box htb⟩,
          fun ℓ' hb => let ⟨tb, htb⟩ := h5 ℓ' hb; ⟨tb, .box htb⟩, h6, h7, h8, h9⟩
      | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at he
  | borrowMut ℓ_b w ih =>
    refine ⟨fun hok outerEs hve e he => ?_, fun e he => ?_⟩
    · cases ty with
      | ref ρ' ty' rk =>
        cases rk with
        | Shared => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
        | Mut =>
          have hok' : R_all.contains ρ' = true ∧ (if isDag then splitPendingArgOKDag R_all w ty' else splitPendingArgOK R_all w ty') = true := by
            cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at hok <;>
              exact ⟨hok.1.1, hok.2⟩
          have hve' : valToAbsEntries? (if isDag then (splitPendingByTyDag R_all w ty').1 else (splitPendingByTy R_all w ty').1) = some outerEs := by
            cases isDag <;> simpa [splitPendingByTy, splitPendingByTyDag, hok'.1] using hve
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := (ih ty').1 hok'.2 outerEs hve' e he
          exact ⟨h1, fun hn => h2 (by simpa [SymVal.hasLoans] using hn),
            fun σ hb => by simpa [SymVal.containsSymB] using h3 σ hb,
            fun ℓ' hb => let ⟨tb, htb⟩ := h4 ℓ' hb; ⟨tb, .borrowMut htb⟩,
            fun ℓ' hb => let ⟨tb, htb⟩ := h5 ℓ' hb; ⟨tb, .borrowMut htb⟩, h6, h7, h8, h9⟩
      | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
    · cases ty with
      | ref ρ' ty' rk =>
        cases rk with
        | Shared => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at he
        | Mut =>
          have hdisj : e = .borrowMut ℓ_b (.ignored ty') ∨
              e ∈ (if isDag then (splitPendingByTyDag R_sub w ty').2 else (splitPendingByTy R_sub w ty').2) := by
            cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at he <;>
              split at he
            · exact Or.inl (List.mem_singleton.mp he)
            · exact Or.inr he
            · exact (List.mem_cons.mp he).imp id id
            · exact Or.inr he
          rcases hdisj with rfl | he'
          · obtain ⟨h1, h2, h3, h4, h5⟩ := hleaf _ (Or.inl ⟨ℓ_b, ty', rfl⟩)
            exact ⟨h1, fun _ _ h => by cases h, fun _ hb => by cases hb, fun _ hb => by cases hb,
              fun _ hb => by cases hb, h2, h3, h4, h5⟩
          · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := (ih ty').2 e he'
            exact ⟨h1, h2, fun σ hb => by simpa [SymVal.containsSymB] using h3 σ hb,
              fun ℓ' hb => let ⟨tb, htb⟩ := h4 ℓ' hb; ⟨tb, .borrowMut htb⟩,
              fun ℓ' hb => let ⟨tb, htb⟩ := h5 ℓ' hb; ⟨tb, .borrowMut htb⟩, h6, h7, h8, h9⟩
      | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at he
  | tuple vs ih =>
    refine ⟨fun hok outerEs hve e he => ?_, fun e he => ?_⟩
    · cases ty with
      | tuple ts =>
        have hok_l : ∀ p ∈ vs.zip ts, (if isDag then splitPendingArgOKDag R_all p.1 p.2 else splitPendingArgOK R_all p.1 p.2) = true := by
          intro p hp
          obtain ⟨hx, hm⟩ := hzip_attach_mem hp
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag,
            Bool.and_eq_true, List.all_eq_true] at hok
          · exact hok.2 (⟨p.1, hx⟩, p.2) hm
          · exact hok.2 (⟨p.1, hx⟩, p.2) hm
        have hve_l : valListToAbsEntries? ((vs.zip ts).map fun p =>
            if isDag then (splitPendingByTyDag R_all p.1 p.2).1 else (splitPendingByTy R_all p.1 p.2).1) = some outerEs := by
          have hzip_eq : (vs.attach.zip ts).map (fun p =>
              if isDag then (splitPendingByTyDag R_all p.1.1 p.2).1 else (splitPendingByTy R_all p.1.1 p.2).1) =
              (vs.zip ts).map fun p =>
                if isDag then (splitPendingByTyDag R_all p.1 p.2).1 else (splitPendingByTy R_all p.1 p.2).1 := by
            clear hok hve ih hok_l; induction vs generalizing ts with | nil => rfl | cons _ _ ihv =>
              cases ts with | nil => rfl | cons _ _ => simp [List.attach_cons, ihv]
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;>
            (rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def, hzip_eq] using hve)
        obtain ⟨⟨vᵢ, tᵢ⟩, hmem, es_p, hve_p, he_p⟩ := hvalList_mem hve_l e he
        have hvᵢ := (List.of_mem_zip hmem).1
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := (ih vᵢ hvᵢ tᵢ).1 (hok_l _ hmem) es_p hve_p e he_p
        refine ⟨h1, fun hn => h2 ?_, fun σ hb => ?_, fun ℓ' hb => let ⟨tb, htb⟩ := h4 ℓ' hb; ⟨tb, .tuple hvᵢ htb⟩,
          fun ℓ' hb => let ⟨tb, htb⟩ := h5 ℓ' hb; ⟨tb, .tuple hvᵢ htb⟩, h6, h7, h8, h9⟩
        · rw [SymVal.hasLoans, Bool.any_eq_false] at hn
          exact Bool.eq_false_iff.mpr fun ht => hn ⟨vᵢ, hvᵢ⟩ (List.mem_attach _ _) ht
        · rw [SymVal.containsSymB, List.any_eq_true]
          exact ⟨⟨vᵢ, hvᵢ⟩, List.mem_attach _ _, h3 σ hb⟩
      | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
    · cases ty with
      | tuple ts =>
        have hmem_e : ∃ vᵢ tᵢ, vᵢ ∈ vs ∧ e ∈ (if isDag then (splitPendingByTyDag R_sub vᵢ tᵢ).2 else (splitPendingByTy R_sub vᵢ tᵢ).2) := by
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag,
            List.mem_flatten, List.mem_map] at he <;>
            (rcases he with ⟨_, ⟨⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩, _, rfl⟩, he'⟩; exact ⟨vᵢ, tᵢ, hvᵢ, he'⟩)
        rcases hmem_e with ⟨vᵢ, tᵢ, hvᵢ, he'⟩
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := (ih vᵢ hvᵢ tᵢ).2 e he'
        refine ⟨h1, h2, fun σ hb => ?_, fun ℓ' hb => let ⟨tb, htb⟩ := h4 ℓ' hb; ⟨tb, .tuple hvᵢ htb⟩,
          fun ℓ' hb => let ⟨tb, htb⟩ := h5 ℓ' hb; ⟨tb, .tuple hvᵢ htb⟩, h6, h7, h8, h9⟩
        rw [SymVal.containsSymB, List.any_eq_true]; exact ⟨⟨vᵢ, hvᵢ⟩, List.mem_attach _ _, h3 σ hb⟩
      | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at he
  | variant _ _ _ _ _ =>
    refine ⟨fun hok => by cases ty <;> cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok,
      fun e he => by cases isDag <;> cases ty <;> simp [splitPendingByTy, splitPendingByTyDag] at he⟩
  | array et vs ih =>
    refine ⟨fun hok outerEs hve e he => ?_, fun e he => ?_⟩
    · cases ty with
      | array ty' len =>
        have hok_l : ∀ p ∈ vs.map (·, ty'), (if isDag then splitPendingArgOKDag R_all p.1 p.2 else splitPendingArgOK R_all p.1 p.2) = true := by
          intro p hp; rcases List.mem_map.mp hp with ⟨vᵢ, hvᵢ, rfl⟩
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag,
            Bool.and_eq_true, List.all_eq_true] at hok
          · exact hok.2 ⟨vᵢ, hvᵢ⟩ (List.mem_attach _ _)
          · exact hok.2 ⟨vᵢ, hvᵢ⟩ (List.mem_attach _ _)
        have hve_l : valListToAbsEntries? ((vs.map (·, ty')).map fun p =>
            if isDag then (splitPendingByTyDag R_all p.1 p.2).1 else (splitPendingByTy R_all p.1 p.2).1) = some outerEs := by
          have hm_eq : (vs.attach.map fun p => if isDag then (splitPendingByTyDag R_all p.1 ty').1 else (splitPendingByTy R_all p.1 ty').1) =
              ((vs.map (·, ty')).map fun p => if isDag then (splitPendingByTyDag R_all p.1 p.2).1 else (splitPendingByTy R_all p.1 p.2).1) := by
            clear hok hve ih hok_l; induction vs with | nil => rfl | cons _ _ ihv => simp [List.attach_cons, ihv]
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag] at hve <;>
            (rw [valToAbsEntries?.eq_def] at hve; simpa [List.map_map, Function.comp_def, hm_eq] using hve)
        obtain ⟨⟨vᵢ, tᵢ⟩, hmem, es_p, hve_p, he_p⟩ := hvalList_mem hve_l e he
        rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩; injection heq with rfl rfl
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := (ih u hu ty').1 (hok_l _ hmem) es_p hve_p e he_p
        refine ⟨h1, fun hn => h2 ?_, fun σ hb => ?_, fun ℓ' hb => let ⟨tb, htb⟩ := h4 ℓ' hb; ⟨tb, .array hu htb⟩,
          fun ℓ' hb => let ⟨tb, htb⟩ := h5 ℓ' hb; ⟨tb, .array hu htb⟩, h6, h7, h8, h9⟩
        · rw [SymVal.hasLoans, Bool.any_eq_false] at hn
          exact Bool.eq_false_iff.mpr fun ht => hn ⟨u, hu⟩ (List.mem_attach _ _) ht
        · rw [SymVal.containsSymB, List.any_eq_true]; exact ⟨⟨u, hu⟩, List.mem_attach _ _, h3 σ hb⟩
      | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
    · cases ty with
      | array ty' len =>
        have hmem_e : ∃ vᵢ ∈ vs, e ∈ (if isDag then (splitPendingByTyDag R_sub vᵢ ty').2 else (splitPendingByTy R_sub vᵢ ty').2) := by
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag,
            List.mem_flatten, List.mem_map] at he <;>
            (rcases he with ⟨_, ⟨⟨vᵢ, hvᵢ⟩, _, rfl⟩, he'⟩; exact ⟨vᵢ, hvᵢ, he'⟩)
        rcases hmem_e with ⟨vᵢ, hvᵢ, he'⟩
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := (ih vᵢ hvᵢ ty').2 e he'
        refine ⟨h1, h2, fun σ hb => ?_, fun ℓ' hb => let ⟨tb, htb⟩ := h4 ℓ' hb; ⟨tb, .array hvᵢ htb⟩,
          fun ℓ' hb => let ⟨tb, htb⟩ := h5 ℓ' hb; ⟨tb, .array hvᵢ htb⟩, h6, h7, h8, h9⟩
        rw [SymVal.containsSymB, List.any_eq_true]; exact ⟨⟨vᵢ, hvᵢ⟩, List.mem_attach _ _, h3 σ hb⟩
      | _ => cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag] at he

theorem sp_valSymBShrFracSum_plug_mut_eq
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) (ℓ : LLBC.Loan) (v_inner : SymVal) (ty_bot : SymTy) :
    ∀ (C : SymValCtx), C.insideLoanShr = false →
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug (.borrowMut ℓ v_inner)) =
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug (.bot ty_bot)) +
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v_inner
  | .hole, _ => by
    simp only [SymValCtx.plug]
    rw [valSymBShrFracSum.eq_def (v := .borrowMut ℓ v_inner), valSymBShrFracSum.eq_def (v := .bot ty_bot)]
    grind
  | .loanShr _ _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .box C_i, hns => by
    have ih := sp_valSymBShrFracSum_plug_mut_eq ownsSnap Γ_symB L ℓ_p ℓ v_inner ty_bot C_i
      (by simpa [SymValCtx.insideLoanShr] using hns)
    simp only [SymValCtx.plug]
    rw [valSymBShrFracSum.eq_def (v := .box (C_i.plug (.borrowMut ℓ v_inner))),
      valSymBShrFracSum.eq_def (v := .box (C_i.plug (.bot ty_bot)))]; exact ih
  | .borrowMut ℓ' C_i, hns => by
    have ih := sp_valSymBShrFracSum_plug_mut_eq ownsSnap Γ_symB L ℓ_p ℓ v_inner ty_bot C_i
      (by simpa [SymValCtx.insideLoanShr] using hns)
    simp only [SymValCtx.plug]
    rw [valSymBShrFracSum.eq_def (v := .borrowMut ℓ' (C_i.plug (.borrowMut ℓ v_inner))),
      valSymBShrFracSum.eq_def (v := .borrowMut ℓ' (C_i.plug (.bot ty_bot)))]; exact ih
  | .tuple pre C_i post, hns | .variant _ _ _ pre C_i post, hns | .array _ pre C_i post, hns | .slice _ pre C_i post, hns => by
    have ih := sp_valSymBShrFracSum_plug_mut_eq ownsSnap Γ_symB L ℓ_p ℓ v_inner ty_bot C_i
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hlist : ∀ gs : List SymVal,
        valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p (gs ++ C_i.plug (.borrowMut ℓ v_inner) :: post) =
        valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p (gs ++ C_i.plug (.bot ty_bot) :: post) +
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v_inner := fun gs => by
      induction gs with
      | nil =>
        simp only [List.nil_append]
        rw [valSymBShrFracSumList.eq_def (fs := C_i.plug (.borrowMut ℓ v_inner) :: post),
          valSymBShrFracSumList.eq_def (fs := C_i.plug (.bot ty_bot) :: post), ih]; grind
      | cons g gs ihg =>
        simp only [List.cons_append]
        rw [valSymBShrFracSumList.eq_def (fs := g :: _), valSymBShrFracSumList.eq_def (fs := g :: _), ihg]; grind
    simp only [SymValCtx.plug]
    first
    | rw [valSymBShrFracSum.eq_def (v := .tuple _), valSymBShrFracSum.eq_def (v := .tuple _)]
    | rw [valSymBShrFracSum.eq_def (v := .variant _ _ _ _), valSymBShrFracSum.eq_def (v := .variant _ _ _ _)]
    | rw [valSymBShrFracSum.eq_def (v := .array _ _), valSymBShrFracSum.eq_def (v := .array _ _)]
    | rw [valSymBShrFracSum.eq_def (v := .slice _ _), valSymBShrFracSum.eq_def (v := .slice _ _)]
    exact hlist pre

end FinishSplitPendingTransport
section SplitPendingCoreCanaries
variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
private example (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Γ_symB : SymBValEnv) (v : SymVal) :
    symValErasedComplBag krate L S γt Γ_symB v ⊢@{IProp GF} ComplSymsTokBag krate L Γ_symB S γt (spComplSyms v) := sp_symValErasedComplBag_to_ComplSymsTokBag krate L S γt Γ_symB v
end SplitPendingCoreCanaries
end Aeneas.IrisWP

