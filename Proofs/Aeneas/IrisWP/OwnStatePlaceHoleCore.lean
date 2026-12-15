/-
  Wave-3B Place-Hole Core: `LUpd1Steps`, Constrained `SymTyAppCompat`, Congruence /
  `.loanMut` / `.bot` / `HiTyRel` Bridges, & Persistent `SymCtxPlaceTrace`
  (`Aeneas.IrisWP.OwnStatePlaceHoleCore`).

  Core companion module imported by `Proofs.Aeneas.IrisWP.OwnStatePlaceHole` (depends ONLY on
  locked `M47` modules `OwnStateDagCore`, `OwnStateFrame`, `LLBC.ValOwnHoles`, and
  `LLBC.AstWPCore`, keeping each module cleanly `≤ 2,200` LoC):
  - **Section 1**: `LUpd1Steps` multi-step ghost-update wrapper (`LUpd1Steps 0 = LUpd1`,
      `last_lupd` / `last_lupd_steps` compatible).
  - **Section 2 (`[P1-1]`)**: Constrained `SymTyAppCompat` & `SymPolyTyCompat` over
      `env : HiTypeEnv T GF Eff pc` (replacing unconstrained leaf/opaque rules with `.hiResolved`
      and explicit `.refShr`, `.rawPtr`, `.fnPtr`, `.never`, `.slice`, `.unsafeCell` bindings,
      plus `.patternPoly`), `SymTyAppCompat.of_eqUpToRegions`, `resolve?_ok`, `sized_layout`,
      `ownPlace_loanMut_iff`, `ownPlace_bot_iff`, `HiEnvPolyCoherent` + `ownPlace_to_hiSem` /
      `ownNoAddr_to_hiSem` / `shrPlace_to_hiSem`, and recursive cross-`TyApp` congruence
      `ownPlace_congr_of_eqUpToRegions` / `ownNoAddr_congr_of_eqUpToRegions`.
  - **Section 3 (`[P1-2]`)**: `SymCtxTraversesSized`, `OwnValAtPlaceOrNoAddr`, persistent
      place-derivation trace predicates `SymCtxPlaceTrace` and `SymCtxOptPlaceTrace`,
      `SymCtxPlaceTrace_inbounds` / `SymCtxOptPlaceTrace_inbounds` (`LoanPlaceBounds` +
      sub-place / `Box` bounds derivation), and shared `NonPackedTy` / `OwnValLoanFrac`
      focusing helpers.
  - **Section 4 (`[P3]`)**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.OwnStateDagCore
import Proofs.Aeneas.IrisWP.OwnStateFrame
import Proofs.LLBC.ValOwnHoles
import Proofs.LLBC.AstWPCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `LUpd1Steps` Ghost-Step Wrapper (`M48..M56`) -/

section LUpd1StepsSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Multi-step extension of `LUpd1`: `LUpd1Steps 0` is definitionally `LUpd1`, and arbitrary
    `n : Nat` absorbs in 1 line into `LAstWP` via `last_lupd_steps` (when `[BIFUpdLaterCredits]`). -/
noncomputable def LUpd1Steps (n : Nat) (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (E F : CoPset) (P : IProp GF) : IProp GF :=
  iprop(LLBCFrame κ γt γf -∗ NaPool γt F -∗
    |={E}[∅]▷=>^[n] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F ∗ P))

theorem LUpd1Steps_zero_eq (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (E F : CoPset) (P : IProp GF) :
    LUpd1Steps 0 κ γt γf E F P = LUpd1 κ γt γf E F P := by
  unfold LUpd1Steps LUpd1 LUpd
  rfl

theorem LUpd1Steps_of_LUpd1 {κ : InstCtx T GF pc sem} {γt : LLBCThreadId} {γf : GName}
    {E F : CoPset} {P : IProp GF} :
    LUpd1 κ γt γf E F P ⊢@{IProp GF} LUpd1Steps 0 κ γt γf E F P := by
  rw [LUpd1Steps_zero_eq]

theorem LUpd1Steps_mono (n : Nat) (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {P Q : IProp GF} :
    ⊢@{IProp GF} (P -∗ Q) -∗ LUpd1Steps n κ γt γf E F P -∗ LUpd1Steps n κ γt γf E F Q := by
  unfold LUpd1Steps
  iintro Hpq Hupd Hframe Hpool
  have h1 : (P -∗ Q) ∗ (|={E}[∅]▷=>^[n] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F ∗ P)) ⊢@{IProp GF}
      |={E}[∅]▷=>^[n] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F ∗ Q) := by
    refine step_fupdN_frame_left.trans (step_fupdN_mono (fupd_frame_left.trans (BIFUpdate.mono ?_)))
    iintro ⟨Hw, Hfr, Hpl, HP⟩; iframe Hfr Hpl; iapply Hw; iexact HP
  iapply h1
  isplitl [Hpq]; · iexact Hpq
  · iapply Hupd $$ Hframe Hpool

theorem LUpd1Steps_of_fupd_steps (n : Nat) (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) {E F : CoPset} {P Q : IProp GF}
    (h : P ∗ NaPool γt F ⊢@{IProp GF} |={E}[∅]▷=>^[n] |={E}=> Q ∗ NaPool γt F) :
    P ⊢@{IProp GF} LUpd1Steps n κ γt γf E F Q := by
  unfold LUpd1Steps
  iintro HP Hframe Hpool
  have h1 : LLBCFrame κ γt γf ∗ (|={E}[∅]▷=>^[n] |={E}=> Q ∗ NaPool γt F) ⊢@{IProp GF}
      |={E}[∅]▷=>^[n] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F ∗ Q) := by
    refine step_fupdN_frame_left.trans (step_fupdN_mono (fupd_frame_left.trans (BIFUpdate.mono ?_)))
    iintro ⟨Hfr, HQ, Hpl⟩; iframe Hfr Hpl HQ
  iapply h1
  isplitl [Hframe]; · iexact Hframe
  · iapply h; iframe HP Hpool

omit [Target T] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem fupd_step_fupdN_elim {E : CoPset} :
    ∀ (n : Nat) (P : IProp GF),
      (|={E}=> |={E}[∅]▷=>^[n] |={E}=> P) ⊢@{IProp GF} |={E}[∅]▷=>^[n] |={E}=> P
  | 0, _ => by dsimp only [step_fupdN]; exact (fupd_idem (PROP := IProp GF)).1
  | _ + 1, _ => by
    dsimp only [step_fupdN]
    exact BIFUpdate.trans

theorem LUpd1Steps_trans {n₁ n₂ : Nat} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) {E F : CoPset} {P Q : IProp GF} :
    LUpd1Steps n₁ κ γt γf E F P -∗
    (P -∗ LUpd1Steps n₂ κ γt γf E F Q) -∗
    LUpd1Steps (n₁ + n₂) κ γt γf E F Q := by
  unfold LUpd1Steps
  iintro H1 H2 Hframe Hpool
  have h0 : (P -∗ LLBCFrame κ γt γf -∗ NaPool γt F -∗
        |={E}[∅]▷=>^[n₂] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F ∗ Q)) ∗
      (|={E}[∅]▷=>^[n₁] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F ∗ P)) ⊢@{IProp GF}
      |={E}[∅]▷=>^[n₁ + n₂] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F ∗ Q) := by
    refine step_fupdN_frame_left.trans ((step_fupdN_mono ?_).trans
      (step_fupdN_add (PROP := IProp GF)).2)
    refine (fupd_frame_left.trans (BIFUpdate.mono ?_)).trans (fupd_step_fupdN_elim n₂ _)
    iintro ⟨Hk, Hfr, Hpl, HP⟩
    iapply Hk $$ HP Hfr Hpl
  iapply h0
  isplitl [H2]; · iexact H2
  · iapply H1 $$ Hframe Hpool

end LUpd1StepsSection

/-! ## Section 2: `[P1-1]` Constrained `SymTyAppCompat` & Semantic Bridges -/

section SymTyAppCompatSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

mutual
  /-- Canonical region-stripped normal form of `SymTraitRef` (dropping `rs` lists completely so
      that `tr₁.eqUpToRegions tr₂ = true ↔ ophShapeEraseTr tr₁ = ophShapeEraseTr tr₂`). -/
  def ophShapeEraseTr : SymTraitRef → SymTraitRef
    | .clause cid => .clause cid
    | .parentClause b cid => .parentClause (ophShapeEraseTr b) cid
    | .itemClause b aid cid => .itemClause (ophShapeEraseTr b) aid cid
    | .traitImpl id rs ts cs trs =>
      .traitImpl id []
        (ts.attach.map fun ⟨t, ht⟩ =>
          have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
            SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
          ophShapeErase t) cs
        (trs.attach.map fun ⟨r, hr⟩ =>
          have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
            SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
          ophShapeEraseTr r)
    | .builtinOrAuto tid assocTys =>
      .builtinOrAuto tid (assocTys.attach.map fun ⟨⟨aid, t⟩, ht⟩ =>
        have : sizeOf t < 1 + tid + sizeOf assocTys := by
          have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        (aid, ophShapeErase t))
    | .selfId => .selfId
  termination_by tr => sizeOf tr

  /-- Canonical region-stripped normal form of `SymTy` (dropping `rs` lists on `.adt`/`.fnDef`
      and setting `.ref` regions to `.erased`). -/
  def ophShapeErase : SymTy → SymTy
    | .scalar s => .scalar s
    | .tuple elems =>
      .tuple (elems.attach.map fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        ophShapeErase e)
    | .array elem len => .array (ophShapeErase elem) len
    | .slice elem => .slice (ophShapeErase elem)
    | .adt id rs ts cs trs =>
      .adt id []
        (ts.attach.map fun ⟨e, he⟩ =>
          have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
          ophShapeErase e) cs
        (trs.attach.map fun ⟨r, hr⟩ =>
          have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
          ophShapeEraseTr r)
    | .box inner => .box (ophShapeErase inner)
    | .ref _ inner kind => .ref .erased (ophShapeErase inner) kind
    | .rawPtr inner kind => .rawPtr (ophShapeErase inner) kind
    | .pattern base pat => .pattern (ophShapeErase base) pat
    | .fnDef fp _ => .fnDef fp []
    | .fnPtr inputs output =>
      .fnPtr (inputs.attach.map fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        ophShapeErase e) (ophShapeErase output)
    | .typeVar vid => .typeVar vid
    | .traitType tr aid => .traitType (ophShapeEraseTr tr) aid
    | .never => .never
  termination_by t => sizeOf t
end

/-- Exact region-insensitive shape equality (`ophShapeErase τ₁ = ophShapeErase τ₂`), implied by
    both `τ₁.eqUpToRegions τ₂ = true` and `EqUpToRegions τ₁ τ₂`. -/
def RegionShapeEq (τ₁ τ₂ : SymTy) : Prop := ophShapeErase τ₁ = ophShapeErase τ₂

theorem RegionShapeEq.refl (τ : SymTy) : RegionShapeEq τ τ := rfl
theorem RegionShapeEq.symm {τ₁ τ₂ : SymTy} (h : RegionShapeEq τ₁ τ₂) : RegionShapeEq τ₂ τ₁ :=
  Eq.symm h
theorem RegionShapeEq.trans {τ₁ τ₂ τ₃ : SymTy} (h₁₂ : RegionShapeEq τ₁ τ₂)
    (h₂₃ : RegionShapeEq τ₂ τ₃) : RegionShapeEq τ₁ τ₃ := Eq.trans h₁₂ h₂₃

/-- Symbolic types that cannot be traversed past `.hole` by `SymCtxTraversesSized`:
    true leaves, `.unit` (`.tuple []`), and opaque/cell ADTs with no transparent fields. -/
def SymTyIsLeafOrOpaque (krate : Crate) : SymTy → Prop
  | .scalar _ | .tuple [] | .fnDef _ _ | .typeVar _ | .traitType _ _
  | .rawPtr _ _ | .fnPtr _ _ | .never | .ref _ _ .Shared | .slice _ => True
  | .adt id_s rs ts cs trs =>
    structFieldSymTys? krate id_s rs ts cs trs = none ∧
    ∀ vid d, enumVariantFieldSymTys? krate id_s vid d rs ts cs trs = none
  | _ => False

/-- `SymTy` ↔ `TyApp` structural & semantic compatibility over `env : HiTypeEnv T GF Eff pc`:
    - Unfolds `PolyTyDef` wrappers (`.TypeVar 0 vid`, `.Adt` `.Alias`, `.Pattern`).
    - Decomposes compound containers (`.tuple`, `.adt` struct/enum, `.array`, `.ref _ _ .Mut`,
      `.box` / `adt.isBox`) with `NonPackedTy` and sized child layout bounds.
    - Binds `HiTyRel`-resolved types via `.hiResolved` (up to `eqUpToRegions`) and binds
      non-`HiTyRel` leaves explicitly via `.refShr`, `.rawPtr`, `.fnPtr`, `.never`, `.slice`,
      and `.unsafeCell` so `t : TyApp` is always well-resolved. -/
inductive SymTyAppCompat (env : HiTypeEnv T GF Eff pc) : SymTy → TyApp → Prop where
  | typeVar {τ : SymTy} {id vid : Nat} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {a : TyApp} {rty : ResolvedTy} {rTys : List ResolvedTy}
      {rTrs : List ResolvedTraitRef} :
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.TypeVar 0 vid) →
      tyApps[vid]? = some a →
      TyApp.resolve? T pc env.hκ.toInstCtx a false 64 = .ok rty →
      rty.pointee.layout.isSized = true →
      SymTyAppCompat env τ a →
      SymTyAppCompat env τ (.poly id tyApps cArgs trArgs)
  | adtAlias {τ : SymTy} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {rty : ResolvedTy} {rTys : List ResolvedTy}
      {rTrs : List ResolvedTraitRef} {declId : Nat} {tArgs : List PolyTyId}
      {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl}
      {inner : PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef} :
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      findAdt? pc.bundle declId = .ok adt →
      adt.kind = .Alias inner →
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      TyApp.resolve? T pc env.hκ.toInstCtx
        (TyApp.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) false 64 = .ok rty →
      (∀ γt' p_a u,
        evalOwnPlace env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx)
          (TyApp.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) γt' p_a u 63 ⊣⊢@{IProp GF}
          (evalTyAppPreds env.hκ.toInstCtx
            (TyApp.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
              (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).ownPlace γt' p_a u) →
      (∀ γt' u,
        evalOwnNoAddr env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx)
          (TyApp.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) γt' u 63 ⊣⊢@{IProp GF}
          (evalTyAppPreds env.hκ.toInstCtx
            (TyApp.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
              (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).ownNoAddr γt' u) →
      (∀ γt' q p_a u,
        (evalTyAppPreds env.hκ.toInstCtx (.poly id tyApps cArgs trArgs)).shrPlace γt' q p_a u ⊣⊢@{IProp GF}
          (evalTyAppPreds env.hκ.toInstCtx
            (TyApp.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
              (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).shrPlace γt' q p_a u) →
      SymTyAppCompat env τ
        (TyApp.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) →
      SymTyAppCompat env τ (.poly id tyApps cArgs trArgs)
  | patternPoly {τ : SymTy} {id base : PolyTyId} {pat? : Option PrimPattern}
      {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty rty_b : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} :
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Pattern base pat?) →
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly base tyApps cArgs trArgs) false 64 = .ok rty_b →
      rty_b.ty = rty.ty →
      (∀ γt' p_a u,
        (evalTyAppPreds env.hκ.toInstCtx (.poly id tyApps cArgs trArgs)).ownPlace γt' p_a u ⊣⊢@{IProp GF}
          (evalTyAppPreds env.hκ.toInstCtx (.poly base tyApps cArgs trArgs)).ownPlace γt' p_a u) →
      (∀ γt' u,
        (evalTyAppPreds env.hκ.toInstCtx (.poly id tyApps cArgs trArgs)).ownNoAddr γt' u ⊣⊢@{IProp GF}
          (evalTyAppPreds env.hκ.toInstCtx (.poly base tyApps cArgs trArgs)).ownNoAddr γt' u) →
      (∀ γt' q p_a u,
        (evalTyAppPreds env.hκ.toInstCtx (.poly id tyApps cArgs trArgs)).shrPlace γt' q p_a u ⊣⊢@{IProp GF}
          (evalTyAppPreds env.hκ.toInstCtx (.poly base tyApps cArgs trArgs)).shrPlace γt' q p_a u) →
      SymTyAppCompat env τ (.poly base tyApps cArgs trArgs) →
      SymTyAppCompat env τ (.poly id tyApps cArgs trArgs)
  | patternSym {base : SymTy} {pat : TypePattern} {t : TyApp} :
      (∀ e, ovsStripPatternsCore base ≠ .slice e) →
      SymTyAppCompat env base t →
      SymTyAppCompat env (.pattern base pat) t
  | structTuple {τs : List SymTy} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {rty : ResolvedTy} {rTys : List ResolvedTy}
      {rTrs : List ResolvedTraitRef} {declId : Nat} {tArgs : List PolyTyId}
      {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl}
      {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
      {sizedFields : List (Offset × _root_.MiniRust.Ty)} {head : TupleHeadLayout} :
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      findAdt? pc.bundle declId = .ok adt →
      adt.kind = .Struct fields →
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none →
      adt.isBox = false →
      (adt.isUnsafeCell || adt.isUnsafePinned) = false →
      rty.ty = .Tuple sizedFields head none →
      NonPackedTy T rty.ty = true →
      τs.length = sizedFields.length →
      τs.length = fields.length →
      (∀ (i : Nat) ti off fty,
        (fields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti →
        sizedFields[i]? = some (off, fty) →
        ∃ rty_i subSz subAl,
          TyApp.resolve? T pc env.hκ.toInstCtx ti false 64 = .ok rty_i ∧
          rty_i.ty = fty ∧
          fty.layout? T = some (.Sized subSz subAl) ∧
          off.raw + subSz.raw ≤ head.headSizeAndAlign.1.raw) →
      (∀ (i : Nat) τᵢ ti, τs[i]? = some τᵢ →
        (fields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti →
        SymTyAppCompat env τᵢ ti) →
      SymTyAppCompat env (.tuple τs) (.poly id tyApps cArgs trArgs)
  | structAdt {id_s : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
      {cs : List Int} {trs : List SymTraitRef} {fTys : List SymTy}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {rty : ResolvedTy} {rTys : List ResolvedTy}
      {rTrs : List ResolvedTraitRef} {declId : Nat} {tArgs : List PolyTyId}
      {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl}
      {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
      {sizedFields : List (Offset × _root_.MiniRust.Ty)} {head : TupleHeadLayout} :
      structFieldSymTys? env.krate id_s rs ts cs trs = some fTys →
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      findAdt? pc.bundle declId = .ok adt →
      adt.kind = .Struct fields →
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none →
      adt.isBox = false →
      (adt.isUnsafeCell || adt.isUnsafePinned) = false →
      rty.ty = .Tuple sizedFields head none →
      NonPackedTy T rty.ty = true →
      fTys.length = sizedFields.length →
      fTys.length = fields.length →
      (∀ vid d, enumVariantFieldSymTys? env.krate id_s vid d rs ts cs trs = none) →
      (∀ (i : Nat) ti off fty,
        (fields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti →
        sizedFields[i]? = some (off, fty) →
        ∃ rty_i subSz subAl,
          TyApp.resolve? T pc env.hκ.toInstCtx ti false 64 = .ok rty_i ∧
          rty_i.ty = fty ∧
          fty.layout? T = some (.Sized subSz subAl) ∧
          off.raw + subSz.raw ≤ head.headSizeAndAlign.1.raw) →
      (∀ (i : Nat) τᵢ ti, fTys[i]? = some τᵢ →
        (fields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti →
        SymTyAppCompat env τᵢ ti) →
      SymTyAppCompat env (.adt id_s rs ts cs trs) (.poly id tyApps cArgs trArgs)
  | enumAdt {id_s : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
      {cs : List Int} {trs : List SymTraitRef}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {rty : ResolvedTy} {rTys : List ResolvedTy}
      {rTrs : List ResolvedTraitRef} {declId : Nat} {tArgs : List PolyTyId}
      {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl}
      {variants : List (String × Int × List PolyTyId)}
      {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
      {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator}
      {size : Size} {align : Align} :
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      findAdt? pc.bundle declId = .ok adt →
      adt.kind = .Enum variants →
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none →
      adt.isBox = false →
      (adt.isUnsafeCell || adt.isUnsafePinned) = false →
      rty.ty = .Enum vmap dt disc size align →
      NonPackedTy T rty.ty = true →
      (hno_struct : structFieldSymTys? env.krate id_s rs ts cs trs = none) →
      (∀ (vid : VariantId) (d : Int) (vTys : List SymTy),
        enumVariantFieldSymTys? env.krate id_s vid d rs ts cs trs = some vTys →
        ∃ (vName : String) (vFields : List PolyTyId) (var : Variant)
          (vSized : List (Offset × _root_.MiniRust.Ty)) (vHead : TupleHeadLayout),
          variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields) ∧
          vmap.get d = some var ∧
          var.ty = _root_.MiniRust.Ty.Tuple vSized vHead none ∧
          vTys.length = vSized.length ∧ vTys.length = vFields.length) →
      (∀ (vid : VariantId) (d : Int) (vTys : List SymTy)
          (vName : String) (vFields : List PolyTyId) (var : Variant)
          (vSized : List (Offset × _root_.MiniRust.Ty)) (vHead : TupleHeadLayout),
        enumVariantFieldSymTys? env.krate id_s vid d rs ts cs trs = some vTys →
        variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields) →
        vmap.get d = some var →
        var.ty = _root_.MiniRust.Ty.Tuple vSized vHead none →
        ∀ (i : Nat) ti off fty,
          (vFields.map (fun fid => TyApp.poly fid
            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti →
          vSized[i]? = some (off, fty) →
          ∃ rty_i subSz subAl,
            TyApp.resolve? T pc env.hκ.toInstCtx ti false 64 = .ok rty_i ∧
            rty_i.ty = fty ∧
            fty.layout? T = some (.Sized subSz subAl) ∧
            off.raw + subSz.raw ≤ size.raw) →
      (∀ (vid : VariantId) (d : Int) (vTys : List SymTy)
          (vName : String) (vFields : List PolyTyId) (var : Variant)
          (vSized : List (Offset × _root_.MiniRust.Ty)) (vHead : TupleHeadLayout),
        enumVariantFieldSymTys? env.krate id_s vid d rs ts cs trs = some vTys →
        variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields) →
        vmap.get d = some var →
        var.ty = _root_.MiniRust.Ty.Tuple vSized vHead none →
        ∀ (i : Nat) τᵢ ti, vTys[i]? = some τᵢ →
          (vFields.map (fun fid => TyApp.poly fid
            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti →
          SymTyAppCompat env τᵢ ti) →
      SymTyAppCompat env (.adt id_s rs ts cs trs) (.poly id tyApps cArgs trArgs)
  | array {elemTy : SymTy} {len : Nat}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty rty_el : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {elem : PolyTyId} {count : PolyConst} {mElem : _root_.MiniRust.Ty} {mCount : Int}
      {arrSz elemSz : Size} {elemAl : Align} :
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Array elem count) →
      rty.ty = .Array mElem mCount →
      rty.ty.layout? T = some (LayoutStrategy.Sized arrSz elemAl) →
      mElem.layout? T = some (LayoutStrategy.Sized elemSz elemAl) →
      elemAl.isAligned elemSz.bytes = true →
      len * elemSz.raw ≤ arrSz.raw →
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly elem tyApps cArgs trArgs) false 64 = .ok rty_el →
      rty_el.ty = mElem →
      len = mCount.toNat →
      SymTyAppCompat env elemTy (.poly elem tyApps cArgs trArgs) →
      SymTyAppCompat env (.array elemTy len) (.poly id tyApps cArgs trArgs)
  | refMut {ρ : RegionVar} {innerTy : SymTy}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {inner : PolyTyId} {sz : Size} {al : Align} :
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner) →
      rty.ty.layout? T = some (.Sized sz al) →
      SymTyAppCompat env innerTy (.poly inner tyApps cArgs trArgs) →
      SymTyAppCompat env (.ref ρ innerTy .Mut) (.poly id tyApps cArgs trArgs)
  | box {innerTy : SymTy}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {inner : PolyTyId} {alloc? : Option PolyTyId} {sz : Size} {al : Align} :
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Box inner alloc?) →
      rty.ty.layout? T = some (.Sized sz al) →
      SymTyAppCompat env innerTy (.poly inner tyApps cArgs trArgs) →
      SymTyAppCompat env (.box innerTy) (.poly id tyApps cArgs trArgs)
  | adtBox {innerTy : SymTy}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
      {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
      {inner : PolyTyId} {sz : Size} {al : Align} :
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      findAdt? pc.bundle declId = .ok adt →
      (∀ inner', adt.kind ≠ .Alias inner') →
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none →
      adt.isBox = true →
      tArgs[0]? = some inner →
      rty.ty.layout? T = some (.Sized sz al) →
      SymTyAppCompat env innerTy (.poly inner tyApps cArgs trArgs) →
      SymTyAppCompat env (.box innerTy) (.poly id tyApps cArgs trArgs)
  | hiResolved {τ₀ τ : SymTy} {t : TyApp} {H : HiTyRel T GF Eff pc} {rty : ResolvedTy} :
      SymTyIsLeafOrOpaque env.krate τ₀ →
      RegionShapeEq τ₀ τ →
      env.resolve? τ₀ = some H →
      H.semInterp.resolvedTy.pointee.layout.isSized = true →
      TyApp.resolve? T pc env.hκ.toInstCtx t false 64 = .ok rty →
      rty.ty = H.semInterp.resolvedTy.ty →
      rty.pointee = H.semInterp.resolvedTy.pointee →
      (∀ γt p v, (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p v ⊣⊢@{IProp GF}
        H.semInterp.ownPlace γt p v) →
      (∀ γt v, (evalTyAppPreds env.hκ.toInstCtx t).ownNoAddr γt v ⊣⊢@{IProp GF}
        H.semInterp.ownNoAddr γt v) →
      (∀ γt q p v, (evalTyAppPreds env.hκ.toInstCtx t).shrPlace γt q p v ⊣⊢@{IProp GF}
        H.semInterp.shrPlace γt q p v) →
      SymTyAppCompat env τ t
  | refShr {ρ : RegionVar} {innerTy : SymTy}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {inner : PolyTyId} {sz : Size} {al : Align} :
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Ref .Immutable inner) →
      rty.ty.layout? T = some (.Sized sz al) →
      SymTyAppCompat env innerTy (.poly inner tyApps cArgs trArgs) →
      SymTyAppCompat env (.ref ρ innerTy .Shared) (.poly id tyApps cArgs trArgs)
  | rawPtr {innerTy : SymTy} {pk : RefKind}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {pointee : PolyTyId} {sz : Size} {al : Align} :
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.RawPtr pointee) →
      rty.ty.layout? T = some (.Sized sz al) →
      SymTyAppCompat env (.rawPtr innerTy pk) (.poly id tyApps cArgs trArgs)
  | fnPtr {ins : List SymTy} {out : SymTy}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {sz : Size} {al : Align} :
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok .FnPtr →
      rty.ty.layout? T = some (.Sized sz al) →
      SymTyAppCompat env (.fnPtr ins out) (.poly id tyApps cArgs trArgs)
  | never
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {sz : Size} {al : Align} :
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok .Never →
      rty.ty.layout? T = some (.Sized sz al) →
      SymTyAppCompat env .never (.poly id tyApps cArgs trArgs)
  | slice {elemTy : SymTy}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {elem : PolyTyId} :
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Slice elem) →
      (∀ e, RegionShapeEq e elemTy → isUnsizedTarget env (.slice e) = true) →
      SymTyAppCompat env elemTy (.poly elem tyApps cArgs trArgs) →
      SymTyAppCompat env (.slice elemTy) (.poly id tyApps cArgs trArgs)
  | unsafeCell {id_s : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
      {cs : List Int} {trs : List SymTraitRef}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
      {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
      {sz : Size} {al : Align} :
      structFieldSymTys? env.krate id_s rs ts cs trs = none →
      (∀ vid d, enumVariantFieldSymTys? env.krate id_s vid d rs ts cs trs = none) →
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      findAdt? pc.bundle declId = .ok adt →
      (∀ inner', adt.kind ≠ .Alias inner') →
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none →
      adt.isBox = false →
      (adt.isUnsafeCell || adt.isUnsafePinned) = true →
      rty.ty.layout? T = some (.Sized sz al) →
      SymTyAppCompat env (.adt id_s rs ts cs trs) (.poly id tyApps cArgs trArgs)

/-- PolyTyId-indexed compatibility shorthand (`TyApp.ofPoly env.hκ.toInstCtx pty`). -/
abbrev SymPolyTyCompat (env : HiTypeEnv T GF Eff pc) (τ : SymTy) (pty : PolyTyId) : Prop :=
  SymTyAppCompat env τ (TyApp.ofPoly env.hκ.toInstCtx pty)

/-- Direct `.hiResolved` constructor when `env.resolve? τ = some H` holds on leaf/opaque `τ`. -/
theorem SymTyAppCompat.ofHiResolved {env : HiTypeEnv T GF Eff pc}
    {τ : SymTy} {t : TyApp} {H : HiTyRel T GF Eff pc} {rty : ResolvedTy}
    (hleaf : SymTyIsLeafOrOpaque env.krate τ)
    (hres_hi : env.resolve? τ = some H)
    (hsz_hi : H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hres_t : TyApp.resolve? T pc env.hκ.toInstCtx t false 64 = .ok rty)
    (hty : rty.ty = H.semInterp.resolvedTy.ty)
    (hpt : rty.pointee = H.semInterp.resolvedTy.pointee)
    (hown : ∀ γt p v, (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p v ⊣⊢@{IProp GF}
      H.semInterp.ownPlace γt p v)
    (hna : ∀ γt v, (evalTyAppPreds env.hκ.toInstCtx t).ownNoAddr γt v ⊣⊢@{IProp GF}
      H.semInterp.ownNoAddr γt v)
    (hshr : ∀ γt q p v, (evalTyAppPreds env.hκ.toInstCtx t).shrPlace γt q p v ⊣⊢@{IProp GF}
      H.semInterp.shrPlace γt q p v) :
    SymTyAppCompat env τ t :=
  .hiResolved hleaf (RegionShapeEq.refl τ) hres_hi hsz_hi hres_t hty hpt hown hna hshr

/-! ### 2.1 `RegionShapeEq`, `EqUpToRegions`, & `eqUpToRegions` Closure of `SymTyAppCompat` -/

private theorem oph_congr2 {α β γ : Type} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by
  rw [ha, hb]

private theorem oph_attach_map_eq {α β : Type} (xs : List α) (f : α → β)
    (g : {x : α // x ∈ xs} → β) (h : ∀ p, g p = f p.1) :
    xs.attach.map g = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.map_cons, List.map_cons, List.map_map]
    exact oph_congr2 List.cons (h ⟨x, .head _⟩) (ih (fun p => g ⟨p.1, .tail _ p.2⟩) (fun p => h _))

private theorem oph_map_eq_length {α β : Type} {xs ys : List α} {f : α → β}
    (h : xs.map f = ys.map f) : xs.length = ys.length := by
  simpa using congrArg List.length h

private theorem oph_map_eq_getElem? {α β : Type} {xs ys : List α} {f : α → β}
    (h : xs.map f = ys.map f) (i : Nat) :
    xs[i]?.map f = ys[i]?.map f := by
  rw [← List.getElem?_map, ← List.getElem?_map, h]

mutual
  private theorem oph_substGenerics_shape
      {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {trs₁ trs₂ : List SymTraitRef}
      (hts : ts₁.map ophShapeErase = ts₂.map ophShapeErase)
      (htrs : trs₁.map ophShapeEraseTr = trs₂.map ophShapeEraseTr) :
      ∀ (τ : SymTy),
        ophShapeErase (SymTy.substGenerics rs₁ ts₁ trs₁ τ) =
          ophShapeErase (SymTy.substGenerics rs₂ ts₂ trs₂ τ)
    | .scalar _ => by
      rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def]
    | .never => by
      rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def]
    | .fnDef _ _ => by
      rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def,
          ophShapeErase.eq_def, ophShapeErase.eq_def]
    | .typeVar vid => by
      simp only [SymTy.substGenerics]
      have hg := oph_map_eq_getElem? hts vid
      cases h1 : ts₁[vid]? <;> cases h2 : ts₂[vid]? <;> simp_all
    | .array elem len => by
      simp only [SymTy.substGenerics, ophShapeErase]
      exact congrArg (SymTy.array · len) (oph_substGenerics_shape hts htrs elem)
    | .slice elem => by
      simp only [SymTy.substGenerics, ophShapeErase]
      exact congrArg SymTy.slice (oph_substGenerics_shape hts htrs elem)
    | .box inner => by
      simp only [SymTy.substGenerics, ophShapeErase]
      exact congrArg SymTy.box (oph_substGenerics_shape hts htrs inner)
    | .ref _ inner rk => by
      simp only [SymTy.substGenerics, ophShapeErase]
      exact congrArg (SymTy.ref .erased · rk) (oph_substGenerics_shape hts htrs inner)
    | .rawPtr inner pk => by
      simp only [SymTy.substGenerics, ophShapeErase]
      exact congrArg (SymTy.rawPtr · pk) (oph_substGenerics_shape hts htrs inner)
    | .pattern base pat => by
      simp only [SymTy.substGenerics, ophShapeErase]
      exact congrArg (SymTy.pattern · pat) (oph_substGenerics_shape hts htrs base)
    | .tuple elems => by
      rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def,
          ophShapeErase.eq_def, ophShapeErase.eq_def]; dsimp only
      rw [oph_attach_map_eq _ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq _ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTy.substGenerics rs₁ ts₁ trs₁) _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTy.substGenerics rs₂ ts₂ trs₂) _ (fun _ => rfl)]
      exact congrArg SymTy.tuple (oph_substGenericsList_shape hts htrs elems)
    | .fnPtr ins out => by
      rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def,
          ophShapeErase.eq_def, ophShapeErase.eq_def]; dsimp only
      rw [oph_attach_map_eq _ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq _ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTy.substGenerics rs₁ ts₁ trs₁) _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTy.substGenerics rs₂ ts₂ trs₂) _ (fun _ => rfl)]
      exact oph_congr2 SymTy.fnPtr (oph_substGenericsList_shape hts htrs ins)
        (oph_substGenerics_shape hts htrs out)
    | .traitType tr aid => by
      simp only [SymTy.substGenerics, ophShapeErase]
      exact congrArg (SymTy.traitType · aid) (oph_substGenericsTr_shape hts htrs tr)
    | .adt id rs ts cs trs => by
      rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def,
          ophShapeErase.eq_def, ophShapeErase.eq_def]; dsimp only
      rw [oph_attach_map_eq _ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq _ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq _ ophShapeEraseTr _ (fun _ => rfl),
          oph_attach_map_eq _ ophShapeEraseTr _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTy.substGenerics rs₁ ts₁ trs₁) _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTy.substGenerics rs₂ ts₂ trs₂) _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTraitRef.substGenerics rs₁ ts₁ trs₁) _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTraitRef.substGenerics rs₂ ts₂ trs₂) _ (fun _ => rfl),
          oph_substGenericsList_shape hts htrs ts,
          oph_substGenericsTrList_shape hts htrs trs]

  private theorem oph_substGenericsList_shape
      {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {trs₁ trs₂ : List SymTraitRef}
      (hts : ts₁.map ophShapeErase = ts₂.map ophShapeErase)
      (htrs : trs₁.map ophShapeEraseTr = trs₂.map ophShapeEraseTr) :
      ∀ (xs : List SymTy),
        (xs.map (SymTy.substGenerics rs₁ ts₁ trs₁)).map ophShapeErase =
        (xs.map (SymTy.substGenerics rs₂ ts₂ trs₂)).map ophShapeErase
    | [] => rfl
    | x :: xs => by
      simp only [List.map_cons]
      exact oph_congr2 List.cons (oph_substGenerics_shape hts htrs x)
        (oph_substGenericsList_shape hts htrs xs)

  private theorem oph_substGenericsTr_shape
      {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {trs₁ trs₂ : List SymTraitRef}
      (hts : ts₁.map ophShapeErase = ts₂.map ophShapeErase)
      (htrs : trs₁.map ophShapeEraseTr = trs₂.map ophShapeEraseTr) :
      ∀ (tr : SymTraitRef),
        ophShapeEraseTr (SymTraitRef.substGenerics rs₁ ts₁ trs₁ tr) =
          ophShapeEraseTr (SymTraitRef.substGenerics rs₂ ts₂ trs₂ tr)
    | .clause cid => by
      simp only [SymTraitRef.substGenerics]
      have hg := oph_map_eq_getElem? htrs cid
      cases h1 : trs₁[cid]? <;> cases h2 : trs₂[cid]? <;> simp_all
    | .parentClause base cid => by
      simp only [SymTraitRef.substGenerics, ophShapeEraseTr]
      exact congrArg (SymTraitRef.parentClause · cid) (oph_substGenericsTr_shape hts htrs base)
    | .itemClause base aid cid => by
      simp only [SymTraitRef.substGenerics, ophShapeEraseTr]
      exact congrArg (SymTraitRef.itemClause · aid cid) (oph_substGenericsTr_shape hts htrs base)
    | .selfId => by rw [SymTraitRef.substGenerics.eq_def, SymTraitRef.substGenerics.eq_def]
    | .traitImpl implId rs ts cs trs => by
      rw [SymTraitRef.substGenerics.eq_def, SymTraitRef.substGenerics.eq_def,
          ophShapeEraseTr.eq_def, ophShapeEraseTr.eq_def]; dsimp only
      rw [oph_attach_map_eq _ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq _ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq _ ophShapeEraseTr _ (fun _ => rfl),
          oph_attach_map_eq _ ophShapeEraseTr _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTy.substGenerics rs₁ ts₁ trs₁) _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTy.substGenerics rs₂ ts₂ trs₂) _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTraitRef.substGenerics rs₁ ts₁ trs₁) _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTraitRef.substGenerics rs₂ ts₂ trs₂) _ (fun _ => rfl),
          oph_substGenericsList_shape hts htrs ts,
          oph_substGenericsTrList_shape hts htrs trs]
    | .builtinOrAuto tid assocTys => by
      rw [SymTraitRef.substGenerics.eq_def, SymTraitRef.substGenerics.eq_def,
          ophShapeEraseTr.eq_def, ophShapeEraseTr.eq_def]; dsimp only
      rw [oph_attach_map_eq assocTys (fun (p : AssocTypeId × SymTy) => (p.1, SymTy.substGenerics rs₁ ts₁ trs₁ p.2)) _ (fun ⟨(_, _), _⟩ => rfl),
          oph_attach_map_eq assocTys (fun (p : AssocTypeId × SymTy) => (p.1, SymTy.substGenerics rs₂ ts₂ trs₂ p.2)) _ (fun ⟨(_, _), _⟩ => rfl),
          oph_attach_map_eq _ (fun (p : AssocTypeId × SymTy) => (p.1, ophShapeErase p.2)) _ (fun ⟨(_, _), _⟩ => rfl),
          oph_attach_map_eq _ (fun (p : AssocTypeId × SymTy) => (p.1, ophShapeErase p.2)) _ (fun ⟨(_, _), _⟩ => rfl)]
      exact congrArg (SymTraitRef.builtinOrAuto tid) (oph_substGenericsAssoc_shape hts htrs assocTys)

  private theorem oph_substGenericsTrList_shape
      {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {trs₁ trs₂ : List SymTraitRef}
      (hts : ts₁.map ophShapeErase = ts₂.map ophShapeErase)
      (htrs : trs₁.map ophShapeEraseTr = trs₂.map ophShapeEraseTr) :
      ∀ (xs : List SymTraitRef),
        (xs.map (SymTraitRef.substGenerics rs₁ ts₁ trs₁)).map ophShapeEraseTr =
        (xs.map (SymTraitRef.substGenerics rs₂ ts₂ trs₂)).map ophShapeEraseTr
    | [] => rfl
    | x :: xs => by
      simp only [List.map_cons]
      exact oph_congr2 List.cons (oph_substGenericsTr_shape hts htrs x)
        (oph_substGenericsTrList_shape hts htrs xs)

  private theorem oph_substGenericsAssoc_shape
      {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {trs₁ trs₂ : List SymTraitRef}
      (hts : ts₁.map ophShapeErase = ts₂.map ophShapeErase)
      (htrs : trs₁.map ophShapeEraseTr = trs₂.map ophShapeEraseTr) :
      ∀ (xs : List (AssocTypeId × SymTy)),
        (xs.map fun p => (p.1, SymTy.substGenerics rs₁ ts₁ trs₁ p.2)).map (fun p => (p.1, ophShapeErase p.2)) =
        (xs.map fun p => (p.1, SymTy.substGenerics rs₂ ts₂ trs₂ p.2)).map (fun p => (p.1, ophShapeErase p.2))
    | [] => rfl
    | (aid, t) :: xs => by
      simp only [List.map_cons]
      exact oph_congr2 List.cons (congrArg (Prod.mk aid) (oph_substGenerics_shape hts htrs t))
        (oph_substGenericsAssoc_shape hts htrs xs)
end

private theorem oph_ovsStripPatternsCore_not_slice_of_shape :
    ∀ {τ₁ τ₂ : SymTy},
      RegionShapeEq τ₁ τ₂ →
      (∀ e, ovsStripPatternsCore τ₁ ≠ .slice e) →
      (∀ e, ovsStripPatternsCore τ₂ ≠ .slice e)
  | .pattern b₁ _, τ₂, heq, h1 => by
    cases τ₂ with
    | pattern b₂ _ =>
      unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq
      injection heq with hb _
      have h1' : ∀ e, ovsStripPatternsCore b₁ ≠ .slice e := by
        simpa [ovsStripPatternsCore] using h1
      simpa [ovsStripPatternsCore] using oph_ovsStripPatternsCore_not_slice_of_shape hb h1'
    | _ =>
      unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq
      cases heq
  | .slice e₁, _, _, h1 => False.elim (h1 e₁ rfl)
  | .scalar _, τ₂, heq, _ | .tuple _, τ₂, heq, _ | .array _ _, τ₂, heq, _
  | .adt _ _ _ _ _, τ₂, heq, _ | .box _, τ₂, heq, _ | .ref _ _ _, τ₂, heq, _
  | .rawPtr _ _, τ₂, heq, _ | .fnDef _ _, τ₂, heq, _ | .fnPtr _ _, τ₂, heq, _
  | .typeVar _, τ₂, heq, _ | .traitType _ _, τ₂, heq, _ | .never, τ₂, heq, _ => by
    cases τ₂ with
    | pattern _ _ | slice _ =>
      unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq
      cases heq
    | _ => intro _ h; simp [ovsStripPatternsCore] at h

private theorem oph_structFieldSymTys?_shape (krate : Crate) (id : TypeDeclId)
    (rs₁ rs₂ : List RegionVar) (ts₁ ts₂ : List SymTy) (cs : List Int)
    (trs₁ trs₂ : List SymTraitRef)
    (hts : ts₁.map ophShapeErase = ts₂.map ophShapeErase)
    (htrs : trs₁.map ophShapeEraseTr = trs₂.map ophShapeEraseTr) :
    (structFieldSymTys? krate id rs₁ ts₁ cs trs₁).map (List.map ophShapeErase) =
      (structFieldSymTys? krate id rs₂ ts₂ cs trs₂).map (List.map ophShapeErase) := by
  unfold structFieldSymTys?
  cases htd : (krate.typeDecls[id]?).join with
  | none => rfl
  | some td =>
    dsimp only
    cases hk : td.kind with
    | Struct fields =>
      dsimp only
      cases hraw : SymTy.ofLLBCTyList? krate 16 (fields.map fun f => substLLBCConstsSym cs f.ty) 0 with
      | none => rfl
      | some rawTys =>
        simp only [Option.map_some, List.map_map, Function.comp_def]
        exact congrArg some (List.map_congr_left fun raw _ => oph_substGenerics_shape hts htrs raw)
    | _ => rfl

private theorem oph_enumVariantFieldSymTys?_shape (krate : Crate) (id : TypeDeclId)
    (vid : VariantId) (disc : Int)
    (rs₁ rs₂ : List RegionVar) (ts₁ ts₂ : List SymTy) (cs : List Int)
    (trs₁ trs₂ : List SymTraitRef)
    (hts : ts₁.map ophShapeErase = ts₂.map ophShapeErase)
    (htrs : trs₁.map ophShapeEraseTr = trs₂.map ophShapeEraseTr) :
    (enumVariantFieldSymTys? krate id vid disc rs₁ ts₁ cs trs₁).map (List.map ophShapeErase) =
      (enumVariantFieldSymTys? krate id vid disc rs₂ ts₂ cs trs₂).map (List.map ophShapeErase) := by
  unfold enumVariantFieldSymTys?
  cases htd : (krate.typeDecls[id]?).join with
  | none => rfl
  | some td =>
    dsimp only
    cases hk : td.kind with
    | Enum variants =>
      dsimp only
      cases hv : variants[vid]? with
      | none => rfl
      | some vd =>
        dsimp only
        split
        · cases hraw : SymTy.ofLLBCTyList? krate 16
              (vd.fields.map fun f => substLLBCConstsSym cs f.ty) 0 with
          | none => rfl
          | some rawTys =>
            simp only [Option.map_some, List.map_map, Function.comp_def]
            exact congrArg some (List.map_congr_left fun raw _ => oph_substGenerics_shape hts htrs raw)
        · rfl
    | _ => rfl

private theorem oph_adt_shape_parts {i1 i2 : TypeDeclId} {r1 r2 : List RegionVar}
    {ts1 ts2 : List SymTy} {cs1 cs2 : List Int} {trs1 trs2 : List SymTraitRef}
    (heq : RegionShapeEq (.adt i1 r1 ts1 cs1 trs1) (.adt i2 r2 ts2 cs2 trs2)) :
    i1 = i2 ∧ cs1 = cs2 ∧
      ts1.map ophShapeErase = ts2.map ophShapeErase ∧
      trs1.map ophShapeEraseTr = trs2.map ophShapeEraseTr := by
  unfold RegionShapeEq at heq
  rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq
  dsimp only at heq
  rw [oph_attach_map_eq ts1 ophShapeErase _ (fun _ => rfl),
      oph_attach_map_eq ts2 ophShapeErase _ (fun _ => rfl),
      oph_attach_map_eq trs1 ophShapeEraseTr _ (fun _ => rfl),
      oph_attach_map_eq trs2 ophShapeEraseTr _ (fun _ => rfl)] at heq
  injection heq with hi _ hts hcs htrs
  exact ⟨hi, hcs, hts, htrs⟩

/-- `RegionShapeEq` invariance of `SymTyAppCompat`. -/
theorem SymTyAppCompat.of_regionShapeEq {env : HiTypeEnv T GF Eff pc}
    {τ₁ τ₂ : SymTy} {t : TyApp}
    (hcomp : SymTyAppCompat env τ₁ t) (heq : RegionShapeEq τ₁ τ₂) :
    SymTyAppCompat env τ₂ t := by
  induction hcomp generalizing τ₂ with
  | typeVar hres hrl htrs hgp harg hres_a hsz _ ih =>
    exact .typeVar hres hrl htrs hgp harg hres_a hsz (ih heq)
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid hfOwn hfNA hfShr _ ih =>
    exact .adtAlias hres hrl htrs hgp hadt hkind hct hres_mid hfOwn hfNA hfShr (ih heq)
  | patternPoly hres hrl htrs hgp hres_b hty hfOwn hfNA hfShr _ ih =>
    exact .patternPoly hres hrl htrs hgp hres_b hty hfOwn hfNA hfShr (ih heq)
  | patternSym hnsl _ ih =>
    cases τ₂ with
    | pattern b₂ p₂ =>
      unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq
      injection heq with hb _
      exact .patternSym (oph_ovsStripPatternsCore_not_slice_of_shape hb hnsl) (ih hb)
    | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq
  | @structTuple τs₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hnp hlen1 hlen2 hlay _ ih =>
    cases τ₂ with
    | tuple τs₂ =>
      unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq
      dsimp only at heq
      rw [oph_attach_map_eq τs₁ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq τs₂ ophShapeErase _ (fun _ => rfl)] at heq
      injection heq with hts
      have hlen_eq : τs₁.length = τs₂.length := oph_map_eq_length hts
      refine .structTuple hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hnp
        (hlen_eq.symm.trans hlen1) (hlen_eq.symm.trans hlen2) hlay (fun i τ₂i ti hτ₂i hti => ?_)
      have hg := oph_map_eq_getElem? hts i; rw [hτ₂i] at hg
      cases hτ₁i : τs₁[i]? with
      | none => simp [hτ₁i] at hg
      | some τ₁i =>
        simp only [hτ₁i, Option.map_some, Option.some.injEq] at hg
        exact ih i τ₁i ti hτ₁i hti hg
    | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq
  | @structAdt id_s rs₁ ts₁ cs₁ trs₁ fTys₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hstruct₁ hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hnp hlen1 hlen2 hno_enum₁ hlay _ ih =>
    cases τ₂ with
    | adt id₂ rs₂ ts₂ cs₂ trs₂ =>
      obtain ⟨rfl, rfl, hts, htr_eq⟩ := oph_adt_shape_parts heq
      have hsf_eq := oph_structFieldSymTys?_shape env.krate id_s rs₁ rs₂ ts₁ ts₂ cs₁ trs₁ trs₂ hts htr_eq
      rw [hstruct₁] at hsf_eq
      cases hstruct₂ : structFieldSymTys? env.krate id_s rs₂ ts₂ cs₁ trs₂ with
      | none => simp [hstruct₂] at hsf_eq
      | some fTys₂ =>
        simp only [hstruct₂, Option.map_some, Option.some.injEq] at hsf_eq
        have hlen_eq : fTys₁.length = fTys₂.length := oph_map_eq_length hsf_eq
        have hno_enum₂ : ∀ vid d, enumVariantFieldSymTys? env.krate id_s vid d rs₂ ts₂ cs₁ trs₂ = none := by
          intro vid d
          have hev := oph_enumVariantFieldSymTys?_shape env.krate id_s vid d rs₁ rs₂ ts₁ ts₂ cs₁ trs₁ trs₂ hts htr_eq
          rw [hno_enum₁ vid d] at hev
          cases he₂ : enumVariantFieldSymTys? env.krate id_s vid d rs₂ ts₂ cs₁ trs₂ <;> simp_all
        refine .structAdt hstruct₂ hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hnp
          (hlen_eq.symm.trans hlen1) (hlen_eq.symm.trans hlen2) hno_enum₂ hlay
          (fun i τ₂i ti hτ₂i hti => ?_)
        have hg := oph_map_eq_getElem? hsf_eq i; rw [hτ₂i] at hg
        cases hτ₁i : fTys₁[i]? with
        | none => simp [hτ₁i] at hg
        | some τ₁i =>
          simp only [hτ₁i, Option.map_some, Option.some.injEq] at hg
          exact ih i τ₁i ti hτ₁i hti hg
    | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq
  | @enumAdt id_s rs₁ ts₁ cs₁ trs₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hres hrl htrs hgp hadt hkind hct hnone hnb hnu henum hnp hno_struct₁ hvshape₁ hvlay₁ _ ih =>
    cases τ₂ with
    | adt id₂ rs₂ ts₂ cs₂ trs₂ =>
      obtain ⟨rfl, rfl, hts, htr_eq⟩ := oph_adt_shape_parts heq
      have hno_struct₂ : structFieldSymTys? env.krate id_s rs₂ ts₂ cs₁ trs₂ = none := by
        have hsf := oph_structFieldSymTys?_shape env.krate id_s rs₁ rs₂ ts₁ ts₂ cs₁ trs₁ trs₂ hts htr_eq
        rw [hno_struct₁] at hsf
        cases hs₂ : structFieldSymTys? env.krate id_s rs₂ ts₂ cs₁ trs₂ <;> simp_all
      have hv_back : ∀ vid d vTys₂,
          enumVariantFieldSymTys? env.krate id_s vid d rs₂ ts₂ cs₁ trs₂ = some vTys₂ →
          ∃ vTys₁,
            enumVariantFieldSymTys? env.krate id_s vid d rs₁ ts₁ cs₁ trs₁ = some vTys₁ ∧
            vTys₁.map ophShapeErase = vTys₂.map ophShapeErase := by
        intro vid d vTys₂ he₂
        have hev := oph_enumVariantFieldSymTys?_shape env.krate id_s vid d rs₁ rs₂ ts₁ ts₂ cs₁ trs₁ trs₂ hts htr_eq
        rw [he₂] at hev
        cases he₁ : enumVariantFieldSymTys? env.krate id_s vid d rs₁ ts₁ cs₁ trs₁ with
        | none => simp [he₁] at hev
        | some vTys₁ =>
          simp only [he₁, Option.map_some, Option.some.injEq] at hev
          exact ⟨vTys₁, rfl, hev⟩
      refine .enumAdt hres hrl htrs hgp hadt hkind hct hnone hnb hnu henum hnp hno_struct₂
        (fun vid d vTys₂ he₂ => ?_)
        (fun vid d vTys₂ vName vFields var vSized vHead he₂ hvf hvm hvty => ?_)
        (fun vid d vTys₂ vName vFields var vSized vHead he₂ hvf hvm hvty i τ₂i ti hτ₂i hti => ?_)
      · obtain ⟨vTys₁, he₁, hmap_eq⟩ := hv_back vid d vTys₂ he₂
        have hlen_eq : vTys₁.length = vTys₂.length := oph_map_eq_length hmap_eq
        obtain ⟨vName, vFields, var, vSized, vHead, h1, h2, h3, h4, h5⟩ := hvshape₁ vid d vTys₁ he₁
        exact ⟨vName, vFields, var, vSized, vHead, h1, h2, h3,
          hlen_eq.symm.trans h4, hlen_eq.symm.trans h5⟩
      · obtain ⟨vTys₁, he₁, _⟩ := hv_back vid d vTys₂ he₂
        exact hvlay₁ vid d vTys₁ vName vFields var vSized vHead he₁ hvf hvm hvty
      · obtain ⟨vTys₁, he₁, hmap_eq⟩ := hv_back vid d vTys₂ he₂
        have hg := oph_map_eq_getElem? hmap_eq i; rw [hτ₂i] at hg
        cases hτ₁i : vTys₁[i]? with
        | none => simp [hτ₁i] at hg
        | some τ₁i =>
          simp only [hτ₁i, Option.map_some, Option.some.injEq] at hg
          exact ih vid d vTys₁ vName vFields var vSized vHead he₁ hvf hvm hvty i τ₁i ti hτ₁i hti hg
    | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq
  | array hres hrl htrs hgp harr hlay_a hlay_e hal hfit hres_el hty_el hlen _ ih =>
    cases τ₂ with
    | array e₂ l₂ =>
      unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq
      injection heq with he hl; subst hl
      exact .array hres hrl htrs hgp harr hlay_a hlay_e hal hfit hres_el hty_el hlen (ih he)
    | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq
  | refMut hres hrl htrs hgp hlay _ ih =>
    cases τ₂ with
    | ref ρ₂ e₂ rk₂ =>
      unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq
      injection heq with _ he hrk; subst hrk
      exact .refMut hres hrl htrs hgp hlay (ih he)
    | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq
  | box hres hrl htrs hgp hlay _ ih =>
    cases τ₂ with
    | box e₂ =>
      unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq
      injection heq with he
      exact .box hres hrl htrs hgp hlay (ih he)
    | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq
  | adtBox hres hrl htrs hgp hadt hna hct hnone hbox ht0 hlay _ ih =>
    cases τ₂ with
    | box e₂ =>
      unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq
      injection heq with he
      exact .adtBox hres hrl htrs hgp hadt hna hct hnone hbox ht0 hlay (ih he)
    | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq
  | hiResolved hleaf₀ heq₀ hres_hi hsz_hi hres_t hty hpt hown hna hshr =>
    exact .hiResolved hleaf₀ (heq₀.trans heq) hres_hi hsz_hi hres_t hty hpt hown hna hshr
  | refShr hres hrl htrs hgp hlay _ ih =>
    cases τ₂ with
    | ref ρ₂ e₂ rk₂ =>
      unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq
      injection heq with _ he hrk; subst hrk
      exact .refShr hres hrl htrs hgp hlay (ih he)
    | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq
  | rawPtr hres hrl htrs hgp hlay =>
    cases τ₂ with
    | rawPtr e₂ pk₂ =>
      unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq
      injection heq with _ hpk; subst hpk
      exact .rawPtr hres hrl htrs hgp hlay
    | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq
  | fnPtr hres hrl htrs hgp hlay =>
    cases τ₂ with
    | fnPtr _ _ => exact .fnPtr hres hrl htrs hgp hlay
    | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq
  | never hres hrl htrs hgp hlay =>
    cases τ₂ with
    | never => exact .never hres hrl htrs hgp hlay
    | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq
  | slice hres hrl htrs hgp huns _ ih =>
    cases τ₂ with
    | slice e₂ =>
      unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq
      injection heq with he
      exact .slice hres hrl htrs hgp (fun e he' => huns e (he'.trans he.symm)) (ih he)
    | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq
  | @unsafeCell id_s rs₁ ts₁ cs₁ trs₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hno_struct₁ hno_enum₁ hres hrl htrs hgp hadt hna hct hnone hnb huc hlay =>
    cases τ₂ with
    | adt id₂ rs₂ ts₂ cs₂ trs₂ =>
      obtain ⟨rfl, rfl, hts, htr_eq⟩ := oph_adt_shape_parts heq
      have hno_struct₂ : structFieldSymTys? env.krate id_s rs₂ ts₂ cs₁ trs₂ = none := by
        have hsf := oph_structFieldSymTys?_shape env.krate id_s rs₁ rs₂ ts₁ ts₂ cs₁ trs₁ trs₂ hts htr_eq
        rw [hno_struct₁] at hsf
        cases hs₂ : structFieldSymTys? env.krate id_s rs₂ ts₂ cs₁ trs₂ <;> simp_all
      have hno_enum₂ : ∀ vid d, enumVariantFieldSymTys? env.krate id_s vid d rs₂ ts₂ cs₁ trs₂ = none := by
        intro vid d
        have hev := oph_enumVariantFieldSymTys?_shape env.krate id_s vid d rs₁ rs₂ ts₁ ts₂ cs₁ trs₁ trs₂ hts htr_eq
        rw [hno_enum₁ vid d] at hev
        cases he₂ : enumVariantFieldSymTys? env.krate id_s vid d rs₂ ts₂ cs₁ trs₂ <;> simp_all
      exact .unsafeCell hno_struct₂ hno_enum₂ hres hrl htrs hgp hadt hna hct hnone hnb huc hlay
    | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq

mutual
  private theorem oph_substRegion_shape (f : RegionVar → RegionVar) :
      ∀ (τ : SymTy), ophShapeErase (τ.substRegion f) = ophShapeErase τ
    | .scalar _ => by rw [SymTy.substRegion.eq_def]
    | .never => by rw [SymTy.substRegion.eq_def]
    | .typeVar _ => by rw [SymTy.substRegion.eq_def]
    | .fnDef _ _ => by rw [SymTy.substRegion.eq_def, ophShapeErase.eq_def, ophShapeErase.eq_def]
    | .array e l => by
      rw [SymTy.substRegion.eq_def, ophShapeErase.eq_def, ophShapeErase.eq_def]
      exact congrArg (SymTy.array · l) (oph_substRegion_shape f e)
    | .slice e => by
      rw [SymTy.substRegion.eq_def, ophShapeErase.eq_def, ophShapeErase.eq_def]
      exact congrArg SymTy.slice (oph_substRegion_shape f e)
    | .box e => by
      rw [SymTy.substRegion.eq_def, ophShapeErase.eq_def, ophShapeErase.eq_def]
      exact congrArg SymTy.box (oph_substRegion_shape f e)
    | .ref _ e k => by
      rw [SymTy.substRegion.eq_def, ophShapeErase.eq_def, ophShapeErase.eq_def]
      exact congrArg (SymTy.ref .erased · k) (oph_substRegion_shape f e)
    | .rawPtr e k => by
      rw [SymTy.substRegion.eq_def, ophShapeErase.eq_def, ophShapeErase.eq_def]
      exact congrArg (SymTy.rawPtr · k) (oph_substRegion_shape f e)
    | .pattern b p => by
      rw [SymTy.substRegion.eq_def, ophShapeErase.eq_def, ophShapeErase.eq_def]
      exact congrArg (SymTy.pattern · p) (oph_substRegion_shape f b)
    | .traitType tr a => by
      rw [SymTy.substRegion.eq_def, ophShapeErase.eq_def, ophShapeErase.eq_def]
      exact congrArg (SymTy.traitType · a) (oph_substRegionTr_shape f tr)
    | .tuple es => by
      rw [SymTy.substRegion.eq_def, ophShapeErase.eq_def, ophShapeErase.eq_def]; dsimp only
      rw [oph_attach_map_eq _ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq _ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTy.substRegion f) _ (fun _ => rfl)]
      exact congrArg SymTy.tuple (oph_substRegionList_shape f es)
    | .fnPtr ins out => by
      rw [SymTy.substRegion.eq_def, ophShapeErase.eq_def, ophShapeErase.eq_def]; dsimp only
      rw [oph_attach_map_eq _ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq _ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTy.substRegion f) _ (fun _ => rfl)]
      exact oph_congr2 SymTy.fnPtr (oph_substRegionList_shape f ins) (oph_substRegion_shape f out)
    | .adt id _ ts cs trs => by
      rw [SymTy.substRegion.eq_def, ophShapeErase.eq_def, ophShapeErase.eq_def]; dsimp only
      rw [oph_attach_map_eq _ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq _ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq _ ophShapeEraseTr _ (fun _ => rfl),
          oph_attach_map_eq _ ophShapeEraseTr _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTy.substRegion f) _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTraitRef.substRegion f) _ (fun _ => rfl),
          oph_substRegionList_shape f ts, oph_substRegionTrList_shape f trs]

  private theorem oph_substRegionList_shape (f : RegionVar → RegionVar) :
      ∀ (xs : List SymTy), (xs.map (SymTy.substRegion f)).map ophShapeErase = xs.map ophShapeErase
    | [] => rfl
    | x :: xs => by
      simp only [List.map_cons]
      exact oph_congr2 List.cons (oph_substRegion_shape f x) (oph_substRegionList_shape f xs)

  private theorem oph_substRegionTr_shape (f : RegionVar → RegionVar) :
      ∀ (tr : SymTraitRef), ophShapeEraseTr (tr.substRegion f) = ophShapeEraseTr tr
    | .clause _ => by rw [SymTraitRef.substRegion.eq_def]
    | .selfId => by rw [SymTraitRef.substRegion.eq_def]
    | .parentClause b c => by
      rw [SymTraitRef.substRegion.eq_def, ophShapeEraseTr.eq_def, ophShapeEraseTr.eq_def]
      exact congrArg (SymTraitRef.parentClause · c) (oph_substRegionTr_shape f b)
    | .itemClause b a c => by
      rw [SymTraitRef.substRegion.eq_def, ophShapeEraseTr.eq_def, ophShapeEraseTr.eq_def]
      exact congrArg (SymTraitRef.itemClause · a c) (oph_substRegionTr_shape f b)
    | .traitImpl id _ ts cs trs => by
      rw [SymTraitRef.substRegion.eq_def, ophShapeEraseTr.eq_def, ophShapeEraseTr.eq_def]; dsimp only
      rw [oph_attach_map_eq _ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq _ ophShapeErase _ (fun _ => rfl),
          oph_attach_map_eq _ ophShapeEraseTr _ (fun _ => rfl),
          oph_attach_map_eq _ ophShapeEraseTr _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTy.substRegion f) _ (fun _ => rfl),
          oph_attach_map_eq _ (SymTraitRef.substRegion f) _ (fun _ => rfl),
          oph_substRegionList_shape f ts, oph_substRegionTrList_shape f trs]
    | .builtinOrAuto tid assocTys => by
      rw [SymTraitRef.substRegion.eq_def, ophShapeEraseTr.eq_def, ophShapeEraseTr.eq_def]; dsimp only
      rw [oph_attach_map_eq assocTys (fun p => (p.1, p.2.substRegion f)) _ (fun ⟨(_, _), _⟩ => rfl),
          oph_attach_map_eq _ (fun p => (p.1, ophShapeErase p.2)) _ (fun ⟨(_, _), _⟩ => rfl),
          oph_attach_map_eq _ (fun p => (p.1, ophShapeErase p.2)) _ (fun ⟨(_, _), _⟩ => rfl)]
      exact congrArg (SymTraitRef.builtinOrAuto tid) (oph_substRegionAssoc_shape f assocTys)

  private theorem oph_substRegionTrList_shape (f : RegionVar → RegionVar) :
      ∀ (xs : List SymTraitRef),
        (xs.map (SymTraitRef.substRegion f)).map ophShapeEraseTr = xs.map ophShapeEraseTr
    | [] => rfl
    | x :: xs => by
      simp only [List.map_cons]
      exact oph_congr2 List.cons (oph_substRegionTr_shape f x) (oph_substRegionTrList_shape f xs)

  private theorem oph_substRegionAssoc_shape (f : RegionVar → RegionVar) :
      ∀ (xs : List (AssocTypeId × SymTy)),
        (xs.map fun p => (p.1, p.2.substRegion f)).map (fun p => (p.1, ophShapeErase p.2)) =
          xs.map (fun p => (p.1, ophShapeErase p.2))
    | [] => rfl
    | (a, t) :: xs => by
      simp only [List.map_cons]
      exact oph_congr2 List.cons (congrArg (Prod.mk a) (oph_substRegion_shape f t))
        (oph_substRegionAssoc_shape f xs)
end

theorem eqUpToRegions_to_regionShapeEq {τ₁ τ₂ : SymTy} (h : EqUpToRegions τ₁ τ₂) :
    RegionShapeEq τ₁ τ₂ := by
  unfold EqUpToRegions SymTy.eraseAllRegions at h
  unfold RegionShapeEq
  rw [← oph_substRegion_shape (fun _ => .erased) τ₁, h, oph_substRegion_shape (fun _ => .erased) τ₂]

theorem SymTyIsLeafOrOpaque.of_regionShapeEq {krate : Crate} {τ₁ τ₂ : SymTy}
    (h1 : SymTyIsLeafOrOpaque krate τ₁) (heq : RegionShapeEq τ₁ τ₂) :
    SymTyIsLeafOrOpaque krate τ₂ := by
  cases τ₁ with
  | pattern _ _ | array _ _ | box _ => exact False.elim h1
  | tuple ts₁ =>
    cases ts₁ with
    | cons _ _ => exact False.elim h1
    | nil =>
      cases τ₂ with
      | tuple ts₂ =>
        unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq
        dsimp only at heq
        rw [oph_attach_map_eq ts₂ ophShapeErase _ (fun _ => rfl)] at heq
        injection heq with hts; cases ts₂ <;> simp_all [SymTyIsLeafOrOpaque]
      | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq
  | ref _ _ rk₁ =>
    cases rk₁ with
    | Mut => exact False.elim h1
    | Shared =>
      cases τ₂ with
      | ref _ _ rk₂ =>
        unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def] at heq
        injection heq with _ _ hrk; subst hrk; trivial
      | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq
  | adt id_s rs₁ ts₁ cs₁ trs₁ =>
    cases τ₂ with
    | adt id₂ rs₂ ts₂ cs₂ trs₂ =>
      obtain ⟨rfl, rfl, hts, htr_eq⟩ := oph_adt_shape_parts heq
      refine ⟨?_, fun vid d => ?_⟩
      · have hsf := oph_structFieldSymTys?_shape krate id_s rs₁ rs₂ ts₁ ts₂ cs₁ trs₁ trs₂ hts htr_eq
        rw [h1.1] at hsf; cases hs₂ : structFieldSymTys? krate id_s rs₂ ts₂ cs₁ trs₂ <;> simp_all
      · have hev := oph_enumVariantFieldSymTys?_shape krate id_s vid d rs₁ rs₂ ts₁ ts₂ cs₁ trs₁ trs₂ hts htr_eq
        rw [h1.2 vid d] at hev; cases he₂ : enumVariantFieldSymTys? krate id_s vid d rs₂ ts₂ cs₁ trs₂ <;> simp_all
    | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq
  | scalar _ | fnDef _ _ | typeVar _ | traitType _ _ | rawPtr _ _ | fnPtr _ _ | never | slice _ =>
    cases τ₂ with
    | scalar _ | fnDef _ _ | typeVar _ | traitType _ _ | rawPtr _ _ | fnPtr _ _ | never | slice _ => trivial
    | _ => unfold RegionShapeEq at heq; rw [ophShapeErase.eq_def] at heq; rw [ophShapeErase.eq_def] at heq; cases heq

/-- `[P1-1]` `EqUpToRegions` (`eraseAllRegions`) closure of `SymTyAppCompat`. -/
theorem SymTyAppCompat.of_eqUpToRegions {env : HiTypeEnv T GF Eff pc}
    {τ₁ τ₂ : SymTy} {t : TyApp}
    (hcomp : SymTyAppCompat env τ₁ t) (heq : EqUpToRegions τ₁ τ₂) :
    SymTyAppCompat env τ₂ t :=
  hcomp.of_regionShapeEq (eqUpToRegions_to_regionShapeEq heq)

/-- Alias for `SymTyAppCompat.of_eqUpToRegions` accepting `τ₁.eqUpToErasedRegions τ₂ = true`. -/
theorem SymTyAppCompat.of_eqUpToErasedRegions {env : HiTypeEnv T GF Eff pc}
    {τ₁ τ₂ : SymTy} {t : TyApp}
    (hcomp : SymTyAppCompat env τ₁ t) (heq : τ₁.eqUpToErasedRegions τ₂ = true) :
    SymTyAppCompat env τ₂ t :=
  hcomp.of_eqUpToRegions ((eqUpToErasedRegions_iff τ₁ τ₂).mp heq)

/-! ### 2.2 `[P1-1]` `resolve?_ok`, `sized_layout`, `ownPlace_loanMut_iff`, & `ownPlace_bot_iff` -/

/-- Every `SymTyAppCompat` witness guarantees `TyApp.resolve? ... t false 64 = .ok rty`. -/
theorem SymTyAppCompat.resolve?_ok {env : HiTypeEnv T GF Eff pc} {τ : SymTy} {t : TyApp}
    (hcomp : SymTyAppCompat env τ t) :
    ∃ rty : ResolvedTy, TyApp.resolve? T pc env.hκ.toInstCtx t false 64 = .ok rty := by
  induction hcomp with
  | patternSym _ _ ih => exact ih
  | structAdt _ hres | unsafeCell _ _ hres => exact ⟨_, hres⟩
  | hiResolved _ _ _ _ hres => exact ⟨_, hres⟩
  | typeVar hres | adtAlias hres | patternPoly hres | structTuple hres | enumAdt hres
  | array hres | refMut hres | box hres | adtBox hres | refShr hres | rawPtr hres
  | fnPtr hres | never hres | slice hres => exact ⟨_, hres⟩

private theorem oph_except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error _ => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

private theorem oph_resolve?_polyWith_parts {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {allowPo : Bool} {rty : ResolvedTy}
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) allowPo 64 = .ok rty) :
    ∃ (rTys : List ResolvedTy) (rTrs : List ResolvedTraitRef) (pty : PolyTyDef),
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs ∧ getPolyTy? pc.bundle id = .ok pty := by
  rw [TyApp.resolve?_polyWith pc κ nst id tyApps cArgs trArgs allowPo 64] at hres
  obtain ⟨rTys, hrl, hrest⟩ := oph_except_bind_ok hres
  obtain ⟨rTrs, htrs, hpoly⟩ := oph_except_bind_ok hrest
  unfold MiniRust.Poly.resolvePoly? at hpoly; dsimp only at hpoly
  obtain ⟨pty, hgp, _⟩ := oph_except_bind_ok hpoly; exact ⟨rTys, rTrs, pty, hrl, htrs, hgp⟩

private theorem oph_resolve_loanMut {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : LLBC.Loan) :
    ∀ (a : TyApp) {rty : ResolvedTy}, TyApp.resolve? T pc κ a false 64 = .ok rty →
      (evalTyAppPreds κ a).ownPlace γt p (.loanMut ℓ) ⊣⊢@{IProp GF} iprop(ℓ ↦addr p)
  | .base i, _, hres => by
    rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; unfold TyApp.resolve? at hres
    cases hi : κ.tyArgs[i]? with
    | none => simp [hi, throw, throwThe, MonadExceptOf.throw] at hres | some I => exact I.ownPlace_loanMut γt p ℓ
  | .assoc c aid, _, hres => by
    rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; unfold TyApp.resolve? at hres
    cases ha : κ.traitArgs[c]?.bind (·.assocSem aid) with
    | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at hres | some I => exact I.ownPlace_loanMut γt p ℓ
  | .poly _ _ _ _, _, hres => by
    obtain ⟨rTys', rTrs', pty', hrl', htrs', hgp'⟩ := oph_resolve?_polyWith_parts κ (nst := true) hres
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres, hrl', htrs', hgp']; exact BIBase.BiEntails.rfl
  | .polyNoTrees _ _ _ _, _, hres => by
    obtain ⟨rTys', rTrs', pty', hrl', htrs', hgp'⟩ := oph_resolve?_polyWith_parts κ (nst := false) hres
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_polyNoTrees]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_false, hres, hrl', htrs', hgp']; exact BIBase.BiEntails.rfl

private theorem oph_resolve_loanShr {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : LLBC.Loan) (snap : LLBCVal) :
    ∀ (a : TyApp) {rty : ResolvedTy}, TyApp.resolve? T pc κ a false 64 = .ok rty →
      (evalTyAppPreds κ a).ownPlace γt p (.loanShr ℓ snap) ⊣⊢@{IProp GF} iprop(ℓ ↦addr p)
  | .base i, _, hres => by
    rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; unfold TyApp.resolve? at hres
    cases hi : κ.tyArgs[i]? with
    | none => simp [hi, throw, throwThe, MonadExceptOf.throw] at hres | some I => exact I.ownPlace_loanShr γt p ℓ snap
  | .assoc c aid, _, hres => by
    rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; unfold TyApp.resolve? at hres
    cases ha : κ.traitArgs[c]?.bind (·.assocSem aid) with
    | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at hres | some I => exact I.ownPlace_loanShr γt p ℓ snap
  | .poly _ _ _ _, _, hres => by
    obtain ⟨rTys', rTrs', pty', hrl', htrs', hgp'⟩ := oph_resolve?_polyWith_parts κ (nst := true) hres
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres, hrl', htrs', hgp']; exact BIBase.BiEntails.rfl
  | .polyNoTrees _ _ _ _, _, hres => by
    obtain ⟨rTys', rTrs', pty', hrl', htrs', hgp'⟩ := oph_resolve?_polyWith_parts κ (nst := false) hres
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_polyNoTrees]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_false, hres, hrl', htrs', hgp']; exact BIBase.BiEntails.rfl

private theorem oph_resolve_bot {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (p : MrPlace) :
    ∀ (a : TyApp) {rty : ResolvedTy}, TyApp.resolve? T pc κ a false 64 = .ok rty →
      rty.pointee.layout.isSized = true →
      (evalTyAppPreds κ a).ownPlace γt p .bot ⊣⊢@{IProp GF} live_place_pts_uninit T pc.env p (.own 1) rty.ty
  | .base i, _, hres, hsized => by
    rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; unfold TyApp.resolve? at hres
    cases hi : κ.tyArgs[i]? with
    | none => simp [hi, throw, throwThe, MonadExceptOf.throw] at hres
    | some I =>
      simp only [hi] at hres; split at hres
      · simp [throw, throwThe, MonadExceptOf.throw] at hres
      · simp only [Pure.pure, Except.pure] at hres; injection hres with hr; subst hr; exact I.ownPlace_bot γt p hsized
  | .assoc c aid, _, hres, hsized => by
    rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; unfold TyApp.resolve? at hres
    cases ha : κ.traitArgs[c]?.bind (·.assocSem aid) with
    | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at hres
    | some I =>
      simp only [ha] at hres; split at hres
      · simp [throw, throwThe, MonadExceptOf.throw] at hres
      · simp only [Pure.pure, Except.pure] at hres; injection hres with hr; subst hr; exact I.ownPlace_bot γt p hsized
  | .poly _ _ _ _, _, hres, _ => by
    obtain ⟨rTys', rTrs', pty', hrl', htrs', hgp'⟩ := oph_resolve?_polyWith_parts κ (nst := true) hres
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres, hrl', htrs', hgp']; exact BIBase.BiEntails.rfl
  | .polyNoTrees _ _ _ _, _, hres, _ => by
    obtain ⟨rTys', rTrs', pty', hrl', htrs', hgp'⟩ := oph_resolve?_polyWith_parts κ (nst := false) hres
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_polyNoTrees]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_false, hres, hrl', htrs', hgp']; exact BIBase.BiEntails.rfl

/-- `[P1-1]` `.loanMut` bridge: for any `SymTyAppCompat` type `t`,
    `(evalTyAppPreds ... t).ownPlace γt p (.loanMut ℓ)` is equivalent to `(ℓ ↦addr p)`. -/
theorem SymTyAppCompat.ownPlace_loanMut_iff_any {env : HiTypeEnv T GF Eff pc}
    {τ : SymTy} {t : TyApp} (hcomp : SymTyAppCompat env τ t)
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : LLBC.Loan) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p (.loanMut ℓ) ⊣⊢@{IProp GF} iprop(ℓ ↦addr p) := by
  obtain ⟨rty, hres⟩ := hcomp.resolve?_ok
  exact oph_resolve_loanMut env.hκ.toInstCtx γt p ℓ t hres

theorem SymTyAppCompat.ownPlace_loanMut_iff {env : HiTypeEnv T GF Eff pc}
    {τ : SymTy} {t : TyApp} (hcomp : SymTyAppCompat env τ t)
    (_hsized : isUnsizedTarget env τ = false)
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : LLBC.Loan) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p (.loanMut ℓ) ⊣⊢@{IProp GF} iprop(ℓ ↦addr p) :=
  hcomp.ownPlace_loanMut_iff_any γt p ℓ

theorem SymTyAppCompat.ownPlace_loanShr_iff {env : HiTypeEnv T GF Eff pc}
    {τ : SymTy} {t : TyApp} (hcomp : SymTyAppCompat env τ t)
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : LLBC.Loan) (snap : LLBCVal) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p (.loanShr ℓ snap) ⊣⊢@{IProp GF} iprop(ℓ ↦addr p) := by
  obtain ⟨rty, hres⟩ := hcomp.resolve?_ok
  exact oph_resolve_loanShr env.hκ.toInstCtx γt p ℓ snap t hres

private theorem oph_sized_layout_of_wf {prog : Program} {rty : ResolvedTy}
    (hwf : LLBC.Poly.ResolvedTyWf T prog rty) (hsized : rty.pointee.layout.isSized = true) :
    ∃ sz al, rty.ty.layout? T = some (.Sized sz al) := by
  cases hl : rty.pointee.layout with
  | Sized sz al => exact ⟨sz, al, hl ▸ hwf.layout_eq⟩
  | _ => simp [hl, LayoutStrategy.isSized] at hsized

private theorem oph_poly_bot {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} (γt : LLBCThreadId) (p : MrPlace)
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p .bot ⊣⊢@{IProp GF}
      live_place_pts_uninit T pc.env p (.own 1) rty.ty := by
  obtain ⟨rTys, rTrs, pty, hrl, htrs, hgp⟩ := oph_resolve?_polyWith_parts κ (nst := true) hres
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]; exact BIBase.BiEntails.rfl

private theorem oph_ownPlace_bot_aux {env : HiTypeEnv T GF Eff pc}
    {τ : SymTy} {t : TyApp} (hcomp : SymTyAppCompat env τ t)
    (γt : LLBCThreadId) (p : MrPlace) :
    (isUnsizedTarget env τ = false ∨ ∀ e, ovsStripPatternsCore τ ≠ .slice e) →
    ∃ (rty : ResolvedTy) (sz : Size) (al : Align),
      TyApp.resolve? T pc env.hκ.toInstCtx t false 64 = .ok rty ∧
      rty.ty.layout? T = some (.Sized sz al) ∧
      ((evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p .bot ⊣⊢@{IProp GF}
        live_place_pts_uninit T pc.env p (.own 1) rty.ty) := by
  induction hcomp with
  | typeVar hres _ _ _ _ hres_a hsz_r _ ih =>
    intro hc; obtain ⟨_, sz, al, hr, hl, _⟩ := ih hc; rw [hres_a] at hr; cases hr
    exact ⟨_, sz, al, hres, hl, oph_resolve_bot env.hκ.toInstCtx γt p _ hres hsz_r⟩
  | adtAlias hres _ _ _ _ _ _ hres_mid _ _ _ _ ih =>
    intro hc; obtain ⟨_, sz, al, hr, hl, _⟩ := ih hc; rw [hres_mid] at hr; cases hr
    exact ⟨_, sz, al, hres, hl, oph_poly_bot env.hκ.toInstCtx γt p hres⟩
  | patternPoly hres _ _ _ hres_b hty _ _ _ _ ih =>
    intro hc; obtain ⟨_, sz, al, hr, hl, _⟩ := ih hc; rw [hres_b] at hr; cases hr
    exact ⟨_, sz, al, hres, hty ▸ hl, oph_poly_bot env.hκ.toInstCtx γt p hres⟩
  | patternSym hnsl _ ih => exact fun _ => ih (Or.inr hnsl)
  | @structTuple _ _ _ _ _ rty _ _ _ _ _ _ _ _ _ _ _ head hres _ _ _ _ _ _ _ _ _ htup =>
    exact fun _ => ⟨rty, head.headSizeAndAlign.1, head.align, hres, htup ▸ rfl, oph_poly_bot env.hκ.toInstCtx γt p hres⟩
  | @structAdt _ _ _ _ _ _ _ _ _ _ rty _ _ _ _ _ _ _ _ _ _ _ head _ hres _ _ _ _ _ _ _ _ _ htup =>
    exact fun _ => ⟨rty, head.headSizeAndAlign.1, head.align, hres, htup ▸ rfl, oph_poly_bot env.hκ.toInstCtx γt p hres⟩
  | @enumAdt _ _ _ _ _ _ _ _ _ rty _ _ _ _ _ _ _ _ _ _ _ _ _ size align hres _ _ _ _ _ _ _ _ _ henum =>
    exact fun _ => ⟨rty, size, align, hres, henum ▸ rfl, oph_poly_bot env.hκ.toInstCtx γt p hres⟩
  | array hres _ _ _ _ hlay_a => exact fun _ => ⟨_, _, _, hres, hlay_a, oph_poly_bot env.hκ.toInstCtx γt p hres⟩
  | refMut hres _ _ _ hlay => exact fun _ => ⟨_, _, _, hres, hlay, oph_poly_bot env.hκ.toInstCtx γt p hres⟩
  | box hres _ _ _ hlay => exact fun _ => ⟨_, _, _, hres, hlay, oph_poly_bot env.hκ.toInstCtx γt p hres⟩
  | adtBox hres _ _ _ _ _ _ _ _ _ hlay => exact fun _ => ⟨_, _, _, hres, hlay, oph_poly_bot env.hκ.toInstCtx γt p hres⟩
  | @hiResolved _ _ _ H rty _ _ _ hsz_hi hres_t hty _ hown _ _ =>
    intro _; obtain ⟨sz, al, hl⟩ := oph_sized_layout_of_wf H.semInterp.tyWf hsz_hi
    exact ⟨rty, sz, al, hres_t, hty ▸ hl, (hown γt p .bot).trans (by rw [hty]; exact H.semInterp.ownPlace_bot γt p hsz_hi)⟩
  | refShr hres _ _ _ hlay => exact fun _ => ⟨_, _, _, hres, hlay, oph_poly_bot env.hκ.toInstCtx γt p hres⟩
  | rawPtr hres _ _ _ hlay => exact fun _ => ⟨_, _, _, hres, hlay, oph_poly_bot env.hκ.toInstCtx γt p hres⟩
  | fnPtr hres _ _ _ hlay => exact fun _ => ⟨_, _, _, hres, hlay, oph_poly_bot env.hκ.toInstCtx γt p hres⟩
  | never hres _ _ _ hlay => exact fun _ => ⟨_, _, _, hres, hlay, oph_poly_bot env.hκ.toInstCtx γt p hres⟩
  | @slice elemTy _ _ _ _ _ _ _ _ _ _ _ _ huns _ _ =>
    rintro (hf | hnsl)
    · rw [huns elemTy (RegionShapeEq.refl elemTy)] at hf; cases hf
    · exact False.elim (hnsl elemTy rfl)
  | unsafeCell _ _ hres _ _ _ _ _ _ _ _ _ hlay =>
    exact fun _ => ⟨_, _, _, hres, hlay, oph_poly_bot env.hκ.toInstCtx γt p hres⟩

/-- `[P1-1]` `.bot` & sized-layout bridge: every `SymTyAppCompat` type `t` with
    `isUnsizedTarget env τ = false` resolves to a `.Sized sz al` MiniRust type whose `.bot`
    `ownPlace` is `live_place_pts_uninit`. -/
theorem SymTyAppCompat.ownPlace_bot_iff {env : HiTypeEnv T GF Eff pc}
    {τ : SymTy} {t : TyApp} (hcomp : SymTyAppCompat env τ t)
    (hsized : isUnsizedTarget env τ = false)
    (γt : LLBCThreadId) (p : MrPlace) :
    ∃ (rty : ResolvedTy) (sz : Size) (al : Align),
      TyApp.resolve? T pc env.hκ.toInstCtx t false 64 = .ok rty ∧
      rty.ty.layout? T = some (.Sized sz al) ∧
      ((evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p .bot ⊣⊢@{IProp GF}
        live_place_pts_uninit T pc.env p (.own 1) rty.ty) :=
  oph_ownPlace_bot_aux hcomp γt p (Or.inl hsized)

/-- Sized layout corollary of `SymTyAppCompat.ownPlace_bot_iff`. -/
theorem SymTyAppCompat.sized_layout {env : HiTypeEnv T GF Eff pc}
    {τ : SymTy} {t : TyApp} (hcomp : SymTyAppCompat env τ t)
    (hsized : isUnsizedTarget env τ = false) :
    ∃ (rty : ResolvedTy) (sz : Size) (al : Align),
      TyApp.resolve? T pc env.hκ.toInstCtx t false 64 = .ok rty ∧
      rty.ty.layout? T = some (.Sized sz al) := by
  obtain ⟨rty, sz, al, hres, hlay, _⟩ :=
    hcomp.ownPlace_bot_iff hsized ⟨0⟩ ⟨⟨⟨0, none⟩, none⟩, true⟩
  exact ⟨rty, sz, al, hres, hlay⟩

/-! ### 2.3 `[P1-1]` `HiEnvPolyCoherent` & `ownPlace_to_hiSem` / `eqUpToRegions` Congruence -/

/-- Coherence between `SymTyAppCompat env τ t` and `env.resolve? τ = some H`:
    every compatible `TyApp` `t` for a `HiTyRel`-resolved symbolic type `τ` agrees in
    monomorphized layout and Layer-3 predicates (`ownPlace`, `ownNoAddr`, `shrPlace`). -/
def HiEnvPolyCoherent (env : HiTypeEnv T GF Eff pc) : Prop :=
  ∀ (τ : SymTy) (t : TyApp) (H : HiTyRel T GF Eff pc),
    SymTyAppCompat env τ t →
    env.resolve? τ = some H →
    (∃ rty : ResolvedTy,
      TyApp.resolve? T pc env.hκ.toInstCtx t false 64 = .ok rty ∧
      rty.ty = H.semInterp.resolvedTy.ty ∧
      rty.pointee = H.semInterp.resolvedTy.pointee) ∧
    (∀ γt p v, (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p v ⊣⊢@{IProp GF}
      H.semInterp.ownPlace γt p v) ∧
    (∀ γt v, (evalTyAppPreds env.hκ.toInstCtx t).ownNoAddr γt v ⊣⊢@{IProp GF}
      H.semInterp.ownNoAddr γt v) ∧
    (∀ γt q p v, (evalTyAppPreds env.hκ.toInstCtx t).shrPlace γt q p v ⊣⊢@{IProp GF}
      H.semInterp.shrPlace γt q p v)

theorem SymTyAppCompat.ownPlace_to_hiSem {env : HiTypeEnv T GF Eff pc}
    (hcoh : HiEnvPolyCoherent env) {τ : SymTy} {t : TyApp} {H : HiTyRel T GF Eff pc}
    (hcomp : SymTyAppCompat env τ t) (hres_hi : env.resolve? τ = some H)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p v ⊣⊢@{IProp GF}
      H.semInterp.ownPlace γt p v :=
  (hcoh τ t H hcomp hres_hi).2.1 γt p v

theorem SymTyAppCompat.ownNoAddr_to_hiSem {env : HiTypeEnv T GF Eff pc}
    (hcoh : HiEnvPolyCoherent env) {τ : SymTy} {t : TyApp} {H : HiTyRel T GF Eff pc}
    (hcomp : SymTyAppCompat env τ t) (hres_hi : env.resolve? τ = some H)
    (γt : LLBCThreadId) (v : LLBCVal) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownNoAddr γt v ⊣⊢@{IProp GF}
      H.semInterp.ownNoAddr γt v :=
  (hcoh τ t H hcomp hres_hi).2.2.1 γt v

theorem SymTyAppCompat.shrPlace_to_hiSem {env : HiTypeEnv T GF Eff pc}
    (hcoh : HiEnvPolyCoherent env) {τ : SymTy} {t : TyApp} {H : HiTyRel T GF Eff pc}
    (hcomp : SymTyAppCompat env τ t) (hres_hi : env.resolve? τ = some H)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    (evalTyAppPreds env.hκ.toInstCtx t).shrPlace γt q p v ⊣⊢@{IProp GF}
      H.semInterp.shrPlace γt q p v :=
  (hcoh τ t H hcomp hres_hi).2.2.2 γt q p v

/-- Cross-`TyApp` region-erased congruence relation pairing two `TyApp`s `t₁, t₂` whose
    symbolic types satisfy `τ₁.eqUpToRegions τ₂ = true` and whose monomorphized MiniRust
    layouts (`rty.ty`) match structurally (handling arbitrary `.TypeVar`/`.Alias`/`.Pattern`
    wrappers, `.Box` ↔ `adt.isBox`, `.hiResolved` ↔ `.hiResolved`, and all compound types). -/
inductive SymTyAppCongr (env : HiTypeEnv T GF Eff pc) : TyApp → TyApp → Prop where
  | refl (t : TyApp) : SymTyAppCongr env t t
  | symm {t₁ t₂ : TyApp} : SymTyAppCongr env t₁ t₂ → SymTyAppCongr env t₂ t₁
  | trans {t₁ t₂ t₃ : TyApp} :
      SymTyAppCongr env t₁ t₂ → SymTyAppCongr env t₂ t₃ → SymTyAppCongr env t₁ t₃
  | typeVarLeft {id vid : Nat} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {a t₂ : TyApp}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} :
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.TypeVar 0 vid) →
      tyApps[vid]? = some a →
      TyApp.resolve? T pc env.hκ.toInstCtx a false 64 = .ok rty →
      rty.pointee.layout.isSized = true →
      SymTyAppCongr env a t₂ →
      SymTyAppCongr env (.poly id tyApps cArgs trArgs) t₂
  | adtAliasLeft {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {t₂ : TyApp}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
      {adt : PolyAdtDecl} {inner : PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef} :
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      findAdt? pc.bundle declId = .ok adt →
      adt.kind = .Alias inner →
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      TyApp.resolve? T pc env.hκ.toInstCtx
        (TyApp.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) false 64 = .ok rty →
      (∀ γt' p_a u,
        evalOwnPlace env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx)
          (TyApp.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) γt' p_a u 63 ⊣⊢@{IProp GF}
          (evalTyAppPreds env.hκ.toInstCtx
            (TyApp.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
              (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).ownPlace γt' p_a u) →
      (∀ γt' u,
        evalOwnNoAddr env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx)
          (TyApp.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) γt' u 63 ⊣⊢@{IProp GF}
          (evalTyAppPreds env.hκ.toInstCtx
            (TyApp.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
              (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).ownNoAddr γt' u) →
      SymTyAppCongr env
        (TyApp.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) t₂ →
      SymTyAppCongr env (.poly id tyApps cArgs trArgs) t₂
  | patternLeft {t₁ t₂ : TyApp} :
      (∀ γt' p_a u, (evalTyAppPreds env.hκ.toInstCtx t₁).ownPlace γt' p_a u ⊣⊢@{IProp GF}
        (evalTyAppPreds env.hκ.toInstCtx t₂).ownPlace γt' p_a u) →
      (∀ γt' u, u ≠ .bot → (∀ ℓ, u ≠ .loanMut ℓ) → (∀ ℓ s, u ≠ .loanShr ℓ s) →
        (evalTyAppPreds env.hκ.toInstCtx t₁).ownNoAddr γt' u ⊣⊢@{IProp GF}
          (evalTyAppPreds env.hκ.toInstCtx t₂).ownNoAddr γt' u) →
      SymTyAppCongr env t₁ t₂
  | hiPair {t₁ t₂ : TyApp} {H₁ H₂ : HiTyRel T GF Eff pc} :
      (∀ γt p v, (evalTyAppPreds env.hκ.toInstCtx t₁).ownPlace γt p v ⊣⊢@{IProp GF}
        H₁.semInterp.ownPlace γt p v) →
      (∀ γt p v, (evalTyAppPreds env.hκ.toInstCtx t₂).ownPlace γt p v ⊣⊢@{IProp GF}
        H₂.semInterp.ownPlace γt p v) →
      (∀ γt p v, H₁.semInterp.ownPlace γt p v ⊣⊢@{IProp GF} H₂.semInterp.ownPlace γt p v) →
      (∀ γt v, (evalTyAppPreds env.hκ.toInstCtx t₁).ownNoAddr γt v ⊣⊢@{IProp GF}
        H₁.semInterp.ownNoAddr γt v) →
      (∀ γt v, (evalTyAppPreds env.hκ.toInstCtx t₂).ownNoAddr γt v ⊣⊢@{IProp GF}
        H₂.semInterp.ownNoAddr γt v) →
      (∀ γt v, H₁.semInterp.ownNoAddr γt v ⊣⊢@{IProp GF} H₂.semInterp.ownNoAddr γt v) →
      SymTyAppCongr env t₁ t₂

theorem evalTyAppPreds_poly_ownNoAddr_typeVar_core {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {vid : Nat} {a : TyApp}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.TypeVar 0 vid))
    (harg : tyApps[vid]? = some a)
    (γt : LLBCThreadId) {v : LLBCVal} (hne : v ≠ .bot)
    (hno : (∀ ℓ, v ≠ .loanMut ℓ) ∧ (∀ ℓ s, v ≠ .loanShr ℓ s)) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt v =
      (evalTyAppPreds κ a).ownNoAddr γt v := by
  cases v with
  | bot => exact absurd rfl hne
  | loanMut ℓ => exact absurd rfl (hno.1 ℓ)
  | loanShr ℓ s => exact absurd rfl (hno.2 ℓ s)
  | _ =>
    rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, beq_self_eq_true, ↓reduceIte]
    split
    · rename_i a' ha'; rw [harg] at ha'; cases ha'; rw [← evalTyAppPreds_ownNoAddr]
    · rename_i hn; rw [harg] at hn; cases hn

theorem evalTyAppPreds_poly_ownNoAddr_adtAlias_core {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {inner : PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Alias inner)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hres_mid : TyApp.resolve? T pc κ
      (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
      false 64 = .ok rty)
    (γt : LLBCThreadId) {v : LLBCVal} (hne : v ≠ .bot)
    (hno : (∀ ℓ, v ≠ .loanMut ℓ) ∧ (∀ ℓ s, v ≠ .loanShr ℓ s)) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt v =
      evalOwnNoAddr κ (evalTyAppPreds κ) (.poly inner subApps mConsts' subTrArgs) γt v 63 := by
  cases v with
  | bot => exact absurd rfl hne
  | loanMut ℓ => exact absurd rfl (hno.1 ℓ)
  | loanShr ℓ s => exact absurd rfl (hno.2 ℓ s)
  | _ =>
    rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]
    dsimp only
    unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind]
    exact guardAliasResolve_true hres_mid _

/-- `[P1-1]` Cross-`TyApp` `ownPlace` congruence across `eqUpToRegions` (e.g., transporting
    `(evalTyAppPreds κ t_in).ownPlace` from `OwnAnonPolySlot_borrowMut_extract` into the
    `OwnLocalHole_focus_acc` closing wand during `endMutLoanLocal`). -/
theorem SymTyAppCompat.ownPlace_congr_of_eqUpToRegions {env : HiTypeEnv T GF Eff pc}
    {τ₁ τ₂ : SymTy} {t₁ t₂ : TyApp}
    (_hcomp₁ : SymTyAppCompat env τ₁ t₁) (_hcomp₂ : SymTyAppCompat env τ₂ t₂)
    (_heq : τ₁.eqUpToRegions τ₂ = true)
    (hcongr : SymTyAppCongr env t₁ t₂)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    (evalTyAppPreds env.hκ.toInstCtx t₁).ownPlace γt p v ⊣⊢@{IProp GF}
      (evalTyAppPreds env.hκ.toInstCtx t₂).ownPlace γt p v := by
  clear _hcomp₁ _hcomp₂ _heq τ₁ τ₂
  induction hcongr with
  | refl _ => exact BIBase.BiEntails.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | typeVarLeft hres hrl htrs hgp harg hres_a hsized _ ih =>
    exact (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx
      hres hrl htrs hgp harg hres_a hsized γt p v).trans ih
  | adtAliasLeft hres hrl htrs hgp hadt hkind hct hres_mid hfOwn _ _ ih =>
    have heq0 := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx
      hres hrl htrs hgp hadt hkind hct hres_mid γt p v
    dsimp only at heq0
    rw [heq0]
    exact (hfOwn γt p v).trans ih
  | patternLeft hown _ => exact hown γt p v
  | hiPair h1 h2 h12 _ _ _ =>
    exact (h1 γt p v).trans ((h12 γt p v).trans (h2 γt p v).symm)

/-- `[P1-1]` Cross-`TyApp` `ownNoAddr` congruence across `eqUpToRegions` for non-outer values
    `v ≠ .bot`, `v ≠ .loanMut _`, `v ≠ .loanShr _ _`. -/
theorem SymTyAppCompat.ownNoAddr_congr_of_eqUpToRegions {env : HiTypeEnv T GF Eff pc}
    {τ₁ τ₂ : SymTy} {t₁ t₂ : TyApp}
    (_hcomp₁ : SymTyAppCompat env τ₁ t₁) (_hcomp₂ : SymTyAppCompat env τ₂ t₂)
    (_heq : τ₁.eqUpToRegions τ₂ = true)
    (hcongr : SymTyAppCongr env t₁ t₂)
    (γt : LLBCThreadId) {v : LLBCVal}
    (hne : v ≠ .bot) (hnoM : ∀ ℓ, v ≠ .loanMut ℓ) (hnoS : ∀ ℓ s, v ≠ .loanShr ℓ s) :
    (evalTyAppPreds env.hκ.toInstCtx t₁).ownNoAddr γt v ⊣⊢@{IProp GF}
      (evalTyAppPreds env.hκ.toInstCtx t₂).ownNoAddr γt v := by
  clear _hcomp₁ _hcomp₂ _heq τ₁ τ₂
  induction hcongr with
  | refl _ => exact BIBase.BiEntails.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | typeVarLeft hres hrl htrs hgp harg _ _ _ ih =>
    rw [evalTyAppPreds_poly_ownNoAddr_typeVar_core env.hκ.toInstCtx hres hrl htrs hgp harg γt
      hne ⟨hnoM, hnoS⟩]
    exact ih
  | adtAliasLeft hres hrl htrs hgp hadt hkind hct hres_mid _ hfNA _ ih =>
    have heq0 := evalTyAppPreds_poly_ownNoAddr_adtAlias_core env.hκ.toInstCtx
      hres hrl htrs hgp hadt hkind hct hres_mid γt hne ⟨hnoM, hnoS⟩
    dsimp only at heq0
    rw [heq0]
    exact (hfNA γt v).trans ih
  | patternLeft _ hna => exact hna γt v hne hnoM hnoS
  | hiPair _ _ _ h1 h2 h12 =>
    exact (h1 γt v).trans ((h12 γt v).trans (h2 γt v).symm)

/-- Automatic `SymTyAppCongr.hiPair` builder under `HiEnvPolyCoherent` whenever both `τ₁` and `τ₂`
    resolve to predicate-equivalent `HiTyRel`s. -/
theorem SymTyAppCongr.of_hiPolyCoherent {env : HiTypeEnv T GF Eff pc}
    (hcoh : HiEnvPolyCoherent env) {τ₁ τ₂ : SymTy} {t₁ t₂ : TyApp}
    {H₁ H₂ : HiTyRel T GF Eff pc}
    (hc₁ : SymTyAppCompat env τ₁ t₁) (hc₂ : SymTyAppCompat env τ₂ t₂)
    (hr₁ : env.resolve? τ₁ = some H₁) (hr₂ : env.resolve? τ₂ = some H₂)
    (heq_pl : ∀ γt p v, H₁.semInterp.ownPlace γt p v ⊣⊢@{IProp GF} H₂.semInterp.ownPlace γt p v)
    (heq_na : ∀ γt v, H₁.semInterp.ownNoAddr γt v ⊣⊢@{IProp GF} H₂.semInterp.ownNoAddr γt v) :
    SymTyAppCongr env t₁ t₂ :=
  .hiPair (hc₁.ownPlace_to_hiSem hcoh hr₁) (hc₂.ownPlace_to_hiSem hcoh hr₂) heq_pl
    (hc₁.ownNoAddr_to_hiSem hcoh hr₁) (hc₂.ownNoAddr_to_hiSem hcoh hr₂) heq_na

end SymTyAppCompatSection

/-! ## Section 3: `[P1-2]` `SymCtxTraversesSized`, Persistent `SymCtxPlaceTrace`, & Shared Focusing Helpers -/

section SymCtxPlaceTraceAndHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Every container/deref step along `C : SymValCtx` avoids `.slice` and only traverses `.borrowMut`
    with sized target (`isUnsizedTarget env innerTy = false`). Definitionally `True` at `.hole`. -/
def SymCtxTraversesSized (env : HiTypeEnv T GF Eff pc) (C : SymValCtx) (τ : SymTy) : Prop :=
  match C, ovsStripPatternsCore τ with
  | .hole, _ => True
  | .tuple pre C_i _, .tuple τs =>
    match τs[pre.length]? with
    | some τ_mid => SymCtxTraversesSized env C_i τ_mid
    | none => False
  | .tuple pre C_i _, .adt id rs ts cs trs =>
    match structFieldSymTys? env.krate id rs ts cs trs with
    | some fTys =>
      match fTys[pre.length]? with
      | some τ_mid => SymCtxTraversesSized env C_i τ_mid
      | none => False
    | none => False
  | .variant tid vid disc pre C_i _, .adt id rs ts cs trs =>
    if tid = id then
      match enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
      | some vTys =>
        match vTys[pre.length]? with
        | some τ_mid => SymCtxTraversesSized env C_i τ_mid
        | none => False
      | none => False
    else False
  | .array _ _ C_i _, .array elemTy _ => SymCtxTraversesSized env C_i elemTy
  | .box C_i, .box innerTy => SymCtxTraversesSized env C_i innerTy
  | .borrowMut _ C_i, .ref _ innerTy .Mut =>
    isUnsizedTarget env innerTy = false ∧ SymCtxTraversesSized env C_i innerTy
  | _, _ => False
termination_by sizeOf C

theorem symCtxTraversesSized_pattern_iff (env : HiTypeEnv T GF Eff pc)
    {C : SymValCtx} {base : SymTy} {pat : TypePattern} (hne : C ≠ .hole) :
    SymCtxTraversesSized env C (.pattern base pat) = SymCtxTraversesSized env C base := by
  cases C with
  | hole => exact absurd rfl hne
  | _ => unfold SymCtxTraversesSized; simp only [ovsStripPatternsCore]

theorem symCtxTraversesSized_slice_false (env : HiTypeEnv T GF Eff pc)
    {et : SymTy} {pre : List SymVal} {C_i : SymValCtx} {post : List SymVal} {τ : SymTy}
    (h : SymCtxTraversesSized env (.slice et pre C_i post) τ) : False := by
  unfold SymCtxTraversesSized at h; cases ovsStripPatternsCore τ <;> exact h

theorem symCtxTraversesSized_nonContainer_false (env : HiTypeEnv T GF Eff pc)
    {C : SymValCtx} {τ : SymTy} (hne : C ≠ .hole)
    (hnc : match τ with
      | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .never
      | .ref _ _ .Shared | .typeVar _ | .traitType _ _ | .slice _ => True
      | _ => False) (hsz : SymCtxTraversesSized env C τ) : False := by
  cases τ with
  | pattern _ _ | tuple _ | adt _ _ _ _ _ | array _ _ | box _ => exact False.elim hnc
  | ref _ _ rk =>
    cases rk with
    | Mut => exact False.elim hnc
    | Shared => cases C with | hole => exact absurd rfl hne | _ => unfold SymCtxTraversesSized at hsz; simp only [ovsStripPatternsCore] at hsz; try exact hsz
  | _ => cases C with | hole => exact absurd rfl hne | _ => unfold SymCtxTraversesSized at hsz; simp only [ovsStripPatternsCore] at hsz; try exact hsz

theorem symCtxTraversesSized_leafOrOpaque_false (env : HiTypeEnv T GF Eff pc)
    {C : SymValCtx} {τ : SymTy} (hne : C ≠ .hole)
    (hlo : SymTyIsLeafOrOpaque env.krate τ) (hsz : SymCtxTraversesSized env C τ) : False := by
  cases τ with
  | pattern _ _ | array _ _ | box _ => exact False.elim hlo
  | tuple ts =>
    cases ts with
    | cons _ _ => exact False.elim hlo
    | nil =>
      cases C with
      | hole => exact absurd rfl hne
      | _ => unfold SymCtxTraversesSized at hsz; simp only [ovsStripPatternsCore] at hsz; try exact hsz
  | adt id_s rs ts cs trs =>
    cases C with
    | hole => exact absurd rfl hne
    | tuple _ _ _ => unfold SymCtxTraversesSized at hsz; simp only [ovsStripPatternsCore, hlo.1] at hsz
    | variant tid vid disc _ _ _ =>
      unfold SymCtxTraversesSized at hsz; simp only [ovsStripPatternsCore] at hsz
      by_cases htid : tid = id_s
      · subst htid; simp only [↓reduceIte, hlo.2 vid disc] at hsz
      · simp only [htid, ↓reduceIte] at hsz
    | _ => unfold SymCtxTraversesSized at hsz; simp only [ovsStripPatternsCore] at hsz
  | ref _ _ rk =>
    cases rk with
    | Mut => exact False.elim hlo
    | Shared => exact symCtxTraversesSized_nonContainer_false env hne trivial hsz
  | scalar _ | fnDef _ _ | typeVar _ | traitType _ _ | rawPtr _ _ | fnPtr _ _ | never | slice _ =>
    exact symCtxTraversesSized_nonContainer_false env hne trivial hsz

theorem symCtxTraversesSized_tuple_adt_step (env : HiTypeEnv T GF Eff pc)
    {pre : List SymVal} {C_i : SymValCtx} {post : List SymVal}
    {id_s : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {fTys : List SymTy} {τ_mid : SymTy}
    (h : SymCtxTraversesSized env (.tuple pre C_i post) (.adt id_s rs ts cs trs))
    (hstruct : structFieldSymTys? env.krate id_s rs ts cs trs = some fTys)
    (hτ_mid : fTys[pre.length]? = some τ_mid) : SymCtxTraversesSized env C_i τ_mid := by
  unfold SymCtxTraversesSized at h; simp [ovsStripPatternsCore, hstruct, hτ_mid] at h; exact h

theorem symCtxTraversesSized_variant_adt_step (env : HiTypeEnv T GF Eff pc)
    {tid : TypeDeclId} {vid : VariantId} {disc : Int}
    {pre : List SymVal} {C_i : SymValCtx} {post : List SymVal}
    {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {vTys : List SymTy} {τ_mid : SymTy}
    (h : SymCtxTraversesSized env (.variant tid vid disc pre C_i post) (.adt tid rs ts cs trs))
    (henum : enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs = some vTys)
    (hτ_mid : vTys[pre.length]? = some τ_mid) : SymCtxTraversesSized env C_i τ_mid := by
  unfold SymCtxTraversesSized at h; simp [ovsStripPatternsCore, henum, hτ_mid] at h; exact h

theorem symCtxTraversesSized_array_step (env : HiTypeEnv T GF Eff pc)
    {et : SymTy} {pre : List SymVal} {C_i : SymValCtx} {post : List SymVal}
    {elemTy : SymTy} {len : Nat}
    (h : SymCtxTraversesSized env (.array et pre C_i post) (.array elemTy len)) :
    SymCtxTraversesSized env C_i elemTy := by
  unfold SymCtxTraversesSized at h; simp [ovsStripPatternsCore] at h; exact h

/-- Uniform wrapper bridging unaddressed (`ownNoAddr`) and addressed (`ownPlace`) hole targets. -/
noncomputable abbrev OwnValAtPlaceOrNoAddr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (t : TyApp) (p? : Option MrPlace) (v : LLBCVal) : IProp GF :=
  match p? with | some p => (evalTyAppPreds κ t).ownPlace γt p v | none => (evalTyAppPreds κ t).ownNoAddr γt v

/-! ### 3.1 `[P1-2]` Persistent Place-Derivation Trace (`SymCtxPlaceTrace` & `SymCtxOptPlaceTrace`) -/

def _root_.Aeneas.Sym.SymValCtx.hasBoxHop : SymValCtx → Bool
  | .hole => false | .box _ => true
  | .tuple _ C_i _ | .variant _ _ _ _ C_i _ | .array _ _ C_i _
  | .slice _ _ C_i _ | .borrowMut _ C_i | .loanShr _ C_i => C_i.hasBoxHop

/-- Persistent heap-allocation upper-bound invariant (vacuous whenever `C.hasBoxHop = false`). -/
def HeapAllocBounds (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] : IProp GF :=
  iprop(□ ∀ (bid : AllocId) (ba : Address) (sz : Size) (al : Align),
    alloc_info (T := T) bid .Heap ba sz al -∗
    ⌜SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝)

instance instPersistentHeapAllocBounds :
    Persistent (PROP := IProp GF) (HeapAllocBounds (GF := GF) T) := by
  unfold HeapAllocBounds; infer_instance

/-- Single-step target `SymTy` along `C : SymValCtx` from `τ : SymTy` (matching `SymCtxTraversesSized`). -/
def SymCtxStepTy? (krate : Crate) (C : SymValCtx) (τ : SymTy) : Option SymTy :=
  match C, ovsStripPatternsCore τ with
  | .tuple pre _ _, .tuple τs => τs[pre.length]?
  | .tuple pre _ _, .adt id rs ts cs trs =>
    match structFieldSymTys? krate id rs ts cs trs with
    | some fTys => fTys[pre.length]?
    | none => none
  | .variant tid vid disc pre _ _, .adt id rs ts cs trs =>
    if tid = id then
      match enumVariantFieldSymTys? krate tid vid disc rs ts cs trs with
      | some vTys => vTys[pre.length]?
      | none => none
    else none
  | .array _ _ _ _, .array elemTy _ => some elemTy
  | .box _, .box innerTy => some innerTy
  | .borrowMut _ _, .ref _ innerTy .Mut => some innerTy
  | _, _ => none

@[simp] theorem SymCtxStepTy?_pattern (krate : Crate) (C : SymValCtx) (base : SymTy) (pat : TypePattern) :
    SymCtxStepTy? krate C (.pattern base pat) = SymCtxStepTy? krate C base := by
  unfold SymCtxStepTy?; simp only [ovsStripPatternsCore]

/-- Traversed mutable-borrow pairs `(ℓ, innerTy)` along `(C, τ)`. -/
def SymCtxLoanTypes (krate : Crate) : SymValCtx → SymTy → List (LLBC.Loan × SymTy)
  | .hole, _ | .slice _ _ _ _, _ | .loanShr _ _, _ => []
  | .tuple pre C_i post, τ =>
    match SymCtxStepTy? krate (.tuple pre C_i post) τ with
    | some τ_mid => SymCtxLoanTypes krate C_i τ_mid
    | none => []
  | .variant tid vid disc pre C_i post, τ =>
    match SymCtxStepTy? krate (.variant tid vid disc pre C_i post) τ with
    | some τ_mid => SymCtxLoanTypes krate C_i τ_mid
    | none => []
  | .array et pre C_i post, τ =>
    match SymCtxStepTy? krate (.array et pre C_i post) τ with
    | some τ_mid => SymCtxLoanTypes krate C_i τ_mid
    | none => []
  | .box C_i, τ =>
    match SymCtxStepTy? krate (.box C_i) τ with
    | some τ_mid => SymCtxLoanTypes krate C_i τ_mid
    | none => []
  | .borrowMut ℓ C_i, τ =>
    match SymCtxStepTy? krate (.borrowMut ℓ C_i) τ with
    | some τ_mid => (ℓ, τ_mid) :: SymCtxLoanTypes krate C_i τ_mid
    | none => []

theorem SymCtxLoanTypes_of_noBorrow (krate : Crate) {C : SymValCtx}
    (hnb : C.insideBorrowMut = false) (τ : SymTy) :
    SymCtxLoanTypes krate C τ = [] := by
  induction C generalizing τ with
  | hole | slice _ _ _ _ | loanShr _ _ => rfl
  | borrowMut _ _ => simp [SymValCtx.insideBorrowMut] at hnb
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | box _ ih =>
    simp only [SymValCtx.insideBorrowMut] at hnb
    unfold SymCtxLoanTypes; split
    · exact ih hnb _
    · rfl

/-- Layout coherence between `loanTy? (L ℓ)` and traversed `.borrowMut ℓ C_i` pointee types along `(C, τ)`.
    Vacuous when `C.insideBorrowMut = false`, and automatic under `HiEnvPolyCoherent` whenever
    `loanTy? (L ℓ) = some H.semInterp.resolvedTy.ty` for `env.resolve? innerTy = some H`. -/
def SymCtxLoanLayoutsMatch (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty) (C : SymValCtx) (τ : SymTy) : Prop :=
  ∀ ℓ innerTy, (ℓ, innerTy) ∈ SymCtxLoanTypes env.krate C τ →
    ∃ ty_mr, loanTy? (L ℓ) = some ty_mr ∧
      ∀ t_mid rty_c, SymTyAppCompat env innerTy t_mid →
        TyApp.resolve? T pc env.hκ.toInstCtx t_mid false 64 = .ok rty_c →
        ty_mr.layout? T = rty_c.ty.layout? T

theorem SymCtxLoanLayoutsMatch_of_noBorrow (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty) {C : SymValCtx}
    (hnb : C.insideBorrowMut = false) (τ : SymTy) :
    SymCtxLoanLayoutsMatch env L loanTy? C τ := by
  unfold SymCtxLoanLayoutsMatch
  rw [SymCtxLoanTypes_of_noBorrow env.krate hnb τ]
  intro _ _ h; cases h

theorem SymCtxLoanLayoutsMatch_of_hi (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty)
    (hcoh : HiEnvPolyCoherent env) {C : SymValCtx} {τ : SymTy}
    (hhi : ∀ ℓ innerTy, (ℓ, innerTy) ∈ SymCtxLoanTypes env.krate C τ →
      ∃ H, env.resolve? innerTy = some H ∧ loanTy? (L ℓ) = some H.semInterp.resolvedTy.ty) :
    SymCtxLoanLayoutsMatch env L loanTy? C τ := by
  intro ℓ innerTy hmem
  obtain ⟨H, hH, hloan⟩ := hhi ℓ innerTy hmem
  refine ⟨H.semInterp.resolvedTy.ty, hloan, fun t_mid rty_c hcomp hr_c => ?_⟩
  obtain ⟨rty₀, hr₀, hty_eq, _⟩ := (hcoh innerTy t_mid H hcomp hH).1
  rw [hr_c] at hr₀; injection hr₀ with hr_eq; subst hr_eq
  rw [hty_eq]

/-- Persistent step-by-step place derivation trace along `C : SymValCtx` from placed root
    `(τ, t_root, p_root, v_llbc)` to focused sub-hole `(t', p', v_sub)`. -/
noncomputable def SymCtxPlaceTrace (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) :
    SymValCtx → SymTy → TyApp → MrPlace → LLBCVal → TyApp → MrPlace → LLBCVal → IProp GF
  | .hole, _, t_root, p_root, v_llbc, t', p', v_sub => iprop(⌜t' = t_root ∧ p' = p_root ∧ v_sub = v_llbc⌝)
  | .tuple pre C_i post, τ, t_root, p_root, v_llbc, t', p', v_sub =>
    iprop(∃ (τ_mid : SymTy) (t_mid : TyApp) (off : Offset) (rty_p rty_c : ResolvedTy)
        (sz subSz : Size) (al subAl : Align) (vs : List LLBCVal) (v_mid : LLBCVal),
      ⌜SymCtxStepTy? env.krate (.tuple pre C_i post) τ = some τ_mid ∧
        v_llbc = .tuple vs ∧ vs[pre.length]? = some v_mid ∧
        TyApp.resolve? T pc env.hκ.toInstCtx t_root false 64 = .ok rty_p ∧
        TyApp.resolve? T pc env.hκ.toInstCtx t_mid false 64 = .ok rty_c ∧
        rty_p.ty.layout? T = some (.Sized sz al) ∧ rty_c.ty.layout? T = some (.Sized subSz subAl) ∧
        off.raw + subSz.raw ≤ sz.raw ∧ subAl.isAligned (p_root.ptr.thin_pointer.addr + off.bytes) = true⌝ ∗
      SymCtxPlaceTrace env L C_i τ_mid t_mid (placeOffset p_root off) v_mid t' p' v_sub)
  | .variant tid vid disc pre C_i post, τ, t_root, p_root, v_llbc, t', p', v_sub =>
    iprop(∃ (τ_mid : SymTy) (t_mid : TyApp) (off : Offset) (rty_p rty_c : ResolvedTy)
        (sz subSz : Size) (al subAl : Align) (vs : List LLBCVal) (v_mid : LLBCVal),
      ⌜SymCtxStepTy? env.krate (.variant tid vid disc pre C_i post) τ = some τ_mid ∧
        v_llbc = .variant disc vs ∧ vs[pre.length]? = some v_mid ∧
        TyApp.resolve? T pc env.hκ.toInstCtx t_root false 64 = .ok rty_p ∧
        TyApp.resolve? T pc env.hκ.toInstCtx t_mid false 64 = .ok rty_c ∧
        rty_p.ty.layout? T = some (.Sized sz al) ∧ rty_c.ty.layout? T = some (.Sized subSz subAl) ∧
        off.raw + subSz.raw ≤ sz.raw ∧ subAl.isAligned (p_root.ptr.thin_pointer.addr + off.bytes) = true⌝ ∗
      SymCtxPlaceTrace env L C_i τ_mid t_mid (placeOffset p_root off) v_mid t' p' v_sub)
  | .array et pre C_i post, τ, t_root, p_root, v_llbc, t', p', v_sub =>
    iprop(∃ (τ_mid : SymTy) (t_mid : TyApp) (off : Offset) (rty_p rty_c : ResolvedTy)
        (sz subSz : Size) (al subAl : Align) (vs : List LLBCVal) (v_mid : LLBCVal),
      ⌜SymCtxStepTy? env.krate (.array et pre C_i post) τ = some τ_mid ∧
        v_llbc = .array vs ∧ vs[pre.length]? = some v_mid ∧ off = ⟨pre.length * subSz.raw⟩ ∧
        TyApp.resolve? T pc env.hκ.toInstCtx t_root false 64 = .ok rty_p ∧
        TyApp.resolve? T pc env.hκ.toInstCtx t_mid false 64 = .ok rty_c ∧
        rty_p.ty.layout? T = some (.Sized sz al) ∧ rty_c.ty.layout? T = some (.Sized subSz subAl) ∧
        off.raw + subSz.raw ≤ sz.raw ∧
        (al.isAligned p_root.ptr.thin_pointer.addr = true →
          subAl.isAligned (p_root.ptr.thin_pointer.addr + off.bytes) = true)⌝ ∗
      SymCtxPlaceTrace env L C_i τ_mid t_mid (placeOffset p_root off) v_mid t' p' v_sub)
  | .box C_i, τ, _, _, v_llbc, t', p', v_sub =>
    iprop(∃ (τ_mid : SymTy) (t_mid : TyApp) (p_heap : MrPlace) (inner_v : LLBCVal)
        (bid : AllocId) (rty_c : ResolvedTy) (subSz : Size) (subAl : Align),
      ⌜SymCtxStepTy? env.krate (.box C_i) τ = some τ_mid ∧
        v_llbc = .box p_heap inner_v ∧
        p_heap.ptr.thin_pointer.provenance = some (bid, ()) ∧
        p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧
        0 < p_heap.ptr.thin_pointer.addr ∧
        subAl.isAligned p_heap.ptr.thin_pointer.addr = true ∧
        TyApp.resolve? T pc env.hκ.toInstCtx t_mid false 64 = .ok rty_c ∧
        rty_c.ty.layout? T = some (.Sized subSz subAl)⌝ ∗
      alloc_info (T := T) bid .Heap p_heap.ptr.thin_pointer.addr subSz subAl ∗
      live_place_inbounds T p_heap subSz ∗
      SymCtxPlaceTrace env L C_i τ_mid t_mid p_heap inner_v t' p' v_sub)
  | .borrowMut ℓ C_i, τ, _, _, v_llbc, t', p', v_sub =>
    iprop(∃ (τ_mid : SymTy) (t_mid : TyApp) (p_mid : MrPlace) (v_in : LLBCVal) (rty_c : ResolvedTy),
      ⌜SymCtxStepTy? env.krate (.borrowMut ℓ C_i) τ = some τ_mid ∧
        SymTyAppCompat env τ_mid t_mid ∧
        v_llbc = .borrowMut (L ℓ) v_in ∧
        TyApp.resolve? T pc env.hκ.toInstCtx t_mid false 64 = .ok rty_c⌝ ∗
      ((L ℓ) ↦addr p_mid) ∗
      SymCtxPlaceTrace env L C_i τ_mid t_mid p_mid v_in t' p' v_sub)
  | .slice _ _ _ _, _, _, _, _, _, _, _ => iprop(⌜False⌝)
  | .loanShr _ _, _, _, _, _, _, _, _ => iprop(⌜False⌝)

theorem SymCtxPlaceTrace_pattern (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (C : SymValCtx) (base : SymTy) (pat : TypePattern)
    (t_root : TyApp) (p_root : MrPlace) (v_llbc : LLBCVal)
    (t' : TyApp) (p' : MrPlace) (v_sub : LLBCVal) :
    SymCtxPlaceTrace env L C (.pattern base pat) t_root p_root v_llbc t' p' v_sub =
      SymCtxPlaceTrace env L C base t_root p_root v_llbc t' p' v_sub := by
  cases C <;> simp only [SymCtxPlaceTrace, SymCtxStepTy?_pattern]

instance instPersistentSymCtxPlaceTrace (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) :
    ∀ (C : SymValCtx) (τ : SymTy) (t_root : TyApp) (p_root : MrPlace) (v_llbc : LLBCVal)
      (t' : TyApp) (p' : MrPlace) (v_sub : LLBCVal),
      Persistent (PROP := IProp GF) (SymCtxPlaceTrace env L C τ t_root p_root v_llbc t' p' v_sub)
  | .hole, _, _, _, _, _, _, _ | .slice _ _ _ _, _, _, _, _, _, _, _
  | .loanShr _ _, _, _, _, _, _, _, _ => by
    unfold SymCtxPlaceTrace; infer_instance
  | .tuple _ C_i _, _, _, _, _, t', p', v_sub | .variant _ _ _ _ C_i _, _, _, _, _, t', p', v_sub
  | .array _ _ C_i _, _, _, _, _, t', p', v_sub | .box C_i, _, _, _, _, t', p', v_sub
  | .borrowMut _ C_i, _, _, _, _, t', p', v_sub => by
    unfold SymCtxPlaceTrace
    have _ := fun τm tm p vm => instPersistentSymCtxPlaceTrace env L C_i τm tm p vm t' p' v_sub
    infer_instance

/-- Unaddressed counterpart of `SymCtxPlaceTrace` for `OwnValNoAddr_hole_acc`: stays unaddressed
    (`p? = none`) through `.tuple`/`.variant`/`.array`, and transitions into `SymCtxPlaceTrace`
    (`p? = some p'`) upon crossing `.box` or `.borrowMut`. -/
noncomputable def SymCtxOptPlaceTrace (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) :
    SymValCtx → SymTy → TyApp → LLBCVal → TyApp → Option MrPlace → LLBCVal → IProp GF
  | .hole, _, t_root, v_llbc, t', p?, v_sub => iprop(⌜t' = t_root ∧ p? = none ∧ v_sub = v_llbc⌝)
  | .tuple pre C_i post, τ, _, v_llbc, t', p?, v_sub =>
    iprop(∃ τ_mid t_mid vs v_mid,
      ⌜SymCtxStepTy? env.krate (.tuple pre C_i post) τ = some τ_mid ∧
        v_llbc = .tuple vs ∧ vs[pre.length]? = some v_mid⌝ ∗
      SymCtxOptPlaceTrace env L C_i τ_mid t_mid v_mid t' p? v_sub)
  | .variant tid vid disc pre C_i post, τ, _, v_llbc, t', p?, v_sub =>
    iprop(∃ τ_mid t_mid vs v_mid,
      ⌜SymCtxStepTy? env.krate (.variant tid vid disc pre C_i post) τ = some τ_mid ∧
        v_llbc = .variant disc vs ∧ vs[pre.length]? = some v_mid⌝ ∗
      SymCtxOptPlaceTrace env L C_i τ_mid t_mid v_mid t' p? v_sub)
  | .array et pre C_i post, τ, _, v_llbc, t', p?, v_sub =>
    iprop(∃ τ_mid t_mid vs v_mid,
      ⌜SymCtxStepTy? env.krate (.array et pre C_i post) τ = some τ_mid ∧
        v_llbc = .array vs ∧ vs[pre.length]? = some v_mid⌝ ∗
      SymCtxOptPlaceTrace env L C_i τ_mid t_mid v_mid t' p? v_sub)
  | .box C_i, τ, _, v_llbc, t', p?, v_sub =>
    iprop(∃ (τ_mid : SymTy) (t_mid : TyApp) (p_heap p' : MrPlace) (inner_v : LLBCVal)
        (bid : AllocId) (rty_c : ResolvedTy) (subSz : Size) (subAl : Align),
      ⌜SymCtxStepTy? env.krate (.box C_i) τ = some τ_mid ∧
        p? = some p' ∧ v_llbc = .box p_heap inner_v ∧
        p_heap.ptr.thin_pointer.provenance = some (bid, ()) ∧
        p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧ 0 < p_heap.ptr.thin_pointer.addr ∧
        subAl.isAligned p_heap.ptr.thin_pointer.addr = true ∧
        TyApp.resolve? T pc env.hκ.toInstCtx t_mid false 64 = .ok rty_c ∧
        rty_c.ty.layout? T = some (.Sized subSz subAl)⌝ ∗
      alloc_info (T := T) bid .Heap p_heap.ptr.thin_pointer.addr subSz subAl ∗
      live_place_inbounds T p_heap subSz ∗ SymCtxPlaceTrace env L C_i τ_mid t_mid p_heap inner_v t' p' v_sub)
  | .borrowMut ℓ C_i, τ, _, v_llbc, t', p?, v_sub =>
    iprop(∃ (τ_mid : SymTy) (t_mid : TyApp) (p_mid p' : MrPlace) (v_in : LLBCVal) (rty_c : ResolvedTy),
      ⌜SymCtxStepTy? env.krate (.borrowMut ℓ C_i) τ = some τ_mid ∧
        SymTyAppCompat env τ_mid t_mid ∧
        p? = some p' ∧ v_llbc = .borrowMut (L ℓ) v_in ∧
        TyApp.resolve? T pc env.hκ.toInstCtx t_mid false 64 = .ok rty_c⌝ ∗
      ((L ℓ) ↦addr p_mid) ∗ SymCtxPlaceTrace env L C_i τ_mid t_mid p_mid v_in t' p' v_sub)
  | .slice _ _ _ _, _, _, _, _, _, _ | .loanShr _ _, _, _, _, _, _, _ => iprop(⌜False⌝)

theorem SymCtxOptPlaceTrace_pattern (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (C : SymValCtx) (base : SymTy) (pat : TypePattern)
    (t_root : TyApp) (v_llbc : LLBCVal)
    (t' : TyApp) (p? : Option MrPlace) (v_sub : LLBCVal) :
    SymCtxOptPlaceTrace env L C (.pattern base pat) t_root v_llbc t' p? v_sub =
      SymCtxOptPlaceTrace env L C base t_root v_llbc t' p? v_sub := by
  cases C <;> simp only [SymCtxOptPlaceTrace, SymCtxStepTy?_pattern]

instance instPersistentSymCtxOptPlaceTrace (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) :
    ∀ (C : SymValCtx) (τ : SymTy) (t_root : TyApp) (v_llbc : LLBCVal)
      (t' : TyApp) (p? : Option MrPlace) (v_sub : LLBCVal),
      Persistent (PROP := IProp GF) (SymCtxOptPlaceTrace env L C τ t_root v_llbc t' p? v_sub)
  | .hole, _, _, _, _, _, _ | .slice _ _ _ _, _, _, _, _, _, _ | .loanShr _ _, _, _, _, _, _, _
  | .box _, _, _, _, _, _, _ | .borrowMut _ _, _, _, _, _, _, _ => by
    unfold SymCtxOptPlaceTrace; infer_instance
  | .tuple _ C_i _, _, _, _, t', p?, v_sub | .variant _ _ _ _ C_i _, _, _, _, t', p?, v_sub
  | .array _ _ C_i _, _, _, _, t', p?, v_sub => by
    unfold SymCtxOptPlaceTrace
    have _ := fun τm tm vm => instPersistentSymCtxOptPlaceTrace env L C_i τm tm vm t' p? v_sub
    infer_instance

/-- Root `TyApp` layout-congruence for `SymCtxPlaceTrace` across `.TypeVar` / `.Alias` / `.Pattern`
    wrappers (`C ≠ .hole`). -/
theorem SymCtxPlaceTrace_congr_root_ty (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    {C : SymValCtx} (hne : C ≠ .hole) (τ : SymTy)
    {t₁ t₂ : TyApp} {rty₁ rty₂ : ResolvedTy}
    (hr₁ : TyApp.resolve? T pc env.hκ.toInstCtx t₁ false 64 = .ok rty₁)
    (hr₂ : TyApp.resolve? T pc env.hκ.toInstCtx t₂ false 64 = .ok rty₂)
    (hty : rty₁.ty = rty₂.ty)
    (p_root : MrPlace) (v_llbc : LLBCVal) (t' : TyApp) (p' : MrPlace) (v_sub : LLBCVal) :
    SymCtxPlaceTrace env L C τ t₁ p_root v_llbc t' p' v_sub ⊢@{IProp GF}
      SymCtxPlaceTrace env L C τ t₂ p_root v_llbc t' p' v_sub := by
  cases C with
  | hole => exact absurd rfl hne
  | slice _ _ _ _ | loanShr _ _ | box _ | borrowMut _ _ => unfold SymCtxPlaceTrace; iintro H; iexact H
  | tuple pre C_i post | variant _ _ _ pre C_i post =>
    unfold SymCtxPlaceTrace
    iintro ⟨%τ_mid, %t_mid, %off, %rp, %rc, %sz, %subSz, %al, %subAl, %vs, %v_mid,
      %⟨hstep, hv, hvi, hrp, hrc, hlp, hlc, hfit, hal⟩, Htr⟩
    rw [hr₁] at hrp; injection hrp with he; subst he
    iexists τ_mid, t_mid, off, rty₂, rc, sz, subSz, al, subAl, vs, v_mid
    isplitr; · ipureintro; exact ⟨hstep, hv, hvi, hr₂, hrc, hty ▸ hlp, hlc, hfit, hal⟩
    iexact Htr
  | array et pre C_i post =>
    unfold SymCtxPlaceTrace
    iintro ⟨%τ_mid, %t_mid, %off, %rp, %rc, %sz, %subSz, %al, %subAl, %vs, %v_mid,
      %⟨hstep, hv, hvi, hoff, hrp, hrc, hlp, hlc, hfit, hal⟩, Htr⟩
    rw [hr₁] at hrp; injection hrp with he; subst he
    iexists τ_mid, t_mid, off, rty₂, rc, sz, subSz, al, subAl, vs, v_mid
    isplitr; · ipureintro; exact ⟨hstep, hv, hvi, hoff, hr₂, hrc, hty ▸ hlp, hlc, hfit, hal⟩
    iexact Htr

theorem SymCtxOptPlaceTrace_congr_root (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    {C : SymValCtx} (hne : C ≠ .hole) (τ : SymTy) (t₁ t₂ : TyApp)
    (v_llbc : LLBCVal) (t' : TyApp) (p? : Option MrPlace) (v_sub : LLBCVal) :
    SymCtxOptPlaceTrace env L C τ t₁ v_llbc t' p? v_sub =
      SymCtxOptPlaceTrace env L C τ t₂ v_llbc t' p? v_sub := by
  cases C with | hole => exact absurd rfl hne | _ => rfl

/-- Persistent borrow-hop place-bounds oracle matching `LoanPlaceBounds T loanTy?`
    (`OwnStateLedger.lean:33–39`): queries ONLY the specific `ty_mr` recorded in `loanTy? (L ℓ)`. -/
noncomputable def TraversedLoanPlaceBounds (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (L : LLBC.Loan → LLBC.Loan) (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty) :
    SymValCtx → IProp GF
  | .hole | .slice _ _ _ _ | .loanShr _ _ => iprop(emp)
  | .tuple _ C_i _ | .variant _ _ _ _ C_i _ | .array _ _ C_i _ | .box C_i =>
    TraversedLoanPlaceBounds T L loanTy? C_i
  | .borrowMut ℓ C_i =>
    iprop((□ ∀ (ty_mr : _root_.MiniRust.Ty) (p_mid : MrPlace),
        ⌜loanTy? (L ℓ) = some ty_mr⌝ -∗
        ((L ℓ) ↦addr p_mid) -∗ PlaceInboundsForTy T ty_mr p_mid) ∗
      TraversedLoanPlaceBounds T L loanTy? C_i)

instance instPersistentTraversedLoanPlaceBounds
    (L : LLBC.Loan → LLBC.Loan) (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty) :
    ∀ (C : SymValCtx), Persistent (PROP := IProp GF) (TraversedLoanPlaceBounds T L loanTy? C)
  | .hole | .slice _ _ _ _ | .loanShr _ _ => by unfold TraversedLoanPlaceBounds; infer_instance
  | .tuple _ C_i _ | .variant _ _ _ _ C_i _ | .array _ _ C_i _ | .box C_i | .borrowMut _ C_i => by
    unfold TraversedLoanPlaceBounds
    have _ := instPersistentTraversedLoanPlaceBounds L loanTy? C_i; infer_instance

/-- Direct bridge from `LoanPlaceBounds T loanTy?` (`OwnStateLedger.lean:33–39`, definitionally the LHS)
    into `TraversedLoanPlaceBounds T L loanTy? C` for any context `C`. -/
theorem TraversedLoanPlaceBounds_of_oracle
    (L : LLBC.Loan → LLBC.Loan) (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty)
    (C : SymValCtx) :
    (□ ∀ (ℓ_phys : LLBC.Loan) (ty_mr : _root_.MiniRust.Ty) (p : MrPlace),
        ⌜loanTy? ℓ_phys = some ty_mr⌝ -∗ (ℓ_phys ↦addr p) -∗ PlaceInboundsForTy T ty_mr p)
      ⊢@{IProp GF} TraversedLoanPlaceBounds T L loanTy? C := by
  induction C with
  | hole | slice _ _ _ _ | loanShr _ _ =>
    unfold TraversedLoanPlaceBounds; iintro _; itrivial
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | box _ ih =>
    unfold TraversedLoanPlaceBounds; exact ih
  | borrowMut ℓ _ ih =>
    unfold TraversedLoanPlaceBounds
    iintro #Horacle
    isplitr
    · iintro !> %ty_mr %p_mid %hloan Haddr
      iapply Horacle $$ %(L ℓ) %ty_mr %p_mid
      · ipureintro; exact hloan
      · iexact Haddr
    · iapply ih $$ Horacle

/-- Vacuous construction of `TraversedLoanPlaceBounds` when `C.insideBorrowMut = false`. -/
theorem TraversedLoanPlaceBounds_of_noBorrow
    (L : LLBC.Loan → LLBC.Loan) (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty)
    {C : SymValCtx} (hnb : C.insideBorrowMut = false) :
    ⊢@{IProp GF} TraversedLoanPlaceBounds T L loanTy? C := by
  induction C with
  | hole | slice _ _ _ _ | loanShr _ _ => unfold TraversedLoanPlaceBounds; itrivial
  | borrowMut _ _ => simp [SymValCtx.insideBorrowMut] at hnb
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | box _ ih =>
    simp only [SymValCtx.insideBorrowMut] at hnb
    unfold TraversedLoanPlaceBounds; exact ih hnb

omit [LLBCBaseGS GF] in
theorem PlaceInboundsForTy_congr_layout {ty₁ ty₂ : _root_.MiniRust.Ty}
    (hlay : ty₁.layout? T = ty₂.layout? T) (p : MrPlace) :
    PlaceInboundsForTy (GF := GF) T ty₁ p = PlaceInboundsForTy (GF := GF) T ty₂ p := by
  unfold PlaceInboundsForTy; rw [hlay]

omit [LLBCBaseGS GF] in
theorem PlaceInboundsForTy_of_layout_eq {ty₁ ty₂ : _root_.MiniRust.Ty}
    (hlay : ty₁.layout? T = ty₂.layout? T) (p : MrPlace) :
    PlaceInboundsForTy (GF := GF) T ty₁ p ⊢@{IProp GF} PlaceInboundsForTy (GF := GF) T ty₂ p := by
  rw [PlaceInboundsForTy_congr_layout (GF := GF) hlay p]

omit [LLBCBaseGS GF] in
private theorem oph_placeInboundsForTy_offset
    {ty_p ty_c : _root_.MiniRust.Ty} {sz subSz : Size} {al subAl : Align}
    {p_root : MrPlace} {off : Offset}
    (hlay_p : ty_p.layout? T = some (.Sized sz al))
    (hlay_c : ty_c.layout? T = some (.Sized subSz subAl))
    (hfit : off.raw + subSz.raw ≤ sz.raw)
    (hal_imp : al.isAligned p_root.ptr.thin_pointer.addr = true →
      subAl.isAligned (p_root.ptr.thin_pointer.addr + off.bytes) = true) :
    PlaceInboundsForTy (GF := GF) T ty_p p_root ⊢@{IProp GF}
      PlaceInboundsForTy (GF := GF) T ty_c (placeOffset p_root off) := by
  have hfit_b : off.bytes + subSz.bytes ≤ sz.bytes := by
    simp only [Size.bytes, Int.ofNat_eq_natCast]; exact_mod_cast hfit
  unfold PlaceInboundsForTy; rw [hlay_p, hlay_c]
  iintro ⟨%hb_p, #Hlive_p⟩
  isplitr; · ipureintro; exact hb_p.sub_place hfit_b (hal_imp hb_p.2.1)
  · iapply (live_place_inbounds_offset p_root sz off subSz hfit) $$ Hlive_p

omit [LLBCBaseGS GF] in
private theorem oph_placeInboundsForTy_heap
    {ty_c : _root_.MiniRust.Ty} {subSz : Size} {subAl : Align} {p_heap : MrPlace}
    (hlay_c : ty_c.layout? T = some (.Sized subSz subAl))
    (hpos : 0 < p_heap.ptr.thin_pointer.addr)
    (hal_sub : subAl.isAligned p_heap.ptr.thin_pointer.addr = true)
    (hinb_end : SpecInt.inBounds (p_heap.ptr.thin_pointer.addr + subSz.bytes) .Unsigned (Target.ptrSize T) = true) :
    live_place_inbounds T p_heap subSz ⊢@{IProp GF}
      PlaceInboundsForTy (GF := GF) T ty_c p_heap := by
  unfold PlaceInboundsForTy; rw [hlay_c]; iintro #Hlive
  isplitr; · ipureintro; exact ⟨hpos, hal_sub, hinb_end⟩
  · iexact Hlive

/-- `[P1-2]` Derive `PlaceInboundsForTy T rty'.ty p'` from `PlaceInboundsForTy T rty_root.ty p_root`,
    `SymCtxPlaceTrace`, `TraversedLoanPlaceBounds T L loanTy?` (discharged by `LoanPlaceBounds T loanTy?`
    via `TraversedLoanPlaceBounds_of_oracle`), `SymCtxLoanLayoutsMatch`, and
    (only if `C.hasBoxHop = true`) `HeapAllocBounds T`. -/
theorem SymCtxPlaceTrace_inbounds (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty)
    (C : SymValCtx) {τ : SymTy} {t_root : TyApp} {p_root : MrPlace} {v_llbc : LLBCVal}
    {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal} {rty_root rty' : ResolvedTy}
    (hr_root : TyApp.resolve? T pc env.hκ.toInstCtx t_root false 64 = .ok rty_root)
    (hr' : TyApp.resolve? T pc env.hκ.toInstCtx t' false 64 = .ok rty')
    (hmatch : SymCtxLoanLayoutsMatch env L loanTy? C τ) :
    PlaceInboundsForTy T rty_root.ty p_root ∗
      SymCtxPlaceTrace env L C τ t_root p_root v_llbc t' p' v_sub ∗
      TraversedLoanPlaceBounds T L loanTy? C ∗
      (if C.hasBoxHop then HeapAllocBounds (GF := GF) T else iprop(emp)) ⊢@{IProp GF}
    PlaceInboundsForTy T rty'.ty p' := by
  induction C generalizing τ t_root p_root v_llbc rty_root with
  | hole =>
    unfold SymCtxPlaceTrace; iintro ⟨#Hinb, %⟨ht_eq, hp_eq, _⟩, _, _⟩
    subst ht_eq; subst hp_eq; rw [hr_root] at hr'; injection hr' with hr_eq; subst hr_eq; iexact Hinb
  | slice _ _ _ _ | loanShr _ _ =>
    unfold SymCtxPlaceTrace; iintro ⟨_, %hf, _, _⟩; exact False.elim hf
  | tuple pre C_i post ih | variant _ _ _ pre C_i post ih =>
    unfold SymCtxPlaceTrace TraversedLoanPlaceBounds SymValCtx.hasBoxHop
    iintro ⟨#Hinb_p, ⟨%τ_mid, %t_mid, %off, %rty_p, %rty_c, %sz, %subSz, %al, %subAl, %vs, %v_mid,
      %⟨hstep, _, _, hr_p, hr_c, hlay_p, hlay_c, hfit, hal_sub⟩, #Htr⟩, #Hloans, Hheap⟩
    rw [hr_root] at hr_p; injection hr_p with he; subst he
    have hmatch_i : SymCtxLoanLayoutsMatch env L loanTy? C_i τ_mid := by
      intro ℓ' ty' hmem; apply hmatch ℓ' ty'; unfold SymCtxLoanTypes; simp only [hstep]; exact hmem
    ihave #Hinb_c := oph_placeInboundsForTy_offset hlay_p hlay_c hfit (fun _ => hal_sub) $$ Hinb_p
    iapply (ih hr_c hmatch_i); iframe Hinb_c Htr Hloans Hheap
  | array et pre C_i post ih =>
    unfold SymCtxPlaceTrace TraversedLoanPlaceBounds SymValCtx.hasBoxHop
    iintro ⟨#Hinb_p, ⟨%τ_mid, %t_mid, %off, %rty_p, %rty_c, %sz, %subSz, %al, %subAl, %vs, %v_mid,
      %⟨hstep, _, _, _, hr_p, hr_c, hlay_p, hlay_c, hfit, hal_imp⟩, #Htr⟩, #Hloans, Hheap⟩
    rw [hr_root] at hr_p; injection hr_p with he; subst he
    have hmatch_i : SymCtxLoanLayoutsMatch env L loanTy? C_i τ_mid := by
      intro ℓ' ty' hmem; apply hmatch ℓ' ty'; unfold SymCtxLoanTypes; simp only [hstep]; exact hmem
    ihave #Hinb_c := oph_placeInboundsForTy_offset hlay_p hlay_c hfit hal_imp $$ Hinb_p
    iapply (ih hr_c hmatch_i); iframe Hinb_c Htr Hloans Hheap
  | box C_i ih =>
    unfold SymCtxPlaceTrace TraversedLoanPlaceBounds SymValCtx.hasBoxHop; simp only [↓reduceIte]
    iintro ⟨_, ⟨%τ_mid, %t_mid, %p_heap, %inner_v, %bid, %rty_c, %subSz, %subAl,
      %⟨hstep, _, _, _, _, hpos, hal_sub, hr_c, hlay_c⟩, #Hinfo, #Hlive, #Htr⟩, #Hloans, #Hheap⟩
    have hmatch_i : SymCtxLoanLayoutsMatch env L loanTy? C_i τ_mid := by
      intro ℓ' ty' hmem; apply hmatch ℓ' ty'; unfold SymCtxLoanTypes; simp only [hstep]; exact hmem
    iunfold HeapAllocBounds at Hheap
    ihave %hinb_end := Hheap $$ %bid %p_heap.ptr.thin_pointer.addr %subSz %subAl Hinfo
    ihave #Hinb_c := oph_placeInboundsForTy_heap hlay_c hpos hal_sub hinb_end $$ Hlive
    iapply (ih hr_c hmatch_i)
    isplitr; · iexact Hinb_c
    isplitr; · iexact Htr
    isplitr; · iexact Hloans
    cases C_i.hasBoxHop <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · itrivial
    · unfold HeapAllocBounds; iexact Hheap
  | borrowMut ℓ C_i ih =>
    unfold SymCtxPlaceTrace TraversedLoanPlaceBounds SymValCtx.hasBoxHop
    iintro ⟨_, ⟨%τ_mid, %t_mid, %p_mid, %v_in, %rty_c, %⟨hstep, hcomp_c, _, hr_c⟩, #Haddr, #Htr⟩,
      ⟨#Hlk, #Hloans⟩, Hheap⟩
    have hhead : (ℓ, τ_mid) ∈ SymCtxLoanTypes env.krate (.borrowMut ℓ C_i) τ := by
      unfold SymCtxLoanTypes; simp [hstep]
    obtain ⟨ty_mr, hloan_ty, hlay_fn⟩ := hmatch ℓ τ_mid hhead
    have hlay_eq : ty_mr.layout? T = rty_c.ty.layout? T := hlay_fn t_mid rty_c hcomp_c hr_c
    have hmatch_i : SymCtxLoanLayoutsMatch env L loanTy? C_i τ_mid := by
      intro ℓ' ty' hmem; apply hmatch ℓ' ty'
      unfold SymCtxLoanTypes; simp only [hstep]; exact List.mem_cons_of_mem _ hmem
    ihave Hpure_l : ⌜loanTy? (L ℓ) = some ty_mr⌝ $$ []
    · ipureintro; exact hloan_ty
    ihave #Hinb_mr := Hlk $$ %ty_mr %p_mid Hpure_l Haddr
    ihave #Hinb_c := PlaceInboundsForTy_of_layout_eq hlay_eq p_mid $$ Hinb_mr
    iapply (ih hr_c hmatch_i); iframe Hinb_c Htr Hloans Hheap

/-- `.box`-free specialization of `SymCtxPlaceTrace_inbounds` requiring ONLY
    `PlaceInboundsForTy` at the root and `TraversedLoanPlaceBounds` (`LoanPlaceBounds`). -/
theorem SymCtxPlaceTrace_inbounds_noBox (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty)
    {C : SymValCtx} (hnb : C.hasBoxHop = false)
    {τ : SymTy} {t_root : TyApp} {p_root : MrPlace} {v_llbc : LLBCVal}
    {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal} {rty_root rty' : ResolvedTy}
    (hr_root : TyApp.resolve? T pc env.hκ.toInstCtx t_root false 64 = .ok rty_root)
    (hr' : TyApp.resolve? T pc env.hκ.toInstCtx t' false 64 = .ok rty')
    (hmatch : SymCtxLoanLayoutsMatch env L loanTy? C τ) :
    PlaceInboundsForTy T rty_root.ty p_root ∗
      SymCtxPlaceTrace env L C τ t_root p_root v_llbc t' p' v_sub ∗
      TraversedLoanPlaceBounds T L loanTy? C ⊢@{IProp GF}
      PlaceInboundsForTy T rty'.ty p' := by
  iintro ⟨#Hinb, #Htr, #Hloans⟩; iapply (SymCtxPlaceTrace_inbounds env L loanTy? C hr_root hr' hmatch)
  rw [hnb]; simp only [Bool.false_eq_true, ↓reduceIte]
  isplitr; · iexact Hinb
  isplitr; · iexact Htr
  isplitr; · iexact Hloans
  itrivial

/-- Pure-projection specialization of `SymCtxPlaceTrace_inbounds` (`C.hasBoxHop = false` and
    `C.insideBorrowMut = false`): requires NO `loanTy?`, NO `TraversedLoanPlaceBounds`, and NO `HeapAllocBounds`. -/
theorem SymCtxPlaceTrace_inbounds_pureProj (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    {C : SymValCtx} (hnb : C.hasBoxHop = false) (hnm : C.insideBorrowMut = false)
    {τ : SymTy} {t_root : TyApp} {p_root : MrPlace} {v_llbc : LLBCVal}
    {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal} {rty_root rty' : ResolvedTy}
    (hr_root : TyApp.resolve? T pc env.hκ.toInstCtx t_root false 64 = .ok rty_root)
    (hr' : TyApp.resolve? T pc env.hκ.toInstCtx t' false 64 = .ok rty') :
    PlaceInboundsForTy T rty_root.ty p_root ∗
      SymCtxPlaceTrace env L C τ t_root p_root v_llbc t' p' v_sub ⊢@{IProp GF}
      PlaceInboundsForTy T rty'.ty p' := by
  iintro ⟨#Hinb, #Htr⟩
  ihave #Hloans : TraversedLoanPlaceBounds T L (fun _ => none) C $$ []
  · iapply (TraversedLoanPlaceBounds_of_noBorrow L (fun _ => none) hnm)
  iapply (SymCtxPlaceTrace_inbounds_noBox env L (fun _ => none) hnb hr_root hr'
    (SymCtxLoanLayoutsMatch_of_noBorrow env L (fun _ => none) hnm τ))
  iframe Hinb Htr Hloans

/-- Unaddressed (`SymCtxOptPlaceTrace`) counterpart of `SymCtxPlaceTrace_inbounds`. -/
theorem SymCtxOptPlaceTrace_inbounds (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty)
    (C : SymValCtx) {τ : SymTy} {t_root : TyApp} {v_llbc : LLBCVal}
    {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal} {rty' : ResolvedTy}
    (hr' : TyApp.resolve? T pc env.hκ.toInstCtx t' false 64 = .ok rty')
    (hmatch : SymCtxLoanLayoutsMatch env L loanTy? C τ) :
    SymCtxOptPlaceTrace env L C τ t_root v_llbc t' (some p') v_sub ∗
      TraversedLoanPlaceBounds T L loanTy? C ∗
      (if C.hasBoxHop then HeapAllocBounds (GF := GF) T else iprop(emp)) ⊢@{IProp GF}
    PlaceInboundsForTy T rty'.ty p' := by
  induction C generalizing τ t_root v_llbc with
  | hole => unfold SymCtxOptPlaceTrace; iintro ⟨%⟨_, hnone, _⟩, _, _⟩; cases hnone
  | slice _ _ _ _ | loanShr _ _ => unfold SymCtxOptPlaceTrace; iintro ⟨%hf, _, _⟩; exact False.elim hf
  | tuple _ C_i _ ih | variant _ _ _ _ C_i _ ih | array _ _ C_i _ ih =>
    unfold SymCtxOptPlaceTrace TraversedLoanPlaceBounds SymValCtx.hasBoxHop
    iintro ⟨⟨%τ_mid, %t_mid, %vs, %v_mid, %⟨hstep, _, _⟩, #Htr⟩, #Hloans, Hheap⟩
    have hmatch_i : SymCtxLoanLayoutsMatch env L loanTy? C_i τ_mid := by
      intro ℓ' ty' hmem; apply hmatch ℓ' ty'; unfold SymCtxLoanTypes; simp only [hstep]; exact hmem
    iapply (ih hmatch_i); iframe Htr Hloans Hheap
  | box C_i _ =>
    unfold SymCtxOptPlaceTrace TraversedLoanPlaceBounds SymValCtx.hasBoxHop; simp only [↓reduceIte]
    iintro ⟨⟨%τ_mid, %t_mid, %p_heap, %p_out, %inner_v, %bid, %rty_c, %subSz, %subAl,
      %⟨hstep, hp_eq, _, _, _, _, hpos, hal_sub, hr_c, hlay_c⟩, #Hinfo, #Hlive, #Htr⟩, #Hloans, #Hheap⟩
    injection hp_eq with hp'; subst hp'
    have hmatch_i : SymCtxLoanLayoutsMatch env L loanTy? C_i τ_mid := by
      intro ℓ' ty' hmem; apply hmatch ℓ' ty'; unfold SymCtxLoanTypes; simp only [hstep]; exact hmem
    iunfold HeapAllocBounds at Hheap
    ihave %hinb_end := Hheap $$ %bid %p_heap.ptr.thin_pointer.addr %subSz %subAl Hinfo
    ihave #Hinb_c := oph_placeInboundsForTy_heap hlay_c hpos hal_sub hinb_end $$ Hlive
    iapply (SymCtxPlaceTrace_inbounds env L loanTy? C_i hr_c hr' hmatch_i)
    isplitr; · iexact Hinb_c
    isplitr; · iexact Htr
    isplitr; · iexact Hloans
    cases C_i.hasBoxHop <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · itrivial
    · unfold HeapAllocBounds; iexact Hheap
  | borrowMut ℓ C_i _ =>
    unfold SymCtxOptPlaceTrace TraversedLoanPlaceBounds SymValCtx.hasBoxHop
    iintro ⟨⟨%τ_mid, %t_mid, %p_mid, %p_out, %v_in, %rty_c,
      %⟨hstep, hcomp_c, hp_eq, _, hr_c⟩, #Haddr, #Htr⟩, ⟨#Hlk, #Hloans⟩, Hheap⟩
    injection hp_eq with hp'; subst hp'
    have hhead : (ℓ, τ_mid) ∈ SymCtxLoanTypes env.krate (.borrowMut ℓ C_i) τ := by
      unfold SymCtxLoanTypes; simp [hstep]
    obtain ⟨ty_mr, hloan_ty, hlay_fn⟩ := hmatch ℓ τ_mid hhead
    have hlay_eq : ty_mr.layout? T = rty_c.ty.layout? T := hlay_fn t_mid rty_c hcomp_c hr_c
    have hmatch_i : SymCtxLoanLayoutsMatch env L loanTy? C_i τ_mid := by
      intro ℓ' ty' hmem; apply hmatch ℓ' ty'
      unfold SymCtxLoanTypes; simp only [hstep]; exact List.mem_cons_of_mem _ hmem
    ihave Hpure_l : ⌜loanTy? (L ℓ) = some ty_mr⌝ $$ []
    · ipureintro; exact hloan_ty
    ihave #Hinb_mr := Hlk $$ %ty_mr %p_mid Hpure_l Haddr
    ihave #Hinb_c := PlaceInboundsForTy_of_layout_eq hlay_eq p_mid $$ Hinb_mr
    iapply (SymCtxPlaceTrace_inbounds env L loanTy? C_i hr_c hr' hmatch_i)
    iframe Hinb_c Htr Hloans Hheap

end SymCtxPlaceTraceAndHelpers

/-! ## Section 4: Silent Kernel Sanity Canaries (`0` Banned Tokens) -/

section CoreSanityCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (κ : InstCtx T GF pc (SemCtx.empty (T := T) (GF := GF) (pc := pc)))
    (γt : LLBCThreadId) (γf : GName) (F : CoPset) (P : IProp GF) :
    LUpd1Steps 0 κ γt γf ⊤ F P = LUpd1 κ γt γf ⊤ F P :=
  LUpd1Steps_zero_eq κ γt γf ⊤ F P

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) {τ : SymTy} {t : TyApp}
    (hc : SymTyAppCompat env τ t) (γt : LLBCThreadId) (p : MrPlace) (ℓ : LLBC.Loan) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p (.loanMut ℓ) ⊣⊢@{IProp GF} iprop(ℓ ↦addr p) :=
  hc.ownPlace_loanMut_iff_any γt p ℓ

/-- Non-vacuity canary for `[P1-1]`: `LoanPlaceBounds T loanTy?` discharges
    `TraversedLoanPlaceBounds T L loanTy? (.borrowMut ℓ .hole)` and derives
    `PlaceInboundsForTy T rty'.ty p'` along `C = .borrowMut ℓ .hole` querying ONLY `loanTy? (L ℓ)`. -/
private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty)
    (ℓ : LLBC.Loan) (ρ : RegionVar) (innerTy : SymTy)
    {t_root t' : TyApp} {p_root p' : MrPlace} {v_in : LLBCVal} {rty_root rty' : ResolvedTy}
    (hr_root : TyApp.resolve? T pc env.hκ.toInstCtx t_root false 64 = .ok rty_root)
    (hr' : TyApp.resolve? T pc env.hκ.toInstCtx t' false 64 = .ok rty')
    (hmatch : SymCtxLoanLayoutsMatch env L loanTy? (.borrowMut ℓ .hole) (.ref ρ innerTy .Mut)) :
    PlaceInboundsForTy T rty_root.ty p_root ∗
      SymCtxPlaceTrace env L (.borrowMut ℓ .hole) (.ref ρ innerTy .Mut)
        t_root p_root (.borrowMut (L ℓ) v_in) t' p' v_in ∗
      (□ ∀ (ℓ_phys : LLBC.Loan) (ty_mr : _root_.MiniRust.Ty) (p : MrPlace),
        ⌜loanTy? ℓ_phys = some ty_mr⌝ -∗ (ℓ_phys ↦addr p) -∗ PlaceInboundsForTy T ty_mr p)
      ⊢@{IProp GF} PlaceInboundsForTy T rty'.ty p' := by
  iintro ⟨#Hinb, #Htr, #Horacle⟩
  ihave #Hloans := TraversedLoanPlaceBounds_of_oracle L loanTy? (.borrowMut ℓ .hole) $$ Horacle
  iapply (SymCtxPlaceTrace_inbounds_noBox env L loanTy? rfl hr_root hr' hmatch)
  iframe Hinb Htr Hloans

end CoreSanityCanaries

end Aeneas.IrisWP
