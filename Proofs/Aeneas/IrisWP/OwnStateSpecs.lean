/-
  Wave-3B Aeneas Function, Drop-Glue, & Shallow-`Box::drop` Specifications (`Aeneas.IrisWP.OwnStateSpecs`).

  Part of `M47` (`OwnStateSpecs`, zero dependency on `OwnStateAbs` so both build in parallel):
  - **Section 1**: `PlaceInboundsFor`, `MutPlaceBind`, `ShrPlaceBind`, `AeneasCallBinds`,
      `OwnCallArg` / `OwnCallArgs`, `OwnCallRet` / `BackTupleSpec` / `ShrReturnWands`
      (supporting borrow-free types, `&'ρ mut` / `&'ρ` references, nested `&'ρ_out mut (&'ρ_in mut T)`,
      tuples, `Box`, patterns, and borrow-bearing ADTs via `InferredSigSlots`).
  - **Section 2**: Unified `aeneasSigFnSpec`, Mode-1 `aeneasPolyFnSpec`, Mode-2 `aeneasMode2FnSpec`,
      `PlaceMetaOkFor`, `dropGlueFnSpec`, and `shallowBoxDropFnSpec` (all absorbing/returning
      `NaPool γt (↑unsyncN)` and targeting `LLBC.lfn_spec` directly).
  - **Section 3**: Non-circular `CrateFnEnv`, `CrateFnSpecsCharon` (`Persistent` + `CrateFnSpecsCharon_loeb`),
      6 category lookups + `singletonFnSpec` / `LAllFnSpecs` bridges, proof-carrying
      `ExternFunCharon`, and `CalleeSpecsSound`.
  - **Section 4**: Silent kernel sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.OwnStateCore
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.Sym.Gen.SubstInstSigFanout
import Proofs.LLBC.CallWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Sym

/-- Distinct non-erased regions of `τ` for which `τ.giveBackSlotTy? [ρ]` is `some`. -/
def SymTy.projMutActiveRegions (τ : SymTy) : List RegionVar :=
  τ.dagDistinctRegions.filter fun ρ => (τ.giveBackSlotTy? [ρ]).isSome

/-- Un-erased borrow-bearing ADT `SymTy`s in the exact positional order of `SymTy.projMutSlotTysAt ρ`. -/
def SymTy.projMutOrigAdtTysAt (ρ : RegionVar) : SymTy → List SymTy
  | .tuple elems => elems.attach.flatMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he; e.projMutOrigAdtTysAt ρ
  | .box inner | .pattern inner _ => inner.projMutOrigAdtTysAt ρ
  | .adt id rs ts cs trs =>
      if ((SymTy.adt id rs ts cs trs).giveBackSlotTy? [ρ]).isSome then [.adt id rs ts cs trs] else []
  | _ => []
termination_by t => sizeOf t

theorem SymTy.projMutOrigAdtTysAt_length (ρ : RegionVar) (τ : SymTy) :
    (τ.projMutOrigAdtTysAt ρ).length = (τ.projMutSlotTysAt ρ).length := by
  cases hτ : τ with
  | tuple elems =>
    subst hτ; rw [SymTy.projMutOrigAdtTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]
    simp only [List.length_flatMap]; congr 1
    exact List.map_congr_left fun ⟨e, he⟩ _ => by
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact SymTy.projMutOrigAdtTysAt_length ρ e
  | box inner =>
    subst hτ; rw [SymTy.projMutOrigAdtTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]
    exact SymTy.projMutOrigAdtTysAt_length ρ inner
  | pattern inner pat =>
    subst hτ; rw [SymTy.projMutOrigAdtTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]
    exact SymTy.projMutOrigAdtTysAt_length ρ inner
  | adt id rs ts cs trs =>
    subst hτ; rw [SymTy.projMutOrigAdtTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]
    dsimp only; cases (SymTy.adt id rs ts cs trs).giveBackSlotTy? [ρ] <;> rfl
  | scalar _ | array _ _ | slice _ | ref _ _ _ | rawPtr _ _ | fnDef _ _
  | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
    subst hτ; rw [SymTy.projMutOrigAdtTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]
termination_by sizeOf τ

/-- Un-erased counterpart of `SymTy.giveBackSlotTy?`, stopping at `&'ρ mut inner` (`ρ ∈ R`)
    or `.adt` so nested inner slots retain exact region annotations (`[P1-2]`, `[P1-4]`). -/
def SymTy.giveBackOrigProjTy? (R : List RegionVar) : SymTy → Option SymTy
  | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .never | .traitType _ _ => none
  | .ref _ _ .Shared => none
  | .ref ρ inner .Mut =>
    if R.contains ρ then some (.ref ρ inner .Mut) else inner.giveBackOrigProjTy? R
  | .box inner | .pattern inner _ => inner.giveBackOrigProjTy? R
  | .array elem len => (elem.giveBackOrigProjTy? R).map (fun t => .array t len)
  | .slice elem => (elem.giveBackOrigProjTy? R).map .slice
  | .tuple elems =>
    combineTupleBackTys (elems.attach.filterMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf elems := list_mem_sizeOf_lt he; e.giveBackOrigProjTy? R)
  | .adt id rs ts cs trs =>
    let ts' := ts.attach.filterMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf ts := list_mem_sizeOf_lt he; e.giveBackOrigProjTy? R
    if rs.any (R.contains ·) || !ts'.isEmpty then some (.adt id rs ts cs trs) else none
termination_by t => sizeOf t
decreasing_by all_goals simp_wf; all_goals try omega

private theorem list_filterMap_length_eq_of_isSome {α β γ : Type _} (l : List α)
    (f : α → Option β) (g : α → Option γ) (h : ∀ x ∈ l, (f x).isSome = (g x).isSome) :
    (l.filterMap f).length = (l.filterMap g).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases hfx : f x <;> cases hgx : g x <;> simp_all

theorem SymTy.giveBackOrigProjTy?_isSome (R : List RegionVar) (τ : SymTy) :
    (τ.giveBackOrigProjTy? R).isSome = (τ.giveBackSlotTy? R).isSome := by
  cases hτ : τ with
  | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never | traitType _ _ =>
    subst hτ; rw [SymTy.giveBackOrigProjTy?.eq_def, SymTy.giveBackSlotTy?.eq_def]
  | ref ρ inner kind =>
    subst hτ; cases kind
    · rw [SymTy.giveBackOrigProjTy?.eq_def, SymTy.giveBackSlotTy?.eq_def]
      dsimp only; split
      · rfl
      · exact SymTy.giveBackOrigProjTy?_isSome R inner
    · rw [SymTy.giveBackOrigProjTy?.eq_def, SymTy.giveBackSlotTy?.eq_def]
  | box inner =>
    subst hτ; rw [SymTy.giveBackOrigProjTy?.eq_def, SymTy.giveBackSlotTy?.eq_def]
    exact SymTy.giveBackOrigProjTy?_isSome R inner
  | pattern inner pat =>
    subst hτ; rw [SymTy.giveBackOrigProjTy?.eq_def, SymTy.giveBackSlotTy?.eq_def]
    exact SymTy.giveBackOrigProjTy?_isSome R inner
  | array elem len =>
    subst hτ; rw [SymTy.giveBackOrigProjTy?.eq_def, SymTy.giveBackSlotTy?.eq_def]
    simpa [Option.isSome_map] using SymTy.giveBackOrigProjTy?_isSome R elem
  | slice elem =>
    subst hτ; rw [SymTy.giveBackOrigProjTy?.eq_def, SymTy.giveBackSlotTy?.eq_def]
    simpa [Option.isSome_map] using SymTy.giveBackOrigProjTy?_isSome R elem
  | tuple elems =>
    subst hτ; rw [SymTy.giveBackOrigProjTy?.eq_def, SymTy.giveBackSlotTy?.eq_def]
    have hlen := list_filterMap_length_eq_of_isSome elems.attach
      (fun ⟨e, _⟩ => e.giveBackOrigProjTy? R) (fun ⟨e, _⟩ => e.giveBackSlotTy? R)
      fun ⟨e, he⟩ _ => have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        SymTy.giveBackOrigProjTy?_isSome R e
    have hcb : ∀ (l₁ l₂ : List SymTy), l₁.length = l₂.length →
        (combineTupleBackTys l₁).isSome = (combineTupleBackTys l₂).isSome := by
      rintro (_ | ⟨_, _ | _⟩) (_ | ⟨_, _ | _⟩) hl <;> simp_all [combineTupleBackTys]
    exact hcb _ _ hlen
  | adt id rs ts cs trs =>
    subst hτ; rw [SymTy.giveBackOrigProjTy?.eq_def, SymTy.giveBackSlotTy?.eq_def]
    have hlen := list_filterMap_length_eq_of_isSome ts.attach
      (fun ⟨e, _⟩ => e.giveBackOrigProjTy? R) (fun ⟨e, _⟩ => e.giveBackSlotTy? R)
      fun ⟨e, he⟩ _ => have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        SymTy.giveBackOrigProjTy?_isSome R e
    have hempty : (ts.attach.filterMap fun ⟨e, _⟩ => e.giveBackOrigProjTy? R).isEmpty =
        (ts.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? R).isEmpty := by
      cases h1 : ts.attach.filterMap (fun ⟨e, _⟩ => e.giveBackOrigProjTy? R) <;>
        cases h2 : ts.attach.filterMap (fun ⟨e, _⟩ => e.giveBackSlotTy? R) <;> simp_all
    dsimp only; rw [hempty]
    cases (rs.any (R.contains ·) || !(ts.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? R).isEmpty) <;> rfl
termination_by sizeOf τ

/-- Un-erased inner slot types in the exact positional order of `SymTy.nestedMutInnerSlotsAt ρ`. -/
def SymTy.nestedMutOrigInnerTysAt (ρ : RegionVar) : SymTy → List SymTy
  | .tuple elems => elems.attach.flatMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he; e.nestedMutOrigInnerTysAt ρ
  | .box inner | .pattern inner _ => inner.nestedMutOrigInnerTysAt ρ
  | .ref ρ' inner .Mut =>
    if ρ != .erased && ρ' != .erased && ρ' != ρ && inner.hasBorrows && inner.nestedMutShapeOk &&
        inner.containsRegion ρ then
      (inner.giveBackOrigProjTy? [ρ]).toList
    else []
  | _ => []
termination_by t => sizeOf t

theorem SymTy.nestedMutOrigInnerTysAt_length (ρ : RegionVar) (τ : SymTy) :
    (τ.nestedMutOrigInnerTysAt ρ).length = (τ.nestedMutInnerSlotsAt ρ).length := by
  cases hτ : τ with
  | tuple elems =>
    subst hτ; rw [SymTy.nestedMutOrigInnerTysAt.eq_def, SymTy.nestedMutInnerSlotsAt.eq_def]
    simp only [List.length_flatMap]; congr 1
    exact List.map_congr_left fun ⟨e, he⟩ _ => by
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact SymTy.nestedMutOrigInnerTysAt_length ρ e
  | box inner =>
    subst hτ; rw [SymTy.nestedMutOrigInnerTysAt.eq_def, SymTy.nestedMutInnerSlotsAt.eq_def]
    exact SymTy.nestedMutOrigInnerTysAt_length ρ inner
  | pattern inner pat =>
    subst hτ; rw [SymTy.nestedMutOrigInnerTysAt.eq_def, SymTy.nestedMutInnerSlotsAt.eq_def]
    exact SymTy.nestedMutOrigInnerTysAt_length ρ inner
  | ref ρ' inner kind =>
    subst hτ; cases kind
    · rw [SymTy.nestedMutOrigInnerTysAt.eq_def, SymTy.nestedMutInnerSlotsAt.eq_def]
      dsimp only; split
      · have hs := SymTy.giveBackOrigProjTy?_isSome [ρ] inner
        cases h1 : inner.giveBackOrigProjTy? [ρ] <;> cases h2 : inner.giveBackSlotTy? [ρ] <;> simp_all
      · rfl
    · rw [SymTy.nestedMutOrigInnerTysAt.eq_def, SymTy.nestedMutInnerSlotsAt.eq_def]
  | scalar _ | array _ _ | slice _ | rawPtr _ _ | fnDef _ _
  | fnPtr _ _ | typeVar _ | traitType _ _ | adt _ _ _ _ _ | never =>
    subst hτ; rw [SymTy.nestedMutOrigInnerTysAt.eq_def, SymTy.nestedMutInnerSlotsAt.eq_def]
termination_by sizeOf τ

def SymTy.hasBoxTop : SymTy → Bool
  | .box _ => true
  | .pattern b _ => b.hasBoxTop
  | .tuple elems => elems.attach.any fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      e.hasBoxTop
  | _ => false
termination_by t => sizeOf t

end Aeneas.Sym

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Place-Inbounds, Borrow-Place Bindings, & Call Arg/Ret Ownership -/

section CallBindingsAndArgRet

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Pure non-wrapping, aligned, non-null address bounds for a sized place `p` of layout `(sz, al)`. -/
def SizedPlaceAddrBounds (T : Type) [Target T] (p : MrPlace) (sz : Size) (al : Align) : Prop :=
  0 < p.ptr.thin_pointer.addr ∧
  al.isAligned p.ptr.thin_pointer.addr = true ∧
  SpecInt.inBounds (p.ptr.thin_pointer.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true

theorem SizedPlaceAddrBounds.addr_inBounds {T : Type} [Target T] {p : MrPlace} {sz : Size} {al : Align}
    (h : SizedPlaceAddrBounds T p sz al) :
    SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true :=
  specInt_inBounds_unsigned_le_sg (Int.le_of_lt h.1)
    (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)) h.2.2

theorem SizedPlaceAddrBounds.offset_inBounds {T : Type} [Target T] {p : MrPlace} {sz off : Size} {al : Align}
    (h : SizedPlaceAddrBounds T p sz al) (hle : off.bytes ≤ sz.bytes) :
    SpecInt.inBounds (p.ptr.thin_pointer.addr + off.bytes) .Unsigned (Target.ptrSize T) = true :=
  specInt_inBounds_unsigned_le_sg
    (Int.add_nonneg (Int.le_of_lt h.1) (Int.natCast_nonneg _))
    (Int.add_le_add_left hle _) h.2.2

theorem SizedPlaceAddrBounds.sub_place {T : Type} [Target T] {p : MrPlace}
    {sz subSz off : Size} {al subAl : Align} (h : SizedPlaceAddrBounds T p sz al)
    (hle : off.bytes + subSz.bytes ≤ sz.bytes)
    (hal_sub : subAl.isAligned (p.ptr.thin_pointer.addr + off.bytes) = true) :
    SizedPlaceAddrBounds T (placeOffset p off) subSz subAl := by
  refine ⟨?_, ?_, ?_⟩
  · change 0 < p.ptr.thin_pointer.addr + off.bytes
    exact Int.add_pos_of_pos_of_nonneg h.1 (Int.natCast_nonneg _)
  · simpa [placeOffset, ThinPointer.widen] using hal_sub
  · change SpecInt.inBounds ((p.ptr.thin_pointer.addr + off.bytes) + subSz.bytes) .Unsigned (Target.ptrSize T) = true
    exact specInt_inBounds_unsigned_le_sg
      (Int.add_nonneg (Int.add_nonneg (Int.le_of_lt h.1) (Int.natCast_nonneg _)) (Int.natCast_nonneg _))
      (by rw [Int.add_assoc]; exact Int.add_le_add_left hle _) h.2.2

/-- Pure slice pointer and total-byte-size bounds matching `MemAndSliceOpsWPCore.SliceAddrBounds`. -/
def SlicePlaceAddrBounds (T : Type) [Target T] (p : MrPlace) (elemSz : Size) (len : Nat) : Prop :=
  0 < p.ptr.thin_pointer.addr ∧
  SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
  SpecInt.inBounds (elemSz.bytes * Int.ofNat len) .Signed (Target.ptrSize T) = true ∧
  SpecInt.inBounds (p.ptr.thin_pointer.addr + elemSz.bytes * Int.ofNat len) .Unsigned (Target.ptrSize T) = true

theorem SizedPlaceAddrBounds.to_slice_bounds {T : Type} [Target T] {p : MrPlace}
    {elemSz : Size} {elemAl : Align} {len : Nat} (h : SizedPlaceAddrBounds T p ⟨len * elemSz.raw⟩ elemAl)
    (hsigned : SpecInt.inBounds (elemSz.bytes * Int.ofNat len) .Signed (Target.ptrSize T) = true) :
    SlicePlaceAddrBounds T p elemSz len := by
  have hmul : elemSz.bytes * Int.ofNat len = (⟨len * elemSz.raw⟩ : Size).bytes := by
    simp only [Size.bytes, Int.ofNat_eq_natCast, ← Int.natCast_mul, Nat.mul_comm]
  refine ⟨h.1, h.addr_inBounds, hsigned, ?_⟩; rw [hmul]; exact h.2.2

/-- Persistent allocation-bounds witness for a slice place `p` with element size `elemSz`. -/
noncomputable def SlicePlaceInbounds (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] (p : MrPlace) (elemSz : Size) : IProp GF :=
  match p.ptr.metadata with
  | some (.ElementCount cnt) =>
    iprop(⌜0 ≤ cnt ∧ SlicePlaceAddrBounds T p elemSz cnt.toNat⌝ ∗
      live_place_inbounds T p ⟨cnt.toNat * elemSz.raw⟩)
  | _ => iprop(⌜False⌝)

instance instPersistentSlicePlaceInbounds (p : MrPlace) (elemSz : Size) :
    Persistent (PROP := IProp GF) (SlicePlaceInbounds T p elemSz) := by
  unfold SlicePlaceInbounds; cases p.ptr.metadata with | none => infer_instance | some md => cases md <;> infer_instance

instance instTimelessSlicePlaceInbounds (p : MrPlace) (elemSz : Size) :
    Timeless (PROP := IProp GF) (SlicePlaceInbounds T p elemSz) := by
  unfold SlicePlaceInbounds; cases p.ptr.metadata with | none => infer_instance | some md => cases md <;> infer_instance

omit [LLBCBaseGS GF] in
theorem SlicePlaceInbounds_of_len {p : MrPlace} {elemSz : Size} {len : Nat}
    (hmeta : p.ptr.metadata = some (.ElementCount (Int.ofNat len))) :
    SlicePlaceInbounds (GF := GF) T p elemSz =
      iprop(⌜0 ≤ Int.ofNat len ∧ SlicePlaceAddrBounds T p elemSz len⌝ ∗
        live_place_inbounds T p ⟨len * elemSz.raw⟩) := by
  simp [SlicePlaceInbounds, hmeta]

omit [LLBCBaseGS GF] in
theorem SlicePlaceInbounds_elim {p : MrPlace} {elemSz : Size} :
    SlicePlaceInbounds (GF := GF) T p elemSz ⊢@{IProp GF}
      ∃ len : Nat,
        ⌜p.ptr.metadata = some (.ElementCount (Int.ofNat len)) ∧ SlicePlaceAddrBounds T p elemSz len⌝ ∗
        live_place_inbounds T p ⟨len * elemSz.raw⟩ := by
  unfold SlicePlaceInbounds
  cases hm : p.ptr.metadata with
  | none => iintro %hf; exact False.elim hf
  | some md =>
    cases md with
    | ElementCount cnt =>
      iintro ⟨%⟨hnn, hb⟩, #Hinb⟩; iexists cnt.toNat
      isplitr
      · ipureintro
        have hcnt : Int.ofNat cnt.toNat = cnt := by
          rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg hnn]
        exact ⟨by rw [hcnt], hb⟩
      · iexact Hinb
    | VTablePointer _ => iintro %hf; exact False.elim hf

/-- Persistent allocation-bounds witness for `p` at a raw MiniRust type `ty`. -/
noncomputable def PlaceInboundsForTy (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] (ty : _root_.MiniRust.Ty) (p : MrPlace) : IProp GF :=
  match ty.layout? T with
  | some (.Sized sz al) => iprop(⌜SizedPlaceAddrBounds T p sz al⌝ ∗ live_place_inbounds T p sz)
  | some (.Slice elemSz elemAl) => iprop(⌜elemAl.isAligned p.ptr.thin_pointer.addr = true⌝ ∗ SlicePlaceInbounds T p elemSz)
  | some (.TraitObject _) | some (.Tuple _ _) | none => iprop(emp)

instance instPersistentPlaceInboundsForTy (ty : _root_.MiniRust.Ty) (p : MrPlace) :
    Persistent (PROP := IProp GF) (PlaceInboundsForTy T ty p) := by
  unfold PlaceInboundsForTy; cases ty.layout? T with | none => infer_instance | some lay => cases lay <;> infer_instance

instance instTimelessPlaceInboundsForTy (ty : _root_.MiniRust.Ty) (p : MrPlace) :
    Timeless (PROP := IProp GF) (PlaceInboundsForTy T ty p) := by
  unfold PlaceInboundsForTy; cases ty.layout? T with | none => infer_instance | some lay => cases lay <;> infer_instance

/-- Persistent allocation-bounds witness for `p` at `H`'s resolved MiniRust type. -/
noncomputable def PlaceInboundsFor (H : HiTyRel T GF Eff pc) (p : MrPlace) : IProp GF :=
  PlaceInboundsForTy T H.semInterp.resolvedTy.ty p

instance instPersistentPlaceInboundsFor (H : HiTyRel T GF Eff pc) (p : MrPlace) :
    Persistent (PROP := IProp GF) (PlaceInboundsFor H p) := by
  unfold PlaceInboundsFor; infer_instance

instance instTimelessPlaceInboundsFor (H : HiTyRel T GF Eff pc) (p : MrPlace) :
    Timeless (PROP := IProp GF) (PlaceInboundsFor H p) := by
  unfold PlaceInboundsFor; infer_instance

theorem PlaceInboundsFor_sized {H : HiTyRel T GF Eff pc} {p : MrPlace} {sz : Size} {al : Align}
    (hlay : H.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al)) :
    PlaceInboundsFor H p = iprop(⌜SizedPlaceAddrBounds T p sz al⌝ ∗ live_place_inbounds T p sz) := by
  simp [PlaceInboundsFor, PlaceInboundsForTy, hlay]

theorem PlaceInboundsFor_sized_live {H : HiTyRel T GF Eff pc} {p : MrPlace} {sz : Size} {al : Align}
    (hlay : H.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al)) :
    PlaceInboundsFor H p ⊢@{IProp GF} live_place_inbounds T p sz := by
  rw [PlaceInboundsFor_sized hlay]; iintro ⟨_, #H⟩; iexact H

theorem PlaceInboundsFor_sized_bounds {H : HiTyRel T GF Eff pc} {p : MrPlace} {sz : Size} {al : Align}
    (hlay : H.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al)) :
    PlaceInboundsFor H p ⊢@{IProp GF} ⌜SizedPlaceAddrBounds T p sz al⌝ := by
  rw [PlaceInboundsFor_sized hlay]; iintro ⟨%h, _⟩; ipureintro; exact h

theorem PlaceInboundsFor_slice {H : HiTyRel T GF Eff pc} {p : MrPlace} {elemSz : Size} {elemAl : Align}
    (hlay : H.semInterp.resolvedTy.ty.layout? T = some (.Slice elemSz elemAl)) :
    PlaceInboundsFor H p =
      iprop(⌜elemAl.isAligned p.ptr.thin_pointer.addr = true⌝ ∗ SlicePlaceInbounds T p elemSz) := by
  simp [PlaceInboundsFor, PlaceInboundsForTy, hlay]

/-- Caller-side binding for an `&'ρ mut innerTy` borrow argument or return place. -/
structure MutPlaceBind (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 2 where
  innerTy : SymTy
  H_in    : HiTyRel T GF Eff pc
  place   : MrPlace
  loan    : LLBC.Loan
  ty_mr   : _root_.MiniRust.Ty := H_in.semInterp.resolvedTy.ty

/-- Caller-side binding for an `&'ρ innerTy` shared borrow argument or return place. -/
structure ShrPlaceBind (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 2 where
  innerTy : SymTy
  H_in    : HiTyRel T GF Eff pc
  place   : MrPlace
  loan    : LLBC.Loan
  q       : Qp
  a_hi    : H_in.HiTy
  w       : H_in.ShrWit
  u       : LLBCVal

/-- Caller-side binding for a borrow-bearing or shared-unfolded reference `&'ρ innerTy`
    (with optional `boxHeap? = some (bid, sz, al)` when unfolding a shared `Box<T>`). -/
structure CompoundShrPlaceBind (T : Type) [Target T] : Type where
  innerTy  : SymTy
  place    : MrPlace
  loan     : LLBC.Loan
  q        : Qp
  mv_in    : MrValue
  ty_in    : _root_.MiniRust.Ty
  boxHeap? : Option (AllocId × Size × Align) := none

/-- Resource invariant for a `CompoundShrPlaceBind`: ordinary `&'ρ inner` holds
    `(loan ↦addr place) ∗ live_place_pts (.own q)`, while unfolded shared `Box` (`boxHeap? = some (bid, sz, al)`)
    holds `shrValPlace_box`'s fractional `alloc_info`, ZST `alloc_alive (.own q)`, and `live_place_pts (.own q)`. -/
noncomputable def compoundShrPlaceBindRes (pc : ProgCtx T) (b : CompoundShrPlaceBind T) : IProp GF :=
  match b.boxHeap? with
  | none => iprop((b.loan ↦addr b.place) ∗ live_place_pts T pc.env b.place (.own b.q) b.mv_in b.ty_in)
  | some (bid, sz, al) =>
    iprop(alloc_info (T := T) bid .Heap b.place.ptr.thin_pointer.addr sz al ∗
      (if sz.bytesNat = 0 then alloc_alive (T := T) bid .Heap sz (.own b.q) else emp) ∗
      live_place_pts T pc.env b.place (.own b.q) b.mv_in b.ty_in)

/-- Pop the next `MutPlaceBind` from region `ρ` in positional left-to-right order. -/
def popMutPlaceBind (mbs : RegionVar → List (MutPlaceBind T GF Eff pc)) (ρ : RegionVar) :
    Option (MutPlaceBind T GF Eff pc) × (RegionVar → List (MutPlaceBind T GF Eff pc)) :=
  match mbs ρ with
  | [] => (none, mbs)
  | b :: rest => (some b, fun r => if r == ρ then rest else mbs r)

/-- Pop the next `ShrPlaceBind` from region `ρ` in positional left-to-right order. -/
def popShrPlaceBind (sbs : RegionVar → List (ShrPlaceBind T GF Eff pc)) (ρ : RegionVar) :
    Option (ShrPlaceBind T GF Eff pc) × (RegionVar → List (ShrPlaceBind T GF Eff pc)) :=
  match sbs ρ with
  | [] => (none, sbs)
  | b :: rest => (some b, fun r => if r == ρ then rest else sbs r)

/-- Pure caller-side bind cursor separating direct `&'ρ mut` (`mutBinds`), nested `&'ρ mut`
    (`nestedMutBinds`), flat `&'ρ` (`shrBinds`), unfoldable compound `&'ρ` (`compoundShrBinds`),
    top-level projected ADT `&'ρ mut` (`projMutBinds`), and nested projected ADT `&'ρ mut`
    (`nestedProjMutBinds`). -/
structure CallBindCursor (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 2 where
  mutBinds           : RegionVar → List (MutPlaceBind T GF Eff pc) := fun _ => []
  nestedMutBinds     : RegionVar → List (MutPlaceBind T GF Eff pc) := fun _ => []
  shrBinds           : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => []
  compoundShrBinds   : RegionVar → List (CompoundShrPlaceBind T) := fun _ => []
  projMutBinds       : RegionVar → List (List (MutPlaceBind T GF Eff pc)) := fun _ => []
  nestedProjMutBinds : RegionVar → List (List (MutPlaceBind T GF Eff pc)) := fun _ => []

/-- Pop the next `MutPlaceBind` from `mutBinds ρ` (direct) or `nestedMutBinds ρ` (nested). -/
def popCallMutBind (underMut : Bool) (cur : CallBindCursor T GF Eff pc) (ρ : RegionVar) :
    Option (MutPlaceBind T GF Eff pc) × CallBindCursor T GF Eff pc :=
  if underMut then
    match cur.nestedMutBinds ρ with
    | [] => (none, cur)
    | b :: rest => (some b, { cur with nestedMutBinds := fun r => if r == ρ then rest else cur.nestedMutBinds r })
  else
    match cur.mutBinds ρ with
    | [] => (none, cur)
    | b :: rest => (some b, { cur with mutBinds := fun r => if r == ρ then rest else cur.mutBinds r })

/-- Pop the next flat `ShrPlaceBind` from region `ρ` in positional left-to-right order. -/
def popCallShrBind (cur : CallBindCursor T GF Eff pc) (ρ : RegionVar) :
    Option (ShrPlaceBind T GF Eff pc) × CallBindCursor T GF Eff pc :=
  match cur.shrBinds ρ with
  | [] => (none, cur)
  | b :: rest => (some b, { cur with shrBinds := fun r => if r == ρ then rest else cur.shrBinds r })

/-- Pop the next `CompoundShrPlaceBind` from region `ρ` in positional left-to-right order. -/
def popCallCompoundShrBind (cur : CallBindCursor T GF Eff pc) (ρ : RegionVar) :
    Option (CompoundShrPlaceBind T) × CallBindCursor T GF Eff pc :=
  match cur.compoundShrBinds ρ with
  | [] => (none, cur)
  | b :: rest => (some b, { cur with compoundShrBinds := fun r => if r == ρ then rest else cur.compoundShrBinds r })

/-- Pop one per-ADT `List (MutPlaceBind)` from `projMutBinds ρ` (`false`) or `nestedProjMutBinds ρ` (`true`). -/
def popCallProjMutBind (underMut : Bool) (cur : CallBindCursor T GF Eff pc) (ρ : RegionVar) :
    Option (List (MutPlaceBind T GF Eff pc)) × CallBindCursor T GF Eff pc :=
  if underMut then
    match cur.nestedProjMutBinds ρ with
    | [] => (none, cur)
    | bs :: rest => (some bs, { cur with nestedProjMutBinds := fun r => if r == ρ then rest else cur.nestedProjMutBinds r })
  else
    match cur.projMutBinds ρ with
    | [] => (none, cur)
    | bs :: rest => (some bs, { cur with projMutBinds := fun r => if r == ρ then rest else cur.projMutBinds r })

/-- Pop one per-ADT `List (MutPlaceBind)` per active region `ρ ∈ regs`. -/
def popCallProjMutBindsForRegs (underMut : Bool) :
    List RegionVar → CallBindCursor T GF Eff pc →
    Bool × (RegionVar → List (MutPlaceBind T GF Eff pc)) × CallBindCursor T GF Eff pc
  | [], cur => (true, fun _ => [], cur)
  | ρ :: rest, cur =>
    let (obs, cur₁) := popCallProjMutBind underMut cur ρ
    let (ok₂, mp₂, cur₂) := popCallProjMutBindsForRegs underMut rest cur₁
    match obs with
    | none => (false, mp₂, cur₂)
    | some bs => (ok₂, fun r => if r == ρ then bs else mp₂ r, cur₂)

/-- Callee/crate-fixed specification for custom opaque borrow-bearing ADTs (`SpinMutexGuard<'a, T>`,
    `Option<SpinMutexGuard<'a, T>>`), kept strictly outside caller-chosen `AeneasCallBinds` (`[P1-4]`). -/
structure OpaqueBorrowAdtSpec (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 2 where
  ownAdt? :
    ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd),
      LLBCThreadId → (id : TypeDeclId) → (rs : List RegionVar) → (ts : List SymTy) →
      (cs : List Int) → (trs : List SymTraitRef) →
      ctx.carrier (.adt id rs ts cs trs) → MrValue → _root_.MiniRust.Ty →
      CallBindCursor T GF Eff pc → Option (IProp GF × CallBindCursor T GF Eff pc) :=
    fun _ _ _ _ _ _ _ _ _ _ _ => none
  ownProjSlot? :
    ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd),
      LLBCThreadId → RegionVar → TypeDeclId → List RegionVar → List SymTy →
      List Int → List SymTraitRef → (τ_slot : SymTy) → ctx.carrier τ_slot →
      List (MutPlaceBind T GF Eff pc) → Option (IProp GF) :=
    fun _ _ _ _ _ _ _ _ _ _ _ => none
  popAdt? :
    ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy)
      (cs : List Int) (trs : List SymTraitRef),
      ctx.carrier (.adt id rs ts cs trs) → CallBindCursor T GF Eff pc →
      Option (CallBindCursor T GF Eff pc) :=
    fun _ _ _ _ _ _ _ _ => none
  ownShrAdt? :
    ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd),
      LLBCThreadId → RegionVar → (id : TypeDeclId) → (rs : List RegionVar) → (ts : List SymTy) →
      (cs : List Int) → (trs : List SymTraitRef) →
      ctx.carrier (.adt id rs ts cs trs) → CompoundShrPlaceBind T → CallBindCursor T GF Eff pc →
      Option (IProp GF × CallBindCursor T GF Eff pc) :=
    fun _ _ _ _ _ _ _ _ _ _ _ => none

def OpaqueBorrowAdtSpec.empty : OpaqueBorrowAdtSpec T GF Eff pc := {}

/-- Callee-chosen DAG internal wire slot predicates and nested-borrow conservation tickets
    existentially quantified in `Post` (`[P1-4]`, `[P1-4b]`), indexed by `(ρ, k)`. -/
structure DagWirePreds (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) : Type 2 where
  mainInWire      : RegionVar → Nat → (τ : SymTy) → ctx.carrier τ → IProp GF := fun _ _ _ _ => iprop(emp)
  mainOutWire     : RegionVar → Nat → (τ : SymTy) → ctx.carrier τ → IProp GF := fun _ _ _ _ => iprop(emp)
  pipeInWire      : RegionVar → Nat → (τ : SymTy) → ctx.carrier τ → IProp GF := fun _ _ _ _ => iprop(emp)
  pipeOutWire     : RegionVar → Nat → (τ : SymTy) → ctx.carrier τ → IProp GF := fun _ _ _ _ => iprop(emp)
  nestedInTicket  : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp)
  nestedOutTicket : RegionVar → Nat → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp)

/-- If `t.hasBorrows = false` and `t.eraseSlotTy = .slice elem`, then `t = .slice elem'`. -/
theorem symTy_eq_slice_of_eraseSlotTy_eq_hasBorrows_false {t elem : SymTy}
    (hb : t.hasBorrows = false) (her : t.eraseSlotTy = .slice elem) :
    ∃ elem', t = .slice elem' ∧ elem'.hasBorrows = false ∧ elem'.eraseSlotTy = elem := by
  cases t with
  | slice e =>
    simp only [SymTy.hasBorrows] at hb; simp only [SymTy.eraseSlotTy, SymTy.slice.injEq] at her
    exact ⟨e, rfl, hb, her⟩
  | ref _ _ _ => simp [SymTy.hasBorrows] at hb
  | _ => simp [SymTy.eraseSlotTy] at her

/-- If `t.hasBorrows = false` and `t.eraseSlotTy = .typeVar vid`, then `t = .typeVar vid`. -/
theorem symTy_eq_typeVar_of_eraseSlotTy_eq_hasBorrows_false {t : SymTy} {vid : TypeVarId}
    (hb : t.hasBorrows = false) (her : t.eraseSlotTy = .typeVar vid) :
    t = .typeVar vid := by
  cases t with
  | typeVar v => simp only [SymTy.eraseSlotTy, SymTy.typeVar.injEq] at her; subst her; rfl
  | ref _ _ _ => simp [SymTy.hasBorrows] at hb
  | _ => simp [SymTy.eraseSlotTy] at her

/-- Explicit caller-side call bindings parameterized outside `Pre`/`Post`. -/
structure AeneasCallBinds (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (info : InferredSigSlots) : Type 2 where
  a_args             : rightProdType (info.sig.inputs.map ctx.carrier)
  mutBinds           : RegionVar → List (MutPlaceBind T GF Eff pc) := fun _ => []
  nestedMutBinds     : RegionVar → List (MutPlaceBind T GF Eff pc) := fun _ => []
  shrBinds           : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => []
  compoundShrBinds   : RegionVar → List (CompoundShrPlaceBind T) := fun _ => []
  projMutBinds       : RegionVar → List (List (MutPlaceBind T GF Eff pc)) := fun _ => []
  nestedProjMutBinds : RegionVar → List (List (MutPlaceBind T GF Eff pc)) := fun _ => []
  Ψ :
    (if info.sig.hasNonStaticMutSignature then
      ctx.carrier info.sig.output ×
      BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
    else ctx.carrier info.sig.output) → IProp GF

def AeneasCallBinds.toCursor {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info) :
    CallBindCursor T GF Eff pc where
  mutBinds           := binds.mutBinds
  nestedMutBinds     := binds.nestedMutBinds
  shrBinds           := binds.shrBinds
  compoundShrBinds   := binds.compoundShrBinds
  projMutBinds       := binds.projMutBinds
  nestedProjMutBinds := binds.nestedProjMutBinds

/-- Owned single-value ownership matching `(a_l1 : ctx.carrier τ)` with `(mv, ty_mr)` for
    borrow-free types (`τ.hasBorrows = false`). -/
noncomputable def OwnBorrowFreeArg {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (τ : SymTy) (a_l1 : ctx.carrier τ) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) :
    IProp GF :=
  match hres : env.resolve? τ with
  | none => iprop(⌜False⌝)
  | some H =>
    iprop(∃ a_hi : H.HiTy,
      ⌜ty_mr = H.semInterp.resolvedTy.ty ∧ bridge.rel τ H hres a_l1 a_hi⌝ ∗
      H.hiOwnVal γt a_hi mv)

/-- Helper decomposing MiniRust tuple values into element values/types (`Tuple [(o_i, t_i)]`). -/
def mrTupleParts? (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) :
    Option (List (MrValue × _root_.MiniRust.Ty)) :=
  match mv, ty_mr with
  | .Tuple mvs, .Tuple fields _ none =>
    if mvs.length == fields.length then some (mvs.zip (fields.map (·.2))) else none
  | _, _ => none

/-- Helper decomposing MiniRust enum values `.Variant disc (.Tuple mvs)` against `Ty.Enum vmap ...`. -/
def mrEnumParts? (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) :
    Option (Int × List (MrValue × _root_.MiniRust.Ty)) :=
  match mv, ty_mr with
  | .Variant disc (.Tuple mvs), .Enum vmap _ _ _ _ =>
    match vmap.get disc with
    | some v => match mrTupleParts? (.Tuple mvs) v.ty with | some parts => some (disc, parts) | none => none
    | none => none
  | _, _ => none

mutual
  /-- Pure `(mv, ty_mr)`-independent bind cursor stepper matching `SymTy` structure against
      `CallBindCursor` (`underMut = false` at top level, `underShr = some ρ` inside unfolded `&'ρ`). -/
  def popCallValBinds (underMut : Bool) (τ : SymTy) (cur : CallBindCursor T GF Eff pc)
      (underShr : Option RegionVar := none) :
      Bool × CallBindCursor T GF Eff pc :=
    if !τ.hasBorrows && !(underShr.isSome && τ.hasBoxTop) then (true, cur)
    else
      match τ with
      | .pattern base _ => popCallValBinds underMut base cur underShr
      | .box inner =>
        match underShr with
        | some ρ_shr =>
          let (ob, cur₁) := popCallCompoundShrBind cur ρ_shr
          match ob with
          | none => (false, cur₁)
          | some _ => popCallValBinds underMut inner cur₁ (some ρ_shr)
        | none => popCallValBinds underMut inner cur none
      | .tuple elems => popCallValListBinds underMut elems cur underShr
      | .ref ρ inner .Mut =>
        if ρ == .erased then (false, cur)
        else
          let (ob, cur₁) := popCallMutBind underMut cur ρ
          match ob with
          | none => (false, cur₁)
          | some _ => if !inner.hasBorrows then (true, cur₁) else popCallValBinds true inner cur₁ none
      | .ref ρ inner .Shared =>
        if !inner.hasBorrows then
          let (ob, cur₁) := popCallShrBind cur ρ
          (ob.isSome, cur₁)
        else if ρ != .erased && inner.canUnfoldShared then
          let (ob, cur₁) := popCallCompoundShrBind cur ρ
          match ob with
          | none => (false, cur₁)
          | some _ => popCallValBinds underMut inner cur₁ (some ρ)
        else (false, cur)
      | .adt id rs ts cs trs =>
        let (ok, _, cur₁) :=
          popCallProjMutBindsForRegs underMut (SymTy.adt id rs ts cs trs).projMutActiveRegions cur
        (ok, cur₁)
      | _ => (false, cur)
  termination_by (sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals try exact Nat.lt_of_lt_of_le (SymTy.mem_tuple_sizeOf_lt _) (by omega)
    all_goals omega

  def popCallValListBinds (underMut : Bool) (τs : List SymTy) (cur : CallBindCursor T GF Eff pc)
      (underShr : Option RegionVar := none) :
      Bool × CallBindCursor T GF Eff pc :=
    match τs with
    | [] => (true, cur)
    | τ :: τs =>
      let (ok₁, cur₁) := popCallValBinds underMut τ cur underShr
      let (ok₂, cur₂) := popCallValListBinds underMut τs cur₁ underShr
      (ok₁ && ok₂, cur₂)
  termination_by (sizeOf τs, 1)
  decreasing_by all_goals simp_wf; omega
end

mutual
  /-- Value-aware bind cursor stepper supporting `OpaqueBorrowAdtSpec` (`popAdt?`, `ownShrAdt?`),
      unfolded shared `Box` under `underShr = some ρ`, and projected-ADT queues. -/
  def popCallValBindsVal {krate : Crate} {fd : FunDecl}
      (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
      (underMut : Bool) :
      (τ : SymTy) → ctx.carrier τ → CallBindCursor T GF Eff pc →
      (underShr : Option RegionVar := none) → Bool × CallBindCursor T GF Eff pc
    | τ, a_l1, cur, underShr =>
      if !τ.hasBorrows && !(underShr.isSome && τ.hasBoxTop) then (true, cur)
      else
        match τ with
        | .pattern base pat =>
          popCallValBindsVal ctx opaqueSpec γt underMut base (cast (ctx.carrier_pattern base pat) a_l1) cur underShr
        | .box inner =>
          match underShr with
          | some ρ_shr =>
            let (ob, cur₁) := popCallCompoundShrBind cur ρ_shr
            match ob with
            | none => (false, cur₁)
            | some _ =>
              popCallValBindsVal ctx opaqueSpec γt underMut inner (cast (ctx.carrier_box inner) a_l1) cur₁ (some ρ_shr)
          | none =>
            popCallValBindsVal ctx opaqueSpec γt underMut inner (cast (ctx.carrier_box inner) a_l1) cur none
        | .tuple elems =>
          let a_list := unpackRightProd ctx elems (cast (ctx.carrier_tuple elems) a_l1)
          popCallValListBindsVal ctx opaqueSpec γt underMut elems a_list cur underShr
        | .ref ρ inner .Mut =>
          if ρ == .erased then (false, cur)
          else
            let (ob, cur₁) := popCallMutBind underMut cur ρ
            match ob with
            | none => (false, cur₁)
            | some _ =>
              if !inner.hasBorrows then (true, cur₁)
              else popCallValBindsVal ctx opaqueSpec γt true inner (cast (ctx.carrier_ref ρ inner .Mut) a_l1) cur₁ none
        | .ref ρ inner .Shared =>
          if !inner.hasBorrows then
            let (ob, cur₁) := popCallShrBind cur ρ
            (ob.isSome, cur₁)
          else if ρ != .erased && inner.canUnfoldShared then
            let (ob, cur₁) := popCallCompoundShrBind cur ρ
            match ob with
            | none => (false, cur₁)
            | some _ =>
              popCallValBindsVal ctx opaqueSpec γt underMut inner (cast (ctx.carrier_ref ρ inner .Shared) a_l1) cur₁ (some ρ)
          else if ρ != .erased then
            match inner with
            | .adt id rs ts cs trs =>
              let (ob, cur₁) := popCallCompoundShrBind cur ρ
              match ob with
              | none => (false, cur₁)
              | some b =>
                match opaqueSpec.ownShrAdt? ctx γt ρ id rs ts cs trs
                    (cast (ctx.carrier_ref ρ (.adt id rs ts cs trs) .Shared) a_l1) b cur₁ with
                | some (_, cur₂) => (true, cur₂)
                | none => (false, cur₁)
            | _ => (false, cur)
          else (false, cur)
        | .adt id rs ts cs trs =>
          if underMut then
            let (ok, _, cur₁) :=
              popCallProjMutBindsForRegs true (SymTy.adt id rs ts cs trs).projMutActiveRegions cur
            (ok, cur₁)
          else
            match opaqueSpec.popAdt? ctx id rs ts cs trs a_l1 cur with
            | some cur₁ => (true, cur₁)
            | none =>
              let (ok, _, cur₁) :=
                popCallProjMutBindsForRegs false (SymTy.adt id rs ts cs trs).projMutActiveRegions cur
              (ok, cur₁)
        | _ => (false, cur)
  termination_by τ _ _ _ => (sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals try exact Nat.lt_of_lt_of_le (SymTy.mem_tuple_sizeOf_lt _) (by omega)
    all_goals omega

  def popCallValListBindsVal {krate : Crate} {fd : FunDecl}
      (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
      (underMut : Bool) :
      (τs : List SymTy) → List (Σ τ : SymTy, ctx.carrier τ) →
      CallBindCursor T GF Eff pc → (underShr : Option RegionVar := none) → Bool × CallBindCursor T GF Eff pc
    | [], [], cur, _ => (true, cur)
    | τ :: τs, ⟨τ', a⟩ :: as', cur, underShr =>
      if h : τ' = τ then
        let (ok₁, cur₁) := popCallValBindsVal ctx opaqueSpec γt underMut τ (cast (congrArg ctx.carrier h) a) cur underShr
        let (ok₂, cur₂) := popCallValListBindsVal ctx opaqueSpec γt underMut τs as' cur₁ underShr
        (ok₁ && ok₂, cur₂)
      else (false, cur)
    | _, _, cur, _ => (false, cur)
  termination_by τs _ _ _ => (sizeOf τs, 1)
  decreasing_by all_goals simp_wf; omega
end

theorem popCallValBindsVal_borrowFree {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (underMut : Bool) (τ : SymTy) (a_l1 : ctx.carrier τ) (cur : CallBindCursor T GF Eff pc)
    (hnb : τ.hasBorrows = false) :
    popCallValBindsVal ctx opaqueSpec γt underMut τ a_l1 cur = (true, cur) := by
  rw [popCallValBindsVal.eq_def]; simp [hnb]

theorem popCallValBindsVal_ref_mut_borrowFree {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (underMut : Bool) (ρ : RegionVar) (inner : SymTy) (a_l1 : ctx.carrier (.ref ρ inner .Mut))
    (cur : CallBindCursor T GF Eff pc) (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false) :
    popCallValBindsVal ctx opaqueSpec γt underMut (.ref ρ inner .Mut) a_l1 cur =
      let (ob, cur₁) := popCallMutBind underMut cur ρ
      match ob with | none => (false, cur₁) | some _ => (true, cur₁) := by
  have hb : (SymTy.ref ρ inner .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [popCallValBindsVal.eq_def]
  simp [hb, beq_false_of_ne hne, hnb]

theorem popCallValBindsVal_ref_shr_borrowFree {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (underMut : Bool) (ρ : RegionVar) (inner : SymTy) (a_l1 : ctx.carrier (.ref ρ inner .Shared))
    (cur : CallBindCursor T GF Eff pc) (hnb : inner.hasBorrows = false) :
    popCallValBindsVal ctx opaqueSpec γt underMut (.ref ρ inner .Shared) a_l1 cur =
      let (ob, cur₁) := popCallShrBind cur ρ
      (ob.isSome, cur₁) := by
  have hb : (SymTy.ref ρ inner .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [popCallValBindsVal.eq_def]
  simp [hb, hnb]

@[simp] theorem popCallValListBindsVal_nil {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (underMut : Bool) (cur : CallBindCursor T GF Eff pc) :
    popCallValListBindsVal ctx opaqueSpec γt underMut [] [] cur = (true, cur) := by
  rw [popCallValListBindsVal.eq_def]

theorem popCallValListBindsVal_cons {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (underMut : Bool) (τ : SymTy) (τs : List SymTy) (a : ctx.carrier τ)
    (as' : List (Σ τ : SymTy, ctx.carrier τ)) (cur : CallBindCursor T GF Eff pc) :
    popCallValListBindsVal ctx opaqueSpec γt underMut (τ :: τs) (⟨τ, a⟩ :: as') cur =
      let (ok₁, cur₁) := popCallValBindsVal ctx opaqueSpec γt underMut τ a cur
      let (ok₂, cur₂) := popCallValListBindsVal ctx opaqueSpec γt underMut τs as' cur₁
      (ok₁ && ok₂, cur₂) := by
  rw [popCallValListBindsVal.eq_def]; simp

mutual
  /-- Step per-region `MutPlaceBind` queues in left-to-right DFS order through a borrow-bearing ADT. -/
  def popProjAdtMutBinds {krate : Crate} {fd : FunDecl} (krateEnv : Crate) (ctx : PolyTyCtx Eff krate fd) :
      Nat → (τ : SymTy) → ctx.carrier τ →
      (RegionVar → List (MutPlaceBind T GF Eff pc)) → Bool × (RegionVar → List (MutPlaceBind T GF Eff pc))
    | 0, _, _, mbs => (false, mbs)
    | fuel' + 1, τ, a_l1, mbs =>
      if !τ.hasBorrows then (true, mbs)
      else
        match τ with
        | .pattern base pat =>
          popProjAdtMutBinds krateEnv ctx (fuel' + 1) base (cast (ctx.carrier_pattern base pat) a_l1) mbs
        | .box inner =>
          popProjAdtMutBinds krateEnv ctx (fuel' + 1) inner (cast (ctx.carrier_box inner) a_l1) mbs
        | .tuple elems =>
          popProjAdtMutBindsList krateEnv ctx (fuel' + 1) elems
            (unpackRightProd ctx elems (cast (ctx.carrier_tuple elems) a_l1)) mbs
        | .ref ρ inner .Mut =>
          if ρ == .erased then (false, mbs)
          else
            let (ob, mbs₁) := popMutPlaceBind mbs ρ
            match ob with
            | none => (false, mbs₁)
            | some _ =>
              if !inner.hasBorrows then (true, mbs₁)
              else popProjAdtMutBinds krateEnv ctx (fuel' + 1) inner (cast (ctx.carrier_ref ρ inner .Mut) a_l1) mbs₁
        | .ref _ _ .Shared => (true, mbs)
        | .adt id rs ts cs trs =>
          match structFieldSymTys? krateEnv id rs ts cs trs with
          | some fieldTys =>
            match ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_l1 with
            | some tup => popProjAdtMutBindsList krateEnv ctx fuel' fieldTys (unpackRightProd ctx fieldTys tup) mbs
            | none => (false, mbs)
          | none =>
            match ctx.adtCodec.unpackVariant? id rs ts cs trs a_l1 with
            | some (vid, disc, ⟨fts, tup⟩) =>
              match enumAdtVariantFields? krateEnv [] id rs ts cs trs vid (some disc) ctx.aliasFuel with
              | some (_, vFieldTys) =>
                if hft : fts = vFieldTys then
                  popProjAdtMutBindsList krateEnv ctx fuel' vFieldTys
                    (unpackRightProd ctx vFieldTys (cast (congrArg (fun l => rightProdType (l.map ctx.carrier)) hft) tup)) mbs
                else (false, mbs)
              | none => (false, mbs)
            | none => (false, mbs)
        | _ => (false, mbs)
  termination_by fuel τ _ _ => (fuel, sizeOf τ, 0)
  decreasing_by
    all_goals
      simp_wf
      try (apply Prod.Lex.left; omega)
      try (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  def popProjAdtMutBindsList {krate : Crate} {fd : FunDecl} (krateEnv : Crate) (ctx : PolyTyCtx Eff krate fd) :
      Nat → List SymTy → List (Σ τ : SymTy, ctx.carrier τ) →
      (RegionVar → List (MutPlaceBind T GF Eff pc)) → Bool × (RegionVar → List (MutPlaceBind T GF Eff pc))
    | _, [], [], mbs => (true, mbs)
    | fuel, τ :: τs, ⟨τ', a⟩ :: as', mbs =>
      if h : τ' = τ then
        let (ok₁, mbs₁) := popProjAdtMutBinds krateEnv ctx fuel τ (cast (congrArg ctx.carrier h) a) mbs
        let (ok₂, mbs₂) := popProjAdtMutBindsList krateEnv ctx fuel τs as' mbs₁
        (ok₁ && ok₂, mbs₂)
      else (false, mbs)
    | _, _, _, mbs => (false, mbs)
  termination_by fuel τs _ _ => (fuel, sizeOf τs, 1)
  decreasing_by all_goals simp_wf; apply Prod.Lex.right; omega
end

mutual
  /-- Extract the left-to-right DFS list of `&'ρ mut inner` Layer-1 slot values inside `(τ, a_l1)`. -/
  def extractProjAdtMutSlotsAt {krate : Crate} {fd : FunDecl}
      (krateEnv : Crate) (ctx : PolyTyCtx Eff krate fd) (ρ : RegionVar) :
      Nat → (τ : SymTy) → ctx.carrier τ → Option (List (Σ t : SymTy, ctx.carrier t))
    | 0, _, _ => none
    | fuel' + 1, τ, a_l1 =>
      if !τ.hasBorrows then some []
      else
        match τ with
        | .pattern base pat =>
          extractProjAdtMutSlotsAt krateEnv ctx ρ (fuel' + 1) base (cast (ctx.carrier_pattern base pat) a_l1)
        | .box inner =>
          extractProjAdtMutSlotsAt krateEnv ctx ρ (fuel' + 1) inner (cast (ctx.carrier_box inner) a_l1)
        | .tuple elems =>
          extractProjAdtMutSlotsAtList krateEnv ctx ρ (fuel' + 1) elems
            (unpackRightProd ctx elems (cast (ctx.carrier_tuple elems) a_l1))
        | .ref ρ' inner .Mut =>
          if ρ' == .erased then none
          else if ρ' == ρ then
            let head : Σ t : SymTy, ctx.carrier t := ⟨inner, cast (ctx.carrier_ref ρ' inner .Mut) a_l1⟩
            if !inner.hasBorrows then some [head]
            else (extractProjAdtMutSlotsAt krateEnv ctx ρ (fuel' + 1) inner head.2).map (head :: ·)
          else
            if !inner.hasBorrows then some []
            else extractProjAdtMutSlotsAt krateEnv ctx ρ (fuel' + 1) inner (cast (ctx.carrier_ref ρ' inner .Mut) a_l1)
        | .ref _ _ .Shared => some []
        | .adt id rs ts cs trs =>
          match structFieldSymTys? krateEnv id rs ts cs trs with
          | some fieldTys =>
            match ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_l1 with
            | some tup => extractProjAdtMutSlotsAtList krateEnv ctx ρ fuel' fieldTys (unpackRightProd ctx fieldTys tup)
            | none => none
          | none =>
            match ctx.adtCodec.unpackVariant? id rs ts cs trs a_l1 with
            | some (vid, disc, ⟨fts, tup⟩) =>
              match enumAdtVariantFields? krateEnv [] id rs ts cs trs vid (some disc) ctx.aliasFuel with
              | some (_, vFieldTys) =>
                if hft : fts = vFieldTys then
                  extractProjAdtMutSlotsAtList krateEnv ctx ρ fuel' vFieldTys
                    (unpackRightProd ctx vFieldTys (cast (congrArg (fun l => rightProdType (l.map ctx.carrier)) hft) tup))
                else none
              | none => none
            | none => none
        | _ => none
  termination_by fuel τ _ => (fuel, sizeOf τ, 0)
  decreasing_by
    all_goals
      simp_wf
      try (apply Prod.Lex.left; omega)
      try (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  def extractProjAdtMutSlotsAtList {krate : Crate} {fd : FunDecl}
      (krateEnv : Crate) (ctx : PolyTyCtx Eff krate fd) (ρ : RegionVar) :
      Nat → List SymTy → List (Σ τ : SymTy, ctx.carrier τ) → Option (List (Σ t : SymTy, ctx.carrier t))
    | _, [], [] => some []
    | fuel, τ :: τs, ⟨τ', a⟩ :: as' =>
      if h : τ' = τ then
        match extractProjAdtMutSlotsAt krateEnv ctx ρ fuel τ (cast (congrArg ctx.carrier h) a),
              extractProjAdtMutSlotsAtList krateEnv ctx ρ fuel τs as' with
        | some l₁, some l₂ => some (l₁ ++ l₂)
        | _, _ => none
      else none
    | _, _, _ => none
  termination_by fuel τs _ => (fuel, sizeOf τs, 1)
  decreasing_by all_goals simp_wf; apply Prod.Lex.right; omega
end

mutual
  /-- Walk `SymTy` arguments with `(a_l1, cur)` in exact lockstep with `popCallValBindsVal` &
      `SymTy.nestedMutOrigInnerTysAt ρ`, recording `(b_outer.loan, inner_orig)` for each outer
      `&'ρ' mut inner` enclosing inner region `ρ` (`[P1-4]`, `[P2-1]`). -/
  def collectOuterMutLoansForInner {krate : Crate} {fd : FunDecl}
      (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
      (γt : LLBCThreadId) (ρ : RegionVar) (underMut : Bool) :
      (τ : SymTy) → ctx.carrier τ → CallBindCursor T GF Eff pc →
      (underShr : Option RegionVar := none) →
      List (LLBC.Loan × SymTy) × CallBindCursor T GF Eff pc
    | τ, a_l1, cur, underShr =>
      let curNext := (popCallValBindsVal ctx opaqueSpec γt underMut τ a_l1 cur underShr).2
      if underShr.isSome || !τ.hasBorrows then ([], curNext)
      else
        match τ with
        | .pattern base pat =>
          collectOuterMutLoansForInner ctx opaqueSpec γt ρ underMut base
            (cast (ctx.carrier_pattern base pat) a_l1) cur none
        | .box inner =>
          collectOuterMutLoansForInner ctx opaqueSpec γt ρ underMut inner
            (cast (ctx.carrier_box inner) a_l1) cur none
        | .tuple elems =>
          collectOuterMutLoansForInnerList ctx opaqueSpec γt ρ underMut elems
            (unpackRightProd ctx elems (cast (ctx.carrier_tuple elems) a_l1)) cur none
        | .ref ρ' inner .Mut =>
          if ρ' == .erased then ([], curNext)
          else
            let (ob, _) := popCallMutBind underMut cur ρ'
            if ρ != .erased && ρ' != ρ && inner.hasBorrows && inner.nestedMutShapeOk &&
                inner.containsRegion ρ then
              match ob, inner.giveBackOrigProjTy? [ρ] with
              | some b_outer, some innerOrig => ([(b_outer.loan, innerOrig)], curNext)
              | _, _ => ([], curNext)
            else ([], curNext)
        | _ => ([], curNext)
  termination_by τ _ _ _ => (sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals try exact Nat.lt_of_lt_of_le (SymTy.mem_tuple_sizeOf_lt _) (by omega)
    all_goals omega

  def collectOuterMutLoansForInnerList {krate : Crate} {fd : FunDecl}
      (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
      (γt : LLBCThreadId) (ρ : RegionVar) (underMut : Bool) :
      (τs : List SymTy) → List (Σ τ : SymTy, ctx.carrier τ) → CallBindCursor T GF Eff pc →
      (underShr : Option RegionVar := none) →
      List (LLBC.Loan × SymTy) × CallBindCursor T GF Eff pc
    | [], _, cur, _ => ([], cur)
    | τ :: τs, ⟨τ', a⟩ :: as', cur, underShr =>
      if h : τ' = τ then
        let a_c := cast (congrArg ctx.carrier h) a
        let (xs₁, cur₁) := collectOuterMutLoansForInner ctx opaqueSpec γt ρ underMut τ a_c cur underShr
        let (xs₂, cur₂) := collectOuterMutLoansForInnerList ctx opaqueSpec γt ρ underMut τs as' cur₁ underShr
        (xs₁ ++ xs₂, cur₂)
      else ([], cur)
    | _, _, cur, _ => ([], cur)
  termination_by τs _ _ _ => (sizeOf τs, 1)
  decreasing_by all_goals simp_wf; omega
end

mutual
  /-- Inner field-ownership checker for transparent borrow-bearing ADTs. -/
  noncomputable def ownProjAdtValCore {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (γt : LLBCThreadId) :
      Nat → (τ : SymTy) → ctx.carrier τ → MrValue → _root_.MiniRust.Ty →
      (RegionVar → List (MutPlaceBind T GF Eff pc)) → (underShr : Option RegionVar := none) → IProp GF
    | 0, _, _, _, _, _, _ => iprop(⌜False⌝)
    | adtFuel' + 1, τ, a_l1, mv, ty_mr, mbs, underShr =>
      if !τ.hasBorrows && !(underShr.isSome && τ.hasBoxTop) then
        OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr
      else
        match τ with
        | .pattern base pat =>
          ownProjAdtValCore env ctx bridge γt (adtFuel' + 1) base
            (cast (ctx.carrier_pattern base pat) a_l1) mv ty_mr mbs underShr
        | .box inner =>
          match underShr with
          | some ρ_shr =>
            iprop(∃ (p_heap : MrPlace) (bid : AllocId) (sz_in : Size) (al_in : Align) (q : Qp)
                (mv_in : MrValue) (ty_in : _root_.MiniRust.Ty),
              ⌜mv = .Ptr p_heap.ptr ∧ p_heap.ptr.thin_pointer.provenance = some (bid, ()) ∧
                p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧
                0 < p_heap.ptr.thin_pointer.addr ∧ al_in.isAligned p_heap.ptr.thin_pointer.addr = true ∧
                SpecInt.inBounds (p_heap.ptr.thin_pointer.addr + sz_in.bytes) .Unsigned (Target.ptrSize T) = true ∧
                ty_in.layout? T = some (.Sized sz_in al_in)⌝ ∗
              alloc_info (T := T) bid .Heap p_heap.ptr.thin_pointer.addr sz_in al_in ∗
              (if sz_in.bytesNat = 0 then alloc_alive (T := T) bid .Heap sz_in (.own q) else emp) ∗
              live_place_pts T pc.env p_heap (.own q) mv_in ty_in ∗
              PlaceInboundsForTy T ty_in p_heap ∗
              ownProjAdtValCore env ctx bridge γt (adtFuel' + 1) inner
                (cast (ctx.carrier_box inner) a_l1) mv_in ty_in mbs (some ρ_shr))
          | none =>
            iprop(∃ (p_heap : MrPlace) (bid : AllocId) (sz_in : Size) (al_in : Align)
                (mv_in : MrValue) (ty_in : _root_.MiniRust.Ty),
              ⌜mv = .Ptr p_heap.ptr ∧ p_heap.ptr.thin_pointer.provenance = some (bid, ()) ∧
                p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧ 0 < p_heap.ptr.thin_pointer.addr ∧
                al_in.isAligned p_heap.ptr.thin_pointer.addr = true ∧
                SpecInt.inBounds (p_heap.ptr.thin_pointer.addr + sz_in.bytes) .Unsigned (Target.ptrSize T) = true ∧
                ty_in.layout? T = some (.Sized sz_in al_in)⌝ ∗
              stackSlotTok T bid .Heap p_heap.ptr.thin_pointer.addr sz_in al_in ∗
              live_place_pts T pc.env p_heap (.own 1) mv_in ty_in ∗
              ownProjAdtValCore env ctx bridge γt (adtFuel' + 1) inner
                (cast (ctx.carrier_box inner) a_l1) mv_in ty_in mbs none)
        | .tuple elems =>
          match mrTupleParts? mv ty_mr with
          | some mrParts =>
            if _ : elems.length = mrParts.length then
              ownProjAdtValListCore env ctx bridge γt (adtFuel' + 1) elems
                (unpackRightProd ctx elems (cast (ctx.carrier_tuple elems) a_l1)) mrParts mbs underShr
            else iprop(⌜False⌝)
          | none => iprop(⌜False⌝)
        | .ref ρ inner .Mut =>
          if ρ == .erased then iprop(⌜False⌝)
          else
            let (ob, mbs₁) := popMutPlaceBind mbs ρ
            match ob with
            | none => iprop(⌜False⌝)
            | some b =>
              if !inner.hasBorrows then
                match hres : env.resolve? inner with
                | none => iprop(⌜False⌝)
                | some H_in =>
                  iprop(∃ (v_in : LLBCVal) (a_hi : H_in.HiTy),
                    ⌜mv = .Ptr b.place.ptr ∧
                      ty_mr = .Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee) ∧
                      b.place.aligned = true ∧ b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
                      b.innerTy.hasBorrows = false ∧ b.H_in = H_in ∧
                      bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Mut) a_l1) a_hi⌝ ∗
                    (b.loan ↦addr b.place) ∗ H_in.ownHiPlace γt b.place a_hi v_in ∗ PlaceInboundsFor H_in b.place)
              else
                iprop(∃ (pt : PointeeInfo) (mv_in : MrValue),
                  ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Mutable pt) ∧
                    b.ty_mr.layout? T = some pt.layout ∧ b.place.aligned = true ∧
                    b.innerTy = inner ∧ b.innerTy.hasBorrows = true ∧
                    env.resolve? b.innerTy = none ∧
                    b.H_in.semInterp.resolvedTy.ty.layout? T = some pt.layout⌝ ∗
                  (b.loan ↦addr b.place) ∗ live_place_pts T pc.env b.place (.own 1) mv_in b.ty_mr ∗
                  PlaceInboundsForTy T b.ty_mr b.place ∗
                  ownProjAdtValCore env ctx bridge γt (adtFuel' + 1) inner
                    (cast (ctx.carrier_ref ρ inner .Mut) a_l1) mv_in b.ty_mr mbs₁ none)
        | .ref ρ inner .Shared =>
          if !inner.hasBorrows then
            match hres : env.resolve? inner with
            | none => iprop(⌜False⌝)
            | some H_in =>
              iprop(∃ (place : MrPlace) (loan : LLBC.Loan) (q : Qp) (a_hi : H_in.HiTy)
                  (w : H_in.ShrWit) (u : LLBCVal),
                ⌜mv = .Ptr place.ptr ∧
                  ty_mr = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) ∧
                  place.aligned = true ∧
                  bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Shared) a_l1) a_hi⌝ ∗
                (loan ↦addr place) ∗ H_in.shrHiPlace γt q place a_hi w u ∗ PlaceInboundsFor H_in place)
          else if inner.canUnfoldShared then
            iprop(∃ (place : MrPlace) (loan : LLBC.Loan) (q : Qp)
                (mv_in : MrValue) (ty_in : _root_.MiniRust.Ty) (pt : PointeeInfo),
              ⌜mv = .Ptr place.ptr ∧ ty_mr = .Ptr (.Ref .Immutable pt) ∧
                ty_in.layout? T = some pt.layout ∧ place.aligned = true⌝ ∗
              (loan ↦addr place) ∗ live_place_pts T pc.env place (.own q) mv_in ty_in ∗
              PlaceInboundsForTy T ty_in place ∗
              ownProjAdtValCore env ctx bridge γt (adtFuel' + 1) inner
                (cast (ctx.carrier_ref ρ inner .Shared) a_l1) mv_in ty_in mbs (some ρ))
          else iprop(⌜False⌝)
        | .adt id rs ts cs trs =>
          match structFieldSymTys? env.krate id rs ts cs trs with
          | some fieldTys =>
            match ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_l1, mrTupleParts? mv ty_mr with
            | some tup, some mrParts =>
              if _ : fieldTys.length = mrParts.length then
                ownProjAdtValListCore env ctx bridge γt adtFuel' fieldTys
                  (unpackRightProd ctx fieldTys tup) mrParts mbs underShr
              else iprop(⌜False⌝)
            | _, _ => iprop(⌜False⌝)
          | none =>
            match ctx.adtCodec.unpackVariant? id rs ts cs trs a_l1, mrEnumParts? mv ty_mr with
            | some (vid, disc, ⟨fts, tup⟩), some (disc', mrParts) =>
              if disc == disc' then
                match enumAdtVariantFields? env.krate [] id rs ts cs trs vid (some disc) ctx.aliasFuel with
                | some (_, vFieldTys) =>
                  if hft : fts = vFieldTys then
                    if _ : vFieldTys.length = mrParts.length then
                      ownProjAdtValListCore env ctx bridge γt adtFuel' vFieldTys
                        (unpackRightProd ctx vFieldTys
                          (cast (congrArg (fun l => rightProdType (l.map ctx.carrier)) hft) tup))
                        mrParts mbs underShr
                    else iprop(⌜False⌝)
                  else iprop(⌜False⌝)
                | none => iprop(⌜False⌝)
              else iprop(⌜False⌝)
            | _, _ => iprop(⌜False⌝)
        | _ => iprop(⌜False⌝)
  termination_by adtFuel τ _ _ _ _ _ => (adtFuel, sizeOf τ, 0)
  decreasing_by
    all_goals
      simp_wf
      try (apply Prod.Lex.left; omega)
      try (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  noncomputable def ownProjAdtValListCore {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (γt : LLBCThreadId) :
      Nat → (τs : List SymTy) → List (Σ τ : SymTy, ctx.carrier τ) →
      List (MrValue × _root_.MiniRust.Ty) → (RegionVar → List (MutPlaceBind T GF Eff pc)) →
      (underShr : Option RegionVar := none) → IProp GF
    | _, [], [], [], _, _ => iprop(emp)
    | adtFuel, τ :: τs, ⟨τ', a⟩ :: as', (mv, ty_mr) :: mrs, mbs, underShr =>
      if h : τ' = τ then
        let a_c := cast (congrArg ctx.carrier h) a
        let P_hd := ownProjAdtValCore env ctx bridge γt adtFuel τ a_c mv ty_mr mbs underShr
        let mbs₁ := (popProjAdtMutBinds env.krate ctx adtFuel τ a_c mbs).2
        let P_tl := ownProjAdtValListCore env ctx bridge γt adtFuel τs as' mrs mbs₁ underShr
        iprop(P_hd ∗ P_tl)
      else iprop(⌜False⌝)
    | _, _, _, _, _, _ => iprop(⌜False⌝)
  termination_by adtFuel τs _ _ _ _ => (adtFuel, sizeOf τs, 1)
  decreasing_by all_goals simp_wf; apply Prod.Lex.right; omega
end

mutual
  /-- Recursive caller/callee ownership judgment matching `(τ, a_l1)` against MiniRust `(mv, ty_mr)`,
      using fractional `shrValPlace_box` (`compoundShrPlaceBindRes`) for `.box` under `underShr = some ρ`. -/
  noncomputable def ownCallValCore {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) :
      Nat → Bool → Bool → (τ : SymTy) → ctx.carrier τ → MrValue → _root_.MiniRust.Ty →
      CallBindCursor T GF Eff pc → (underShr : Option RegionVar := none) → IProp GF
    | 0, _, _, _, _, _, _, _, _ => iprop(⌜False⌝)
    | adtFuel' + 1, underMut, inProjAdt, τ, a_l1, mv, ty_mr, cur, underShr =>
      if !τ.hasBorrows && !(underShr.isSome && τ.hasBoxTop) then
        OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr
      else
        match τ with
        | .pattern base pat =>
          ownCallValCore env ctx bridge opaqueSpec γt (adtFuel' + 1) underMut inProjAdt
            base (cast (ctx.carrier_pattern base pat) a_l1) mv ty_mr cur underShr
        | .box inner =>
          match underShr with
          | some ρ_shr =>
            if inProjAdt then iprop(⌜False⌝)
            else
              let (ob, cur₁) := popCallCompoundShrBind cur ρ_shr
              match ob with
              | none => iprop(⌜False⌝)
              | some b =>
                iprop(∃ (bid : AllocId) (sz_in : Size) (al_in : Align),
                  ⌜mv = .Ptr b.place.ptr ∧ b.boxHeap? = some (bid, sz_in, al_in) ∧
                    b.place.ptr.thin_pointer.provenance = some (bid, ()) ∧
                    b.place.ptr.metadata = none ∧ b.place.aligned = true ∧
                    0 < b.place.ptr.thin_pointer.addr ∧
                    al_in.isAligned b.place.ptr.thin_pointer.addr = true ∧
                    SpecInt.inBounds (b.place.ptr.thin_pointer.addr + sz_in.bytes) .Unsigned (Target.ptrSize T) = true ∧
                    b.ty_in.layout? T = some (.Sized sz_in al_in) ∧
                    b.innerTy.eraseSlotTy = inner.eraseSlotTy⌝ ∗
                  compoundShrPlaceBindRes pc b ∗
                  PlaceInboundsForTy T b.ty_in b.place ∗
                  ownCallValCore env ctx bridge opaqueSpec γt (adtFuel' + 1) underMut false inner
                    (cast (ctx.carrier_box inner) a_l1) b.mv_in b.ty_in cur₁ (some ρ_shr))
          | none =>
            iprop(∃ (p_heap : MrPlace) (bid : AllocId) (sz_in : Size) (al_in : Align)
                (mv_in : MrValue) (ty_in : _root_.MiniRust.Ty),
              ⌜mv = .Ptr p_heap.ptr ∧ p_heap.ptr.thin_pointer.provenance = some (bid, ()) ∧
                p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧ 0 < p_heap.ptr.thin_pointer.addr ∧
                al_in.isAligned p_heap.ptr.thin_pointer.addr = true ∧
                SpecInt.inBounds (p_heap.ptr.thin_pointer.addr + sz_in.bytes) .Unsigned (Target.ptrSize T) = true ∧
                ty_in.layout? T = some (.Sized sz_in al_in)⌝ ∗
              stackSlotTok T bid .Heap p_heap.ptr.thin_pointer.addr sz_in al_in ∗
              live_place_pts T pc.env p_heap (.own 1) mv_in ty_in ∗
              ownCallValCore env ctx bridge opaqueSpec γt (adtFuel' + 1) underMut inProjAdt
                inner (cast (ctx.carrier_box inner) a_l1) mv_in ty_in cur none)
        | .tuple elems =>
          match mrTupleParts? mv ty_mr with
          | some mrParts =>
            if _ : elems.length = mrParts.length then
              ownCallValListCore env ctx bridge opaqueSpec γt (adtFuel' + 1) underMut inProjAdt
                elems (unpackRightProd ctx elems (cast (ctx.carrier_tuple elems) a_l1)) mrParts cur underShr
            else iprop(⌜False⌝)
          | none => iprop(⌜False⌝)
        | .ref ρ inner .Mut =>
          if ρ == .erased then iprop(⌜False⌝)
          else if inProjAdt then
            ownProjAdtValCore env ctx bridge γt (adtFuel' + 1) (.ref ρ inner .Mut) a_l1 mv ty_mr cur.mutBinds none
          else
            let (ob, cur₁) := popCallMutBind underMut cur ρ
            match ob with
            | none => iprop(⌜False⌝)
            | some b =>
              if !inner.hasBorrows then
                match hres : env.resolve? inner with
                | none => iprop(⌜False⌝)
                | some H_in =>
                  iprop(∃ (v_in : LLBCVal) (a_hi : H_in.HiTy),
                    ⌜mv = .Ptr b.place.ptr ∧
                      ty_mr = .Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee) ∧
                      b.place.aligned = true ∧ b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
                      b.innerTy.hasBorrows = false ∧ b.H_in = H_in ∧
                      bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Mut) a_l1) a_hi⌝ ∗
                    (b.loan ↦addr b.place) ∗ H_in.ownHiPlace γt b.place a_hi v_in ∗ PlaceInboundsFor H_in b.place)
              else
                iprop(∃ (pt : PointeeInfo) (mv_in : MrValue),
                  ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Mutable pt) ∧
                    b.ty_mr.layout? T = some pt.layout ∧ b.place.aligned = true ∧
                    b.innerTy = inner ∧ b.innerTy.hasBorrows = true ∧
                    env.resolve? b.innerTy = none ∧
                    b.H_in.semInterp.resolvedTy.ty.layout? T = some pt.layout⌝ ∗
                  (b.loan ↦addr b.place) ∗ live_place_pts T pc.env b.place (.own 1) mv_in b.ty_mr ∗
                  PlaceInboundsForTy T b.ty_mr b.place ∗
                  ownCallValCore env ctx bridge opaqueSpec γt (adtFuel' + 1) true false inner
                    (cast (ctx.carrier_ref ρ inner .Mut) a_l1) mv_in b.ty_mr cur₁ none)
        | .ref ρ inner .Shared =>
          if inProjAdt then
            ownProjAdtValCore env ctx bridge γt (adtFuel' + 1) (.ref ρ inner .Shared) a_l1 mv ty_mr cur.mutBinds none
          else if !inner.hasBorrows then
            let (ob, _) := popCallShrBind cur ρ
            match ob with
            | none => iprop(⌜False⌝)
            | some b =>
              match hres : env.resolve? inner with
              | none => iprop(⌜False⌝)
              | some H_in =>
                iprop(∃ hH : b.H_in = H_in,
                  ⌜mv = .Ptr b.place.ptr ∧
                    ty_mr = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) ∧
                    b.place.aligned = true ∧ b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
                    b.innerTy.hasBorrows = false ∧
                    bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Shared) a_l1) (hH ▸ b.a_hi)⌝ ∗
                  (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗ PlaceInboundsFor b.H_in b.place)
          else if ρ != .erased && inner.canUnfoldShared then
            let (ob, cur₁) := popCallCompoundShrBind cur ρ
            match ob with
            | none => iprop(⌜False⌝)
            | some b =>
              iprop(∃ pt : PointeeInfo,
                ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Immutable pt) ∧
                  b.ty_in.layout? T = some pt.layout ∧ b.place.aligned = true ∧
                  b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧ b.innerTy.hasBorrows = true⌝ ∗
                (b.loan ↦addr b.place) ∗ live_place_pts T pc.env b.place (.own b.q) b.mv_in b.ty_in ∗
                PlaceInboundsForTy T b.ty_in b.place ∗
                ownCallValCore env ctx bridge opaqueSpec γt (adtFuel' + 1) underMut false inner
                  (cast (ctx.carrier_ref ρ inner .Shared) a_l1) b.mv_in b.ty_in cur₁ (some ρ))
          else if ρ != .erased then
            match inner with
            | .adt id rs ts cs trs =>
              let (ob, cur₁) := popCallCompoundShrBind cur ρ
              match ob with
              | none => iprop(⌜False⌝)
              | some b =>
                match opaqueSpec.ownShrAdt? ctx γt ρ id rs ts cs trs
                    (cast (ctx.carrier_ref ρ (.adt id rs ts cs trs) .Shared) a_l1) b cur₁ with
                | some (P_op, _) =>
                  iprop(∃ pt : PointeeInfo,
                    ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Immutable pt) ∧
                      b.ty_in.layout? T = some pt.layout ∧ b.place.aligned = true ∧
                      b.innerTy.eraseSlotTy = (SymTy.adt id rs ts cs trs).eraseSlotTy ∧
                      b.innerTy.hasBorrows = true⌝ ∗
                    (b.loan ↦addr b.place) ∗ live_place_pts T pc.env b.place (.own b.q) b.mv_in b.ty_in ∗
                    PlaceInboundsForTy T b.ty_in b.place ∗ P_op)
                | none => iprop(⌜False⌝)
            | _ => iprop(⌜False⌝)
          else iprop(⌜False⌝)
        | .adt id rs ts cs trs =>
          match opaqueSpec.ownAdt? ctx γt id rs ts cs trs a_l1 mv ty_mr cur with
          | some (P_op, _) => P_op
          | none =>
            let (ok_pop, adtMbs, _) :=
              popCallProjMutBindsForRegs underMut (SymTy.adt id rs ts cs trs).projMutActiveRegions cur
            let (ok_use, remMbs) :=
              popProjAdtMutBinds env.krate ctx (adtFuel' + 1) (.adt id rs ts cs trs) a_l1 adtMbs
            iprop(⌜ok_pop = true ∧ ok_use = true ∧ ∀ ρ, remMbs ρ = []⌝ ∗
              ownProjAdtValCore env ctx bridge γt (adtFuel' + 1) (.adt id rs ts cs trs) a_l1 mv ty_mr adtMbs underShr)
        | _ => iprop(⌜False⌝)
  termination_by adtFuel _ _ τ _ _ _ _ _ => (adtFuel, sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals try exact Prod.Lex.right _ (Nat.lt_of_lt_of_le (SymTy.mem_tuple_sizeOf_lt _) (by omega))
    all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

  noncomputable def ownCallValListCore {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) :
      Nat → Bool → Bool → (τs : List SymTy) → List (Σ τ : SymTy, ctx.carrier τ) →
      List (MrValue × _root_.MiniRust.Ty) → CallBindCursor T GF Eff pc →
      (underShr : Option RegionVar := none) → IProp GF
    | _, _, _, [], [], [], _, _ => iprop(emp)
    | adtFuel, underMut, inProjAdt, τ :: τs, ⟨τ', a⟩ :: as', (mv, ty_mr) :: mrs, cur, underShr =>
      if h : τ' = τ then
        let a_c := cast (congrArg ctx.carrier h) a
        let P_hd := ownCallValCore env ctx bridge opaqueSpec γt adtFuel underMut inProjAdt
          τ a_c mv ty_mr cur underShr
        let cur₁ := if inProjAdt then cur else (popCallValBindsVal ctx opaqueSpec γt underMut τ a_c cur underShr).2
        let P_tl := ownCallValListCore env ctx bridge opaqueSpec γt adtFuel underMut inProjAdt
          τs as' mrs cur₁ underShr
        iprop(P_hd ∗ P_tl)
      else iprop(⌜False⌝)
    | _, _, _, _, _, _, _, _ => iprop(⌜False⌝)
  termination_by adtFuel _ _ elems _ _ _ _ => (adtFuel, sizeOf elems, 1)
  decreasing_by all_goals simp_wf; apply Prod.Lex.right; omega
end

mutual
  /-- Count borrow-free mutable-leaf slots per region along `(τ, a_l1)` so `ownNestedMutTargetValCore`
      assigns per-region sub-indices `j : Nat` matching `OwnPipeInNestedSlots` (`[P1-2]`, `[P2-1]`). -/
  def countNestedMutLeaves {krate : Crate} {fd : FunDecl} (krateEnv : Crate) (ctx : PolyTyCtx Eff krate fd) :
      Nat → (τ : SymTy) → ctx.carrier τ → (RegionVar → Nat) → (RegionVar → Nat)
    | 0, _, _, nextIdx => nextIdx
    | fuel' + 1, τ, a_l1, nextIdx =>
      if !τ.hasBorrows then nextIdx
      else
        match τ with
        | .pattern base pat =>
          countNestedMutLeaves krateEnv ctx (fuel' + 1) base (cast (ctx.carrier_pattern base pat) a_l1) nextIdx
        | .box inner =>
          countNestedMutLeaves krateEnv ctx (fuel' + 1) inner (cast (ctx.carrier_box inner) a_l1) nextIdx
        | .tuple elems =>
          countNestedMutLeavesList krateEnv ctx (fuel' + 1) elems
            (unpackRightProd ctx elems (cast (ctx.carrier_tuple elems) a_l1)) nextIdx
        | .ref ρ_in innerU .Mut =>
          let next₁ := fun r => if r == ρ_in then nextIdx r + 1 else nextIdx r
          if !innerU.hasBorrows then next₁
          else countNestedMutLeaves krateEnv ctx (fuel' + 1) innerU (cast (ctx.carrier_ref ρ_in innerU .Mut) a_l1) next₁
        | .adt id rs ts cs trs =>
          match structFieldSymTys? krateEnv id rs ts cs trs with
          | some fieldTys =>
            match ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_l1 with
            | some tup => countNestedMutLeavesList krateEnv ctx fuel' fieldTys (unpackRightProd ctx fieldTys tup) nextIdx
            | none => nextIdx
          | none =>
            match ctx.adtCodec.unpackVariant? id rs ts cs trs a_l1 with
            | some (vid, disc, ⟨fts, tup⟩) =>
              match enumAdtVariantFields? krateEnv [] id rs ts cs trs vid (some disc) ctx.aliasFuel with
              | some (_, vFieldTys) =>
                if hft : fts = vFieldTys then
                  countNestedMutLeavesList krateEnv ctx fuel' vFieldTys
                    (unpackRightProd ctx vFieldTys (cast (congrArg (fun l => rightProdType (l.map ctx.carrier)) hft) tup)) nextIdx
                else nextIdx
              | none => nextIdx
            | none => nextIdx
        | _ => nextIdx
  termination_by fuel τ _ _ => (fuel, sizeOf τ, 0)
  decreasing_by
    all_goals
      simp_wf
      try (apply Prod.Lex.left; omega)
      try (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  def countNestedMutLeavesList {krate : Crate} {fd : FunDecl} (krateEnv : Crate) (ctx : PolyTyCtx Eff krate fd) :
      Nat → (τs : List SymTy) → List (Σ τ : SymTy, ctx.carrier τ) →
      (RegionVar → Nat) → (RegionVar → Nat)
    | _, [], [], nextIdx => nextIdx
    | fuel, τ :: τs, ⟨τ', a⟩ :: as', nextIdx =>
      if h : τ' = τ then
        let next₁ := countNestedMutLeaves krateEnv ctx fuel τ (cast (congrArg ctx.carrier h) a) nextIdx
        countNestedMutLeavesList krateEnv ctx fuel τs as' next₁
      else nextIdx
    | _, _, _, nextIdx => nextIdx
  termination_by fuel τs _ _ => (fuel, sizeOf τs, 1)
  decreasing_by all_goals simp_wf; apply Prod.Lex.right; omega
end

mutual
  /-- Structural inner-value ownership for borrow-bearing `&'0 mut τ` pointees (`env.resolve? τ = none`):
      walks borrow-free leaves, `.pattern`, `.box`, `.tuple`, transparent/opaque `.adt`s,
      nested `.ref _ _ .Shared` (`shrPool`), and nested `.ref ρ_in innerU .Mut` (`mutNestedTicket`)
      with exact per-region leaf indices (`[P1-2]`, `[P2-1]`). -/
  noncomputable def ownNestedMutTargetValCore {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
      (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
      (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
      (γt : LLBCThreadId) (ℓ_outer : LLBC.Loan) :
      Nat → (τ : SymTy) → ctx.carrier τ → MrValue → _root_.MiniRust.Ty →
      (RegionVar → Nat) → IProp GF
    | 0, _, _, _, _, _ => iprop(⌜False⌝)
    | fuel' + 1, τ, a_l1, mv, ty_mr, nextIdx =>
      if !τ.hasBorrows then OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr
      else
        match τ with
        | .pattern base pat =>
          ownNestedMutTargetValCore env ctx bridge opaqueSpec shrPool mutNestedTicket γt ℓ_outer
            (fuel' + 1) base (cast (ctx.carrier_pattern base pat) a_l1) mv ty_mr nextIdx
        | .box inner =>
          iprop(∃ (p_heap : MrPlace) (bid : AllocId) (sz_in : Size) (al_in : Align)
              (mv_in : MrValue) (ty_in : _root_.MiniRust.Ty),
            ⌜mv = .Ptr p_heap.ptr ∧ p_heap.ptr.thin_pointer.provenance = some (bid, ()) ∧
              p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧ 0 < p_heap.ptr.thin_pointer.addr ∧
              al_in.isAligned p_heap.ptr.thin_pointer.addr = true ∧
              SpecInt.inBounds (p_heap.ptr.thin_pointer.addr + sz_in.bytes) .Unsigned (Target.ptrSize T) = true ∧
              ty_in.layout? T = some (.Sized sz_in al_in)⌝ ∗
            stackSlotTok T bid .Heap p_heap.ptr.thin_pointer.addr sz_in al_in ∗
            live_place_pts T pc.env p_heap (.own 1) mv_in ty_in ∗
            ownNestedMutTargetValCore env ctx bridge opaqueSpec shrPool mutNestedTicket γt ℓ_outer
              (fuel' + 1) inner (cast (ctx.carrier_box inner) a_l1) mv_in ty_in nextIdx)
        | .tuple elems =>
          match mrTupleParts? mv ty_mr with
          | some mrParts =>
            if _ : elems.length = mrParts.length then
              ownNestedMutTargetValCoreList env ctx bridge opaqueSpec shrPool mutNestedTicket γt ℓ_outer
                (fuel' + 1) elems (unpackRightProd ctx elems (cast (ctx.carrier_tuple elems) a_l1)) mrParts nextIdx
            else iprop(⌜False⌝)
          | none => iprop(⌜False⌝)
        | .ref ρ_sh innerSh .Shared =>
          if !innerSh.hasBorrows then
            match hres_U : env.resolve? innerSh with
            | some H_U =>
              let a_u : ctx.carrier innerSh := cast (ctx.carrier_ref ρ_sh innerSh .Shared) a_l1
              iprop((∃ (b_shr : ShrPlaceBind T GF Eff pc) (hH : b_shr.H_in = H_U),
                  ⌜b_shr ∈ shrPool ρ_sh ∧ mv = .Ptr b_shr.place.ptr ∧
                    ty_mr = .Ptr (.Ref .Immutable H_U.semInterp.resolvedTy.pointee) ∧
                    bridge.rel innerSh H_U hres_U a_u (hH ▸ b_shr.a_hi)⌝) ∨
                (∃ (p_shr : MrPlace) (ℓ_shr : LLBC.Loan) (q_shr : Qp)
                    (a_hi : H_U.HiTy) (w_shr : H_U.ShrWit) (u_shr : LLBCVal),
                  ⌜mv = .Ptr p_shr.ptr ∧
                    ty_mr = .Ptr (.Ref .Immutable H_U.semInterp.resolvedTy.pointee) ∧
                    p_shr.aligned = true ∧ bridge.rel innerSh H_U hres_U a_u a_hi⌝ ∗
                  (ℓ_shr ↦addr p_shr) ∗ H_U.shrHiPlace γt q_shr p_shr a_hi w_shr u_shr ∗
                  PlaceInboundsFor H_U p_shr))
            | none => iprop(⌜False⌝)
          else iprop(⌜False⌝)
        | .ref ρ_in innerU .Mut =>
          if ρ_in == .erased then iprop(⌜False⌝)
          else if !innerU.hasBorrows then
            match hres_U : env.resolve? innerU with
            | some H_U =>
              let a_u : ctx.carrier innerU := cast (ctx.carrier_ref ρ_in innerU .Mut) a_l1
              iprop(∃ (p_inner : MrPlace) (v_inner : LLBCVal) (a_hi : H_U.HiTy),
                ⌜mv = .Ptr p_inner.ptr ∧
                  ty_mr = .Ptr (.Ref .Mutable H_U.semInterp.resolvedTy.pointee) ∧
                  p_inner.aligned = true ∧ bridge.rel innerU H_U hres_U a_u a_hi⌝ ∗
                H_U.ownHiPlace γt p_inner a_hi v_inner ∗
                PlaceInboundsFor H_U p_inner ∗
                mutNestedTicket ρ_in ℓ_outer (nextIdx ρ_in) p_inner)
            | none => iprop(⌜False⌝)
          else
            iprop(∃ (p_inner : MrPlace) (H_pt : HiTyRel T GF Eff pc) (ty_pt : _root_.MiniRust.Ty)
                (pt : PointeeInfo) (mv_pt : MrValue),
              ⌜mv = .Ptr p_inner.ptr ∧ ty_mr = .Ptr (.Ref .Mutable pt) ∧
                ty_pt.layout? T = some pt.layout ∧ p_inner.aligned = true ∧
                H_pt.semInterp.resolvedTy.ty.layout? T = some pt.layout⌝ ∗
              live_place_pts T pc.env p_inner (.own 1) mv_pt ty_pt ∗
              PlaceInboundsFor H_pt p_inner ∗
              mutNestedTicket ρ_in ℓ_outer (nextIdx ρ_in) p_inner ∗
              ownNestedMutTargetValCore env ctx bridge opaqueSpec shrPool mutNestedTicket γt ℓ_outer
                (fuel' + 1) innerU (cast (ctx.carrier_ref ρ_in innerU .Mut) a_l1) mv_pt ty_pt
                (fun r => if r == ρ_in then nextIdx r + 1 else nextIdx r))
        | .adt id rs ts cs trs =>
          match opaqueSpec.ownAdt? ctx γt id rs ts cs trs a_l1 mv ty_mr {} with
          | some (P_op, _) => P_op
          | none =>
            match structFieldSymTys? env.krate id rs ts cs trs with
            | some fieldTys =>
              match ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_l1, mrTupleParts? mv ty_mr with
              | some tup, some mrParts =>
                if _ : fieldTys.length = mrParts.length then
                  ownNestedMutTargetValCoreList env ctx bridge opaqueSpec shrPool mutNestedTicket γt ℓ_outer
                    fuel' fieldTys (unpackRightProd ctx fieldTys tup) mrParts nextIdx
                else iprop(⌜False⌝)
              | _, _ => iprop(⌜False⌝)
            | none =>
              match ctx.adtCodec.unpackVariant? id rs ts cs trs a_l1, mrEnumParts? mv ty_mr with
              | some (vid, disc, ⟨fts, tup⟩), some (disc', mrParts) =>
                if disc == disc' then
                  match enumAdtVariantFields? env.krate [] id rs ts cs trs vid (some disc) ctx.aliasFuel with
                  | some (_, vFieldTys) =>
                    if hft : fts = vFieldTys then
                      if _ : vFieldTys.length = mrParts.length then
                        ownNestedMutTargetValCoreList env ctx bridge opaqueSpec shrPool mutNestedTicket γt ℓ_outer
                          fuel' vFieldTys
                          (unpackRightProd ctx vFieldTys
                            (cast (congrArg (fun l => rightProdType (l.map ctx.carrier)) hft) tup))
                          mrParts nextIdx
                      else iprop(⌜False⌝)
                    else iprop(⌜False⌝)
                  | none => iprop(⌜False⌝)
                else iprop(⌜False⌝)
              | _, _ => iprop(⌜False⌝)
        | _ => iprop(⌜False⌝)
  termination_by fuel τ _ _ _ _ => (fuel, sizeOf τ, 0)
  decreasing_by
    all_goals
      simp_wf
      try (apply Prod.Lex.left; omega)
      try (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  noncomputable def ownNestedMutTargetValCoreList {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
      (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
      (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
      (γt : LLBCThreadId) (ℓ_outer : LLBC.Loan) :
      Nat → (τs : List SymTy) → List (Σ τ : SymTy, ctx.carrier τ) →
      List (MrValue × _root_.MiniRust.Ty) → (RegionVar → Nat) → IProp GF
    | _, [], [], [], _ => iprop(emp)
    | fuel, τ :: τs, ⟨τ', a⟩ :: as', (mv, ty_mr) :: mrs, nextIdx =>
      if h : τ' = τ then
        let a_c := cast (congrArg ctx.carrier h) a
        let P_hd := ownNestedMutTargetValCore env ctx bridge opaqueSpec shrPool mutNestedTicket γt ℓ_outer
          fuel τ a_c mv ty_mr nextIdx
        let next₁ := countNestedMutLeaves env.krate ctx fuel τ a_c nextIdx
        let P_tl := ownNestedMutTargetValCoreList env ctx bridge opaqueSpec shrPool mutNestedTicket γt ℓ_outer
          fuel τs as' mrs next₁
        iprop(P_hd ∗ P_tl)
      else iprop(⌜False⌝)
    | _, _, _, _, _ => iprop(⌜False⌝)
  termination_by fuel τs _ _ _ => (fuel, sizeOf τs, 1)
  decreasing_by all_goals simp_wf; apply Prod.Lex.right; omega
end

/-- Ownership of a single `&'ρ mut innerTy` slot place `b` carrying Layer-1 `a_slot : ctx.carrier slotTy`.
    Handles resolved borrow-free pointees (`some H_in`) and arbitrary nested borrow-bearing pointees
    (`.ref` shared/mut, `.box`, `.tuple`, transparent/opaque `.adt`) via `ownNestedMutTargetValCore`. -/
noncomputable def OwnMutBindPlace {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b : MutPlaceBind T GF Eff pc) (slotTy : SymTy)
    (a_slot : ctx.carrier slotTy)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) : IProp GF :=
  match hres : env.resolve? b.innerTy with
  | some H_in =>
    if he : slotTy.eraseSlotTy = b.innerTy.eraseSlotTy then
      let a_in : ctx.carrier b.innerTy := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
      iprop(∃ (v_in : LLBCVal) (a_hi : H_in.HiTy),
        ⌜b.place.aligned = true ∧ bridge.rel b.innerTy H_in hres a_in a_hi⌝ ∗
        (b.loan ↦addr b.place) ∗ H_in.ownHiPlace γt b.place a_hi v_in ∗ PlaceInboundsFor H_in b.place)
    else iprop(⌜False⌝)
  | none =>
    if he : slotTy.eraseSlotTy = b.innerTy.eraseSlotTy then
      let a_in : ctx.carrier b.innerTy := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
      iprop(∃ mv_in : MrValue,
        ⌜b.place.aligned = true⌝ ∗ (b.loan ↦addr b.place) ∗
        live_place_pts T pc.env b.place (.own 1) mv_in b.ty_mr ∗ PlaceInboundsForTy T b.ty_mr b.place ∗
        ownNestedMutTargetValCore env ctx bridge opaqueSpec shrPool mutNestedTicket γt b.loan
          32 b.innerTy a_in mv_in b.ty_mr (fun _ => 0))
    else iprop(⌜False⌝)

/-- Exact fixed-length list matching between `MutPlaceBind`s and Layer-1 `(τ, a)` slots. -/
noncomputable def OwnMutBindSlotsExact {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) :
    List (MutPlaceBind T GF Eff pc) → List (Σ τ : SymTy, ctx.carrier τ) →
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => []) →
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp)) →
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) → IProp GF
  | [], [], _, _, _ => iprop(emp)
  | b :: bs, ⟨τ, a⟩ :: rest, shrPool, mutNestedTicket, opaqueSpec =>
    iprop(OwnMutBindPlace env ctx bridge γt b τ a shrPool mutNestedTicket opaqueSpec ∗
      OwnMutBindSlotsExact env ctx bridge γt bs rest shrPool mutNestedTicket opaqueSpec)
  | _, _, _, _, _ => iprop(⌜False⌝)

/-- List-wise matching between caller `MutPlaceBind`s and Layer-1 `(τ, a)` slots, passing any
    trailing residual/wire slots to `tailPred`. -/
noncomputable def OwnMutBindSlotsList {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (tailPred : (τ : SymTy) → ctx.carrier τ → IProp GF) :
    List (MutPlaceBind T GF Eff pc) → List (Σ τ : SymTy, ctx.carrier τ) →
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => []) →
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp)) →
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) → IProp GF
  | [], [], _, _, _ => iprop(emp)
  | [], ⟨τ, a⟩ :: rest, shrPool, mutNestedTicket, opaqueSpec =>
    iprop(tailPred τ a ∗ OwnMutBindSlotsList env ctx bridge γt tailPred [] rest shrPool mutNestedTicket opaqueSpec)
  | b :: bs, ⟨τ, a⟩ :: rest, shrPool, mutNestedTicket, opaqueSpec =>
    iprop(OwnMutBindPlace env ctx bridge γt b τ a shrPool mutNestedTicket opaqueSpec ∗
      OwnMutBindSlotsList env ctx bridge γt tailPred bs rest shrPool mutNestedTicket opaqueSpec)
  | _ :: _, [], _, _, _ => iprop(⌜False⌝)

/-- Caller-side argument ownership predicate matching `args` against `info.sig.inputs`, `binds.a_args`,
    and all 6 bind queues, enforcing exact drainage (`cur_rem` empty at every region). -/
noncomputable def OwnCallArgs {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (γt : LLBCThreadId) (args : SpecList (MrValue × _root_.MiniRust.Ty)) : IProp GF :=
  let a_list := unpackRightProd ctx info.sig.inputs binds.a_args
  let cur₀ := binds.toCursor
  let (ok, cur_rem) := popCallValListBindsVal ctx opaqueSpec γt false info.sig.inputs a_list cur₀
  let P := ownCallValListCore env ctx bridge opaqueSpec γt 32 false false info.sig.inputs a_list args cur₀
  iprop(⌜ok = true ∧ ∀ ρ, cur_rem.mutBinds ρ = [] ∧ cur_rem.nestedMutBinds ρ = [] ∧
      cur_rem.shrBinds ρ = [] ∧ cur_rem.compoundShrBinds ρ = [] ∧
      cur_rem.projMutBinds ρ = [] ∧ cur_rem.nestedProjMutBinds ρ = []⌝ ∗ P)

/-- Callee return value ownership predicate matching `rv` against `info.sig.output`, `a_ret`, and `retCur`. -/
noncomputable def OwnCallRet {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (retCur : CallBindCursor T GF Eff pc)
    (γt : LLBCThreadId) (a_ret : ctx.carrier info.sig.output) (rv : MrValue) : IProp GF :=
  let (ok, cur_rem) := popCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret retCur
  iprop(∃ ty_ret : _root_.MiniRust.Ty,
    ⌜ok = true ∧ ∀ ρ, cur_rem.mutBinds ρ = [] ∧ cur_rem.nestedMutBinds ρ = [] ∧
      cur_rem.shrBinds ρ = [] ∧ cur_rem.compoundShrBinds ρ = [] ∧
      cur_rem.projMutBinds ρ = [] ∧ cur_rem.nestedProjMutBinds ρ = []⌝ ∗
    ownCallValCore env ctx bridge opaqueSpec γt 32 false false info.sig.output a_ret rv ty_ret retCur)

/-- Match projected ADT give-back slots (`projMutSlotTysAt ρ`) against un-erased ADT types (`projMutOrigAdtTysAt ρ`)
    and per-ADT `MutPlaceBind` lists (`projBinds`), forwarding `shrPool`/`mutNestedTicket`/`opaqueSpec`. -/
noncomputable def OwnProjAdtSlotsExact {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ : RegionVar) :
    List SymTy → List (List (MutPlaceBind T GF Eff pc)) →
    List (Σ τ : SymTy, ctx.carrier τ) →
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => []) →
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp)) →
    IProp GF
  | [], [], [], _, _ => iprop(emp)
  | τ_orig :: origRest, bs :: bsRest, ⟨τ_slot, a_slot⟩ :: slotRest, shrPool, mutNestedTicket =>
    let P_hd : IProp GF :=
      match τ_orig with
      | .adt id rs ts cs trs =>
        match opaqueSpec.ownProjSlot? ctx γt ρ id rs ts cs trs τ_slot a_slot bs with
        | some P_op => P_op
        | none =>
          if he : τ_slot.eraseSlotTy = τ_orig.eraseSlotTy then
            let a_orig : ctx.carrier τ_orig := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
            match extractProjAdtMutSlotsAt env.krate ctx ρ 32 τ_orig a_orig with
            | some extracted =>
              OwnMutBindSlotsExact env ctx bridge γt bs extracted shrPool mutNestedTicket opaqueSpec
            | none => iprop(⌜False⌝)
          else iprop(⌜False⌝)
      | _ => iprop(⌜False⌝)
    iprop(P_hd ∗ OwnProjAdtSlotsExact env ctx bridge opaqueSpec γt ρ origRest bsRest slotRest shrPool mutNestedTicket)
  | _, _, _, _, _ => iprop(⌜False⌝)

/-- Match nested-inner slots (`nestedMutInnerSlotsAt ρ`) against un-erased `nestedMutOrigInnerTysAt ρ`,
    `nestedMutBinds ρ`, and `nestedProjMutBinds ρ` (`[P1-2]`, `[P1-4]`, `[P2-2]`),
    definitionally `emp` on `[], [], [], []`. -/
noncomputable def OwnNestedMutSlotsExact {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ : RegionVar) :
    List SymTy → List (MutPlaceBind T GF Eff pc) →
    List (List (MutPlaceBind T GF Eff pc)) → List (Σ τ : SymTy, ctx.carrier τ) →
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => []) →
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp)) →
    IProp GF
  | [], [], [], [], _, _ => iprop(emp)
  | inner_orig :: origRest, nestBinds, nestProjBinds, ⟨τ_slot, a_slot⟩ :: slotRest, shrPool, mutNestedTicket =>
    match inner_orig with
    | .ref _ inner_leaf .Mut =>
      if !inner_leaf.hasBorrows then
        match nestBinds with
        | [] => iprop(⌜False⌝)
        | b :: nestRest =>
          iprop(OwnMutBindPlace env ctx bridge γt b τ_slot a_slot shrPool mutNestedTicket opaqueSpec ∗
            OwnNestedMutSlotsExact env ctx bridge opaqueSpec γt ρ origRest nestRest nestProjBinds slotRest
              shrPool mutNestedTicket)
      else
        if he : τ_slot.eraseSlotTy = inner_orig.eraseSlotTy then
          let a_orig : ctx.carrier inner_orig := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
          match extractProjAdtMutSlotsAt env.krate ctx ρ 32 inner_orig a_orig with
          | some extracted =>
            if extracted.length ≤ nestBinds.length then
              iprop(OwnMutBindSlotsExact env ctx bridge γt (nestBinds.take extracted.length) extracted
                  shrPool mutNestedTicket opaqueSpec ∗
                OwnNestedMutSlotsExact env ctx bridge opaqueSpec γt ρ
                  origRest (nestBinds.drop extracted.length) nestProjBinds slotRest shrPool mutNestedTicket)
            else iprop(⌜False⌝)
          | none => iprop(⌜False⌝)
        else iprop(⌜False⌝)
    | .adt id rs ts cs trs =>
      match nestProjBinds with
      | [] => iprop(⌜False⌝)
      | bs :: nestProjRest =>
        let P_hd : IProp GF :=
          match opaqueSpec.ownProjSlot? ctx γt ρ id rs ts cs trs τ_slot a_slot bs with
          | some P_op => P_op
          | none =>
            if he : τ_slot.eraseSlotTy = inner_orig.eraseSlotTy then
              let a_orig : ctx.carrier inner_orig := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
              match extractProjAdtMutSlotsAt env.krate ctx ρ 32 inner_orig a_orig with
              | some extracted =>
                OwnMutBindSlotsExact env ctx bridge γt bs extracted shrPool mutNestedTicket opaqueSpec
              | none => iprop(⌜False⌝)
            else iprop(⌜False⌝)
        iprop(P_hd ∗ OwnNestedMutSlotsExact env ctx bridge opaqueSpec γt ρ origRest nestBinds nestProjRest slotRest
          shrPool mutNestedTicket)
    | _ =>
      if he : τ_slot.eraseSlotTy = inner_orig.eraseSlotTy then
        let a_orig : ctx.carrier inner_orig := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
        match extractProjAdtMutSlotsAt env.krate ctx ρ 32 inner_orig a_orig with
        | some extracted =>
          if extracted.length ≤ nestBinds.length then
            iprop(OwnMutBindSlotsExact env ctx bridge γt (nestBinds.take extracted.length) extracted
                shrPool mutNestedTicket opaqueSpec ∗
              OwnNestedMutSlotsExact env ctx bridge opaqueSpec γt ρ
                origRest (nestBinds.drop extracted.length) nestProjBinds slotRest shrPool mutNestedTicket)
          else iprop(⌜False⌝)
        | none => iprop(⌜False⌝)
      else iprop(⌜False⌝)
  | _, _, _, _, _, _ => iprop(⌜False⌝)

/-- Match `MainBackClosureSpec` slots cleanly in exact `DagAndSig.lean` order:
    `direct` ++ `projAdt` ++ `nested` ++ `wirePred`! -/
noncomputable def OwnMainSlotTuple {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ : RegionVar)
    (dirLen projLen nestLen : Nat) (projOrigAdtTys nestOrigTys : List SymTy)
    (dirBinds : List (MutPlaceBind T GF Eff pc))
    (projBinds : List (List (MutPlaceBind T GF Eff pc)))
    (nestBinds : List (MutPlaceBind T GF Eff pc))
    (nestProjBinds : List (List (MutPlaceBind T GF Eff pc)))
    (wirePred : Nat → (τ : SymTy) → ctx.carrier τ → IProp GF)
    (slots : List (Σ τ : SymTy, ctx.carrier τ))
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp)) :
    IProp GF :=
  let s_dir := slots.take dirLen
  let after_dir := slots.drop dirLen
  let s_proj := after_dir.take projLen
  let after_proj := after_dir.drop projLen
  let s_nest := after_proj.take nestLen
  let s_wire := after_proj.drop nestLen
  iprop(OwnMutBindSlotsExact env ctx bridge γt dirBinds s_dir shrPool mutNestedTicket opaqueSpec ∗
    OwnProjAdtSlotsExact env ctx bridge opaqueSpec γt ρ projOrigAdtTys projBinds s_proj shrPool mutNestedTicket ∗
    OwnNestedMutSlotsExact env ctx bridge opaqueSpec γt ρ nestOrigTys nestBinds nestProjBinds s_nest
      shrPool mutNestedTicket ∗
    [∗list] k ↦ p ∈ s_wire, wirePred k p.1 p.2)

/-- Single-region backward closure specification in consuming `wpWith` polarity. -/
noncomputable def MainBackClosureSpec {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (_TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (ρ : RegionVar)
    (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
      (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap) : IProp GF :=
  let inDirLen := (info.sig.output.directMutSlotTysAt ρ).length
  let inProjLen := (info.sig.output.projMutSlotTysAt ρ).length
  let inProjOrig := info.sig.output.projMutOrigAdtTysAt ρ
  let inNestLen := (if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutInnerSlotsAt ρ else []).length
  let inNestOrig := if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutOrigInnerTysAt ρ else []
  let outDirLen := (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length
  let outProjLen := (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length
  let outProjOrig := info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt ρ)
  let outNestLen := (if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) else []).length
  let outNestOrig := if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ) else []
  iprop(∀ (TermPost' : TerminationInfo → IProp GF)
      (a_in : rightProdType ((mainInSlotTysAt info ρ).map ctx.carrier))
      (Ψ_back : rightProdType ((mainOutSlotTysAt info ρ).map ctx.carrier) → IProp GF),
    NaPool γt (↑unsyncN) -∗
    OwnMainSlotTuple env ctx bridge opaqueSpec γt ρ inDirLen inProjLen inNestLen
      inProjOrig inNestOrig (retCur.mutBinds ρ) (retCur.projMutBinds ρ)
      (retCur.nestedMutBinds ρ) (retCur.nestedProjMutBinds ρ)
      (wirePreds.mainInWire ρ) (unpackRightProd ctx (mainInSlotTysAt info ρ) a_in) -∗
    wpWith (MSpecs γt) ⊤ TermPost' (cl a_in) Ψ_back -∗
    |={⊤}=> ∃ a_out,
      NaPool γt (↑unsyncN) ∗
      OwnMainSlotTuple env ctx bridge opaqueSpec γt ρ outDirLen outProjLen outNestLen
        outProjOrig outNestOrig (binds.mutBinds ρ) (binds.projMutBinds ρ)
        (binds.nestedMutBinds ρ) (binds.nestedProjMutBinds ρ)
        (wirePreds.mainOutWire ρ) (unpackRightProd ctx (mainOutSlotTysAt info ρ) a_out)
        (fun r => binds.shrBinds r ++ retCur.shrBinds r) wirePreds.nestedInTicket ∗
      Ψ_back a_out)

/-- Shared leaf ownership helper for `PipeBackClosureSpec` input and output nested inner slots,
    supporting arbitrary-depth `&'0 mut (&'1 mut (&'2 mut T))` (`innerU.hasBorrows = true`, `[P1-2]`). -/
noncomputable def OwnPipeLeafSlot {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (ticket : MrPlace → IProp GF)
    (innerU τ_slot : SymTy) (a_slot : ctx.carrier τ_slot)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp))
    (ℓ_sub : LLBC.Loan := 0) : IProp GF :=
  if !innerU.hasBorrows then
    match hres_U : env.resolve? innerU with
    | some H_U =>
      if he : τ_slot.eraseSlotTy = innerU.eraseSlotTy then
        let a_u : ctx.carrier innerU := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
        iprop(∃ (p_inner : MrPlace) (v_inner : LLBCVal) (a_hi : H_U.HiTy),
          ⌜p_inner.aligned = true ∧ bridge.rel innerU H_U hres_U a_u a_hi⌝ ∗
          H_U.ownHiPlace γt p_inner a_hi v_inner ∗ PlaceInboundsFor H_U p_inner ∗ ticket p_inner)
      else iprop(⌜False⌝)
    | none => iprop(⌜False⌝)
  else
    if he : τ_slot.eraseSlotTy = innerU.eraseSlotTy then
      let a_u : ctx.carrier innerU := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
      iprop(∃ (p_inner : MrPlace) (H_pt : HiTyRel T GF Eff pc) (mv_pt : MrValue) (ty_pt : _root_.MiniRust.Ty),
        ⌜p_inner.aligned = true ∧ H_pt.semInterp.resolvedTy.ty = ty_pt⌝ ∗
        live_place_pts T pc.env p_inner (.own 1) mv_pt ty_pt ∗
        PlaceInboundsFor H_pt p_inner ∗ ticket p_inner ∗
        ownNestedMutTargetValCore env ctx bridge opaqueSpec shrPool subTicket γt ℓ_sub 32 innerU a_u mv_pt ty_pt (fun _ => 0))
    else iprop(⌜False⌝)

/-- Pipe input nested-borrow ownership pairing `(ℓ_outer, inner_orig)` from `collectOuterMutLoansForInner`
    with `nestProjBinds`, per-leaf index `j : Nat` (`[P2-1]`), and `(pipeInSlotTysAt info ρ).take inNestLen`. -/
noncomputable def OwnPipeInNestedSlots {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (ρ : RegionVar) :
    List (LLBC.Loan × SymTy) → List (List (MutPlaceBind T GF Eff pc)) →
    List (Σ τ : SymTy, ctx.carrier τ) →
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => []) → IProp GF
  | [], [], [], _ => iprop(emp)
  | (ℓ_outer, inner_orig) :: ls, nestProjBinds, ⟨τ_slot, a_slot⟩ :: slots, shrPool =>
    match inner_orig with
    | .ref _ innerU .Mut =>
      if !innerU.hasBorrows then
        iprop(OwnPipeLeafSlot env ctx bridge γt (wirePreds.nestedInTicket ρ ℓ_outer 0)
            innerU τ_slot a_slot opaqueSpec shrPool wirePreds.nestedInTicket ℓ_outer ∗
          OwnPipeInNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ ls nestProjBinds slots shrPool)
      else
        if he : τ_slot.eraseSlotTy = inner_orig.eraseSlotTy then
          let a_orig : ctx.carrier inner_orig := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
          match extractProjAdtMutSlotsAt env.krate ctx ρ 32 inner_orig a_orig with
          | some extracted =>
            iprop(([∗list] j ↦ p ∈ extracted, OwnPipeLeafSlot env ctx bridge γt
                (wirePreds.nestedInTicket ρ ℓ_outer j) p.1 p.1 p.2 opaqueSpec shrPool wirePreds.nestedInTicket ℓ_outer) ∗
              OwnPipeInNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ ls nestProjBinds slots shrPool)
          | none => iprop(⌜False⌝)
        else iprop(⌜False⌝)
    | .adt id rs ts cs trs =>
      match nestProjBinds with
      | [] => iprop(⌜False⌝)
      | bs :: nestProjRest =>
        let P_hd : IProp GF :=
          match opaqueSpec.ownProjSlot? ctx γt ρ id rs ts cs trs τ_slot a_slot bs with
          | some P_op => P_op
          | none =>
            if he : τ_slot.eraseSlotTy = inner_orig.eraseSlotTy then
              let a_orig : ctx.carrier inner_orig := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
              match extractProjAdtMutSlotsAt env.krate ctx ρ 32 inner_orig a_orig with
              | some extracted =>
                iprop([∗list] j ↦ p ∈ extracted, OwnPipeLeafSlot env ctx bridge γt
                  (wirePreds.nestedInTicket ρ ℓ_outer j) p.1 p.1 p.2 opaqueSpec shrPool wirePreds.nestedInTicket ℓ_outer)
              | none => iprop(⌜False⌝)
            else iprop(⌜False⌝)
        iprop(P_hd ∗ OwnPipeInNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ ls nestProjRest slots shrPool)
    | _ =>
      if he : τ_slot.eraseSlotTy = inner_orig.eraseSlotTy then
        let a_orig : ctx.carrier inner_orig := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
        match extractProjAdtMutSlotsAt env.krate ctx ρ 32 inner_orig a_orig with
        | some extracted =>
          iprop(([∗list] j ↦ p ∈ extracted, OwnPipeLeafSlot env ctx bridge γt
              (wirePreds.nestedInTicket ρ ℓ_outer j) p.1 p.1 p.2 opaqueSpec shrPool wirePreds.nestedInTicket ℓ_outer) ∗
            OwnPipeInNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ ls nestProjBinds slots shrPool)
        | none => iprop(⌜False⌝)
      else iprop(⌜False⌝)
  | _, _, _, _ => iprop(⌜False⌝)

/-- Pipe output nested-borrow ownership pairing `k ↦ inner_orig` from `nestedMutOrigInnerTysAt ρ`
    with `retCur.nestedProjMutBinds ρ`, per-leaf index `j : Nat` (`[P2-1]`), and `(pipeOutSlotTysAt info ρ).take outNestLen`. -/
noncomputable def OwnPipeOutNestedSlots {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (ρ : RegionVar) :
    Nat → List SymTy → List (List (MutPlaceBind T GF Eff pc)) →
    List (Σ τ : SymTy, ctx.carrier τ) →
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => []) → IProp GF
  | _, [], [], [], _ => iprop(emp)
  | k, inner_orig :: us, nestProjBinds, ⟨τ_slot, a_slot⟩ :: slots, shrPool =>
    let subTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun r _ j p => wirePreds.nestedOutTicket r k j p
    match inner_orig with
    | .ref _ innerU .Mut =>
      if !innerU.hasBorrows then
        iprop(OwnPipeLeafSlot env ctx bridge γt (wirePreds.nestedOutTicket ρ k 0)
            innerU τ_slot a_slot opaqueSpec shrPool subTk 0 ∗
          OwnPipeOutNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ (k + 1) us nestProjBinds slots shrPool)
      else
        if he : τ_slot.eraseSlotTy = inner_orig.eraseSlotTy then
          let a_orig : ctx.carrier inner_orig := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
          match extractProjAdtMutSlotsAt env.krate ctx ρ 32 inner_orig a_orig with
          | some extracted =>
            iprop(([∗list] j ↦ p ∈ extracted, OwnPipeLeafSlot env ctx bridge γt
                (wirePreds.nestedOutTicket ρ k j) p.1 p.1 p.2 opaqueSpec shrPool subTk 0) ∗
              OwnPipeOutNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ (k + 1) us nestProjBinds slots shrPool)
          | none => iprop(⌜False⌝)
        else iprop(⌜False⌝)
    | .adt id rs ts cs trs =>
      match nestProjBinds with
      | [] => iprop(⌜False⌝)
      | bs :: nestProjRest =>
        let P_hd : IProp GF :=
          match opaqueSpec.ownProjSlot? ctx γt ρ id rs ts cs trs τ_slot a_slot bs with
          | some P_op => P_op
          | none =>
            if he : τ_slot.eraseSlotTy = inner_orig.eraseSlotTy then
              let a_orig : ctx.carrier inner_orig := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
              match extractProjAdtMutSlotsAt env.krate ctx ρ 32 inner_orig a_orig with
              | some extracted =>
                iprop([∗list] j ↦ p ∈ extracted, OwnPipeLeafSlot env ctx bridge γt
                  (wirePreds.nestedOutTicket ρ k j) p.1 p.1 p.2 opaqueSpec shrPool subTk 0)
              | none => iprop(⌜False⌝)
            else iprop(⌜False⌝)
        iprop(P_hd ∗ OwnPipeOutNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ (k + 1) us nestProjRest slots shrPool)
    | _ =>
      if he : τ_slot.eraseSlotTy = inner_orig.eraseSlotTy then
        let a_orig : ctx.carrier inner_orig := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
        match extractProjAdtMutSlotsAt env.krate ctx ρ 32 inner_orig a_orig with
        | some extracted =>
          iprop(([∗list] j ↦ p ∈ extracted, OwnPipeLeafSlot env ctx bridge γt
              (wirePreds.nestedOutTicket ρ k j) p.1 p.1 p.2 opaqueSpec shrPool subTk 0) ∗
            OwnPipeOutNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ (k + 1) us nestProjBinds slots shrPool)
        | none => iprop(⌜False⌝)
      else iprop(⌜False⌝)
  | _, _, _, _, _ => iprop(⌜False⌝)

/-- Nested-borrow pipe closure specification in consuming `wpWith` polarity with linear
    ticketed nested conservation and index-aware `wirePreds.pipe{In,Out}Wire`. -/
noncomputable def PipeBackClosureSpec {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (_TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (ρ : RegionVar)
    (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
      (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) ctx.adtMap) : IProp GF :=
  let inNestLen := (info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ)).length
  let outNestLen := (info.sig.output.nestedMutInnerSlotsAt ρ).length
  let inLoans := (collectOuterMutLoansForInnerList ctx opaqueSpec γt ρ false info.sig.inputs
    (unpackRightProd ctx info.sig.inputs binds.a_args) binds.toCursor).1
  let outNestOrig := info.sig.output.nestedMutOrigInnerTysAt ρ
  let shrPool := fun r => binds.shrBinds r ++ retCur.shrBinds r
  iprop(∀ (TermPost' : TerminationInfo → IProp GF)
      (a_in : rightProdType ((pipeInSlotTysAt info ρ).map ctx.carrier))
      (Ψ_pipe : rightProdType ((pipeOutSlotTysAt info ρ).map ctx.carrier) → IProp GF),
    NaPool γt (↑unsyncN) -∗
    OwnPipeInNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ inLoans (binds.nestedProjMutBinds ρ)
      ((unpackRightProd ctx (pipeInSlotTysAt info ρ) a_in).take inNestLen) shrPool -∗
    ([∗list] k ↦ p ∈ (unpackRightProd ctx (pipeInSlotTysAt info ρ) a_in).drop inNestLen,
      wirePreds.pipeInWire ρ k p.1 p.2) -∗
    wpWith (MSpecs γt) ⊤ TermPost' (cl a_in) Ψ_pipe -∗
    |={⊤}=> ∃ a_out,
      NaPool γt (↑unsyncN) ∗
      OwnPipeOutNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ 0 outNestOrig (retCur.nestedProjMutBinds ρ)
        ((unpackRightProd ctx (pipeOutSlotTysAt info ρ) a_out).take outNestLen) shrPool ∗
      ([∗list] k ↦ p ∈ (unpackRightProd ctx (pipeOutSlotTysAt info ρ) a_out).drop outNestLen,
        wirePreds.pipeOutWire ρ k p.1 p.2) ∗
      Ψ_pipe a_out)

/-- Recursive `BackClosureTuple` Iris specification aligned with `synthesizeFinalBackTupleAux` along `regs`. -/
noncomputable def BackTupleSpecAux {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) :
    (regs : List RegionVar) →
    rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)) →
    IProp GF
  | [], _ => iprop(emp)
  | [ρ], br =>
    if hni : info.sig.nestedInnerRegions.contains ρ then
      let p : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) ctx.adtMap ×
          BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
        cast (by dsimp only [List.map, rightProdType, BackRegionClosure]; exact ite_eq_left_of_eq_true _ _ (eq_true hni)) br
      iprop(PipeBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ p.1 ∗
        MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ p.2)
    else
      let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
          (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
        cast (by dsimp only [List.map, rightProdType, BackRegionClosure]; exact ite_eq_right_of_eq_false _ _ (eq_false hni)) br
      MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ cl
  | ρ₁ :: ρ₂ :: rest, (br₁, tl) =>
    iprop(BackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt [ρ₁] br₁ ∗
      BackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt (ρ₂ :: rest) tl)
termination_by regs _ => regs.length

/-- Specification of the full `BackClosureTuple` returned by a mutable-borrow function. -/
noncomputable def BackTupleSpec {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId)
    (backs : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap) :
    IProp GF :=
  BackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt info.outlivesDagOrder backs

mutual
  /-- Collect crate-fixed `opaqueSpec.ownShrAdt?` payloads consumed from `&'ρ OpaqueAdt` input arguments. -/
  noncomputable def ownOpaqueShrAdtInputsVal {krate : Crate} {fd : FunDecl}
      (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
      (γt : LLBCThreadId) (ρ_target : RegionVar) :
      Bool → (τ : SymTy) → ctx.carrier τ → CallBindCursor T GF Eff pc →
      (underShr : Option RegionVar := none) → IProp GF
    | underMut, τ, a_l1, cur, underShr =>
      if !τ.hasBorrows && !(underShr.isSome && τ.hasBoxTop) then iprop(emp)
      else
        match τ with
        | .pattern base pat =>
          ownOpaqueShrAdtInputsVal ctx opaqueSpec γt ρ_target underMut base (cast (ctx.carrier_pattern base pat) a_l1) cur underShr
        | .box inner =>
          match underShr with
          | some ρ_shr =>
            let (ob, cur₁) := popCallCompoundShrBind cur ρ_shr
            match ob with
            | none => iprop(emp)
            | some _ =>
              ownOpaqueShrAdtInputsVal ctx opaqueSpec γt ρ_target underMut inner (cast (ctx.carrier_box inner) a_l1) cur₁ (some ρ_shr)
          | none =>
            ownOpaqueShrAdtInputsVal ctx opaqueSpec γt ρ_target underMut inner (cast (ctx.carrier_box inner) a_l1) cur none
        | .tuple elems =>
          ownOpaqueShrAdtInputsList ctx opaqueSpec γt ρ_target underMut elems
            (unpackRightProd ctx elems (cast (ctx.carrier_tuple elems) a_l1)) cur underShr
        | .ref ρ inner .Mut =>
          if (ρ == .erased) || !inner.hasBorrows then iprop(emp)
          else
            let (ob, cur₁) := popCallMutBind underMut cur ρ
            match ob with
            | none => iprop(emp)
            | some _ => ownOpaqueShrAdtInputsVal ctx opaqueSpec γt ρ_target true inner (cast (ctx.carrier_ref ρ inner .Mut) a_l1) cur₁ none
        | .ref ρ inner .Shared =>
          if !inner.hasBorrows then iprop(emp)
          else if ρ != .erased && inner.canUnfoldShared then
            let (ob, cur₁) := popCallCompoundShrBind cur ρ
            match ob with
            | none => iprop(emp)
            | some _ =>
              ownOpaqueShrAdtInputsVal ctx opaqueSpec γt ρ_target underMut inner (cast (ctx.carrier_ref ρ inner .Shared) a_l1) cur₁ (some ρ)
          else if ρ != .erased then
            match inner with
            | .adt id rs ts cs trs =>
              let (ob, cur₁) := popCallCompoundShrBind cur ρ
              match ob with
              | none => iprop(emp)
              | some b =>
                if ρ == ρ_target then
                  match opaqueSpec.ownShrAdt? ctx γt ρ id rs ts cs trs
                      (cast (ctx.carrier_ref ρ (.adt id rs ts cs trs) .Shared) a_l1) b cur₁ with
                  | some (P_op, _) => P_op
                  | none => iprop(emp)
                else iprop(emp)
            | _ => iprop(emp)
          else iprop(emp)
        | _ => iprop(emp)
  termination_by _ τ _ _ _ => (sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals try exact Nat.lt_of_lt_of_le (SymTy.mem_tuple_sizeOf_lt _) (by omega)
    all_goals omega

  noncomputable def ownOpaqueShrAdtInputsList {krate : Crate} {fd : FunDecl}
      (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
      (γt : LLBCThreadId) (ρ_target : RegionVar) :
      Bool → (τs : List SymTy) → List (Σ τ : SymTy, ctx.carrier τ) →
      CallBindCursor T GF Eff pc → (underShr : Option RegionVar := none) → IProp GF
    | _, [], [], _, _ => iprop(emp)
    | underMut, τ :: τs, ⟨τ', a⟩ :: as', cur, underShr =>
      if h : τ' = τ then
        let a_c := cast (congrArg ctx.carrier h) a
        let P_hd := ownOpaqueShrAdtInputsVal ctx opaqueSpec γt ρ_target underMut τ a_c cur underShr
        let cur₁ := (popCallValBindsVal ctx opaqueSpec γt underMut τ a_c cur underShr).2
        let P_tl := ownOpaqueShrAdtInputsList ctx opaqueSpec γt ρ_target underMut τs as' cur₁ underShr
        iprop(P_hd ∗ P_tl)
      else iprop(emp)
    | _, _, _, _, _ => iprop(emp)
  termination_by _ elems _ _ _ => (sizeOf elems, 1)
  decreasing_by all_goals simp_wf; omega
end

/-- Crate-fixed `opaqueSpec.ownShrAdt?` resources restored by `ShrReturnWands` at region `ρ`,
    definitionally `emp` when `binds.compoundShrBinds ρ = []` or `opaqueSpec = OpaqueBorrowAdtSpec.empty`. -/
noncomputable def OwnOpaqueShrAdtInputs {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (γt : LLBCThreadId) (ρ : RegionVar) : IProp GF :=
  if (binds.compoundShrBinds ρ).isEmpty then iprop(emp)
  else ownOpaqueShrAdtInputsList ctx opaqueSpec γt ρ false info.sig.inputs
    (unpackRightProd ctx info.sig.inputs binds.a_args) binds.toCursor

/-- Per-region shared-borrow restoration wands combining flat `shrBinds ρ`, compound
    `compoundShrBinds ρ` (including fractional shared `Box` heap resources via `compoundShrPlaceBindRes`),
    and crate-fixed `OwnOpaqueShrAdtInputs` under `NaPool γt (↑unsyncN)` and `|={⊤}=>`. -/
noncomputable def ShrReturnWands {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (γt : LLBCThreadId) : IProp GF :=
  iprop([∗list] ρ ∈ info.sig.activeRegions,
    (NaPool γt (↑unsyncN) -∗
      (([∗list] b_ret ∈ retCur.shrBinds ρ,
          (b_ret.loan ↦addr b_ret.place) ∗ b_ret.H_in.shrHiPlace γt b_ret.q b_ret.place b_ret.a_hi b_ret.w b_ret.u) ∗
        ([∗list] b_ret ∈ retCur.compoundShrBinds ρ, compoundShrPlaceBindRes pc b_ret)) -∗
      |={⊤}=> NaPool γt (↑unsyncN) ∗
        (([∗list] b_in ∈ binds.shrBinds ρ,
            (b_in.loan ↦addr b_in.place) ∗ b_in.H_in.shrHiPlace γt b_in.q b_in.place b_in.a_hi b_in.w b_in.u) ∗
          ([∗list] b_in ∈ binds.compoundShrBinds ρ, compoundShrPlaceBindRes pc b_in) ∗
          OwnOpaqueShrAdtInputs ctx opaqueSpec binds γt ρ)))

/-- Convenience intro for flat-only functions (`binds.compoundShrBinds ρ = []` on all active regions). -/
theorem ShrReturnWands_of_noCompound {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc}
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (γt : LLBCThreadId)
    (hbi : ∀ ρ ∈ info.sig.activeRegions, binds.compoundShrBinds ρ = []) :
    ([∗list] ρ ∈ info.sig.activeRegions,
      (([∗list] b_ret ∈ retCur.shrBinds ρ,
        (b_ret.loan ↦addr b_ret.place) ∗ b_ret.H_in.shrHiPlace γt b_ret.q b_ret.place b_ret.a_hi b_ret.w b_ret.u) -∗
      ([∗list] b_in ∈ binds.shrBinds ρ,
        (b_in.loan ↦addr b_in.place) ∗ b_in.H_in.shrHiPlace γt b_in.q b_in.place b_in.a_hi b_in.w b_in.u))) ⊢@{IProp GF}
      ShrReturnWands opaqueSpec binds retCur γt := by
  unfold ShrReturnWands
  apply BigSepL.bigSepL_mono
  intro _ ρ hρ
  have hmem : ρ ∈ info.sig.activeRegions := List.mem_of_getElem? hρ
  iintro Hw Hpool ⟨Hshr, _⟩
  imodintro
  isplitl [Hpool]; · iexact Hpool
  isplitl [Hw Hshr]
  · iapply Hw; iexact Hshr
  isplitr
  · rw [hbi ρ hmem]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  · unfold OwnOpaqueShrAdtInputs; rw [hbi ρ hmem]; simp only [List.isEmpty_nil, ↓reduceIte]; itrivial

theorem ShrReturnWands_readOnly_elim {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (γt : LLBCThreadId)
    {ρ : RegionVar} (hmem : ρ ∈ info.sig.activeRegions)
    (hret : retCur.shrBinds ρ = []) (hretComp : retCur.compoundShrBinds ρ = []) :
    ShrReturnWands opaqueSpec binds retCur γt -∗
      NaPool γt (↑unsyncN) -∗
      |={⊤}=> NaPool γt (↑unsyncN) ∗
        (([∗list] b_in ∈ binds.shrBinds ρ,
            (b_in.loan ↦addr b_in.place) ∗ b_in.H_in.shrHiPlace γt b_in.q b_in.place b_in.a_hi b_in.w b_in.u) ∗
          ([∗list] b_in ∈ binds.compoundShrBinds ρ, compoundShrPlaceBindRes pc b_in) ∗
          OwnOpaqueShrAdtInputs ctx opaqueSpec binds γt ρ) := by
  unfold ShrReturnWands
  iintro Hw Hpool
  icases (BigSepL.bigSepL_mem (PROP := IProp GF) hmem) $$ Hw with Hwρ
  iapply Hwρ $$ Hpool
  rw [hret, hretComp]
  isplitr <;> (iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)

/-- Combined return-value, backward-closure, and shared-return ownership produced in `Post`. -/
noncomputable def OwnCallRetAndBacks {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId)
    (res :
      if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output)
    (rv : MrValue) : IProp GF :=
  match hmut : info.sig.hasNonStaticMutSignature with
  | true =>
    let pair : ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap :=
      cast (by simp [hmut]) res
    iprop(OwnCallRet env ctx bridge opaqueSpec retCur γt pair.1 rv ∗
      BackTupleSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt pair.2 ∗
      ShrReturnWands opaqueSpec binds retCur γt)
  | false =>
    let a_ret : ctx.carrier info.sig.output := cast (by simp [hmut]) res
    iprop(OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv ∗
      ShrReturnWands opaqueSpec binds retCur γt)

end CallBindingsAndArgRet

/-! ## Section 2: `aeneasSigFnSpec`, `aeneasPolyFnSpec`, `aeneasMode2FnSpec`, `dropGlueFnSpec`, & `shallowBoxDropFnSpec` -/

section AeneasLFnSpecs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Unified signature-level `LFnSpec GF` for any compiled Rust function whose symbolic
    signature is `info : InferredSigSlots`, absorbing/returning `NaPool γt (↑unsyncN)` and
    existentially quantifying callee-chosen `(retCur, wirePreds)` inside `Post`. -/
noncomputable def aeneasSigFnSpec
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots)
    (f_itree :
      rightProdType (info.sig.inputs.map ctx.carrier) →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
        else ctx.carrier info.sig.output))
    (binds : AeneasCallBinds T GF Eff pc ctx info)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) : LFnSpec GF where
  Pre γt args := iprop(
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost (f_itree binds.a_args) binds.Ψ)
  Post γt rv := iprop(
    ∃ res, ∃ retCur : CallBindCursor T GF Eff pc, ∃ wirePreds : DagWirePreds T GF Eff pc ctx,
      binds.Ψ res ∗
      NaPool γt (↑unsyncN) ∗
      OwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt res rv)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ownCallArgs_with_Ψ {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (Ψ₂ : _ → IProp GF) (γt : LLBCThreadId) (args : SpecList (MrValue × _root_.MiniRust.Ty)) :
    OwnCallArgs env ctx bridge opaqueSpec { binds with Ψ := Ψ₂ } γt args =
      OwnCallArgs env ctx bridge opaqueSpec binds γt args := rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem backTupleSpecAux_with_Ψ {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (Ψ₂ : _ → IProp GF) (γt : LLBCThreadId) :
    ∀ (regs : List RegionVar)
      (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap))),
      BackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost { binds with Ψ := Ψ₂ } retCur wirePreds γt regs backs =
        BackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt regs backs
  | [], _ => by
    conv => lhs; rw [BackTupleSpecAux.eq_def]
    conv => rhs; rw [BackTupleSpecAux.eq_def]
  | [ρ], br => by
    conv => lhs; rw [BackTupleSpecAux.eq_def]
    conv => rhs; rw [BackTupleSpecAux.eq_def]
    dsimp only
    by_cases hni : info.sig.nestedInnerRegions.contains ρ
    · simp only [hni, ↓reduceDIte]; rfl
    · simp only [hni, Bool.false_eq_true, ↓reduceDIte]; rfl
  | ρ₁ :: ρ₂ :: rest, (br₁, tl) => by
    conv => lhs; rw [BackTupleSpecAux.eq_def]
    conv => rhs; rw [BackTupleSpecAux.eq_def]
    dsimp only
    rw [backTupleSpecAux_with_Ψ env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds Ψ₂ γt [ρ₁] br₁,
        backTupleSpecAux_with_Ψ env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds Ψ₂ γt (ρ₂ :: rest) tl]
termination_by regs _ => regs.length

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ownCallRetAndBacks_with_Ψ {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (Ψ₂ : _ → IProp GF) (γt : LLBCThreadId) (res : _) (rv : MrValue) :
    OwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost { binds with Ψ := Ψ₂ } retCur wirePreds γt res rv =
      OwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt res rv := by
  unfold OwnCallRetAndBacks BackTupleSpec ShrReturnWands OwnOpaqueShrAdtInputs AeneasCallBinds.toCursor
  split
  · dsimp only
    rw [backTupleSpecAux_with_Ψ]
  · rfl

/-- Two-sided continuation monotonicity for `aeneasSigFnSpec`. -/
theorem aeneasSigFnSpec_mono
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots)
    (f_itree :
      rightProdType (info.sig.inputs.map ctx.carrier) →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
        else ctx.carrier info.sig.output))
    (binds : AeneasCallBinds T GF Eff pc ctx info)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty)
    {Ψ₂ : _ → IProp GF}
    (hPre : ∀ res, Ψ₂ res ⊢@{IProp GF} binds.Ψ res)
    (hPost : ∀ res, binds.Ψ res ⊢@{IProp GF} Ψ₂ res)
    (func : Function) :
    lfn_spec pc TermPost func (aeneasSigFnSpec env ctx bridge MSpecs TermPost info f_itree binds opaqueSpec) ⊢@{IProp GF}
      lfn_spec pc TermPost func (aeneasSigFnSpec env ctx bridge MSpecs TermPost info f_itree { binds with Ψ := Ψ₂ } opaqueSpec) := by
  refine lfn_spec_mono pc TermPost func _ _ ?_ ?_
  · intro γt args; unfold aeneasSigFnSpec; dsimp only; rw [ownCallArgs_with_Ψ]
    iintro ⟨Hargs, Hpool, Hwp⟩
    isplitl [Hargs]; · iexact Hargs
    isplitl [Hpool]; · iexact Hpool
    iapply wpWith_wand $$ [] Hwp; iintro %res Hres; iapply (hPre res); iexact Hres
  · intro γt rv; unfold aeneasSigFnSpec; dsimp only
    iintro ⟨%res, %retCur, %wirePreds, Hres, Hpool, Hret⟩; iexists res, retCur, wirePreds
    isplitl [Hres]; · iapply (hPost res); iexact Hres
    · have h_ret_eq := ownCallRetAndBacks_with_Ψ env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds Ψ₂ γt res rv
      isplitl [Hpool]; · iexact Hpool
      irevert Hret; rw [h_ret_eq]; iintro Hret; iexact Hret

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem carrier_adtMap_eq {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    (fun x => evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts x adtMap 64) =
      hvalid.ctx.carrier := by
  funext x
  unfold PolyTyCtx.carrier
  rw [hadt]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem paramTuple_eq_of_hinf {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env}
    {info : InferredSigSlots} (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) := by
  unfold ParamTuple
  rw [hinf]
  dsimp only
  exact congrArg (fun f => rightProdType (info.sig.inputs.map f)) (carrier_adtMap_eq hvalid hadt)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem itree_returnAndBack_eq_of_hinf {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env}
    {info : InferredSigSlots} (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel) =
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
  unfold ReturnAndBackTuple
  rw [hinf]
  dsimp only
  have hc := congrFun (carrier_adtMap_eq hvalid hadt) info.sig.output
  unfold PolyTyCtx.carrier at hc ⊢
  rw [hadt]

/-- Mode-1 polymorphic specialization of `aeneasSigFnSpec` (`ValidHiInst` + `PolyFnITreeModel`). -/
noncomputable def aeneasPolyFnSpec
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (f_poly : PolyFnITreeModel Eff krate fd adtMap aliasFuel)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) : LFnSpec GF :=
  aeneasSigFnSpec hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost info
    (fun a_args =>
      cast (itree_returnAndBack_eq_of_hinf hinf hadt)
        (f_poly hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
          (cast (paramTuple_eq_of_hinf hinf hadt).symm a_args)))
    binds opaqueSpec

/-- Inferred Mode-2 signature slots obtained from `Gen.substGSymFunSig`. -/
def mode2SigInfo (sig_poly : SymFunSig) (gs : Gen.GenSubst)
    (numTraitClauses : Nat := 0) (callerOutlives : List (RegionVar × RegionVar) := []) :
    InferredSigSlots :=
  inferSigSlots (Gen.substGSymFunSig sig_poly gs numTraitClauses callerOutlives)

/-- Mode-2 specialization of `aeneasSigFnSpec` over the region-expanded signature
    `Gen.substGSymFunSig sig_poly gs numTraitClauses callerOutlives` (`Plan §5.4`). -/
noncomputable def aeneasMode2FnSpec
    {krate : Crate} {fd_inst : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap aliasFuel l1Env)
    (sig_poly : SymFunSig) (gs : Gen.GenSubst) (numTraitClauses : Nat := 0)
    (callerOutlives : List (RegionVar × RegionVar) := [])
    (f_mode2 :
      let info := mode2SigInfo sig_poly gs numTraitClauses callerOutlives
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          hvalid.ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
        else hvalid.ctx.carrier info.sig.output))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
      (mode2SigInfo sig_poly gs numTraitClauses callerOutlives))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) : LFnSpec GF :=
  aeneasSigFnSpec hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost
    (mode2SigInfo sig_poly gs numTraitClauses callerOutlives) f_mode2 binds opaqueSpec

/-- Wide-pointer metadata compatibility predicate matching MiniRust raw-pointer checks in
    `lcfg_drop_precise_call`. -/
def PlaceMetaOkFor (mk : PointerMetaKind) (p : MrPlace) : Prop :=
  match mk, p.ptr.metadata with
  | .None, none => True
  | .ElementCount, some (.ElementCount _) => True
  | .VTablePointer _, some (.VTablePointer _) => True
  | _, _ => False

@[simp] theorem placeMetaOkFor_none_iff (p : MrPlace) :
    PlaceMetaOkFor .None p ↔ p.ptr.metadata = none := by
  cases hm : p.ptr.metadata <;> simp [PlaceMetaOkFor, hm]

/-- Layer-2 `<Ty as Destruct>::drop_glue` `LFnSpec GF` (`Plan §5.2.4`):
    explicitly parameterized by `(p, a, Ψ)` so `Pre` and `Post` share the exact place `p` and
    continuation postcondition `Ψ`, absorbing/returning `NaPool γt (↑unsyncN)`. -/
noncomputable def dropGlueFnSpec (pc : ProgCtx T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H : HiTyRel T GF Eff pc) (mk : PointerMetaKind)
    (p : MrPlace) (a : H.HiTy) (Ψ : Unit → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(∃ v : LLBCVal,
    ⌜args = [(.Ptr p.ptr, .Ptr (.Raw mk))] ∧
      PlaceMetaOkFor mk p ∧
      p.aligned = true ∧
      p.ptr.thin_pointer.addr ≠ 0⌝ ∗
    H.ownHiPlace γt p a v ∗
    PlaceInboundsFor H p ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost (H.dropItree a) Ψ)
  Post γt rv := iprop(
    ⌜rv = .Tuple []⌝ ∗
    H.deinitPlace p ∗
    NaPool γt (↑unsyncN) ∗
    Ψ ())

theorem dropGlueFnSpec_mono (pc : ProgCtx T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H : HiTyRel T GF Eff pc) (mk : PointerMetaKind) (p : MrPlace) (a : H.HiTy)
    {Ψ₁ Ψ₂ : Unit → IProp GF} (hPre : ∀ u, Ψ₂ u ⊢@{IProp GF} Ψ₁ u) (hPost : ∀ u, Ψ₁ u ⊢@{IProp GF} Ψ₂ u)
    (func : Function) :
    lfn_spec pc TermPost func (dropGlueFnSpec pc MSpecs TermPost H mk p a Ψ₁) ⊢@{IProp GF}
      lfn_spec pc TermPost func (dropGlueFnSpec pc MSpecs TermPost H mk p a Ψ₂) := by
  refine lfn_spec_mono pc TermPost func _ _ ?_ ?_
  · intro γt args; unfold dropGlueFnSpec
    iintro ⟨%v, %hp, Hhi, #Hinb, Hpool, Hwp⟩; iexists v
    isplitr; · ipureintro; exact hp
    isplitl [Hhi]; · iexact Hhi
    isplitr; · iexact Hinb
    isplitl [Hpool]; · iexact Hpool
    iapply wpWith_wand $$ [] Hwp; iintro %u Hu; iapply (hPre u); iexact Hu
  · intro γt rv; unfold dropGlueFnSpec
    iintro ⟨%hrv, Hde, Hpool, H1⟩
    isplitr; · ipureintro; exact hrv
    isplitl [Hde]; · iexact Hde
    isplitl [Hpool]; · iexact Hpool
    iapply (hPost ()); iexact H1

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem dropGlueFnSpec_pureDrop_wpWith (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (H : HiTyRel T GF Eff pc) [hp : HiPureDrop H]
    (γt : LLBCThreadId) (a : H.HiTy) (Ψ : Unit → IProp GF) :
    Ψ () ⊢@{IProp GF} wpWith (MSpecs γt) ⊤ TermPost (H.dropItree a) Ψ := by
  rw [hp.dropItree_eq a, wpWith_pure]
  iintro Hψ; imodintro; iexact Hψ

/-- Shallow `<Box<T, Global> as Drop>::drop(&mut self)` `LFnSpec GF` (`Plan §5.2.4`, matching
    `BoxOpsWPCore.shallowBoxDropCoreSpec` field-for-field): frees the moved-out heap block
    (`SymVal.box (.bot T)`) and returns `live_place_pts_uninit T pc.env p_b (.own 1) boxTy`. -/
def shallowBoxDropFnSpec (pc : ProgCtx T) (boxPointee : PointeeInfo) (boxTy innerTy : _root_.MiniRust.Ty)
    (p_b : MrPlace) : LFnSpec GF where
  Pre γt args := iprop(∃ (p_heap : MrPlace) (aid : AllocId) (sz : Size) (al : Align),
    ⌜args = [(.Ptr p_b.ptr, mutRefTy boxPointee)] ∧
      p_b.ptr.metadata = none ∧ p_b.aligned = true ∧
      p_heap.ptr.thin_pointer.provenance = some (aid, ()) ∧
      p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧
      0 < p_heap.ptr.thin_pointer.addr ∧
      al.isAligned p_heap.ptr.thin_pointer.addr = true ∧
      innerTy.layout? T = some (LayoutStrategy.Sized sz al)⌝ ∗
    live_place_pts T pc.env p_b (.own 1) (.Ptr p_heap.ptr) boxTy ∗
    live_place_inbounds T p_b (Target.ptrSize T) ∗
    stackSlotTok T aid .Heap p_heap.ptr.thin_pointer.addr sz al ∗
    live_place_pts_uninit T pc.env p_heap (.own 1) innerTy ∗
    NaPool γt (↑unsyncN))
  Post γt rv := iprop(
    ⌜rv = .Tuple []⌝ ∗
    live_place_pts_uninit T pc.env p_b (.own 1) boxTy ∗
    NaPool γt (↑unsyncN))

end AeneasLFnSpecs

/-! ## Section 3: `CrateFnEnv`, `CrateFnSpecsCharon`, `ExternFunCharon`, & `CalleeSpecsSound` -/

section CrateFnEnvAndCharonSpecs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}}

/-- Safe or extern Mode-1 function declaration + Layer-1 `ITree` model entry in `CrateFnEnv`. -/
structure CratePolyFnEntry (Eff : _root_.ITree.Effect.{0}) (krate : Crate) : Type 1 where
  funId     : FunDeclId
  fd        : FunDecl
  hfind     : krate.funDecls[funId]? = some (some fd)
  adtMap    : AdtCarrierMap := fun _ _ _ => none
  aliasFuel : Nat := 64
  l1Env     : CrateL1Env Eff krate fd adtMap aliasFuel := {}
  info      : InferredSigSlots
  hinf      : inferSigSlots? krate aliasFuel fd = some info
  fModel    : PolyFnITreeModel Eff krate fd adtMap aliasFuel

/-- Mode-2 (borrow-bearing generic instantiation) function entry in `CrateFnEnv`. -/
structure CrateMode2FnEntry (Eff : _root_.ITree.Effect.{0}) (krate : Crate) : Type 1 where
  polyFunId      : FunDeclId
  fd_poly        : FunDecl
  fd_inst        : FunDecl
  adtMap         : AdtCarrierMap := fun _ _ _ => none
  aliasFuel      : Nat := 64
  l1Env          : CrateL1Env Eff krate fd_inst adtMap aliasFuel := {}
  sig_poly       : SymFunSig
  gs             : Gen.GenSubst
  callerOutlives : List (RegionVar × RegionVar) := []
  fnName         : FnName
  fModel         :
    ∀ (tyCarriers : Fin fd_inst.generics.numTypes → Type)
      (constVals : Fin fd_inst.generics.numConsts → Int)
      (layouts : Fin fd_inst.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd_inst tyCarriers constVals layouts),
      let info := mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives
      rightProdType (info.sig.inputs.map (evalHiCarrier krate fd_inst tyCarriers constVals dicts · adtMap 64)) →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          evalHiCarrier krate fd_inst tyCarriers constVals dicts info.sig.output adtMap 64 ×
          BackClosureTuple Eff krate fd_inst tyCarriers constVals dicts info adtMap
        else evalHiCarrier krate fd_inst tyCarriers constVals dicts info.sig.output adtMap 64)

/-- Compiled `<Ty as Destruct>::drop_glue` entry in `CrateFnEnv`. -/
structure CrateDropGlueEntry (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 2 where
  fnName   : FnName
  H        : HiTyRel T GF Eff pc
  metaKind : PointerMetaKind

/-- Shallow `<Box<T, Global> as Drop>::drop` entry in `CrateFnEnv`. -/
structure CrateShallowBoxDropEntry where
  fnName     : FnName
  boxPointee : PointeeInfo
  boxTy      : _root_.MiniRust.Ty
  innerTy    : _root_.MiniRust.Ty

/-- Pure spec-data crate function environment (strictly non-circular: holds zero `hSound` proofs),
    avoiding Lean 4 strict-positivity issues under `□ ▷ CrateFnSpecsCharon ...`. -/
structure CrateFnEnv (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) (krate : Crate) : Type 2 where
  safeFns         : List (CratePolyFnEntry Eff krate) := []
  externFns       : List (CratePolyFnEntry Eff krate) := []
  mode2Fns        : List (CrateMode2FnEntry Eff krate) := []
  dropGlues       : List (CrateDropGlueEntry T GF Eff pc) := []
  shallowBoxDrops : List CrateShallowBoxDropEntry := []
  rawUnsafeSpecs  : List (FnName × LFnSpec GF) := []
  opaqueSpec      : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty

/-- Adapter running `CrateMode2FnEntry.fModel` at `hvalid.ctx` when `hvalid.ctx.adtMap = e.adtMap`. -/
noncomputable def CrateMode2FnEntry.evalWith {krate : Crate} (e : CrateMode2FnEntry Eff krate)
    (pc : ProgCtx T)
    (hvalid : ValidHiInst T GF Eff pc krate e.fd_inst e.adtMap e.aliasFuel e.l1Env)
    (hadt : hvalid.ctx.adtMap = e.adtMap) :
    let info := mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives
    rightProdType (info.sig.inputs.map hvalid.ctx.carrier) →
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate e.fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
  intro info a
  have hc := carrier_adtMap_eq hvalid hadt
  have h1 : rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
      rightProdType (info.sig.inputs.map (evalHiCarrier krate e.fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts · e.adtMap 64)) :=
    (congrArg (fun f => rightProdType (info.sig.inputs.map f)) hc).symm
  have h2 : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          evalHiCarrier krate e.fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info.sig.output e.adtMap 64 ×
          BackClosureTuple Eff krate e.fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info e.adtMap
        else evalHiCarrier krate e.fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info.sig.output e.adtMap 64) =
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          hvalid.ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate e.fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
        else hvalid.ctx.carrier info.sig.output) := by
    have hcOut := congrFun hc info.sig.output
    unfold PolyTyCtx.carrier at hcOut ⊢
    rw [hadt]
  exact cast h2 (e.fModel hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts (cast h1 a))

/-- Persistent program-wide specification assertion tying every category of `CrateFnEnv`
    directly to `LLBC.lfn_spec pc TermPost mfn`. -/
noncomputable def CrateFnSpecsCharon (pc : ProgCtx T) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate) : IProp GF :=
  iprop(□ (
    (∀ (e : CratePolyFnEntry Eff krate) (_he : e ∈ fnEnv.safeFns)
        (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
        (hadt : hvalid.ctx.adtMap = e.adtMap)
        (fnName : FnName) (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.ctx e.info),
      ⌜tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName ∧
        pc.env.prog.functions.get fnName = some mfn⌝ -∗
      lfn_spec pc TermPost mfn (aeneasPolyFnSpec MSpecs TermPost hvalid e.info e.hinf e.fModel binds hadt fnEnv.opaqueSpec)) ∧
    (∀ (e : CratePolyFnEntry Eff krate) (_he : e ∈ fnEnv.externFns)
        (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
        (hadt : hvalid.ctx.adtMap = e.adtMap)
        (fnName : FnName) (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.ctx e.info),
      ⌜tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName ∧
        pc.env.prog.functions.get fnName = some mfn⌝ -∗
      lfn_spec pc TermPost mfn (aeneasPolyFnSpec MSpecs TermPost hvalid e.info e.hinf e.fModel binds hadt fnEnv.opaqueSpec)) ∧
    (∀ (e : CrateMode2FnEntry Eff krate) (_he : e ∈ fnEnv.mode2Fns)
        (hvalid : ValidHiInst T GF Eff pc krate e.fd_inst e.adtMap e.aliasFuel e.l1Env)
        (hadt : hvalid.ctx.adtMap = e.adtMap)
        (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
          (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives)),
      ⌜pc.env.prog.functions.get e.fnName = some mfn⌝ -∗
      lfn_spec pc TermPost mfn
        (aeneasMode2FnSpec MSpecs TermPost hvalid e.sig_poly e.gs e.fd_poly.generics.numTraitClauses
          e.callerOutlives (e.evalWith pc hvalid hadt) binds fnEnv.opaqueSpec)) ∧
    (∀ (e : CrateDropGlueEntry T GF Eff pc) (_he : e ∈ fnEnv.dropGlues)
        (mfn : Function) (p : MrPlace) (a : e.H.HiTy) (Ψ : Unit → IProp GF),
      ⌜pc.env.prog.functions.get e.fnName = some mfn⌝ -∗
      lfn_spec pc TermPost mfn (dropGlueFnSpec pc MSpecs TermPost e.H e.metaKind p a Ψ)) ∧
    (∀ (e : CrateShallowBoxDropEntry) (_he : e ∈ fnEnv.shallowBoxDrops)
        (mfn : Function) (p_b : MrPlace),
      ⌜pc.env.prog.functions.get e.fnName = some mfn⌝ -∗
      lfn_spec pc TermPost mfn (shallowBoxDropFnSpec pc e.boxPointee e.boxTy e.innerTy p_b)) ∧
    (∀ (fnName : FnName) (spec : LFnSpec GF) (_hp : (fnName, spec) ∈ fnEnv.rawUnsafeSpecs)
        (mfn : Function),
      ⌜pc.env.prog.functions.get fnName = some mfn⌝ -∗
      lfn_spec pc TermPost mfn spec)))

instance instPersistentCrateFnSpecsCharon (pc : ProgCtx T) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate) :
    Persistent (PROP := IProp GF) (CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv) := by
  unfold CrateFnSpecsCharon; infer_instance

/-- Mutual Löb induction principle for `CrateFnSpecsCharon`, splitting into the 6 category
    `lfn_wp` obligations under `□ ▷ CrateFnSpecsCharon`. -/
theorem CrateFnSpecsCharon_loeb (pc : ProgCtx T) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate) :
    □ (▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv -∗
      (∀ (e : CratePolyFnEntry Eff krate) (_he : e ∈ fnEnv.safeFns)
          (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
          (hadt : hvalid.ctx.adtMap = e.adtMap)
          (fnName : FnName) (mfn : Function)
          (binds : AeneasCallBinds T GF Eff pc hvalid.ctx e.info),
        ⌜tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName ∧
          pc.env.prog.functions.get fnName = some mfn⌝ -∗
        lfn_wp pc TermPost mfn (aeneasPolyFnSpec MSpecs TermPost hvalid e.info e.hinf e.fModel binds hadt fnEnv.opaqueSpec)) ∧
      (∀ (e : CratePolyFnEntry Eff krate) (_he : e ∈ fnEnv.externFns)
          (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
          (hadt : hvalid.ctx.adtMap = e.adtMap)
          (fnName : FnName) (mfn : Function)
          (binds : AeneasCallBinds T GF Eff pc hvalid.ctx e.info),
        ⌜tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName ∧
          pc.env.prog.functions.get fnName = some mfn⌝ -∗
        lfn_wp pc TermPost mfn (aeneasPolyFnSpec MSpecs TermPost hvalid e.info e.hinf e.fModel binds hadt fnEnv.opaqueSpec)) ∧
      (∀ (e : CrateMode2FnEntry Eff krate) (_he : e ∈ fnEnv.mode2Fns)
          (hvalid : ValidHiInst T GF Eff pc krate e.fd_inst e.adtMap e.aliasFuel e.l1Env)
          (hadt : hvalid.ctx.adtMap = e.adtMap)
          (mfn : Function)
          (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
            (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives)),
        ⌜pc.env.prog.functions.get e.fnName = some mfn⌝ -∗
        lfn_wp pc TermPost mfn
          (aeneasMode2FnSpec MSpecs TermPost hvalid e.sig_poly e.gs e.fd_poly.generics.numTraitClauses
            e.callerOutlives (e.evalWith pc hvalid hadt) binds fnEnv.opaqueSpec)) ∧
      (∀ (e : CrateDropGlueEntry T GF Eff pc) (_he : e ∈ fnEnv.dropGlues)
          (mfn : Function) (p : MrPlace) (a : e.H.HiTy) (Ψ : Unit → IProp GF),
        ⌜pc.env.prog.functions.get e.fnName = some mfn⌝ -∗
        lfn_wp pc TermPost mfn (dropGlueFnSpec pc MSpecs TermPost e.H e.metaKind p a Ψ)) ∧
      (∀ (e : CrateShallowBoxDropEntry) (_he : e ∈ fnEnv.shallowBoxDrops)
          (mfn : Function) (p_b : MrPlace),
        ⌜pc.env.prog.functions.get e.fnName = some mfn⌝ -∗
        lfn_wp pc TermPost mfn (shallowBoxDropFnSpec pc e.boxPointee e.boxTy e.innerTy p_b)) ∧
      (∀ (fnName : FnName) (spec : LFnSpec GF) (_hp : (fnName, spec) ∈ fnEnv.rawUnsafeSpecs)
          (mfn : Function),
        ⌜pc.env.prog.functions.get fnName = some mfn⌝ -∗
        lfn_wp pc TermPost mfn spec)) ⊢@{IProp GF}
      CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically (P := CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv))
  imodintro; iintro #Hlater; unfold CrateFnSpecsCharon; imodintro
  ihave Hall1 := Hbody $$ Hlater
  ihave H1 := BI.and_elim_l $$ Hall1; ihave Hall2 := BI.and_elim_r $$ Hall1
  ihave H2 := BI.and_elim_l $$ Hall2; ihave Hall3 := BI.and_elim_r $$ Hall2
  ihave H3 := BI.and_elim_l $$ Hall3; ihave Hall4 := BI.and_elim_r $$ Hall3
  ihave H4 := BI.and_elim_l $$ Hall4; ihave Hall5 := BI.and_elim_r $$ Hall4
  ihave H5 := BI.and_elim_l $$ Hall5; ihave H6 := BI.and_elim_r $$ Hall5
  isplit; · iintro %e %he %hvalid %hadt %fnName %mfn %binds %hp; unfold lfn_spec; imodintro; iapply H1 $$ %e %he %hvalid %hadt %fnName %mfn %binds []; ipureintro; exact hp
  isplit; · iintro %e %he %hvalid %hadt %fnName %mfn %binds %hp; unfold lfn_spec; imodintro; iapply H2 $$ %e %he %hvalid %hadt %fnName %mfn %binds []; ipureintro; exact hp
  isplit; · iintro %e %he %hvalid %hadt %mfn %binds %hp; unfold lfn_spec; imodintro; iapply H3 $$ %e %he %hvalid %hadt %mfn %binds []; ipureintro; exact hp
  isplit; · iintro %e %he %mfn %p %a %Ψ %hp; unfold lfn_spec; imodintro; iapply H4 $$ %e %he %mfn %p %a %Ψ []; ipureintro; exact hp
  isplit; · iintro %e %he %mfn %p_b %hp; unfold lfn_spec; imodintro; iapply H5 $$ %e %he %mfn %p_b []; ipureintro; exact hp
  · iintro %fnName %spec %hp %mfn %hfn; unfold lfn_spec; imodintro; iapply H6 $$ %fnName %spec %hp %mfn []; ipureintro; exact hfn

/-! ### Category Lookups & `singletonFnSpec` → `LAllFnSpecs` Bridges -/

section Lookups

variable (pc : ProgCtx T) (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
  (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)

theorem CrateFnSpecsCharon.lookup_safe {e : CratePolyFnEntry Eff krate} (he : e ∈ fnEnv.safeFns)
    (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
    {fnName : FnName} {mfn : Function} (binds : AeneasCallBinds T GF Eff pc hvalid.ctx e.info)
    (hkey : tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName)
    (hfn : pc.env.prog.functions.get fnName = some mfn) (hadt : hvalid.ctx.adtMap = e.adtMap) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_spec pc TermPost mfn (aeneasPolyFnSpec MSpecs TermPost hvalid e.info e.hinf e.fModel binds hadt fnEnv.opaqueSpec) := by
  unfold CrateFnSpecsCharon; iintro #Hall; icases Hall with ⟨#Hc, _⟩
  iapply Hc $$ %e %he %hvalid %hadt %fnName %mfn %binds []; ipureintro; exact ⟨hkey, hfn⟩

theorem CrateFnSpecsCharon.lookup_extern {e : CratePolyFnEntry Eff krate} (he : e ∈ fnEnv.externFns)
    (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
    {fnName : FnName} {mfn : Function} (binds : AeneasCallBinds T GF Eff pc hvalid.ctx e.info)
    (hkey : tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName)
    (hfn : pc.env.prog.functions.get fnName = some mfn) (hadt : hvalid.ctx.adtMap = e.adtMap) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_spec pc TermPost mfn (aeneasPolyFnSpec MSpecs TermPost hvalid e.info e.hinf e.fModel binds hadt fnEnv.opaqueSpec) := by
  unfold CrateFnSpecsCharon; iintro #Hall; icases Hall with ⟨_, #Hc, _⟩
  iapply Hc $$ %e %he %hvalid %hadt %fnName %mfn %binds []; ipureintro; exact ⟨hkey, hfn⟩

theorem CrateFnSpecsCharon.lookup_mode2 {e : CrateMode2FnEntry Eff krate} (he : e ∈ fnEnv.mode2Fns)
    (hvalid : ValidHiInst T GF Eff pc krate e.fd_inst e.adtMap e.aliasFuel e.l1Env)
    {mfn : Function} (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
      (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives))
    (hfn : pc.env.prog.functions.get e.fnName = some mfn) (hadt : hvalid.ctx.adtMap = e.adtMap) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_spec pc TermPost mfn
        (aeneasMode2FnSpec MSpecs TermPost hvalid e.sig_poly e.gs e.fd_poly.generics.numTraitClauses
          e.callerOutlives (e.evalWith pc hvalid hadt) binds fnEnv.opaqueSpec) := by
  unfold CrateFnSpecsCharon; iintro #Hall; icases Hall with ⟨_, _, #Hc, _⟩
  iapply Hc $$ %e %he %hvalid %hadt %mfn %binds []; ipureintro; exact hfn

theorem CrateFnSpecsCharon.lookup_dropGlue {e : CrateDropGlueEntry T GF Eff pc} (he : e ∈ fnEnv.dropGlues)
    {mfn : Function} (p : MrPlace) (a : e.H.HiTy) (Ψ : Unit → IProp GF)
    (hfn : pc.env.prog.functions.get e.fnName = some mfn) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_spec pc TermPost mfn (dropGlueFnSpec pc MSpecs TermPost e.H e.metaKind p a Ψ) := by
  unfold CrateFnSpecsCharon; iintro #Hall; icases Hall with ⟨_, _, _, #Hc, _⟩
  iapply Hc $$ %e %he %mfn %p %a %Ψ []; ipureintro; exact hfn

theorem CrateFnSpecsCharon.lookup_shallowBoxDrop {e : CrateShallowBoxDropEntry} (he : e ∈ fnEnv.shallowBoxDrops)
    {mfn : Function} (p_b : MrPlace) (hfn : pc.env.prog.functions.get e.fnName = some mfn) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_spec pc TermPost mfn (shallowBoxDropFnSpec pc e.boxPointee e.boxTy e.innerTy p_b) := by
  unfold CrateFnSpecsCharon; iintro #Hall; icases Hall with ⟨_, _, _, _, #Hc, _⟩
  iapply Hc $$ %e %he %mfn %p_b []; ipureintro; exact hfn

theorem CrateFnSpecsCharon.lookup_raw {fnName : FnName} {spec : LFnSpec GF}
    (hp : (fnName, spec) ∈ fnEnv.rawUnsafeSpecs) {mfn : Function}
    (hfn : pc.env.prog.functions.get fnName = some mfn) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF} lfn_spec pc TermPost mfn spec := by
  unfold CrateFnSpecsCharon; iintro #Hall; icases Hall with ⟨_, _, _, _, _, #Hc⟩
  iapply Hc $$ %fnName %spec %hp %mfn []; ipureintro; exact hfn

end Lookups

/-- Singleton specification table for a single `(fnName, spec)` call target. -/
def singletonFnSpec {GF : BundledGFunctors} (fnName : FnName) (spec : LFnSpec GF) :
    FnName → Option (LFnSpec GF) :=
  fun n => if n == fnName then some spec else none

@[simp] theorem singletonFnSpec_self {GF : BundledGFunctors} (fnName : FnName) (spec : LFnSpec GF) :
    singletonFnSpec fnName spec fnName = some spec := by
  simp [singletonFnSpec]

/-- Package any `lfn_spec pc TermPost func spec` into `LAllFnSpecs pc TermPost (singletonFnSpec fnName spec)`
    ready for `CallCoreWP` / `AstWPCore` / `lcfg_drop_precise_call`. -/
theorem lfn_spec_to_LAllFnSpecs_singleton (pc : ProgCtx T)
    (TermPost : TerminationInfo → IProp GF)
    (fnName : FnName) (func : Function) (spec : LFnSpec GF)
    (hfn : pc.env.prog.functions.get fnName = some func) :
    lfn_spec pc TermPost func spec ⊢@{IProp GF}
      LAllFnSpecs pc TermPost (singletonFnSpec fnName spec) := by
  unfold LAllFnSpecs singletonFnSpec
  iintro #Hspec
  imodintro
  iintro %n %f %s ⟨%hfn', %hs⟩
  by_cases hne : n = fnName
  · subst hne
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs
    subst hs
    rw [hfn] at hfn'; cases hfn'
    iexact Hspec
  · have hbf : (n == fnName) = false := beq_false_of_ne hne
    simp [hbf] at hs

theorem CrateFnSpecsCharon.singleton_LAllFnSpecs_safe (pc : ProgCtx T) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    {e : CratePolyFnEntry Eff krate} (he : e ∈ fnEnv.safeFns)
    (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
    {fnName : FnName} {mfn : Function}
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx e.info)
    (hkey : tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName)
    (hfn : pc.env.prog.functions.get fnName = some mfn)
    (hadt : hvalid.ctx.adtMap = e.adtMap) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      LAllFnSpecs pc TermPost
        (singletonFnSpec fnName (aeneasPolyFnSpec MSpecs TermPost hvalid e.info e.hinf e.fModel binds hadt fnEnv.opaqueSpec)) :=
  (CrateFnSpecsCharon.lookup_safe pc tbl TermPost MSpecs krate fnEnv he hvalid binds hkey hfn hadt).trans
    (lfn_spec_to_LAllFnSpecs_singleton pc TermPost fnName mfn _ hfn)

theorem CrateFnSpecsCharon.singleton_LAllFnSpecs_dropGlue (pc : ProgCtx T) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    {e : CrateDropGlueEntry T GF Eff pc} (he : e ∈ fnEnv.dropGlues)
    {mfn : Function} (p : MrPlace) (a : e.H.HiTy) (Ψ : Unit → IProp GF)
    (hfn : pc.env.prog.functions.get e.fnName = some mfn) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      LAllFnSpecs pc TermPost
        (singletonFnSpec e.fnName (dropGlueFnSpec pc MSpecs TermPost e.H e.metaKind p a Ψ)) :=
  (CrateFnSpecsCharon.lookup_dropGlue pc tbl TermPost MSpecs krate fnEnv he p a Ψ hfn).trans
    (lfn_spec_to_LAllFnSpecs_singleton pc TermPost e.fnName mfn _ hfn)

theorem CrateFnSpecsCharon.singleton_LAllFnSpecs_shallowBoxDrop (pc : ProgCtx T) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    {e : CrateShallowBoxDropEntry} (he : e ∈ fnEnv.shallowBoxDrops)
    {mfn : Function} (p_b : MrPlace)
    (hfn : pc.env.prog.functions.get e.fnName = some mfn) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      LAllFnSpecs pc TermPost
        (singletonFnSpec e.fnName (shallowBoxDropFnSpec pc e.boxPointee e.boxTy e.innerTy p_b)) :=
  (CrateFnSpecsCharon.lookup_shallowBoxDrop pc tbl TermPost MSpecs krate fnEnv he p_b hfn).trans
    (lfn_spec_to_LAllFnSpecs_singleton pc TermPost e.fnName mfn _ hfn)

/-- Proof-carrying external function verification contract (`Plan §6.1`), defined
    cleanly after `CrateFnSpecsCharon` over a fixed `fnEnv : CrateFnEnv`. -/
structure ExternFunCharon (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate) : Type 2 where
  funId     : MiniRust.LLBC.FunDeclId
  fd        : MiniRust.LLBC.FunDecl
  hfind     : krate.funDecls[funId]? = some (some fd)
  adtMap    : AdtCarrierMap := fun _ _ _ => none
  aliasFuel : Nat := 64
  l1Env     : CrateL1Env Eff krate fd adtMap aliasFuel := {}
  info      : InferredSigSlots
  hinf      : inferSigSlots? krate aliasFuel fd = some info
  pureShrOk : Bool := true
  fModel    : PolyFnITreeModel Eff krate fd adtMap aliasFuel
  hSound    :
    sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info),
        ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
          pc.env.prog.functions.get fnName = some mfn⌝ -∗
        lfn_wp pc TermPost mfn
          (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf fModel binds hadt fnEnv.opaqueSpec)

def ExternFunCharon.toEntry {pc : ProgCtx T} {sglob : StaticGlobalEnv T GF Eff pc}
    {tbl : MonoTables} {TermPost : TerminationInfo → IProp GF}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {krate : Crate}
    {fnEnv : CrateFnEnv T GF Eff pc krate}
    (ext : ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv) :
    CratePolyFnEntry Eff krate where
  funId     := ext.funId
  fd        := ext.fd
  hfind     := ext.hfind
  adtMap    := ext.adtMap
  aliasFuel := ext.aliasFuel
  l1Env     := ext.l1Env
  info      := ext.info
  hinf      := ext.hinf
  fModel    := ext.fModel

/-- Default `PolyTyCtx` constructed from `ValidHiInst`'s type/const/layout/dict fields and `adtMap`. -/
def ValidHiInst.stdCtx {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) :
    PolyTyCtx Eff krate fd where
  tyCarriers := hvalid.tyCarriers
  constVals  := hvalid.constVals
  layouts    := hvalid.layouts
  dicts      := hvalid.dicts
  adtMap     := adtMap
  aliasFuel  := aliasFuel
  adtCodec   := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts
  copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts

/-- Body-level oracle soundness tying a caller's `CalleeSpecTable` (`dropOracle` + `callOracle`)
    under instantiation `hvalid` to concrete compiled entries in `fnEnv : CrateFnEnv` (`CrateFnSpecsCharon`),
    explicitly linking `fnPtr` → `(fnName, mk)` in `dropSound` and `fnOp` → `mfn` + `callModel` via
    `aeneasSigFnSpec` in `callSound` across `safeFns`, `externFns`, `mode2Fns`, and trait-clause calls (`[P1-5]`). -/
structure CalleeSpecsSound
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (pc : ProgCtx T) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel) : Type 2 where
  hstd : hvalid.ctx = hvalid.stdCtx
  dropCalleeResolvesTo : FnPtr → SymTy → FnName → PointerMetaKind → Prop
  callResolvesTo : FnOperand → FnName → Prop
  dropSound :
    ∀ (fnPtr : FnPtr) (τ : SymTy) (H : HiTyRel T GF Eff pc) (hres : hvalid.env.resolve? τ = some H),
      if (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr τ then
        HiPureDrop H
      else
        ∀ (fnName : FnName) (mk : PointerMetaKind) (mfn : Function),
          dropCalleeResolvesTo fnPtr τ fnName mk →
          pc.env.prog.functions.get fnName = some mfn →
          ∃ e ∈ fnEnv.dropGlues,
            e.fnName = fnName ∧ e.H = H ∧ e.metaKind = mk ∧
            ∀ (a_l1 : hvalid.ctx.carrier τ) (a_hi : H.HiTy),
              hvalid.bridge.rel τ H hres a_l1 a_hi →
              (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
                (layouts := hvalid.layouts) (dicts := hvalid.dicts)
                (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
                (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).dropItree fnPtr τ
                (cast (by rw [hstd]; rfl) a_l1) = H.dropItree a_hi
  callSound :
    ∀ (fnOp : FnOperand) (entry : CallSpecEntry Eff krate hvalid.stdCtx)
      (fnName : FnName) (mfn : Function),
      callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts) fnOp = some entry →
      isShallowBoxDropCall krate fnOp = false →
      callResolvesTo fnOp fnName →
      pc.env.prog.functions.get fnName = some mfn →
      ∀ (binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx entry.info),
        CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
          lfn_spec pc TermPost mfn
            (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hstd ▸ hvalid.bridge) MSpecs TermPost entry.info
              (fun a_args =>
                cast (by
                  simp only [CallSpecResult, entry.hsigOut])
                  (entry.callModel (cast (by simp [entry.hsigIn]) a_args)))
              binds fnEnv.opaqueSpec)
  shallowBoxDropSound :
    ∀ (boxPointee : PointeeInfo) (boxTy innerTy : _root_.MiniRust.Ty),
      ∃ (e : CrateShallowBoxDropEntry) (mfn : Function),
        e ∈ fnEnv.shallowBoxDrops ∧
        e.boxPointee = boxPointee ∧ e.boxTy = boxTy ∧ e.innerTy = innerTy ∧
        pc.env.prog.functions.get e.fnName = some mfn

end CrateFnEnvAndCharonSpecs

/-! ## Section 4: Silent Kernel Sanity Canaries (`private example`) -/

section SanityCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} (pc : ProgCtx T) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate) :
    Persistent (PROP := IProp GF) (CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv) := inferInstance

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} (pc : ProgCtx T) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (H : HiTyRel T GF Eff pc) [HiPureDrop H]
    (_mk : PointerMetaKind) (_p : MrPlace) (a : H.HiTy) (γt : LLBCThreadId) (Ψ : Unit → IProp GF) :
    Ψ () ⊢@{IProp GF} wpWith (MSpecs γt) ⊤ TermPost (H.dropItree a) Ψ :=
  dropGlueFnSpec_pureDrop_wpWith MSpecs TermPost H γt a Ψ

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} (pc : ProgCtx T) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    {e : CrateDropGlueEntry T GF Eff pc} (he : e ∈ fnEnv.dropGlues)
    {mfn : Function} (p : MrPlace) (a : e.H.HiTy) (Ψ : Unit → IProp GF)
    (hfn : pc.env.prog.functions.get e.fnName = some mfn) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      LAllFnSpecs pc TermPost (singletonFnSpec e.fnName (dropGlueFnSpec pc MSpecs TermPost e.H e.metaKind p a Ψ)) :=
  CrateFnSpecsCharon.singleton_LAllFnSpecs_dropGlue pc tbl TermPost MSpecs krate fnEnv he p a Ψ hfn

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {krate : Crate} (pc : ProgCtx T) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate) {e : CratePolyFnEntry Eff krate} (he : e ∈ fnEnv.safeFns)
    (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env) (hadt : hvalid.ctx.adtMap = e.adtMap)
    {fnName : FnName} {mfn : Function} (binds : AeneasCallBinds T GF Eff pc hvalid.ctx e.info)
    (hkey : tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName)
    (hfn : pc.env.prog.functions.get fnName = some mfn) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      LAllFnSpecs pc TermPost (singletonFnSpec fnName (aeneasPolyFnSpec MSpecs TermPost hvalid e.info e.hinf e.fModel binds hadt fnEnv.opaqueSpec)) :=
  CrateFnSpecsCharon.singleton_LAllFnSpecs_safe pc tbl TermPost MSpecs krate fnEnv he hvalid binds hkey hfn hadt

/-- Canary 1 (`.Sized` & `.Slice` `PlaceInboundsFor`): verifies `PlaceInboundsFor_sized` / `_slice` + `SizedPlaceAddrBounds`. -/
private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H : HiTyRel T GF Eff pc) (p : MrPlace) (elemSz : Size) (elemAl : Align)
    (hlay : H.semInterp.resolvedTy.ty.layout? T = some (.Slice elemSz elemAl)) :
    PlaceInboundsFor H p =
      iprop(⌜elemAl.isAligned p.ptr.thin_pointer.addr = true⌝ ∗ SlicePlaceInbounds T p elemSz) :=
  PlaceInboundsFor_slice hlay

/-- Canary 2 (`[P1-1]` Nested `&'0 (&'1 u32)`): verifies `popCallValBinds` pops both
    `compoundShrBinds (.free 0)` and `shrBinds (.free 1)` cleanly. -/
private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (b_a : CompoundShrPlaceBind T) (b_b : ShrPlaceBind T GF Eff pc) :
    let u32Ty : SymTy := .scalar (.Integer (.Unsigned .U32))
    let τ_nested : SymTy := .ref (.free 0) (.ref (.free 1) u32Ty .Shared) .Shared
    let cur₀ : CallBindCursor T GF Eff pc :=
      { compoundShrBinds := fun r => if r == .free 0 then [b_a] else []
        shrBinds         := fun r => if r == .free 1 then [b_b] else [] }
    (popCallValBinds false τ_nested cur₀).1 = true ∧
      ∀ ρ, (popCallValBinds false τ_nested cur₀).2.shrBinds ρ = [] ∧
           (popCallValBinds false τ_nested cur₀).2.compoundShrBinds ρ = [] := by
  dsimp only
  have h1 : (SymTy.ref (.free 0) (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared) .Shared).hasBorrows = true := by
    simp [SymTy.hasBorrows]
  have h2 : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared).hasBorrows = true := by
    simp [SymTy.hasBorrows]
  have h3 : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared).canUnfoldShared = true := by
    simp [SymTy.canUnfoldShared]
  have h4 : (SymTy.scalar (.Integer (.Unsigned .U32))).hasBorrows = false := by
    simp [SymTy.hasBorrows]
  have hb0 : (SymTy.ref (.free 0) (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared) .Shared).hasBoxTop = false := by simp [SymTy.hasBoxTop]
  have hb1 : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared).hasBoxTop = false := by simp [SymTy.hasBoxTop]
  have hne : (RegionVar.free 0 != RegionVar.erased) = true := rfl
  rw [popCallValBinds.eq_def]
  simp only [h1, hb0, Option.isSome_none, Bool.false_and, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, h2, h3, hne, Bool.and_self, popCallCompoundShrBind, beq_self_eq_true]
  rw [popCallValBinds.eq_def]
  simp only [h2, hb1, Option.isSome_some, Bool.and_false, Bool.not_false, Bool.not_true, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte, h4, popCallShrBind, beq_self_eq_true, _root_.true_and]
  intro ρ; split <;> simp_all

/-- Canary 3 (`[P1-2]` Borrow-bearing `struct MutWrap<'0>(&'0 mut u32)`): verifies
    `OwnProjAdtSlotsExact` unpacks `MutWrap<'0>` into `OwnMutBindPlace` (not `emp`)! -/
private example {krate : Crate} {fd : FunDecl} {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (id : TypeDeclId) (b_p : MutPlaceBind T GF Eff pc)
    (a_slot : ctx.carrier (.adt id [.erased] [] [] []))
    (a_u32 : ctx.carrier (.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut))
    (hf : structFieldSymTys? env.krate id [.free 0] [] [] [] =
      some [.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut])
    (hunp : ctx.adtCodec.unpackStruct? id [.free 0] [] [] []
      [.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut]
      (cast (ctx.carrier_eq_of_eraseSlotTy_eq (by simp [SymTy.eraseSlotTy] :
        (SymTy.adt id [.erased] [] [] []).eraseSlotTy =
        (SymTy.adt id [.free 0] [] [] []).eraseSlotTy)) a_slot) = some a_u32) :
    OwnProjAdtSlotsExact env ctx bridge OpaqueBorrowAdtSpec.empty γt (.free 0)
      [.adt id [.free 0] [] [] []] [[b_p]] [⟨.adt id [.erased] [] [] [], a_slot⟩] =
      iprop((OwnMutBindPlace env ctx bridge γt b_p (.scalar (.Integer (.Unsigned .U32)))
          (cast (ctx.carrier_ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut) a_u32) ∗ emp) ∗ emp) := by
  have hbor_adt : (SymTy.adt id [.free 0] [] [] []).hasBorrows = true := by simp [SymTy.hasBorrows]
  have hbor_ref : (SymTy.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut).hasBorrows = true := by
    simp [SymTy.hasBorrows]
  have hbor_u32 : (SymTy.scalar (.Integer (.Unsigned .U32))).hasBorrows = false := by
    simp [SymTy.hasBorrows]
  have her : (SymTy.adt id [.erased] [] [] []).eraseSlotTy = (SymTy.adt id [.free 0] [] [] []).eraseSlotTy := by
    simp [SymTy.eraseSlotTy]
  dsimp only [OwnProjAdtSlotsExact, OpaqueBorrowAdtSpec.empty]
  rw [dite_eq_left her]
  rw [extractProjAdtMutSlotsAt.eq_def]
  simp only [hbor_adt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hf, hunp]
  rw [extractProjAdtMutSlotsAtList.eq_def]
  simp only [unpackRightProd, ↓reduceDIte]
  rw [extractProjAdtMutSlotsAt.eq_def]
  simp only [hbor_ref, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
    reduceCtorEq, beq_self_eq_true, hbor_u32, Bool.not_false]
  rw [extractProjAdtMutSlotsAtList.eq_def]
  dsimp only [List.append_nil, OwnMutBindSlotsExact]
  rfl

/-- Canary 4 (`[P1-4b]` + `[P1-5]`): verifies positional index `k : Nat` on `DagWirePreds`
    distinguishes two same-typed wire slots `[s, s]`, and `symTy_eq_slice_of_eraseSlotTy_eq_hasBorrows_false`
    rules out `.ref ρ (.slice (.typeVar 0)) .Mut`. -/
private example {krate : Crate} {fd : FunDecl} {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (ctx : PolyTyCtx Eff krate fd) (P₀ P₁ : ctx.carrier (.typeVar 0) → IProp GF)
    (t : SymTy) (hb : t.hasBorrows = false)
    (her : t.eraseSlotTy = (SymTy.slice (.typeVar 0)).eraseSlotTy) :
    let wp : DagWirePreds T GF Eff pc ctx :=
      { mainInWire := fun _ k τ a =>
          if h : τ = .typeVar 0 then
            if k == 0 then P₀ (cast (congrArg ctx.carrier h) a)
            else P₁ (cast (congrArg ctx.carrier h) a)
          else iprop(emp) }
    t = .slice (.typeVar 0) ∧
      ∀ (a₀ a₁ : ctx.carrier (.typeVar 0)),
        wp.mainInWire (.free 2) 0 (.typeVar 0) a₀ = P₀ a₀ ∧
        wp.mainInWire (.free 2) 1 (.typeVar 0) a₁ = P₁ a₁ := by
  refine ⟨?_, fun a₀ a₁ => ⟨by simp, by simp⟩⟩
  obtain ⟨e, rfl, hbe, here⟩ :=
    symTy_eq_slice_of_eraseSlotTy_eq_hasBorrows_false hb (by simpa [SymTy.eraseSlotTy] using her)
  rw [symTy_eq_typeVar_of_eraseSlotTy_eq_hasBorrows_false hbe here]

/-- Canary 5 (`[P1-1]` Shared `Box` under `&'a`): verifies `popCallValBinds` unfolds
    `&'0 Box<&'1 u32>` via `underShr = some (.free 0)` and `compoundShrPlaceBindRes` holds fractional heap resources. -/
private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (b_a : CompoundShrPlaceBind T) (bid : AllocId) (sz : Size) (al : Align) (p_box : MrPlace)
    (ℓ_box : LLBC.Loan) (q : Qp) (mv_bx : MrValue) (ty_bx : _root_.MiniRust.Ty) (b_b : ShrPlaceBind T GF Eff pc) :
    let u32Ty : SymTy := .scalar (.Integer (.Unsigned .U32))
    let b_box : CompoundShrPlaceBind T :=
      { innerTy := .ref (.free 1) u32Ty .Shared, place := p_box, loan := ℓ_box,
        q := q, mv_in := mv_bx, ty_in := ty_bx, boxHeap? := some (bid, sz, al) }
    let τ_box : SymTy := .ref (.free 0) (.box (.ref (.free 1) u32Ty .Shared)) .Shared
    let cur₀ : CallBindCursor T GF Eff pc :=
      { compoundShrBinds := fun r => if r == .free 0 then [b_a, b_box] else []
        shrBinds         := fun r => if r == .free 1 then [b_b] else [] }
    (popCallValBinds false τ_box cur₀).1 = true ∧
      (∀ ρ, (popCallValBinds false τ_box cur₀).2.shrBinds ρ = [] ∧
            (popCallValBinds false τ_box cur₀).2.compoundShrBinds ρ = []) ∧
      (iprop(alloc_info (T := T) bid .Heap p_box.ptr.thin_pointer.addr sz al ∗
        (if sz.bytesNat = 0 then alloc_alive (T := T) bid .Heap sz (.own q) else emp) ∗
        live_place_pts T pc.env p_box (.own q) mv_bx ty_bx) ⊢@{IProp GF}
        compoundShrPlaceBindRes pc b_box) := by
  dsimp only
  have h1 : (SymTy.ref (.free 0) (.box (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared)) .Shared).hasBorrows = true := by simp [SymTy.hasBorrows]
  have h2 : (SymTy.box (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared)).hasBorrows = true := by simp [SymTy.hasBorrows]
  have h3 : (SymTy.box (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared)).canUnfoldShared = true := by simp [SymTy.canUnfoldShared]
  have h4 : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared).hasBorrows = true := by simp [SymTy.hasBorrows]
  have h5 : (SymTy.scalar (.Integer (.Unsigned .U32))).hasBorrows = false := by simp [SymTy.hasBorrows]
  have hb0 : (SymTy.ref (.free 0) (.box (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared)) .Shared).hasBoxTop = false := by simp [SymTy.hasBoxTop]
  have hb : (SymTy.box (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared)).hasBoxTop = true := by simp [SymTy.hasBoxTop]
  have hb1 : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared).hasBoxTop = false := by simp [SymTy.hasBoxTop]
  have hne : (RegionVar.free 0 != RegionVar.erased) = true := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [popCallValBinds.eq_def]
    simp only [h1, hb0, Option.isSome_none, Bool.false_and, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, h2, h3, hne, Bool.and_self, popCallCompoundShrBind, beq_self_eq_true]
    rw [popCallValBinds.eq_def]
    simp only [h2, hb, Option.isSome_some, Bool.true_and, Bool.not_true, ↓reduceIte,
      popCallCompoundShrBind, beq_self_eq_true]
    rw [popCallValBinds.eq_def]
    simp only [h4, hb1, Option.isSome_some, Bool.and_false, Bool.not_false, Bool.not_true, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, h5, popCallShrBind, beq_self_eq_true]
  · intro ρ
    rw [popCallValBinds.eq_def]
    simp only [h1, hb0, Option.isSome_none, Bool.false_and, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, h2, h3, hne, Bool.and_self, popCallCompoundShrBind, beq_self_eq_true]
    rw [popCallValBinds.eq_def]
    simp only [h2, hb, Option.isSome_some, Bool.true_and, Bool.not_true, ↓reduceIte,
      popCallCompoundShrBind, beq_self_eq_true]
    rw [popCallValBinds.eq_def]
    simp only [h4, hb1, Option.isSome_some, Bool.and_false, Bool.not_false, Bool.not_true, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, h5, popCallShrBind, beq_self_eq_true]
    split <;> simp_all
  · unfold compoundShrPlaceBindRes; exact .rfl

/-- Canary 6 (`[P1-2]` + `[P2-1]`): verifies `OwnMutBindPlace` on `&'0 mut MutWrap<'1>`
    unfolds transparently into satisfiable inner `ownHiPlace` + indexed `mutNestedTicket ... 0`. -/
private example {krate : Crate} {fd : FunDecl} {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (id : TypeDeclId) (H_in H_u32 : HiTyRel T GF Eff pc) (thl : TupleHeadLayout)
    (hres_u32 : env.resolve? (.scalar (.Integer (.Unsigned .U32))) = some H_u32)
    (hnone_adt : env.resolve? (.adt id [.free 1] [] [] []) = none)
    (hf : structFieldSymTys? env.krate id [.free 1] [] [] [] = some [.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut])
    (p_outer p_inner : MrPlace) (ℓ_outer : LLBC.Loan) (v_inner : LLBCVal) (a_hi : H_u32.HiTy)
    (a_slot : ctx.carrier (.adt id [.erased] [] [] []))
    (a_u32 : ctx.carrier (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut))
    (hunp : ctx.adtCodec.unpackStruct? id [.free 1] [] [] [] [.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut]
      (cast (ctx.carrier_eq_of_eraseSlotTy_eq (by simp [SymTy.eraseSlotTy] :
        (SymTy.adt id [.erased] [] [] []).eraseSlotTy = (SymTy.adt id [.free 1] [] [] []).eraseSlotTy)) a_slot) = some a_u32)
    (hal_out : p_outer.aligned = true) (hal_in : p_inner.aligned = true)
    (hrel : bridge.rel (.scalar (.Integer (.Unsigned .U32))) H_u32 hres_u32
      (cast (ctx.carrier_ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut) a_u32) a_hi)
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF) :
    let ty_wrap : _root_.MiniRust.Ty := .Tuple [(⟨0⟩, .Ptr (.Ref .Mutable H_u32.semInterp.resolvedTy.pointee))] thl none
    let b : MutPlaceBind T GF Eff pc :=
      { innerTy := .adt id [.free 1] [] [] [], H_in := H_in, place := p_outer, loan := ℓ_outer, ty_mr := ty_wrap }
    iprop((ℓ_outer ↦addr p_outer) ∗ live_place_pts T pc.env p_outer (.own 1) (.Tuple [.Ptr p_inner.ptr]) ty_wrap ∗
      PlaceInboundsForTy T ty_wrap p_outer ∗ H_u32.ownHiPlace γt p_inner a_hi v_inner ∗
      PlaceInboundsFor H_u32 p_inner ∗ mutNestedTicket (.free 1) ℓ_outer 0 p_inner) ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b (.adt id [.erased] [] [] []) a_slot (mutNestedTicket := mutNestedTicket) := by
  iintro ⟨#Haddr, Hpts, #Hinb_out, Hown_in, #Hinb_in, Htk⟩
  unfold OwnMutBindPlace; dsimp only; split
  · rename_i _ hx; rw [hnone_adt] at hx; cases hx
  · have her : (SymTy.adt id [.erased] [] [] []).eraseSlotTy = (SymTy.adt id [.free 1] [] [] []).eraseSlotTy := by simp [SymTy.eraseSlotTy]
    rw [dite_eq_left her]
    iexists (.Tuple [.Ptr p_inner.ptr])
    isplitr; · ipureintro; exact hal_out
    isplitr; · iexact Haddr
    isplitl [Hpts]; · iexact Hpts
    isplitr; · iexact Hinb_out
    have hbor_adt : (SymTy.adt id [.free 1] [] [] []).hasBorrows = true := by simp [SymTy.hasBorrows]
    have hbor_ref : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut).hasBorrows = true := by simp [SymTy.hasBorrows]
    have hbor_u32 : (SymTy.scalar (.Integer (.Unsigned .U32))).hasBorrows = false := by simp [SymTy.hasBorrows]
    rw [ownNestedMutTargetValCore.eq_def]
    simp only [hbor_adt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OpaqueBorrowAdtSpec.empty,
      hf, hunp, mrTupleParts?, List.length_cons, List.length_nil, beq_self_eq_true, List.map_cons,
      List.map_nil, List.zip_cons_cons, List.zip_nil_left, ↓reduceDIte, unpackRightProd]
    rw [ownNestedMutTargetValCoreList.eq_def]; simp only [↓reduceDIte]
    isplitl [Hown_in Htk]
    · rw [ownNestedMutTargetValCore.eq_def]
      simp only [hbor_ref, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
        reduceCtorEq, hbor_u32, Bool.not_false]
      split
      · rename_i H_x hx; rw [hres_u32] at hx; cases hx
        iexists p_inner, v_inner, a_hi; isplitr; · ipureintro; exact ⟨rfl, rfl, hal_in, hrel⟩
        iframe Hown_in Htk Hinb_in
      · rename_i hx; rw [hres_u32] at hx; cases hx
    · rw [ownNestedMutTargetValCoreList.eq_def]; itrivial

/-- Canary 7 (`[P1-2]` + `[P2-1]`): `&'0 mut (&'1 mut u32, &'1 mut u32)` indexes `0` and `1` distinctly. -/
private example {krate : Crate} {fd : FunDecl} {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (H_in H_u32 : HiTyRel T GF Eff pc) (thl : TupleHeadLayout)
    (hres_u32 : env.resolve? (.scalar (.Integer (.Unsigned .U32))) = some H_u32)
    (hnone_tup : env.resolve? (.tuple [.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut,
      .ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut]) = none)
    (p_out p₀ p₁ : MrPlace) (ℓ_out : LLBC.Loan) (v₀ v₁ : LLBCVal) (a₀ a₁ : H_u32.HiTy)
    (a_slot : ctx.carrier (.tuple [.scalar (.Integer (.Unsigned .U32)), .scalar (.Integer (.Unsigned .U32))]))
    (hal_out : p_out.aligned = true) (hal₀ : p₀.aligned = true) (hal₁ : p₁.aligned = true)
    (hrel₀ : bridge.rel (.scalar (.Integer (.Unsigned .U32))) H_u32 hres_u32
      (cast (ctx.carrier_ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut)
        (cast (ctx.carrier_tuple [.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut,
          .ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut]) (cast (by simp) a_slot)).1) a₀)
    (hrel₁ : bridge.rel (.scalar (.Integer (.Unsigned .U32))) H_u32 hres_u32
      (cast (ctx.carrier_ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut)
        (cast (ctx.carrier_tuple [.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut,
          .ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut]) (cast (by simp) a_slot)).2) a₁)
    (tk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF) :
    let u32Ty : SymTy := .scalar (.Integer (.Unsigned .U32))
    let rTy := _root_.MiniRust.Ty.Ptr (.Ref .Mutable H_u32.semInterp.resolvedTy.pointee)
    let ty_tup : _root_.MiniRust.Ty := .Tuple [(⟨0⟩, rTy), (⟨8⟩, rTy)] thl none
    let b : MutPlaceBind T GF Eff pc := { innerTy := .tuple [.ref (.free 1) u32Ty .Mut, .ref (.free 1) u32Ty .Mut], H_in := H_in, place := p_out, loan := ℓ_out, ty_mr := ty_tup }
    iprop((ℓ_out ↦addr p_out) ∗ live_place_pts T pc.env p_out (.own 1) (.Tuple [.Ptr p₀.ptr, .Ptr p₁.ptr]) ty_tup ∗
      PlaceInboundsForTy T ty_tup p_out ∗ H_u32.ownHiPlace γt p₀ a₀ v₀ ∗ PlaceInboundsFor H_u32 p₀ ∗ tk (.free 1) ℓ_out 0 p₀ ∗
      H_u32.ownHiPlace γt p₁ a₁ v₁ ∗ PlaceInboundsFor H_u32 p₁ ∗ tk (.free 1) ℓ_out 1 p₁) ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b (.tuple [u32Ty, u32Ty]) a_slot (mutNestedTicket := tk) := by
  iintro ⟨#Haddr, Hpts, #Hinb, H₀, #Hb₀, Ht₀, H₁, #Hb₁, Ht₁⟩
  unfold OwnMutBindPlace; dsimp only; split
  · rename_i _ hx; rw [hnone_tup] at hx; cases hx
  · have her : (SymTy.tuple [.scalar (.Integer (.Unsigned .U32)), .scalar (.Integer (.Unsigned .U32))]).eraseSlotTy =
        (SymTy.tuple [.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut, .ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut]).eraseSlotTy := by simp [SymTy.eraseSlotTy]
    rw [dite_eq_left her]
    iexists (.Tuple [.Ptr p₀.ptr, .Ptr p₁.ptr])
    isplitr; · ipureintro; exact hal_out
    isplitr; · iexact Haddr
    isplitl [Hpts]; · iexact Hpts
    isplitr; · iexact Hinb
    have hbt : (SymTy.tuple [.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut, .ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut]).hasBorrows = true := by simp [SymTy.hasBorrows]
    have hbr : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut).hasBorrows = true := by simp [SymTy.hasBorrows]
    have hbu : (SymTy.scalar (.Integer (.Unsigned .U32))).hasBorrows = false := by simp [SymTy.hasBorrows]
    have h_unp : ∀ (p : ctx.carrier (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut) ×
          ctx.carrier (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut)),
        unpackRightProd ctx [.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut,
          .ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut] p = [⟨_, p.1⟩, ⟨_, p.2⟩] := fun _ => rfl
    rw [ownNestedMutTargetValCore.eq_def]
    simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mrTupleParts?, List.length_cons, List.length_nil,
      beq_self_eq_true, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left, ↓reduceDIte]
    rw [h_unp, ownNestedMutTargetValCoreList.eq_def]; simp only [↓reduceDIte]
    isplitl [H₀ Ht₀]
    · rw [ownNestedMutTargetValCore.eq_def]
      simp only [hbr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq, hbu, Bool.not_false]
      split
      · rename_i _ hx; rw [hres_u32] at hx; cases hx
        iexists p₀, v₀, a₀; isplitr; · ipureintro; exact ⟨rfl, rfl, hal₀, hrel₀⟩
        iframe H₀ Ht₀ Hb₀
      · rename_i hx; rw [hres_u32] at hx; cases hx
    · rw [countNestedMutLeaves.eq_def]
      simp only [hbr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbu, Bool.not_false]
      rw [ownNestedMutTargetValCoreList.eq_def]; simp only [↓reduceDIte]
      isplitl [H₁ Ht₁]
      · rw [ownNestedMutTargetValCore.eq_def]
        simp only [hbr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq, hbu, Bool.not_false]
        split
        · rename_i _ hx; rw [hres_u32] at hx; cases hx
          iexists p₁, v₁, a₁; isplitr; · ipureintro; exact ⟨rfl, rfl, hal₁, hrel₁⟩
          iframe H₁ Ht₁ Hb₁
        · rename_i hx; rw [hres_u32] at hx; cases hx
      · rw [ownNestedMutTargetValCoreList.eq_def]; itrivial

/-- Canary 8 (`[P1-1]` + `[P1-2]`): `SymTy.hasBoxTop` on a nested tuple & 3-level `&'0 mut (&'1 mut (&'2 mut u32))` on `OwnPipeLeafSlot`. -/
private example {krate : Crate} {fd : FunDecl} {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (H_pt H_u32 : HiTyRel T GF Eff pc) (hres_u32 : env.resolve? (.scalar (.Integer (.Unsigned .U32))) = some H_u32)
    (p₁ p₂ : MrPlace) (ℓ_sub : LLBC.Loan) (v₂ : LLBCVal) (a_hi : H_u32.HiTy) (a_slot : ctx.carrier (.scalar (.Integer (.Unsigned .U32))))
    (hal₁ : p₁.aligned = true) (hal₂ : p₂.aligned = true) (hpt_ty : H_pt.semInterp.resolvedTy.ty = .Ptr (.Ref .Mutable H_u32.semInterp.resolvedTy.pointee))
    (hrel : bridge.rel (.scalar (.Integer (.Unsigned .U32))) H_u32 hres_u32
      (cast (ctx.carrier_ref (.free 2) (.scalar (.Integer (.Unsigned .U32))) .Mut)
        (cast (ctx.carrier_eq_of_eraseSlotTy_eq (by simp)) a_slot)) a_hi)
    (tk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF) :
    let u32Ty : SymTy := .scalar (.Integer (.Unsigned .U32))
    let u64Ty : SymTy := .scalar (.Integer (.Unsigned .U64))
    (SymTy.tuple [.ref (.free 1) u32Ty .Shared, .tuple [.box u64Ty, u32Ty]]).hasBoxTop = true ∧
      (iprop(live_place_pts T pc.env p₁ (.own 1) (.Ptr p₂.ptr) (.Ptr (.Ref .Mutable H_u32.semInterp.resolvedTy.pointee)) ∗
        PlaceInboundsFor H_pt p₁ ∗ tk (.free 1) ℓ_sub 0 p₁ ∗ H_u32.ownHiPlace γt p₂ a_hi v₂ ∗
        PlaceInboundsFor H_u32 p₂ ∗ tk (.free 2) ℓ_sub 0 p₂) ⊢@{IProp GF}
        OwnPipeLeafSlot env ctx bridge γt (tk (.free 1) ℓ_sub 0) (.ref (.free 2) u32Ty .Mut) u32Ty a_slot
          OpaqueBorrowAdtSpec.empty (fun _ => []) tk ℓ_sub) := by
  refine ⟨by simp [SymTy.hasBoxTop], ?_⟩
  iintro ⟨Hpts₁, #Hinb₁, Htk₁, Hown₂, #Hinb₂, Htk₂⟩
  have hb_in : (SymTy.ref (.free 2) (.scalar (.Integer (.Unsigned .U32))) .Mut).hasBorrows = true := by simp [SymTy.hasBorrows]
  have hb_u32 : (SymTy.scalar (.Integer (.Unsigned .U32))).hasBorrows = false := by simp [SymTy.hasBorrows]
  have her : (SymTy.scalar (.Integer (.Unsigned .U32))).eraseSlotTy = (SymTy.ref (.free 2) (.scalar (.Integer (.Unsigned .U32))) .Mut).eraseSlotTy := by simp
  unfold OwnPipeLeafSlot; simp only [hb_in, Bool.not_true, Bool.false_eq_true, ↓reduceIte, her, ↓reduceDIte]
  iexists p₁, H_pt, (.Ptr p₂.ptr), (.Ptr (.Ref .Mutable H_u32.semInterp.resolvedTy.pointee))
  isplitr; · ipureintro; exact ⟨hal₁, hpt_ty⟩
  isplitl [Hpts₁]; · iexact Hpts₁
  isplitr; · iexact Hinb₁
  isplitl [Htk₁]; · iexact Htk₁
  rw [ownNestedMutTargetValCore.eq_def]
  simp only [hb_in, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq, hb_u32, Bool.not_false]
  split
  · rename_i _ hx; rw [hres_u32] at hx; cases hx
    iexists p₂, v₂, a_hi; isplitr; · ipureintro; exact ⟨rfl, rfl, hal₂, hrel⟩
    iframe Hown₂ Htk₂ Hinb₂
  · rename_i hx; rw [hres_u32] at hx; cases hx

end SanityCanaries

end Aeneas.IrisWP
