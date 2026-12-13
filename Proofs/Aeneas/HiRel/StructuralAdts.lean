/-
  Layer-2 Structural N-Variant Enum `HiTyRel` Combinators (`Aeneas.HiRel.StructuralAdts`).

  Implements Sections 5–6 of `M15` over `SemCtx.empty` (`§3.2`, `§3.6`, `§7.2`), importing
  `Proofs.Aeneas.HiRel.StructuralAdtsArray` (Section 4) and `StructuralAdtsCore` (Sections 0–3).
-/
import Proofs.Aeneas.HiRel.StructuralAdtsArray

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.HiRel

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC

/-! ## Section 5: N-Variant Enum Combinator (`enumHiTyRel`) -/

section EnumHiTyRelSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-! ### Variant Descriptors, Heterogeneous Carrier, & Marker Typeclasses -/

/-- Per-variant Layer-2 descriptor for an enum variant over `FieldHiList`. -/
structure EnumVariantHiSpec (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 1 where
  disc : Int
  fields : FieldHiList T GF Eff pc
  sizedFields : List (Offset × Ty)
  head : TupleHeadLayout
  tagger : SpecMap Offset (IntType × Int)
  fields_tys_eq : sizedFields.map (·.2) = fields.tys

/-- Convert an `EnumVariantHiSpec` into its MiniRust `Variant` layout descriptor. -/
def EnumVariantHiSpec.toVariant (s : EnumVariantHiSpec T GF Eff pc) : Variant :=
  ⟨.Tuple s.sizedFields s.head none, s.tagger⟩

/-- Canonical `SpecMap Int Variant` assembled from a list of `EnumVariantHiSpec`s. -/
def enumSpecMap (vars : List (EnumVariantHiSpec T GF Eff pc)) : SpecMap Int Variant :=
  ⟨vars.map fun s => (s.disc, s.toVariant)⟩

/-- Heterogeneous sum `HiTy` carrier indexed by variant index `vid : Fin vars.length`. -/
abbrev EnumHiCarrier {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (vars : List (EnumVariantHiSpec T GF Eff pc)) : Type :=
  Σ vid : Fin vars.length, (vars[vid]).fields.HiTy

/-- Heterogeneous sum `ShrWit` carrier indexed by variant index `vid : Fin vars.length`. -/
abbrev EnumShrWit {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (vars : List (EnumVariantHiSpec T GF Eff pc)) : Type :=
  Σ vid : Fin vars.length, (vars[vid]).fields.ShrWit

private theorem sa_enum_find?_eq_some_of_nodup {α : Type 1} (key : α → Int) :
    ∀ (xs : List α) (i : Fin xs.length),
      (xs.map key).Nodup →
      xs.find? (fun x => key x == key (xs[i])) = some (xs[i])
  | [], i, _ => Fin.elim0 i
  | x :: xs, ⟨0, _⟩, _ => by simp [List.find?]
  | x :: xs, ⟨j + 1, hj⟩, hnd => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hmem : key (xs[j]'(Nat.lt_of_succ_lt_succ hj)) ≠ key x := by
      intro heq
      exact hnd.1 ⟨xs[j]'(Nat.lt_of_succ_lt_succ hj), List.getElem_mem _, heq⟩
    have hne : (key x == key (xs[j]'(Nat.lt_of_succ_lt_succ hj))) = false :=
      beq_false_of_ne hmem.symm
    change (match key x == key (xs[j]'(Nat.lt_of_succ_lt_succ hj)) with
      | true => some x
      | false => xs.find? (fun y => key y == key (xs[j]'(Nat.lt_of_succ_lt_succ hj)))) =
      some (xs[j]'(Nat.lt_of_succ_lt_succ hj))
    rw [hne]
    exact sa_enum_find?_eq_some_of_nodup key xs ⟨j, Nat.lt_of_succ_lt_succ hj⟩ hnd.2

private theorem sa_enum_find?_idx_eq_of_nodup {α : Type 1} (key : α → Int) :
    ∀ (xs : List α) (i₁ i₂ : Fin xs.length),
      (xs.map key).Nodup → key (xs[i₁]) = key (xs[i₂]) → i₁ = i₂
  | [], i₁, _, _, _ => Fin.elim0 i₁
  | x :: xs, ⟨0, _⟩, ⟨0, _⟩, _, _ => rfl
  | x :: xs, ⟨0, _⟩, ⟨j + 1, hj⟩, hnd, heq => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    exfalso; exact hnd.1 ⟨xs[j]'(Nat.lt_of_succ_lt_succ hj), List.getElem_mem _, heq.symm⟩
  | x :: xs, ⟨j + 1, hj⟩, ⟨0, _⟩, hnd, heq => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    exfalso; exact hnd.1 ⟨xs[j]'(Nat.lt_of_succ_lt_succ hj), List.getElem_mem _, heq⟩
  | x :: xs, ⟨j₁ + 1, hj₁⟩, ⟨j₂ + 1, hj₂⟩, hnd, heq => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := sa_enum_find?_idx_eq_of_nodup key xs ⟨j₁, Nat.lt_of_succ_lt_succ hj₁⟩
      ⟨j₂, Nat.lt_of_succ_lt_succ hj₂⟩ hnd.2 heq
    cases ih; rfl

def enumAllCopyProp : List (EnumVariantHiSpec T GF Eff pc) → Prop
  | [] => True
  | s :: rest => s.fields.AllCopy ∧ enumAllCopyProp rest

class EnumAllCopy (vars : List (EnumVariantHiSpec T GF Eff pc)) : Prop where
  out : enumAllCopyProp vars

instance instEnumAllCopyNil : EnumAllCopy (T := T) (GF := GF) (Eff := Eff) (pc := pc) [] := ⟨trivial⟩
instance instEnumAllCopyCons (s : EnumVariantHiSpec T GF Eff pc)
    (rest : List (EnumVariantHiSpec T GF Eff pc))
    [hc : s.fields.AllCopy] [hr : EnumAllCopy rest] : EnumAllCopy (s :: rest) := ⟨⟨hc, hr.out⟩⟩

theorem EnumAllCopy.get : ∀ {vars : List (EnumVariantHiSpec T GF Eff pc)} [EnumAllCopy vars]
    (vid : Fin vars.length), (vars[vid]).fields.AllCopy
  | [], _, vid => Fin.elim0 vid
  | _ :: _, h, ⟨0, _⟩ => h.out.1
  | _ :: rest, h, ⟨j + 1, hj⟩ =>
    @EnumAllCopy.get (vars := rest) ⟨h.out.2⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩

def enumAllPureDropProp : List (EnumVariantHiSpec T GF Eff pc) → Prop
  | [] => True
  | s :: rest => s.fields.AllPureDrop ∧ enumAllPureDropProp rest

class EnumAllPureDrop (vars : List (EnumVariantHiSpec T GF Eff pc)) : Prop where
  out : enumAllPureDropProp vars

instance instEnumAllPureDropNil : EnumAllPureDrop (T := T) (GF := GF) (Eff := Eff) (pc := pc) [] := ⟨trivial⟩
instance instEnumAllPureDropCons (s : EnumVariantHiSpec T GF Eff pc)
    (rest : List (EnumVariantHiSpec T GF Eff pc))
    [hd : s.fields.AllPureDrop] [hr : EnumAllPureDrop rest] : EnumAllPureDrop (s :: rest) := ⟨⟨hd, hr.out⟩⟩

theorem EnumAllPureDrop.get : ∀ {vars : List (EnumVariantHiSpec T GF Eff pc)} [EnumAllPureDrop vars]
    (vid : Fin vars.length), (vars[vid]).fields.AllPureDrop
  | [], _, vid => Fin.elim0 vid
  | _ :: _, h, ⟨0, _⟩ => h.out.1
  | _ :: rest, h, ⟨j + 1, hj⟩ =>
    @EnumAllPureDrop.get (vars := rest) ⟨h.out.2⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩

def enumAllSendProp : List (EnumVariantHiSpec T GF Eff pc) → Prop
  | [] => True
  | s :: rest => s.fields.AllSend ∧ enumAllSendProp rest

class EnumAllSend (vars : List (EnumVariantHiSpec T GF Eff pc)) : Prop where
  out : enumAllSendProp vars

instance instEnumAllSendNil : EnumAllSend (T := T) (GF := GF) (Eff := Eff) (pc := pc) [] := ⟨trivial⟩
instance instEnumAllSendCons (s : EnumVariantHiSpec T GF Eff pc)
    (rest : List (EnumVariantHiSpec T GF Eff pc))
    [hs : s.fields.AllSend] [hr : EnumAllSend rest] : EnumAllSend (s :: rest) := ⟨⟨hs, hr.out⟩⟩

theorem EnumAllSend.get : ∀ {vars : List (EnumVariantHiSpec T GF Eff pc)} [EnumAllSend vars]
    (vid : Fin vars.length), (vars[vid]).fields.AllSend
  | [], _, vid => Fin.elim0 vid
  | _ :: _, h, ⟨0, _⟩ => h.out.1
  | _ :: rest, h, ⟨j + 1, hj⟩ =>
    @EnumAllSend.get (vars := rest) ⟨h.out.2⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩

def enumAllSyncProp : List (EnumVariantHiSpec T GF Eff pc) → Prop
  | [] => True
  | s :: rest => s.fields.AllSync ∧ enumAllSyncProp rest

class EnumAllSync (vars : List (EnumVariantHiSpec T GF Eff pc)) : Prop where
  out : enumAllSyncProp vars

instance instEnumAllSyncNil : EnumAllSync (T := T) (GF := GF) (Eff := Eff) (pc := pc) [] := ⟨trivial⟩
instance instEnumAllSyncCons (s : EnumVariantHiSpec T GF Eff pc)
    (rest : List (EnumVariantHiSpec T GF Eff pc))
    [hs : s.fields.AllSync] [hr : EnumAllSync rest] : EnumAllSync (s :: rest) := ⟨⟨hs, hr.out⟩⟩

theorem EnumAllSync.get : ∀ {vars : List (EnumVariantHiSpec T GF Eff pc)} [EnumAllSync vars]
    (vid : Fin vars.length), (vars[vid]).fields.AllSync
  | [], _, vid => Fin.elim0 vid
  | _ :: _, h, ⟨0, _⟩ => h.out.1
  | _ :: rest, h, ⟨j + 1, hj⟩ =>
    @EnumAllSync.get (vars := rest) ⟨h.out.2⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩

def enumAllAgreeProp : List (EnumVariantHiSpec T GF Eff pc) → Prop
  | [] => True
  | s :: rest => s.fields.AllAgree ∧ enumAllAgreeProp rest

class EnumAllAgree (vars : List (EnumVariantHiSpec T GF Eff pc)) : Prop where
  out : enumAllAgreeProp vars

instance instEnumAllAgreeNil : EnumAllAgree (T := T) (GF := GF) (Eff := Eff) (pc := pc) [] := ⟨trivial⟩
instance instEnumAllAgreeCons (s : EnumVariantHiSpec T GF Eff pc)
    (rest : List (EnumVariantHiSpec T GF Eff pc))
    [ha : s.fields.AllAgree] [hr : EnumAllAgree rest] : EnumAllAgree (s :: rest) := ⟨⟨ha, hr.out⟩⟩

theorem EnumAllAgree.get : ∀ {vars : List (EnumVariantHiSpec T GF Eff pc)} [EnumAllAgree vars]
    (vid : Fin vars.length), (vars[vid]).fields.AllAgree
  | [], _, vid => Fin.elim0 vid
  | _ :: _, h, ⟨0, _⟩ => h.out.1
  | _ :: rest, h, ⟨j + 1, hj⟩ =>
    @EnumAllAgree.get (vars := rest) ⟨h.out.2⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩

def enumAllSemSendProp : List (EnumVariantHiSpec T GF Eff pc) → Prop
  | [] => True
  | s :: rest => s.fields.AllSemSend ∧ enumAllSemSendProp rest

class EnumAllSemSend (vars : List (EnumVariantHiSpec T GF Eff pc)) : Prop where
  out : enumAllSemSendProp vars

instance instEnumAllSemSendNil : EnumAllSemSend (T := T) (GF := GF) (Eff := Eff) (pc := pc) [] := ⟨trivial⟩
theorem EnumAllSemSend.cons (s : EnumVariantHiSpec T GF Eff pc)
    (rest : List (EnumVariantHiSpec T GF Eff pc))
    (hs : s.fields.AllSemSend) (hr : EnumAllSemSend rest) : EnumAllSemSend (s :: rest) := ⟨⟨hs, hr.out⟩⟩

theorem EnumAllSemSend.mem : ∀ {vars : List (EnumVariantHiSpec T GF Eff pc)} [EnumAllSemSend vars]
    {s : EnumVariantHiSpec T GF Eff pc}, s ∈ vars → s.fields.AllSemSend
  | [], _, _, hs => nomatch hs
  | s₀ :: rest, h, s, hs => by
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact h.out.1
    · exact @EnumAllSemSend.mem (vars := rest) ⟨h.out.2⟩ s hmem

theorem EnumAllSend.to_allSemSend : ∀ (vars : List (EnumVariantHiSpec T GF Eff pc)),
    enumAllSendProp vars → enumAllSemSendProp vars
  | [], _ => trivial
  | s :: rest, ⟨hs, hr⟩ =>
    ⟨⟨FieldHiList.AllSend.to_allSemSend s.fields hs.out⟩, EnumAllSend.to_allSemSend rest hr⟩

instance (vars : List (EnumVariantHiSpec T GF Eff pc)) [h : EnumAllSend vars] : EnumAllSemSend vars :=
  ⟨EnumAllSend.to_allSemSend vars h.out⟩

def enumAllSemSyncProp : List (EnumVariantHiSpec T GF Eff pc) → Prop
  | [] => True
  | s :: rest => s.fields.AllSemSync ∧ enumAllSemSyncProp rest

class EnumAllSemSync (vars : List (EnumVariantHiSpec T GF Eff pc)) : Prop where
  out : enumAllSemSyncProp vars

instance instEnumAllSemSyncNil : EnumAllSemSync (T := T) (GF := GF) (Eff := Eff) (pc := pc) [] := ⟨trivial⟩
theorem EnumAllSemSync.cons (s : EnumVariantHiSpec T GF Eff pc)
    (rest : List (EnumVariantHiSpec T GF Eff pc))
    (hs : s.fields.AllSemSync) (hr : EnumAllSemSync rest) : EnumAllSemSync (s :: rest) := ⟨⟨hs, hr.out⟩⟩

theorem EnumAllSemSync.mem : ∀ {vars : List (EnumVariantHiSpec T GF Eff pc)} [EnumAllSemSync vars]
    {s : EnumVariantHiSpec T GF Eff pc}, s ∈ vars → s.fields.AllSemSync
  | [], _, _, hs => nomatch hs
  | s₀ :: rest, h, s, hs => by
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact h.out.1
    · exact @EnumAllSemSync.mem (vars := rest) ⟨h.out.2⟩ s hmem

theorem EnumAllSync.to_allSemSync : ∀ (vars : List (EnumVariantHiSpec T GF Eff pc)),
    enumAllSyncProp vars → enumAllSemSyncProp vars
  | [], _ => trivial
  | s :: rest, ⟨hs, hr⟩ =>
    ⟨⟨FieldHiList.AllSync.to_allSemSync s.fields hs.out⟩, EnumAllSync.to_allSemSync rest hr⟩

instance (vars : List (EnumVariantHiSpec T GF Eff pc)) [h : EnumAllSync vars] : EnumAllSemSync vars :=
  ⟨EnumAllSync.to_allSemSync vars h.out⟩

/-! ### Layer-3 Enum Predicates & `SemTyInterp` -/

/-- Canonical `ResolvedTy` for sized MiniRust enum `.Enum vmap dt disc size align`. -/
def enumResolvedTy (vars : List (EnumVariantHiSpec T GF Eff pc))
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) : ResolvedTy where
  ty := .Enum vmap dt disc size align
  pointee := {
    layout := .Sized size align
    inhabited := true
    unsafe_cells := .Sized []
    freeze := vars.all (·.fields.allFreeze)
    unpin := true
  }

theorem enumResolvedTy_wf (vars : List (EnumVariantHiSpec T GF Eff pc))
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T pc.env.prog) :
    LLBC.Poly.ResolvedTyWf T pc.env.prog (enumResolvedTy vars vmap dt disc size align) := by
  have hvsz := sa_validSize_of_tyWf hwf (ty := .Enum vmap dt disc size align) rfl
  have hcells : UnsafeCellStrategy.checkCells [] size = .ok () := by
    have hle : Size.ZERO ≤ size := by cases size; exact Nat.zero_le _
    simp [UnsafeCellStrategy.checkCells, ensureWfPure, hle]
  refine ⟨hwf, rfl, ?_, trivial⟩
  unfold PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf ensureWfPure
  dsimp only [enumResolvedTy]
  simp only [hvsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
  exact hcells

/-- Tagger byte slices for an enum variant at `id`, `off`, fraction `q`. -/
abbrev enumTagSlices {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (id : AllocId) (off : Offset) (q : Qp)
    (tagger : SpecMap Offset (IntType × Int)) : IProp GF :=
  [∗list] e ∈ tagger.entries,
    iprop(∃ tagBs : List LLBC.ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
      live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own q) tagBs)

/-- Complement padding/inactive gap slices for an enum variant at `id`, `off`, fraction `q`. -/
abbrev enumGapSlices {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (id : AllocId) (off : Offset) (q : Qp) (size : Size)
    (vSized : List (Offset × Ty)) (tagger : SpecMap Offset (IntType × Int)) : IProp GF :=
  [∗list] g ∈ complementGaps size (tupleFieldIntervals T vSized ++ taggerIntervals tagger),
    iprop(∃ padBs : List LLBC.ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
      live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q) padBs)

/-- Layer-3 `ownPlace` predicate for non-packed sized enums over `vars`. -/
def enumOwnPlace (pc : ProgCtx T) (vars : List (EnumVariantHiSpec T GF Eff pc))
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (γt : LLBCThreadId) (p : MrPlace) : LLBCVal → IProp GF
  | .bot => live_place_pts_uninit T pc.env p (.own 1) (.Enum vmap dt disc size align)
  | .loanMut ℓ | .loanShr ℓ _ => iprop(ℓ ↦addr p)
  | .variant d vs =>
    match vars.find? (fun s => s.disc == d) with
    | some spec =>
      iprop(∃ id off, place_meta T p (.Enum vmap dt disc size align) id off ∗
        spec.fields.ownPlaceList γt p spec.sizedFields vs ∗
        enumTagSlices (T := T) id off 1 spec.tagger ∗
        enumGapSlices (T := T) id off 1 size spec.sizedFields spec.tagger)
    | none => iprop(⌜False⌝)
  | _ => iprop(⌜False⌝)

/-- Layer-3 `shrPlace` predicate for non-packed sized enums over `vars`. -/
def enumShrPlace (pc : ProgCtx T) (vars : List (EnumVariantHiSpec T GF Eff pc))
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) : LLBCVal → IProp GF
  | .variant d us =>
    match vars.find? (fun s => s.disc == d) with
    | some spec =>
      iprop(∃ id off, place_meta T p (.Enum vmap dt disc size align) id off ∗
        spec.fields.shrPlaceList γt q p spec.sizedFields us ∗
        enumTagSlices (T := T) id off q spec.tagger ∗
        enumGapSlices (T := T) id off q size spec.sizedFields spec.tagger)
    | none => iprop(⌜False⌝)
  | _ => iprop(⌜False⌝)

/-- Layer-3 `ownNoAddr` predicate for enums over `vars`. -/
def enumOwnNoAddr (vars : List (EnumVariantHiSpec T GF Eff pc)) (γt : LLBCThreadId) :
    LLBCVal → IProp GF
  | .variant d vs =>
    match vars.find? (fun s => s.disc == d) with
    | some spec => spec.fields.ownNoAddrList γt vs
    | none => iprop(⌜False⌝)
  | _ => iprop(⌜False⌝)

/-- Layer-3 `concretizes` predicate for enums over `vars`. -/
def enumConcretizes (vars : List (EnumVariantHiSpec T GF Eff pc))
    (v : LLBCVal) (mv : MrValue) : IProp GF :=
  match v, mv with
  | .variant d vs, .Variant d' (.Tuple mvs) =>
    if d == d' then
      match vars.find? (fun s => s.disc == d) with
      | some spec => spec.fields.concretizesList vs mvs
      | none => iprop(⌜False⌝)
    else iprop(⌜False⌝)
  | _, _ => iprop(⌜False⌝)

private theorem enumShrPlace_fractional (pc : ProgCtx T)
    (vars : List (EnumVariantHiSpec T GF Eff pc))
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (γt : LLBCThreadId) (p : MrPlace) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => enumShrPlace pc vars vmap dt disc size align γt q p u) := by
  cases u with
  | variant d us =>
    dsimp only [enumShrPlace]
    cases hvf : vars.find? (fun s => s.disc == d) with
    | none => exact sa_fractional_false
    | some spec =>
      let gs := complementGaps size (tupleFieldIntervals T spec.sizedFields ++ taggerIntervals spec.tagger)
      let hftg := sa_meta_tag_gaps_fractional (T := T) (GF := GF) p (.Enum vmap dt disc size align)
        spec.tagger.entries gs
      let hff := spec.fields.shrPlaceList_fractional γt p spec.sizedFields us
      constructor; intro q₁ q₂; isplit
      · iintro ⟨%id, %off, #Hm, Hsl, Htg, Hgs⟩
        icases (hff.fractional q₁ q₂).mp $$ Hsl with ⟨Hf1, Hf2⟩
        icases (hftg.fractional q₁ q₂).mp $$ [Htg Hgs] with
          ⟨⟨%i1, %o1, #Hm1, Htg1, Hgs1⟩, ⟨%i2, %o2, #Hm2, Htg2, Hgs2⟩⟩
        · iexists id, off; iframe Hm Htg Hgs
        isplitl [Hf1 Htg1 Hgs1]
        · iexists i1, o1; iframe Hm1 Hf1 Htg1 Hgs1
        · iexists i2, o2; iframe Hm2 Hf2 Htg2 Hgs2
      · iintro ⟨⟨%i1, %o1, #Hm1, Hf1, Htg1, Hgs1⟩, ⟨%i2, %o2, #Hm2, Hf2, Htg2, Hgs2⟩⟩
        icases (hftg.fractional q₁ q₂).mpr $$ [Htg1 Hgs1 Htg2 Hgs2] with ⟨%id, %off, #Hm, Htg, Hgs⟩
        · isplitl [Htg1 Hgs1]
          · iexists i1, o1; iframe Hm1 Htg1 Hgs1
          · iexists i2, o2; iframe Hm2 Htg2 Hgs2
        ihave %heq1 := place_meta_agree T p (.Enum vmap dt disc size align) id i1 off o1 $$ Hm Hm1
        ihave %heq2 := place_meta_agree T p (.Enum vmap dt disc size align) id i2 off o2 $$ Hm Hm2
        obtain ⟨rfl, rfl⟩ := heq1; obtain ⟨rfl, rfl⟩ := heq2
        iexists id, off; isplitr; · iexact Hm
        isplitl [Hf1 Hf2]; · { iapply (hff.fractional q₁ q₂).mpr; iframe Hf1 Hf2 }
        · iframe Htg Hgs
  | _ => dsimp only [enumShrPlace]; exact sa_fractional_false

private theorem sa_enum_variant_fields_layout (prog : Program)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (hwf : (Ty.Enum vmap dt disc size align).Wf T prog)
    (d : Int) (spec : EnumVariantHiSpec T GF Eff pc) (hget : vmap.get d = some spec.toVariant) :
    ∀ f ∈ spec.sizedFields, ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal) := by
  obtain ⟨hvwf, _⟩ := enum_variant_wf_props T prog vmap dt disc size align hwf d spec.toVariant hget
  intro f hf
  obtain ⟨hfw, _⟩ := Ty.wf_tuple_none T prog spec.sizedFields spec.head hvwf
  obtain ⟨_, sz, al, hlay, _⟩ := hfw f hf
  exact ⟨sz, al, hlay⟩

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem sa_enum_splittable_of_meta (p : MrPlace)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (d : Int) (var : Variant)
    (vSized : List (Offset × Ty)) (vHead : TupleHeadLayout)
    (hnp : NonPackedTy T (.Enum vmap dt disc size align) = true)
    (hget : vmap.get d = some var) (hvty : var.ty = .Tuple vSized vHead none)
    (id : AllocId) (off : Offset) :
    place_meta T p (.Enum vmap dt disc size align) id off ⊢@{IProp GF}
      ⌜(intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
        tupleFieldsAligned T p vSized) = true⌝ := by
  iintro #Hm
  icases place_meta_layout_size T p (.Enum vmap dt disc size align) id off $$ Hm with
    ⟨⟨%sz', %al', %⟨hlay', hal'⟩⟩, _⟩
  have hlay0 : (Ty.Enum vmap dt disc size align).layout? T = some (.Sized size align) := rfl
  rw [hlay0] at hlay'; injection hlay' with hszal; injection hszal with _ hal_eq
  rw [← hal_eq] at hal'
  ipureintro; exact enumVariant_splittable_of_nonPacked T p vmap dt disc size align d var vSized vHead hnp hal' hget hvty

private theorem sa_enum_noOuterLoan_list {d : Int} {vs : List LLBCVal}
    (hno : (LLBCVal.variant d vs).hasOuterLoan = false) :
    vs.all (fun x => !x.hasOuterLoan) = true := by
  rw [LLBCVal.hasOuterLoan_variant] at hno; rw [List.all_eq_true]; intro x hx
  cases hx_eq : x.hasOuterLoan
  · rfl
  · exfalso; have hany := List.any_eq_true.mpr ⟨x, hx, hx_eq⟩; rw [hany] at hno; cases hno

private theorem sa_enum_hasNoOuterAdt_variant_of_tuple {d : Int} {vs : List LLBCVal}
    (h : (LLBCVal.tuple vs).hasNoOuterAdt = true) :
    (LLBCVal.variant d vs).hasNoOuterAdt = true := by
  induction vs with
  | nil => exact sa_hasNoOuterAdt_variant_nil d
  | cons v vs ih =>
    rw [sa_hasNoOuterAdt_tuple_cons, Bool.and_eq_true] at h
    rw [sa_hasNoOuterAdt_variant_cons, Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

private theorem enumSem_send_of_iff {pc : ProgCtx T}
    {vars : List (EnumVariantHiSpec T GF Eff pc)}
    {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator}
    {size : Size} {align : Align} {I : SemTyInterp T GF pc}
    (hown : ∀ γt p v, I.ownPlace γt p v ⊣⊢@{IProp GF} enumOwnPlace pc vars vmap dt disc size align γt p v)
    (hona : ∀ γt v, I.ownNoAddr γt v ⊣⊢@{IProp GF} enumOwnNoAddr vars γt v)
    [hs : EnumAllSemSend vars] : IsSemSend I := by
  constructor
  · intro γt₁ γt₂ p v; refine (hown γt₁ p v).1.trans (BI.Entails.trans ?_ (hown γt₂ p v).2)
    cases v <;> dsimp only [enumOwnPlace] <;> try exact .rfl
    rename_i d vs
    cases hvf : vars.find? (fun s => s.disc == d) with
    | none => exact .rfl
    | some spec =>
      haveI := hs.mem (List.mem_of_find?_eq_some hvf)
      iintro ⟨%id, %off, #Hm, Hfl, Htg, Hgs⟩; iexists id, off; isplitr; · iexact Hm
      isplitr [Htg Hgs]; · { iapply spec.fields.ownPlaceList_send γt₁ γt₂ p spec.sizedFields vs $$ Hfl }
      · iframe Htg Hgs
  · intro γt₁ γt₂ v; refine (hona γt₁ v).1.trans (BI.Entails.trans ?_ (hona γt₂ v).2)
    cases v <;> dsimp only [enumOwnNoAddr] <;> try exact .rfl
    rename_i d vs
    cases hvf : vars.find? (fun s => s.disc == d) with
    | none => exact .rfl
    | some spec =>
      haveI := hs.mem (List.mem_of_find?_eq_some hvf)
      exact spec.fields.ownNoAddrList_send γt₁ γt₂ vs

private theorem enumSem_sync_of_iff {pc : ProgCtx T}
    {vars : List (EnumVariantHiSpec T GF Eff pc)}
    {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator}
    {size : Size} {align : Align} {I : SemTyInterp T GF pc}
    (hshr : ∀ γt q p u, I.shrPlace γt q p u ⊣⊢@{IProp GF} enumShrPlace pc vars vmap dt disc size align γt q p u)
    [hs : EnumAllSemSync vars] : IsSemSync I := by
  intro γt₁ γt₂ q p u; refine (hshr γt₁ q p u).1.trans (BI.Entails.trans ?_ (hshr γt₂ q p u).2)
  cases u <;> dsimp only [enumShrPlace] <;> try exact .rfl
  rename_i d us
  cases hvf : vars.find? (fun s => s.disc == d) with
  | none => exact .rfl
  | some spec =>
    haveI := hs.mem (List.mem_of_find?_eq_some hvf)
    iintro ⟨%id, %off, #Hm, Hsl, Htg, Hgs⟩; iexists id, off; isplitr; · iexact Hm
    isplitr [Htg Hgs]; · { iapply spec.fields.shrPlaceList_sync γt₁ γt₂ q p spec.sizedFields us $$ Hsl }
    · iframe Htg Hgs

/-- Direct Layer-3 `SemTyInterp` for non-packed sized enums over `vars`. -/
def enumSemTyInterp (pc : ProgCtx T) (vars : List (EnumVariantHiSpec T GF Eff pc))
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T pc.env.prog)
    (hmap : ∀ d, vmap.get d = (vars.find? (fun s => s.disc == d)).map (·.toVariant))
    (hnp : NonPackedTy T (.Enum vmap dt disc size align) = true) :
    SemTyInterp T GF pc where
  resolvedTy := enumResolvedTy vars vmap dt disc size align
  tyWf := enumResolvedTy_wf vars vmap dt disc size align hwf
  isCycleStub_false := rfl
  concretizes := enumConcretizes vars
  ownNoAddr := enumOwnNoAddr vars
  ownPlace := enumOwnPlace pc vars vmap dt disc size align
  shrPlace := enumShrPlace pc vars vmap dt disc size align
  unshareMask := fun v_sh => match v_sh with
    | .variant d us =>
      match vars.find? (fun s => s.disc == d) with
      | some spec => spec.fields.unshareMaskList us
      | none => ∅
    | _ => ∅
  unshareMask_sub := fun v_sh => by
    cases v_sh with
    | variant d us =>
      dsimp only; cases vars.find? (fun s => s.disc == d) with
      | none => exact LawfulSet.empty_subset
      | some spec => exact spec.fields.unshareMaskList_sub us
    | _ => exact LawfulSet.empty_subset
  shareSteps := fun _ => 0
  unshareSteps := fun _ => 0
  concretizes_persistent v mv := by
    cases v <;> cases mv <;> dsimp only [enumConcretizes] <;> try infer_instance
    rename_i d vs d' inner; cases inner <;> try infer_instance
    rename_i mvs
    by_cases hdd : (d == d') = true
    · simp only [hdd, ↓reduceIte]
      cases vars.find? (fun s => s.disc == d) with
      | none => infer_instance
      | some spec => exact spec.fields.concretizesList_persistent _ _
    · have hddf : (d == d') = false := Bool.eq_false_iff.mpr hdd
      simp only [hddf, Bool.false_eq_true, ↓reduceIte]; infer_instance
  concretizes_valid v mv := by
    cases v <;> cases mv <;> dsimp only [enumConcretizes]
    case variant.Variant d vs d' inner =>
      cases inner
      case Tuple mvs =>
        dsimp only [enumResolvedTy]; simp only [val_valid]
        by_cases hdd : (d == d') = true
        · have hdeq : d = d' := beq_iff_eq.mp hdd
          subst hdeq; simp only [beq_self_eq_true, ↓reduceIte]
          cases hvf : vars.find? (fun s => s.disc == d) with
          | none => exact sa_false_entails
          | some spec =>
            have hget : vmap.get d = some spec.toVariant := by rw [hmap d, hvf]; rfl
            rw [hget]; dsimp only [EnumVariantHiSpec.toVariant]; simp only [val_valid]
            iintro Hc
            icases spec.fields.concretizesList_valid spec.sizedFields vs mvs spec.fields_tys_eq $$
              Hc with ⟨%hlen, Hval⟩
            isplitr; · { ipureintro; simp [SpecList.len, hlen] }
            · iexact Hval
        · have hddf : (d == d') = false := Bool.eq_false_iff.mpr hdd
          simp only [hddf, Bool.false_eq_true, ↓reduceIte]; exact sa_false_entails
      all_goals exact sa_false_entails
    all_goals exact sa_false_entails
  ownPlace_bot _ _ _ := .rfl
  ownPlace_loanMut _ _ _ := .rfl
  ownPlace_loanShr _ _ _ _ := .rfl
  ownPlace_iff_ownVal γt p v _ hno hbot huc hfr := by
    cases v with
    | bot => simp at hbot
    | loanMut _ | loanShr _ _ => simp [LLBCVal.hasOuterLoan] at hno
    | variant d vs =>
      dsimp only [enumOwnPlace, enumConcretizes, enumOwnNoAddr, enumResolvedTy]
      cases hvf : vars.find? (fun s => s.disc == d) with
      | none =>
        isplit
        · iintro %hf; cases hf
        · iintro ⟨%mv, _, Hc, _⟩
          cases mv with
          | Variant d' inner =>
            cases inner with
            | Tuple mvs =>
              by_cases hdd : (d == d') = true
              · simp only [hdd, ↓reduceIte, hvf]; icases Hc with %hf; cases hf
              · have hddf : (d == d') = false := Bool.eq_false_iff.mpr hdd
                simp only [hddf, Bool.false_eq_true, ↓reduceIte]; icases Hc with %hf; cases hf
            | _ => icases Hc with %hf; cases hf
          | _ => icases Hc with %hf; cases hf
      | some spec =>
        have hget : vmap.get d = some spec.toVariant := by rw [hmap d, hvf]; rfl
        have hmem : spec ∈ vars := List.mem_of_find?_eq_some hvf
        have hflay := sa_enum_variant_fields_layout pc.env.prog vmap dt disc size align hwf d spec hget
        have hno' := sa_enum_noOuterLoan_list hno
        simp only [LLBCVal.hasNoBot_variant] at hbot
        have huc' := sa_hasNoOuterUnsafeCell_variant_all huc
        have hfr' : spec.fields.allFreeze = true ∨ vs.all LLBCVal.hasNoOuterAdt = true := by
          rcases hfr with hf | ha
          · exact Or.inl (List.all_eq_true.mp hf spec hmem)
          · exact Or.inr (sa_hasNoOuterAdt_variant_all ha)
        have hiff_list := spec.fields.ownPlaceList_iff_ownVal γt p spec.sizedFields vs
          spec.fields_tys_eq hflay hno' hbot huc' hfr'
        isplit
        · iintro ⟨%id, %off, #Hm, Hfl, Htg, Hgs⟩
          icases sa_enum_splittable_of_meta p vmap dt disc size align d spec.toVariant
              spec.sizedFields spec.head hnp hget rfl id off $$ Hm with %hspl
          rw [Bool.and_eq_true] at hspl
          icases hiff_list.mp $$ Hfl with ⟨%mvs, Hpts_list, Hc, Hna⟩
          haveI := spec.fields.concretizesList_persistent vs mvs
          icases Hc with #Hc'
          ihave %hlen := BigSepL2.bigSepL2_length $$ Hpts_list
          iexists (.Variant d (.Tuple mvs))
          isplitl [Hpts_list Htg Hgs]
          · iapply (live_place_pts_enum_fields_split pc.env p d mvs vmap dt disc size align
              spec.toVariant spec.sizedFields spec.head hwf hget rfl hspl.1 hspl.2).mpr
            iexists id, off; isplitr; · iexact Hm
            isplitr; · { ipureintro; exact hlen.symm }
            dsimp only [EnumVariantHiSpec.toVariant]; iframe Hpts_list Htg Hgs
          · isplitr [Hna]
            · simp only [beq_self_eq_true, ↓reduceIte, hvf]; iexact Hc'
            · iexact Hna
        · iintro ⟨%mv, Hpts, Hc, Hna⟩
          cases mv with
          | Variant d' inner =>
            cases inner with
            | Tuple mvs =>
              by_cases hdd : (d == d') = true
              · have hdeq : d = d' := beq_iff_eq.mp hdd
                subst hdeq; simp only [beq_self_eq_true, ↓reduceIte, hvf]
                ihave %hal := live_place_pts_enum_aligned pc.env p (.own 1) (.Variant d (.Tuple mvs))
                  vmap dt disc size align $$ Hpts
                have hspl := enumVariant_splittable_of_nonPacked T p vmap dt disc size align d
                  spec.toVariant spec.sizedFields spec.head hnp hal hget rfl
                rw [Bool.and_eq_true] at hspl
                icases (live_place_pts_enum_fields_split pc.env p d mvs vmap dt disc size align
                    spec.toVariant spec.sizedFields spec.head hwf hget rfl hspl.1 hspl.2).mp $$
                    Hpts with ⟨%id, %off, #Hm, _, Hpts_list, Htg, Hgs⟩
                iexists id, off; isplitr; · iexact Hm
                isplitr [Htg Hgs]
                · iapply hiff_list.mpr; iexists mvs; iframe Hpts_list Hc Hna
                · dsimp only [EnumVariantHiSpec.toVariant]; iframe Htg Hgs
              · have hddf : (d == d') = false := Bool.eq_false_iff.mpr hdd
                simp only [hddf, Bool.false_eq_true, ↓reduceIte]
                icases Hc with %hf; cases hf
            | _ => icases Hc with %hf; cases hf
          | _ => icases Hc with %hf; cases hf
    | _ =>
      dsimp only [enumOwnPlace, enumConcretizes, enumOwnNoAddr]; isplit
      · iintro %hf; cases hf
      · iintro ⟨%mv, _, Hc, _⟩
        cases mv with
        | Variant _ inner => cases inner <;> (icases Hc with %hf; cases hf)
        | _ => icases Hc with %hf; cases hf
  shrPlace_fractional := enumShrPlace_fractional pc vars vmap dt disc size align
  share_keyed γt p v E F hno hbot := by
    cases v with
    | bot => simp at hbot
    | loanMut _ | loanShr _ _ => simp at hno
    | variant d vs =>
      simp only [LLBCVal.hasNoLoans_variant, LLBCVal.hasNoBot_variant] at hno hbot
      dsimp only [enumOwnPlace, enumShrPlace, step_fupdN]
      cases hvf : vars.find? (fun s => s.disc == d) with
      | none => iintro ⟨%hf, _⟩; cases hf
      | some spec =>
        iintro ⟨⟨%id, %off, #Hm, Hfl, Htg, Hgs⟩, Hpool⟩
        imod (spec.fields.semShareList γt p E spec.sizedFields vs F hno hbot) $$ [Hfl Hpool] with
          ⟨%us, %hfa, Hsh_list, Hpool'⟩
        · iframe Hfl Hpool
        imodintro; iexists (.variant d us); isplitr; · ipureintro; exact .variant hfa
        isplitr [Hpool']
        · dsimp only [enumShrPlace]; rw [hvf]
          iexists id, off; isplitr; · iexact Hm
          iframe Hsh_list Htg Hgs
        · iexact Hpool'
    | _ => dsimp only [enumOwnPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf
  unshare_keyed γt p u E F hmask := by
    cases u with
    | variant d us =>
      dsimp only [enumShrPlace, enumOwnPlace, step_fupdN] at hmask ⊢
      cases hvf : vars.find? (fun s => s.disc == d) with
      | none => rw [hvf] at hmask; iintro ⟨%hf, _⟩; cases hf
      | some spec =>
        rw [hvf] at hmask
        iintro ⟨⟨%id, %off, #Hm, Hsl, Htg, Hgs⟩, Hpool⟩
        imod (spec.fields.semUnshareList γt p E spec.sizedFields us F hmask) $$ [Hsl Hpool] with
          ⟨%vs', %hfa, Hown_list, Hpool'⟩
        · iframe Hsl Hpool
        imodintro; iexists (.variant d vs'); isplitr; · ipureintro; exact .variant hfa
        isplitr [Hpool']
        · dsimp only [enumOwnPlace]; rw [hvf]
          iexists id, off; isplitr; · iexact Hm
          iframe Hown_list Htg Hgs
        · iexact Hpool'
    | _ => dsimp only [enumShrPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf

theorem enumSemTyInterp_send (pc : ProgCtx T) (vars : List (EnumVariantHiSpec T GF Eff pc))
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T pc.env.prog)
    (hmap : ∀ d, vmap.get d = (vars.find? (fun s => s.disc == d)).map (·.toVariant))
    (hnp : NonPackedTy T (.Enum vmap dt disc size align) = true)
    [EnumAllSemSend vars] :
    IsSemSend (enumSemTyInterp pc vars vmap dt disc size align hwf hmap hnp) :=
  enumSem_send_of_iff (fun _ _ _ => .rfl) (fun _ _ => .rfl)

theorem enumSemTyInterp_sync (pc : ProgCtx T) (vars : List (EnumVariantHiSpec T GF Eff pc))
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T pc.env.prog)
    (hmap : ∀ d, vmap.get d = (vars.find? (fun s => s.disc == d)).map (·.toVariant))
    (hnp : NonPackedTy T (.Enum vmap dt disc size align) = true)
    [EnumAllSemSync vars] :
    IsSemSync (enumSemTyInterp pc vars vmap dt disc size align hwf hmap hnp) :=
  enumSem_sync_of_iff (fun _ _ _ _ => .rfl)

/-! ### `EnumSemBridge` (Direct & `PolyTyDef.Adt` `.Enum`) -/

/-- Bridge interface packaging any Layer-3 `enumSem : SemTyInterp T GF pc`
    (direct `enumSemTyInterp` or `evalPolyTySem` on `PolyTyDef.Adt` `.Enum`) over `vars`. -/
structure EnumSemBridge (pc : ProgCtx T) (vars : List (EnumVariantHiSpec T GF Eff pc))
    (enumSem : SemTyInterp T GF pc) : Type where
  vmap : SpecMap Int Variant
  dt : IntType
  disc : Discriminator
  size : Size
  align : Align
  ty_eq : enumSem.resolvedTy.ty = .Enum vmap dt disc size align
  vars_nodup : (vars.map (·.disc)).Nodup
  vmap_eq : ∀ d, vmap.get d = (vars.find? (fun s => s.disc == d)).map (·.toVariant)
  nonPacked : NonPackedTy T (.Enum vmap dt disc size align) = true
  zeroShareSteps : ∀ v, enumSem.shareSteps v = 0 ∧ enumSem.unshareSteps v = 0
  ownPlace_iff : ∀ γt p v,
    enumSem.ownPlace γt p v ⊣⊢@{IProp GF} enumOwnPlace pc vars vmap dt disc size align γt p v
  shrPlace_iff : ∀ γt q p u,
    enumSem.shrPlace γt q p u ⊣⊢@{IProp GF} enumShrPlace pc vars vmap dt disc size align γt q p u
  unshareMask_variant_sub : ∀ d us spec,
    vars.find? (fun s => s.disc == d) = some spec →
    enumSem.unshareMask (.variant d us) ⊆ spec.fields.unshareMaskList us
  send_of_vars : EnumAllSemSend vars → IsSemSend enumSem
  sync_of_vars : EnumAllSemSync vars → IsSemSync enumSem

theorem EnumSemBridge.shrPlace_split_timeless {vars : List (EnumVariantHiSpec T GF Eff pc)}
    {enumSem : SemTyInterp T GF pc} (br : EnumSemBridge pc vars enumSem)
    [hs : EnumAllSync vars] (p : MrPlace) (u : LLBCVal) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, enumSem.shrPlace γt q p u ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  cases u with
  | variant d us =>
    cases hvf : vars.find? (fun s => s.disc == d) with
    | none =>
      exact sa_split_timeless_false _ fun γt q =>
        (br.shrPlace_iff γt q p (.variant d us)).1.trans (by
          dsimp only [enumShrPlace]; rw [hvf]; try exact .rfl)
    | some spec =>
      have hss : spec.fields.AllSync := by
        suffices h : ∀ (l : List (EnumVariantHiSpec T GF Eff pc)),
            EnumAllSync l → ∀ s ∈ l, s.fields.AllSync from
          h vars hs spec (List.mem_of_find?_eq_some hvf)
        intro l hl s hs_mem; induction l with
        | nil => nomatch hs_mem
        | cons s₀ rest ih =>
          rcases List.mem_cons.mp hs_mem with rfl | hmem'
          · exact hl.out.1
          · exact ih ⟨hl.out.2⟩ hmem'
      haveI := hss
      obtain ⟨Sf, Cf, hPf, hFf, hTf, hEqf⟩ := spec.fields.shrPlaceList_split_timeless p spec.sizedFields us
      let gs := complementGaps br.size (tupleFieldIntervals T spec.sizedFields ++ taggerIntervals spec.tagger)
      let TagGapCore : Qp → IProp GF := fun q => iprop(∃ id off,
        place_meta T p (.Enum br.vmap br.dt br.disc br.size br.align) id off ∗
        enumTagSlices (T := T) id off q spec.tagger ∗
        enumGapSlices (T := T) id off q br.size spec.sizedFields spec.tagger)
      have hFtg : Fractional (PROP := IProp GF) TagGapCore :=
        sa_meta_tag_gaps_fractional p (.Enum br.vmap br.dt br.disc br.size br.align) spec.tagger.entries gs
      have hTtg : ∀ q, Timeless (PROP := IProp GF) (TagGapCore q) := fun q => by
        dsimp only [TagGapCore]
        haveI : ∀ (id : AllocId) (off : Offset), Timeless (PROP := IProp GF)
            (enumTagSlices (T := T) id off q spec.tagger) := fun id off =>
          sa_bigSepL_timeless _ (fun _ => inferInstance) spec.tagger.entries
        haveI : ∀ (id : AllocId) (off : Offset), Timeless (PROP := IProp GF)
            (enumGapSlices (T := T) id off q br.size spec.sizedFields spec.tagger) := fun id off =>
          sa_bigSepL_timeless _ (fun _ => inferInstance) _
        infer_instance
      refine ⟨Sf, fun q => iprop(TagGapCore q ∗ Cf q), hPf, inferInstance, fun _ => inferInstance, fun γt q => ?_⟩
      refine (br.shrPlace_iff γt q p (.variant d us)).trans ?_
      dsimp only [enumShrPlace]; rw [hvf]; dsimp only [TagGapCore]; isplit
      · iintro ⟨%id, %off, #Hm, Hsl, Htg, Hgs⟩
        icases (hEqf γt q).mp $$ Hsl with ⟨#HSf, HCf⟩
        isplitl []; · iexact HSf
        isplitr [HCf]; · { iexists id, off; iframe Hm Htg Hgs }
        · iexact HCf
      · iintro ⟨#HSf, ⟨%id, %off, #Hm, Htg, Hgs⟩, HCf⟩
        iexists id, off; isplitr; · iexact Hm
        isplitl [HCf]; · { iapply (hEqf γt q).mpr; iframe HSf HCf }
        · iframe Htg Hgs
  | _ =>
    exact sa_split_timeless_false _ fun γt q =>
      (br.shrPlace_iff γt q p _).1.trans (by dsimp only [enumShrPlace]; exact .rfl)

def enumSemBridge_direct (pc : ProgCtx T) (vars : List (EnumVariantHiSpec T GF Eff pc))
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T pc.env.prog)
    (hnodup : (vars.map (·.disc)).Nodup)
    (hmap : ∀ d, vmap.get d = (vars.find? (fun s => s.disc == d)).map (·.toVariant))
    (hnp : NonPackedTy T (.Enum vmap dt disc size align) = true) :
    EnumSemBridge pc vars (enumSemTyInterp pc vars vmap dt disc size align hwf hmap hnp) where
  vmap := vmap
  dt := dt
  disc := disc
  size := size
  align := align
  ty_eq := rfl
  vars_nodup := hnodup
  vmap_eq := hmap
  nonPacked := hnp
  zeroShareSteps _ := ⟨rfl, rfl⟩
  ownPlace_iff _ _ _ := .rfl
  shrPlace_iff _ _ _ _ := .rfl
  unshareMask_variant_sub d us spec hvf := by
    dsimp only [enumSemTyInterp]; rw [hvf]; try exact CoPset.subseteq_refl
  send_of_vars _hs := enumSemTyInterp_send pc vars vmap dt disc size align hwf hmap hnp
  sync_of_vars _hs := enumSemTyInterp_sync pc vars vmap dt disc size align hwf hmap hnp

private theorem sa_enum_poly_lookup (κ : InstCtx T GF pc SemCtx.empty)
    (subApps : List TyApp) (mConsts' : List Int) (subTrArgs : List (TraitArg TyApp))
    (vmap : SpecMap Int Variant) (d : Int) :
    ∀ (variants : List (String × Int × List PolyTyId)) (vars : List (EnumVariantHiSpec T GF Eff pc)),
      (∀ var, vmap.get d = some var → ∃ spec ∈ vars, spec.disc = d) →
      List.Forall₂ (fun pv spec =>
        spec.disc = pv.2.1 ∧ vmap.get pv.2.1 = some spec.toVariant ∧
        spec.fields.appsEquiv κ (pv.2.2.map (fun fid => .poly fid subApps mConsts' subTrArgs)) ∧
        spec.fields.appsMaskSub κ (pv.2.2.map (fun fid => .poly fid subApps mConsts' subTrArgs)))
        variants vars →
      (match vars.find? (fun s => s.disc == d) with
       | some spec =>
         ∃ (vName : String) (vFields : List PolyTyId),
           variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields) ∧
           vmap.get d = some spec.toVariant ∧
           spec.fields.appsEquiv κ (vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)) ∧
           spec.fields.appsMaskSub κ (vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs))
       | none =>
         variants.find? (fun (_, vd, _) => vd == d) = none ∧ vmap.get d = none)
  | [], [], hcov, .nil => by
    simp only [List.find?_nil, true_and]
    cases hg : vmap.get d with
    | none => rfl
    | some var => obtain ⟨_, hmem, _⟩ := hcov var hg; cases hmem
  | (vName, vd, vFields) :: variants, spec0 :: vars, hcov, .cons hhd htl => by
    rcases hhd with ⟨hdisc, hget0, heqv, hmask⟩
    by_cases hdeq : (vd == d) = true
    · have hvd : vd = d := beq_iff_eq.mp hdeq
      subst hvd
      have hds : (spec0.disc == vd) = true := by rw [hdisc, beq_self_eq_true]
      simp only [List.find?_cons_of_pos, hds, beq_self_eq_true]
      exact ⟨vName, vFields, rfl, hget0, heqv, hmask⟩
    · have hdef : (vd == d) = false := Bool.eq_false_iff.mpr hdeq
      have hdsf : (spec0.disc == d) = false := by rw [hdisc]; exact hdef
      have hne : vd ≠ d := fun h => hdeq (beq_iff_eq.mpr h)
      have hcov' : ∀ var, vmap.get d = some var → ∃ spec ∈ vars, spec.disc = d := by
        intro var hg
        obtain ⟨s, hs, hsd⟩ := hcov var hg
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact absurd (hdisc.symm.trans hsd) hne
        · exact ⟨s, hs', hsd⟩
      have ih := sa_enum_poly_lookup κ subApps mConsts' subTrArgs vmap d variants vars hcov' htl
      rw [List.find?_cons_of_neg (by simp [hdsf]), List.find?_cons_of_neg (by simp [hdef])]
      exact ih

noncomputable def enumSemBridge_of_polyEnum
    (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc SemCtx.empty)
    (hz : κ.ShareStepsZero)
    {enumPty : PolyTyId} {rty : ResolvedTy} {declId : Nat}
    {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator}
    {size : Size} {align : Align}
    (hres : κ.resolvePoly? enumPty false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle enumPty = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Enum variants)
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (henum : rty.ty = .Enum vmap dt disc size align)
    (hShareable : ShareablePoly κ enumPty)
    (vars : List (EnumVariantHiSpec T GF Eff pc))
    (hnodup : (vars.map (·.disc)).Nodup)
    (hcov : ∀ d var, vmap.get d = some var → ∃ spec ∈ vars, spec.disc = d)
    (hVars : List.Forall₂ (fun pv spec =>
      spec.disc = pv.2.1 ∧ vmap.get pv.2.1 = some spec.toVariant ∧
      spec.fields.appsEquiv κ (pv.2.2.map (fun fid =>
        .poly fid (polyAdtSubApps pc κ adt tArgs) mConsts' (polyAdtSubTrArgs pc κ trArgs' rTraits'))) ∧
      spec.fields.appsMaskSub κ (pv.2.2.map (fun fid =>
        .poly fid (polyAdtSubApps pc κ adt tArgs) mConsts' (polyAdtSubTrArgs pc κ trArgs' rTraits'))))
      variants vars) :
    EnumSemBridge pc vars
      (evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
        κ hres hShareable) := by
  dsimp only [polyAdtSubApps, polyAdtSubTrArgs] at hVars
  let enumSem := evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
    κ hres hShareable
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ enumPty) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ enumPty false 64).trans hres
  have h1w : TyApp.resolve? T pc κ (TyApp.polyWith true enumPty ((List.range κ.tyArgs.length).map .base)
      κ.constArgs ((List.range κ.traitArgs.length).map .clause)) false 64 = .ok rty := by
    simpa [TyApp.polyWith_true, TyApp.ofPoly] using h1
  unfold TyApp.ofPoly at h1
  have hrl := resolveList?_ofPoly_base κ 64
  have htrs := resolveTraitArgs?_ofPoly_clause κ
  dsimp only [InstCtx.monoEnv] at hct
  have hnone : (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none := rfl
  have hnp_rty : NonPackedTy T rty.ty = true := by
    have hsh := hShareable.here rty h1w
    rw [hgp] at hsh
    exact hsh adt hadt hnone hnotBox hnotUC (Or.inr ⟨variants, hkind⟩)
  have hnp : NonPackedTy T (.Enum vmap dt disc size align) = true := henum ▸ hnp_rty
  have hlook := fun d => sa_enum_poly_lookup κ
    (mkAdtSubApps pc.bundle adt tArgs ((List.range κ.tyArgs.length).map .base)
      κ.constArgs ((List.range κ.traitArgs.length).map .clause))
    mConsts'
    (buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map .base)
      κ.constArgs ((List.range κ.traitArgs.length).map .clause) trArgs' rTraits')
    vmap d variants vars (hcov d) hVars
  have hvmap_eq : ∀ d, vmap.get d = (vars.find? (fun s => s.disc == d)).map (·.toVariant) := by
    intro d; have hl := hlook d
    cases hvf : vars.find? (fun s => s.disc == d) with
    | none => rw [hvf] at hl; exact hl.2
    | some spec => rw [hvf] at hl; obtain ⟨_, _, _, hget, _⟩ := hl; exact hget
  have hown : ∀ γt p v, enumSem.ownPlace γt p v ⊣⊢@{IProp GF}
      enumOwnPlace pc vars vmap dt disc size align γt p v := by
    intro γt p v
    change ownValPlace κ γt p enumPty v ⊣⊢@{IProp GF}
      enumOwnPlace pc vars vmap dt disc size align γt p v
    cases v with
    | bot =>
      rw [ownValPlace_bot κ hres hgp γt p]; dsimp only [enumOwnPlace]; rw [henum]; exact .rfl
    | loanMut ℓ =>
      rw [ownValPlace_loanMut κ hres hgp γt p ℓ]; exact .rfl
    | loanShr ℓ s =>
      rw [ownValPlace_loanShr κ hres hgp γt p ℓ s]; exact .rfl
    | variant d vs =>
      dsimp only [enumOwnPlace]
      have hl := hlook d
      cases hvf : vars.find? (fun s => s.disc == d) with
      | none =>
        rw [hvf] at hl
        unfold ownValPlace TyApp.ofPoly; rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
        unfold evalOwnPlacePoly
        simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox,
          hnotUC, henum, hl.1, hl.2]
        exact .rfl
      | some spec =>
        rw [hvf] at hl
        obtain ⟨vName, vFields, hvf', hget, heqv, _⟩ := hl
        have hlen_fields : vFields.length = spec.sizedFields.length := by
          have := spec.fields.appsEquiv_length κ _ heqv
          have ht := congrArg List.length spec.fields_tys_eq
          simp only [List.length_map, FieldHiList.tys_length] at this ht; omega
        by_cases hvs : vs.length = spec.sizedFields.length
        · have hlen_pair : vs.length = spec.sizedFields.length ∧ vs.length = vFields.length :=
            ⟨hvs, hvs.trans hlen_fields.symm⟩
          by_cases hspl : (intervalsDisjoint (tupleFieldIntervals T spec.sizedFields)
              (taggerIntervals spec.toVariant.tagger) && tupleFieldsAligned T p spec.sizedFields) = true
          · unfold ownValPlace TyApp.ofPoly
            have hspl' := hspl
            rw [Bool.and_eq_true] at hspl'
            rw [evalTyAppPreds_poly_ownPlace_enum_aligned κ h1 hrl htrs hgp hadt hkind hct hnone
              hnotBox hnotUC henum hvf' hget rfl γt p vs hlen_pair hspl'.1 hspl'.2, henum]
            have hfl := spec.fields.evalOwnPlaceFieldList_iff_ownPlaceList κ p γt _ spec.sizedFields vs heqv
            isplit
            · iintro ⟨%id, %off, #Hm, H1, H2, H3⟩; iexists id, off; isplitr; · iexact Hm
              isplitl [H1]; · { iapply hfl.mp; iexact H1 }
              · dsimp only [EnumVariantHiSpec.toVariant]; iframe H2 H3
            · iintro ⟨%id, %off, #Hm, H1, H2, H3⟩; iexists id, off; isplitr; · iexact Hm
              isplitl [H1]; · { iapply hfl.mpr; iexact H1 }
              · dsimp only [EnumVariantHiSpec.toVariant]; iframe H2 H3
          · have hspl_f : (intervalsDisjoint (tupleFieldIntervals T spec.sizedFields)
                (taggerIntervals spec.toVariant.tagger) && tupleFieldsAligned T p spec.sizedFields) = false :=
              Bool.eq_false_iff.mpr hspl
            have heq_un : ownValPlace κ γt p enumPty (.variant d vs) =
                iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
                  live_place_pts T pc.env p (.own 1) (.Variant d (.Tuple mvs))
                    (.Enum vmap dt disc size align) ∗
                  concretizesList κ 64 (vFields.map (fun fid => .poly fid
                    (mkAdtSubApps pc.bundle adt tArgs ((List.range κ.tyArgs.length).map .base)
                      κ.constArgs ((List.range κ.traitArgs.length).map .clause))
                    mConsts'
                    (buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map .base)
                      κ.constArgs ((List.range κ.traitArgs.length).map .clause) trArgs' rTraits')))
                    vs mvs ∗
                  evalOwnNoAddrList κ (evalTyAppPreds κ) (vFields.map (fun fid => .poly fid
                    (mkAdtSubApps pc.bundle adt tArgs ((List.range κ.tyArgs.length).map .base)
                      κ.constArgs ((List.range κ.traitArgs.length).map .clause))
                    mConsts'
                    (buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map .base)
                      κ.constArgs ((List.range κ.traitArgs.length).map .clause) trArgs' rTraits')))
                    γt vs 64) := by
              unfold ownValPlace TyApp.ofPoly; rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
              unfold evalOwnPlacePoly
              dsimp only [EnumVariantHiSpec.toVariant] at hspl_f
              simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox,
                hnotUC, henum, hvf', hget, Bool.false_eq_true, ↓reduceIte,
                EnumVariantHiSpec.toVariant, hvs, hlen_fields, List.length_map, beq_self_eq_true,
                hspl_f]
            isplit
            · rw [heq_un]; iintro ⟨%mvs, _, Hpts, _⟩
              ihave %hal := live_place_pts_enum_aligned pc.env p (.own 1) (.Variant d (.Tuple mvs))
                vmap dt disc size align $$ Hpts
              have hok := enumVariant_splittable_of_nonPacked T p vmap dt disc size align d
                spec.toVariant spec.sizedFields spec.head hnp hal hget rfl
              rw [hok] at hspl_f; cases hspl_f
            · iintro ⟨%id, %off, #Hm, _⟩
              icases sa_enum_splittable_of_meta p vmap dt disc size align d spec.toVariant
                  spec.sizedFields spec.head hnp hget rfl id off $$ Hm with %hok
              rw [hok] at hspl_f; cases hspl_f
        · have hvs_f : (vs.length == spec.sizedFields.length) = false := beq_false_of_ne hvs
          have heq_f : ownValPlace κ γt p enumPty (.variant d vs) = iprop(⌜False⌝) := by
            unfold ownValPlace TyApp.ofPoly; rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
            unfold evalOwnPlacePoly
            simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox,
              hnotUC, henum, hvf', hget, Bool.false_eq_true, ↓reduceIte]; dsimp only [EnumVariantHiSpec.toVariant]
            rw [hvs_f]; rfl
          rw [heq_f]; isplit
          · iintro %hf; cases hf
          · iintro ⟨%id, %off, #Hm, Hfl, _⟩
            icases spec.fields.ownPlaceList_length γt p spec.sizedFields vs $$ Hfl with %heq_bad
            exact absurd heq_bad hvs
    | _ =>
      dsimp only [enumOwnPlace]
      unfold ownValPlace TyApp.ofPoly; rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
      unfold evalOwnPlacePoly
      simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC, henum]
      exact .rfl
  have hshr : ∀ γt q p u, enumSem.shrPlace γt q p u ⊣⊢@{IProp GF}
      enumShrPlace pc vars vmap dt disc size align γt q p u := by
    intro γt q p u
    change shrValPlace κ γt q p enumPty u ⊣⊢@{IProp GF}
      enumShrPlace pc vars vmap dt disc size align γt q p u
    cases u with
    | variant d us =>
      dsimp only [enumShrPlace]
      have hl := hlook d
      cases hvf : vars.find? (fun s => s.disc == d) with
      | none =>
        rw [hvf] at hl
        unfold shrValPlace TyApp.ofPoly; rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]
        unfold evalShrPlacePoly
        simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox,
          hnotUC, henum, hl.1, hl.2]
        exact .rfl
      | some spec =>
        rw [hvf] at hl
        obtain ⟨vName, vFields, hvf', hget, heqv, _⟩ := hl
        have hlen_fields : vFields.length = spec.sizedFields.length := by
          have := spec.fields.appsEquiv_length κ _ heqv
          have ht := congrArg List.length spec.fields_tys_eq
          simp only [List.length_map, FieldHiList.tys_length] at this ht; omega
        by_cases hus : us.length = spec.sizedFields.length
        · have hlen_pair : us.length = spec.sizedFields.length ∧ us.length = vFields.length :=
            ⟨hus, hus.trans hlen_fields.symm⟩
          by_cases hspl : (intervalsDisjoint (tupleFieldIntervals T spec.sizedFields)
              (taggerIntervals spec.toVariant.tagger) && tupleFieldsAligned T p spec.sizedFields) = true
          · unfold shrValPlace TyApp.ofPoly
            have hspl' := hspl
            rw [Bool.and_eq_true] at hspl'
            rw [evalTyAppPreds_poly_shrPlace_enum_aligned κ h1 hrl htrs hgp hadt hkind hct hnone
              hnotBox hnotUC henum hvf' hget rfl γt q p us hlen_pair hspl'.1 hspl'.2, henum]
            have hfl := spec.fields.evalShrPlaceFieldList_iff_shrPlaceList κ q p γt _ spec.sizedFields us heqv
            isplit
            · iintro ⟨%id, %off, #Hm, H1, H2, H3⟩; iexists id, off; isplitr; · iexact Hm
              isplitl [H1]; · { iapply hfl.mp; iexact H1 }
              · dsimp only [EnumVariantHiSpec.toVariant]; iframe H2 H3
            · iintro ⟨%id, %off, #Hm, H1, H2, H3⟩; iexists id, off; isplitr; · iexact Hm
              isplitl [H1]; · { iapply hfl.mpr; iexact H1 }
              · dsimp only [EnumVariantHiSpec.toVariant]; iframe H2 H3
          · have hspl_f : (intervalsDisjoint (tupleFieldIntervals T spec.sizedFields)
                (taggerIntervals spec.toVariant.tagger) && tupleFieldsAligned T p spec.sizedFields) = false :=
              Bool.eq_false_iff.mpr hspl
            unfold shrValPlace TyApp.ofPoly
            rw [evalTyAppPreds_poly_shrPlace_enum_unaligned κ h1 hrl htrs hgp hadt hkind hct hnone
              hnotBox hnotUC henum hvf' hget rfl γt q p us hspl_f]
            isplit
            · iintro %hf; cases hf
            · iintro ⟨%id, %off, #Hm, _⟩
              icases sa_enum_splittable_of_meta p vmap dt disc size align d spec.toVariant
                  spec.sizedFields spec.head hnp hget rfl id off $$ Hm with %hok
              rw [hok] at hspl_f; cases hspl_f
        · have hus_f : (us.length == spec.sizedFields.length) = false := beq_false_of_ne hus
          have heq_f : shrValPlace κ γt q p enumPty (.variant d us) = iprop(⌜False⌝) := by
            unfold shrValPlace TyApp.ofPoly; rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]
            unfold evalShrPlacePoly
            simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox,
              hnotUC, henum, hvf', hget, Bool.false_eq_true, ↓reduceIte]; dsimp only [EnumVariantHiSpec.toVariant]
            rw [hus_f]; rfl
          rw [heq_f]; isplit
          · iintro %hf; cases hf
          · iintro ⟨%id, %off, #Hm, Hsl, _⟩
            icases spec.fields.shrPlaceList_length γt q p spec.sizedFields us $$ Hsl with %heq_bad
            exact absurd heq_bad hus
    | _ =>
      dsimp only [enumShrPlace]
      unfold shrValPlace TyApp.ofPoly; rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]
      unfold evalShrPlacePoly
      simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC, henum]
      exact .rfl
  have hona : ∀ γt v, enumSem.ownNoAddr γt v ⊣⊢@{IProp GF} enumOwnNoAddr vars γt v := by
    intro γt v; change ownValNoAddr κ γt enumPty v ⊣⊢@{IProp GF} enumOwnNoAddr vars γt v
    unfold ownValNoAddr TyApp.ofPoly; rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp]
    cases v with
    | bot | loanMut _ | loanShr _ _ => exact .rfl
    | variant d vs =>
      dsimp only [enumOwnNoAddr]; rw [hadt, hct]; dsimp only; rw [hkind]; dsimp only
      rw [hnone]; simp only [hnotBox, hnotUC, henum, Bool.false_eq_true, ↓reduceIte]
      have hl := hlook d
      cases hvf : vars.find? (fun s => s.disc == d) with
      | none => rw [hvf] at hl; rw [hl.1, hl.2]; exact .rfl
      | some spec =>
        rw [hvf] at hl; obtain ⟨_, vFields, hvf', hget, heqv, _⟩ := hl
        rw [hvf', hget]; dsimp only
        have hlen_fields : vFields.length = spec.fields.len := by
          have := spec.fields.appsEquiv_length κ _ heqv; simp only [List.length_map] at this; exact this
        have heq_na := spec.fields.evalOwnNoAddrList_iff_ownNoAddrList κ γt _ vs heqv
        isplit
        · iintro ⟨_, Hna⟩; iapply heq_na.mp; iexact Hna
        · iintro Hna
          ihave %heq_bad := spec.fields.ownNoAddrList_length γt vs $$ Hna
          isplitr; · { ipureintro; exact heq_bad.trans hlen_fields.symm }
          · iapply heq_na.mpr; iexact Hna
    | _ =>
      dsimp only [enumOwnNoAddr]; rw [hadt, hct]; dsimp only; rw [hkind]; dsimp only
      rw [hnone]; simp only [hnotBox, hnotUC, henum, Bool.false_eq_true, ↓reduceIte]; exact .rfl
  refine ⟨vmap, dt, disc, size, align, henum, hnodup, hvmap_eq, hnp,
    fun v => ⟨evalPolyTySem_shareSteps_eq_zero hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty
      SemCtxShareWf.empty κ hz hres hShareable v,
      evalPolyTySem_unshareSteps_eq_zero hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty
      SemCtxShareWf.empty κ hz hres hShareable v⟩,
    hown, hshr, ?_, ?_, ?_⟩
  · intro d us spec hvf
    change unshareMaskPoly κ SemCtxShareWf.empty enumPty (.variant d us) ⊆ spec.fields.unshareMaskList us
    unfold unshareMaskPoly TyApp.ofPoly; rw [← TyApp.polyWith_true, unshareMaskApp_polyWith]
    unfold unshareMaskPolyApp; simp only [h1w, hrl, htrs, hgp]; rw [hadt, hct]; dsimp only
    rw [hkind]; dsimp only
    split
    · rename_i hbad; rw [hnone] at hbad; cases hbad
    · simp only [hnotBox, hnotUC, henum, Bool.false_eq_true, ↓reduceIte]
      have hl := hlook d; rw [hvf] at hl
      obtain ⟨_, vFields, hvf', hget, _, hmask⟩ := hl
      rw [hvf', hget]; dsimp only [EnumVariantHiSpec.toVariant]
      split
      · exact spec.fields.unshareMaskFieldList_sub κ _ us hmask
      · exact LawfulSet.empty_subset
  · intro _hs; exact enumSem_send_of_iff hown hona
  · intro _hs; exact enumSem_sync_of_iff hshr

/-! ### `enumHiTyRelWithSem`, `enumHiTyRel`, & `enumHiTyRel_of_polyEnum` -/

/-- Layer-2 `ownRel` for N-variant enums over `EnumHiCarrier vars`. -/
def enumOwnRel (vars : List (EnumVariantHiSpec T GF Eff pc))
    (γt : LLBCThreadId) (a : EnumHiCarrier vars) (v : LLBCVal) : IProp GF :=
  match v with
  | .variant d vs =>
    if (vars[a.1]).disc == d then (vars[a.1]).fields.ownRelList γt a.2 vs else iprop(⌜False⌝)
  | _ => iprop(⌜False⌝)

/-- Layer-2 `hiOwnVal` for N-variant enums over `EnumHiCarrier vars`. -/
def enumHiOwnVal (vars : List (EnumVariantHiSpec T GF Eff pc))
    (γt : LLBCThreadId) (a : EnumHiCarrier vars) (mv : MrValue) : IProp GF :=
  match mv with
  | .Variant d (.Tuple mvs) =>
    if (vars[a.1]).disc == d then (vars[a.1]).fields.hiOwnValList γt a.2 mvs else iprop(⌜False⌝)
  | _ => iprop(⌜False⌝)

/-- Layer-2 `hiDerefTok` for N-variant enums over `vars`. -/
def enumHiDerefTok (vars : List (EnumVariantHiSpec T GF Eff pc)) (mv : MrValue) : IProp GF :=
  match mv with
  | .Variant d (.Tuple mvs) =>
    match vars.find? (fun s => s.disc == d) with
    | some spec => spec.fields.hiDerefTokList mvs
    | none => iprop(⌜False⌝)
  | _ => iprop(⌜False⌝)

/-- Layer-2 `shrRel` for N-variant enums (`Fractional` when `a.1 = w.1`, `False` on mismatch). -/
def enumShrRel (vars : List (EnumVariantHiSpec T GF Eff pc))
    (γt : LLBCThreadId) (q : Qp) (a : EnumHiCarrier vars) (w : EnumShrWit vars)
    (u : LLBCVal) : IProp GF :=
  match u with
  | .variant d us =>
    if h : a.1 = w.1 ∧ (vars[a.1]).disc == d then
      (vars[a.1]).fields.shrRelList γt q a.2 (h.1.symm ▸ w.2) us
    else iprop(⌜False⌝)
  | _ => iprop(⌜False⌝)

/-- Layer-2 `hiUnshareMask` for N-variant enums. -/
def enumHiUnshareMask (vars : List (EnumVariantHiSpec T GF Eff pc))
    (a : EnumHiCarrier vars) (w : EnumShrWit vars) (u : LLBCVal) : CoPset :=
  match u with
  | .variant d us =>
    if h : a.1 = w.1 ∧ (vars[a.1]).disc == d then
      (vars[a.1]).fields.hiUnshareMaskList a.2 (h.1.symm ▸ w.2) us
    else ∅
  | _ => ∅

/-- Per-variant Layer-1 destructor ITree for N-variant enums. -/
def enumDropItree (vars : List (EnumVariantHiSpec T GF Eff pc))
    (a : EnumHiCarrier vars) : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit :=
  (vars[a.1]).fields.dropItree a.2

private theorem sa_enum_ownPlace_variant {pc : ProgCtx T}
    {vars : List (EnumVariantHiSpec T GF Eff pc)}
    {enumSem : SemTyInterp T GF pc} (br : EnumSemBridge pc vars enumSem)
    {γt : LLBCThreadId} {p : MrPlace} {d : Int} {vs : List LLBCVal}
    {spec : EnumVariantHiSpec T GF Eff pc}
    (hvf : vars.find? (fun s => s.disc == d) = some spec) :
    enumSem.ownPlace γt p (.variant d vs) ⊢@{IProp GF}
      iprop(∃ id off, place_meta T p (.Enum br.vmap br.dt br.disc br.size br.align) id off ∗
        spec.fields.ownPlaceList γt p spec.sizedFields vs ∗
        enumTagSlices (T := T) id off 1 spec.tagger ∗
        enumGapSlices (T := T) id off 1 br.size spec.sizedFields spec.tagger) := by
  refine (br.ownPlace_iff γt p (.variant d vs)).1.trans ?_
  dsimp only [enumOwnPlace]; rw [hvf]; try exact .rfl

private theorem sa_enum_shrPlace_variant {pc : ProgCtx T}
    {vars : List (EnumVariantHiSpec T GF Eff pc)}
    {enumSem : SemTyInterp T GF pc} (br : EnumSemBridge pc vars enumSem)
    {γt : LLBCThreadId} {q : Qp} {p : MrPlace} {d : Int} {us : List LLBCVal}
    {spec : EnumVariantHiSpec T GF Eff pc}
    (hvf : vars.find? (fun s => s.disc == d) = some spec) :
    enumSem.shrPlace γt q p (.variant d us) ⊢@{IProp GF}
      iprop(∃ id off, place_meta T p (.Enum br.vmap br.dt br.disc br.size br.align) id off ∗
        spec.fields.shrPlaceList γt q p spec.sizedFields us ∗
        enumTagSlices (T := T) id off q spec.tagger ∗
        enumGapSlices (T := T) id off q br.size spec.sizedFields spec.tagger) := by
  refine (br.shrPlace_iff γt q p (.variant d us)).1.trans ?_
  dsimp only [enumShrPlace]; rw [hvf]; try exact .rfl

private theorem enum_hi_share (vars : List (EnumVariantHiSpec T GF Eff pc))
    (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
    (γt : LLBCThreadId) (p : MrPlace) (a : EnumHiCarrier vars) (v : LLBCVal)
    (E F : CoPset) (hsub : ↑syncN ⊆ E) :
    enumOwnRel vars γt a v ∗ enumSem.ownPlace γt p v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ (w : EnumShrWit vars) (u : LLBCVal), ⌜ShareRel v u⌝ ∗
        enumShrRel vars γt 1 a w u ∗ enumSem.shrPlace γt 1 p u ∗ NaPool γt F := by
  cases v with
  | variant d vs =>
    dsimp only [enumOwnRel]
    by_cases hdisc : ((vars[a.1]).disc == d) = true
    · simp only [hdisc, ↓reduceIte]; iintro ⟨Hown, Hpl, Hpool⟩
      have hdeq : (vars[a.1]).disc = d := beq_iff_eq.mp hdisc
      have hvf0 := sa_enum_find?_eq_some_of_nodup (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc) vars a.1 br.vars_nodup
      have hvf : vars.find? (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc == d) = some (vars[a.1]) := by
        rw [← hdeq]; exact hvf0
      icases sa_enum_ownPlace_variant br hvf $$ Hpl with ⟨%id, %off, #Hm, Hfl, Htg, Hgs⟩
      imod ((vars[a.1]).fields.hi_share_list γt p E hsub a.2 (vars[a.1]).sizedFields vs F) $$
        [Hown Hfl Hpool] with ⟨%w_f, %us, %hfa, Hshr, Hspl, Hpool'⟩
      · iframe Hown Hfl Hpool
      imodintro; iexists ⟨a.1, w_f⟩, (.variant d us)
      isplitr; · ipureintro; exact .variant hfa
      isplitl [Hshr]; · { dsimp only [enumShrRel]; rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hdisc⟩)]; iexact Hshr }
      isplitr [Hpool']
      · iapply (br.shrPlace_iff γt 1 p (.variant d us)).mpr
        dsimp only [enumShrPlace]; rw [hvf]; iexists id, off; isplitr; · iexact Hm
        iframe Hspl Htg Hgs
      · iexact Hpool'
    · have hdiscf : ((vars[a.1]).disc == d) = false := Bool.eq_false_iff.mpr hdisc
      simp only [hdiscf, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%hf, _⟩; cases hf
  | _ => dsimp only [enumOwnRel]; iintro ⟨%hf, _⟩; cases hf

private theorem enum_hi_unshare (vars : List (EnumVariantHiSpec T GF Eff pc))
    (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
    (γt : LLBCThreadId) (p : MrPlace) (a : EnumHiCarrier vars) (w : EnumShrWit vars)
    (u : LLBCVal) (E F : CoPset) (hsub : enumHiUnshareMask vars a w u ⊆ E) :
    enumShrRel vars γt 1 a w u ∗ enumSem.shrPlace γt 1 p u ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v', ⌜ShareRel v' u⌝ ∗
        enumOwnRel vars γt a v' ∗ enumSem.ownPlace γt p v' ∗ NaPool γt F := by
  cases u with
  | variant d us =>
    dsimp only [enumShrRel, enumHiUnshareMask] at hsub ⊢
    by_cases h : a.1 = w.1 ∧ (vars[a.1]).disc == d
    · rw [dite_eq_left_of_eq_true (eq_true h)] at hsub ⊢
      rcases w with ⟨w_id, w_val⟩
      obtain ⟨h1, h2⟩ := h; dsimp only at h1 h2; subst w_id
      iintro ⟨Hshr, Hspl, Hpool⟩
      have hdeq : (vars[a.1]).disc = d := beq_iff_eq.mp h2
      have hvf0 := sa_enum_find?_eq_some_of_nodup (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc) vars a.1 br.vars_nodup
      have hvf : vars.find? (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc == d) = some (vars[a.1]) := by
        rw [← hdeq]; exact hvf0
      icases sa_enum_shrPlace_variant br hvf $$ Hspl with ⟨%id, %off, #Hm, Hsl, Htg, Hgs⟩
      imod ((vars[a.1]).fields.hi_unshare_list γt p E a.2 w_val
          (vars[a.1]).sizedFields us F hsub) $$ [Hshr Hsl Hpool] with
        ⟨%vs', %hfa, Hown', Hpl', Hpool'⟩
      · iframe Hshr Hsl Hpool
      imodintro; iexists (.variant d vs')
      isplitr; · ipureintro; exact .variant hfa
      isplitl [Hown']; · { dsimp only [enumOwnRel]; simp only [h2, ↓reduceIte]; iexact Hown' }
      isplitr [Hpool']
      · iapply (br.ownPlace_iff γt p (.variant d vs')).mpr
        dsimp only [enumOwnPlace]; rw [hvf]; iexists id, off; isplitr; · iexact Hm
        iframe Hpl' Htg Hgs
      · iexact Hpool'
    · rw [dite_eq_right_of_eq_false (eq_false h)]; iintro ⟨%hf, _⟩; cases hf
  | _ => dsimp only [enumShrRel]; iintro ⟨%hf, _⟩; cases hf

private theorem enum_hi_load_val (vars : List (EnumVariantHiSpec T GF Eff pc))
    (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
    (γt : LLBCThreadId) (p : MrPlace) (a : EnumHiCarrier vars) (v : LLBCVal) :
    enumOwnRel vars γt a v ∗ enumSem.ownPlace γt p v ⊢@{IProp GF}
      ∃ mv, live_place_pts T pc.env p (.own 1) mv enumSem.resolvedTy.ty ∗
        val_valid T pc.env mv enumSem.resolvedTy.ty ∗
        enumHiOwnVal vars γt a mv := by
  cases v with
  | variant d vs =>
    dsimp only [enumOwnRel]
    by_cases hdisc : ((vars[a.1]).disc == d) = true
    · simp only [hdisc, ↓reduceIte]; iintro ⟨Hown, Hpl⟩
      have hdeq : (vars[a.1]).disc = d := beq_iff_eq.mp hdisc
      have hvf0 := sa_enum_find?_eq_some_of_nodup (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc) vars a.1 br.vars_nodup
      have hvf : vars.find? (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc == d) = some (vars[a.1]) := by
        rw [← hdeq]; exact hvf0
      have hget : br.vmap.get d = some (vars[a.1]).toVariant := by rw [br.vmap_eq d, hvf]; rfl
      have hwf_e : (Ty.Enum br.vmap br.dt br.disc br.size br.align).Wf T pc.env.prog := by
        have := enumSem.tyWf.ty_wf; rw [br.ty_eq] at this; exact this
      have hflay := sa_enum_variant_fields_layout pc.env.prog br.vmap br.dt br.disc br.size br.align
        hwf_e d (vars[a.1]) hget
      icases sa_enum_ownPlace_variant br hvf $$ Hpl with ⟨%id, %off, #Hm, Hfl, Htg, Hgs⟩
      icases sa_enum_splittable_of_meta p br.vmap br.dt br.disc br.size br.align d
          (vars[a.1]).toVariant (vars[a.1]).sizedFields (vars[a.1]).head br.nonPacked
          hget rfl id off $$ Hm with %hspl
      rw [Bool.and_eq_true] at hspl
      icases (vars[a.1]).fields.hi_load_val_list γt p a.2 (vars[a.1]).sizedFields vs
          (vars[a.1]).fields_tys_eq hflay $$ [Hown Hfl] with ⟨%mvs, %hlen, Hpts_list, Hval_list, Hmv_list⟩
      · iframe Hown Hfl
      iexists (.Variant d (.Tuple mvs))
      isplitl [Hpts_list Htg Hgs]
      · rw [br.ty_eq]
        iapply (live_place_pts_enum_fields_split pc.env p d mvs br.vmap br.dt br.disc br.size
          br.align (vars[a.1]).toVariant (vars[a.1]).sizedFields (vars[a.1]).head
          hwf_e hget rfl hspl.1 hspl.2).mpr
        iexists id, off; isplitr; · iexact Hm
        isplitr; · { ipureintro; exact hlen }
        dsimp only [EnumVariantHiSpec.toVariant]; iframe Hpts_list Htg Hgs
      isplitr [Hmv_list]
      · rw [br.ty_eq]; simp only [val_valid]; rw [hget]; dsimp only [EnumVariantHiSpec.toVariant]
        simp only [val_valid]
        isplitr; · { ipureintro; simp [SpecList.len, hlen] }
        · iexact Hval_list
      · dsimp only [enumHiOwnVal]; simp only [hdisc, ↓reduceIte]; iexact Hmv_list
    · have hdiscf : ((vars[a.1]).disc == d) = false := Bool.eq_false_iff.mpr hdisc
      simp only [hdiscf, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%hf, _⟩; cases hf
  | _ => dsimp only [enumOwnRel]; iintro ⟨%hf, _⟩; cases hf

private theorem enum_hi_store_val (vars : List (EnumVariantHiSpec T GF Eff pc))
    (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
    (γt : LLBCThreadId) (p' : MrPlace) (a : EnumHiCarrier vars) (mv : MrValue)
    (E : CoPset) (hsub : ↑syncN ⊆ E) :
    live_place_pts T pc.env p' (.own 1) mv enumSem.resolvedTy.ty ∗
      enumHiOwnVal vars γt a mv ⊢@{IProp GF}
      |={E}=> ∃ v', enumOwnRel vars γt a v' ∗ enumSem.ownPlace γt p' v' := by
  cases mv with
  | Variant d inner =>
    cases inner with
    | Tuple mvs =>
      dsimp only [enumHiOwnVal]
      by_cases hdisc : ((vars[a.1]).disc == d) = true
      · simp only [hdisc, ↓reduceIte]; rw [br.ty_eq]; iintro ⟨Hpts, Hmv⟩
        have hdeq : (vars[a.1]).disc = d := beq_iff_eq.mp hdisc
        have hvf0 := sa_enum_find?_eq_some_of_nodup (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc) vars a.1 br.vars_nodup
        have hvf : vars.find? (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc == d) = some (vars[a.1]) := by
          rw [← hdeq]; exact hvf0
        have hget : br.vmap.get d = some (vars[a.1]).toVariant := by rw [br.vmap_eq d, hvf]; rfl
        have hwf_e : (Ty.Enum br.vmap br.dt br.disc br.size br.align).Wf T pc.env.prog := by
          have := enumSem.tyWf.ty_wf; rw [br.ty_eq] at this; exact this
        have hflay := sa_enum_variant_fields_layout pc.env.prog br.vmap br.dt br.disc br.size br.align
          hwf_e d (vars[a.1]) hget
        ihave %hal := live_place_pts_enum_aligned pc.env p' (.own 1) (.Variant d (.Tuple mvs))
          br.vmap br.dt br.disc br.size br.align $$ Hpts
        have hspl := enumVariant_splittable_of_nonPacked T p' br.vmap br.dt br.disc br.size br.align d
          (vars[a.1]).toVariant (vars[a.1]).sizedFields (vars[a.1]).head br.nonPacked hal hget rfl
        rw [Bool.and_eq_true] at hspl
        icases (live_place_pts_enum_fields_split pc.env p' d mvs br.vmap br.dt br.disc br.size
            br.align (vars[a.1]).toVariant (vars[a.1]).sizedFields (vars[a.1]).head
            hwf_e hget rfl hspl.1 hspl.2).mp $$ Hpts with
          ⟨%id, %off, #Hm, _, Hpts_list, Htg, Hgs⟩
        imod ((vars[a.1]).fields.hi_store_val_list γt p' E hsub a.2 (vars[a.1]).sizedFields mvs
            (vars[a.1]).fields_tys_eq hflay) $$ [Hpts_list Hmv] with ⟨%vs', Hown', Hpl'⟩
        · iframe Hpts_list Hmv
        imodintro; iexists (.variant d vs')
        isplitl [Hown']; · { dsimp only [enumOwnRel]; simp only [hdisc, ↓reduceIte]; iexact Hown' }
        iapply (br.ownPlace_iff γt p' (.variant d vs')).mpr
        dsimp only [enumOwnPlace]; rw [hvf]; iexists id, off; isplitr; · iexact Hm
        dsimp only [EnumVariantHiSpec.toVariant]; iframe Hpl' Htg Hgs
      · have hdiscf : ((vars[a.1]).disc == d) = false := Bool.eq_false_iff.mpr hdisc
        simp only [hdiscf, Bool.false_eq_true, ↓reduceIte]; iintro ⟨_, %hf⟩; cases hf
    | _ => dsimp only [enumHiOwnVal]; iintro ⟨_, %hf⟩; cases hf
  | _ => dsimp only [enumHiOwnVal]; iintro ⟨_, %hf⟩; cases hf

/-- Generic Layer-2 N-variant `enum E<T1..Tk>` `HiTyRel` combinator over any `EnumSemBridge`. -/
def enumHiTyRelWithSem (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem) :
    HiTyRel T GF Eff pc where
  HiTy := EnumHiCarrier vars
  ShrWit := EnumShrWit vars
  inh := ⟨⟨⟨0, hne⟩, (vars[0]'hne).fields.inh.default⟩⟩
  semInterp := enumSem
  zeroShareSteps := br.zeroShareSteps
  ownRel := enumOwnRel vars
  hiOwnVal := enumHiOwnVal vars
  shrRel := enumShrRel vars
  ownRel_wf γt a v := by
    cases v with
    | variant d vs =>
      dsimp only [enumOwnRel]
      by_cases hdisc : ((vars[a.1]).disc == d) = true
      · simp only [hdisc, ↓reduceIte]; iintro Hown
        icases (vars[a.1]).fields.ownRelList_wf γt a.2 vs $$ Hown with %hwf; ipureintro
        simp only [LLBCVal.isUnshared_variant, LLBCVal.hasNoLoans_variant, LLBCVal.hasNoBot_variant]
        exact ⟨hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, sa_enum_hasNoOuterAdt_variant_of_tuple hwf.2.2.2.2⟩
      · have hdiscf : ((vars[a.1]).disc == d) = false := Bool.eq_false_iff.mpr hdisc
        simp only [hdiscf, Bool.false_eq_true, ↓reduceIte]; exact sa_false_entails
    | _ => dsimp only [enumOwnRel]; exact sa_false_entails
  shrRel_wf γt q a w u := by
    cases u with
    | variant d us =>
      dsimp only [enumShrRel]
      by_cases h : a.1 = w.1 ∧ (vars[a.1]).disc == d
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        rcases w with ⟨w_id, w_val⟩
        obtain ⟨h1, _⟩ := h; dsimp only at h1; subst w_id
        iintro Hshr
        icases (vars[a.1]).fields.shrRelList_wf γt q a.2 w_val us $$ Hshr with %hwf; ipureintro
        simp only [LLBCVal.hasNoLoans_variant, LLBCVal.hasNoBot_variant]
        exact ⟨hwf.2.1, hwf.2.2.1, sa_enum_hasNoOuterAdt_variant_of_tuple hwf.2.2.2⟩
      · rw [dite_eq_right_of_eq_false (eq_false h)]; exact sa_false_entails
    | _ => dsimp only [enumShrRel]; exact sa_false_entails
  shrRel_fractional γt a w u := by
    cases u with
    | variant d us =>
      dsimp only [enumShrRel]
      by_cases h : a.1 = w.1 ∧ (vars[a.1]).disc == d
      · simp only [dite_eq_left_of_eq_true (eq_true h)]
        rcases w with ⟨w_id, w_val⟩
        obtain ⟨h1, _⟩ := h; dsimp only at h1; subst w_id
        exact (vars[a.1]).fields.shrRelList_fractional γt a.2 w_val us
      · simp only [dite_eq_right_of_eq_false (eq_false h)]; exact sa_fractional_false
    | _ => dsimp only [enumShrRel]; exact sa_fractional_false
  hiUnshareMask := enumHiUnshareMask vars
  hiUnshareMask_sub a w u := by
    cases u with
    | variant d us =>
      dsimp only [enumHiUnshareMask]
      by_cases h : a.1 = w.1 ∧ (vars[a.1]).disc == d
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        rcases w with ⟨w_id, w_val⟩
        obtain ⟨h1, _⟩ := h; dsimp only at h1; subst w_id
        exact (vars[a.1]).fields.hiUnshareMaskList_sub a.2 w_val us
      · rw [dite_eq_right_of_eq_false (eq_false h)]; exact LawfulSet.empty_subset
    | _ => exact LawfulSet.empty_subset
  hi_share γt p a v E F hsub := enum_hi_share vars enumSem br γt p a v E F hsub
  hi_unshare γt p a w u E F hsub := enum_hi_unshare vars enumSem br γt p a w u E F hsub
  hi_load_val γt p a v _ := enum_hi_load_val vars enumSem br γt p a v
  hiDerefTok := enumHiDerefTok vars
  hiDerefTok_timeless mv := by
    cases mv with
    | Variant d inner =>
      cases inner with
      | Tuple mvs =>
        dsimp only [enumHiDerefTok]
        cases vars.find? (fun s => s.disc == d) with
        | none => infer_instance
        | some spec => exact spec.fields.hiDerefTokList_timeless mvs
      | _ => dsimp only [enumHiDerefTok]; infer_instance
    | _ => dsimp only [enumHiDerefTok]; infer_instance
  hiOwnVal_acc_deref γt a mv := by
    cases mv with
    | Variant d inner =>
      cases inner with
      | Tuple mvs =>
        dsimp only [enumHiOwnVal, enumHiDerefTok]
        by_cases hdisc : ((vars[a.1]).disc == d) = true
        · simp only [hdisc, ↓reduceIte]
          have hdeq : (vars[a.1]).disc = d := beq_iff_eq.mp hdisc
          have hvf0 := sa_enum_find?_eq_some_of_nodup (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc) vars a.1 br.vars_nodup
          have hvf : vars.find? (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc == d) = some (vars[a.1]) := by
            rw [← hdeq]; exact hvf0
          rw [hvf]; exact (vars[a.1]).fields.hiOwnValList_acc_deref γt a.2 mvs
        · have hdiscf : ((vars[a.1]).disc == d) = false := Bool.eq_false_iff.mpr hdisc
          simp only [hdiscf, Bool.false_eq_true, ↓reduceIte]; exact sa_false_entails
      | _ => dsimp only [enumHiOwnVal]; exact sa_false_entails
    | _ => dsimp only [enumHiOwnVal]; exact sa_false_entails
  hi_check_deref SpawnOblig Ms tid mv := by
    rw [br.ty_eq]
    cases mv with
    | Variant d inner =>
      cases inner with
      | Tuple mvs =>
        dsimp only [enumHiDerefTok]
        cases hvf : vars.find? (fun s => s.disc == d) with
        | none => exact sa_false_entails
        | some spec =>
          have hget : br.vmap.get d = some spec.toVariant := by rw [br.vmap_eq d, hvf]; rfl
          exact iwp_checkValueDerefLang_enum SpawnOblig NoErrPost tid pc.env d (.Tuple mvs)
            br.vmap br.dt br.disc br.size br.align (.Tuple spec.sizedFields spec.head none) spec.tagger
            _ _ hget
            (iwp_checkValueDerefLang_tuple SpawnOblig NoErrPost tid pc.env mvs spec.sizedFields spec.head
              _ _ (spec.fields.checkTupleFieldsDerefLang_of_hiDerefTokList SpawnOblig Ms tid mvs
                spec.sizedFields spec.fields_tys_eq))
      | _ => dsimp only [enumHiDerefTok]; exact sa_false_entails
    | _ => dsimp only [enumHiDerefTok]; exact sa_false_entails
  hi_store_val γt p' a mv E _ hsub := enum_hi_store_val vars enumSem br γt p' a mv E hsub
  dropItree := enumDropItree vars

/-- Direct Layer-2 N-variant `enum E<T1..Tk>` `HiTyRel` combinator. -/
def enumHiTyRel (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T pc.env.prog)
    (hnodup : (vars.map (·.disc)).Nodup)
    (hmap : ∀ d, vmap.get d = (vars.find? (fun s => s.disc == d)).map (·.toVariant))
    (hnp : NonPackedTy T (.Enum vmap dt disc size align) = true) : HiTyRel T GF Eff pc :=
  enumHiTyRelWithSem vars hne (enumSemTyInterp pc vars vmap dt disc size align hwf hmap hnp)
    (enumSemBridge_direct pc vars vmap dt disc size align hwf hnodup hmap hnp)

/-- Layer-2 N-variant `enum E<T1..Tk>` `HiTyRel` combinator over `PolyTyDef.Adt` `.Enum`. -/
noncomputable def enumHiTyRel_of_polyEnum
    (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc SemCtx.empty)
    (hz : κ.ShareStepsZero)
    {enumPty : PolyTyId} {rty : ResolvedTy} {declId : Nat}
    {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator}
    {size : Size} {align : Align}
    (hres : κ.resolvePoly? enumPty false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle enumPty = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Enum variants)
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (henum : rty.ty = .Enum vmap dt disc size align)
    (hShareable : ShareablePoly κ enumPty)
    (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (hnodup : (vars.map (·.disc)).Nodup)
    (hcov : ∀ d var, vmap.get d = some var → ∃ spec ∈ vars, spec.disc = d)
    (hVars : List.Forall₂ (fun pv spec =>
      spec.disc = pv.2.1 ∧ vmap.get pv.2.1 = some spec.toVariant ∧
      spec.fields.appsEquiv κ (pv.2.2.map (fun fid =>
        .poly fid (polyAdtSubApps pc κ adt tArgs) mConsts' (polyAdtSubTrArgs pc κ trArgs' rTraits'))) ∧
      spec.fields.appsMaskSub κ (pv.2.2.map (fun fid =>
        .poly fid (polyAdtSubApps pc κ adt tArgs) mConsts' (polyAdtSubTrArgs pc κ trArgs' rTraits'))))
      variants vars) :
    HiTyRel T GF Eff pc :=
  enumHiTyRelWithSem vars hne
    (evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty κ hres hShareable)
    (enumSemBridge_of_polyEnum hFuel κ hz hres hgp hadt hkind hct hnotBox hnotUC henum
      hShareable vars hnodup hcov hVars)

/-! ### Marker Preservation & Downcast / Construction Accessors for Enums -/

section EnumMarkersAndAccessors

theorem enumHiTyRelWithSem_hiCopy (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
    [hc : EnumAllCopy vars] :
    HiCopy (enumHiTyRelWithSem vars hne enumSem br) where
  ownRel_persistent γt a v := by
    haveI := hc.get a.1
    cases v with
    | variant d vs =>
      dsimp only [enumHiTyRelWithSem, enumOwnRel]
      split
      · exact (vars[a.1]).fields.ownRelList_persistent γt a.2 vs
      · infer_instance
    | _ => dsimp only [enumHiTyRelWithSem, enumOwnRel]; infer_instance
  ownRel_timeless γt a v := by
    haveI := hc.get a.1
    cases v with
    | variant d vs =>
      dsimp only [enumHiTyRelWithSem, enumOwnRel]
      split
      · exact (vars[a.1]).fields.ownRelList_timeless γt a.2 vs
      · infer_instance
    | _ => dsimp only [enumHiTyRelWithSem, enumOwnRel]; infer_instance
  ownRel_deepFreeze γt a v := by
    haveI := hc.get a.1
    cases v with
    | variant d vs =>
      dsimp only [enumHiTyRelWithSem, enumOwnRel]
      split
      · iintro Hown
        icases (vars[a.1]).fields.ownRelList_deepFreeze γt a.2 vs $$ Hown with %hdf
        ipureintro; simp [LLBCVal.isDeepFreezeVal_variant, hdf]
      · exact sa_false_entails
    | _ => dsimp only [enumHiTyRelWithSem, enumOwnRel]; exact sa_false_entails
  hiOwnVal_persistent γt a mv := by
    haveI := hc.get a.1
    cases mv with
    | Variant d inner =>
      cases inner with
      | Tuple mvs =>
        dsimp only [enumHiTyRelWithSem, enumHiOwnVal]
        split
        · exact (vars[a.1]).fields.hiOwnValList_persistent γt a.2 mvs
        · infer_instance
      | _ => dsimp only [enumHiTyRelWithSem, enumHiOwnVal]; infer_instance
    | _ => dsimp only [enumHiTyRelWithSem, enumHiOwnVal]; infer_instance
  hiOwnVal_timeless γt a mv := by
    haveI := hc.get a.1
    cases mv with
    | Variant d inner =>
      cases inner with
      | Tuple mvs =>
        dsimp only [enumHiTyRelWithSem, enumHiOwnVal]
        split
        · exact (vars[a.1]).fields.hiOwnValList_timeless γt a.2 mvs
        · infer_instance
      | _ => dsimp only [enumHiTyRelWithSem, enumHiOwnVal]; infer_instance
    | _ => dsimp only [enumHiTyRelWithSem, enumHiOwnVal]; infer_instance

instance instHiCopyEnumHiTyRel (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T pc.env.prog)
    (hnodup : (vars.map (·.disc)).Nodup)
    (hmap : ∀ d, vmap.get d = (vars.find? (fun s => s.disc == d)).map (·.toVariant))
    (hnp : NonPackedTy T (.Enum vmap dt disc size align) = true) [EnumAllCopy vars] :
    HiCopy (enumHiTyRel vars hne vmap dt disc size align hwf hnodup hmap hnp) :=
  enumHiTyRelWithSem_hiCopy vars hne _ _

theorem enumHiTyRelWithSem_hiPureDrop (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
    [hd : EnumAllPureDrop vars] :
    HiPureDrop (enumHiTyRelWithSem vars hne enumSem br) :=
  ⟨fun a => by
    haveI := hd.get a.1
    dsimp only [enumHiTyRelWithSem, enumDropItree]
    exact (vars[a.1]).fields.dropItree_eq_pure a.2⟩

instance instHiPureDropEnumHiTyRel (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T pc.env.prog)
    (hnodup : (vars.map (·.disc)).Nodup)
    (hmap : ∀ d, vmap.get d = (vars.find? (fun s => s.disc == d)).map (·.toVariant))
    (hnp : NonPackedTy T (.Enum vmap dt disc size align) = true) [EnumAllPureDrop vars] :
    HiPureDrop (enumHiTyRel vars hne vmap dt disc size align hwf hnodup hmap hnp) :=
  enumHiTyRelWithSem_hiPureDrop vars hne _ _

theorem enumHiTyRelWithSem_hiSend (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
    [hs : EnumAllSend vars] :
    HiSend (enumHiTyRelWithSem vars hne enumSem br) where
  sem_send := br.send_of_vars inferInstance
  ownRel_send γt₁ γt₂ a v := by
    haveI := hs.get a.1
    cases v with
    | variant d vs =>
      dsimp only [enumHiTyRelWithSem, enumOwnRel]
      split
      · exact (vars[a.1]).fields.ownRelList_send γt₁ γt₂ a.2 vs
      · exact .rfl
    | _ => exact .rfl
  hiOwnVal_send γt₁ γt₂ a mv := by
    haveI := hs.get a.1
    cases mv with
    | Variant d inner =>
      cases inner with
      | Tuple mvs =>
        dsimp only [enumHiTyRelWithSem, enumHiOwnVal]
        split
        · exact (vars[a.1]).fields.hiOwnValList_send γt₁ γt₂ a.2 mvs
        · exact .rfl
      | _ => exact .rfl
    | _ => exact .rfl

instance instHiSendEnumHiTyRel (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T pc.env.prog)
    (hnodup : (vars.map (·.disc)).Nodup)
    (hmap : ∀ d, vmap.get d = (vars.find? (fun s => s.disc == d)).map (·.toVariant))
    (hnp : NonPackedTy T (.Enum vmap dt disc size align) = true) [EnumAllSend vars] :
    HiSend (enumHiTyRel vars hne vmap dt disc size align hwf hnodup hmap hnp) :=
  enumHiTyRelWithSem_hiSend vars hne _ _

theorem enumHiTyRelWithSem_hiSync (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
    [hs : EnumAllSync vars] :
    HiSync (enumHiTyRelWithSem vars hne enumSem br) where
  sem_sync := br.sync_of_vars inferInstance
  shrRel_sync γt₁ γt₂ q a w u := by
    haveI := hs.get a.1
    cases u with
    | variant d us =>
      dsimp only [enumHiTyRelWithSem, enumShrRel]
      by_cases h : a.1 = w.1 ∧ (vars[a.1]).disc == d
      · simp only [dite_eq_left_of_eq_true (eq_true h)]
        rcases w with ⟨w_id, w_val⟩
        obtain ⟨h1, _⟩ := h; dsimp only at h1; subst w_id
        exact (vars[a.1]).fields.shrRelList_sync γt₁ γt₂ q a.2 w_val us
      · simp only [dite_eq_right_of_eq_false (eq_false h)]; exact .rfl
    | _ => exact .rfl
  shrRel_split_timeless a w u := by
    haveI := hs.get a.1
    cases u with
    | variant d us =>
      dsimp only [enumHiTyRelWithSem, enumShrRel]
      by_cases h : a.1 = w.1 ∧ (vars[a.1]).disc == d
      · simp only [dite_eq_left_of_eq_true (eq_true h)]
        rcases w with ⟨w_id, w_val⟩
        obtain ⟨h1, _⟩ := h; dsimp only at h1; subst w_id
        exact (vars[a.1]).fields.shrRelList_split_timeless a.2 w_val us
      · exact sa_split_timeless_false _ fun _ _ => by simp only [dite_eq_right_of_eq_false (eq_false h)]; exact .rfl
    | _ => exact sa_split_timeless_false _ fun _ _ => by dsimp only [enumHiTyRelWithSem, enumShrRel]; exact .rfl
  shrPlace_split_timeless p u := br.shrPlace_split_timeless p u

instance instHiSyncEnumHiTyRel (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T pc.env.prog)
    (hnodup : (vars.map (·.disc)).Nodup)
    (hmap : ∀ d, vmap.get d = (vars.find? (fun s => s.disc == d)).map (·.toVariant))
    (hnp : NonPackedTy T (.Enum vmap dt disc size align) = true) [EnumAllSync vars] :
    HiSync (enumHiTyRel vars hne vmap dt disc size align hwf hnodup hmap hnp) :=
  enumHiTyRelWithSem_hiSync vars hne _ _

theorem enumHiTyRelWithSem_hiAgree (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
    [ha : EnumAllAgree vars] :
    HiAgree (enumHiTyRelWithSem vars hne enumSem br) where
  ownRel_agree γt a₁ a₂ v := by
    cases v with
    | variant d vs =>
      dsimp only [enumHiTyRelWithSem, enumOwnRel]
      by_cases h1 : ((vars[a₁.1]).disc == d) = true
      · by_cases h2 : ((vars[a₂.1]).disc == d) = true
        · simp only [h1, h2, ↓reduceIte]
          have hdeq : (vars[a₁.1]).disc = (vars[a₂.1]).disc := (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
          have hvid := sa_enum_find?_idx_eq_of_nodup (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc) vars a₁.1 a₂.1 br.vars_nodup hdeq
          rcases a₁ with ⟨v1, x1⟩; rcases a₂ with ⟨v2, x2⟩
          dsimp only at hvid; subst hvid
          haveI := ha.get v1
          iintro H1 H2
          ihave %heqx := (vars[v1]).fields.ownRelList_agree γt x1 x2 vs $$ H1 H2
          ipureintro; subst heqx; rfl
        · have h2f : ((vars[a₂.1]).disc == d) = false := Bool.eq_false_iff.mpr h2
          simp only [h2f, Bool.false_eq_true, ↓reduceIte]; iintro _ %hf; cases hf
      · have h1f : ((vars[a₁.1]).disc == d) = false := Bool.eq_false_iff.mpr h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]; iintro %hf _; cases hf
    | _ => dsimp only [enumHiTyRelWithSem, enumOwnRel]; iintro %hf _; cases hf
  shrRel_agree γt q₁ q₂ a₁ a₂ w₁ w₂ u := by
    cases u with
    | variant d us =>
      dsimp only [enumHiTyRelWithSem, enumShrRel]
      by_cases h1 : a₁.1 = w₁.1 ∧ (vars[a₁.1]).disc == d
      · by_cases h2 : a₂.1 = w₂.1 ∧ (vars[a₂.1]).disc == d
        · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
          have hdeq : (vars[a₁.1]).disc = (vars[a₂.1]).disc := (beq_iff_eq.mp h1.2).trans (beq_iff_eq.mp h2.2).symm
          have hvid := sa_enum_find?_idx_eq_of_nodup (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc) vars a₁.1 a₂.1 br.vars_nodup hdeq
          rcases a₁ with ⟨v1, x1⟩; rcases a₂ with ⟨v2, x2⟩
          rcases w₁ with ⟨w1, y1⟩; rcases w₂ with ⟨w2, y2⟩
          dsimp only at h1 h2 hvid
          obtain ⟨hw1, _⟩ := h1; obtain ⟨hw2, _⟩ := h2
          subst hvid; subst hw1; subst hw2
          haveI := ha.get v1
          iintro H1 H2
          ihave %heqx := (vars[v1]).fields.shrRelList_agree γt q₁ q₂ x1 x2 y1 y2 us $$ H1 H2
          ipureintro; subst heqx; rfl
        · rw [dite_eq_right_of_eq_false (eq_false h2)]; iintro _ %hf; cases hf
      · rw [dite_eq_right_of_eq_false (eq_false h1)]; iintro %hf _; cases hf
    | _ => dsimp only [enumHiTyRelWithSem, enumShrRel]; iintro %hf _; cases hf

instance instHiAgreeEnumHiTyRel (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T pc.env.prog)
    (hnodup : (vars.map (·.disc)).Nodup)
    (hmap : ∀ d, vmap.get d = (vars.find? (fun s => s.disc == d)).map (·.toVariant))
    (hnp : NonPackedTy T (.Enum vmap dt disc size align) = true) [EnumAllAgree vars] :
    HiAgree (enumHiTyRel vars hne vmap dt disc size align hwf hnodup hmap hnp) :=
  enumHiTyRelWithSem_hiAgree vars hne _ _

/-- Active-variant discriminant agreement from `(enumHiTyRelWithSem ...).ownHiPlace`. -/
theorem enum_ownHiPlace_variant_agree_withSem (vars : List (EnumVariantHiSpec T GF Eff pc))
    (hne : 0 < vars.length) (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
    (γt : LLBCThreadId) (p : MrPlace) (vid : Fin vars.length) (a : (vars[vid]).fields.HiTy)
    (v : LLBCVal) :
    (enumHiTyRelWithSem vars hne enumSem br).ownHiPlace γt p ⟨vid, a⟩ v ⊢@{IProp GF}
      ∃ vs : List LLBCVal, ⌜v = .variant (vars[vid]).disc vs⌝ ∗
        (enumHiTyRelWithSem vars hne enumSem br).ownHiPlace γt p ⟨vid, a⟩ (.variant (vars[vid]).disc vs) := by
  cases v with
  | variant d vs =>
    unfold HiTyRel.ownHiPlace; dsimp only [enumHiTyRelWithSem, enumOwnRel]
    by_cases hdisc : ((vars[vid]).disc == d) = true
    · have hdeq : (vars[vid]).disc = d := beq_iff_eq.mp hdisc
      subst hdeq; simp only [beq_self_eq_true, ↓reduceIte]
      iintro ⟨Hown, Hpl⟩; iexists vs; isplitr; · ipureintro; rfl
      iframe Hown Hpl
    · have hdiscf : ((vars[vid]).disc == d) = false := Bool.eq_false_iff.mpr hdisc
      simp only [hdiscf, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%hf, _⟩; cases hf
  | _ =>
    unfold HiTyRel.ownHiPlace; dsimp only [enumHiTyRelWithSem, enumOwnRel]
    iintro ⟨%hf, _⟩; cases hf

/-- Active-variant discriminant and witness agreement from `(enumHiTyRelWithSem ...).shrHiPlace`. -/
theorem enum_shrHiPlace_variant_agree_withSem (vars : List (EnumVariantHiSpec T GF Eff pc))
    (hne : 0 < vars.length) (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vid : Fin vars.length) (a : (vars[vid]).fields.HiTy)
    (w : EnumShrWit vars) (u : LLBCVal) :
    (enumHiTyRelWithSem vars hne enumSem br).shrHiPlace γt q p ⟨vid, a⟩ w u ⊢@{IProp GF}
      ∃ (us : List LLBCVal) (h : vid = w.1), ⌜u = .variant (vars[vid]).disc us⌝ ∗
        (enumHiTyRelWithSem vars hne enumSem br).shrHiPlace γt q p ⟨vid, a⟩ w (.variant (vars[vid]).disc us) := by
  cases u with
  | variant d us =>
    unfold HiTyRel.shrHiPlace; dsimp only [enumHiTyRelWithSem, enumShrRel]
    by_cases h : vid = w.1 ∧ (vars[vid]).disc == d
    · obtain ⟨hvw, hdisc⟩ := h
      have hdeq : (vars[vid]).disc = d := beq_iff_eq.mp hdisc
      clear hdisc; subst d
      iintro ⟨Hshr, Hspl⟩; iexists us, hvw; isplitr; · ipureintro; rfl
      iframe Hshr Hspl
    · rw [dite_eq_right_of_eq_false (eq_false h)]; iintro ⟨%hf, _⟩; cases hf
  | _ =>
    unfold HiTyRel.shrHiPlace; dsimp only [enumHiTyRelWithSem, enumShrRel]
    iintro ⟨%hf, _⟩; cases hf

/-- Unpack `(enumHiTyRelWithSem ...).ownHiPlace` at active variant `vid` (hiding `place_meta`,
    tagger slices, and complement gaps inside the restoration wand for `Projection .Downcast`). -/
theorem enum_ownHiPlace_downcast_acc_withSem (vars : List (EnumVariantHiSpec T GF Eff pc))
    (hne : 0 < vars.length) (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
    (γt : LLBCThreadId) (p : MrPlace) (vid : Fin vars.length) (a : (vars[vid]).fields.HiTy)
    (d : Int) (vs : List LLBCVal) :
    (enumHiTyRelWithSem vars hne enumSem br).ownHiPlace γt p ⟨vid, a⟩ (.variant d vs) ⊢@{IProp GF}
      ⌜(vars[vid]).disc = d⌝ ∗
      (vars[vid]).fields.ownRelList γt a vs ∗
      (vars[vid]).fields.ownPlaceList γt p (vars[vid]).sizedFields vs ∗
      (∀ (a' : (vars[vid]).fields.HiTy) (vs' : List LLBCVal),
        (vars[vid]).fields.ownRelList γt a' vs' -∗
        (vars[vid]).fields.ownPlaceList γt p (vars[vid]).sizedFields vs' -∗
        (enumHiTyRelWithSem vars hne enumSem br).ownHiPlace γt p ⟨vid, a'⟩ (.variant d vs')) := by
  unfold HiTyRel.ownHiPlace; dsimp only [enumHiTyRelWithSem, enumOwnRel]
  by_cases hdisc : ((vars[vid]).disc == d) = true
  · simp only [hdisc, ↓reduceIte]; iintro ⟨Hown, Hpl⟩
    have hdeq : (vars[vid]).disc = d := beq_iff_eq.mp hdisc
    have hvf0 := sa_enum_find?_eq_some_of_nodup (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc) vars vid br.vars_nodup
    have hvf : vars.find? (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc == d) = some (vars[vid]) := by
      rw [← hdeq]; exact hvf0
    icases sa_enum_ownPlace_variant br hvf $$ Hpl with ⟨%id, %off, #Hm, Hfl, Htg, Hgs⟩
    isplitr; · ipureintro; exact hdeq
    isplitl [Hown]; · iexact Hown
    isplitl [Hfl]; · iexact Hfl
    iintro %a' %vs' Hown' Hfl'
    isplitl [Hown']; · iexact Hown'
    iapply (br.ownPlace_iff γt p (.variant d vs')).mpr
    dsimp only [enumOwnPlace]; rw [hvf]; iexists id, off; isplitr; · iexact Hm
    iframe Hfl' Htg Hgs
  · have hdiscf : ((vars[vid]).disc == d) = false := Bool.eq_false_iff.mpr hdisc
    simp only [hdiscf, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%hf, _⟩; cases hf

/-- Pack active variant `vid` resources (fields + `place_meta` + tagger + complement gaps) into
    `(enumHiTyRelWithSem ...).ownHiPlace` for `AggregateKind.Adt` enum construction. -/
theorem enum_ownHiPlace_pack_withSem (vars : List (EnumVariantHiSpec T GF Eff pc))
    (hne : 0 < vars.length) (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
    (γt : LLBCThreadId) (p : MrPlace) (vid : Fin vars.length) (a : (vars[vid]).fields.HiTy)
    (vs : List LLBCVal) (id : AllocId) (off : Offset) :
    place_meta T p (.Enum br.vmap br.dt br.disc br.size br.align) id off -∗
    (vars[vid]).fields.ownRelList γt a vs -∗
    (vars[vid]).fields.ownPlaceList γt p (vars[vid]).sizedFields vs -∗
    enumTagSlices (T := T) id off 1 (vars[vid]).tagger -∗
    enumGapSlices (T := T) id off 1 br.size (vars[vid]).sizedFields (vars[vid]).tagger -∗
    (enumHiTyRelWithSem vars hne enumSem br).ownHiPlace γt p ⟨vid, a⟩ (.variant (vars[vid]).disc vs) := by
  have hvf : vars.find? (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc == (vars[vid]).disc) = some (vars[vid]) :=
    sa_enum_find?_eq_some_of_nodup (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc) vars vid br.vars_nodup
  iintro #Hm Hown Hfl Htg Hgs
  unfold HiTyRel.ownHiPlace; dsimp only [enumHiTyRelWithSem, enumOwnRel]
  isplitl [Hown]; · { simp only [beq_self_eq_true, ↓reduceIte]; iexact Hown }
  iapply (br.ownPlace_iff γt p (.variant (vars[vid]).disc vs)).mpr
  dsimp only [enumOwnPlace]; rw [hvf]; iexists id, off; iframe Hm Hfl Htg Hgs

/-- Unpack `(enumHiTyRelWithSem ...).shrHiPlace` at active variant `vid` for shared `Projection .Downcast`. -/
theorem enum_shrHiPlace_downcast_acc_withSem (vars : List (EnumVariantHiSpec T GF Eff pc))
    (hne : 0 < vars.length) (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vid : Fin vars.length) (a : (vars[vid]).fields.HiTy)
    (w : EnumShrWit vars) (d : Int) (us : List LLBCVal) :
    (enumHiTyRelWithSem vars hne enumSem br).shrHiPlace γt q p ⟨vid, a⟩ w (.variant d us) ⊢@{IProp GF}
      ∃ (h : vid = w.1), ⌜(vars[vid]).disc = d⌝ ∗
        (vars[vid]).fields.shrRelList γt q a (h.symm ▸ w.2) us ∗
        (vars[vid]).fields.shrPlaceList γt q p (vars[vid]).sizedFields us ∗
        ((vars[vid]).fields.shrRelList γt q a (h.symm ▸ w.2) us -∗
          (vars[vid]).fields.shrPlaceList γt q p (vars[vid]).sizedFields us -∗
          (enumHiTyRelWithSem vars hne enumSem br).shrHiPlace γt q p ⟨vid, a⟩ w (.variant d us)) := by
  unfold HiTyRel.shrHiPlace; dsimp only [enumHiTyRelWithSem, enumShrRel]
  by_cases h : vid = w.1 ∧ (vars[vid]).disc == d
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    rcases w with ⟨w_id, w_val⟩
    obtain ⟨h1, h2⟩ := h; dsimp only at h1 h2; subst w_id
    iintro ⟨Hshr, Hspl⟩
    have hdeq : (vars[vid]).disc = d := beq_iff_eq.mp h2
    have hvf0 := sa_enum_find?_eq_some_of_nodup (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc) vars vid br.vars_nodup
    have hvf : vars.find? (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc == d) = some (vars[vid]) := by
      rw [← hdeq]; exact hvf0
    icases sa_enum_shrPlace_variant br hvf $$ Hspl with ⟨%id, %off, #Hm, Hsl, Htg, Hgs⟩
    iexists rfl; isplitr; · ipureintro; exact hdeq
    isplitl [Hshr]; · iexact Hshr
    isplitl [Hsl]; · iexact Hsl
    iintro Hshr' Hsl'
    isplitl [Hshr']; · iexact Hshr'
    iapply (br.shrPlace_iff γt q p (.variant d us)).mpr
    dsimp only [enumShrPlace]; rw [hvf]; iexists id, off; isplitr; · iexact Hm
    iframe Hsl' Htg Hgs
  · rw [dite_eq_right_of_eq_false (eq_false h)]; iintro ⟨%hf, _⟩; cases hf

/-- Direct single-field write/update accessor for `(enumHiTyRelWithSem ...).ownHiPlace` after `Downcast vid`. -/
theorem enum_ownHiPlace_downcast_field_acc_withSem (vars : List (EnumVariantHiSpec T GF Eff pc))
    (hne : 0 < vars.length) (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
    (γt : LLBCThreadId) (p : MrPlace) (vid : Fin vars.length) (a : (vars[vid]).fields.HiTy)
    (d : Int) (vs : List LLBCVal) (j : Fin (vars[vid]).fields.len)
    (hjs : j.1 < (vars[vid]).sizedFields.length) (hjv : j.1 < vs.length) :
    (enumHiTyRelWithSem vars hne enumSem br).ownHiPlace γt p ⟨vid, a⟩ (.variant d vs) ⊢@{IProp GF}
      ⌜(vars[vid]).disc = d⌝ ∗
      ((vars[vid]).fields.get j).ownHiPlace γt
        (placeOffset p ((vars[vid]).sizedFields[j.1]'hjs).1) ((vars[vid]).fields.getVal a j) (vs[j.1]'hjv) ∗
      (∀ (a' : ((vars[vid]).fields.get j).HiTy) (v' : LLBCVal),
        ((vars[vid]).fields.get j).ownHiPlace γt
          (placeOffset p ((vars[vid]).sizedFields[j.1]'hjs).1) a' v' -∗
        (enumHiTyRelWithSem vars hne enumSem br).ownHiPlace γt p
          ⟨vid, (vars[vid]).fields.setVal a j a'⟩ (.variant d (vs.set j.1 v'))) := by
  iintro H
  icases enum_ownHiPlace_downcast_acc_withSem vars hne enumSem br γt p vid a d vs $$ H with
    ⟨%hdeq, Hown_l, Hpl_l, Hclose⟩
  icases (vars[vid]).fields.ownRelList_focus γt a vs j hjv $$ Hown_l with ⟨Hoj, Hwo⟩
  icases (vars[vid]).fields.ownPlaceList_focus γt p (vars[vid]).sizedFields vs j hjs hjv $$ Hpl_l with
    ⟨Hpj, Hwp⟩
  isplitr; · ipureintro; exact hdeq
  isplitl [Hoj Hpj]; · { unfold HiTyRel.ownHiPlace; iframe Hoj Hpj }
  iintro %a' %v' Hjf; iunfold HiTyRel.ownHiPlace at Hjf; icases Hjf with ⟨Hoj', Hpj'⟩
  ihave Hown_new := Hwo $$ %a' %v' Hoj'
  ihave Hpl_new := Hwp $$ %v' Hpj'
  iapply Hclose $$ %((vars[vid]).fields.setVal a j a') %(vs.set j.1 v') Hown_new Hpl_new

/-- Direct single-field read accessor for `(enumHiTyRelWithSem ...).shrHiPlace` after `Downcast vid`. -/
theorem enum_shrHiPlace_downcast_field_withSem (vars : List (EnumVariantHiSpec T GF Eff pc))
    (hne : 0 < vars.length) (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vid : Fin vars.length) (a : (vars[vid]).fields.HiTy)
    (w : EnumShrWit vars) (d : Int) (us : List LLBCVal) (j : Fin (vars[vid]).fields.len)
    (hjs : j.1 < (vars[vid]).sizedFields.length) (hju : j.1 < us.length) :
    (enumHiTyRelWithSem vars hne enumSem br).shrHiPlace γt q p ⟨vid, a⟩ w (.variant d us) ⊢@{IProp GF}
      ∃ (h : vid = w.1), ⌜(vars[vid]).disc = d⌝ ∗
        ((vars[vid]).fields.get j).shrHiPlace γt q
          (placeOffset p ((vars[vid]).sizedFields[j.1]'hjs).1)
          ((vars[vid]).fields.getVal a j) ((vars[vid]).fields.getShrWit (h.symm ▸ w.2) j) (us[j.1]'hju) ∗
        (((vars[vid]).fields.get j).shrHiPlace γt q
          (placeOffset p ((vars[vid]).sizedFields[j.1]'hjs).1)
          ((vars[vid]).fields.getVal a j) ((vars[vid]).fields.getShrWit (h.symm ▸ w.2) j) (us[j.1]'hju) -∗
          (enumHiTyRelWithSem vars hne enumSem br).shrHiPlace γt q p ⟨vid, a⟩ w (.variant d us)) := by
  iintro H
  icases enum_shrHiPlace_downcast_acc_withSem vars hne enumSem br γt q p vid a w d us $$ H with
    ⟨%h, %hdeq, Hshr_l, Hspl_l, Hclose⟩
  rcases w with ⟨vid_w, w_val⟩
  dsimp only at h
  subst vid_w
  icases (vars[vid]).fields.shrRelList_focus γt q a w_val us j hju $$ Hshr_l with ⟨Hsj, Hws⟩
  icases (vars[vid]).fields.shrPlaceList_focus γt q p (vars[vid]).sizedFields us j hjs hju $$ Hspl_l with
    ⟨Hpj, Hwp⟩
  iexists rfl; isplitr; · ipureintro; exact hdeq
  isplitl [Hsj Hpj]; · { unfold HiTyRel.shrHiPlace; iframe Hsj Hpj }
  iintro Hjf; iunfold HiTyRel.shrHiPlace at Hjf; icases Hjf with ⟨Hsj', Hpj'⟩
  ihave Hshr_new := Hws $$ Hsj'
  ihave Hspl_new := Hwp $$ Hpj'
  iapply Hclose $$ Hshr_new Hspl_new

abbrev enum_ownHiPlace_downcast_acc := @enum_ownHiPlace_downcast_acc_withSem
abbrev enum_shrHiPlace_downcast_acc := @enum_shrHiPlace_downcast_acc_withSem
abbrev enum_ownHiPlace_downcast_field_acc := @enum_ownHiPlace_downcast_field_acc_withSem
abbrev enum_shrHiPlace_downcast_field := @enum_shrHiPlace_downcast_field_withSem

end EnumMarkersAndAccessors

end EnumHiTyRelSection

/-! ## Section 6: Silent Typeclass Sanity Canaries -/

section StructuralAdtCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) [HiCopy H_T] [HiPureDrop H_T] [HiSend H_T] [HiSync H_T] [HiAgree H_T]
    (N : Nat) (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf : (Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog) :
    HiCopy (arrayHiTyRel H_T N elemSz elemAl helay hwf) ∧
    HiPureDrop (arrayHiTyRel H_T N elemSz elemAl helay hwf) ∧
    HiSend (arrayHiTyRel H_T N elemSz elemAl helay hwf) ∧
    HiSync (arrayHiTyRel H_T N elemSz elemAl helay hwf) ∧
    HiAgree (arrayHiTyRel H_T N elemSz elemAl helay hwf) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) [HiCopy H_T] [HiPureDrop H_T] [HiSend H_T] [HiSync H_T] [HiAgree H_T]
    (head0 head1 : TupleHeadLayout) (off1 : Offset) (tag0 tag1 : SpecMap Offset (IntType × Int))
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator) (size : Size) (align : Align)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T pc.env.prog)
    (hnp : NonPackedTy T (.Enum vmap dt disc size align) = true)
    (hmap : ∀ d, vmap.get d =
      Option.map (·.toVariant) (([⟨0, .nil, [], head0, tag0, rfl⟩,
        ⟨1, .cons H_T .nil, [(off1, H_T.semInterp.resolvedTy.ty)], head1, tag1, rfl⟩] :
          List (EnumVariantHiSpec T GF Eff pc)).find?
        (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc == d))) :
    let spec0 : EnumVariantHiSpec T GF Eff pc := ⟨0, .nil, [], head0, tag0, rfl⟩
    let spec1 : EnumVariantHiSpec T GF Eff pc :=
      ⟨1, .cons H_T .nil, [(off1, H_T.semInterp.resolvedTy.ty)], head1, tag1, rfl⟩
    let vars : List (EnumVariantHiSpec T GF Eff pc) := [spec0, spec1]
    let hnodup : (vars.map (·.disc)).Nodup := show ([0, 1] : List Int).Nodup by decide
    let H_enum := enumHiTyRel vars (by simp [vars]) vmap dt disc size align hwf hnodup hmap hnp
    HiCopy H_enum ∧ HiPureDrop H_enum ∧ HiSend H_enum ∧ HiSync H_enum ∧ HiAgree H_enum :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end StructuralAdtCanaries

end Aeneas.HiRel
