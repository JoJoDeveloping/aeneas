import Proofs.LLBC.ValOwnPlaceIff

/-!
# Keyed Sharing / Unsharing & Semantic Type Assembly (`LLBC/ValShare.lean`)

Implements Wave 1's final module:
- **Section 1**: `NonPackedTy`, alignment elimination lemmas
  (`tupleFieldsAligned_of_nonPacked`, `enumVariant_splittable_of_nonPacked`),
  per-type reachability & shareability (`TyAppStep`, `TyAppReachable`, `ShareableNode`,
  `ShareableApp`, `ShareablePoly`), and custom ADT share/unshare well-formedness
  (`SemAdtEntryShareWf`, `SemCtxShareWf`).
- **Section 2**: Recursive unshare mask `unshareMaskApp` / `unshareMaskPoly`, unfolding lemmas,
  and step-indexed share/unshare counts `shareStepsApp` / `shareStepsPoly` and
  `unshareStepsApp` / `unshareStepsPoly`.
- **Section 3**: Keyed sharing (`evalOwnPlace_share_keyed`, `evalTyAppPreds_share_keyed`,
  `shareValPlace`) and unsharing (`evalShrPlace_unshare_keyed`, `evalTyAppPreds_unshare_keyed`,
  `unshareValPlace`).
- **Section 4**: Full `SemTyInterp` assembly (`evalTyAppSem`, `evalPolyTySem`) and coherence lemmas.
-/

namespace LLBC

local stepindex Nat

open Iris Iris.Std Iris.BI Iris.ProofMode Specr MiniRust MiniRust.Poly MiniRust.Iris LLBC.Poly

/-! ## Section 1: `NonPackedTy`, `ShareableApp`, & `SemAdtEntryShareWf` / `SemCtxShareWf` -/

section NonPackedAndShareWf

/-- Decidable check ensuring `Tuple` / `Enum` layouts are non-packed and enum variant fields
    are disjoint from tagger bytes, so the unaligned fallback branch in `evalOwnPlace` /
    `evalShrPlace` is unreachable.
    Note: `NonPackedTy` is required by `ShareablePolyNode` (and therefore gates generic
    instantiation via `CallWP.buildCalleeInstCtx`), which excludes `#[repr(packed)]` types and
    requires enum variant extents to be disjoint from tagger bytes (true for rustc layouts,
    though strictly stronger than MiniRust `Ty.Wf`'s `usedBytes` check). -/
def NonPackedTy (T : Type) [Target T] : Ty → Bool
  | .Tuple sizedFields head none =>
    sizedFields.all fun (off, fty) =>
      match fty.layout? T with
      | some (.Sized _ fal) => decide (fal ≤ head.align) && fal.isAligned off.bytes
      | _ => false
  | .Enum vmap _ _ _ align =>
    vmap.entries.all fun (_, var) =>
      match var.ty with
      | .Tuple vSized vHead none =>
        intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
        decide (vHead.align ≤ align) &&
        vSized.all fun (off, fty) =>
          match fty.layout? T with
          | some (.Sized _ fal) => decide (fal ≤ vHead.align) && fal.isAligned off.bytes
          | _ => false
      | _ => true
  | _ => true

private theorem tupleFieldsAligned_of_nonPacked_aux (T : Type) [Target T]
    (p : MrPlace) (parentAl : Align) (hal : parentAl.isAligned p.ptr.thin_pointer.addr = true) :
    ∀ (fields : List (Offset × Ty)),
      (fields.all fun (off, fty) =>
        match fty.layout? T with
        | some (.Sized _ fal) => decide (fal ≤ parentAl) && fal.isAligned off.bytes
        | _ => false) = true →
      tupleFieldsAligned T p fields = true
  | [], _ => rfl
  | (off, fty) :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    unfold tupleFieldsAligned
    simp only [List.all_cons, Bool.and_eq_true]
    constructor
    · cases hlay : fty.layout? T with
      | none => rw [hlay] at h; simp at h
      | some lay =>
        cases lay with
        | Sized _ fal =>
          rw [hlay] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          have hdvd : fal.bytes ∣ off.bytes := by
            have heq := h.1.2
            simp only [Align.isAligned, beq_iff_eq] at heq
            exact Int.dvd_of_emod_eq_zero heq
          exact Align.isAligned_add_of_le_of_dvd h.1.1 hal hdvd
        | _ => rw [hlay] at h; simp at h
    · exact tupleFieldsAligned_of_nonPacked_aux T p parentAl hal rest h.2

/-- Non-packedness of a sized tuple plus parent alignment of `p` implies `tupleFieldsAligned`. -/
theorem tupleFieldsAligned_of_nonPacked (T : Type) [Target T]
    (p : MrPlace) (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true)
    (hal : head.align.isAligned p.ptr.thin_pointer.addr = true) :
    tupleFieldsAligned T p sizedFields = true :=
  tupleFieldsAligned_of_nonPacked_aux T p head.align hal sizedFields hnp

private theorem align_le_trans {a b c : Align} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  Nat.le_trans hab hbc

private theorem specMap_get_mem_entries {K V : Type} [Ord K] (m : SpecMap K V) (k : K) (v : V)
    (hget : m.get k = some v) : ∃ ek, (ek, v) ∈ m.entries := by
  unfold SpecMap.get at hget
  cases hf : m.entries.find? (fun (ek, _) => compare ek k == .eq) with
  | none => rw [hf] at hget; cases hget
  | some p =>
    rw [hf] at hget
    dsimp only at hget
    injection hget with hp
    subst hp
    exact ⟨p.1, List.mem_of_find?_eq_some hf⟩

/-- Non-packedness of an enum plus enum alignment of `p` implies variant field disjointness
    and field alignment (`intervalsDisjoint ... && tupleFieldsAligned ... = true`). -/
theorem enumVariant_splittable_of_nonPacked (T : Type) [Target T]
    (p : MrPlace) (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (d : Int) (var : Variant)
    (vSized : List (Offset × Ty)) (vHead : TupleHeadLayout)
    (hnp : NonPackedTy T (.Enum vmap dt disc size align) = true)
    (hal : align.isAligned p.ptr.thin_pointer.addr = true)
    (hget : vmap.get d = some var)
    (hvty : var.ty = .Tuple vSized vHead none) :
    (intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
      tupleFieldsAligned T p vSized) = true := by
  obtain ⟨ek, hmem⟩ := specMap_get_mem_entries vmap d var hget
  unfold NonPackedTy at hnp
  rw [List.all_eq_true] at hnp
  have hvar := hnp (ek, var) hmem
  dsimp only at hvar
  rw [hvty] at hvar
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvar
  rcases hvar with ⟨⟨hdisj, hle⟩, hfields⟩
  rw [Bool.and_eq_true]
  refine ⟨hdisj, tupleFieldsAligned_of_nonPacked_aux T p align hal vSized ?_⟩
  rw [List.all_eq_true] at hfields ⊢
  intro x hx
  have hx' := hfields x hx
  rcases x with ⟨off, fty⟩
  cases hlay : fty.layout? T with
  | none => rw [hlay] at hx'; simp at hx'
  | some lay =>
    cases lay with
    | Sized _ fal =>
      dsimp only at hx' ⊢
      rw [hlay] at hx' ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx' ⊢
      exact ⟨align_le_trans hx'.1 hle, hx'.2⟩
    | _ => rw [hlay] at hx'; simp at hx'

theorem live_place_pts_extract_place_meta {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (mv : MrValue) (ty : Ty)
    (sz : Size) (al : Align) (hlay : ty.layout? T = some (.Sized sz al)) :
    live_place_pts T env p dq mv ty ⊢@{IProp GF}
      ⌜al.isAligned p.ptr.thin_pointer.addr = true⌝ ∗ live_place_pts T env p dq mv ty := by
  unfold live_place_pts live_place_pts_raw
  iintro ⟨%bs, %hdec, ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, Hsl⟩, Hv⟩
  have hal_eq : al' = al := by
    have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; rfl
  isplitr
  · ipureintro; rw [← hal_eq]; exact hp.2.2.2.2.2.1
  · iexists bs; isplitr; · ipureintro; exact hdec
    isplitr [Hv]; · iexists id, kind, ba, asz, aal, off, sz', al'; isplitr; · ipureintro; exact hp
                    iframe Hi Hsl
    · iexact Hv

theorem live_place_pts_tuple_aligned {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (mv : MrValue)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout) :
    live_place_pts T env p dq mv (.Tuple sizedFields head none) ⊢@{IProp GF}
      ⌜head.align.isAligned p.ptr.thin_pointer.addr = true⌝ := by
  iintro H
  icases live_place_pts_extract_place_meta env p dq mv (.Tuple sizedFields head none)
      head.headSizeAndAlign.1 head.align rfl $$ H with ⟨%hal, _⟩
  ipureintro; exact hal

theorem live_place_pts_enum_aligned {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (mv : MrValue)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) :
    live_place_pts T env p dq mv (.Enum vmap dt disc size align) ⊢@{IProp GF}
      ⌜align.isAligned p.ptr.thin_pointer.addr = true⌝ := by
  iintro H
  icases live_place_pts_extract_place_meta env p dq mv (.Enum vmap dt disc size align)
      size align rfl $$ H with ⟨%hal, _⟩
  ipureintro; exact hal

section ShareableDef

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- One-step syntactic descent of `TyApp` along recursive share/unshare calls in `evalOwnPlace` /
    `evalShrPlace` (`.base`, `.assoc`, custom `sem.adtEnv` entries, and `UnsafeCell`/`UnsafePinned`
    have no outgoing steps; `.pattern` is included for structural reachability though `.Pattern`
    share/unshare uses only `.here`). -/
inductive TyAppStep (κ : InstCtx T GF pc sem) : TyApp → TyApp → Prop where
  | refMut {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} :
      getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner) →
      TyAppStep κ (TyApp.polyWith nst id tyApps cArgs trArgs) (.poly inner tyApps cArgs trArgs)
  | box {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {alloc? : Option PolyTyId} :
      getPolyTy? pc.bundle id = .ok (.Box inner alloc?) →
      TyAppStep κ (TyApp.polyWith nst id tyApps cArgs trArgs) (.poly inner tyApps cArgs trArgs)
  | array {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {elem : PolyTyId} {count : PolyConst} :
      getPolyTy? pc.bundle id = .ok (.Array elem count) →
      TyAppStep κ (TyApp.polyWith nst id tyApps cArgs trArgs)
        (TyApp.polyWith nst elem tyApps cArgs trArgs)
  | pattern {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {base : PolyTyId} {pat? : Option PrimPattern} :
      getPolyTy? pc.bundle id = .ok (.Pattern base pat?) →
      TyAppStep κ (TyApp.polyWith nst id tyApps cArgs trArgs)
        (TyApp.polyWith nst base tyApps cArgs trArgs)
  | typeVar {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {vid : Nat} {a : TyApp} :
      getPolyTy? pc.bundle id = .ok (.TypeVar 0 vid) →
      tyApps[vid]? = some a →
      TyAppStep κ (TyApp.polyWith nst id tyApps cArgs trArgs) a
  | traitType {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {trId : TraitRefId} {assocId : Nat}
      {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
      {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {a : TyApp} :
      getPolyTy? pc.bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs) →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
        trId assocId extraTys extraConsts extraTrs nst = some a →
      TyAppStep κ (TyApp.polyWith nst id tyApps cArgs trArgs) a
  | adtAlias {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {declId : Nat} {tArgs : List PolyTyId}
      {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
      {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {adt : PolyAdtDecl}
      {mConsts' : List Int} {rTraits' : List ResolvedTraitRef} {inner : PolyTyId} :
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      findAdt? pc.bundle declId = .ok adt →
      resolveConstsAndTraits T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      adt.kind = .Alias inner →
      TyAppStep κ (TyApp.polyWith nst id tyApps cArgs trArgs)
        (TyApp.polyWith nst inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
  | adtBox {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {declId : Nat} {tArgs : List PolyTyId}
      {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
      {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {adt : PolyAdtDecl}
      {mConsts' : List Int} {rTraits' : List ResolvedTraitRef} {inner : PolyTyId} :
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      findAdt? pc.bundle declId = .ok adt →
      resolveConstsAndTraits T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      sem.adtEnv declId = none →
      adt.isBox = true →
      tArgs[0]? = some inner →
      TyAppStep κ (TyApp.polyWith nst id tyApps cArgs trArgs) (.poly inner tyApps cArgs trArgs)
  | adtStruct {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {declId : Nat} {tArgs : List PolyTyId}
      {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
      {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {adt : PolyAdtDecl}
      {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
      {fields : List PolyTyId} {fid : PolyTyId} :
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      findAdt? pc.bundle declId = .ok adt →
      resolveConstsAndTraits T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      sem.adtEnv declId = none →
      adt.isBox = false →
      (adt.isUnsafeCell || adt.isUnsafePinned) = false →
      adt.kind = .Struct fields →
      fid ∈ fields →
      TyAppStep κ (TyApp.polyWith nst id tyApps cArgs trArgs)
        (.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
  | adtEnum {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
      {trArgs : List (TraitArg TyApp)} {declId : Nat} {tArgs : List PolyTyId}
      {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
      {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {adt : PolyAdtDecl}
      {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
      {variants : List (String × Int × List PolyTyId)} {vname : String} {vd : Int}
      {vFields : List PolyTyId} {fid : PolyTyId} :
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      findAdt? pc.bundle declId = .ok adt →
      resolveConstsAndTraits T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      sem.adtEnv declId = none →
      adt.isBox = false →
      (adt.isUnsafeCell || adt.isUnsafePinned) = false →
      adt.kind = .Enum variants →
      (vname, vd, vFields) ∈ variants →
      fid ∈ vFields →
      TyAppStep κ (TyApp.polyWith nst id tyApps cArgs trArgs)
        (.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))

/-- Reflexive-transitive closure of `TyAppStep κ`, capturing every sub-type reachable from `t`
    (including through recursive ADTs). -/
inductive TyAppReachable (κ : InstCtx T GF pc sem) : TyApp → TyApp → Prop where
  | refl (t : TyApp) : TyAppReachable κ t t
  | head {t₁ t₂ t₃ : TyApp} :
      TyAppStep κ t₁ t₂ → TyAppReachable κ t₂ t₃ → TyAppReachable κ t₁ t₃

/-- Single-node shareability condition for polymorphic applications `TyApp.polyWith nst ...`. -/
def ShareablePolyNode (κ : InstCtx T GF pc sem) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp)) : Prop :=
  ∀ rty, TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty →
    match getPolyTy? pc.bundle id with
    | .ok (.Adt declId _ _ _) =>
      ∀ adt, findAdt? pc.bundle declId = .ok adt →
        sem.adtEnv declId = none → adt.isBox = false →
        (adt.isUnsafeCell || adt.isUnsafePinned) = false →
        ((∃ fs, adt.kind = .Struct fs) ∨ (∃ vs, adt.kind = .Enum vs)) →
        NonPackedTy T rty.ty = true
    | .ok (.Pattern base _) =>
      ∃ bpty, getPolyTy? pc.bundle base = .ok bpty ∧
        match bpty with
        | .Int _ _ | .Bool | .Char | .RawByte | .FnDef _ | .FnPtr _ _ _ _
        | .RawPtr _ _ | .DynMetadata _ | .VTablePtr _ => True
        | _ => False
    | _ => True

/-- Single-node shareability condition for `t : TyApp`: structural structs/enums have
    `NonPackedTy`, and `.Pattern` types wrap a primitive base constructor. -/
def ShareableNode (κ : InstCtx T GF pc sem) : TyApp → Prop
  | .base _ | .assoc _ _ => True
  | .poly id tyApps cArgs trArgs => ShareablePolyNode κ true id tyApps cArgs trArgs
  | .polyNoTrees id tyApps cArgs trArgs => ShareablePolyNode κ false id tyApps cArgs trArgs

theorem ShareableNode.polyWith {κ : InstCtx T GF pc sem} (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp)) :
    ShareableNode κ (TyApp.polyWith nst id tyApps cArgs trArgs) =
      ShareablePolyNode κ nst id tyApps cArgs trArgs := by
  cases nst <;> rfl

/-- Per-type shareability: every `TyApp` reachable from `t` satisfies `ShareableNode κ`. -/
def ShareableApp (κ : InstCtx T GF pc sem) (t : TyApp) : Prop :=
  ∀ t', TyAppReachable κ t t' → ShareableNode κ t'

theorem ShareableApp.here {κ : InstCtx T GF pc sem} {t : TyApp} (h : ShareableApp κ t) :
    ShareableNode κ t :=
  h t (.refl t)

theorem ShareableApp.step {κ : InstCtx T GF pc sem} {t t' : TyApp}
    (h : ShareableApp κ t) (hs : TyAppStep κ t t') : ShareableApp κ t' :=
  fun _ hr => h _ (.head hs hr)

private theorem tyAppStep_ne_base {κ : InstCtx T GF pc sem} {i : Nat} {t₁ t₂ : TyApp}
    (hs : TyAppStep κ t₁ t₂) : t₁ ≠ .base i := by
  intro heq
  cases hs <;> simp only [TyApp.polyWith] at heq <;> split at heq <;> cases heq

private theorem tyAppStep_ne_assoc {κ : InstCtx T GF pc sem} {c a : Nat} {t₁ t₂ : TyApp}
    (hs : TyAppStep κ t₁ t₂) : t₁ ≠ .assoc c a := by
  intro heq
  cases hs <;> simp only [TyApp.polyWith] at heq <;> split at heq <;> cases heq

theorem ShareableApp.base (κ : InstCtx T GF pc sem) (i : Nat) :
    ShareableApp κ (.base i) := by
  intro t' hr
  cases hr with
  | refl _ => trivial
  | head hs _ => exact absurd rfl (tyAppStep_ne_base hs)

theorem ShareableApp.assoc (κ : InstCtx T GF pc sem) (c a : Nat) :
    ShareableApp κ (.assoc c a) := by
  intro t' hr
  cases hr with
  | refl _ => trivial
  | head hs _ => exact absurd rfl (tyAppStep_ne_assoc hs)

theorem ShareableApp.of_closed_set (κ : InstCtx T GF pc sem) (S : TyApp → Prop)
    (hnode : ∀ t, S t → ShareableNode κ t)
    (hstep : ∀ t t', S t → TyAppStep κ t t' → S t') :
    ∀ t, S t → ShareableApp κ t := by
  intro t ht t' hr
  induction hr with
  | refl t => exact hnode t ht
  | head hs _ ih => exact ih (hstep _ _ ht hs)

/-- Polymorphic type ID wrapper for `ShareableApp`. -/
def ShareablePoly (κ : InstCtx T GF pc sem) (pty : PolyTyId) : Prop :=
  ShareableApp κ (TyApp.ofPoly κ pty)

end ShareableDef

/-- Share/unshare well-formedness specification for a custom `SemAdtEntry`.
    Provides a predicate-independent `adtUnshareMask` (confined to `↑syncN`) and keyed
    `share`/`unshare` for `e.mkPreds effArgs cs rty`, witnessing `ShareRel` and `regionProj`
    key preservation. -/
structure SemAdtEntryShareWf {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (e : SemAdtEntry T GF pc) : Type where
  adtUnshareMask : List ResolvedTy → List Int → ResolvedTy → LLBCVal → CoPset
  adtUnshareMask_sub : ∀ args cs rty v_sh, adtUnshareMask args cs rty v_sh ⊆ ↑syncN
  mkPreds_share_keyed :
    ∀ (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy),
      let effArgs := args.map fun (r, P) => (r, if e.isContractive then P else P.later)
      ∀ γt p v E F, v.hasNoLoans = true → v.hasNoBot = true →
        (e.mkPreds effArgs cs rty).ownPlace γt p v ∗ NaPool γt F ⊢@{IProp GF}
          |={E}=> ∃ v_sh,
            ⌜ShareRel v v_sh ∧
              (∀ mv ownAux shrAux, v = .adt mv ownAux → v_sh = .adtShr mv shrAux →
                e.regionProj.numRegions ≠ 0 →
                e.regionProj.shrProjKeyOf mv shrAux = e.regionProj.projKeyOf mv ownAux)⌝ ∗
            (e.mkPreds effArgs cs rty).shrPlace γt 1 p v_sh ∗ NaPool γt F
  mkPreds_unshare_keyed :
    ∀ (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy),
      let effArgs := args.map fun (r, P) => (r, if e.isContractive then P else P.later)
      ∀ γt p v_sh E F, adtUnshareMask (args.map (·.1)) cs rty v_sh ⊆ E →
        (e.mkPreds effArgs cs rty).shrPlace γt 1 p v_sh ∗ NaPool γt F ⊢@{IProp GF}
          |={E}=> ∃ v,
            ⌜ShareRel v v_sh ∧
              (∀ mv ownAux shrAux, v = .adt mv ownAux → v_sh = .adtShr mv shrAux →
                e.regionProj.numRegions ≠ 0 →
                e.regionProj.projKeyOf mv ownAux = e.regionProj.shrProjKeyOf mv shrAux)⌝ ∗
            (e.mkPreds effArgs cs rty).ownPlace γt p v ∗ NaPool γt F

/-- Share/unshare well-formedness for every custom ADT override in `sem : SemCtx T GF pc`. -/
@[reducible] def SemCtxShareWf {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (sem : SemCtx T GF pc) : Type :=
  ∀ (declId : Nat) (e : SemAdtEntry T GF pc),
    sem.adtEnv declId = some e → SemAdtEntryShareWf e

/-- Empty `SemCtx` trivially satisfies `SemCtxShareWf`. -/
def SemCtxShareWf.empty {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T} :
    SemCtxShareWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)) :=
  fun _ _ h => nomatch h

end NonPackedAndShareWf

/-! ## Section 2: `unshareMaskApp`, `shareStepsApp`, & `unshareStepsApp` -/

section UnshareMask

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

private theorem copset_union_subset {A B E : CoPset} (hA : A ⊆ E) (hB : B ⊆ E) :
    A ∪ B ⊆ E :=
  fun x hx => (CoPset.in_union.mp hx).elim (hA x) (hB x)

mutual
  /-- Shared polymorphic application body for `unshareMaskApp` parameterized by `nst : Bool`
      (`true` for `.poly`, `false` for `.polyNoTrees`). -/
  def unshareMaskPolyApp (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem)
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp)) (v : LLBCVal) (aliasFuel : Nat := 64) : CoPset :=
    match TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64,
          TyApp.resolveList? T pc κ tyApps true 64,
          TyApp.resolveTraitArgs? T pc κ trArgs,
          getPolyTy? pc.bundle id with
    | .ok rty, .ok rTys, .ok rTrs, .ok pty =>
      let monoEnv : MonoEnv := { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
      match pty with
      | .Ref .Mutable inner =>
        match v with
        | .borrowMut _ v_in =>
          unshareMaskApp κ hShareWf (.poly inner tyApps cArgs trArgs) v_in 64
        | _ => ∅
      | .Box inner _ =>
        match v with
        | .box _ inner_v =>
          unshareMaskApp κ hShareWf (.poly inner tyApps cArgs trArgs) inner_v 64
        | _ => ∅
      | .Array elem _ =>
        match rty.ty, v with
        | .Array mElem mCount, .array vs =>
          match mElem.layout? T with
          | some (.Sized _ _) =>
            if vs.length == mCount.toNat then
              unshareMaskArray κ hShareWf (TyApp.polyWith nst elem tyApps cArgs trArgs) vs aliasFuel
            else ∅
          | _ => ∅
        | _, _ => ∅
      | .TypeVar depth vid =>
        if depth == 0 then
          match harg : tyApps[vid]? with
          | some a =>
            have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
              have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
              rw [TyApp.polyWith_sizeOf]; omega
            unshareMaskApp κ hShareWf a v aliasFuel
          | none => ∅
        else ∅
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        match aliasFuel with
        | 0 => ∅
        | aliasFuel' + 1 =>
          match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                  trId assocId extraTys extraConsts extraTrs nst with
          | some a => unshareMaskApp κ hShareWf a v aliasFuel'
          | none => ∅
      | .Adt declId tArgs cArgs' trArgs' =>
        match findAdt? pc.bundle declId,
              resolveConstsAndTraitsLocal T pc.bundle monoEnv cArgs' trArgs' 63 with
        | .ok adt, .ok (mConsts', rTraits') =>
          let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
          let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
          match adt.kind with
          | .Alias inner =>
            match aliasFuel with
            | 0 => ∅
            | aliasFuel' + 1 =>
              unshareMaskApp κ hShareWf
                (TyApp.polyWith nst inner subApps mConsts' subTrArgs) v aliasFuel'
          | _ =>
            match hsem : sem.adtEnv declId with
            | some entry =>
              match TyApp.resolveList? T pc κ subApps true 64 with
              | .ok rSub => (hShareWf declId entry hsem).adtUnshareMask rSub mConsts' rty v
              | .error _ => ∅
            | none =>
              if adt.isBox then
                match tArgs[0]?, v with
                | some inner, .box _ inner_v =>
                  unshareMaskApp κ hShareWf (.poly inner tyApps cArgs trArgs) inner_v 64
                | _, _ => ∅
              else if adt.isUnsafeCell || adt.isUnsafePinned then
                match v, rty.ty.layout? T with
                | .unsafeCellShr cid _, some (.Sized _ _) => ↑(pcellN .@ cid)
                | _, _ => ∅
              else
                match adt.kind with
                | .Struct fields =>
                  let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                  match rty.ty, v with
                  | .Tuple sizedFields _ none, .tuple vs =>
                    if vs.length == sizedFields.length && vs.length == fieldApps.length then
                      unshareMaskFieldList κ hShareWf fieldApps vs aliasFuel
                    else ∅
                  | _, _ => ∅
                | .Enum variants =>
                  match rty.ty, v with
                  | .Enum vmap _ _ _ _, .variant d vs =>
                    match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
                    | some (_, _, vFields), some var =>
                      let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                      match var.ty with
                      | .Tuple vSized _ none =>
                        if vs.length == vSized.length && vs.length == vFieldApps.length then
                          unshareMaskFieldList κ hShareWf vFieldApps vs aliasFuel
                        else ∅
                      | _ => ∅
                    | _, _ => ∅
                  | _, _ => ∅
                | _ => ∅
        | _, _ => ∅
      | _ => ∅
    | _, _, _, _ => ∅
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; first
          | assumption
          | (simp only [LLBCVal.borrowMut.sizeOf_spec]; omega)
          | (simp only [LLBCVal.box.sizeOf_spec]; omega)
          | (simp only [LLBCVal.array.sizeOf_spec]; omega)
          | (simp only [LLBCVal.tuple.sizeOf_spec]; omega)
          | (simp only [LLBCVal.variant.sizeOf_spec]; omega))
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  /-- Exact invariant mask required to unshare a shared `LLBCVal` `v` at type `t : TyApp`.
      `.base` / `.assoc` delegate to the corresponding `SemTyInterp.unshareMask`; custom
      `sem.adtEnv` entries delegate to `SemAdtEntryShareWf.adtUnshareMask`; deep-freeze types
      return `∅`; `Box` recurses structurally on its pointee; `UnsafeCell` / `UnsafePinned`
      return `↑(pcellN .@ cid)`; mutable references, trait types, arrays, structs, and enums
      recurse or take unions of their inner masks. -/
  def unshareMaskApp (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem)
      (t : TyApp) (v : LLBCVal) (aliasFuel : Nat := 64) : CoPset :=
    match t with
    | .base i =>
      (κ.tyArgs[i]?.map (·.unshareMask v)).getD ∅
    | .assoc c a =>
      (κ.traitArgs[c]?.bind (·.assocSem a) |>.map (·.unshareMask v)).getD ∅
    | .poly id tyApps cArgs trArgs =>
      unshareMaskPolyApp κ hShareWf true id tyApps cArgs trArgs v aliasFuel
    | .polyNoTrees id tyApps cArgs trArgs =>
      unshareMaskPolyApp κ hShareWf false id tyApps cArgs trArgs v aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  /-- Union of `unshareMaskApp` across all array elements. -/
  def unshareMaskArray (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem)
      (elemApp : TyApp) : List LLBCVal → Nat → CoPset
    | [], _ => ∅
    | v :: vs, aliasFuel =>
      unshareMaskApp κ hShareWf elemApp v aliasFuel ∪
        unshareMaskArray κ hShareWf elemApp vs aliasFuel
  termination_by vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  /-- Union of `unshareMaskApp` across aligned field type applications and field values. -/
  def unshareMaskFieldList (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem) :
      List TyApp → List LLBCVal → Nat → CoPset
    | t :: ts, v :: vs, aliasFuel =>
      unshareMaskApp κ hShareWf t v aliasFuel ∪
        unshareMaskFieldList κ hShareWf ts vs aliasFuel
    | _, _, _ => ∅
  termination_by _ vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega
end

theorem unshareMaskApp_polyWith (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (v : LLBCVal) (aliasFuel : Nat) :
    unshareMaskApp κ hShareWf (TyApp.polyWith nst id tyApps cArgs trArgs) v aliasFuel =
      unshareMaskPolyApp κ hShareWf nst id tyApps cArgs trArgs v aliasFuel := by
  cases nst <;> rw [unshareMaskApp.eq_def] <;> rfl

mutual
  private theorem unshareMaskPolyApp_sub (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem)
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp)) (v : LLBCVal) (aliasFuel : Nat) :
      unshareMaskPolyApp κ hShareWf nst id tyApps cArgs trArgs v aliasFuel ⊆ ↑syncN := by
    unfold unshareMaskPolyApp
    cases hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ => dsimp only; exact LawfulSet.empty_subset
    | ok rty =>
      cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => dsimp only; exact LawfulSet.empty_subset
      | ok rTys =>
        cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => dsimp only; exact LawfulSet.empty_subset
        | ok rTrs =>
          cases hgp : getPolyTy? pc.bundle id with
          | error _ => dsimp only; exact LawfulSet.empty_subset
          | ok pty =>
            dsimp only
            cases pty with
            | Ref rk inner =>
              cases rk with
              | Immutable => exact LawfulSet.empty_subset
              | Mutable =>
                cases hv : v with
                | borrowMut _ v_in =>
                  have _hlt : sizeOf v_in < sizeOf v := by
                    rw [hv]; simp only [LLBCVal.borrowMut.sizeOf_spec]; omega
                  exact unshareMaskApp_sub κ hShareWf (.poly inner tyApps cArgs trArgs) v_in 64
                | _ => exact LawfulSet.empty_subset
            | Box inner _ =>
              cases hv : v with
              | box _ inner_v =>
                have _hlt : sizeOf inner_v < sizeOf v := by
                  rw [hv]; simp only [LLBCVal.box.sizeOf_spec]; omega
                exact unshareMaskApp_sub κ hShareWf (.poly inner tyApps cArgs trArgs) inner_v 64
              | _ => exact LawfulSet.empty_subset
            | Array elem _ =>
              dsimp only
              cases rty.ty with
              | Array mElem mCount =>
                cases hv : v with
                | array vs =>
                  dsimp only
                  split
                  · split
                    · exact unshareMaskArray_sub κ hShareWf
                        (TyApp.polyWith nst elem tyApps cArgs trArgs) vs aliasFuel
                    · exact LawfulSet.empty_subset
                  · exact LawfulSet.empty_subset
                | _ => dsimp only; exact LawfulSet.empty_subset
              | _ => dsimp only; exact LawfulSet.empty_subset
            | TypeVar depth vid =>
              dsimp only
              split
              · cases harg : tyApps[vid]? with
                | none => exact LawfulSet.empty_subset
                | some a =>
                  have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                    have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                    rw [TyApp.polyWith_sizeOf]; omega
                  exact unshareMaskApp_sub κ hShareWf a v aliasFuel
              · exact LawfulSet.empty_subset
            | TraitType trId assocId extraTys extraConsts extraTrs =>
              cases haf : aliasFuel with
              | zero => dsimp only; exact LawfulSet.empty_subset
              | succ af' =>
                dsimp only
                cases hrt : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                        trId assocId extraTys extraConsts extraTrs nst with
                | none => dsimp only; exact LawfulSet.empty_subset
                | some a =>
                  have _ha : af' < aliasFuel := by rw [haf]; exact Nat.lt_succ_self af'
                  exact unshareMaskApp_sub κ hShareWf a v af'
            | Adt declId tArgs cArgs' trArgs' =>
              dsimp only
              split
              · rename_i adt mConsts' rTraits' _ _
                split
                · rename_i inner _
                  cases haf : aliasFuel with
                  | zero => exact LawfulSet.empty_subset
                  | succ af' =>
                    have _ha : af' < aliasFuel := by rw [haf]; exact Nat.lt_succ_self af'
                    exact unshareMaskApp_sub κ hShareWf
                      (TyApp.polyWith nst inner
                        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                        mConsts'
                        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                      v af'
                · rename_i _ h_not_alias
                  split
                  · rename_i entry hsem
                    split
                    · rename_i rSub _
                      exact (hShareWf declId entry hsem).adtUnshareMask_sub rSub mConsts' rty v
                    · exact LawfulSet.empty_subset
                  · split
                    · cases h0 : tArgs[0]? with
                      | none => exact LawfulSet.empty_subset
                      | some inner =>
                        cases hv : v with
                        | box _ inner_v =>
                          have _hlt : sizeOf inner_v < sizeOf v := by
                            rw [hv]; simp only [LLBCVal.box.sizeOf_spec]; omega
                          exact unshareMaskApp_sub κ hShareWf (.poly inner tyApps cArgs trArgs) inner_v 64
                        | _ => exact LawfulSet.empty_subset
                    · split
                      · cases v with
                        | unsafeCellShr cid _ =>
                          cases rty.ty.layout? T with
                          | none => exact LawfulSet.empty_subset
                          | some lay =>
                            cases lay with
                            | Sized _ _ => exact pcellN_cid_sub_syncN cid
                            | _ => exact LawfulSet.empty_subset
                        | _ => exact LawfulSet.empty_subset
                      · cases hkind : adt.kind with
                        | Alias inner => exact False.elim (h_not_alias inner hkind)
                        | Struct fields =>
                          dsimp only
                          cases rty.ty with
                          | Tuple sizedFields _ tail =>
                            cases tail with
                            | some _ => exact LawfulSet.empty_subset
                            | none =>
                              cases hv : v with
                              | tuple vs =>
                                dsimp only
                                split
                                · exact unshareMaskFieldList_sub κ hShareWf
                                    (fields.map fun fid => .poly fid
                                      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                      mConsts'
                                      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                                    vs aliasFuel
                                · exact LawfulSet.empty_subset
                              | _ => exact LawfulSet.empty_subset
                          | _ => exact LawfulSet.empty_subset
                        | Enum variants =>
                          dsimp only
                          cases rty.ty with
                          | Enum vmap _ _ _ _ =>
                            cases hv : v with
                            | variant d vs =>
                              dsimp only
                              cases variants.find? (fun (_, vd, _) => vd == d) with
                              | none => exact LawfulSet.empty_subset
                              | some vd =>
                                cases vmap.get d with
                                | none => exact LawfulSet.empty_subset
                                | some var =>
                                  dsimp only
                                  cases var.ty with
                                  | Tuple vSized _ tail =>
                                    cases tail with
                                    | some _ => exact LawfulSet.empty_subset
                                    | none =>
                                      dsimp only
                                      split
                                      · exact unshareMaskFieldList_sub κ hShareWf
                                          (vd.2.2.map fun fid => .poly fid
                                            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                                            mConsts'
                                            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                                          vs aliasFuel
                                      · exact LawfulSet.empty_subset
                                  | _ => exact LawfulSet.empty_subset
                            | _ => exact LawfulSet.empty_subset
                          | _ => exact LawfulSet.empty_subset
                        | Union _ | Opaque => exact LawfulSet.empty_subset
              · exact LawfulSet.empty_subset
            | _ => exact LawfulSet.empty_subset
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; first
          | assumption
          | (simp only [LLBCVal.borrowMut.sizeOf_spec]; omega)
          | (simp only [LLBCVal.box.sizeOf_spec]; omega)
          | (simp only [LLBCVal.array.sizeOf_spec]; omega)
          | (simp only [LLBCVal.tuple.sizeOf_spec]; omega)
          | (simp only [LLBCVal.variant.sizeOf_spec]; omega))
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  /-- Every invariant in `unshareMaskApp` lies in `↑syncN`. -/
  theorem unshareMaskApp_sub (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem)
      (t : TyApp) (v : LLBCVal) (aliasFuel : Nat := 64) :
      unshareMaskApp κ hShareWf t v aliasFuel ⊆ ↑syncN := by
    cases t with
    | base i =>
      rw [unshareMaskApp]
      cases hget : κ.tyArgs[i]? with
      | none => exact LawfulSet.empty_subset
      | some I => exact I.unshareMask_sub v
    | assoc c a =>
      rw [unshareMaskApp]
      cases hget : κ.traitArgs[c]?.bind (·.assocSem a) with
      | none => exact LawfulSet.empty_subset
      | some I => exact I.unshareMask_sub v
    | poly id tyApps cArgs trArgs =>
      rw [unshareMaskApp]
      exact unshareMaskPolyApp_sub κ hShareWf true id tyApps cArgs trArgs v aliasFuel
    | polyNoTrees id tyApps cArgs trArgs =>
      rw [unshareMaskApp]
      exact unshareMaskPolyApp_sub κ hShareWf false id tyApps cArgs trArgs v aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  private theorem unshareMaskArray_sub (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem)
      (elemApp : TyApp) : ∀ (vs : List LLBCVal) (aliasFuel : Nat),
      unshareMaskArray κ hShareWf elemApp vs aliasFuel ⊆ ↑syncN
    | [], _ => by rw [unshareMaskArray]; exact LawfulSet.empty_subset
    | v :: vs, aliasFuel => by
      rw [unshareMaskArray]
      exact copset_union_subset
        (unshareMaskApp_sub κ hShareWf elemApp v aliasFuel)
        (unshareMaskArray_sub κ hShareWf elemApp vs aliasFuel)
  termination_by vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  private theorem unshareMaskFieldList_sub (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem) :
      ∀ (ts : List TyApp) (vs : List LLBCVal) (aliasFuel : Nat),
      unshareMaskFieldList κ hShareWf ts vs aliasFuel ⊆ ↑syncN
    | t :: ts, v :: vs, aliasFuel => by
      rw [unshareMaskFieldList]
      exact copset_union_subset
        (unshareMaskApp_sub κ hShareWf t v aliasFuel)
        (unshareMaskFieldList_sub κ hShareWf ts vs aliasFuel)
    | [], _, _ => by simp only [unshareMaskFieldList]; exact LawfulSet.empty_subset
    | _ :: _, [], _ => by simp only [unshareMaskFieldList]; exact LawfulSet.empty_subset
  termination_by _ vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega
end

/-- Polymorphic type ID wrapper for `unshareMaskApp`. -/
def unshareMaskPoly (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem)
    (pty : PolyTyId) (v : LLBCVal) : CoPset :=
  unshareMaskApp κ hShareWf (TyApp.ofPoly κ pty) v 64

theorem unshareMaskPoly_sub (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem)
    (pty : PolyTyId) (v : LLBCVal) :
    unshareMaskPoly κ hShareWf pty v ⊆ ↑syncN :=
  unshareMaskApp_sub κ hShareWf (TyApp.ofPoly κ pty) v 64

theorem unshareMaskApp_base (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem)
    (i : Nat) (v : LLBCVal) (aliasFuel : Nat) :
    unshareMaskApp κ hShareWf (.base i) v aliasFuel =
      (κ.tyArgs[i]?.map (·.unshareMask v)).getD ∅ := by
  unfold unshareMaskApp; rfl

theorem unshareMaskApp_assoc (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem)
    (c a : Nat) (v : LLBCVal) (aliasFuel : Nat) :
    unshareMaskApp κ hShareWf (.assoc c a) v aliasFuel =
      (κ.traitArgs[c]?.bind (·.assocSem a) |>.map (·.unshareMask v)).getD ∅ := by
  unfold unshareMaskApp; rfl

theorem unshareMaskApp_empty_of_prim (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {pty : PolyTyDef}
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok pty)
    (hprim : match pty with
      | .Int _ _ | .Bool | .Char | .RawByte | .FnDef _ | .FnPtr _ _ _ _
      | .RawPtr _ _ | .DynMetadata _ | .VTablePtr _
      | .Never | .PtrMetadata _ | .Ref .Immutable _ | .Pattern _ _
      | .Str | .Slice _ | .DynTrait _ _ _ _ _ _ _ _ | .Unsupported _ => True
      | _ => False)
    (v : LLBCVal) (aliasFuel : Nat) :
    unshareMaskApp κ hShareWf (TyApp.polyWith nst id tyApps cArgs trArgs) v aliasFuel = ∅ := by
  rw [unshareMaskApp_polyWith]
  unfold unshareMaskPolyApp
  rw [hres, hrl, htrs, hgp]
  cases pty with
  | Ref m _ =>
    cases m
    · simp at hprim
    · rfl
  | Box _ _ | Array _ _ | TypeVar _ _ | TraitType _ _ _ _ _ | Adt _ _ _ _ => simp at hprim
  | _ => rfl

theorem unshareMaskApp_box (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (p' : MrPlace) (inner_v : LLBCVal) (aliasFuel : Nat) :
    unshareMaskApp κ hShareWf (TyApp.polyWith nst id tyApps cArgs trArgs) (.box p' inner_v) aliasFuel =
      unshareMaskApp κ hShareWf (.poly inner tyApps cArgs trArgs) inner_v 64 := by
  rw [unshareMaskApp_polyWith]
  unfold unshareMaskPolyApp
  rw [hres, hrl, htrs, hgp]

theorem unshareMaskApp_unsafeCell (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sz : Size} {al : Align}
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (_hna : ∀ inner, adt.kind ≠ .Alias inner)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (huc : (adt.isUnsafeCell || adt.isUnsafePinned) = true)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (cid : CellId) (γ_sh : GName) (aliasFuel : Nat) :
    unshareMaskApp κ hShareWf (TyApp.polyWith nst id tyApps cArgs trArgs)
        (.unsafeCellShr cid γ_sh) aliasFuel = ↑(pcellN .@ cid) := by
  rw [unshareMaskApp_polyWith]
  unfold unshareMaskPolyApp
  rw [hres, hrl, htrs, hgp]; dsimp only
  rw [hadt, hct]; dsimp only
  cases hk : adt.kind with
  | Alias inner => exact absurd hk (_hna inner)
  | _ =>
    dsimp only
    split
    · rename_i hbad; rw [hnone] at hbad; cases hbad
    · simp only [hnotBox, huc, hlay, Bool.false_eq_true, ↓reduceIte]

mutual
  /-- Shared polymorphic application body for `shareStepsApp` parameterized by `nst : Bool`. -/
  def shareStepsPolyApp (κ : InstCtx T GF pc sem)
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp)) (v : LLBCVal) (aliasFuel : Nat := 64) : Nat :=
    match TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64,
          TyApp.resolveList? T pc κ tyApps true 64,
          TyApp.resolveTraitArgs? T pc κ trArgs,
          getPolyTy? pc.bundle id with
    | .ok rty, .ok rTys, .ok rTrs, .ok pty =>
      let monoEnv : MonoEnv := { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
      match pty with
      | .Ref .Mutable inner =>
        match v with
        | .borrowMut _ v_in =>
          shareStepsApp κ (.poly inner tyApps cArgs trArgs) v_in 64
        | _ => 0
      | .Box inner _ =>
        match v with
        | .box _ inner_v =>
          shareStepsApp κ (.poly inner tyApps cArgs trArgs) inner_v 64
        | _ => 0
      | .Array elem _ =>
        match rty.ty, v with
        | .Array mElem mCount, .array vs =>
          match mElem.layout? T with
          | some (.Sized _ _) =>
            if vs.length == mCount.toNat then
              shareStepsArray κ (TyApp.polyWith nst elem tyApps cArgs trArgs) vs aliasFuel
            else 0
          | _ => 0
        | _, _ => 0
      | .TypeVar depth vid =>
        if depth == 0 then
          match harg : tyApps[vid]? with
          | some a =>
            have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
              have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
              rw [TyApp.polyWith_sizeOf]; omega
            shareStepsApp κ a v aliasFuel
          | none => 0
        else 0
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        match aliasFuel with
        | 0 => 0
        | aliasFuel' + 1 =>
          match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                  trId assocId extraTys extraConsts extraTrs nst with
          | some a => shareStepsApp κ a v aliasFuel'
          | none => 0
      | .Adt declId tArgs cArgs' trArgs' =>
        match findAdt? pc.bundle declId,
              resolveConstsAndTraitsLocal T pc.bundle monoEnv cArgs' trArgs' 63 with
        | .ok adt, .ok (mConsts', rTraits') =>
          let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
          let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
          match adt.kind with
          | .Alias inner =>
            match aliasFuel with
            | 0 => 0
            | aliasFuel' + 1 =>
              shareStepsApp κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) v aliasFuel'
          | _ =>
            match sem.adtEnv declId with
            | some _ => 0
            | none =>
              if adt.isBox then
                match tArgs[0]?, v with
                | some inner, .box _ inner_v =>
                  shareStepsApp κ (.poly inner tyApps cArgs trArgs) inner_v 64
                | _, _ => 0
              else if adt.isUnsafeCell || adt.isUnsafePinned then 0
              else
                match adt.kind with
                | .Struct fields =>
                  let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                  match rty.ty, v with
                  | .Tuple sizedFields _ none, .tuple vs =>
                    if vs.length == sizedFields.length && vs.length == fieldApps.length then
                      shareStepsFieldList κ fieldApps vs aliasFuel
                    else 0
                  | _, _ => 0
                | .Enum variants =>
                  match rty.ty, v with
                  | .Enum vmap _ _ _ _, .variant d vs =>
                    match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
                    | some (_, _, vFields), some var =>
                      let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                      match var.ty with
                      | .Tuple vSized _ none =>
                        if vs.length == vSized.length && vs.length == vFieldApps.length then
                          shareStepsFieldList κ vFieldApps vs aliasFuel
                        else 0
                      | _ => 0
                    | _, _ => 0
                  | _, _ => 0
                | _ => 0
        | _, _ => 0
      | _ => 0
    | _, _, _, _ => 0
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; first
          | assumption
          | (simp only [LLBCVal.borrowMut.sizeOf_spec]; omega)
          | (simp only [LLBCVal.box.sizeOf_spec]; omega)
          | (simp only [LLBCVal.array.sizeOf_spec]; omega)
          | (simp only [LLBCVal.tuple.sizeOf_spec]; omega)
          | (simp only [LLBCVal.variant.sizeOf_spec]; omega))
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  /-- Step-update count required by `evalOwnPlace_share_keyed` at type `t : TyApp` and value `v`. -/
  def shareStepsApp (κ : InstCtx T GF pc sem)
      (t : TyApp) (v : LLBCVal) (aliasFuel : Nat := 64) : Nat :=
    match t with
    | .base i => (κ.tyArgs[i]?.map (·.shareSteps v)).getD 0
    | .assoc c a => (κ.traitArgs[c]?.bind (·.assocSem a) |>.map (·.shareSteps v)).getD 0
    | .poly id tyApps cArgs trArgs =>
      shareStepsPolyApp κ true id tyApps cArgs trArgs v aliasFuel
    | .polyNoTrees id tyApps cArgs trArgs =>
      shareStepsPolyApp κ false id tyApps cArgs trArgs v aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  /-- Sum of `shareStepsApp` across array elements. -/
  def shareStepsArray (κ : InstCtx T GF pc sem)
      (elemApp : TyApp) : List LLBCVal → Nat → Nat
    | [], _ => 0
    | v :: vs, aliasFuel =>
      shareStepsApp κ elemApp v aliasFuel + shareStepsArray κ elemApp vs aliasFuel
  termination_by vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  /-- Sum of `shareStepsApp` across aligned field type applications and field values. -/
  def shareStepsFieldList (κ : InstCtx T GF pc sem) :
      List TyApp → List LLBCVal → Nat → Nat
    | t :: ts, v :: vs, aliasFuel =>
      shareStepsApp κ t v aliasFuel + shareStepsFieldList κ ts vs aliasFuel
    | _, _, _ => 0
  termination_by _ vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega
end

/-- Polymorphic type ID wrapper for `shareStepsApp`. -/
def shareStepsPoly (κ : InstCtx T GF pc sem) (pty : PolyTyId) (v : LLBCVal) : Nat :=
  shareStepsApp κ (TyApp.ofPoly κ pty) v 64

theorem shareStepsApp_polyWith (κ : InstCtx T GF pc sem)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (v : LLBCVal) (aliasFuel : Nat) :
    shareStepsApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v aliasFuel =
      shareStepsPolyApp κ nst id tyApps cArgs trArgs v aliasFuel := by
  cases nst <;> rw [shareStepsApp.eq_def] <;> rfl

mutual
  /-- Shared polymorphic application body for `unshareStepsApp` parameterized by `nst : Bool`. -/
  def unshareStepsPolyApp (κ : InstCtx T GF pc sem)
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp)) (v : LLBCVal) (aliasFuel : Nat := 64) : Nat :=
    match TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64,
          TyApp.resolveList? T pc κ tyApps true 64,
          TyApp.resolveTraitArgs? T pc κ trArgs,
          getPolyTy? pc.bundle id with
    | .ok rty, .ok rTys, .ok rTrs, .ok pty =>
      let monoEnv : MonoEnv := { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
      match pty with
      | .Ref .Mutable inner =>
        match v with
        | .borrowMut _ v_in =>
          unshareStepsApp κ (.poly inner tyApps cArgs trArgs) v_in 64
        | _ => 0
      | .Box inner _ =>
        match v with
        | .box _ inner_v =>
          unshareStepsApp κ (.poly inner tyApps cArgs trArgs) inner_v 64
        | _ => 0
      | .Array elem _ =>
        match rty.ty, v with
        | .Array mElem mCount, .array vs =>
          match mElem.layout? T with
          | some (.Sized _ _) =>
            if vs.length == mCount.toNat then
              unshareStepsArray κ (TyApp.polyWith nst elem tyApps cArgs trArgs) vs aliasFuel
            else 0
          | _ => 0
        | _, _ => 0
      | .TypeVar depth vid =>
        if depth == 0 then
          match harg : tyApps[vid]? with
          | some a =>
            have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
              have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
              rw [TyApp.polyWith_sizeOf]; omega
            unshareStepsApp κ a v aliasFuel
          | none => 0
        else 0
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        match aliasFuel with
        | 0 => 0
        | aliasFuel' + 1 =>
          match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                  trId assocId extraTys extraConsts extraTrs nst with
          | some a => unshareStepsApp κ a v aliasFuel'
          | none => 0
      | .Adt declId tArgs cArgs' trArgs' =>
        match findAdt? pc.bundle declId,
              resolveConstsAndTraitsLocal T pc.bundle monoEnv cArgs' trArgs' 63 with
        | .ok adt, .ok (mConsts', rTraits') =>
          let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
          let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
          match adt.kind with
          | .Alias inner =>
            match aliasFuel with
            | 0 => 0
            | aliasFuel' + 1 =>
              unshareStepsApp κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) v aliasFuel'
          | _ =>
            match sem.adtEnv declId with
            | some _ => 0
            | none =>
              if adt.isBox then
                match tArgs[0]?, v with
                | some inner, .box _ inner_v =>
                  unshareStepsApp κ (.poly inner tyApps cArgs trArgs) inner_v 64
                | _, _ => 0
              else if adt.isUnsafeCell || adt.isUnsafePinned then 0
              else
                match adt.kind with
                | .Struct fields =>
                  let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                  match rty.ty, v with
                  | .Tuple sizedFields _ none, .tuple vs =>
                    if vs.length == sizedFields.length && vs.length == fieldApps.length then
                      unshareStepsFieldList κ fieldApps vs aliasFuel
                    else 0
                  | _, _ => 0
                | .Enum variants =>
                  match rty.ty, v with
                  | .Enum vmap _ _ _ _, .variant d vs =>
                    match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
                    | some (_, _, vFields), some var =>
                      let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                      match var.ty with
                      | .Tuple vSized _ none =>
                        if vs.length == vSized.length && vs.length == vFieldApps.length then
                          unshareStepsFieldList κ vFieldApps vs aliasFuel
                        else 0
                      | _ => 0
                    | _, _ => 0
                  | _, _ => 0
                | _ => 0
        | _, _ => 0
      | _ => 0
    | _, _, _, _ => 0
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; first
          | assumption
          | (simp only [LLBCVal.borrowMut.sizeOf_spec]; omega)
          | (simp only [LLBCVal.box.sizeOf_spec]; omega)
          | (simp only [LLBCVal.array.sizeOf_spec]; omega)
          | (simp only [LLBCVal.tuple.sizeOf_spec]; omega)
          | (simp only [LLBCVal.variant.sizeOf_spec]; omega))
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  /-- Step-update count required by `evalShrPlace_unshare_keyed` at type `t : TyApp` and
      shared value `v`. -/
  def unshareStepsApp (κ : InstCtx T GF pc sem)
      (t : TyApp) (v : LLBCVal) (aliasFuel : Nat := 64) : Nat :=
    match t with
    | .base i => (κ.tyArgs[i]?.map (·.unshareSteps v)).getD 0
    | .assoc c a => (κ.traitArgs[c]?.bind (·.assocSem a) |>.map (·.unshareSteps v)).getD 0
    | .poly id tyApps cArgs trArgs =>
      unshareStepsPolyApp κ true id tyApps cArgs trArgs v aliasFuel
    | .polyNoTrees id tyApps cArgs trArgs =>
      unshareStepsPolyApp κ false id tyApps cArgs trArgs v aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  /-- Sum of `unshareStepsApp` across array elements. -/
  def unshareStepsArray (κ : InstCtx T GF pc sem)
      (elemApp : TyApp) : List LLBCVal → Nat → Nat
    | [], _ => 0
    | v :: vs, aliasFuel =>
      unshareStepsApp κ elemApp v aliasFuel + unshareStepsArray κ elemApp vs aliasFuel
  termination_by vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  /-- Sum of `unshareStepsApp` across aligned field type applications and field values. -/
  def unshareStepsFieldList (κ : InstCtx T GF pc sem) :
      List TyApp → List LLBCVal → Nat → Nat
    | t :: ts, v :: vs, aliasFuel =>
      unshareStepsApp κ t v aliasFuel + unshareStepsFieldList κ ts vs aliasFuel
    | _, _, _ => 0
  termination_by _ vs aliasFuel => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega
end

/-- Polymorphic type ID wrapper for `unshareStepsApp`. -/
def unshareStepsPoly (κ : InstCtx T GF pc sem) (pty : PolyTyId) (v : LLBCVal) : Nat :=
  unshareStepsApp κ (TyApp.ofPoly κ pty) v 64

theorem unshareStepsApp_polyWith (κ : InstCtx T GF pc sem)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (v : LLBCVal) (aliasFuel : Nat) :
    unshareStepsApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v aliasFuel =
      unshareStepsPolyApp κ nst id tyApps cArgs trArgs v aliasFuel := by
  cases nst <;> rw [unshareStepsApp.eq_def] <;> rfl

end UnshareMask

/-! ## Section 2b: `.Pattern`, `.PtrMetadata`, `.TraitType`, & `step_fupdN` Helpers -/

section PatternAndTraitHelpers

private theorem fupd_step_fupdN_fupd {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {E : CoPset} {m : Nat} {P : IProp GF} :
    (|={E}=> |={E}[∅]▷=>^[m] |={E}=> P) ⊢@{IProp GF} |={E}[∅]▷=>^[m] |={E}=> P := by
  cases m with
  | zero => exact BIFUpdate.trans
  | succ m' => exact BIFUpdate.trans

private theorem step_fupdN_fupd_bind {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {E : CoPset} {n m : Nat} {P Q : IProp GF}
    (h : P ⊢@{IProp GF} |={E}[∅]▷=>^[m] |={E}=> Q) :
    (|={E}[∅]▷=>^[n] |={E}=> P) ⊢@{IProp GF} |={E}[∅]▷=>^[n + m] |={E}=> Q :=
  (step_fupdN_mono (BIFUpdate.mono h)).trans
    ((step_fupdN_mono fupd_step_fupdN_fupd).trans step_fupdN_add.mpr)

private theorem step_fupdN_fupd_frame_l {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {E : CoPset} {n : Nat} {R P : IProp GF} :
    R ∗ (|={E}[∅]▷=>^[n] |={E}=> P) ⊢@{IProp GF} |={E}[∅]▷=>^[n] |={E}=> (R ∗ P) :=
  step_fupdN_frame_left.trans (step_fupdN_mono fupd_frame_left)

private theorem step_fupdN_fupd_frame_l_mono {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] {E : CoPset} {n : Nat} {R P Q S : IProp GF}
    (h : P ⊢@{IProp GF} |={E}[∅]▷=>^[n] |={E}=> Q)
    (hpost : R ∗ Q ⊢@{IProp GF} S) :
    R ∗ P ⊢@{IProp GF} |={E}[∅]▷=>^[n] |={E}=> S :=
  (BI.sep_mono_right h).trans (step_fupdN_fupd_frame_l.trans (step_fupdN_mono (BIFUpdate.mono hpost)))

private theorem step_fupdN_fupd_trans_mono {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] {E : CoPset} {n : Nat} {P Q S : IProp GF}
    (h : P ⊢@{IProp GF} |={E}[∅]▷=>^[n] |={E}=> Q)
    (hpost : Q ⊢@{IProp GF} S) :
    P ⊢@{IProp GF} |={E}[∅]▷=>^[n] |={E}=> S :=
  h.trans (step_fupdN_mono (BIFUpdate.mono hpost))

private theorem step_fupdN_fupd_wand {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {E : CoPset} {n : Nat} {P Q : IProp GF} :
    (|={E}[∅]▷=>^[n] |={E}=> P) ∗ (P -∗ Q) ⊢@{IProp GF} |={E}[∅]▷=>^[n] |={E}=> Q := by
  have hcomm : (|={E}[∅]▷=>^[n] |={E}=> P) ∗ (P -∗ Q) ⊢@{IProp GF}
      (P -∗ Q) ∗ (|={E}[∅]▷=>^[n] |={E}=> P) := by
    iintro ⟨H1, H2⟩; iframe H2 H1
  refine hcomm.trans (step_fupdN_fupd_frame_l.trans (step_fupdN_mono (BIFUpdate.mono ?_)))
  iintro ⟨Hwand, HP⟩
  iapply Hwand
  iexact HP

private theorem step_fupdN_fupd_apply_wand {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {E : CoPset} {n : Nat} {P Q R : IProp GF}
    (h : P ⊢@{IProp GF} |={E}[∅]▷=>^[n] |={E}=> Q) :
    P ∗ (Q -∗ R) ⊢@{IProp GF} |={E}[∅]▷=>^[n] |={E}=> R :=
  (BI.sep_mono_left h).trans step_fupdN_fupd_wand

private theorem step_fupdN_fupd_seq_frame {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {E : CoPset} {n m : Nat} {R P Q S : IProp GF}
    (h1 : P ⊢@{IProp GF} |={E}[∅]▷=>^[n] |={E}=> Q)
    (h2 : R ∗ Q ⊢@{IProp GF} |={E}[∅]▷=>^[m] |={E}=> S) :
    R ∗ P ⊢@{IProp GF} |={E}[∅]▷=>^[n + m] |={E}=> S :=
  (BI.sep_mono_right h1).trans (step_fupdN_fupd_frame_l.trans (step_fupdN_fupd_bind h2))

private theorem map_fst_zip_snd_of_length {α β γ : Type _} (f : α × β → γ)
    (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    ((xs.zip ys).map (fun p => (p.2, f p))).map (·.1) = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zip_cons_cons, List.map_cons, ih ys h]

private theorem copset_union_sub_left {A B E : CoPset} (h : A ∪ B ⊆ E) : A ⊆ E :=
  fun x hx => h x (CoPset.in_union.mpr (.inl hx))

private theorem copset_union_sub_right {A B E : CoPset} (h : A ∪ B ⊆ E) : B ⊆ E :=
  fun x hx => h x (CoPset.in_union.mpr (.inr hx))

/-- From `concretizesApp` at one of the primitive constructors, deduce `ShareRel v v` and
    `evalOwnNoAddr`. -/
theorem concretizesApp_to_evalOwnNoAddr_of_primBase
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {nst : Bool} {base : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {pty : PolyTyDef}
    (hprim : match pty with
      | .Int _ _ | .Bool | .Char | .RawByte | .FnDef _ | .FnPtr _ _ _ _
      | .RawPtr _ _ | .DynMetadata _ | .VTablePtr _ => True
      | _ => False)
    (hgp : getPolyTy? pc.bundle base = .ok pty)
    (γt : LLBCThreadId) (v : LLBCVal) (mv : MrValue) (af : Nat) :
    concretizesApp κ (TyApp.polyWith nst base tyApps cArgs trArgs) v mv af ⊢@{IProp GF}
      ⌜ShareRel v v⌝ ∗
      evalOwnNoAddr κ Φ (TyApp.polyWith nst base tyApps cArgs trArgs) γt v af := by
  cases hres : TyApp.resolve? T pc κ (TyApp.polyWith nst base tyApps cArgs trArgs) false 64 with
  | error _ =>
    rw [concretizesApp_polyWith]; unfold concretizesPolyApp
    rw [hres]; iintro %hf; cases hf
  | ok rty =>
    cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
    | error _ =>
      rw [concretizesApp_polyWith]; unfold concretizesPolyApp
      rw [hres, hrl]; iintro %hf; cases hf
    | ok rTys =>
      cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
      | error _ =>
        rw [concretizesApp_polyWith]; unfold concretizesPolyApp
        rw [hres, hrl, htrs]; iintro %hf; cases hf
      | ok rTrs =>
        rw [concretizesApp_polyWith, evalOwnNoAddr_polyWith (aliasFuel := af)]
        unfold concretizesPolyApp evalOwnNoAddrPoly
        rw [hres, hrl, htrs, hgp]
        dsimp only
        cases pty with
        | Int it _ =>
          iintro ⟨%n, %hv, _, %hcan⟩
          subst hv
          isplitr; · ipureintro; exact .int n
          iexists n; ipureintro; exact ⟨rfl, hcan⟩
        | Bool =>
          iintro ⟨%b, %hv, _⟩
          subst hv
          isplitr; · ipureintro; exact .bool b
          iexists b; ipureintro; rfl
        | Char =>
          iintro ⟨%c, %hv, _, %hch⟩
          subst hv
          isplitr; · ipureintro; exact .char c
          iexists c; ipureintro; exact ⟨rfl, hch⟩
        | RawByte =>
          iintro ⟨%b, %hv, _⟩
          subst hv
          isplitr; · ipureintro; exact .rawByte b
          iexists b; ipureintro; rfl
        | FnDef _ =>
          iintro ⟨%hv, _⟩
          subst hv
          isplitr; · ipureintro; exact .fnDef
          ipureintro; rfl
        | FnPtr _ _ _ _ =>
          iintro ⟨%p, ⟨%hv, _⟩, Hval⟩
          subst hv
          isplitr; · ipureintro; exact .fnPtr p
          iexists p; isplitr; · ipureintro; rfl
          iexact Hval
        | RawPtr _ _ | DynMetadata _ | VTablePtr _ =>
          iintro ⟨%p, ⟨%hv, _⟩, Hval⟩
          subst hv
          isplitr; · ipureintro; exact .rawPtr p
          iexists p; isplitr; · ipureintro; rfl
          iexact Hval
        | _ => simp at hprim

/-- Pure-scalar fallback for `.TraitType`: when `isPureScalarTy ty = true`,
    `concretizesResolvedTy` implies `ShareRel v v`. -/
theorem concretizesResolvedTy_pureScalar_shareRel
    {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (ty : Ty) (v : LLBCVal) (mv : MrValue)
    (hps : isPureScalarTy ty = true) :
    concretizesResolvedTy T pc ty v mv ⊢@{IProp GF} ⌜ShareRel v v⌝ := by
  cases ty with
  | Bool =>
    unfold concretizesResolvedTy
    iintro ⟨%b, %hv, _⟩; subst hv; ipureintro; exact .bool b
  | Int _ =>
    unfold concretizesResolvedTy
    iintro ⟨%n, %hv, _, _⟩; subst hv; ipureintro; exact .int n
  | Tuple sizedFields head unsized =>
    cases unsized with
    | some _ => simp [isPureScalarTy] at hps
    | none =>
      cases sizedFields with
      | nil =>
        unfold concretizesResolvedTy
        simp only [List.isEmpty_nil, ↓reduceIte]
        iintro ⟨%hv, _⟩
        rcases hv with rfl | rfl <;> ipureintro
        · exact .tuple .nil
        · exact .fnDef
      | cons _ _ => simp [isPureScalarTy] at hps
  | Ptr ptrTy =>
    cases ptrTy with
    | VTablePtr _ =>
      unfold concretizesResolvedTy
      iintro ⟨%p, ⟨%hv, _⟩, _⟩; subst hv; ipureintro; exact .rawPtr p
    | _ => simp [isPureScalarTy] at hps
  | PatternedPrim innerTy pat =>
    cases innerTy with
    | Ptr ptrTy =>
      cases ptrTy with
      | Raw rmk =>
        cases rmk with
        | None =>
          cases pat with
          | PatternedPtrNonNull =>
            unfold concretizesResolvedTy
            split
            · iintro ⟨⟨%c, %hv, _⟩, _⟩; subst hv; ipureintro; exact .char c
            · unfold concretizesResolvedTy
              iintro ⟨⟨%p, ⟨%hv, _⟩, _⟩, _⟩; subst hv; ipureintro; exact .rawPtr p
          | _ => simp [isPureScalarTy] at hps
        | _ => simp [isPureScalarTy] at hps
      | _ => simp [isPureScalarTy] at hps
    | _ => simp [isPureScalarTy] at hps
  | _ => simp [isPureScalarTy] at hps

private theorem concretizesApp_ptrMetadata_shareRel
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {pt : PolyTyId}
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.PtrMetadata pt))
    (v : LLBCVal) (mv : MrValue) :
    concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv 64 ⊢@{IProp GF}
      ⌜ShareRel v v⌝ := by
  rw [concretizesApp_polyWith]
  unfold concretizesPolyApp
  rw [hres, hrl, htrs, hgp]
  dsimp only
  cases rty.ty with
  | Tuple _ _ _ => iintro ⟨%hv, _⟩; subst hv; ipureintro; exact .tuple .nil
  | Int _ => iintro ⟨%n, %hv, _⟩; subst hv; ipureintro; exact .int n
  | Ptr _ => iintro ⟨%ptr, ⟨%hv, _⟩, _⟩; subst hv; ipureintro; exact .rawPtr ptr
  | PatternedPrim innerTy _ =>
    cases innerTy with
    | Ptr _ => iintro ⟨%ptr, ⟨%hv, _⟩, _⟩; subst hv; ipureintro; exact .rawPtr ptr
    | _ => iintro %hf; cases hf
  | _ => iintro %hf; cases hf

end PatternAndTraitHelpers

/-! ## Section 3: Keyed `shareValPlace` & `unshareValPlace` -/

section ShareUnshareKeyed

local macro "clean_outer_loan" hno:ident hbot:ident : tactic =>
  `(tactic| (
    split
    { rename_i heq_ol
      split at heq_ol
      { simp [LLBCVal.hasNoBot] at $hbot:ident }
      { simp [LLBCVal.hasOuterLoan] at $hno:ident }
      { simp [LLBCVal.hasOuterLoan] at $hno:ident }
      { cases heq_ol } }
    try dsimp only))

local macro "clean_outer_loan_rel" hrel:ident : tactic =>
  `(tactic| (
    split
    { rename_i heq_ol
      split at heq_ol
      { exact absurd rfl ($hrel:ident).ne_bot_left }
      { have hno_ol := ($hrel:ident).hasOuterLoan_left
        simp [LLBCVal.hasOuterLoan] at hno_ol }
      { have hno_ol := ($hrel:ident).hasOuterLoan_left
        simp [LLBCVal.hasOuterLoan] at hno_ol }
      { cases heq_ol } }
    try dsimp only))

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

private theorem box_share_structural
    (κ : InstCtx T GF pc sem)
    (innerApp : TyApp) (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal) (rtyTy : Ty)
    (E F : CoPset) (n : Nat)
    (hrec : evalOwnPlace κ (evalTyAppPreds κ) innerApp γt p' inner_v 64 ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[n] |={E}=> ∃ inner_v_sh, ⌜ShareRel inner_v inner_v_sh⌝ ∗
        evalShrPlace κ (evalTyAppPreds κ) innerApp γt 1 p' inner_v_sh 64 ∗ NaPool γt F) :
    iprop(∃ (id : AllocId) (sz : Size) (al : Align),
      ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
        p'.ptr.metadata = none ∧
        p'.aligned = true ∧
        0 < p'.ptr.thin_pointer.addr ∧
        al.isAligned p'.ptr.thin_pointer.addr = true ∧
        (match TyApp.resolve? T pc κ innerApp false 64 with
         | .ok irty => irty.ty.layout? T = some (.Sized sz al)
         | .error _ => False)⌝ ∗
      live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rtyTy ∗
      stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
      evalOwnPlace κ (evalTyAppPreds κ) innerApp γt p' inner_v 64) ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[n] |={E}=> ∃ v_sh, ⌜ShareRel (.box p' inner_v) v_sh⌝ ∗
        (match v_sh with
         | .box q' inner_v_sh =>
           iprop(∃ (id : AllocId) (sz : Size) (al : Align),
             ⌜q'.ptr.thin_pointer.provenance = some (id, ()) ∧
               q'.ptr.metadata = none ∧
               q'.aligned = true ∧
               0 < q'.ptr.thin_pointer.addr ∧
               al.isAligned q'.ptr.thin_pointer.addr = true ∧
               (match TyApp.resolve? T pc κ innerApp false 64 with
                | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
                | .error _ => False)⌝ ∗
             live_place_pts T pc.env p (.own 1) (.Ptr q'.ptr) rtyTy ∗
             alloc_info (T := T) id .Heap q'.ptr.thin_pointer.addr sz al ∗
             (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own 1) else emp) ∗
             evalShrPlace κ (evalTyAppPreds κ) innerApp γt 1 q' inner_v_sh 64)
         | _ => iprop(⌜False⌝)) ∗ NaPool γt F := by
  iintro ⟨⟨%id, %sz, %al, %hp, Hpts, Hss, Hin⟩, Hpool⟩
  unfold stackSlotTok
  icases Hss with ⟨#Hinfo, Hal⟩
  iapply (step_fupdN_fupd_apply_wand hrec)
  isplitl [Hin Hpool]; · iframe Hin Hpool
  iintro ⟨%inner_v_sh, %hrel, Hin_sh, Hpool'⟩
  iexists (.box p' inner_v_sh)
  isplitr; · ipureintro; exact .box hrel
  dsimp only
  isplitr [Hpool']
  · iexists id, sz, al
    isplitr; · ipureintro; exact hp
    iframe Hpts Hinfo Hal Hin_sh
  · iexact Hpool'

private theorem unsafeCell_share_helper
    (γt : LLBCThreadId)
    (p : MrPlace) (rtyTy : Ty) (sz : Size) (al : Align) (cid : CellId) (bs : List ByteVal)
    (hlay : rtyTy.layout? T = some (.Sized sz al)) (E F : CoPset) :
    iprop(⌜bs.length = sz.bytesNat⌝ ∗
      live_place_pts_raw T pc.env p (.own 1) bs rtyTy ∗
      pcellAuth cid (some bs) ∗
      (∃ q_idle, pcellPark cid 1 q_idle)) ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v_sh, ⌜ShareRel (.unsafeCell cid bs) v_sh⌝ ∗
        (match v_sh with
         | LLBCVal.unsafeCellShr cid' γ_sh =>
           iprop(∃ id off kind ba asz aal,
             ⌜sz.bytesNat > 0 → Size.bytesNat asz > 0⌝ ∗
             place_meta T p rtyTy id off ∗
             alloc_info (T := T) id kind ba asz aal ∗
             (if h : asz.bytesNat > 0 then
               alloc_alive_nat T id kind asz (.own 1) (qp_nat_inv asz.bytesNat h) sz.bytesNat
              else emp) ∗
             pcellInv (hlc := hlc) T id off sz.bytesNat cid' γ_sh ∗
             CancelableInvariant.own γ_sh 1)
         | _ => iprop(⌜False⌝)) ∗ NaPool γt F := by
  iintro ⟨⟨%hlen, Hraw, Hauth, Hpark⟩, Hpool⟩
  unfold live_place_pts_raw
  icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hinfo, Hsl⟩
  have hsz_eq : sz' = sz := by have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; rfl
  have hal_eq : al' = al := by have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; rfl
  subst sz'; subst al'
  have hmeta : ⊢@{IProp GF} alloc_info (T := T) id kind ba asz aal -∗ place_meta T p rtyTy id off := by
    iintro #Hi
    unfold place_meta
    iexists kind, ba, asz, aal, sz, al
    isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
    iexact Hi
  ihave #Hpm := hmeta $$ Hinfo
  by_cases hpos : sz.bytesNat > 0
  · have hbs_pos : bs.length > 0 := by omega
    icases (live_slice_pts_to_raw_and_alive id off (.own 1) bs hbs_pos).mp $$ Hsl with
      ⟨%k', %ba', %asz', %aal', %hasz', #Hi', Hslice, Hal⟩
    ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hinfo Hi'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    imod pcell_share (T := T) (E := E) (id := id) (off := off) (len := sz.bytesNat)
        (cid := cid) (bs := bs) $$ Hslice [ ] Hauth Hpark with ⟨%γ_sh, #Hinv, Hown⟩
    · ipureintro; exact hlen
    imodintro
    iexists (LLBCVal.unsafeCellShr cid γ_sh)
    isplitr; · ipureintro; exact .unsafeCell cid bs γ_sh
    dsimp only
    isplitr [Hpool]
    · iexists id, off, kind, ba, asz, aal
      isplitr; · ipureintro; exact fun _ => hasz'
      isplitr; · iexact Hpm
      isplitr; · iexact Hinfo
      isplitl [Hal]
      · rw [dite_eq_left_of_eq_true (eq_true hasz')]
        rw [(alloc_alive_nat_pos id kind asz (.own 1) (qp_nat_inv asz.bytesNat hasz') sz.bytesNat hpos).to_eq]
        have hq : qpMulNat bs.length hbs_pos (qp_nat_inv_default asz.bytesNat) =
            qpMulNat sz.bytesNat hpos (qp_nat_inv asz.bytesNat hasz') := by
          rw [qp_nat_inv_default_pos asz.bytesNat hasz']; ext; simp [qpMulNat_val, hlen]
        rw [hq]
        iexact Hal
      · iframe Hinv Hown
    · iexact Hpool
  · have hz : sz.bytesNat = 0 := by omega
    have hbs_nil : bs = [] := List.length_eq_zero_iff.mp (hlen.trans hz)
    subst hbs_nil
    have hslice_emp : ⊢@{IProp GF} alloc_slice_pts (T := T) id off (.own 1) [] := by
      unfold alloc_slice_pts; itrivial
    ihave Hslice := hslice_emp
    imod pcell_share (T := T) (E := E) (id := id) (off := off) (len := sz.bytesNat)
        (cid := cid) (bs := []) $$ Hslice [ ] Hauth Hpark with ⟨%γ_sh, #Hinv, Hown⟩
    · ipureintro; exact hlen
    imodintro
    iexists (LLBCVal.unsafeCellShr cid γ_sh)
    isplitr; · ipureintro; exact .unsafeCell cid [] γ_sh
    dsimp only
    isplitr [Hpool]
    · iexists id, off, kind, ba, asz, aal
      isplitr; · ipureintro; exact fun h => absurd h hpos
      isplitr; · iexact Hpm
      isplitr; · iexact Hinfo
      isplitr
      · split
        · next h =>
          rw [hz, (alloc_alive_nat_zero (T := T) id kind asz (.own 1) (qp_nat_inv asz.bytesNat h)).to_eq]
          itrivial
        · itrivial
      · iframe Hinv Hown
    · iexact Hpool

private theorem evalOwnPlaceArrayElems_share_keyed
    (κ : InstCtx T GF pc sem)
    (elemApp : TyApp) (p : MrPlace) (elemSz : Size) (γt : LLBCThreadId) (E : CoPset) :
    ∀ (idx : Nat) (vs : List LLBCVal) (aliasFuel : Nat) (F : CoPset),
      vs.all LLBCVal.hasNoLoans = true →
      vs.all LLBCVal.hasNoBot = true →
      (∀ w ∈ vs, ∀ i F' E', w.hasNoLoans = true → w.hasNoBot = true →
        evalOwnPlace κ (evalTyAppPreds κ) elemApp γt (placeOffset p ⟨i * elemSz.raw⟩) w aliasFuel ∗
          NaPool γt F' ⊢@{IProp GF}
          |={E'}[∅]▷=>^[shareStepsApp κ elemApp w aliasFuel] |={E'}=>
            ∃ w_sh, ⌜ShareRel w w_sh⌝ ∗
              evalShrPlace κ (evalTyAppPreds κ) elemApp γt 1 (placeOffset p ⟨i * elemSz.raw⟩) w_sh aliasFuel ∗
                NaPool γt F') →
      evalOwnPlaceArrayElems κ (evalTyAppPreds κ) elemApp p elemSz idx γt vs aliasFuel ∗ NaPool γt F ⊢@{IProp GF}
        |={E}[∅]▷=>^[shareStepsArray κ elemApp vs aliasFuel] |={E}=>
          ∃ vs_sh : List LLBCVal, ⌜List.Forall₂ ShareRel vs vs_sh⌝ ∗
            evalShrPlaceArrayElems κ (evalTyAppPreds κ) elemApp 1 p elemSz idx γt vs_sh aliasFuel ∗ NaPool γt F
  | _, [], _, _, _, _, _ => by
    unfold evalOwnPlaceArrayElems evalShrPlaceArrayElems shareStepsArray
    dsimp only [step_fupdN]
    iintro ⟨_, Hpool⟩
    imodintro
    iexists []
    isplitr; · ipureintro; exact .nil
    isplitr; · itrivial
    iexact Hpool
  | idx, w :: ws, aliasFuel, F, hno, hbot, hrec => by
    simp only [List.all_cons, Bool.and_eq_true] at hno hbot
    have hw := hrec w (by simp) idx F E hno.1 hbot.1
    have hws := evalOwnPlaceArrayElems_share_keyed κ elemApp p elemSz γt E
      (idx + 1) ws aliasFuel F hno.2 hbot.2
      (fun u hu i F' E' => hrec u (List.mem_cons_of_mem _ hu) i F' E')
    unfold evalOwnPlaceArrayElems shareStepsArray
    refine BIBase.Entails.trans (Q := iprop(
      evalOwnPlaceArrayElems κ (evalTyAppPreds κ) elemApp p elemSz (idx + 1) γt ws aliasFuel ∗
      (evalOwnPlace κ (evalTyAppPreds κ) elemApp γt (placeOffset p ⟨idx * elemSz.raw⟩) w aliasFuel ∗ NaPool γt F))) ?_
      (step_fupdN_fupd_seq_frame hw ?_)
    · iintro ⟨⟨Hw, Hws⟩, Hpool⟩; iframe Hws Hw Hpool
    · iintro ⟨Hws, ⟨%w_sh, %hrel, Hw_sh, Hpool1⟩⟩
      iapply (step_fupdN_fupd_apply_wand hws)
      isplitl [Hws Hpool1]; · iframe Hws Hpool1
      iintro ⟨%ws_sh, %hfa, Hws_sh, Hpool2⟩
      iexists (w_sh :: ws_sh)
      isplitr; · ipureintro; exact .cons hrel hfa
      have hunf : evalShrPlaceArrayElems κ (evalTyAppPreds κ) elemApp 1 p elemSz idx γt (w_sh :: ws_sh) aliasFuel =
          iprop(evalShrPlace κ (evalTyAppPreds κ) elemApp γt 1 (placeOffset p ⟨idx * elemSz.raw⟩) w_sh aliasFuel ∗
            evalShrPlaceArrayElems κ (evalTyAppPreds κ) elemApp 1 p elemSz (idx + 1) γt ws_sh aliasFuel) := by
        conv => lhs; unfold evalShrPlaceArrayElems
      rw [hunf]
      iframe Hw_sh Hws_sh Hpool2

private theorem evalOwnPlaceFieldList_share_keyed
    (κ : InstCtx T GF pc sem)
    (p : MrPlace) (γt : LLBCThreadId) (E : CoPset) :
    ∀ (ts : List TyApp) (fs : List (Offset × Ty)) (vs : List LLBCVal) (aliasFuel : Nat) (F : CoPset),
      vs.all LLBCVal.hasNoLoans = true →
      vs.all LLBCVal.hasNoBot = true →
      (∀ t ∈ ts, ∀ (f : Offset × Ty) (w : LLBCVal), w ∈ vs → ∀ F' E',
        w.hasNoLoans = true → w.hasNoBot = true →
        evalOwnPlace κ (evalTyAppPreds κ) t γt (placeOffset p f.1) w aliasFuel ∗
          NaPool γt F' ⊢@{IProp GF}
          |={E'}[∅]▷=>^[shareStepsApp κ t w aliasFuel] |={E'}=>
            ∃ w_sh, ⌜ShareRel w w_sh⌝ ∗
              evalShrPlace κ (evalTyAppPreds κ) t γt 1 (placeOffset p f.1) w_sh aliasFuel ∗
                NaPool γt F') →
      evalOwnPlaceFieldList κ (evalTyAppPreds κ) ts p fs γt vs aliasFuel ∗ NaPool γt F ⊢@{IProp GF}
        |={E}[∅]▷=>^[shareStepsFieldList κ ts vs aliasFuel] |={E}=>
          ∃ vs_sh : List LLBCVal, ⌜List.Forall₂ ShareRel vs vs_sh⌝ ∗
            evalShrPlaceFieldList κ (evalTyAppPreds κ) ts 1 p fs γt vs_sh aliasFuel ∗ NaPool γt F
  | [], [], [], _, _, _, _, _ => by
    unfold evalOwnPlaceFieldList evalShrPlaceFieldList shareStepsFieldList
    dsimp only [step_fupdN]
    iintro ⟨_, Hpool⟩
    imodintro
    iexists []
    isplitr; · ipureintro; exact .nil
    isplitr; · itrivial
    iexact Hpool
  | t :: ts, f :: fs, w :: ws, aliasFuel, F, hno, hbot, hrec => by
    simp only [List.all_cons, Bool.and_eq_true] at hno hbot
    have hw := hrec t (by simp) f w (by simp) F E hno.1 hbot.1
    have hws := evalOwnPlaceFieldList_share_keyed κ p γt E ts fs ws aliasFuel F
      hno.2 hbot.2 (fun t' ht' f' w' hw' =>
        hrec t' (List.mem_cons_of_mem _ ht') f' w' (List.mem_cons_of_mem _ hw'))
    unfold evalOwnPlaceFieldList shareStepsFieldList
    refine BIBase.Entails.trans (Q := iprop(
      evalOwnPlaceFieldList κ (evalTyAppPreds κ) ts p fs γt ws aliasFuel ∗
      (evalOwnPlace κ (evalTyAppPreds κ) t γt (placeOffset p f.1) w aliasFuel ∗ NaPool γt F))) ?_
      (step_fupdN_fupd_seq_frame hw ?_)
    · iintro ⟨⟨Hw, Hws⟩, Hpool⟩; iframe Hws Hw Hpool
    · iintro ⟨Hws, ⟨%w_sh, %hrel, Hw_sh, Hpool1⟩⟩
      iapply (step_fupdN_fupd_apply_wand hws)
      isplitl [Hws Hpool1]; · iframe Hws Hpool1
      iintro ⟨%ws_sh, %hfa, Hws_sh, Hpool2⟩
      iexists (w_sh :: ws_sh)
      isplitr; · ipureintro; exact .cons hrel hfa
      have hunf : evalShrPlaceFieldList κ (evalTyAppPreds κ) (t :: ts) 1 p (f :: fs) γt (w_sh :: ws_sh) aliasFuel =
          iprop(evalShrPlace κ (evalTyAppPreds κ) t γt 1 (placeOffset p f.1) w_sh aliasFuel ∗
            evalShrPlaceFieldList κ (evalTyAppPreds κ) ts 1 p fs γt ws_sh aliasFuel) := by
        conv => lhs; unfold evalShrPlaceFieldList
      rw [hunf]
      iframe Hw_sh Hws_sh Hpool2
  | [], _ :: _, _, _, _, _, _, _ | _ :: _, [], _, _, _, _, _, _
  | [], [], _ :: _, _, _, _, _, _ | _ :: _, _ :: _, [], _, _, _, _, _ => by
    unfold evalOwnPlaceFieldList; iintro ⟨%hf, _⟩; cases hf

private theorem adtNonAlias_prefix_share
    (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    (declId : Nat) (adt : PolyAdtDecl)
    (tArgs : List PolyTyId) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (subApps : List TyApp) (mConsts' : List Int) (_rTraits' : List ResolvedTraitRef)
    (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (E F : CoPset)
    (restSteps : Nat)
    (ownBody : IProp GF) (shrBody : LLBCVal → IProp GF) :
    v.hasNoLoans = true → v.hasNoBot = true →
    (sem.adtEnv declId = none → adt.isBox = true →
      ∀ inner p' inner_v, tArgs[0]? = some inner → v = .box p' inner_v →
        inner_v.hasNoLoans = true → inner_v.hasNoBot = true →
        evalOwnPlace κ (evalTyAppPreds κ) (.poly inner tyApps cArgs trArgs) γt p' inner_v 64 ∗
          NaPool γt F ⊢@{IProp GF}
          |={E}[∅]▷=>^[shareStepsApp κ (.poly inner tyApps cArgs trArgs) inner_v 64] |={E}=>
            ∃ inner_v_sh, ⌜ShareRel inner_v inner_v_sh⌝ ∗
              evalShrPlace κ (evalTyAppPreds κ) (.poly inner tyApps cArgs trArgs) γt 1 p' inner_v_sh 64 ∗
                NaPool γt F) →
    (sem.adtEnv declId = none → adt.isBox = false →
      (adt.isUnsafeCell || adt.isUnsafePinned) = false →
      ownBody ∗ NaPool γt F ⊢@{IProp GF}
        |={E}[∅]▷=>^[restSteps] |={E}=> ∃ v_sh, ⌜ShareRel v v_sh⌝ ∗ shrBody v_sh ∗ NaPool γt F) →
    (match sem.adtEnv declId with
     | some entry =>
       match TyApp.resolveList? T pc κ subApps true 64 with
       | .ok rSub =>
         (entry.mkPreds
           ((subApps.zip rSub).map fun (a, r) =>
             (r,
               if entry.isContractive then
                 { evalTyAppPreds κ a with concretizes := concretizesApp κ a }
               else
                 { (evalTyAppPreds κ a).later with concretizes := concretizesApp κ a }))
           mConsts' rty).ownPlace γt p v
       | .error _ => iprop(⌜False⌝)
     | none =>
       if adt.isBox then
         match tArgs[0]? with
         | some inner =>
           let innerApp := TyApp.poly inner tyApps cArgs trArgs
           match v with
           | .box p' inner_v =>
             iprop(∃ (id : AllocId) (sz : Size) (al : Align),
               ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
                 p'.ptr.metadata = none ∧
                 p'.aligned = true ∧
                 0 < p'.ptr.thin_pointer.addr ∧
                 al.isAligned p'.ptr.thin_pointer.addr = true ∧
                 (match TyApp.resolve? T pc κ innerApp false 64 with
                  | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
                  | .error _ => False)⌝ ∗
               live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
               stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
               evalOwnPlace κ (evalTyAppPreds κ) innerApp γt p' inner_v 64)
           | _ => iprop(⌜False⌝)
         | none => iprop(⌜False⌝)
       else if adt.isUnsafeCell || adt.isUnsafePinned then
         match v, rty.ty.layout? T with
         | .unsafeCell cid bs, some (.Sized sz _) =>
           iprop(⌜bs.length = sz.bytesNat⌝ ∗
             live_place_pts_raw T pc.env p (.own 1) bs rty.ty ∗
             pcellAuth cid (some bs) ∗
             (∃ q_idle, pcellPark cid 1 q_idle))
         | _, _ => iprop(⌜False⌝)
       else ownBody) ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[match sem.adtEnv declId with
        | some _ => 0
        | none =>
          if adt.isBox then
            match tArgs[0]?, v with
            | some inner, .box _ inner_v =>
              shareStepsApp κ (.poly inner tyApps cArgs trArgs) inner_v 64
            | _, _ => 0
          else if adt.isUnsafeCell || adt.isUnsafePinned then 0
          else restSteps] |={E}=> ∃ v_sh, ⌜ShareRel v v_sh⌝ ∗
        (match sem.adtEnv declId with
         | some entry =>
           match TyApp.resolveList? T pc κ subApps true 64 with
           | .ok rSub =>
             (entry.mkPreds
               ((subApps.zip rSub).map fun (a, r) =>
                 (r,
                   if entry.isContractive then
                     { evalTyAppPreds κ a with concretizes := concretizesApp κ a }
                   else
                     { (evalTyAppPreds κ a).later with concretizes := concretizesApp κ a }))
               mConsts' rty).shrPlace γt 1 p v_sh
           | .error _ => iprop(⌜False⌝)
         | none =>
           if adt.isBox then
             match tArgs[0]? with
             | some inner =>
               let innerApp := TyApp.poly inner tyApps cArgs trArgs
               match v_sh with
               | .box q' inner_v_sh =>
                 iprop(∃ (id : AllocId) (sz : Size) (al : Align),
                   ⌜q'.ptr.thin_pointer.provenance = some (id, ()) ∧
                     q'.ptr.metadata = none ∧
                     q'.aligned = true ∧
                     0 < q'.ptr.thin_pointer.addr ∧
                     al.isAligned q'.ptr.thin_pointer.addr = true ∧
                     (match TyApp.resolve? T pc κ innerApp false 64 with
                      | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
                      | .error _ => False)⌝ ∗
                   live_place_pts T pc.env p (.own 1) (.Ptr q'.ptr) rty.ty ∗
                   alloc_info (T := T) id .Heap q'.ptr.thin_pointer.addr sz al ∗
                   (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own 1) else emp) ∗
                   evalShrPlace κ (evalTyAppPreds κ) innerApp γt 1 q' inner_v_sh 64)
               | _ => iprop(⌜False⌝)
             | none => iprop(⌜False⌝)
           else if adt.isUnsafeCell || adt.isUnsafePinned then
             match v_sh, rty.ty.layout? T with
             | .unsafeCellShr cid' γ_sh, some (.Sized sz _) =>
               iprop(∃ id off kind ba asz aal,
                 ⌜sz.bytesNat > 0 → asz.bytesNat > 0⌝ ∗
                 place_meta T p rty.ty id off ∗
                 alloc_info (T := T) id kind ba asz aal ∗
                 (if h : asz.bytesNat > 0 then
                   alloc_alive_nat T id kind asz (.own 1) (qp_nat_inv asz.bytesNat h) sz.bytesNat
                  else emp) ∗
                 pcellInv (hlc := hlc) T id off sz.bytesNat cid' γ_sh ∗
                 CancelableInvariant.own γ_sh 1)
             | _, _ => iprop(⌜False⌝)
           else shrBody v_sh) ∗ NaPool γt F := by
  intro hno hbot hBoxRec hrest
  cases hsem : sem.adtEnv declId with
  | some entry =>
    cases hrsub : TyApp.resolveList? T pc κ subApps true 64 with
    | error _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
    | ok rSub =>
      dsimp only [step_fupdN]
      have hentWf := hShareWf declId entry hsem
      let args := (subApps.zip rSub).map fun (a, r) =>
        (r, { evalTyAppPreds κ a with concretizes := concretizesApp κ a })
      have hmap :
          args.map (fun (r, P) => (r, if entry.isContractive then P else P.later)) =
          (subApps.zip rSub).map (fun (a, r) => (r,
            if entry.isContractive then
              { evalTyAppPreds κ a with concretizes := concretizesApp κ a }
            else
              { (evalTyAppPreds κ a).later with concretizes := concretizesApp κ a })) := by
        simp only [args, List.map_map]
        congr 1
      rw [← hmap]
      iintro H
      imod hentWf.mkPreds_share_keyed args mConsts' rty γt p v E F hno hbot $$ H with
        ⟨%v_sh, ⟨%hrel, _⟩, Hsh, Hpool'⟩
      imodintro
      iexists v_sh
      isplitr; · ipureintro; exact hrel
      iframe Hsh Hpool'
  | none =>
    by_cases hbox : adt.isBox
    · simp only [hbox, ↓reduceIte]
      cases ht0 : tArgs[0]? with
      | none => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
      | some inner =>
        cases hv : v with
        | box p' inner_v =>
          dsimp only
          have hno_in : inner_v.hasNoLoans = true := by simpa [hv] using hno
          have hbot_in : inner_v.hasNoBot = true := by simpa [hv] using hbot
          have hstep := box_share_structural κ (.poly inner tyApps cArgs trArgs) γt p p' inner_v
            rty.ty E F (shareStepsApp κ (.poly inner tyApps cArgs trArgs) inner_v 64)
            (hBoxRec hsem hbox inner p' inner_v ht0 hv hno_in hbot_in)
          refine BIBase.Entails.trans hstep (step_fupdN_mono (BIFUpdate.mono ?_))
          iintro ⟨%v_sh, %hrel, Hsh, Hpool'⟩
          iexists v_sh
          isplitr; · ipureintro; exact hrel
          cases v_sh with
          | box q' inner_v_sh => dsimp only; iframe Hsh Hpool'
          | _ => icases Hsh with %hf; cases hf
        | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
    · simp only [hbox, Bool.false_eq_true, ↓reduceIte]
      by_cases huc : (adt.isUnsafeCell || adt.isUnsafePinned)
      · simp only [huc, ↓reduceIte, step_fupdN]
        cases v with
        | unsafeCell cid bs =>
          cases hlay : rty.ty.layout? T with
          | none => dsimp only; iintro ⟨%hf, _⟩; cases hf
          | some lay =>
            cases lay with
            | Sized sz al =>
              dsimp only
              iintro ⟨Huc, Hpool⟩
              have hstep := unsafeCell_share_helper (GF := GF) (pc := pc) γt p rty.ty sz al cid bs hlay E F
              imod hstep $$ [Huc Hpool] with ⟨%v_sh, %hrel, Hsh, Hpool'⟩
              · iframe Huc Hpool
              imodintro
              iexists v_sh
              isplitr; · ipureintro; exact hrel
              cases v_sh with
              | unsafeCellShr cid' γ_sh => dsimp only; iframe Hsh Hpool'
              | _ => icases Hsh with %hf; cases hf
            | _ => dsimp only; iintro ⟨%hf, _⟩; cases hf
        | _ => dsimp only; iintro ⟨%hf, _⟩; cases hf
      · have hbox_f : adt.isBox = false := Bool.eq_false_iff.mpr hbox
        have huc_f : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr huc
        simp only [huc_f, Bool.false_eq_true, ↓reduceIte]
        exact hrest hsem hbox_f huc_f

mutual
  /-- Shared polymorphic application body for `evalOwnPlace_share_keyed`. -/
  private theorem evalOwnPlacePoly_share_keyed
      (κ : InstCtx T GF pc sem)
      (hShareWf : SemCtxShareWf sem)
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp))
      (hShareable : ShareableApp κ (TyApp.polyWith nst id tyApps cArgs trArgs))
      (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (E F : CoPset)
      (aliasFuel : Nat)
      (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true) :
      evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt p v aliasFuel ∗
        NaPool γt F ⊢@{IProp GF}
        |={E}[∅]▷=>^[shareStepsPolyApp κ nst id tyApps cArgs trArgs v aliasFuel] |={E}=>
          ∃ v_sh, ⌜ShareRel v v_sh⌝ ∗
            evalShrPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt 1 p v_sh aliasFuel ∗
              NaPool γt F := by
    cases hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ =>
      unfold evalOwnPlacePoly shareStepsPolyApp
      rw [hres]; dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
    | ok rty =>
      cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ =>
        unfold evalOwnPlacePoly shareStepsPolyApp
        rw [hres, hrl]; dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
      | ok rTys =>
        cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ =>
          unfold evalOwnPlacePoly shareStepsPolyApp
          rw [hres, hrl, htrs]; dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
        | ok rTrs =>
          cases hgp : getPolyTy? pc.bundle id with
          | error _ =>
            unfold evalOwnPlacePoly shareStepsPolyApp
            rw [hres, hrl, htrs, hgp]; dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
          | ok pty =>
            unfold evalOwnPlacePoly shareStepsPolyApp
            rw [hres, hrl, htrs, hgp]; dsimp only
            clean_outer_loan hno hbot
            conv => rhs; arg 4; arg 3; arg 1; ext v_sh; arg 2; arg 1; unfold evalShrPlacePoly
                    rw [hres, hrl, htrs, hgp]
            dsimp only
            cases pty with
            | Int it _ =>
              dsimp only [step_fupdN]
              iintro ⟨⟨%n, ⟨%hv, %hcan⟩, Hpts⟩, Hpool⟩
              subst hv; imodintro; iexists (.int n)
              isplitr; · ipureintro; exact .int n
              isplitr [Hpool]; · iexists n; isplitr; · { ipureintro; exact ⟨rfl, hcan⟩ }; iexact Hpts
              · iexact Hpool
            | Bool =>
              dsimp only [step_fupdN]
              iintro ⟨⟨%b, %hv, Hpts⟩, Hpool⟩
              subst hv; imodintro; iexists (.bool b)
              isplitr; · ipureintro; exact .bool b
              isplitr [Hpool]; · iexists b; isplitr; · { ipureintro; rfl }; iexact Hpts
              · iexact Hpool
            | Char =>
              dsimp only [step_fupdN]
              iintro ⟨⟨%c, ⟨%hv, %hch⟩, Hpts⟩, Hpool⟩
              subst hv; imodintro; iexists (.char c)
              isplitr; · ipureintro; exact .char c
              isplitr [Hpool]; · iexists c; isplitr; · { ipureintro; exact ⟨rfl, hch⟩ }; iexact Hpts
              · iexact Hpool
            | RawByte =>
              dsimp only [step_fupdN]
              iintro ⟨⟨%b, %hv, Hpts⟩, Hpool⟩
              subst hv; imodintro; iexists (.rawByte b)
              isplitr; · ipureintro; exact .rawByte b
              isplitr [Hpool]; · iexists b; isplitr; · { ipureintro; rfl }; iexact Hpts
              · iexact Hpool
            | FnDef _ =>
              dsimp only [step_fupdN]
              iintro ⟨⟨%hv, Hpts⟩, Hpool⟩
              subst hv; imodintro; iexists .fnDef
              isplitr; · ipureintro; exact .fnDef
              isplitr [Hpool]; · isplitr; · { ipureintro; rfl }; iexact Hpts
              · iexact Hpool
            | FnPtr _ _ _ _ =>
              dsimp only [step_fupdN]
              iintro ⟨⟨%ptr, %hv, Hpts⟩, Hpool⟩
              subst hv; imodintro; iexists (.fnPtr ptr)
              isplitr; · ipureintro; exact .fnPtr ptr
              isplitr [Hpool]; · iexists ptr; isplitr; · { ipureintro; rfl }; iexact Hpts
              · iexact Hpool
            | RawPtr _ _ | DynMetadata _ | VTablePtr _ =>
              dsimp only [step_fupdN]
              iintro ⟨⟨%ptr, %hv, Hpts⟩, Hpool⟩
              subst hv; imodintro; iexists (.rawPtr ptr)
              isplitr; · ipureintro; exact .rawPtr ptr
              isplitr [Hpool]; · iexists ptr; isplitr; · { ipureintro; rfl }; iexact Hpts
              · iexact Hpool
            | Never | Str | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
              dsimp only [step_fupdN]
              iintro ⟨%hf, _⟩; cases hf
            | PtrMetadata pt =>
              dsimp only [step_fupdN]
              iintro ⟨⟨%mv, Hpts, #Hc⟩, Hpool⟩
              ihave %hrel := concretizesApp_ptrMetadata_shareRel κ hres hrl htrs hgp v mv $$ Hc
              imodintro; iexists v
              isplitr; · ipureintro; exact hrel
              isplitr [Hpool]; · iexists mv; iframe Hpts Hc
              · iexact Hpool
            | Ref rk inner =>
              cases rk with
              | Immutable =>
                dsimp only [step_fupdN]
                iintro ⟨⟨%ℓ, %p', %hv, Hpts, Htok⟩, Hpool⟩
                subst hv; imodintro; iexists (.borrowShr ℓ)
                isplitr; · ipureintro; exact .borrowShr ℓ
                isplitr [Hpool]; · iexists ℓ, p'; isplitr; · { ipureintro; rfl }; iframe Hpts Htok
                · iexact Hpool
              | Mutable =>
                cases hv : v with
                | borrowMut ℓ v_in =>
                  dsimp only
                  rw [hv] at hno hbot
                  simp only [LLBCVal.hasNoLoans_borrowMut] at hno
                  simp only [LLBCVal.hasNoBot_borrowMut] at hbot
                  have _hlt : sizeOf v_in < sizeOf v := by
                    rw [hv]; simp only [LLBCVal.borrowMut.sizeOf_spec]; omega
                  have hstep := hShareable.step (.refMut hgp)
                  have hrec (p' : MrPlace) := evalOwnPlace_share_keyed κ hShareWf
                    (.poly inner tyApps cArgs trArgs) hstep γt p' v_in E F 64 hno hbot
                  iintro ⟨⟨%p', Hpts, #Htok, Hin⟩, Hpool⟩
                  iapply (step_fupdN_fupd_apply_wand (hrec p'))
                  isplitl [Hin Hpool]; · iframe Hin Hpool
                  iintro ⟨%v_in', %hrel, Hin', Hpool'⟩
                  iexists (.borrowMut ℓ v_in')
                  isplitr; · ipureintro; exact .borrowMut hrel
                  isplitr [Hpool']; · iexists p'; iframe Hpts Htok Hin'
                  · iexact Hpool'
                | borrowRes ℓ =>
                  dsimp only [step_fupdN]
                  iintro ⟨⟨%p', Hpts, Htok⟩, Hpool⟩
                  imodintro; iexists (.borrowRes ℓ)
                  isplitr; · ipureintro; exact .borrowRes ℓ
                  isplitr [Hpool]; · iexists p'; iframe Hpts Htok
                  · iexact Hpool
                | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
            | Box inner alloc? =>
              cases hv : v with
              | box p' inner_v =>
                dsimp only
                rw [hv] at hno hbot
                simp only [LLBCVal.hasNoLoans_box] at hno
                simp only [LLBCVal.hasNoBot_box] at hbot
                have _hlt : sizeOf inner_v < sizeOf v := by
                  rw [hv]; simp only [LLBCVal.box.sizeOf_spec]; omega
                have hstep := hShareable.step (.box hgp)
                exact box_share_structural κ (.poly inner tyApps cArgs trArgs) γt p p' inner_v rty.ty
                  E F (shareStepsApp κ (.poly inner tyApps cArgs trArgs) inner_v 64)
                  (evalOwnPlace_share_keyed κ hShareWf (.poly inner tyApps cArgs trArgs) hstep
                    γt p' inner_v E F 64 hno hbot)
              | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
            | Array elem _ =>
              cases hr : rty.ty with
              | Array mElem mCount =>
                cases hv : v with
                | array vs =>
                  dsimp only
                  cases hm : mElem.layout? T with
                  | none => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                  | some lay =>
                    cases lay with
                    | Sized elemSz _ =>
                      dsimp only
                      by_cases hlen : (vs.length == mCount.toNat)
                      · simp only [hlen, ↓reduceIte]
                        have hno_l : vs.all LLBCVal.hasNoLoans = true := by simpa [hv] using hno
                        have hbot_l : vs.all LLBCVal.hasNoBot = true := by simpa [hv] using hbot
                        have hstep := hShareable.step (.array hgp)
                        have har := evalOwnPlaceArrayElems_share_keyed κ
                          (TyApp.polyWith nst elem tyApps cArgs trArgs) p elemSz γt E 0 vs aliasFuel F
                          hno_l hbot_l
                          (fun w hw i F' E' hnow hbotw => by
                            have _hlt : sizeOf w < sizeOf v := by
                              rw [hv]; exact LLBCVal.mem_array_sizeOf_lt hw
                            exact evalOwnPlace_share_keyed κ hShareWf
                              (TyApp.polyWith nst elem tyApps cArgs trArgs) hstep γt
                              (placeOffset p ⟨i * elemSz.raw⟩) w E' F' aliasFuel hnow hbotw)
                        iintro ⟨⟨%id, %off, #Hm, Helems⟩, Hpool⟩
                        iapply (step_fupdN_fupd_apply_wand har)
                        isplitl [Helems Hpool]; · iframe Helems Hpool
                        iintro ⟨%vs', %hfa, Helems', Hpool'⟩
                        iexists (.array vs')
                        isplitr; · ipureintro; exact .array hfa
                        dsimp only
                        have hlen_eq : (vs'.length == mCount.toNat) = true := by
                          have h1 := beq_iff_eq.mp hlen
                          exact beq_iff_eq.mpr (hfa.length_eq.symm.trans h1)
                        simp only [hm, hlen_eq, ↓reduceIte]
                        isplitr [Hpool']
                        · iexists id, off; iframe Hm Helems'
                        · iexact Hpool'
                      · simp only [hlen, Bool.false_eq_true, ↓reduceIte, step_fupdN]
                        iintro ⟨%hf, _⟩; cases hf
                    | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
              | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
            | Pattern base patOpt =>
              cases aliasFuel with
              | zero => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
              | succ aliasFuel' =>
                dsimp only [step_fupdN]
                iintro ⟨⟨%mv, Hpts, #Hc, _⟩, Hpool⟩
                have hnode := hShareable.here
                rw [ShareableNode.polyWith] at hnode
                have hnode' := hnode rty hres
                rw [hgp] at hnode'
                rcases hnode' with ⟨bpty, hgp_base, hprim⟩
                have hcon_unf :
                    concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv (aliasFuel' + 1) =
                    iprop(concretizesApp κ (TyApp.polyWith nst base tyApps cArgs trArgs) v mv aliasFuel' ∗
                      val_valid T pc.env mv rty.ty) := by
                  rw [concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres, hrl, htrs, hgp]
                ihave ⟨Hc_base, _⟩ := (by rw [hcon_unf] :
                  concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv (aliasFuel' + 1) ⊢@{IProp GF}
                    concretizesApp κ (TyApp.polyWith nst base tyApps cArgs trArgs) v mv aliasFuel' ∗
                      val_valid T pc.env mv rty.ty) $$ Hc
                ihave ⟨%hrel, _⟩ :=
                  concretizesApp_to_evalOwnNoAddr_of_primBase κ (evalTyAppPreds κ) hprim hgp_base
                    γt v mv aliasFuel' $$ Hc_base
                imodintro
                iexists v
                isplitr; · ipureintro; exact hrel
                isplitr [Hpool]
                · iexists mv; iframe Hpts Hc
                · iexact Hpool
            | TypeVar depth vid =>
              by_cases hd : depth == 0
              · simp only [hd, ↓reduceIte]
                cases harg : tyApps[vid]? with
                | none => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                | some a =>
                  dsimp only
                  have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                    have hm := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                    rw [TyApp.polyWith_sizeOf]; omega
                  have hgp0 : getPolyTy? pc.bundle id = .ok (.TypeVar 0 vid) := by
                    simpa [beq_iff_eq.mp hd] using hgp
                  have hstep := hShareable.step (.typeVar hgp0 harg)
                  exact evalOwnPlace_share_keyed κ hShareWf a hstep γt p v E F aliasFuel hno hbot
              · simp only [hd, Bool.false_eq_true, ↓reduceIte, step_fupdN]
                iintro ⟨%hf, _⟩; cases hf
            | TraitType trId assocId extraTys extraConsts extraTrs =>
              cases haf : aliasFuel with
              | zero => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
              | succ af' =>
                dsimp only
                cases hrt : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                        trId assocId extraTys extraConsts extraTrs nst with
                | some a =>
                  dsimp only
                  have _ha : af' < aliasFuel := by rw [haf]; exact Nat.lt_succ_self af'
                  have hstep := hShareable.step (.traitType hgp hrl htrs hrt)
                  have hrec := evalOwnPlace_share_keyed κ hShareWf a hstep γt p v E F af' hno hbot
                  iintro ⟨⟨%ha_res, Hin⟩, Hpool⟩
                  iapply (step_fupdN_fupd_apply_wand hrec)
                  isplitl [Hin Hpool]; · iframe Hin Hpool
                  iintro ⟨%v_sh, %hrel, Hin_sh, Hpool'⟩
                  iexists v_sh
                  isplitr; · ipureintro; exact hrel
                  isplitr [Hpool']
                  · isplitr; · { ipureintro; exact ha_res }
                    iexact Hin_sh
                  · iexact Hpool'
                | none =>
                  dsimp only
                  by_cases hps : isPureScalarTy rty.ty
                  · simp only [hps, ↓reduceIte, step_fupdN]
                    iintro ⟨⟨%mv, Hpts, #Hc⟩, Hpool⟩
                    ihave %hrel := concretizesResolvedTy_pureScalar_shareRel pc rty.ty v mv hps $$ Hc
                    imodintro
                    iexists v
                    isplitr; · ipureintro; exact hrel
                    isplitr [Hpool]; · iexists mv; iframe Hpts Hc
                    · iexact Hpool
                  · simp only [hps, Bool.false_eq_true, ↓reduceIte, step_fupdN]
                    iintro ⟨%hf, _⟩; cases hf
            | Adt declId tArgs cArgs' trArgs' =>
              dsimp only
              cases hadt : findAdt? pc.bundle declId with
              | error _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
              | ok adt =>
                cases hct : resolveConstsAndTraitsLocal T pc.bundle
                    { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
                | error _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                | ok cr =>
                  rcases cr with ⟨mConsts', rTraits'⟩
                  dsimp only
                  let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
                  let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
                  have boxRec :
                      sem.adtEnv declId = none → adt.isBox = true →
                      ∀ inner p' inner_v, tArgs[0]? = some inner → v = .box p' inner_v →
                        inner_v.hasNoLoans = true → inner_v.hasNoBot = true →
                        evalOwnPlace κ (evalTyAppPreds κ) (.poly inner tyApps cArgs trArgs)
                            γt p' inner_v 64 ∗ NaPool γt F ⊢@{IProp GF}
                          |={E}[∅]▷=>^[shareStepsApp κ (.poly inner tyApps cArgs trArgs) inner_v 64]
                            |={E}=> ∃ inner_v_sh, ⌜ShareRel inner_v inner_v_sh⌝ ∗
                              evalShrPlace κ (evalTyAppPreds κ) (.poly inner tyApps cArgs trArgs)
                                γt 1 p' inner_v_sh 64 ∗ NaPool γt F :=
                    fun hsem hbox inner p' inner_v ht0 hv hno_in hbot_in => by
                      have _hlt : sizeOf inner_v < sizeOf v := by
                        rw [hv]; simp only [LLBCVal.box.sizeOf_spec]; omega
                      have hstep := hShareable.step (.adtBox hgp hrl htrs hadt hct hsem hbox ht0)
                      exact evalOwnPlace_share_keyed κ hShareWf (.poly inner tyApps cArgs trArgs)
                        hstep γt p' inner_v E F 64 hno_in hbot_in
                  cases hkind : adt.kind with
                  | Alias inner =>
                    cases haf : aliasFuel with
                    | zero => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                    | succ af' =>
                      dsimp only
                      by_cases hmid : TyApp.resolve? T pc κ
                          (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty
                      · simp only [subApps, subTrArgs, guardAliasResolve_true hmid]
                        have _ha : af' < aliasFuel := by rw [haf]; exact Nat.lt_succ_self af'
                        have hstep := hShareable.step (.adtAlias hgp hrl htrs hadt hct hkind)
                        exact evalOwnPlace_share_keyed κ hShareWf
                          (TyApp.polyWith nst inner subApps mConsts' subTrArgs)
                          hstep γt p v E F af' hno hbot
                      · simp only [subApps, subTrArgs, guardAliasResolve_false hmid]; iintro ⟨%hf, _⟩; cases hf
                  | Struct fields =>
                    dsimp only
                    let fieldApps := fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
                    let restSteps :=
                      match rty.ty, v with
                      | .Tuple sizedFields _ none, .tuple vs =>
                        if vs.length == sizedFields.length && vs.length == fieldApps.length then
                          shareStepsFieldList κ fieldApps vs aliasFuel
                        else 0
                      | _, _ => 0
                    refine adtNonAlias_prefix_share κ hShareWf declId adt tArgs tyApps cArgs trArgs
                      subApps mConsts' rTraits' rty γt p v E F restSteps _ _ hno hbot boxRec
                      (fun hsem hbox_f huc_f => ?_)
                    cases hr : rty.ty with
                    | Tuple sizedFields head tail =>
                      cases tail with
                      | some _ => dsimp only [restSteps, hr, step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                      | none =>
                        cases hv : v with
                        | tuple vs =>
                          dsimp only [restSteps]; rw [hr, hv]; dsimp only
                          by_cases hlen : (vs.length == sizedFields.length &&
                              vs.length == fieldApps.length)
                          · simp only [fieldApps, subApps, subTrArgs] at hlen ⊢
                            simp only [hlen, ↓reduceIte]
                            by_cases hal : tupleFieldsAligned T p sizedFields
                            · simp only [hal, ↓reduceIte]
                              have hno_l : vs.all LLBCVal.hasNoLoans = true := by simpa [hv] using hno
                              have hbot_l : vs.all LLBCVal.hasNoBot = true := by simpa [hv] using hbot
                              have hfl := evalOwnPlaceFieldList_share_keyed κ
                                p γt E fieldApps sizedFields vs aliasFuel F hno_l hbot_l
                                (fun ft hft f w hw F' E' hnow hbotw => by
                                  have _hlt : sizeOf w < sizeOf v := by
                                    rw [hv]; exact LLBCVal.mem_tuple_sizeOf_lt hw
                                  simp only [fieldApps, List.mem_map] at hft
                                  rcases hft with ⟨fid, hfid, rfl⟩
                                  have hstep := hShareable.step
                                    (.adtStruct hgp hrl htrs hadt hct hsem hbox_f huc_f hkind hfid)
                                  exact evalOwnPlace_share_keyed κ hShareWf
                                    (.poly fid subApps mConsts' subTrArgs) hstep γt
                                    (placeOffset p f.1) w E' F' aliasFuel hnow hbotw)
                              iintro ⟨⟨%id, %off, #Hm, Hfs, Hgaps⟩, Hpool⟩
                              iapply (step_fupdN_fupd_apply_wand hfl)
                              isplitl [Hfs Hpool]; · iframe Hfs Hpool
                              iintro ⟨%vs', %hfa, Hfs', Hpool'⟩
                              iexists (.tuple vs')
                              isplitr; · ipureintro; exact .tuple hfa
                              dsimp only
                              have hlen_eq : (vs'.length == sizedFields.length &&
                                  vs'.length == fieldApps.length) = true := by
                                simp only [Bool.and_eq_true, beq_iff_eq] at hlen ⊢
                                exact ⟨hfa.length_eq.symm.trans hlen.1, hfa.length_eq.symm.trans hlen.2⟩
                              simp only [fieldApps, subApps, subTrArgs] at hlen_eq
                              simp only [hlen_eq, hal, ↓reduceIte]
                              isplitr [Hpool']
                              · iexists id, off; iframe Hm Hfs' Hgaps
                              · iexact Hpool'
                            · simp only [hal, Bool.false_eq_true, ↓reduceIte]
                              iintro ⟨⟨%mvs, _, Hpts, _⟩, _⟩
                              iexfalso
                              ihave %hpa := live_place_pts_tuple_aligned pc.env p (.own 1)
                                (.Tuple mvs) sizedFields head $$ Hpts
                              have hnode := hShareable.here
                              rw [ShareableNode.polyWith] at hnode
                              have hnp_rty := hnode rty hres
                              rw [hgp] at hnp_rty
                              have hnp := hnp_rty adt hadt hsem hbox_f huc_f (Or.inl ⟨fields, hkind⟩)
                              have hnp_tup : NonPackedTy T (.Tuple sizedFields head none) = true := by
                                rw [← hr]; exact hnp
                              exact absurd (tupleFieldsAligned_of_nonPacked T p sizedFields head hnp_tup hpa)
                                (by simp [hal])
                          · simp only [fieldApps, subApps, subTrArgs] at hlen ⊢
                            simp only [hlen, Bool.false_eq_true, ↓reduceIte, step_fupdN]
                            iintro ⟨%hf, _⟩; cases hf
                        | _ => dsimp only [restSteps]; rw [hr, hv]; dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                    | _ => dsimp only [restSteps]; rw [hr]; dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                  | Enum variants =>
                    dsimp only
                    let restSteps :=
                      match rty.ty, v with
                      | .Enum vmap _ _ _ _, .variant d vs =>
                        match variants.find? (fun ((_, vd, _) : String × Int × List PolyTyId) => vd == d),
                              vmap.get d with
                        | some (_, _, vFields), some var =>
                          let vFieldApps :=
                            vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
                          match var.ty with
                          | .Tuple vSized _ none =>
                            if vs.length == vSized.length && vs.length == vFieldApps.length then
                              shareStepsFieldList κ vFieldApps vs aliasFuel
                            else 0
                          | _ => 0
                        | _, _ => 0
                      | _, _ => 0
                    refine adtNonAlias_prefix_share κ hShareWf declId adt tArgs tyApps cArgs trArgs
                      subApps mConsts' rTraits' rty γt p v E F restSteps _ _ hno hbot boxRec
                      (fun hsem hbox_f huc_f => ?_)
                    cases hr : rty.ty with
                    | Enum vmap dt disc size align =>
                      cases hv : v with
                      | variant d vs =>
                        dsimp only [restSteps]; rw [hr, hv]; dsimp only
                        cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
                        | none => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                        | some vd =>
                          rcases vd with ⟨vname, vd', vFields⟩
                          cases hvm : vmap.get d with
                          | none => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                          | some var =>
                            dsimp only
                            let vFieldApps := vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
                            cases hvty : var.ty with
                            | Tuple vSized vHead tail =>
                              cases tail with
                              | some _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                              | none =>
                                dsimp only
                                by_cases hlen : (vs.length == vSized.length &&
                                    vs.length == vFieldApps.length)
                                · simp only [vFieldApps, subApps, subTrArgs] at hlen ⊢
                                  simp only [hlen, ↓reduceIte]
                                  by_cases hok : (intervalsDisjoint (tupleFieldIntervals T vSized)
                                      (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized)
                                  · simp only [hok, ↓reduceIte]
                                    have hno_l : vs.all LLBCVal.hasNoLoans = true := by simpa [hv] using hno
                                    have hbot_l : vs.all LLBCVal.hasNoBot = true := by simpa [hv] using hbot
                                    have hmem_var := List.mem_of_find?_eq_some hvf
                                    have hfl := evalOwnPlaceFieldList_share_keyed κ
                                      p γt E vFieldApps vSized vs aliasFuel F hno_l hbot_l
                                      (fun ft hft f w hw F' E' hnow hbotw => by
                                        have _hlt : sizeOf w < sizeOf v := by
                                          rw [hv]; exact LLBCVal.mem_variant_sizeOf_lt hw
                                        simp only [vFieldApps, List.mem_map] at hft
                                        rcases hft with ⟨fid, hfid, rfl⟩
                                        have hstep := hShareable.step
                                          (.adtEnum hgp hrl htrs hadt hct hsem hbox_f huc_f hkind hmem_var hfid)
                                        exact evalOwnPlace_share_keyed κ hShareWf
                                          (.poly fid subApps mConsts' subTrArgs) hstep γt
                                          (placeOffset p f.1) w E' F' aliasFuel hnow hbotw)
                                    iintro ⟨⟨%id, %off, #Hm, Hfs, Htags, Hgaps⟩, Hpool⟩
                                    iapply (step_fupdN_fupd_apply_wand hfl)
                                    isplitl [Hfs Hpool]; · iframe Hfs Hpool
                                    iintro ⟨%vs', %hfa, Hfs', Hpool'⟩
                                    iexists (.variant d vs')
                                    isplitr; · ipureintro; exact .variant hfa
                                    dsimp only
                                    have hlen_eq : (vs'.length == vSized.length &&
                                        vs'.length == vFieldApps.length) = true := by
                                      simp only [Bool.and_eq_true, beq_iff_eq] at hlen ⊢
                                      exact ⟨hfa.length_eq.symm.trans hlen.1, hfa.length_eq.symm.trans hlen.2⟩
                                    simp only [vFieldApps, subApps, subTrArgs] at hlen_eq
                                    simp only [hvf, hvm, hvty, hlen_eq, hok, ↓reduceIte]
                                    isplitr [Hpool']
                                    · iexists id, off; iframe Hm Hfs' Htags Hgaps
                                    · iexact Hpool'
                                  · simp only [hok, Bool.false_eq_true, ↓reduceIte]
                                    iintro ⟨⟨%mvs, _, Hpts, _⟩, _⟩
                                    iexfalso
                                    ihave %hpa := live_place_pts_enum_aligned pc.env p (.own 1)
                                      (.Variant d (.Tuple mvs)) vmap dt disc size align $$ Hpts
                                    have hnode := hShareable.here
                                    rw [ShareableNode.polyWith] at hnode
                                    have hnp_rty := hnode rty hres
                                    rw [hgp] at hnp_rty
                                    have hnp := hnp_rty adt hadt hsem hbox_f huc_f (Or.inr ⟨variants, hkind⟩)
                                    have hnp_enum : NonPackedTy T (.Enum vmap dt disc size align) = true := by
                                      rw [← hr]; exact hnp
                                    exact absurd (enumVariant_splittable_of_nonPacked T p vmap dt disc size align
                                      d var vSized vHead hnp_enum hpa hvm hvty) (by simp [hok])
                                · simp only [vFieldApps, subApps, subTrArgs] at hlen ⊢
                                  simp only [hlen, Bool.false_eq_true, ↓reduceIte, step_fupdN]
                                  iintro ⟨%hf, _⟩; cases hf
                            | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                      | _ => dsimp only [restSteps]; rw [hr, hv]; dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                    | _ => dsimp only [restSteps]; rw [hr]; dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                  | Union _ =>
                    dsimp only
                    refine adtNonAlias_prefix_share κ hShareWf declId adt tArgs tyApps cArgs trArgs
                      subApps mConsts' rTraits' rty γt p v E F 0
                      (iprop(∃ cs, ⌜v = LLBCVal.union cs⌝ ∗ live_place_pts T pc.env p (.own 1) (.Union cs) rty.ty))
                      (fun v_sh => iprop(∃ cs, ⌜v_sh = LLBCVal.union cs⌝ ∗ live_place_pts T pc.env p (.own 1) (.Union cs) rty.ty))
                      hno hbot boxRec (fun _ _ _ => ?_)
                    dsimp only [step_fupdN]
                    iintro ⟨⟨%cs, %hv, Hpts⟩, Hpool⟩
                    subst hv
                    imodintro
                    iexists (.union cs)
                    isplitr; · ipureintro; exact .union cs
                    isplitr [Hpool]
                    · iexists cs; isplitr; · { ipureintro; rfl }; iexact Hpts
                    · iexact Hpool
                  | Opaque =>
                    dsimp only
                    exact adtNonAlias_prefix_share κ hShareWf declId adt tArgs tyApps cArgs trArgs
                      subApps mConsts' rTraits' rty γt p v E F 0 iprop(⌜False⌝) (fun _ => iprop(⌜False⌝))
                      hno hbot boxRec (fun _ _ _ => by dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf)
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; assumption)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; assumption)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; assumption)

  /-- Keyed sharing on `evalOwnPlace` → `evalShrPlace` at fixed `Φ := evalTyAppPreds κ`. -/
  theorem evalOwnPlace_share_keyed
      (κ : InstCtx T GF pc sem)
      (hShareWf : SemCtxShareWf sem)
      (t : TyApp) (hShareable : ShareableApp κ t)
      (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (E F : CoPset)
      (aliasFuel : Nat)
      (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true) :
      evalOwnPlace κ (evalTyAppPreds κ) t γt p v aliasFuel ∗ NaPool γt F ⊢@{IProp GF}
        |={E}[∅]▷=>^[shareStepsApp κ t v aliasFuel] |={E}=>
          ∃ v_sh, ⌜ShareRel v v_sh⌝ ∗
            evalShrPlace κ (evalTyAppPreds κ) t γt 1 p v_sh aliasFuel ∗ NaPool γt F := by
    cases t with
    | base i =>
      unfold evalOwnPlace evalShrPlace shareStepsApp
      cases hget : κ.tyArgs[i]? with
      | none => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
      | some I => exact I.share_keyed γt p v E F hno hbot
    | assoc c a =>
      unfold evalOwnPlace evalShrPlace shareStepsApp
      cases hget : κ.traitArgs[c]?.bind (·.assocSem a) with
      | none => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
      | some I => exact I.share_keyed γt p v E F hno hbot
    | poly id tyApps cArgs trArgs =>
      unfold evalOwnPlace evalShrPlace shareStepsApp
      exact evalOwnPlacePoly_share_keyed κ hShareWf true id tyApps cArgs trArgs hShareable
        γt p v E F aliasFuel hno hbot
    | polyNoTrees id tyApps cArgs trArgs =>
      unfold evalOwnPlace evalShrPlace shareStepsApp
      exact evalOwnPlacePoly_share_keyed κ hShareWf false id tyApps cArgs trArgs hShareable
        γt p v E F aliasFuel hno hbot
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      subst_vars
      simp only [TyApp.polyWith, ↓reduceIte, Bool.false_eq_true]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega
end

/-- Keyed sharing on `(evalTyAppPreds κ t).ownPlace` → `(evalTyAppPreds κ t).shrPlace`. -/
theorem evalTyAppPreds_share_keyed
    (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    (t : TyApp) (hShareable : ShareableApp κ t)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (E F : CoPset)
    (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true) :
    (evalTyAppPreds κ t).ownPlace γt p v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[shareStepsApp κ t v 64] |={E}=>
        ∃ v_sh, ⌜ShareRel v v_sh⌝ ∗ (evalTyAppPreds κ t).shrPlace γt 1 p v_sh ∗ NaPool γt F := by
  rw [evalTyAppPreds_ownPlace]
  simp only [evalTyAppPreds_shrPlace]
  exact evalOwnPlace_share_keyed κ hShareWf t hShareable γt p v E F 64 hno hbot

/-- Top-level sharing theorem for `ownValPlace` → `shrValPlace`. -/
theorem shareValPlace
    (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    (pty : PolyTyId) (hShareable : ShareablePoly κ pty)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (E F : CoPset)
    (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true) :
    ownValPlace κ γt p pty v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[shareStepsPoly κ pty v] |={E}=>
        ∃ v_sh, ⌜ShareRel v v_sh⌝ ∗ shrValPlace κ γt 1 p pty v_sh ∗ NaPool γt F := by
  unfold ownValPlace shrValPlace shareStepsPoly
  exact evalTyAppPreds_share_keyed κ hShareWf (TyApp.ofPoly κ pty) hShareable γt p v E F hno hbot

/-! ### Section 3b: Keyed Unsharing (`unshareValPlace`) -/

private theorem unsafeCell_unshare_helper
    (γt : LLBCThreadId)
    (p : MrPlace) (rtyTy : Ty) (sz : Size) (al : Align) (cid : CellId) (γ_sh : GName)
    (hlay : rtyTy.layout? T = some (.Sized sz al)) (E F : CoPset)
    (hsub : ↑(pcellN .@ cid) ⊆ E) :
    iprop(∃ id off kind ba asz aal,
      ⌜sz.bytesNat > 0 → Size.bytesNat asz > 0⌝ ∗
      place_meta T p rtyTy id off ∗
      alloc_info (T := T) id kind ba asz aal ∗
      (if h : asz.bytesNat > 0 then
        alloc_alive_nat T id kind asz (.own 1) (qp_nat_inv asz.bytesNat h) sz.bytesNat
       else emp) ∗
      pcellInv (hlc := hlc) T id off sz.bytesNat cid γ_sh ∗
      CancelableInvariant.own γ_sh 1) ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v, ⌜ShareRel v (.unsafeCellShr cid γ_sh)⌝ ∗
        (match v with
         | LLBCVal.unsafeCell cid' bs =>
           iprop(⌜bs.length = sz.bytesNat⌝ ∗
             live_place_pts_raw T pc.env p (.own 1) bs rtyTy ∗
             pcellAuth cid' (some bs) ∗
             (∃ q_idle, pcellPark cid' 1 q_idle))
         | _ => iprop(⌜False⌝)) ∗ NaPool γt F := by
  iintro ⟨⟨%id, %off, %kind, %ba, %asz, %aal, %hpos_imp, Hpm, #Hinfo, Hal, #Hinv, Hown⟩, Hpool⟩
  unfold place_meta
  icases Hpm with ⟨%k', %ba', %asz', %aal', %sz', %al', %hp, #Hi'⟩
  ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hinfo Hi'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  have hsz_eq : sz' = sz := by have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; rfl
  have hal_eq : al' = al := by have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; rfl
  subst sz'; subst al'
  imod pcell_unshare_at (T := T) (E := E) (id := id) (off := off) (len := sz.bytesNat)
      (cid := cid) (γ_sh := γ_sh) hsub $$ Hinv Hown with ⟨%bs, %hlen, Hslice, Hauth, Hpark⟩
  imodintro
  iexists (LLBCVal.unsafeCell cid bs)
  isplitr; · ipureintro; exact .unsafeCell cid bs γ_sh
  dsimp only
  isplitr [Hpool]
  · isplitr; · ipureintro; exact hlen
    isplitr [Hauth Hpark]
    · by_cases hpos : sz.bytesNat > 0
      · have hasz : asz.bytesNat > 0 := hpos_imp hpos
        have hbs_pos : bs.length > 0 := by omega
        irevert Hal
        rw [dite_eq_left_of_eq_true (eq_true hasz)]
        rw [(alloc_alive_nat_pos id kind asz (.own 1) (qp_nat_inv asz.bytesNat hasz) sz.bytesNat hpos).to_eq]
        iintro Hal
        have hq : qpMulNat sz.bytesNat hpos (qp_nat_inv asz.bytesNat hasz) =
            qpMulNat bs.length hbs_pos (qp_nat_inv_default asz.bytesNat) := by
          rw [qp_nat_inv_default_pos asz.bytesNat hasz]; ext; simp [qpMulNat_val, hlen]
        unfold live_place_pts_raw
        iexists id, kind, ba, asz, aal, off, sz, al
        isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hlen⟩
        isplitr; · iexact Hinfo
        iapply (live_slice_pts_to_raw_and_alive id off (.own 1) bs hbs_pos).mpr
        iexists kind, ba, asz, aal
        isplitr; · ipureintro; exact hasz
        isplitr; · iexact Hinfo
        isplitl [Hslice]; · iexact Hslice
        rw [← hq]; iexact Hal
      · have hz : sz.bytesNat = 0 := by omega
        have hbs_nil : bs = [] := List.length_eq_zero_iff.mp (hlen.trans hz)
        subst hbs_nil
        unfold live_place_pts_raw
        iexists id, kind, ba, asz, aal, off, sz, al
        isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hlen⟩
        isplitr; · iexact Hinfo
        iapply (live_slice_pts_nil id off (.own 1)).mpr
        itrivial
    · iframe Hauth Hpark
  · iexact Hpool

private theorem evalShrPlaceArrayElems_unshare_keyed
    (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem)
    (elemApp : TyApp) (p : MrPlace) (elemSz : Size) (γt : LLBCThreadId) (E : CoPset) :
    ∀ (idx : Nat) (vs_sh : List LLBCVal) (aliasFuel : Nat) (F : CoPset),
      unshareMaskArray κ hShareWf elemApp vs_sh aliasFuel ⊆ E →
      (∀ w_sh ∈ vs_sh, ∀ i F' E', unshareMaskApp κ hShareWf elemApp w_sh aliasFuel ⊆ E' →
        evalShrPlace κ (evalTyAppPreds κ) elemApp γt 1 (placeOffset p ⟨i * elemSz.raw⟩) w_sh aliasFuel ∗
          NaPool γt F' ⊢@{IProp GF}
          |={E'}[∅]▷=>^[unshareStepsApp κ elemApp w_sh aliasFuel] |={E'}=>
            ∃ w, ⌜ShareRel w w_sh⌝ ∗
              evalOwnPlace κ (evalTyAppPreds κ) elemApp γt (placeOffset p ⟨i * elemSz.raw⟩) w aliasFuel ∗
                NaPool γt F') →
      evalShrPlaceArrayElems κ (evalTyAppPreds κ) elemApp 1 p elemSz idx γt vs_sh aliasFuel ∗
        NaPool γt F ⊢@{IProp GF}
        |={E}[∅]▷=>^[unshareStepsArray κ elemApp vs_sh aliasFuel] |={E}=>
          ∃ vs : List LLBCVal, ⌜List.Forall₂ ShareRel vs vs_sh⌝ ∗
            evalOwnPlaceArrayElems κ (evalTyAppPreds κ) elemApp p elemSz idx γt vs aliasFuel ∗
              NaPool γt F
  | _, [], _, _, _, _ => by
    unfold evalShrPlaceArrayElems evalOwnPlaceArrayElems unshareStepsArray
    dsimp only [step_fupdN]
    iintro ⟨_, Hpool⟩
    imodintro
    iexists []
    isplitr; · ipureintro; exact .nil
    isplitr; · itrivial
    iexact Hpool
  | idx, w_sh :: ws_sh, aliasFuel, F, hmask, hrec => by
    unfold unshareMaskArray at hmask
    have hmask1 := copset_union_sub_left hmask
    have hmask2 := copset_union_sub_right hmask
    have hw := hrec w_sh (by simp) idx F E hmask1
    have hws := evalShrPlaceArrayElems_unshare_keyed κ hShareWf elemApp p elemSz γt E
      (idx + 1) ws_sh aliasFuel F hmask2
      (fun u hu i F' E' => hrec u (List.mem_cons_of_mem _ hu) i F' E')
    unfold evalShrPlaceArrayElems unshareStepsArray
    refine BIBase.Entails.trans (Q := iprop(
      evalShrPlaceArrayElems κ (evalTyAppPreds κ) elemApp 1 p elemSz (idx + 1) γt ws_sh aliasFuel ∗
      (evalShrPlace κ (evalTyAppPreds κ) elemApp γt 1 (placeOffset p ⟨idx * elemSz.raw⟩) w_sh aliasFuel ∗ NaPool γt F))) ?_
      (step_fupdN_fupd_seq_frame hw ?_)
    · iintro ⟨⟨Hw, Hws⟩, Hpool⟩; iframe Hws Hw Hpool
    · iintro ⟨Hws, ⟨%w, %hrel, Hw_own, Hpool1⟩⟩
      iapply (step_fupdN_fupd_apply_wand hws)
      isplitl [Hws Hpool1]; · iframe Hws Hpool1
      iintro ⟨%ws, %hfa, Hws_own, Hpool2⟩
      iexists (w :: ws)
      isplitr; · ipureintro; exact .cons hrel hfa
      have hunf : evalOwnPlaceArrayElems κ (evalTyAppPreds κ) elemApp p elemSz idx γt (w :: ws) aliasFuel =
          iprop(evalOwnPlace κ (evalTyAppPreds κ) elemApp γt (placeOffset p ⟨idx * elemSz.raw⟩) w aliasFuel ∗
            evalOwnPlaceArrayElems κ (evalTyAppPreds κ) elemApp p elemSz (idx + 1) γt ws aliasFuel) := by
        conv => lhs; unfold evalOwnPlaceArrayElems
      rw [hunf]
      iframe Hw_own Hws_own Hpool2

private theorem evalShrPlaceFieldList_unshare_keyed
    (κ : InstCtx T GF pc sem) (hShareWf : SemCtxShareWf sem)
    (p : MrPlace) (γt : LLBCThreadId) (E : CoPset) :
    ∀ (ts : List TyApp) (fs : List (Offset × Ty)) (vs_sh : List LLBCVal) (aliasFuel : Nat) (F : CoPset),
      unshareMaskFieldList κ hShareWf ts vs_sh aliasFuel ⊆ E →
      (∀ t ∈ ts, ∀ (f : Offset × Ty) (w_sh : LLBCVal), w_sh ∈ vs_sh → ∀ F' E',
        unshareMaskApp κ hShareWf t w_sh aliasFuel ⊆ E' →
        evalShrPlace κ (evalTyAppPreds κ) t γt 1 (placeOffset p f.1) w_sh aliasFuel ∗
          NaPool γt F' ⊢@{IProp GF}
          |={E'}[∅]▷=>^[unshareStepsApp κ t w_sh aliasFuel] |={E'}=>
            ∃ w, ⌜ShareRel w w_sh⌝ ∗
              evalOwnPlace κ (evalTyAppPreds κ) t γt (placeOffset p f.1) w aliasFuel ∗
                NaPool γt F') →
      evalShrPlaceFieldList κ (evalTyAppPreds κ) ts 1 p fs γt vs_sh aliasFuel ∗ NaPool γt F ⊢@{IProp GF}
        |={E}[∅]▷=>^[unshareStepsFieldList κ ts vs_sh aliasFuel] |={E}=>
          ∃ vs : List LLBCVal, ⌜List.Forall₂ ShareRel vs vs_sh⌝ ∗
            evalOwnPlaceFieldList κ (evalTyAppPreds κ) ts p fs γt vs aliasFuel ∗ NaPool γt F
  | [], [], [], _, _, _, _ => by
    unfold evalShrPlaceFieldList evalOwnPlaceFieldList unshareStepsFieldList
    dsimp only [step_fupdN]
    iintro ⟨_, Hpool⟩
    imodintro
    iexists []
    isplitr; · ipureintro; exact .nil
    isplitr; · itrivial
    iexact Hpool
  | t :: ts, f :: fs, w_sh :: ws_sh, aliasFuel, F, hmask, hrec => by
    unfold unshareMaskFieldList at hmask
    have hmask1 := copset_union_sub_left hmask
    have hmask2 := copset_union_sub_right hmask
    have hw := hrec t (by simp) f w_sh (by simp) F E hmask1
    have hws := evalShrPlaceFieldList_unshare_keyed κ hShareWf p γt E ts fs ws_sh aliasFuel F
      hmask2 (fun t' ht' f' w' hw' =>
        hrec t' (List.mem_cons_of_mem _ ht') f' w' (List.mem_cons_of_mem _ hw'))
    unfold evalShrPlaceFieldList unshareStepsFieldList
    refine BIBase.Entails.trans (Q := iprop(
      evalShrPlaceFieldList κ (evalTyAppPreds κ) ts 1 p fs γt ws_sh aliasFuel ∗
      (evalShrPlace κ (evalTyAppPreds κ) t γt 1 (placeOffset p f.1) w_sh aliasFuel ∗ NaPool γt F))) ?_
      (step_fupdN_fupd_seq_frame hw ?_)
    · iintro ⟨⟨Hw, Hws⟩, Hpool⟩; iframe Hws Hw Hpool
    · iintro ⟨Hws, ⟨%w, %hrel, Hw_own, Hpool1⟩⟩
      iapply (step_fupdN_fupd_apply_wand hws)
      isplitl [Hws Hpool1]; · iframe Hws Hpool1
      iintro ⟨%ws, %hfa, Hws_own, Hpool2⟩
      iexists (w :: ws)
      isplitr; · ipureintro; exact .cons hrel hfa
      have hunf : evalOwnPlaceFieldList κ (evalTyAppPreds κ) (t :: ts) p (f :: fs) γt (w :: ws) aliasFuel =
          iprop(evalOwnPlace κ (evalTyAppPreds κ) t γt (placeOffset p f.1) w aliasFuel ∗
            evalOwnPlaceFieldList κ (evalTyAppPreds κ) ts p fs γt ws aliasFuel) := by
        conv => lhs; unfold evalOwnPlaceFieldList
      rw [hunf]
      iframe Hw_own Hws_own Hpool2
  | [], _ :: _, _, _, _, _, _ | _ :: _, [], _, _, _, _, _
  | [], [], _ :: _, _, _, _, _ | _ :: _, _ :: _, [], _, _, _, _ => by
    unfold evalShrPlaceFieldList; iintro ⟨%hf, _⟩; cases hf

mutual
  /-- Shared polymorphic application body for `evalShrPlace_unshare_keyed`. -/
  private theorem evalShrPlacePoly_unshare_keyed
      (κ : InstCtx T GF pc sem)
      (hShareWf : SemCtxShareWf sem)
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp))
      (hShareable : ShareableApp κ (TyApp.polyWith nst id tyApps cArgs trArgs))
      (γt : LLBCThreadId) (p : MrPlace) (v_sh : LLBCVal) (E F : CoPset)
      (aliasFuel : Nat)
      (hmask : unshareMaskPolyApp κ hShareWf nst id tyApps cArgs trArgs v_sh aliasFuel ⊆ E) :
      evalShrPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt 1 p v_sh aliasFuel ∗
        NaPool γt F ⊢@{IProp GF}
        |={E}[∅]▷=>^[unshareStepsPolyApp κ nst id tyApps cArgs trArgs v_sh aliasFuel] |={E}=>
          ∃ v, ⌜ShareRel v v_sh⌝ ∗
            evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt p v aliasFuel ∗
              NaPool γt F := by
    cases hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ =>
      unfold evalShrPlacePoly unshareStepsPolyApp
      rw [hres]; dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
    | ok rty =>
      cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ =>
        unfold evalShrPlacePoly unshareStepsPolyApp
        rw [hres, hrl]; dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
      | ok rTys =>
        cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ =>
          unfold evalShrPlacePoly unshareStepsPolyApp
          rw [hres, hrl, htrs]; dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
        | ok rTrs =>
          cases hgp : getPolyTy? pc.bundle id with
          | error _ =>
            unfold evalShrPlacePoly unshareStepsPolyApp
            rw [hres, hrl, htrs, hgp]; dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
          | ok pty =>
            unfold unshareMaskPolyApp at hmask
            rw [hres, hrl, htrs, hgp] at hmask
            dsimp only at hmask
            unfold evalShrPlacePoly unshareStepsPolyApp
            rw [hres, hrl, htrs, hgp]
            dsimp only
            cases pty with
            | Int it _ =>
              dsimp only [step_fupdN]
              iintro ⟨⟨%n, ⟨%hv, %hcan⟩, Hpts⟩, Hpool⟩
              subst hv; imodintro; iexists (.int n)
              isplitr; · ipureintro; exact .int n
              unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
              isplitr [Hpool]; · iexists n; isplitr; · { ipureintro; exact ⟨rfl, hcan⟩ }; iexact Hpts
              · iexact Hpool
            | Bool =>
              dsimp only [step_fupdN]
              iintro ⟨⟨%b, %hv, Hpts⟩, Hpool⟩
              subst hv; imodintro; iexists (.bool b)
              isplitr; · ipureintro; exact .bool b
              unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
              isplitr [Hpool]; · iexists b; isplitr; · { ipureintro; rfl }; iexact Hpts
              · iexact Hpool
            | Char =>
              dsimp only [step_fupdN]
              iintro ⟨⟨%c, ⟨%hv, %hch⟩, Hpts⟩, Hpool⟩
              subst hv; imodintro; iexists (.char c)
              isplitr; · ipureintro; exact .char c
              unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
              isplitr [Hpool]; · iexists c; isplitr; · { ipureintro; exact ⟨rfl, hch⟩ }; iexact Hpts
              · iexact Hpool
            | RawByte =>
              dsimp only [step_fupdN]
              iintro ⟨⟨%b, %hv, Hpts⟩, Hpool⟩
              subst hv; imodintro; iexists (.rawByte b)
              isplitr; · ipureintro; exact .rawByte b
              unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
              isplitr [Hpool]; · iexists b; isplitr; · { ipureintro; rfl }; iexact Hpts
              · iexact Hpool
            | FnDef _ =>
              dsimp only [step_fupdN]
              iintro ⟨⟨%hv, Hpts⟩, Hpool⟩
              subst hv; imodintro; iexists .fnDef
              isplitr; · ipureintro; exact .fnDef
              unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
              isplitr [Hpool]; · isplitr; · { ipureintro; rfl }; iexact Hpts
              · iexact Hpool
            | FnPtr _ _ _ _ =>
              dsimp only [step_fupdN]
              iintro ⟨⟨%ptr, %hv, Hpts⟩, Hpool⟩
              subst hv; imodintro; iexists (.fnPtr ptr)
              isplitr; · ipureintro; exact .fnPtr ptr
              unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
              isplitr [Hpool]; · iexists ptr; isplitr; · { ipureintro; rfl }; iexact Hpts
              · iexact Hpool
            | RawPtr _ _ | DynMetadata _ | VTablePtr _ =>
              dsimp only [step_fupdN]
              iintro ⟨⟨%ptr, %hv, Hpts⟩, Hpool⟩
              subst hv; imodintro; iexists (.rawPtr ptr)
              isplitr; · ipureintro; exact .rawPtr ptr
              unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
              isplitr [Hpool]; · iexists ptr; isplitr; · { ipureintro; rfl }; iexact Hpts
              · iexact Hpool
            | Never | Str | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
              dsimp only [step_fupdN]
              iintro ⟨%hf, _⟩; cases hf
            | PtrMetadata pt =>
              dsimp only [step_fupdN]
              iintro ⟨⟨%mv, Hpts, #Hc⟩, Hpool⟩
              ihave %hrel := concretizesApp_ptrMetadata_shareRel κ hres hrl htrs hgp v_sh mv $$ Hc
              imodintro; iexists v_sh
              isplitr; · ipureintro; exact hrel
              unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
              clean_outer_loan_rel hrel
              isplitr [Hpool]; · iexists mv; iframe Hpts Hc
              · iexact Hpool
            | Ref rk inner =>
              cases rk with
              | Immutable =>
                dsimp only [step_fupdN]
                iintro ⟨⟨%ℓ, %p', %hv, Hpts, Htok⟩, Hpool⟩
                subst hv
                have hrel : ShareRel (.borrowShr ℓ) (.borrowShr ℓ) := .borrowShr ℓ
                imodintro; iexists (.borrowShr ℓ)
                isplitr; · ipureintro; exact hrel
                unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
                isplitr [Hpool]; · iexists ℓ, p'; isplitr; · { ipureintro; rfl }; iframe Hpts Htok
                · iexact Hpool
              | Mutable =>
                cases hv : v_sh with
                | borrowMut ℓ v_in =>
                  rw [hv] at hmask
                  dsimp only at hmask ⊢
                  have _hlt : sizeOf v_in < sizeOf v_sh := by
                    rw [hv]; simp only [LLBCVal.borrowMut.sizeOf_spec]; omega
                  have hstep := hShareable.step (.refMut hgp)
                  have hrec (p' : MrPlace) := evalShrPlace_unshare_keyed κ hShareWf
                    (.poly inner tyApps cArgs trArgs) hstep γt p' v_in E F 64 hmask
                  iintro ⟨⟨%p', Hpts, #Htok, Hin⟩, Hpool⟩
                  iapply (step_fupdN_fupd_apply_wand (hrec p'))
                  isplitl [Hin Hpool]; · iframe Hin Hpool
                  iintro ⟨%v_in', %hrel, Hin', Hpool'⟩
                  iexists (.borrowMut ℓ v_in')
                  isplitr; · ipureintro; exact .borrowMut hrel
                  unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
                  isplitr [Hpool']; · iexists p'; iframe Hpts Htok Hin'
                  · iexact Hpool'
                | borrowRes ℓ =>
                  dsimp only [step_fupdN]
                  iintro ⟨⟨%p', Hpts, Htok⟩, Hpool⟩
                  imodintro; iexists (.borrowRes ℓ)
                  isplitr; · ipureintro; exact .borrowRes ℓ
                  unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
                  isplitr [Hpool]; · iexists p'; iframe Hpts Htok
                  · iexact Hpool
                | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
            | Box inner alloc? =>
              cases hv : v_sh with
              | box p' inner_v_sh =>
                rw [hv] at hmask
                dsimp only at hmask ⊢
                have _hlt : sizeOf inner_v_sh < sizeOf v_sh := by
                  rw [hv]; simp only [LLBCVal.box.sizeOf_spec]; omega
                have hstep := hShareable.step (.box hgp)
                have hrec := evalShrPlace_unshare_keyed κ hShareWf (.poly inner tyApps cArgs trArgs)
                  hstep γt p' inner_v_sh E F 64 hmask
                iintro ⟨⟨%id, %sz, %al, %hp, Hpts, #Hinfo, Hal, Hin_sh⟩, Hpool⟩
                iapply (step_fupdN_fupd_apply_wand hrec)
                isplitl [Hin_sh Hpool]; · iframe Hin_sh Hpool
                iintro ⟨%inner_v, %hrel, Hin, Hpool'⟩
                iexists (.box p' inner_v)
                isplitr; · ipureintro; exact .box hrel
                unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
                isplitr [Hpool']
                · iexists id, sz, al
                  isplitr; · ipureintro; exact hp
                  isplitl [Hpts]; · iexact Hpts
                  isplitl [Hal]
                  · unfold stackSlotTok; iframe Hinfo Hal
                  · iexact Hin
                · iexact Hpool'
              | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
            | Array elem _ =>
              cases hr : rty.ty with
              | Array mElem mCount =>
                cases hv : v_sh with
                | array vs_sh =>
                  rw [hr, hv] at hmask
                  dsimp only at hmask ⊢
                  cases hm : mElem.layout? T with
                  | none => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                  | some lay =>
                    cases lay with
                    | Sized elemSz _ =>
                      rw [hm] at hmask
                      dsimp only at hmask ⊢
                      by_cases hlen : (vs_sh.length == mCount.toNat)
                      · simp only [hlen, ↓reduceIte] at hmask ⊢
                        have hstep := hShareable.step (.array hgp)
                        have har := evalShrPlaceArrayElems_unshare_keyed κ hShareWf
                          (TyApp.polyWith nst elem tyApps cArgs trArgs) p elemSz γt E 0 vs_sh
                          aliasFuel F hmask
                          (fun w_sh hw i F' E' hwmask => by
                            have _hlt : sizeOf w_sh < sizeOf v_sh := by
                              rw [hv]; exact LLBCVal.mem_array_sizeOf_lt hw
                            exact evalShrPlace_unshare_keyed κ hShareWf
                              (TyApp.polyWith nst elem tyApps cArgs trArgs) hstep γt
                              (placeOffset p ⟨i * elemSz.raw⟩) w_sh E' F' aliasFuel hwmask)
                        iintro ⟨⟨%id, %off, #Hm, Helems⟩, Hpool⟩
                        iapply (step_fupdN_fupd_apply_wand har)
                        isplitl [Helems Hpool]; · iframe Helems Hpool
                        iintro ⟨%vs, %hfa, Helems', Hpool'⟩
                        iexists (.array vs)
                        isplitr; · ipureintro; exact .array hfa
                        unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
                        have hlen_eq : (vs.length == mCount.toNat) = true := by
                          have h1 := beq_iff_eq.mp hlen
                          exact beq_iff_eq.mpr (hfa.length_eq.trans h1)
                        simp only [hr, hm, hlen_eq, ↓reduceIte]
                        isplitr [Hpool']
                        · iexists id, off; iframe Hm Helems'
                        · iexact Hpool'
                      · simp only [hlen, Bool.false_eq_true, ↓reduceIte, step_fupdN]
                        iintro ⟨%hf, _⟩; cases hf
                    | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
              | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
            | Pattern base patOpt =>
              cases aliasFuel with
              | zero => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
              | succ aliasFuel' =>
                dsimp only [step_fupdN]
                iintro ⟨⟨%mv, Hpts, #Hc⟩, Hpool⟩
                have hnode := hShareable.here
                rw [ShareableNode.polyWith] at hnode
                have hnode' := hnode rty hres
                rw [hgp] at hnode'
                rcases hnode' with ⟨bpty, hgp_base, hprim⟩
                have hcon_unf :
                    concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv (aliasFuel' + 1) =
                    iprop(concretizesApp κ (TyApp.polyWith nst base tyApps cArgs trArgs) v_sh mv aliasFuel' ∗
                      val_valid T pc.env mv rty.ty) := by
                  rw [concretizesApp_polyWith]; unfold concretizesPolyApp; rw [hres, hrl, htrs, hgp]
                have hbase_ent :
                    concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v_sh mv (aliasFuel' + 1) ⊢@{IProp GF}
                    concretizesApp κ (TyApp.polyWith nst base tyApps cArgs trArgs) v_sh mv aliasFuel' ∗
                      val_valid T pc.env mv rty.ty := by
                  rw [hcon_unf]
                ihave ⟨Hc_base, _⟩ := hbase_ent $$ Hc
                ihave ⟨%hrel, HnoAddr⟩ :=
                  concretizesApp_to_evalOwnNoAddr_of_primBase κ (evalTyAppPreds κ) hprim hgp_base
                    γt v_sh mv aliasFuel' $$ Hc_base
                imodintro
                iexists v_sh
                isplitr; · ipureintro; exact hrel
                unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
                clean_outer_loan_rel hrel
                isplitr [Hpool]
                · iexists mv; iframe Hpts Hc HnoAddr
                · iexact Hpool
            | TypeVar depth vid =>
              by_cases hd : depth == 0
              · simp only [hd, ↓reduceIte] at hmask ⊢
                cases harg : tyApps[vid]? with
                | none => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                | some a =>
                  dsimp only at hmask ⊢
                  rw [harg] at hmask
                  have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                    have hm := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                    rw [TyApp.polyWith_sizeOf]; omega
                  have hgp0 : getPolyTy? pc.bundle id = .ok (.TypeVar 0 vid) := by
                    simpa [beq_iff_eq.mp hd] using hgp
                  have hstep := hShareable.step (.typeVar hgp0 harg)
                  have hrec := evalShrPlace_unshare_keyed κ hShareWf a hstep γt p v_sh E F aliasFuel hmask
                  iintro ⟨Hsh, Hpool⟩
                  iapply (step_fupdN_fupd_apply_wand hrec)
                  isplitl [Hsh Hpool]; · iframe Hsh Hpool
                  iintro ⟨%v, %hrel, Hown, Hpool'⟩
                  iexists v
                  isplitr; · ipureintro; exact hrel
                  unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
                  clean_outer_loan_rel hrel
                  simp only [hd, ↓reduceIte]
                  split
                  · rename_i a' heq; rw [harg] at heq; injection heq with h_eq; subst h_eq
                    iframe Hown Hpool'
                  · rename_i heq; rw [harg] at heq; cases heq
              · simp only [hd, Bool.false_eq_true, ↓reduceIte, step_fupdN]
                iintro ⟨%hf, _⟩; cases hf
            | TraitType trId assocId extraTys extraConsts extraTrs =>
              cases haf : aliasFuel with
              | zero => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
              | succ af' =>
                rw [haf] at hmask
                dsimp only at hmask ⊢
                cases hrt : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                        trId assocId extraTys extraConsts extraTrs nst with
                | some a =>
                  rw [hrt] at hmask
                  dsimp only at hmask ⊢
                  have _ha : af' < aliasFuel := by rw [haf]; exact Nat.lt_succ_self af'
                  have hstep := hShareable.step (.traitType hgp hrl htrs hrt)
                  have hrec := evalShrPlace_unshare_keyed κ hShareWf a hstep γt p v_sh E F af' hmask
                  iintro ⟨⟨%ha_res, Hin⟩, Hpool⟩
                  iapply (step_fupdN_fupd_apply_wand hrec)
                  isplitl [Hin Hpool]; · iframe Hin Hpool
                  iintro ⟨%v, %hrel, Hown, Hpool'⟩
                  iexists v
                  isplitr; · ipureintro; exact hrel
                  unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
                  clean_outer_loan_rel hrel
                  rw [hrt]; dsimp only
                  isplitr [Hpool']
                  · isplitr; · { ipureintro; exact ha_res }
                    iexact Hown
                  · iexact Hpool'
                | none =>
                  dsimp only
                  by_cases hps : isPureScalarTy rty.ty
                  · simp only [hps, ↓reduceIte, step_fupdN]
                    iintro ⟨⟨%mv, Hpts, #Hc⟩, Hpool⟩
                    ihave %hrel := concretizesResolvedTy_pureScalar_shareRel pc rty.ty v_sh mv hps $$ Hc
                    imodintro; iexists v_sh
                    isplitr; · ipureintro; exact hrel
                    unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
                    clean_outer_loan_rel hrel
                    rw [hrt]; simp only [hps, ↓reduceIte]
                    isplitr [Hpool]
                    · iexists mv; iframe Hpts Hc
                    · iexact Hpool
                  · simp only [hps, Bool.false_eq_true, ↓reduceIte, step_fupdN]
                    iintro ⟨%hf, _⟩; cases hf
            | Adt declId tArgs cArgs' trArgs' =>
              dsimp only at hmask ⊢
              cases hadt : findAdt? pc.bundle declId with
              | error _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
              | ok adt =>
                cases hct : resolveConstsAndTraitsLocal T pc.bundle
                    { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
                | error _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                | ok cr =>
                  rcases cr with ⟨mConsts', rTraits'⟩
                  rw [hadt, hct] at hmask
                  dsimp only at hmask ⊢
                  let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
                  let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
                  by_cases hal : ∃ inner, adt.kind = .Alias inner
                  · rcases hal with ⟨inner, hkind⟩
                    rw [hkind] at hmask
                    cases haf : aliasFuel with
                    | zero => rw [hkind]; dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                    | succ af' =>
                      rw [haf] at hmask
                      dsimp only at hmask ⊢
                      by_cases hmid : TyApp.resolve? T pc κ
                          (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty
                      · have _ha : af' < aliasFuel := by rw [haf]; exact Nat.lt_succ_self af'
                        have hstep := hShareable.step (.adtAlias hgp hrl htrs hadt hct hkind)
                        have hmask_al : unshareMaskApp κ hShareWf
                            (TyApp.polyWith nst inner subApps mConsts' subTrArgs) v_sh af' ⊆ E := by
                          simpa only [subApps, subTrArgs] using hmask
                        have hrec := evalShrPlace_unshare_keyed κ hShareWf
                          (TyApp.polyWith nst inner subApps mConsts' subTrArgs) hstep γt p v_sh E F af' hmask_al
                        rw [hkind]; dsimp only
                        rw [guardAliasResolve_true hmid]
                        iintro ⟨Hsh, Hpool⟩
                        iapply (step_fupdN_fupd_apply_wand hrec)
                        isplitl [Hsh Hpool]; · iframe Hsh Hpool
                        iintro ⟨%v, %hrel, Hown, Hpool'⟩
                        iexists v
                        isplitr; · ipureintro; exact hrel
                        unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
                        clean_outer_loan_rel hrel
                        rw [hadt, hct]; dsimp only; rw [hkind]; dsimp only
                        rw [guardAliasResolve_true hmid]
                        iframe Hown Hpool'
                      · rw [hkind]; dsimp only
                        simp only [subApps, subTrArgs, guardAliasResolve_false hmid]
                        iintro ⟨%hf, _⟩; cases hf
                  · split at hmask
                    · rename_i inner heq; exact absurd ⟨inner, heq⟩ hal
                    split
                    · rename_i inner heq; exact absurd ⟨inner, heq⟩ hal
                    cases hsem : sem.adtEnv declId with
                    | some entry =>
                      split at hmask
                      case h_2 => rename_i heq; rw [hsem] at heq; cases heq
                      rename_i entry' heq
                      rw [hsem] at heq; injection heq with h_eq; subst h_eq
                      dsimp only [step_fupdN]
                      cases hrsub : TyApp.resolveList? T pc κ subApps true 64 with
                      | error _ => rw [hrsub] at hmask; dsimp only; iintro ⟨%hf, _⟩; cases hf
                      | ok rSub =>
                        rw [hrsub] at hmask
                        dsimp only at hmask ⊢
                        let hentWf := hShareWf declId entry hsem
                        let args := (subApps.zip rSub).map fun (a, r) =>
                          (r, { evalTyAppPreds κ a with concretizes := concretizesApp κ a })
                        have hlen : subApps.length = rSub.length :=
                          (TyApp.resolveList?_length pc κ hrsub).symm
                        have hfst : args.map (·.1) = rSub :=
                          map_fst_zip_snd_of_length _ subApps rSub hlen
                        have hmap :
                          args.map (fun (r, P) => (r, if entry.isContractive then P else P.later)) =
                          (subApps.zip rSub).map (fun (a, r) => (r,
                            if entry.isContractive then
                              { evalTyAppPreds κ a with concretizes := concretizesApp κ a }
                            else
                              { (evalTyAppPreds κ a).later with concretizes := concretizesApp κ a })) := by
                          simp only [args, List.map_map]; congr 1
                        rw [← hmap]
                        have hstep := hentWf.mkPreds_unshare_keyed args mConsts' rty γt p v_sh E F
                          (by rw [hfst]; exact hmask)
                        iintro ⟨Hsh, Hpool⟩
                        imod hstep $$ [Hsh Hpool] with ⟨%v, ⟨%hrel, _⟩, Hown, Hpool'⟩
                        · iframe Hsh Hpool
                        imodintro; iexists v
                        isplitr; · ipureintro; exact hrel
                        have hown_eq :
                            evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt p v aliasFuel =
                              (entry.mkPreds
                                ((subApps.zip rSub).map fun (a, r) =>
                                  (r,
                                    if entry.isContractive then
                                      { evalTyAppPreds κ a with concretizes := concretizesApp κ a }
                                    else
                                      { (evalTyAppPreds κ a).later with concretizes := concretizesApp κ a }))
                                mConsts' rty).ownPlace γt p v := by
                          unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
                          clean_outer_loan_rel hrel
                          rw [hadt, hct]; dsimp only
                          split
                          · rename_i inner heq; exact absurd ⟨inner, heq⟩ hal
                          rw [hsem, hrsub]
                        rw [hown_eq, ← hmap]
                        iframe Hown Hpool'
                    | none =>
                      split at hmask
                      · rename_i entry' heq; rw [hsem] at heq; cases heq
                      dsimp only
                      by_cases hbox : adt.isBox
                      · simp only [hbox, ↓reduceIte] at hmask ⊢
                        cases ht0 : tArgs[0]? with
                        | none => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                        | some inner =>
                          rw [ht0] at hmask
                          cases hv : v_sh with
                          | box p' inner_v_sh =>
                            rw [hv] at hmask
                            dsimp only at hmask ⊢
                            have _hlt : sizeOf inner_v_sh < sizeOf v_sh := by
                              rw [hv]; simp only [LLBCVal.box.sizeOf_spec]; omega
                            have hstep := hShareable.step
                              (.adtBox hgp hrl htrs hadt hct hsem hbox ht0)
                            have hrec := evalShrPlace_unshare_keyed κ hShareWf
                              (.poly inner tyApps cArgs trArgs) hstep γt p' inner_v_sh E F 64 hmask
                            iintro ⟨⟨%aid, %sz, %al, %hp, Hpts, #Hinfo, Hal, Hin_sh⟩, Hpool⟩
                            iapply (step_fupdN_fupd_apply_wand hrec)
                            isplitl [Hin_sh Hpool]; · iframe Hin_sh Hpool
                            iintro ⟨%inner_v, %hrel, Hin, Hpool'⟩
                            iexists (.box p' inner_v)
                            isplitr; · ipureintro; exact .box hrel
                            have hown_eq :
                                evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs
                                    γt p (.box p' inner_v) aliasFuel =
                                  iprop(∃ (bid : AllocId) (sz : Size) (al : Align),
                                    ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
                                      p'.ptr.metadata = none ∧
                                      p'.aligned = true ∧
                                      0 < p'.ptr.thin_pointer.addr ∧
                                      al.isAligned p'.ptr.thin_pointer.addr = true ∧
                                      (match TyApp.resolve? T pc κ (.poly inner tyApps cArgs trArgs) false 64 with
                                       | .ok irty => irty.ty.layout? T = some (LayoutStrategy.Sized sz al)
                                       | .error _ => False)⌝ ∗
                                    live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
                                    stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al ∗
                                    evalOwnPlace κ (evalTyAppPreds κ) (.poly inner tyApps cArgs trArgs)
                                      γt p' inner_v 64) := by
                              unfold evalOwnPlacePoly
                              rw [hres, hrl, htrs, hgp]; dsimp only
                              rw [hadt, hct]; dsimp only
                              split
                              · rename_i inner' heq; exact absurd ⟨inner', heq⟩ hal
                              rw [hsem]; simp only [hbox, ↓reduceIte, ht0]; rfl
                            rw [hown_eq]
                            isplitr [Hpool']
                            · iexists aid, sz, al
                              isplitr; · ipureintro; exact hp
                              isplitl [Hpts]; · iexact Hpts
                              isplitl [Hal]
                              · unfold stackSlotTok; iframe Hinfo Hal
                              · iexact Hin
                            · iexact Hpool'
                          | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                      · simp only [hbox, Bool.false_eq_true, ↓reduceIte] at hmask ⊢
                        by_cases huc : (adt.isUnsafeCell || adt.isUnsafePinned)
                        · simp only [huc, ↓reduceIte] at hmask ⊢
                          cases v_sh with
                          | unsafeCellShr cid γ_sh =>
                            cases hlay : rty.ty.layout? T with
                            | none => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                            | some lay =>
                              cases lay with
                              | Sized sz al =>
                                rw [hlay] at hmask
                                dsimp only [step_fupdN] at hmask ⊢
                                iintro ⟨Huc, Hpool⟩
                                have hstep := unsafeCell_unshare_helper (GF := GF) (pc := pc)
                                  γt p rty.ty sz al cid γ_sh hlay E F hmask
                                imod hstep $$ [Huc Hpool] with ⟨%v, %hrel, Hown, Hpool'⟩
                                · iframe Huc Hpool
                                imodintro; iexists v
                                isplitr; · ipureintro; exact hrel
                                cases hv : v with
                                | unsafeCell cid' bs' =>
                                  have hown_eq :
                                      evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs
                                          γt p (.unsafeCell cid' bs') aliasFuel =
                                        iprop(⌜bs'.length = sz.bytesNat⌝ ∗
                                          live_place_pts_raw T pc.env p (.own 1) bs' rty.ty ∗
                                          pcellAuth cid' (some bs') ∗
                                          (∃ q_idle, pcellPark cid' 1 q_idle)) := by
                                    unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
                                    rw [hadt, hct]; dsimp only
                                    split
                                    · rename_i inner heq; exact absurd ⟨inner, heq⟩ hal
                                    rw [hsem]
                                    simp only [hbox, huc, Bool.false_eq_true, ↓reduceIte, hlay]
                                  rw [hown_eq]
                                  iframe Hown Hpool'
                                | _ => icases Hown with %hf; cases hf
                              | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                          | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                        · simp only [huc, Bool.false_eq_true, ↓reduceIte] at hmask ⊢
                          have hbox_f : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                          have huc_f : (adt.isUnsafeCell || adt.isUnsafePinned) = false :=
                            Bool.eq_false_iff.mpr huc
                          cases hkind : adt.kind with
                          | Alias inner => exfalso; exact hal ⟨inner, hkind⟩
                          | Struct fields =>
                            rw [hkind] at hmask
                            dsimp only at hmask ⊢
                            let fieldApps := fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
                            cases hr : rty.ty with
                            | Tuple sizedFields head tail =>
                              cases tail with
                              | some _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                              | none =>
                                cases hv : v_sh with
                                | tuple vs_sh =>
                                  rw [hr, hv] at hmask
                                  dsimp only at hmask ⊢
                                  by_cases hlen : (vs_sh.length == sizedFields.length &&
                                      vs_sh.length == fieldApps.length)
                                  · simp only [fieldApps, subApps, subTrArgs] at hlen
                                    simp only [hlen, ↓reduceIte] at hmask ⊢
                                    by_cases hal_f : tupleFieldsAligned T p sizedFields
                                    · simp only [hal_f, ↓reduceIte]
                                      have hfl := evalShrPlaceFieldList_unshare_keyed κ hShareWf
                                        p γt E fieldApps sizedFields vs_sh aliasFuel F hmask
                                        (fun ft hft f w_sh hw F' E' hwmask => by
                                          have _hlt : sizeOf w_sh < sizeOf v_sh := by
                                            rw [hv]; exact LLBCVal.mem_tuple_sizeOf_lt hw
                                          simp only [fieldApps, List.mem_map] at hft
                                          rcases hft with ⟨fid, hfid, rfl⟩
                                          have hstep := hShareable.step
                                            (.adtStruct hgp hrl htrs hadt hct hsem hbox_f huc_f hkind hfid)
                                          exact evalShrPlace_unshare_keyed κ hShareWf
                                            (.poly fid subApps mConsts' subTrArgs) hstep γt
                                            (placeOffset p f.1) w_sh E' F' aliasFuel hwmask)
                                      iintro ⟨⟨%aid, %off, #Hm, Hfs, Hgaps⟩, Hpool⟩
                                      iapply (step_fupdN_fupd_apply_wand hfl)
                                      isplitl [Hfs Hpool]; · iframe Hfs Hpool
                                      iintro ⟨%vs, %hfa, Hfs', Hpool'⟩
                                      iexists (.tuple vs)
                                      isplitr; · ipureintro; exact .tuple hfa
                                      unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
                                      rw [hadt, hct]; dsimp only; rw [hkind]; dsimp only; rw [hsem]
                                      simp only [hbox, huc, Bool.false_eq_true, ↓reduceIte, hr]
                                      have hlen_eq : (vs.length == sizedFields.length &&
                                          vs.length == fieldApps.length) = true := by
                                        simp only [Bool.and_eq_true, beq_iff_eq] at hlen ⊢
                                        exact ⟨hfa.length_eq.trans hlen.1, hfa.length_eq.trans hlen.2⟩
                                      simp only [fieldApps, subApps, subTrArgs] at hlen_eq
                                      simp only [hlen_eq, hal_f, ↓reduceIte]
                                      isplitr [Hpool']
                                      · iexists aid, off; iframe Hm Hfs' Hgaps
                                      · iexact Hpool'
                                    · simp only [hal_f, Bool.false_eq_true, ↓reduceIte]
                                      iintro ⟨%hf, _⟩; cases hf
                                  · simp only [fieldApps, subApps, subTrArgs] at hlen
                                    simp only [hlen, Bool.false_eq_true, ↓reduceIte, step_fupdN]
                                    iintro ⟨%hf, _⟩; cases hf
                                | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                            | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                          | Enum variants =>
                            rw [hkind] at hmask
                            dsimp only at hmask ⊢
                            cases hr : rty.ty with
                            | Enum vmap dt disc size align =>
                              cases hv : v_sh with
                              | variant d vs_sh =>
                                rw [hr, hv] at hmask
                                dsimp only at hmask ⊢
                                cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
                                | none => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                                | some vd =>
                                  rcases vd with ⟨vname, vd', vFields⟩
                                  rw [hvf] at hmask
                                  cases hvm : vmap.get d with
                                  | none => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                                  | some var =>
                                    rw [hvm] at hmask
                                    dsimp only at hmask ⊢
                                    let vFieldApps := vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
                                    cases hvty : var.ty with
                                    | Tuple vSized vHead tail =>
                                      cases tail with
                                      | some _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                                      | none =>
                                        rw [hvty] at hmask
                                        dsimp only at hmask ⊢
                                        by_cases hlen : (vs_sh.length == vSized.length &&
                                            vs_sh.length == vFieldApps.length)
                                        · simp only [vFieldApps, subApps, subTrArgs] at hlen hmask
                                          simp only [hlen, ↓reduceIte] at hmask ⊢
                                          by_cases hok : (intervalsDisjoint (tupleFieldIntervals T vSized)
                                              (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized)
                                          · simp only [hok, ↓reduceIte]
                                            have hmem_var := List.mem_of_find?_eq_some hvf
                                            have hfl := evalShrPlaceFieldList_unshare_keyed κ hShareWf
                                              p γt E vFieldApps vSized vs_sh aliasFuel F hmask
                                              (fun ft hft f w_sh hw F' E' hwmask => by
                                                have _hlt : sizeOf w_sh < sizeOf v_sh := by
                                                  rw [hv]; exact LLBCVal.mem_variant_sizeOf_lt hw
                                                simp only [vFieldApps, List.mem_map] at hft
                                                rcases hft with ⟨fid, hfid, rfl⟩
                                                have hstep := hShareable.step
                                                  (.adtEnum hgp hrl htrs hadt hct hsem hbox_f huc_f hkind hmem_var hfid)
                                                exact evalShrPlace_unshare_keyed κ hShareWf
                                                  (.poly fid subApps mConsts' subTrArgs) hstep γt
                                                  (placeOffset p f.1) w_sh E' F' aliasFuel hwmask)
                                            iintro ⟨⟨%aid, %off, #Hm, Hfs, Htags, Hgaps⟩, Hpool⟩
                                            iapply (step_fupdN_fupd_apply_wand hfl)
                                            isplitl [Hfs Hpool]; · iframe Hfs Hpool
                                            iintro ⟨%vs, %hfa, Hfs', Hpool'⟩
                                            iexists (.variant d vs)
                                            isplitr; · ipureintro; exact .variant hfa
                                            unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
                                            rw [hadt, hct]; dsimp only; rw [hkind]; dsimp only; rw [hsem]
                                            simp only [hbox, huc, Bool.false_eq_true, ↓reduceIte, hr]
                                            have hlen_eq : (vs.length == vSized.length &&
                                                vs.length == vFieldApps.length) = true := by
                                              simp only [Bool.and_eq_true, beq_iff_eq] at hlen ⊢
                                              exact ⟨hfa.length_eq.trans hlen.1, hfa.length_eq.trans hlen.2⟩
                                            simp only [vFieldApps, subApps, subTrArgs] at hlen_eq
                                            simp only [hvf, hvm, hvty, hlen_eq, hok, ↓reduceIte]
                                            isplitr [Hpool']
                                            · iexists aid, off; iframe Hm Hfs' Htags Hgaps
                                            · iexact Hpool'
                                          · simp only [hok, Bool.false_eq_true, ↓reduceIte]
                                            iintro ⟨%hf, _⟩; cases hf
                                        · simp only [vFieldApps, subApps, subTrArgs] at hlen
                                          simp only [hlen, Bool.false_eq_true, ↓reduceIte, step_fupdN]
                                          iintro ⟨%hf, _⟩; cases hf
                                    | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                              | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                            | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
                          | Union _ =>
                            dsimp only [step_fupdN]
                            iintro ⟨⟨%cs, %hv, Hpts⟩, Hpool⟩
                            subst hv
                            imodintro; iexists (.union cs)
                            isplitr; · ipureintro; exact .union cs
                            unfold evalOwnPlacePoly; rw [hres, hrl, htrs, hgp]; dsimp only
                            rw [hadt, hct]; dsimp only; rw [hkind]; dsimp only; rw [hsem]
                            simp only [hbox, huc, Bool.false_eq_true, ↓reduceIte]
                            isplitr [Hpool]
                            · iexists cs; isplitr; · { ipureintro; rfl }; iexact Hpts
                            · iexact Hpool
                          | Opaque =>
                            dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
  termination_by (sizeOf v_sh, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.left; change _ < _; assumption)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; assumption)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; assumption)

  /-- Keyed unsharing on `evalShrPlace` → `evalOwnPlace` at fixed `Φ := evalTyAppPreds κ`. -/
  theorem evalShrPlace_unshare_keyed
      (κ : InstCtx T GF pc sem)
      (hShareWf : SemCtxShareWf sem)
      (t : TyApp) (hShareable : ShareableApp κ t)
      (γt : LLBCThreadId) (p : MrPlace) (v_sh : LLBCVal) (E F : CoPset)
      (aliasFuel : Nat)
      (hmask : unshareMaskApp κ hShareWf t v_sh aliasFuel ⊆ E) :
      evalShrPlace κ (evalTyAppPreds κ) t γt 1 p v_sh aliasFuel ∗ NaPool γt F ⊢@{IProp GF}
        |={E}[∅]▷=>^[unshareStepsApp κ t v_sh aliasFuel] |={E}=>
          ∃ v, ⌜ShareRel v v_sh⌝ ∗
            evalOwnPlace κ (evalTyAppPreds κ) t γt p v aliasFuel ∗ NaPool γt F := by
    cases t with
    | base i =>
      unfold evalShrPlace evalOwnPlace unshareStepsApp
      unfold unshareMaskApp at hmask
      cases hget : κ.tyArgs[i]? with
      | none => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
      | some I =>
        simp only [hget, Option.map_some, Option.getD_some] at hmask
        exact I.unshare_keyed γt p v_sh E F hmask
    | assoc c a =>
      unfold evalShrPlace evalOwnPlace unshareStepsApp
      unfold unshareMaskApp at hmask
      cases hget : κ.traitArgs[c]?.bind (·.assocSem a) with
      | none => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
      | some I =>
        simp only [hget, Option.map_some, Option.getD_some] at hmask
        exact I.unshare_keyed γt p v_sh E F hmask
    | poly id tyApps cArgs trArgs =>
      unfold evalShrPlace evalOwnPlace unshareStepsApp
      unfold unshareMaskApp at hmask
      exact evalShrPlacePoly_unshare_keyed κ hShareWf true id tyApps cArgs trArgs hShareable
        γt p v_sh E F aliasFuel hmask
    | polyNoTrees id tyApps cArgs trArgs =>
      unfold evalShrPlace evalOwnPlace unshareStepsApp
      unfold unshareMaskApp at hmask
      exact evalShrPlacePoly_unshare_keyed κ hShareWf false id tyApps cArgs trArgs hShareable
        γt p v_sh E F aliasFuel hmask
  termination_by (sizeOf v_sh, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals
      subst_vars
      simp only [TyApp.polyWith, ↓reduceIte, Bool.false_eq_true]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega
end

/-- Keyed unsharing on `(evalTyAppPreds κ t).shrPlace` → `(evalTyAppPreds κ t).ownPlace`. -/
theorem evalTyAppPreds_unshare_keyed
    (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    (t : TyApp) (hShareable : ShareableApp κ t)
    (γt : LLBCThreadId) (p : MrPlace) (v_sh : LLBCVal) (E F : CoPset)
    (hmask : unshareMaskApp κ hShareWf t v_sh 64 ⊆ E) :
    (evalTyAppPreds κ t).shrPlace γt 1 p v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[unshareStepsApp κ t v_sh 64] |={E}=>
        ∃ v, ⌜ShareRel v v_sh⌝ ∗ (evalTyAppPreds κ t).ownPlace γt p v ∗ NaPool γt F := by
  rw [evalTyAppPreds_shrPlace]
  simp only [evalTyAppPreds_ownPlace]
  exact evalShrPlace_unshare_keyed κ hShareWf t hShareable γt p v_sh E F 64 hmask

/-- Top-level unsharing theorem for `shrValPlace` → `ownValPlace`. -/
theorem unshareValPlace
    (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    (pty : PolyTyId) (hShareable : ShareablePoly κ pty)
    (γt : LLBCThreadId) (p : MrPlace) (v_sh : LLBCVal) (E F : CoPset)
    (hmask : unshareMaskPoly κ hShareWf pty v_sh ⊆ E) :
    shrValPlace κ γt 1 p pty v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[unshareStepsPoly κ pty v_sh] |={E}=>
        ∃ v, ⌜ShareRel v v_sh⌝ ∗ ownValPlace κ γt p pty v ∗ NaPool γt F := by
  unfold shrValPlace ownValPlace unshareStepsPoly
  exact evalTyAppPreds_unshare_keyed κ hShareWf (TyApp.ofPoly κ pty) hShareable γt p v_sh E F hmask

end ShareUnshareKeyed

/-! ## Section 4: Full `SemTyInterp` Assembly (`evalTyAppSem`, `evalPolyTySem`) & Coherence -/

section SemTyInterpAssembly

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

private theorem except_bind_ok_valshare {ε α β : Type _} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error _ => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

private theorem resolve?_polyWith_parts (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {rty : ResolvedTy}
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty) :
    ∃ (rTys : List ResolvedTy) (rTrs : List ResolvedTraitRef) (pty : PolyTyDef),
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs ∧
      getPolyTy? pc.bundle id = .ok pty := by
  cases nst <;> unfold TyApp.resolve? at hres <;>
    obtain ⟨rTys, hrl, hrest⟩ := except_bind_ok_valshare hres <;>
    obtain ⟨rTrs, htrs, hpoly⟩ := except_bind_ok_valshare hrest <;>
    unfold MiniRust.Poly.resolvePoly? at hpoly <;>
    obtain ⟨pty, hgp, _⟩ := except_bind_ok_valshare hpoly <;>
    exact ⟨rTys, rTrs, pty, hrl, htrs, hgp⟩

private theorem resolve?_base_inv (κ : InstCtx T GF pc sem) {i : Nat} {rty : ResolvedTy}
    (hres : TyApp.resolve? T pc κ (.base i) false 64 = .ok rty) :
    ∃ I : SemTyInterp T GF pc, κ.tyArgs[i]? = some I ∧ I.resolvedTy = rty := by
  unfold TyApp.resolve? at hres
  cases hget : κ.tyArgs[i]? with
  | none => rw [hget] at hres; simp [throw, throwThe, MonadExceptOf.throw] at hres
  | some I =>
    rw [hget] at hres; dsimp only at hres
    split at hres
    · simp [throw, throwThe, MonadExceptOf.throw] at hres
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hres
      exact ⟨I, rfl, hres⟩

private theorem resolve?_assoc_inv (κ : InstCtx T GF pc sem) {c a : Nat} {rty : ResolvedTy}
    (hres : TyApp.resolve? T pc κ (.assoc c a) false 64 = .ok rty) :
    ∃ I : SemTyInterp T GF pc, κ.traitArgs[c]?.bind (·.assocSem a) = some I ∧ I.resolvedTy = rty := by
  unfold TyApp.resolve? at hres
  cases hget : κ.traitArgs[c]?.bind (·.assocSem a) with
  | none => rw [hget] at hres; simp [throw, throwThe, MonadExceptOf.throw] at hres
  | some I =>
    rw [hget] at hres; dsimp only at hres
    split at hres
    · simp [throw, throwThe, MonadExceptOf.throw] at hres
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hres
      exact ⟨I, rfl, hres⟩

/-- Uniform `.bot` unfolding for `(evalTyAppPreds κ t).ownPlace` across `.base`, `.assoc`,
    `.poly`, and `.polyNoTrees`. -/
theorem evalTyAppPreds_ownPlace_bot (κ : InstCtx T GF pc sem)
    {t : TyApp} {rty : ResolvedTy}
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty)
    (γt : LLBCThreadId) (p : MrPlace)
    (hsized : rty.pointee.layout.isSized = true) :
    (evalTyAppPreds κ t).ownPlace γt p .bot ⊣⊢@{IProp GF}
      live_place_pts_uninit T pc.env p (.own 1) rty.ty := by
  cases t with
  | base i =>
    obtain ⟨I, hget, hr⟩ := resolve?_base_inv κ hres
    rw [evalTyAppPreds_base_ownPlace κ hget, ← hr]
    exact I.ownPlace_bot γt p (by rw [hr]; exact hsized)
  | assoc c a =>
    obtain ⟨I, hget, hr⟩ := resolve?_assoc_inv κ hres
    rw [evalTyAppPreds_assoc_ownPlace κ hget, ← hr]
    exact I.ownPlace_bot γt p (by rw [hr]; exact hsized)
  | poly id tyApps cArgs trArgs =>
    obtain ⟨rTys, rTrs, pty, hrl, htrs, hgp⟩ := resolve?_polyWith_parts κ (nst := true) hres
    rw [evalTyAppPreds_poly_ownPlace_bot κ hres hrl htrs hgp γt p]
    exact BIBase.BiEntails.rfl
  | polyNoTrees id tyApps cArgs trArgs =>
    obtain ⟨rTys, rTrs, pty, hrl, htrs, hgp⟩ := resolve?_polyWith_parts κ (nst := false) hres
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_polyNoTrees]
    unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_false, hres, hrl, htrs, hgp]
    exact BIBase.BiEntails.rfl

/-- Uniform `.loanMut` unfolding for `(evalTyAppPreds κ t).ownPlace` across `.base`, `.assoc`,
    `.poly`, and `.polyNoTrees`. -/
theorem evalTyAppPreds_ownPlace_loanMut (κ : InstCtx T GF pc sem)
    {t : TyApp} {rty : ResolvedTy}
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty)
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) :
    (evalTyAppPreds κ t).ownPlace γt p (.loanMut ℓ) ⊣⊢@{IProp GF} (ℓ ↦addr p) := by
  cases t with
  | base i =>
    obtain ⟨I, hget, _⟩ := resolve?_base_inv κ hres
    rw [evalTyAppPreds_base_ownPlace κ hget]
    exact I.ownPlace_loanMut γt p ℓ
  | assoc c a =>
    obtain ⟨I, hget, _⟩ := resolve?_assoc_inv κ hres
    rw [evalTyAppPreds_assoc_ownPlace κ hget]
    exact I.ownPlace_loanMut γt p ℓ
  | poly id tyApps cArgs trArgs =>
    obtain ⟨rTys, rTrs, pty, hrl, htrs, hgp⟩ := resolve?_polyWith_parts κ (nst := true) hres
    rw [evalTyAppPreds_poly_ownPlace_loanMut κ hres hrl htrs hgp γt p ℓ]
    exact BIBase.BiEntails.rfl
  | polyNoTrees id tyApps cArgs trArgs =>
    obtain ⟨rTys, rTrs, pty, hrl, htrs, hgp⟩ := resolve?_polyWith_parts κ (nst := false) hres
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_polyNoTrees]
    unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_false, hres, hrl, htrs, hgp]
    exact BIBase.BiEntails.rfl

/-- Uniform `.loanShr` unfolding for `(evalTyAppPreds κ t).ownPlace` across `.base`, `.assoc`,
    `.poly`, and `.polyNoTrees`. -/
theorem evalTyAppPreds_ownPlace_loanShr (κ : InstCtx T GF pc sem)
    {t : TyApp} {rty : ResolvedTy}
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty)
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (snap : LLBCVal) :
    (evalTyAppPreds κ t).ownPlace γt p (.loanShr ℓ snap) ⊣⊢@{IProp GF} (ℓ ↦addr p) := by
  cases t with
  | base i =>
    obtain ⟨I, hget, _⟩ := resolve?_base_inv κ hres
    rw [evalTyAppPreds_base_ownPlace κ hget]
    exact I.ownPlace_loanShr γt p ℓ snap
  | assoc c a =>
    obtain ⟨I, hget, _⟩ := resolve?_assoc_inv κ hres
    rw [evalTyAppPreds_assoc_ownPlace κ hget]
    exact I.ownPlace_loanShr γt p ℓ snap
  | poly id tyApps cArgs trArgs =>
    obtain ⟨rTys, rTrs, pty, hrl, htrs, hgp⟩ := resolve?_polyWith_parts κ (nst := true) hres
    rw [evalTyAppPreds_poly_ownPlace_loanShr κ hres hrl htrs hgp γt p ℓ snap]
    exact BIBase.BiEntails.rfl
  | polyNoTrees id tyApps cArgs trArgs =>
    obtain ⟨rTys, rTrs, pty, hrl, htrs, hgp⟩ := resolve?_polyWith_parts κ (nst := false) hres
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_polyNoTrees]
    unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_false, hres, hrl, htrs, hgp]
    exact BIBase.BiEntails.rfl

/-- Assemble a full `SemTyInterp T GF pc` for any shareable type application `t : TyApp`
    resolving to `rty`. -/
noncomputable def evalTyAppSem
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem)
    {t : TyApp} {rty : ResolvedTy}
    (htr : TyApp.TraitRefsWf T pc.env.prog t)
    (hnc : TyAppNoCycleStubs t)
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty)
    (hShareable : ShareableApp κ t) :
    SemTyInterp T GF pc where
  resolvedTy := rty
  tyWf := TyApp.resolve?_wf pc κ htr hres
  isCycleStub_false := TyApp.resolve?_isCycleStub_false κ hnc hres
  concretizes := (evalTyAppPreds κ t).concretizes
  ownNoAddr := (evalTyAppPreds κ t).ownNoAddr
  ownPlace := (evalTyAppPreds κ t).ownPlace
  shrPlace := (evalTyAppPreds κ t).shrPlace
  unshareMask := fun v => unshareMaskApp κ hShareWf t v 64
  unshareMask_sub := fun v_sh => unshareMaskApp_sub κ hShareWf t v_sh 64
  shareSteps := fun v => shareStepsApp κ t v 64
  unshareSteps := fun v_sh => unshareStepsApp κ t v_sh 64
  concretizes_persistent := fun v mv => by
    rw [evalTyAppPreds_concretizes]
    exact instPersistentConcretizesApp κ t v mv 64
  concretizes_valid := fun v mv => by
    rw [evalTyAppPreds_concretizes]
    exact concretizesApp_valid hFuel κ t hres
  ownPlace_bot := fun γt p hsized => evalTyAppPreds_ownPlace_bot κ hres γt p hsized
  ownPlace_loanMut := fun γt p ℓ => evalTyAppPreds_ownPlace_loanMut κ hres γt p ℓ
  ownPlace_loanShr := fun γt p ℓ snap => evalTyAppPreds_ownPlace_loanShr κ hres γt p ℓ snap
  ownPlace_iff_ownVal := fun γt p v hsized hno hbot huc hadt_v => by
    simpa [evalTyAppPreds_concretizes] using
      evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemOwnWf κ htr hnc hres hsized γt p v
        hno hbot huc hadt_v
  shrPlace_fractional := fun γt p v =>
    evalTyAppPreds_shrPlace_fractional hSemPredsWf κ t γt p v
  share_keyed := fun γt p v E F hno hbot =>
    evalTyAppPreds_share_keyed κ hShareWf t hShareable γt p v E F hno hbot
  unshare_keyed := fun γt p v_sh E F hmask =>
    evalTyAppPreds_unshare_keyed κ hShareWf t hShareable γt p v_sh E F hmask

section EvalTyAppSemCoherence

variable
  (hFuel : BundleFuelStable T pc.bundle)
  (hSemPredsWf : SemCtxPredsWf sem)
  (hSemOwnWf : SemCtxOwnValWf sem)
  (hShareWf : SemCtxShareWf sem)
  (κ : InstCtx T GF pc sem)
  {t : TyApp} {rty : ResolvedTy}
  (htr : TyApp.TraitRefsWf T pc.env.prog t)
  (hnc : TyAppNoCycleStubs t)
  (hres : TyApp.resolve? T pc κ t false 64 = .ok rty)
  (hShareable : ShareableApp κ t)

@[simp] theorem evalTyAppSem_resolvedTy :
    (evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ htr hnc hres hShareable).resolvedTy =
      rty := rfl

@[simp] theorem evalTyAppSem_concretizes :
    (evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ htr hnc hres hShareable).concretizes =
      concretizesApp κ t :=
  evalTyAppPreds_concretizes κ t

@[simp] theorem evalTyAppSem_ownNoAddr :
    (evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ htr hnc hres hShareable).ownNoAddr =
      (evalTyAppPreds κ t).ownNoAddr := rfl

@[simp] theorem evalTyAppSem_ownPlace :
    (evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ htr hnc hres hShareable).ownPlace =
      (evalTyAppPreds κ t).ownPlace := rfl

@[simp] theorem evalTyAppSem_shrPlace :
    (evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ htr hnc hres hShareable).shrPlace =
      (evalTyAppPreds κ t).shrPlace := rfl

@[simp] theorem evalTyAppSem_unshareMask :
    (evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ htr hnc hres hShareable).unshareMask =
      fun v => unshareMaskApp κ hShareWf t v 64 := rfl

@[simp] theorem evalTyAppSem_shareSteps :
    (evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ htr hnc hres hShareable).shareSteps =
      fun v => shareStepsApp κ t v 64 := rfl

@[simp] theorem evalTyAppSem_unshareSteps :
    (evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ htr hnc hres hShareable).unshareSteps =
      fun v_sh => unshareStepsApp κ t v_sh 64 := rfl

@[simp] theorem evalTyAppSem_preds :
    (evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ htr hnc hres hShareable).preds =
      evalTyAppPreds κ t := rfl

end EvalTyAppSemCoherence

/-- Assemble a full `SemTyInterp T GF pc` for any shareable polymorphic type `pty : PolyTyId`
    resolving to `rty` under `κ`. -/
noncomputable def evalPolyTySem
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ : InstCtx T GF pc sem)
    {pty : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hShareable : ShareablePoly κ pty) :
    SemTyInterp T GF pc :=
  evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ
    (TyApp.traitRefsWf_ofPoly κ pty)
    (tyAppNoCycleStubs_ofPoly κ pty)
    ((TyApp.resolve?_ofPoly pc κ pty false 64).trans hres)
    hShareable

section EvalPolyTySemCoherence

variable
  (hFuel : BundleFuelStable T pc.bundle)
  (hSemPredsWf : SemCtxPredsWf sem)
  (hSemOwnWf : SemCtxOwnValWf sem)
  (hShareWf : SemCtxShareWf sem)
  (κ : InstCtx T GF pc sem)
  {pty : PolyTyId} {rty : ResolvedTy}
  (hres : κ.resolvePoly? pty false 64 = .ok rty)
  (hShareable : ShareablePoly κ pty)

@[simp] theorem evalPolyTySem_resolvedTy :
    (evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ hres hShareable).resolvedTy = rty := rfl

@[simp] theorem evalPolyTySem_concretizes :
    (evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ hres hShareable).concretizes =
      concretizesPoly κ pty := by
  unfold evalPolyTySem concretizesPoly
  exact evalTyAppSem_concretizes hFuel hSemPredsWf hSemOwnWf hShareWf κ _ _ _ hShareable

@[simp] theorem evalPolyTySem_ownNoAddr (γt : LLBCThreadId) (v : LLBCVal) :
    (evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ hres hShareable).ownNoAddr γt v =
      ownValNoAddr κ γt pty v := rfl

@[simp] theorem evalPolyTySem_ownPlace (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    (evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ hres hShareable).ownPlace γt p v =
      ownValPlace κ γt p pty v := rfl

@[simp] theorem evalPolyTySem_shrPlace (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    (evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ hres hShareable).shrPlace γt q p v =
      shrValPlace κ γt q p pty v := rfl

@[simp] theorem evalPolyTySem_unshareMask (v : LLBCVal) :
    (evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ hres hShareable).unshareMask v =
      unshareMaskPoly κ hShareWf pty v := rfl

@[simp] theorem evalPolyTySem_shareSteps (v : LLBCVal) :
    (evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ hres hShareable).shareSteps v =
      shareStepsPoly κ pty v := rfl

@[simp] theorem evalPolyTySem_unshareSteps (v_sh : LLBCVal) :
    (evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ hres hShareable).unshareSteps v_sh =
      unshareStepsPoly κ pty v_sh := rfl

@[simp] theorem evalPolyTySem_preds :
    (evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ hres hShareable).preds =
      evalTyAppPreds κ (TyApp.ofPoly κ pty) := rfl

end EvalPolyTySemCoherence

end SemTyInterpAssembly

end LLBC
