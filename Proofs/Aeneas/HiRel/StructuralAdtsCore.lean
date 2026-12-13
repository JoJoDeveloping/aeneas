/-
  Layer-2 Structural Product, Tuple, Pair, Struct, & Field-List Core Combinators
  (`Aeneas.HiRel.StructuralAdtsCore`).

  Implements Sections 0–3 of `M15` (`M15a`) over `SemCtx.empty` (`§3.2`, `§3.6`, `§7.2`):
  - Section 0: Shared structural & algebra helpers (`sa_*`).
  - Section 1: `HiTyRel.iso` isomorphism/lens transport and marker preservation (`HiCopy`,
      `HiPureDrop`, `HiSend`, `HiSync`, `HiAgree`).
  - Section 2: `FieldHiList` heterogeneous field-list algebra, sequential `dropItree`,
      resourceful `hi_share`/`hi_unshare`/`hi_load_val`/`hi_store_val`/`hi_check_deref`,
      and single-field focus helpers.
  - Section 3: `tupleHiTyRel`, `pairHiTyRel`, and `structHiTyRel` (bridging `PolyTyDef.Adt`
      `.Struct` via `TupleSemBridge` and `evalPolyTySem`), with marker instances and field
      focus accessors.
-/
import Proofs.Aeneas.HiRel.HiTyRelLaws
import Proofs.Aeneas.HiRel.DeinitRaw
import Proofs.Aeneas.HiRel.ValSubstByVal
import Proofs.LLBC.ValOwnHoles

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.HiRel

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC

/-! ## Section 0: Local Structural & Algebra Helpers -/

section StructuralAdtHelpers

theorem sa_copset_union_subset {A B C : CoPset} (h : A ∪ B ⊆ C) : A ⊆ C ∧ B ⊆ C :=
  ⟨fun x hx => h x ((LawfulSet.mem_union).mpr (Or.inl hx)),
   fun x hx => h x ((LawfulSet.mem_union).mpr (Or.inr hx))⟩

theorem sa_copset_subset_union {A B C : CoPset} (hA : A ⊆ C) (hB : B ⊆ C) : A ∪ B ⊆ C := by
  intro x hx; rcases (LawfulSet.mem_union).mp hx with hx | hx; exact hA x hx; exact hB x hx

theorem sa_false_entails {GF : BundledGFunctors} {P : IProp GF} :
    iprop(⌜False⌝) ⊢@{IProp GF} P := by
  iintro %hf; cases hf

theorem sa_fractional_false {GF : BundledGFunctors} :
    Fractional (PROP := IProp GF) (fun _ => iprop(⌜False⌝)) := by
  constructor; intro _ _; isplit
  · iintro %hf; cases hf
  · iintro ⟨%hf, _⟩; ipureintro; exact hf

theorem sa_split_timeless_false {GF : BundledGFunctors}
    (P : LLBCThreadId → Qp → IProp GF) (hP : ∀ γt q, P γt q ⊢@{IProp GF} ⌜False⌝) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, P γt q ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  refine ⟨iprop(⌜False⌝), fun _ => iprop(emp), inferInstance, inferInstance,
    fun _ => inferInstance, fun γt q => ?_⟩
  isplit
  · iintro H; isplitl [H]
    · iapply (hP γt q); iexact H
    · itrivial
  · iintro ⟨%hf, _⟩; cases hf

theorem sa_wf_checkAligned_mod {T : Type} [Target T] {prog : Program} {ty : Ty}
    {sz : Size} {al : Align} (hwf : ty.Wf T prog) (hlay : ty.layout? T = some (.Sized sz al)) :
    sz.bytes % al.bytes = 0 :=
  Ty.wf_layout_sized_aligned T prog ty sz al hwf hlay

theorem sa_validSize_of_tyWf {T : Type} [Target T] {prog : Program} {ty : Ty}
    {sz : Size} {al : Align} (hwf : ty.Wf T prog) (hlay : ty.layout? T = some (.Sized sz al)) :
    Target.validSize T sz = true := by
  have h1 : ty.checkWf T prog = .ok () := by
    rw [Ty.Wf] at hwf
    cases hx : ty.checkWf T prog with
    | ok u => cases u; rfl
    | error _ => simp [hx, Except.isOk, Except.toBool] at hwf
  have hex : ∀ {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β},
      (x >>= f) = .ok b → ∃ a, x = .ok a ∧ f a = .ok b := by
    intro ε α β x f b h; cases x <;> simp [bind, Except.bind] at h; exact ⟨_, rfl, h⟩
  have hxu : ∀ {ε β : Type} {x : Except ε Unit} {f : Unit → Except ε β} {b : β},
      (x >>= f) = .ok b → x = .ok () ∧ f () = .ok b := by
    intro ε β x f b h; obtain ⟨u, hx, hf⟩ := hex h; cases u; exact ⟨hx, hf⟩
  have hcl : (do
      let some layout := ty.layout? T | throwWf "Type: invalid layout"
      layout.checkWf T prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == ty.metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok () := by
    cases hty : ty <;> rw [hty] at h1 <;> unfold Ty.checkWf at h1
    · exact (hxu h1).2
    · exact h1
    · exact (hxu h1).2
    · have h2 := (hxu h1).2; dsimp only at h2
      split at h2
      · exact (hxu h2).2
      · exact h2
      · simp [throwWf, bind, Except.bind] at h2
    · obtain ⟨_, _, h2⟩ := hex h1
      have h5 := (hxu (hxu (hxu h2).2).2).2; dsimp only at h5
      split at h5
      · exact (hxu h5).2
      · exact h5
    · have h3 := (hxu (hxu h1).2).2; dsimp only at h3
      split at h3
      · exact (hxu h3).2
      · simp [throwWf, bind, Except.bind] at h3
    · have h2 := (hxu h1).2; dsimp only at h2
      split at h2
      · exact (hxu h2).2
      · simp [throwWf, bind, Except.bind] at h2
    · obtain ⟨_, _, h3⟩ := hex (hxu h1).2; exact (hxu h3).2
    · exact (hxu (hxu (hxu (hxu (hxu h1).2).2).2).2).2
    · exact (hxu h1).2
  rw [hlay] at hcl
  have hlwf := (hxu hcl).1
  unfold LayoutStrategy.checkWf ensureWfPure at hlwf
  cases hv : Target.validSize T sz <;> simp [hv] at hlwf; rfl

theorem sa_hasNoOuterAdt_tuple_cons (v : LLBCVal) (vs : List LLBCVal) :
    (LLBCVal.tuple (v :: vs)).hasNoOuterAdt =
      (v.hasNoOuterAdt && (LLBCVal.tuple vs).hasNoOuterAdt) := by
  conv => lhs; unfold LLBCVal.hasNoOuterAdt
  conv => rhs; arg 2; unfold LLBCVal.hasNoOuterAdt
  simp only [List.attach_cons, List.all_cons, List.all_map, Function.comp_def]

theorem sa_hasNoOuterAdt_tuple_nil :
    (LLBCVal.tuple []).hasNoOuterAdt = true := by
  unfold LLBCVal.hasNoOuterAdt; rfl

theorem sa_hasNoOuterAdt_array_cons (v : LLBCVal) (vs : List LLBCVal) :
    (LLBCVal.array (v :: vs)).hasNoOuterAdt =
      (v.hasNoOuterAdt && (LLBCVal.array vs).hasNoOuterAdt) := by
  conv => lhs; unfold LLBCVal.hasNoOuterAdt
  conv => rhs; arg 2; unfold LLBCVal.hasNoOuterAdt
  simp only [List.attach_cons, List.all_cons, List.all_map, Function.comp_def]

theorem sa_hasNoOuterAdt_array_nil :
    (LLBCVal.array []).hasNoOuterAdt = true := by
  unfold LLBCVal.hasNoOuterAdt; rfl

theorem sa_hasNoOuterAdt_variant_cons (d : Int) (v : LLBCVal) (vs : List LLBCVal) :
    (LLBCVal.variant d (v :: vs)).hasNoOuterAdt =
      (v.hasNoOuterAdt && (LLBCVal.variant d vs).hasNoOuterAdt) := by
  conv => lhs; unfold LLBCVal.hasNoOuterAdt
  conv => rhs; arg 2; unfold LLBCVal.hasNoOuterAdt
  simp only [List.attach_cons, List.all_cons, List.all_map, Function.comp_def]

theorem sa_hasNoOuterAdt_variant_nil (d : Int) :
    (LLBCVal.variant d []).hasNoOuterAdt = true := by
  unfold LLBCVal.hasNoOuterAdt; rfl

theorem sa_hasNoOuterUnsafeCell_tuple_cons (v : LLBCVal) (vs : List LLBCVal) :
    (LLBCVal.tuple (v :: vs)).hasNoOuterUnsafeCell =
      (v.hasNoOuterUnsafeCell && (LLBCVal.tuple vs).hasNoOuterUnsafeCell) := by
  conv => lhs; unfold LLBCVal.hasNoOuterUnsafeCell
  conv => rhs; arg 2; unfold LLBCVal.hasNoOuterUnsafeCell
  simp only [List.attach_cons, List.all_cons, List.all_map, Function.comp_def]

theorem sa_hasNoOuterUnsafeCell_array_cons (v : LLBCVal) (vs : List LLBCVal) :
    (LLBCVal.array (v :: vs)).hasNoOuterUnsafeCell =
      (v.hasNoOuterUnsafeCell && (LLBCVal.array vs).hasNoOuterUnsafeCell) := by
  conv => lhs; unfold LLBCVal.hasNoOuterUnsafeCell
  conv => rhs; arg 2; unfold LLBCVal.hasNoOuterUnsafeCell
  simp only [List.attach_cons, List.all_cons, List.all_map, Function.comp_def]

theorem sa_hasNoOuterUnsafeCell_variant_cons (d : Int) (v : LLBCVal) (vs : List LLBCVal) :
    (LLBCVal.variant d (v :: vs)).hasNoOuterUnsafeCell =
      (v.hasNoOuterUnsafeCell && (LLBCVal.variant d vs).hasNoOuterUnsafeCell) := by
  conv => lhs; unfold LLBCVal.hasNoOuterUnsafeCell
  conv => rhs; arg 2; unfold LLBCVal.hasNoOuterUnsafeCell
  simp only [List.attach_cons, List.all_cons, List.all_map, Function.comp_def]

theorem sa_hasNoOuterUnsafeCell_tuple_all {vs : List LLBCVal}
    (h : (LLBCVal.tuple vs).hasNoOuterUnsafeCell = true) :
    vs.all LLBCVal.hasNoOuterUnsafeCell = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [sa_hasNoOuterUnsafeCell_tuple_cons, Bool.and_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

theorem sa_hasNoOuterUnsafeCell_array_all {vs : List LLBCVal}
    (h : (LLBCVal.array vs).hasNoOuterUnsafeCell = true) :
    vs.all LLBCVal.hasNoOuterUnsafeCell = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [sa_hasNoOuterUnsafeCell_array_cons, Bool.and_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

theorem sa_hasNoOuterUnsafeCell_variant_all {d : Int} {vs : List LLBCVal}
    (h : (LLBCVal.variant d vs).hasNoOuterUnsafeCell = true) :
    vs.all LLBCVal.hasNoOuterUnsafeCell = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [sa_hasNoOuterUnsafeCell_variant_cons, Bool.and_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

theorem sa_hasNoOuterAdt_tuple_all {vs : List LLBCVal}
    (h : (LLBCVal.tuple vs).hasNoOuterAdt = true) :
    vs.all LLBCVal.hasNoOuterAdt = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [sa_hasNoOuterAdt_tuple_cons, Bool.and_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

theorem sa_hasNoOuterAdt_array_all {vs : List LLBCVal}
    (h : (LLBCVal.array vs).hasNoOuterAdt = true) :
    vs.all LLBCVal.hasNoOuterAdt = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [sa_hasNoOuterAdt_array_cons, Bool.and_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

theorem sa_hasNoOuterAdt_variant_all {d : Int} {vs : List LLBCVal}
    (h : (LLBCVal.variant d vs).hasNoOuterAdt = true) :
    vs.all LLBCVal.hasNoOuterAdt = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [sa_hasNoOuterAdt_variant_cons, Bool.and_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

private theorem sa_bigSepL_gapSlices_fractional {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (id : AllocId) (off : Offset) :
    ∀ (gs : List (Offset × Size)),
      Fractional (PROP := IProp GF) (fun q =>
        [∗list] g ∈ gs,
          iprop(∃ padBs : List LLBC.ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q) padBs))
  | [] => by
    constructor; intro _ _; isplit <;> iintro _
    · isplitl [] <;> (iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | g :: gs => by
    have ih := sa_bigSepL_gapSlices_fractional (T := T) (GF := GF) id off gs
    constructor; intro q₁ q₂; isplit
    · iintro H
      icases BigSepL.bigSepL_cons.mp $$ H with ⟨⟨%padBs, %hlen, Hsl⟩, Hrest⟩
      icases (live_slice_pts_split id ⟨off.bytesNat + g.1.bytesNat⟩ q₁ q₂ padBs).mp $$ Hsl with ⟨Hs1, Hs2⟩
      icases (ih.fractional q₁ q₂).mp $$ Hrest with ⟨Hr1, Hr2⟩
      isplitl [Hs1 Hr1]
      · iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hs1]; · iexists padBs; isplitr; · { ipureintro; exact hlen }; iexact Hs1
        · iexact Hr1
      · iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hs2]; · iexists padBs; isplitr; · { ipureintro; exact hlen }; iexact Hs2
        · iexact Hr2
    · iintro ⟨H1, H2⟩
      icases BigSepL.bigSepL_cons.mp $$ H1 with ⟨⟨%pad1, %hlen1, Hs1⟩, Hr1⟩
      icases BigSepL.bigSepL_cons.mp $$ H2 with ⟨⟨%pad2, %hlen2, Hs2⟩, Hr2⟩
      ihave %heq := live_slice_pts_agree id ⟨off.bytesNat + g.1.bytesNat⟩
        (.own q₁) (.own q₂) pad1 pad2 (hlen1.trans hlen2.symm) $$ Hs1 Hs2
      subst heq
      iapply BigSepL.bigSepL_cons.mpr
      isplitl [Hs1 Hs2]
      · iexists pad1; isplitr; · { ipureintro; exact hlen1 }
        iapply (live_slice_pts_split id ⟨off.bytesNat + g.1.bytesNat⟩ q₁ q₂ pad1).mpr
        iframe Hs1 Hs2
      · iapply (ih.fractional q₁ q₂).mpr; iframe Hr1 Hr2

private theorem sa_bigSepL_taggerSlices_fractional {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (id : AllocId) (off : Offset) :
    ∀ (es : List (Offset × (IntType × Int))),
      Fractional (PROP := IProp GF) (fun q =>
        [∗list] e ∈ es,
          iprop(∃ tagBs : List LLBC.ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own q) tagBs))
  | [] => by
    constructor; intro _ _; isplit <;> iintro _
    · isplitl [] <;> (iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: es => by
    have ih := sa_bigSepL_taggerSlices_fractional (T := T) (GF := GF) id off es
    constructor; intro q₁ q₂; isplit
    · iintro H
      icases BigSepL.bigSepL_cons.mp $$ H with ⟨⟨%tagBs, %hchk, Hsl⟩, Hrest⟩
      icases (live_slice_pts_split id ⟨off.bytesNat + e.1.bytesNat⟩ q₁ q₂ tagBs).mp $$ Hsl with ⟨Hs1, Hs2⟩
      icases (ih.fractional q₁ q₂).mp $$ Hrest with ⟨Hr1, Hr2⟩
      isplitl [Hs1 Hr1]
      · iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hs1]; · iexists tagBs; isplitr; · { ipureintro; exact hchk }; iexact Hs1
        · iexact Hr1
      · iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hs2]; · iexists tagBs; isplitr; · { ipureintro; exact hchk }; iexact Hs2
        · iexact Hr2
    · iintro ⟨H1, H2⟩
      icases BigSepL.bigSepL_cons.mp $$ H1 with ⟨⟨%tag1, %hchk1, Hs1⟩, Hr1⟩
      icases BigSepL.bigSepL_cons.mp $$ H2 with ⟨⟨%tag2, %hchk2, Hs2⟩, Hr2⟩
      ihave %heq := live_slice_pts_agree id ⟨off.bytesNat + e.1.bytesNat⟩
        (.own q₁) (.own q₂) tag1 tag2 (hchk1.1.trans hchk2.1.symm) $$ Hs1 Hs2
      subst heq
      iapply BigSepL.bigSepL_cons.mpr
      isplitl [Hs1 Hs2]
      · iexists tag1; isplitr; · { ipureintro; exact hchk1 }
        iapply (live_slice_pts_split id ⟨off.bytesNat + e.1.bytesNat⟩ q₁ q₂ tag1).mpr
        iframe Hs1 Hs2
      · iapply (ih.fractional q₁ q₂).mpr; iframe Hr1 Hr2

theorem sa_find?_eq_some_of_nodup {α : Type} (key : α → Int) :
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
    exact sa_find?_eq_some_of_nodup key xs ⟨j, Nat.lt_of_succ_lt_succ hj⟩ hnd.2

theorem sa_find?_idx_eq_of_nodup {α : Type} (key : α → Int) :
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
    have ih := sa_find?_idx_eq_of_nodup key xs ⟨j₁, Nat.lt_of_succ_lt_succ hj₁⟩
      ⟨j₂, Nat.lt_of_succ_lt_succ hj₂⟩ hnd.2 heq
    cases ih; rfl

theorem sa_ne_bot_of_hasNoBot {v : LLBCVal} (h : v.hasNoBot = true) : v ≠ .bot := by
  cases v with
  | bot => simp at h
  | _ => intro heq; cases heq

theorem sa_bigSepL_timeless {α : Type _} {GF : BundledGFunctors}
    (P : α → IProp GF) (ht : ∀ x, Timeless (PROP := IProp GF) (P x)) :
    ∀ xs : List α, Timeless (PROP := IProp GF) ([∗list] x ∈ xs, P x)
  | [] => by rw [BigSepL.bigSepL_nil.to_eq]; infer_instance
  | x :: xs => by
    haveI := ht x
    haveI := sa_bigSepL_timeless P ht xs
    rw [BigSepL.bigSepL_cons.to_eq]; infer_instance

theorem sa_meta_gaps_fractional {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (p : MrPlace) (ty : Ty) (gs : List (Offset × Size)) :
    Fractional (PROP := IProp GF) (fun q =>
      iprop(∃ id off, place_meta T p ty id off ∗
        [∗list] g ∈ gs,
          ∃ padBs : List LLBC.ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q) padBs)) := by
  constructor; intro q₁ q₂; isplit
  · iintro ⟨%id, %off, #Hm, Hgs⟩
    icases ((sa_bigSepL_gapSlices_fractional (T := T) (GF := GF) id off gs).fractional q₁ q₂).mp $$ Hgs with
      ⟨Hg1, Hg2⟩
    isplitl [Hg1] <;> iexists id, off <;> isplitr <;> first | iexact Hm | iexact Hg1 | iexact Hg2
  · iintro ⟨⟨%id1, %off1, #Hm1, Hg1⟩, ⟨%id2, %off2, #Hm2, Hg2⟩⟩
    ihave %heq := place_meta_agree T p ty id1 id2 off1 off2 $$ Hm1 Hm2
    obtain ⟨rfl, rfl⟩ := heq
    iexists id1, off1; isplitr; · iexact Hm1
    iapply ((sa_bigSepL_gapSlices_fractional (T := T) (GF := GF) id1 off1 gs).fractional q₁ q₂).mpr
    iframe Hg1 Hg2

theorem sa_meta_tag_gaps_fractional {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (p : MrPlace) (ty : Ty)
    (es : List (Offset × (IntType × Int))) (gs : List (Offset × Size)) :
    Fractional (PROP := IProp GF) (fun q =>
      iprop(∃ id off, place_meta T p ty id off ∗
        ([∗list] e ∈ es,
          ∃ tagBs : List LLBC.ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own q) tagBs) ∗
        ([∗list] g ∈ gs,
          ∃ padBs : List LLBC.ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q) padBs))) := by
  constructor; intro q₁ q₂; isplit
  · iintro ⟨%id, %off, #Hm, Htg, Hgs⟩
    icases ((sa_bigSepL_taggerSlices_fractional (T := T) (GF := GF) id off es).fractional q₁ q₂).mp $$ Htg with
      ⟨Ht1, Ht2⟩
    icases ((sa_bigSepL_gapSlices_fractional (T := T) (GF := GF) id off gs).fractional q₁ q₂).mp $$ Hgs with
      ⟨Hg1, Hg2⟩
    isplitl [Ht1 Hg1] <;> iexists id, off <;> isplitr <;>
      first | iexact Hm | iframe Ht1 Hg1 | iframe Ht2 Hg2
  · iintro ⟨⟨%id1, %off1, #Hm1, Ht1, Hg1⟩, ⟨%id2, %off2, #Hm2, Ht2, Hg2⟩⟩
    ihave %heq := place_meta_agree T p ty id1 id2 off1 off2 $$ Hm1 Hm2
    obtain ⟨rfl, rfl⟩ := heq
    iexists id1, off1; isplitr; · iexact Hm1
    isplitl [Ht1 Ht2]
    · iapply ((sa_bigSepL_taggerSlices_fractional (T := T) (GF := GF) id1 off1 es).fractional q₁ q₂).mpr
      iframe Ht1 Ht2
    · iapply ((sa_bigSepL_gapSlices_fractional (T := T) (GF := GF) id1 off1 gs).fractional q₁ q₂).mpr
      iframe Hg1 Hg2

end StructuralAdtHelpers

/-! ## Section 1: `HiTyRel.iso` Isomorphism Transport & Marker Preservation -/

section HiTyRelIsoSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Isomorphism/lens transport for `HiTyRel`: allows generated Lean `structure`/`inductive`
    types to wrap `tupleHiTyRel`/`enumHiTyRel` in 3 lines with zero re-proving of Iris
    separation-logic laws. -/
def HiTyRel.iso (H : HiTyRel T GF Eff pc) {β : Type}
    (toHi : H.HiTy → β) (ofHi : β → H.HiTy)
    (_left_inv : ∀ x, ofHi (toHi x) = x)
    (_right_inv : ∀ y, toHi (ofHi y) = y) : HiTyRel T GF Eff pc where
  HiTy := β
  ShrWit := H.ShrWit
  inh := ⟨toHi H.inh.default⟩
  semInterp := H.semInterp
  zeroShareSteps := H.zeroShareSteps
  ownRel γt b v := H.ownRel γt (ofHi b) v
  hiOwnVal γt b mv := H.hiOwnVal γt (ofHi b) mv
  shrRel γt q b w u := H.shrRel γt q (ofHi b) w u
  ownRel_wf γt b v := H.ownRel_wf γt (ofHi b) v
  shrRel_wf γt q b w u := H.shrRel_wf γt q (ofHi b) w u
  shrRel_fractional γt b w u := H.shrRel_fractional γt (ofHi b) w u
  hiUnshareMask b w u := H.hiUnshareMask (ofHi b) w u
  hiUnshareMask_sub b w u := H.hiUnshareMask_sub (ofHi b) w u
  hi_share γt p b v E F hsub := H.hi_share γt p (ofHi b) v E F hsub
  hi_unshare γt p b w u E F hsub := H.hi_unshare γt p (ofHi b) w u E F hsub
  hi_load_val γt p b v hsized := H.hi_load_val γt p (ofHi b) v hsized
  hiDerefTok := H.hiDerefTok
  hiDerefTok_timeless := H.hiDerefTok_timeless
  hiOwnVal_acc_deref γt b mv := H.hiOwnVal_acc_deref γt (ofHi b) mv
  hi_check_deref := H.hi_check_deref
  hi_store_val γt p' b mv E hsized hsub := H.hi_store_val γt p' (ofHi b) mv E hsized hsub
  dropItree b := H.dropItree (ofHi b)
  deinitPlace := H.deinitPlace

section IsoLemmas

variable (H : HiTyRel T GF Eff pc) {β : Type}
  (toHi : H.HiTy → β) (ofHi : β → H.HiTy)
  (h1 : ∀ x, ofHi (toHi x) = x) (h2 : ∀ y, toHi (ofHi y) = y)

@[simp] theorem HiTyRel.iso_semInterp :
    (H.iso toHi ofHi h1 h2).semInterp = H.semInterp := rfl

@[simp] theorem HiTyRel.iso_resolvedTy :
    (H.iso toHi ofHi h1 h2).semInterp.resolvedTy = H.semInterp.resolvedTy := rfl

@[simp] theorem HiTyRel.iso_ownRel (γt : LLBCThreadId) (b : β) (v : LLBCVal) :
    (H.iso toHi ofHi h1 h2).ownRel γt b v = H.ownRel γt (ofHi b) v := rfl

@[simp] theorem HiTyRel.iso_ownRel_toHi (γt : LLBCThreadId) (a : H.HiTy) (v : LLBCVal) :
    (H.iso toHi ofHi h1 h2).ownRel γt (toHi a) v = H.ownRel γt a v := by
  dsimp only [HiTyRel.iso]; rw [h1 a]

@[simp] theorem HiTyRel.iso_hiOwnVal (γt : LLBCThreadId) (b : β) (mv : MrValue) :
    (H.iso toHi ofHi h1 h2).hiOwnVal γt b mv = H.hiOwnVal γt (ofHi b) mv := rfl

@[simp] theorem HiTyRel.iso_hiOwnVal_toHi (γt : LLBCThreadId) (a : H.HiTy) (mv : MrValue) :
    (H.iso toHi ofHi h1 h2).hiOwnVal γt (toHi a) mv = H.hiOwnVal γt a mv := by
  dsimp only [HiTyRel.iso]; rw [h1 a]

@[simp] theorem HiTyRel.iso_shrRel (γt : LLBCThreadId) (q : Qp) (b : β)
    (w : H.ShrWit) (u : LLBCVal) :
    (H.iso toHi ofHi h1 h2).shrRel γt q b w u = H.shrRel γt q (ofHi b) w u := rfl

@[simp] theorem HiTyRel.iso_shrRel_toHi (γt : LLBCThreadId) (q : Qp) (a : H.HiTy)
    (w : H.ShrWit) (u : LLBCVal) :
    (H.iso toHi ofHi h1 h2).shrRel γt q (toHi a) w u = H.shrRel γt q a w u := by
  dsimp only [HiTyRel.iso]; rw [h1 a]

@[simp] theorem HiTyRel.iso_ownHiPlace (γt : LLBCThreadId) (p : MrPlace) (b : β) (v : LLBCVal) :
    (H.iso toHi ofHi h1 h2).ownHiPlace γt p b v = H.ownHiPlace γt p (ofHi b) v := rfl

@[simp] theorem HiTyRel.iso_ownHiPlace_toHi (γt : LLBCThreadId) (p : MrPlace)
    (a : H.HiTy) (v : LLBCVal) :
    (H.iso toHi ofHi h1 h2).ownHiPlace γt p (toHi a) v = H.ownHiPlace γt p a v := by
  simp only [HiTyRel.ownHiPlace, HiTyRel.iso_ownRel_toHi, HiTyRel.iso_semInterp]

@[simp] theorem HiTyRel.iso_shrHiPlace (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (b : β) (w : H.ShrWit) (u : LLBCVal) :
    (H.iso toHi ofHi h1 h2).shrHiPlace γt q p b w u = H.shrHiPlace γt q p (ofHi b) w u := rfl

@[simp] theorem HiTyRel.iso_shrHiPlace_toHi (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    (H.iso toHi ofHi h1 h2).shrHiPlace γt q p (toHi a) w u = H.shrHiPlace γt q p a w u := by
  simp only [HiTyRel.shrHiPlace, HiTyRel.iso_shrRel_toHi, HiTyRel.iso_semInterp]

@[simp] theorem HiTyRel.iso_dropItree (b : β) :
    (H.iso toHi ofHi h1 h2).dropItree b = H.dropItree (ofHi b) := rfl

instance instHiCopyIso [hc : HiCopy H] : HiCopy (H.iso toHi ofHi h1 h2) where
  ownRel_persistent γt b v := hc.ownRel_persistent γt (ofHi b) v
  ownRel_timeless γt b v := hc.ownRel_timeless γt (ofHi b) v
  hiOwnVal_persistent γt b mv := hc.hiOwnVal_persistent γt (ofHi b) mv
  hiOwnVal_timeless γt b mv := hc.hiOwnVal_timeless γt (ofHi b) mv
  ownRel_deepFreeze γt b v := hc.ownRel_deepFreeze γt (ofHi b) v

theorem iso_hiCopy_iff :
    HiCopy (H.iso toHi ofHi h1 h2) ↔ HiCopy H := by
  constructor
  · intro hc'
    refine ⟨fun γt a v => ?_, fun γt a v => ?_, fun γt a mv => ?_, fun γt a mv => ?_, fun γt a v => ?_⟩
    · rw [← HiTyRel.iso_ownRel_toHi H toHi ofHi h1 h2]; exact hc'.ownRel_persistent γt (toHi a) v
    · rw [← HiTyRel.iso_ownRel_toHi H toHi ofHi h1 h2]; exact hc'.ownRel_timeless γt (toHi a) v
    · rw [← HiTyRel.iso_hiOwnVal_toHi H toHi ofHi h1 h2]; exact hc'.hiOwnVal_persistent γt (toHi a) mv
    · rw [← HiTyRel.iso_hiOwnVal_toHi H toHi ofHi h1 h2]; exact hc'.hiOwnVal_timeless γt (toHi a) mv
    · rw [← HiTyRel.iso_ownRel_toHi H toHi ofHi h1 h2]; exact hc'.ownRel_deepFreeze γt (toHi a) v
  · intro _; infer_instance

instance instHiPureDropIso [hd : HiPureDrop H] : HiPureDrop (H.iso toHi ofHi h1 h2) where
  dropItree_eq b := hd.dropItree_eq (ofHi b)

instance instHiSendIso [hs : HiSend H] : HiSend (H.iso toHi ofHi h1 h2) where
  sem_send := hs.sem_send
  ownRel_send γt₁ γt₂ b v := hs.ownRel_send γt₁ γt₂ (ofHi b) v
  hiOwnVal_send γt₁ γt₂ b mv := hs.hiOwnVal_send γt₁ γt₂ (ofHi b) mv

instance instHiSyncIso [hs : HiSync H] : HiSync (H.iso toHi ofHi h1 h2) where
  sem_sync := hs.sem_sync
  shrRel_sync γt₁ γt₂ q b w u := hs.shrRel_sync γt₁ γt₂ q (ofHi b) w u
  shrRel_split_timeless b w u := hs.shrRel_split_timeless (ofHi b) w u
  shrPlace_split_timeless p u := hs.shrPlace_split_timeless p u

instance instHiAgreeIso [ha : HiAgree H] : HiAgree (H.iso toHi ofHi h1 h2) where
  ownRel_agree γt b₁ b₂ v := by
    dsimp only [HiTyRel.iso]
    iintro H1 H2
    ihave %heq := ha.ownRel_agree γt (ofHi b₁) (ofHi b₂) v $$ H1 H2
    ipureintro
    have := congrArg toHi heq
    rwa [h2 b₁, h2 b₂] at this
  shrRel_agree γt q₁ q₂ b₁ b₂ w₁ w₂ u := by
    dsimp only [HiTyRel.iso]
    iintro H1 H2
    ihave %heq := ha.shrRel_agree γt q₁ q₂ (ofHi b₁) (ofHi b₂) w₁ w₂ u $$ H1 H2
    ipureintro
    have := congrArg toHi heq
    rwa [h2 b₁, h2 b₂] at this

end IsoLemmas

end HiTyRelIsoSection

/-! ## Section 2: `FieldHiList` Heterogeneous Field-List Algebra -/

section FieldHiListSection

/-- Heterogeneous list of Layer-2 `HiTyRel` interpretations for tuple/struct/enum-variant
    fields over `SemCtx.empty`. -/
inductive FieldHiList (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 1 where
  | nil : FieldHiList T GF Eff pc
  | cons (head : HiTyRel T GF Eff pc) (tail : FieldHiList T GF Eff pc) : FieldHiList T GF Eff pc

namespace FieldHiList

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Right-nested product `HiTy` carrier for `FieldHiList`. -/
@[reducible] def HiTy : FieldHiList T GF Eff pc → Type
  | .nil => Unit
  | .cons H rest => H.HiTy × rest.HiTy

/-- Right-nested product `ShrWit` carrier for `FieldHiList`. -/
@[reducible] def ShrWit : FieldHiList T GF Eff pc → Type
  | .nil => Unit
  | .cons H rest => H.ShrWit × rest.ShrWit

@[instance_reducible] def inh : (fs : FieldHiList T GF Eff pc) → Inhabited fs.HiTy
  | .nil => ⟨()⟩
  | .cons H rest => ⟨(H.inh.default, (rest.inh).default)⟩

def len : FieldHiList T GF Eff pc → Nat
  | .nil => 0
  | .cons _ rest => rest.len + 1

def semInterps : FieldHiList T GF Eff pc → List (SemTyInterp T GF pc)
  | .nil => []
  | .cons H rest => H.semInterp :: rest.semInterps

def tys (fs : FieldHiList T GF Eff pc) : List Ty :=
  fs.semInterps.map (·.resolvedTy.ty)

@[simp] theorem semInterps_length (fs : FieldHiList T GF Eff pc) :
    fs.semInterps.length = fs.len := by
  induction fs with
  | nil => rfl
  | cons _ _ ih => simp [semInterps, len, ih]

@[simp] theorem tys_length (fs : FieldHiList T GF Eff pc) :
    fs.tys.length = fs.len := by
  simp [tys]

def allInhabited : FieldHiList T GF Eff pc → Bool
  | .nil => true
  | .cons H rest => H.semInterp.resolvedTy.pointee.inhabited && rest.allInhabited

def allFreeze : FieldHiList T GF Eff pc → Bool
  | .nil => true
  | .cons H rest => H.semInterp.resolvedTy.pointee.freeze && rest.allFreeze

def allUnpin : FieldHiList T GF Eff pc → Bool
  | .nil => true
  | .cons H rest => H.semInterp.resolvedTy.pointee.unpin && rest.allUnpin

theorem allFreeze_eq_all (fs : FieldHiList T GF Eff pc) :
    fs.allFreeze = fs.semInterps.all (·.resolvedTy.pointee.freeze) := by
  induction fs with
  | nil => rfl
  | cons _ _ ih => simp [allFreeze, semInterps, ih]

/-! ### Marker Typeclasses for `FieldHiList` -/

def allCopyProp : FieldHiList T GF Eff pc → Prop
  | .nil => True
  | .cons H rest => HiCopy H ∧ rest.allCopyProp

class AllCopy (fs : FieldHiList T GF Eff pc) : Prop where
  out : fs.allCopyProp

instance instAllCopyNil : AllCopy (T := T) (GF := GF) (Eff := Eff) (pc := pc) .nil := ⟨trivial⟩
instance instAllCopyCons (H : HiTyRel T GF Eff pc) (rest : FieldHiList T GF Eff pc)
    [hc : HiCopy H] [hr : AllCopy rest] : AllCopy (.cons H rest) := ⟨⟨hc, hr.out⟩⟩

def allPureDropProp : FieldHiList T GF Eff pc → Prop
  | .nil => True
  | .cons H rest => HiPureDrop H ∧ rest.allPureDropProp

class AllPureDrop (fs : FieldHiList T GF Eff pc) : Prop where
  out : fs.allPureDropProp

instance instAllPureDropNil : AllPureDrop (T := T) (GF := GF) (Eff := Eff) (pc := pc) .nil := ⟨trivial⟩
instance instAllPureDropCons (H : HiTyRel T GF Eff pc) (rest : FieldHiList T GF Eff pc)
    [hd : HiPureDrop H] [hr : AllPureDrop rest] : AllPureDrop (.cons H rest) := ⟨⟨hd, hr.out⟩⟩

def allSendProp : FieldHiList T GF Eff pc → Prop
  | .nil => True
  | .cons H rest => HiSend H ∧ rest.allSendProp

class AllSend (fs : FieldHiList T GF Eff pc) : Prop where
  out : fs.allSendProp

instance instAllSendNil : AllSend (T := T) (GF := GF) (Eff := Eff) (pc := pc) .nil := ⟨trivial⟩
instance instAllSendCons (H : HiTyRel T GF Eff pc) (rest : FieldHiList T GF Eff pc)
    [hs : HiSend H] [hr : AllSend rest] : AllSend (.cons H rest) := ⟨⟨hs, hr.out⟩⟩

def allSyncProp : FieldHiList T GF Eff pc → Prop
  | .nil => True
  | .cons H rest => HiSync H ∧ rest.allSyncProp

class AllSync (fs : FieldHiList T GF Eff pc) : Prop where
  out : fs.allSyncProp

instance instAllSyncNil : AllSync (T := T) (GF := GF) (Eff := Eff) (pc := pc) .nil := ⟨trivial⟩
instance instAllSyncCons (H : HiTyRel T GF Eff pc) (rest : FieldHiList T GF Eff pc)
    [hs : HiSync H] [hr : AllSync rest] : AllSync (.cons H rest) := ⟨⟨hs, hr.out⟩⟩

def allAgreeProp : FieldHiList T GF Eff pc → Prop
  | .nil => True
  | .cons H rest => HiAgree H ∧ rest.allAgreeProp

class AllAgree (fs : FieldHiList T GF Eff pc) : Prop where
  out : fs.allAgreeProp

instance instAllAgreeNil : AllAgree (T := T) (GF := GF) (Eff := Eff) (pc := pc) .nil := ⟨trivial⟩
instance instAllAgreeCons (H : HiTyRel T GF Eff pc) (rest : FieldHiList T GF Eff pc)
    [ha : HiAgree H] [hr : AllAgree rest] : AllAgree (.cons H rest) := ⟨⟨ha, hr.out⟩⟩

def allSemSendProp : FieldHiList T GF Eff pc → Prop
  | .nil => True
  | .cons H rest => IsSemSend H.semInterp ∧ rest.allSemSendProp

class AllSemSend (fs : FieldHiList T GF Eff pc) : Prop where
  out : fs.allSemSendProp

instance instAllSemSendNil : AllSemSend (T := T) (GF := GF) (Eff := Eff) (pc := pc) .nil := ⟨trivial⟩
theorem AllSemSend.cons (H : HiTyRel T GF Eff pc) (rest : FieldHiList T GF Eff pc)
    (hs : IsSemSend H.semInterp) (hr : AllSemSend rest) : AllSemSend (.cons H rest) := ⟨⟨hs, hr.out⟩⟩

theorem AllSend.to_allSemSend : ∀ (fs : FieldHiList T GF Eff pc), fs.allSendProp → fs.allSemSendProp
  | .nil, _ => trivial
  | .cons _ rest, ⟨hs, hr⟩ => ⟨hs.sem_send, AllSend.to_allSemSend rest hr⟩

instance (fs : FieldHiList T GF Eff pc) [h : AllSend fs] : AllSemSend fs :=
  ⟨AllSend.to_allSemSend fs h.out⟩

def allSemSyncProp : FieldHiList T GF Eff pc → Prop
  | .nil => True
  | .cons H rest => IsSemSync H.semInterp ∧ rest.allSemSyncProp

class AllSemSync (fs : FieldHiList T GF Eff pc) : Prop where
  out : fs.allSemSyncProp

instance instAllSemSyncNil : AllSemSync (T := T) (GF := GF) (Eff := Eff) (pc := pc) .nil := ⟨trivial⟩
theorem AllSemSync.cons (H : HiTyRel T GF Eff pc) (rest : FieldHiList T GF Eff pc)
    (hs : IsSemSync H.semInterp) (hr : AllSemSync rest) : AllSemSync (.cons H rest) := ⟨⟨hs, hr.out⟩⟩

theorem AllSync.to_allSemSync : ∀ (fs : FieldHiList T GF Eff pc), fs.allSyncProp → fs.allSemSyncProp
  | .nil, _ => trivial
  | .cons _ rest, ⟨hs, hr⟩ => ⟨hs.sem_sync, AllSync.to_allSemSync rest hr⟩

instance (fs : FieldHiList T GF Eff pc) [h : AllSync fs] : AllSemSync fs :=
  ⟨AllSync.to_allSemSync fs h.out⟩

/-! ### Field-List Semantic Predicates -/

def ownRelList : (fs : FieldHiList T GF Eff pc) → LLBCThreadId → fs.HiTy → List LLBCVal → IProp GF
  | .nil, _, (), [] => iprop(emp)
  | .cons H rest, γt, (a, a_rest), v :: vs =>
    iprop(H.ownRel γt a v ∗ rest.ownRelList γt a_rest vs)
  | _, _, _, _ => iprop(⌜False⌝)

def shrRelList : (fs : FieldHiList T GF Eff pc) →
    LLBCThreadId → Qp → fs.HiTy → fs.ShrWit → List LLBCVal → IProp GF
  | .nil, _, _, (), (), [] => iprop(emp)
  | .cons H rest, γt, q, (a, a_rest), (w, w_rest), u :: us =>
    iprop(H.shrRel γt q a w u ∗ rest.shrRelList γt q a_rest w_rest us)
  | _, _, _, _, _, _ => iprop(⌜False⌝)

def hiOwnValList : (fs : FieldHiList T GF Eff pc) → LLBCThreadId → fs.HiTy → List MrValue → IProp GF
  | .nil, _, (), [] => iprop(emp)
  | .cons H rest, γt, (a, a_rest), mv :: mvs =>
    iprop(H.hiOwnVal γt a mv ∗ rest.hiOwnValList γt a_rest mvs)
  | _, _, _, _ => iprop(⌜False⌝)

def hiDerefTokList : FieldHiList T GF Eff pc → List MrValue → IProp GF
  | .nil, [] => iprop(emp)
  | .cons H rest, mv :: mvs => iprop(H.hiDerefTok mv ∗ rest.hiDerefTokList mvs)
  | _, _ => iprop(⌜False⌝)

def hiUnshareMaskList : (fs : FieldHiList T GF Eff pc) →
    fs.HiTy → fs.ShrWit → List LLBCVal → CoPset
  | .nil, _, _, _ => ∅
  | .cons H rest, (a, a_rest), (w, w_rest), u :: us =>
    H.hiUnshareMask a w u ∪ rest.hiUnshareMaskList a_rest w_rest us
  | .cons _ _, _, _, [] => ∅

def unshareMaskList : FieldHiList T GF Eff pc → List LLBCVal → CoPset
  | .nil, _ => ∅
  | .cons H rest, u :: us => H.semInterp.unshareMask u ∪ rest.unshareMaskList us
  | .cons _ _, [] => ∅

def ownPlaceList : (fs : FieldHiList T GF Eff pc) →
    LLBCThreadId → MrPlace → List (Offset × Ty) → List LLBCVal → IProp GF
  | .nil, _, _, [], [] => iprop(emp)
  | .cons H rest, γt, p, f :: sfs, v :: vs =>
    iprop(H.semInterp.ownPlace γt (placeOffset p f.1) v ∗ rest.ownPlaceList γt p sfs vs)
  | _, _, _, _, _ => iprop(⌜False⌝)

def shrPlaceList : (fs : FieldHiList T GF Eff pc) →
    LLBCThreadId → Qp → MrPlace → List (Offset × Ty) → List LLBCVal → IProp GF
  | .nil, _, _, _, [], [] => iprop(emp)
  | .cons H rest, γt, q, p, f :: sfs, u :: us =>
    iprop(H.semInterp.shrPlace γt q (placeOffset p f.1) u ∗ rest.shrPlaceList γt q p sfs us)
  | _, _, _, _, _, _ => iprop(⌜False⌝)

def dropItree : (fs : FieldHiList T GF Eff pc) → fs.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit
  | .nil, () => pure ()
  | .cons H rest, (a, a_rest) => do H.dropItree a; rest.dropItree a_rest

theorem hiUnshareMaskList_sub : ∀ (fs : FieldHiList T GF Eff pc) (a : fs.HiTy) (w : fs.ShrWit)
    (us : List LLBCVal), fs.hiUnshareMaskList a w us ⊆ ↑syncN
  | .nil, _, _, _ => LawfulSet.empty_subset
  | .cons H rest, (a, a_rest), (w, w_rest), u :: us =>
    sa_copset_subset_union (H.hiUnshareMask_sub a w u) (rest.hiUnshareMaskList_sub a_rest w_rest us)
  | .cons _ _, _, _, [] => LawfulSet.empty_subset

theorem unshareMaskList_sub : ∀ (fs : FieldHiList T GF Eff pc) (us : List LLBCVal),
    fs.unshareMaskList us ⊆ ↑syncN
  | .nil, _ => LawfulSet.empty_subset
  | .cons H rest, u :: us =>
    sa_copset_subset_union (H.semInterp.unshareMask_sub u) (rest.unshareMaskList_sub us)
  | .cons _ _, [] => LawfulSet.empty_subset

theorem hiDerefTokList_timeless : ∀ (fs : FieldHiList T GF Eff pc) (mvs : List MrValue),
    Timeless (PROP := IProp GF) (fs.hiDerefTokList mvs)
  | .nil, [] | .nil, _ :: _ | .cons _ _, [] => by dsimp only [hiDerefTokList]; infer_instance
  | .cons H rest, mv :: mvs => by
    haveI := rest.hiDerefTokList_timeless mvs
    dsimp only [hiDerefTokList]; infer_instance

theorem ownRelList_wf : ∀ (fs : FieldHiList T GF Eff pc) (γt : LLBCThreadId) (a : fs.HiTy)
    (vs : List LLBCVal),
    fs.ownRelList γt a vs ⊢@{IProp GF}
      ⌜vs.length = fs.len ∧ vs.all LLBCVal.isUnshared = true ∧ vs.all LLBCVal.hasNoLoans = true ∧
        vs.all LLBCVal.hasNoBot = true ∧ (LLBCVal.tuple vs).hasNoOuterAdt = true⌝
  | .nil, _, (), [] => by iintro _; ipureintro; simp [len, sa_hasNoOuterAdt_tuple_nil]
  | .nil, _, (), _ :: _ | .cons _ _, _, _, [] => by dsimp only [ownRelList]; exact sa_false_entails
  | .cons H rest, γt, (a, a_rest), v :: vs => by
    dsimp only [ownRelList, len]; iintro ⟨Hh, Ht⟩
    icases H.ownRel_wf γt a v $$ Hh with %hw1
    icases rest.ownRelList_wf γt a_rest vs $$ Ht with %hw2
    ipureintro
    simp only [List.length_cons, List.all_cons, Bool.and_eq_true, sa_hasNoOuterAdt_tuple_cons]
    exact ⟨by omega, ⟨hw1.1, hw2.2.1⟩, ⟨hw1.2.1, hw2.2.2.1⟩, ⟨hw1.2.2.1, hw2.2.2.2.1⟩,
      hw1.2.2.2, hw2.2.2.2.2⟩

theorem shrRelList_wf : ∀ (fs : FieldHiList T GF Eff pc) (γt : LLBCThreadId) (q : Qp)
    (a : fs.HiTy) (w : fs.ShrWit) (us : List LLBCVal),
    fs.shrRelList γt q a w us ⊢@{IProp GF}
      ⌜us.length = fs.len ∧ us.all LLBCVal.hasNoLoans = true ∧
        us.all LLBCVal.hasNoBot = true ∧ (LLBCVal.tuple us).hasNoOuterAdt = true⌝
  | .nil, _, _, (), (), [] => by iintro _; ipureintro; simp [len, sa_hasNoOuterAdt_tuple_nil]
  | .nil, _, _, (), (), _ :: _ | .cons _ _, _, _, _, _, [] => by
    dsimp only [shrRelList]; exact sa_false_entails
  | .cons H rest, γt, q, (a, a_rest), (w, w_rest), u :: us => by
    dsimp only [shrRelList, len]; iintro ⟨Hh, Ht⟩
    icases H.shrRel_wf γt q a w u $$ Hh with %hw1
    icases rest.shrRelList_wf γt q a_rest w_rest us $$ Ht with %hw2
    ipureintro
    simp only [List.length_cons, List.all_cons, Bool.and_eq_true, sa_hasNoOuterAdt_tuple_cons]
    exact ⟨by omega, ⟨hw1.1, hw2.2.1⟩, ⟨hw1.2.1, hw2.2.2.1⟩, hw1.2.2, hw2.2.2.2⟩

theorem shrRelList_fractional : ∀ (fs : FieldHiList T GF Eff pc) (γt : LLBCThreadId)
    (a : fs.HiTy) (w : fs.ShrWit) (us : List LLBCVal),
    Fractional (PROP := IProp GF) (fun q => fs.shrRelList γt q a w us)
  | .nil, _, (), (), [] => by
    constructor; intro _ _; dsimp only [shrRelList]; isplit <;> iintro _
    · isplitl [] <;> itrivial
    · itrivial
  | .nil, _, (), (), _ :: _ | .cons _ _, _, _, _, [] => by
    dsimp only [shrRelList]; exact sa_fractional_false
  | .cons H rest, γt, (a, a_rest), (w, w_rest), u :: us => by
    have hf1 := H.shrRel_fractional γt a w u
    have hf2 := rest.shrRelList_fractional γt a_rest w_rest us
    constructor; intro q₁ q₂; dsimp only [shrRelList]; isplit
    · iintro ⟨Hh, Ht⟩
      icases (hf1.fractional q₁ q₂).mp $$ Hh with ⟨Hh1, Hh2⟩
      icases (hf2.fractional q₁ q₂).mp $$ Ht with ⟨Ht1, Ht2⟩
      isplitl [Hh1 Ht1]; · iframe Hh1 Ht1
      · iframe Hh2 Ht2
    · iintro ⟨⟨Hh1, Ht1⟩, ⟨Hh2, Ht2⟩⟩
      isplitl [Hh1 Hh2]
      · iapply (hf1.fractional q₁ q₂).mpr; iframe Hh1 Hh2
      · iapply (hf2.fractional q₁ q₂).mpr; iframe Ht1 Ht2

theorem shrPlaceList_fractional : ∀ (fs : FieldHiList T GF Eff pc) (γt : LLBCThreadId)
    (p : MrPlace) (sfs : List (Offset × Ty)) (us : List LLBCVal),
    Fractional (PROP := IProp GF) (fun q => fs.shrPlaceList γt q p sfs us)
  | .nil, _, _, [], [] => by
    constructor; intro _ _; dsimp only [shrPlaceList]; isplit <;> iintro _
    · isplitl [] <;> itrivial
    · itrivial
  | .nil, _, _, _ :: _, _ | .nil, _, _, [], _ :: _
  | .cons _ _, _, _, [], _ | .cons _ _, _, _, _ :: _, [] => by
    dsimp only [shrPlaceList]; exact sa_fractional_false
  | .cons H rest, γt, p, f :: sfs, u :: us => by
    have hf1 := H.semInterp.shrPlace_fractional γt (placeOffset p f.1) u
    have hf2 := rest.shrPlaceList_fractional γt p sfs us
    constructor; intro q₁ q₂; dsimp only [shrPlaceList]; isplit
    · iintro ⟨Hh, Ht⟩
      icases (hf1.fractional q₁ q₂).mp $$ Hh with ⟨Hh1, Hh2⟩
      icases (hf2.fractional q₁ q₂).mp $$ Ht with ⟨Ht1, Ht2⟩
      isplitl [Hh1 Ht1]; · iframe Hh1 Ht1
      · iframe Hh2 Ht2
    · iintro ⟨⟨Hh1, Ht1⟩, ⟨Hh2, Ht2⟩⟩
      isplitl [Hh1 Hh2]
      · iapply (hf1.fractional q₁ q₂).mpr; iframe Hh1 Hh2
      · iapply (hf2.fractional q₁ q₂).mpr; iframe Ht1 Ht2

theorem hiOwnValList_acc_deref : ∀ (fs : FieldHiList T GF Eff pc) (γt : LLBCThreadId)
    (a : fs.HiTy) (mvs : List MrValue),
    fs.hiOwnValList γt a mvs ⊢@{IProp GF}
      fs.hiDerefTokList mvs ∗ (fs.hiDerefTokList mvs -∗ fs.hiOwnValList γt a mvs)
  | .nil, _, (), [] => by
    dsimp only [hiOwnValList, hiDerefTokList]; iintro _; isplitr; · itrivial
    · iintro _; itrivial
  | .nil, _, (), _ :: _ | .cons _ _, _, _, [] => by
    dsimp only [hiOwnValList]; iintro %hf; cases hf
  | .cons H rest, γt, (a, a_rest), mv :: mvs => by
    dsimp only [hiOwnValList, hiDerefTokList]; iintro ⟨Hh, Ht⟩
    icases H.hiOwnVal_acc_deref γt a mv $$ Hh with ⟨Hdh, Hbh⟩
    icases rest.hiOwnValList_acc_deref γt a_rest mvs $$ Ht with ⟨Hdt, Hbt⟩
    isplitl [Hdh Hdt]; · iframe Hdh Hdt
    · iintro ⟨Hdh', Hdt'⟩; isplitl [Hdh' Hbh]
      · iapply Hbh $$ Hdh'
      · iapply Hbt $$ Hdt'

theorem checkTupleFieldsDerefLang_of_hiDerefTokList
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (Ms : CoPset) (tid : ThreadId) :
    ∀ (fs : FieldHiList T GF Eff pc) (mvs : List MrValue) (sfs : List (Offset × Ty)),
      sfs.map (·.2) = fs.tys →
      fs.hiDerefTokList mvs ⊢@{IProp GF}
        WPi (embedLangStep tid (pc.env.checkTupleFieldsDerefLang mvs sfs).run) @>
          langH T SpawnOblig NoErrPost; Ms {{ fun () => fs.hiDerefTokList mvs }}
  | .nil, [], [], _ => by
    dsimp only [hiDerefTokList]; exact iwp_checkTupleFieldsDerefLang_nil SpawnOblig NoErrPost tid pc.env _
  | .nil, [], _ :: _, htys => by simp [tys, semInterps] at htys
  | .nil, _ :: _, _, _ | .cons _ _, [], _, _ => by
    dsimp only [hiDerefTokList]; exact sa_false_entails
  | .cons H rest, mv :: mvs, f :: sfs, htys => by
    simp only [tys, semInterps, List.map_cons, List.cons.injEq] at htys
    rcases htys with ⟨hf_eq, hrest_eq⟩
    dsimp only [hiDerefTokList]
    refine iwp_checkTupleFieldsDerefLang_cons SpawnOblig NoErrPost tid pc.env mv mvs f.1 f.2 sfs
      _ (iprop(H.hiDerefTok mv ∗ rest.hiDerefTokList mvs)) _ ?_ ?_
    · iintro ⟨Hd, Hrest⟩
      ihave Hwp := H.hi_check_deref SpawnOblig Ms tid mv $$ Hd
      rw [← hf_eq]
      iapply wpi_wand $$ Hwp
      iintro %u Hd'; cases u; iframe Hd' Hrest
    · iintro ⟨Hd, Hrest⟩
      ihave Hwp := rest.checkTupleFieldsDerefLang_of_hiDerefTokList SpawnOblig Ms tid mvs sfs hrest_eq $$ Hrest
      iapply wpi_wand $$ Hwp
      iintro %u Hrest'; cases u; iframe Hd Hrest'
  | .cons _ _, _ :: _, [], htys => by simp [tys, semInterps] at htys

theorem hi_share_list (γt : LLBCThreadId) (p : MrPlace) (E : CoPset) (hsub : ↑syncN ⊆ E) :
    ∀ (fs : FieldHiList T GF Eff pc) (a : fs.HiTy) (sfs : List (Offset × Ty))
      (vs : List LLBCVal) (F : CoPset),
      fs.ownRelList γt a vs ∗ fs.ownPlaceList γt p sfs vs ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ (w : fs.ShrWit) (us : List LLBCVal),
          ⌜List.Forall₂ ShareRel vs us⌝ ∗
          fs.shrRelList γt 1 a w us ∗ fs.shrPlaceList γt 1 p sfs us ∗ NaPool γt F
  | .nil, (), [], [], F => by
    dsimp only [ownRelList, ownPlaceList]
    iintro ⟨_, _, Hpool⟩; imodintro; iexists (), []
    isplitr; · ipureintro; exact .nil
    isplitr; · { unfold shrRelList; itrivial }
    isplitr; · { unfold shrPlaceList; itrivial }
    · iexact Hpool
  | .nil, (), _ :: _, _, _ | .nil, (), [], _ :: _, _
  | .cons _ _, _, [], _, _ | .cons _ _, _, _ :: _, [], _ => by
    dsimp only [ownRelList, ownPlaceList]; iintro ⟨H1, H2, _⟩
    first | (icases H1 with %hf; cases hf) | (icases H2 with %hf; cases hf)
  | .cons H rest, (a, a_rest), f :: sfs, v :: vs, F => by
    dsimp only [ownRelList, ownPlaceList]
    iintro ⟨⟨Hoh, Hot⟩, ⟨Hph, Hpt⟩, Hpool⟩
    imod (H.hi_share γt (placeOffset p f.1) a v E F hsub) $$ [Hoh Hph Hpool] with
      ⟨%w0, %u0, %hr0, Hsh0, Hsph0, Hpool1⟩
    · iframe Hoh Hph Hpool
    imod (rest.hi_share_list γt p E hsub a_rest sfs vs F) $$ [Hot Hpt Hpool1] with
      ⟨%w_rest, %us, %hr_rest, Hshr_rest, Hspl_rest, Hpool2⟩
    · iframe Hot Hpt Hpool1
    imodintro; iexists (w0, w_rest), (u0 :: us)
    isplitr; · ipureintro; exact .cons hr0 hr_rest
    dsimp only [shrRelList, shrPlaceList]
    isplitl [Hsh0 Hshr_rest]; · iframe Hsh0 Hshr_rest
    isplitl [Hsph0 Hspl_rest]; · iframe Hsph0 Hspl_rest
    · iexact Hpool2

theorem hi_unshare_list (γt : LLBCThreadId) (p : MrPlace) (E : CoPset) :
    ∀ (fs : FieldHiList T GF Eff pc) (a : fs.HiTy) (w : fs.ShrWit)
      (sfs : List (Offset × Ty)) (us : List LLBCVal) (F : CoPset),
      fs.hiUnshareMaskList a w us ⊆ E →
      fs.shrRelList γt 1 a w us ∗ fs.shrPlaceList γt 1 p sfs us ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ (vs' : List LLBCVal),
          ⌜List.Forall₂ ShareRel vs' us⌝ ∗
          fs.ownRelList γt a vs' ∗ fs.ownPlaceList γt p sfs vs' ∗ NaPool γt F
  | .nil, (), (), [], [], F, _ => by
    dsimp only [shrRelList, shrPlaceList]
    iintro ⟨_, _, Hpool⟩; imodintro; iexists []
    isplitr; · ipureintro; exact .nil
    isplitr; · { unfold ownRelList; itrivial }
    isplitr; · { unfold ownPlaceList; itrivial }
    · iexact Hpool
  | .nil, (), (), _ :: _, _, _, _ | .nil, (), (), [], _ :: _, _, _
  | .cons _ _, _, _, [], _, _, _ | .cons _ _, _, _, _ :: _, [], _, _ => by
    dsimp only [shrRelList, shrPlaceList]; iintro ⟨H1, H2, _⟩
    first | (icases H1 with %hf; cases hf) | (icases H2 with %hf; cases hf)
  | .cons H rest, (a, a_rest), (w, w_rest), f :: sfs, u :: us, F, hsub => by
    dsimp only [hiUnshareMaskList] at hsub
    obtain ⟨hm1, hm2⟩ := sa_copset_union_subset hsub
    dsimp only [shrRelList, shrPlaceList]
    iintro ⟨⟨Hsh, Hst⟩, ⟨Hph, Hpt⟩, Hpool⟩
    imod (H.hi_unshare γt (placeOffset p f.1) a w u E F hm1) $$ [Hsh Hph Hpool] with
      ⟨%v0, %hr0, Hoh0, Hph0, Hpool1⟩
    · iframe Hsh Hph Hpool
    imod (rest.hi_unshare_list γt p E a_rest w_rest sfs us F hm2) $$ [Hst Hpt Hpool1] with
      ⟨%vs', %hr_rest, Hot', Hpt', Hpool2⟩
    · iframe Hst Hpt Hpool1
    imodintro; iexists (v0 :: vs')
    isplitr; · ipureintro; exact .cons hr0 hr_rest
    dsimp only [ownRelList, ownPlaceList]
    isplitl [Hoh0 Hot']; · iframe Hoh0 Hot'
    isplitl [Hph0 Hpt']; · iframe Hph0 Hpt'
    · iexact Hpool2

theorem hi_load_val_list (γt : LLBCThreadId) (p : MrPlace) :
    ∀ (fs : FieldHiList T GF Eff pc) (a : fs.HiTy) (sfs : List (Offset × Ty)) (vs : List LLBCVal),
      sfs.map (·.2) = fs.tys →
      (∀ f ∈ sfs, ∃ sz al, f.2.layout? T = some (.Sized sz al)) →
      fs.ownRelList γt a vs ∗ fs.ownPlaceList γt p sfs vs ⊢@{IProp GF}
        ∃ mvs : List MrValue,
          ⌜mvs.length = sfs.length⌝ ∗
          ([∗list] f; mv ∈ sfs; mvs, live_place_pts T pc.env (placeOffset p f.1) (.own 1) mv f.2) ∗
          tuple_fields_valid T pc.env mvs sfs ∗
          fs.hiOwnValList γt a mvs
  | .nil, (), [], [], _, _ => by
    dsimp only [ownRelList, ownPlaceList]
    iintro _; iexists []; isplitr; · ipureintro; rfl
    isplitr; · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
    isplitr; · { unfold tuple_fields_valid; itrivial }
    · unfold hiOwnValList; itrivial
  | .nil, (), _ :: _, _, htys, _ => by simp [tys, semInterps] at htys
  | .nil, (), [], _ :: _, _, _ | .cons _ _, _, [], _, _, _ | .cons _ _, _, _ :: _, [], _, _ => by
    dsimp only [ownRelList, ownPlaceList]; iintro ⟨H1, H2⟩
    first | (icases H1 with %hf; cases hf) | (icases H2 with %hf; cases hf)
  | .cons H rest, (a, a_rest), ⟨foff, fty⟩ :: sfs, v :: vs, htys, hflay => by
    simp only [tys, semInterps, List.map_cons, List.cons.injEq] at htys
    rcases htys with ⟨hf_eq, hrest_eq⟩
    obtain ⟨fsz, fal, hfl⟩ := hflay (foff, fty) (by simp)
    have hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true := by
      have hle := H.semInterp.tyWf.layout_eq
      have hpl : H.semInterp.resolvedTy.pointee.layout = .Sized fsz fal :=
        Option.some.inj (by rw [← hf_eq, hfl] at hle; exact hle.symm)
      rw [hpl]; rfl
    dsimp only [ownRelList, ownPlaceList]
    iintro ⟨⟨Hoh, Hot⟩, ⟨Hph, Hpt⟩⟩
    icases H.hi_load_val γt (placeOffset p foff) a v hsized $$ [Hoh Hph] with
      ⟨%mv0, Hpts0, Hval0, Hmv0⟩
    · iframe Hoh Hph
    icases rest.hi_load_val_list γt p a_rest sfs vs hrest_eq
        (fun g hg => hflay g (List.mem_cons_of_mem _ hg)) $$ [Hot Hpt] with
      ⟨%mvs, %hlen, Hpts_rest, Hval_rest, Hmv_rest⟩
    · iframe Hot Hpt
    iexists (mv0 :: mvs)
    isplitr; · ipureintro; simp [hlen]
    isplitl [Hpts0 Hpts_rest]
    · rw [BigSepL2.bigSepL2_cons.to_eq]
      isplitl [Hpts0]; · rw [← hf_eq]; iexact Hpts0
      · iexact Hpts_rest
    isplitl [Hval0 Hval_rest]
    · conv => rhs; unfold tuple_fields_valid; dsimp only
      isplitl [Hval0]; · rw [← hf_eq]; iexact Hval0
      · iexact Hval_rest
    · dsimp only [hiOwnValList]; iframe Hmv0 Hmv_rest

theorem hi_store_val_list (γt : LLBCThreadId) (p' : MrPlace) (E : CoPset) (hsub : ↑syncN ⊆ E) :
    ∀ (fs : FieldHiList T GF Eff pc) (a : fs.HiTy) (sfs : List (Offset × Ty)) (mvs : List MrValue),
      sfs.map (·.2) = fs.tys →
      (∀ f ∈ sfs, ∃ sz al, f.2.layout? T = some (.Sized sz al)) →
      ([∗list] f; mv ∈ sfs; mvs, live_place_pts T pc.env (placeOffset p' f.1) (.own 1) mv f.2) ∗
        fs.hiOwnValList γt a mvs ⊢@{IProp GF}
        |={E}=> ∃ vs' : List LLBCVal, fs.ownRelList γt a vs' ∗ fs.ownPlaceList γt p' sfs vs'
  | .nil, (), [], [], _, _ => by
    iintro _; imodintro; iexists []
    isplitr; · { unfold ownRelList; itrivial }
    · unfold ownPlaceList; itrivial
  | .nil, (), _ :: _, _, htys, _ => by simp [tys, semInterps] at htys
  | .cons _ _, _, [], _, htys, _ => by simp [tys, semInterps] at htys
  | .nil, (), [], _ :: _, _, _ => by
    iintro ⟨Hpts, _⟩; ihave %hl := BigSepL2.bigSepL2_length $$ Hpts; simp at hl
  | .cons _ _, _, _ :: _, [], _, _ => by
    unfold hiOwnValList; iintro ⟨_, %hf⟩; cases hf
  | .cons H rest, (a, a_rest), f :: sfs, mv :: mvs, htys, hflay => by
    simp only [tys, semInterps, List.map_cons, List.cons.injEq] at htys
    rcases htys with ⟨hf_eq, hrest_eq⟩
    obtain ⟨fsz, fal, hfl⟩ := hflay f (by simp)
    have hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true := by
      have hle := H.semInterp.tyWf.layout_eq
      have hpl : H.semInterp.resolvedTy.pointee.layout = .Sized fsz fal :=
        Option.some.inj (by rw [← hf_eq, hfl] at hle; exact hle.symm)
      rw [hpl]; rfl
    rw [BigSepL2.bigSepL2_cons.to_eq]; dsimp only [hiOwnValList]
    iintro ⟨⟨Hpts0, Hpts_rest⟩, ⟨Hmv0, Hmv_rest⟩⟩
    imod (H.hi_store_val γt (placeOffset p' f.1) a mv E hsized hsub) $$ [Hpts0 Hmv0] with
      ⟨%v0', Ho0, Hp0⟩
    · rw [hf_eq]; iframe Hpts0 Hmv0
    imod (rest.hi_store_val_list γt p' E hsub a_rest sfs mvs hrest_eq
        (fun g hg => hflay g (List.mem_cons_of_mem _ hg))) $$ [Hpts_rest Hmv_rest] with
      ⟨%vs', Hot', Hpt'⟩
    · iframe Hpts_rest Hmv_rest
    imodintro; iexists (v0' :: vs')
    dsimp only [ownRelList, ownPlaceList]
    isplitl [Ho0 Hot']; · iframe Ho0 Hot'
    · iframe Hp0 Hpt'

/-! ### Field-List Marker Lemmas -/

theorem ownRelList_dup : ∀ (fs : FieldHiList T GF Eff pc) [AllCopy fs]
    (γt : LLBCThreadId) (a : fs.HiTy) (vs : List LLBCVal),
    fs.ownRelList γt a vs ⊢@{IProp GF} fs.ownRelList γt a vs ∗ fs.ownRelList γt a vs
  | .nil, _, _, (), [] => by dsimp only [ownRelList]; iintro _; isplitr <;> itrivial
  | .nil, _, _, (), _ :: _ | .cons _ _, _, _, _, [] => by
    dsimp only [ownRelList]; exact sa_false_entails
  | .cons H rest, hc, γt, (a, a_rest), v :: vs => by
    haveI : HiCopy H := hc.out.1; haveI : AllCopy rest := ⟨hc.out.2⟩
    dsimp only [ownRelList]; iintro ⟨H1, H2⟩
    icases HiCopy.ownRel_dup γt a v $$ H1 with ⟨H1a, H1b⟩
    icases rest.ownRelList_dup γt a_rest vs $$ H2 with ⟨H2a, H2b⟩
    isplitl [H1a H2a]; · iframe H1a H2a
    · iframe H1b H2b

theorem ownRelList_persistent : ∀ (fs : FieldHiList T GF Eff pc) [AllCopy fs]
    (γt : LLBCThreadId) (a : fs.HiTy) (vs : List LLBCVal),
    Persistent (PROP := IProp GF) (fs.ownRelList γt a vs)
  | .nil, _, _, (), [] | .nil, _, _, (), _ :: _ | .cons _ _, _, _, _, [] => by
    dsimp only [ownRelList]; infer_instance
  | .cons H rest, hc, γt, (a, a_rest), v :: vs => by
    haveI : HiCopy H := hc.out.1
    haveI : AllCopy rest := ⟨hc.out.2⟩
    haveI : Persistent (PROP := IProp GF) (rest.ownRelList γt a_rest vs) :=
      ownRelList_persistent rest γt a_rest vs
    dsimp only [ownRelList]; infer_instance

theorem ownRelList_timeless : ∀ (fs : FieldHiList T GF Eff pc) [AllCopy fs]
    (γt : LLBCThreadId) (a : fs.HiTy) (vs : List LLBCVal),
    Timeless (PROP := IProp GF) (fs.ownRelList γt a vs)
  | .nil, _, _, (), [] | .nil, _, _, (), _ :: _ | .cons _ _, _, _, _, [] => by
    dsimp only [ownRelList]; infer_instance
  | .cons H rest, hc, γt, (a, a_rest), v :: vs => by
    haveI : HiCopy H := hc.out.1
    haveI : AllCopy rest := ⟨hc.out.2⟩
    haveI : Timeless (PROP := IProp GF) (rest.ownRelList γt a_rest vs) :=
      ownRelList_timeless rest γt a_rest vs
    dsimp only [ownRelList]; infer_instance

theorem hiOwnValList_persistent : ∀ (fs : FieldHiList T GF Eff pc) [AllCopy fs]
    (γt : LLBCThreadId) (a : fs.HiTy) (mvs : List MrValue),
    Persistent (PROP := IProp GF) (fs.hiOwnValList γt a mvs)
  | .nil, _, _, (), [] | .nil, _, _, (), _ :: _ | .cons _ _, _, _, _, [] => by
    dsimp only [hiOwnValList]; infer_instance
  | .cons H rest, hc, γt, (a, a_rest), mv :: mvs => by
    haveI : HiCopy H := hc.out.1
    haveI : AllCopy rest := ⟨hc.out.2⟩
    haveI : Persistent (PROP := IProp GF) (rest.hiOwnValList γt a_rest mvs) :=
      hiOwnValList_persistent rest γt a_rest mvs
    dsimp only [hiOwnValList]; infer_instance

theorem hiOwnValList_timeless : ∀ (fs : FieldHiList T GF Eff pc) [AllCopy fs]
    (γt : LLBCThreadId) (a : fs.HiTy) (mvs : List MrValue),
    Timeless (PROP := IProp GF) (fs.hiOwnValList γt a mvs)
  | .nil, _, _, (), [] | .nil, _, _, (), _ :: _ | .cons _ _, _, _, _, [] => by
    dsimp only [hiOwnValList]; infer_instance
  | .cons H rest, hc, γt, (a, a_rest), mv :: mvs => by
    haveI : HiCopy H := hc.out.1
    haveI : AllCopy rest := ⟨hc.out.2⟩
    haveI : Timeless (PROP := IProp GF) (rest.hiOwnValList γt a_rest mvs) :=
      hiOwnValList_timeless rest γt a_rest mvs
    dsimp only [hiOwnValList]; infer_instance

theorem ownRelList_deepFreeze : ∀ (fs : FieldHiList T GF Eff pc) [AllCopy fs]
    (γt : LLBCThreadId) (a : fs.HiTy) (vs : List LLBCVal),
    fs.ownRelList γt a vs ⊢@{IProp GF} ⌜vs.all LLBCVal.isDeepFreezeVal = true⌝
  | .nil, _, _, (), [] => by iintro _; ipureintro; rfl
  | .nil, _, _, (), _ :: _ | .cons _ _, _, _, _, [] => by
    dsimp only [ownRelList]; exact sa_false_entails
  | .cons H rest, hc, γt, (a, a_rest), v :: vs => by
    haveI : HiCopy H := hc.out.1; haveI : AllCopy rest := ⟨hc.out.2⟩
    dsimp only [ownRelList]; iintro ⟨Hh, Ht⟩
    icases HiCopy.ownRel_deepFreeze γt a v $$ Hh with %hd1
    icases rest.ownRelList_deepFreeze γt a_rest vs $$ Ht with %hd2
    ipureintro; simp [hd1, hd2]

theorem dropItree_eq_pure : ∀ (fs : FieldHiList T GF Eff pc) [AllPureDrop fs] (a : fs.HiTy),
    fs.dropItree a = pure ()
  | .nil, _, () => rfl
  | .cons H rest, hd, (a, a_rest) => by
    haveI : HiPureDrop H := hd.out.1; haveI : AllPureDrop rest := ⟨hd.out.2⟩
    dsimp only [dropItree]
    rw [HiPureDrop.dropItree_eq a, rest.dropItree_eq_pure a_rest, pure_bind]

theorem ownRelList_send : ∀ (fs : FieldHiList T GF Eff pc) [AllSend fs]
    (γt₁ γt₂ : LLBCThreadId) (a : fs.HiTy) (vs : List LLBCVal),
    fs.ownRelList γt₁ a vs ⊢@{IProp GF} fs.ownRelList γt₂ a vs
  | .nil, _, _, _, (), [] => .rfl
  | .nil, _, _, _, (), _ :: _ | .cons _ _, _, _, _, _, [] => .rfl
  | .cons H rest, hs, γt₁, γt₂, (a, a_rest), v :: vs => by
    haveI : HiSend H := hs.out.1; haveI : AllSend rest := ⟨hs.out.2⟩
    dsimp only [ownRelList]; iintro ⟨Hh, Ht⟩; isplitl [Hh]
    · iapply HiSend.ownRel_send γt₁ γt₂ a v $$ Hh
    · iapply rest.ownRelList_send γt₁ γt₂ a_rest vs $$ Ht

theorem hiOwnValList_send : ∀ (fs : FieldHiList T GF Eff pc) [AllSend fs]
    (γt₁ γt₂ : LLBCThreadId) (a : fs.HiTy) (mvs : List MrValue),
    fs.hiOwnValList γt₁ a mvs ⊢@{IProp GF} fs.hiOwnValList γt₂ a mvs
  | .nil, _, _, _, (), [] => .rfl
  | .nil, _, _, _, (), _ :: _ | .cons _ _, _, _, _, _, [] => .rfl
  | .cons H rest, hs, γt₁, γt₂, (a, a_rest), mv :: mvs => by
    haveI : HiSend H := hs.out.1; haveI : AllSend rest := ⟨hs.out.2⟩
    dsimp only [hiOwnValList]; iintro ⟨Hh, Ht⟩; isplitl [Hh]
    · iapply HiSend.hiOwnVal_send γt₁ γt₂ a mv $$ Hh
    · iapply rest.hiOwnValList_send γt₁ γt₂ a_rest mvs $$ Ht

theorem ownPlaceList_send : ∀ (fs : FieldHiList T GF Eff pc) [AllSemSend fs]
    (γt₁ γt₂ : LLBCThreadId) (p : MrPlace) (sfs : List (Offset × Ty)) (vs : List LLBCVal),
    fs.ownPlaceList γt₁ p sfs vs ⊢@{IProp GF} fs.ownPlaceList γt₂ p sfs vs
  | .nil, _, _, _, _, [], [] => .rfl
  | .nil, _, _, _, _, _ :: _, _ | .nil, _, _, _, _, [], _ :: _
  | .cons _ _, _, _, _, _, [], _ | .cons _ _, _, _, _, _, _ :: _, [] => .rfl
  | .cons H rest, hs, γt₁, γt₂, p, f :: sfs, v :: vs => by
    have hsH := hs.out.1; haveI : AllSemSend rest := ⟨hs.out.2⟩
    dsimp only [ownPlaceList]; iintro ⟨Hh, Ht⟩; isplitl [Hh]
    · iapply hsH.1 γt₁ γt₂ (placeOffset p f.1) v $$ Hh
    · iapply rest.ownPlaceList_send γt₁ γt₂ p sfs vs $$ Ht

theorem shrRelList_sync : ∀ (fs : FieldHiList T GF Eff pc) [AllSync fs]
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (a : fs.HiTy) (w : fs.ShrWit) (us : List LLBCVal),
    fs.shrRelList γt₁ q a w us ⊢@{IProp GF} fs.shrRelList γt₂ q a w us
  | .nil, _, _, _, _, (), (), [] => .rfl
  | .nil, _, _, _, _, (), (), _ :: _ | .cons _ _, _, _, _, _, _, _, [] => .rfl
  | .cons H rest, hs, γt₁, γt₂, q, (a, a_rest), (w, w_rest), u :: us => by
    haveI : HiSync H := hs.out.1; haveI : AllSync rest := ⟨hs.out.2⟩
    dsimp only [shrRelList]; iintro ⟨Hh, Ht⟩; isplitl [Hh]
    · iapply HiSync.shrRel_sync γt₁ γt₂ q a w u $$ Hh
    · iapply rest.shrRelList_sync γt₁ γt₂ q a_rest w_rest us $$ Ht

theorem shrPlaceList_sync : ∀ (fs : FieldHiList T GF Eff pc) [AllSemSync fs]
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (p : MrPlace) (sfs : List (Offset × Ty)) (us : List LLBCVal),
    fs.shrPlaceList γt₁ q p sfs us ⊢@{IProp GF} fs.shrPlaceList γt₂ q p sfs us
  | .nil, _, _, _, _, _, [], [] => .rfl
  | .nil, _, _, _, _, _, _ :: _, _ | .nil, _, _, _, _, _, [], _ :: _
  | .cons _ _, _, _, _, _, _, [], _ | .cons _ _, _, _, _, _, _, _ :: _, [] => .rfl
  | .cons H rest, hs, γt₁, γt₂, q, p, f :: sfs, u :: us => by
    have hsH := hs.out.1; haveI : AllSemSync rest := ⟨hs.out.2⟩
    dsimp only [shrPlaceList]; iintro ⟨Hh, Ht⟩; isplitl [Hh]
    · iapply hsH γt₁ γt₂ q (placeOffset p f.1) u $$ Hh
    · iapply rest.shrPlaceList_sync γt₁ γt₂ q p sfs us $$ Ht

theorem shrRelList_split_timeless : ∀ (fs : FieldHiList T GF Eff pc) [AllSync fs]
    (a : fs.HiTy) (w : fs.ShrWit) (us : List LLBCVal),
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, fs.shrRelList γt q a w us ⊣⊢@{IProp GF} Spine ∗ Core q)
  | .nil, _, (), (), [] =>
    ⟨iprop(emp), fun _ => iprop(emp), inferInstance, inferInstance, fun _ => inferInstance,
      fun _ _ => BI.emp_sep.symm⟩
  | .nil, _, (), (), _ :: _ | .cons _ _, _, _, _, [] =>
    sa_split_timeless_false _ fun _ _ => by dsimp only [shrRelList]; exact .rfl
  | .cons H rest, hs, (a, a_rest), (w, w_rest), u :: us => by
    haveI : HiSync H := hs.out.1; haveI : AllSync rest := ⟨hs.out.2⟩
    obtain ⟨S1, C1, hP1, hF1, hT1, hEq1⟩ := HiSync.shrRel_split_timeless (H := H) a w u
    obtain ⟨S2, C2, hP2, hF2, hT2, hEq2⟩ := rest.shrRelList_split_timeless a_rest w_rest us
    refine ⟨iprop(S1 ∗ S2), fun q => iprop(C1 q ∗ C2 q), inferInstance, inferInstance,
      fun _ => inferInstance, fun γt q => ?_⟩
    dsimp only [shrRelList]; isplit
    · iintro ⟨H1, H2⟩
      icases (hEq1 γt q).mp $$ H1 with ⟨#HS1, HC1⟩
      icases (hEq2 γt q).mp $$ H2 with ⟨#HS2, HC2⟩
      isplitl []; · iframe HS1 HS2
      · iframe HC1 HC2
    · iintro ⟨⟨HS1, HS2⟩, ⟨HC1, HC2⟩⟩
      isplitl [HS1 HC1]; · { iapply (hEq1 γt q).mpr; iframe HS1 HC1 }
      · iapply (hEq2 γt q).mpr; iframe HS2 HC2

theorem shrPlaceList_split_timeless : ∀ (fs : FieldHiList T GF Eff pc) [AllSync fs]
    (p : MrPlace) (sfs : List (Offset × Ty)) (us : List LLBCVal),
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, fs.shrPlaceList γt q p sfs us ⊣⊢@{IProp GF} Spine ∗ Core q)
  | .nil, _, _, [], [] =>
    ⟨iprop(emp), fun _ => iprop(emp), inferInstance, inferInstance, fun _ => inferInstance,
      fun _ _ => BI.emp_sep.symm⟩
  | .nil, _, _, _ :: _, _ | .nil, _, _, [], _ :: _
  | .cons _ _, _, _, [], _ | .cons _ _, _, _, _ :: _, [] =>
    sa_split_timeless_false _ fun _ _ => by dsimp only [shrPlaceList]; exact .rfl
  | .cons H rest, hs, p, f :: sfs, u :: us => by
    haveI : HiSync H := hs.out.1; haveI : AllSync rest := ⟨hs.out.2⟩
    obtain ⟨S1, C1, hP1, hF1, hT1, hEq1⟩ := HiSync.shrPlace_split_timeless (H := H) (placeOffset p f.1) u
    obtain ⟨S2, C2, hP2, hF2, hT2, hEq2⟩ := rest.shrPlaceList_split_timeless p sfs us
    refine ⟨iprop(S1 ∗ S2), fun q => iprop(C1 q ∗ C2 q), inferInstance, inferInstance,
      fun _ => inferInstance, fun γt q => ?_⟩
    dsimp only [shrPlaceList]; isplit
    · iintro ⟨H1, H2⟩
      icases (hEq1 γt q).mp $$ H1 with ⟨#HS1, HC1⟩
      icases (hEq2 γt q).mp $$ H2 with ⟨#HS2, HC2⟩
      isplitl []; · iframe HS1 HS2
      · iframe HC1 HC2
    · iintro ⟨⟨HS1, HS2⟩, ⟨HC1, HC2⟩⟩
      isplitl [HS1 HC1]; · { iapply (hEq1 γt q).mpr; iframe HS1 HC1 }
      · iapply (hEq2 γt q).mpr; iframe HS2 HC2

theorem ownRelList_agree : ∀ (fs : FieldHiList T GF Eff pc) [AllAgree fs]
    (γt : LLBCThreadId) (a₁ a₂ : fs.HiTy) (vs : List LLBCVal),
    fs.ownRelList γt a₁ vs -∗ fs.ownRelList γt a₂ vs -∗ (⌜a₁ = a₂⌝ : IProp GF)
  | .nil, _, _, (), (), [] => by iintro _ _; ipureintro; rfl
  | .nil, _, _, (), (), _ :: _ | .cons _ _, _, _, _, _, [] => by
    dsimp only [ownRelList]; iintro %hf _; cases hf
  | .cons H rest, ha, γt, (a1, r1), (a2, r2), v :: vs => by
    haveI : HiAgree H := ha.out.1; haveI : AllAgree rest := ⟨ha.out.2⟩
    dsimp only [ownRelList]; iintro ⟨Hh1, Ht1⟩ ⟨Hh2, Ht2⟩
    ihave %heq1 := HiAgree.ownRel_agree γt a1 a2 v $$ Hh1 Hh2
    ihave %heq2 := rest.ownRelList_agree γt r1 r2 vs $$ Ht1 Ht2
    ipureintro; subst heq1 heq2; rfl

theorem shrRelList_agree : ∀ (fs : FieldHiList T GF Eff pc) [AllAgree fs]
    (γt : LLBCThreadId) (q₁ q₂ : Qp) (a₁ a₂ : fs.HiTy)
    (w₁ w₂ : fs.ShrWit) (us : List LLBCVal),
    fs.shrRelList γt q₁ a₁ w₁ us -∗ fs.shrRelList γt q₂ a₂ w₂ us -∗ (⌜a₁ = a₂⌝ : IProp GF)
  | .nil, _, _, _, _, (), (), (), (), [] => by iintro _ _; ipureintro; rfl
  | .nil, _, _, _, _, (), (), (), (), _ :: _ | .cons _ _, _, _, _, _, _, _, _, _, [] => by
    dsimp only [shrRelList]; iintro %hf _; cases hf
  | .cons H rest, ha, γt, q₁, q₂, (a1, r1), (a2, r2), (w1, wr1), (w2, wr2), u :: us => by
    haveI : HiAgree H := ha.out.1; haveI : AllAgree rest := ⟨ha.out.2⟩
    dsimp only [shrRelList]; iintro ⟨Hh1, Ht1⟩ ⟨Hh2, Ht2⟩
    ihave %heq1 := HiAgree.shrRel_agree γt q₁ q₂ a1 a2 w1 w2 u $$ Hh1 Hh2
    ihave %heq2 := rest.shrRelList_agree γt q₁ q₂ r1 r2 wr1 wr2 us $$ Ht1 Ht2
    ipureintro; subst heq1 heq2; rfl

/-! ### Field Indexing & Focusing Helpers -/

def get : (fs : FieldHiList T GF Eff pc) → Fin fs.len → HiTyRel T GF Eff pc
  | .nil, j => Fin.elim0 j
  | .cons H _, ⟨0, _⟩ => H
  | .cons _ rest, ⟨j + 1, hj⟩ => rest.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩

def getVal : {fs : FieldHiList T GF Eff pc} → fs.HiTy → (j : Fin fs.len) → (fs.get j).HiTy
  | .nil, _, j => Fin.elim0 j
  | .cons _ _, (a, _), ⟨0, _⟩ => a
  | .cons _ rest, (_, a_rest), ⟨j + 1, hj⟩ => rest.getVal a_rest ⟨j, Nat.lt_of_succ_lt_succ hj⟩

def setVal : {fs : FieldHiList T GF Eff pc} →
    fs.HiTy → (j : Fin fs.len) → (fs.get j).HiTy → fs.HiTy
  | .nil, _, j, _ => Fin.elim0 j
  | .cons _ _, (_, a_rest), ⟨0, _⟩, a' => (a', a_rest)
  | .cons _ rest, (a, a_rest), ⟨j + 1, hj⟩, a' =>
    (a, rest.setVal a_rest ⟨j, Nat.lt_of_succ_lt_succ hj⟩ a')

def getShrWit : {fs : FieldHiList T GF Eff pc} → fs.ShrWit → (j : Fin fs.len) → (fs.get j).ShrWit
  | .nil, _, j => Fin.elim0 j
  | .cons _ _, (w, _), ⟨0, _⟩ => w
  | .cons _ rest, (_, w_rest), ⟨j + 1, hj⟩ => rest.getShrWit w_rest ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem get_semInterp_ty : ∀ (fs : FieldHiList T GF Eff pc) (sfs : List (Offset × Ty))
    (_htys : sfs.map (·.2) = fs.tys) (j : Fin fs.len) (hj : j.1 < sfs.length),
    (sfs[j.1]'hj).2 = (fs.get j).semInterp.resolvedTy.ty
  | .nil, _, _, j, _ => Fin.elim0 j
  | .cons _ _, f :: _, htys, ⟨0, _⟩, _ => by
    simp only [tys, semInterps, List.map_cons, List.cons.injEq] at htys
    exact htys.1
  | .cons _ rest, _ :: sfs, htys, ⟨j + 1, hj⟩, hjs => by
    simp only [tys, semInterps, List.map_cons, List.cons.injEq] at htys
    exact rest.get_semInterp_ty sfs htys.2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hjs)
  | .cons _ _, [], htys, _, _ => by simp [tys, semInterps] at htys

theorem ownRelList_focus : ∀ (fs : FieldHiList T GF Eff pc) (γt : LLBCThreadId)
    (a : fs.HiTy) (vs : List LLBCVal) (j : Fin fs.len) (hj : j.1 < vs.length),
    fs.ownRelList γt a vs ⊢@{IProp GF}
      (fs.get j).ownRel γt (fs.getVal a j) (vs[j.1]'hj) ∗
      (∀ (a' : (fs.get j).HiTy) (v' : LLBCVal),
        (fs.get j).ownRel γt a' v' -∗
        fs.ownRelList γt (fs.setVal a j a') (vs.set j.1 v'))
  | .nil, _, _, _, j, _ => Fin.elim0 j
  | .cons _ _, _, _, [], _, hj => by simp at hj
  | .cons H rest, γt, (a, a_rest), v :: vs, ⟨0, _⟩, _ => by
    dsimp only [ownRelList, get, getVal, setVal]
    simp only [List.getElem_cons_zero, List.set_cons_zero]
    iintro ⟨Hh, Ht⟩; isplitl [Hh]; · iexact Hh
    · iintro %a' %v' Hh'; dsimp only [ownRelList]; iframe Hh' Ht
  | .cons H rest, γt, (a, a_rest), v :: vs, ⟨j + 1, hj⟩, hvs => by
    dsimp only [ownRelList, get, getVal, setVal]
    simp only [List.getElem_cons_succ, List.set_cons_succ]
    iintro ⟨Hh, Ht⟩
    icases rest.ownRelList_focus γt a_rest vs ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        (Nat.lt_of_succ_lt_succ hvs) $$ Ht with ⟨Hi, Hwand⟩
    isplitl [Hi]; · iexact Hi
    · iintro %a' %v' Hi'
      dsimp only [ownRelList]
      isplitl [Hh]; · iexact Hh
      · iapply Hwand $$ %a' %v' Hi'

theorem shrRelList_focus : ∀ (fs : FieldHiList T GF Eff pc) (γt : LLBCThreadId) (q : Qp)
    (a : fs.HiTy) (w : fs.ShrWit) (us : List LLBCVal) (j : Fin fs.len) (hj : j.1 < us.length),
    fs.shrRelList γt q a w us ⊢@{IProp GF}
      (fs.get j).shrRel γt q (fs.getVal a j) (fs.getShrWit w j) (us[j.1]'hj) ∗
      ((fs.get j).shrRel γt q (fs.getVal a j) (fs.getShrWit w j) (us[j.1]'hj) -∗
        fs.shrRelList γt q a w us)
  | .nil, _, _, _, _, _, j, _ => Fin.elim0 j
  | .cons _ _, _, _, _, _, [], _, hj => by simp at hj
  | .cons H rest, γt, q, (a, a_rest), (w, w_rest), u :: us, ⟨0, _⟩, _ => by
    dsimp only [shrRelList, get, getVal, getShrWit]
    simp only [List.getElem_cons_zero]
    iintro ⟨Hh, Ht⟩; isplitl [Hh]; · iexact Hh
    · iintro Hh'; iframe Hh' Ht
  | .cons H rest, γt, q, (a, a_rest), (w, w_rest), u :: us, ⟨j + 1, hj⟩, hus => by
    dsimp only [shrRelList, get, getVal, getShrWit]
    simp only [List.getElem_cons_succ]
    iintro ⟨Hh, Ht⟩
    icases rest.shrRelList_focus γt q a_rest w_rest us ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        (Nat.lt_of_succ_lt_succ hus) $$ Ht with ⟨Hi, Hwand⟩
    isplitl [Hi]; · iexact Hi
    · iintro Hi'
      dsimp only [shrRelList]
      isplitl [Hh]; · iexact Hh
      · iapply Hwand $$ Hi'

theorem ownPlaceList_focus : ∀ (fs : FieldHiList T GF Eff pc) (γt : LLBCThreadId)
    (p : MrPlace) (sfs : List (Offset × Ty)) (vs : List LLBCVal)
    (j : Fin fs.len) (hjs : j.1 < sfs.length) (hjv : j.1 < vs.length),
    fs.ownPlaceList γt p sfs vs ⊢@{IProp GF}
      (fs.get j).semInterp.ownPlace γt (placeOffset p (sfs[j.1]'hjs).1) (vs[j.1]'hjv) ∗
      (∀ (v' : LLBCVal),
        (fs.get j).semInterp.ownPlace γt (placeOffset p (sfs[j.1]'hjs).1) v' -∗
        fs.ownPlaceList γt p sfs (vs.set j.1 v'))
  | .nil, _, _, _, _, j, _, _ => Fin.elim0 j
  | .cons _ _, _, _, [], _, _, hjs, _ => by simp at hjs
  | .cons _ _, _, _, _ :: _, [], _, _, hjv => by simp at hjv
  | .cons H rest, γt, p, f :: sfs, v :: vs, ⟨0, _⟩, _, _ => by
    dsimp only [ownPlaceList, get]
    simp only [List.getElem_cons_zero, List.set_cons_zero]
    iintro ⟨Hh, Ht⟩; isplitl [Hh]; · iexact Hh
    · iintro %v' Hh'; dsimp only [ownPlaceList]; iframe Hh' Ht
  | .cons H rest, γt, p, f :: sfs, v :: vs, ⟨j + 1, hj⟩, hjs, hjv => by
    dsimp only [ownPlaceList, get]
    simp only [List.getElem_cons_succ, List.set_cons_succ]
    iintro ⟨Hh, Ht⟩
    icases rest.ownPlaceList_focus γt p sfs vs ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        (Nat.lt_of_succ_lt_succ hjs) (Nat.lt_of_succ_lt_succ hjv) $$ Ht with ⟨Hi, Hwand⟩
    isplitl [Hi]; · iexact Hi
    · iintro %v' Hi'
      dsimp only [ownPlaceList]
      isplitl [Hh]; · iexact Hh
      · iapply Hwand $$ %v' Hi'

theorem shrPlaceList_focus : ∀ (fs : FieldHiList T GF Eff pc) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (sfs : List (Offset × Ty)) (us : List LLBCVal)
    (j : Fin fs.len) (hjs : j.1 < sfs.length) (hju : j.1 < us.length),
    fs.shrPlaceList γt q p sfs us ⊢@{IProp GF}
      (fs.get j).semInterp.shrPlace γt q (placeOffset p (sfs[j.1]'hjs).1) (us[j.1]'hju) ∗
      ((fs.get j).semInterp.shrPlace γt q (placeOffset p (sfs[j.1]'hjs).1) (us[j.1]'hju) -∗
        fs.shrPlaceList γt q p sfs us)
  | .nil, _, _, _, _, _, j, _, _ => Fin.elim0 j
  | .cons _ _, _, _, _, [], _, _, hjs, _ => by simp at hjs
  | .cons _ _, _, _, _, _ :: _, [], _, _, hju => by simp at hju
  | .cons H rest, γt, q, p, f :: sfs, u :: us, ⟨0, _⟩, _, _ => by
    dsimp only [shrPlaceList, get]
    simp only [List.getElem_cons_zero]
    iintro ⟨Hh, Ht⟩; isplitl [Hh]; · iexact Hh
    · iintro Hh'; iframe Hh' Ht
  | .cons H rest, γt, q, p, f :: sfs, u :: us, ⟨j + 1, hj⟩, hjs, hju => by
    dsimp only [shrPlaceList, get]
    simp only [List.getElem_cons_succ]
    iintro ⟨Hh, Ht⟩
    icases rest.shrPlaceList_focus γt q p sfs us ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        (Nat.lt_of_succ_lt_succ hjs) (Nat.lt_of_succ_lt_succ hju) $$ Ht with ⟨Hi, Hwand⟩
    isplitl [Hi]; · iexact Hi
    · iintro Hi'
      dsimp only [shrPlaceList]
      isplitl [Hh]; · iexact Hh
      · iapply Hwand $$ Hi'

/-! ### Concretization, No-Addr, Poly-App Equivalence, & Witness Helpers -/

def concretizesList : FieldHiList T GF Eff pc → List LLBCVal → List MrValue → IProp GF
  | .nil, [], [] => iprop(emp)
  | .cons H rest, v :: vs, mv :: mvs =>
    iprop(H.semInterp.concretizes v mv ∗ rest.concretizesList vs mvs)
  | _, _, _ => iprop(⌜False⌝)

def ownNoAddrList : FieldHiList T GF Eff pc → LLBCThreadId → List LLBCVal → IProp GF
  | .nil, _, [] => iprop(emp)
  | .cons H rest, γt, v :: vs => iprop(H.semInterp.ownNoAddr γt v ∗ rest.ownNoAddrList γt vs)
  | _, _, _ => iprop(⌜False⌝)

def appsEquiv (κ : InstCtx T GF pc SemCtx.empty) : List TyApp → FieldHiList T GF Eff pc → Prop
  | [], .nil => True
  | t :: ts, .cons H rest =>
    SemTyPredsEquiv H.semInterp.preds (evalTyAppPreds κ t) ∧ rest.appsEquiv κ ts
  | _, _ => False

def appsMaskSub (κ : InstCtx T GF pc SemCtx.empty) : List TyApp → FieldHiList T GF Eff pc → Prop
  | [], .nil => True
  | t :: ts, .cons H rest =>
    (∀ iu, unshareMaskApp κ SemCtxShareWf.empty t iu 64 ⊆ H.semInterp.unshareMask iu) ∧
    rest.appsMaskSub κ ts
  | _, _ => False

def FieldPureWitness (H : HiTyRel T GF Eff pc) : Prop :=
  ∀ γt : LLBCThreadId, (∃ (a : H.HiTy) (v : LLBCVal), ⊢@{IProp GF} H.ownRel γt a v) ∧
    (∃ (a : H.HiTy) (mv : MrValue), ⊢@{IProp GF} H.hiOwnVal γt a mv)

def AllPureWitness : FieldHiList T GF Eff pc → Prop
  | .nil => True
  | .cons H rest => FieldPureWitness H ∧ rest.AllPureWitness

theorem appsEquiv_length (κ : InstCtx T GF pc SemCtx.empty) :
    ∀ (fs : FieldHiList T GF Eff pc) (ts : List TyApp),
      fs.appsEquiv κ ts → ts.length = fs.len
  | .nil, [], _ => rfl
  | .nil, _ :: _, h | .cons _ _, [], h => False.elim h
  | .cons _ rest, _ :: ts, ⟨_, hrest⟩ => by
    simp only [List.length_cons, len, appsEquiv_length κ rest ts hrest]

theorem ownPlaceList_length : ∀ (fs : FieldHiList T GF Eff pc) (γt : LLBCThreadId)
    (p : MrPlace) (sfs : List (Offset × Ty)) (vs : List LLBCVal),
    fs.ownPlaceList γt p sfs vs ⊢@{IProp GF} ⌜vs.length = sfs.length⌝
  | .nil, _, _, [], [] => by iintro _; ipureintro; rfl
  | .nil, _, _, _ :: _, _ | .nil, _, _, [], _ :: _
  | .cons _ _, _, _, [], _ | .cons _ _, _, _, _ :: _, [] => by
    dsimp only [ownPlaceList]; exact sa_false_entails
  | .cons _ rest, γt, p, _ :: sfs, _ :: vs => by
    dsimp only [ownPlaceList]; iintro ⟨_, Ht⟩
    icases rest.ownPlaceList_length γt p sfs vs $$ Ht with %heq
    ipureintro; simp [heq]

theorem shrPlaceList_length : ∀ (fs : FieldHiList T GF Eff pc) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (sfs : List (Offset × Ty)) (us : List LLBCVal),
    fs.shrPlaceList γt q p sfs us ⊢@{IProp GF} ⌜us.length = sfs.length⌝
  | .nil, _, _, _, [], [] => by iintro _; ipureintro; rfl
  | .nil, _, _, _, _ :: _, _ | .nil, _, _, _, [], _ :: _
  | .cons _ _, _, _, _, [], _ | .cons _ _, _, _, _, _ :: _, [] => by
    dsimp only [shrPlaceList]; exact sa_false_entails
  | .cons _ rest, γt, q, p, _ :: sfs, _ :: us => by
    dsimp only [shrPlaceList]; iintro ⟨_, Ht⟩
    icases rest.shrPlaceList_length γt q p sfs us $$ Ht with %heq
    ipureintro; simp [heq]

theorem ownNoAddrList_length : ∀ (fs : FieldHiList T GF Eff pc) (γt : LLBCThreadId)
    (vs : List LLBCVal),
    fs.ownNoAddrList γt vs ⊢@{IProp GF} ⌜vs.length = fs.len⌝
  | .nil, _, [] => by iintro _; ipureintro; rfl
  | .nil, _, _ :: _ | .cons _ _, _, [] => by
    dsimp only [ownNoAddrList]; exact sa_false_entails
  | .cons _ rest, γt, _ :: vs => by
    dsimp only [ownNoAddrList, len]; iintro ⟨_, Ht⟩
    icases rest.ownNoAddrList_length γt vs $$ Ht with %heq
    ipureintro; simp [heq]

theorem concretizesList_persistent : ∀ (fs : FieldHiList T GF Eff pc)
    (vs : List LLBCVal) (mvs : List MrValue),
    Persistent (PROP := IProp GF) (fs.concretizesList vs mvs)
  | .nil, [], [] | .nil, _ :: _, _ | .nil, [], _ :: _ | .cons _ _, [], _ | .cons _ _, _ :: _, [] => by
    dsimp only [concretizesList]; infer_instance
  | .cons H rest, v :: vs, mv :: mvs => by
    haveI := H.semInterp.concretizes_persistent v mv
    haveI := rest.concretizesList_persistent vs mvs
    dsimp only [concretizesList]; infer_instance

theorem concretizesList_valid : ∀ (fs : FieldHiList T GF Eff pc) (sfs : List (Offset × Ty))
    (vs : List LLBCVal) (mvs : List MrValue),
    sfs.map (·.2) = fs.tys →
    fs.concretizesList vs mvs ⊢@{IProp GF}
      ⌜mvs.length = sfs.length⌝ ∗ tuple_fields_valid T pc.env mvs sfs
  | .nil, [], [], [], _ => by
    dsimp only [concretizesList]
    iintro _; isplitr; · ipureintro; rfl
    · unfold tuple_fields_valid; itrivial
  | .nil, _ :: _, _, _, htys => by simp [tys, semInterps] at htys
  | .cons _ _, [], _, _, htys => by simp [tys, semInterps] at htys
  | .nil, [], _ :: _, _, _ | .nil, [], [], _ :: _, _
  | .cons _ _, _ :: _, [], _, _ | .cons _ _, _ :: _, _ :: _, [], _ => by
    dsimp only [concretizesList]; exact sa_false_entails
  | .cons H rest, ⟨foff, fty⟩ :: sfs, v :: vs, mv :: mvs, htys => by
    simp only [tys, semInterps, List.map_cons, List.cons.injEq] at htys
    rcases htys with ⟨hf_eq, hrest_eq⟩
    dsimp only [concretizesList]
    iintro ⟨Hc, Hrc⟩
    ihave Hv := H.semInterp.concretizes_valid v mv $$ Hc
    icases rest.concretizesList_valid sfs vs mvs hrest_eq $$ Hrc with ⟨%hlen, Hrv⟩
    isplitr; · ipureintro; simp [hlen]
    conv => rhs; unfold tuple_fields_valid; dsimp only
    isplitl [Hv]; · rw [← hf_eq]; iexact Hv
    · iexact Hrv

theorem ownPlaceList_iff_ownVal : ∀ (fs : FieldHiList T GF Eff pc)
    (γt : LLBCThreadId) (p : MrPlace) (sfs : List (Offset × Ty)) (vs : List LLBCVal),
    sfs.map (·.2) = fs.tys →
    (∀ f ∈ sfs, ∃ sz al, f.2.layout? T = some (.Sized sz al)) →
    vs.all (fun x => !x.hasOuterLoan) = true →
    vs.all LLBCVal.hasNoBot = true →
    vs.all LLBCVal.hasNoOuterUnsafeCell = true →
    (fs.allFreeze = true ∨ vs.all LLBCVal.hasNoOuterAdt = true) →
    fs.ownPlaceList γt p sfs vs ⊣⊢@{IProp GF}
      ∃ mvs : List MrValue,
        ([∗list] f; mv ∈ sfs; mvs, live_place_pts T pc.env (placeOffset p f.1) (.own 1) mv f.2) ∗
        fs.concretizesList vs mvs ∗ fs.ownNoAddrList γt vs
  | .nil, _, _, [], [], _, _, _, _, _, _ => by
    dsimp only [ownPlaceList, ownNoAddrList]; isplit
    · iintro _; iexists []
      isplitr; · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
      isplitr; · { unfold concretizesList; itrivial }
      · itrivial
    · iintro _; itrivial
  | .nil, _, _, _ :: _, _, htys, _, _, _, _, _ => by simp [tys, semInterps] at htys
  | .cons _ _, _, _, [], _, htys, _, _, _, _, _ => by simp [tys, semInterps] at htys
  | .nil, _, _, [], _ :: _, _, _, _, _, _, _ => by
    dsimp only [ownPlaceList]; isplit
    · iintro %hf; cases hf
    · iintro ⟨%mvs, _, _, Hna⟩; iunfold FieldHiList.ownNoAddrList at Hna; icases Hna with %hf; cases hf
  | .cons _ _, _, _, _ :: _, [], _, _, _, _, _, _ => by
    dsimp only [ownPlaceList]; isplit
    · iintro %hf; cases hf
    · iintro ⟨%mvs, _, Hc, _⟩
      cases mvs <;> (iunfold FieldHiList.concretizesList at Hc; icases Hc with %hf; cases hf)
  | .cons H rest, γt, p, f :: sfs, v :: vs, htys, hflay, hno, hbot, huc, hfr => by
    simp only [tys, semInterps, List.map_cons, List.cons.injEq] at htys
    rcases htys with ⟨hf_eq, hrest_eq⟩
    obtain ⟨fsz, fal, hfl⟩ := hflay f (by simp)
    have hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true := by
      have hle := H.semInterp.tyWf.layout_eq
      have hpl : H.semInterp.resolvedTy.pointee.layout = .Sized fsz fal :=
        Option.some.inj (by rw [← hf_eq, hfl] at hle; exact hle.symm)
      rw [hpl]; rfl
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hno hbot huc
    simp only [allFreeze, List.all_cons, Bool.and_eq_true] at hfr
    have hfr1 : H.semInterp.resolvedTy.pointee.freeze = true ∨ v.hasNoOuterAdt = true :=
      hfr.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hfr2 : rest.allFreeze = true ∨ vs.all LLBCVal.hasNoOuterAdt = true :=
      hfr.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
    have hiff1 := H.semInterp.ownPlace_iff_ownVal γt (placeOffset p f.1) v hsized
      hno.1 hbot.1 huc.1 hfr1
    have hiff2 := rest.ownPlaceList_iff_ownVal γt p sfs vs hrest_eq
      (fun g hg => hflay g (List.mem_cons_of_mem _ hg)) hno.2 hbot.2 huc.2 hfr2
    dsimp only [ownPlaceList]; isplit
    · iintro ⟨Hh, Ht⟩
      icases hiff1.mp $$ Hh with ⟨%mv0, Hpts0, #Hc0, Hna0⟩
      icases hiff2.mp $$ Ht with ⟨%mvs, Hpts_rest, Hc_rest, Hna_rest⟩
      haveI := rest.concretizesList_persistent vs mvs
      icases Hc_rest with #Hc_rest'
      iexists (mv0 :: mvs)
      isplitl [Hpts0 Hpts_rest]
      · rw [BigSepL2.bigSepL2_cons.to_eq]
        isplitl [Hpts0]; · rw [← hf_eq]; iexact Hpts0
        · iexact Hpts_rest
      isplitr [Hna0 Hna_rest]
      · dsimp only [concretizesList]; iframe Hc0 Hc_rest'
      · dsimp only [ownNoAddrList]; iframe Hna0 Hna_rest
    · iintro ⟨%mvs, Hpts, Hc, Hna⟩
      cases mvs with
      | nil => iunfold FieldHiList.concretizesList at Hc; icases Hc with %hf; cases hf
      | cons mv0 mvs =>
        icases BigSepL2.bigSepL2_cons.mp $$ Hpts with ⟨Hpts0, Hpts_rest⟩
        haveI := rest.concretizesList_persistent vs mvs
        iunfold FieldHiList.concretizesList at Hc
        iunfold FieldHiList.ownNoAddrList at Hna
        icases Hc with ⟨#Hc0, #Hc_rest⟩
        icases Hna with ⟨Hna0, Hna_rest⟩
        isplitl [Hpts0 Hna0]
        · iapply hiff1.mpr; iexists mv0; isplitl [Hpts0]
          · rw [hf_eq]; iexact Hpts0
          · iframe Hc0 Hna0
        · iapply hiff2.mpr; iexists mvs; iframe Hpts_rest Hc_rest Hna_rest

theorem semShareList (γt : LLBCThreadId) (p : MrPlace) (E : CoPset) :
    ∀ (fs : FieldHiList T GF Eff pc) (sfs : List (Offset × Ty)) (vs : List LLBCVal) (F : CoPset),
      vs.all LLBCVal.hasNoLoans = true →
      vs.all LLBCVal.hasNoBot = true →
      fs.ownPlaceList γt p sfs vs ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ us : List LLBCVal, ⌜List.Forall₂ ShareRel vs us⌝ ∗
          fs.shrPlaceList γt 1 p sfs us ∗ NaPool γt F
  | .nil, [], [], F, _, _ => by
    dsimp only [ownPlaceList]; iintro ⟨_, Hpool⟩; imodintro; iexists []
    isplitr; · ipureintro; exact .nil
    isplitr; · { unfold shrPlaceList; itrivial }
    · iexact Hpool
  | .nil, _ :: _, _, _, _, _ | .nil, [], _ :: _, _, _, _
  | .cons _ _, [], _, _, _, _ | .cons _ _, _ :: _, [], _, _, _ => by
    dsimp only [ownPlaceList]; iintro ⟨%hf, _⟩; cases hf
  | .cons H rest, f :: sfs, v :: vs, F, hno, hbot => by
    simp only [List.all_cons, Bool.and_eq_true] at hno hbot
    dsimp only [ownPlaceList]; iintro ⟨⟨Hph, Hpt⟩, Hpool⟩
    have hstep1 := H.semInterp.share_keyed γt (placeOffset p f.1) v E F hno.1 hbot.1
    rw [(H.zeroShareSteps v).1] at hstep1
    dsimp only [step_fupdN] at hstep1
    imod hstep1 $$ [Hph Hpool] with ⟨%u0, %hr0, Hsh0, Hpool1⟩
    · iframe Hph Hpool
    imod (rest.semShareList γt p E sfs vs F hno.2 hbot.2) $$ [Hpt Hpool1] with
      ⟨%us, %hr_rest, Hsh_rest, Hpool2⟩
    · iframe Hpt Hpool1
    imodintro; iexists (u0 :: us)
    isplitr; · ipureintro; exact .cons hr0 hr_rest
    dsimp only [shrPlaceList]
    isplitl [Hsh0 Hsh_rest]; · iframe Hsh0 Hsh_rest
    · iexact Hpool2

theorem semUnshareList (γt : LLBCThreadId) (p : MrPlace) (E : CoPset) :
    ∀ (fs : FieldHiList T GF Eff pc) (sfs : List (Offset × Ty)) (us : List LLBCVal) (F : CoPset),
      fs.unshareMaskList us ⊆ E →
      fs.shrPlaceList γt 1 p sfs us ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ vs' : List LLBCVal, ⌜List.Forall₂ ShareRel vs' us⌝ ∗
          fs.ownPlaceList γt p sfs vs' ∗ NaPool γt F
  | .nil, [], [], F, _ => by
    dsimp only [shrPlaceList]; iintro ⟨_, Hpool⟩; imodintro; iexists []
    isplitr; · ipureintro; exact .nil
    isplitr; · { unfold ownPlaceList; itrivial }
    · iexact Hpool
  | .nil, _ :: _, _, _, _ | .nil, [], _ :: _, _, _
  | .cons _ _, [], _, _, _ | .cons _ _, _ :: _, [], _, _ => by
    dsimp only [shrPlaceList]; iintro ⟨%hf, _⟩; cases hf
  | .cons H rest, f :: sfs, u :: us, F, hmask => by
    dsimp only [unshareMaskList] at hmask
    obtain ⟨hm1, hm2⟩ := sa_copset_union_subset hmask
    dsimp only [shrPlaceList]; iintro ⟨⟨Hsh, Hst⟩, Hpool⟩
    have hstep1 := H.semInterp.unshare_keyed γt (placeOffset p f.1) u E F hm1
    rw [(H.zeroShareSteps u).2] at hstep1
    dsimp only [step_fupdN] at hstep1
    imod hstep1 $$ [Hsh Hpool] with ⟨%v0, %hr0, Hp0, Hpool1⟩
    · iframe Hsh Hpool
    imod (rest.semUnshareList γt p E sfs us F hm2) $$ [Hst Hpool1] with
      ⟨%vs', %hr_rest, Hpt', Hpool2⟩
    · iframe Hst Hpool1
    imodintro; iexists (v0 :: vs')
    isplitr; · ipureintro; exact .cons hr0 hr_rest
    dsimp only [ownPlaceList]
    isplitl [Hp0 Hpt']; · iframe Hp0 Hpt'
    · iexact Hpool2

theorem ownNoAddrList_send : ∀ (fs : FieldHiList T GF Eff pc) [AllSemSend fs]
    (γt₁ γt₂ : LLBCThreadId) (vs : List LLBCVal),
    fs.ownNoAddrList γt₁ vs ⊢@{IProp GF} fs.ownNoAddrList γt₂ vs
  | .nil, _, _, _, [] => .rfl
  | .nil, _, _, _, _ :: _ | .cons _ _, _, _, _, [] => .rfl
  | .cons H rest, hs, γt₁, γt₂, v :: vs => by
    have hsH := hs.out.1; haveI : AllSemSend rest := ⟨hs.out.2⟩
    dsimp only [ownNoAddrList]; iintro ⟨Hh, Ht⟩; isplitl [Hh]
    · iapply hsH.2 γt₁ γt₂ v $$ Hh
    · iapply rest.ownNoAddrList_send γt₁ γt₂ vs $$ Ht

theorem evalOwnPlaceFieldList_iff_ownPlaceList (κ : InstCtx T GF pc SemCtx.empty)
    (p : MrPlace) (γt : LLBCThreadId) :
    ∀ (fs : FieldHiList T GF Eff pc) (ts : List TyApp)
      (sfs : List (Offset × Ty)) (vs : List LLBCVal),
      fs.appsEquiv κ ts →
      evalOwnPlaceFieldList κ (evalTyAppPreds κ) ts p sfs γt vs 64 ⊣⊢@{IProp GF}
        fs.ownPlaceList γt p sfs vs
  | .nil, [], [], [], _ => by rw [evalOwnPlaceFieldList.eq_1]; exact .rfl
  | .nil, [], [], _ :: _, _ | .nil, [], _ :: _, [], _ | .nil, [], _ :: _, _ :: _, _ => by
    dsimp only [ownPlaceList]; unfold evalOwnPlaceFieldList; exact .rfl
  | .cons _ _, [], _, _, h | .nil, _ :: _, _, _, h => False.elim h
  | .cons _ _, _ :: _, [], _, _ | .cons _ _, _ :: _, _ :: _, [], _ => by
    dsimp only [ownPlaceList]; unfold evalOwnPlaceFieldList; exact .rfl
  | .cons H rest, t :: ts, f :: sfs', v :: vs', ⟨heq, hrest⟩ => by
    rw [evalOwnPlaceFieldList.eq_2]; dsimp only [ownPlaceList]
    have h1 : (evalTyAppPreds κ t).ownPlace γt (placeOffset p f.1) v ⊣⊢@{IProp GF}
        H.semInterp.ownPlace γt (placeOffset p f.1) v :=
      (heq.ownPlace_iff γt (placeOffset p f.1) v).symm
    have h2 := rest.evalOwnPlaceFieldList_iff_ownPlaceList κ p γt ts sfs' vs' hrest
    isplit <;> iintro ⟨H1, H2⟩ <;> isplitl [H1]
    · iapply h1.mp; rw [evalTyAppPreds_ownPlace]; iexact H1
    · iapply h2.mp; iexact H2
    · rw [← evalTyAppPreds_ownPlace]; iapply h1.mpr; iexact H1
    · iapply h2.mpr; iexact H2

theorem evalShrPlaceFieldList_iff_shrPlaceList (κ : InstCtx T GF pc SemCtx.empty)
    (q : Qp) (p : MrPlace) (γt : LLBCThreadId) :
    ∀ (fs : FieldHiList T GF Eff pc) (ts : List TyApp)
      (sfs : List (Offset × Ty)) (us : List LLBCVal),
      fs.appsEquiv κ ts →
      evalShrPlaceFieldList κ (evalTyAppPreds κ) ts q p sfs γt us 64 ⊣⊢@{IProp GF}
        fs.shrPlaceList γt q p sfs us
  | .nil, [], [], [], _ => by rw [evalShrPlaceFieldList.eq_1]; exact .rfl
  | .nil, [], [], _ :: _, _ | .nil, [], _ :: _, [], _ | .nil, [], _ :: _, _ :: _, _ => by
    dsimp only [shrPlaceList]; unfold evalShrPlaceFieldList; exact .rfl
  | .cons _ _, [], _, _, h | .nil, _ :: _, _, _, h => False.elim h
  | .cons _ _, _ :: _, [], _, _ | .cons _ _, _ :: _, _ :: _, [], _ => by
    dsimp only [shrPlaceList]; unfold evalShrPlaceFieldList; exact .rfl
  | .cons H rest, t :: ts, f :: sfs', u :: us', ⟨heq, hrest⟩ => by
    rw [evalShrPlaceFieldList.eq_2]; dsimp only [shrPlaceList]
    have h1 : (evalTyAppPreds κ t).shrPlace γt q (placeOffset p f.1) u ⊣⊢@{IProp GF}
        H.semInterp.shrPlace γt q (placeOffset p f.1) u :=
      (heq.shrPlace_iff γt q (placeOffset p f.1) u).symm
    have h2 := rest.evalShrPlaceFieldList_iff_shrPlaceList κ q p γt ts sfs' us' hrest
    isplit <;> iintro ⟨H1, H2⟩ <;> isplitl [H1]
    · iapply h1.mp; rw [evalTyAppPreds_shrPlace]; iexact H1
    · iapply h2.mp; iexact H2
    · rw [← evalTyAppPreds_shrPlace]; iapply h1.mpr; iexact H1
    · iapply h2.mpr; iexact H2

theorem evalOwnNoAddrList_iff_ownNoAddrList (κ : InstCtx T GF pc SemCtx.empty)
    (γt : LLBCThreadId) :
    ∀ (fs : FieldHiList T GF Eff pc) (ts : List TyApp) (vs : List LLBCVal),
      fs.appsEquiv κ ts →
      evalOwnNoAddrList κ (evalTyAppPreds κ) ts γt vs 64 ⊣⊢@{IProp GF}
        fs.ownNoAddrList γt vs
  | .nil, [], [], _ => by rw [evalOwnNoAddrList.eq_1]; exact .rfl
  | .nil, [], _ :: _, _ | .cons _ _, _ :: _, [], _ => by
    dsimp only [ownNoAddrList]; unfold evalOwnNoAddrList; exact .rfl
  | .cons _ _, [], _, h | .nil, _ :: _, _, h => False.elim h
  | .cons H rest, t :: ts, v :: vs', ⟨heq, hrest⟩ => by
    rw [evalOwnNoAddrList.eq_2]; dsimp only [ownNoAddrList]
    have h1 : (evalTyAppPreds κ t).ownNoAddr γt v ⊣⊢@{IProp GF} H.semInterp.ownNoAddr γt v :=
      (heq.ownNoAddr_iff γt v).symm
    have h2 := rest.evalOwnNoAddrList_iff_ownNoAddrList κ γt ts vs' hrest
    isplit <;> iintro ⟨H1, H2⟩ <;> isplitl [H1]
    · iapply h1.mp; rw [evalTyAppPreds_ownNoAddr]; iexact H1
    · iapply h2.mp; iexact H2
    · rw [← evalTyAppPreds_ownNoAddr]; iapply h1.mpr; iexact H1
    · iapply h2.mpr; iexact H2

theorem unshareMaskFieldList_sub (κ : InstCtx T GF pc SemCtx.empty) :
    ∀ (fs : FieldHiList T GF Eff pc) (ts : List TyApp) (us : List LLBCVal),
      fs.appsMaskSub κ ts →
      unshareMaskFieldList κ SemCtxShareWf.empty ts us 64 ⊆ fs.unshareMaskList us
  | .nil, [], us, _ => by cases us <;> unfold unshareMaskFieldList <;> exact LawfulSet.empty_subset
  | .cons _ _, [], _, h | .nil, _ :: _, _, h => False.elim h
  | .cons _ _, _ :: _, [], _ => by unfold unshareMaskFieldList; exact LawfulSet.empty_subset
  | .cons H rest, t :: ts, u :: us, ⟨hsub, hrest⟩ => by
    rw [unshareMaskFieldList.eq_1]; dsimp only [unshareMaskList]
    exact fun x hx => by
      rcases (LawfulSet.mem_union).mp hx with hx | hx
      · exact (LawfulSet.mem_union).mpr (Or.inl (hsub u x hx))
      · exact (LawfulSet.mem_union).mpr (Or.inr (rest.unshareMaskFieldList_sub κ ts us hrest x hx))

theorem witness_ownRelList : ∀ (fs : FieldHiList T GF Eff pc),
    fs.AllPureWitness → ∀ γt : LLBCThreadId,
      ∃ (a : fs.HiTy) (vs : List LLBCVal), ⊢@{IProp GF} fs.ownRelList γt a vs
  | .nil, _, _ => ⟨(), [], by dsimp only [ownRelList]; itrivial⟩
  | .cons _ rest, ⟨hw0, hrest⟩, γt => by
    obtain ⟨a0, v0, h0⟩ := (hw0 γt).1
    obtain ⟨ar, vs, hr⟩ := witness_ownRelList rest hrest γt
    refine ⟨(a0, ar), v0 :: vs, ?_⟩
    dsimp only [ownRelList]; isplitl []
    · iapply h0
    · iapply hr

theorem witness_hiOwnValList : ∀ (fs : FieldHiList T GF Eff pc),
    fs.AllPureWitness → ∀ γt : LLBCThreadId,
      ∃ (a : fs.HiTy) (mvs : List MrValue), ⊢@{IProp GF} fs.hiOwnValList γt a mvs
  | .nil, _, _ => ⟨(), [], by dsimp only [hiOwnValList]; itrivial⟩
  | .cons _ rest, ⟨hw0, hrest⟩, γt => by
    obtain ⟨a0, mv0, h0⟩ := (hw0 γt).2
    obtain ⟨ar, mvs, hr⟩ := witness_hiOwnValList rest hrest γt
    refine ⟨(a0, ar), mv0 :: mvs, ?_⟩
    dsimp only [hiOwnValList]; isplitl []
    · iapply h0
    · iapply hr

private theorem sa_persistent_of_sep_witness {GF : BundledGFunctors} {P Q : IProp GF}
    (hQ : ⊢@{IProp GF} Q) (hp : Persistent (PROP := IProp GF) iprop(P ∗ Q)) :
    Persistent (PROP := IProp GF) P := by
  constructor
  have h1 : P ⊢@{IProp GF} iprop(P ∗ Q) := by
    iintro HP; isplitl [HP]; · iexact HP
    · iapply hQ
  have h2 : iprop(<pers> (P ∗ Q)) ⊢@{IProp GF} iprop(<pers> P) :=
    BI.persistently_mono (by iintro ⟨HP, _⟩; iexact HP)
  exact h1.trans (hp.persistent.trans h2)

private theorem sa_timeless_of_sep_witness {GF : BundledGFunctors} {P Q : IProp GF}
    (hQ : ⊢@{IProp GF} Q) (ht : Timeless (PROP := IProp GF) iprop(P ∗ Q)) :
    Timeless (PROP := IProp GF) P := by
  constructor
  have h1 : iprop(▷ P) ⊢@{IProp GF} iprop(▷ (P ∗ Q)) := by
    iintro HP; inext; isplitl [HP]; · iexact HP
    · iapply hQ
  have h2 : iprop(◇ (P ∗ Q)) ⊢@{IProp GF} iprop(◇ P) :=
    BI.except0_mono (by iintro ⟨HP, _⟩; iexact HP)
  exact h1.trans (ht.timeless.trans h2)

private theorem sa_persistent_comm {GF : BundledGFunctors} {P Q : IProp GF}
    (hp : Persistent (PROP := IProp GF) iprop(P ∗ Q)) :
    Persistent (PROP := IProp GF) iprop(Q ∗ P) :=
  ⟨BI.sep_comm.1.trans (hp.persistent.trans (BI.persistently_mono BI.sep_comm.2))⟩

private theorem sa_timeless_comm {GF : BundledGFunctors} {P Q : IProp GF}
    (ht : Timeless (PROP := IProp GF) iprop(P ∗ Q)) :
    Timeless (PROP := IProp GF) iprop(Q ∗ P) :=
  ⟨(later_mono BI.sep_comm.mpr).trans (ht.timeless.trans (BI.except0_mono BI.sep_comm.mp))⟩

theorem allCopyProp_of_list_laws : ∀ (fs : FieldHiList T GF Eff pc),
    fs.AllPureWitness →
    (∀ γt a vs, Persistent (PROP := IProp GF) (fs.ownRelList γt a vs)) →
    (∀ γt a vs, Timeless (PROP := IProp GF) (fs.ownRelList γt a vs)) →
    (∀ γt a vs, fs.ownRelList γt a vs ⊢@{IProp GF} ⌜vs.all LLBCVal.isDeepFreezeVal = true⌝) →
    (∀ γt a mvs, Persistent (PROP := IProp GF) (fs.hiOwnValList γt a mvs)) →
    (∀ γt a mvs, Timeless (PROP := IProp GF) (fs.hiOwnValList γt a mvs)) →
    fs.allCopyProp
  | .nil, _, _, _, _, _, _ => trivial
  | .cons H rest, ⟨hw0, hrest⟩, hpo, hto, hdf, hpm, htm => by
    have hcH : HiCopy H := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro γt a v
        obtain ⟨ar, vs, hr⟩ := witness_ownRelList rest hrest γt
        exact sa_persistent_of_sep_witness hr (hpo γt (a, ar) (v :: vs))
      · intro γt a v
        obtain ⟨ar, vs, hr⟩ := witness_ownRelList rest hrest γt
        exact sa_timeless_of_sep_witness hr (hto γt (a, ar) (v :: vs))
      · intro γt a mv
        obtain ⟨ar, mvs, hr⟩ := witness_hiOwnValList rest hrest γt
        exact sa_persistent_of_sep_witness hr (hpm γt (a, ar) (mv :: mvs))
      · intro γt a mv
        obtain ⟨ar, mvs, hr⟩ := witness_hiOwnValList rest hrest γt
        exact sa_timeless_of_sep_witness hr (htm γt (a, ar) (mv :: mvs))
      · intro γt a v
        obtain ⟨ar, vs, hr⟩ := witness_ownRelList rest hrest γt
        iintro Hh
        ihave %hall := hdf γt (a, ar) (v :: vs) $$ [Hh]
        · dsimp only [ownRelList]; isplitl [Hh]; · iexact Hh
          · iapply hr
        ipureintro; simp only [List.all_cons, Bool.and_eq_true] at hall; exact hall.1
    have hcrest : rest.allCopyProp := by
      refine allCopyProp_of_list_laws rest hrest ?_ ?_ ?_ ?_ ?_
      · intro γt ar vs
        obtain ⟨a0, v0, h0⟩ := (hw0 γt).1
        exact sa_persistent_of_sep_witness h0 (sa_persistent_comm (hpo γt (a0, ar) (v0 :: vs)))
      · intro γt ar vs
        obtain ⟨a0, v0, h0⟩ := (hw0 γt).1
        exact sa_timeless_of_sep_witness h0 (sa_timeless_comm (hto γt (a0, ar) (v0 :: vs)))
      · intro γt ar vs
        obtain ⟨a0, v0, h0⟩ := (hw0 γt).1
        iintro Ht
        ihave %hall := hdf γt (a0, ar) (v0 :: vs) $$ [Ht]
        · dsimp only [ownRelList]; isplitr [Ht]; · iapply h0
          · iexact Ht
        ipureintro; simp only [List.all_cons, Bool.and_eq_true] at hall; exact hall.2
      · intro γt ar mvs
        obtain ⟨a0, mv0, h0⟩ := (hw0 γt).2
        exact sa_persistent_of_sep_witness h0 (sa_persistent_comm (hpm γt (a0, ar) (mv0 :: mvs)))
      · intro γt ar mvs
        obtain ⟨a0, mv0, h0⟩ := (hw0 γt).2
        exact sa_timeless_of_sep_witness h0 (sa_timeless_comm (htm γt (a0, ar) (mv0 :: mvs)))
    dsimp only [allCopyProp]; exact ⟨hcH, hcrest⟩

end FieldHiList

end FieldHiListSection

/-! ## Section 3: Heterogeneous Tuple, Pair, & Struct Combinators -/

section TupleAndStructSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Canonical `ResolvedTy` for sized MiniRust tuple/struct `.Tuple sizedFields head none`. -/
def tupleResolvedTy (fs : FieldHiList T GF Eff pc)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout) : ResolvedTy where
  ty := .Tuple sizedFields head none
  pointee := {
    layout := .Sized head.headSizeAndAlign.1 head.headSizeAndAlign.2
    inhabited := true
    unsafe_cells := .Sized []
    freeze := fs.allFreeze
    unpin := true
  }

theorem tupleResolvedTy_wf (fs : FieldHiList T GF Eff pc)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hwf : (Ty.Tuple sizedFields head none).Wf T pc.env.prog) :
    LLBC.Poly.ResolvedTyWf T pc.env.prog (tupleResolvedTy fs sizedFields head) := by
  have hvsz := sa_validSize_of_tyWf hwf (ty := .Tuple sizedFields head none) rfl
  have hcells : UnsafeCellStrategy.checkCells [] head.headSizeAndAlign.1 = .ok () := by
    have hle : Size.ZERO ≤ head.headSizeAndAlign.1 := by
      cases head.headSizeAndAlign.1; exact Nat.zero_le _
    simp [UnsafeCellStrategy.checkCells, ensureWfPure, hle]
  refine ⟨hwf, rfl, ?_, trivial⟩
  have hvsz' : Target.validSize T head.headSizeAndAlign.1 = true := hvsz
  unfold PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf ensureWfPure
  dsimp only [tupleResolvedTy]
  simp only [hvsz', Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
  exact hcells

def tupleOwnPlace (pc : ProgCtx T) (fs : FieldHiList T GF Eff pc)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (γt : LLBCThreadId) (p : MrPlace) : LLBCVal → IProp GF
  | .bot => live_place_pts_uninit T pc.env p (.own 1) (.Tuple sizedFields head none)
  | .loanMut ℓ | .loanShr ℓ _ => iprop(ℓ ↦addr p)
  | .tuple vs =>
    iprop(∃ id off, place_meta T p (.Tuple sizedFields head none) id off ∗
      fs.ownPlaceList γt p sizedFields vs ∗
      ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
        ∃ padBs : List LLBC.ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
  | _ => iprop(⌜False⌝)

def tupleShrPlace (pc : ProgCtx T) (fs : FieldHiList T GF Eff pc)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) : LLBCVal → IProp GF
  | .tuple us =>
    iprop(∃ id off, place_meta T p (.Tuple sizedFields head none) id off ∗
      fs.shrPlaceList γt q p sizedFields us ∗
      ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
        ∃ padBs : List LLBC.ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q) padBs))
  | _ => iprop(⌜False⌝)

def tupleOwnNoAddr (fs : FieldHiList T GF Eff pc) (γt : LLBCThreadId) : LLBCVal → IProp GF
  | .tuple vs => fs.ownNoAddrList γt vs
  | _ => iprop(⌜False⌝)

def tupleConcretizes (fs : FieldHiList T GF Eff pc) (v : LLBCVal) (mv : MrValue) : IProp GF :=
  match v, mv with
  | .tuple vs, .Tuple mvs => fs.concretizesList vs mvs
  | _, _ => iprop(⌜False⌝)

private theorem tupleShrPlace_fractional (pc : ProgCtx T) (fs : FieldHiList T GF Eff pc)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (γt : LLBCThreadId) (p : MrPlace) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => tupleShrPlace pc fs sizedFields head γt q p u) := by
  cases u with
  | tuple us =>
    let gs := tuplePaddingGaps T head sizedFields
    let hfg := sa_meta_gaps_fractional (T := T) (GF := GF) p (.Tuple sizedFields head none) gs
    let hff := fs.shrPlaceList_fractional γt p sizedFields us
    constructor; intro q₁ q₂; dsimp only [tupleShrPlace]; isplit
    · iintro ⟨%id, %off, #Hm, Hfs, Hgs⟩
      icases (hff.fractional q₁ q₂).mp $$ Hfs with ⟨Hf1, Hf2⟩
      icases (hfg.fractional q₁ q₂).mp $$ [Hgs] with ⟨⟨%i1, %o1, #Hm1, Hg1⟩, ⟨%i2, %o2, #Hm2, Hg2⟩⟩
      · iexists id, off; iframe Hm Hgs
      isplitl [Hf1 Hg1]
      · iexists i1, o1; iframe Hm1 Hf1 Hg1
      · iexists i2, o2; iframe Hm2 Hf2 Hg2
    · iintro ⟨⟨%i1, %o1, #Hm1, Hf1, Hg1⟩, ⟨%i2, %o2, #Hm2, Hf2, Hg2⟩⟩
      icases (hfg.fractional q₁ q₂).mpr $$ [Hg1 Hg2] with ⟨%id, %off, #Hm, Hgs⟩
      · isplitl [Hg1]; · { iexists i1, o1; iframe Hm1 Hg1 }
        · iexists i2, o2; iframe Hm2 Hg2
      ihave %heq := place_meta_agree T p (.Tuple sizedFields head none) id i1 off o1 $$ Hm Hm1
      ihave %heq2 := place_meta_agree T p (.Tuple sizedFields head none) id i2 off o2 $$ Hm Hm2
      obtain ⟨rfl, rfl⟩ := heq; obtain ⟨rfl, rfl⟩ := heq2
      iexists id, off; isplitr; · iexact Hm
      isplitl [Hf1 Hf2]
      · iapply (hff.fractional q₁ q₂).mpr; iframe Hf1 Hf2
      · iexact Hgs
  | _ => dsimp only [tupleShrPlace]; exact sa_fractional_false

theorem sa_tupleFieldsAligned_to_forall (T : Type) [Target T]
    (p : MrPlace) (sfs : List (Offset × Ty))
    (h : tupleFieldsAligned T p sfs = true) :
    ∀ f ∈ sfs, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true := by
  intro f hf fsz fal hlay
  have hall := List.all_eq_true.mp h f hf
  rw [hlay] at hall; exact hall

theorem sa_noOuterLoan_list_of_tuple {vs : List LLBCVal}
    (hno : (LLBCVal.tuple vs).hasOuterLoan = false) :
    vs.all (fun x => !x.hasOuterLoan) = true := by
  rw [LLBCVal.hasOuterLoan_tuple] at hno
  rw [List.all_eq_true]; intro x hx
  cases hx_eq : x.hasOuterLoan
  · rfl
  · exfalso
    have hany : vs.any LLBCVal.hasOuterLoan = true := List.any_eq_true.mpr ⟨x, hx, hx_eq⟩
    rw [hany] at hno; cases hno

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
theorem sa_tupleFieldsAligned_of_meta (_pc : ProgCtx T) (p : MrPlace)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) (id : AllocId) (off : Offset) :
    place_meta T p (.Tuple sizedFields head none) id off ⊢@{IProp GF}
      ⌜tupleFieldsAligned T p sizedFields = true⌝ := by
  iintro #Hm
  icases place_meta_layout_size T p (.Tuple sizedFields head none) id off $$ Hm with
    ⟨⟨%sz', %al', %⟨hlay', hal'⟩⟩, _⟩
  have hlay0 : (Ty.Tuple sizedFields head none).layout? T =
      some (.Sized head.headSizeAndAlign.1 head.headSizeAndAlign.2) := rfl
  rw [hlay0] at hlay'; injection hlay' with hszal; injection hszal with _ hal_eq
  rw [← hal_eq] at hal'
  ipureintro; exact tupleFieldsAligned_of_nonPacked T p sizedFields head hnp hal'

private theorem tupleSem_send_of_iff {pc : ProgCtx T} {fs : FieldHiList T GF Eff pc}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout} {I : SemTyInterp T GF pc}
    (hown : ∀ γt p v, I.ownPlace γt p v ⊣⊢@{IProp GF} tupleOwnPlace pc fs sizedFields head γt p v)
    (hona : ∀ γt v, I.ownNoAddr γt v ⊣⊢@{IProp GF} tupleOwnNoAddr fs γt v)
    [fs.AllSemSend] : IsSemSend I := by
  constructor
  · intro γt₁ γt₂ p v; refine (hown γt₁ p v).1.trans (BI.Entails.trans ?_ (hown γt₂ p v).2)
    cases v <;> dsimp only [tupleOwnPlace] <;> try exact .rfl
    iintro ⟨%id, %off, #Hm, Hfl, Hgs⟩; iexists id, off; isplitr; · iexact Hm
    isplitr [Hgs]; · { iapply fs.ownPlaceList_send γt₁ γt₂ p sizedFields _ $$ Hfl }
    · iexact Hgs
  · intro γt₁ γt₂ v; refine (hona γt₁ v).1.trans (BI.Entails.trans ?_ (hona γt₂ v).2)
    cases v <;> dsimp only [tupleOwnNoAddr] <;> try exact .rfl
    exact fs.ownNoAddrList_send γt₁ γt₂ _

private theorem tupleSem_sync_of_iff {pc : ProgCtx T} {fs : FieldHiList T GF Eff pc}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout} {I : SemTyInterp T GF pc}
    (hshr : ∀ γt q p u, I.shrPlace γt q p u ⊣⊢@{IProp GF} tupleShrPlace pc fs sizedFields head γt q p u)
    [fs.AllSemSync] : IsSemSync I := by
  intro γt₁ γt₂ q p u; refine (hshr γt₁ q p u).1.trans (BI.Entails.trans ?_ (hshr γt₂ q p u).2)
  cases u <;> dsimp only [tupleShrPlace] <;> try exact .rfl
  iintro ⟨%id, %off, #Hm, Hsl, Hgs⟩; iexists id, off; isplitr; · iexact Hm
  isplitr [Hgs]; · { iapply fs.shrPlaceList_sync γt₁ γt₂ q p sizedFields _ $$ Hsl }
  · iexact Hgs

/-- Direct Layer-3 `SemTyInterp` for non-packed sized tuples/structs over `FieldHiList`. -/
def tupleSemTyInterp (pc : ProgCtx T) (fs : FieldHiList T GF Eff pc)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hwf : (Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = fs.tys)
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) :
    SemTyInterp T GF pc where
  resolvedTy := tupleResolvedTy fs sizedFields head
  tyWf := tupleResolvedTy_wf fs sizedFields head hwf
  isCycleStub_false := rfl
  concretizes := tupleConcretizes fs
  ownNoAddr := tupleOwnNoAddr fs
  ownPlace := tupleOwnPlace pc fs sizedFields head
  shrPlace := tupleShrPlace pc fs sizedFields head
  unshareMask := fun v_sh => match v_sh with | .tuple us => fs.unshareMaskList us | _ => ∅
  unshareMask_sub := fun v_sh => by
    cases v_sh with
    | tuple us => exact fs.unshareMaskList_sub us
    | _ => exact LawfulSet.empty_subset
  shareSteps := fun _ => 0
  unshareSteps := fun _ => 0
  concretizes_persistent v mv := by
    cases v <;> cases mv <;> dsimp only [tupleConcretizes] <;>
      first | exact fs.concretizesList_persistent _ _ | infer_instance
  concretizes_valid v mv := by
    cases v <;> cases mv <;> dsimp only [tupleConcretizes]
    case tuple.Tuple vs mvs =>
      dsimp only [tupleResolvedTy]; simp only [val_valid]
      iintro Hc
      icases fs.concretizesList_valid sizedFields vs mvs htys $$ Hc with ⟨%hlen, Hval⟩
      isplitr
      · ipureintro; simp [SpecList.len, hlen]
      · iexact Hval
    all_goals exact sa_false_entails
  ownPlace_bot _ _ _ := .rfl
  ownPlace_loanMut _ _ _ := .rfl
  ownPlace_loanShr _ _ _ _ := .rfl
  ownPlace_iff_ownVal γt p v _ hno hbot huc hfr := by
    cases v with
    | bot => simp at hbot
    | loanMut _ | loanShr _ _ => simp [LLBCVal.hasOuterLoan] at hno
    | tuple vs =>
      have hno' := sa_noOuterLoan_list_of_tuple hno
      simp only [LLBCVal.hasNoBot_tuple] at hbot
      have huc' := sa_hasNoOuterUnsafeCell_tuple_all huc
      have hfr' : fs.allFreeze = true ∨ vs.all LLBCVal.hasNoOuterAdt = true :=
        hfr.elim Or.inl (fun h => Or.inr (sa_hasNoOuterAdt_tuple_all h))
      have hflay : ∀ f ∈ sizedFields, ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal) := by
        intro f hf; obtain ⟨hfw, _⟩ := Ty.wf_tuple_none T pc.env.prog sizedFields head hwf
        obtain ⟨_, sz, al, hlay, _⟩ := hfw f hf; exact ⟨sz, al, hlay⟩
      have hiff_list := fs.ownPlaceList_iff_ownVal γt p sizedFields vs htys hflay hno' hbot huc' hfr'
      dsimp only [tupleOwnPlace, tupleConcretizes, tupleOwnNoAddr, tupleResolvedTy]; isplit
      · iintro ⟨%id, %off, #Hm, Hfl, Hgs⟩
        icases sa_tupleFieldsAligned_of_meta pc p sizedFields head hnp id off $$ Hm with %halign
        have haligned := sa_tupleFieldsAligned_to_forall T p sizedFields halign
        icases hiff_list.mp $$ Hfl with ⟨%mvs, Hpts_list, Hc, Hna⟩
        haveI := fs.concretizesList_persistent vs mvs
        icases Hc with #Hc'
        ihave %hlen := BigSepL2.bigSepL2_length $$ Hpts_list
        iexists (.Tuple mvs)
        isplitl [Hpts_list Hgs]
        · iapply (live_place_pts_tuple_split pc.env p (.own 1) mvs sizedFields head hwf haligned).mpr
          iexists id, off; isplitr; · iexact Hm
          isplitr; · { ipureintro; exact hlen.symm }
          iframe Hpts_list Hgs
        · isplitr [Hna]
          · iexact Hc'
          · iexact Hna
      · iintro ⟨%mv, Hpts, Hc, Hna⟩
        cases mv with
        | Tuple mvs =>
          ihave %hal := live_place_pts_tuple_aligned pc.env p (.own 1) (.Tuple mvs) sizedFields head $$ Hpts
          have haligned := sa_tupleFieldsAligned_to_forall T p sizedFields
            (tupleFieldsAligned_of_nonPacked T p sizedFields head hnp hal)
          icases (live_place_pts_tuple_split pc.env p (.own 1) mvs sizedFields head hwf haligned).mp $$
              Hpts with ⟨%id, %off, #Hm, %hlen, Hpts_list, Hgs⟩
          iexists id, off; isplitr; · iexact Hm
          isplitr [Hgs]
          · iapply hiff_list.mpr; iexists mvs; iframe Hpts_list Hc Hna
          · iexact Hgs
        | _ => icases Hc with %hf; cases hf
    | _ =>
      dsimp only [tupleOwnPlace, tupleConcretizes, tupleOwnNoAddr]; isplit
      · iintro %hf; cases hf
      · iintro ⟨%mv, _, Hc, _⟩; cases mv <;> (icases Hc with %hf; cases hf)
  shrPlace_fractional := tupleShrPlace_fractional pc fs sizedFields head
  share_keyed γt p v E F hno hbot := by
    cases v with
    | bot => simp at hbot
    | loanMut _ | loanShr _ _ => simp at hno
    | tuple vs =>
      simp only [LLBCVal.hasNoLoans_tuple, LLBCVal.hasNoBot_tuple] at hno hbot
      dsimp only [tupleOwnPlace, tupleShrPlace, step_fupdN]
      iintro ⟨⟨%id, %off, #Hm, Hfl, Hgs⟩, Hpool⟩
      imod (fs.semShareList γt p E sizedFields vs F hno hbot) $$ [Hfl Hpool] with
        ⟨%us, %hfa, Hsh_list, Hpool'⟩
      · iframe Hfl Hpool
      imodintro; iexists (.tuple us); isplitr; · ipureintro; exact .tuple hfa
      isplitr [Hpool']
      · iexists id, off; isplitr; · iexact Hm
        iframe Hsh_list Hgs
      · iexact Hpool'
    | _ => dsimp only [tupleOwnPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf
  unshare_keyed γt p u E F hmask := by
    cases u with
    | tuple us =>
      dsimp only [tupleShrPlace, tupleOwnPlace, step_fupdN] at hmask ⊢
      iintro ⟨⟨%id, %off, #Hm, Hsl, Hgs⟩, Hpool⟩
      imod (fs.semUnshareList γt p E sizedFields us F hmask) $$ [Hsl Hpool] with
        ⟨%vs', %hfa, Hown_list, Hpool'⟩
      · iframe Hsl Hpool
      imodintro; iexists (.tuple vs'); isplitr; · ipureintro; exact .tuple hfa
      isplitr [Hpool']
      · iexists id, off; isplitr; · iexact Hm
        iframe Hown_list Hgs
      · iexact Hpool'
    | _ => dsimp only [tupleShrPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf

theorem tupleSemTyInterp_send (pc : ProgCtx T) (fs : FieldHiList T GF Eff pc)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hwf : (Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = fs.tys)
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) [fs.AllSemSend] :
    IsSemSend (tupleSemTyInterp pc fs sizedFields head hwf htys hnp) :=
  tupleSem_send_of_iff (fun _ _ _ => .rfl) (fun _ _ => .rfl)

theorem tupleSemTyInterp_sync (pc : ProgCtx T) (fs : FieldHiList T GF Eff pc)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hwf : (Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = fs.tys)
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) [fs.AllSemSync] :
    IsSemSync (tupleSemTyInterp pc fs sizedFields head hwf htys hnp) :=
  tupleSem_sync_of_iff (fun _ _ _ _ => .rfl)

/-- Bridge interface packaging any Layer-3 `tupleSem : SemTyInterp T GF pc`
    (direct `tupleSemTyInterp` or `evalPolyTySem` on `.Struct`) over `fs : FieldHiList`. -/
structure TupleSemBridge (pc : ProgCtx T) (fs : FieldHiList T GF Eff pc)
    (tupleSem : SemTyInterp T GF pc) : Type where
  sizedFields : List (Offset × Ty)
  head : TupleHeadLayout
  ty_eq : tupleSem.resolvedTy.ty = .Tuple sizedFields head none
  fields_tys_eq : sizedFields.map (·.2) = fs.tys
  fields_layout : ∀ f ∈ sizedFields, ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal)
  nonPacked : NonPackedTy T (.Tuple sizedFields head none) = true
  zeroShareSteps : ∀ v, tupleSem.shareSteps v = 0 ∧ tupleSem.unshareSteps v = 0
  ownPlace_iff : ∀ γt p v,
    tupleSem.ownPlace γt p v ⊣⊢@{IProp GF} tupleOwnPlace pc fs sizedFields head γt p v
  shrPlace_iff : ∀ γt q p u,
    tupleSem.shrPlace γt q p u ⊣⊢@{IProp GF} tupleShrPlace pc fs sizedFields head γt q p u
  unshareMask_tuple_sub : ∀ us, tupleSem.unshareMask (.tuple us) ⊆ fs.unshareMaskList us
  send_of_fields : fs.AllSemSend → IsSemSend tupleSem
  sync_of_fields : fs.AllSemSync → IsSemSync tupleSem

private theorem tupleFields_layout_of_wf (prog : Program)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hwf : (Ty.Tuple sizedFields head none).Wf T prog) :
    ∀ f ∈ sizedFields, ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal) := by
  intro f hf
  obtain ⟨hfw, _⟩ := Ty.wf_tuple_none T prog sizedFields head hwf
  obtain ⟨_, sz, al, hlay, _⟩ := hfw f hf
  exact ⟨sz, al, hlay⟩

theorem TupleSemBridge.shrPlace_split_timeless {fs : FieldHiList T GF Eff pc}
    {tupleSem : SemTyInterp T GF pc} (br : TupleSemBridge pc fs tupleSem)
    [fs.AllSync] (p : MrPlace) (u : LLBCVal) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, tupleSem.shrPlace γt q p u ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  cases u with
  | tuple us =>
    obtain ⟨Sf, Cf, hPf, hFf, hTf, hEqf⟩ := fs.shrPlaceList_split_timeless p br.sizedFields us
    let gs := tuplePaddingGaps T br.head br.sizedFields
    let gapPred : AllocId → Offset → Qp → (Offset × Size) → IProp GF := fun id off q g =>
      iprop(∃ padBs : List LLBC.ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
        live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q) padBs)
    let GapCore : Qp → IProp GF := fun q => iprop(∃ id off,
      place_meta T p (.Tuple br.sizedFields br.head none) id off ∗
      [∗list] g ∈ gs, gapPred id off q g)
    have hFg : Fractional (PROP := IProp GF) GapCore :=
      sa_meta_gaps_fractional p (.Tuple br.sizedFields br.head none) gs
    have hTg : ∀ q, Timeless (PROP := IProp GF) (GapCore q) := fun q => by
      dsimp only [GapCore]
      haveI : ∀ (id : AllocId) (off : Offset), Timeless (PROP := IProp GF) ([∗list] g ∈ gs, gapPred id off q g) :=
        fun id off => sa_bigSepL_timeless (gapPred id off q) (fun _ => inferInstance) gs
      infer_instance
    refine ⟨Sf, fun q => iprop(GapCore q ∗ Cf q), hPf, inferInstance, fun q => inferInstance, fun γt q => ?_⟩
    refine (br.shrPlace_iff γt q p (.tuple us)).trans ?_
    dsimp only [tupleShrPlace, GapCore]; isplit
    · iintro ⟨%id, %off, #Hm, Hfl, Hgs⟩
      icases (hEqf γt q).mp $$ Hfl with ⟨#HSf, HCf⟩
      isplitl []; · iexact HSf
      isplitr [HCf]; · { iexists id, off; iframe Hm Hgs }
      · iexact HCf
    · iintro ⟨#HSf, ⟨%id, %off, #Hm, Hgs⟩, HCf⟩
      iexists id, off; isplitr; · iexact Hm
      isplitl [HCf]; · { iapply (hEqf γt q).mpr; iframe HSf HCf }
      · iexact Hgs
  | _ =>
    exact sa_split_timeless_false _ fun γt q =>
      (br.shrPlace_iff γt q p _).1.trans (by dsimp only [tupleShrPlace]; exact .rfl)

def tupleSemBridge_direct (pc : ProgCtx T) (fs : FieldHiList T GF Eff pc)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hwf : (Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = fs.tys)
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) :
    TupleSemBridge pc fs (tupleSemTyInterp pc fs sizedFields head hwf htys hnp) where
  sizedFields := sizedFields
  head := head
  ty_eq := rfl
  fields_tys_eq := htys
  fields_layout := tupleFields_layout_of_wf pc.env.prog sizedFields head hwf
  nonPacked := hnp
  zeroShareSteps _ := ⟨rfl, rfl⟩
  ownPlace_iff _ _ _ := .rfl
  shrPlace_iff _ _ _ _ := .rfl
  unshareMask_tuple_sub _ := CoPset.subseteq_refl
  send_of_fields _hs := tupleSemTyInterp_send pc fs sizedFields head hwf htys hnp
  sync_of_fields _hs := tupleSemTyInterp_sync pc fs sizedFields head hwf htys hnp

def polyAdtSubApps (pc : ProgCtx T) (κ : InstCtx T GF pc SemCtx.empty)
    (adt : PolyAdtDecl) (tArgs : List PolyTyId) : List TyApp :=
  mkAdtSubApps pc.bundle adt tArgs ((List.range κ.tyArgs.length).map .base)
    κ.constArgs ((List.range κ.traitArgs.length).map .clause)

def polyAdtSubTrArgs (pc : ProgCtx T) (κ : InstCtx T GF pc SemCtx.empty)
    (trArgs' : List TraitRefId) (rTraits' : List ResolvedTraitRef) : List (TraitArg TyApp) :=
  buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map .base)
    κ.constArgs ((List.range κ.traitArgs.length).map .clause) trArgs' rTraits'

noncomputable def tupleSemBridge_of_polyStruct
    (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc SemCtx.empty)
    (hz : κ.ShareStepsZero)
    {structPty : PolyTyId} {rty : ResolvedTy} {declId : Nat}
    {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout}
    (hres : κ.resolvePoly? structPty false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle structPty = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields)
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (htup : rty.ty = .Tuple sizedFields head none)
    (hShareable : ShareablePoly κ structPty) (fs : FieldHiList T GF Eff pc)
    (htys : sizedFields.map (·.2) = fs.tys)
    (hApps : fs.appsEquiv κ (fields.map (fun fid =>
      .poly fid (polyAdtSubApps pc κ adt tArgs) mConsts' (polyAdtSubTrArgs pc κ trArgs' rTraits'))))
    (hMask : fs.appsMaskSub κ (fields.map (fun fid =>
      .poly fid (polyAdtSubApps pc κ adt tArgs) mConsts' (polyAdtSubTrArgs pc κ trArgs' rTraits')))) :
    TupleSemBridge pc fs
      (evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
        κ hres hShareable) := by
  dsimp only [polyAdtSubApps, polyAdtSubTrArgs] at hApps hMask
  let tupSem := evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
    κ hres hShareable
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ structPty) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ structPty false 64).trans hres
  have h1w : TyApp.resolve? T pc κ (TyApp.polyWith true structPty ((List.range κ.tyArgs.length).map .base)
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
    exact hsh adt hadt hnone hnotBox hnotUC (Or.inl ⟨fields, hkind⟩)
  have hnp : NonPackedTy T (.Tuple sizedFields head none) = true := htup ▸ hnp_rty
  have hlen_eq : sizedFields.length = fs.len := by
    have := congrArg List.length htys
    simpa [FieldHiList.tys] using this
  have hlen_fields : fields.length = sizedFields.length := by
    have := fs.appsEquiv_length κ _ hApps
    simp only [List.length_map] at this; omega
  have hwf_tup : (Ty.Tuple sizedFields head none).Wf T pc.env.prog := htup ▸ tupSem.tyWf.ty_wf
  have hown : ∀ γt p v, tupSem.ownPlace γt p v ⊣⊢@{IProp GF} tupleOwnPlace pc fs sizedFields head γt p v := by
    intro γt p v; change ownValPlace κ γt p structPty v ⊣⊢@{IProp GF} tupleOwnPlace pc fs sizedFields head γt p v
    cases v with
    | bot =>
      rw [ownValPlace_bot κ hres hgp γt p]; dsimp only [tupleOwnPlace]; rw [htup]; exact .rfl
    | loanMut ℓ =>
      rw [ownValPlace_loanMut κ hres hgp γt p ℓ]; exact .rfl
    | loanShr ℓ s =>
      rw [ownValPlace_loanShr κ hres hgp γt p ℓ s]; exact .rfl
    | tuple vs =>
      dsimp only [tupleOwnPlace]
      by_cases hvs : vs.length = sizedFields.length
      · have hlen_pair : vs.length = sizedFields.length ∧ vs.length = fields.length :=
          ⟨hvs, hvs.trans hlen_fields.symm⟩
        by_cases hal : tupleFieldsAligned T p sizedFields = true
        · unfold ownValPlace TyApp.ofPoly
          rw [evalTyAppPreds_poly_ownPlace_struct_aligned κ h1 hrl htrs hgp hadt hkind hct hnone
            hnotBox hnotUC htup γt p vs hlen_pair hal, htup]
          have hfl := fs.evalOwnPlaceFieldList_iff_ownPlaceList κ p γt _ sizedFields vs hApps
          isplit
          · iintro ⟨%id, %off, #Hm, H1, H2⟩; iexists id, off; isplitr; · iexact Hm
            isplitl [H1]; · { iapply hfl.mp; iexact H1 }
            · iexact H2
          · iintro ⟨%id, %off, #Hm, H1, H2⟩; iexists id, off; isplitr; · iexact Hm
            isplitl [H1]; · { iapply hfl.mpr; iexact H1 }
            · iexact H2
        · have hal_f : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr hal
          have heq_un : ownValPlace κ γt p structPty (.tuple vs) =
              iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
                live_place_pts T pc.env p (.own 1) (.Tuple mvs) (.Tuple sizedFields head none) ∗
                concretizesList κ 64
                  (fields.map (fun fid => .poly fid (polyAdtSubApps pc κ adt tArgs) mConsts'
                    (polyAdtSubTrArgs pc κ trArgs' rTraits'))) vs mvs ∗
                evalOwnNoAddrList κ (evalTyAppPreds κ)
                  (fields.map (fun fid => .poly fid (polyAdtSubApps pc κ adt tArgs) mConsts'
                    (polyAdtSubTrArgs pc κ trArgs' rTraits'))) γt vs 64) := by
            unfold ownValPlace TyApp.ofPoly; rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
            unfold evalOwnPlacePoly
            simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox,
              hnotUC, htup, Bool.false_eq_true, ↓reduceIte, hvs, hlen_fields, List.length_map,
              beq_self_eq_true, Bool.and_self, hal_f]; rfl
          isplit
          · rw [heq_un]
            iintro ⟨%mvs, _, Hpts, _⟩
            ihave %halp := live_place_pts_tuple_aligned pc.env p (.own 1) (.Tuple mvs) sizedFields head $$ Hpts
            have halt := tupleFieldsAligned_of_nonPacked T p sizedFields head hnp halp
            rw [halt] at hal_f; cases hal_f
          · iintro ⟨%id, %off, #Hm, _⟩
            icases sa_tupleFieldsAligned_of_meta pc p sizedFields head hnp id off $$ Hm with %halt
            rw [halt] at hal_f; cases hal_f
      · have hvs_f : (vs.length == sizedFields.length) = false := beq_false_of_ne hvs
        have heq_f : ownValPlace κ γt p structPty (.tuple vs) = iprop(⌜False⌝) := by
          unfold ownValPlace TyApp.ofPoly; rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
          unfold evalOwnPlacePoly
          simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox,
            hnotUC, htup, Bool.false_eq_true, ↓reduceIte, hvs_f, Bool.false_and]
        rw [heq_f]; isplit
        · iintro %hf; cases hf
        · iintro ⟨%id, %off, #Hm, Hfl, _⟩
          icases fs.ownPlaceList_length γt p sizedFields vs $$ Hfl with %heq_bad
          exact absurd heq_bad hvs
    | _ =>
      dsimp only [tupleOwnPlace]
      unfold ownValPlace TyApp.ofPoly; rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
      unfold evalOwnPlacePoly
      simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC, htup]
      exact .rfl
  have hshr : ∀ γt q p u, tupSem.shrPlace γt q p u ⊣⊢@{IProp GF} tupleShrPlace pc fs sizedFields head γt q p u := by
    intro γt q p u; change shrValPlace κ γt q p structPty u ⊣⊢@{IProp GF} tupleShrPlace pc fs sizedFields head γt q p u
    cases u with
    | tuple us =>
      dsimp only [tupleShrPlace]
      by_cases hus : us.length = sizedFields.length
      · have hlen_pair : us.length = sizedFields.length ∧ us.length = fields.length :=
          ⟨hus, hus.trans hlen_fields.symm⟩
        by_cases hal : tupleFieldsAligned T p sizedFields = true
        · unfold shrValPlace TyApp.ofPoly
          rw [evalTyAppPreds_poly_shrPlace_struct_aligned κ h1 hrl htrs hgp hadt hkind hct hnone
            hnotBox hnotUC htup γt q p us hlen_pair hal, htup]
          have hfl := fs.evalShrPlaceFieldList_iff_shrPlaceList κ q p γt _ sizedFields us hApps
          isplit
          · iintro ⟨%id, %off, #Hm, H1, H2⟩; iexists id, off; isplitr; · iexact Hm
            isplitl [H1]; · { iapply hfl.mp; iexact H1 }
            · iexact H2
          · iintro ⟨%id, %off, #Hm, H1, H2⟩; iexists id, off; isplitr; · iexact Hm
            isplitl [H1]; · { iapply hfl.mpr; iexact H1 }
            · iexact H2
        · have hal_f : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr hal
          unfold shrValPlace TyApp.ofPoly
          rw [evalTyAppPreds_poly_shrPlace_struct_unaligned κ h1 hrl htrs hgp hadt hkind hct hnone
            hnotBox hnotUC htup γt q p us hal_f]
          isplit
          · iintro %hf; cases hf
          · iintro ⟨%id, %off, #Hm, _⟩
            icases sa_tupleFieldsAligned_of_meta pc p sizedFields head hnp id off $$ Hm with %halt
            rw [halt] at hal_f; cases hal_f
      · have hus_f : (us.length == sizedFields.length) = false := beq_false_of_ne hus
        have heq_f : shrValPlace κ γt q p structPty (.tuple us) = iprop(⌜False⌝) := by
          unfold shrValPlace TyApp.ofPoly; rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]
          unfold evalShrPlacePoly
          simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox,
            hnotUC, htup, Bool.false_eq_true, ↓reduceIte, hus_f, Bool.false_and]
        rw [heq_f]; isplit
        · iintro %hf; cases hf
        · iintro ⟨%id, %off, #Hm, Hsl, _⟩
          icases fs.shrPlaceList_length γt q p sizedFields us $$ Hsl with %heq_bad
          exact absurd heq_bad hus
    | _ =>
      dsimp only [tupleShrPlace]
      unfold shrValPlace TyApp.ofPoly; rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]
      unfold evalShrPlacePoly
      simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC, htup]
      exact .rfl
  have hona : ∀ γt v, tupSem.ownNoAddr γt v ⊣⊢@{IProp GF} tupleOwnNoAddr fs γt v := by
    intro γt v; change ownValNoAddr κ γt structPty v ⊣⊢@{IProp GF} tupleOwnNoAddr fs γt v
    unfold ownValNoAddr TyApp.ofPoly; rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp]
    cases v with
    | bot | loanMut _ | loanShr _ _ => exact .rfl
    | tuple vs =>
      dsimp only [tupleOwnNoAddr]; rw [hadt, hct]; dsimp only; rw [hkind]; dsimp only
      rw [hnone]; simp only [hnotBox, hnotUC, htup, Bool.false_eq_true, ↓reduceIte]
      have heq_na := fs.evalOwnNoAddrList_iff_ownNoAddrList κ γt _ vs hApps
      isplit
      · iintro ⟨_, Hna⟩; iapply heq_na.mp; iexact Hna
      · iintro Hna
        ihave %heq_bad := fs.ownNoAddrList_length γt vs $$ Hna
        isplitr; · { ipureintro; exact heq_bad.trans (hlen_eq.symm.trans hlen_fields.symm) }
        · iapply heq_na.mpr; iexact Hna
    | _ =>
      dsimp only [tupleOwnNoAddr]; rw [hadt, hct]; dsimp only; rw [hkind]; dsimp only
      rw [hnone]; simp only [hnotBox, hnotUC, htup, Bool.false_eq_true, ↓reduceIte]; exact .rfl
  refine ⟨sizedFields, head, htup, htys, tupleFields_layout_of_wf pc.env.prog sizedFields head hwf_tup, hnp,
    fun v => ⟨evalPolyTySem_shareSteps_eq_zero hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty
      SemCtxShareWf.empty κ hz hres hShareable v,
      evalPolyTySem_unshareSteps_eq_zero hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty
      SemCtxShareWf.empty κ hz hres hShareable v⟩,
    hown, hshr, ?_, ?_, ?_⟩
  · intro us; change unshareMaskPoly κ SemCtxShareWf.empty structPty (.tuple us) ⊆ fs.unshareMaskList us
    unfold unshareMaskPoly TyApp.ofPoly; rw [← TyApp.polyWith_true, unshareMaskApp_polyWith]
    unfold unshareMaskPolyApp; simp only [h1w, hrl, htrs, hgp]; rw [hadt, hct]; dsimp only
    rw [hkind]; dsimp only
    split
    · rename_i hbad; rw [hnone] at hbad; cases hbad
    · simp only [hnotBox, hnotUC, htup, Bool.false_eq_true, ↓reduceIte]
      split
      · exact fs.unshareMaskFieldList_sub κ _ us hMask
      · exact LawfulSet.empty_subset
  · intro _hs; exact tupleSem_send_of_iff hown hona
  · intro _hs; exact tupleSem_sync_of_iff hshr

/-! ### `tupleHiTyRelWithSem`, `tupleHiTyRel`, `pairHiTyRel`, & `structHiTyRel` -/

def tupleHiTyRelWithSem (fs : FieldHiList T GF Eff pc) (tupleSem : SemTyInterp T GF pc)
    (br : TupleSemBridge pc fs tupleSem) : HiTyRel T GF Eff pc where
  HiTy := fs.HiTy
  ShrWit := fs.ShrWit
  inh := fs.inh
  semInterp := tupleSem
  zeroShareSteps := br.zeroShareSteps
  ownRel γt a v := match v with | .tuple vs => fs.ownRelList γt a vs | _ => iprop(⌜False⌝)
  hiOwnVal γt a mv := match mv with | .Tuple mvs => fs.hiOwnValList γt a mvs | _ => iprop(⌜False⌝)
  shrRel γt q a w u := match u with | .tuple us => fs.shrRelList γt q a w us | _ => iprop(⌜False⌝)
  ownRel_wf γt a v := by
    cases v with
    | tuple vs =>
      dsimp only; iintro Hown
      icases fs.ownRelList_wf γt a vs $$ Hown with %hwf; ipureintro
      simp only [LLBCVal.isUnshared_tuple, LLBCVal.hasNoLoans_tuple, LLBCVal.hasNoBot_tuple]
      exact ⟨hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2⟩
    | _ => dsimp only; exact sa_false_entails
  shrRel_wf γt q a w u := by
    cases u with
    | tuple us =>
      dsimp only; iintro Hshr
      icases fs.shrRelList_wf γt q a w us $$ Hshr with %hwf; ipureintro
      simp only [LLBCVal.hasNoLoans_tuple, LLBCVal.hasNoBot_tuple]
      exact ⟨hwf.2.1, hwf.2.2.1, hwf.2.2.2⟩
    | _ => dsimp only; exact sa_false_entails
  shrRel_fractional γt a w u := by
    cases u with
    | tuple us => exact fs.shrRelList_fractional γt a w us
    | _ => dsimp only; exact sa_fractional_false
  hiUnshareMask a w u := match u with | .tuple us => fs.hiUnshareMaskList a w us | _ => ∅
  hiUnshareMask_sub a w u := by
    cases u with
    | tuple us => exact fs.hiUnshareMaskList_sub a w us
    | _ => exact LawfulSet.empty_subset
  hi_share γt p a v E F hsub := by
    cases v with
    | tuple vs =>
      dsimp only; iintro ⟨Hown, Hpl, Hpool⟩
      icases (br.ownPlace_iff γt p (.tuple vs)).mp $$ Hpl with Hpl'
      iunfold tupleOwnPlace at Hpl'; icases Hpl' with ⟨%id, %off, #Hm, Hfl, Hgs⟩
      imod (fs.hi_share_list γt p E hsub a br.sizedFields vs F) $$ [Hown Hfl Hpool] with
        ⟨%w, %us, %hfa, Hshr, Hspl, Hpool'⟩
      · iframe Hown Hfl Hpool
      imodintro; iexists w, (.tuple us)
      isplitr; · ipureintro; exact .tuple hfa
      isplitl [Hshr]; · iexact Hshr
      isplitr [Hpool']
      · iapply (br.shrPlace_iff γt 1 p (.tuple us)).mpr
        dsimp only [tupleShrPlace]; iexists id, off; isplitr; · iexact Hm
        iframe Hspl Hgs
      · iexact Hpool'
    | _ => dsimp only; iintro ⟨%hf, _⟩; cases hf
  hi_unshare γt p a w u E F hsub := by
    cases u with
    | tuple us =>
      dsimp only at hsub ⊢; iintro ⟨Hshr, Hspl, Hpool⟩
      icases (br.shrPlace_iff γt 1 p (.tuple us)).mp $$ Hspl with Hspl'
      iunfold tupleShrPlace at Hspl'; icases Hspl' with ⟨%id, %off, #Hm, Hsl, Hgs⟩
      imod (fs.hi_unshare_list γt p E a w br.sizedFields us F hsub) $$ [Hshr Hsl Hpool] with
        ⟨%vs', %hfa, Hown', Hpl', Hpool'⟩
      · iframe Hshr Hsl Hpool
      imodintro; iexists (.tuple vs')
      isplitr; · ipureintro; exact .tuple hfa
      isplitl [Hown']; · iexact Hown'
      isplitr [Hpool']
      · iapply (br.ownPlace_iff γt p (.tuple vs')).mpr
        dsimp only [tupleOwnPlace]; iexists id, off; isplitr; · iexact Hm
        iframe Hpl' Hgs
      · iexact Hpool'
    | _ => dsimp only; iintro ⟨%hf, _⟩; cases hf
  hi_load_val γt p a v _ := by
    cases v with
    | tuple vs =>
      dsimp only; iintro ⟨Hown, Hpl⟩
      icases (br.ownPlace_iff γt p (.tuple vs)).mp $$ Hpl with Hpl'
      iunfold tupleOwnPlace at Hpl'; icases Hpl' with ⟨%id, %off, #Hm, Hfl, Hgs⟩
      icases sa_tupleFieldsAligned_of_meta pc p br.sizedFields br.head br.nonPacked id off $$ Hm with %halign
      have haligned := sa_tupleFieldsAligned_to_forall T p br.sizedFields halign
      have hwf_tup : (Ty.Tuple br.sizedFields br.head none).Wf T pc.env.prog := by
        have := tupleSem.tyWf.ty_wf; rw [br.ty_eq] at this; exact this
      icases fs.hi_load_val_list γt p a br.sizedFields vs br.fields_tys_eq br.fields_layout $$
          [Hown Hfl] with ⟨%mvs, %hlen, Hpts_list, Hval_list, Hmv_list⟩
      · iframe Hown Hfl
      iexists (.Tuple mvs)
      isplitl [Hpts_list Hgs]
      · rw [br.ty_eq]
        iapply (live_place_pts_tuple_split pc.env p (.own 1) mvs br.sizedFields br.head hwf_tup haligned).mpr
        iexists id, off; isplitr; · iexact Hm
        isplitr; · { ipureintro; exact hlen }
        iframe Hpts_list Hgs
      isplitr [Hmv_list]
      · rw [br.ty_eq]; simp only [val_valid]
        isplitr; · { ipureintro; simp [SpecList.len, hlen] }
        · iexact Hval_list
      · iexact Hmv_list
    | _ => dsimp only; iintro ⟨%hf, _⟩; cases hf
  hiDerefTok mv := match mv with | .Tuple mvs => fs.hiDerefTokList mvs | _ => iprop(⌜False⌝)
  hiDerefTok_timeless mv := by
    cases mv with
    | Tuple mvs => exact fs.hiDerefTokList_timeless mvs
    | _ => dsimp only; infer_instance
  hiOwnVal_acc_deref γt a mv := by
    cases mv with
    | Tuple mvs => exact fs.hiOwnValList_acc_deref γt a mvs
    | _ => dsimp only; exact sa_false_entails
  hi_check_deref SpawnOblig Ms tid mv := by
    rw [br.ty_eq]
    cases mv with
    | Tuple mvs =>
      exact iwp_checkValueDerefLang_tuple SpawnOblig NoErrPost tid pc.env mvs br.sizedFields br.head _ _
        (fs.checkTupleFieldsDerefLang_of_hiDerefTokList SpawnOblig Ms tid mvs br.sizedFields br.fields_tys_eq)
    | _ => dsimp only; exact sa_false_entails
  hi_store_val γt p' a mv E _ hsub := by
    cases mv with
    | Tuple mvs =>
      dsimp only; rw [br.ty_eq]; iintro ⟨Hpts, Hmv⟩
      ihave %hal := live_place_pts_tuple_aligned pc.env p' (.own 1) (.Tuple mvs)
        br.sizedFields br.head $$ Hpts
      have haligned := sa_tupleFieldsAligned_to_forall T p' br.sizedFields
        (tupleFieldsAligned_of_nonPacked T p' br.sizedFields br.head br.nonPacked hal)
      have hwf_tup : (Ty.Tuple br.sizedFields br.head none).Wf T pc.env.prog := by
        have := tupleSem.tyWf.ty_wf; rw [br.ty_eq] at this; exact this
      icases (live_place_pts_tuple_split pc.env p' (.own 1) mvs br.sizedFields br.head hwf_tup haligned).mp $$
          Hpts with ⟨%id, %off, #Hm, %hlen, Hpts_list, Hgs⟩
      imod (fs.hi_store_val_list γt p' E hsub a br.sizedFields mvs br.fields_tys_eq br.fields_layout) $$
          [Hpts_list Hmv] with ⟨%vs', Hown', Hpl'⟩
      · iframe Hpts_list Hmv
      imodintro; iexists (.tuple vs')
      isplitl [Hown']; · iexact Hown'
      iapply (br.ownPlace_iff γt p' (.tuple vs')).mpr
      dsimp only [tupleOwnPlace]; iexists id, off; isplitr; · iexact Hm
      iframe Hpl' Hgs
    | _ => dsimp only; iintro ⟨_, %hf⟩; cases hf
  dropItree := fs.dropItree

def tupleHiTyRel (fs : FieldHiList T GF Eff pc) (sizedFields : List (Offset × Ty))
    (head : TupleHeadLayout) (hwf : (Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = fs.tys)
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) : HiTyRel T GF Eff pc :=
  tupleHiTyRelWithSem fs (tupleSemTyInterp pc fs sizedFields head hwf htys hnp)
    (tupleSemBridge_direct pc fs sizedFields head hwf htys hnp)

/-- Ergonomic 2-tuple `(H1.HiTy × H2.HiTy)` combinator via `HiTyRel.iso`. -/
def pairHiTyRel (H1 H2 : HiTyRel T GF Eff pc) (sizedFields : List (Offset × Ty))
    (head : TupleHeadLayout) (hwf : (Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = [H1.semInterp.resolvedTy.ty, H2.semInterp.resolvedTy.ty])
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) : HiTyRel T GF Eff pc :=
  HiTyRel.iso
    (tupleHiTyRel (.cons H1 (.cons H2 .nil)) sizedFields head hwf htys hnp)
    (fun p => (p.1, p.2.1)) (fun p => (p.1, p.2, ()))
    (fun ⟨_, _, _⟩ => rfl) (fun ⟨_, _⟩ => rfl)

/-- Layer-2 `struct S<T1..Tk>` `HiTyRel` combinator over an arbitrary `TupleSemBridge`. -/
abbrev structHiTyRelWithSem := @tupleHiTyRelWithSem

/-- Direct Layer-2 `struct S<T1..Tk>` `HiTyRel` combinator. -/
abbrev structHiTyRel := @tupleHiTyRel

/-- Layer-2 `struct S<T1..Tk>` `HiTyRel` combinator over `PolyTyDef.Adt` `.Struct` (`evalPolyTySem`). -/
noncomputable def structHiTyRel_of_polyStruct
    (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc SemCtx.empty)
    (hz : κ.ShareStepsZero)
    {structPty : PolyTyId} {rty : ResolvedTy} {declId : Nat}
    {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout}
    (hres : κ.resolvePoly? structPty false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle structPty = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields)
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (htup : rty.ty = .Tuple sizedFields head none)
    (hShareable : ShareablePoly κ structPty) (fs : FieldHiList T GF Eff pc)
    (htys : sizedFields.map (·.2) = fs.tys)
    (hApps : fs.appsEquiv κ (fields.map (fun fid =>
      .poly fid (polyAdtSubApps pc κ adt tArgs) mConsts' (polyAdtSubTrArgs pc κ trArgs' rTraits'))))
    (hMask : fs.appsMaskSub κ (fields.map (fun fid =>
      .poly fid (polyAdtSubApps pc κ adt tArgs) mConsts' (polyAdtSubTrArgs pc κ trArgs' rTraits')))) :
    HiTyRel T GF Eff pc :=
  tupleHiTyRelWithSem fs
    (evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty κ hres hShareable)
    (tupleSemBridge_of_polyStruct hFuel κ hz hres hgp hadt hkind hct hnotBox hnotUC htup hShareable fs htys hApps hMask)

section TupleMarkersAndAccessors

theorem tupleHiTyRelWithSem_hiCopy (fs : FieldHiList T GF Eff pc) (tupleSem : SemTyInterp T GF pc)
    (br : TupleSemBridge pc fs tupleSem) [hc : fs.AllCopy] :
    HiCopy (tupleHiTyRelWithSem fs tupleSem br) where
  ownRel_persistent γt a v := by
    cases v with | tuple vs => exact fs.ownRelList_persistent γt a vs | _ => dsimp only [tupleHiTyRelWithSem]; infer_instance
  ownRel_timeless γt a v := by
    cases v with | tuple vs => exact fs.ownRelList_timeless γt a vs | _ => dsimp only [tupleHiTyRelWithSem]; infer_instance
  ownRel_deepFreeze γt a v := by
    cases v with
    | tuple vs =>
      dsimp only [tupleHiTyRelWithSem]; iintro Hown
      icases fs.ownRelList_deepFreeze γt a vs $$ Hown with %hdf; ipureintro
      simp [LLBCVal.isDeepFreezeVal_tuple, hdf]
    | _ => dsimp only [tupleHiTyRelWithSem]; exact sa_false_entails
  hiOwnVal_persistent γt a mv := by
    cases mv with | Tuple mvs => exact fs.hiOwnValList_persistent γt a mvs | _ => dsimp only [tupleHiTyRelWithSem]; infer_instance
  hiOwnVal_timeless γt a mv := by
    cases mv with | Tuple mvs => exact fs.hiOwnValList_timeless γt a mvs | _ => dsimp only [tupleHiTyRelWithSem]; infer_instance

instance instHiCopyTupleHiTyRel (fs : FieldHiList T GF Eff pc) (sizedFields : List (Offset × Ty))
    (head : TupleHeadLayout) (hwf : (Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = fs.tys)
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) [fs.AllCopy] :
    HiCopy (tupleHiTyRel fs sizedFields head hwf htys hnp) :=
  tupleHiTyRelWithSem_hiCopy fs _ _

theorem tupleHiTyRelWithSem_hiCopy_iff (fs : FieldHiList T GF Eff pc)
    (hw : fs.AllPureWitness) (tupleSem : SemTyInterp T GF pc) (br : TupleSemBridge pc fs tupleSem) :
    HiCopy (tupleHiTyRelWithSem fs tupleSem br) ↔ fs.AllCopy := by
  constructor
  · intro hc
    refine ⟨fs.allCopyProp_of_list_laws hw
      (fun γt a vs => hc.ownRel_persistent γt a (.tuple vs))
      (fun γt a vs => hc.ownRel_timeless γt a (.tuple vs))
      (fun γt a vs => (hc.ownRel_deepFreeze γt a (.tuple vs)).trans
        (BI.pure_mono fun h => by simpa [LLBCVal.isDeepFreezeVal_tuple] using h))
      (fun γt a mvs => hc.hiOwnVal_persistent γt a (.Tuple mvs))
      (fun γt a mvs => hc.hiOwnVal_timeless γt a (.Tuple mvs))⟩
  · intro _; exact tupleHiTyRelWithSem_hiCopy fs tupleSem br

theorem tupleHiTyRelWithSem_hiPureDrop (fs : FieldHiList T GF Eff pc)
    (tupleSem : SemTyInterp T GF pc) (br : TupleSemBridge pc fs tupleSem) [fs.AllPureDrop] :
    HiPureDrop (tupleHiTyRelWithSem fs tupleSem br) :=
  ⟨fun a => fs.dropItree_eq_pure a⟩

instance instHiPureDropTupleHiTyRel (fs : FieldHiList T GF Eff pc) (sizedFields : List (Offset × Ty))
    (head : TupleHeadLayout) (hwf : (Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = fs.tys)
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) [fs.AllPureDrop] :
    HiPureDrop (tupleHiTyRel fs sizedFields head hwf htys hnp) :=
  tupleHiTyRelWithSem_hiPureDrop fs _ _

theorem tupleHiTyRelWithSem_hiSend (fs : FieldHiList T GF Eff pc)
    (tupleSem : SemTyInterp T GF pc) (br : TupleSemBridge pc fs tupleSem) [fs.AllSend] :
    HiSend (tupleHiTyRelWithSem fs tupleSem br) where
  sem_send := br.send_of_fields inferInstance
  ownRel_send γt₁ γt₂ a v := by
    cases v with | tuple vs => exact fs.ownRelList_send γt₁ γt₂ a vs | _ => exact .rfl
  hiOwnVal_send γt₁ γt₂ a mv := by
    cases mv with | Tuple mvs => exact fs.hiOwnValList_send γt₁ γt₂ a mvs | _ => exact .rfl

instance instHiSendTupleHiTyRel (fs : FieldHiList T GF Eff pc) (sizedFields : List (Offset × Ty))
    (head : TupleHeadLayout) (hwf : (Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = fs.tys)
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) [fs.AllSend] :
    HiSend (tupleHiTyRel fs sizedFields head hwf htys hnp) :=
  tupleHiTyRelWithSem_hiSend fs _ _

theorem tupleHiTyRelWithSem_hiSync (fs : FieldHiList T GF Eff pc)
    (tupleSem : SemTyInterp T GF pc) (br : TupleSemBridge pc fs tupleSem) [fs.AllSync] :
    HiSync (tupleHiTyRelWithSem fs tupleSem br) where
  sem_sync := br.sync_of_fields inferInstance
  shrRel_sync γt₁ γt₂ q a w u := by
    cases u with | tuple us => exact fs.shrRelList_sync γt₁ γt₂ q a w us | _ => exact .rfl
  shrRel_split_timeless a w u := by
    cases u with
    | tuple us => exact fs.shrRelList_split_timeless a w us
    | _ => exact sa_split_timeless_false _ fun _ _ => .rfl
  shrPlace_split_timeless p u := br.shrPlace_split_timeless p u

instance instHiSyncTupleHiTyRel (fs : FieldHiList T GF Eff pc) (sizedFields : List (Offset × Ty))
    (head : TupleHeadLayout) (hwf : (Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = fs.tys)
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) [fs.AllSync] :
    HiSync (tupleHiTyRel fs sizedFields head hwf htys hnp) :=
  tupleHiTyRelWithSem_hiSync fs _ _

theorem tupleHiTyRelWithSem_hiAgree (fs : FieldHiList T GF Eff pc)
    (tupleSem : SemTyInterp T GF pc) (br : TupleSemBridge pc fs tupleSem) [fs.AllAgree] :
    HiAgree (tupleHiTyRelWithSem fs tupleSem br) where
  ownRel_agree γt a₁ a₂ v := by
    cases v with
    | tuple vs => exact fs.ownRelList_agree γt a₁ a₂ vs
    | _ => dsimp only [tupleHiTyRelWithSem]; iintro %hf _; cases hf
  shrRel_agree γt q₁ q₂ a₁ a₂ w₁ w₂ u := by
    cases u with
    | tuple us => exact fs.shrRelList_agree γt q₁ q₂ a₁ a₂ w₁ w₂ us
    | _ => dsimp only [tupleHiTyRelWithSem]; iintro %hf _; cases hf

instance instHiAgreeTupleHiTyRel (fs : FieldHiList T GF Eff pc) (sizedFields : List (Offset × Ty))
    (head : TupleHeadLayout) (hwf : (Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = fs.tys)
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) [fs.AllAgree] :
    HiAgree (tupleHiTyRel fs sizedFields head hwf htys hnp) :=
  tupleHiTyRelWithSem_hiAgree fs _ _

theorem tuple_ownHiPlace_field_acc_withSem (fs : FieldHiList T GF Eff pc)
    (tupleSem : SemTyInterp T GF pc) (br : TupleSemBridge pc fs tupleSem)
    (γt : LLBCThreadId) (p : MrPlace) (a : fs.HiTy) (vs : List LLBCVal)
    (j : Fin fs.len) (hjs : j.1 < br.sizedFields.length) (hjv : j.1 < vs.length) :
    (tupleHiTyRelWithSem fs tupleSem br).ownHiPlace γt p a (.tuple vs) ⊢@{IProp GF}
      (fs.get j).ownHiPlace γt (placeOffset p (br.sizedFields[j.1]'hjs).1) (fs.getVal a j) (vs[j.1]'hjv) ∗
      (∀ (a' : (fs.get j).HiTy) (v' : LLBCVal),
        (fs.get j).ownHiPlace γt (placeOffset p (br.sizedFields[j.1]'hjs).1) a' v' -∗
        (tupleHiTyRelWithSem fs tupleSem br).ownHiPlace γt p (fs.setVal a j a') (.tuple (vs.set j.1 v'))) := by
  unfold HiTyRel.ownHiPlace; dsimp only [tupleHiTyRelWithSem]
  iintro ⟨Hown, Hpl⟩
  icases (br.ownPlace_iff γt p (.tuple vs)).mp $$ Hpl with Hpl'
  iunfold tupleOwnPlace at Hpl'; icases Hpl' with ⟨%id, %off, #Hm, Hfl, Hgs⟩
  icases fs.ownRelList_focus γt a vs j hjv $$ Hown with ⟨Hoj, Hwo⟩
  icases fs.ownPlaceList_focus γt p br.sizedFields vs j hjs hjv $$ Hfl with ⟨Hpj, Hwp⟩
  isplitl [Hoj Hpj]; · iframe Hoj Hpj
  iintro %a' %v' ⟨Hoj', Hpj'⟩
  isplitl [Hoj' Hwo]; · iapply Hwo $$ %a' %v' Hoj'
  iapply (br.ownPlace_iff γt p (.tuple (vs.set j.1 v'))).mpr
  dsimp only [tupleOwnPlace]; iexists id, off; isplitr; · iexact Hm
  isplitl [Hpj' Hwp]; · iapply Hwp $$ %v' Hpj'
  · iexact Hgs

theorem tuple_shrHiPlace_field_withSem (fs : FieldHiList T GF Eff pc)
    (tupleSem : SemTyInterp T GF pc) (br : TupleSemBridge pc fs tupleSem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : fs.HiTy) (w : fs.ShrWit)
    (us : List LLBCVal) (j : Fin fs.len) (hjs : j.1 < br.sizedFields.length) (hju : j.1 < us.length) :
    (tupleHiTyRelWithSem fs tupleSem br).shrHiPlace γt q p a w (.tuple us) ⊢@{IProp GF}
      (fs.get j).shrHiPlace γt q (placeOffset p (br.sizedFields[j.1]'hjs).1)
        (fs.getVal a j) (fs.getShrWit w j) (us[j.1]'hju) ∗
      ((fs.get j).shrHiPlace γt q (placeOffset p (br.sizedFields[j.1]'hjs).1)
        (fs.getVal a j) (fs.getShrWit w j) (us[j.1]'hju) -∗
        (tupleHiTyRelWithSem fs tupleSem br).shrHiPlace γt q p a w (.tuple us)) := by
  unfold HiTyRel.shrHiPlace; dsimp only [tupleHiTyRelWithSem]
  iintro ⟨Hshr, Hpl⟩
  icases (br.shrPlace_iff γt q p (.tuple us)).mp $$ Hpl with Hpl'
  iunfold tupleShrPlace at Hpl'; icases Hpl' with ⟨%id, %off, #Hm, Hsl, Hgs⟩
  icases fs.shrRelList_focus γt q a w us j hju $$ Hshr with ⟨Hsj, Hws⟩
  icases fs.shrPlaceList_focus γt q p br.sizedFields us j hjs hju $$ Hsl with ⟨Hpj, Hwp⟩
  isplitl [Hsj Hpj]; · iframe Hsj Hpj
  iintro ⟨Hsj', Hpj'⟩
  isplitl [Hsj' Hws]; · iapply Hws $$ Hsj'
  iapply (br.shrPlace_iff γt q p (.tuple us)).mpr
  dsimp only [tupleShrPlace]; iexists id, off; isplitr; · iexact Hm
  isplitl [Hpj' Hwp]; · iapply Hwp $$ Hpj'
  · iexact Hgs

theorem pair_ownHiPlace_fst_acc (H1 H2 : HiTyRel T GF Eff pc)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hwf : (Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = [H1.semInterp.resolvedTy.ty, H2.semInterp.resolvedTy.ty])
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true)
    (γt : LLBCThreadId) (p : MrPlace) (a : H1.HiTy) (b : H2.HiTy) (v1 v2 : LLBCVal)
    (hjs : 0 < sizedFields.length) :
    (pairHiTyRel H1 H2 sizedFields head hwf htys hnp).ownHiPlace γt p (a, b) (.tuple [v1, v2]) ⊢@{IProp GF}
      H1.ownHiPlace γt (placeOffset p (sizedFields[0]'hjs).1) a v1 ∗
      (∀ (a' : H1.HiTy) (v1' : LLBCVal),
        H1.ownHiPlace γt (placeOffset p (sizedFields[0]'hjs).1) a' v1' -∗
        (pairHiTyRel H1 H2 sizedFields head hwf htys hnp).ownHiPlace γt p (a', b) (.tuple [v1', v2])) := by
  dsimp only [pairHiTyRel, HiTyRel.iso_ownHiPlace, tupleHiTyRel]
  exact tuple_ownHiPlace_field_acc_withSem (.cons H1 (.cons H2 .nil))
    (tupleSemTyInterp pc (.cons H1 (.cons H2 .nil)) sizedFields head hwf htys hnp)
    (tupleSemBridge_direct pc (.cons H1 (.cons H2 .nil)) sizedFields head hwf htys hnp)
    γt p (a, b, ()) [v1, v2] ⟨0, by simp [FieldHiList.len]⟩ hjs (by simp)

theorem pair_ownHiPlace_snd_acc (H1 H2 : HiTyRel T GF Eff pc)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hwf : (Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = [H1.semInterp.resolvedTy.ty, H2.semInterp.resolvedTy.ty])
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true)
    (γt : LLBCThreadId) (p : MrPlace) (a : H1.HiTy) (b : H2.HiTy) (v1 v2 : LLBCVal)
    (hjs : 1 < sizedFields.length) :
    (pairHiTyRel H1 H2 sizedFields head hwf htys hnp).ownHiPlace γt p (a, b) (.tuple [v1, v2]) ⊢@{IProp GF}
      H2.ownHiPlace γt (placeOffset p (sizedFields[1]'hjs).1) b v2 ∗
      (∀ (b' : H2.HiTy) (v2' : LLBCVal),
        H2.ownHiPlace γt (placeOffset p (sizedFields[1]'hjs).1) b' v2' -∗
        (pairHiTyRel H1 H2 sizedFields head hwf htys hnp).ownHiPlace γt p (a, b') (.tuple [v1, v2'])) := by
  dsimp only [pairHiTyRel, HiTyRel.iso_ownHiPlace, tupleHiTyRel]
  exact tuple_ownHiPlace_field_acc_withSem (.cons H1 (.cons H2 .nil))
    (tupleSemTyInterp pc (.cons H1 (.cons H2 .nil)) sizedFields head hwf htys hnp)
    (tupleSemBridge_direct pc (.cons H1 (.cons H2 .nil)) sizedFields head hwf htys hnp)
    γt p (a, b, ()) [v1, v2] ⟨1, by simp [FieldHiList.len]⟩ hjs (by simp)

theorem pair_shrHiPlace_fst (H1 H2 : HiTyRel T GF Eff pc)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hwf : (Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = [H1.semInterp.resolvedTy.ty, H2.semInterp.resolvedTy.ty])
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : H1.HiTy) (b : H2.HiTy)
    (w : H1.ShrWit × H2.ShrWit × Unit) (u1 u2 : LLBCVal) (hjs : 0 < sizedFields.length) :
    (pairHiTyRel H1 H2 sizedFields head hwf htys hnp).shrHiPlace γt q p (a, b) w (.tuple [u1, u2]) ⊢@{IProp GF}
      H1.shrHiPlace γt q (placeOffset p (sizedFields[0]'hjs).1) a w.1 u1 ∗
      (H1.shrHiPlace γt q (placeOffset p (sizedFields[0]'hjs).1) a w.1 u1 -∗
        (pairHiTyRel H1 H2 sizedFields head hwf htys hnp).shrHiPlace γt q p (a, b) w (.tuple [u1, u2])) := by
  dsimp only [pairHiTyRel, HiTyRel.iso_shrHiPlace, tupleHiTyRel]
  exact tuple_shrHiPlace_field_withSem (.cons H1 (.cons H2 .nil))
    (tupleSemTyInterp pc (.cons H1 (.cons H2 .nil)) sizedFields head hwf htys hnp)
    (tupleSemBridge_direct pc (.cons H1 (.cons H2 .nil)) sizedFields head hwf htys hnp)
    γt q p (a, b, ()) w [u1, u2] ⟨0, by simp [FieldHiList.len]⟩ hjs (by simp)

theorem pair_shrHiPlace_snd (H1 H2 : HiTyRel T GF Eff pc)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hwf : (Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = [H1.semInterp.resolvedTy.ty, H2.semInterp.resolvedTy.ty])
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : H1.HiTy) (b : H2.HiTy)
    (w : H1.ShrWit × H2.ShrWit × Unit) (u1 u2 : LLBCVal) (hjs : 1 < sizedFields.length) :
    (pairHiTyRel H1 H2 sizedFields head hwf htys hnp).shrHiPlace γt q p (a, b) w (.tuple [u1, u2]) ⊢@{IProp GF}
      H2.shrHiPlace γt q (placeOffset p (sizedFields[1]'hjs).1) b w.2.1 u2 ∗
      (H2.shrHiPlace γt q (placeOffset p (sizedFields[1]'hjs).1) b w.2.1 u2 -∗
        (pairHiTyRel H1 H2 sizedFields head hwf htys hnp).shrHiPlace γt q p (a, b) w (.tuple [u1, u2])) := by
  dsimp only [pairHiTyRel, HiTyRel.iso_shrHiPlace, tupleHiTyRel]
  exact tuple_shrHiPlace_field_withSem (.cons H1 (.cons H2 .nil))
    (tupleSemTyInterp pc (.cons H1 (.cons H2 .nil)) sizedFields head hwf htys hnp)
    (tupleSemBridge_direct pc (.cons H1 (.cons H2 .nil)) sizedFields head hwf htys hnp)
    γt q p (a, b, ()) w [u1, u2] ⟨1, by simp [FieldHiList.len]⟩ hjs (by simp)

abbrev struct_ownHiPlace_field_acc_withSem := @tuple_ownHiPlace_field_acc_withSem
abbrev struct_shrHiPlace_field_withSem := @tuple_shrHiPlace_field_withSem

end TupleMarkersAndAccessors

end TupleAndStructSection
