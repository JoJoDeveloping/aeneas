/-
  Wave-6A Shared Verify-Once `alloc::collections::binary_heap::BinaryHeap<T, Global>` Operations
  (`Aeneas.Stdlib.BinaryHeapOpsWP`, Milestone `M85c`, Part 2).

  Companion module to `Proofs.Aeneas.Stdlib.BinaryHeapHiRel` (`M85c`, Part 1), verifying and
  packaging crate-parametric `ITree`, `wpWith`/`wp`, `aeneasPolyFnSpec`, `ExternFunCharon`, and
  `dropGlueFnSpec` / `CrateDropGlueEntry` certificates for all `BinaryHeap` operations across
  patched-Charon `0.1.341` crates (`Aoc2024Day09` `FD[26..29]`, `FD[140]`):

  - **Section 0 (`OptionEnumCarrierAdapter`)**: Lossless `optionToEnumCarrier` /
    `enumCarrierToOption` adapters for `Aeneas.Elab.EnumCarrier [Unit, α]`, enabling `Option`-returning
    methods (`BinaryHeap::peek`, `BinaryHeap::pop`) to instantiate `mkCrateAdtCarrierMap krate 16`
    (`#aeneas_compile_shallow`) by `rfl` (`Batch 148 [P1-B148-2]`), while remaining polymorphic over
    any `OptCar` (`Option α`, `EnumCarrier [Unit, α]`, etc.).
  - **Section 1 (`BinaryHeapITreeAndWPLaws`)**: Layer-1 `ITree` models & high-level `wpWith`/`wp`
    specifications (plus `Reverse<usize>` min-heap specializations matching `Aoc2024Day09`) for:
    1. `BinaryHeap::new() -> BinaryHeap<T, Global>` (`binaryHeap_new_itree`)
    2. `BinaryHeap::peek<'a>(&'a self) -> Option<&'a T>` (`binaryHeap_peek_itree`, `binaryHeap_peek_as_itree`)
    3. `BinaryHeap::pop<'a>(&'a mut self) -> Option<T>` (`binaryHeap_pop_pure`, `binaryHeap_pop_itree`, `binaryHeap_pop_as_itree`)
    4. `BinaryHeap::push<'a>(&'a mut self, item: T) -> ()` (`binaryHeap_push_itree`, `binaryHeap_push_unbounded_itree`)
  - **Section 2 (`NullaryAndPeekCallEngines`)**:
    1. Reusable nullary borrow-free call engine (`nullaryByValLFnSpec`, `nullaryByValPolyITreeModel`,
       `nullaryByVal_aeneasPolyFnSpec_of_core`) for `BinaryHeap::new`.
    2. Shared-borrow `Option<&'r0 T>` call engine (`binaryHeapPeekLFnSpec`,
       `binaryHeapPeekPolyITreeModel`, `binaryHeapPeek_aeneasPolyFnSpec_of_core`) packaging
       `OwnCallRet` + `ShrReturnWands` cleanly across both `None` (`xs = []`) and `Some` (`xs = hd :: rest`).
  - **Section 3 (`BinaryHeapExternBuilders`)**: Crate-parametric `ExternFunCharon` builders:
    1. `mkBinaryHeapNewExternFunCharon`
    2. `mkBinaryHeapPeekExternFunCharon` & `mkBinaryHeapPeekEnumExternFunCharon` (`Aoc2024Day09` `FD[26]`)
    3. `mkBinaryHeapPopExternFunCharon` & `mkBinaryHeapPopEnumExternFunCharon` (`Aoc2024Day09` `FD[27]`)
    4. `mkBinaryHeapPushExternFunCharon` (`Aoc2024Day09` `FD[28]`)
  - **Section 4 (`BinaryHeapAndArrayDropGlueSection`)**: `<BinaryHeap<T, A> as Destruct>::DropGlue`
    (`binaryHeapDropGlueSpec`, `dropGlueFnSpec_lfn_wp_of_binaryHeapDropGlueSpec`,
    `binaryHeapDropGlue_pureDrop_crate_lfn_wp`, `binaryHeapDropGlue_elemLoop_crate_lfn_wp`) and
    ready-to-use `[BinaryHeap<Reverse<usize>>; N]` (`N = 10` for `Aoc2024Day09` `FD[29]`/`FD[129]`)
    instantiations over `SliceAndIterOpsWP.arrayDropGlue_{pureDrop,elemLoop}_crate_lfn_wp`.
  - **Section 5 (`BinaryHeapOpsCanaries`)**: Silent kernel sanity canaries (`0` banned tokens),
    including `rfl` checks for `mkCrateAdtCarrierMap` on `Option`, `Reverse<usize>`, and
    `BinaryHeap<Reverse<usize>, Global>`.
-/
import Proofs.Aeneas.Stdlib.BinaryHeapHiRel
import Proofs.Aeneas.Elab.GenTypesCodec

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl FieldDecl VariantDecl GenericParams TypeDeclRef)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.IrisWP _root_.Aeneas.Sym _root_.Aeneas.ITree
open _root_.Aeneas.Elab

/-! ## Section 0: `EnumCarrier [Unit, α] ↔ Option α` Adapter (`Batch 148 [P1-B148-2]`) -/

section OptionEnumCarrierAdapter

/-- Canonical embedding `Option α → EnumCarrier [Unit, α]` matching `GenTypesCodec.mkCrateAdtCarrierMap`
    for `core::option::Option<T>` (`None = vid 0`, `Some = vid 1`). -/
def optionToEnumCarrier {α : Type} : Option α → EnumCarrier [Unit, α]
  | none   => ⟨⟨0, Nat.zero_lt_succ 1⟩, ()⟩
  | some x => ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, x⟩

/-- Canonical projection `EnumCarrier [Unit, α] → Option α` inverse to `optionToEnumCarrier`. -/
def enumCarrierToOption {α : Type} : EnumCarrier [Unit, α] → Option α
  | ⟨⟨0, _⟩, _⟩ => none
  | ⟨⟨1, _⟩, x⟩ => some x
  | ⟨⟨n + 2, h⟩, _⟩ => Fin.elim0 ⟨n, by change n + 2 < 2 at h; omega⟩

@[simp] theorem enumCarrierToOption_optionToEnumCarrier {α : Type} (o : Option α) :
    enumCarrierToOption (optionToEnumCarrier o) = o := by
  cases o <;> rfl

@[simp] theorem optionToEnumCarrier_enumCarrierToOption {α : Type} (e : EnumCarrier [Unit, α]) :
    optionToEnumCarrier (enumCarrierToOption e) = e := by
  rcases e with ⟨⟨_ | _ | n, h⟩, v⟩
  · cases v; rfl
  · rfl
  · exact Fin.elim0 ⟨n, by change n + 2 < 2 at h; omega⟩

@[simp] theorem optionToEnumCarrier_inj {α : Type} {o₁ o₂ : Option α} :
    optionToEnumCarrier o₁ = optionToEnumCarrier o₂ ↔ o₁ = o₂ := by
  constructor
  · intro h
    have := congrArg enumCarrierToOption h
    simpa using this
  · intro h; subst h; rfl

end OptionEnumCarrierAdapter

/-! ## Section 1: Pure & `ITree` Models + `wpWith` / `wp` Laws for `BinaryHeap` Operations -/

section BinaryHeapITreeAndWPLaws

/-! ### 1.1 `BinaryHeap::new() -> BinaryHeap<T, Global>` -/

/-- Layer-1 `ITree` model for `BinaryHeap::new() -> BinaryHeap<T, Global>`. -/
def binaryHeap_new_itree {Eff : _root_.ITree.Effect.{0}} {T : Type} :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (List T) :=
  Pure.pure []

@[simp] theorem binaryHeap_new_itree_eq {Eff : _root_.ITree.Effect.{0}} {T : Type} :
    binaryHeap_new_itree (Eff := Eff) (T := T) = Pure.pure [] := rfl

/-! ### 1.2 `BinaryHeap::peek<'a>(&'a self) -> Option<&'a T>` -/

/-- Layer-1 `ITree` model for `BinaryHeap::peek(&'a BinaryHeap<T, A>) -> Option<&'a T>`
    over the canonical `IsMaxSorted` `List T` carrier (`xs.head?`). -/
def binaryHeap_peek_itree {Eff : _root_.ITree.Effect.{0}} {T : Type} (xs : List T) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Option T) :=
  Pure.pure xs.head?

/-- Generalized `OptT`-valued `BinaryHeap::peek` `ITree` model (`ofOpt := id` for `Option T`,
    `ofOpt := optionToEnumCarrier` for `EnumCarrier [Unit, T]`). -/
def binaryHeap_peek_as_itree {Eff : _root_.ITree.Effect.{0}} {T OptT : Type}
    (ofOpt : Option T → OptT) (xs : List T) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) OptT :=
  Pure.pure (ofOpt xs.head?)

@[simp] theorem binaryHeap_peek_as_itree_id {Eff : _root_.ITree.Effect.{0}} {T : Type} (xs : List T) :
    binaryHeap_peek_as_itree (Eff := Eff) (id : Option T → Option T) xs = binaryHeap_peek_itree xs := rfl

/-! ### 1.3 `BinaryHeap::pop<'a>(&'a mut self) -> Option<T>` -/

/-- Pure canonical transition for `BinaryHeap::pop` on an `IsMaxSorted` list `xs`
    (matching `AocStd.BinaryHeap.pop` 1-to-1). -/
def binaryHeap_pop_pure {T : Type} (xs : List T) : Option T × List T :=
  match xs with
  | []         => (none, [])
  | hd :: rest => (some hd, rest)

@[simp] theorem binaryHeap_pop_pure_nil {T : Type} :
    binaryHeap_pop_pure ([] : List T) = (none, []) := rfl

@[simp] theorem binaryHeap_pop_pure_cons {T : Type} (hd : T) (rest : List T) :
    binaryHeap_pop_pure (hd :: rest) = (some hd, rest) := rfl

theorem binaryHeap_pop_pure_fst {T : Type} (xs : List T) :
    (binaryHeap_pop_pure xs).1 = xs.head? := by
  cases xs <;> rfl

theorem binaryHeap_pop_pure_snd {T : Type} (xs : List T) :
    (binaryHeap_pop_pure xs).2 = xs.tail := by
  cases xs <;> rfl

theorem binaryHeap_pop_pure_isMaxSorted {T : Type} {cmp : T → T → Ordering}
    {xs : List T} (hs : IsMaxSorted cmp xs) :
    IsMaxSorted cmp (binaryHeap_pop_pure xs).2 := by
  cases xs with
  | nil => exact isMaxSorted_nil cmp
  | cons _ rest =>
    rw [isMaxSorted_cons_iff] at hs
    exact hs.2

/-- Layer-1 `ITree` model for `BinaryHeap::pop(&'a mut BinaryHeap<T, A>) -> Option<T>`. -/
def binaryHeap_pop_itree {Eff : _root_.ITree.Effect.{0}} {T : Type} (xs : List T) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Option T × List T) :=
  Pure.pure (binaryHeap_pop_pure xs)

/-- Generalized `OptT`-valued `BinaryHeap::pop` `ITree` model (`ofOpt := id` for `Option T`,
    `ofOpt := optionToEnumCarrier` for `EnumCarrier [Unit, T]`). -/
def binaryHeap_pop_as_itree {Eff : _root_.ITree.Effect.{0}} {T OptT : Type}
    (ofOpt : Option T → OptT) (xs : List T) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (OptT × List T) :=
  let p := binaryHeap_pop_pure xs
  Pure.pure (ofOpt p.1, p.2)

@[simp] theorem binaryHeap_pop_as_itree_id {Eff : _root_.ITree.Effect.{0}} {T : Type} (xs : List T) :
    binaryHeap_pop_as_itree (Eff := Eff) (id : Option T → Option T) xs = binaryHeap_pop_itree xs := rfl

/-! ### 1.4 `BinaryHeap::push<'a>(&'a mut self, item: T) -> ()` -/

/-- Unbounded effectful insertion `ITree` model for `BinaryHeap::push` (matching `AocStd.insertDescM`). -/
def binaryHeap_push_unbounded_itree {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (ord : CoreOrdMethods Eff T) (xs : List T) (item : T) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Unit × List T) :=
  listInsertMaxByM ord item xs >>= fun xs' => Pure.pure ((), xs')

/-- Capacity-checked Layer-1 `ITree` model for `BinaryHeap::push(&'a mut BinaryHeap<T, A>, item: T) -> ()`,
    matching Rust's `self.data.push(item); self.sift_up(0, old_len)` with exact `RawVec`
    capacity guard `vecPushSafeBound lay xs.length`. -/
def binaryHeap_push_itree {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (lay : RustLayout) (ord : CoreOrdMethods Eff T) (xs : List T) (item : T) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Unit × List T) :=
  if vecPushSafeBound lay xs.length then
    binaryHeap_push_unbounded_itree ord xs item
  else
    _root_.Aeneas.ITree.panic

@[simp] theorem binaryHeap_push_unbounded_itree_ofTotalCmp {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (cmp : T → T → Ordering) (xs : List T) (item : T) :
    binaryHeap_push_unbounded_itree (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmp) xs item =
      Pure.pure ((), listInsertMaxBy cmp item xs) := by
  unfold binaryHeap_push_unbounded_itree
  rw [listInsertMaxByM_ofTotalCmp, pure_bind]

theorem binaryHeap_push_itree_ok {Eff : _root_.ITree.Effect.{0}} {T : Type}
    {lay : RustLayout} (ord : CoreOrdMethods Eff T) {xs : List T} (item : T)
    (hsafe : vecPushSafeBound lay xs.length = true) :
    binaryHeap_push_itree lay ord xs item = binaryHeap_push_unbounded_itree ord xs item := by
  unfold binaryHeap_push_itree; simp [hsafe]

theorem binaryHeap_push_itree_ofTotalCmp_ok {Eff : _root_.ITree.Effect.{0}} {T : Type}
    {lay : RustLayout} (cmp : T → T → Ordering) {xs : List T} (item : T)
    (hsafe : vecPushSafeBound lay xs.length = true) :
    binaryHeap_push_itree lay (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmp) xs item =
      Pure.pure ((), listInsertMaxBy cmp item xs) := by
  rw [binaryHeap_push_itree_ok _ item hsafe, binaryHeap_push_unbounded_itree_ofTotalCmp]

theorem binaryHeap_push_itree_overflow {Eff : _root_.ITree.Effect.{0}} {T : Type}
    {lay : RustLayout} (ord : CoreOrdMethods Eff T) {xs : List T} (item : T)
    (hov : vecPushSafeBound lay xs.length = false) :
    binaryHeap_push_itree lay ord xs item = _root_.Aeneas.ITree.panic := by
  unfold binaryHeap_push_itree; simp [hov]

/-! ### 1.5 High-Level `wpWith` & `wp` Specifications (+ `Reverse<usize>` Specializations) -/

section WpSpecs

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : _root_.ITree.Effect.{0}}
  {MSpecs : MagicSpecs GF Eff} {M : CoPset} {TermPost : TerminationInfo → IProp GF}

theorem wpWith_binaryHeap_new {T : Type} (cmp : T → T → Ordering)
    (Φ : List T → IProp GF) :
    (⌜IsMaxSorted cmp ([] : List T)⌝ -∗ Φ []) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (binaryHeap_new_itree (Eff := Eff) (T := T)) Φ := by
  rw [binaryHeap_new_itree_eq, wpWith_pure]
  iintro H; imodintro; iapply H
  ipureintro; exact isMaxSorted_nil cmp

theorem wp_binaryHeap_new {T : Type} (cmp : T → T → Ordering)
    (Φ : List T → IProp GF) :
    (⌜IsMaxSorted cmp ([] : List T)⌝ -∗ Φ []) ⊢@{IProp GF}
      wp MSpecs M (binaryHeap_new_itree (Eff := Eff) (T := T)) Φ :=
  wpWith_binaryHeap_new cmp Φ

theorem wpWith_binaryHeap_peek_as {T OptT : Type} (ofOpt : Option T → OptT) (xs : List T)
    (Φ : OptT → IProp GF) :
    Φ (ofOpt xs.head?) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (binaryHeap_peek_as_itree (Eff := Eff) ofOpt xs) Φ := by
  unfold binaryHeap_peek_as_itree; rw [wpWith_pure]; iintro H; imodintro; iexact H

theorem wp_binaryHeap_peek_as {T OptT : Type} (ofOpt : Option T → OptT) (xs : List T)
    (Φ : OptT → IProp GF) :
    Φ (ofOpt xs.head?) ⊢@{IProp GF}
      wp MSpecs M (binaryHeap_peek_as_itree (Eff := Eff) ofOpt xs) Φ :=
  wpWith_binaryHeap_peek_as ofOpt xs Φ

theorem wpWith_binaryHeap_peek_maxSorted {T : Type} {cmp : T → T → Ordering}
    (hlaw : LawfulTotalOrd cmp) {xs : List T} (hs : IsMaxSorted cmp xs)
    (Φ : Option T → IProp GF) :
    ((⌜xs = []⌝ -∗ Φ none) ∧
     (∀ hd rest, ⌜xs = hd :: rest ∧ (∀ y ∈ xs, cmp hd y ≠ .lt) ∧ IsMaxSorted cmp rest⌝ -∗ Φ (some hd))) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (binaryHeap_peek_itree (Eff := Eff) xs) Φ := by
  unfold binaryHeap_peek_itree
  cases xs with
  | nil =>
    dsimp only [List.head?]; rw [wpWith_pure]
    iintro H; imodintro
    ihave Hnil := (BI.and_elim_l (PROP := IProp GF)) $$ H
    iapply Hnil; ipureintro; rfl
  | cons hd rest =>
    dsimp only [List.head?]; rw [wpWith_pure]
    iintro H; imodintro
    ihave Hcons := (BI.and_elim_r (PROP := IProp GF)) $$ H
    have ⟨hmax, htail⟩ := isMaxSorted_head_max hlaw hs
    iapply Hcons $$ %hd %rest []
    ipureintro; exact ⟨rfl, hmax, htail⟩

theorem wpWith_binaryHeap_peek_reverse_usize {xs : List Usize}
    (hs : List.Pairwise (fun a b : Usize => a.val ≤ b.val) xs)
    (Φ : Option Usize → IProp GF) :
    ((⌜xs = []⌝ -∗ Φ none) ∧
     (∀ hd rest,
       ⌜xs = hd :: rest ∧ (∀ y ∈ xs, hd.val ≤ y.val) ∧
         List.Pairwise (fun a b : Usize => a.val ≤ b.val) rest⌝ -∗ Φ (some hd))) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (binaryHeap_peek_itree (Eff := Eff) xs) Φ := by
  have hlaw := reverseTotalCmp_lawful (uScalarTotalCmp_lawful .Usize)
  have hms : IsMaxSorted (reverseTotalCmp (uScalarTotalCmp .Usize)) xs :=
    (isMaxSorted_reverse_usize_iff xs).mpr hs
  iintro H
  iapply (wpWith_binaryHeap_peek_maxSorted hlaw hms Φ)
  isplit
  · ihave Hnil := (BI.and_elim_l (PROP := IProp GF)) $$ H; iexact Hnil
  · ihave Hcons := (BI.and_elim_r (PROP := IProp GF)) $$ H
    iintro %hd %rest %⟨heq, hmax, htail⟩
    iapply Hcons $$ %hd %rest []
    ipureintro
    refine ⟨heq, fun y hy => (reverseUsizeCmp_ne_lt_iff hd y).mp (hmax y hy),
      (isMaxSorted_reverse_usize_iff rest).mp htail⟩

theorem wpWith_binaryHeap_pop_as {T OptT : Type} (ofOpt : Option T → OptT) (xs : List T)
    (Φ : (OptT × List T) → IProp GF) :
    Φ (ofOpt (binaryHeap_pop_pure xs).1, (binaryHeap_pop_pure xs).2) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (binaryHeap_pop_as_itree (Eff := Eff) ofOpt xs) Φ := by
  unfold binaryHeap_pop_as_itree; dsimp only; rw [wpWith_pure]; iintro H; imodintro; iexact H

theorem wp_binaryHeap_pop_as {T OptT : Type} (ofOpt : Option T → OptT) (xs : List T)
    (Φ : (OptT × List T) → IProp GF) :
    Φ (ofOpt (binaryHeap_pop_pure xs).1, (binaryHeap_pop_pure xs).2) ⊢@{IProp GF}
      wp MSpecs M (binaryHeap_pop_as_itree (Eff := Eff) ofOpt xs) Φ :=
  wpWith_binaryHeap_pop_as ofOpt xs Φ

theorem wpWith_binaryHeap_pop_maxSorted {T : Type} {cmp : T → T → Ordering}
    (hlaw : LawfulTotalOrd cmp) {xs : List T} (hs : IsMaxSorted cmp xs)
    (Φ : (Option T × List T) → IProp GF) :
    ((⌜xs = []⌝ -∗ Φ (none, [])) ∧
     (∀ hd rest, ⌜xs = hd :: rest ∧ (∀ y ∈ xs, cmp hd y ≠ .lt) ∧ IsMaxSorted cmp rest⌝ -∗
       Φ (some hd, rest))) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (binaryHeap_pop_itree (Eff := Eff) xs) Φ := by
  unfold binaryHeap_pop_itree
  cases xs with
  | nil =>
    dsimp only [binaryHeap_pop_pure]; rw [wpWith_pure]
    iintro H; imodintro
    ihave Hnil := (BI.and_elim_l (PROP := IProp GF)) $$ H
    iapply Hnil; ipureintro; rfl
  | cons hd rest =>
    dsimp only [binaryHeap_pop_pure]; rw [wpWith_pure]
    iintro H; imodintro
    ihave Hcons := (BI.and_elim_r (PROP := IProp GF)) $$ H
    have ⟨hmax, htail⟩ := isMaxSorted_head_max hlaw hs
    iapply Hcons $$ %hd %rest []
    ipureintro; exact ⟨rfl, hmax, htail⟩

theorem wpWith_binaryHeap_pop_reverse_usize {xs : List Usize}
    (hs : List.Pairwise (fun a b : Usize => a.val ≤ b.val) xs)
    (Φ : (Option Usize × List Usize) → IProp GF) :
    ((⌜xs = []⌝ -∗ Φ (none, [])) ∧
     (∀ hd rest,
       ⌜xs = hd :: rest ∧ (∀ y ∈ xs, hd.val ≤ y.val) ∧
         List.Pairwise (fun a b : Usize => a.val ≤ b.val) rest⌝ -∗ Φ (some hd, rest))) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (binaryHeap_pop_itree (Eff := Eff) xs) Φ := by
  have hlaw := reverseTotalCmp_lawful (uScalarTotalCmp_lawful .Usize)
  have hms : IsMaxSorted (reverseTotalCmp (uScalarTotalCmp .Usize)) xs :=
    (isMaxSorted_reverse_usize_iff xs).mpr hs
  iintro H
  iapply (wpWith_binaryHeap_pop_maxSorted hlaw hms Φ)
  isplit
  · ihave Hnil := (BI.and_elim_l (PROP := IProp GF)) $$ H; iexact Hnil
  · ihave Hcons := (BI.and_elim_r (PROP := IProp GF)) $$ H
    iintro %hd %rest %⟨heq, hmax, htail⟩
    iapply Hcons $$ %hd %rest []
    ipureintro
    refine ⟨heq, fun y hy => (reverseUsizeCmp_ne_lt_iff hd y).mp (hmax y hy),
      (isMaxSorted_reverse_usize_iff rest).mp htail⟩

theorem wpWith_binaryHeap_push_ofTotalCmp {T : Type}
    {lay : RustLayout} {cmp : T → T → Ordering} (hlaw : LawfulTotalOrd cmp)
    {xs : List T} (hs : IsMaxSorted cmp xs) (item : T)
    (hsafe : vecPushSafeBound lay xs.length = true)
    (Φ : (Unit × List T) → IProp GF) :
    (∀ xs' : List T,
      ⌜xs' = listInsertMaxBy cmp item xs ∧ xs'.Perm (item :: xs) ∧
        xs'.length = xs.length + 1 ∧ IsMaxSorted cmp xs'⌝ -∗ Φ ((), xs')) ⊢@{IProp GF}
      wpWith MSpecs M TermPost
        (binaryHeap_push_itree lay (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmp) xs item) Φ := by
  rw [binaryHeap_push_itree_ofTotalCmp_ok cmp item hsafe, wpWith_pure]
  iintro H; imodintro
  iapply H $$ %(listInsertMaxBy cmp item xs) []
  ipureintro
  exact ⟨rfl, listInsertMaxBy_perm cmp item xs, listInsertMaxBy_length cmp item xs,
    listInsertMaxBy_isMaxSorted hlaw item hs⟩

theorem wp_binaryHeap_push_ofTotalCmp {T : Type}
    {lay : RustLayout} {cmp : T → T → Ordering} (hlaw : LawfulTotalOrd cmp)
    {xs : List T} (hs : IsMaxSorted cmp xs) (item : T)
    (hsafe : vecPushSafeBound lay xs.length = true)
    (Φ : (Unit × List T) → IProp GF) :
    (∀ xs' : List T,
      ⌜xs' = listInsertMaxBy cmp item xs ∧ xs'.Perm (item :: xs) ∧
        xs'.length = xs.length + 1 ∧ IsMaxSorted cmp xs'⌝ -∗ Φ ((), xs')) ⊢@{IProp GF}
      wp MSpecs M
        (binaryHeap_push_itree lay (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmp) xs item) Φ :=
  wpWith_binaryHeap_push_ofTotalCmp hlaw hs item hsafe Φ

theorem wpWith_binaryHeap_push_reverse_usize
    {lay : RustLayout} {xs : List Usize}
    (hs : List.Pairwise (fun a b : Usize => a.val ≤ b.val) xs) (item : Usize)
    (hsafe : vecPushSafeBound lay xs.length = true)
    (Φ : (Unit × List Usize) → IProp GF) :
    (∀ xs' : List Usize,
      ⌜xs' = usizeInsertAsc item xs ∧ xs'.Perm (item :: xs) ∧
        xs'.length = xs.length + 1 ∧
        List.Pairwise (fun a b : Usize => a.val ≤ b.val) xs'⌝ -∗ Φ ((), xs')) ⊢@{IProp GF}
      wpWith MSpecs M TermPost
        (binaryHeap_push_itree lay
          (CoreOrdMethods.ofTotalCmp (Eff := Eff) (reverseTotalCmp (uScalarTotalCmp .Usize)))
          xs item) Φ := by
  have hlaw := reverseTotalCmp_lawful (uScalarTotalCmp_lawful .Usize)
  have hms : IsMaxSorted (reverseTotalCmp (uScalarTotalCmp .Usize)) xs :=
    (isMaxSorted_reverse_usize_iff xs).mpr hs
  iintro H
  iapply (wpWith_binaryHeap_push_ofTotalCmp hlaw hms item hsafe Φ)
  iintro %xs' %⟨heq, hperm, hlen, hms'⟩
  iapply H $$ %xs' []
  ipureintro
  rw [listInsertMaxBy_reverse_usize_eq item xs] at heq
  exact ⟨heq, hperm, hlen, (isMaxSorted_reverse_usize_iff xs').mp hms'⟩

theorem wpWith_binaryHeap_push_overflow {T : Type}
    {lay : RustLayout} (ord : CoreOrdMethods Eff T) {xs : List T} (item : T)
    (hov : vecPushSafeBound lay xs.length = false)
    (Φ : (Unit × List T) → IProp GF) :
    TermPost .Abort ⊢@{IProp GF}
      wpWith MSpecs M TermPost (binaryHeap_push_itree lay ord xs item) Φ := by
  rw [binaryHeap_push_itree_overflow ord item hov]
  unfold _root_.Aeneas.ITree.panic
  rw [wpWith_term_eq]; iintro H; imodintro; iexact H

end WpSpecs

end BinaryHeapITreeAndWPLaws

/-! ## Section 2: Nullary & Shared-Borrow `Option<&'r0 T>` Call Packaging Engines -/

section NullaryAndPeekCallEngines

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem bhop_wpWith_cast_eq {A B : Type}
    {MSpecs : MagicSpecs GF Eff} {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (t : _root_.ITree.ITree (termE ⊕ₑ Eff) A) (hAB : A = B) (Φ : B → IProp GF) :
    wpWith MSpecs M TermPost (cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hAB) t) Φ =
      wpWith MSpecs M TermPost t (fun x => Φ (cast hAB x)) := by
  subst hAB; rfl

/-! ### 2.1 Nullary By-Value Engine (`BinaryHeap::new() -> BinaryHeap<T, Global>`) -/

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem bh_ownCallArgs_0 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) (γt : LLBCThreadId)
    (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (hsigIn : info.sig.inputs = []) :
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF} ⌜args = []⌝ := by
  have hunp : ∀ (τs : List SymTy) (_ : τs = []) (a : rightProdType (τs.map ctx.carrier)),
      unpackRightProd ctx τs a = [] := by
    rintro _ rfl _; rfl
  unfold OwnCallArgs; dsimp only
  rw [hunp info.sig.inputs hsigIn binds.a_args]
  have hpop : popCallValListBindsVal ctx opaqueSpec γt false info.sig.inputs [] binds.toCursor =
      (true, binds.toCursor) := by
    rw [hsigIn, popCallValListBindsVal.eq_def]
  rw [hpop]; dsimp only
  cases args with
  | nil => iintro _; ipureintro; rfl
  | cons _ _ =>
    rw [hsigIn, ownCallValListCore.eq_def]
    iintro ⟨_, %hf⟩; exact False.elim hf

/-- Layer-2 `LFnSpec` for a nullary borrow-free constructor `fn() -> Out` (covering `BinaryHeap::new`). -/
def nullaryByValLFnSpec {OutL1 : Type}
    (H_out : HiTyRel T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (t_out : _root_.ITree.ITree (termE ⊕ₑ Eff) OutL1)
    (relOut : OutL1 → H_out.HiTy → Prop)
    (Ψ : OutL1 → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = []⌝ ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost t_out Ψ)
  Post γt rv := iprop(
    ∃ (y_l1 : OutL1) (y_hi : H_out.HiTy),
      ⌜relOut y_l1 y_hi⌝ ∗
      H_out.hiOwnVal γt y_hi rv ∗
      NaPool γt (↑unsyncN) ∗
      Ψ y_l1)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
noncomputable def nullaryByValPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (τ_out : SymTy)
    (_hsigIn : info.sig.inputs = []) (hsigOut : info.sig.output = τ_out)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (OutCarrier : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar_out : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_out adtMap = OutCarrier tyC cV d)
    (fBody : ∀ tyCarriers constVals layouts dicts,
      _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCarrier tyCarriers constVals (layouts := layouts) dicts)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts _param =>
    cast (by
      simp only [ReturnAndBackTuple, hinf, hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut]
      exact congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) (hcar_out tyCarriers constVals dicts).symm)
      (fBody tyCarriers constVals layouts dicts)

/-- Lift `nullaryByValLFnSpec` into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem nullaryByVal_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (τ_out : SymTy)
    (hsigIn : info.sig.inputs = []) (hsigOut : info.sig.output = τ_out)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (hnb_out : τ_out.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (OutCarrier : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar_out : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_out adtMap = OutCarrier tyC cV d)
    (fBody : ∀ tyCarriers constVals layouts dicts,
      _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCarrier tyCarriers constVals (layouts := layouts) dicts))
    {H_out : HiTyRel T GF Eff pc}
    (hres_out : hvalid.env.resolve? τ_out = some H_out)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    let OutT := OutCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
    let hOutEq : hvalid.ctx.carrier τ_out = OutT := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_out _ _ _
    (∀ (Ψ : OutT → IProp GF),
      lfn_wp pc TermPost func
        (nullaryByValLFnSpec H_out MSpecs TermPost
          (fBody hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
          (fun y_l1 y_hi => hvalid.bridge.rel τ_out H_out hres_out (cast hOutEq.symm y_l1) y_hi) Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (nullaryByValPolyITreeModel info hinf τ_out hsigIn hsigOut hnoMut OutCarrier hcar_out fBody)
          binds hadt opaqueSpec) := by
  intro OutT hOutEq
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (bh_ownCallArgs_0 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args hsigIn) $$
    HownArgs with %hargs_eq
  subst hargs_eq
  have hT0 : OutT =
      ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
    dsimp only [OutT]; simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, hcar_out]
  have hT_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
    unfold ReturnAndBackTuple; rw [hinf]; dsimp only
    unfold PolyTyCtx.carrier; rw [hadt]
  let Ψ_out : OutT → IProp GF := fun y => binds.Ψ (cast (hT0.trans hT_out) y)
  have hwp_eq :
      wpWith (MSpecs γt) ⊤ TermPost
        ((fun a_args =>
          cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (nullaryByValPolyITreeModel info hinf τ_out hsigIn hsigOut hnoMut OutCarrier hcar_out fBody
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args) binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost
        (fBody hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts) Ψ_out := by
    dsimp only [nullaryByValPolyITreeModel]
    rw [bhop_wpWith_cast_eq _ hT_out, bhop_wpWith_cast_eq _ hT0]
    congr 1; funext y; dsimp only [Ψ_out]; rw [cast_cast]
  irevert Hwp; rw [hwp_eq]; iintro Hwp
  ihave Hc := Hcore $$ %Ψ_out
  irevert Hc; try unfold lfn_wp live_fn_wp
  iintro Hc
  iapply Hc $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([]) %callee_ret_ty
    [] [Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold nullaryByValLFnSpec
      isplitr; · ipureintro; rfl
      iframe Hpool_u Hwp
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold nullaryByValLFnSpec at Hpost
    icases Hpost with ⟨%y_l1, %y_hi, %hrel_y, Hown_out, Hpool_u', Hψ⟩
    let res_val := cast (hT0.trans hT_out) y_l1
    iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hown_out Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
        iexists res_val, ({} : CallBindCursor T GF Eff pc), ({} : DagWirePreds T GF Eff pc hvalid.ctx)
        isplitl [Hψ]; · iexact Hψ
        isplitl [Hpool_u']; · iexact Hpool_u'
        rw [cnc_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]; dsimp only
        let a_ret : hvalid.ctx.carrier info.sig.output := cast (by rw [hnoMut]; rfl) res_val
        isplitl [Hown_out]
        · have hret_eq : cast (by rw [hsigOut]) a_ret = cast hOutEq.symm y_l1 := by
            dsimp only [a_ret, res_val]; apply eq_of_heq
            exact (cast_heq _ _).trans ((cast_heq _ _).trans
              ((cast_heq (hT0.trans hT_out) _).trans (cast_heq hOutEq.symm _).symm))
          iapply (cnc_ownCallRet_borrowFree_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info
            a_ret rv τ_out hsigOut hnb_out hres_out y_hi (by rw [hret_eq]; exact hrel_y))
          iexact Hown_out
        · unfold ShrReturnWands; rw [hact]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hpool'

/-! ### 2.2 Shared-Borrow `Option<&'r0 T>` Call Engine (`BinaryHeap::peek`) -/

/-- Layer-2 `LFnSpec` for `BinaryHeap::peek<'r0>(&'r0 BinaryHeap<T, A>) -> Option<&'r0 T>`,
    supporting arbitrary `OptL1` via `ofOpt : Option ElemL1 → OptL1` and arbitrary `None`/`Some`
    enum discriminants `(discNone, discSome)` (defaulting to `(0, 1)`). -/
noncomputable def binaryHeapPeekLFnSpec {ElemL1 OptL1 : Type}
    (H_T H_heap : HiTyRel T GF Eff pc)
    (hHi_heap : H_heap.HiTy = List H_T.HiTy)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (ofOpt : Option ElemL1 → OptL1)
    (q : Qp) (p_heap : MrPlace)
    (xs_l1 : List ElemL1) (xs_hi : List H_T.HiTy)
    (w_heap : H_heap.ShrWit) (u_heap : LLBCVal)
    (relElem : ElemL1 → H_T.HiTy → Prop)
    (Ψ : OptL1 → IProp GF)
    (discNone : Int := 0) (discSome : Int := 1) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p_heap.ptr, .Ptr (.Ref .Immutable H_heap.semInterp.resolvedTy.pointee))] ∧
      p_heap.aligned = true⌝ ∗
    H_heap.shrHiPlace γt q p_heap (cast hHi_heap.symm xs_hi) w_heap u_heap ∗
    PlaceInboundsFor H_heap p_heap ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost (binaryHeap_peek_as_itree (Eff := Eff) ofOpt xs_l1) Ψ)
  Post γt rv := iprop(
    ∃ ty_ret : _root_.MiniRust.Ty,
      (⌜xs_l1 = [] ∧ xs_hi = [] ∧ mrEnumParts? rv ty_ret = some (discNone, [])⌝ ∗
        H_heap.shrHiPlace γt q p_heap (cast hHi_heap.symm xs_hi) w_heap u_heap ∗
        NaPool γt (↑unsyncN) ∗
        Ψ (ofOpt none)) ∨
      (∃ (hd_l1 : ElemL1) (rest_l1 : List ElemL1) (hd_hi : H_T.HiTy) (rest_hi : List H_T.HiTy)
          (p_elem : MrPlace) (w_elem : H_T.ShrWit) (u_elem : LLBCVal),
        ⌜xs_l1 = hd_l1 :: rest_l1 ∧ xs_hi = hd_hi :: rest_hi ∧ relElem hd_l1 hd_hi ∧
          p_elem.aligned = true ∧
          mrEnumParts? rv ty_ret =
            some (discSome, [(.Ptr p_elem.ptr, .Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee))])⌝ ∗
        H_T.shrHiPlace γt q p_elem hd_hi w_elem u_elem ∗
        PlaceInboundsFor H_T p_elem ∗
        (H_T.shrHiPlace γt q p_elem hd_hi w_elem u_elem -∗
          H_heap.shrHiPlace γt q p_heap (cast hHi_heap.symm xs_hi) w_heap u_heap) ∗
        NaPool γt (↑unsyncN) ∗
        Ψ (ofOpt (some hd_l1))))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
noncomputable def binaryHeapPeekPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (heapTy optRefTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref (.free 0) heapTy .Shared])
    (hsigOut : info.sig.output = optRefTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (ElemCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hheap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d heapTy adtMap = List (ElemCar tyC cV d))
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optRefTy adtMap = OptCar tyC cV d)
    (ofOpt : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      Option (ElemCar tyC cV d) → OptCar tyC cV d) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals _layouts dicts param =>
    let xs_in : List (ElemCar tyCarriers constVals dicts) :=
      cast (by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsigIn]; dsimp only [List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, hheap_car tyCarriers constVals dicts]) param
    cast (by
      simp only [ReturnAndBackTuple, hinf, hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut]
      exact congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) (hopt_car tyCarriers constVals dicts).symm)
      (binaryHeap_peek_as_itree (Eff := Eff) (ofOpt tyCarriers constVals dicts) xs_in)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem bhop_adt_opt_ref_hasBorrows (optId : TypeDeclId) (ρ : RegionVar)
    (elemTy : SymTy) (optTrs : List SymTraitRef) :
    (SymTy.adt optId [] [.ref ρ elemTy .Shared] [] optTrs).hasBorrows = true := by
  rw [SymTy.hasBorrows.eq_def]
  simp only [List.attach_cons, List.any_cons]
  rw [SymTy.hasBorrows.eq_def]
  rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem bhop_ownCallRet_optShrRef_none {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (info : InferredSigSlots)
    (optId : TypeDeclId) (elemTy : SymTy) (optTrs : List SymTraitRef)
    (discNone : Int) (vidNone : VariantId)
    (hsigOut : info.sig.output = .adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs)
    (hprojMut : (SymTy.adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs).projMutActiveRegions = [])
    (hkrate : env.krate = krate)
    (hnot_struct : structFieldSymTys? krate optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs = none)
    (henum_none : ∃ vdNone : VariantDecl,
      enumAdtVariantFields? krate [] optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
        vidNone (some discNone) ctx.aliasFuel = some (vdNone, []))
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue) (ty_ret : _root_.MiniRust.Ty)
    (hop_pop : opaqueSpec.popAdt? ctx optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
      (cast (by rw [hsigOut]) a_ret) ({} : CallBindCursor T GF Eff pc) = none)
    (hop_own : opaqueSpec.ownAdt? ctx γt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
      (cast (by rw [hsigOut]) a_ret) rv ty_ret ({} : CallBindCursor T GF Eff pc) = none)
    (hunpack_none : ctx.adtCodec.unpackVariant? optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
      (cast (by rw [hsigOut]) a_ret) = some (vidNone, discNone, ⟨[], ()⟩))
    (hmr : mrEnumParts? rv ty_ret = some (discNone, [])) :
    ⊢@{IProp GF} OwnCallRet env ctx bridge opaqueSpec ({} : CallBindCursor T GF Eff pc) γt a_ret rv := by
  rcases henum_none with ⟨vdNone, henum_none⟩
  have hhb : (SymTy.adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs).hasBorrows = true :=
    bhop_adt_opt_ref_hasBorrows optId (.free 0) elemTy optTrs
  unfold OwnCallRet
  have hpop_congr :
      ∀ (τ₁ τ₂ : SymTy) (_ : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
        popCallValBindsVal ctx opaqueSpec γt false τ₁ v₁ ({} : CallBindCursor T GF Eff pc) =
        popCallValBindsVal ctx opaqueSpec γt false τ₂ v₂ ({} : CallBindCursor T GF Eff pc) := by
    rintro _ _ rfl _ _ he; cases he; rfl
  have hcore_congr :
      ∀ (τ₁ τ₂ : SymTy) (_ : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ v₁ rv ty_ret ({} : CallBindCursor T GF Eff pc) =
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ v₂ rv ty_ret ({} : CallBindCursor T GF Eff pc) := by
    rintro _ _ rfl _ _ he; cases he; rfl
  rw [hpop_congr _ _ hsigOut a_ret (cast (by rw [hsigOut]) a_ret) (cast_heq _ _).symm]
  have hpop_proj :
      popProjAdtBinds krate ctx 32 (.adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs)
        (cast (by rw [hsigOut]) a_ret) (fun _ => []) ({} : CallBindCursor T GF Eff pc) none =
        (true, fun _ => [], {}) := by
    rw [popProjAdtBinds.eq_def]
    simp only [hhb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hnot_struct, hunpack_none, henum_none, ↓reduceDIte]
    rw [popProjAdtBindsList.eq_def]; rfl
  have hpop_top :
      popCallValBindsVal ctx opaqueSpec γt false (.adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs)
        (cast (by rw [hsigOut]) a_ret) ({} : CallBindCursor T GF Eff pc) =
        (true, {}) := by
    rw [popCallValBindsVal.eq_def]
    simp only [hhb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hop_pop, hprojMut]; dsimp only [popCallProjMutBindsForRegs]
    rw [hpop_proj]
  rw [hpop_top]; dsimp only
  iexists ty_ret
  isplitr; · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hcore_eq :
      ownCallValCore env ctx bridge opaqueSpec γt 32 false info.sig.output a_ret rv ty_ret
        ({} : CallBindCursor T GF Eff pc) =
      iprop(⌜true = true ∧ true = true ∧ ∀ ρ : RegionVar, ([] : List (MutPlaceBind T GF Eff pc)) = []⌝ ∗
        ownProjAdtValCore env ctx bridge γt 32
          (.adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs)
          (cast (by rw [hsigOut]) a_ret) rv ty_ret (fun _ => []) {} none) := by
    rw [hcore_congr _ _ hsigOut a_ret (cast (by rw [hsigOut]) a_ret) (cast_heq _ _).symm,
      ownCallValCore.eq_def]
    simp only [hhb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hop_own, hprojMut]; dsimp only [popCallProjMutBindsForRegs]
    have hpop_proj_env :
        popProjAdtBinds env.krate ctx 32 (.adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs)
          (cast (by rw [hsigOut]) a_ret) (fun _ => []) ({} : CallBindCursor T GF Eff pc) none =
          (true, fun _ => [], {}) := by
      rw [hkrate]; exact hpop_proj
    rw [hpop_proj_env]; simp only
  rw [hcore_eq]
  isplitr; · ipureintro; exact ⟨rfl, rfl, fun _ => rfl⟩
  rw [ownProjAdtValCore.eq_def]
  have hnot_struct_env : structFieldSymTys? env.krate optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs = none := by
    rw [hkrate]; exact hnot_struct
  have henum_none_env : enumAdtVariantFields? env.krate [] optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
      vidNone (some discNone) ctx.aliasFuel = some (vdNone, []) := by
    rw [hkrate]; exact henum_none
  simp only [hhb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hnot_struct_env, hunpack_none, hmr, beq_self_eq_true, henum_none_env, ↓reduceDIte,
    List.length_nil]
  rw [ownProjAdtValListCore.eq_def]; dsimp only [unpackRightProd]; itrivial

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem bhop_ownCallRet_optShrRef_some {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (info : InferredSigSlots)
    (optId : TypeDeclId) (elemTy : SymTy) (optTrs : List SymTraitRef)
    (hnb_elem : elemTy.hasBorrows = false)
    {H_T : HiTyRel T GF Eff pc} (hres_T : env.resolve? elemTy = some H_T)
    (discSome : Int) (vidSome : VariantId)
    (hsigOut : info.sig.output = .adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs)
    (hprojMut : (SymTy.adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs).projMutActiveRegions = [])
    (hkrate : env.krate = krate)
    (hnot_struct : structFieldSymTys? krate optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs = none)
    (henum_some : ∃ vdSome : VariantDecl,
      enumAdtVariantFields? krate [] optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
        vidSome (some discSome) ctx.aliasFuel = some (vdSome, [SymTy.ref (.free 0) elemTy .Shared]))
    (a_ret : ctx.carrier info.sig.output)
    (a_ref : ctx.carrier (SymTy.ref (.free 0) elemTy .Shared))
    (b_ret : ShrPlaceBind T GF Eff pc)
    (hb_ty : b_ret.innerTy = elemTy) (hb_H : b_ret.H_in = H_T) (hb_al : b_ret.place.aligned = true)
    (hrel : bridge.rel elemTy H_T hres_T
      (cast (ctx.carrier_ref (.free 0) elemTy .Shared) a_ref) (hb_H ▸ b_ret.a_hi))
    (rv : MrValue) (ty_ret : _root_.MiniRust.Ty)
    (retCur : CallBindCursor T GF Eff pc)
    (hretCur : retCur = { shrBinds := fun r => if r == .free 0 then [b_ret] else [] })
    (hop_pop : opaqueSpec.popAdt? ctx optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
      (cast (by rw [hsigOut]) a_ret) retCur = none)
    (hop_own : opaqueSpec.ownAdt? ctx γt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
      (cast (by rw [hsigOut]) a_ret) rv ty_ret retCur = none)
    (hunpack_some : ctx.adtCodec.unpackVariant? optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
      (cast (by rw [hsigOut]) a_ret) = some (vidSome, discSome, ⟨[SymTy.ref (.free 0) elemTy .Shared], a_ref⟩))
    (hmr : mrEnumParts? rv ty_ret =
      some (discSome, [(.Ptr b_ret.place.ptr, .Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee))])) :
    (b_ret.loan ↦addr b_ret.place) ∗
      b_ret.H_in.shrHiPlace γt b_ret.q b_ret.place b_ret.a_hi b_ret.w b_ret.u ∗
      PlaceInboundsFor b_ret.H_in b_ret.place ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv := by
  rcases henum_some with ⟨vdSome, henum_some⟩
  have hhb : (SymTy.adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs).hasBorrows = true :=
    bhop_adt_opt_ref_hasBorrows optId (.free 0) elemTy optTrs
  have href_hb : (SymTy.ref (.free 0) elemTy .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  let curAfter : CallBindCursor T GF Eff pc :=
    { retCur with shrBinds := fun r => if r == .free 0 then [] else retCur.shrBinds r }
  have hpop_shr : popCallShrBind retCur (.free 0) = (some b_ret, curAfter) := by
    subst hretCur; unfold popCallShrBind; simp [curAfter]
  have hcurAfter_empty : ∀ ρ, curAfter.mutBinds ρ = [] ∧ curAfter.nestedMutBinds ρ = [] ∧
      curAfter.shrBinds ρ = [] ∧ curAfter.compoundShrBinds ρ = [] ∧
      curAfter.projMutBinds ρ = [] ∧ curAfter.nestedProjMutBinds ρ = [] := by
    intro ρ; subst hretCur
    by_cases hρ : ρ == .free 0 <;> simp [curAfter, hρ]
  have hpop_ref :
      popProjAdtBinds krate ctx 31 (SymTy.ref (.free 0) elemTy .Shared) a_ref (fun _ => []) retCur none =
        (true, fun _ => [], curAfter) := by
    rw [popProjAdtBinds.eq_def]
    simp only [href_hb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hnb_elem, Bool.not_false, hpop_shr, Option.isSome_some]
  have hpop_proj :
      popProjAdtBinds krate ctx 32 (.adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs)
        (cast (by rw [hsigOut]) a_ret) (fun _ => []) retCur none =
        (true, fun _ => [], curAfter) := by
    rw [popProjAdtBinds.eq_def]
    simp only [hhb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hnot_struct, hunpack_some, henum_some, ↓reduceDIte, cast_eq]
    rw [popProjAdtBindsList.eq_def]
    simp only [unpackRightProd, ↓reduceDIte, cast_eq, hpop_ref]
    rw [popProjAdtBindsList.eq_def]
  have hpop_top :
      popCallValBindsVal ctx opaqueSpec γt false (.adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs)
        (cast (by rw [hsigOut]) a_ret) retCur = (true, curAfter) := by
    rw [popCallValBindsVal.eq_def]
    simp only [hhb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hop_pop, hprojMut]; dsimp only [popCallProjMutBindsForRegs]
    rw [hpop_proj]
  unfold OwnCallRet
  have hpop_congr :
      ∀ (τ₁ τ₂ : SymTy) (_ : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
        popCallValBindsVal ctx opaqueSpec γt false τ₁ v₁ retCur =
        popCallValBindsVal ctx opaqueSpec γt false τ₂ v₂ retCur := by
    rintro _ _ rfl _ _ he; cases he; rfl
  have hcore_congr :
      ∀ (τ₁ τ₂ : SymTy) (_ : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ v₁ rv ty_ret retCur =
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ v₂ rv ty_ret retCur := by
    rintro _ _ rfl _ _ he; cases he; rfl
  rw [hpop_congr _ _ hsigOut a_ret (cast (by rw [hsigOut]) a_ret) (cast_heq _ _).symm, hpop_top]; dsimp only
  iintro ⟨Haddr, Hshr, Hinb⟩
  iexists ty_ret
  isplitr; · ipureintro; exact ⟨rfl, hcurAfter_empty⟩
  have hcore_eq :
      ownCallValCore env ctx bridge opaqueSpec γt 32 false info.sig.output a_ret rv ty_ret retCur =
      iprop(⌜true = true ∧ true = true ∧ ∀ ρ : RegionVar, ([] : List (MutPlaceBind T GF Eff pc)) = []⌝ ∗
        ownProjAdtValCore env ctx bridge γt 32
          (.adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs)
          (cast (by rw [hsigOut]) a_ret) rv ty_ret (fun _ => []) retCur none) := by
    rw [hcore_congr _ _ hsigOut a_ret (cast (by rw [hsigOut]) a_ret) (cast_heq _ _).symm,
      ownCallValCore.eq_def]
    simp only [hhb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hop_own, hprojMut]; dsimp only [popCallProjMutBindsForRegs]
    have hpop_proj_env :
        popProjAdtBinds env.krate ctx 32 (.adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs)
          (cast (by rw [hsigOut]) a_ret) (fun _ => []) retCur none =
          (true, fun _ => [], curAfter) := by
      rw [hkrate]; exact hpop_proj
    rw [hpop_proj_env]; simp only
  rw [hcore_eq]
  isplitr; · ipureintro; exact ⟨rfl, rfl, fun _ => rfl⟩
  rw [ownProjAdtValCore.eq_def]
  have hnot_struct_env : structFieldSymTys? env.krate optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs = none := by
    rw [hkrate]; exact hnot_struct
  have henum_some_env : enumAdtVariantFields? env.krate [] optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
      vidSome (some discSome) ctx.aliasFuel = some (vdSome, [SymTy.ref (.free 0) elemTy .Shared]) := by
    rw [hkrate]; exact henum_some
  simp only [hhb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hnot_struct_env, hunpack_some, hmr, beq_self_eq_true, henum_some_env, ↓reduceDIte,
    List.length_singleton, cast_eq]
  rw [ownProjAdtValListCore.eq_def]
  simp only [unpackRightProd, ↓reduceDIte, cast_eq]
  rw [ownProjAdtValListCore.eq_def]
  isplitl [Haddr Hshr Hinb]
  · rw [ownProjAdtValCore.eq_def]
    simp only [href_hb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hnb_elem, Bool.not_false, hpop_shr]
    split
    · rename_i hnone; rw [hres_T] at hnone; cases hnone
    · rename_i H_in hres_in
      have hHeq : H_in = H_T := Option.some.inj (hres_in.symm.trans hres_T)
      subst hHeq
      iexists hb_H
      isplitr
      · ipureintro
        exact ⟨trivial, rfl, hb_al, by rw [hb_ty], by rw [hb_ty]; exact hnb_elem, hrel⟩
      iframe Haddr Hshr Hinb
  · itrivial

/-- Lift `binaryHeapPeekLFnSpec` cleanly into `OwnStateSpecs.aeneasPolyFnSpec`, handling both
    `None` (`retCur = {}`) and `Some` (`retCur.shrBinds (.free 0) = [b_ret]`) together with
    `ShrReturnWands` restoration of `&'r0 BinaryHeap<T, A>`. -/
theorem binaryHeapPeek_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (heapTy elemTy : SymTy) (optId : TypeDeclId) (optTrs : List SymTraitRef)
    (hsigIn : info.sig.inputs = [.ref (.free 0) heapTy .Shared])
    (hsigOut : info.sig.output = .adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [.free 0])
    (hnb_heap : heapTy.hasBorrows = false) (hnb_elem : elemTy.hasBorrows = false)
    (hprojMut : (SymTy.adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs).projMutActiveRegions = [])
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hkrate : hvalid.env.krate = krate)
    (ElemCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hheap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d heapTy adtMap = List (ElemCar tyC cV d))
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d (.adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs) adtMap =
        OptCar tyC cV d)
    (helem_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d elemTy adtMap = ElemCar tyC cV d)
    (ofOpt : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      Option (ElemCar tyC cV d) → OptCar tyC cV d)
    {H_T H_heap : HiTyRel T GF Eff pc}
    (hres_T : hvalid.env.resolve? elemTy = some H_T)
    (hres_heap : hvalid.env.resolve? heapTy = some H_heap)
    (hHi_heap : H_heap.HiTy = List H_T.HiTy)
    (discNone : Int) (vidNone : VariantId) (discSome : Int) (vidSome : VariantId)
    (hnot_struct : structFieldSymTys? krate optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs = none)
    (henum_none : ∃ vdNone : VariantDecl,
      enumAdtVariantFields? krate [] optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
        vidNone (some discNone) hvalid.ctx.aliasFuel = some (vdNone, []))
    (henum_some : ∃ vdSome : VariantDecl,
      enumAdtVariantFields? krate [] optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
        vidSome (some discSome) hvalid.ctx.aliasFuel =
          some (vdSome, [SymTy.ref (.free 0) elemTy .Shared]))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty)
    (hop_pop : ∀ a cur,
      opaqueSpec.popAdt? hvalid.ctx optId [] [.ref (.free 0) elemTy .Shared] [] optTrs a cur = none)
    (hop_own : ∀ γt a mv ty cur,
      opaqueSpec.ownAdt? hvalid.ctx γt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs a mv ty cur = none)
    (hunpack_none :
      let hOptEq : hvalid.ctx.carrier (.adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs) =
        OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
        unfold PolyTyCtx.carrier; rw [hadt]; exact hopt_car _ _ _
      hvalid.ctx.adtCodec.unpackVariant? optId [] [.ref (.free 0) elemTy .Shared] [] optTrs
        (cast hOptEq.symm (ofOpt _ _ hvalid.ctx.dicts none)) = some (vidNone, discNone, ⟨[], ()⟩))
    (hunpack_some :
      let ElemT := ElemCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
      let hOptEq : hvalid.ctx.carrier (.adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs) =
        OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
        unfold PolyTyCtx.carrier; rw [hadt]; exact hopt_car _ _ _
      let hRefEq : hvalid.ctx.carrier (.ref (.free 0) elemTy .Shared) = ElemT := by
        rw [hvalid.ctx.carrier_ref]; unfold PolyTyCtx.carrier; rw [hadt]; exact helem_car _ _ _
      ∀ x : ElemT,
        hvalid.ctx.adtCodec.unpackVariant? optId [] [.ref (.free 0) elemTy .Shared] [] optTrs
          (cast hOptEq.symm (ofOpt _ _ hvalid.ctx.dicts (some x))) =
          some (vidSome, discSome, ⟨[.ref (.free 0) elemTy .Shared], cast hRefEq.symm x⟩)) :
    let ElemT := ElemCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
    let OptT := OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
    let hHeapEq : hvalid.ctx.carrier heapTy = List ElemT := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hheap_car _ _ _
    let hElemEq : hvalid.ctx.carrier elemTy = ElemT := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact helem_car _ _ _
    (∀ (q : Qp) (p_heap : MrPlace) (xs_l1 : List ElemT) (xs_hi : List H_T.HiTy)
        (w_heap : H_heap.ShrWit) (u_heap : LLBCVal)
        (_ : hvalid.bridge.rel heapTy H_heap hres_heap
          (cast hHeapEq.symm xs_l1) (cast hHi_heap.symm xs_hi))
        (Ψ : OptT → IProp GF),
      lfn_wp pc TermPost func
        (binaryHeapPeekLFnSpec H_T H_heap hHi_heap MSpecs TermPost
          (ofOpt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
          q p_heap xs_l1 xs_hi w_heap u_heap
          (fun x_l1 x_hi => hvalid.bridge.rel elemTy H_T hres_T (cast hElemEq.symm x_l1) x_hi)
          Ψ discNone discSome)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (binaryHeapPeekPolyITreeModel info hinf heapTy
            (.adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs)
            hsigIn hsigOut hnoMut ElemCar OptCar hheap_car hopt_car ofOpt)
          binds hadt opaqueSpec) := by
  intro ElemT OptT hHeapEq hElemEq
  let optTy := SymTy.adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs
  have hOptEq : hvalid.ctx.carrier optTy = OptT := by
    unfold PolyTyCtx.carrier; rw [hadt]; exact hopt_car _ _ _
  have hRefEq : hvalid.ctx.carrier (.ref (.free 0) elemTy .Shared) = ElemT := by
    rw [hvalid.ctx.carrier_ref]; exact hElemEq
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (cnc_ownCallArgs_1_shr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.free 0) heapTy hsigIn hnb_heap hres_heap) $$ HownArgs with
    ⟨%b_in, %hH_in, %⟨hargs_eq, hshr_binds, hcomp_binds, hal_in, hrel_in⟩, #Haddr_in, Hshr_in, #Hinb_in⟩
  subst hargs_eq
  rcases b_in with ⟨b_inner, b_H, b_pl, b_ln, b_q, b_ahi, b_w, b_u⟩
  dsimp only at hH_in hal_in hrel_in ⊢
  subst b_H
  let xs_hi : List H_T.HiTy := cast hHi_heap b_ahi
  have hb_ahi_eq : cast hHi_heap.symm xs_hi = b_ahi := by
    dsimp only [xs_hi]; rw [cast_cast, cast_eq]
  let xs_l1 : List ElemT :=
    cast hHeapEq (cast (hvalid.ctx.carrier_ref (.free 0) heapTy .Shared)
      (cast (by rw [hsigIn]; rfl) binds.a_args))
  have hrel_xs : hvalid.bridge.rel heapTy H_heap hres_heap
      (cast hHeapEq.symm xs_l1) (cast hHi_heap.symm xs_hi) := by
    dsimp only [xs_l1]; rw [hb_ahi_eq, cast_cast, cast_eq]; exact hrel_in
  have hT0 : OptT =
      ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
    dsimp only [OptT]; simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, hopt_car]
  have hT_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
    unfold ReturnAndBackTuple; rw [hinf]; dsimp only
    unfold PolyTyCtx.carrier; rw [hadt]
  have hxs_param_eq :
      cast (by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsigIn]; dsimp only [List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, hheap_car _ _ _])
        (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) = xs_l1 := by
    dsimp only [xs_l1]; apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).trans
      ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq hHeapEq _).symm)))
  let Ψ_out : OptT → IProp GF := fun y => binds.Ψ (cast (hT0.trans hT_out) y)
  have hwp_eq :
      wpWith (MSpecs γt) ⊤ TermPost
        ((fun a_args =>
          cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (binaryHeapPeekPolyITreeModel info hinf heapTy optTy
              hsigIn hsigOut hnoMut ElemCar OptCar hheap_car hopt_car ofOpt
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args) binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost
        (binaryHeap_peek_as_itree (Eff := Eff)
          (ofOpt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) xs_l1) Ψ_out := by
    dsimp only [binaryHeapPeekPolyITreeModel]
    rw [hxs_param_eq]
    rw [bhop_wpWith_cast_eq _ hT_out, bhop_wpWith_cast_eq _ hT0]
    congr 1; funext y; dsimp only [Ψ_out]; rw [cast_cast]
  irevert Hwp; rw [hwp_eq]; iintro Hwp
  ihave Hc := Hcore $$ %b_q %b_pl %xs_l1 %xs_hi %b_w %b_u %hrel_xs %Ψ_out
  irevert Hc; try unfold lfn_wp live_fn_wp
  iintro Hc
  iapply Hc $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs
    %([(.Ptr b_pl.ptr, .Ptr (.Ref .Immutable H_heap.semInterp.resolvedTy.pointee))])
    %callee_ret_ty [] [Hshr_in Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold binaryHeapPeekLFnSpec
      isplitr; · ipureintro; exact ⟨rfl, hal_in⟩
      rw [hb_ahi_eq]
      iframe Hshr_in Hinb_in Hpool_u Hwp
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold binaryHeapPeekLFnSpec at Hpost
    icases Hpost with ⟨%ty_ret, Hnone | Hsome⟩
    · icases Hnone with ⟨%⟨_, _, hmr⟩, Hshr_back, Hpool_u', Hψ⟩
      irevert Hshr_back; rw [hb_ahi_eq]; iintro Hshr_back
      let y_none : OptT := ofOpt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts none
      let res_val := cast (hT0.trans hT_out) y_none
      iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hshr_back Hpool'] Hpts
      · ipureintro; exact hjmp
      · isplitr [Hpool']
        · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
          iexists res_val, ({} : CallBindCursor T GF Eff pc), ({} : DagWirePreds T GF Eff pc hvalid.ctx)
          isplitl [Hψ]; · iexact Hψ
          isplitl [Hpool_u']; · iexact Hpool_u'
          rw [cnc_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]; dsimp only
          let a_ret : hvalid.ctx.carrier info.sig.output := cast (by rw [hnoMut]; rfl) res_val
          have ha_ret_eq : cast (by rw [hsigOut]) a_ret = cast hOptEq.symm y_none := by
            dsimp only [a_ret, res_val]; apply eq_of_heq
            exact (cast_heq _ _).trans ((cast_heq _ _).trans
              ((cast_heq (hT0.trans hT_out) _).trans (cast_heq hOptEq.symm _).symm))
          isplitr [Hshr_back]
          · iapply (bhop_ownCallRet_optShrRef_none hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
              γt info optId elemTy optTrs discNone vidNone hsigOut hprojMut hkrate
              hnot_struct henum_none a_ret rv ty_ret
              (hop_pop _ _) (hop_own _ _ _ _ _)
              (by rw [ha_ret_eq]; exact hunpack_none) hmr)
          · iapply (ShrReturnWands_of_noCompound binds ({} : CallBindCursor T GF Eff pc) γt
              (by intro ρ hρ; rw [hact] at hρ; cases List.mem_singleton.mp hρ; exact hcomp_binds))
            rw [hact, BigSepL.bigSepL_singleton.to_eq]
            iintro _
            rw [hshr_binds, BigSepL.bigSepL_singleton.to_eq]
            iframe Haddr_in Hshr_back
        · iexact Hpool'
    · icases Hsome with
        ⟨%hd_l1, %_rest_l1, %hd_hi, %_rest_hi, %p_elem, %w_elem, %u_elem,
          %⟨_, _, hrel_hd, hal_el, hmr⟩, Hshr_el, #Hinb_el, Hwand, Hpool_u', Hψ⟩
      iapply threadWP_fupd
      imod (loanAddrTok_alloc p_elem) with ⟨%ℓ_ret, #Haddr_ret⟩
      imodintro
      let b_ret : ShrPlaceBind T GF Eff pc :=
        { innerTy := elemTy, H_in := H_T, q := b_q, place := p_elem, loan := ℓ_ret,
          a_hi := hd_hi, w := w_elem, u := u_elem }
      let retCur : CallBindCursor T GF Eff pc :=
        { shrBinds := fun r => if r == .free 0 then [b_ret] else [] }
      let y_some : OptT := ofOpt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (some hd_l1)
      let res_val := cast (hT0.trans hT_out) y_some
      iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hshr_el Hwand Hpool'] Hpts
      · ipureintro; exact hjmp
      · isplitr [Hpool']
        · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
          iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
          isplitl [Hψ]; · iexact Hψ
          isplitl [Hpool_u']; · iexact Hpool_u'
          rw [cnc_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]; dsimp only
          let a_ret : hvalid.ctx.carrier info.sig.output := cast (by rw [hnoMut]; rfl) res_val
          have ha_ret_eq : cast (by rw [hsigOut]) a_ret = cast hOptEq.symm y_some := by
            dsimp only [a_ret, res_val]; apply eq_of_heq
            exact (cast_heq _ _).trans ((cast_heq _ _).trans
              ((cast_heq (hT0.trans hT_out) _).trans (cast_heq hOptEq.symm _).symm))
          let a_ref : hvalid.ctx.carrier (.ref (.free 0) elemTy .Shared) := cast hRefEq.symm hd_l1
          have ha_ref_cast :
              cast (hvalid.ctx.carrier_ref (.free 0) elemTy .Shared) a_ref = cast hElemEq.symm hd_l1 := by
            dsimp only [a_ref]; apply eq_of_heq
            exact (cast_heq _ _).trans ((cast_heq hRefEq.symm _).trans (cast_heq hElemEq.symm _).symm)
          isplitl [Hshr_el]
          · iapply (bhop_ownCallRet_optShrRef_some hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
              γt info optId elemTy optTrs hnb_elem hres_T discSome vidSome hsigOut hprojMut hkrate
              hnot_struct henum_some a_ret a_ref b_ret rfl rfl hal_el
              (by rw [ha_ref_cast]; exact hrel_hd) rv ty_ret retCur rfl
              (hop_pop _ _) (hop_own _ _ _ _ _)
              (by rw [ha_ret_eq]; exact hunpack_some hd_l1) hmr)
            iframe Haddr_ret Hshr_el Hinb_el
          · iapply (ShrReturnWands_of_noCompound binds retCur γt
              (by intro ρ hρ; rw [hact] at hρ; cases List.mem_singleton.mp hρ; exact hcomp_binds))
            rw [hact, BigSepL.bigSepL_singleton.to_eq]
            have hret_shr : retCur.shrBinds (.free 0) = [b_ret] := by simp [retCur]
            rw [hret_shr, hshr_binds, BigSepL.bigSepL_singleton.to_eq, BigSepL.bigSepL_singleton.to_eq]
            iintro ⟨_, Hshr_ret⟩
            ihave Hshr_restored := Hwand $$ Hshr_ret
            irevert Hshr_restored; rw [hb_ahi_eq]; iintro Hshr_restored
            iframe Haddr_in Hshr_restored
        · iexact Hpool'

end NullaryAndPeekCallEngines

/-! ## Section 3: Crate-Parametric `ExternFunCharon` Builders (`new`, `peek`, `pop`, `push`) -/

section BinaryHeapExternBuilders

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

/-! ### 3.1 `mkBinaryHeapNewExternFunCharon` (`BinaryHeap::new() -> BinaryHeap<T0, Global>`) -/

/-- Resolution witness for `BinaryHeap::new() -> heapTy`. -/
structure BinaryHeapNewInstResolved
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (heapTy : SymTy)
    (ElemCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hheap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d heapTy adtMap = List (ElemCar tyC cV d))
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) : Type 1 where
  H_heap    : HiTyRel X86_64 GF Eff pc
  hres_heap : hvalid.env.resolve? heapTy = some H_heap

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem BinaryHeapNewInstResolved.h_heap_eq
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {heapTy : SymTy}
    {ElemCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type}
    {hheap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d heapTy adtMap = List (ElemCar tyC cV d)}
    {hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env}
    {hadt : hvalid.ctx.adtMap = adtMap}
    (_rw : BinaryHeapNewInstResolved heapTy ElemCar hheap_car hvalid hadt) :
    hvalid.ctx.carrier heapTy =
      List (ElemCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) := by
  unfold PolyTyCtx.carrier; rw [hadt]; exact hheap_car _ _ _

/-- Package `BinaryHeap::new() -> BinaryHeap<T0, Global>` as a crate-parametric `ExternFunCharon`. -/
noncomputable def mkBinaryHeapNewExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (heapTy : SymTy)
    (hsigIn : info.sig.inputs = []) (hsigOut : info.sig.output = heapTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (hnb_heap : heapTy.hasBorrows = false)
    (ElemCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hheap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d heapTy adtMap = List (ElemCar tyC cV d))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : BinaryHeapNewInstResolved heapTy ElemCar hheap_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (Ψ : List (ElemCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) → IProp GF),
            lfn_wp pc TermPost mfn
              (nullaryByValLFnSpec rw.H_heap MSpecs TermPost
                (binaryHeap_new_itree (Eff := Eff))
                (fun ys_l1 ys_hi => hvalid.bridge.rel heapTy rw.H_heap rw.hres_heap
                  (cast rw.h_heap_eq.symm ys_l1) ys_hi)
                Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        BinaryHeapNewInstResolved heapTy ElemCar hheap_car hvalid hadt) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := nullaryByValPolyITreeModel info hinf heapTy hsigIn hsigOut hnoMut
    (fun tyC cV {_lay} d => List (ElemCar tyC cV d))
    hheap_car
    (fun _ _ _ _ => binaryHeap_new_itree (Eff := Eff))
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (nullaryByVal_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      heapTy hsigIn hsigOut hnoMut hact hnb_heap hadt
      (fun tyC cV {_lay} d => List (ElemCar tyC cV d))
      hheap_car
      (fun _ _ _ _ => binaryHeap_new_itree (Eff := Eff))
      rw.hres_heap binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-! ### 3.2 `mkBinaryHeapPeekExternFunCharon` (`BinaryHeap::peek`, `Aoc2024Day09` `FD[26]`) -/

/-- Resolution witness for `BinaryHeap::peek(&'r0 BinaryHeap<T0, T1>) -> Option<&'r0 T0>`. -/
structure BinaryHeapPeekInstResolved
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (heapTy elemTy : SymTy) (optId : TypeDeclId) (optTrs : List SymTraitRef)
    (ElemCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d (.adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs) adtMap =
        OptCar tyC cV d)
    (helem_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d elemTy adtMap = ElemCar tyC cV d)
    (ofOpt : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      Option (ElemCar tyC cV d) → OptCar tyC cV d)
    (opaqueSpec : OpaqueBorrowAdtSpec X86_64 GF Eff pc)
    (discNone : Int) (vidNone : VariantId) (discSome : Int) (vidSome : VariantId)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) : Type 1 where
  H_T          : HiTyRel X86_64 GF Eff pc
  H_heap       : HiTyRel X86_64 GF Eff pc
  hres_T       : hvalid.env.resolve? elemTy = some H_T
  hres_heap    : hvalid.env.resolve? heapTy = some H_heap
  hHi_heap     : H_heap.HiTy = List H_T.HiTy
  hkrate       : hvalid.env.krate = krate
  hnot_struct  : structFieldSymTys? krate optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs = none
  henum_none   : ∃ vdNone : VariantDecl,
    enumAdtVariantFields? krate [] optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
      vidNone (some discNone) hvalid.ctx.aliasFuel = some (vdNone, [])
  henum_some   : ∃ vdSome : VariantDecl,
    enumAdtVariantFields? krate [] optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
      vidSome (some discSome) hvalid.ctx.aliasFuel =
        some (vdSome, [SymTy.ref (.free 0) elemTy .Shared])
  hop_pop      : ∀ a cur,
    opaqueSpec.popAdt? hvalid.ctx optId [] [.ref (.free 0) elemTy .Shared] [] optTrs a cur = none
  hop_own      : ∀ γt a mv ty cur,
    opaqueSpec.ownAdt? hvalid.ctx γt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs a mv ty cur = none
  hunpack_none :
    let hOptEq : hvalid.ctx.carrier (.adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs) =
      OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hopt_car _ _ _
    hvalid.ctx.adtCodec.unpackVariant? optId [] [.ref (.free 0) elemTy .Shared] [] optTrs
      (cast hOptEq.symm (ofOpt _ _ hvalid.ctx.dicts none)) = some (vidNone, discNone, ⟨[], ()⟩)
  hunpack_some :
    let ElemT := ElemCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
    let hOptEq : hvalid.ctx.carrier (.adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs) =
      OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hopt_car _ _ _
    let hRefEq : hvalid.ctx.carrier (.ref (.free 0) elemTy .Shared) = ElemT := by
      rw [hvalid.ctx.carrier_ref]; unfold PolyTyCtx.carrier; rw [hadt]; exact helem_car _ _ _
    ∀ x : ElemT,
      hvalid.ctx.adtCodec.unpackVariant? optId [] [.ref (.free 0) elemTy .Shared] [] optTrs
        (cast hOptEq.symm (ofOpt _ _ hvalid.ctx.dicts (some x))) =
        some (vidSome, discSome, ⟨[.ref (.free 0) elemTy .Shared], cast hRefEq.symm x⟩)

/-- Package `BinaryHeap::peek(&'r0 BinaryHeap<T0, T1>) -> Option<&'r0 T0>` (`Aoc2024Day09` `FD[26]`)
    as a crate-parametric `ExternFunCharon` polymorphic over `OptCar` (`Option` or `EnumCarrier`). -/
noncomputable def mkBinaryHeapPeekExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (heapTy elemTy : SymTy) (optId : TypeDeclId) (optTrs : List SymTraitRef)
    (hsigIn : info.sig.inputs = [.ref (.free 0) heapTy .Shared])
    (hsigOut : info.sig.output = .adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [.free 0])
    (hnb_heap : heapTy.hasBorrows = false) (hnb_elem : elemTy.hasBorrows = false)
    (hprojMut : (SymTy.adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs).projMutActiveRegions = [])
    (ElemCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hheap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d heapTy adtMap = List (ElemCar tyC cV d))
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d (.adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs) adtMap =
        OptCar tyC cV d)
    (helem_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d elemTy adtMap = ElemCar tyC cV d)
    (ofOpt : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      Option (ElemCar tyC cV d) → OptCar tyC cV d)
    (discNone : Int := 0) (vidNone : VariantId := 0)
    (discSome : Int := 1) (vidSome : VariantId := 1)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : BinaryHeapPeekInstResolved heapTy elemTy optId optTrs ElemCar OptCar
            hopt_car helem_car ofOpt fnEnv.opaqueSpec discNone vidNone discSome vidSome hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          let ElemT := ElemCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
          let OptT := OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
          let hHeapEq : hvalid.ctx.carrier heapTy = List ElemT := by
            unfold PolyTyCtx.carrier; rw [hadt]; exact hheap_car _ _ _
          let hElemEq : hvalid.ctx.carrier elemTy = ElemT := by
            unfold PolyTyCtx.carrier; rw [hadt]; exact helem_car _ _ _
          iprop(∀ (q : Qp) (p_heap : MrPlace) (xs_l1 : List ElemT) (xs_hi : List rw.H_T.HiTy)
            (w_heap : rw.H_heap.ShrWit) (u_heap : LLBCVal)
            (_ : hvalid.bridge.rel heapTy rw.H_heap rw.hres_heap
              (cast hHeapEq.symm xs_l1) (cast rw.hHi_heap.symm xs_hi))
            (Ψ : OptT → IProp GF),
            lfn_wp pc TermPost mfn
              (binaryHeapPeekLFnSpec rw.H_T rw.H_heap rw.hHi_heap MSpecs TermPost
                (ofOpt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
                q p_heap xs_l1 xs_hi w_heap u_heap
                (fun x_l1 x_hi => hvalid.bridge.rel elemTy rw.H_T rw.hres_T (cast hElemEq.symm x_l1) x_hi)
                Ψ discNone discSome)))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        BinaryHeapPeekInstResolved heapTy elemTy optId optTrs ElemCar OptCar
          hopt_car helem_car ofOpt fnEnv.opaqueSpec discNone vidNone discSome vidSome hvalid hadt) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := binaryHeapPeekPolyITreeModel info hinf heapTy
    (.adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs)
    hsigIn hsigOut hnoMut ElemCar OptCar hheap_car hopt_car ofOpt
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (binaryHeapPeek_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      heapTy elemTy optId optTrs hsigIn hsigOut hnoMut hact hnb_heap hnb_elem hprojMut
      hadt rw.hkrate ElemCar OptCar hheap_car hopt_car helem_car ofOpt
      rw.hres_T rw.hres_heap rw.hHi_heap discNone vidNone discSome vidSome
      rw.hnot_struct rw.henum_none rw.henum_some binds mfn fnEnv.opaqueSpec
      rw.hop_pop rw.hop_own rw.hunpack_none rw.hunpack_some)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-- Ready-made `mkCrateAdtCarrierMap` specialization of `mkBinaryHeapPeekExternFunCharon`
    with `OptCar := EnumCarrier [Unit, ElemCar ...]` and `ofOpt := optionToEnumCarrier`
    (`Batch 148 [P1-B148-2]`, `Aoc2024Day09` `FD[26]`). -/
noncomputable abbrev mkBinaryHeapPeekEnumExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (heapTy elemTy : SymTy) (optId : TypeDeclId) (optTrs : List SymTraitRef)
    (hsigIn : info.sig.inputs = [.ref (.free 0) heapTy .Shared])
    (hsigOut : info.sig.output = .adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [.free 0])
    (hnb_heap : heapTy.hasBorrows = false) (hnb_elem : elemTy.hasBorrows = false)
    (hprojMut : (SymTy.adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs).projMutActiveRegions = [])
    (ElemCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hheap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d heapTy adtMap = List (ElemCar tyC cV d))
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d (.adt optId [] [.ref (.free 0) elemTy .Shared] [] optTrs) adtMap =
        EnumCarrier [Unit, ElemCar tyC cV d])
    (helem_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d elemTy adtMap = ElemCar tyC cV d) :=
  mkBinaryHeapPeekExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind
    adtMap aliasFuel l1Env info hinf heapTy elemTy optId optTrs hsigIn hsigOut hnoMut hact
    hnb_heap hnb_elem hprojMut ElemCar
    (fun tyC cV {_lay} d => EnumCarrier [Unit, ElemCar tyC cV d])
    hheap_car hopt_car helem_car
    (fun _ _ {_lay} _ => optionToEnumCarrier)

/-! ### 3.3 `mkBinaryHeapPopExternFunCharon` (`BinaryHeap::pop`, `Aoc2024Day09` `FD[27]`) -/

/-- Resolution witness for `BinaryHeap::pop(&'r0 mut heapTy) -> optTy`
    (supporting Charon `0.1.341` `BinaryHeap<T0, T1>` with `Cl = 5` and `Option<T0>` with `Cl = 2`). -/
structure BinaryHeapPopInstResolved
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (heapTy optTy : SymTy)
    (ElemCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hheap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d heapTy adtMap = List (ElemCar tyC cV d))
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = OptCar tyC cV d)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) : Type 1 where
  H_heap    : HiTyRel X86_64 GF Eff pc
  H_opt     : HiTyRel X86_64 GF Eff pc
  hres_heap : hvalid.env.resolve? heapTy = some H_heap
  hres_opt  : hvalid.env.resolve? optTy = some H_opt
  her_heap  : SymEraseCompat hvalid.env hvalid.ctx hvalid.bridge heapTy H_heap

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem BinaryHeapPopInstResolved.h_heap_eq
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {heapTy optTy : SymTy}
    {ElemCar OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type}
    {hheap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d heapTy adtMap = List (ElemCar tyC cV d)}
    {hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = OptCar tyC cV d}
    {hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env}
    {hadt : hvalid.ctx.adtMap = adtMap}
    (_rw : BinaryHeapPopInstResolved heapTy optTy ElemCar OptCar hheap_car hopt_car hvalid hadt) :
    hvalid.ctx.carrier heapTy =
      List (ElemCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) := by
  unfold PolyTyCtx.carrier; rw [hadt]; exact hheap_car _ _ _

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem BinaryHeapPopInstResolved.h_opt_eq
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {heapTy optTy : SymTy}
    {ElemCar OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type}
    {hheap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d heapTy adtMap = List (ElemCar tyC cV d)}
    {hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = OptCar tyC cV d}
    {hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env}
    {hadt : hvalid.ctx.adtMap = adtMap}
    (_rw : BinaryHeapPopInstResolved heapTy optTy ElemCar OptCar hheap_car hopt_car hvalid hadt) :
    hvalid.ctx.carrier optTy =
      OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
  unfold PolyTyCtx.carrier; rw [hadt]; exact hopt_car _ _ _

/-- Package `BinaryHeap::pop(&'r0 mut BinaryHeap<T0, T1>) -> Option<T0>` (`Aoc2024Day09` `FD[27]`)
    as a crate-parametric `ExternFunCharon` polymorphic over `OptCar` (`Option` or `EnumCarrier`). -/
noncomputable def mkBinaryHeapPopExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (heapTy optTy : SymTy)
    (hsig : info.sig = oneMutBorrowSig heapTy optTy)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_heap : heapTy.hasBorrows = false) (hnb_opt : optTy.hasBorrows = false)
    (ElemCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hheap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d heapTy adtMap = List (ElemCar tyC cV d))
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = OptCar tyC cV d)
    (ofOpt : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      Option (ElemCar tyC cV d) → OptCar tyC cV d)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : BinaryHeapPopInstResolved heapTy optTy ElemCar OptCar hheap_car hopt_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_st : MrPlace)
            (xs_l1 : List (ElemCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts))
            (xs_hi : rw.H_heap.HiTy) (v_st : LLBCVal)
            (_ : hvalid.bridge.rel heapTy rw.H_heap rw.hres_heap (cast rw.h_heap_eq.symm xs_l1) xs_hi)
            (Ψ : (OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
                  List (ElemCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)) → IProp GF),
            lfn_wp pc TermPost mfn
              (oneMutBorrowStateLFnSpec rw.H_heap rw.H_opt MSpecs TermPost p_st xs_hi v_st
                (binaryHeap_pop_as_itree (Eff := Eff)
                  (ofOpt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) xs_l1)
                (fun xs'_l1 xs'_hi => hvalid.bridge.rel heapTy rw.H_heap rw.hres_heap
                  (cast rw.h_heap_eq.symm xs'_l1) xs'_hi)
                (fun o_l1 o_hi => hvalid.bridge.rel optTy rw.H_opt rw.hres_opt
                  (cast rw.h_opt_eq.symm o_l1) o_hi)
                Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        BinaryHeapPopInstResolved heapTy optTy ElemCar OptCar hheap_car hopt_car hvalid hadt) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := oneMutBorrowStatePolyITreeModel info hinf heapTy optTy hsig hinfo_eq hnb_heap hnb_opt
    (fun tyC cV {_lay} d => List (ElemCar tyC cV d))
    OptCar
    hheap_car hopt_car
    (fun tyC cV _lay d xs => binaryHeap_pop_as_itree (Eff := Eff) (ofOpt tyC cV d) xs)
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (oneMutBorrowState_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      heapTy optTy hsig hinfo_eq hnb_heap hnb_opt hadt
      (fun tyC cV {_lay} d => List (ElemCar tyC cV d))
      OptCar
      hheap_car hopt_car
      (fun tyC cV _lay d xs => binaryHeap_pop_as_itree (Eff := Eff) (ofOpt tyC cV d) xs)
      rw.hres_heap rw.hres_opt rw.her_heap binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-- Ready-made `mkCrateAdtCarrierMap` specialization of `mkBinaryHeapPopExternFunCharon`
    with `OptCar := EnumCarrier [Unit, ElemCar ...]` and `ofOpt := optionToEnumCarrier`
    (`Batch 148 [P1-B148-2]`, `Aoc2024Day09` `FD[27]`). -/
noncomputable abbrev mkBinaryHeapPopEnumExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (heapTy optTy : SymTy)
    (hsig : info.sig = oneMutBorrowSig heapTy optTy)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_heap : heapTy.hasBorrows = false) (hnb_opt : optTy.hasBorrows = false)
    (ElemCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hheap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d heapTy adtMap = List (ElemCar tyC cV d))
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = EnumCarrier [Unit, ElemCar tyC cV d]) :=
  mkBinaryHeapPopExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind
    adtMap aliasFuel l1Env info hinf heapTy optTy hsig hinfo_eq hnb_heap hnb_opt
    ElemCar (fun tyC cV {_lay} d => EnumCarrier [Unit, ElemCar tyC cV d])
    hheap_car hopt_car (fun _ _ {_lay} _ => optionToEnumCarrier)

/-! ### 3.4 `mkBinaryHeapPushExternFunCharon` (`BinaryHeap::push`, `Aoc2024Day09` `FD[28]`) -/

/-- Resolution witness for `BinaryHeap::push(&'r0 mut heapTy, elemTy) -> ()`
    (supporting Charon `0.1.341` `BinaryHeap<T0, T1>` with `Cl = 5`). -/
structure BinaryHeapPushInstResolved
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (heapTy elemTy : SymTy)
    (ElemCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hheap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d heapTy adtMap = List (ElemCar tyC cV d))
    (helem_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d elemTy adtMap = ElemCar tyC cV d)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) : Type 1 where
  H_T       : HiTyRel X86_64 GF Eff pc
  H_heap    : HiTyRel X86_64 GF Eff pc
  hres_T    : hvalid.env.resolve? elemTy = some H_T
  hres_heap : hvalid.env.resolve? heapTy = some H_heap
  her_heap  : SymEraseCompat hvalid.env hvalid.ctx hvalid.bridge heapTy H_heap

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem BinaryHeapPushInstResolved.h_heap_eq
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {heapTy elemTy : SymTy}
    {ElemCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type}
    {hheap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d heapTy adtMap = List (ElemCar tyC cV d)}
    {helem_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d elemTy adtMap = ElemCar tyC cV d}
    {hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env}
    {hadt : hvalid.ctx.adtMap = adtMap}
    (_rw : BinaryHeapPushInstResolved heapTy elemTy ElemCar hheap_car helem_car hvalid hadt) :
    hvalid.ctx.carrier heapTy =
      List (ElemCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) := by
  unfold PolyTyCtx.carrier; rw [hadt]; exact hheap_car _ _ _

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem BinaryHeapPushInstResolved.h_elem_eq
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {heapTy elemTy : SymTy}
    {ElemCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type}
    {hheap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d heapTy adtMap = List (ElemCar tyC cV d)}
    {helem_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d elemTy adtMap = ElemCar tyC cV d}
    {hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env}
    {hadt : hvalid.ctx.adtMap = adtMap}
    (_rw : BinaryHeapPushInstResolved heapTy elemTy ElemCar hheap_car helem_car hvalid hadt) :
    hvalid.ctx.carrier elemTy =
      ElemCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
  unfold PolyTyCtx.carrier; rw [hadt]; exact helem_car _ _ _

/-- Package `BinaryHeap::push(&'r0 mut BinaryHeap<T0, T1>, T0) -> ()` (`Aoc2024Day09` `FD[28]`)
    as a crate-parametric `ExternFunCharon`. -/
noncomputable def mkBinaryHeapPushExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (heapTy elemTy : SymTy)
    (hsig : info.sig = oneMutBorrowAndByValSig heapTy elemTy .unit)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_heap : heapTy.hasBorrows = false) (hnb_elem : elemTy.hasBorrows = false)
    (ElemCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hheap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d heapTy adtMap = List (ElemCar tyC cV d))
    (helem_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d elemTy adtMap = ElemCar tyC cV d)
    (extractElemLay : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      (layouts : Fin fd.generics.numTypes → RustLayout) →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → RustLayout)
    (extractOrd : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      (layouts : Fin fd.generics.numTypes → RustLayout) →
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) →
      CoreOrdMethods Eff (ElemCar tyCarriers constVals dicts))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : BinaryHeapPushInstResolved heapTy elemTy ElemCar hheap_car helem_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_st : MrPlace)
            (xs_l1 : List (ElemCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts))
            (item_l1 : ElemCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
            (xs_hi : rw.H_heap.HiTy) (v_st : LLBCVal) (item_hi : rw.H_T.HiTy)
            (_ : hvalid.bridge.rel heapTy rw.H_heap rw.hres_heap (cast rw.h_heap_eq.symm xs_l1) xs_hi)
            (_ : hvalid.bridge.rel elemTy rw.H_T rw.hres_T (cast rw.h_elem_eq.symm item_l1) item_hi)
            (Ψ : (Unit × List (ElemCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)) → IProp GF),
            lfn_wp pc TermPost mfn
              (oneMutBorrowAndByValLFnSpec rw.H_heap rw.H_T (unitHiTyRel pc) MSpecs TermPost
                p_st xs_hi v_st item_hi
                (binaryHeap_push_itree
                  (extractElemLay hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
                  (extractOrd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
                  xs_l1 item_l1)
                (fun xs'_l1 xs'_hi => hvalid.bridge.rel heapTy rw.H_heap rw.hres_heap
                  (cast rw.h_heap_eq.symm xs'_l1) xs'_hi)
                (fun u_l1 u_hi => hvalid.bridge.rel .unit (unitHiTyRel pc) (x86_resolve_unit hvalid.env)
                  (cast (sio_carrier_unit_eq hvalid hadt).symm u_l1) u_hi)
                Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        BinaryHeapPushInstResolved heapTy elemTy ElemCar hheap_car helem_car hvalid hadt) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := oneMutBorrowAndByValPolyITreeModel info hinf heapTy elemTy .unit
    hsig hinfo_eq hnb_heap hnb_elem sio_hb_unit
    (fun tyC cV {_lay} d => List (ElemCar tyC cV d))
    ElemCar
    (fun _ _ {_lay} _ => Unit)
    hheap_car helem_car (sio_evalHiCarrier_unit adtMap)
    (fun tyC cV lay d xs item =>
      binaryHeap_push_itree (extractElemLay tyC cV lay d) (extractOrd tyC cV lay d) xs item)
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (oneMutBorrowAndByVal_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      heapTy elemTy .unit hsig hinfo_eq hnb_heap hnb_elem sio_hb_unit hadt
      (fun tyC cV {_lay} d => List (ElemCar tyC cV d))
      ElemCar
      (fun _ _ {_lay} _ => Unit)
      hheap_car helem_car (sio_evalHiCarrier_unit adtMap)
      (fun tyC cV lay d xs item =>
        binaryHeap_push_itree (extractElemLay tyC cV lay d) (extractOrd tyC cV lay d) xs item)
      rw.hres_heap rw.hres_T (x86_resolve_unit hvalid.env) rw.her_heap
      binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end BinaryHeapExternBuilders

/-! ## Section 4: `<BinaryHeap<T, A> as Destruct>::DropGlue` & `[BinaryHeap<Reverse<usize>>; 10]` Drop Glue -/

section BinaryHeapAndArrayDropGlueSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
@[simp] theorem binaryHeapDropItree_pureDrop
    (H_T : HiTyRel T GF Eff pc) [hd : HiPureDrop H_T] :
    ∀ (xs : List H_T.HiTy), vecDropItree H_T xs = Pure.pure ()
  | [] => rfl
  | a :: xs => by
    dsimp only [vecDropItree]
    rw [hd.dropItree_eq a, binaryHeapDropItree_pureDrop H_T xs, pure_bind]

/-- Concrete Layer-2 `LFnSpec` for `<BinaryHeap<T, A> as Destruct>::DropGlue(&'0 mut BinaryHeap<T, A>)`
    (`Aoc2024Day09` `FD[140]`), matching `VecDropWP.vecDropGlueSpec` & `SliceAndIterOpsWP.arrayDropGlueSpec`. -/
noncomputable def binaryHeapDropGlueSpec
    (H_T : HiTyRel T GF Eff pc) (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_h : MrPlace) (xs : List H_T.HiTy) (v_heap : LLBCVal)
    (Ψ : Unit → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p_h.ptr, .Ptr (.Raw .None))] ∧
      p_h.ptr.metadata = none ∧
      p_h.aligned = true ∧
      p_h.ptr.thin_pointer.addr ≠ 0⌝ ∗
    NaPool γt (↑unsyncN) ∗
    (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst).ownHiPlace γt p_h xs v_heap ∗
    live_place_inbounds T p_h ((Target.ptrSize T).mulNat 3) ∗
    ITREE_WP[MSpecs γt; TermPost] (vecDropItree H_T xs) {{ Ψ }})
  Post γt rv := iprop(
    ⌜rv = .Tuple []⌝ ∗
    NaPool γt (↑unsyncN) ∗
    (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst).deinitPlace p_h ∗
    Ψ ())

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem bhop_placeInboundsFor_binaryHeapWithSem_live
    (H_T : HiTyRel T GF Eff pc) (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (heapAl : Align)
    (hlay : heapSem.resolvedTy.ty.layout? T =
      some (_root_.MiniRust.LayoutStrategy.Sized ((Target.ptrSize T).mulNat 3) heapAl))
    (p_h : MrPlace) :
    PlaceInboundsFor (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst) p_h ⊢@{IProp GF}
      live_place_inbounds T p_h ((Target.ptrSize T).mulNat 3) :=
  PlaceInboundsFor_sized_live hlay

/-- Lift `binaryHeapDropGlueSpec` directly into `OwnStateSpecs.dropGlueFnSpec`. -/
theorem dropGlueFnSpec_lfn_wp_of_binaryHeapDropGlueSpec
    (H_T : HiTyRel T GF Eff pc) (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (heapAl : Align)
    (hlay : heapSem.resolvedTy.ty.layout? T =
      some (_root_.MiniRust.LayoutStrategy.Sized ((Target.ptrSize T).mulNat 3) heapAl))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_h : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF) :
    (∀ v_heap : LLBCVal,
      lfn_wp pc TermPost func
        (binaryHeapDropGlueSpec H_T cmp elemSz elemAl heapSem br hZst MSpecs TermPost p_h xs v_heap Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (dropGlueFnSpec pc MSpecs TermPost
          (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst) .None p_h xs Ψ) := by
  unfold lfn_wp live_fn_wp
  iintro Hwp %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold dropGlueFnSpec at Hpre
  icases Hpre with ⟨%v_heap, %⟨ha, hmeta, hal, hnz⟩, Hown, #Hinb, Hpool_u, Hwp_it⟩
  have hmeta' : p_h.ptr.metadata = none := (placeMetaOkFor_none_iff p_h).mp hmeta
  icases (bhop_placeInboundsFor_binaryHeapWithSem_live H_T cmp elemSz elemAl heapSem br hZst
      heapAl hlay p_h) $$ Hinb with #Hinb'
  have h_drop_ent :
      ITREE_WP[MSpecs γt; TermPost]
        ((binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst).dropItree xs) {{ Ψ }} ⊢@{IProp GF}
        ITREE_WP[MSpecs γt; TermPost] (vecDropItree H_T xs) {{ Ψ }} := by
    rw [show (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst).dropItree xs =
        vecDropItree H_T xs from rfl]
  icases h_drop_ent $$ Hwp_it with Hwp_it
  iapply Hwp $$ %v_heap %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hown Hpool_u Hwp_it Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · iunfold binaryHeapDropGlueSpec
      isplitr; · ipureintro; exact ⟨ha, hmeta', hal, hnz⟩
      iframe Hpool_u Hown Hinb' Hwp_it
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold binaryHeapDropGlueSpec at Hpost
    icases Hpost with ⟨%hrv, Hpool_u', Hde, Hψ⟩
    iapply Hcont $$ %rv %cth [] [Hpool_u' Hde Hψ Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold dropGlueFnSpec; isplitr; · ipureintro; exact hrv
        iframe Hde Hpool_u' Hψ
      · iexact Hpool'

theorem dropGlueFnSpec_of_binaryHeapDropGlueSpec
    (H_T : HiTyRel T GF Eff pc) (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (heapAl : Align)
    (hlay : heapSem.resolvedTy.ty.layout? T =
      some (_root_.MiniRust.LayoutStrategy.Sized ((Target.ptrSize T).mulNat 3) heapAl))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_h : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF) :
    (∀ v_heap : LLBCVal,
      lfn_spec pc TermPost func
        (binaryHeapDropGlueSpec H_T cmp elemSz elemAl heapSem br hZst MSpecs TermPost p_h xs v_heap Ψ)) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (dropGlueFnSpec pc MSpecs TermPost
          (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst) .None p_h xs Ψ) := by
  unfold lfn_spec
  iintro #Hspec; imodintro
  iapply (dropGlueFnSpec_lfn_wp_of_binaryHeapDropGlueSpec H_T cmp elemSz elemAl heapSem br hZst
    heapAl hlay MSpecs TermPost func p_h xs Ψ)
  iintro %v_heap; iapply Hspec

/-- Pure-drop `[HiPureDrop H_T]` `<BinaryHeap<T, A> as Destruct>::DropGlue` `CrateDropGlueEntry`
    `lfn_wp` bridge inside `CrateFnSpecsCharon_loeb` (`Aoc2024Day09` `FD[140]`: `T = Reverse<usize>`). -/
theorem binaryHeapDropGlue_pureDrop_crate_lfn_wp
    {tbl : MonoTables} {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate}
    (H_T : HiTyRel T GF Eff pc) [HiPureDrop H_T]
    (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (heapAl : Align)
    (hlay : heapSem.resolvedTy.ty.layout? T =
      some (_root_.MiniRust.LayoutStrategy.Sized ((Target.ptrSize T).mulNat 3) heapAl))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (hBody :
      ∀ (p_h : MrPlace) (xs : List H_T.HiTy) (v_heap : LLBCVal) (Ψ : Unit → IProp GF),
        □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
          lfn_wp pc TermPost func
            (binaryHeapDropGlueSpec H_T cmp elemSz elemAl heapSem br hZst MSpecs TermPost p_h xs v_heap Ψ)) :
    ∀ (p_h : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF),
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        lfn_wp pc TermPost func
          (dropGlueFnSpec pc MSpecs TermPost
            (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst) .None p_h xs Ψ) := by
  intro p_h xs Ψ
  iintro #Hspecs
  iapply (dropGlueFnSpec_lfn_wp_of_binaryHeapDropGlueSpec H_T cmp elemSz elemAl heapSem br hZst
    heapAl hlay MSpecs TermPost func p_h xs Ψ)
  iintro %v_heap
  iapply (hBody p_h xs v_heap Ψ)
  iexact Hspecs

/-- Recursive element-destructor `<BinaryHeap<T, A> as Destruct>::DropGlue` `CrateDropGlueEntry`
    `lfn_wp` bridge inside `CrateFnSpecsCharon_loeb`: looks up `e_elem ∈ fnEnv.dropGlues`
    (`e_elem.H = H_T`) under `□ ▷ CrateFnSpecsCharon` and lifts into `dropGlueFnSpec`. -/
theorem binaryHeapDropGlue_elemLoop_crate_lfn_wp
    {tbl : MonoTables} {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate}
    (H_T : HiTyRel T GF Eff pc) (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (heapAl : Align)
    (hlay : heapSem.resolvedTy.ty.layout? T =
      some (_root_.MiniRust.LayoutStrategy.Sized ((Target.ptrSize T).mulNat 3) heapAl))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func elemDropFn : Function)
    {e_elem : CrateDropGlueEntry T GF Eff pc} (he_elem : e_elem ∈ fnEnv.dropGlues)
    (hH_elem : e_elem.H = H_T) (hmk_elem : e_elem.metaKind = .None)
    (hfn_elem : pc.env.prog.functions.get e_elem.fnName = some elemDropFn)
    (hBody :
      ∀ (p_h : MrPlace) (xs : List H_T.HiTy) (v_heap : LLBCVal) (Ψ : Unit → IProp GF),
        (∀ p_el x_el Φ_el,
          ▷ lfn_spec pc TermPost elemDropFn (dropGlueFnSpec pc MSpecs TermPost H_T .None p_el x_el Φ_el)) -∗
        lfn_wp pc TermPost func
          (binaryHeapDropGlueSpec H_T cmp elemSz elemAl heapSem br hZst MSpecs TermPost p_h xs v_heap Ψ)) :
    ∀ (p_h : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF),
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        lfn_wp pc TermPost func
          (dropGlueFnSpec pc MSpecs TermPost
            (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst) .None p_h xs Ψ) := by
  intro p_h xs Ψ
  iintro #Hspecs
  iapply (dropGlueFnSpec_lfn_wp_of_binaryHeapDropGlueSpec H_T cmp elemSz elemAl heapSem br hZst
    heapAl hlay MSpecs TermPost func p_h xs Ψ)
  iintro %v_heap
  iapply (hBody p_h xs v_heap Ψ)
  iintro %p_el %x_el %Φ_el; inext
  have hlook := CrateFnSpecsCharon.lookup_dropGlue pc tbl TermPost MSpecs krate fnEnv
    he_elem p_el (hH_elem ▸ x_el) Φ_el hfn_elem
  rcases e_elem with ⟨_fn_e, H_e, mk_e⟩
  dsimp only at hH_elem hmk_elem hlook
  subst hH_elem; subst hmk_elem
  iapply hlook; iexact Hspecs

end BinaryHeapAndArrayDropGlueSection

/-! ### 4.2 `X86_64` `[BinaryHeap<Reverse<usize>>; N]` (`N = 10` for `Aoc2024Day09` `FD[29]`/`FD[129]`) -/

section X86_64BinaryHeapArrayDropGlue

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
instance instHiPureDropBinaryHeapX86
    (H_T : HiTyRel X86_64 GF Eff pc) (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) [HiPureDrop H_T] :
    HiPureDrop (binaryHeapHiTyRel H_T cmp elemSz elemAl hZst) :=
  binaryHeapHiTyRelWithSem_hiPureDrop H_T cmp elemSz elemAl
    (binaryHeapSemTyInterp_x86_64 pc) (binaryHeapSemBridge_x86_64 pc) hZst

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem binaryHeapHiTyRel_layout_x86_64 (pc : ProgCtx X86_64) :
    (binaryHeapSemTyInterp_x86_64 (GF := GF) pc).resolvedTy.ty.layout? X86_64 =
      some (.Sized ((Target.ptrSize X86_64).mulNat 3) (Target.ptrAlign X86_64)) :=
  (binaryHeapResolvedTy_wf_x86_64 pc).layout_eq

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem binaryHeapArray10_wf_x86_64 (pc : ProgCtx X86_64) :
    (_root_.MiniRust.Ty.Array (binaryHeapResolvedTy X86_64).ty (Int.ofNat 10)).Wf X86_64 pc.env.prog := by
  have hwf : (_root_.MiniRust.Ty.Array (binaryHeapCanonTy X86_64) (Int.ofNat 10)).checkWf
      X86_64 pc.env.prog = .ok () := by
    unfold _root_.MiniRust.Ty.checkWf binaryHeapCanonTy vecCanonTy
    rfl
  rw [binaryHeapResolvedTy, _root_.MiniRust.Ty.Wf, hwf]; trivial

/-- Canonical `X86_64` `HiTyRel` for `[BinaryHeap<T, Global>; N]` (`N = 10` in `Aoc2024Day09` `FD[29]`/`FD[129]`). -/
def binaryHeapArrayHiTyRel
    (H_T : HiTyRel X86_64 GF Eff pc) (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (N : Nat)
    (hwf_arr : (_root_.MiniRust.Ty.Array (binaryHeapResolvedTy X86_64).ty (Int.ofNat N)).Wf X86_64 pc.env.prog) :
    HiTyRel X86_64 GF Eff pc :=
  arrayHiTyRel (binaryHeapHiTyRel H_T cmp elemSz elemAl hZst) N
    ((Target.ptrSize X86_64).mulNat 3) (Target.ptrAlign X86_64)
    (binaryHeapHiTyRel_layout_x86_64 (GF := GF) pc)
    hwf_arr

/-- Pure-drop `[HiPureDrop H_T]` instantiation of `SliceAndIterOpsWP.arrayDropGlue_pureDrop_crate_lfn_wp`
    for `[BinaryHeap<T, Global>; N]` (specifically `N = 10`, `T = Reverse<usize>` in `Aoc2024Day09` `FD[29]`/`FD[129]`). -/
theorem binaryHeapArrayDropGlue_pureDrop_crate_lfn_wp
    {tbl : MonoTables} {krate : Crate} {fnEnv : CrateFnEnv X86_64 GF Eff pc krate}
    (H_T : HiTyRel X86_64 GF Eff pc) [HiPureDrop H_T]
    (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (N : Nat)
    (hwf_arr : (_root_.MiniRust.Ty.Array (binaryHeapResolvedTy X86_64).ty (Int.ofNat N)).Wf X86_64 pc.env.prog)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (hBody :
      ∀ (p_arr : MrPlace) (xs : { xs : List (List H_T.HiTy) // xs.length = N })
        (v_arr : LLBCVal) (Ψ : Unit → IProp GF),
        □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
          lfn_wp pc TermPost func
            (arrayDropGlueSpec (binaryHeapHiTyRel H_T cmp elemSz elemAl hZst) N
              ((Target.ptrSize X86_64).mulNat 3) (Target.ptrAlign X86_64)
              (binaryHeapHiTyRel_layout_x86_64 (GF := GF) pc)
              hwf_arr MSpecs TermPost p_arr xs v_arr Ψ)) :
    ∀ (p_arr : MrPlace) (xs : { xs : List (List H_T.HiTy) // xs.length = N }) (Ψ : Unit → IProp GF),
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        lfn_wp pc TermPost func
          (dropGlueFnSpec pc MSpecs TermPost
            (binaryHeapArrayHiTyRel H_T cmp elemSz elemAl hZst N hwf_arr) .None p_arr xs Ψ) :=
  arrayDropGlue_pureDrop_crate_lfn_wp
    (binaryHeapHiTyRel H_T cmp elemSz elemAl hZst) N
    ((Target.ptrSize X86_64).mulNat 3) (Target.ptrAlign X86_64)
    (binaryHeapHiTyRel_layout_x86_64 (GF := GF) pc)
    hwf_arr MSpecs TermPost func hBody

/-- Element-loop instantiation of `SliceAndIterOpsWP.arrayDropGlue_elemLoop_crate_lfn_wp`
    for `[BinaryHeap<T, Global>; N]` (`N = 10` for `Aoc2024Day09` `FD[29]`/`FD[129]` calling `FD[140]`
    `<BinaryHeap<Reverse<usize>, Global> as Destruct>::DropGlue` on each of the 10 heaps). -/
theorem binaryHeapArrayDropGlue_elemLoop_crate_lfn_wp
    {tbl : MonoTables} {krate : Crate} {fnEnv : CrateFnEnv X86_64 GF Eff pc krate}
    (H_T : HiTyRel X86_64 GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (N : Nat)
    (hwf_arr : (_root_.MiniRust.Ty.Array (binaryHeapResolvedTy X86_64).ty (Int.ofNat N)).Wf X86_64 pc.env.prog)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func heapDropFn : Function)
    {e_heap : CrateDropGlueEntry X86_64 GF Eff pc} (he_heap : e_heap ∈ fnEnv.dropGlues)
    (hH_heap : e_heap.H = binaryHeapHiTyRel H_T cmp elemSz elemAl hZst)
    (hmk_heap : e_heap.metaKind = .None)
    (hfn_heap : pc.env.prog.functions.get e_heap.fnName = some heapDropFn)
    (hBody :
      ∀ (p_arr : MrPlace) (xs : { xs : List (List H_T.HiTy) // xs.length = N })
        (v_arr : LLBCVal) (Ψ : Unit → IProp GF),
        (∀ p_el x_el Φ_el,
          ▷ lfn_spec pc TermPost heapDropFn
            (dropGlueFnSpec pc MSpecs TermPost
              (binaryHeapHiTyRel H_T cmp elemSz elemAl hZst) .None p_el x_el Φ_el)) -∗
        lfn_wp pc TermPost func
          (arrayDropGlueSpec (binaryHeapHiTyRel H_T cmp elemSz elemAl hZst) N
            ((Target.ptrSize X86_64).mulNat 3) (Target.ptrAlign X86_64)
            (binaryHeapHiTyRel_layout_x86_64 (GF := GF) pc)
            hwf_arr MSpecs TermPost p_arr xs v_arr Ψ)) :
    ∀ (p_arr : MrPlace) (xs : { xs : List (List H_T.HiTy) // xs.length = N }) (Ψ : Unit → IProp GF),
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        lfn_wp pc TermPost func
          (dropGlueFnSpec pc MSpecs TermPost
            (binaryHeapArrayHiTyRel H_T cmp elemSz elemAl hZst N hwf_arr) .None p_arr xs Ψ) :=
  arrayDropGlue_elemLoop_crate_lfn_wp
    (binaryHeapHiTyRel H_T cmp elemSz elemAl hZst) N
    ((Target.ptrSize X86_64).mulNat 3) (Target.ptrAlign X86_64)
    (binaryHeapHiTyRel_layout_x86_64 (GF := GF) pc)
    hwf_arr MSpecs TermPost func heapDropFn
    he_heap hH_heap hmk_heap hfn_heap hBody

/-- Ready-to-use `N = 10` `[BinaryHeap<Reverse<usize>, Global>; 10]` `HiTyRel` for `Aoc2024Day09`
    (`FD[9] day09::part2` 2nd parameter `space_index` & `FD[29]`/`FD[129]` drop glue, `hwf_arr` auto-discharged!). -/
noncomputable def aocDay09BinaryHeap10HiTyRel
    (H_revUsize : HiTyRel X86_64 GF Eff pc)
    (hHi_rev : H_revUsize.HiTy = Usize) :
    HiTyRel X86_64 GF Eff pc :=
  binaryHeapArrayHiTyRel H_revUsize
    (fun a b => reverseTotalCmp (uScalarTotalCmp .Usize) (cast hHi_rev a) (cast hHi_rev b))
    ⟨8⟩ ⟨3⟩ (fun h => nomatch h) 10 (binaryHeapArray10_wf_x86_64 pc)

end X86_64BinaryHeapArrayDropGlue

/-! ## Section 5: Silent Kernel Sanity Canaries (`0` Banned Tokens) -/

section BinaryHeapOpsCanaries

private example :
    binaryHeap_pop_pure [10, 7, 3] = (some 10, [7, 3]) ∧
    binaryHeap_pop_pure ([] : List Nat) = (none, []) :=
  ⟨rfl, rfl⟩

private example (x : Nat) :
    enumCarrierToOption (optionToEnumCarrier (some x)) = some x ∧
    enumCarrierToOption (optionToEnumCarrier (none : Option Nat)) = none :=
  ⟨rfl, rfl⟩

private def _mockMeta (name short : String) (lang : Option String := none) : ItemMeta :=
  { name := name, shortName := short, isLocal := false, langItem := lang }

private def _mockGen (numT : Nat) : GenericParams :=
  { numRegions := 0, numTypes := numT, numConsts := 0, numTraitClauses := 0,
    regionsOutlive := [], typesOutlive := [] }

private def _mockField (ty : MiniRust.LLBC.Reg.Ty) : FieldDecl :=
  { name := "", ty := ty }

private def _mockVariant (name : String) (disc : Int) (fs : List FieldDecl) : VariantDecl :=
  { name := name, fields := fs, discriminant := { ty := .Signed .Isize, value := disc } }

private def _mockTv (i : Nat) : MiniRust.LLBC.Reg.Ty :=
  .TypeVar { depth := 0, id := i }

private def _mockTdOpt : TypeDecl :=
  { id := 0, itemMeta := _mockMeta "core::option::Option" "Option",
    generics := _mockGen 1,
    kind := .Enum [_mockVariant "None" 0 [], _mockVariant "Some" 1 [_mockField (_mockTv 0)]],
    layouts := [], monoLayouts := [] }

private def _mockTdRev : TypeDecl :=
  { id := 1, itemMeta := _mockMeta "core::cmp::Reverse" "Reverse",
    generics := _mockGen 1,
    kind := .Struct [_mockField (_mockTv 0)],
    layouts := [], monoLayouts := [] }

private def _mockTdGlob : TypeDecl :=
  { id := 2, itemMeta := _mockMeta "alloc::alloc::Global" "Global",
    generics := _mockGen 0,
    kind := .Struct [],
    layouts := [], monoLayouts := [] }

private def _mockTdVec : TypeDecl :=
  { id := 3, itemMeta := _mockMeta "alloc::vec::Vec" "Vec",
    generics := _mockGen 2,
    kind := .Opaque,
    layouts := [], monoLayouts := [] }

private def _mockVecRef : TypeDeclRef :=
  { id := 3, generics := { regions := [], types := [_mockTv 0, _mockTv 1], constGenerics := [], traitRefs := [] } }

private def _mockTdHeap : TypeDecl :=
  { id := 4, itemMeta := _mockMeta "alloc::collections::binary_heap::BinaryHeap" "BinaryHeap",
    generics := _mockGen 2,
    kind := .Struct [_mockField (.Adt _mockVecRef)],
    layouts := [], monoLayouts := [] }

/-- Miniature Charon `0.1.341` crate declaring `Option<T>` (`TD[0]`), `Reverse<T>` (`TD[1]`),
    `Global` (`TD[2]`), `Vec<T, A>` (`TD[3]`), and `BinaryHeap<T, A>` (`TD[4]`), verifying
    Batch 148 `[P1-B148-2]` `mkCrateAdtCarrierMap` carrier reduction! -/
private def _mockDay09Crate : Crate :=
  { crateName := "mock_day09", targets := [],
    typeDecls := #[some _mockTdOpt, some _mockTdRev, some _mockTdGlob, some _mockTdVec, some _mockTdHeap],
    funDecls := #[], globalDecls := #[], traitDecls := #[], traitImpls := #[] }

private def _mockFd1 : FunDecl :=
  { id := 0, itemMeta := _mockMeta "test" "test",
    generics := _mockGen 1,
    signature := { inputs := [], output := .Scalar .Bool } }

-- Verify that under `mkCrateAdtCarrierMap` & `adtMapWithBinaryHeap`:
-- 1. `Reverse<usize>` evaluates to `Usize`,
-- 2. `BinaryHeap<Reverse<usize>, Global>` evaluates to `List Usize` (under BOTH `mkCrateAdtCarrierMap` and `adtMapWithBinaryHeap`),
-- 3. `Option<T0>` and `Option<&'r0 T0>` evaluate to `EnumCarrier [Unit, tyC 0]`!
private theorem _mockDay09_ofLLBC_tv (i : Nat) :
    SymTy.ofLLBCTyList? _mockDay09Crate 16 [_mockTv i] 0 = some [.typeVar i] := by
  rw [SymTy.ofLLBCTyList?.eq_def]; dsimp only [_mockTv]
  rw [SymTy.ofLLBCTy?.eq_def, SymTy.ofLLBCTyList?.eq_def]; rfl

private theorem _mockDay09_rev_map (α : Type) :
    mkCrateAdtCarrierMap _mockDay09Crate 16 1 [α] [] = some α := by
  rw [mkCrateAdtCarrierMap, mkCrateAdtCarrierMapWithExt, mkCrateAdtCarrierMapAux.eq_def]; dsimp only
  have h1 : (_mockDay09Crate.typeDecls[1]?).join = some _mockTdRev := rfl
  rw [h1]
  have hop : isCrateOpaqueOrBuiltinAdt _mockDay09Crate _mockTdRev = false := rfl
  have hrec : isAdtRecursive _mockDay09Crate 1 = false := rfl
  have hkind : _mockTdRev.kind = .Struct [_mockField (_mockTv 0)] := rfl
  have hnc : (([] : List Int).length != _mockTdRev.generics.numConsts) = false := rfl
  simp only [hop, hrec, hnc, hkind, Bool.false_eq_true, ↓reduceIte]
  change (match SymTy.ofLLBCTyList? _mockDay09Crate 16 [_mockTv 0] 0 with
    | none => none
    | some rawTys => some (rightProdType (rawTys.attach.map fun ⟨r, _⟩ =>
        evalSymTyCarrier _mockDay09Crate 16 (fun _ _ _ => none) [α] 63 r))) = some α
  rw [_mockDay09_ofLLBC_tv 0]
  simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, rightProdType]
  rw [evalSymTyCarrier.eq_def]; rfl

private theorem _mockDay09_opt_map (α : Type) :
    mkCrateAdtCarrierMap _mockDay09Crate 16 0 [α] [] = some (EnumCarrier [Unit, α]) := by
  rw [mkCrateAdtCarrierMap, mkCrateAdtCarrierMapWithExt, mkCrateAdtCarrierMapAux.eq_def]; dsimp only
  have h0 : (_mockDay09Crate.typeDecls[0]?).join = some _mockTdOpt := rfl
  rw [h0]
  have hop : isCrateOpaqueOrBuiltinAdt _mockDay09Crate _mockTdOpt = false := rfl
  have hrec : isAdtRecursive _mockDay09Crate 0 = false := rfl
  have hnc : (([] : List Int).length != _mockTdOpt.generics.numConsts) = false := rfl
  have hkind : _mockTdOpt.kind =
      .Enum [_mockVariant "None" 0 [], _mockVariant "Some" 1 [_mockField (_mockTv 0)]] := rfl
  simp only [hop, hrec, hnc, hkind, Bool.false_eq_true, ↓reduceIte]
  have hvraw : gtEnumAllRawFieldTys? _mockDay09Crate 16 0 [] = some [[], [.typeVar 0]] := by
    unfold gtEnumAllRawFieldTys?
    rw [h0]; simp only [Option.bind_eq_bind, Option.bind_some, hop, Bool.false_eq_true, ↓reduceIte, hkind]
    simp only [_mockVariant, _mockField, gtSubstLLBCConsts, List.isEmpty, ↓reduceIte]
    have hnil : SymTy.ofLLBCTyList? _mockDay09Crate 16 [] 0 = some [] := by
      rw [SymTy.ofLLBCTyList?.eq_def]
    have hstep : ∀ (o0 o1 : Option (List SymTy)),
        o0 = some [] → o1 = some [.typeVar 0] →
        (o0.bind fun y => (o1.bind fun y1 => some [y1]).bind fun ys => some (y :: ys)) =
          some [[], [.typeVar 0]] := by
      rintro _ _ rfl rfl; rfl
    exact hstep _ _ hnil (_mockDay09_ofLLBC_tv 0)
  unfold gtEnumAllRawFieldTys? at hvraw
  rw [h0] at hvraw
  simp only [Option.bind_eq_bind, Option.bind_some, hop, Bool.false_eq_true, ↓reduceIte, hkind] at hvraw
  rw [hvraw]
  simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, rightProdType]
  rw [evalSymTyCarrier.eq_def]; rfl

private theorem _mockDay09_heap_base_map (α β : Type) :
    mkCrateAdtCarrierMap _mockDay09Crate 16 4 [α, β] [] = some (List α) := by
  rw [mkCrateAdtCarrierMap, mkCrateAdtCarrierMapWithExt, mkCrateAdtCarrierMapAux.eq_def]; dsimp only
  have h4 : (_mockDay09Crate.typeDecls[4]?).join = some _mockTdHeap := rfl
  rw [h4]
  have hop : isCrateOpaqueOrBuiltinAdt _mockDay09Crate _mockTdHeap = false := rfl
  have hrec : isAdtRecursive _mockDay09Crate 4 = false := rfl
  have hnc : (([] : List Int).length != _mockTdHeap.generics.numConsts) = false := rfl
  have hkind : _mockTdHeap.kind = .Struct [_mockField (.Adt _mockVecRef)] := rfl
  simp only [hop, hrec, hnc, hkind, Bool.false_eq_true, ↓reduceIte]
  have hraw : SymTy.ofLLBCTyList? _mockDay09Crate 16 [.Adt _mockVecRef] 0 =
      some [.adt 3 [] [.typeVar 0, .typeVar 1] [] []] := by
    rw [SymTy.ofLLBCTyList?.eq_def]; dsimp only
    rw [SymTy.ofLLBCTy?.eq_def]; dsimp only [_mockVecRef]
    have h3 : (_mockDay09Crate.typeDecls[3]?).join = some _mockTdVec := rfl
    rw [h3]; dsimp only [_mockTdVec, _mockMeta]
    have hts2 : SymTy.ofLLBCTyList? _mockDay09Crate 16 [_mockTv 0, _mockTv 1] 0 =
        some [.typeVar 0, .typeVar 1] := by
      rw [SymTy.ofLLBCTyList?.eq_def]; dsimp only
      rw [SymTy.ofLLBCTy?.eq_def]; dsimp only [_mockTv]
      have htv1 : SymTy.ofLLBCTyList? _mockDay09Crate 16 [MiniRust.LLBC.Reg.Ty.TypeVar { depth := 0, id := 1 }] 0 =
          some [.typeVar 1] := _mockDay09_ofLLBC_tv 1
      rw [htv1]; rfl
    have htrs0 : SymTraitRef.ofLLBCTraitRefList? _mockDay09Crate 16 [] 0 = some [] := by
      rw [SymTraitRef.ofLLBCTraitRefList?.eq_def]
    have hnil : SymTy.ofLLBCTyList? _mockDay09Crate 16 [] 0 = some [] := by
      rw [SymTy.ofLLBCTyList?.eq_def]
    simp only [hts2, htrs0, hnil, Option.bind_eq_bind, Option.bind_some]; rfl
  change (match SymTy.ofLLBCTyList? _mockDay09Crate 16 [.Adt _mockVecRef] 0 with
    | none => none
    | some rawTys => some (rightProdType (rawTys.attach.map fun ⟨r, _⟩ =>
        evalSymTyCarrier _mockDay09Crate 16 (fun _ _ _ => none) [α, β] 63 r))) = some (List α)
  rw [hraw]; simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, rightProdType]
  rw [evalSymTyCarrier.eq_def]
  have hm3 : mkCrateAdtCarrierMapAux _mockDay09Crate 16 (fun _ _ _ => none) 63 3
      [evalSymTyCarrier _mockDay09Crate 16 (fun _ _ _ => none) [α, β] 63 (.typeVar 0),
       evalSymTyCarrier _mockDay09Crate 16 (fun _ _ _ => none) [α, β] 63 (.typeVar 1)] [] = none := by
    rw [mkCrateAdtCarrierMapAux.eq_def]; dsimp only
    have h3 : (_mockDay09Crate.typeDecls[3]?).join = some _mockTdVec := rfl
    have hop3 : isCrateOpaqueOrBuiltinAdt _mockDay09Crate _mockTdVec = true := rfl
    rw [h3]; simp [hop3]
  simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
  rw [hm3]
  have h3 : (_mockDay09Crate.typeDecls[3]?).join = some _mockTdVec := rfl
  have hv3 : isVecTypeDecl _mockDay09Crate _mockTdVec = true := rfl
  rw [h3]; simp only [hv3, ↓reduceIte, List.headD_cons]
  rw [evalSymTyCarrier.eq_def]; rfl

private example {Eff : _root_.ITree.Effect.{0}}
    (tyC : Fin _mockFd1.generics.numTypes → Type)
    (cV : Fin _mockFd1.generics.numConsts → Int)
    (lay : Fin _mockFd1.generics.numTypes → RustLayout)
    (d : TraitDictTuple Eff _mockDay09Crate _mockFd1 tyC cV lay) :
    let baseMap := mkCrateAdtCarrierMap _mockDay09Crate 16
    let heapMap := adtMapWithBinaryHeap _mockDay09Crate baseMap
    let usizeSym : SymTy := .scalar (.Integer (.Unsigned .Usize))
    let revUsizeSym : SymTy := .adt 1 [] [usizeSym] [] []
    let globSym : SymTy := .adt 2 [] [] [] []
    let heapRevSym : SymTy := .adt 4 [] [revUsizeSym, globSym] [] []
    let optT0Sym : SymTy := .adt 0 [] [.typeVar 0] [] []
    let optRefT0Sym : SymTy := .adt 0 [] [SymTy.ref (.free 0) (.typeVar 0) .Shared] [] []
    evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d revUsizeSym heapMap = Usize ∧
    evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d heapRevSym heapMap = List Usize ∧
    evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d heapRevSym baseMap = List Usize ∧
    evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d optT0Sym heapMap = EnumCarrier [Unit, tyC ⟨0, by decide⟩] ∧
    evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d optRefT0Sym heapMap = EnumCarrier [Unit, tyC ⟨0, by decide⟩] := by
  intro baseMap heapMap usizeSym revUsizeSym globSym heapRevSym optT0Sym optRefT0Sym
  have husize : ∀ m, evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d usizeSym m = Usize := by
    intro m; dsimp only [usizeSym, evalHiCarrier]; rw [evalHiCarrierCore.eq_def]
  have htv0 : evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d (.typeVar 0) heapMap = tyC ⟨0, by decide⟩ := by
    dsimp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]
    have hlt : 0 < _mockFd1.generics.numTypes := by decide
    simp [hlt]
  have href0 : evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d (SymTy.ref (.free 0) (.typeVar 0) .Shared) heapMap =
      tyC ⟨0, by decide⟩ := by
    dsimp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
    exact htv0
  have hrev : evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d revUsizeSym heapMap = Usize := by
    dsimp only [revUsizeSym, evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
    simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
    change (match heapMap 1 [evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d usizeSym heapMap] [] with
      | some T => T | none => _) = Usize
    rw [husize heapMap]
    have hm1 : heapMap 1 [Usize] [] = some Usize := by
      unfold heapMap adtMapWithBinaryHeap
      have h1 : (_mockDay09Crate.typeDecls[1]?).join = some _mockTdRev := rfl
      have hbh1 : isBinaryHeapTypeDecl _mockDay09Crate _mockTdRev = false := rfl
      rw [h1]; simp only [hbh1, Bool.false_eq_true, ↓reduceIte]
      exact _mockDay09_rev_map Usize
    rw [hm1]
  have hrev_base : evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d revUsizeSym baseMap = Usize := by
    dsimp only [revUsizeSym, evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
    simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
    change (match baseMap 1 [evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d usizeSym baseMap] [] with
      | some T => T | none => _) = Usize
    rw [husize baseMap]; dsimp only [baseMap]; rw [_mockDay09_rev_map Usize]
  have hheap : evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d heapRevSym heapMap = List Usize := by
    have hm4 : ∀ argCarriers, heapMap 4 argCarriers [] = some (List (argCarriers.headD Unit)) := fun _ => rfl
    rw [evalHiCarrier_binaryHeap_adt hm4, hrev]
  have hheap_base : evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d heapRevSym baseMap = List Usize := by
    dsimp only [heapRevSym, evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
    simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
    change (match baseMap 4 [evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d revUsizeSym baseMap,
                             evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d globSym baseMap] [] with
      | some T => T | none => _) = List Usize
    rw [hrev_base]; dsimp only [baseMap]; rw [_mockDay09_heap_base_map Usize _]
  have hopt1 : evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d optT0Sym heapMap =
      EnumCarrier [Unit, tyC ⟨0, by decide⟩] := by
    dsimp only [optT0Sym, evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
    simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
    change (match heapMap 0 [evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d (.typeVar 0) heapMap] [] with
      | some T => T | none => _) = _
    rw [htv0]
    have hm0 : heapMap 0 [tyC ⟨0, by decide⟩] [] = some (EnumCarrier [Unit, tyC ⟨0, by decide⟩]) := by
      unfold heapMap adtMapWithBinaryHeap
      have h0 : (_mockDay09Crate.typeDecls[0]?).join = some _mockTdOpt := rfl
      have hbh0 : isBinaryHeapTypeDecl _mockDay09Crate _mockTdOpt = false := rfl
      rw [h0]; simp only [hbh0, Bool.false_eq_true, ↓reduceIte]
      exact _mockDay09_opt_map _
    rw [hm0]
  have hopt2 : evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d optRefT0Sym heapMap =
      EnumCarrier [Unit, tyC ⟨0, by decide⟩] := by
    dsimp only [optRefT0Sym, evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
    simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
    change (match heapMap 0 [evalHiCarrier _mockDay09Crate _mockFd1 tyC cV d (SymTy.ref (.free 0) (.typeVar 0) .Shared) heapMap] [] with
      | some T => T | none => _) = _
    rw [href0]
    have hm0 : heapMap 0 [tyC ⟨0, by decide⟩] [] = some (EnumCarrier [Unit, tyC ⟨0, by decide⟩]) := by
      unfold heapMap adtMapWithBinaryHeap
      have h0 : (_mockDay09Crate.typeDecls[0]?).join = some _mockTdOpt := rfl
      have hbh0 : isBinaryHeapTypeDecl _mockDay09Crate _mockTdOpt = false := rfl
      rw [h0]; simp only [hbh0, Bool.false_eq_true, ↓reduceIte]
      exact _mockDay09_opt_map _
    rw [hm0]
  exact ⟨hrev, hheap, hheap_base, hopt1, hopt2⟩

private noncomputable def _binaryHeapOpsCanaryBuilders {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64} :=
  (@mkBinaryHeapNewExternFunCharon GF hlc _ _ _ _ _ _ Eff pc,
   @mkBinaryHeapPeekExternFunCharon GF hlc _ _ _ _ _ _ Eff pc,
   @mkBinaryHeapPeekEnumExternFunCharon GF hlc _ _ _ _ _ _ Eff pc,
   @mkBinaryHeapPopExternFunCharon GF hlc _ _ _ _ _ _ Eff pc,
   @mkBinaryHeapPopEnumExternFunCharon GF hlc _ _ _ _ _ _ Eff pc,
   @mkBinaryHeapPushExternFunCharon GF hlc _ _ _ _ _ _ Eff pc,
   PLift.up (@binaryHeapDropGlue_pureDrop_crate_lfn_wp X86_64 _ GF hlc _ _ _ _ _ _ Eff pc),
   PLift.up (@binaryHeapDropGlue_elemLoop_crate_lfn_wp X86_64 _ GF hlc _ _ _ _ _ _ Eff pc),
   PLift.up (@binaryHeapArrayDropGlue_pureDrop_crate_lfn_wp GF hlc _ _ _ _ _ _ Eff pc),
   PLift.up (@binaryHeapArrayDropGlue_elemLoop_crate_lfn_wp GF hlc _ _ _ _ _ _ Eff pc))

end BinaryHeapOpsCanaries

end Aeneas.Stdlib
