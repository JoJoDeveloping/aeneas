/-
  Wave-6A Shared Verify-Once `std::collections::hash::map::HashMap<K, V, S, A>` Operations
  & Reusable Associative-Map Call Engines (`Aeneas.Stdlib.HashMapOpsWP`, Milestone `M85d`, Part 2).

  Companion module to `Proofs.Aeneas.Stdlib.HashMapHiRel` (`M85d`, Part 1), verifying once and
  packaging crate-parametric `ITree`, `wpWith`/`wp`, `aeneasSigFnSpec` / `aeneasPolyFnSpec` /
  `aeneasMode2FnSpec`, `ExternFunCharon`, `CrateMode2FnEntry`, and `dropGlueFnSpec` /
  `CrateDropGlueEntry` certificates for all **9** `HashMap` items across patched-Charon `0.1.341`
  AoC crates (`Aoc2024Day11` & `Aoc2018Day09`), while exporting reusable map/entry call engines
  consumed directly by `BTreeMapOpsWP.lean` (`M85d`, Part 4):

  - **Section 0 (`AssocOptEnumAdapter`)**: `assocOptionToEnumCarrier` / `assocEnumCarrierToOption`
    adapters for `Aeneas.Elab.EnumCarrier [Unit, α]` (`Batch 148 [P1-B148-2]`), prefixed with
    `assoc*` so `BinaryHeapOpsWP` and `HashMapOpsWP` import together with zero symbol collisions.
  - **Section 1 (`HashMapITreeAndWPLaws`)**: Layer-1 `ITree` models & high-level `wpWith`/`wp`
    specifications (supporting both capacity-checked `assocPairPushSafeBound` and unbounded
    specializations) for all 7 non-drop `HashMap` items:
    1. `#30` `HashMap::new() -> HashMap<K, V, RandomState, Global>` (`Aoc2018Day09` `FD[18]`)
    2. `#31` `HashMap::get<'a, 'b>(&'a self, k: &'b Q) -> Option<&'a V>` (`Aoc2024Day11` `FD[20]`)
    3. `#32` `HashMap::insert<'a>(&'a mut self, k: K, v: V) -> Option<V>` (`Aoc2024Day11` `FD[23]`)
    4. `#33` `HashMap::entry<'a>(&'a mut self, k: K) -> Entry<'a, K, V, A>` (`Aoc2018Day09` `FD[28]`)
    5. `#34` `hash_map::Entry::or_default<'a>(Entry<'a, K, V, A>) -> &'a mut V` (`Aoc2018Day09` `FD[30]`)
    6. `#35` `<HashMap as IntoIterator>::into_iter(self) -> IntoIter<K, V, A>` (`Aoc2018Day09` `FD[21]`)
    7. `#36` `<hash_map::IntoIter as Iterator>::next<'a>(&'a mut self) -> Option<(K, V)>` (`Aoc2018Day09` `FD[24]`)
  - **Section 2 (`ReusableMapCallEngines`)**: Generic call-packaging engines shared by `HashMapOpsWP`
    and `BTreeMapOpsWP`:
    1. `assocNullaryByVal_aeneasPolyFnSpec_of_core` (`() -> mapTy`, `#30` & `#39`)
    2. `shrMapGetOptRef_aeneasPolyFnSpec_of_core` (`(&'r0 mapTy, &'r1 qTy) -> Option<&'r0 vTy>`, `#31`)
    3. `oneMutBorrowTwoByVal_aeneasPolyFnSpec_of_core` (`(&'r0 mut mapTy, kTy, vTy) -> optVTy`, `#32`)
    4. `assocMapEntry_aeneasSigFnSpec_of_core` + `Poly` & `Mode2` corollaries (`#33` & `#40`)
    5. `assocEntryOrDefault_aeneasSigFnSpec_of_core` + `Poly` & `Mode2` corollaries (`#34` & `#41`)
  - **Section 3 (`HashMapExternAndMode2Builders`)**: Crate-parametric `ExternFunCharon` &
    `CrateMode2FnEntry` builders (plus `*EnumExternFunCharon` `EnumCarrier [Unit, _]` wrappers on
    all `Option`-returning operations) for `#30`–`#36`.
  - **Section 4 (`AssocMapDropGlueSection`)**: Dual-buffer `<IntoIter<K, V, A> as Destruct>::DropGlue`
    (`#37`, `Aoc2018Day09` `FD[147]`) and `<HashMap<K, V, S, A> as Destruct>::DropGlue` (`#38`,
    `Aoc2018Day09` `FD[160]`, `Aoc2024Day11`), also reused for `#45 BTreeMap::DropGlue`.
  - **Section 5 (`HashMapOpsCanaries`)**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.Stdlib.BTreeMapHiRel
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

section AssocOptEnumAdapter

/-- Canonical embedding `Option α → EnumCarrier [Unit, α]` matching `GenTypesCodec.mkCrateAdtCarrierMap`
    for `core::option::Option<T>` (`None = vid 0`, `Some = vid 1`). -/
def assocOptionToEnumCarrier {α : Type} : Option α → EnumCarrier [Unit, α]
  | none   => ⟨⟨0, Nat.zero_lt_succ 1⟩, ()⟩
  | some x => ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, x⟩

/-- Canonical projection `EnumCarrier [Unit, α] → Option α` inverse to `assocOptionToEnumCarrier`. -/
def assocEnumCarrierToOption {α : Type} : EnumCarrier [Unit, α] → Option α
  | ⟨⟨0, _⟩, _⟩ => none
  | ⟨⟨1, _⟩, x⟩ => some x
  | ⟨⟨n + 2, h⟩, _⟩ => Fin.elim0 ⟨n, by change n + 2 < 2 at h; omega⟩

@[simp] theorem assocEnumCarrierToOption_assocOptionToEnumCarrier {α : Type} (o : Option α) :
    assocEnumCarrierToOption (assocOptionToEnumCarrier o) = o := by
  cases o <;> rfl

@[simp] theorem assocOptionToEnumCarrier_assocEnumCarrierToOption {α : Type}
    (e : EnumCarrier [Unit, α]) :
    assocOptionToEnumCarrier (assocEnumCarrierToOption e) = e := by
  rcases e with ⟨⟨_ | _ | n, h⟩, v⟩
  · cases v; rfl
  · rfl
  · exact Fin.elim0 ⟨n, by change n + 2 < 2 at h; omega⟩

@[simp] theorem assocOptionToEnumCarrier_inj {α : Type} {o₁ o₂ : Option α} :
    assocOptionToEnumCarrier o₁ = assocOptionToEnumCarrier o₂ ↔ o₁ = o₂ := by
  constructor
  · intro h
    have := congrArg assocEnumCarrierToOption h
    simpa using this
  · intro h; subst h; rfl

end AssocOptEnumAdapter

/-! ## Section 1: Layer-1 `ITree` Models & `wpWith` / `wp` Laws for `HashMap` Operations -/

section HashMapITreeAndWPLaws

/-- Dual-buffer `RawVec` capacity guard ensuring `len + 1` fits in both key and value buffers. -/
def assocPairPushSafeBound (keyLay valLay : RustLayout) (len : Nat) : Bool :=
  vecPushSafeBound keyLay len && vecPushSafeBound valLay len

/-! ### 1.1 `#30` `HashMap::new() -> HashMap<K, V, RandomState, Global>` -/

/-- Layer-1 `ITree` model for `HashMap::new() -> HashMap<K, V, RandomState, Global>`. -/
def hashMap_new_itree {Eff : _root_.ITree.Effect.{0}} {K V : Type} :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (List (K × V)) :=
  Pure.pure []

@[simp] theorem hashMap_new_itree_eq {Eff : _root_.ITree.Effect.{0}} {K V : Type} :
    hashMap_new_itree (Eff := Eff) (K := K) (V := V) = Pure.pure [] := rfl

/-! ### 1.2 `#31` `HashMap::get<'a, 'b>(&'a self, k: &'b Q) -> Option<&'a V>` -/

/-- Layer-1 `ITree` model for `HashMap::get(&'a HashMap<K, V, S, A>, &'b Q) -> Option<&'a V>`. -/
def hashMap_get_itree {Eff : _root_.ITree.Effect.{0}} {K V KQ Q : Type}
    (bor : CoreBorrowMethods Eff K KQ) (peq : CoreHeteroPartialEqMethods Eff KQ Q)
    (entries : List (K × V)) (q : Q) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Option V) :=
  assocGetItree bor peq q entries

/-- Generalized `OptV`-valued `HashMap::get` `ITree` model (`ofOpt := id` for `Option V`,
    `ofOpt := assocOptionToEnumCarrier` for `EnumCarrier [Unit, V]`). -/
def hashMap_get_as_itree {Eff : _root_.ITree.Effect.{0}} {K V KQ Q OptV : Type}
    (ofOpt : Option V → OptV)
    (bor : CoreBorrowMethods Eff K KQ) (peq : CoreHeteroPartialEqMethods Eff KQ Q)
    (entries : List (K × V)) (q : Q) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) OptV :=
  assocGetItree bor peq q entries >>= fun r => Pure.pure (ofOpt r)

@[simp] theorem hashMap_get_as_itree_id {Eff : _root_.ITree.Effect.{0}} {K V KQ Q : Type}
    (bor : CoreBorrowMethods Eff K KQ) (peq : CoreHeteroPartialEqMethods Eff KQ Q)
    (entries : List (K × V)) (q : Q) :
    hashMap_get_as_itree (id : Option V → Option V) bor peq entries q =
      hashMap_get_itree bor peq entries q := by
  unfold hashMap_get_as_itree hashMap_get_itree
  exact bind_pure _

theorem hashMap_get_itree_id_hom {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (peq : CorePartialEqMethods Eff K) (entries : List (K × V)) (k : K) :
    hashMap_get_itree (CoreBorrowMethods.id K) (CoreHeteroPartialEqMethods.ofHom peq) entries k =
      assocLookupItree peq k entries := by
  unfold hashMap_get_itree
  induction entries with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k', v⟩
    simp only [assocGetItree, assocLookupItree, CoreBorrowMethods.id_borrowItree,
      CoreHeteroPartialEqMethods.ofHom]
    rw [pure_bind]; congr 1; funext b; cases b
    · exact ih
    · rfl

/-! ### 1.3 `#32` `HashMap::insert<'a>(&'a mut self, k: K, v: V) -> Option<V>` -/

/-- Unbounded `OptV`-valued `HashMap::insert` `ITree` model matching `AocStd.assocInsertM` 1-to-1. -/
def hashMap_insert_unbounded_as_itree {Eff : _root_.ITree.Effect.{0}} {K V OptV : Type}
    (ofOpt : Option V → OptV) (peq : CorePartialEqMethods Eff K)
    (entries : List (K × V)) (k : K) (v : V) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (OptV × List (K × V)) :=
  assocInsertItree peq k v entries >>= fun p => Pure.pure (ofOpt p.1, p.2)

/-- Capacity-parameterized `OptV`-valued `HashMap::insert` `ITree` model:
    overwriting an existing key (`p.1.isSome`) never grows the backing buffers; inserting a fresh
    key checks `capGuard entries.length` (`capGuard := fun _ => true` recovers the unbounded model). -/
def hashMap_insert_checked_as_itree {Eff : _root_.ITree.Effect.{0}} {K V OptV : Type}
    (capGuard : Nat → Bool) (ofOpt : Option V → OptV) (peq : CorePartialEqMethods Eff K)
    (entries : List (K × V)) (k : K) (v : V) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (OptV × List (K × V)) :=
  assocInsertItree peq k v entries >>= fun p =>
    if p.1.isSome || capGuard entries.length then
      Pure.pure (ofOpt p.1, p.2)
    else
      _root_.Aeneas.ITree.panic

abbrev hashMap_insert_unbounded_itree {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (peq : CorePartialEqMethods Eff K) (entries : List (K × V)) (k : K) (v : V) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Option V × List (K × V)) :=
  hashMap_insert_unbounded_as_itree id peq entries k v

abbrev hashMap_insert_itree {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (keyLay valLay : RustLayout) (peq : CorePartialEqMethods Eff K)
    (entries : List (K × V)) (k : K) (v : V) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Option V × List (K × V)) :=
  hashMap_insert_checked_as_itree (assocPairPushSafeBound keyLay valLay) id peq entries k v

@[simp] theorem hashMap_insert_checked_as_itree_true {Eff : _root_.ITree.Effect.{0}} {K V OptV : Type}
    (ofOpt : Option V → OptV) (peq : CorePartialEqMethods Eff K)
    (entries : List (K × V)) (k : K) (v : V) :
    hashMap_insert_checked_as_itree (fun _ => true) ofOpt peq entries k v =
      hashMap_insert_unbounded_as_itree ofOpt peq entries k v := by
  unfold hashMap_insert_checked_as_itree hashMap_insert_unbounded_as_itree
  simp

theorem hashMap_insert_checked_as_itree_ok {Eff : _root_.ITree.Effect.{0}} {K V OptV : Type}
    {capGuard : Nat → Bool} (ofOpt : Option V → OptV) (peq : CorePartialEqMethods Eff K)
    {entries : List (K × V)} (k : K) (v : V)
    (hsafe : capGuard entries.length = true) :
    hashMap_insert_checked_as_itree capGuard ofOpt peq entries k v =
      hashMap_insert_unbounded_as_itree ofOpt peq entries k v := by
  unfold hashMap_insert_checked_as_itree hashMap_insert_unbounded_as_itree; simp [hsafe]

/-! ### 1.4 `#33` & `#34` `HashMap::entry` & `hash_map::Entry::or_default` -/

/-- Capacity-parameterized `HashMap::entry(&'a mut self, k)` `ITree` model (`capGuard := fun _ => true`
    equals `hashMapEntryItree` from `HashMapHiRel.lean` by `rfl`). -/
def hashMap_entry_checked_itree {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (capGuard : Nat → Bool) (peq : CorePartialEqMethods Eff K)
    (entries : List (K × V)) (k : K) :
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (HashMapEntryVal K V ×
        (HashMapEntryVal K V → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (K × V)))) :=
  if capGuard entries.length then
    hashMapEntryItree peq entries k
  else
    _root_.Aeneas.ITree.panic

abbrev hashMap_entry_itree {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (peq : CorePartialEqMethods Eff K) (entries : List (K × V)) (k : K) :
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (HashMapEntryVal K V ×
        (HashMapEntryVal K V → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (K × V)))) :=
  hashMapEntryItree peq entries k

@[simp] theorem hashMap_entry_checked_itree_true {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (peq : CorePartialEqMethods Eff K) (entries : List (K × V)) (k : K) :
    hashMap_entry_checked_itree (fun _ => true) peq entries k =
      hashMapEntryItree peq entries k := rfl

theorem hashMap_entry_checked_itree_ok {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    {capGuard : Nat → Bool} (peq : CorePartialEqMethods Eff K)
    {entries : List (K × V)} (k : K) (hsafe : capGuard entries.length = true) :
    hashMap_entry_checked_itree capGuard peq entries k =
      hashMapEntryItree peq entries k := by
  unfold hashMap_entry_checked_itree; simp [hsafe]

/-- Layer-1 `ITree` model for `hash_map::Entry::or_default(Entry<'a, K, V, A>) -> &'a mut V`. -/
abbrev hashMap_entry_or_default_itree {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (defaultItree : _root_.ITree.ITree (termE ⊕ₑ Eff) V) (e : HashMapEntryVal K V) :
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (V × (V → _root_.ITree.ITree (termE ⊕ₑ Eff) (HashMapEntryVal K V))) :=
  hashMapEntryOrDefaultItree defaultItree e

/-! ### 1.5 `#35` & `#36` `HashMap::into_iter` & `<hash_map::IntoIter as Iterator>::next` -/

/-- Layer-1 `ITree` model for `<HashMap<K, V, S, A> as IntoIterator>::into_iter(self) -> IntoIter<K, V, A>`. -/
def hashMap_into_iter_itree {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (entries : List (K × V)) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (List (K × V)) :=
  Pure.pure entries

/-- Pure state transition for `<hash_map::IntoIter<K, V, A> as Iterator>::next(&mut self)`. -/
def hashMap_into_iter_next_pure {K V : Type} (entries : List (K × V)) :
    Option (K × V) × List (K × V) :=
  match entries with
  | []        => (none, [])
  | p :: rest => (some p, rest)

@[simp] theorem hashMap_into_iter_next_pure_nil {K V : Type} :
    hashMap_into_iter_next_pure ([] : List (K × V)) = (none, []) := rfl

@[simp] theorem hashMap_into_iter_next_pure_cons {K V : Type} (p : K × V) (rest : List (K × V)) :
    hashMap_into_iter_next_pure (p :: rest) = (some p, rest) := rfl

/-- Generalized `OptP`-valued `<hash_map::IntoIter as Iterator>::next` `ITree` model. -/
def hashMap_into_iter_next_as_itree {Eff : _root_.ITree.Effect.{0}} {K V OptP : Type}
    (ofOpt : Option (K × V) → OptP) (entries : List (K × V)) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (OptP × List (K × V)) :=
  let step := hashMap_into_iter_next_pure entries
  Pure.pure (ofOpt step.1, step.2)

abbrev hashMap_into_iter_next_itree {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (entries : List (K × V)) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Option (K × V) × List (K × V)) :=
  hashMap_into_iter_next_as_itree id entries

/-! ### 1.6 High-Level `wpWith` & `wp` Specifications -/

section WpSpecs

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : _root_.ITree.Effect.{0}}
  {MSpecs : MagicSpecs GF Eff} {M : CoPset} {TermPost : TerminationInfo → IProp GF}

theorem wpWith_hashMap_new {K V : Type} (eqK : K → K → Bool)
    (Φ : List (K × V) → IProp GF) :
    (⌜NoDupKeysBy eqK ([] : List (K × V))⌝ -∗ Φ []) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (hashMap_new_itree (Eff := Eff) (K := K) (V := V)) Φ := by
  rw [hashMap_new_itree_eq, wpWith_pure]
  iintro H; imodintro; iapply H; ipureintro; exact noDupKeysBy_nil eqK

theorem wp_hashMap_new {K V : Type} (eqK : K → K → Bool)
    (Φ : List (K × V) → IProp GF) :
    (⌜NoDupKeysBy eqK ([] : List (K × V))⌝ -∗ Φ []) ⊢@{IProp GF}
      wp MSpecs M (hashMap_new_itree (Eff := Eff) (K := K) (V := V)) Φ :=
  wpWith_hashMap_new eqK Φ

theorem wpWith_hashMap_get_as_ofBoolEq {K V KQ Q OptV : Type}
    (ofOpt : Option V → OptV) (borrow : K → KQ) (eqQ : KQ → Q → Bool)
    (entries : List (K × V)) (q : Q) (Φ : OptV → IProp GF) :
    Φ (ofOpt (assocGetBy borrow eqQ q entries)) ⊢@{IProp GF}
      wpWith MSpecs M TermPost
        (hashMap_get_as_itree (Eff := Eff) ofOpt
          ⟨fun k => Pure.pure (borrow k)⟩
          (CoreHeteroPartialEqMethods.ofBoolEq eqQ) entries q) Φ := by
  unfold hashMap_get_as_itree; rw [assocGetItree_ofBoolEq, pure_bind, wpWith_pure]
  iintro H; imodintro; iexact H

theorem wp_hashMap_get_as_ofBoolEq {K V KQ Q OptV : Type}
    (ofOpt : Option V → OptV) (borrow : K → KQ) (eqQ : KQ → Q → Bool)
    (entries : List (K × V)) (q : Q) (Φ : OptV → IProp GF) :
    Φ (ofOpt (assocGetBy borrow eqQ q entries)) ⊢@{IProp GF}
      wp MSpecs M
        (hashMap_get_as_itree (Eff := Eff) ofOpt
          ⟨fun k => Pure.pure (borrow k)⟩
          (CoreHeteroPartialEqMethods.ofBoolEq eqQ) entries q) Φ :=
  wpWith_hashMap_get_as_ofBoolEq ofOpt borrow eqQ entries q Φ

theorem wpWith_hashMap_get_ofPure {K V : Type}
    (eqK : K → K → Bool) (entries : List (K × V)) (k : K)
    (Φ : Option V → IProp GF) :
    Φ (assocLookupBy eqK k entries) ⊢@{IProp GF}
      wpWith MSpecs M TermPost
        (hashMap_get_itree (CoreBorrowMethods.id K)
          (CoreHeteroPartialEqMethods.ofHom (CorePartialEqMethods.ofPure eqK)) entries k) Φ := by
  rw [hashMap_get_itree_id_hom, assocLookupItree_ofPure, wpWith_pure]; iintro H; imodintro; iexact H

theorem wpWith_hashMap_insert_checked_ofPure {K V OptV : Type}
    {capGuard : Nat → Bool} (ofOpt : Option V → OptV) {eqK : K → K → Bool} (hlaw : LawfulEqBy eqK)
    {entries : List (K × V)} (hnd : NoDupKeysBy eqK entries) (k : K) (v : V)
    (hsafe : ((assocLookupBy eqK k entries).isSome || capGuard entries.length) = true)
    (Φ : (OptV × List (K × V)) → IProp GF) :
    (∀ entries' : List (K × V),
      ⌜entries' = (assocInsertBy eqK k v entries).2 ∧
        NoDupKeysBy eqK entries' ∧
        assocLookupBy eqK k entries' = some v ∧
        (∀ k' : K, k' ≠ k → assocLookupBy eqK k' entries' = assocLookupBy eqK k' entries)⌝ -∗
      Φ (ofOpt (assocLookupBy eqK k entries), entries')) ⊢@{IProp GF}
      wpWith MSpecs M TermPost
        (hashMap_insert_checked_as_itree capGuard ofOpt
          (CorePartialEqMethods.ofPure (Eff := Eff) eqK) entries k v) Φ := by
  unfold hashMap_insert_checked_as_itree
  rw [assocInsertItree_ofPure, pure_bind, assocInsertBy_fst_eq_assocLookupBy, hsafe]
  simp only [↓reduceIte, wpWith_pure]; iintro H; imodintro
  iapply H $$ %((assocInsertBy eqK k v entries).2) []
  ipureintro
  exact ⟨rfl, noDupKeysBy_assocInsertBy hlaw k v hnd,
    assocLookupBy_assocInsertBy_self hlaw k v entries,
    fun k' hne => assocLookupBy_assocInsertBy_ne hlaw k k' v
      ((hlaw.eq_false_iff k k').mpr (Ne.symm hne)) entries⟩

theorem wp_hashMap_insert_unbounded_ofPure {K V : Type}
    {eqK : K → K → Bool} (hlaw : LawfulEqBy eqK)
    {entries : List (K × V)} (hnd : NoDupKeysBy eqK entries) (k : K) (v : V)
    (Φ : (Option V × List (K × V)) → IProp GF) :
    (∀ entries' : List (K × V),
      ⌜entries' = (assocInsertBy eqK k v entries).2 ∧
        NoDupKeysBy eqK entries' ∧
        assocLookupBy eqK k entries' = some v ∧
        (∀ k' : K, k' ≠ k → assocLookupBy eqK k' entries' = assocLookupBy eqK k' entries)⌝ -∗
      Φ (assocLookupBy eqK k entries, entries')) ⊢@{IProp GF}
      wp MSpecs M
        (hashMap_insert_unbounded_itree
          (CorePartialEqMethods.ofPure (Eff := Eff) eqK) entries k v) Φ := by
  unfold hashMap_insert_unbounded_itree; rw [← hashMap_insert_checked_as_itree_true]
  exact wpWith_hashMap_insert_checked_ofPure id hlaw hnd k v (by simp) Φ

theorem wpWith_hashMap_insert_overflow {K V OptV : Type}
    {capGuard : Nat → Bool} (ofOpt : Option V → OptV) (eqK : K → K → Bool)
    {entries : List (K × V)} (k : K) (v : V) (hmiss : assocLookupBy eqK k entries = none)
    (hov : capGuard entries.length = false)
    (Φ : (OptV × List (K × V)) → IProp GF) :
    TermPost .Abort ⊢@{IProp GF}
      wpWith MSpecs M TermPost
        (hashMap_insert_checked_as_itree capGuard ofOpt
          (CorePartialEqMethods.ofPure (Eff := Eff) eqK) entries k v) Φ := by
  unfold hashMap_insert_checked_as_itree
  rw [assocInsertItree_ofPure, pure_bind, assocInsertBy_fst_eq_assocLookupBy, hmiss]
  simp only [Option.isSome_none, hov, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  unfold _root_.Aeneas.ITree.panic; rw [wpWith_term_eq]; iintro H; imodintro; iexact H

/-- End-to-end `wpWith` law for the idiomatic `*m.entry(k).or_default() = f(*v_ref)` pattern
    (`Aoc2018Day09::play` `*scores.entry(player).or_default() += points`):
    composes `hashMap_entry_checked_itree`, `hashMap_entry_or_default_itree`, the `or_default`
    backward closure, and the `entry` backward closure into a single verified map update! -/
theorem wpWith_hashMap_entry_or_default_update_ofPure {K V : Type}
    {capGuard : Nat → Bool} {eqK : K → K → Bool} (hlaw : LawfulEqBy eqK)
    {entries : List (K × V)} (hnd : NoDupKeysBy eqK entries) (k : K) (d : V) (upd : V → V)
    (hsafe : capGuard entries.length = true)
    (Φ : (V × List (K × V)) → IProp GF) :
    (∀ (v₀ : V) (entries' : List (K × V)),
      ⌜v₀ = (assocLookupBy eqK k entries).getD d ∧
        NoDupKeysBy eqK entries' ∧
        assocLookupBy eqK k entries' = some (upd v₀) ∧
        (∀ k' : K, k' ≠ k → assocLookupBy eqK k' entries' = assocLookupBy eqK k' entries)⌝ -∗
      Φ (v₀, entries')) ⊢@{IProp GF}
      wpWith MSpecs M TermPost
        (do
          let (e, backEntry) ←
            hashMap_entry_checked_itree capGuard
              (CorePartialEqMethods.ofPure (Eff := Eff) eqK) entries k
          let (v₀, backVal) ← hashMap_entry_or_default_itree (Pure.pure d) e
          let e' ← backVal (upd v₀)
          let entries' ← backEntry e'
          Pure.pure (v₀, entries')) Φ := by
  rw [hashMap_entry_checked_itree_ok _ k hsafe]; unfold hashMapEntryItree; rw [assocSplitItree_ofPure]
  rcases hsp : assocSplitBy eqK k entries with ⟨before, cur, after⟩
  have hcur_eq : cur.map Prod.snd = assocLookupBy eqK k entries := by
    have := assocSplitBy_snd_fst_map_snd_eq_assocLookupBy eqK k entries
    rwa [hsp] at this
  cases cur with
  | some kv_old =>
    rcases kv_old with ⟨k₀, v_old⟩
    obtain ⟨hk₀, hent_eq, hbef_ne⟩ := assocSplitBy_spec_some eqK k hsp
    have hk₀_eq : k₀ = k := (hlaw.eq_iff k₀ k).mp hk₀
    have hnd_new : NoDupKeysBy eqK (before ++ (k₀, upd v_old) :: after) :=
      hk₀_eq.symm ▸ noDupKeysBy_replace_split hlaw (upd v_old) hk₀ (hent_eq ▸ hnd)
    have hself : assocLookupBy eqK k (before ++ (k₀, upd v_old) :: after) = some (upd v_old) :=
      hk₀_eq.symm ▸ assocLookupBy_before_cons_after_self hlaw (upd v_old) hbef_ne
    have hother : ∀ k' : K, k' ≠ k →
        assocLookupBy eqK k' (before ++ (k₀, upd v_old) :: after) = assocLookupBy eqK k' entries := by
      intro k' hne; rw [hent_eq, hk₀_eq]
      exact assocLookupBy_before_cons_after_ne hlaw (upd v_old) (hlaw.refl k)
        ((hlaw.eq_false_iff k k').mpr (Ne.symm hne))
    simp only [hashMap_entry_or_default_itree, hashMapEntryOrDefaultItree]; rw [pure_bind]; dsimp only
    rw [pure_bind]; dsimp only; rw [pure_bind]; dsimp only
    rw [pure_bind]; dsimp only [HashMapEntryVal.toList]; rw [pure_bind, wpWith_pure]; iintro H; imodintro
    iapply H $$ %v_old %(before ++ (k₀, upd v_old) :: after) []
    ipureintro; exact ⟨by simp [← hcur_eq], hnd_new, hself, hother⟩
  | none =>
    obtain ⟨hbef_eq, haft_eq, hfresh⟩ := assocSplitBy_spec_none eqK k hsp
    subst hbef_eq; subst haft_eq
    have hnd_new : NoDupKeysBy eqK (before ++ [(k, upd d)]) :=
      noDupKeysBy_append_fresh hlaw (upd d) hnd hfresh
    have hself : assocLookupBy eqK k (before ++ [(k, upd d)]) = some (upd d) :=
      assocLookupBy_before_cons_after_self hlaw (upd d) hfresh
    have hother : ∀ k' : K, k' ≠ k →
        assocLookupBy eqK k' (before ++ [(k, upd d)]) = assocLookupBy eqK k' before := by
      intro k' hne
      exact assocLookupBy_append_singleton_ne eqK before (upd d)
        ((hlaw.eq_false_iff k k').mpr (Ne.symm hne))
    simp only [hashMap_entry_or_default_itree, hashMapEntryOrDefaultItree]; rw [pure_bind]; dsimp only
    rw [pure_bind]; dsimp only; rw [pure_bind, pure_bind]; dsimp only
    rw [pure_bind]; dsimp only [HashMapEntryVal.toList]; rw [pure_bind, wpWith_pure]; iintro H; imodintro
    iapply H $$ %d %(before ++ [(k, upd d)]) []
    ipureintro; exact ⟨by simp [← hcur_eq], hnd_new, hself, hother⟩

theorem wpWith_hashMap_into_iter {K V : Type} (entries : List (K × V))
    (Φ : List (K × V) → IProp GF) :
    Φ entries ⊢@{IProp GF}
      wpWith MSpecs M TermPost (hashMap_into_iter_itree (Eff := Eff) entries) Φ := by
  unfold hashMap_into_iter_itree; rw [wpWith_pure]; iintro H; imodintro; iexact H

theorem wpWith_hashMap_into_iter_next_as {K V OptP : Type}
    (ofOpt : Option (K × V) → OptP) (entries : List (K × V))
    (Φ : (OptP × List (K × V)) → IProp GF) :
    Φ (ofOpt (hashMap_into_iter_next_pure entries).1, (hashMap_into_iter_next_pure entries).2) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (hashMap_into_iter_next_as_itree (Eff := Eff) ofOpt entries) Φ := by
  unfold hashMap_into_iter_next_as_itree; dsimp only; rw [wpWith_pure]; iintro H; imodintro; iexact H

theorem wpWith_hashMap_into_iter_next {K V : Type} {eqK : K → K → Bool}
    {entries : List (K × V)} (hnd : NoDupKeysBy eqK entries)
    (Φ : (Option (K × V) × List (K × V)) → IProp GF) :
    ((⌜entries = []⌝ -∗ Φ (none, [])) ∧
     (∀ p rest, ⌜entries = p :: rest ∧ (∀ q ∈ rest, eqK p.1 q.1 = false) ∧ NoDupKeysBy eqK rest⌝ -∗
       Φ (some p, rest))) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (hashMap_into_iter_next_itree (Eff := Eff) entries) Φ := by
  unfold hashMap_into_iter_next_itree hashMap_into_iter_next_as_itree
  cases entries with
  | nil =>
    dsimp only [hashMap_into_iter_next_pure, id]; rw [wpWith_pure]; iintro H; imodintro
    ihave Hnil := (BI.and_elim_l (PROP := IProp GF)) $$ H
    iapply Hnil; ipureintro; rfl
  | cons p rest =>
    dsimp only [hashMap_into_iter_next_pure, id]; rw [wpWith_pure]; rw [noDupKeysBy_cons_iff] at hnd
    iintro H; imodintro
    ihave Hcons := (BI.and_elim_r (PROP := IProp GF)) $$ H
    iapply Hcons $$ %p %rest []
    ipureintro; exact ⟨rfl, hnd.1, hnd.2⟩

end WpSpecs

end HashMapITreeAndWPLaws

/-! ## Section 2: Reusable Map & `Entry` Call Packaging Engines (Shared with `BTreeMapOpsWP`) -/

section ReusableMapCallEngines

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-! ### 2.1 Nullary Constructor Engine (`HashMap::new` & `BTreeMap::new`) -/

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem assoc_ownCallArgs_0 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) (γt : LLBCThreadId)
    (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (hsigIn : info.sig.inputs = []) :
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF} ⌜args = []⌝ := by
  have hunp : ∀ (τs : List SymTy) (_ : τs = []) (a : rightProdType (τs.map ctx.carrier)),
      unpackRightProd ctx τs a = [] := by
    rintro _ rfl _; rfl
  unfold OwnCallArgs; dsimp only; rw [hunp info.sig.inputs hsigIn binds.a_args]
  have hpop : popCallValListBindsVal ctx opaqueSpec γt false info.sig.inputs [] binds.toCursor =
      (true, binds.toCursor) := by
    rw [hsigIn, popCallValListBindsVal.eq_def]
  rw [hpop]; dsimp only
  cases args with
  | nil => iintro _; ipureintro; rfl
  | cons _ _ =>
    rw [hsigIn, ownCallValListCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf

/-- Layer-2 `LFnSpec` for a nullary borrow-free constructor `fn() -> Out` (`HashMap::new`, `BTreeMap::new`). -/
noncomputable def assocNullaryByValLFnSpec {OutL1 : Type}
    (H_out : HiTyRel T GF Eff pc) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (t_out : _root_.ITree.ITree (termE ⊕ₑ Eff) OutL1)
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

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
noncomputable def assocNullaryByValPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info) (τ_out : SymTy)
    (_hsigIn : info.sig.inputs = []) (hsigOut : info.sig.output = τ_out)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (OutCarrier : AssocFnTyFam Eff krate fd)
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

theorem assocNullaryByVal_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info) (τ_out : SymTy)
    (hsigIn : info.sig.inputs = []) (hsigOut : info.sig.output = τ_out)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (hnb_out : τ_out.hasBorrows = false) (hadt : hvalid.ctx.adtMap = adtMap)
    (OutCarrier : AssocFnTyFam Eff krate fd)
    (hcar_out : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_out adtMap = OutCarrier tyC cV d)
    (fBody : ∀ tyCarriers constVals layouts dicts,
      _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCarrier tyCarriers constVals (layouts := layouts) dicts))
    {H_out : HiTyRel T GF Eff pc} (hres_out : hvalid.env.resolve? τ_out = some H_out)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    let OutT := OutCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
    let hOutEq : hvalid.ctx.carrier τ_out = OutT := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_out _ _ _
    (∀ (Ψ : OutT → IProp GF),
      lfn_wp pc TermPost func
        (assocNullaryByValLFnSpec H_out MSpecs TermPost
          (fBody hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
          (fun y_l1 y_hi => hvalid.bridge.rel τ_out H_out hres_out (cast hOutEq.symm y_l1) y_hi) Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (assocNullaryByValPolyITreeModel info hinf τ_out hsigIn hsigOut hnoMut OutCarrier hcar_out fBody)
          binds hadt opaqueSpec) := by
  intro OutT hOutEq
  unfold lfn_wp live_fn_wp; iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (assoc_ownCallArgs_0 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args hsigIn) $$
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
    unfold ReturnAndBackTuple; rw [hinf]; dsimp only; unfold PolyTyCtx.carrier; rw [hadt]
  let Ψ_out : OutT → IProp GF := fun y => binds.Ψ (cast (hT0.trans hT_out) y)
  have hwp_eq :
      wpWith (MSpecs γt) ⊤ TermPost
        ((fun a_args =>
          cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (assocNullaryByValPolyITreeModel info hinf τ_out hsigIn hsigOut hnoMut OutCarrier hcar_out fBody
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args) binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost
        (fBody hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts) Ψ_out := by
    dsimp only [assocNullaryByValPolyITreeModel]
    rw [assoc_wpWith_cast_eq _ hT_out, assoc_wpWith_cast_eq _ hT0]
    congr 1; funext y; dsimp only [Ψ_out]; rw [cast_cast]
  irevert Hwp; rw [hwp_eq]; iintro Hwp
  ihave Hc := Hcore $$ %Ψ_out
  iapply Hc $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([]) %callee_ret_ty
    [] [Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold assocNullaryByValLFnSpec
      isplitr; · ipureintro; rfl
      iframe Hpool_u Hwp
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold assocNullaryByValLFnSpec at Hpost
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

/-! ### 2.2 2-Shared-Borrow `Option<&'r0 V>` Query Engine (`#31 HashMap::get`) -/

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem assoc_ownCallArgs_2_shr_hetero {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) (γt : LLBCThreadId)
    (args : SpecList (MrValue × _root_.MiniRust.Ty)) (ρ₀ ρ₁ : RegionVar) (hρ_ne : ρ₀ ≠ ρ₁) (τ₀ τ₁ : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ₀ τ₀ .Shared, .ref ρ₁ τ₁ .Shared])
    (hnb₀ : τ₀.hasBorrows = false) (hnb₁ : τ₁.hasBorrows = false) {H₀ H₁ : HiTyRel T GF Eff pc}
    (hres₀ : env.resolve? τ₀ = some H₀) (hres₁ : env.resolve? τ₁ = some H₁) :
    let p : ctx.carrier (.ref ρ₀ τ₀ .Shared) × ctx.carrier (.ref ρ₁ τ₁ .Shared) :=
      cast (by rw [hsigIn]; rfl) binds.a_args
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF}
      ∃ (b₀ b₁ : ShrPlaceBind T GF Eff pc) (hH₀ : b₀.H_in = H₀) (hH₁ : b₁.H_in = H₁),
        ⌜args = [(.Ptr b₀.place.ptr, .Ptr (.Ref .Immutable H₀.semInterp.resolvedTy.pointee)),
                 (.Ptr b₁.place.ptr, .Ptr (.Ref .Immutable H₁.semInterp.resolvedTy.pointee))] ∧
          binds.shrBinds ρ₀ = [b₀] ∧ binds.compoundShrBinds ρ₀ = [] ∧ b₀.place.aligned = true ∧
          binds.shrBinds ρ₁ = [b₁] ∧ binds.compoundShrBinds ρ₁ = [] ∧ b₁.place.aligned = true ∧
          bridge.rel τ₀ H₀ hres₀ (cast (ctx.carrier_ref ρ₀ τ₀ .Shared) p.1) (hH₀ ▸ b₀.a_hi) ∧
          bridge.rel τ₁ H₁ hres₁ (cast (ctx.carrier_ref ρ₁ τ₁ .Shared) p.2) (hH₁ ▸ b₁.a_hi)⌝ ∗
        (b₀.loan ↦addr b₀.place) ∗ b₀.H_in.shrHiPlace γt b₀.q b₀.place b₀.a_hi b₀.w b₀.u ∗
        PlaceInboundsFor b₀.H_in b₀.place ∗
        (b₁.loan ↦addr b₁.place) ∗ b₁.H_in.shrHiPlace γt b₁.q b₁.place b₁.a_hi b₁.w b₁.u ∗
        PlaceInboundsFor b₁.H_in b₁.place := by
  intro p; unfold OwnCallArgs; dsimp only
  rw [mem_popCallValListBindsVal_pair_eq ctx opaqueSpec γt hsigIn binds.a_args binds.toCursor,
      mem_unpackRightProd_pair ctx hsigIn binds.a_args,
      mem_ownCallValListCore_pair_eq env ctx bridge opaqueSpec γt
        (.ref ρ₀ τ₀ .Shared) (.ref ρ₁ τ₁ .Shared) hsigIn p.1 p.2 args binds.toCursor]
  have hp0 : popCallValBindsVal ctx opaqueSpec γt false (.ref ρ₀ τ₀ .Shared) p.1 binds.toCursor =
      let (ob, c₁) := popCallShrBind binds.toCursor ρ₀; (ob.isSome, c₁) := by
    rw [popCallValBindsVal.eq_def]; simp [SymTy.hasBorrows, hnb₀]
  dsimp only; rw [hp0]
  cases hpop0 : popCallShrBind binds.toCursor ρ₀ with
  | mk ob₀ cur₁ =>
    cases ob₀ with
    | none => dsimp only; iintro ⟨%⟨hbad, _⟩, _⟩; simp at hbad
    | some b₀ =>
      have hp1 : popCallValBindsVal ctx opaqueSpec γt false (.ref ρ₁ τ₁ .Shared) p.2 cur₁ =
          let (ob, c₂) := popCallShrBind cur₁ ρ₁; (ob.isSome, c₂) := by
        rw [popCallValBindsVal.eq_def]; simp [SymTy.hasBorrows, hnb₁]
      dsimp only; rw [hp1]
      cases hpop1 : popCallShrBind cur₁ ρ₁ with
      | mk ob₁ cur₂ =>
        cases ob₁ with
        | none => dsimp only; iintro ⟨%⟨hbad, _⟩, _⟩; simp at hbad
        | some b₁ =>
          dsimp only
          rcases args with _ | ⟨⟨mv₀, ty₀⟩, _ | ⟨⟨mv₁, ty₁⟩, _ | _⟩⟩
          · rw [ownCallValListCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
          · rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq, hp0, hpop0]
            rw [ownCallValListCore.eq_def]; iintro ⟨_, _, %hf⟩; exact False.elim hf
          · rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq, hp0, hpop0]
            rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq, hp1, hpop1]
            rw [ownCallValListCore.eq_def]
            conv => lhs; arg 2; arg 1; rw [ownCallValCore.eq_def]
            conv => lhs; arg 2; arg 2; arg 1; rw [ownCallValCore.eq_def]
            simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              hnb₀, hnb₁, Bool.not_false, hpop0, hpop1]
            split
            · rename_i hn0; rw [hres₀] at hn0; cases hn0
            · rename_i H₀' h0'
              have hH0_eq : H₀' = H₀ := by rw [hres₀] at h0'; cases h0'; rfl
              subst hH0_eq
              split
              · rename_i hn1; rw [hres₁] at hn1; cases hn1
              · rename_i H₁' h1'
                have hH1_eq : H₁' = H₁ := by rw [hres₁] at h1'; cases h1'; rfl
                subst hH1_eq
                iintro ⟨%⟨_, hrem⟩,
                  ⟨%hH₀, %⟨hmv₀, hty₀, hal₀, _, _, hrel₀⟩, #Haddr₀, Hshr₀, #Hinb₀⟩,
                  ⟨%hH₁, %⟨hmv₁, hty₁, hal₁, _, _, hrel₁⟩, #Haddr₁, Hshr₁, #Hinb₁⟩, _⟩
                have hne10 : (ρ₁ == ρ₀) = false := beq_false_of_ne hρ_ne.symm
                have hne01 : (ρ₀ == ρ₁) = false := beq_false_of_ne hρ_ne
                have hcur1_ρ1 : cur₁.shrBinds ρ₁ = binds.shrBinds ρ₁ ∧
                    cur₁.compoundShrBinds ρ₁ = binds.compoundShrBinds ρ₁ ∧
                    cur₁.compoundShrBinds ρ₀ = binds.compoundShrBinds ρ₀ := by
                  unfold popCallShrBind AeneasCallBinds.toCursor at hpop0; dsimp only at hpop0
                  cases hl : binds.shrBinds ρ₀ <;> rw [hl] at hpop0 <;> cases hpop0; simp [hne10]
                have hcur2_ρ0 : cur₂.shrBinds ρ₀ = cur₁.shrBinds ρ₀ ∧
                    cur₂.compoundShrBinds ρ₀ = cur₁.compoundShrBinds ρ₀ ∧
                    cur₂.compoundShrBinds ρ₁ = cur₁.compoundShrBinds ρ₁ := by
                  unfold popCallShrBind at hpop1
                  cases hl : cur₁.shrBinds ρ₁ <;> rw [hl] at hpop1 <;> cases hpop1; simp [hne01]
                have hshr₀ : binds.shrBinds ρ₀ = [b₀] := by
                  unfold popCallShrBind AeneasCallBinds.toCursor at hpop0; dsimp only at hpop0
                  cases hl : binds.shrBinds ρ₀ with
                  | nil => rw [hl] at hpop0; cases hpop0
                  | cons b' tl =>
                    rw [hl] at hpop0; dsimp only at hpop0; injection hpop0 with hb hcur
                    have hr := (hrem ρ₀).2.2.1; rw [hcur2_ρ0.1, ← hcur] at hr
                    have htl : tl = [] := by simpa using hr
                    cases hb; subst htl; rfl
                have hshr₁ : binds.shrBinds ρ₁ = [b₁] := by
                  unfold popCallShrBind at hpop1
                  cases hl : cur₁.shrBinds ρ₁ with
                  | nil => rw [hl] at hpop1; cases hpop1
                  | cons b' tl =>
                    rw [hl] at hpop1; dsimp only at hpop1; injection hpop1 with hb hcur
                    have hr := (hrem ρ₁).2.2.1; rw [← hcur] at hr
                    have htl : tl = [] := by simpa using hr
                    rw [hcur1_ρ1.1] at hl; cases hb; subst htl; exact hl
                have hcomp₀ : binds.compoundShrBinds ρ₀ = [] := by
                  have hc := (hrem ρ₀).2.2.2.1; rwa [hcur2_ρ0.2.1, hcur1_ρ1.2.2] at hc
                have hcomp₁ : binds.compoundShrBinds ρ₁ = [] := by
                  have hc := (hrem ρ₁).2.2.2.1; rwa [hcur2_ρ0.2.2, hcur1_ρ1.2.1] at hc
                subst hmv₀ hty₀ hmv₁ hty₁; iexists b₀, b₁, hH₀, hH₁
                isplitr; · ipureintro; exact ⟨rfl, hshr₀, hcomp₀, hal₀, hshr₁, hcomp₁, hal₁, hrel₀, hrel₁⟩
                iframe Haddr₀ Hshr₀ Hinb₀ Haddr₁ Hshr₁ Hinb₁
          · rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq, hp0, hpop0]
            rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq, hp1, hpop1]
            rw [ownCallValListCore.eq_def]; iintro ⟨_, _, _, %hf⟩; exact False.elim hf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem assoc_adt_opt_ref_hasBorrows (optId : TypeDeclId) (ρ : RegionVar)
    (elemTy : SymTy) (optTrs : List SymTraitRef) :
    (SymTy.adt optId [] [.ref ρ elemTy .Shared] [] optTrs).hasBorrows = true := by
  rw [SymTy.hasBorrows.eq_def]; simp only [List.attach_cons, List.any_cons]
  rw [SymTy.hasBorrows.eq_def]; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem assoc_ownCallRet_optShrRef_none {krate : Crate} {fd : FunDecl}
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
  have hhb := assoc_adt_opt_ref_hasBorrows optId (.free 0) elemTy optTrs
  unfold OwnCallRet
  rw [assoc_popCallValBindsVal_heq ctx opaqueSpec γt {} hsigOut
    (v₂ := cast (by rw [hsigOut]) a_ret) (cast_heq (by rw [hsigOut]) a_ret).symm]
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
    rw [hop_pop, hprojMut]; dsimp only [popCallProjMutBindsForRegs]; rw [hpop_proj]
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
    rw [assoc_ownCallValCore_heq env ctx bridge opaqueSpec γt rv ty_ret {} hsigOut
      (v₂ := cast (by rw [hsigOut]) a_ret) (cast_heq (by rw [hsigOut]) a_ret).symm,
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
private theorem assoc_ownCallRet_optShrRef_some {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (info : InferredSigSlots)
    (optId : TypeDeclId) (elemTy : SymTy) (optTrs : List SymTraitRef)
    (hnb_elem : elemTy.hasBorrows = false)
    {H_V : HiTyRel T GF Eff pc} (hres_V : env.resolve? elemTy = some H_V)
    (discSome : Int) (vidSome : VariantId)
    (hsigOut : info.sig.output = .adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs)
    (hprojMut : (SymTy.adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs).projMutActiveRegions = [])
    (hkrate : env.krate = krate)
    (hnot_struct : structFieldSymTys? krate optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs = none)
    (henum_some : ∃ vdSome : VariantDecl,
      enumAdtVariantFields? krate [] optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
        vidSome (some discSome) ctx.aliasFuel = some (vdSome, [SymTy.ref (.free 0) elemTy .Shared]))
    (a_ret : ctx.carrier info.sig.output) (a_ref : ctx.carrier (SymTy.ref (.free 0) elemTy .Shared))
    (b_ret : ShrPlaceBind T GF Eff pc)
    (hb_ty : b_ret.innerTy = elemTy) (hb_H : b_ret.H_in = H_V) (hb_al : b_ret.place.aligned = true)
    (hrel : bridge.rel elemTy H_V hres_V
      (cast (ctx.carrier_ref (.free 0) elemTy .Shared) a_ref) (hb_H ▸ b_ret.a_hi))
    (rv : MrValue) (ty_ret : _root_.MiniRust.Ty) (retCur : CallBindCursor T GF Eff pc)
    (hretCur : retCur = { shrBinds := fun r => if r == .free 0 then [b_ret] else [] })
    (hop_pop : opaqueSpec.popAdt? ctx optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
      (cast (by rw [hsigOut]) a_ret) retCur = none)
    (hop_own : opaqueSpec.ownAdt? ctx γt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
      (cast (by rw [hsigOut]) a_ret) rv ty_ret retCur = none)
    (hunpack_some : ctx.adtCodec.unpackVariant? optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs
      (cast (by rw [hsigOut]) a_ret) = some (vidSome, discSome, ⟨[SymTy.ref (.free 0) elemTy .Shared], a_ref⟩))
    (hmr : mrEnumParts? rv ty_ret =
      some (discSome, [(.Ptr b_ret.place.ptr, .Ptr (.Ref .Immutable H_V.semInterp.resolvedTy.pointee))])) :
    (b_ret.loan ↦addr b_ret.place) ∗
      b_ret.H_in.shrHiPlace γt b_ret.q b_ret.place b_ret.a_hi b_ret.w b_ret.u ∗
      PlaceInboundsFor b_ret.H_in b_ret.place ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv := by
  rcases henum_some with ⟨vdSome, henum_some⟩
  have hhb := assoc_adt_opt_ref_hasBorrows optId (.free 0) elemTy optTrs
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
    rw [popProjAdtBindsList.eq_def]; simp only [unpackRightProd, ↓reduceDIte, cast_eq, hpop_ref]
    rw [popProjAdtBindsList.eq_def]
  have hpop_top :
      popCallValBindsVal ctx opaqueSpec γt false (.adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs)
        (cast (by rw [hsigOut]) a_ret) retCur = (true, curAfter) := by
    rw [popCallValBindsVal.eq_def]
    simp only [hhb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hop_pop, hprojMut]; dsimp only [popCallProjMutBindsForRegs]; rw [hpop_proj]
  unfold OwnCallRet
  rw [assoc_popCallValBindsVal_heq ctx opaqueSpec γt retCur hsigOut
    (v₂ := cast (by rw [hsigOut]) a_ret) (cast_heq (by rw [hsigOut]) a_ret).symm, hpop_top]; dsimp only
  iintro ⟨Haddr, Hshr, Hinb⟩
  iexists ty_ret
  isplitr; · ipureintro; exact ⟨rfl, hcurAfter_empty⟩
  have hcore_eq :
      ownCallValCore env ctx bridge opaqueSpec γt 32 false info.sig.output a_ret rv ty_ret retCur =
      iprop(⌜true = true ∧ true = true ∧ ∀ ρ : RegionVar, ([] : List (MutPlaceBind T GF Eff pc)) = []⌝ ∗
        ownProjAdtValCore env ctx bridge γt 32
          (.adt optId [] [SymTy.ref (.free 0) elemTy .Shared] [] optTrs)
          (cast (by rw [hsigOut]) a_ret) rv ty_ret (fun _ => []) retCur none) := by
    rw [assoc_ownCallValCore_heq env ctx bridge opaqueSpec γt rv ty_ret retCur hsigOut
      (v₂ := cast (by rw [hsigOut]) a_ret) (cast_heq (by rw [hsigOut]) a_ret).symm,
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
  rw [ownProjAdtValListCore.eq_def]; simp only [unpackRightProd, ↓reduceDIte, cast_eq]
  rw [ownProjAdtValListCore.eq_def]
  isplitl [Haddr Hshr Hinb]
  · rw [ownProjAdtValCore.eq_def]
    simp only [href_hb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hnb_elem, Bool.not_false, hpop_shr]
    split
    · rename_i hnone; rw [hres_V] at hnone; cases hnone
    · rename_i H_in hres_in
      have hHeq : H_in = H_V := Option.some.inj (hres_in.symm.trans hres_V)
      subst hHeq
      iexists hb_H
      isplitr
      · ipureintro
        exact ⟨trivial, rfl, hb_al, by rw [hb_ty], by rw [hb_ty]; exact hnb_elem, hrel⟩
      iframe Haddr Hshr Hinb
  · itrivial

/-- Layer-2 `LFnSpec` for `fn<'r0, 'r1>(&'r0 Map, &'r1 Q) -> Option<&'r0 V>` (`#31 HashMap::get`). -/
noncomputable def shrMapGetOptRefLFnSpec {MapL1 QL1 VL1 OptL1 : Type}
    (H_map H_Q H_V : HiTyRel T GF Eff pc) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (ofOpt : Option VL1 → OptL1)
    (q_map : Qp) (p_map : MrPlace) (m_l1 : MapL1) (m_hi : H_map.HiTy)
    (w_map : H_map.ShrWit) (u_map : LLBCVal) (q_key : Qp) (p_key : MrPlace) (q_l1 : QL1) (q_hi : H_Q.HiTy)
    (w_key : H_Q.ShrWit) (u_key : LLBCVal)
    (t_get : MapL1 → QL1 → _root_.ITree.ITree (termE ⊕ₑ Eff) OptL1) (relV : VL1 → H_V.HiTy → Prop)
    (Ψ : OptL1 → IProp GF)
    (discNone : Int := 0) (discSome : Int := 1) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p_map.ptr, .Ptr (.Ref .Immutable H_map.semInterp.resolvedTy.pointee)),
             (.Ptr p_key.ptr, .Ptr (.Ref .Immutable H_Q.semInterp.resolvedTy.pointee))] ∧
      p_map.aligned = true ∧ p_key.aligned = true⌝ ∗
    H_map.shrHiPlace γt q_map p_map m_hi w_map u_map ∗
    PlaceInboundsFor H_map p_map ∗
    H_Q.shrHiPlace γt q_key p_key q_hi w_key u_key ∗
    PlaceInboundsFor H_Q p_key ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost (t_get m_l1 q_l1) Ψ)
  Post γt rv := iprop(
    ∃ ty_ret : _root_.MiniRust.Ty,
      H_Q.shrHiPlace γt q_key p_key q_hi w_key u_key ∗
      ((⌜mrEnumParts? rv ty_ret = some (discNone, [])⌝ ∗
        H_map.shrHiPlace γt q_map p_map m_hi w_map u_map ∗
        NaPool γt (↑unsyncN) ∗
        Ψ (ofOpt none)) ∨
      (∃ (v_l1 : VL1) (v_hi : H_V.HiTy) (p_val : MrPlace) (w_val : H_V.ShrWit) (u_val : LLBCVal),
        ⌜relV v_l1 v_hi ∧ p_val.aligned = true ∧
          mrEnumParts? rv ty_ret =
            some (discSome, [(.Ptr p_val.ptr, .Ptr (.Ref .Immutable H_V.semInterp.resolvedTy.pointee))])⌝ ∗
        H_V.shrHiPlace γt q_map p_val v_hi w_val u_val ∗
        PlaceInboundsFor H_V p_val ∗
        (H_V.shrHiPlace γt q_map p_val v_hi w_val u_val -∗
          H_map.shrHiPlace γt q_map p_map m_hi w_map u_map) ∗
        NaPool γt (↑unsyncN) ∗
        Ψ (ofOpt (some v_l1)))))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
noncomputable def shrMapGetOptRefPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (mapTy qTy optRefTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref (.free 0) mapTy .Shared, .ref (.free 1) qTy .Shared])
    (hsigOut : info.sig.output = optRefTy) (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (MapCar QCar OptCar : AssocFnTyFam Eff krate fd)
    (hmap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d mapTy adtMap = MapCar tyC cV d)
    (hq_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d qTy adtMap = QCar tyC cV d)
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optRefTy adtMap = OptCar tyC cV d)
    (fGet : ∀ tyC cV lay (d : TraitDictTuple Eff krate fd tyC cV lay),
      MapCar tyC cV d → QCar tyC cV d → _root_.ITree.ITree (termE ⊕ₑ Eff) (OptCar tyC cV d)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    let pair_in : MapCar tyCarriers constVals dicts × QCar tyCarriers constVals dicts :=
      cast (by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only; rw [hsigIn]; dsimp only [List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, mem_evalHiCarrier_ref_adt,
          hmap_car tyCarriers constVals dicts, hq_car tyCarriers constVals dicts]) param
    cast (by
      simp only [ReturnAndBackTuple, hinf, hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut]
      exact congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) (hopt_car tyCarriers constVals dicts).symm)
      (fGet tyCarriers constVals layouts dicts pair_in.1 pair_in.2)

/-- Lift `shrMapGetOptRefLFnSpec` into `OwnStateSpecs.aeneasPolyFnSpec`, handling both `None` and
    `Some` plus `ShrReturnWands` across `[.free 0, .free 1]`. -/
theorem shrMapGetOptRef_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (mapTy qTy vTy : SymTy) (optId : TypeDeclId) (optTrs : List SymTraitRef)
    (hsigIn : info.sig.inputs = [.ref (.free 0) mapTy .Shared, .ref (.free 1) qTy .Shared])
    (hsigOut : info.sig.output = .adt optId [] [.ref (.free 0) vTy .Shared] [] optTrs)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [.free 0, .free 1])
    (hnb_map : mapTy.hasBorrows = false) (hnb_q : qTy.hasBorrows = false) (hnb_v : vTy.hasBorrows = false)
    (hprojMut : (SymTy.adt optId [] [.ref (.free 0) vTy .Shared] [] optTrs).projMutActiveRegions = [])
    (hadt : hvalid.ctx.adtMap = adtMap) (hkrate : hvalid.env.krate = krate)
    (MapCar QCar VCar OptCar : AssocFnTyFam Eff krate fd)
    (hmap_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d mapTy adtMap = MapCar tyC cV d)
    (hq_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d qTy adtMap = QCar tyC cV d)
    (hv_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vTy adtMap = VCar tyC cV d)
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d (.adt optId [] [.ref (.free 0) vTy .Shared] [] optTrs) adtMap =
        OptCar tyC cV d)
    (ofOpt : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      Option (VCar tyC cV d) → OptCar tyC cV d)
    (fGet : ∀ tyC cV lay (d : TraitDictTuple Eff krate fd tyC cV lay),
      MapCar tyC cV d → QCar tyC cV d → _root_.ITree.ITree (termE ⊕ₑ Eff) (OptCar tyC cV d))
    {H_map H_Q H_V : HiTyRel T GF Eff pc} (hres_map : hvalid.env.resolve? mapTy = some H_map)
    (hres_Q : hvalid.env.resolve? qTy = some H_Q) (hres_V : hvalid.env.resolve? vTy = some H_V)
    (discNone : Int) (vidNone : VariantId) (discSome : Int) (vidSome : VariantId)
    (hnot_struct : structFieldSymTys? krate optId [] [SymTy.ref (.free 0) vTy .Shared] [] optTrs = none)
    (henum_none : ∃ vdNone : VariantDecl,
      enumAdtVariantFields? krate [] optId [] [SymTy.ref (.free 0) vTy .Shared] [] optTrs
        vidNone (some discNone) hvalid.ctx.aliasFuel = some (vdNone, []))
    (henum_some : ∃ vdSome : VariantDecl,
      enumAdtVariantFields? krate [] optId [] [SymTy.ref (.free 0) vTy .Shared] [] optTrs
        vidSome (some discSome) hvalid.ctx.aliasFuel =
          some (vdSome, [SymTy.ref (.free 0) vTy .Shared]))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty)
    (hop_pop : ∀ a cur,
      opaqueSpec.popAdt? hvalid.ctx optId [] [.ref (.free 0) vTy .Shared] [] optTrs a cur = none)
    (hop_own : ∀ γt a mv ty cur,
      opaqueSpec.ownAdt? hvalid.ctx γt optId [] [.ref (.free 0) vTy .Shared] [] optTrs a mv ty cur = none)
    (hunpack_none :
      let hOptEq : hvalid.ctx.carrier (.adt optId [] [.ref (.free 0) vTy .Shared] [] optTrs) =
        OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
        unfold PolyTyCtx.carrier; rw [hadt]; exact hopt_car _ _ _
      hvalid.ctx.adtCodec.unpackVariant? optId [] [.ref (.free 0) vTy .Shared] [] optTrs
        (cast hOptEq.symm (ofOpt _ _ hvalid.ctx.dicts none)) = some (vidNone, discNone, ⟨[], ()⟩))
    (hunpack_some :
      let VT := VCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
      let hOptEq : hvalid.ctx.carrier (.adt optId [] [.ref (.free 0) vTy .Shared] [] optTrs) =
        OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
        unfold PolyTyCtx.carrier; rw [hadt]; exact hopt_car _ _ _
      let hRefEq : hvalid.ctx.carrier (.ref (.free 0) vTy .Shared) = VT := by
        rw [hvalid.ctx.carrier_ref]; unfold PolyTyCtx.carrier; rw [hadt]; exact hv_car _ _ _
      ∀ x : VT,
        hvalid.ctx.adtCodec.unpackVariant? optId [] [.ref (.free 0) vTy .Shared] [] optTrs
          (cast hOptEq.symm (ofOpt _ _ hvalid.ctx.dicts (some x))) =
          some (vidSome, discSome, ⟨[.ref (.free 0) vTy .Shared], cast hRefEq.symm x⟩)) :
    let MapT := MapCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
    let QT := QCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
    let VT := VCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
    let OptT := OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
    let hMapEq : hvalid.ctx.carrier mapTy = MapT := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hmap_car _ _ _
    let hQEq : hvalid.ctx.carrier qTy = QT := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hq_car _ _ _
    let hVEq : hvalid.ctx.carrier vTy = VT := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hv_car _ _ _
    (∀ (q_map : Qp) (p_map : MrPlace) (m_l1 : MapT) (m_hi : H_map.HiTy)
        (w_map : H_map.ShrWit) (u_map : LLBCVal)
        (q_key : Qp) (p_key : MrPlace) (q_l1 : QT) (q_hi : H_Q.HiTy)
        (w_key : H_Q.ShrWit) (u_key : LLBCVal)
        (_ : hvalid.bridge.rel mapTy H_map hres_map (cast hMapEq.symm m_l1) m_hi)
        (_ : hvalid.bridge.rel qTy H_Q hres_Q (cast hQEq.symm q_l1) q_hi)
        (Ψ : OptT → IProp GF),
      lfn_wp pc TermPost func
        (shrMapGetOptRefLFnSpec H_map H_Q H_V MSpecs TermPost
          (ofOpt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
          q_map p_map m_l1 m_hi w_map u_map
          q_key p_key q_l1 q_hi w_key u_key
          (fGet hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
          (fun v_l1 v_hi => hvalid.bridge.rel vTy H_V hres_V (cast hVEq.symm v_l1) v_hi)
          Ψ discNone discSome)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (shrMapGetOptRefPolyITreeModel info hinf mapTy qTy
            (.adt optId [] [.ref (.free 0) vTy .Shared] [] optTrs)
            hsigIn hsigOut hnoMut MapCar QCar OptCar hmap_car hq_car hopt_car fGet)
          binds hadt opaqueSpec) := by
  intro MapT QT VT OptT hMapEq hQEq hVEq
  let optTy := SymTy.adt optId [] [.ref (.free 0) vTy .Shared] [] optTrs
  have hOptEq : hvalid.ctx.carrier optTy = OptT := by
    unfold PolyTyCtx.carrier; rw [hadt]; exact hopt_car _ _ _
  have hRefEq : hvalid.ctx.carrier (.ref (.free 0) vTy .Shared) = VT := by
    rw [hvalid.ctx.carrier_ref]; exact hVEq
  have hne01 : RegionVar.free 0 ≠ .free 1 := by decide
  unfold lfn_wp live_fn_wp; iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (assoc_ownCallArgs_2_shr_hetero hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.free 0) (.free 1) hne01 mapTy qTy hsigIn hnb_map hnb_q hres_map hres_Q) $$ HownArgs with
    ⟨%b₀, %b₁, %hH₀, %hH₁,
      %⟨hargs_eq, hshr₀, hcomp₀, hal₀, hshr₁, hcomp₁, hal₁, hrel₀, hrel₁⟩,
      #Haddr₀, Hshr₀, #Hinb₀, #Haddr₁, Hshr₁, #Hinb₁⟩
  subst hargs_eq
  rcases b₀ with ⟨_, b₀_H, b₀_pl, _, b₀_q, b₀_ahi, b₀_w, b₀_u⟩
  rcases b₁ with ⟨_, b₁_H, b₁_pl, _, b₁_q, b₁_ahi, b₁_w, b₁_u⟩
  dsimp only at hH₀ hH₁ hal₀ hal₁ hrel₀ hrel₁ ⊢; subst b₀_H; subst b₁_H
  let p_raw : hvalid.ctx.carrier (.ref (.free 0) mapTy .Shared) ×
      hvalid.ctx.carrier (.ref (.free 1) qTy .Shared) :=
    cast (by rw [hsigIn]; rfl) binds.a_args
  let m_l1 : MapT := cast hMapEq (cast (hvalid.ctx.carrier_ref (.free 0) mapTy .Shared) p_raw.1)
  let q_l1 : QT := cast hQEq (cast (hvalid.ctx.carrier_ref (.free 1) qTy .Shared) p_raw.2)
  have hrel_m : hvalid.bridge.rel mapTy H_map hres_map (cast hMapEq.symm m_l1) b₀_ahi := by
    dsimp only [m_l1]; rw [cast_cast, cast_eq]; exact hrel₀
  have hrel_q : hvalid.bridge.rel qTy H_Q hres_Q (cast hQEq.symm q_l1) b₁_ahi := by
    dsimp only [q_l1]; rw [cast_cast, cast_eq]; exact hrel₁
  have hT0 : OptT =
      ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
    dsimp only [OptT]; simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, hopt_car]
  have hT_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
    unfold ReturnAndBackTuple; rw [hinf]; dsimp only; unfold PolyTyCtx.carrier; rw [hadt]
  have hpair_param :
      (cast (by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only; rw [hsigIn]; dsimp only [List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, mem_evalHiCarrier_ref_adt,
          hmap_car _ _ _, hq_car _ _ _])
        (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) : MapT × QT) =
      (m_l1, q_l1) := by
    have hP1 : rightProdType (info.sig.inputs.map hvalid.ctx.carrier) = (MapT × QT) := by
      rw [hsigIn]; dsimp only [List.map, rightProdType]
      rw [hvalid.ctx.carrier_ref, hvalid.ctx.carrier_ref, hMapEq, hQEq]
    have hP2 : rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
        (hvalid.ctx.carrier (.ref (.free 0) mapTy .Shared) ×
         hvalid.ctx.carrier (.ref (.free 1) qTy .Shared)) := by
      rw [hsigIn]; rfl
    have hB : MapT = hvalid.ctx.carrier (.ref (.free 0) mapTy .Shared) := by
      rw [hvalid.ctx.carrier_ref]; exact hMapEq.symm
    have hC : QT = hvalid.ctx.carrier (.ref (.free 1) qTy .Shared) := by
      rw [hvalid.ctx.carrier_ref]; exact hQEq.symm
    have hcc :
        (cast (by
          dsimp only [ParamTuple]; rw [hinf]; dsimp only
          rw [hsigIn]; dsimp only [List.map, rightProdType]
          rw [mem_evalHiCarrier_ref_adt, mem_evalHiCarrier_ref_adt,
            hmap_car _ _ _, hq_car _ _ _])
          (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) : MapT × QT) =
        cast hP1 binds.a_args := by
      rw [cast_cast]
    rw [hcc]
    have hcomp := mem_cast_prod_compat hP1 hP2 hB hC binds.a_args
    apply Prod.ext
    · apply eq_of_heq
      exact (cast_heq hB _).symm.trans ((heq_of_eq hcomp.1).trans
        ((cast_heq _ _).symm.trans (cast_heq hMapEq _).symm))
    · apply eq_of_heq
      exact (cast_heq hC _).symm.trans ((heq_of_eq hcomp.2).trans
        ((cast_heq _ _).symm.trans (cast_heq hQEq _).symm))
  let Ψ_out : OptT → IProp GF := fun y => binds.Ψ (cast (hT0.trans hT_out) y)
  have hwp_eq :
      wpWith (MSpecs γt) ⊤ TermPost
        ((fun a_args =>
          cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (shrMapGetOptRefPolyITreeModel info hinf mapTy qTy optTy
              hsigIn hsigOut hnoMut MapCar QCar OptCar hmap_car hq_car hopt_car fGet
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args) binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost
        (fGet hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts m_l1 q_l1)
        Ψ_out := by
    dsimp only [shrMapGetOptRefPolyITreeModel]; rw [hpair_param]
    rw [assoc_wpWith_cast_eq _ hT_out, assoc_wpWith_cast_eq _ hT0]
    congr 1; funext y; dsimp only [Ψ_out]; rw [cast_cast]
  irevert Hwp; rw [hwp_eq]; iintro Hwp
  ihave Hc := Hcore $$ %b₀_q %b₀_pl %m_l1 %b₀_ahi %b₀_w %b₀_u
    %b₁_q %b₁_pl %q_l1 %b₁_ahi %b₁_w %b₁_u %hrel_m %hrel_q %Ψ_out
  iapply Hc $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs
    %([(.Ptr b₀_pl.ptr, .Ptr (.Ref .Immutable H_map.semInterp.resolvedTy.pointee)),
       (.Ptr b₁_pl.ptr, .Ptr (.Ref .Immutable H_Q.semInterp.resolvedTy.pointee))])
    %callee_ret_ty [] [Hshr₀ Hshr₁ Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold shrMapGetOptRefLFnSpec
      isplitr; · ipureintro; exact ⟨rfl, hal₀, hal₁⟩
      iframe Hshr₀ Hinb₀ Hshr₁ Hinb₁ Hpool_u Hwp
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold shrMapGetOptRefLFnSpec at Hpost
    icases Hpost with ⟨%ty_ret, Hshr₁_back, Hnone | Hsome⟩
    · icases Hnone with ⟨%hmr, Hshr₀_back, Hpool_u', Hψ⟩
      let y_none : OptT := ofOpt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts none
      let res_val := cast (hT0.trans hT_out) y_none
      iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hshr₀_back Hshr₁_back Hpool'] Hpts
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
          isplitr [Hshr₀_back Hshr₁_back]
          · iapply (assoc_ownCallRet_optShrRef_none hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
              γt info optId vTy optTrs discNone vidNone hsigOut hprojMut hkrate
              hnot_struct henum_none a_ret rv ty_ret
              (hop_pop _ _) (hop_own _ _ _ _ _) (by rw [ha_ret_eq]; exact hunpack_none) hmr)
          · iapply (ShrReturnWands_of_noCompound binds ({} : CallBindCursor T GF Eff pc) γt
              (by
                intro ρ hρ; rw [hact] at hρ
                rcases List.mem_cons.mp hρ with rfl | h1
                · exact hcomp₀
                · cases List.mem_singleton.mp h1; exact hcomp₁))
            rw [hact, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_singleton.to_eq]
            isplitl [Hshr₀_back]
            · iintro _; rw [hshr₀, BigSepL.bigSepL_singleton.to_eq]; iframe Haddr₀ Hshr₀_back
            · iintro _; rw [hshr₁, BigSepL.bigSepL_singleton.to_eq]; iframe Haddr₁ Hshr₁_back
        · iexact Hpool'
    · icases Hsome with
        ⟨%v_l1, %v_hi, %p_val, %w_val, %u_val,
          %⟨hrel_v, hal_v, hmr⟩, Hshr_v, #Hinb_v, Hwand, Hpool_u', Hψ⟩
      iapply threadWP_fupd
      imod (loanAddrTok_alloc p_val) with ⟨%ℓ_ret, #Haddr_ret⟩
      imodintro
      let b_ret : ShrPlaceBind T GF Eff pc :=
        { innerTy := vTy, H_in := H_V, q := b₀_q, place := p_val, loan := ℓ_ret,
          a_hi := v_hi, w := w_val, u := u_val }
      let retCur : CallBindCursor T GF Eff pc :=
        { shrBinds := fun r => if r == .free 0 then [b_ret] else [] }
      let y_some : OptT := ofOpt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (some v_l1)
      let res_val := cast (hT0.trans hT_out) y_some
      iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hshr_v Hwand Hshr₁_back Hpool'] Hpts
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
          let a_ref : hvalid.ctx.carrier (.ref (.free 0) vTy .Shared) := cast hRefEq.symm v_l1
          have ha_ref_cast :
              cast (hvalid.ctx.carrier_ref (.free 0) vTy .Shared) a_ref = cast hVEq.symm v_l1 := by
            dsimp only [a_ref]; apply eq_of_heq
            exact (cast_heq _ _).trans ((cast_heq hRefEq.symm _).trans (cast_heq hVEq.symm _).symm)
          isplitl [Hshr_v]
          · iapply (assoc_ownCallRet_optShrRef_some hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
              γt info optId vTy optTrs hnb_v hres_V discSome vidSome hsigOut hprojMut hkrate
              hnot_struct henum_some a_ret a_ref b_ret rfl rfl hal_v
              (by rw [ha_ref_cast]; exact hrel_v) rv ty_ret retCur rfl
              (hop_pop _ _) (hop_own _ _ _ _ _) (by rw [ha_ret_eq]; exact hunpack_some v_l1) hmr)
            iframe Haddr_ret Hshr_v Hinb_v
          · iapply (ShrReturnWands_of_noCompound binds retCur γt
              (by
                intro ρ hρ; rw [hact] at hρ
                rcases List.mem_cons.mp hρ with rfl | h1
                · exact hcomp₀
                · cases List.mem_singleton.mp h1; exact hcomp₁))
            rw [hact, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_singleton.to_eq]
            have hret0 : retCur.shrBinds (.free 0) = [b_ret] := by simp [retCur]
            have hret1 : retCur.shrBinds (.free 1) = [] := by
              have : (RegionVar.free 1 == .free 0) = false := by decide
              simp [retCur, this]
            isplitl [Hwand]
            · rw [hret0, hshr₀, BigSepL.bigSepL_singleton.to_eq, BigSepL.bigSepL_singleton.to_eq]
              iintro ⟨_, Hshr_ret⟩
              ihave Hshr_restored := Hwand $$ Hshr_ret
              iframe Haddr₀ Hshr_restored
            · rw [hret1, hshr₁, BigSepL.bigSepL_singleton.to_eq]
              iintro _; iframe Haddr₁ Hshr₁_back
        · iexact Hpool'

/-! ### 2.3 1-Mutable-Borrow + 2-By-Value Engine (`#32 HashMap::insert`) -/

def oneMutBorrowTwoByValSig (τ_st τ_a1 τ_a2 τ_out : SymTy) : SymFunSig where
  regions  := [.free 0]
  inputs   := [.ref (.free 0) τ_st .Mut, τ_a1, τ_a2]
  output   := τ_out
  outlives := []

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem oneMutBorrowTwoByValSig_hasNonStaticMut (τ_st τ_a1 τ_a2 τ_out : SymTy) :
    (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out).hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature oneMutBorrowTwoByValSig
  simp only [SymFunSig.activeRegions, List.any_cons, List.any_nil, Bool.or_false]
  rw [SymTy.hasMutBorrowIn.eq_def]; simp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem oneMutBorrowTwoByValSig_nestedInnerRegions {τ_st τ_a1 τ_a2 τ_out : SymTy}
    (hnb_st : τ_st.hasBorrows = false) (hnb1 : τ_a1.hasBorrows = false)
    (hnb2 : τ_a2.hasBorrows = false) (hnb_out : τ_out.hasBorrows = false) :
    (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out).nestedInnerRegions = [] := by
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [show (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out).activeRegions = [.free 0] from rfl]
  simp only [List.filter_cons, List.filter_nil, oneMutBorrowTwoByValSig, List.flatMap_cons, List.flatMap_nil]
  have h0 : (SymTy.ref (.free 0) τ_st .Mut).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    simp [assoc_collectNestedOuter_nil_of_nb (.free 0) τ_st hnb_st, hnb_st]
  simp [h0, assoc_collectNestedOuter_nil_of_nb (.free 0) τ_a1 hnb1,
    assoc_collectNestedOuter_nil_of_nb (.free 0) τ_a2 hnb2,
    assoc_collectNestedOuter_nil_of_nb (.free 0) τ_out hnb_out]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem oneMutBorrowTwoByValSig_outlivesDagOrder (τ_st τ_a1 τ_a2 τ_out : SymTy) :
    (inferSigSlots (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out)).outlivesDagOrder = [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]
  rw [show (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out).activeRegions = [.free 0] from rfl]
  rw [show outlivesChildrenFor (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out) = fun _ => [] from by
    funext r; unfold outlivesChildrenFor oneMutBorrowTwoByValSig; rfl]
  rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem oneMutBorrowTwoByValSig_mainInSlotTys {τ_st τ_a1 τ_a2 τ_out : SymTy}
    (hnb_st : τ_st.hasBorrows = false) (hnb1 : τ_a1.hasBorrows = false)
    (hnb2 : τ_a2.hasBorrows = false) (hnb_out : τ_out.hasBorrows = false) :
    mainInSlotTysAt (inferSigSlots (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out)) (.free 0) = [] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out)).sig =
      oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out from rfl]
  rw [oneMutBorrowTwoByValSig_nestedInnerRegions hnb_st hnb1 hnb2 hnb_out]
  obtain ⟨hd, hp, _⟩ := assoc_slotLists_nil_of_nb (.free 0) τ_out hnb_out
  simp [oneMutBorrowTwoByValSig, hd, hp]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem oneMutBorrowTwoByValSig_mainOutSlotTys {τ_st τ_a1 τ_a2 τ_out : SymTy}
    (hnb_st : τ_st.hasBorrows = false) (hnb1 : τ_a1.hasBorrows = false)
    (hnb2 : τ_a2.hasBorrows = false) (hnb_out : τ_out.hasBorrows = false) :
    mainOutSlotTysAt (inferSigSlots (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out)) (.free 0) =
      [τ_st.eraseSlotTy] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out)).sig =
      oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out from rfl]
  rw [oneMutBorrowTwoByValSig_nestedInnerRegions hnb_st hnb1 hnb2 hnb_out]
  obtain ⟨hd1, hp1, _⟩ := assoc_slotLists_nil_of_nb (.free 0) τ_a1 hnb1
  obtain ⟨hd2, hp2, _⟩ := assoc_slotLists_nil_of_nb (.free 0) τ_a2 hnb2
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
    List.append_nil, oneMutBorrowTwoByValSig, List.flatMap_cons]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp only [beq_self_eq_true, ↓reduceIte]
  rw [SymTy.projMutSlotTysAt.eq_def]; simp [hd1, hp1, hd2, hp2]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem assoc_ownCallArgs_3 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) (γt : LLBCThreadId)
    (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (τ₀ τ₁ τ₂ : SymTy) (hsigIn : info.sig.inputs = [τ₀, τ₁, τ₂]) :
    let t : ctx.carrier τ₀ × ctx.carrier τ₁ × ctx.carrier τ₂ := cast (by rw [hsigIn]; rfl) binds.a_args
    let (ok₀, cur₁) := popCallValBindsVal ctx opaqueSpec γt false τ₀ t.1 binds.toCursor
    let (ok₁, cur₂) := popCallValBindsVal ctx opaqueSpec γt false τ₁ t.2.1 cur₁
    let (ok₂, cur₃) := popCallValBindsVal ctx opaqueSpec γt false τ₂ t.2.2 cur₂
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF}
      ∃ (mv₀ : MrValue) (ty₀ : _root_.MiniRust.Ty)
        (mv₁ : MrValue) (ty₁ : _root_.MiniRust.Ty)
        (mv₂ : MrValue) (ty₂ : _root_.MiniRust.Ty),
        ⌜args = [(mv₀, ty₀), (mv₁, ty₁), (mv₂, ty₂)] ∧
          ok₀ = true ∧ ok₁ = true ∧ ok₂ = true ∧
          (∀ ρ, cur₃.mutBinds ρ = [] ∧ cur₃.nestedMutBinds ρ = [] ∧
            cur₃.shrBinds ρ = [] ∧ cur₃.compoundShrBinds ρ = [] ∧
            cur₃.projMutBinds ρ = [] ∧ cur₃.nestedProjMutBinds ρ = [])⌝ ∗
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₀ t.1 mv₀ ty₀ binds.toCursor ∗
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ t.2.1 mv₁ ty₁ cur₁ ∗
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ t.2.2 mv₂ ty₂ cur₂ := by
  intro t
  have hunp : unpackRightProd ctx info.sig.inputs binds.a_args = [⟨τ₀, t.1⟩, ⟨τ₁, t.2.1⟩, ⟨τ₂, t.2.2⟩] := by
    dsimp only [t]
    have hgen : ∀ (τs : List SymTy) (h : τs = [τ₀, τ₁, τ₂]) (a : rightProdType (τs.map ctx.carrier)),
        unpackRightProd ctx τs a =
          [⟨τ₀, (cast (by rw [h]; rfl) a : ctx.carrier τ₀ × ctx.carrier τ₁ × ctx.carrier τ₂).1⟩,
           ⟨τ₁, (cast (by rw [h]; rfl) a : ctx.carrier τ₀ × ctx.carrier τ₁ × ctx.carrier τ₂).2.1⟩,
           ⟨τ₂, (cast (by rw [h]; rfl) a : ctx.carrier τ₀ × ctx.carrier τ₁ × ctx.carrier τ₂).2.2⟩] := by
      rintro _ rfl ⟨a₀, a₁, a₂⟩; rfl
    exact hgen info.sig.inputs hsigIn binds.a_args
  unfold OwnCallArgs; dsimp only; rw [hunp]
  have hpop3 :
      popCallValListBindsVal ctx opaqueSpec γt false info.sig.inputs
        [⟨τ₀, t.1⟩, ⟨τ₁, t.2.1⟩, ⟨τ₂, t.2.2⟩] binds.toCursor =
      let (ok₀, c₁) := popCallValBindsVal ctx opaqueSpec γt false τ₀ t.1 binds.toCursor
      let (ok₁, c₂) := popCallValBindsVal ctx opaqueSpec γt false τ₁ t.2.1 c₁
      let (ok₂, c₃) := popCallValBindsVal ctx opaqueSpec γt false τ₂ t.2.2 c₂
      (ok₀ && (ok₁ && (ok₂ && true)), c₃) := by
    rw [hsigIn]; rw [popCallValListBindsVal.eq_def]; simp only [↓reduceDIte, cast_eq]
    rw [popCallValListBindsVal.eq_def]; simp only [↓reduceDIte, cast_eq]
    rw [popCallValListBindsVal.eq_def]; simp only [↓reduceDIte, cast_eq]
    rw [popCallValListBindsVal.eq_def]
  have hcore3 :
      ownCallValListCore env ctx bridge opaqueSpec γt 32 false info.sig.inputs
        [⟨τ₀, t.1⟩, ⟨τ₁, t.2.1⟩, ⟨τ₂, t.2.2⟩] args binds.toCursor =
      ownCallValListCore env ctx bridge opaqueSpec γt 32 false [τ₀, τ₁, τ₂]
        [⟨τ₀, t.1⟩, ⟨τ₁, t.2.1⟩, ⟨τ₂, t.2.2⟩] args binds.toCursor := by
    rw [hsigIn]
  rw [hpop3, hcore3]; dsimp only
  rcases args with _ | ⟨⟨mv₀, ty₀⟩, _ | ⟨⟨mv₁, ty₁⟩, _ | ⟨⟨mv₂, ty₂⟩, _ | _⟩⟩⟩
  · rw [ownCallValListCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
  · rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
    rw [ownCallValListCore.eq_def]; iintro ⟨_, _, %hf⟩; exact False.elim hf
  · rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
    rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
    rw [ownCallValListCore.eq_def]; iintro ⟨_, _, _, %hf⟩; exact False.elim hf
  · rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
    rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
    rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]; rw [ownCallValListCore.eq_def]
    iintro ⟨%⟨hok, hrem⟩, H₀, H₁, H₂, _⟩; simp only [Bool.and_true, Bool.and_eq_true] at hok
    iexists mv₀, ty₀, mv₁, ty₁, mv₂, ty₂
    isplitr; · ipureintro; exact ⟨rfl, hok.1, hok.2.1, hok.2.2, hrem⟩
    iframe H₀ H₁ H₂
  · rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
    rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
    rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
    rw [ownCallValListCore.eq_def]; iintro ⟨_, _, _, _, %hf⟩; exact False.elim hf

/-- Layer-2 `LFnSpec` for `fn<'r0>(&'r0 mut St, Arg1, Arg2) -> Out` (`#32 HashMap::insert`). -/
noncomputable def oneMutBorrowTwoByValLFnSpec {StL1 OutL1 : Type}
    (H_st H_a1 H_a2 H_out : HiTyRel T GF Eff pc) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (p_st : MrPlace) (st_hi : H_st.HiTy) (v_st : LLBCVal)
    (a1_hi : H_a1.HiTy) (a2_hi : H_a2.HiTy)
    (t_step : _root_.ITree.ITree (termE ⊕ₑ Eff) (OutL1 × StL1)) (relSt : StL1 → H_st.HiTy → Prop)
    (relOut : OutL1 → H_out.HiTy → Prop)
    (Ψ : (OutL1 × StL1) → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ∃ mv₁ mv₂ : MrValue,
      ⌜args = [(.Ptr p_st.ptr, .Ptr (.Ref .Mutable H_st.semInterp.resolvedTy.pointee)),
               (mv₁, H_a1.semInterp.resolvedTy.ty),
               (mv₂, H_a2.semInterp.resolvedTy.ty)] ∧
        p_st.aligned = true⌝ ∗
      H_st.ownHiPlace γt p_st st_hi v_st ∗
      PlaceInboundsFor H_st p_st ∗
      H_a1.hiOwnVal γt a1_hi mv₁ ∗
      H_a2.hiOwnVal γt a2_hi mv₂ ∗
      NaPool γt (↑unsyncN) ∗
      wpWith (MSpecs γt) ⊤ TermPost t_step Ψ)
  Post γt rv := iprop(
    ∃ (out_l1 : OutL1) (st'_l1 : StL1) (out_hi : H_out.HiTy) (st'_hi : H_st.HiTy) (v_st' : LLBCVal),
      ⌜relOut out_l1 out_hi ∧ relSt st'_l1 st'_hi⌝ ∗
      H_out.hiOwnVal γt out_hi rv ∗
      H_st.ownHiPlace γt p_st st'_hi v_st' ∗
      NaPool γt (↑unsyncN) ∗
      Ψ (out_l1, st'_l1))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
noncomputable def oneMutBorrowTwoByValPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (τ_st τ_a1 τ_a2 τ_out : SymTy) (hsig : info.sig = oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_st : τ_st.hasBorrows = false) (hnb1 : τ_a1.hasBorrows = false)
    (hnb2 : τ_a2.hasBorrows = false) (hnb_out : τ_out.hasBorrows = false)
    (StCar Arg1Car Arg2Car OutCar : AssocFnTyFam Eff krate fd)
    (hcar_st : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_st adtMap = StCar tyC cV d)
    (hcar_a1 : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_a1 adtMap = Arg1Car tyC cV d)
    (hcar_a2 : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_a2 adtMap = Arg2Car tyC cV d)
    (hcar_out : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_out adtMap = OutCar tyC cV d)
    (fStep : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      (layouts : Fin fd.generics.numTypes → RustLayout) →
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) →
      StCar tyCarriers constVals dicts → Arg1Car tyCarriers constVals dicts →
      Arg2Car tyCarriers constVals dicts →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (OutCar tyCarriers constVals dicts × StCar tyCarriers constVals dicts)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts a_args =>
    let tup_in : StCar tyCarriers constVals dicts ×
        Arg1Car tyCarriers constVals dicts × Arg2Car tyCarriers constVals dicts :=
      cast (by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [oneMutBorrowTwoByValSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, hcar_st tyCarriers constVals dicts,
          hcar_a1 tyCarriers constVals dicts, hcar_a2 tyCarriers constVals dicts]) a_args
    let hcar_er : evalHiCarrier krate fd tyCarriers constVals dicts τ_st.eraseSlotTy adtMap =
        StCar tyCarriers constVals dicts :=
      (sio_evalHiCarrier_eq_of_eraseSlotTy_eq tyCarriers constVals dicts adtMap
        (sio_symTy_eraseSlotTy_idem τ_st)).trans (hcar_st tyCarriers constVals dicts)
    let it : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (OutCar tyCarriers constVals dicts ×
         (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (StCar tyCarriers constVals dicts))) :=
      (fStep tyCarriers constVals layouts dicts tup_in.1 tup_in.2.1 tup_in.2.2) >>= fun p =>
        Pure.pure (p.1, fun () => Pure.pure p.2)
    cast (by
      simp only [ReturnAndBackTuple, hinf]; rw [hinfo_eq, hsig]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out).hasNonStaticMutSignature then
            evalHiCarrier krate fd tyCarriers constVals dicts (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out).output adtMap ×
            BackClosureTuple Eff krate fd tyCarriers constVals dicts
              (inferSigSlots (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out)) adtMap
          else evalHiCarrier krate fd tyCarriers constVals dicts (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out).output adtMap)
      rw [oneMutBorrowTwoByValSig_hasNonStaticMut]; dsimp only [↓reduceIte, BackClosureTuple]
      rw [oneMutBorrowTwoByValSig_outlivesDagOrder]
      dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out)).sig.nestedInnerRegions = [] from
        oneMutBorrowTwoByValSig_nestedInnerRegions hnb_st hnb1 hnb2 hnb_out]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [oneMutBorrowTwoByValSig_mainInSlotTys hnb_st hnb1 hnb2 hnb_out,
        oneMutBorrowTwoByValSig_mainOutSlotTys hnb_st hnb1 hnb2 hnb_out]
      simp [oneMutBorrowTwoByValSig, rightProdType, hcar_out tyCarriers constVals dicts, hcar_er]) it

/-- Lift `oneMutBorrowTwoByValLFnSpec` cleanly into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem oneMutBorrowTwoByVal_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (τ_st τ_a1 τ_a2 τ_out : SymTy) (hsig : info.sig = oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_st : τ_st.hasBorrows = false) (hnb1 : τ_a1.hasBorrows = false)
    (hnb2 : τ_a2.hasBorrows = false) (hnb_out : τ_out.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap) (StCar Arg1Car Arg2Car OutCar : AssocFnTyFam Eff krate fd)
    (hcar_st : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_st adtMap = StCar tyC cV d)
    (hcar_a1 : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_a1 adtMap = Arg1Car tyC cV d)
    (hcar_a2 : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_a2 adtMap = Arg2Car tyC cV d)
    (hcar_out : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_out adtMap = OutCar tyC cV d)
    (fStep : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      (layouts : Fin fd.generics.numTypes → RustLayout) →
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) →
      StCar tyCarriers constVals dicts → Arg1Car tyCarriers constVals dicts →
      Arg2Car tyCarriers constVals dicts →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (OutCar tyCarriers constVals dicts × StCar tyCarriers constVals dicts))
    {H_st H_a1 H_a2 H_out : HiTyRel T GF Eff pc} (hres_st : hvalid.env.resolve? τ_st = some H_st)
    (hres_a1 : hvalid.env.resolve? τ_a1 = some H_a1) (hres_a2 : hvalid.env.resolve? τ_a2 = some H_a2)
    (hres_out : hvalid.env.resolve? τ_out = some H_out)
    (her_st : SymEraseCompat hvalid.env hvalid.ctx hvalid.bridge τ_st H_st)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    let h_st_eq : hvalid.ctx.carrier τ_st =
        StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_st _ _ _
    let h_a1_eq : hvalid.ctx.carrier τ_a1 =
        Arg1Car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_a1 _ _ _
    let h_a2_eq : hvalid.ctx.carrier τ_a2 =
        Arg2Car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_a2 _ _ _
    let h_out_eq : hvalid.ctx.carrier τ_out =
        OutCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_out _ _ _
    (∀ (p_st : MrPlace) (st_l1 : StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
        (a1_l1 : Arg1Car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
        (a2_l1 : Arg2Car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
        (st_hi : H_st.HiTy) (v_st : LLBCVal) (a1_hi : H_a1.HiTy) (a2_hi : H_a2.HiTy)
        (_ : hvalid.bridge.rel τ_st H_st hres_st (cast h_st_eq.symm st_l1) st_hi)
        (_ : hvalid.bridge.rel τ_a1 H_a1 hres_a1 (cast h_a1_eq.symm a1_l1) a1_hi)
        (_ : hvalid.bridge.rel τ_a2 H_a2 hres_a2 (cast h_a2_eq.symm a2_l1) a2_hi)
        (Ψ : (OutCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
              StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) → IProp GF),
      lfn_wp pc TermPost func
        (oneMutBorrowTwoByValLFnSpec H_st H_a1 H_a2 H_out MSpecs TermPost p_st st_hi v_st a1_hi a2_hi
          (fStep hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts st_l1 a1_l1 a2_l1)
          (fun st'_l1 st'_hi => hvalid.bridge.rel τ_st H_st hres_st (cast h_st_eq.symm st'_l1) st'_hi)
          (fun out_l1 out_hi => hvalid.bridge.rel τ_out H_out hres_out (cast h_out_eq.symm out_l1) out_hi)
          Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (oneMutBorrowTwoByValPolyITreeModel info hinf τ_st τ_a1 τ_a2 τ_out hsig hinfo_eq
            hnb_st hnb1 hnb2 hnb_out StCar Arg1Car Arg2Car OutCar hcar_st hcar_a1 hcar_a2 hcar_out fStep)
          binds hadt opaqueSpec) := by
  intro h_st_eq h_a1_eq h_a2_eq h_out_eq
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by
    rw [hsig]; exact oneMutBorrowTwoByValSig_hasNonStaticMut τ_st τ_a1 τ_a2 τ_out
  have hact : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by
    rw [hinfo_eq, hsig]; exact oneMutBorrowTwoByValSig_outlivesDagOrder τ_st τ_a1 τ_a2 τ_out
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]
    change (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out).nestedInnerRegions.contains (.free 0) = false
    rw [oneMutBorrowTwoByValSig_nestedInnerRegions hnb_st hnb1 hnb2 hnb_out]; rfl
  have hsigIn : info.sig.inputs = [.ref (.free 0) τ_st .Mut, τ_a1, τ_a2] := by rw [hsig]; rfl
  have hsigOut : info.sig.output = τ_out := by rw [hsig]; rfl
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  unfold lfn_wp live_fn_wp; iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (assoc_ownCallArgs_3 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref (.free 0) τ_st .Mut) τ_a1 τ_a2 hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %mv1, %ty1, %mv2, %ty2, %⟨hargs_eq, hok0, hok1, hok2, hrem⟩, Hhd, Hmid, Htl⟩
  subst hargs_eq
  cases hpop : popCallMutBind false binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (mem_ownCallValCore_ref_mut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) τ_st _ mv0 ty0 binds.toCursor cur₁ hne0 hnb_st hpop) $$ Hhd with %hf
      exact False.elim hf
    | some b =>
      icases (mem_ownCallValCore_ref_mut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) τ_st _ mv0 ty0 binds.toCursor cur₁ b hne0 hnb_st hpop hres_st) $$ Hhd with
        ⟨%v_b, %st_hi, %⟨hmv0, hty0, hal_b, her_b, hb_nb, _hH, hrel_st⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv0; subst hty0
      let t_raw : hvalid.ctx.carrier (.ref (.free 0) τ_st .Mut) ×
          hvalid.ctx.carrier τ_a1 × hvalid.ctx.carrier τ_a2 :=
        cast (by rw [hsigIn]; rfl) binds.a_args
      have hstep1 :
          popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) τ_st .Mut)
            t_raw.1 binds.toCursor = (true, cur₁) := by
        rw [popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne0 hnb_st, hpop]
      have hstep2 :
          popCallValBindsVal hvalid.ctx opaqueSpec γt false τ_a1 t_raw.2.1 cur₁ = (true, cur₁) := by
        rw [popCallValBindsVal.eq_def]; simp [hnb1]
      have hstep3 :
          popCallValBindsVal hvalid.ctx opaqueSpec γt false τ_a2 t_raw.2.2 cur₁ = (true, cur₁) := by
        rw [popCallValBindsVal.eq_def]; simp [hnb2]
      have hrem1 : AssocCurEmpty cur₁ := by
        change (let (ok₀, c₁) := popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) τ_st .Mut) t_raw.1 binds.toCursor
          let (ok₁, c₂) := popCallValBindsVal hvalid.ctx opaqueSpec γt false τ_a1 t_raw.2.1 c₁
          let (ok₂, c₃) := popCallValBindsVal hvalid.ctx opaqueSpec γt false τ_a2 t_raw.2.2 c₂
          AssocCurEmpty c₃) at hrem
        rw [hstep1] at hrem; dsimp only at hrem; rw [hstep2] at hrem; dsimp only at hrem
        rw [hstep3] at hrem; exact hrem
      have Hmid_eq :
          ownCallValCore hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt 32 false τ_a1 t_raw.2.1 mv1 ty1
            (popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) τ_st .Mut) t_raw.1 binds.toCursor).2 =
          OwnBorrowFreeArg hvalid.env hvalid.ctx hvalid.bridge γt τ_a1 t_raw.2.1 mv1 ty1 := by
        rw [hstep1]; exact mem_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ _ _ hnb1
      have Htl_eq :
          ownCallValCore hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt 32 false τ_a2 t_raw.2.2 mv2 ty2
            (popCallValBindsVal hvalid.ctx opaqueSpec γt false τ_a1 t_raw.2.1
              (popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) τ_st .Mut) t_raw.1 binds.toCursor).2).2 =
          OwnBorrowFreeArg hvalid.env hvalid.ctx hvalid.bridge γt τ_a2 t_raw.2.2 mv2 ty2 := by
        rw [hstep1, hstep2]; exact mem_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ _ _ hnb2
      irevert Hmid; rw [Hmid_eq]; iintro Hmid; irevert Htl; rw [Htl_eq]; iintro Htl
      icases (mem_ownBorrowFreeArg_elim hvalid.env hvalid.ctx hvalid.bridge γt τ_a1 t_raw.2.1 mv1 ty1 hres_a1) $$
        Hmid with ⟨%a1_hi, %⟨hty1, hrel1⟩, Hown1⟩
      icases (mem_ownBorrowFreeArg_elim hvalid.env hvalid.ctx hvalid.bridge γt τ_a2 t_raw.2.2 mv2 ty2 hres_a2) $$
        Htl with ⟨%a2_hi, %⟨hty2, hrel2⟩, Hown2⟩
      subst hty1; subst hty2
      obtain ⟨hshr_eq, hcomp_eq, hmut_eq, hnest_eq, hproj_eq, hnest_proj_eq⟩ :=
        assoc_drain_mutBind_free0 binds hpop hrem1
      let a_param := cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args
      let tup_l1 : StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
          Arg1Car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
          Arg2Car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts :=
        cast (by
          dsimp only [ParamTuple]; rw [hinf]; dsimp only
          rw [hsig]; dsimp only [oneMutBorrowTwoByValSig, List.map, rightProdType]
          rw [mem_evalHiCarrier_ref_adt, hcar_st _ _ _, hcar_a1 _ _ _, hcar_a2 _ _ _]) a_param
      have htup_eq :
          cast h_st_eq.symm tup_l1.1 =
            cast (hvalid.ctx.carrier_ref (.free 0) τ_st .Mut) t_raw.1 ∧
          cast h_a1_eq.symm tup_l1.2.1 = t_raw.2.1 ∧
          cast h_a2_eq.symm tup_l1.2.2 = t_raw.2.2 := by
        have h3 : ∀ {X A₁ A₂ B₁ B₂ C₁ C₂ : Type}
            (hX1 : X = (A₁ × B₁ × C₁)) (hX2 : X = (A₂ × B₂ × C₂))
            (hA : A₂ = A₁) (hB : B₂ = B₁) (hC : C₂ = C₁) (x : X),
            cast hA (cast hX2 x).1 = (cast hX1 x).1 ∧
            cast hB (cast hX2 x).2.1 = (cast hX1 x).2.1 ∧
            cast hC (cast hX2 x).2.2 = (cast hX1 x).2.2 := by
          intro X A₁ A₂ B₁ B₂ C₁ C₂ hX1 hX2 hA hB hC x
          subst hA; subst hB; subst hC; subst hX1
          have : hX2 = rfl := Subsingleton.elim _ _; subst this; exact ⟨rfl, rfl, rfl⟩
        have hX1 : rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
            (hvalid.ctx.carrier (.ref (.free 0) τ_st .Mut) ×
             hvalid.ctx.carrier τ_a1 × hvalid.ctx.carrier τ_a2) := by rw [hsigIn]; rfl
        have hA' : StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts =
            hvalid.ctx.carrier (.ref (.free 0) τ_st .Mut) := by
          rw [hvalid.ctx.carrier_ref]; exact h_st_eq.symm
        have hX2 : rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
            (StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
             Arg1Car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
             Arg2Car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) := by
          rw [hX1, hA', h_a1_eq, h_a2_eq]
        have htup_cc : tup_l1 = cast hX2 binds.a_args := by dsimp only [tup_l1, a_param]; rw [cast_cast]
        obtain ⟨e1, e2, e3⟩ := h3 hX1 hX2 hA' h_a1_eq.symm h_a2_eq.symm binds.a_args
        rw [htup_cc]
        refine ⟨?_, e2, e3⟩
        apply eq_of_heq
        exact (cast_heq h_st_eq.symm _).trans ((cast_heq hA' _).symm.trans
          ((heq_of_eq e1).trans (cast_heq _ _).symm))
      have hrel_st_l1 : hvalid.bridge.rel τ_st H_st hres_st (cast h_st_eq.symm tup_l1.1) st_hi := by
        rw [htup_eq.1]; exact hrel_st
      have hrel_a1_l1 : hvalid.bridge.rel τ_a1 H_a1 hres_a1 (cast h_a1_eq.symm tup_l1.2.1) a1_hi := by
        rw [htup_eq.2.1]; exact hrel1
      have hrel_a2_l1 : hvalid.bridge.rel τ_a2 H_a2 hres_a2 (cast h_a2_eq.symm tup_l1.2.2) a2_hi := by
        rw [htup_eq.2.2]; exact hrel2
      have h_bk_eq :
          (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff)
            (StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)) =
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by
        rw [hinfo_eq, show info.sig = oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out from hsig]
        dsimp only [BackClosureTuple]; rw [oneMutBorrowTwoByValSig_outlivesDagOrder]
        dsimp only [List.map, rightProdType, BackRegionClosure]
        rw [show (inferSigSlots (oneMutBorrowTwoByValSig τ_st τ_a1 τ_a2 τ_out)).sig.nestedInnerRegions = [] from
          oneMutBorrowTwoByValSig_nestedInnerRegions hnb_st hnb1 hnb2 hnb_out]
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
        rw [oneMutBorrowTwoByValSig_mainInSlotTys hnb_st hnb1 hnb2 hnb_out,
          oneMutBorrowTwoByValSig_mainOutSlotTys hnb_st hnb1 hnb2 hnb_out, hadt]
        have heq_er := sio_evalHiCarrier_eq_of_eraseSlotTy_eq hvalid.ctx.tyCarriers hvalid.ctx.constVals
          hvalid.ctx.dicts adtMap (sio_symTy_eraseSlotTy_idem τ_st)
        simp [rightProdType, heq_er.trans (hcar_st _ _ _)]
      have h_out_sig_eq : OutCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts =
          hvalid.ctx.carrier info.sig.output := by
        rw [hsigOut]; exact h_out_eq.symm
      let mkResVal :
          (OutCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
           StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) →
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) :=
        fun p =>
          cast (by simp [hmut_true])
            (cast h_out_sig_eq p.1, cast h_bk_eq (fun () => Pure.pure p.2))
      let fPoly := oneMutBorrowTwoByValPolyITreeModel info hinf τ_st τ_a1 τ_a2 τ_out hsig hinfo_eq
        hnb_st hnb1 hnb2 hnb_out StCar Arg1Car Arg2Car OutCar hcar_st hcar_a1 hcar_a2 hcar_out fStep
      have h_wp_step :
          wpWith (MSpecs γt) ⊤ TermPost
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (fPoly hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts a_param))
            binds.Ψ =
          wpWith (MSpecs γt) ⊤ TermPost
            (fStep hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              tup_l1.1 tup_l1.2.1 tup_l1.2.2)
            (fun p => iprop(|={⊤}=> binds.Ψ (mkResVal p))) := by
        unfold fPoly oneMutBorrowTwoByValPolyITreeModel; dsimp only; rw [cast_cast]
        have h_ty2 :
            (OutCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
             (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff)
               (StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts))) =
            (if info.sig.hasNonStaticMutSignature then
              hvalid.ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
            else hvalid.ctx.carrier info.sig.output) := by
          rw [h_out_sig_eq, h_bk_eq]; simp [hmut_true]
        rw [assoc_wpWith_cast_eq2 _ h_ty2, wpWith_bind_eq]; congr 1; funext p; rw [wpWith_pure]
        rw [assoc_cast_prod_pair_eq h_out_sig_eq h_bk_eq (by simp [hmut_true]) h_ty2 p.1 (fun () => Pure.pure p.2)]
      irevert Hwp; dsimp only; rw [h_wp_step]; iintro Hwp
      ihave Hfn := Hcore $$ %b.place %tup_l1.1 %tup_l1.2.1 %tup_l1.2.2 %st_hi %v_b %a1_hi %a2_hi
        %hrel_st_l1 %hrel_a1_l1 %hrel_a2_l1 %(fun p => iprop(|={⊤}=> binds.Ψ (mkResVal p)))
      iapply Hfn $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %arg_ptrs
        %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable H_st.semInterp.resolvedTy.pointee)),
           (mv1, H_a1.semInterp.resolvedTy.ty),
           (mv2, H_a2.semInterp.resolvedTy.ty)])
        %callee_ret_ty [] [Hown_b Hown1 Hown2 Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold oneMutBorrowTwoByValLFnSpec
          iexists mv1, mv2
          isplitr; · ipureintro; exact ⟨rfl, hal_b⟩
          iframe Hown_b Hinb_b Hown1 Hown2 Hpool_u Hwp
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold oneMutBorrowTwoByValLFnSpec at Hpost
        icases Hpost with ⟨%out_l1, %st'_l1, %out_hi, %st'_hi, %v_st', %⟨hrel_out, hrel_st'⟩,
          Hown_out, Hown_st', Hpool_u', Hψ_fupd⟩
        iapply threadWP_fupd
        imod Hψ_fupd with Hψ
        imodintro
        iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hown_out Hown_st' Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
            iexists (mkResVal (out_l1, st'_l1)), ({} : CallBindCursor T GF Eff pc),
              ({} : DagWirePreds T GF Eff pc hvalid.ctx)
            isplitl [Hψ]; · iexact Hψ
            isplitl [Hpool_u']; · iexact Hpool_u'
            dsimp only [mkResVal]; rw [ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
            isplitl [Hown_out]
            · have h_rel_ret :
                  hvalid.bridge.rel τ_out H_out hres_out
                    (cast (by rw [hsigOut]) (cast h_out_sig_eq out_l1)) out_hi := by
                rw [cast_cast]; exact hrel_out
              iapply (cnc_ownCallRet_borrowFree_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                γt info (cast h_out_sig_eq out_l1) rv τ_out hsigOut hnb_out hres_out out_hi h_rel_ret)
              iexact Hown_out
            isplitl [Hown_st']
            · unfold BackTupleSpec
              rw [backTupleSpecAux_single _ _ _ _ _ _ _ _ _ _ _ hdag_eq hno_ni]
              unfold MainBackClosureSpec; iintro %_TermPost' %a_in' %Ψ_back Hpool_b _Hwire Hwp_back
              have hmi : mainInSlotTysAt info (.free 0) = [] := by
                rw [hinfo_eq, hsig]; exact oneMutBorrowTwoByValSig_mainInSlotTys hnb_st hnb1 hnb2 hnb_out
              have hmo : mainOutSlotTysAt info (.free 0) = [τ_st.eraseSlotTy] := by
                rw [hinfo_eq, hsig]; exact oneMutBorrowTwoByValSig_mainOutSlotTys hnb_st hnb1 hnb2 hnb_out
              have h_er_car : StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts =
                  hvalid.ctx.carrier τ_st.eraseSlotTy :=
                h_st_eq.symm.trans (hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem τ_st)).symm
              let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) :=
                cast (by rw [hmo]; simp [rightProdType]) (cast h_er_car st'_l1)
              have h_f2_ty :
                  BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                    hvalid.ctx.dicts info hvalid.ctx.adtMap =
                  (rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier) →
                    _root_.ITree.ITree (termE ⊕ₑ Eff)
                      (rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))) := by
                dsimp only [BackClosureTuple]
                rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                simp only [hno_ni, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
              have hcl_eq := mem_cast_closure1_app (Eff := Eff)
                (A_in := rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                (A_out := rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                (B_out := StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
                (F_back := BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                  hvalid.ctx.dicts info hvalid.ctx.adtMap)
                h_bk_eq h_f2_ty
                (by rw [hmi]; rfl) (by rw [hmo]; simp [rightProdType]; exact h_er_car)
                st'_l1 a_in'
              have h_a_out_eq :
                  cast (by rw [hmo]; simp [rightProdType]; exact h_er_car) st'_l1 = a_out := by
                dsimp only [a_out]; rw [cast_cast]
              irevert Hwp_back; rw [hcl_eq, h_a_out_eq, wpWith_pure]; iintro Hψ_b
              imod Hψ_b with Hψ_b
              imodintro
              iexists a_out
              isplitl [Hpool_b]; · iexact Hpool_b
              isplitr [Hψ_b]
              · have h_unpack_out :
                    unpackRightProd hvalid.ctx (mainOutSlotTysAt info (.free 0)) a_out =
                    [⟨τ_st.eraseSlotTy, cast h_er_car st'_l1⟩] :=
                  mem_unpackRightProd_singleton_cast hvalid.ctx hmo (cast h_er_car st'_l1)
                have h_dir1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1 := by
                  obtain ⟨hd1, _, _⟩ := assoc_slotLists_nil_of_nb (.free 0) τ_a1 hnb1
                  obtain ⟨hd2, _, _⟩ := assoc_slotLists_nil_of_nb (.free 0) τ_a2 hnb2
                  rw [hsigIn]; simp only [List.flatMap_cons, List.flatMap_nil, hd1, hd2, List.append_nil]
                  rw [SymTy.directMutSlotTysAt.eq_def]; simp
                have h_proj0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0 := by
                  obtain ⟨_, hp1, _⟩ := assoc_slotLists_nil_of_nb (.free 0) τ_a1 hnb1
                  obtain ⟨_, hp2, _⟩ := assoc_slotLists_nil_of_nb (.free 0) τ_a2 hnb2
                  rw [hsigIn]; simp only [List.flatMap_cons, List.flatMap_nil, hp1, hp2, List.append_nil]
                  rw [SymTy.projMutSlotTysAt.eq_def]; simp
                have h_nest0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt (.free 0)) else []).length = 0 := by
                  rw [hno_ni]; rfl
                have h_proj_orig : info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt (.free 0)) = [] :=
                  mem_projMutOrigAdtTysAt_flatMap_nil h_proj0
                have h_nest_orig : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt (.free 0)) else []) = [] := by
                  rw [hno_ni]; rfl
                rw [hmut_eq, hproj_eq, hnest_eq, hnest_proj_eq, h_unpack_out]
                iapply (ownMainSlotTuple_direct_singleton_mpr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt (.free 0) _ _ _ _ _ h_dir1 h_proj0 h_nest0 h_proj_orig h_nest_orig b τ_st.eraseSlotTy
                  (cast h_er_car st'_l1))
                have h_er_cast_eq :
                    cast h_er_car st'_l1 =
                    cast (hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem τ_st)).symm
                      (cast h_st_eq.symm st'_l1) := by
                  rw [cast_cast]
                rw [h_er_cast_eq]
                iapply (ownMutBindPlace_restore_eraseCompat hvalid.env hvalid.ctx hvalid.bridge γt τ_st H_st
                  hres_st her_st b her_b hb_nb hal_b v_st' (cast h_st_eq.symm st'_l1) st'_hi hrel_st')
                iframe Haddr_b Hown_st' Hinb_b
              · iexact Hψ_b
            · iapply (assoc_shrReturnWands_free0_nil binds ({} : CallBindCursor T GF Eff pc) γt hact hshr_eq hcomp_eq)
          · iexact Hpool'

end ReusableMapCallEngines
end Aeneas.Stdlib
