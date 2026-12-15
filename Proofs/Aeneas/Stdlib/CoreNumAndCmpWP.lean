/-
  Wave-6A Shared AoC Standard Library Specifications (`Aeneas.Stdlib.CoreNumAndCmpWP`, `M85a`).

  Verify-once crate-parametric `ITree`, `wpWith`/`wp`, `HiTyRel`, trait-dictionary, and
  `ExternFunCharon` certificates covering the shared `core::num`, `core::cmp`, `core::tuple`,
  `core::option`, and `core::ops::range` helpers used across all 5 AoC crates
  (`Aoc2024Day11`, `Aoc2024Day09`, `Aoc2024Day18`, `Aoc2018Day09`, `Aoc2018Day03`):

  - **Section 0 (`CoreCmpCallHelpers`)**: Reusable `OwnCallArgs` / `OwnCallRet` / `ShrReturnWands` /
    `BackTupleSpec` combinators for 1- & 2-argument borrow-free by-value functions
    (`unaryByVal_aeneasPolyFnSpec_of_core`, `binaryByVal_aeneasPolyFnSpec_of_core`), 1- & 2-shared-borrow
    read-only methods (`oneShrBorrow_aeneasPolyFnSpec_of_core`, `twoShrBorrow_aeneasPolyFnSpec_of_core`),
    and 1-mutable-borrow state-transition methods.
  - **Section 1 (`CoreNumSection`)**: Mathlib-free base-10 logarithm `natLog10`, `u64::ilog10` and
    `u64::pow` `Aeneas.Std.Result` + `ITree` models & `wpWith`/`wp` laws, automatic `X86_64`
    `mkU64Ilog10ExternFunCharon` & `mkU64PowExternFunCharon` (`Aoc2024Day11`), and
    `Option<T>::unwrap` `mkOptionUnwrapExternFunCharon` (`Aoc2018Day09`).
  - **Section 2 (`OrderingAndTraitDicts`)**: `CorePartialEqMethods`, `CorePartialOrdMethods`,
    `CoreOrdMethods`, `TraitClauseDict` pack/unpack bridges, `LawfulTotalOrd`, canonical scalar
    comparison dictionaries (`Usize`, `U64`, `I32`, `I64`, `Bool`), `Reverse<T>` order-reversing
    combinators (`Aoc2024Day09`), 2- & 3-tuple lexicographic comparison combinators
    (`Aoc2024Day11`, `Aoc2018Day03`), and Layer-2 `orderingHiTyRel` & `reverseHiTyRel`.
  - **Section 3 (`ReverseAndTupleExternSpecs`)**: Crate-parametric `ExternFunCharon` builders for
    `<Reverse<T> as PartialEq/PartialOrd/Ord>`, `<(U, T) as PartialEq/PartialOrd/Ord>`,
    `<(V, U, T) as PartialEq/PartialOrd/Ord>`, and `Option<T>::is_some` (`Aoc2024Day18`).
  - **Section 4 (`IntoIteratorSection`)**: Blanket `<I as IntoIterator>::into_iter(I) -> I`
    (`into_iter_itree`, `mkIntoIterExternFunCharon`) used in 4 of 5 AoC crates.
  - **Section 5**: Silent kernel sanity canaries (`0` banned tokens).

  Companion module `Proofs.Aeneas.Stdlib.SliceAndIterOpsWP` (`M85a`, Part 2) imports this module
  and covers `<Range<A> as Iterator>::next` (`usize` & `i32`), `<[T]>::fill`, `<[T]>::sort_unstable`,
  `alloc::vec::from_elem_global`, `<Vec<T, A> as DerefMut>::deref_mut`, and `<[T; N] as Destruct>::DropGlue`.
-/
import Proofs.Aeneas.Std.AeneasStdBridge
import Proofs.Aeneas.HiRel.StructuralAdts
import Proofs.Aeneas.IrisWP.OwnStateSpecs
import Proofs.Aeneas.Stdlib.MemAndSliceOpsWP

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
open _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.IrisWP _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 0: `mkCrateAdtCarrierMap` `EnumCarrier` Adapters & Shared By-Value Call Helpers -/

section CrateEnumCarrierAdapters

abbrev StdEnumCarrier (vs : List Type) : Type := Σ i : Fin vs.length, vs[i]
abbrev CrateOptionCarrier (α : Type) : Type := StdEnumCarrier [Unit, α]

def crateOptionToOption {α : Type} : CrateOptionCarrier α → Option α
  | ⟨⟨0, _⟩, _⟩ => none
  | ⟨⟨1, _⟩, x⟩ => some x

def optionToCrateOption {α : Type} : Option α → CrateOptionCarrier α
  | none => ⟨⟨0, Nat.zero_lt_succ 1⟩, ()⟩
  | some x => ⟨⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩, x⟩

@[simp] theorem crateOptionToOption_optionToCrateOption {α : Type} (o : Option α) :
    crateOptionToOption (optionToCrateOption o) = o := by cases o <;> rfl

@[simp] theorem optionToCrateOption_crateOptionToOption {α : Type} (c : CrateOptionCarrier α) :
    optionToCrateOption (crateOptionToOption c) = c := by
  rcases c with ⟨⟨i, hi⟩, v⟩
  match i with
  | 0 => cases v; rfl
  | 1 => rfl
  | n + 2 => change n + 2 < 2 at hi; omega

abbrev CrateOrderingCarrier : Type := StdEnumCarrier [Unit, Unit, Unit]

def crateOrderingToOrdering : CrateOrderingCarrier → Ordering
  | ⟨⟨0, _⟩, _⟩ => .lt | ⟨⟨1, _⟩, _⟩ => .eq | ⟨⟨2, _⟩, _⟩ => .gt

def orderingToCrateOrdering : Ordering → CrateOrderingCarrier
  | .lt => ⟨⟨0, by decide⟩, ()⟩ | .eq => ⟨⟨1, by decide⟩, ()⟩ | .gt => ⟨⟨2, by decide⟩, ()⟩

@[simp] theorem crateOrderingToOrdering_orderingToCrateOrdering (o : Ordering) :
    crateOrderingToOrdering (orderingToCrateOrdering o) = o := by cases o <;> rfl

@[simp] theorem orderingToCrateOrdering_crateOrderingToOrdering (c : CrateOrderingCarrier) :
    orderingToCrateOrdering (crateOrderingToOrdering c) = c := by
  rcases c with ⟨⟨i, hi⟩, v⟩
  match i with
  | 0 => cases v; rfl
  | 1 => cases v; rfl
  | 2 => cases v; rfl
  | n + 3 => change n + 3 < 3 at hi; omega

abbrev CrateOptionOrderingCarrier : Type := CrateOptionCarrier CrateOrderingCarrier
def optionOrderingToCrate (o : Option Ordering) : CrateOptionOrderingCarrier :=
  optionToCrateOption (o.map orderingToCrateOrdering)
def crateToOptionOrdering (c : CrateOptionOrderingCarrier) : Option Ordering :=
  (crateOptionToOption c).map crateOrderingToOrdering

@[simp] theorem crateToOptionOrdering_optionOrderingToCrate (o : Option Ordering) :
    crateToOptionOrdering (optionOrderingToCrate o) = o := by
  cases o <;> simp [crateToOptionOrdering, optionOrderingToCrate]

@[simp] theorem optionOrderingToCrate_crateToOptionOrdering (c : CrateOptionOrderingCarrier) :
    optionOrderingToCrate (crateToOptionOrdering c) = c := by
  rcases c with ⟨⟨i, hi⟩, v⟩
  match i with
  | 0 => cases v; rfl
  | 1 =>
    dsimp only [crateToOptionOrdering, crateOptionToOption, Option.map, optionOrderingToCrate]
    rw [orderingToCrateOrdering_crateOrderingToOrdering]; rfl
  | n + 2 => change n + 2 < 2 at hi; omega

end CrateEnumCarrierAdapters

section CoreCmpByValHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem cnc_wpWith_cast_eq {MSpecs : MagicSpecs GF Eff} {M : CoPset}
    {TermPost : TerminationInfo → IProp GF} {α β : Type}
    (h1 : _root_.ITree.ITree (termE ⊕ₑ Eff) α = _root_.ITree.ITree (termE ⊕ₑ Eff) β)
    (h2 : α = β) (t : _root_.ITree.ITree (termE ⊕ₑ Eff) α) (Ψ : β → IProp GF) :
    wpWith MSpecs M TermPost (cast h1 t) Ψ = wpWith MSpecs M TermPost t (fun a => Ψ (cast h2 a)) := by
  subst h2; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem cnc_ownCallRet_borrowFree_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (info : InferredSigSlots)
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue)
    (τ_out : SymTy) (h_out : info.sig.output = τ_out) (hnb : τ_out.hasBorrows = false)
    {H_out : HiTyRel T GF Eff pc} (hres_out : env.resolve? τ_out = some H_out) (a_hi : H_out.HiTy)
    (hrel : bridge.rel τ_out H_out hres_out (cast (by rw [h_out]) a_ret) a_hi) :
    H_out.hiOwnVal γt a_hi rv ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec ({} : CallBindCursor T GF Eff pc) γt a_ret rv := by
  unfold OwnCallRet
  iintro Hown; iexists H_out.semInterp.resolvedTy.ty
  have hpop : popCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret
      ({} : CallBindCursor T GF Eff pc) = (true, {}) := by
    have h1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂),
        HEq v₁ v₂ →
        popCallValBindsVal ctx opaqueSpec γt false τ₁ v₁ ({} : CallBindCursor T GF Eff pc) =
        popCallValBindsVal ctx opaqueSpec γt false τ₂ v₂ ({} : CallBindCursor T GF Eff pc) := by
      rintro _ _ rfl _ _ he; cases he; rfl
    rw [h1 _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm]
    rw [popCallValBindsVal.eq_def]; simp [hnb]
  have h_core_eq :
      ∀ (τ₁ τ₂ : SymTy) (_ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂), HEq a₁ a₂ →
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ a₁ rv
            H_out.semInterp.resolvedTy.ty ({} : CallBindCursor T GF Eff pc) =
          ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ a₂ rv
            H_out.semInterp.resolvedTy.ty ({} : CallBindCursor T GF Eff pc) := by
    rintro _ _ rfl _ _ he; cases he; rfl
  rw [hpop, h_core_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
      ownCallValCore.eq_def]; simp [hnb]
  isplitr; · ipureintro; trivial
  unfold OwnBorrowFreeArg; split
  · rename_i hnone; rw [hres_out] at hnone; cases hnone
  · rename_i H' h'; have hH_eq : H' = H_out := by rw [hres_out] at h'; cases h'; rfl
    subst hH_eq; iexists a_hi; isplitr; · ipureintro; exact ⟨rfl, hrel⟩
    iexact Hown

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem cnc_ownCallRetAndBacks_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) (retCur : CallBindCursor T GF Eff pc)
    (wirePreds : DagWirePreds T GF Eff pc ctx) (γt : LLBCThreadId)
    (hnomut : info.sig.hasNonStaticMutSignature = false)
    (res : if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output) (rv : MrValue) :
    OwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt res rv =
      let a_ret : ctx.carrier info.sig.output := cast (by rw [hnomut]; rfl) res
      iprop(OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv ∗
        ShrReturnWands opaqueSpec binds retCur γt) := by
  unfold OwnCallRetAndBacks; split
  · rename_i hf; rw [hnomut] at hf; contradiction
  · rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem cnc_ownCallArgs_1_byVal {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) (γt : LLBCThreadId)
    (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (τ_in : SymTy) (hsigIn : info.sig.inputs = [τ_in]) (hnb : τ_in.hasBorrows = false)
    {H_in : HiTyRel T GF Eff pc} (hres_in : env.resolve? τ_in = some H_in) :
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF}
      ∃ (mv₀ : MrValue) (a_hi : H_in.HiTy),
        ⌜args = [(mv₀, H_in.semInterp.resolvedTy.ty)] ∧
          bridge.rel τ_in H_in hres_in (cast (by rw [hsigIn]; rfl) binds.a_args) a_hi⌝ ∗
        H_in.hiOwnVal γt a_hi mv₀ := by
  unfold OwnCallArgs; dsimp only
  let a₀ : ctx.carrier τ_in := cast (by rw [hsigIn]; rfl) binds.a_args
  rw [mem_popCallValListBindsVal_singleton_eq ctx opaqueSpec γt hsigIn binds.a_args binds.toCursor]
  rw [mem_unpackRightProd_singleton ctx hsigIn binds.a_args]
  rw [mem_ownCallValListCore_singleton_eq env ctx bridge opaqueSpec γt τ_in hsigIn a₀ args binds.toCursor]
  have hpop0 : popCallValBindsVal ctx opaqueSpec γt false τ_in a₀ binds.toCursor =
      (true, binds.toCursor) := by
    rw [popCallValBindsVal.eq_def]; simp [hnb]
  rw [hpop0]; dsimp only
  cases args with
  | nil =>
    rw [ownCallValListCore.eq_def]
    iintro ⟨_, %hf⟩; exact False.elim hf
  | cons hd tl =>
    cases tl with
    | cons _ _ =>
      rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
      rw [ownCallValListCore.eq_def]
      iintro ⟨_, _, %hf⟩; exact False.elim hf
    | nil =>
      rcases hd with ⟨mv₀, ty₀⟩
      rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
      rw [ownCallValListCore.eq_def, mem_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ _ _ hnb]
      iintro ⟨_, Hbf, _⟩
      icases (mem_ownBorrowFreeArg_elim env ctx bridge γt τ_in a₀ mv₀ ty₀ hres_in) $$ Hbf with
        ⟨%a_hi, %⟨hty, hrel⟩, Hown⟩
      subst hty
      iexists mv₀, a_hi
      isplitr; · ipureintro; exact ⟨rfl, hrel⟩
      iexact Hown

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem cnc_ownCallArgs_2_byVal {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) (γt : LLBCThreadId)
    (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (τ₀ τ₁ : SymTy) (hsigIn : info.sig.inputs = [τ₀, τ₁])
    (hnb₀ : τ₀.hasBorrows = false) (hnb₁ : τ₁.hasBorrows = false)
    {H₀ H₁ : HiTyRel T GF Eff pc}
    (hres₀ : env.resolve? τ₀ = some H₀) (hres₁ : env.resolve? τ₁ = some H₁) :
    let p : ctx.carrier τ₀ × ctx.carrier τ₁ := cast (by rw [hsigIn]; rfl) binds.a_args
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF}
      ∃ (mv₀ mv₁ : MrValue) (a_hi₀ : H₀.HiTy) (a_hi₁ : H₁.HiTy),
        ⌜args = [(mv₀, H₀.semInterp.resolvedTy.ty), (mv₁, H₁.semInterp.resolvedTy.ty)] ∧
          bridge.rel τ₀ H₀ hres₀ p.1 a_hi₀ ∧
          bridge.rel τ₁ H₁ hres₁ p.2 a_hi₁⌝ ∗
        H₀.hiOwnVal γt a_hi₀ mv₀ ∗
        H₁.hiOwnVal γt a_hi₁ mv₁ := by
  intro p
  unfold OwnCallArgs; dsimp only
  rw [mem_popCallValListBindsVal_pair_eq ctx opaqueSpec γt hsigIn binds.a_args binds.toCursor]
  rw [mem_unpackRightProd_pair ctx hsigIn binds.a_args]
  rw [mem_ownCallValListCore_pair_eq env ctx bridge opaqueSpec γt τ₀ τ₁ hsigIn p.1 p.2 args binds.toCursor]
  have hpop0 : popCallValBindsVal ctx opaqueSpec γt false τ₀ p.1 binds.toCursor =
      (true, binds.toCursor) := by
    rw [popCallValBindsVal.eq_def]; simp [hnb₀]
  have hpop1 : popCallValBindsVal ctx opaqueSpec γt false τ₁ p.2 binds.toCursor =
      (true, binds.toCursor) := by
    rw [popCallValBindsVal.eq_def]; simp [hnb₁]
  dsimp only
  rw [hpop0]; dsimp only; rw [hpop1]; dsimp only
  rcases args with _ | ⟨⟨mv₀, ty₀⟩, _ | ⟨⟨mv₁, ty₁⟩, _ | _⟩⟩
  · rw [ownCallValListCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
  · rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq, hpop0]
    rw [ownCallValListCore.eq_def]; iintro ⟨_, _, %hf⟩; exact False.elim hf
  · rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq, hpop0]
    rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq, hpop1]
    rw [ownCallValListCore.eq_def]
    rw [mem_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ _ _ hnb₀]
    rw [mem_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ _ _ hnb₁]
    iintro ⟨_, Hbf₀, Hbf₁, _⟩
    icases (mem_ownBorrowFreeArg_elim env ctx bridge γt τ₀ p.1 mv₀ ty₀ hres₀) $$ Hbf₀ with
      ⟨%a_hi₀, %⟨hty₀, hrel₀⟩, Hown₀⟩
    icases (mem_ownBorrowFreeArg_elim env ctx bridge γt τ₁ p.2 mv₁ ty₁ hres₁) $$ Hbf₁ with
      ⟨%a_hi₁, %⟨hty₁, hrel₁⟩, Hown₁⟩
    subst hty₀ hty₁
    iexists mv₀, mv₁, a_hi₀, a_hi₁
    isplitr; · ipureintro; exact ⟨rfl, hrel₀, hrel₁⟩
    iframe Hown₀ Hown₁
  · rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq, hpop0]
    rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq, hpop1]
    rw [ownCallValListCore.eq_def]; iintro ⟨_, _, _, %hf⟩; exact False.elim hf

/-- Layer-2 `LFnSpec` for a unary by-value borrow-free function `fn(x: In) -> Out` whose Layer-1
    `ITree` computation is `t_out : ITree (termE ⊕ₑ Eff) OutL1` related to `H_out` by `relOut`.
    Carries `wpWith (MSpecs γt) ⊤ TermPost t_out Ψ` so both returning (`pure y`) and panicking
    (`Aeneas.ITree.panic` / `TermE.term .Abort` → `|={⊤}=> TermPost .Abort`) branches are
    handled uniformly! -/
def unaryByValLFnSpec {OutL1 : Type}
    (H_in H_out : HiTyRel T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (a_hi : H_in.HiTy)
    (t_out : _root_.ITree.ITree (termE ⊕ₑ Eff) OutL1)
    (relOut : OutL1 → H_out.HiTy → Prop)
    (Ψ : OutL1 → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ∃ mv₀ : MrValue,
      ⌜args = [(mv₀, H_in.semInterp.resolvedTy.ty)]⌝ ∗
      H_in.hiOwnVal γt a_hi mv₀ ∗
      NaPool γt (↑unsyncN) ∗
      wpWith (MSpecs γt) ⊤ TermPost t_out Ψ)
  Post γt rv := iprop(
    ∃ (y_l1 : OutL1) (y_hi : H_out.HiTy),
      ⌜relOut y_l1 y_hi⌝ ∗
      H_out.hiOwnVal γt y_hi rv ∗
      NaPool γt (↑unsyncN) ∗
      Ψ y_l1)

/-- Layer-2 `LFnSpec` for a binary by-value borrow-free function `fn(x0: In0, x1: In1) -> Out`. -/
def binaryByValLFnSpec {OutL1 : Type}
    (H₀ H₁ H_out : HiTyRel T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (a_hi₀ : H₀.HiTy) (a_hi₁ : H₁.HiTy)
    (t_out : _root_.ITree.ITree (termE ⊕ₑ Eff) OutL1)
    (relOut : OutL1 → H_out.HiTy → Prop)
    (Ψ : OutL1 → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ∃ mv₀ mv₁ : MrValue,
      ⌜args = [(mv₀, H₀.semInterp.resolvedTy.ty), (mv₁, H₁.semInterp.resolvedTy.ty)]⌝ ∗
      H₀.hiOwnVal γt a_hi₀ mv₀ ∗
      H₁.hiOwnVal γt a_hi₁ mv₁ ∗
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
/-- Polymorphic Layer-1 `ITree` model for a unary by-value borrow-free function. -/
noncomputable def unaryByValPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (τ_in τ_out : SymTy)
    (hsigIn : info.sig.inputs = [τ_in]) (hsigOut : info.sig.output = τ_out)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (InCarrier : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (OutCarrier : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar_in : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts τ_in adtMap 64 =
        InCarrier tyCarriers constVals layouts dicts)
    (hcar_out : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts τ_out adtMap 64 =
        OutCarrier tyCarriers constVals layouts dicts)
    (fBody : ∀ tyCarriers constVals layouts dicts,
      InCarrier tyCarriers constVals layouts dicts →
        _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCarrier tyCarriers constVals layouts dicts)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    let x_in : InCarrier tyCarriers constVals layouts dicts :=
      cast (hcar_in tyCarriers constVals layouts dicts)
        (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) param)
    cast (by
      simp only [ReturnAndBackTuple, hinf, hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut,
        hcar_out tyCarriers constVals layouts dicts])
      (fBody tyCarriers constVals layouts dicts x_in)

/-- Lift `unaryByValLFnSpec` into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem unaryByVal_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (τ_in τ_out : SymTy)
    (hsigIn : info.sig.inputs = [τ_in]) (hsigOut : info.sig.output = τ_out)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (hnb_in : τ_in.hasBorrows = false) (hnb_out : τ_out.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (InCarrier : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (OutCarrier : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar_in : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts τ_in adtMap 64 =
        InCarrier tyCarriers constVals layouts dicts)
    (hcar_out : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts τ_out adtMap 64 =
        OutCarrier tyCarriers constVals layouts dicts)
    (fBody : ∀ tyCarriers constVals layouts dicts,
      InCarrier tyCarriers constVals layouts dicts →
        _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCarrier tyCarriers constVals layouts dicts))
    {H_in H_out : HiTyRel T GF Eff pc}
    (hres_in : hvalid.env.resolve? τ_in = some H_in)
    (hres_out : hvalid.env.resolve? τ_out = some H_out)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    let InT := InCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
    let OutT := OutCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
    let hInEq : hvalid.ctx.carrier τ_in = InT := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_in _ _ _ _
    let hOutEq : hvalid.ctx.carrier τ_out = OutT := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_out _ _ _ _
    (∀ (x_l1 : InT) (a_hi : H_in.HiTy)
      (_ : hvalid.bridge.rel τ_in H_in hres_in (cast hInEq.symm x_l1) a_hi)
      (Ψ : OutT → IProp GF),
      lfn_wp pc TermPost func
        (unaryByValLFnSpec H_in H_out MSpecs TermPost a_hi
          (fBody hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts x_l1)
          (fun y_l1 y_hi => hvalid.bridge.rel τ_out H_out hres_out (cast hOutEq.symm y_l1) y_hi) Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (unaryByValPolyITreeModel info hinf τ_in τ_out hsigIn hsigOut hnoMut
            InCarrier OutCarrier hcar_in hcar_out fBody)
          binds hadt opaqueSpec) := by
  intro InT OutT hInEq hOutEq
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (cnc_ownCallArgs_1_byVal hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      τ_in hsigIn hnb_in hres_in) $$ HownArgs with ⟨%mv₀, %a_hi, %⟨hargs_eq, hrel_in⟩, Hown_in⟩
  subst hargs_eq
  let x_in : InT := cast hInEq (cast (by rw [hsigIn]; rfl) binds.a_args)
  have hrel_x : hvalid.bridge.rel τ_in H_in hres_in (cast hInEq.symm x_in) a_hi := by
    dsimp only [x_in]; rw [cast_cast, cast_eq]; exact hrel_in
  have hT0 : OutT =
      ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
    dsimp only [OutT]; simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, hcar_out]
  have hT_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
    unfold ReturnAndBackTuple; rw [hinf]; dsimp only
    have hc := congrFun (mem_carrier_adtMap_eq hvalid hadt) info.sig.output
    unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]
  have hx_eq :
      cast (hcar_in hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
        (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType])
          (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)) = x_in := by
    dsimp only [x_in]; apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans
      ((cast_heq _ _).symm.trans (cast_heq hInEq _).symm)))
  let Ψ_out : OutT → IProp GF := fun y => binds.Ψ (cast (hT0.trans hT_out) y)
  have hwp_eq :
      wpWith (MSpecs γt) ⊤ TermPost
        ((fun a_args =>
          cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (unaryByValPolyITreeModel info hinf τ_in τ_out hsigIn hsigOut hnoMut
              InCarrier OutCarrier hcar_in hcar_out fBody
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args) binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost
        (fBody hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts x_in) Ψ_out := by
    dsimp only [unaryByValPolyITreeModel]
    rw [hx_eq]
    rw [cnc_wpWith_cast_eq _ hT_out, cnc_wpWith_cast_eq _ hT0]
    congr 1; funext y; dsimp only [Ψ_out]; rw [cast_cast]
  irevert Hwp; rw [hwp_eq]; iintro Hwp
  ihave Hc := Hcore $$ %x_in %a_hi %hrel_x %Ψ_out
  irevert Hc; try unfold lfn_wp live_fn_wp
  iintro Hc
  iapply Hc $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([(mv₀, H_in.semInterp.resolvedTy.ty)]) %callee_ret_ty
    [] [Hown_in Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold unaryByValLFnSpec; iexists mv₀
      isplitr; · ipureintro; rfl
      iframe Hown_in Hpool_u Hwp
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold unaryByValLFnSpec at Hpost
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

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
/-- Polymorphic Layer-1 `ITree` model for a binary by-value borrow-free function. -/
noncomputable def binaryByValPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (τ₀ τ₁ τ_out : SymTy)
    (hsigIn : info.sig.inputs = [τ₀, τ₁]) (hsigOut : info.sig.output = τ_out)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (InCarrier0 : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (InCarrier1 : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (OutCarrier : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar₀ : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts τ₀ adtMap 64 =
        InCarrier0 tyCarriers constVals layouts dicts)
    (hcar₁ : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts τ₁ adtMap 64 =
        InCarrier1 tyCarriers constVals layouts dicts)
    (hcar_out : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts τ_out adtMap 64 =
        OutCarrier tyCarriers constVals layouts dicts)
    (fBody : ∀ tyCarriers constVals layouts dicts,
      InCarrier0 tyCarriers constVals layouts dicts →
      InCarrier1 tyCarriers constVals layouts dicts →
        _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCarrier tyCarriers constVals layouts dicts)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    let p_raw : evalHiCarrier krate fd tyCarriers constVals dicts τ₀ adtMap 64 ×
        evalHiCarrier krate fd tyCarriers constVals dicts τ₁ adtMap 64 :=
      cast (by simp only [ParamTuple, hinf, hsigIn, List.map, rightProdType]) param
    let x₀ : InCarrier0 tyCarriers constVals layouts dicts :=
      cast (hcar₀ tyCarriers constVals layouts dicts) p_raw.1
    let x₁ : InCarrier1 tyCarriers constVals layouts dicts :=
      cast (hcar₁ tyCarriers constVals layouts dicts) p_raw.2
    cast (by
      simp only [ReturnAndBackTuple, hinf, hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut,
        hcar_out tyCarriers constVals layouts dicts])
      (fBody tyCarriers constVals layouts dicts x₀ x₁)

/-- Lift `binaryByValLFnSpec` into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem binaryByVal_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (τ₀ τ₁ τ_out : SymTy)
    (hsigIn : info.sig.inputs = [τ₀, τ₁]) (hsigOut : info.sig.output = τ_out)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (hnb₀ : τ₀.hasBorrows = false) (hnb₁ : τ₁.hasBorrows = false) (hnb_out : τ_out.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (InCarrier0 : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (InCarrier1 : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (OutCarrier : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar₀ : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts τ₀ adtMap 64 =
        InCarrier0 tyCarriers constVals layouts dicts)
    (hcar₁ : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts τ₁ adtMap 64 =
        InCarrier1 tyCarriers constVals layouts dicts)
    (hcar_out : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts τ_out adtMap 64 =
        OutCarrier tyCarriers constVals layouts dicts)
    (fBody : ∀ tyCarriers constVals layouts dicts,
      InCarrier0 tyCarriers constVals layouts dicts →
      InCarrier1 tyCarriers constVals layouts dicts →
        _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCarrier tyCarriers constVals layouts dicts))
    {H₀ H₁ H_out : HiTyRel T GF Eff pc}
    (hres₀ : hvalid.env.resolve? τ₀ = some H₀)
    (hres₁ : hvalid.env.resolve? τ₁ = some H₁)
    (hres_out : hvalid.env.resolve? τ_out = some H_out)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    let InT0 := InCarrier0 hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
    let InT1 := InCarrier1 hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
    let OutT := OutCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
    let hInEq0 : hvalid.ctx.carrier τ₀ = InT0 := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar₀ _ _ _ _
    let hInEq1 : hvalid.ctx.carrier τ₁ = InT1 := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar₁ _ _ _ _
    let hOutEq : hvalid.ctx.carrier τ_out = OutT := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_out _ _ _ _
    (∀ (x₀ : InT0) (x₁ : InT1) (a_hi₀ : H₀.HiTy) (a_hi₁ : H₁.HiTy)
      (_ : hvalid.bridge.rel τ₀ H₀ hres₀ (cast hInEq0.symm x₀) a_hi₀)
      (_ : hvalid.bridge.rel τ₁ H₁ hres₁ (cast hInEq1.symm x₁) a_hi₁)
      (Ψ : OutT → IProp GF),
      lfn_wp pc TermPost func
        (binaryByValLFnSpec H₀ H₁ H_out MSpecs TermPost a_hi₀ a_hi₁
          (fBody hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts x₀ x₁)
          (fun y_l1 y_hi => hvalid.bridge.rel τ_out H_out hres_out (cast hOutEq.symm y_l1) y_hi) Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (binaryByValPolyITreeModel info hinf τ₀ τ₁ τ_out hsigIn hsigOut hnoMut
            InCarrier0 InCarrier1 OutCarrier hcar₀ hcar₁ hcar_out fBody)
          binds hadt opaqueSpec) := by
  intro InT0 InT1 OutT hInEq0 hInEq1 hOutEq
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  let p_args : hvalid.ctx.carrier τ₀ × hvalid.ctx.carrier τ₁ := cast (by rw [hsigIn]; rfl) binds.a_args
  icases (cnc_ownCallArgs_2_byVal hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      τ₀ τ₁ hsigIn hnb₀ hnb₁ hres₀ hres₁) $$ HownArgs with
    ⟨%mv₀, %mv₁, %a_hi₀, %a_hi₁, %⟨hargs_eq, hrel₀, hrel₁⟩, Hown₀, Hown₁⟩
  subst hargs_eq
  let x₀ : InT0 := cast hInEq0 p_args.1
  let x₁ : InT1 := cast hInEq1 p_args.2
  have hrel_x₀ : hvalid.bridge.rel τ₀ H₀ hres₀ (cast hInEq0.symm x₀) a_hi₀ := by
    dsimp only [x₀]; rw [cast_cast, cast_eq]; exact hrel₀
  have hrel_x₁ : hvalid.bridge.rel τ₁ H₁ hres₁ (cast hInEq1.symm x₁) a_hi₁ := by
    dsimp only [x₁]; rw [cast_cast, cast_eq]; exact hrel₁
  have hT0 : OutT =
      ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
    dsimp only [OutT]; simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, hcar_out]
  have hT_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
    unfold ReturnAndBackTuple; rw [hinf]; dsimp only
    have hc := congrFun (mem_carrier_adtMap_eq hvalid hadt) info.sig.output
    unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]
  have hp_pair_eq :
      let p_raw : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts τ₀ adtMap 64 ×
          evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts τ₁ adtMap 64 :=
        cast (by simp only [ParamTuple, hinf, hsigIn, List.map, rightProdType])
          (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      cast (hcar₀ hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts) p_raw.1 = x₀ ∧
      cast (hcar₁ hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts) p_raw.2 = x₁ := by
    dsimp only [x₀, x₁, p_args]
    have hA : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts τ₀ adtMap 64 =
        hvalid.ctx.carrier τ₀ := by unfold PolyTyCtx.carrier; rw [hadt]
    have hB : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts τ₁ adtMap 64 =
        hvalid.ctx.carrier τ₁ := by unfold PolyTyCtx.carrier; rw [hadt]
    have hP1 : rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
        (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts τ₀ adtMap 64 ×
         evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts τ₁ adtMap 64) := by
      rw [hsigIn]; dsimp only [List.map, rightProdType]; rw [hA, hB]
    have hP2 : rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
        (hvalid.ctx.carrier τ₀ × hvalid.ctx.carrier τ₁) := by
      rw [hsigIn]; rfl
    have hpair := mem_cast_prod_compat hP1 hP2 hA hB binds.a_args
    have hrw_raw :
        (cast (by simp only [ParamTuple, hinf, hsigIn, List.map, rightProdType])
          (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
          evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts τ₀ adtMap 64 ×
          evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts τ₁ adtMap 64) =
        cast hP1 binds.a_args := by
      rw [cast_cast]
    rw [hrw_raw]
    constructor
    · apply eq_of_heq
      exact (cast_heq _ _).trans ((cast_heq hA _).symm.trans ((heq_of_eq hpair.1).trans (cast_heq hInEq0 _).symm))
    · apply eq_of_heq
      exact (cast_heq _ _).trans ((cast_heq hB _).symm.trans ((heq_of_eq hpair.2).trans (cast_heq hInEq1 _).symm))
  let Ψ_out : OutT → IProp GF := fun y => binds.Ψ (cast (hT0.trans hT_out) y)
  have hwp_eq :
      wpWith (MSpecs γt) ⊤ TermPost
        ((fun a_args =>
          cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (binaryByValPolyITreeModel info hinf τ₀ τ₁ τ_out hsigIn hsigOut hnoMut
              InCarrier0 InCarrier1 OutCarrier hcar₀ hcar₁ hcar_out fBody
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args) binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost
        (fBody hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts x₀ x₁) Ψ_out := by
    dsimp only [binaryByValPolyITreeModel]
    rw [hp_pair_eq.1, hp_pair_eq.2]
    rw [cnc_wpWith_cast_eq _ hT_out, cnc_wpWith_cast_eq _ hT0]
    congr 1; funext y; dsimp only [Ψ_out]; rw [cast_cast]
  irevert Hwp; rw [hwp_eq]; iintro Hwp
  ihave Hc := Hcore $$ %x₀ %x₁ %a_hi₀ %a_hi₁ %hrel_x₀ %hrel_x₁ %Ψ_out
  irevert Hc; try unfold lfn_wp live_fn_wp
  iintro Hc
  iapply Hc $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs
    %([(mv₀, H₀.semInterp.resolvedTy.ty), (mv₁, H₁.semInterp.resolvedTy.ty)])
    %callee_ret_ty [] [Hown₀ Hown₁ Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold binaryByValLFnSpec; iexists mv₀, mv₁
      isplitr; · ipureintro; rfl
      iframe Hown₀ Hown₁ Hpool_u Hwp
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold binaryByValLFnSpec at Hpost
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

end CoreCmpByValHelpers

/-! ## Section 1: `core::num::{u64}::{ilog10, pow}` & `Option<T>::unwrap` (`CoreNumSection`) -/

section CoreNumSection

/-! ### 1.1 Mathlib-Free Base-10 Floor Logarithm `natLog10` -/

/-- Structural base-10 floor logarithm (`natLog10 0 = 0`, `natLog10 m = ⌊log₁₀ m⌋` for `m > 0`). -/
def natLog10 (m : Nat) : Nat :=
  if m < 10 then 0 else 1 + natLog10 (m / 10)
termination_by m
decreasing_by omega

@[simp] theorem natLog10_zero : natLog10 0 = 0 := by
  rw [natLog10]; decide

theorem natLog10_of_lt_ten {m : Nat} (h : m < 10) : natLog10 m = 0 := by
  rw [natLog10]; simp [h]

theorem natLog10_of_ge_ten {m : Nat} (h : 10 ≤ m) : natLog10 m = 1 + natLog10 (m / 10) := by
  rw [natLog10]; have hnot : ¬ m < 10 := by omega
  simp [hnot]

theorem pow10_pos (k : Nat) : 0 < 10 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem pow10_natLog10_le : ∀ {m : Nat}, 0 < m → 10 ^ natLog10 m ≤ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hlt : m < 10
    · rw [natLog10_of_lt_ten hlt]; simp; omega
    · have hge : 10 ≤ m := by omega
      rw [natLog10_of_ge_ten hge, Nat.add_comm 1 _, Nat.pow_succ]
      have hdiv_pos : 0 < m / 10 := by omega
      have hdiv_lt : m / 10 < m := Nat.div_lt_self hm (by decide)
      have hsub := ih (m / 10) hdiv_lt hdiv_pos
      have hmul := Nat.mul_le_mul_right 10 hsub
      exact Nat.le_trans hmul (Nat.div_mul_le_self m 10)

theorem lt_pow10_natLog10_succ : ∀ (m : Nat), m < 10 ^ (natLog10 m + 1) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hlt : m < 10
    · rw [natLog10_of_lt_ten hlt]; simpa using hlt
    · have hge : 10 ≤ m := by omega
      have hm_pos : 0 < m := by omega
      rw [natLog10_of_ge_ten hge, show (1 + natLog10 (m / 10)) + 1 = (natLog10 (m / 10) + 1) + 1 by omega,
          Nat.pow_succ]
      have hdiv_lt : m / 10 < m := Nat.div_lt_self hm_pos (by decide)
      have hsub := ih (m / 10) hdiv_lt
      omega

theorem natLog10_unique {m k : Nat} (hm : 0 < m)
    (hlo : 10 ^ k ≤ m) (hhi : m < 10 ^ (k + 1)) : natLog10 m = k := by
  have h1 := pow10_natLog10_le hm
  have h2 := lt_pow10_natLog10_succ m
  by_cases hlt : natLog10 m < k
  · have hle_exp : natLog10 m + 1 ≤ k := hlt
    have hpow_le : 10 ^ (natLog10 m + 1) ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hle_exp
    omega
  · by_cases hgt : k < natLog10 m
    · have hle_exp : k + 1 ≤ natLog10 m := hgt
      have hpow_le : 10 ^ (k + 1) ≤ 10 ^ natLog10 m := Nat.pow_le_pow_right (by decide) hle_exp
      omega
    · omega

theorem natLog10_lt_of_lt_pow10 {m k : Nat} (hm : 0 < m) (hhi : m < 10 ^ k) :
    natLog10 m < k := by
  have h1 := pow10_natLog10_le hm
  by_cases hge : k ≤ natLog10 m
  · have hpow : 10 ^ k ≤ 10 ^ natLog10 m := Nat.pow_le_pow_right (by decide) hge
    omega
  · omega

@[simp] theorem natLog10_pow10 (k : Nat) : natLog10 (10 ^ k) = k := by
  refine natLog10_unique (pow10_pos k) (Nat.le_refl _) ?_
  rw [Nat.pow_succ]
  have hp := pow10_pos k
  omega

theorem natLog10_mono {a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    natLog10 a ≤ natLog10 b := by
  have h2 := lt_pow10_natLog10_succ b
  have hlt : natLog10 a < natLog10 b + 1 :=
    natLog10_lt_of_lt_pow10 ha (Nat.lt_of_le_of_lt hab h2)
  omega

theorem natLog10_lt_20_of_lt_2pow64 {m : Nat} (hm : m < 2 ^ 64) : natLog10 m < 20 := by
  by_cases h0 : m = 0
  · subst h0; simp
  · refine natLog10_lt_of_lt_pow10 (Nat.pos_of_ne_zero h0) (Nat.lt_trans hm ?_)
    decide

theorem natLog10_u64_le_19 (n : U64) : natLog10 n.toNat ≤ 19 := by
  have hlt : n.toNat < 2 ^ 64 := by
    simpa [UScalar.toNat, UIntTy.numBits] using n.bv.isLt
  have h20 := natLog10_lt_20_of_lt_2pow64 hlt
  omega

theorem natLog10_u64_lt_2pow32 (n : U64) :
    natLog10 n.toNat < 2 ^ UIntTy.numBits 64 MiniRust.LLBC.UIntTy.U32 := by
  have h19 := natLog10_u64_le_19 n
  change natLog10 n.toNat < 2 ^ 32
  omega

/-! ### 1.2 `u64::ilog10` & `u64::pow` `Result` / `ITree` Models & `wpWith`/`wp` Specs -/

/-- Pure `Aeneas.Std.Result` model for `core::num::{u64}::ilog10(n)` matching `AocStd.Num`:
    panics when `n.toNat = 0`, otherwise returns `natLog10 n.toNat` as `U32`. -/
def u64_ilog10_result (n : U64) : Result U32 :=
  if n.toNat = 0 then
    .fail .panic
  else
    .ok (UScalar.ofNatCore (ptrBits := 64) (ty := .U32) (natLog10 n.toNat) (natLog10_u64_lt_2pow32 n))

/-- Coinductive `ITree` model for `core::num::{u64}::ilog10(n)` via `liftAeneasResult`. -/
def u64_ilog10_itree {Eff : _root_.ITree.Effect.{0}} (n : U64) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) U32 :=
  liftAeneasResult (u64_ilog10_result n)

theorem u64_ilog10_result_zero {n : U64} (h0 : n.toNat = 0) :
    u64_ilog10_result n = .fail .panic := by
  simp [u64_ilog10_result, h0]

theorem u64_ilog10_result_ne_zero {n : U64} (hne : n.toNat ≠ 0) :
    u64_ilog10_result n =
      .ok (UScalar.ofNatCore (ptrBits := 64) (ty := .U32) (natLog10 n.toNat) (natLog10_u64_lt_2pow32 n)) := by
  simp [u64_ilog10_result, hne]

theorem u64_ilog10_itree_zero {Eff : _root_.ITree.Effect.{0}} {n : U64} (h0 : n.toNat = 0) :
    u64_ilog10_itree (Eff := Eff) n = Aeneas.ITree.panic := by
  unfold u64_ilog10_itree; rw [u64_ilog10_result_zero h0]; rfl

theorem u64_ilog10_itree_ne_zero {Eff : _root_.ITree.Effect.{0}} {n : U64} (hne : n.toNat ≠ 0) :
    u64_ilog10_itree (Eff := Eff) n =
      Pure.pure (UScalar.ofNatCore (ptrBits := 64) (ty := .U32) (natLog10 n.toNat) (natLog10_u64_lt_2pow32 n)) := by
  unfold u64_ilog10_itree; rw [u64_ilog10_result_ne_zero hne]; rfl

/-- Wrapping `2^64` exponentiation result `(base.toNat ^ exp.toNat) mod 2^64` emitted by
    `libcore`'s `u64::pow` when compiled with `-Coverflow-checks=off` (`[P1-B148-1]`). -/
def u64_pow_wrapping (base : U64) (exp : U32) : U64 :=
  UScalar.ofNatCore (ptrBits := 64) (ty := .U64) ((base.toNat ^ exp.toNat) % (2 ^ 64))
    (by simpa [UIntTy.numBits] using Nat.mod_lt _ (by decide))

/-- Pure `Aeneas.Std.Result` model for `core::num::{u64}::pow(base, exp)` matching `AocStd.Num`:
    returns `base.toNat ^ exp.toNat` as `U64` when `< 2 ^ 64`, and `.fail .integerOverflow` otherwise. -/
def u64_pow_result (base : U64) (exp : U32) : Result U64 :=
  if h : base.toNat ^ exp.toNat < 2 ^ 64 then
    .ok (UScalar.ofNatCore (ptrBits := 64) (ty := .U64) (base.toNat ^ exp.toNat)
      (by simpa [UIntTy.numBits] using h))
  else
    .fail .integerOverflow

/-- Coinductive `ITree` model for `core::num::{u64}::pow(base, exp)` parameterized by
    `(overflowChecks : Bool := false)` (`[P1-B148-1]`):
    - In bounds (`base^exp < 2^64`), returns `Pure.pure (base^exp)` for BOTH modes.
    - On overflow (`2^64 ≤ base^exp`), wraps `mod 2^64` when `overflowChecks = false`
      (matching AoC `.llbc` crates compiled with `-Coverflow-checks=off`) and panics when
      `overflowChecks = true`. -/
def u64_pow_itree {Eff : _root_.ITree.Effect.{0}} (base : U64) (exp : U32)
    (overflowChecks : Bool := false) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) U64 :=
  if h : base.toNat ^ exp.toNat < 2 ^ 64 then
    Pure.pure (UScalar.ofNatCore (ptrBits := 64) (ty := .U64) (base.toNat ^ exp.toNat)
      (by simpa [UIntTy.numBits] using h))
  else if overflowChecks then
    Aeneas.ITree.panic
  else
    Pure.pure (u64_pow_wrapping base exp)

theorem u64_pow_result_inBounds {base : U64} {exp : U32} (h : base.toNat ^ exp.toNat < 2 ^ 64) :
    u64_pow_result base exp =
      .ok (UScalar.ofNatCore (ptrBits := 64) (ty := .U64) (base.toNat ^ exp.toNat)
        (by simpa [UIntTy.numBits] using h)) := by
  simp [u64_pow_result, h]

theorem u64_pow_result_overflow {base : U64} {exp : U32} (h : 2 ^ 64 ≤ base.toNat ^ exp.toNat) :
    u64_pow_result base exp = .fail .integerOverflow := by
  have hnot : ¬ base.toNat ^ exp.toNat < 2 ^ 64 := Nat.not_lt.mpr h
  simp [u64_pow_result, hnot]

theorem u64_pow_itree_inBounds {Eff : _root_.ITree.Effect.{0}} {base : U64} {exp : U32}
    {overflowChecks : Bool} (h : base.toNat ^ exp.toNat < 2 ^ 64) :
    u64_pow_itree (Eff := Eff) base exp overflowChecks =
      Pure.pure (UScalar.ofNatCore (ptrBits := 64) (ty := .U64) (base.toNat ^ exp.toNat)
        (by simpa [UIntTy.numBits] using h)) := by
  simp [u64_pow_itree, h]

theorem u64_pow_itree_wrapping_eq {Eff : _root_.ITree.Effect.{0}} (base : U64) (exp : U32) :
    u64_pow_itree (Eff := Eff) base exp false = Pure.pure (u64_pow_wrapping base exp) := by
  unfold u64_pow_itree
  by_cases h : base.toNat ^ exp.toNat < 2 ^ 64
  · simp only [h, ↓reduceDIte, u64_pow_wrapping]
    refine congrArg Pure.pure (congrArg UScalar.mk (BitVec.eq_of_toNat_eq ?_))
    simp [Nat.mod_eq_of_lt h]
  · simp [h]

theorem u64_pow_itree_overflow_checked {Eff : _root_.ITree.Effect.{0}} {base : U64} {exp : U32}
    (h : 2 ^ 64 ≤ base.toNat ^ exp.toNat) :
    u64_pow_itree (Eff := Eff) base exp true = Aeneas.ITree.panic := by
  have hnot : ¬ base.toNat ^ exp.toNat < 2 ^ 64 := Nat.not_lt.mpr h
  simp [u64_pow_itree, hnot]

section NumWpLaws

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : _root_.ITree.Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF}

theorem wpWith_u64_ilog10 {n : U64} (hne : n.toNat ≠ 0) (Φ : U32 → IProp GF) :
    (∀ r : U32, ⌜r.toNat = natLog10 n.toNat ∧ r.toNat ≤ 19 ∧ r.val = Int.ofNat (natLog10 n.toNat)⌝ -∗ Φ r) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (u64_ilog10_itree (Eff := Eff) n) Φ := by
  unfold u64_ilog10_itree
  refine .trans ?_ (wpWith_liftAeneasResult_ok (u64_ilog10_result_ne_zero hne) Φ)
  let r₀ : U32 := UScalar.ofNatCore (ptrBits := 64) (ty := .U32) (natLog10 n.toNat) (natLog10_u64_lt_2pow32 n)
  iintro H; iapply H $$ %r₀
  ipureintro
  exact ⟨rfl, natLog10_u64_le_19 n, UScalar.val_eq_toNat r₀⟩

theorem wp_u64_ilog10 {n : U64} (hne : n.toNat ≠ 0) (Φ : U32 → IProp GF) :
    (∀ r : U32, ⌜r.toNat = natLog10 n.toNat ∧ r.toNat ≤ 19 ∧ r.val = Int.ofNat (natLog10 n.toNat)⌝ -∗ Φ r) ⊢@{IProp GF}
      wp MSpecs M (u64_ilog10_itree (Eff := Eff) n) Φ :=
  wpWith_u64_ilog10 hne Φ

theorem wpWith_u64_ilog10_zero {n : U64} (h0 : n.toNat = 0) (Φ : U32 → IProp GF) :
    TermPost .Abort ⊢@{IProp GF}
      wpWith MSpecs M TermPost (u64_ilog10_itree (Eff := Eff) n) Φ :=
  wpWith_liftAeneasResult_panic (u64_ilog10_result_zero h0) (by decide) Φ

theorem wpWith_u64_pow {base : U64} {exp : U32} {overflowChecks : Bool}
    (h : base.toNat ^ exp.toNat < 2 ^ 64)
    (Φ : U64 → IProp GF) :
    (∀ r : U64, ⌜r.toNat = base.toNat ^ exp.toNat ∧ r.val = Int.ofNat (base.toNat ^ exp.toNat)⌝ -∗ Φ r) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (u64_pow_itree (Eff := Eff) base exp overflowChecks) Φ := by
  rw [u64_pow_itree_inBounds h, wpWith_pure]
  let r₀ : U64 := UScalar.ofNatCore (ptrBits := 64) (ty := .U64) (base.toNat ^ exp.toNat)
    (by simpa [UIntTy.numBits] using h)
  iintro H; imodintro; iapply H $$ %r₀
  ipureintro
  exact ⟨rfl, UScalar.val_eq_toNat r₀⟩

theorem wp_u64_pow {base : U64} {exp : U32} {overflowChecks : Bool}
    (h : base.toNat ^ exp.toNat < 2 ^ 64)
    (Φ : U64 → IProp GF) :
    (∀ r : U64, ⌜r.toNat = base.toNat ^ exp.toNat ∧ r.val = Int.ofNat (base.toNat ^ exp.toNat)⌝ -∗ Φ r) ⊢@{IProp GF}
      wp MSpecs M (u64_pow_itree (Eff := Eff) base exp overflowChecks) Φ :=
  wpWith_u64_pow h Φ

theorem wpWith_u64_pow_wrapping (base : U64) (exp : U32) (Φ : U64 → IProp GF) :
    Φ (u64_pow_wrapping base exp) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (u64_pow_itree (Eff := Eff) base exp false) Φ := by
  rw [u64_pow_itree_wrapping_eq, wpWith_pure]; iintro H; imodintro; iexact H

theorem wpWith_u64_pow_overflow_checked {base : U64} {exp : U32} (h : 2 ^ 64 ≤ base.toNat ^ exp.toNat)
    (Φ : U64 → IProp GF) :
    TermPost .Abort ⊢@{IProp GF}
      wpWith MSpecs M TermPost (u64_pow_itree (Eff := Eff) base exp true) Φ := by
  rw [u64_pow_itree_overflow_checked h]; unfold Aeneas.ITree.panic; rw [wpWith_term_eq]
  iintro H; imodintro; iexact H

end NumWpLaws

/-! ### 1.3 `X86_64` `ExternFunCharon` Builders for `u64::ilog10`, `u64::pow`, & `Option<T>::unwrap` -/

section NumExternSpecs

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

/-- Canonical `X86_64` `uScalarHiTyRel` for any `uty : UIntTy`. -/
noncomputable abbrev x86UScalarHiTyRel (pc : ProgCtx X86_64) (uty : MiniRust.LLBC.UIntTy) :
    HiTyRel X86_64 GF Eff pc :=
  uScalarHiTyRel pc uty ⟨(UIntTy.toMiniIntType X86_64 uty).size.bytesNat.log2⟩
    (UIntTy.toMiniIntType_validSize_x86_64 uty) (UIntTy.toMiniIntType_align?_x86_64 uty)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem x86_resolve_uint (env : HiTypeEnv X86_64 GF Eff pc) (uty : MiniRust.LLBC.UIntTy) :
    env.resolve? (.scalar (.Integer (.Unsigned uty))) = some (x86UScalarHiTyRel pc uty) := by
  dsimp only [HiTypeEnv.resolve?, x86UScalarHiTyRel]
  rw [resolveSymHiTyRel?_uint, resolveUScalarHiTyRel?_x86_64]

/-- Canonical `X86_64` `iScalarHiTyRel` for any `ity : IntTy`. -/
noncomputable abbrev x86IScalarHiTyRel (pc : ProgCtx X86_64) (ity : MiniRust.LLBC.IntTy) :
    HiTyRel X86_64 GF Eff pc :=
  iScalarHiTyRel pc ity ⟨(IntTy.toMiniIntType X86_64 ity).size.bytesNat.log2⟩
    (IntTy.toMiniIntType_validSize_x86_64 ity) (IntTy.toMiniIntType_align?_x86_64 ity)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem x86_resolve_sint (env : HiTypeEnv X86_64 GF Eff pc) (ity : MiniRust.LLBC.IntTy) :
    env.resolve? (.scalar (.Integer (.Signed ity))) = some (x86IScalarHiTyRel pc ity) := by
  dsimp only [HiTypeEnv.resolve?, x86IScalarHiTyRel]
  rw [resolveSymHiTyRel?_int, resolveIScalarHiTyRel?_x86_64]

/-- Concrete `X86_64` `LFnSpec` for `core::num::{u64}::ilog10(n: u64) -> u32`. -/
noncomputable def u64Ilog10LFnSpec
    (pc : ProgCtx X86_64)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (n : U64) (Ψ : U32 → IProp GF) : LFnSpec GF :=
  unaryByValLFnSpec
    (x86UScalarHiTyRel (GF := GF) (Eff := Eff) pc .U64)
    (x86UScalarHiTyRel (GF := GF) (Eff := Eff) pc .U32)
    MSpecs TermPost n (u64_ilog10_itree (Eff := Eff) n)
    (fun y_l1 y_hi => y_l1.val = y_hi.val) Ψ

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
/-- Polymorphic Layer-1 `ITree` model for `core::num::{u64}::ilog10(u64) -> u32`. -/
noncomputable def u64Ilog10PolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsigIn : info.sig.inputs = [.scalar (.Integer (.Unsigned .U64))])
    (hsigOut : info.sig.output = .scalar (.Integer (.Unsigned .U32)))
    (hnoMut : info.sig.hasNonStaticMutSignature = false) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  unaryByValPolyITreeModel info hinf
    (.scalar (.Integer (.Unsigned .U64)))
    (.scalar (.Integer (.Unsigned .U32)))
    hsigIn hsigOut hnoMut
    (fun _ _ _ _ => U64) (fun _ _ _ _ => U32)
    (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def])
    (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def])
    (fun _ _ _ _ n => u64_ilog10_itree (Eff := Eff) n)

private theorem u64_eq_of_val_eq {a b : U64} (h : a.val = b.val) : a = b := by
  rcases a with ⟨bv_a⟩; rcases b with ⟨bv_b⟩
  have hnat : bv_a.toNat = bv_b.toNat := by
    have ha : (Int.ofNat bv_a.toNat) = Int.ofNat bv_b.toNat := h
    exact Int.ofNat.inj ha
  exact congrArg UScalar.mk (BitVec.eq_of_toNat_eq hnat)

/-- Package `core::num::{u64}::ilog10(u64) -> u32` as a crate-parametric `ExternFunCharon`
    with **zero** external `ValidHiInst` resolution obligations (`u64` and `u32` resolve
    automatically on `X86_64`). -/
noncomputable def mkU64Ilog10ExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsigIn : info.sig.inputs = [.scalar (.Integer (.Unsigned .U64))])
    (hsigOut : info.sig.output = .scalar (.Integer (.Unsigned .U32)))
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [])
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
          (fnName : FnName) (mfn : MiniRust.Function),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (n : U64) (Ψ : U32 → IProp GF),
            lfn_wp pc TermPost mfn (u64Ilog10LFnSpec pc MSpecs TermPost n Ψ)) :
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
  fModel    := u64Ilog10PolyITreeModel info hinf hsigIn hsigOut hnoMut
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %_hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    have hres_in := x86_resolve_uint hvalid.env .U64
    have hres_out := x86_resolve_uint hvalid.env .U32
    unfold u64Ilog10PolyITreeModel
    iapply (unaryByVal_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      (.scalar (.Integer (.Unsigned .U64))) (.scalar (.Integer (.Unsigned .U32)))
      hsigIn hsigOut hnoMut hact (by simp [SymTy.hasBorrows]) (by simp [SymTy.hasBorrows]) hadt
      (fun _ _ _ _ => U64) (fun _ _ _ _ => U32)
      (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def])
      (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def])
      (fun _ _ _ _ n => u64_ilog10_itree (Eff := Eff) n)
      hres_in hres_out binds mfn fnEnv.opaqueSpec)
    iintro %x_l1 %a_hi %hrel %Ψ
    have hval_eq : x_l1.val = a_hi.val := by
      have hr := (hvalid.bridge.rel_uint .U64 _ _ _ hres_in _ a_hi).mp hrel
      simpa [cast_cast, cast_eq] using hr
    have hx_eq : a_hi = x_l1 := u64_eq_of_val_eq hval_eq.symm
    rw [hx_eq]
    ihave Hw := hCore $$ [Hsglob Hspecs] %hvalid %fnName %mfn []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩
    ihave Hw' := Hw $$ %x_l1 %Ψ
    have hOutU32 : hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .U32))) = U32 :=
      hvalid.ctx.carrier_uint .U32
    have hspec_eq :
        u64Ilog10LFnSpec pc MSpecs TermPost x_l1 Ψ =
        unaryByValLFnSpec
          (x86UScalarHiTyRel (GF := GF) (Eff := Eff) pc .U64)
          (x86UScalarHiTyRel (GF := GF) (Eff := Eff) pc .U32)
          MSpecs TermPost x_l1 (u64_ilog10_itree (Eff := Eff) x_l1)
          (fun y_l1 y_hi => hvalid.bridge.rel (.scalar (.Integer (.Unsigned .U32)))
            (x86UScalarHiTyRel pc .U32) hres_out (cast hOutU32.symm y_l1) y_hi) Ψ := by
      unfold u64Ilog10LFnSpec unaryByValLFnSpec
      congr 1; funext γt rv
      have hiff : ∀ (y_l1 : U32) (y_hi : (x86UScalarHiTyRel (GF := GF) (Eff := Eff) pc .U32).HiTy),
          (y_l1.val = y_hi.val) ↔
            hvalid.bridge.rel (.scalar (.Integer (.Unsigned .U32)))
              (x86UScalarHiTyRel pc .U32) hres_out (cast hOutU32.symm y_l1) y_hi := by
        intro y_l1 y_hi
        have hr := hvalid.bridge.rel_uint .U32 _ _ _ hres_out (cast hOutU32.symm y_l1) y_hi
        simpa [cast_cast, cast_eq] using hr.symm
      simp [hiff]
    rw [← hspec_eq]; iexact Hw'

/-- Concrete `X86_64` `LFnSpec` for `core::num::{u64}::pow(base: u64, exp: u32) -> u64`. -/
noncomputable def u64PowLFnSpec
    (pc : ProgCtx X86_64)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (base : U64) (exp : U32) (Ψ : U64 → IProp GF)
    (overflowChecks : Bool := false) : LFnSpec GF :=
  binaryByValLFnSpec
    (x86UScalarHiTyRel (GF := GF) (Eff := Eff) pc .U64)
    (x86UScalarHiTyRel (GF := GF) (Eff := Eff) pc .U32)
    (x86UScalarHiTyRel (GF := GF) (Eff := Eff) pc .U64)
    MSpecs TermPost base exp (u64_pow_itree (Eff := Eff) base exp overflowChecks)
    (fun y_l1 y_hi => y_l1.val = y_hi.val) Ψ

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
/-- Polymorphic Layer-1 `ITree` model for `core::num::{u64}::pow(u64, u32) -> u64`. -/
noncomputable def u64PowPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsigIn : info.sig.inputs = [
      .scalar (.Integer (.Unsigned .U64)),
      .scalar (.Integer (.Unsigned .U32))])
    (hsigOut : info.sig.output = .scalar (.Integer (.Unsigned .U64)))
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (overflowChecks : Bool := false) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  binaryByValPolyITreeModel info hinf
    (.scalar (.Integer (.Unsigned .U64)))
    (.scalar (.Integer (.Unsigned .U32)))
    (.scalar (.Integer (.Unsigned .U64)))
    hsigIn hsigOut hnoMut
    (fun _ _ _ _ => U64) (fun _ _ _ _ => U32) (fun _ _ _ _ => U64)
    (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def])
    (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def])
    (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def])
    (fun _ _ _ _ base exp => u64_pow_itree (Eff := Eff) base exp overflowChecks)

private theorem u32_eq_of_val_eq {a b : U32} (h : a.val = b.val) : a = b := by
  rcases a with ⟨bv_a⟩; rcases b with ⟨bv_b⟩
  have hnat : bv_a.toNat = bv_b.toNat := Int.ofNat.inj h
  exact congrArg UScalar.mk (BitVec.eq_of_toNat_eq hnat)

/-- Package `core::num::{u64}::pow(u64, u32) -> u64` as a crate-parametric `ExternFunCharon`
    with **zero** external `ValidHiInst` resolution obligations (`overflowChecks := false`
    by default for `-Coverflow-checks=off` AoC crates, `[P1-B148-1]`). -/
noncomputable def mkU64PowExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsigIn : info.sig.inputs = [
      .scalar (.Integer (.Unsigned .U64)),
      .scalar (.Integer (.Unsigned .U32))])
    (hsigOut : info.sig.output = .scalar (.Integer (.Unsigned .U64)))
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [])
    (overflowChecks : Bool := false)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
          (fnName : FnName) (mfn : MiniRust.Function),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (base : U64) (exp : U32) (Ψ : U64 → IProp GF),
            lfn_wp pc TermPost mfn (u64PowLFnSpec pc MSpecs TermPost base exp Ψ overflowChecks)) :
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
  fModel    := u64PowPolyITreeModel info hinf hsigIn hsigOut hnoMut overflowChecks
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %_hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    have hres_u64 := x86_resolve_uint hvalid.env .U64
    have hres_u32 := x86_resolve_uint hvalid.env .U32
    unfold u64PowPolyITreeModel
    iapply (binaryByVal_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      (.scalar (.Integer (.Unsigned .U64)))
      (.scalar (.Integer (.Unsigned .U32)))
      (.scalar (.Integer (.Unsigned .U64)))
      hsigIn hsigOut hnoMut hact
      (by simp [SymTy.hasBorrows]) (by simp [SymTy.hasBorrows]) (by simp [SymTy.hasBorrows]) hadt
      (fun _ _ _ _ => U64) (fun _ _ _ _ => U32) (fun _ _ _ _ => U64)
      (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def])
      (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def])
      (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def])
      (fun _ _ _ _ base exp => u64_pow_itree (Eff := Eff) base exp overflowChecks)
      hres_u64 hres_u32 hres_u64 binds mfn fnEnv.opaqueSpec)
    iintro %x₀ %x₁ %a_hi₀ %a_hi₁ %hrel₀ %hrel₁ %Ψ
    have hv₀ : x₀.val = a_hi₀.val := by
      have hr := (hvalid.bridge.rel_uint .U64 _ _ _ hres_u64 _ a_hi₀).mp hrel₀
      simpa [cast_cast, cast_eq] using hr
    have hv₁ : x₁.val = a_hi₁.val := by
      have hr := (hvalid.bridge.rel_uint .U32 _ _ _ hres_u32 _ a_hi₁).mp hrel₁
      simpa [cast_cast, cast_eq] using hr
    have hx₀ : a_hi₀ = x₀ := u64_eq_of_val_eq hv₀.symm
    have hx₁ : a_hi₁ = x₁ := u32_eq_of_val_eq hv₁.symm
    rw [hx₀, hx₁]
    ihave Hw := hCore $$ [Hsglob Hspecs] %hvalid %fnName %mfn []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩
    ihave Hw' := Hw $$ %x₀ %x₁ %Ψ
    have hOutU64 : hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .U64))) = U64 :=
      hvalid.ctx.carrier_uint .U64
    have hspec_eq :
        u64PowLFnSpec pc MSpecs TermPost x₀ x₁ Ψ overflowChecks =
        binaryByValLFnSpec
          (x86UScalarHiTyRel (GF := GF) (Eff := Eff) pc .U64)
          (x86UScalarHiTyRel (GF := GF) (Eff := Eff) pc .U32)
          (x86UScalarHiTyRel (GF := GF) (Eff := Eff) pc .U64)
          MSpecs TermPost x₀ x₁ (u64_pow_itree (Eff := Eff) x₀ x₁ overflowChecks)
          (fun y_l1 y_hi => hvalid.bridge.rel (.scalar (.Integer (.Unsigned .U64)))
            (x86UScalarHiTyRel pc .U64) hres_u64 (cast hOutU64.symm y_l1) y_hi) Ψ := by
      unfold u64PowLFnSpec binaryByValLFnSpec
      congr 1; funext γt rv
      have hiff : ∀ (y_l1 : U64) (y_hi : (x86UScalarHiTyRel (GF := GF) (Eff := Eff) pc .U64).HiTy),
          (y_l1.val = y_hi.val) ↔
            hvalid.bridge.rel (.scalar (.Integer (.Unsigned .U64)))
              (x86UScalarHiTyRel pc .U64) hres_u64 (cast hOutU64.symm y_l1) y_hi := by
        intro y_l1 y_hi
        have hr := hvalid.bridge.rel_uint .U64 _ _ _ hres_u64 (cast hOutU64.symm y_l1) y_hi
        simpa [cast_cast, cast_eq] using hr.symm
      simp [hiff]
    rw [← hspec_eq]; iexact Hw'

/-- Layer-1 `ITree` model for `core::option::Option<T>::unwrap(self) -> T` (`Aoc2018Day09`):
    returns `x` on `some x` and panics on `none`. -/
def option_unwrap_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} :
    Option α → _root_.ITree.ITree (termE ⊕ₑ Eff) α
  | some x => Pure.pure x
  | none => Aeneas.ITree.panic

@[simp] theorem option_unwrap_itree_some {Eff : _root_.ITree.Effect.{0}} {α : Type} (x : α) :
    option_unwrap_itree (Eff := Eff) (some x) = Pure.pure x := rfl

@[simp] theorem option_unwrap_itree_none {Eff : _root_.ITree.Effect.{0}} {α : Type} :
    option_unwrap_itree (Eff := Eff) (none : Option α) = Aeneas.ITree.panic := rfl

/-- Projection-only `ValidHiInst` resolution bundle for `Option<T>::unwrap(Option<T>) -> T`
    (carrier-parametric over `OptCar`, supporting `mkCrateAdtCarrierMap` `CrateOptionCarrier`
    by `rfl` as well as `_root_.Option`, `[P1-B148-2]`). -/
structure OptionUnwrapInstResolved {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (optTy : SymTy)
    (OptCar : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout), TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hopt_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts optTy adtMap 64 = OptCar tyCarriers constVals layouts dicts)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap) : Type 2 where
  H_T      : HiTyRel X86_64 GF Eff pc
  H_opt    : HiTyRel X86_64 GF Eff pc
  hres_T   : hvalid.env.resolve? (.typeVar 0) = some H_T
  hres_opt : hvalid.env.resolve? optTy = some H_opt

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
/-- Polymorphic Layer-1 `ITree` model for `Option<T>::unwrap(Option<T>) -> T` over any `OptCar` (`CrateOptionCarrier` or `Option`). -/
noncomputable def optionUnwrapPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (optTy : SymTy) (hsigIn : info.sig.inputs = [optTy])
    (hsigOut : info.sig.output = .typeVar 0)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hnt : 0 < fd.generics.numTypes)
    (OptCar : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout), TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (toOption : ∀ tyCarriers constVals layouts dicts, OptCar tyCarriers constVals layouts dicts → Option (tyCarriers ⟨0, hnt⟩))
    (hopt_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts optTy adtMap 64 = OptCar tyCarriers constVals layouts dicts) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  unaryByValPolyITreeModel info hinf optTy (.typeVar 0) hsigIn hsigOut hnoMut
    OptCar
    (fun tyCarriers _ _ _ => tyCarriers ⟨0, hnt⟩)
    hopt_car
    (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [hnt])
    (fun tyC cV lay d o => option_unwrap_itree (Eff := Eff) (toOption tyC cV lay d o))

/-- Package `core::option::Option<T>::unwrap(Option<T>) -> T` (`Aoc2018Day09`) as a carrier-parametric
    `ExternFunCharon` (`OptCar := fun tyC _ _ _ => CrateOptionCarrier (tyC ⟨0, hnt⟩)`,
    `toOption := fun _ _ _ _ => crateOptionToOption` closes `hopt_car` by `rfl` on `mkCrateAdtCarrierMap`, `[P1-B148-2]`). -/
noncomputable def mkOptionUnwrapExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (optTy : SymTy)
    (hsigIn : info.sig.inputs = [optTy])
    (hsigOut : info.sig.output = .typeVar 0)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [])
    (hopt_nobor : optTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (OptCar : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout), TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (toOption : ∀ tyCarriers constVals layouts dicts, OptCar tyCarriers constVals layouts dicts → Option (tyCarriers ⟨0, hnt⟩))
    (hopt_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts optTy adtMap 64 = OptCar tyCarriers constVals layouts dicts)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : OptionUnwrapInstResolved optTy OptCar hopt_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (o_l1 : OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
            (o_hi : rw.H_opt.HiTy)
            (_ : hvalid.bridge.rel optTy rw.H_opt rw.hres_opt
              (cast (show OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts =
                  hvalid.ctx.carrier optTy from by
                unfold PolyTyCtx.carrier; rw [hadt, hopt_car]) o_l1) o_hi)
            (Ψ : hvalid.ctx.tyCarriers ⟨0, hnt⟩ → IProp GF),
            lfn_wp pc TermPost mfn
              (unaryByValLFnSpec rw.H_opt rw.H_T MSpecs TermPost o_hi
                (option_unwrap_itree (Eff := Eff)
                  (toOption hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts o_l1))
                (fun y_l1 y_hi => hvalid.bridge.rel (.typeVar 0) rw.H_T rw.hres_T
                  (cast (show hvalid.ctx.tyCarriers ⟨0, hnt⟩ = hvalid.ctx.carrier (.typeVar 0) from by
                    unfold PolyTyCtx.carrier; rw [hadt]; simp only [evalHiCarrier]
                    rw [evalHiCarrierCore.eq_def]; simp [hnt]) y_l1) y_hi) Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        OptionUnwrapInstResolved optTy OptCar hopt_car hvalid hadt) :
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
  fModel    := optionUnwrapPolyITreeModel info hinf optTy hsigIn hsigOut hnoMut hnt OptCar toOption hopt_car
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    unfold optionUnwrapPolyITreeModel
    iapply (unaryByVal_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      optTy (.typeVar 0) hsigIn hsigOut hnoMut hact hopt_nobor (by simp [SymTy.hasBorrows]) hadt
      OptCar
      (fun tyCarriers _ _ _ => tyCarriers ⟨0, hnt⟩)
      hopt_car
      (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [hnt])
      (fun tyC cV lay d o => option_unwrap_itree (Eff := Eff) (toOption tyC cV lay d o))
      rw.hres_opt rw.hres_T binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end NumExternSpecs

end CoreNumSection

/-! ## Section 2: `Ordering`, `Reverse<T>`, 2- & 3-Tuple Comparison Algebra & `HiTyRel`s (`OrderingAndTraitDicts`) -/

section OrderingAndTraitDicts

/-! ### 2.1 `TraitClauseDict` Method Packing/Extraction & `PartialEq` / `PartialOrd` / `Ord` Dictionaries -/

/-- Pack a Layer-1 `Type 0` method table `m : M` into a `TraitClauseDict`. -/
def TraitClauseDict.packMethods {Eff : _root_.ITree.Effect.{0}} {krate : Crate}
    {numTypes numConsts : Nat} {tyCarriers : Fin numTypes → Type}
    {constVals : Fin numConsts → Int} {layouts : Fin numTypes → RustLayout}
    {M : Type} (m : M)
    (traitDeclId : Option TraitDeclId := none)
    (assocTy : AssocTypeId → Type := fun _ => Unit)
    (parentDict : TraitClauseId → TraitClauseDict Eff krate tyCarriers constVals layouts := fun _ => .empty)
    (itemClauseDict : AssocTypeId → TraitClauseId →
      TraitClauseDict Eff krate tyCarriers constVals layouts := fun _ _ => .empty) :
    TraitClauseDict Eff krate tyCarriers constVals layouts :=
  .mk traitDeclId assocTy parentDict itemClauseDict M m

/-- Extract a Layer-1 `Type 0` method table `M` from a `TraitClauseDict`, falling back to `fallback`. -/
noncomputable def TraitClauseDict.extractMethods {Eff : _root_.ITree.Effect.{0}} {krate : Crate}
    {numTypes numConsts : Nat} {tyCarriers : Fin numTypes → Type}
    {constVals : Fin numConsts → Int} {layouts : Fin numTypes → RustLayout}
    (M : Type) (fallback : M)
    (d : TraitClauseDict Eff krate tyCarriers constVals layouts) : M := by
  classical
  exact match d with
  | .empty => fallback
  | .mk _ _ _ _ mTy m => if h : mTy = M then cast h m else fallback

@[simp] theorem TraitClauseDict.extractMethods_packMethods
    {Eff : _root_.ITree.Effect.{0}} {krate : Crate}
    {numTypes numConsts : Nat} {tyCarriers : Fin numTypes → Type}
    {constVals : Fin numConsts → Int} {layouts : Fin numTypes → RustLayout}
    {M : Type} (fallback m : M) (tid : Option TraitDeclId)
    (assocTy : AssocTypeId → Type)
    (parentDict : TraitClauseId → TraitClauseDict Eff krate tyCarriers constVals layouts)
    (itemClauseDict : AssocTypeId → TraitClauseId →
      TraitClauseDict Eff krate tyCarriers constVals layouts) :
    TraitClauseDict.extractMethods M fallback
      (TraitClauseDict.packMethods m tid assocTy parentDict itemClauseDict) = m := by
  unfold TraitClauseDict.extractMethods TraitClauseDict.packMethods
  simp

/-- Extract a method table `M` from clause `cid` of a `TraitDictTuple`. -/
noncomputable def TraitDictTuple.extractClauseMethods
    {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type}
    {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    (M : Type) (fallback : M) (cid : TraitClauseId)
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) : M :=
  match TraitDictTupleAux.get? fd.generics.numTraitClauses dicts cid with
  | some d => TraitClauseDict.extractMethods M fallback d
  | none => fallback

/-- Layer-1 method table for `core::cmp::PartialEq<A, A>`. -/
structure CorePartialEqMethods (Eff : _root_.ITree.Effect.{0}) (A : Type) : Type where
  eqItree : A → A → _root_.ITree.ITree (termE ⊕ₑ Eff) Bool

instance (Eff : _root_.ITree.Effect.{0}) (A : Type) : Inhabited (CorePartialEqMethods Eff A) :=
  ⟨{ eqItree := fun _ _ => Aeneas.ITree.panic }⟩

def CorePartialEqMethods.ofResult {Eff : _root_.ITree.Effect.{0}} {A : Type}
    (f : A → A → Result Bool) : CorePartialEqMethods Eff A :=
  { eqItree := fun a b => liftAeneasResult (f a b) }

def CorePartialEqMethods.ofPure {Eff : _root_.ITree.Effect.{0}} {A : Type}
    (f : A → A → Bool) : CorePartialEqMethods Eff A :=
  { eqItree := fun a b => Pure.pure (f a b) }

/-- Layer-1 method table for `core::cmp::PartialOrd<A, A>`. -/
structure CorePartialOrdMethods (Eff : _root_.ITree.Effect.{0}) (A : Type) : Type where
  eqItree : A → A → _root_.ITree.ITree (termE ⊕ₑ Eff) Bool
  partialCmpItree : A → A → _root_.ITree.ITree (termE ⊕ₑ Eff) (Option Ordering)

instance (Eff : _root_.ITree.Effect.{0}) (A : Type) : Inhabited (CorePartialOrdMethods Eff A) :=
  ⟨{ eqItree := fun _ _ => Aeneas.ITree.panic, partialCmpItree := fun _ _ => Aeneas.ITree.panic }⟩

def CorePartialOrdMethods.toPartialEq {Eff : _root_.ITree.Effect.{0}} {A : Type}
    (d : CorePartialOrdMethods Eff A) : CorePartialEqMethods Eff A :=
  ⟨d.eqItree⟩

def CorePartialOrdMethods.ofPure {Eff : _root_.ITree.Effect.{0}} {A : Type}
    (eqFn : A → A → Bool) (pcmpFn : A → A → Option Ordering) : CorePartialOrdMethods Eff A :=
  { eqItree := fun a b => Pure.pure (eqFn a b)
    partialCmpItree := fun a b => Pure.pure (pcmpFn a b) }

/-- Layer-1 method table for `core::cmp::Ord<A>`. -/
structure CoreOrdMethods (Eff : _root_.ITree.Effect.{0}) (A : Type) : Type where
  eqItree : A → A → _root_.ITree.ITree (termE ⊕ₑ Eff) Bool
  partialCmpItree : A → A → _root_.ITree.ITree (termE ⊕ₑ Eff) (Option Ordering)
  cmpItree : A → A → _root_.ITree.ITree (termE ⊕ₑ Eff) Ordering

instance (Eff : _root_.ITree.Effect.{0}) (A : Type) : Inhabited (CoreOrdMethods Eff A) :=
  ⟨{ eqItree := fun _ _ => Aeneas.ITree.panic
     partialCmpItree := fun _ _ => Aeneas.ITree.panic
     cmpItree := fun _ _ => Aeneas.ITree.panic }⟩

def CoreOrdMethods.toPartialOrd {Eff : _root_.ITree.Effect.{0}} {A : Type}
    (d : CoreOrdMethods Eff A) : CorePartialOrdMethods Eff A :=
  ⟨d.eqItree, d.partialCmpItree⟩

def CoreOrdMethods.toPartialEq {Eff : _root_.ITree.Effect.{0}} {A : Type}
    (d : CoreOrdMethods Eff A) : CorePartialEqMethods Eff A :=
  ⟨d.eqItree⟩

/-- Build coherent `CoreOrdMethods` from a pure total comparator `cmp : A → A → Ordering`. -/
def CoreOrdMethods.ofTotalCmp {Eff : _root_.ITree.Effect.{0}} {A : Type}
    (cmp : A → A → Ordering) : CoreOrdMethods Eff A where
  eqItree a b := Pure.pure (cmp a b == .eq)
  partialCmpItree a b := Pure.pure (some (cmp a b))
  cmpItree a b := Pure.pure (cmp a b)

/-! ### 2.2 Total-Order Laws, Scalar Comparators, `Reverse<T>`, & 2- & 3-Tuple Combinators -/

/-- Flip an `Ordering` (`Less ↔ Greater`, `Equal ↦ Equal`). -/
def flipOrdering : Ordering → Ordering
  | .lt => .gt
  | .eq => .eq
  | .gt => .lt

@[simp] theorem flipOrdering_flipOrdering (o : Ordering) :
    flipOrdering (flipOrdering o) = o := by
  cases o <;> rfl

@[simp] theorem flipOrdering_eq_eq_iff (o : Ordering) :
    flipOrdering o = .eq ↔ o = .eq := by
  cases o <;> decide

/-- Lawful total order predicate for `cmp : A → A → Ordering` (discharging `BinaryHeap`,
    `BTreeMap`, and `Slice::sort_unstable` comparison invariants across Wave 6). -/
structure LawfulTotalOrd {A : Type} (cmp : A → A → Ordering) : Prop where
  eq_iff   : ∀ a b, cmp a b = .eq ↔ a = b
  flip_eq  : ∀ a b, cmp b a = flipOrdering (cmp a b)
  trans_lt : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt

theorem LawfulTotalOrd.refl {A : Type} {cmp : A → A → Ordering}
    (h : LawfulTotalOrd cmp) (a : A) : cmp a a = .eq :=
  (h.eq_iff a a).mpr rfl

theorem LawfulTotalOrd.trans_gt {A : Type} {cmp : A → A → Ordering}
    (h : LawfulTotalOrd cmp) {a b c : A}
    (hab : cmp a b = .gt) (hbc : cmp b c = .gt) : cmp a c = .gt := by
  have hba : cmp b a = .lt := by rw [h.flip_eq a b, hab]; rfl
  have hcb : cmp c b = .lt := by rw [h.flip_eq b c, hbc]; rfl
  have hca := h.trans_lt c b a hcb hba
  have hac := h.flip_eq c a; rw [hca] at hac; exact hac

/-- Canonical total comparator on `Int`. -/
def intTotalCmp (x y : Int) : Ordering :=
  if x < y then .lt else if x == y then .eq else .gt

theorem intTotalCmp_lawful : LawfulTotalOrd intTotalCmp where
  eq_iff a b := by
    unfold intTotalCmp
    by_cases hlt : a < b
    · simp [hlt]; omega
    · by_cases heq : a = b
      · subst heq; simp
      · have hne : (a == b) = false := beq_false_of_ne heq
        simp [hlt, hne, heq]
  flip_eq a b := by
    unfold intTotalCmp
    by_cases hlt : a < b
    · have h1 : ¬ b < a := by omega
      have h2 : (b == a) = false := beq_false_of_ne (by omega)
      simp [hlt, h1, h2, flipOrdering]
    · by_cases heq : a = b
      · subst heq; simp [flipOrdering]
      · have hgt : b < a := by omega
        have h2 : (a == b) = false := beq_false_of_ne heq
        simp [hlt, hgt, h2, flipOrdering]
  trans_lt a b c hab hbc := by
    unfold intTotalCmp at hab hbc ⊢
    split at hab <;> (try split at hab) <;> cases hab
    split at hbc <;> (try split at hbc) <;> cases hbc
    rename_i h1 h2
    have h3 : a < c := Int.lt_trans h1 h2
    simp [h3]

/-- Canonical total comparator for unsigned Rust integers `UScalar 64 uty`. -/
def uScalarTotalCmp (uty : MiniRust.LLBC.UIntTy) (a b : UScalar 64 uty) : Ordering :=
  intTotalCmp a.val b.val

theorem uScalarTotalCmp_lawful (uty : MiniRust.LLBC.UIntTy) :
    LawfulTotalOrd (uScalarTotalCmp uty) where
  eq_iff a b := by
    unfold uScalarTotalCmp; rw [intTotalCmp_lawful.eq_iff]
    constructor
    · intro h
      rcases a with ⟨bva⟩; rcases b with ⟨bvb⟩
      exact congrArg UScalar.mk (BitVec.eq_of_toNat_eq (Int.ofNat.inj h))
    · rintro rfl; rfl
  flip_eq a b := intTotalCmp_lawful.flip_eq a.val b.val
  trans_lt a b c := intTotalCmp_lawful.trans_lt a.val b.val c.val

/-- Canonical total comparator for signed Rust integers `IScalar 64 ity`. -/
def iScalarTotalCmp (ity : MiniRust.LLBC.IntTy) (a b : IScalar 64 ity) : Ordering :=
  intTotalCmp a.val b.val

theorem iScalarTotalCmp_lawful (ity : MiniRust.LLBC.IntTy) :
    LawfulTotalOrd (iScalarTotalCmp ity) where
  eq_iff a b := by
    unfold iScalarTotalCmp; rw [intTotalCmp_lawful.eq_iff]
    constructor
    · intro h
      rcases a with ⟨bva⟩; rcases b with ⟨bvb⟩
      exact congrArg IScalar.mk (BitVec.eq_of_toInt_eq h)
    · rintro rfl; rfl
  flip_eq a b := intTotalCmp_lawful.flip_eq a.val b.val
  trans_lt a b c := intTotalCmp_lawful.trans_lt a.val b.val c.val

/-- Canonical total comparator for `Bool` (`false < true`). -/
def boolTotalCmp (a b : Bool) : Ordering :=
  match a, b with
  | false, false => .eq
  | false, true  => .lt
  | true,  false => .gt
  | true,  true  => .eq

theorem boolTotalCmp_lawful : LawfulTotalOrd boolTotalCmp where
  eq_iff a b := by cases a <;> cases b <;> decide
  flip_eq a b := by cases a <;> cases b <;> rfl
  trans_lt a b c := by cases a <;> cases b <;> cases c <;> decide

/-- Canonical `CoreOrdMethods` for `UScalar 64 uty`, `IScalar 64 ity`, and `Bool`. -/
def uScalarOrdMethods (Eff : _root_.ITree.Effect.{0}) (uty : MiniRust.LLBC.UIntTy) :
    CoreOrdMethods Eff (UScalar 64 uty) :=
  CoreOrdMethods.ofTotalCmp (uScalarTotalCmp uty)

def iScalarOrdMethods (Eff : _root_.ITree.Effect.{0}) (ity : MiniRust.LLBC.IntTy) :
    CoreOrdMethods Eff (IScalar 64 ity) :=
  CoreOrdMethods.ofTotalCmp (iScalarTotalCmp ity)

def boolOrdMethods (Eff : _root_.ITree.Effect.{0}) : CoreOrdMethods Eff Bool :=
  CoreOrdMethods.ofTotalCmp boolTotalCmp

abbrev usizeOrdMethods (Eff : _root_.ITree.Effect.{0}) : CoreOrdMethods Eff Usize :=
  uScalarOrdMethods Eff .Usize

abbrev u64OrdMethods (Eff : _root_.ITree.Effect.{0}) : CoreOrdMethods Eff U64 :=
  uScalarOrdMethods Eff .U64

abbrev i32OrdMethods (Eff : _root_.ITree.Effect.{0}) : CoreOrdMethods Eff I32 :=
  iScalarOrdMethods Eff .I32

abbrev i64OrdMethods (Eff : _root_.ITree.Effect.{0}) : CoreOrdMethods Eff I64 :=
  iScalarOrdMethods Eff .I64

/-- `core::cmp::Reverse<T>` order-reversing comparator (`cmpRev a b = cmp b a`). -/
def reverseTotalCmp {A : Type} (cmp : A → A → Ordering) (a b : A) : Ordering :=
  cmp b a

theorem reverseTotalCmp_lawful {A : Type} {cmp : A → A → Ordering}
    (h : LawfulTotalOrd cmp) : LawfulTotalOrd (reverseTotalCmp cmp) where
  eq_iff a b := by unfold reverseTotalCmp; rw [h.eq_iff, eq_comm]
  flip_eq a b := by unfold reverseTotalCmp; exact h.flip_eq b a
  trans_lt a b c hab hbc := by unfold reverseTotalCmp at *; exact h.trans_lt c b a hbc hab

/-- Layer-1 `ITree` models for `<Reverse<T> as PartialEq/PartialOrd/Ord>` (`Aoc2024Day09`):
    `eq` delegates `(a, b)`, whereas `partial_cmp` and `cmp` swap arguments to `(b, a)`! -/
def reverse_eq_itree {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (d : CorePartialEqMethods Eff T) (a b : T) : _root_.ITree.ITree (termE ⊕ₑ Eff) Bool :=
  d.eqItree a b

def reverse_partial_cmp_itree {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (d : CorePartialOrdMethods Eff T) (a b : T) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Option Ordering) :=
  d.partialCmpItree b a

def reverse_cmp_itree {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (d : CoreOrdMethods Eff T) (a b : T) : _root_.ITree.ITree (termE ⊕ₑ Eff) Ordering :=
  d.cmpItree b a

def reversePartialEqMethods {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (d : CorePartialEqMethods Eff T) : CorePartialEqMethods Eff T :=
  ⟨reverse_eq_itree d⟩

def reversePartialOrdMethods {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (d : CorePartialOrdMethods Eff T) : CorePartialOrdMethods Eff T :=
  ⟨fun a b => d.eqItree a b, reverse_partial_cmp_itree d⟩

def reverseOrdMethods {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (d : CoreOrdMethods Eff T) : CoreOrdMethods Eff T :=
  ⟨fun a b => d.eqItree a b, fun a b => d.partialCmpItree b a, reverse_cmp_itree d⟩

@[simp] theorem reverse_cmp_itree_ofTotalCmp {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (cmp : T → T → Ordering) (a b : T) :
    reverse_cmp_itree (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmp) a b = Pure.pure (cmp b a) := rfl

@[simp] theorem reverse_partial_cmp_itree_ofTotalCmp {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (cmp : T → T → Ordering) (a b : T) :
    reverse_partial_cmp_itree (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmp).toPartialOrd a b =
      Pure.pure (some (cmp b a)) := rfl

/-- Pure lexicographic 2-tuple comparator on `U × T`. -/
def pairTotalCmp {U T : Type} (cmpU : U → U → Ordering) (cmpT : T → T → Ordering)
    (a b : U × T) : Ordering :=
  match cmpU a.1 b.1 with
  | .eq => cmpT a.2 b.2
  | o   => o

theorem pairTotalCmp_lawful {U T : Type} {cmpU : U → U → Ordering} {cmpT : T → T → Ordering}
    (hU : LawfulTotalOrd cmpU) (hT : LawfulTotalOrd cmpT) :
    LawfulTotalOrd (pairTotalCmp cmpU cmpT) where
  eq_iff := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    unfold pairTotalCmp; dsimp only
    cases h1 : cmpU a1 b1 with
    | lt =>
      constructor
      · intro h; cases h
      · rintro ⟨rfl, _⟩; rw [hU.refl a1] at h1; cases h1
    | eq =>
      have heq1 : a1 = b1 := (hU.eq_iff a1 b1).mp h1
      subst heq1; simp [hT.eq_iff]
    | gt =>
      constructor
      · intro h; cases h
      · rintro ⟨rfl, _⟩; rw [hU.refl a1] at h1; cases h1
  flip_eq := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    unfold pairTotalCmp; dsimp only
    rw [hU.flip_eq a1 b1, hT.flip_eq a2 b2]
    cases cmpU a1 b1 <;> rfl
  trans_lt := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ hab hbc
    unfold pairTotalCmp at hab hbc ⊢; dsimp only at hab hbc ⊢
    cases h1 : cmpU a1 b1 with
    | lt =>
      cases h2 : cmpU b1 c1 with
      | lt => rw [hU.trans_lt a1 b1 c1 h1 h2]
      | eq => have heq : b1 = c1 := (hU.eq_iff b1 c1).mp h2; subst heq; rw [h1]
      | gt => rw [h2] at hbc; cases hbc
    | eq =>
      rw [h1] at hab; dsimp only at hab
      have heq : a1 = b1 := (hU.eq_iff a1 b1).mp h1; subst heq
      cases h2 : cmpU a1 c1 with
      | lt => rfl
      | eq => rw [h2] at hbc; dsimp only at hbc; exact hT.trans_lt a2 b2 c2 hab hbc
      | gt => rw [h2] at hbc; cases hbc
    | gt => rw [h1] at hab; cases hab

/-- Layer-1 `ITree` models for 2-tuple `<(U, T) as PartialEq/PartialOrd/Ord>` (`Aoc2024Day11`). -/
def pair_eq_itree {Eff : _root_.ITree.Effect.{0}} {U T : Type}
    (dU : CorePartialEqMethods Eff U) (dT : CorePartialEqMethods Eff T)
    (a b : U × T) : _root_.ITree.ITree (termE ⊕ₑ Eff) Bool := do
  let b1 ← dU.eqItree a.1 b.1
  if b1 then dT.eqItree a.2 b.2 else Pure.pure false

def pair_partial_cmp_itree {Eff : _root_.ITree.Effect.{0}} {U T : Type}
    (dU : CorePartialOrdMethods Eff U) (dT : CorePartialOrdMethods Eff T)
    (a b : U × T) : _root_.ITree.ITree (termE ⊕ₑ Eff) (Option Ordering) := do
  let o1 ← dU.partialCmpItree a.1 b.1
  match o1 with
  | some .eq => dT.partialCmpItree a.2 b.2
  | r => Pure.pure r

def pair_cmp_itree {Eff : _root_.ITree.Effect.{0}} {U T : Type}
    (dU : CoreOrdMethods Eff U) (dT : CoreOrdMethods Eff T)
    (a b : U × T) : _root_.ITree.ITree (termE ⊕ₑ Eff) Ordering := do
  let o1 ← dU.cmpItree a.1 b.1
  match o1 with
  | .eq => dT.cmpItree a.2 b.2
  | r => Pure.pure r

def pairPartialEqMethods {Eff : _root_.ITree.Effect.{0}} {U T : Type}
    (dU : CorePartialEqMethods Eff U) (dT : CorePartialEqMethods Eff T) :
    CorePartialEqMethods Eff (U × T) :=
  ⟨pair_eq_itree dU dT⟩

def pairPartialOrdMethods {Eff : _root_.ITree.Effect.{0}} {U T : Type}
    (dU : CorePartialOrdMethods Eff U) (dT : CorePartialOrdMethods Eff T) :
    CorePartialOrdMethods Eff (U × T) :=
  ⟨pair_eq_itree dU.toPartialEq dT.toPartialEq, pair_partial_cmp_itree dU dT⟩

def pairOrdMethods {Eff : _root_.ITree.Effect.{0}} {U T : Type}
    (dU : CoreOrdMethods Eff U) (dT : CoreOrdMethods Eff T) :
    CoreOrdMethods Eff (U × T) :=
  ⟨pair_eq_itree dU.toPartialEq dT.toPartialEq,
   pair_partial_cmp_itree dU.toPartialOrd dT.toPartialOrd,
   pair_cmp_itree dU dT⟩

@[simp] theorem pair_eq_itree_ofPure {Eff : _root_.ITree.Effect.{0}} {U T : Type}
    (eqU : U → U → Bool) (eqT : T → T → Bool) (a b : U × T) :
    pair_eq_itree (CorePartialEqMethods.ofPure (Eff := Eff) eqU)
      (CorePartialEqMethods.ofPure (Eff := Eff) eqT) a b =
      Pure.pure (eqU a.1 b.1 && eqT a.2 b.2) := by
  unfold pair_eq_itree CorePartialEqMethods.ofPure
  change (Pure.pure (eqU a.1 b.1) >>= _) = _
  rw [LawfulMonad.pure_bind]
  cases eqU a.1 b.1 <;> rfl

@[simp] theorem pair_cmp_itree_ofTotalCmp {Eff : _root_.ITree.Effect.{0}} {U T : Type}
    (cmpU : U → U → Ordering) (cmpT : T → T → Ordering) (a b : U × T) :
    pair_cmp_itree (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmpU)
      (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmpT) a b =
      Pure.pure (pairTotalCmp cmpU cmpT a b) := by
  unfold pair_cmp_itree CoreOrdMethods.ofTotalCmp pairTotalCmp
  change (Pure.pure (cmpU a.1 b.1) >>= _) = _
  rw [LawfulMonad.pure_bind]
  cases cmpU a.1 b.1 <;> rfl

/-- Pure lexicographic 3-tuple comparator on `V × U × T` (`rightProdType [V, U, T]`). -/
def tripleTotalCmp {V U T : Type}
    (cmpV : V → V → Ordering) (cmpU : U → U → Ordering) (cmpT : T → T → Ordering)
    (a b : V × U × T) : Ordering :=
  pairTotalCmp cmpV (pairTotalCmp cmpU cmpT) a b

theorem tripleTotalCmp_lawful {V U T : Type}
    {cmpV : V → V → Ordering} {cmpU : U → U → Ordering} {cmpT : T → T → Ordering}
    (hV : LawfulTotalOrd cmpV) (hU : LawfulTotalOrd cmpU) (hT : LawfulTotalOrd cmpT) :
    LawfulTotalOrd (tripleTotalCmp cmpV cmpU cmpT) :=
  pairTotalCmp_lawful hV (pairTotalCmp_lawful hU hT)

/-- Layer-1 `ITree` models for 3-tuple `<(V, U, T) as PartialEq/PartialOrd/Ord>` (`Aoc2018Day03`)
    matching `AocStd.BTreeMap.TupleVUT.Insts.*` 1-to-1! -/
def triple_eq_itree {Eff : _root_.ITree.Effect.{0}} {V U T : Type}
    (dV : CorePartialEqMethods Eff V) (dU : CorePartialEqMethods Eff U) (dT : CorePartialEqMethods Eff T)
    (a b : V × U × T) : _root_.ITree.ITree (termE ⊕ₑ Eff) Bool := do
  let b1 ← dV.eqItree a.1 b.1
  if !b1 then Pure.pure false
  else
    let b2 ← dU.eqItree a.2.1 b.2.1
    if !b2 then Pure.pure false
    else dT.eqItree a.2.2 b.2.2

def triple_partial_cmp_itree {Eff : _root_.ITree.Effect.{0}} {V U T : Type}
    (dV : CorePartialOrdMethods Eff V) (dU : CorePartialOrdMethods Eff U) (dT : CorePartialOrdMethods Eff T)
    (a b : V × U × T) : _root_.ITree.ITree (termE ⊕ₑ Eff) (Option Ordering) := do
  let o1 ← dV.partialCmpItree a.1 b.1
  match o1 with
  | some .eq =>
    let o2 ← dU.partialCmpItree a.2.1 b.2.1
    match o2 with
    | some .eq => dT.partialCmpItree a.2.2 b.2.2
    | r => Pure.pure r
  | r => Pure.pure r

def triple_cmp_itree {Eff : _root_.ITree.Effect.{0}} {V U T : Type}
    (dV : CoreOrdMethods Eff V) (dU : CoreOrdMethods Eff U) (dT : CoreOrdMethods Eff T)
    (a b : V × U × T) : _root_.ITree.ITree (termE ⊕ₑ Eff) Ordering := do
  let o1 ← dV.cmpItree a.1 b.1
  match o1 with
  | .eq =>
    let o2 ← dU.cmpItree a.2.1 b.2.1
    match o2 with
    | .eq => dT.cmpItree a.2.2 b.2.2
    | r => Pure.pure r
  | r => Pure.pure r

def triplePartialEqMethods {Eff : _root_.ITree.Effect.{0}} {V U T : Type}
    (dV : CorePartialEqMethods Eff V) (dU : CorePartialEqMethods Eff U) (dT : CorePartialEqMethods Eff T) :
    CorePartialEqMethods Eff (V × U × T) :=
  ⟨triple_eq_itree dV dU dT⟩

def triplePartialOrdMethods {Eff : _root_.ITree.Effect.{0}} {V U T : Type}
    (dV : CorePartialOrdMethods Eff V) (dU : CorePartialOrdMethods Eff U) (dT : CorePartialOrdMethods Eff T) :
    CorePartialOrdMethods Eff (V × U × T) :=
  ⟨triple_eq_itree dV.toPartialEq dU.toPartialEq dT.toPartialEq,
   triple_partial_cmp_itree dV dU dT⟩

def tripleOrdMethods {Eff : _root_.ITree.Effect.{0}} {V U T : Type}
    (dV : CoreOrdMethods Eff V) (dU : CoreOrdMethods Eff U) (dT : CoreOrdMethods Eff T) :
    CoreOrdMethods Eff (V × U × T) :=
  ⟨triple_eq_itree dV.toPartialEq dU.toPartialEq dT.toPartialEq,
   triple_partial_cmp_itree dV.toPartialOrd dU.toPartialOrd dT.toPartialOrd,
   triple_cmp_itree dV dU dT⟩

@[simp] theorem triple_eq_itree_ofPure {Eff : _root_.ITree.Effect.{0}} {V U T : Type}
    (eqV : V → V → Bool) (eqU : U → U → Bool) (eqT : T → T → Bool) (a b : V × U × T) :
    triple_eq_itree (CorePartialEqMethods.ofPure (Eff := Eff) eqV)
      (CorePartialEqMethods.ofPure (Eff := Eff) eqU)
      (CorePartialEqMethods.ofPure (Eff := Eff) eqT) a b =
      Pure.pure (eqV a.1 b.1 && eqU a.2.1 b.2.1 && eqT a.2.2 b.2.2) := by
  unfold triple_eq_itree CorePartialEqMethods.ofPure
  change (Pure.pure (eqV a.1 b.1) >>= _) = _
  rw [LawfulMonad.pure_bind]
  cases eqV a.1 b.1
  · rfl
  · dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (Pure.pure (eqU a.2.1 b.2.1) >>= _) = _
    rw [LawfulMonad.pure_bind]
    cases eqU a.2.1 b.2.1 <;> rfl

@[simp] theorem triple_cmp_itree_ofTotalCmp {Eff : _root_.ITree.Effect.{0}} {V U T : Type}
    (cmpV : V → V → Ordering) (cmpU : U → U → Ordering) (cmpT : T → T → Ordering)
    (a b : V × U × T) :
    triple_cmp_itree (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmpV)
      (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmpU)
      (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmpT) a b =
      Pure.pure (tripleTotalCmp cmpV cmpU cmpT a b) := by
  unfold triple_cmp_itree CoreOrdMethods.ofTotalCmp tripleTotalCmp pairTotalCmp
  change (Pure.pure (cmpV a.1 b.1) >>= _) = _
  rw [LawfulMonad.pure_bind]
  cases cmpV a.1 b.1
  · rfl
  · dsimp only
    change (Pure.pure (cmpU a.2.1 b.2.1) >>= _) = _
    rw [LawfulMonad.pure_bind]
    cases cmpU a.2.1 b.2.1 <;> rfl
  · rfl

/-! ### 2.3 Layer-2 `HiTyRel`s for `core::cmp::Ordering` & `core::cmp::Reverse<T>` -/

section OrderingAndReverseHiRel

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Variant descriptors for `core::cmp::Ordering` (`Less = -1`, `Equal = 0`, `Greater = 1`). -/
def orderingVariantSpecs
    (headLess headEq headGt : TupleHeadLayout)
    (tagLess tagEq tagGt : SpecMap Offset (IntType × Int)) :
    List (EnumVariantHiSpec T GF Eff pc) :=
  [ { disc := -1, fields := .nil, sizedFields := [], head := headLess, tagger := tagLess, fields_tys_eq := rfl },
    { disc :=  0, fields := .nil, sizedFields := [], head := headEq,   tagger := tagEq,   fields_tys_eq := rfl },
    { disc :=  1, fields := .nil, sizedFields := [], head := headGt,   tagger := tagGt,   fields_tys_eq := rfl } ]

theorem orderingVariantSpecs_nodup
    (headLess headEq headGt : TupleHeadLayout)
    (tagLess tagEq tagGt : SpecMap Offset (IntType × Int)) :
    ((orderingVariantSpecs (T := T) (GF := GF) (Eff := Eff) (pc := pc)
      headLess headEq headGt tagLess tagEq tagGt).map (·.disc)).Nodup := by
  simp [orderingVariantSpecs]

def orderingEnumToLean {headLess headEq headGt : TupleHeadLayout}
    {tagLess tagEq tagGt : SpecMap Offset (IntType × Int)} :
    EnumHiCarrier (orderingVariantSpecs (T := T) (GF := GF) (Eff := Eff) (pc := pc)
      headLess headEq headGt tagLess tagEq tagGt) → Ordering
  | ⟨⟨0, _⟩, _⟩ => .lt
  | ⟨⟨1, _⟩, _⟩ => .eq
  | ⟨⟨2, _⟩, _⟩ => .gt
  | ⟨⟨n + 3, h⟩, _⟩ => Fin.elim0 ⟨n, by simp [orderingVariantSpecs] at h; omega⟩

def orderingLeanToEnum {headLess headEq headGt : TupleHeadLayout}
    {tagLess tagEq tagGt : SpecMap Offset (IntType × Int)} :
    Ordering → EnumHiCarrier (orderingVariantSpecs (T := T) (GF := GF) (Eff := Eff) (pc := pc)
      headLess headEq headGt tagLess tagEq tagGt)
  | .lt => ⟨⟨0, by simp [orderingVariantSpecs]⟩, ()⟩
  | .eq => ⟨⟨1, by simp [orderingVariantSpecs]⟩, ()⟩
  | .gt => ⟨⟨2, by simp [orderingVariantSpecs]⟩, ()⟩

@[simp] theorem orderingLeanToEnum_toLean
    {headLess headEq headGt : TupleHeadLayout}
    {tagLess tagEq tagGt : SpecMap Offset (IntType × Int)}
    (x : EnumHiCarrier (orderingVariantSpecs (T := T) (GF := GF) (Eff := Eff) (pc := pc)
      headLess headEq headGt tagLess tagEq tagGt)) :
    orderingLeanToEnum (orderingEnumToLean x) = x := by
  rcases x with ⟨⟨_ | _ | _ | n, h⟩, u⟩
  · cases u; rfl
  · cases u; rfl
  · cases u; rfl
  · exact Fin.elim0 ⟨n, by simp [orderingVariantSpecs] at h; omega⟩

@[simp] theorem orderingEnumToLean_ofLean
    {headLess headEq headGt : TupleHeadLayout}
    {tagLess tagEq tagGt : SpecMap Offset (IntType × Int)}
    (o : Ordering) :
    orderingEnumToLean (orderingLeanToEnum (T := T) (GF := GF) (Eff := Eff) (pc := pc)
      (headLess := headLess) (headEq := headEq) (headGt := headGt)
      (tagLess := tagLess) (tagEq := tagEq) (tagGt := tagGt) o) = o := by
  cases o <;> rfl

/-- Layer-2 `HiTyRel` for `core::cmp::Ordering` over an arbitrary `EnumSemBridge`,
    with `HiTy = Ordering` and automatic `HiCopy`, `HiPureDrop`, `HiSend`, `HiSync`, `HiAgree`. -/
def orderingHiTyRelWithSem
    (headLess headEq headGt : TupleHeadLayout)
    (tagLess tagEq tagGt : SpecMap Offset (IntType × Int))
    (enumSem : SemTyInterp T GF pc)
    (br : EnumSemBridge pc
      (orderingVariantSpecs (T := T) (GF := GF) (Eff := Eff) (pc := pc)
        headLess headEq headGt tagLess tagEq tagGt) enumSem) :
    HiTyRel T GF Eff pc :=
  (enumHiTyRelWithSem
    (orderingVariantSpecs headLess headEq headGt tagLess tagEq tagGt)
    (by simp [orderingVariantSpecs]) enumSem br).iso
    orderingEnumToLean orderingLeanToEnum
    orderingLeanToEnum_toLean orderingEnumToLean_ofLean

/-- Direct `enumHiTyRel`-backed `HiTyRel` for `core::cmp::Ordering` (`HiTy = Ordering`). -/
def orderingHiTyRel
    (headLess headEq headGt : TupleHeadLayout)
    (tagLess tagEq tagGt : SpecMap Offset (IntType × Int))
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (_root_.MiniRust.Ty.Enum vmap dt disc size align).Wf T pc.env.prog)
    (hmap : ∀ d, vmap.get d =
      ((orderingVariantSpecs (T := T) (GF := GF) (Eff := Eff) (pc := pc)
        headLess headEq headGt tagLess tagEq tagGt).find? (fun s => s.disc == d)).map (·.toVariant))
    (hnp : NonPackedTy T (.Enum vmap dt disc size align) = true) :
    HiTyRel T GF Eff pc :=
  (enumHiTyRel
    (orderingVariantSpecs headLess headEq headGt tagLess tagEq tagGt)
    (by simp [orderingVariantSpecs]) vmap dt disc size align hwf
    (orderingVariantSpecs_nodup headLess headEq headGt tagLess tagEq tagGt)
    hmap hnp).iso
    orderingEnumToLean orderingLeanToEnum
    orderingLeanToEnum_toLean orderingEnumToLean_ofLean

/-- Layer-2 `HiTyRel` for `core::cmp::Reverse<T>` (`struct Reverse<T>(pub T)`) over an arbitrary
    `TupleSemBridge`, transported via `HiTyRel.iso` so `HiTy = H_T.HiTy` directly and all markers
    (`HiCopy`, `HiPureDrop`, `HiSend`, `HiSync`, `HiAgree`) inherit from `H_T`. -/
def reverseHiTyRelWithSem
    (H_T : HiTyRel T GF Eff pc)
    (revSem : SemTyInterp T GF pc)
    (br : TupleSemBridge pc (.cons H_T .nil) revSem) :
    HiTyRel T GF Eff pc :=
  (tupleHiTyRelWithSem (.cons H_T .nil) revSem br).iso
    (fun p => p.1) (fun x => (x, ()))
    (fun ⟨_, ()⟩ => rfl) (fun _ => rfl)

/-- Direct `structHiTyRel`-backed `HiTyRel` for `core::cmp::Reverse<T>` (`HiTy = H_T.HiTy`). -/
def reverseHiTyRel
    (H_T : HiTyRel T GF Eff pc)
    (sizedFields : List (Offset × _root_.MiniRust.Ty)) (head : TupleHeadLayout)
    (hwf : (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = [H_T.semInterp.resolvedTy.ty])
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) :
    HiTyRel T GF Eff pc :=
  (structHiTyRel (.cons H_T .nil) sizedFields head hwf htys hnp).iso
    (fun p => p.1) (fun x => (x, ()))
    (fun ⟨_, ()⟩ => rfl) (fun _ => rfl)

@[simp] theorem reverseHiTyRel_HiTy
    (H_T : HiTyRel T GF Eff pc)
    (sizedFields : List (Offset × _root_.MiniRust.Ty)) (head : TupleHeadLayout)
    (hwf : (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = [H_T.semInterp.resolvedTy.ty])
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) :
    (reverseHiTyRel H_T sizedFields head hwf htys hnp).HiTy = H_T.HiTy := rfl

end OrderingAndReverseHiRel

end OrderingAndTraitDicts

/-! ## Section 3: Shared-Borrow Call Engines & `Reverse` / Tuple / `Option::is_some` `ExternFunCharon`s -/

section ReverseAndTupleExternSpecs

/-! ### 3.1 `evalHiCarrier` Equations for 2- & 3-Tuples -/

theorem evalHiCarrier_tuple2 {Eff : _root_.ITree.Effect.{0}} (krate : Crate) (fd : FunDecl)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (τ₀ τ₁ : SymTy) (adtMap : AdtCarrierMap) (fuel : Nat) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.tuple [τ₀, τ₁]) adtMap fuel =
      (evalHiCarrier krate fd tyCarriers constVals dicts τ₀ adtMap fuel ×
       evalHiCarrier krate fd tyCarriers constVals dicts τ₁ adtMap fuel) := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
  simp [List.attach_cons, List.attach_nil, rightProdType]

theorem evalHiCarrier_tuple3 {Eff : _root_.ITree.Effect.{0}} (krate : Crate) (fd : FunDecl)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (τ₀ τ₁ τ₂ : SymTy) (adtMap : AdtCarrierMap) (fuel : Nat) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.tuple [τ₀, τ₁, τ₂]) adtMap fuel =
      (evalHiCarrier krate fd tyCarriers constVals dicts τ₀ adtMap fuel ×
       evalHiCarrier krate fd tyCarriers constVals dicts τ₁ adtMap fuel ×
       evalHiCarrier krate fd tyCarriers constVals dicts τ₂ adtMap fuel) := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
  simp [List.attach_cons, List.attach_nil, rightProdType]

theorem evalHiCarrier_tuple2_typeVars {Eff : _root_.ITree.Effect.{0}} (krate : Crate) (fd : FunDecl)
    (hnt : 1 < fd.generics.numTypes) (adtMap : AdtCarrierMap)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    (layouts : Fin fd.generics.numTypes → RustLayout)
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.tuple [.typeVar 0, .typeVar 1]) adtMap 64 =
      (tyCarriers ⟨0, Nat.lt_trans Nat.zero_lt_one hnt⟩ × tyCarriers ⟨1, hnt⟩) := by
  have h0 : 0 < fd.generics.numTypes := Nat.lt_trans Nat.zero_lt_one hnt
  rw [evalHiCarrier_tuple2]
  have e0 : evalHiCarrier krate fd tyCarriers constVals dicts (.typeVar 0) adtMap 64 = tyCarriers ⟨0, h0⟩ := by
    simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [h0]
  have e1 : evalHiCarrier krate fd tyCarriers constVals dicts (.typeVar 1) adtMap 64 = tyCarriers ⟨1, hnt⟩ := by
    simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [hnt]
  rw [e0, e1]

theorem evalHiCarrier_tuple3_typeVars {Eff : _root_.ITree.Effect.{0}} (krate : Crate) (fd : FunDecl)
    (hnt : 2 < fd.generics.numTypes) (adtMap : AdtCarrierMap)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    (layouts : Fin fd.generics.numTypes → RustLayout)
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.tuple [.typeVar 0, .typeVar 1, .typeVar 2]) adtMap 64 =
      (tyCarriers ⟨0, by omega⟩ × tyCarriers ⟨1, by omega⟩ × tyCarriers ⟨2, hnt⟩) := by
  have h0 : 0 < fd.generics.numTypes := by omega
  have h1 : 1 < fd.generics.numTypes := by omega
  rw [evalHiCarrier_tuple3]
  have e0 : evalHiCarrier krate fd tyCarriers constVals dicts (.typeVar 0) adtMap 64 = tyCarriers ⟨0, h0⟩ := by
    simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [h0]
  have e1 : evalHiCarrier krate fd tyCarriers constVals dicts (.typeVar 1) adtMap 64 = tyCarriers ⟨1, h1⟩ := by
    simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [h1]
  have e2 : evalHiCarrier krate fd tyCarriers constVals dicts (.typeVar 2) adtMap 64 = tyCarriers ⟨2, hnt⟩ := by
    simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [hnt]
  rw [e0, e1, e2]

/-! ### 3.2 1- & 2-Shared-Borrow `OwnCallArgs` / `ShrReturnWands` & `aeneasPolyFnSpec` Bridges -/

section SharedBorrowCallEngines

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem cnc_ownCallArgs_1_shr {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) (γt : LLBCThreadId)
    (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (ρ : RegionVar) (selfTy : SymTy) (hsigIn : info.sig.inputs = [.ref ρ selfTy .Shared])
    (hnb : selfTy.hasBorrows = false) {H_s : HiTyRel T GF Eff pc}
    (hres : env.resolve? selfTy = some H_s) :
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF}
      ∃ (b : ShrPlaceBind T GF Eff pc) (hH : b.H_in = H_s),
        ⌜args = [(.Ptr b.place.ptr, .Ptr (.Ref .Immutable H_s.semInterp.resolvedTy.pointee))] ∧
          binds.shrBinds ρ = [b] ∧ binds.compoundShrBinds ρ = [] ∧ b.place.aligned = true ∧
          bridge.rel selfTy H_s hres
            (cast (ctx.carrier_ref ρ selfTy .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args))
            (hH ▸ b.a_hi)⌝ ∗
        (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗
        PlaceInboundsFor b.H_in b.place := by
  unfold OwnCallArgs; dsimp only
  let a₀ : ctx.carrier (.ref ρ selfTy .Shared) := cast (by rw [hsigIn]; rfl) binds.a_args
  rw [mem_popCallValListBindsVal_singleton_eq ctx opaqueSpec γt hsigIn binds.a_args binds.toCursor,
      mem_unpackRightProd_singleton ctx hsigIn binds.a_args,
      mem_ownCallValListCore_singleton_eq env ctx bridge opaqueSpec γt (.ref ρ selfTy .Shared) hsigIn a₀ args binds.toCursor]
  have hpop_eq : popCallValBindsVal ctx opaqueSpec γt false (.ref ρ selfTy .Shared) a₀ binds.toCursor =
      let (ob, cur₁) := popCallShrBind binds.toCursor ρ; (ob.isSome, cur₁) := by
    rw [popCallValBindsVal.eq_def]; simp [SymTy.hasBorrows, hnb]
  rw [hpop_eq]
  cases hpop : popCallShrBind binds.toCursor ρ with
  | mk ob cur₁ =>
    cases ob with
    | none => dsimp only; iintro ⟨%⟨hbad, _⟩, _⟩; cases hbad
    | some b =>
      dsimp only
      rcases args with _ | ⟨⟨mv₀, ty₀⟩, _ | _⟩
      · rw [ownCallValListCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
      · rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq, hpop_eq, hpop]
        rw [ownCallValListCore.eq_def, ownCallValCore.eq_def]
        simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          hnb, Bool.not_false, hpop]
        split
        · rename_i hnone; rw [hres] at hnone; cases hnone
        · rename_i H' h'; have hH' : H' = H_s := by rw [hres] at h'; cases h'; rfl
          subst hH'
          iintro ⟨%⟨_, hrem⟩, ⟨%hH, %⟨hmv, hty, hal, _, _, hrel⟩, #Haddr, Hshr, #Hinb⟩, _⟩
          have hshr_eq : binds.shrBinds ρ = [b] := by
            unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
            cases hl : binds.shrBinds ρ with
            | nil => rw [hl] at hpop; cases hpop
            | cons b' tl =>
              rw [hl] at hpop; dsimp only at hpop; injection hpop with hb hcur
              have hrem_r := (hrem ρ).2.2.1; rw [← hcur] at hrem_r
              have htl : tl = [] := by simpa using hrem_r
              cases hb; subst htl; rfl
          have hcomp_eq : binds.compoundShrBinds ρ = [] := by
            have hrem_c := (hrem ρ).2.2.2.1
            unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
            cases hl : binds.shrBinds ρ <;> rw [hl] at hpop <;> cases hpop; exact hrem_c
          subst hmv hty; iexists b, hH
          isplitr; · ipureintro; exact ⟨rfl, hshr_eq, hcomp_eq, hal, hrel⟩
          iframe Haddr Hshr Hinb
      · rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq, hpop_eq, hpop]
        rw [ownCallValListCore.eq_def]; iintro ⟨_, _, %hf⟩; exact False.elim hf

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem cnc_ownCallArgs_2_shr_distinct {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) (γt : LLBCThreadId)
    (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (ρ₀ ρ₁ : RegionVar) (hρ_ne : ρ₀ ≠ ρ₁) (selfTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ₀ selfTy .Shared, .ref ρ₁ selfTy .Shared])
    (hnb : selfTy.hasBorrows = false) {H_s : HiTyRel T GF Eff pc}
    (hres : env.resolve? selfTy = some H_s) :
    let p : ctx.carrier (.ref ρ₀ selfTy .Shared) × ctx.carrier (.ref ρ₁ selfTy .Shared) :=
      cast (by rw [hsigIn]; rfl) binds.a_args
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF}
      ∃ (b₀ b₁ : ShrPlaceBind T GF Eff pc) (hH₀ : b₀.H_in = H_s) (hH₁ : b₁.H_in = H_s),
        ⌜args = [(.Ptr b₀.place.ptr, .Ptr (.Ref .Immutable H_s.semInterp.resolvedTy.pointee)),
                 (.Ptr b₁.place.ptr, .Ptr (.Ref .Immutable H_s.semInterp.resolvedTy.pointee))] ∧
          binds.shrBinds ρ₀ = [b₀] ∧ binds.compoundShrBinds ρ₀ = [] ∧ b₀.place.aligned = true ∧
          binds.shrBinds ρ₁ = [b₁] ∧ binds.compoundShrBinds ρ₁ = [] ∧ b₁.place.aligned = true ∧
          bridge.rel selfTy H_s hres (cast (ctx.carrier_ref ρ₀ selfTy .Shared) p.1) (hH₀ ▸ b₀.a_hi) ∧
          bridge.rel selfTy H_s hres (cast (ctx.carrier_ref ρ₁ selfTy .Shared) p.2) (hH₁ ▸ b₁.a_hi)⌝ ∗
        (b₀.loan ↦addr b₀.place) ∗ b₀.H_in.shrHiPlace γt b₀.q b₀.place b₀.a_hi b₀.w b₀.u ∗
        PlaceInboundsFor b₀.H_in b₀.place ∗
        (b₁.loan ↦addr b₁.place) ∗ b₁.H_in.shrHiPlace γt b₁.q b₁.place b₁.a_hi b₁.w b₁.u ∗
        PlaceInboundsFor b₁.H_in b₁.place := by
  intro p; unfold OwnCallArgs; dsimp only
  rw [mem_popCallValListBindsVal_pair_eq ctx opaqueSpec γt hsigIn binds.a_args binds.toCursor,
      mem_unpackRightProd_pair ctx hsigIn binds.a_args,
      mem_ownCallValListCore_pair_eq env ctx bridge opaqueSpec γt
        (.ref ρ₀ selfTy .Shared) (.ref ρ₁ selfTy .Shared) hsigIn p.1 p.2 args binds.toCursor]
  have hp0 : popCallValBindsVal ctx opaqueSpec γt false (.ref ρ₀ selfTy .Shared) p.1 binds.toCursor =
      let (ob, c₁) := popCallShrBind binds.toCursor ρ₀; (ob.isSome, c₁) := by
    rw [popCallValBindsVal.eq_def]; simp [SymTy.hasBorrows, hnb]
  dsimp only; rw [hp0]
  cases hpop0 : popCallShrBind binds.toCursor ρ₀ with
  | mk ob₀ cur₁ =>
    cases ob₀ with
    | none => dsimp only; iintro ⟨%⟨hbad, _⟩, _⟩; simp at hbad
    | some b₀ =>
      have hp1 : popCallValBindsVal ctx opaqueSpec γt false (.ref ρ₁ selfTy .Shared) p.2 cur₁ =
          let (ob, c₂) := popCallShrBind cur₁ ρ₁; (ob.isSome, c₂) := by
        rw [popCallValBindsVal.eq_def]; simp [SymTy.hasBorrows, hnb]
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
              hnb, Bool.not_false, hpop0, hpop1]
            split
            · rename_i hnone; rw [hres] at hnone; cases hnone
            · rename_i H' h'; have hH' : H' = H_s := by rw [hres] at h'; cases h'; rfl
              subst hH'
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

/-- Layer-2 `LFnSpec` for a 1-shared-borrow read-only method `fn(&'0 Self) -> Out`. -/
noncomputable def oneShrBorrowLFnSpec {OutL1 : Type} (H_s H_out : HiTyRel T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (q : Qp) (p_s : MrPlace) (a_hi : H_s.HiTy) (w : H_s.ShrWit) (u : LLBCVal)
    (t_out : _root_.ITree.ITree (termE ⊕ₑ Eff) OutL1)
    (relOut : OutL1 → H_out.HiTy → Prop) (Ψ : OutL1 → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p_s.ptr, .Ptr (.Ref .Immutable H_s.semInterp.resolvedTy.pointee))] ∧
      p_s.aligned = true⌝ ∗
    H_s.shrHiPlace γt q p_s a_hi w u ∗ PlaceInboundsFor H_s p_s ∗
    NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost t_out Ψ)
  Post γt rv := iprop(
    ∃ (y_l1 : OutL1) (y_hi : H_out.HiTy),
      ⌜relOut y_l1 y_hi⌝ ∗ H_out.hiOwnVal γt y_hi rv ∗
      H_s.shrHiPlace γt q p_s a_hi w u ∗ NaPool γt (↑unsyncN) ∗ Ψ y_l1)

/-- Layer-2 `LFnSpec` for a 2-shared-borrow comparison method `fn(&'0 Self, &'1 Self) -> Out`. -/
noncomputable def twoShrBorrowLFnSpec {OutL1 : Type} (H_s H_out : HiTyRel T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (q₀ : Qp) (p₀ : MrPlace) (a₀ : H_s.HiTy) (w₀ : H_s.ShrWit) (u₀ : LLBCVal)
    (q₁ : Qp) (p₁ : MrPlace) (a₁ : H_s.HiTy) (w₁ : H_s.ShrWit) (u₁ : LLBCVal)
    (t_out : _root_.ITree.ITree (termE ⊕ₑ Eff) OutL1)
    (relOut : OutL1 → H_out.HiTy → Prop) (Ψ : OutL1 → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p₀.ptr, .Ptr (.Ref .Immutable H_s.semInterp.resolvedTy.pointee)),
             (.Ptr p₁.ptr, .Ptr (.Ref .Immutable H_s.semInterp.resolvedTy.pointee))] ∧
      p₀.aligned = true ∧ p₁.aligned = true⌝ ∗
    H_s.shrHiPlace γt q₀ p₀ a₀ w₀ u₀ ∗ PlaceInboundsFor H_s p₀ ∗
    H_s.shrHiPlace γt q₁ p₁ a₁ w₁ u₁ ∗ PlaceInboundsFor H_s p₁ ∗
    NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost t_out Ψ)
  Post γt rv := iprop(
    ∃ (y_l1 : OutL1) (y_hi : H_out.HiTy),
      ⌜relOut y_l1 y_hi⌝ ∗ H_out.hiOwnVal γt y_hi rv ∗
      H_s.shrHiPlace γt q₀ p₀ a₀ w₀ u₀ ∗ H_s.shrHiPlace γt q₁ p₁ a₁ w₁ u₁ ∗
      NaPool γt (↑unsyncN) ∗ Ψ y_l1)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
noncomputable def oneShrBorrowPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (selfTy outTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ selfTy .Shared]) (hsigOut : info.sig.output = outTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (SelfCarrier OutCarrier : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar_s : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts selfTy adtMap 64 =
        SelfCarrier tyCarriers constVals layouts dicts)
    (hcar_o : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts outTy adtMap 64 =
        OutCarrier tyCarriers constVals layouts dicts)
    (fBody : ∀ tyCarriers constVals layouts dicts,
      SelfCarrier tyCarriers constVals layouts dicts →
        _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCarrier tyCarriers constVals layouts dicts)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    let x_s : SelfCarrier tyCarriers constVals layouts dicts :=
      cast (hcar_s tyCarriers constVals layouts dicts)
        (cast (by simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def])
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) param :
            evalHiCarrier krate fd tyCarriers constVals dicts (.ref ρ selfTy .Shared) adtMap 64))
    cast (by
      simp only [ReturnAndBackTuple, hinf, hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut,
        hcar_o tyCarriers constVals layouts dicts])
      (fBody tyCarriers constVals layouts dicts x_s)

theorem oneShrBorrow_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (selfTy outTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ selfTy .Shared]) (hsigOut : info.sig.output = outTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (hnb_s : selfTy.hasBorrows = false) (hnb_o : outTy.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (SelfCarrier OutCarrier : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar_s : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts selfTy adtMap 64 =
        SelfCarrier tyCarriers constVals layouts dicts)
    (hcar_o : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts outTy adtMap 64 =
        OutCarrier tyCarriers constVals layouts dicts)
    (fBody : ∀ tyCarriers constVals layouts dicts,
      SelfCarrier tyCarriers constVals layouts dicts →
        _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCarrier tyCarriers constVals layouts dicts))
    {H_s H_out : HiTyRel T GF Eff pc}
    (hres_s : hvalid.env.resolve? selfTy = some H_s)
    (hres_o : hvalid.env.resolve? outTy = some H_out)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    let SelfT := SelfCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
    let OutT := OutCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
    let hSelfEq : hvalid.ctx.carrier selfTy = SelfT := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_s _ _ _ _
    let hOutEq : hvalid.ctx.carrier outTy = OutT := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_o _ _ _ _
    (∀ (x_l1 : SelfT) (q : Qp) (p_s : MrPlace) (a_hi : H_s.HiTy) (w : H_s.ShrWit) (u : LLBCVal)
      (_ : hvalid.bridge.rel selfTy H_s hres_s (cast hSelfEq.symm x_l1) a_hi)
      (Ψ : OutT → IProp GF),
      lfn_wp pc TermPost func
        (oneShrBorrowLFnSpec H_s H_out MSpecs TermPost q p_s a_hi w u
          (fBody hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts x_l1)
          (fun y_l1 y_hi => hvalid.bridge.rel outTy H_out hres_o (cast hOutEq.symm y_l1) y_hi) Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (oneShrBorrowPolyITreeModel info hinf ρ selfTy outTy hsigIn hsigOut hnoMut
            SelfCarrier OutCarrier hcar_s hcar_o fBody)
          binds hadt opaqueSpec) := by
  intro SelfT OutT hSelfEq hOutEq; unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (cnc_ownCallArgs_1_shr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      ρ selfTy hsigIn hnb_s hres_s) $$ HownArgs with
    ⟨%b, %hH_b, %⟨hargs_eq, hshr_eq, hcomp_eq, hal_b, hrel_b⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
  subst hargs_eq
  rcases b with ⟨b_in, b_H, b_pl, b_ln, b_q, b_a, b_w, b_u⟩
  dsimp only at hH_b hal_b hrel_b ⊢; subst b_H
  let x_l1 : SelfT := cast hSelfEq (cast (hvalid.ctx.carrier_ref ρ selfTy .Shared)
    (cast (by rw [hsigIn]; rfl) binds.a_args))
  have hrel_x : hvalid.bridge.rel selfTy H_s hres_s (cast hSelfEq.symm x_l1) b_a := by
    dsimp only [x_l1]; rw [cast_cast, cast_eq]; exact hrel_b
  have hT0 : OutT =
      ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
    dsimp only [OutT]; simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, hcar_o]
  have hT_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
    unfold ReturnAndBackTuple; rw [hinf]; dsimp only
    have hc := congrFun (mem_carrier_adtMap_eq hvalid hadt) info.sig.output
    unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]
  have hx_eq :
      cast (hcar_s hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
        (cast (by simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def])
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType])
            (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
            evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
              (.ref ρ selfTy .Shared) adtMap 64)) = x_l1 := by
    dsimp only [x_l1]; apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans
      ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq hSelfEq _).symm)))))
  let Ψ_out : OutT → IProp GF := fun y => binds.Ψ (cast (hT0.trans hT_out) y)
  have hwp_eq :
      wpWith (MSpecs γt) ⊤ TermPost
        ((fun a_args =>
          cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (oneShrBorrowPolyITreeModel info hinf ρ selfTy outTy hsigIn hsigOut hnoMut
              SelfCarrier OutCarrier hcar_s hcar_o fBody
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args) binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost
        (fBody hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts x_l1) Ψ_out := by
    dsimp only [oneShrBorrowPolyITreeModel]; rw [hx_eq]
    rw [cnc_wpWith_cast_eq _ hT_out, cnc_wpWith_cast_eq _ hT0]
    congr 1; funext y; dsimp only [Ψ_out]; rw [cast_cast]
  irevert Hwp; rw [hwp_eq]; iintro Hwp
  ihave Hc := Hcore $$ %x_l1 %b_q %b_pl %b_a %b_w %b_u %hrel_x %Ψ_out
  irevert Hc; try unfold lfn_wp live_fn_wp
  iintro Hc
  iapply Hc $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs
    %([(.Ptr b_pl.ptr, .Ptr (.Ref .Immutable H_s.semInterp.resolvedTy.pointee))])
    %callee_ret_ty [] [Hshr_b Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold oneShrBorrowLFnSpec; isplitr; · ipureintro; exact ⟨rfl, hal_b⟩
      iframe Hshr_b Hinb_b Hpool_u Hwp
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold oneShrBorrowLFnSpec at Hpost
    icases Hpost with ⟨%y_l1, %y_hi, %hrel_y, Hown_out, Hshr_b', Hpool_u', Hψ⟩
    let res_val := cast (hT0.trans hT_out) y_l1
    iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hown_out Hshr_b' Hpool'] Hpts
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
            a_ret rv outTy hsigOut hnb_o hres_o y_hi (by rw [hret_eq]; exact hrel_y))
          iexact Hown_out
        · iapply (ShrReturnWands_of_noCompound binds ({} : CallBindCursor T GF Eff pc) γt
            (by rw [hact]; intro r hr; simp at hr; subst hr; exact hcomp_eq))
          rw [hact]
          iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
          rw [hshr_eq]
          iintro _; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
          iframe Haddr_b Hshr_b'
      · iexact Hpool'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
noncomputable def twoShrBorrowPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ₀ ρ₁ : RegionVar) (selfTy outTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ₀ selfTy .Shared, .ref ρ₁ selfTy .Shared])
    (hsigOut : info.sig.output = outTy) (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (SelfCarrier OutCarrier : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar_s : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts selfTy adtMap 64 =
        SelfCarrier tyCarriers constVals layouts dicts)
    (hcar_o : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts outTy adtMap 64 =
        OutCarrier tyCarriers constVals layouts dicts)
    (cmpBody : ∀ tyCarriers constVals layouts dicts,
      SelfCarrier tyCarriers constVals layouts dicts →
      SelfCarrier tyCarriers constVals layouts dicts →
        _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCarrier tyCarriers constVals layouts dicts)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    let p_raw :
        evalHiCarrier krate fd tyCarriers constVals dicts (.ref ρ₀ selfTy .Shared) adtMap 64 ×
        evalHiCarrier krate fd tyCarriers constVals dicts (.ref ρ₁ selfTy .Shared) adtMap 64 :=
      cast (by simp only [ParamTuple, hinf, hsigIn, List.map, rightProdType]) param
    let x₀ : SelfCarrier tyCarriers constVals layouts dicts :=
      cast (hcar_s tyCarriers constVals layouts dicts)
        (cast (by simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]) p_raw.1)
    let x₁ : SelfCarrier tyCarriers constVals layouts dicts :=
      cast (hcar_s tyCarriers constVals layouts dicts)
        (cast (by simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]) p_raw.2)
    cast (by
      simp only [ReturnAndBackTuple, hinf, hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut,
        hcar_o tyCarriers constVals layouts dicts])
      (cmpBody tyCarriers constVals layouts dicts x₀ x₁)

theorem twoShrBorrow_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ₀ ρ₁ : RegionVar) (hρ_ne : ρ₀ ≠ ρ₁) (selfTy outTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ₀ selfTy .Shared, .ref ρ₁ selfTy .Shared])
    (hsigOut : info.sig.output = outTy) (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ₀, ρ₁])
    (hnb_s : selfTy.hasBorrows = false) (hnb_o : outTy.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (SelfCarrier OutCarrier : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar_s : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts selfTy adtMap 64 =
        SelfCarrier tyCarriers constVals layouts dicts)
    (hcar_o : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts outTy adtMap 64 =
        OutCarrier tyCarriers constVals layouts dicts)
    (cmpBody : ∀ tyCarriers constVals layouts dicts,
      SelfCarrier tyCarriers constVals layouts dicts →
      SelfCarrier tyCarriers constVals layouts dicts →
        _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCarrier tyCarriers constVals layouts dicts))
    {H_s H_out : HiTyRel T GF Eff pc}
    (hres_s : hvalid.env.resolve? selfTy = some H_s)
    (hres_o : hvalid.env.resolve? outTy = some H_out)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    let SelfT := SelfCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
    let OutT := OutCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
    let hSelfEq : hvalid.ctx.carrier selfTy = SelfT := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_s _ _ _ _
    let hOutEq : hvalid.ctx.carrier outTy = OutT := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_o _ _ _ _
    (∀ (x₀ x₁ : SelfT)
      (q₀ : Qp) (p₀ : MrPlace) (a₀ : H_s.HiTy) (w₀ : H_s.ShrWit) (u₀ : LLBCVal)
      (q₁ : Qp) (p₁ : MrPlace) (a₁ : H_s.HiTy) (w₁ : H_s.ShrWit) (u₁ : LLBCVal)
      (_ : hvalid.bridge.rel selfTy H_s hres_s (cast hSelfEq.symm x₀) a₀)
      (_ : hvalid.bridge.rel selfTy H_s hres_s (cast hSelfEq.symm x₁) a₁)
      (Ψ : OutT → IProp GF),
      lfn_wp pc TermPost func
        (twoShrBorrowLFnSpec H_s H_out MSpecs TermPost q₀ p₀ a₀ w₀ u₀ q₁ p₁ a₁ w₁ u₁
          (cmpBody hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts x₀ x₁)
          (fun y_l1 y_hi => hvalid.bridge.rel outTy H_out hres_o (cast hOutEq.symm y_l1) y_hi) Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (twoShrBorrowPolyITreeModel info hinf ρ₀ ρ₁ selfTy outTy hsigIn hsigOut hnoMut
            SelfCarrier OutCarrier hcar_s hcar_o cmpBody)
          binds hadt opaqueSpec) := by
  intro SelfT OutT hSelfEq hOutEq; unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  let p_args : hvalid.ctx.carrier (.ref ρ₀ selfTy .Shared) × hvalid.ctx.carrier (.ref ρ₁ selfTy .Shared) :=
    cast (by rw [hsigIn]; rfl) binds.a_args
  icases (cnc_ownCallArgs_2_shr_distinct hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      ρ₀ ρ₁ hρ_ne selfTy hsigIn hnb_s hres_s) $$ HownArgs with
    ⟨%b₀, %b₁, %hH₀, %hH₁, %⟨hargs_eq, hshr₀, hcomp₀, hal₀, hshr₁, hcomp₁, hal₁, hrel₀, hrel₁⟩,
      #Haddr₀, Hshr₀, #Hinb₀, #Haddr₁, Hshr₁, #Hinb₁⟩
  subst hargs_eq
  rcases b₀ with ⟨b₀_in, b₀_H, p₀, ln₀, q₀, a₀, w₀, u₀⟩
  rcases b₁ with ⟨b₁_in, b₁_H, p₁, ln₁, q₁, a₁, w₁, u₁⟩
  dsimp only at hH₀ hH₁ hal₀ hal₁ hrel₀ hrel₁ ⊢
  subst b₀_H b₁_H
  let x₀ : SelfT := cast hSelfEq (cast (hvalid.ctx.carrier_ref ρ₀ selfTy .Shared) p_args.1)
  let x₁ : SelfT := cast hSelfEq (cast (hvalid.ctx.carrier_ref ρ₁ selfTy .Shared) p_args.2)
  have hrel_x₀ : hvalid.bridge.rel selfTy H_s hres_s (cast hSelfEq.symm x₀) a₀ := by
    dsimp only [x₀]; rw [cast_cast, cast_eq]; exact hrel₀
  have hrel_x₁ : hvalid.bridge.rel selfTy H_s hres_s (cast hSelfEq.symm x₁) a₁ := by
    dsimp only [x₁]; rw [cast_cast, cast_eq]; exact hrel₁
  have hT0 : OutT =
      ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
    dsimp only [OutT]; simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, hcar_o]
  have hT_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
    unfold ReturnAndBackTuple; rw [hinf]; dsimp only
    have hc := congrFun (mem_carrier_adtMap_eq hvalid hadt) info.sig.output
    unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]
  have hp_eq :
      let p_raw :
          evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ₀ selfTy .Shared) adtMap 64 ×
          evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ₁ selfTy .Shared) adtMap 64 :=
        cast (by simp only [ParamTuple, hinf, hsigIn, List.map, rightProdType])
          (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      cast (hcar_s hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
        (cast (by simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]) p_raw.1) = x₀ ∧
      cast (hcar_s hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
        (cast (by simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]) p_raw.2) = x₁ := by
    dsimp only [x₀, x₁, p_args]
    have hA : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ₀ selfTy .Shared) adtMap 64 =
        hvalid.ctx.carrier (.ref ρ₀ selfTy .Shared) := by unfold PolyTyCtx.carrier; rw [hadt]
    have hB : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ₁ selfTy .Shared) adtMap 64 =
        hvalid.ctx.carrier (.ref ρ₁ selfTy .Shared) := by unfold PolyTyCtx.carrier; rw [hadt]
    have hP1 : rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
        (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ₀ selfTy .Shared) adtMap 64 ×
         evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ₁ selfTy .Shared) adtMap 64) := by
      rw [hsigIn]; dsimp only [List.map, rightProdType]; rw [hA, hB]
    have hP2 : rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
        (hvalid.ctx.carrier (.ref ρ₀ selfTy .Shared) × hvalid.ctx.carrier (.ref ρ₁ selfTy .Shared)) := by
      rw [hsigIn]; rfl
    have hpair := mem_cast_prod_compat hP1 hP2 hA hB binds.a_args
    have hrw_raw :
        (cast (by simp only [ParamTuple, hinf, hsigIn, List.map, rightProdType])
          (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
          evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ₀ selfTy .Shared) adtMap 64 ×
          evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ₁ selfTy .Shared) adtMap 64) =
        cast hP1 binds.a_args := by rw [cast_cast]
    rw [hrw_raw]; constructor
    · apply eq_of_heq
      exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq hA _).symm.trans
        ((heq_of_eq hpair.1).trans ((cast_heq _ _).symm.trans (cast_heq hSelfEq _).symm))))
    · apply eq_of_heq
      exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq hB _).symm.trans
        ((heq_of_eq hpair.2).trans ((cast_heq _ _).symm.trans (cast_heq hSelfEq _).symm))))
  let Ψ_out : OutT → IProp GF := fun y => binds.Ψ (cast (hT0.trans hT_out) y)
  have hwp_eq :
      wpWith (MSpecs γt) ⊤ TermPost
        ((fun a_args =>
          cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (twoShrBorrowPolyITreeModel info hinf ρ₀ ρ₁ selfTy outTy hsigIn hsigOut hnoMut
              SelfCarrier OutCarrier hcar_s hcar_o cmpBody
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args) binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost
        (cmpBody hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts x₀ x₁) Ψ_out := by
    dsimp only [twoShrBorrowPolyITreeModel]; rw [hp_eq.1, hp_eq.2]
    rw [cnc_wpWith_cast_eq _ hT_out, cnc_wpWith_cast_eq _ hT0]
    congr 1; funext y; dsimp only [Ψ_out]; rw [cast_cast]
  irevert Hwp; rw [hwp_eq]; iintro Hwp
  ihave Hc := Hcore $$ %x₀ %x₁ %q₀ %p₀ %a₀ %w₀ %u₀ %q₁ %p₁ %a₁ %w₁ %u₁ %hrel_x₀ %hrel_x₁ %Ψ_out
  irevert Hc; try unfold lfn_wp live_fn_wp
  iintro Hc
  iapply Hc $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs
    %([(.Ptr p₀.ptr, .Ptr (.Ref .Immutable H_s.semInterp.resolvedTy.pointee)),
       (.Ptr p₁.ptr, .Ptr (.Ref .Immutable H_s.semInterp.resolvedTy.pointee))])
    %callee_ret_ty [] [Hshr₀ Hshr₁ Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold twoShrBorrowLFnSpec; isplitr; · ipureintro; exact ⟨rfl, hal₀, hal₁⟩
      iframe Hshr₀ Hinb₀ Hshr₁ Hinb₁ Hpool_u Hwp
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold twoShrBorrowLFnSpec at Hpost
    icases Hpost with ⟨%y_l1, %y_hi, %hrel_y, Hown_out, Hshr₀', Hshr₁', Hpool_u', Hψ⟩
    let res_val := cast (hT0.trans hT_out) y_l1
    iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hown_out Hshr₀' Hshr₁' Hpool'] Hpts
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
            a_ret rv outTy hsigOut hnb_o hres_o y_hi (by rw [hret_eq]; exact hrel_y))
          iexact Hown_out
        · iapply (ShrReturnWands_of_noCompound binds ({} : CallBindCursor T GF Eff pc) γt
            (by rw [hact]; intro r hr; simp at hr; rcases hr with rfl | rfl; exact hcomp₀; exact hcomp₁))
          rw [hact, BigSepL.bigSepL_cons.to_eq]
          isplitl [Hshr₀']
          · rw [hshr₀]; iintro _; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
            iframe Haddr₀ Hshr₀'
          · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
            rw [hshr₁]; iintro _; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
            iframe Haddr₁ Hshr₁'
      · iexact Hpool'

end SharedBorrowCallEngines

/-! ### 3.3 Crate-Parametric `ExternFunCharon` Builders (`Option::is_some`, `Reverse<T>`, 2- & 3-Tuples) -/

section CmpExternBuilders

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

/-- Projection-only `ValidHiInst` resolution witness for a method `(Self, Out)` pair. -/
structure TwoTyInstResolved {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (selfTy outTy : SymTy)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) : Type 2 where
  H_self    : HiTyRel X86_64 GF Eff pc
  H_out     : HiTyRel X86_64 GF Eff pc
  hres_self : hvalid.env.resolve? selfTy = some H_self
  hres_out  : hvalid.env.resolve? outTy = some H_out

/-- Generic `ExternFunCharon` packager for any 2-shared-borrow comparison method
    `fn(&'ρ₀ Self, &'ρ₁ Self) -> Out` (`ρ₀ ≠ ρ₁`). -/
noncomputable def mkTwoShrBorrowExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ₀ ρ₁ : RegionVar) (hρ_ne : ρ₀ ≠ ρ₁) (selfTy outTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ₀ selfTy .Shared, .ref ρ₁ selfTy .Shared])
    (hsigOut : info.sig.output = outTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ₀, ρ₁])
    (hnb_s : selfTy.hasBorrows = false) (hnb_o : outTy.hasBorrows = false)
    (SelfCarrier OutCarrier : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar_s : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts selfTy adtMap 64 =
        SelfCarrier tyCarriers constVals layouts dicts)
    (hcar_o : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts outTy adtMap 64 =
        OutCarrier tyCarriers constVals layouts dicts)
    (cmpBody : ∀ tyCarriers constVals layouts dicts,
      SelfCarrier tyCarriers constVals layouts dicts →
      SelfCarrier tyCarriers constVals layouts dicts →
        _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCarrier tyCarriers constVals layouts dicts))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : TwoTyInstResolved selfTy outTy hvalid),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (x₀ x₁ : SelfCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
            (q₀ : Qp) (p₀ : MrPlace) (a₀ : rw.H_self.HiTy) (w₀ : rw.H_self.ShrWit) (u₀ : LLBCVal)
            (q₁ : Qp) (p₁ : MrPlace) (a₁ : rw.H_self.HiTy) (w₁ : rw.H_self.ShrWit) (u₁ : LLBCVal)
            (_ : hvalid.bridge.rel selfTy rw.H_self rw.hres_self
              (cast (by unfold PolyTyCtx.carrier; rw [hadt]; exact (hcar_s _ _ _ _).symm) x₀) a₀)
            (_ : hvalid.bridge.rel selfTy rw.H_self rw.hres_self
              (cast (by unfold PolyTyCtx.carrier; rw [hadt]; exact (hcar_s _ _ _ _).symm) x₁) a₁)
            (Ψ : OutCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts → IProp GF),
            lfn_wp pc TermPost mfn
              (twoShrBorrowLFnSpec rw.H_self rw.H_out MSpecs TermPost
                q₀ p₀ a₀ w₀ u₀ q₁ p₁ a₁ w₁ u₁
                (cmpBody hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts x₀ x₁)
                (fun y_l1 y_hi => hvalid.bridge.rel outTy rw.H_out rw.hres_out
                  (cast (by unfold PolyTyCtx.carrier; rw [hadt]; exact (hcar_o _ _ _ _).symm) y_l1) y_hi) Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (_ : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        TwoTyInstResolved selfTy outTy hvalid) :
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
  fModel    := twoShrBorrowPolyITreeModel info hinf ρ₀ ρ₁ selfTy outTy hsigIn hsigOut hnoMut
    SelfCarrier OutCarrier hcar_s hcar_o cmpBody
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (twoShrBorrow_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      ρ₀ ρ₁ hρ_ne selfTy outTy hsigIn hsigOut hnoMut hact hnb_s hnb_o hadt
      SelfCarrier OutCarrier hcar_s hcar_o cmpBody rw.hres_self rw.hres_out binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-- Layer-1 `ITree` model for `Option<T>::is_some(&self) -> bool` (`Aoc2024Day18`). -/
def option_is_some_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} (o : Option α) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) Bool :=
  Pure.pure o.isSome

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
noncomputable def optionIsSomePolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (optTy : SymTy) (hsigIn : info.sig.inputs = [.ref ρ optTy .Shared])
    (hsigOut : info.sig.output = .scalar .Bool)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hnt : 0 < fd.generics.numTypes)
    (OptCar : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout), TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (toOption : ∀ tyCarriers constVals layouts dicts, OptCar tyCarriers constVals layouts dicts → Option (tyCarriers ⟨0, hnt⟩))
    (hopt_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts optTy adtMap 64 = OptCar tyCarriers constVals layouts dicts) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  oneShrBorrowPolyITreeModel info hinf ρ optTy (.scalar .Bool) hsigIn hsigOut hnoMut
    OptCar (fun _ _ _ _ => Bool)
    hopt_car (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def])
    (fun tyC cV lay d o => option_is_some_itree (Eff := Eff) (toOption tyC cV lay d o))

/-- Package `core::option::Option<T>::is_some(&'0 Option<T>) -> bool` (`Aoc2024Day18`) as a
    carrier-parametric `ExternFunCharon` (`OptCar := fun tyC _ _ _ => CrateOptionCarrier (tyC ⟨0, hnt⟩)`,
    `toOption := fun _ _ _ _ => crateOptionToOption` closes `hopt_car` by `rfl` on `mkCrateAdtCarrierMap`, `[P1-B148-2]`). -/
noncomputable def mkOptionIsSomeExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (optTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ optTy .Shared]) (hsigOut : info.sig.output = .scalar .Bool)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (hopt_nobor : optTy.hasBorrows = false) (hnt : 0 < fd.generics.numTypes)
    (OptCar : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout), TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (toOption : ∀ tyCarriers constVals layouts dicts, OptCar tyCarriers constVals layouts dicts → Option (tyCarriers ⟨0, hnt⟩))
    (hopt_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts optTy adtMap 64 = OptCar tyCarriers constVals layouts dicts)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function) (H_opt : HiTyRel X86_64 GF Eff pc)
          (hres_opt : hvalid.env.resolve? optTy = some H_opt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (o_l1 : OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
            (q : Qp) (p_s : MrPlace) (a_hi : H_opt.HiTy) (w : H_opt.ShrWit) (u : LLBCVal)
            (_ : hvalid.bridge.rel optTy H_opt hres_opt
              (cast (by unfold PolyTyCtx.carrier; rw [hadt, hopt_car]) o_l1) a_hi)
            (Ψ : Bool → IProp GF),
            lfn_wp pc TermPost mfn
              (oneShrBorrowLFnSpec H_opt (boolHiTyRel pc) MSpecs TermPost q p_s a_hi w u
                (option_is_some_itree (Eff := Eff)
                  (toOption hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts o_l1))
                (fun y_l1 y_hi => hvalid.bridge.rel (.scalar .Bool) (boolHiTyRel pc)
                  (by dsimp only [HiTypeEnv.resolve?]; rw [resolveSymHiTyRel?_bool])
                  (cast (hvalid.ctx.carrier_bool).symm y_l1) y_hi) Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (_ : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        Σ' H_opt : HiTyRel X86_64 GF Eff pc, hvalid.env.resolve? optTy = some H_opt) :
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
  fModel    := optionIsSomePolyITreeModel info hinf ρ optTy hsigIn hsigOut hnoMut hnt OptCar toOption hopt_car
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_opt, hres_opt⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    have hres_bool : hvalid.env.resolve? (.scalar .Bool) = some (boolHiTyRel pc) := by
      dsimp only [HiTypeEnv.resolve?]; rw [resolveSymHiTyRel?_bool]
    unfold optionIsSomePolyITreeModel
    iapply (oneShrBorrow_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      ρ optTy (.scalar .Bool) hsigIn hsigOut hnoMut hact hopt_nobor (by simp [SymTy.hasBorrows]) hadt
      OptCar (fun _ _ _ _ => Bool)
      hopt_car (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def])
      (fun tyC cV lay d o => option_is_some_itree (Eff := Eff) (toOption tyC cV lay d o))
      hres_opt hres_bool binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %H_opt %hres_opt []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

section NineComparisonSpecs

variable (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
  (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
  (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
  (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
  (adtMap : AdtCarrierMap) (aliasFuel : Nat) (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel)
  (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
  (ρ₀ ρ₁ : RegionVar) (hρ_ne : ρ₀ ≠ ρ₁)

/-- Reusable per-instantiation `lfn_wp` obligation for a 2-shared-borrow comparison `ExternFunCharon`. -/
def TwoShrBorrowCoreObligation (selfTy outTy : SymTy)
    (SelfCarrier OutCarrier : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar_s : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts selfTy adtMap 64 =
        SelfCarrier tyCarriers constVals layouts dicts)
    (hcar_o : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts outTy adtMap 64 =
        OutCarrier tyCarriers constVals layouts dicts)
    (cmpBody : ∀ tyCarriers constVals layouts dicts,
      SelfCarrier tyCarriers constVals layouts dicts →
      SelfCarrier tyCarriers constVals layouts dicts →
        _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCarrier tyCarriers constVals layouts dicts)) : Prop :=
  sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
    ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
      (fnName : FnName) (mfn : MiniRust.Function) (rw : TwoTyInstResolved selfTy outTy hvalid),
      ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
        pc.env.prog.functions.get fnName = some mfn⌝ -∗
      ∀ (x₀ x₁ : SelfCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
        (q₀ : Qp) (p₀ : MrPlace) (a₀ : rw.H_self.HiTy) (w₀ : rw.H_self.ShrWit) (u₀ : LLBCVal)
        (q₁ : Qp) (p₁ : MrPlace) (a₁ : rw.H_self.HiTy) (w₁ : rw.H_self.ShrWit) (u₁ : LLBCVal)
        (_ : hvalid.bridge.rel selfTy rw.H_self rw.hres_self
          (cast (by unfold PolyTyCtx.carrier; rw [hadt]; exact (hcar_s _ _ _ _).symm) x₀) a₀)
        (_ : hvalid.bridge.rel selfTy rw.H_self rw.hres_self
          (cast (by unfold PolyTyCtx.carrier; rw [hadt]; exact (hcar_s _ _ _ _).symm) x₁) a₁)
        (Ψ : OutCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts → IProp GF),
        lfn_wp pc TermPost mfn
          (twoShrBorrowLFnSpec rw.H_self rw.H_out MSpecs TermPost q₀ p₀ a₀ w₀ u₀ q₁ p₁ a₁ w₁ u₁
            (cmpBody hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts x₀ x₁)
            (fun y_l1 y_hi => hvalid.bridge.rel outTy rw.H_out rw.hres_out
              (cast (by unfold PolyTyCtx.carrier; rw [hadt]; exact (hcar_o _ _ _ _).symm) y_l1) y_hi) Ψ)

/-- Reusable type-resolution witness family for a 2-shared-borrow comparison `ExternFunCharon`. -/
def TwoShrBorrowResolvedObligation (selfTy outTy : SymTy) : Type 2 :=
  ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (_ : fnEnv.instValid hvalid) (_ : hvalid.ctx.adtMap = adtMap)
    (fnName : FnName) (mfn : MiniRust.Function),
    tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
    pc.env.prog.functions.get fnName = some mfn →
    TwoTyInstResolved selfTy outTy hvalid

private theorem lt0_of_lt1 {n : Nat} (h : 1 < n) : 0 < n := Nat.lt_trans Nat.zero_lt_one h
private theorem lt1_of_lt2 {n : Nat} (h : 2 < n) : 1 < n := Nat.lt_trans (Nat.lt_succ_self 1) h
private theorem lt0_of_lt2 {n : Nat} (h : 2 < n) : 0 < n := lt0_of_lt1 (lt1_of_lt2 h)

private theorem evalHiCarrier_bool_eq {Eff : _root_.ITree.Effect.{0}}
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    (layouts : Fin fd.generics.numTypes → RustLayout)
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.scalar .Bool) adtMap 64 = Bool := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]

/-- 1. `<core::cmp::Reverse<T> as PartialEq>::eq` (`Aoc2024Day09`, default clause `1`, `[P3-B148-1]`). -/
noncomputable def mkReversePartialEqExternFunCharon (revTy : SymTy) (hnt : 0 < fd.generics.numTypes)
    (hsigIn : info.sig.inputs = [.ref ρ₀ revTy .Shared, .ref ρ₁ revTy .Shared]) (hsigOut : info.sig.output = .scalar .Bool)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ₀, ρ₁]) (hnb : revTy.hasBorrows = false)
    (hcar_rev : ∀ tyC cV lay (d : TraitDictTuple Eff krate fd tyC cV lay), evalHiCarrier krate fd tyC cV d revTy adtMap 64 = tyC ⟨0, hnt⟩)
    (extractEq : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CorePartialEqMethods Eff (tyC ⟨0, hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CorePartialEqMethods Eff (tyC ⟨0, hnt⟩)) default 1 dicts)
    (hCore : TwoShrBorrowCoreObligation sglob tbl TermPost MSpecs krate fnEnv funId fd adtMap aliasFuel l1Env
      revTy (.scalar .Bool) (fun tyC _ _ _ => tyC ⟨0, hnt⟩) (fun _ _ _ _ => Bool) hcar_rev (evalHiCarrier_bool_eq krate fd adtMap)
      (fun tyC cV lay d a b => reverse_eq_itree (extractEq tyC cV lay d) a b))
    (hResolved : TwoShrBorrowResolvedObligation tbl krate fnEnv funId fd adtMap aliasFuel l1Env revTy (.scalar .Bool)) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkTwoShrBorrowExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind adtMap aliasFuel l1Env
    info hinf ρ₀ ρ₁ hρ_ne revTy (.scalar .Bool) hsigIn hsigOut hnoMut hact hnb (by simp [SymTy.hasBorrows])
    (fun tyC _ _ _ => tyC ⟨0, hnt⟩) (fun _ _ _ _ => Bool) hcar_rev (evalHiCarrier_bool_eq krate fd adtMap)
    (fun tyC cV lay d a b => reverse_eq_itree (extractEq tyC cV lay d) a b) hCore hResolved

/-- 2. `<core::cmp::Reverse<T> as PartialOrd>::partial_cmp` (`Aoc2024Day09`, `OptOrdCar`-parametric, clause `1`). -/
noncomputable def mkReversePartialOrdExternFunCharon (revTy optOrdTy : SymTy) (hnt : 0 < fd.generics.numTypes)
    (hsigIn : info.sig.inputs = [.ref ρ₀ revTy .Shared, .ref ρ₁ revTy .Shared]) (hsigOut : info.sig.output = optOrdTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ₀, ρ₁])
    (hnb_r : revTy.hasBorrows = false) (hnb_o : optOrdTy.hasBorrows = false)
    (OptOrdCar : Type) (ofOptOrd : Option Ordering → OptOrdCar)
    (hcar_rev : ∀ tyC cV lay (d : TraitDictTuple Eff krate fd tyC cV lay), evalHiCarrier krate fd tyC cV d revTy adtMap 64 = tyC ⟨0, hnt⟩)
    (hcar_opt : ∀ tyC cV lay (d : TraitDictTuple Eff krate fd tyC cV lay), evalHiCarrier krate fd tyC cV d optOrdTy adtMap 64 = OptOrdCar)
    (extractPO : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CorePartialOrdMethods Eff (tyC ⟨0, hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CorePartialOrdMethods Eff (tyC ⟨0, hnt⟩)) default 1 dicts)
    (hCore : TwoShrBorrowCoreObligation sglob tbl TermPost MSpecs krate fnEnv funId fd adtMap aliasFuel l1Env
      revTy optOrdTy (fun tyC _ _ _ => tyC ⟨0, hnt⟩) (fun _ _ _ _ => OptOrdCar) hcar_rev hcar_opt
      (fun tyC cV lay d a b => reverse_partial_cmp_itree (extractPO tyC cV lay d) a b >>= fun r => Pure.pure (ofOptOrd r)))
    (hResolved : TwoShrBorrowResolvedObligation tbl krate fnEnv funId fd adtMap aliasFuel l1Env revTy optOrdTy) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkTwoShrBorrowExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind adtMap aliasFuel l1Env
    info hinf ρ₀ ρ₁ hρ_ne revTy optOrdTy hsigIn hsigOut hnoMut hact hnb_r hnb_o
    (fun tyC _ _ _ => tyC ⟨0, hnt⟩) (fun _ _ _ _ => OptOrdCar) hcar_rev hcar_opt
    (fun tyC cV lay d a b => reverse_partial_cmp_itree (extractPO tyC cV lay d) a b >>= fun r => Pure.pure (ofOptOrd r))
    hCore hResolved

/-- 3. `<core::cmp::Reverse<T> as Ord>::cmp` (`Aoc2024Day09`, `OrdCar`-parametric, clause `1`). -/
noncomputable def mkReverseOrdExternFunCharon (revTy ordTy : SymTy) (hnt : 0 < fd.generics.numTypes)
    (hsigIn : info.sig.inputs = [.ref ρ₀ revTy .Shared, .ref ρ₁ revTy .Shared]) (hsigOut : info.sig.output = ordTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ₀, ρ₁])
    (hnb_r : revTy.hasBorrows = false) (hnb_o : ordTy.hasBorrows = false)
    (OrdCar : Type) (ofOrd : Ordering → OrdCar)
    (hcar_rev : ∀ tyC cV lay (d : TraitDictTuple Eff krate fd tyC cV lay), evalHiCarrier krate fd tyC cV d revTy adtMap 64 = tyC ⟨0, hnt⟩)
    (hcar_ord : ∀ tyC cV lay (d : TraitDictTuple Eff krate fd tyC cV lay), evalHiCarrier krate fd tyC cV d ordTy adtMap 64 = OrdCar)
    (extractOrd : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CoreOrdMethods Eff (tyC ⟨0, hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CoreOrdMethods Eff (tyC ⟨0, hnt⟩)) default 1 dicts)
    (hCore : TwoShrBorrowCoreObligation sglob tbl TermPost MSpecs krate fnEnv funId fd adtMap aliasFuel l1Env
      revTy ordTy (fun tyC _ _ _ => tyC ⟨0, hnt⟩) (fun _ _ _ _ => OrdCar) hcar_rev hcar_ord
      (fun tyC cV lay d a b => reverse_cmp_itree (extractOrd tyC cV lay d) a b >>= fun r => Pure.pure (ofOrd r)))
    (hResolved : TwoShrBorrowResolvedObligation tbl krate fnEnv funId fd adtMap aliasFuel l1Env revTy ordTy) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkTwoShrBorrowExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind adtMap aliasFuel l1Env
    info hinf ρ₀ ρ₁ hρ_ne revTy ordTy hsigIn hsigOut hnoMut hact hnb_r hnb_o
    (fun tyC _ _ _ => tyC ⟨0, hnt⟩) (fun _ _ _ _ => OrdCar) hcar_rev hcar_ord
    (fun tyC cV lay d a b => reverse_cmp_itree (extractOrd tyC cV lay d) a b >>= fun r => Pure.pure (ofOrd r))
    hCore hResolved

/-- 4. `<(U, T) as PartialEq>::eq` (`Aoc2024Day11`, default clauses `2, 3`, `[P3-B148-1]`). -/
noncomputable def mkTuple2PartialEqExternFunCharon (hnt : 1 < fd.generics.numTypes)
    (hsigIn : info.sig.inputs = [.ref ρ₀ (.tuple [.typeVar 0, .typeVar 1]) .Shared, .ref ρ₁ (.tuple [.typeVar 0, .typeVar 1]) .Shared])
    (hsigOut : info.sig.output = .scalar .Bool)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ₀, ρ₁])
    (extractEq0 : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CorePartialEqMethods Eff (tyC ⟨0, lt0_of_lt1 hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CorePartialEqMethods Eff (tyC ⟨0, lt0_of_lt1 hnt⟩)) default 2 dicts)
    (extractEq1 : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CorePartialEqMethods Eff (tyC ⟨1, hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CorePartialEqMethods Eff (tyC ⟨1, hnt⟩)) default 3 dicts)
    (hCore : TwoShrBorrowCoreObligation sglob tbl TermPost MSpecs krate fnEnv funId fd adtMap aliasFuel l1Env
      (.tuple [.typeVar 0, .typeVar 1]) (.scalar .Bool)
      (fun tyC _ _ _ => tyC ⟨0, lt0_of_lt1 hnt⟩ × tyC ⟨1, hnt⟩) (fun _ _ _ _ => Bool)
      (evalHiCarrier_tuple2_typeVars krate fd hnt adtMap) (evalHiCarrier_bool_eq krate fd adtMap)
      (fun tyC cV lay d a b => pair_eq_itree (extractEq0 tyC cV lay d) (extractEq1 tyC cV lay d) a b))
    (hResolved : TwoShrBorrowResolvedObligation tbl krate fnEnv funId fd adtMap aliasFuel l1Env (.tuple [.typeVar 0, .typeVar 1]) (.scalar .Bool)) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkTwoShrBorrowExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind adtMap aliasFuel l1Env
    info hinf ρ₀ ρ₁ hρ_ne (.tuple [.typeVar 0, .typeVar 1]) (.scalar .Bool)
    hsigIn hsigOut hnoMut hact (by simp [SymTy.hasBorrows]) (by simp [SymTy.hasBorrows])
    (fun tyC _ _ _ => tyC ⟨0, lt0_of_lt1 hnt⟩ × tyC ⟨1, hnt⟩) (fun _ _ _ _ => Bool)
    (evalHiCarrier_tuple2_typeVars krate fd hnt adtMap) (evalHiCarrier_bool_eq krate fd adtMap)
    (fun tyC cV lay d a b => pair_eq_itree (extractEq0 tyC cV lay d) (extractEq1 tyC cV lay d) a b) hCore hResolved

/-- 5. `<(U, T) as PartialOrd>::partial_cmp` (`OptOrdCar`-parametric, default clauses `2, 3`). -/
noncomputable def mkTuple2PartialOrdExternFunCharon (optOrdTy : SymTy) (hnt : 1 < fd.generics.numTypes)
    (hsigIn : info.sig.inputs = [.ref ρ₀ (.tuple [.typeVar 0, .typeVar 1]) .Shared, .ref ρ₁ (.tuple [.typeVar 0, .typeVar 1]) .Shared])
    (hsigOut : info.sig.output = optOrdTy) (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ₀, ρ₁]) (hnb_o : optOrdTy.hasBorrows = false)
    (OptOrdCar : Type) (ofOptOrd : Option Ordering → OptOrdCar)
    (hcar_opt : ∀ tyC cV lay (d : TraitDictTuple Eff krate fd tyC cV lay), evalHiCarrier krate fd tyC cV d optOrdTy adtMap 64 = OptOrdCar)
    (extractPO0 : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CorePartialOrdMethods Eff (tyC ⟨0, lt0_of_lt1 hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CorePartialOrdMethods Eff (tyC ⟨0, lt0_of_lt1 hnt⟩)) default 2 dicts)
    (extractPO1 : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CorePartialOrdMethods Eff (tyC ⟨1, hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CorePartialOrdMethods Eff (tyC ⟨1, hnt⟩)) default 3 dicts)
    (hCore : TwoShrBorrowCoreObligation sglob tbl TermPost MSpecs krate fnEnv funId fd adtMap aliasFuel l1Env
      (.tuple [.typeVar 0, .typeVar 1]) optOrdTy
      (fun tyC _ _ _ => tyC ⟨0, lt0_of_lt1 hnt⟩ × tyC ⟨1, hnt⟩) (fun _ _ _ _ => OptOrdCar)
      (evalHiCarrier_tuple2_typeVars krate fd hnt adtMap) hcar_opt
      (fun tyC cV lay d a b => pair_partial_cmp_itree (extractPO0 tyC cV lay d) (extractPO1 tyC cV lay d) a b >>= fun r => Pure.pure (ofOptOrd r)))
    (hResolved : TwoShrBorrowResolvedObligation tbl krate fnEnv funId fd adtMap aliasFuel l1Env (.tuple [.typeVar 0, .typeVar 1]) optOrdTy) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkTwoShrBorrowExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind adtMap aliasFuel l1Env
    info hinf ρ₀ ρ₁ hρ_ne (.tuple [.typeVar 0, .typeVar 1]) optOrdTy
    hsigIn hsigOut hnoMut hact (by simp [SymTy.hasBorrows]) hnb_o
    (fun tyC _ _ _ => tyC ⟨0, lt0_of_lt1 hnt⟩ × tyC ⟨1, hnt⟩) (fun _ _ _ _ => OptOrdCar)
    (evalHiCarrier_tuple2_typeVars krate fd hnt adtMap) hcar_opt
    (fun tyC cV lay d a b => pair_partial_cmp_itree (extractPO0 tyC cV lay d) (extractPO1 tyC cV lay d) a b >>= fun r => Pure.pure (ofOptOrd r))
    hCore hResolved

/-- 6. `<(U, T) as Ord>::cmp` (`OrdCar`-parametric, default clauses `2, 3`). -/
noncomputable def mkTuple2OrdExternFunCharon (ordTy : SymTy) (hnt : 1 < fd.generics.numTypes)
    (hsigIn : info.sig.inputs = [.ref ρ₀ (.tuple [.typeVar 0, .typeVar 1]) .Shared, .ref ρ₁ (.tuple [.typeVar 0, .typeVar 1]) .Shared])
    (hsigOut : info.sig.output = ordTy) (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ₀, ρ₁]) (hnb_o : ordTy.hasBorrows = false)
    (OrdCar : Type) (ofOrd : Ordering → OrdCar)
    (hcar_ord : ∀ tyC cV lay (d : TraitDictTuple Eff krate fd tyC cV lay), evalHiCarrier krate fd tyC cV d ordTy adtMap 64 = OrdCar)
    (extractOrd0 : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CoreOrdMethods Eff (tyC ⟨0, lt0_of_lt1 hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CoreOrdMethods Eff (tyC ⟨0, lt0_of_lt1 hnt⟩)) default 2 dicts)
    (extractOrd1 : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CoreOrdMethods Eff (tyC ⟨1, hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CoreOrdMethods Eff (tyC ⟨1, hnt⟩)) default 3 dicts)
    (hCore : TwoShrBorrowCoreObligation sglob tbl TermPost MSpecs krate fnEnv funId fd adtMap aliasFuel l1Env
      (.tuple [.typeVar 0, .typeVar 1]) ordTy
      (fun tyC _ _ _ => tyC ⟨0, lt0_of_lt1 hnt⟩ × tyC ⟨1, hnt⟩) (fun _ _ _ _ => OrdCar)
      (evalHiCarrier_tuple2_typeVars krate fd hnt adtMap) hcar_ord
      (fun tyC cV lay d a b => pair_cmp_itree (extractOrd0 tyC cV lay d) (extractOrd1 tyC cV lay d) a b >>= fun r => Pure.pure (ofOrd r)))
    (hResolved : TwoShrBorrowResolvedObligation tbl krate fnEnv funId fd adtMap aliasFuel l1Env (.tuple [.typeVar 0, .typeVar 1]) ordTy) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkTwoShrBorrowExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind adtMap aliasFuel l1Env
    info hinf ρ₀ ρ₁ hρ_ne (.tuple [.typeVar 0, .typeVar 1]) ordTy
    hsigIn hsigOut hnoMut hact (by simp [SymTy.hasBorrows]) hnb_o
    (fun tyC _ _ _ => tyC ⟨0, lt0_of_lt1 hnt⟩ × tyC ⟨1, hnt⟩) (fun _ _ _ _ => OrdCar)
    (evalHiCarrier_tuple2_typeVars krate fd hnt adtMap) hcar_ord
    (fun tyC cV lay d a b => pair_cmp_itree (extractOrd0 tyC cV lay d) (extractOrd1 tyC cV lay d) a b >>= fun r => Pure.pure (ofOrd r))
    hCore hResolved

/-- 7. `<(V, U, T) as PartialEq>::eq` (`Aoc2018Day03`, default clauses `3, 4, 5`, `[P3-B148-1]`). -/
noncomputable def mkTuple3PartialEqExternFunCharon (hnt : 2 < fd.generics.numTypes)
    (hsigIn : info.sig.inputs = [.ref ρ₀ (.tuple [.typeVar 0, .typeVar 1, .typeVar 2]) .Shared, .ref ρ₁ (.tuple [.typeVar 0, .typeVar 1, .typeVar 2]) .Shared])
    (hsigOut : info.sig.output = .scalar .Bool) (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ₀, ρ₁])
    (extractEq0 : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CorePartialEqMethods Eff (tyC ⟨0, lt0_of_lt2 hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CorePartialEqMethods Eff (tyC ⟨0, lt0_of_lt2 hnt⟩)) default 3 dicts)
    (extractEq1 : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CorePartialEqMethods Eff (tyC ⟨1, lt1_of_lt2 hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CorePartialEqMethods Eff (tyC ⟨1, lt1_of_lt2 hnt⟩)) default 4 dicts)
    (extractEq2 : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CorePartialEqMethods Eff (tyC ⟨2, hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CorePartialEqMethods Eff (tyC ⟨2, hnt⟩)) default 5 dicts)
    (hCore : TwoShrBorrowCoreObligation sglob tbl TermPost MSpecs krate fnEnv funId fd adtMap aliasFuel l1Env
      (.tuple [.typeVar 0, .typeVar 1, .typeVar 2]) (.scalar .Bool)
      (fun tyC _ _ _ => tyC ⟨0, lt0_of_lt2 hnt⟩ × tyC ⟨1, lt1_of_lt2 hnt⟩ × tyC ⟨2, hnt⟩) (fun _ _ _ _ => Bool)
      (evalHiCarrier_tuple3_typeVars krate fd hnt adtMap) (evalHiCarrier_bool_eq krate fd adtMap)
      (fun tyC cV lay d a b => triple_eq_itree (extractEq0 tyC cV lay d) (extractEq1 tyC cV lay d) (extractEq2 tyC cV lay d) a b))
    (hResolved : TwoShrBorrowResolvedObligation tbl krate fnEnv funId fd adtMap aliasFuel l1Env (.tuple [.typeVar 0, .typeVar 1, .typeVar 2]) (.scalar .Bool)) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkTwoShrBorrowExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind adtMap aliasFuel l1Env
    info hinf ρ₀ ρ₁ hρ_ne (.tuple [.typeVar 0, .typeVar 1, .typeVar 2]) (.scalar .Bool)
    hsigIn hsigOut hnoMut hact (by simp [SymTy.hasBorrows]) (by simp [SymTy.hasBorrows])
    (fun tyC _ _ _ => tyC ⟨0, lt0_of_lt2 hnt⟩ × tyC ⟨1, lt1_of_lt2 hnt⟩ × tyC ⟨2, hnt⟩) (fun _ _ _ _ => Bool)
    (evalHiCarrier_tuple3_typeVars krate fd hnt adtMap) (evalHiCarrier_bool_eq krate fd adtMap)
    (fun tyC cV lay d a b => triple_eq_itree (extractEq0 tyC cV lay d) (extractEq1 tyC cV lay d) (extractEq2 tyC cV lay d) a b)
    hCore hResolved

/-- 8. `<(V, U, T) as PartialOrd>::partial_cmp` (`Aoc2018Day03`, `OptOrdCar`-parametric, default clauses `3, 4, 5`). -/
noncomputable def mkTuple3PartialOrdExternFunCharon (optOrdTy : SymTy) (hnt : 2 < fd.generics.numTypes)
    (hsigIn : info.sig.inputs = [.ref ρ₀ (.tuple [.typeVar 0, .typeVar 1, .typeVar 2]) .Shared, .ref ρ₁ (.tuple [.typeVar 0, .typeVar 1, .typeVar 2]) .Shared])
    (hsigOut : info.sig.output = optOrdTy) (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ₀, ρ₁]) (hnb_o : optOrdTy.hasBorrows = false)
    (OptOrdCar : Type) (ofOptOrd : Option Ordering → OptOrdCar)
    (hcar_opt : ∀ tyC cV lay (d : TraitDictTuple Eff krate fd tyC cV lay), evalHiCarrier krate fd tyC cV d optOrdTy adtMap 64 = OptOrdCar)
    (extractPO0 : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CorePartialOrdMethods Eff (tyC ⟨0, lt0_of_lt2 hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CorePartialOrdMethods Eff (tyC ⟨0, lt0_of_lt2 hnt⟩)) default 3 dicts)
    (extractPO1 : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CorePartialOrdMethods Eff (tyC ⟨1, lt1_of_lt2 hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CorePartialOrdMethods Eff (tyC ⟨1, lt1_of_lt2 hnt⟩)) default 4 dicts)
    (extractPO2 : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CorePartialOrdMethods Eff (tyC ⟨2, hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CorePartialOrdMethods Eff (tyC ⟨2, hnt⟩)) default 5 dicts)
    (hCore : TwoShrBorrowCoreObligation sglob tbl TermPost MSpecs krate fnEnv funId fd adtMap aliasFuel l1Env
      (.tuple [.typeVar 0, .typeVar 1, .typeVar 2]) optOrdTy
      (fun tyC _ _ _ => tyC ⟨0, lt0_of_lt2 hnt⟩ × tyC ⟨1, lt1_of_lt2 hnt⟩ × tyC ⟨2, hnt⟩) (fun _ _ _ _ => OptOrdCar)
      (evalHiCarrier_tuple3_typeVars krate fd hnt adtMap) hcar_opt
      (fun tyC cV lay d a b => triple_partial_cmp_itree (extractPO0 tyC cV lay d) (extractPO1 tyC cV lay d) (extractPO2 tyC cV lay d) a b >>= fun r => Pure.pure (ofOptOrd r)))
    (hResolved : TwoShrBorrowResolvedObligation tbl krate fnEnv funId fd adtMap aliasFuel l1Env (.tuple [.typeVar 0, .typeVar 1, .typeVar 2]) optOrdTy) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkTwoShrBorrowExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind adtMap aliasFuel l1Env
    info hinf ρ₀ ρ₁ hρ_ne (.tuple [.typeVar 0, .typeVar 1, .typeVar 2]) optOrdTy
    hsigIn hsigOut hnoMut hact (by simp [SymTy.hasBorrows]) hnb_o
    (fun tyC _ _ _ => tyC ⟨0, lt0_of_lt2 hnt⟩ × tyC ⟨1, lt1_of_lt2 hnt⟩ × tyC ⟨2, hnt⟩) (fun _ _ _ _ => OptOrdCar)
    (evalHiCarrier_tuple3_typeVars krate fd hnt adtMap) hcar_opt
    (fun tyC cV lay d a b => triple_partial_cmp_itree (extractPO0 tyC cV lay d) (extractPO1 tyC cV lay d) (extractPO2 tyC cV lay d) a b >>= fun r => Pure.pure (ofOptOrd r))
    hCore hResolved

/-- 9. `<(V, U, T) as Ord>::cmp` (`Aoc2018Day03`, `OrdCar`-parametric, default clauses `3, 4, 5`). -/
noncomputable def mkTuple3OrdExternFunCharon (ordTy : SymTy) (hnt : 2 < fd.generics.numTypes)
    (hsigIn : info.sig.inputs = [.ref ρ₀ (.tuple [.typeVar 0, .typeVar 1, .typeVar 2]) .Shared, .ref ρ₁ (.tuple [.typeVar 0, .typeVar 1, .typeVar 2]) .Shared])
    (hsigOut : info.sig.output = ordTy) (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ₀, ρ₁]) (hnb_o : ordTy.hasBorrows = false)
    (OrdCar : Type) (ofOrd : Ordering → OrdCar)
    (hcar_ord : ∀ tyC cV lay (d : TraitDictTuple Eff krate fd tyC cV lay), evalHiCarrier krate fd tyC cV d ordTy adtMap 64 = OrdCar)
    (extractOrd0 : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CoreOrdMethods Eff (tyC ⟨0, lt0_of_lt2 hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CoreOrdMethods Eff (tyC ⟨0, lt0_of_lt2 hnt⟩)) default 3 dicts)
    (extractOrd1 : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CoreOrdMethods Eff (tyC ⟨1, lt1_of_lt2 hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CoreOrdMethods Eff (tyC ⟨1, lt1_of_lt2 hnt⟩)) default 4 dicts)
    (extractOrd2 : ∀ tyC cV lay, TraitDictTuple Eff krate fd tyC cV lay → CoreOrdMethods Eff (tyC ⟨2, hnt⟩) :=
      fun tyC _ _ dicts => TraitDictTuple.extractClauseMethods (CoreOrdMethods Eff (tyC ⟨2, hnt⟩)) default 5 dicts)
    (hCore : TwoShrBorrowCoreObligation sglob tbl TermPost MSpecs krate fnEnv funId fd adtMap aliasFuel l1Env
      (.tuple [.typeVar 0, .typeVar 1, .typeVar 2]) ordTy
      (fun tyC _ _ _ => tyC ⟨0, lt0_of_lt2 hnt⟩ × tyC ⟨1, lt1_of_lt2 hnt⟩ × tyC ⟨2, hnt⟩) (fun _ _ _ _ => OrdCar)
      (evalHiCarrier_tuple3_typeVars krate fd hnt adtMap) hcar_ord
      (fun tyC cV lay d a b => triple_cmp_itree (extractOrd0 tyC cV lay d) (extractOrd1 tyC cV lay d) (extractOrd2 tyC cV lay d) a b >>= fun r => Pure.pure (ofOrd r)))
    (hResolved : TwoShrBorrowResolvedObligation tbl krate fnEnv funId fd adtMap aliasFuel l1Env (.tuple [.typeVar 0, .typeVar 1, .typeVar 2]) ordTy) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkTwoShrBorrowExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind adtMap aliasFuel l1Env
    info hinf ρ₀ ρ₁ hρ_ne (.tuple [.typeVar 0, .typeVar 1, .typeVar 2]) ordTy
    hsigIn hsigOut hnoMut hact (by simp [SymTy.hasBorrows]) hnb_o
    (fun tyC _ _ _ => tyC ⟨0, lt0_of_lt2 hnt⟩ × tyC ⟨1, lt1_of_lt2 hnt⟩ × tyC ⟨2, hnt⟩) (fun _ _ _ _ => OrdCar)
    (evalHiCarrier_tuple3_typeVars krate fd hnt adtMap) hcar_ord
    (fun tyC cV lay d a b => triple_cmp_itree (extractOrd0 tyC cV lay d) (extractOrd1 tyC cV lay d) (extractOrd2 tyC cV lay d) a b >>= fun r => Pure.pure (ofOrd r))
    hCore hResolved

end NineComparisonSpecs

end CmpExternBuilders

end ReverseAndTupleExternSpecs

/-! ## Section 4: Blanket `<I as IntoIterator>::into_iter` (`IntoIteratorSection`) -/

section IntoIteratorSection

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

/-- Layer-1 `ITree` model for blanket `core::iter::traits::collect::<impl IntoIterator for I>::into_iter(x: I) -> I`
    (`Aoc2024Day09`, `Aoc2024Day18`, `Aoc2018Day09`, `Aoc2018Day03`). -/
def into_iter_itree {Eff : _root_.ITree.Effect.{0}} {I : Type} (x : I) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) I :=
  Pure.pure x

@[simp] theorem into_iter_itree_eq {Eff : _root_.ITree.Effect.{0}} {I : Type} (x : I) :
    into_iter_itree (Eff := Eff) x = Pure.pure x := rfl

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
noncomputable def intoIterPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsigIn : info.sig.inputs = [.typeVar 0]) (hsigOut : info.sig.output = .typeVar 0)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hnt : 0 < fd.generics.numTypes) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  unaryByValPolyITreeModel info hinf (.typeVar 0) (.typeVar 0) hsigIn hsigOut hnoMut
    (fun tyCarriers _ _ _ => tyCarriers ⟨0, hnt⟩) (fun tyCarriers _ _ _ => tyCarriers ⟨0, hnt⟩)
    (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [hnt])
    (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [hnt])
    (fun _ _ _ _ x => into_iter_itree (Eff := Eff) x)

/-- Package blanket `<I as IntoIterator>::into_iter(I) -> I` (`fn(T0) -> T0`) as a crate-parametric `ExternFunCharon`. -/
noncomputable def mkIntoIterExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsigIn : info.sig.inputs = [.typeVar 0]) (hsigOut : info.sig.output = .typeVar 0)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (hnt : 0 < fd.generics.numTypes)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function) (H_I : HiTyRel X86_64 GF Eff pc)
          (hres_I : hvalid.env.resolve? (.typeVar 0) = some H_I),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (x_l1 : hvalid.ctx.tyCarriers ⟨0, hnt⟩) (a_hi : H_I.HiTy)
            (_ : hvalid.bridge.rel (.typeVar 0) H_I hres_I
              (cast (by unfold PolyTyCtx.carrier; rw [hadt]; simp only [evalHiCarrier]
                        rw [evalHiCarrierCore.eq_def]; simp [hnt]) x_l1) a_hi)
            (Ψ : hvalid.ctx.tyCarriers ⟨0, hnt⟩ → IProp GF),
            lfn_wp pc TermPost mfn
              (unaryByValLFnSpec H_I H_I MSpecs TermPost a_hi (into_iter_itree (Eff := Eff) x_l1)
                (fun y_l1 y_hi => hvalid.bridge.rel (.typeVar 0) H_I hres_I
                  (cast (by unfold PolyTyCtx.carrier; rw [hadt]; simp only [evalHiCarrier]
                            rw [evalHiCarrierCore.eq_def]; simp [hnt]) y_l1) y_hi) Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (_ : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        Σ' H_I : HiTyRel X86_64 GF Eff pc, hvalid.env.resolve? (.typeVar 0) = some H_I) :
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
  fModel    := intoIterPolyITreeModel info hinf hsigIn hsigOut hnoMut hnt
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_I, hres_I⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    unfold intoIterPolyITreeModel
    iapply (unaryByVal_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      (.typeVar 0) (.typeVar 0) hsigIn hsigOut hnoMut hact
      (by simp [SymTy.hasBorrows]) (by simp [SymTy.hasBorrows]) hadt
      (fun tyCarriers _ _ _ => tyCarriers ⟨0, hnt⟩) (fun tyCarriers _ _ _ => tyCarriers ⟨0, hnt⟩)
      (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [hnt])
      (fun _ _ _ _ => by simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [hnt])
      (fun _ _ _ _ x => into_iter_itree (Eff := Eff) x)
      hres_I hres_I binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %H_I %hres_I []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end IntoIteratorSection

/-! ## Section 5: Silent Kernel Sanity Canaries -/

section CoreNumAndCmpCanaries

private example : natLog10 1 = 0 ∧ natLog10 9 = 0 ∧ natLog10 10 = 1 ∧ natLog10 999 = 2 :=
  ⟨natLog10_unique (by decide) (by decide) (by decide),
   natLog10_unique (by decide) (by decide) (by decide),
   natLog10_unique (by decide) (by decide) (by decide),
   natLog10_unique (by decide) (by decide) (by decide)⟩

private example : LawfulTotalOrd (reverseTotalCmp (pairTotalCmp (uScalarTotalCmp .Usize) (iScalarTotalCmp .I32))) :=
  reverseTotalCmp_lawful (pairTotalCmp_lawful (uScalarTotalCmp_lawful .Usize) (iScalarTotalCmp_lawful .I32))

private example : LawfulTotalOrd (tripleTotalCmp (uScalarTotalCmp .U64) (uScalarTotalCmp .U64) boolTotalCmp) :=
  tripleTotalCmp_lawful (uScalarTotalCmp_lawful .U64) (uScalarTotalCmp_lawful .U64) boolTotalCmp_lawful

private example :
    crateOrderingToOrdering (orderingToCrateOrdering .gt) = .gt ∧
    crateToOptionOrdering (optionOrderingToCrate (some .lt)) = some .lt ∧
    crateOptionToOption (optionToCrateOption (some 7)) = some 7 := by
  decide

end CoreNumAndCmpCanaries

end Aeneas.Stdlib
