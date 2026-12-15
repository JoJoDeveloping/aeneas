/-
  Pure Kernel Equational, Congruence, Loop State-Projection, & `ITree.mrec` Theorems
  (`Proofs.Aeneas.Elab.NormalizeITreeCore`).

  100% pure kernel theorem foundation (`0` `sorry`, `0` `partial`, `0` `unsafe`) backing
  `Proofs.Aeneas.Elab.NormalizeITree` and `Proofs.Aeneas.Elab.CompileCrateShallow`:
  1. `BorrowChecksCharonGen.of_model_eq` and `BorrowChecksDropGlue.of_model_eq` transporting
     Layer-1 borrow-checking certificates across pointwise `PolyFnITreeModel` equality,
     together with `cast_same` and `CarrierIso` user-ADT / tuple / closure adapters.
  2. `_root_.ITree.ITree` bind congruence, monad laws, termination absorption, control-flow
     bind-distribution lemmas (`ite`, `dite`, `cond`, `Bool.casesOn`, `Option.casesOn`,
     `Sum.casesOn`, `Prod.casesOn`, and user-ADT `casesOn`), and scalar/`SymExecEnv`/`SlotValMap`
     lookup reduction lemmas.
  3. Step-indexed coinductive simulation `ITreeSim` over `_root_.ITree.ITree` and the
     `Aeneas.ITree.loop` state-projection homomorphism theorems (`loop_sim_hom`,
     `bind_loop_sim_hom`, `loop_state_hom`, `bind_loop_state_hom`),
     eliminating `SymExecEnv`, `SymValEnv`, and `SlotValMap` from emitted loop states.
  4. Recursive call effect `CallE` and productive `.tau`-guarded `mrec` combinator via
     `Coinductive.cofix` (`mrec_unfold`, `mrec_recCall`, `mrec_bind`, `mrec_loop`, control
     distribution, and `tauWrapPolyModel` self-recursive `CalleeSpecTable` adapter).
-/
import Proofs.Aeneas.Elab.GenTypesCodec
import Proofs.Aeneas.Sym.SemanticsITree
import Proofs.Aeneas.Sym.Gen.SubstInstSigFanout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym

open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg
open Aeneas.Std
open Aeneas.ITree
open _root_.ITree (Effect ITree)
open _root_.MiniRust.Iris (termE)

/-- Transport `BorrowChecksCharonGen` across pointwise `PolyFnITreeModel` equality
    (`∀ tyCarriers constVals layouts dicts args, f₂ ... args = f₁ ... args`). -/
def BorrowChecksCharonGen.of_model_eq {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {f₁ f₂ : PolyFnITreeModel Eff krate fd adtMap aliasFuel}
    {opaqueAdts : List TypeDeclId}
    {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (bc : BorrowChecksCharonGen krate fd adtMap aliasFuel f₁ opaqueAdts calleeSpecs l1Env)
    (heq : ∀ tyCarriers constVals layouts dicts args,
      f₂ tyCarriers constVals layouts dicts args = f₁ tyCarriers constVals layouts dicts args) :
    BorrowChecksCharonGen krate fd adtMap aliasFuel f₂ opaqueAdts calleeSpecs l1Env where
  sb      := bc.sb
  hsb     := bc.hsb
  initRes := bc.initRes
  hinit   := bc.hinit
  hcert   := fun tyCarriers constVals layouts dicts => by
    obtain ⟨hsglob, Ω_end, Ω_fin, contract, it, valOf, heval, hfin, hret, hmod⟩ :=
      bc.hcert tyCarriers constVals layouts dicts
    refine ⟨hsglob, Ω_end, Ω_fin, contract, it, valOf, heval, hfin, hret, ?_⟩
    intro args env₀ hinner hused hbacks hparam hinfC
    rw [heq tyCarriers constVals layouts dicts args]
    exact hmod args env₀ hinner hused hbacks hparam hinfC

/-- Transport `BorrowChecksDropGlue` across pointwise `dropModel` equality. -/
def BorrowChecksDropGlue.of_model_eq {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {d₁ d₂ : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap → ITree (termE ⊕ₑ Eff) Unit}
    {opaqueAdts : List TypeDeclId}
    {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (bc : BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel d₁ opaqueAdts calleeSpecs l1Env)
    (heq : ∀ tyCarriers constVals layouts dicts a_self,
      d₂ tyCarriers constVals layouts dicts a_self = d₁ tyCarriers constVals layouts dicts a_self) :
    BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel d₂ opaqueAdts calleeSpecs l1Env where
  sb    := bc.sb
  hsb   := bc.hsb
  Ω₀    := bc.Ω₀
  hinit := bc.hinit
  hcert := fun tyCarriers constVals layouts dicts => by
    obtain ⟨hsglob, Ω_end, it, heval, hfin, hmod⟩ :=
      bc.hcert tyCarriers constVals layouts dicts
    refine ⟨hsglob, Ω_end, it, heval, hfin, ?_⟩
    intro a_self env₀ hinner hused hbacks hevalSelf
    rw [heq tyCarriers constVals layouts dicts a_self]
    exact hmod a_self env₀ hinner hused hbacks hevalSelf

end Aeneas.Sym

namespace Aeneas.Elab

open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg
open Aeneas.Std
open Aeneas.Sym
open Aeneas.ITree
open _root_.ITree (Effect Subeffect ITree ITreeF)
open _root_.MiniRust (TerminationInfo)
open _root_.MiniRust.Iris (termE)

/-! ## Section 1: Cast Elimination, Functor Map, & `CarrierIso` Transport Combinators -/

section CastAndCarrierIso

/-- `O(1)` proof-irrelevant cast elimination when source and target types are definitionally equal. -/
theorem cast_same.{u} {α : Sort u} (h : α = α) (x : α) : cast h x = x := by
  cases h
  rfl

theorem cast_trans_eq.{u} {α β γ : Sort u} (h₁ : α = β) (h₂ : β = γ) (x : α) :
    cast h₂ (cast h₁ x) = cast (h₁.trans h₂) x := by
  subst h₁ h₂
  rfl

theorem cast_congr_arg.{u} {α β : Sort u} (h : α = β) {x y : α} (hxy : x = y) :
    cast h x = cast h y := by
  rw [hxy]

theorem functor_map_itree_eq {E : Effect.{0}} {α β : Type} (f : α → β) (t : ITree E α) :
    (f <$> t) = (t >>= fun x => pure (f x)) := by
  rw [bind_pure_comp]

theorem functor_map_id_itree {E : Effect.{0}} {α : Type} (t : ITree E α) :
    (id <$> t) = t := by
  simp

theorem functor_map_cast_same {E : Effect.{0}} {α : Type} (h : α = α) (t : ITree E α) :
    (cast h <$> t) = t := by
  have hc : (cast h : α → α) = id := by
    funext x
    exact cast_same h x
  rw [hc]
  exact functor_map_id_itree t

/-- Bijection between a clean user-facing Lean type `Clean` (e.g. generated `struct`/`inductive`,
    unwrapped return value, or typed backward closure) and a raw `PolyTyCtx.carrier` / tuple `Raw`. -/
structure CarrierIso (Clean Raw : Type) where
  toRaw       : Clean → Raw
  ofRaw       : Raw → Clean
  ofRaw_toRaw : ∀ x : Clean, ofRaw (toRaw x) = x
  toRaw_ofRaw : ∀ y : Raw, toRaw (ofRaw y) = y

namespace CarrierIso

def refl (α : Type) : CarrierIso α α where
  toRaw       := id
  ofRaw       := id
  ofRaw_toRaw := fun _ => rfl
  toRaw_ofRaw := fun _ => rfl

def symm {α β : Type} (iso : CarrierIso α β) : CarrierIso β α where
  toRaw       := iso.ofRaw
  ofRaw       := iso.toRaw
  ofRaw_toRaw := iso.toRaw_ofRaw
  toRaw_ofRaw := iso.ofRaw_toRaw

def trans {α β γ : Type} (i₁ : CarrierIso α β) (i₂ : CarrierIso β γ) : CarrierIso α γ where
  toRaw       := fun a => i₂.toRaw (i₁.toRaw a)
  ofRaw       := fun c => i₁.ofRaw (i₂.ofRaw c)
  ofRaw_toRaw := fun a => by rw [i₂.ofRaw_toRaw, i₁.ofRaw_toRaw]
  toRaw_ofRaw := fun c => by rw [i₁.toRaw_ofRaw, i₂.toRaw_ofRaw]

def ofEq {α β : Type} (h : α = β) : CarrierIso α β where
  toRaw       := cast h
  ofRaw       := cast h.symm
  ofRaw_toRaw := fun x => by subst h; rfl
  toRaw_ofRaw := fun y => by subst h; rfl

def prod {α₁ β₁ α₂ β₂ : Type} (i₁ : CarrierIso α₁ β₁) (i₂ : CarrierIso α₂ β₂) :
    CarrierIso (α₁ × α₂) (β₁ × β₂) where
  toRaw       := fun p => (i₁.toRaw p.1, i₂.toRaw p.2)
  ofRaw       := fun p => (i₁.ofRaw p.1, i₂.ofRaw p.2)
  ofRaw_toRaw := fun ⟨a, b⟩ => by simp [i₁.ofRaw_toRaw, i₂.ofRaw_toRaw]
  toRaw_ofRaw := fun ⟨a, b⟩ => by simp [i₁.toRaw_ofRaw, i₂.toRaw_ofRaw]

def unitRight (α : Type) : CarrierIso α (α × Unit) where
  toRaw       := fun a => (a, ())
  ofRaw       := Prod.fst
  ofRaw_toRaw := fun _ => rfl
  toRaw_ofRaw := fun ⟨_, ⟨⟩⟩ => rfl

def unitLeft (α : Type) : CarrierIso α (Unit × α) where
  toRaw       := fun a => ((), a)
  ofRaw       := Prod.snd
  ofRaw_toRaw := fun _ => rfl
  toRaw_ofRaw := fun ⟨⟨⟩, _⟩ => rfl

def list {α β : Type} (iso : CarrierIso α β) : CarrierIso (List α) (List β) where
  toRaw       := List.map iso.toRaw
  ofRaw       := List.map iso.ofRaw
  ofRaw_toRaw := fun xs => by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [iso.ofRaw_toRaw, ih]
  toRaw_ofRaw := fun ys => by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [iso.toRaw_ofRaw, ih]

/-- Transport an `ITree`-returning backward closure across input/output `CarrierIso`s. -/
def arrowITree {E : Effect.{0}} {α₁ β₁ α₂ β₂ : Type}
    (iIn : CarrierIso α₁ β₁) (iOut : CarrierIso α₂ β₂) :
    CarrierIso (α₁ → ITree E α₂) (β₁ → ITree E β₂) where
  toRaw := fun f b₁ => f (iIn.ofRaw b₁) >>= fun a₂ => pure (iOut.toRaw a₂)
  ofRaw := fun g a₁ => g (iIn.toRaw a₁) >>= fun b₂ => pure (iOut.ofRaw b₂)
  ofRaw_toRaw := fun f => by
    funext a₁
    dsimp only
    rw [iIn.ofRaw_toRaw, LawfulMonad.bind_assoc]
    simp [iOut.ofRaw_toRaw]
  toRaw_ofRaw := fun g => by
    funext b₁
    dsimp only
    rw [iIn.toRaw_ofRaw, LawfulMonad.bind_assoc]
    simp [iOut.toRaw_ofRaw]

/-- Canonical `CarrierIso` between Lean's `Option α` and `EnumCarrier [Unit, β]`. -/
def optionEnumCarrier {α β : Type} (iso : CarrierIso α β) :
    CarrierIso (Option α) (EnumCarrier [Unit, β]) where
  toRaw
    | none => ⟨⟨0, Nat.zero_lt_succ 1⟩, ()⟩
    | some a => ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, iso.toRaw a⟩
  ofRaw
    | ⟨⟨0, _⟩, _⟩ => none
    | ⟨⟨1, _⟩, b⟩ => some (iso.ofRaw b)
    | ⟨⟨n + 2, h⟩, _⟩ => Fin.elim0 ⟨n, by simp at h; omega⟩
  ofRaw_toRaw
    | none => rfl
    | some a => by dsimp only; rw [iso.ofRaw_toRaw]
  toRaw_ofRaw
    | ⟨⟨0, _⟩, ⟨⟩⟩ => rfl
    | ⟨⟨1, _⟩, b⟩ => by dsimp only; rw [iso.toRaw_ofRaw]
    | ⟨⟨n + 2, h⟩, _⟩ => Fin.elim0 ⟨n, by simp at h; omega⟩

end CarrierIso

/-- Exact decomposition of any `c : EnumCarrier [Unit, T]` into variant `0` or variant `1`. -/
theorem enumCarrier_two_unit_cases {T : Type} (c : EnumCarrier [Unit, T]) :
    c = ⟨⟨0, Nat.zero_lt_succ 1⟩, ()⟩ ∨ ∃ v : T, c = ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, v⟩ := by
  rcases c with ⟨⟨i, hi⟩, payload⟩
  match i with
  | 0 =>
    cases payload
    exact .inl rfl
  | 1 =>
    exact .inr ⟨payload, rfl⟩
  | n + 2 =>
    exact False.elim (by simp at hi; omega)

/-- Prove `toCarrier (ofCarrier c) = c` for any 2-variant `None | Some(T)` enum generated by `#aeneas_gen_types`. -/
theorem enumCarrier_two_unit_roundtrip {Adt T : Type}
    (toC : Adt → EnumCarrier [Unit, T])
    (ofC : EnumCarrier [Unit, T] → Adt)
    (h0 : toC (ofC ⟨⟨0, Nat.zero_lt_succ 1⟩, ()⟩) = ⟨⟨0, Nat.zero_lt_succ 1⟩, ()⟩)
    (h1 : ∀ v : T, toC (ofC ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, v⟩) =
      ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, v⟩)
    (c : EnumCarrier [Unit, T]) :
    toC (ofC c) = c := by
  rcases enumCarrier_two_unit_cases c with rfl | ⟨v, rfl⟩
  · exact h0
  · exact h1 v

end CastAndCarrierIso

/-! ## Section 2: `ITree` Bind Congruence, Control Distribution, & Lookup Simplification -/

section ITreeEquationalLemmas

theorem itree_bind_eq {E : Effect.{0}} {α β : Type}
    (t : ITree E α) (k : α → ITree E β) :
    _root_.ITree.ITree.bind t k = (t >>= k) := rfl

theorem itree_ret_eq {E : Effect.{0}} {α : Type} (a : α) :
    (_root_.ITree.ITree.ret a : ITree E α) = pure a := rfl

theorem itree_bind_congr {E : Effect.{0}} {α β : Type}
    {t₁ t₂ : ITree E α} {k₁ k₂ : α → ITree E β}
    (ht : t₁ = t₂) (hk : ∀ a, k₁ a = k₂ a) :
    (t₁ >>= k₁) = (t₂ >>= k₂) := by
  rw [ht, funext hk]

theorem itree_bind_congr_left {E : Effect.{0}} {α β : Type}
    {t₁ t₂ : ITree E α} (k : α → ITree E β) (ht : t₁ = t₂) :
    (t₁ >>= k) = (t₂ >>= k) := by
  rw [ht]

theorem itree_bind_congr_right {E : Effect.{0}} {α β : Type}
    (t : ITree E α) {k₁ k₂ : α → ITree E β} (hk : ∀ a, k₁ a = k₂ a) :
    (t >>= k₁) = (t >>= k₂) := by
  rw [funext hk]

theorem itree_tau_congr {E : Effect.{0}} {α : Type}
    {t₁ t₂ : ITree E α} (h : t₁ = t₂) :
    ITree.tau t₁ = ITree.tau t₂ :=
  congrArg ITree.tau h

theorem bind_pure_eq {E : Effect.{0}} {α β : Type}
    (a : α) (k : α → ITree E β) :
    ((pure a : ITree E α) >>= k) = k a :=
  LawfulMonad.pure_bind a k

theorem bind_ret_eq {E : Effect.{0}} {α β : Type}
    (a : α) (k : α → ITree E β) :
    ((_root_.ITree.ITree.ret a : ITree E α) >>= k) = k a :=
  LawfulMonad.pure_bind a k

theorem bind_pure_right_eq {E : Effect.{0}} {α : Type} (t : ITree E α) :
    (t >>= fun a => (pure a : ITree E α)) = t := by
  exact bind_pure t

theorem bind_ret_right_eq {E : Effect.{0}} {α : Type} (t : ITree E α) :
    (t >>= fun a => (_root_.ITree.ITree.ret a : ITree E α)) = t := by
  exact bind_pure t

theorem bind_assoc_eq {E : Effect.{0}} {α β γ : Type}
    (t : ITree E α) (f : α → ITree E β) (g : β → ITree E γ) :
    ((t >>= f) >>= g) = (t >>= fun a => f a >>= g) :=
  LawfulMonad.bind_assoc t f g

theorem bind_tau_eq {E : Effect.{0}} {α β : Type}
    (t : ITree E α) (k : α → ITree E β) :
    (ITree.tau t >>= k) = ITree.tau (t >>= k) :=
  _root_.ITree.tau_bind t k

theorem bind_vis_eq {E : Effect.{0}} {α β : Type}
    (i : E.I) (f : E.O i → ITree E α) (k : α → ITree E β) :
    (ITree.vis i f >>= k) = ITree.vis i (fun o => f o >>= k) :=
  _root_.ITree.vis_bind i f k

theorem bind_term_eq {E : Effect.{0}} [termE -< E] {α β : Type}
    (info : TerminationInfo) (k : α → ITree E β) :
    ((MiniRust.Iris.TermE.term info : ITree E α) >>= k) = MiniRust.Iris.TermE.term info :=
  MiniRust.Iris.TermE.term_bind info k

@[simp] theorem bind_panic_eq {E : Effect.{0}} [termE -< E] {α β : Type}
    (k : α → ITree E β) :
    ((Aeneas.ITree.panic : ITree E α) >>= k) = Aeneas.ITree.panic :=
  MiniRust.Iris.TermE.term_bind .Abort k

@[simp] theorem bind_ub_eq {E : Effect.{0}} [termE -< E] {α β : Type}
    (msg : String) (k : α → ITree E β) :
    ((Aeneas.ITree.ub msg : ITree E α) >>= k) = Aeneas.ITree.ub msg :=
  MiniRust.Iris.TermE.term_bind (.Ub msg) k

@[simp] theorem bind_exitStop_eq {E : Effect.{0}} [termE -< E] {α β : Type}
    (k : α → ITree E β) :
    ((Aeneas.ITree.exitStop : ITree E α) >>= k) = Aeneas.ITree.exitStop :=
  MiniRust.Iris.TermE.term_bind .MachineStop k

theorem bind_ite_dist {E : Effect.{0}} {α β : Type}
    (c : Prop) [Decidable c] (t f : ITree E α) (k : α → ITree E β) :
    ((if c then t else f) >>= k) = (if c then (t >>= k) else (f >>= k)) := by
  by_cases hc : c <;> simp [hc]

theorem bind_dite_dist {E : Effect.{0}} {α β : Type}
    (c : Prop) [Decidable c] (t : c → ITree E α) (f : ¬c → ITree E α) (k : α → ITree E β) :
    ((if h : c then t h else f h) >>= k) =
      (if h : c then (t h >>= k) else (f h >>= k)) := by
  by_cases hc : c <;> simp [hc]

theorem bind_cond_dist {E : Effect.{0}} {α β : Type}
    (b : Bool) (t f : ITree E α) (k : α → ITree E β) :
    ((bif b then t else f) >>= k) = (bif b then (t >>= k) else (f >>= k)) := by
  cases b <;> rfl

theorem bind_bool_casesOn {E : Effect.{0}} {α β : Type}
    (b : Bool) (f t : ITree E α) (k : α → ITree E β) :
    (Bool.casesOn (motive := fun _ => ITree E α) b f t >>= k) =
      Bool.casesOn (motive := fun _ => ITree E β) b (f >>= k) (t >>= k) := by
  cases b <;> rfl

theorem bind_option_casesOn {E : Effect.{0}} {γ α β : Type}
    (o : Option γ) (fn : ITree E α) (fs : γ → ITree E α) (k : α → ITree E β) :
    (Option.casesOn (motive := fun _ => ITree E α) o fn fs >>= k) =
      Option.casesOn (motive := fun _ => ITree E β) o (fn >>= k) (fun x => fs x >>= k) := by
  cases o <;> rfl

theorem bind_sum_casesOn {E : Effect.{0}} {γ₁ γ₂ α β : Type}
    (s : γ₁ ⊕ γ₂) (fl : γ₁ → ITree E α) (fr : γ₂ → ITree E α) (k : α → ITree E β) :
    (Sum.casesOn (motive := fun _ => ITree E α) s fl fr >>= k) =
      Sum.casesOn (motive := fun _ => ITree E β) s (fun a => fl a >>= k) (fun b => fr b >>= k) := by
  cases s <;> rfl

theorem bind_prod_casesOn {E : Effect.{0}} {γ₁ γ₂ α β : Type}
    (p : γ₁ × γ₂) (f : γ₁ → γ₂ → ITree E α) (k : α → ITree E β) :
    (Prod.casesOn (motive := fun _ => ITree E α) p f >>= k) =
      Prod.casesOn (motive := fun _ => ITree E β) p (fun a b => f a b >>= k) := by
  cases p
  rfl

theorem ite_congr_branches {α : Type _} (c : Prop) [Decidable c]
    {t₁ t₂ f₁ f₂ : α} (ht : t₁ = t₂) (hf : f₁ = f₂) :
    (if c then t₁ else f₁) = (if c then t₂ else f₂) := by
  rw [ht, hf]

theorem dite_congr_branches {α : Type _} (c : Prop) [Decidable c]
    {t₁ t₂ : c → α} {f₁ f₂ : ¬c → α}
    (ht : ∀ h, t₁ h = t₂ h) (hf : ∀ h, f₁ h = f₂ h) :
    (if h : c then t₁ h else f₁ h) = (if h : c then t₂ h else f₂ h) := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte, ht hc]
  · simp only [hc, ↓reduceDIte, hf hc]

theorem cond_congr_branches {α : Type _} (b : Bool)
    {t₁ t₂ f₁ f₂ : α} (ht : t₁ = t₂) (hf : f₁ = f₂) :
    (bif b then t₁ else f₁) = (bif b then t₂ else f₂) := by
  rw [ht, hf]

theorem bool_casesOn_congr {α : Type _} (b : Bool)
    {f₁ f₂ t₁ t₂ : α} (hf : f₁ = f₂) (ht : t₁ = t₂) :
    Bool.casesOn (motive := fun _ => α) b f₁ t₁ =
      Bool.casesOn (motive := fun _ => α) b f₂ t₂ := by
  rw [hf, ht]

theorem option_casesOn_congr {γ α : Type _} (o : Option γ)
    {fn₁ fn₂ : α} {fs₁ fs₂ : γ → α} (hn : fn₁ = fn₂) (hs : ∀ x, fs₁ x = fs₂ x) :
    Option.casesOn (motive := fun _ => α) o fn₁ fs₁ =
      Option.casesOn (motive := fun _ => α) o fn₂ fs₂ := by
  cases o with
  | none => exact hn
  | some x => exact hs x

theorem sum_casesOn_congr {γ₁ γ₂ α : Type _} (s : γ₁ ⊕ γ₂)
    {fl₁ fl₂ : γ₁ → α} {fr₁ fr₂ : γ₂ → α}
    (hl : ∀ a, fl₁ a = fl₂ a) (hr : ∀ b, fr₁ b = fr₂ b) :
    Sum.casesOn (motive := fun _ => α) s fl₁ fr₁ =
      Sum.casesOn (motive := fun _ => α) s fl₂ fr₂ := by
  cases s with
  | inl a => exact hl a
  | inr b => exact hr b

theorem prod_casesOn_congr {γ₁ γ₂ α : Type _} (p : γ₁ × γ₂)
    {f₁ f₂ : γ₁ → γ₂ → α} (hf : ∀ a b, f₁ a b = f₂ a b) :
    Prod.casesOn (motive := fun _ => α) p f₁ =
      Prod.casesOn (motive := fun _ => α) p f₂ := by
  rcases p with ⟨a, b⟩
  exact hf a b

end ITreeEquationalLemmas

/-! ## Section 2B: `SymExecEnv`, `SlotValMap`, & Scalar Arithmetic Simplification Lemmas -/

section EnvAndScalarSimp

@[simp] theorem SymExecEnv.insertVal_vals_self {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (env : SymExecEnv ctx)
    (σ : SymId) (τ : SymTy) (a : ctx.carrier τ) :
    (env.insertVal σ τ a).vals σ τ = some a := by
  simp [SymExecEnv.insertVal]

theorem SymExecEnv.insertVal_vals_ne {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (env : SymExecEnv ctx)
    {σ σ' : SymId} (τ τ' : SymTy) (a : ctx.carrier τ) (hne : σ' ≠ σ ∨ τ' ≠ τ) :
    (env.insertVal σ τ a).vals σ' τ' = env.vals σ' τ' := by
  simp only [SymExecEnv.insertVal]
  exact SymValEnv.insert_ne env.vals τ τ' a hne

@[simp] theorem SymExecEnv.insertVal_backs {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (env : SymExecEnv ctx)
    (σ : SymId) (τ : SymTy) (a : ctx.carrier τ) :
    (env.insertVal σ τ a).backs = env.backs := rfl

@[simp] theorem SymExecEnv.insertVal_innerOrigin {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (env : SymExecEnv ctx)
    (σ : SymId) (τ : SymTy) (a : ctx.carrier τ) :
    (env.insertVal σ τ a).innerOrigin = env.innerOrigin := rfl

@[simp] theorem SymExecEnv.insertVal_usedOrigins {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (env : SymExecEnv ctx)
    (σ : SymId) (τ : SymTy) (a : ctx.carrier τ) :
    (env.insertVal σ τ a).usedOrigins = env.usedOrigins := rfl

@[simp] theorem SymExecEnv.insertBack_self {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (env : SymExecEnv ctx)
    (aid : AbsId) (fn : LocalBackClosure ctx) :
    (env.insertBack aid fn).backs aid = fn := by
  simp [SymExecEnv.insertBack]

theorem SymExecEnv.insertBack_ne {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (env : SymExecEnv ctx)
    {aid aid' : AbsId} (fn : LocalBackClosure ctx) (hne : aid' ≠ aid) :
    (env.insertBack aid fn).backs aid' = env.backs aid' := by
  have hb : (aid' == aid) = false := beq_false_of_ne hne
  dsimp only [SymExecEnv.insertBack]
  rw [hb]
  rfl

@[simp] theorem SymExecEnv.insertBack_vals {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (env : SymExecEnv ctx)
    (aid : AbsId) (fn : LocalBackClosure ctx) :
    (env.insertBack aid fn).vals = env.vals := rfl

@[simp] theorem SymExecEnv.removeBack_self {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (env : SymExecEnv ctx) (aid : AbsId) :
    (env.removeBack aid).backs aid = (fun _ => pure (SlotValMap.empty ctx)) := by
  simp [SymExecEnv.removeBack]

theorem SymExecEnv.removeBack_ne {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (env : SymExecEnv ctx) {aid aid' : AbsId} (hne : aid' ≠ aid) :
    (env.removeBack aid).backs aid' = env.backs aid' :=
  SymExecEnv.insertBack_ne env _ hne

/-- Clean checked unsigned addition helper returning `ITree` directly without `ScalarVal` boxing. -/
def checkedAddU {E : Effect.{0}} [termE -< E] {uty : UIntTy}
    (x y : UScalar 64 uty) : ITree E (UScalar 64 uty) :=
  liftScalarResult (UScalar.add x y)

/-- Clean checked unsigned subtraction helper returning `ITree` directly without `ScalarVal` boxing. -/
def checkedSubU {E : Effect.{0}} [termE -< E] {uty : UIntTy}
    (x y : UScalar 64 uty) : ITree E (UScalar 64 uty) :=
  liftScalarResult (UScalar.sub x y)

/-- Clean checked unsigned multiplication helper returning `ITree` directly without `ScalarVal` boxing. -/
def checkedMulU {E : Effect.{0}} [termE -< E] {uty : UIntTy}
    (x y : UScalar 64 uty) : ITree E (UScalar 64 uty) :=
  liftScalarResult (UScalar.mul x y)

/-- Universal `Except.map` distribution across `liftScalarResult`, collapsing
    `evalIntBinOpITree` / `evalIntUnOpITree` `ScalarVal` boxing in a single rewrite step! -/
theorem liftScalarResult_except_map {E : Effect.{0}} [termE -< E] {α β : Type}
    (f : α → β) (res : ScalarResult α) :
    (liftScalarResult (Except.map f res) : ITree E β) =
      (liftScalarResult res >>= fun a => pure (f a)) := by
  cases res with
  | ok a =>
    change pure (f a) = ((pure a : ITree E α) >>= fun x => pure (f x))
    exact (bind_pure_eq a (fun x => pure (f x))).symm
  | error e =>
    cases e <;>
      first
      | exact (MiniRust.Iris.TermE.term_bind (.Ub "Aeneas undef") _).symm
      | exact (MiniRust.Iris.TermE.term_bind .Abort _).symm

/-- `OfNat` literal support for `UScalar` so delaborated scalar literals (`0`, `1`, `10`) re-parse cleanly. -/
instance instOfNatUScalar (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) (n : Nat) :
    OfNat (UScalar ptrBits ty) n where
  ofNat := ⟨BitVec.ofNat (UIntTy.numBits ptrBits ty) n⟩

/-- `OfNat` literal support for `IScalar`. -/
instance instOfNatIScalar (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) (n : Nat) :
    OfNat (IScalar ptrBits ty) n where
  ofNat := ⟨BitVec.ofNat (IntTy.numBits ptrBits ty) n⟩

end EnvAndScalarSimp

/-! ## Section 3: Coinductive `ITreeSim` & `Aeneas.ITree.loop` State-Projection Homomorphism -/

section LoopStateProjection

/-- Sum relation coupling `.inl` states via `R_A` and `.inr` exits via `R_B`. -/
def SumRel {A₁ A₂ B₁ B₂ : Type} (R_A : A₁ → A₂ → Prop) (R_B : B₁ → B₂ → Prop) :
    (A₁ ⊕ B₁) → (A₂ ⊕ B₂) → Prop
  | .inl a₁, .inl a₂ => R_A a₁ a₂
  | .inr b₁, .inr b₂ => R_B b₁ b₂
  | _, _ => False

/-- Step-indexed strong bisimulation between heterogeneous `ITree E` computations. -/
def ITreeSimN {E : Effect.{0}} {α β : Type} (R : α → β → Prop) :
    Nat → ITree E α → ITree E β → Prop
  | 0, _, _ => True
  | n + 1, t₁, t₂ =>
    match t₁.unfold, t₂.unfold with
    | .ret a, .ret b => R a b
    | .tau u₁, .tau u₂ => ITreeSimN R n u₁ u₂
    | .vis i₁ k₁, .vis i₂ k₂ =>
      ∃ h : i₁ = i₂, ∀ o : E.O i₁, ITreeSimN R n (k₁ o) (k₂ (cast (congrArg E.O h) o))
    | _, _ => False

/-- Coinductive relational equivalence between `t₁ : ITree E α` and `t₂ : ITree E β`. -/
def ITreeSim {E : Effect.{0}} {α β : Type} (R : α → β → Prop)
    (t₁ : ITree E α) (t₂ : ITree E β) : Prop :=
  ∀ n : Nat, ITreeSimN R n t₁ t₂

namespace ITreeSim

theorem monoN {E : Effect.{0}} {α β : Type} {R Q : α → β → Prop}
    (hRQ : ∀ a b, R a b → Q a b) :
    ∀ n (t₁ : ITree E α) (t₂ : ITree E β), ITreeSimN R n t₁ t₂ → ITreeSimN Q n t₁ t₂
  | 0, _, _, _ => trivial
  | n + 1, t₁, t₂, h => by
    dsimp only [ITreeSimN] at h ⊢
    cases h1 : t₁.unfold <;> cases h2 : t₂.unfold <;> simp only [h1, h2] at h ⊢ <;> try exact False.elim h
    · exact hRQ _ _ h
    · exact monoN hRQ n _ _ h
    · rcases h with ⟨hi, hk⟩
      exact ⟨hi, fun o => monoN hRQ n _ _ (hk o)⟩

theorem mono {E : Effect.{0}} {α β : Type} {R Q : α → β → Prop}
    (hRQ : ∀ a b, R a b → Q a b) {t₁ : ITree E α} {t₂ : ITree E β}
    (h : ITreeSim R t₁ t₂) : ITreeSim Q t₁ t₂ :=
  fun n => monoN hRQ n t₁ t₂ (h n)

theorem refl_eq {E : Effect.{0}} {α : Type} (t : ITree E α) :
    ITreeSim (· = ·) t t := by
  intro n
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    dsimp only [ITreeSimN]
    cases t.unfold with
    | ret a => rfl
    | tau u => exact ih u
    | vis i k => exact ⟨rfl, fun o => ih (k o)⟩

theorem of_eq {E : Effect.{0}} {α : Type} {t₁ t₂ : ITree E α} (h : t₁ = t₂) :
    ITreeSim (· = ·) t₁ t₂ := by
  subst h
  exact refl_eq t₁

private theorem approx_eq_of_simN_eq {E : Effect.{0}} {α : Type} :
    ∀ (n : Nat) (t₁ t₂ : ITree E α), ITreeSimN (· = ·) n t₁ t₂ → t₁.approx n = t₂.approx n
  | 0, _, _, _ => rfl
  | n + 1, t₁, t₂, hn => by
    dsimp only [ITreeSimN] at hn
    rw [← _root_.ITree.ITree.unfold_fold t₁, ← _root_.ITree.ITree.unfold_fold t₂]
    cases h1 : t₁.unfold <;> cases h2 : t₂.unfold <;> simp only [h1, h2] at hn <;> try exact False.elim hn
    · subst hn
      rfl
    · change (ITree.tau _).approx (n + 1) = (ITree.tau _).approx (n + 1)
      simp only [_root_.ITree.tau_approx_1]
      exact congrArg ITreeF.tau (approx_eq_of_simN_eq n _ _ hn)
    · rcases hn with ⟨hi, hk⟩
      subst hi
      change (ITree.vis _ _).approx (n + 1) = (ITree.vis _ _).approx (n + 1)
      simp only [_root_.ITree.vis_approx_1]
      exact congrArg (ITreeF.vis _) (funext fun o => approx_eq_of_simN_eq n _ _ (hk o))

theorem eq_of_eq {E : Effect.{0}} {α : Type} {t₁ t₂ : ITree E α}
    (h : ITreeSim (· = ·) t₁ t₂) : t₁ = t₂ := by
  ext n
  exact approx_eq_of_simN_eq n t₁ t₂ (h n)

theorem rw_left {E : Effect.{0}} {α β : Type} {R : α → β → Prop}
    {t₁ t₁' : ITree E α} {t₂ : ITree E β} (heq : t₁ = t₁') (h : ITreeSim R t₁' t₂) :
    ITreeSim R t₁ t₂ :=
  heq ▸ h

theorem rw_right {E : Effect.{0}} {α β : Type} {R : α → β → Prop}
    {t₁ : ITree E α} {t₂ t₂' : ITree E β} (h : ITreeSim R t₁ t₂') (heq : t₂' = t₂) :
    ITreeSim R t₁ t₂ :=
  heq ▸ h

theorem pure {E : Effect.{0}} {α β : Type} {R : α → β → Prop}
    {a : α} {b : β} (hab : R a b) :
    ITreeSim R (Pure.pure a : ITree E α) (Pure.pure b : ITree E β) := by
  intro n
  cases n with
  | zero => trivial
  | succ n =>
    dsimp only [ITreeSimN]
    simp [_root_.ITree.unfold_pure, hab]

theorem ret {E : Effect.{0}} {α β : Type} {R : α → β → Prop}
    {a : α} {b : β} (hab : R a b) :
    ITreeSim R (_root_.ITree.ITree.ret a : ITree E α) (_root_.ITree.ITree.ret b : ITree E β) :=
  pure hab

theorem tau {E : Effect.{0}} {α β : Type} {R : α → β → Prop}
    {t₁ : ITree E α} {t₂ : ITree E β} (h : ITreeSim R t₁ t₂) :
    ITreeSim R (ITree.tau t₁) (ITree.tau t₂) := by
  intro n
  cases n with
  | zero => trivial
  | succ n =>
    dsimp only [ITreeSimN]
    simp only [_root_.ITree.unfold_tau]
    exact h n

theorem vis {E : Effect.{0}} {α β : Type} {R : α → β → Prop}
    (i : E.I) {k₁ : E.O i → ITree E α} {k₂ : E.O i → ITree E β}
    (hk : ∀ o, ITreeSim R (k₁ o) (k₂ o)) :
    ITreeSim R (ITree.vis i k₁) (ITree.vis i k₂) := by
  intro n
  cases n with
  | zero => trivial
  | succ n =>
    dsimp only [ITreeSimN]
    rw [_root_.ITree.unfold_vis, _root_.ITree.unfold_vis]
    exact ⟨rfl, fun o => hk o n⟩

theorem same_tree {E : Effect.{0}} {α : Type} (t : ITree E α) :
    ITreeSim (· = ·) t t :=
  refl_eq t

theorem term {E : Effect.{0}} [termE -< E] {α β : Type} (R : α → β → Prop)
    (info : TerminationInfo) :
    ITreeSim R (MiniRust.Iris.TermE.term info : ITree E α)
      (MiniRust.Iris.TermE.term info : ITree E β) := by
  unfold MiniRust.Iris.TermE.term _root_.ITree.Effect.trigger
  rcases Subeffect.map (E₁ := termE) (E₂ := E) info with ⟨i₂, f⟩
  dsimp only
  simp only [_root_.ITree.vis_bind]
  exact vis i₂ fun o => nomatch (f o)

theorem panic {E : Effect.{0}} [termE -< E] {α β : Type} (R : α → β → Prop) :
    ITreeSim R (Aeneas.ITree.panic : ITree E α) (Aeneas.ITree.panic : ITree E β) :=
  term R .Abort

theorem ub {E : Effect.{0}} [termE -< E] {α β : Type} (R : α → β → Prop) (msg : String) :
    ITreeSim R (Aeneas.ITree.ub msg : ITree E α) (Aeneas.ITree.ub msg : ITree E β) :=
  term R (.Ub msg)

theorem exitStop {E : Effect.{0}} [termE -< E] {α β : Type} (R : α → β → Prop) :
    ITreeSim R (Aeneas.ITree.exitStop : ITree E α) (Aeneas.ITree.exitStop : ITree E β) :=
  term R .MachineStop

theorem bindN {E : Effect.{0}} {α₁ α₂ β₁ β₂ : Type}
    {R : α₁ → α₂ → Prop} {Q : β₁ → β₂ → Prop}
    {k₁ : α₁ → ITree E β₁} {k₂ : α₂ → ITree E β₂}
    (hk : ∀ n a₁ a₂, R a₁ a₂ → ITreeSimN Q n (k₁ a₁) (k₂ a₂)) :
    ∀ n (t₁ : ITree E α₁) (t₂ : ITree E α₂),
      ITreeSimN R n t₁ t₂ → ITreeSimN Q n (t₁ >>= k₁) (t₂ >>= k₂)
  | 0, _, _, _ => trivial
  | n + 1, t₁, t₂, ht => by
    have ht' := ht
    dsimp only [ITreeSimN] at ht'
    rw [← _root_.ITree.ITree.unfold_fold t₁, ← _root_.ITree.ITree.unfold_fold t₂]
    cases h1 : t₁.unfold <;> cases h2 : t₂.unfold <;> simp only [h1, h2] at ht' <;> try exact False.elim ht'
    · change ITreeSimN Q (n + 1) (_root_.ITree.ITree.ret _ >>= k₁) (_root_.ITree.ITree.ret _ >>= k₂)
      rw [bind_ret_eq, bind_ret_eq]
      exact hk (n + 1) _ _ ht'
    · change ITreeSimN Q (n + 1) (ITree.tau _ >>= k₁) (ITree.tau _ >>= k₂)
      rw [bind_tau_eq, bind_tau_eq]
      dsimp only [ITreeSimN]
      simp only [_root_.ITree.unfold_tau]
      exact bindN hk n _ _ ht'
    · rcases ht' with ⟨hi, hko⟩
      subst hi
      change ITreeSimN Q (n + 1) (ITree.vis _ _ >>= k₁) (ITree.vis _ _ >>= k₂)
      rw [bind_vis_eq, bind_vis_eq]
      dsimp only [ITreeSimN]
      rw [_root_.ITree.unfold_vis, _root_.ITree.unfold_vis]
      exact ⟨rfl, fun o => bindN hk n _ _ (hko o)⟩

theorem bind {E : Effect.{0}} {α₁ α₂ β₁ β₂ : Type}
    {R : α₁ → α₂ → Prop} {Q : β₁ → β₂ → Prop}
    {t₁ : ITree E α₁} {t₂ : ITree E α₂}
    {k₁ : α₁ → ITree E β₁} {k₂ : α₂ → ITree E β₂}
    (ht : ITreeSim R t₁ t₂)
    (hk : ∀ a₁ a₂, R a₁ a₂ → ITreeSim Q (k₁ a₁) (k₂ a₂)) :
    ITreeSim Q (t₁ >>= k₁) (t₂ >>= k₂) :=
  fun n => bindN (fun m a₁ a₂ hab => hk a₁ a₂ hab m) n t₁ t₂ (ht n)

theorem bind_same_left {E : Effect.{0}} {γ β₁ β₂ : Type}
    {Q : β₁ → β₂ → Prop} (u : ITree E γ)
    {k₁ : γ → ITree E β₁} {k₂ : γ → ITree E β₂}
    (hk : ∀ x, ITreeSim Q (k₁ x) (k₂ x)) :
    ITreeSim Q (u >>= k₁) (u >>= k₂) :=
  bind (refl_eq u) (fun x _ h => h ▸ hk x)

theorem ite {E : Effect.{0}} {α β : Type} {R : α → β → Prop}
    (c : Prop) [Decidable c]
    {t₁ f₁ : ITree E α} {t₂ f₂ : ITree E β}
    (ht : c → ITreeSim R t₁ t₂) (hf : ¬c → ITreeSim R f₁ f₂) :
    ITreeSim R (if c then t₁ else f₁) (if c then t₂ else f₂) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact hf hc

theorem dite {E : Effect.{0}} {α β : Type} {R : α → β → Prop}
    (c : Prop) [Decidable c]
    {t₁ : c → ITree E α} {f₁ : ¬c → ITree E α}
    {t₂ : c → ITree E β} {f₂ : ¬c → ITree E β}
    (ht : ∀ hc, ITreeSim R (t₁ hc) (t₂ hc))
    (hf : ∀ hc, ITreeSim R (f₁ hc) (f₂ hc)) :
    ITreeSim R (if h : c then t₁ h else f₁ h) (if h : c then t₂ h else f₂ h) := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte]; exact ht hc
  · simp only [hc, ↓reduceDIte]; exact hf hc

end ITreeSim

/-- Coupling relation between a raw `LocalBackClosure ctx` (`SlotValMap ctx → ITree E (SlotValMap ctx)`)
    at active input keys `(inKeys, inTys)` / output keys `(outKeys, outTys)` and a clean typed
    backward closure `cleanBack : CleanIn → ITree (termE ⊕ₑ Eff) CleanOut`. -/
def LocalBackRel {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd)
    (inKeys : List BackSlotKey) (inTys : List SymTy)
    (outKeys : List BackSlotKey) (outTys : List SymTy)
    {CleanIn CleanOut : Type}
    (ofRawIn : rightProdType (inTys.map ctx.carrier) → CleanIn)
    (toRawOut : CleanOut → rightProdType (outTys.map ctx.carrier))
    (rawBack : LocalBackClosure ctx)
    (cleanBack : CleanIn → ITree (termE ⊕ₑ Eff) CleanOut) : Prop :=
  ∀ (m : SlotValMap ctx) (vIn : rightProdType (inTys.map ctx.carrier)),
    readSlotKeysRightProd? ctx m inKeys inTys = some vIn →
    ∃ fOut : CleanOut → SlotValMap ctx,
      (∀ cOut : CleanOut,
        readSlotKeysRightProd? ctx (fOut cOut) outKeys outTys = some (toRawOut cOut)) ∧
      rawBack m = (cleanBack (ofRawIn vIn) >>= fun cOut => pure (fOut cOut))

theorem LocalBackRel.apply_bind {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}
    {inKeys : List BackSlotKey} {inTys : List SymTy}
    {outKeys : List BackSlotKey} {outTys : List SymTy}
    {CleanIn CleanOut R : Type}
    {ofRawIn : rightProdType (inTys.map ctx.carrier) → CleanIn}
    {toRawOut : CleanOut → rightProdType (outTys.map ctx.carrier)}
    {rawBack : LocalBackClosure ctx}
    {cleanBack : CleanIn → ITree (termE ⊕ₑ Eff) CleanOut}
    (hrel : LocalBackRel ctx inKeys inTys outKeys outTys ofRawIn toRawOut rawBack cleanBack)
    (m : SlotValMap ctx) (vIn : rightProdType (inTys.map ctx.carrier))
    (hread : readSlotKeysRightProd? ctx m inKeys inTys = some vIn)
    (k : SlotValMap ctx → ITree (termE ⊕ₑ Eff) R)
    (kClean : rightProdType (outTys.map ctx.carrier) → ITree (termE ⊕ₑ Eff) R)
    (hk : ∀ mOut vOut,
      readSlotKeysRightProd? ctx mOut outKeys outTys = some vOut →
      k mOut = kClean vOut) :
    (rawBack m >>= k) = (cleanBack (ofRawIn vIn) >>= fun cOut => kClean (toRawOut cOut)) := by
  obtain ⟨fOut, hfRead, hfEq⟩ := hrel m vIn hread
  rw [hfEq, bind_assoc_eq]
  refine itree_bind_congr_right _ fun cOut => ?_
  rw [bind_pure_eq]
  exact hk (fOut cOut) (toRawOut cOut) (hfRead cOut)

theorem LocalBackRel.apply_sim {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}
    {inKeys : List BackSlotKey} {inTys : List SymTy}
    {outKeys : List BackSlotKey} {outTys : List SymTy}
    {CleanIn CleanOut R₁ R₂ : Type} {Q : R₁ → R₂ → Prop}
    {ofRawIn : rightProdType (inTys.map ctx.carrier) → CleanIn}
    {toRawOut : CleanOut → rightProdType (outTys.map ctx.carrier)}
    {rawBack : LocalBackClosure ctx}
    {cleanBack : CleanIn → ITree (termE ⊕ₑ Eff) CleanOut}
    (hrel : LocalBackRel ctx inKeys inTys outKeys outTys ofRawIn toRawOut rawBack cleanBack)
    (m : SlotValMap ctx) (vIn : rightProdType (inTys.map ctx.carrier))
    (hread : readSlotKeysRightProd? ctx m inKeys inTys = some vIn)
    (k : SlotValMap ctx → ITree (termE ⊕ₑ Eff) R₁)
    (tClean : CleanOut → ITree (termE ⊕ₑ Eff) R₂)
    (hk : ∀ mOut cOut,
      readSlotKeysRightProd? ctx mOut outKeys outTys = some (toRawOut cOut) →
      ITreeSim Q (k mOut) (tClean cOut)) :
    ITreeSim Q (rawBack m >>= k) (cleanBack (ofRawIn vIn) >>= tClean) := by
  obtain ⟨fOut, hfRead, hfEq⟩ := hrel m vIn hread
  rw [hfEq, bind_assoc_eq]
  refine ITreeSim.bind_same_left (cleanBack (ofRawIn vIn)) fun cOut => ?_
  rw [bind_pure_eq]
  exact hk (fOut cOut) cOut (hfRead cOut)

private theorem loopAux_simN_hom {E : Effect.{0}} {A₁ A₂ B₁ B₂ : Type}
    {R_A : A₁ → A₂ → Prop} {R_B : B₁ → B₂ → Prop}
    (step₁ : A₁ → ITree E (A₁ ⊕ B₁))
    (step₂ : A₂ → ITree E (A₂ ⊕ B₂)) :
    ∀ (n : Nat),
      (∀ m < n, ∀ a₁ a₂, R_A a₁ a₂ →
        ITreeSimN R_B m (Aeneas.ITree.loop step₁ a₁) (Aeneas.ITree.loop step₂ a₂)) →
      ∀ (t₁ : ITree E (A₁ ⊕ B₁)) (t₂ : ITree E (A₂ ⊕ B₂)),
        ITreeSimN (SumRel R_A R_B) n t₁ t₂ →
        ITreeSimN R_B n (Aeneas.ITree.loopAux step₁ t₁) (Aeneas.ITree.loopAux step₂ t₂)
  | 0, _, _, _, _ => trivial
  | n + 1, ihLoop, t₁, t₂, ht => by
    dsimp only [ITreeSimN] at ht ⊢
    rw [Aeneas.ITree.loopAux_unfold, Aeneas.ITree.loopAux_unfold]
    cases h1 : t₁.unfold <;> cases h2 : t₂.unfold <;> simp only [h1, h2] at ht ⊢ <;> try exact False.elim ht
    · rename_i r₁ r₂
      cases r₁ <;> cases r₂ <;> dsimp only [SumRel] at ht ⊢ <;> try exact False.elim ht
      · exact ihLoop n (Nat.lt_succ_self n) _ _ ht
      · exact ht
    · refine loopAux_simN_hom step₁ step₂ n (fun m hm => ihLoop m (Nat.lt_trans hm (Nat.lt_succ_self n))) _ _ ht
    · rcases ht with ⟨hi, hk⟩
      subst hi
      refine ⟨rfl, fun o => ?_⟩
      exact loopAux_simN_hom step₁ step₂ n (fun m hm => ihLoop m (Nat.lt_trans hm (Nat.lt_succ_self n))) _ _ (hk o)

/-- Coinductive relational state-projection homomorphism for `Aeneas.ITree.loop`:
    couples a raw loop over `A₁` (`SymExecEnv ctx`) to a clean loop over `A₂` (live tuple)
    via `R_A` without requiring dead `SymId`s or dead `AbsId`s to agree! -/
theorem loop_sim_hom {E : Effect.{0}} {A₁ A₂ B₁ B₂ : Type}
    (R_A : A₁ → A₂ → Prop) (R_B : B₁ → B₂ → Prop)
    (step₁ : A₁ → ITree E (A₁ ⊕ B₁))
    (step₂ : A₂ → ITree E (A₂ ⊕ B₂))
    (hstep : ∀ a₁ a₂, R_A a₁ a₂ → ITreeSim (SumRel R_A R_B) (step₁ a₁) (step₂ a₂)) :
    ∀ {a₁ : A₁} {a₂ : A₂}, R_A a₁ a₂ →
      ITreeSim R_B (Aeneas.ITree.loop step₁ a₁) (Aeneas.ITree.loop step₂ a₂) := by
  have allN : ∀ n : Nat, ∀ m ≤ n, ∀ a₁ a₂, R_A a₁ a₂ →
      ITreeSimN R_B m (Aeneas.ITree.loop step₁ a₁) (Aeneas.ITree.loop step₂ a₂) := by
    intro n
    induction n with
    | zero =>
      intro m hm _ _ _
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      trivial
    | succ n ih =>
      intro m hm a₁ a₂ ha
      by_cases hmn : m ≤ n
      · exact ih m hmn a₁ a₂ ha
      · have hmeq : m = n + 1 := by omega
        subst hmeq
        rw [Aeneas.ITree.loop_eq_loopAux, Aeneas.ITree.loop_eq_loopAux]
        exact loopAux_simN_hom step₁ step₂ (n + 1)
          (fun k hk => ih k (Nat.le_of_lt_succ hk))
          (step₁ a₁) (step₂ a₂) (hstep a₁ a₂ ha (n + 1))
  intro a₁ a₂ ha n
  exact allN n n (Nat.le_refl n) a₁ a₂ ha

/-- Relational state-projection homomorphism for `Aeneas.ITree.loop ... >>= cont`,
    concluding propositional equality (`=`) of the outer `ITree` computations! -/
theorem bind_loop_sim_hom {E : Effect.{0}} {A₁ A₂ B₁ B₂ R : Type}
    (R_A : A₁ → A₂ → Prop) (R_B : B₁ → B₂ → Prop)
    (step₁ : A₁ → ITree E (A₁ ⊕ B₁))
    (step₂ : A₂ → ITree E (A₂ ⊕ B₂))
    (cont₁ : B₁ → ITree E R)
    (cont₂ : B₂ → ITree E R)
    {init₁ : A₁} {init₂ : A₂}
    (hinit : R_A init₁ init₂)
    (hstep : ∀ a₁ a₂, R_A a₁ a₂ → ITreeSim (SumRel R_A R_B) (step₁ a₁) (step₂ a₂))
    (hcont : ∀ b₁ b₂, R_B b₁ b₂ → cont₁ b₁ = cont₂ b₂) :
    (Aeneas.ITree.loop step₁ init₁ >>= cont₁) = (Aeneas.ITree.loop step₂ init₂ >>= cont₂) := by
  refine ITreeSim.eq_of_eq (ITreeSim.bind (loop_sim_hom R_A R_B step₁ step₂ hstep hinit) ?_)
  intro b₁ b₂ hrb
  exact ITreeSim.of_eq (hcont b₁ b₂ hrb)

/-- Functional state-projection homomorphism for standalone `Aeneas.ITree.loop`. -/
theorem loop_state_hom {E : Effect.{0}} {Env CleanS ExitEnv CleanB : Type}
    (enc : CleanS → Env) (encExit : CleanB → ExitEnv)
    (rawStep : Env → ITree E (Env ⊕ ExitEnv))
    (cleanStep : CleanS → ITree E (CleanS ⊕ CleanB))
    (hstep : ∀ s : CleanS,
      rawStep (enc s) =
        (cleanStep s >>= fun
          | .inl s' => pure (.inl (enc s'))
          | .inr b => pure (.inr (encExit b))))
    (s₀ : CleanS) :
    Aeneas.ITree.loop rawStep (enc s₀) =
      (Aeneas.ITree.loop cleanStep s₀ >>= fun b => pure (encExit b)) := by
  have hL : (Aeneas.ITree.loop rawStep (enc s₀) >>= fun ex => pure ex) =
      (Aeneas.ITree.loop cleanStep s₀ >>= fun b => pure (encExit b)) := by
    refine bind_loop_sim_hom (fun e s => e = enc s) (fun ex b => ex = encExit b)
      rawStep cleanStep (fun ex => pure ex) (fun b => pure (encExit b)) rfl ?_ ?_
    · intro e s hes
      subst hes
      rw [hstep s]
      conv => rhs; rw [← bind_pure_right_eq (cleanStep s)]
      refine ITreeSim.bind_same_left (cleanStep s) fun r => ?_
      cases r with
      | inl s' => exact ITreeSim.pure (by dsimp [SumRel])
      | inr b => exact ITreeSim.pure (by dsimp [SumRel])
    · intro ex b hexb
      rw [hexb]
  simpa only [bind_pure_right_eq] using hL

/-- Functional state-projection homomorphism for `Aeneas.ITree.loop ... >>= cont`. -/
theorem bind_loop_state_hom {E : Effect.{0}} {Env CleanS ExitEnv CleanB R : Type}
    (enc : CleanS → Env) (encExit : CleanB → ExitEnv)
    (rawStep : Env → ITree E (Env ⊕ ExitEnv))
    (cleanStep : CleanS → ITree E (CleanS ⊕ CleanB))
    (rawCont : ExitEnv → ITree E R)
    (cleanCont : CleanB → ITree E R)
    (hstep : ∀ s : CleanS,
      rawStep (enc s) =
        (cleanStep s >>= fun
          | .inl s' => pure (.inl (enc s'))
          | .inr b => pure (.inr (encExit b))))
    (hcont : ∀ b : CleanB, rawCont (encExit b) = cleanCont b)
    (s₀ : CleanS) :
    (Aeneas.ITree.loop rawStep (enc s₀) >>= rawCont) =
      (Aeneas.ITree.loop cleanStep s₀ >>= cleanCont) := by
  rw [loop_state_hom enc encExit rawStep cleanStep hstep s₀, bind_assoc_eq]
  refine itree_bind_congr_right _ fun b => ?_
  rw [bind_pure_eq]
  exact hcont b

end LoopStateProjection

/-! ## Section 4: `CallE` & Productive `.tau`-Guarded `ITree.mrec` Recursive Function Combinator -/

section MutualRecursion

/-- Effect signature for (mutually or self-) recursive function calls indexed by `F`. -/
@[implicit_reducible]
def CallE (F : Type) (Args : F → Type) (Ret : F → Type) : Effect.{0} where
  I := Σ fn : F, Args fn
  O p := Ret p.1

/-- Trigger a recursive call to `fn` with argument `x` inside any effect stack containing `CallE`. -/
def recCall {F : Type} {Args : F → Type} {Ret : F → Type}
    {E : Effect.{0}} [CallE F Args Ret -< E] (fn : F) (x : Args fn) : ITree E (Ret fn) :=
  Effect.trigger (CallE F Args Ret) ⟨fn, x⟩

/-- Lift a non-recursive `ITree E R` into `ITree (E_call ⊕ₑ E) R`. -/
def liftRightE {E_call E : Effect.{0}} {R : Type} (t : ITree E R) : ITree (E_call ⊕ₑ E) R :=
  _root_.ITree.ITree.interp
    (fun i => ITree.vis (E := E_call ⊕ₑ E) (Sum.inr i) (fun o => pure o)) t

@[simp] theorem liftRightE_pure {E_call E : Effect.{0}} {R : Type} (r : R) :
    liftRightE (E_call := E_call) (pure r : ITree E R) = pure r := by
  simp [liftRightE]

@[simp] theorem liftRightE_ret {E_call E : Effect.{0}} {R : Type} (r : R) :
    liftRightE (E_call := E_call) (_root_.ITree.ITree.ret r : ITree E R) =
      _root_.ITree.ITree.ret r :=
  liftRightE_pure r

@[simp] theorem liftRightE_tau {E_call E : Effect.{0}} {R : Type} (t : ITree E R) :
    liftRightE (E_call := E_call) (ITree.tau t) = ITree.tau (liftRightE t) := by
  simp [liftRightE]

@[simp] theorem liftRightE_vis {E_call E : Effect.{0}} {R : Type}
    (i : E.I) (k : E.O i → ITree E R) :
    liftRightE (E_call := E_call) (ITree.vis i k) =
      ITree.vis (E := E_call ⊕ₑ E) (Sum.inr i) (fun o => liftRightE (k o)) := by
  simp only [liftRightE, _root_.ITree.interp_vis, _root_.ITree.vis_bind, bind_pure_eq]

theorem liftRightE_bind {E_call E : Effect.{0}} {α β : Type}
    (t : ITree E α) (k : α → ITree E β) :
    liftRightE (E_call := E_call) (t >>= k) =
      (liftRightE t >>= fun a => liftRightE (k a)) := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    cases t using _root_.ITree.ITree.cases with
    | ret a =>
      simp only [bind_pure_eq, liftRightE_pure]
    | tau u =>
      simp only [bind_tau_eq, liftRightE_tau, _root_.ITree.tau_approx_1]
      exact congrArg ITreeF.tau (ih u)
    | vis i f =>
      simp only [bind_vis_eq, liftRightE_vis, _root_.ITree.vis_approx_1]
      exact congrArg (ITreeF.vis (E := E_call ⊕ₑ E) (Sum.inr i)) (funext fun o : E.O i => ih (f o))

/-- Single coalgebra step of `.tau`-guarded mutual recursion `mrec`, emitting one `.tau`
    on every `.inl ⟨fn, x⟩` recursive call event and passing `.inr` ambient events through. -/
def mrecStep {F : Type} {Args : F → Type} {Ret : F → Type} {E : Effect.{0}} {R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (t : ITree (CallE F Args Ret ⊕ₑ E) R) :
    ITreeF E R (ITree (CallE F Args Ret ⊕ₑ E) R) :=
  match t.unfold with
  | .ret r => .ret r
  | .tau t' => .tau t'
  | .vis (.inl ⟨fn, x⟩) k => .tau (D fn x >>= k)
  | .vis (.inr i) k => .vis i k

/-- Productive `.tau`-guarded mutual-recursion interpreter via `Coinductive.cofix`. -/
def mrec {F : Type} {Args : F → Type} {Ret : F → Type} {E : Effect.{0}} {R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn)) :
    ITree (CallE F Args Ret ⊕ₑ E) R → ITree E R :=
  Coinductive.cofix (ITreeF E R) (mrecStep D)

/-- Entry-point combinator defining recursive function `fn` from recursive body table `D`. -/
def mrecFn {F : Type} {Args : F → Type} {Ret : F → Type} {E : Effect.{0}}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (fn : F) (x : Args fn) : ITree E (Ret fn) :=
  mrec D (D fn x)

private theorem itreeF_map_ret_eq {E : Effect.{0}} {R α β : Type} (f : α → β) (r : R) :
    Coinductive.PF.map (ITreeF E R) f (.ret r) = .ret r := by
  simp [Coinductive.PF.map, Coinductive.PF.pack, Coinductive.PF.unpack]

private theorem itreeF_map_tau_eq {E : Effect.{0}} {R α β : Type} (f : α → β) (x : α) :
    Coinductive.PF.map (ITreeF E R) f (.tau x) = .tau (f x) := by
  simp [Coinductive.PF.map, Coinductive.PF.pack, Coinductive.PF.unpack]

private theorem itreeF_map_vis_eq {E : Effect.{0}} {R α β : Type}
    (f : α → β) (i : E.I) (k : E.O i → α) :
    Coinductive.PF.map (ITreeF E R) f (.vis i k) = .vis i (fun o => f (k o)) := by
  simp [Coinductive.PF.map, Coinductive.PF.pack, Coinductive.PF.unpack]
  rfl

theorem mrec_unfold {F : Type} {Args : F → Type} {Ret : F → Type} {E : Effect.{0}} {R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (t : ITree (CallE F Args Ret ⊕ₑ E) R) :
    (mrec D t).unfold =
      match t.unfold with
      | .ret r => .ret r
      | .tau t' => .tau (mrec D t')
      | .vis (.inl ⟨fn, x⟩) k => .tau (mrec D (D fn x >>= k))
      | .vis (.inr i) k => .vis i (fun o => mrec D (k o)) := by
  rw [mrec, Coinductive.cofix_eq]
  change Coinductive.CoInd.unfold (ITreeF E R)
      (Coinductive.CoInd.fold (ITreeF E R)
        (Coinductive.PF.map (ITreeF E R) (mrec D) (mrecStep D t))) = _
  rw [Coinductive.unfold_fold]
  dsimp only [mrecStep]
  cases t.unfold with
  | ret r => exact itreeF_map_ret_eq _ r
  | tau t' => exact itreeF_map_tau_eq _ t'
  | vis s k =>
    cases s with
    | inl p => exact itreeF_map_tau_eq _ _
    | inr i => exact itreeF_map_vis_eq _ i k

@[simp] theorem mrec_ret {F : Type} {Args : F → Type} {Ret : F → Type} {E : Effect.{0}} {R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn)) (r : R) :
    mrec D (_root_.ITree.ITree.ret r) = _root_.ITree.ITree.ret r := by
  rw [mrec, Coinductive.cofix_eq]
  simp only [mrecStep, _root_.ITree.unfold_ret, itreeF_map_ret_eq]
  rfl

@[simp] theorem mrec_pure {F : Type} {Args : F → Type} {Ret : F → Type} {E : Effect.{0}} {R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn)) (r : R) :
    mrec D (pure r) = pure r :=
  mrec_ret D r

@[simp] theorem mrec_tau {F : Type} {Args : F → Type} {Ret : F → Type} {E : Effect.{0}} {R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (t : ITree (CallE F Args Ret ⊕ₑ E) R) :
    mrec D (ITree.tau t) = ITree.tau (mrec D t) := by
  rw [mrec, Coinductive.cofix_eq]
  simp only [mrecStep, _root_.ITree.unfold_tau, itreeF_map_tau_eq]
  rfl

@[simp] theorem mrec_vis_inl {F : Type} {Args : F → Type} {Ret : F → Type} {E : Effect.{0}} {R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (fn : F) (x : Args fn)
    (k : Ret fn → ITree (CallE F Args Ret ⊕ₑ E) R) :
    mrec D (ITree.vis (Sum.inl ⟨fn, x⟩) k) = ITree.tau (mrec D (D fn x >>= k)) := by
  rw [mrec, Coinductive.cofix_eq]
  simp only [mrecStep, _root_.ITree.unfold_vis, itreeF_map_tau_eq]
  rfl

@[simp] theorem mrec_vis_inr {F : Type} {Args : F → Type} {Ret : F → Type} {E : Effect.{0}} {R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (i : E.I) (k : E.O i → ITree (CallE F Args Ret ⊕ₑ E) R) :
    mrec D (ITree.vis (Sum.inr i) k) = ITree.vis i (fun o => mrec D (k o)) := by
  rw [mrec, Coinductive.cofix_eq]
  simp only [mrecStep, _root_.ITree.unfold_vis, itreeF_map_vis_eq]
  rfl

theorem mrec_bind {F : Type} {Args : F → Type} {Ret : F → Type} {E : Effect.{0}} {α β : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (t : ITree (CallE F Args Ret ⊕ₑ E) α)
    (k : α → ITree (CallE F Args Ret ⊕ₑ E) β) :
    mrec D (t >>= k) = (mrec D t >>= fun a => mrec D (k a)) := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    cases t using _root_.ITree.ITree.cases with
    | ret a =>
      simp only [bind_pure_eq, mrec_pure]
    | tau u =>
      simp only [bind_tau_eq, mrec_tau, _root_.ITree.tau_approx_1]
      exact congrArg ITreeF.tau (ih u)
    | vis s f =>
      cases s with
      | inl p =>
        rcases p with ⟨fn, x⟩
        simp only [bind_vis_eq, mrec_vis_inl, bind_tau_eq, _root_.ITree.tau_approx_1]
        have hassoc : (D fn x >>= fun o : Ret fn => f o >>= k) = ((D fn x >>= f) >>= k) :=
          (bind_assoc_eq (D fn x) f k).symm
        change ITreeF.tau ((mrec D (D fn x >>= fun o : Ret fn => f o >>= k)).approx n) = _
        rw [hassoc]
        exact congrArg ITreeF.tau (ih (D fn x >>= f))
      | inr i =>
        simp only [bind_vis_eq, mrec_vis_inr, _root_.ITree.vis_approx_1]
        exact congrArg (ITreeF.vis i) (funext fun o => ih (f o))

@[simp] theorem mrec_recCall {F : Type} {Args : F → Type} {Ret : F → Type} {E : Effect.{0}}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (fn : F) (x : Args fn) :
    mrec D (recCall (E := CallE F Args Ret ⊕ₑ E) fn x) = ITree.tau (mrecFn D fn x) := by
  unfold recCall Effect.trigger
  dsimp only [Subeffect.map]
  rw [mrec_vis_inl]
  have hp : (D fn x >>= fun o : Ret fn => pure o) = D fn x :=
    bind_pure_right_eq (D fn x)
  exact congrArg (fun u => ITree.tau (mrec D u)) hp

@[simp] theorem mrec_liftRightE {F : Type} {Args : F → Type} {Ret : F → Type} {E : Effect.{0}} {R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (t : ITree E R) :
    mrec D (liftRightE t) = t := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    cases t using _root_.ITree.ITree.cases with
    | ret r => simp
    | tau u =>
      simp only [liftRightE_tau, mrec_tau, _root_.ITree.tau_approx_1]
      exact congrArg ITreeF.tau (ih u)
    | vis i k =>
      simp only [liftRightE_vis, mrec_vis_inr, _root_.ITree.vis_approx_1]
      exact congrArg (ITreeF.vis i) (funext fun o => ih (k o))

@[simp] theorem mrec_term {F : Type} {Args : F → Type} {Ret : F → Type}
    {E : Effect.{0}} [termE -< E] {R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (info : TerminationInfo) :
    mrec D (MiniRust.Iris.TermE.term info : ITree (CallE F Args Ret ⊕ₑ E) R) =
      (MiniRust.Iris.TermE.term info : ITree E R) := by
  unfold MiniRust.Iris.TermE.term Effect.trigger
  dsimp only [Subeffect.map]
  simp only [bind_vis_eq, mrec_vis_inr]
  congr 1
  funext o
  have hemp : PEmpty := (Subeffect.map (E₁ := termE) (E₂ := E) info).2 o
  exact nomatch hemp

@[simp] theorem mrec_panic {F : Type} {Args : F → Type} {Ret : F → Type}
    {E : Effect.{0}} [termE -< E] {R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn)) :
    mrec D (Aeneas.ITree.panic : ITree (CallE F Args Ret ⊕ₑ E) R) = Aeneas.ITree.panic :=
  mrec_term D .Abort

@[simp] theorem mrec_ub {F : Type} {Args : F → Type} {Ret : F → Type}
    {E : Effect.{0}} [termE -< E] {R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn)) (msg : String) :
    mrec D (Aeneas.ITree.ub msg : ITree (CallE F Args Ret ⊕ₑ E) R) = Aeneas.ITree.ub msg :=
  mrec_term D (.Ub msg)

@[simp] theorem mrec_exitStop {F : Type} {Args : F → Type} {Ret : F → Type}
    {E : Effect.{0}} [termE -< E] {R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn)) :
    mrec D (Aeneas.ITree.exitStop : ITree (CallE F Args Ret ⊕ₑ E) R) = Aeneas.ITree.exitStop :=
  mrec_term D .MachineStop

theorem mrec_ite_dist {F : Type} {Args : F → Type} {Ret : F → Type} {E : Effect.{0}} {R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (c : Prop) [Decidable c] (t f : ITree (CallE F Args Ret ⊕ₑ E) R) :
    mrec D (if c then t else f) = (if c then mrec D t else mrec D f) := by
  by_cases hc : c <;> simp [hc]

theorem mrec_dite_dist {F : Type} {Args : F → Type} {Ret : F → Type} {E : Effect.{0}} {R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (c : Prop) [Decidable c]
    (t : c → ITree (CallE F Args Ret ⊕ₑ E) R)
    (f : ¬c → ITree (CallE F Args Ret ⊕ₑ E) R) :
    mrec D (if h : c then t h else f h) = (if h : c then mrec D (t h) else mrec D (f h)) := by
  by_cases hc : c <;> simp [hc]

theorem mrec_bool_casesOn {F : Type} {Args : F → Type} {Ret : F → Type} {E : Effect.{0}} {R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (b : Bool) (f t : ITree (CallE F Args Ret ⊕ₑ E) R) :
    mrec D (Bool.casesOn (motive := fun _ => ITree (CallE F Args Ret ⊕ₑ E) R) b f t) =
      Bool.casesOn (motive := fun _ => ITree E R) b (mrec D f) (mrec D t) := by
  cases b <;> rfl

theorem mrec_option_casesOn {F : Type} {Args : F → Type} {Ret : F → Type}
    {E : Effect.{0}} {γ R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (o : Option γ)
    (fn : ITree (CallE F Args Ret ⊕ₑ E) R)
    (fs : γ → ITree (CallE F Args Ret ⊕ₑ E) R) :
    mrec D (Option.casesOn (motive := fun _ => ITree (CallE F Args Ret ⊕ₑ E) R) o fn fs) =
      Option.casesOn (motive := fun _ => ITree E R) o (mrec D fn) (fun x => mrec D (fs x)) := by
  cases o <;> rfl

theorem mrec_sum_casesOn {F : Type} {Args : F → Type} {Ret : F → Type}
    {E : Effect.{0}} {γ₁ γ₂ R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (s : γ₁ ⊕ γ₂)
    (fl : γ₁ → ITree (CallE F Args Ret ⊕ₑ E) R)
    (fr : γ₂ → ITree (CallE F Args Ret ⊕ₑ E) R) :
    mrec D (Sum.casesOn (motive := fun _ => ITree (CallE F Args Ret ⊕ₑ E) R) s fl fr) =
      Sum.casesOn (motive := fun _ => ITree E R) s (fun a => mrec D (fl a)) (fun b => mrec D (fr b)) := by
  cases s <;> rfl

theorem mrec_prod_casesOn {F : Type} {Args : F → Type} {Ret : F → Type}
    {E : Effect.{0}} {γ₁ γ₂ R : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (p : γ₁ × γ₂)
    (f : γ₁ → γ₂ → ITree (CallE F Args Ret ⊕ₑ E) R) :
    mrec D (Prod.casesOn (motive := fun _ => ITree (CallE F Args Ret ⊕ₑ E) R) p f) =
      Prod.casesOn (motive := fun _ => ITree E R) p (fun a b => mrec D (f a b)) := by
  cases p
  rfl

private theorem mrec_loopAux_simN {F : Type} {Args : F → Type} {Ret : F → Type}
    {E : Effect.{0}} {A B : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (body : A → ITree (CallE F Args Ret ⊕ₑ E) (A ⊕ B)) :
    ∀ (n : Nat),
      (∀ m < n, ∀ a : A,
        ITreeSimN (· = ·) m
          (mrec D (Aeneas.ITree.loop body a))
          (Aeneas.ITree.loop (fun x => mrec D (body x)) a)) →
      ∀ (t : ITree (CallE F Args Ret ⊕ₑ E) (A ⊕ B)),
        ITreeSimN (· = ·) n
          (mrec D (Aeneas.ITree.loopAux body t))
          (Aeneas.ITree.loopAux (fun x => mrec D (body x)) (mrec D t))
  | 0, _, _ => trivial
  | n + 1, ihLoop, t => by
    dsimp only [ITreeSimN]
    rw [mrec_unfold, Aeneas.ITree.loopAux_unfold, Aeneas.ITree.loopAux_unfold, mrec_unfold]
    cases ht : t.unfold with
    | ret r =>
      cases r with
      | inl a' =>
        dsimp only
        exact ihLoop n (Nat.lt_succ_self n) a'
      | inr b =>
        dsimp only
    | tau t' =>
      dsimp only
      exact mrec_loopAux_simN D body n
        (fun m hm => ihLoop m (Nat.lt_trans hm (Nat.lt_succ_self n))) t'
    | vis s k =>
      cases s with
      | inl p =>
        rcases p with ⟨fn, x⟩
        dsimp only
        have hbind : (D fn x >>= fun r : Ret fn => Aeneas.ITree.loopAux body (k r)) =
            Aeneas.ITree.loopAux body (D fn x >>= k) :=
          (Aeneas.ITree.loopAux_bind body (D fn x) k).symm
        change ITreeSimN (· = ·) n
          (mrec D (D fn x >>= fun r : Ret fn => Aeneas.ITree.loopAux body (k r)))
          (Aeneas.ITree.loopAux (fun x => mrec D (body x)) (mrec D (D fn x >>= k)))
        rw [hbind]
        exact mrec_loopAux_simN D body n
          (fun m hm => ihLoop m (Nat.lt_trans hm (Nat.lt_succ_self n))) (D fn x >>= k)
      | inr i =>
        dsimp only
        refine ⟨rfl, fun o => ?_⟩
        exact mrec_loopAux_simN D body n
          (fun m hm => ihLoop m (Nat.lt_trans hm (Nat.lt_succ_self n))) (k o)

/-- `mrec` distributes cleanly through `Aeneas.ITree.loop` (essential for recursive functions
    containing loops such as `sum_tree`!). -/
theorem mrec_loop {F : Type} {Args : F → Type} {Ret : F → Type}
    {E : Effect.{0}} {A B : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (body : A → ITree (CallE F Args Ret ⊕ₑ E) (A ⊕ B))
    (init : A) :
    mrec D (Aeneas.ITree.loop body init) =
      Aeneas.ITree.loop (fun a => mrec D (body a)) init := by
  have allN : ∀ n : Nat, ∀ m ≤ n, ∀ a : A,
      ITreeSimN (· = ·) m
        (mrec D (Aeneas.ITree.loop body a))
        (Aeneas.ITree.loop (fun x => mrec D (body x)) a) := by
    intro n
    induction n with
    | zero =>
      intro m hm _
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      trivial
    | succ n ih =>
      intro m hm a
      by_cases hmn : m ≤ n
      · exact ih m hmn a
      · have hmeq : m = n + 1 := by omega
        subst hmeq
        rw [Aeneas.ITree.loop_eq_loopAux, Aeneas.ITree.loop_eq_loopAux]
        exact mrec_loopAux_simN D body (n + 1)
          (fun k hk => ih k (Nat.le_of_lt_succ hk)) (body a)
  exact ITreeSim.eq_of_eq (fun n => allN n n (Nat.le_refl n) init)

/-- Wrap a `PolyFnITreeModel` in a single `.tau` step so self-recursive / mutually-recursive
    intra-crate `CrateCalleeModel` entries match `mrec_recCall` (`mrec D (recCall fn x) = .tau (mrecFn D fn x)`)
    with exact kernel propositional equality (`=`). -/
noncomputable def tauWrapPolyModel {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (f : PolyFnITreeModel Eff krate fd adtMap aliasFuel) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts args =>
    ITree.tau (f tyCarriers constVals layouts dicts args)

end MutualRecursion

/-! ## Section 5: Pure Relational, `SlotValMap`, Carrier Unfolding, & Signature-Slot Bridge Theorems -/

section PureNormAndCarrierSteps

theorem decide_iff_eq {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p
  · have hq : q := h.mp hp; simp [hp, hq]
  · have hnq : ¬q := fun hq => hp (h.mpr hq); simp [hp, hnq]

theorem bool_beq_true_eq (b : Bool) : (b == true) = b := by
  cases b <;> rfl

theorem bool_beq_false_eq (b : Bool) : (b == false) = !b := by
  cases b <;> rfl

theorem decide_eq_true_ite {α : Type _} (p : Prop) [Decidable p] (t f : α) :
    (if decide p = true then t else f) = (if p then t else f) := by
  by_cases hp : p <;> simp [hp]

theorem bool_casesOn_to_ite {α : Type _} (b : Bool) (f t : α) :
    Bool.casesOn (motive := fun _ => α) b f t = (if b = true then t else f) := by
  cases b <;> rfl

theorem bool_casesOn_decide {α : Type _} (p : Prop) [Decidable p] (f t : α) :
    Bool.casesOn (motive := fun _ => α) (decide p) f t = (if p then t else f) := by
  by_cases hp : p <;> simp [hp]

theorem ord_compare_eq_beq_u {ptrBits : Nat} {ty : UIntTy} (l r : UScalar ptrBits ty) :
    (compare l.val r.val == Ordering.eq) = (l == r) := by
  by_cases h : l = r
  · subst h; simp [compare, Ord.compare, compareOfLessAndEq]
  · have hval : l.val ≠ r.val := fun hv => h ((UScalar.eq_iff_val_eq l r).mpr hv)
    have hbf : (l == r) = false := beq_false_of_ne h
    rw [hbf]
    by_cases hlt : l.val < r.val
    · simp [compare, Ord.compare, compareOfLessAndEq, hlt]
    · simp [compare, Ord.compare, compareOfLessAndEq, hlt, hval]

theorem ord_compare_ne_bne_u {ptrBits : Nat} {ty : UIntTy} (l r : UScalar ptrBits ty) :
    (compare l.val r.val != Ordering.eq) = (l != r) := by
  simp only [bne, ord_compare_eq_beq_u]

theorem ord_compare_lt_u {ptrBits : Nat} {ty : UIntTy} (l r : UScalar ptrBits ty) :
    (compare l.val r.val == Ordering.lt) = decide (l < r) := by
  rw [decide_iff_eq (UScalar.lt_iff l r)]
  by_cases hlt : l.val < r.val
  · simp [compare, Ord.compare, compareOfLessAndEq, hlt]
  · by_cases heq : l.val = r.val <;> simp [compare, Ord.compare, compareOfLessAndEq, hlt, heq]

theorem ord_compare_le_u {ptrBits : Nat} {ty : UIntTy} (l r : UScalar ptrBits ty) :
    (compare l.val r.val != Ordering.gt) = decide (l ≤ r) := by
  rw [decide_iff_eq (UScalar.le_iff l r)]
  by_cases hlt : l.val < r.val
  · have hle : l.val ≤ r.val := Int.le_of_lt hlt
    simp [compare, Ord.compare, compareOfLessAndEq, hlt, hle]
  · by_cases heq : l.val = r.val
    · simp [compare, Ord.compare, compareOfLessAndEq, heq]
    · have hnotle : ¬(l.val ≤ r.val) := by omega
      simp [compare, Ord.compare, compareOfLessAndEq, hlt, heq, hnotle]

theorem ord_compare_gt_u {ptrBits : Nat} {ty : UIntTy} (l r : UScalar ptrBits ty) :
    (compare l.val r.val == Ordering.gt) = decide (r < l) := by
  rw [decide_iff_eq (UScalar.lt_iff r l)]
  by_cases hlt : l.val < r.val
  · have hnot : ¬(r.val < l.val) := by omega
    simp [compare, Ord.compare, compareOfLessAndEq, hlt, hnot]
  · by_cases heq : l.val = r.val
    · simp [compare, Ord.compare, compareOfLessAndEq, heq]
    · have hgt : r.val < l.val := by omega
      simp [compare, Ord.compare, compareOfLessAndEq, hlt, heq, hgt]

theorem ord_compare_ge_u {ptrBits : Nat} {ty : UIntTy} (l r : UScalar ptrBits ty) :
    (compare l.val r.val != Ordering.lt) = decide (r ≤ l) := by
  rw [decide_iff_eq (UScalar.le_iff r l)]
  by_cases hlt : l.val < r.val
  · have hnot : ¬(r.val ≤ l.val) := by omega
    simp [compare, Ord.compare, compareOfLessAndEq, hlt, hnot]
  · have hge : r.val ≤ l.val := by omega
    by_cases heq : l.val = r.val <;> simp [compare, Ord.compare, compareOfLessAndEq, hlt, heq, hge]

theorem ord_compare_eq_beq_i {ptrBits : Nat} {ty : IntTy} (l r : IScalar ptrBits ty) :
    (compare l.val r.val == Ordering.eq) = (l == r) := by
  by_cases h : l = r
  · subst h; simp [compare, Ord.compare, compareOfLessAndEq]
  · have hval : l.val ≠ r.val := fun hv => h ((IScalar.eq_iff_val_eq l r).mpr hv)
    have hbf : (l == r) = false := beq_false_of_ne h
    rw [hbf]
    by_cases hlt : l.val < r.val
    · simp [compare, Ord.compare, compareOfLessAndEq, hlt]
    · simp [compare, Ord.compare, compareOfLessAndEq, hlt, hval]

theorem ord_compare_ne_bne_i {ptrBits : Nat} {ty : IntTy} (l r : IScalar ptrBits ty) :
    (compare l.val r.val != Ordering.eq) = (l != r) := by
  simp only [bne, ord_compare_eq_beq_i]

theorem ord_compare_lt_i {ptrBits : Nat} {ty : IntTy} (l r : IScalar ptrBits ty) :
    (compare l.val r.val == Ordering.lt) = decide (l < r) := by
  rw [decide_iff_eq (IScalar.lt_iff l r)]
  by_cases hlt : l.val < r.val
  · simp [compare, Ord.compare, compareOfLessAndEq, hlt]
  · by_cases heq : l.val = r.val <;> simp [compare, Ord.compare, compareOfLessAndEq, hlt, heq]

theorem ord_compare_le_i {ptrBits : Nat} {ty : IntTy} (l r : IScalar ptrBits ty) :
    (compare l.val r.val != Ordering.gt) = decide (l ≤ r) := by
  rw [decide_iff_eq (IScalar.le_iff l r)]
  by_cases hlt : l.val < r.val
  · have hle : l.val ≤ r.val := Int.le_of_lt hlt
    simp [compare, Ord.compare, compareOfLessAndEq, hlt, hle]
  · by_cases heq : l.val = r.val
    · simp [compare, Ord.compare, compareOfLessAndEq, heq]
    · have hnotle : ¬(l.val ≤ r.val) := by omega
      simp [compare, Ord.compare, compareOfLessAndEq, hlt, heq, hnotle]

theorem ord_compare_gt_i {ptrBits : Nat} {ty : IntTy} (l r : IScalar ptrBits ty) :
    (compare l.val r.val == Ordering.gt) = decide (r < l) := by
  rw [decide_iff_eq (IScalar.lt_iff r l)]
  by_cases hlt : l.val < r.val
  · have hnot : ¬(r.val < l.val) := by omega
    simp [compare, Ord.compare, compareOfLessAndEq, hlt, hnot]
  · by_cases heq : l.val = r.val
    · simp [compare, Ord.compare, compareOfLessAndEq, heq]
    · have hgt : r.val < l.val := by omega
      simp [compare, Ord.compare, compareOfLessAndEq, hlt, heq, hgt]

theorem ord_compare_ge_i {ptrBits : Nat} {ty : IntTy} (l r : IScalar ptrBits ty) :
    (compare l.val r.val != Ordering.lt) = decide (r ≤ l) := by
  rw [decide_iff_eq (IScalar.le_iff r l)]
  by_cases hlt : l.val < r.val
  · have hnot : ¬(r.val ≤ l.val) := by omega
    simp [compare, Ord.compare, compareOfLessAndEq, hlt, hnot]
  · have hge : r.val ≤ l.val := by omega
    by_cases heq : l.val = r.val <;> simp [compare, Ord.compare, compareOfLessAndEq, hlt, heq, hge]

theorem slotValMap_swapSym_single_proj_ne {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}
    (σ₀ σ₁ σ₂ : SymId) (ρ : RegionVar) (τ : SymTy) (v : ctx.carrier τ)
    (hne₁ : (σ₀ == σ₁) = false) (hne₂ : (σ₀ == σ₂) = false) :
    (((SlotValMap.empty ctx).insert (.proj σ₀ ρ) τ v).swapSym σ₁ σ₂) =
      (SlotValMap.empty ctx).insert (.proj σ₀ ρ) τ v := by
  funext k
  cases k with
  | proj σ ρ' =>
    dsimp only [SlotValMap.swapSym, SlotValMap.insert, SlotValMap.empty]
    by_cases h1 : (σ == σ₁) = true
    · have hs : σ = σ₁ := beq_iff_eq.mp h1; subst hs
      have h01 : (BackSlotKey.proj σ ρ' == BackSlotKey.proj σ₀ ρ) = false := by
        cases h : (BackSlotKey.proj σ ρ' == BackSlotKey.proj σ₀ ρ) with
        | false => rfl
        | true => have heq := beq_iff_eq.mp h; cases heq; simp at hne₁
      have h20 : (BackSlotKey.proj σ₂ ρ' == BackSlotKey.proj σ₀ ρ) = false := by
        cases h : (BackSlotKey.proj σ₂ ρ' == BackSlotKey.proj σ₀ ρ) with
        | false => rfl
        | true => have heq := beq_iff_eq.mp h; cases heq; simp at hne₂
      simp [h01, h20]
    · have h1f : (σ == σ₁) = false := Bool.eq_false_iff.mpr h1
      by_cases h2 : (σ == σ₂) = true
      · have hs : σ = σ₂ := beq_iff_eq.mp h2; subst hs
        have h02 : (BackSlotKey.proj σ ρ' == BackSlotKey.proj σ₀ ρ) = false := by
          cases h : (BackSlotKey.proj σ ρ' == BackSlotKey.proj σ₀ ρ) with
          | false => rfl
          | true => have heq := beq_iff_eq.mp h; cases heq; simp at hne₂
        have h10 : (BackSlotKey.proj σ₁ ρ' == BackSlotKey.proj σ₀ ρ) = false := by
          cases h : (BackSlotKey.proj σ₁ ρ' == BackSlotKey.proj σ₀ ρ) with
          | false => rfl
          | true => have heq := beq_iff_eq.mp h; cases heq; simp at hne₁
        simp [h1f, h02, h10]
      · have h2f : (σ == σ₂) = false := Bool.eq_false_iff.mpr h2
        simp [h1f, h2f]
  | _ => rfl

theorem slotValMap_mergeEdgeOut_single_right_empty {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}
    (id₁ id₂ newId : AbsId) (k₀ : BackSlotKey) (τ₀ : SymTy) (v₀ : ctx.carrier τ₀)
    (keepNonEdge : BackSlotKey → Bool)
    (hnotEdge : (match k₀ with | .edge _ _ _ => false | _ => true) = true)
    (hkeep : keepNonEdge k₀ = true) :
    SlotValMap.mergeEdgeOut id₁ id₂ newId
      ((SlotValMap.empty ctx).insert k₀ τ₀ v₀) (SlotValMap.empty ctx) keepNonEdge =
      (SlotValMap.empty ctx).insert k₀ τ₀ v₀ := by
  have hneEdge : ∀ p c idx, BackSlotKey.edge p c idx ≠ k₀ := by
    intro p c idx heq; subst heq; cases hnotEdge
  have hInsert (k : BackSlotKey) :
      (if keepNonEdge k = true then
        match (SlotValMap.empty ctx).insert k₀ τ₀ v₀ k with
        | some v => some v
        | none => SlotValMap.empty ctx k
       else none) =
      (SlotValMap.empty ctx).insert k₀ τ₀ v₀ k := by
    dsimp only [SlotValMap.insert, SlotValMap.empty]
    by_cases hk : k = k₀
    · subst hk; simp [hkeep]
    · simp [hk]
  funext k
  cases k with
  | edge p c idx => simp [SlotValMap.mergeEdgeOut, SlotValMap.insert, SlotValMap.empty, hneEdge]
  | loan ℓ => exact hInsert (.loan ℓ)
  | proj σ ρ => exact hInsert (.proj σ ρ)
  | loanInner ℓ ρ => exact hInsert (.loanInner ℓ ρ)
  | outerToPipe ℓ ρ => exact hInsert (.outerToPipe ℓ ρ)

theorem slotValMap_union_empty_right {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (m : SlotValMap ctx) :
    m.union (SlotValMap.empty ctx) = m := by
  funext k; dsimp only [SlotValMap.union, SlotValMap.empty]; cases m k <;> rfl

theorem slotValMap_union_empty_left {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (m : SlotValMap ctx) :
    (SlotValMap.empty ctx).union m = m := rfl

theorem slotValMap_swapLoan_single_proj {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}
    (ℓ₁ ℓ₂ : LLBC.Loan) (σ₀ : SymId) (ρ : RegionVar) (τ : SymTy) (v : ctx.carrier τ) :
    (((SlotValMap.empty ctx).insert (.proj σ₀ ρ) τ v).swapLoan ℓ₁ ℓ₂) =
      (SlotValMap.empty ctx).insert (.proj σ₀ ρ) τ v := by
  funext k; cases k <;> rfl

theorem prod_casesOn_eta {α β : Type _} {γ : Type _} (f : α × β → γ) :
    (fun p : α × β => Prod.casesOn (motive := fun _ => γ) p (fun a b => f (a, b))) = f := by
  funext ⟨a, b⟩; rfl

theorem cast_trans_same.{u} {α β : Sort u} (h₁ : α = β) (h₂ : β = α) (a : α) :
    cast h₂ (cast h₁ a) = a := by
  subst h₁; rfl

theorem cast_prod_mk {A₁ A₂ B₁ B₂ : Type} (h₁ : A₁ = B₁) (h₂ : A₂ = B₂)
    (h : (A₁ × A₂) = (B₁ × B₂)) (a₁ : A₁) (a₂ : A₂) :
    cast h (a₁, a₂) = (cast h₁ a₁, cast h₂ a₂) := by
  subst h₁; subst h₂
  exact cast_same h (a₁, a₂)

theorem cast_enumCarrier_mk {ts₁ ts₂ : List Type} (hTs : ts₁ = ts₂)
    (h : EnumCarrier ts₁ = EnumCarrier ts₂)
    (i : Fin ts₁.length) (v : ts₁[i]) :
    cast h (⟨i, v⟩ : EnumCarrier ts₁) =
      (⟨⟨i.val, hTs ▸ i.isLt⟩, cast (by subst hTs; rfl) v⟩ : EnumCarrier ts₂) := by
  subst hTs
  exact cast_same h ⟨i, v⟩

def enumCarrierTwoUnitMapIso {α β : Type} (iso : CarrierIso α β) :
    CarrierIso (EnumCarrier [Unit, α]) (EnumCarrier [Unit, β]) :=
  (CarrierIso.optionEnumCarrier (CarrierIso.refl α)).symm.trans (CarrierIso.optionEnumCarrier iso)

theorem attach_map_val_eq.{u, v} {α : Type u} {β : Type v} (xs : List α) (g : α → β) :
    (xs.attach.map fun x => g x.val) = xs.map g := by
  change List.map (g ∘ Subtype.val) xs.attach = xs.map g
  rw [← List.map_map]
  simp

theorem attach_map_cases_eq {α : Type _} {β : Type _} (xs : List α) (f : α → β) :
    (xs.attach.map fun ⟨x, _⟩ => f x) = xs.map f := by
  have h : (fun x : { x // x ∈ xs } => match x with | ⟨v, _⟩ => f v) = (f ∘ Subtype.val) := by
    funext ⟨v, _⟩; rfl
  rw [h, ← List.map_map]
  simp

section EvalHiCarrierCoreSteps
variable {Eff : Effect.{0}} {krate : Crate} {numTypes numConsts : Nat}
  {tc : Fin numTypes → Type} {cv : Fin numConsts → Int} {lay : Fin numTypes → RustLayout}
  {cd? : TraitClauseId → Option (TraitClauseDict Eff krate tc cv lay)}
  {adtMap : AdtCarrierMap} {fuel : Nat}

theorem evalHiCarrierCore_uint (uty : UIntTy) :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.scalar (.Integer (.Unsigned uty))) =
      UScalar 64 uty := by
  rw [evalHiCarrierCore.eq_def]

theorem evalHiCarrierCore_int (ity : IntTy) :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.scalar (.Integer (.Signed ity))) =
      IScalar 64 ity := by
  rw [evalHiCarrierCore.eq_def]

theorem evalHiCarrierCore_bool :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.scalar .Bool) = Bool := by
  rw [evalHiCarrierCore.eq_def]

theorem evalHiCarrierCore_char :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.scalar .Char) = Char := by
  rw [evalHiCarrierCore.eq_def]

theorem evalHiCarrierCore_float (fty : _) :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.scalar (.Float fty)) = Float := by
  rw [evalHiCarrierCore.eq_def]

theorem evalHiCarrierCore_rawPtr (inner : SymTy) (rk : RefKind) :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.rawPtr inner rk) = Usize := by
  rw [evalHiCarrierCore.eq_def]

theorem evalHiCarrierCore_fnDef (a : _) (b : _) :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.fnDef a b) = Unit := by
  rw [evalHiCarrierCore.eq_def]

theorem evalHiCarrierCore_never :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel .never = Empty := by
  rw [evalHiCarrierCore.eq_def]

theorem evalHiCarrierCore_ref (ρ : RegionVar) (inner : SymTy) (rk : RefKind) :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.ref ρ inner rk) =
      evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel inner := by
  conv => lhs; rw [evalHiCarrierCore.eq_def]

theorem evalHiCarrierCore_box (inner : SymTy) :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.box inner) =
      evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel inner := by
  conv => lhs; rw [evalHiCarrierCore.eq_def]

theorem evalHiCarrierCore_pattern (base : SymTy) (pat : _) :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.pattern base pat) =
      evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel base := by
  conv => lhs; rw [evalHiCarrierCore.eq_def]

theorem evalHiCarrierCore_typeVar_lt {vid : TypeVarId} (h : vid < numTypes) :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.typeVar vid) = tc ⟨vid, h⟩ := by
  rw [evalHiCarrierCore.eq_def]; simp [h]

theorem evalHiCarrierCore_array (elem : SymTy) (len : Nat) :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.array elem len) =
      List (evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel elem) := by
  conv => lhs; rw [evalHiCarrierCore.eq_def]

theorem evalHiCarrierCore_slice (elem : SymTy) :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.slice elem) =
      List (evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel elem) := by
  conv => lhs; rw [evalHiCarrierCore.eq_def]

theorem evalHiCarrierCore_tuple_nil :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.tuple []) = Unit := by
  rw [evalHiCarrierCore.eq_def]; rfl

theorem evalHiCarrierCore_tuple_singleton (t : SymTy) :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.tuple [t]) =
      evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel t := by
  conv => lhs; rw [evalHiCarrierCore.eq_def]
  rfl

theorem evalHiCarrierCore_tuple_cons2 (t₁ t₂ : SymTy) (rest : List SymTy) :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.tuple (t₁ :: t₂ :: rest)) =
      (evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel t₁ ×
       evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.tuple (t₂ :: rest))) := by
  conv => lhs; rw [evalHiCarrierCore.eq_def]
  conv => rhs; rhs; rw [evalHiCarrierCore.eq_def]
  simp only [attach_map_cases_eq, List.map, rightProdType]

def evalHiCarrierAdtRhs (krate : Crate) (adtMap : AdtCarrierMap)
    (id : TypeDeclId) (argCarriers : List Type) (cs : List Int) : Type :=
  match adtMap id argCarriers cs with
  | some T => T
  | none =>
    match (krate.typeDecls[id]?).join with
    | some td =>
      if isVecTypeDecl krate td then List (argCarriers.headD Unit)
      else if isArcTypeDecl krate td then argCarriers.headD Unit
      else if isCellTypeDecl krate td then CellId
      else if isSpinMutexTypeDecl krate td then MutexId
      else Unit
    | none => Unit

theorem evalHiCarrierCore_adt (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy)
    (cs : List Int) (trs : List SymTraitRef) :
    evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel (.adt id rs ts cs trs) =
      evalHiCarrierAdtRhs krate adtMap id
        (ts.map (evalHiCarrierCore Eff krate tc cv lay cd? adtMap fuel)) cs := by
  conv => lhs; rw [evalHiCarrierCore.eq_def]
  dsimp only [evalHiCarrierAdtRhs]
  rw [attach_map_cases_eq]
  rfl

theorem evalHiCarrierAdtRhs_of_some {krate : Crate} {adtMap : AdtCarrierMap}
    {id : TypeDeclId} {argCarriers : List Type} {cs : List Int} {T : Type}
    (h : adtMap id argCarriers cs = some T) :
    evalHiCarrierAdtRhs krate adtMap id argCarriers cs = T := by
  simp [evalHiCarrierAdtRhs, h]

end EvalHiCarrierCoreSteps

section EvalSymTyCarrierSteps
variable {krate : Crate} {aliasFuel : Nat} {extAdtMap : AdtCarrierMap} {tyArgs : List Type} {adtFuel : Nat}

@[simp] theorem evalSymTyCarrier_uint (uty : UIntTy) :
    evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel (.scalar (.Integer (.Unsigned uty))) = UScalar 64 uty := by
  rw [evalSymTyCarrier.eq_def]
@[simp] theorem evalSymTyCarrier_int (ity : IntTy) :
    evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel (.scalar (.Integer (.Signed ity))) = IScalar 64 ity := by
  rw [evalSymTyCarrier.eq_def]
@[simp] theorem evalSymTyCarrier_bool :
    evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel (.scalar .Bool) = Bool := by
  rw [evalSymTyCarrier.eq_def]
@[simp] theorem evalSymTyCarrier_char :
    evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel (.scalar .Char) = Char := by
  rw [evalSymTyCarrier.eq_def]
@[simp] theorem evalSymTyCarrier_float (fty : _) :
    evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel (.scalar (.Float fty)) = Float := by
  rw [evalSymTyCarrier.eq_def]
@[simp] theorem evalSymTyCarrier_rawPtr (inner : SymTy) (rk : RefKind) :
    evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel (.rawPtr inner rk) = Usize := by
  rw [evalSymTyCarrier.eq_def]
@[simp] theorem evalSymTyCarrier_fnDef (a : _) (b : _) :
    evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel (.fnDef a b) = Unit := by
  rw [evalSymTyCarrier.eq_def]
@[simp] theorem evalSymTyCarrier_never :
    evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel .never = Empty := by
  rw [evalSymTyCarrier.eq_def]
@[simp] theorem evalSymTyCarrier_ref (ρ : RegionVar) (inner : SymTy) (rk : RefKind) :
    evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel (.ref ρ inner rk) =
      evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel inner := by
  conv => lhs; rw [evalSymTyCarrier.eq_def]
@[simp] theorem evalSymTyCarrier_box (inner : SymTy) :
    evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel (.box inner) =
      evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel inner := by
  conv => lhs; rw [evalSymTyCarrier.eq_def]
@[simp] theorem evalSymTyCarrier_pattern (base : SymTy) (pat : _) :
    evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel (.pattern base pat) =
      evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel base := by
  conv => lhs; rw [evalSymTyCarrier.eq_def]
@[simp] theorem evalSymTyCarrier_typeVar (vid : TypeVarId) :
    evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel (.typeVar vid) = tyArgs.getD vid Unit := by
  rw [evalSymTyCarrier.eq_def]
@[simp] theorem evalSymTyCarrier_array (elem : SymTy) (len : Nat) :
    evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel (.array elem len) =
      List (evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel elem) := by
  conv => lhs; rw [evalSymTyCarrier.eq_def]
@[simp] theorem evalSymTyCarrier_slice (elem : SymTy) :
    evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel (.slice elem) =
      List (evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel elem) := by
  conv => lhs; rw [evalSymTyCarrier.eq_def]
@[simp] theorem evalSymTyCarrier_tuple (elems : List SymTy) :
    evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel (.tuple elems) =
      rightProdType (elems.map (evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel)) := by
  conv => lhs; rw [evalSymTyCarrier.eq_def]
  dsimp only
  rw [attach_map_cases_eq]

end EvalSymTyCarrierSteps

def checkCrateAdtEnumOk (krate : Crate) (aliasFuel : Nat) (id : TypeDeclId) (cs : List Int)
    (vRawTys : List (List SymTy)) : Bool :=
  match (krate.typeDecls[id]?).join with
  | none => false
  | some td =>
    !isCrateOpaqueOrBuiltinAdt krate td &&
    !(cs.length != td.generics.numConsts) &&
    !isAdtRecursive krate id &&
    (gtEnumAllRawFieldTys? krate aliasFuel id cs == some vRawTys)

theorem mkCrateAdtCarrierMap_of_enum {krate : Crate} {aliasFuel adtFuel : Nat} {id : TypeDeclId}
    {cs : List Int} {vRawTys : List (List SymTy)}
    (h : checkCrateAdtEnumOk krate aliasFuel id cs vRawTys = true)
    (argCarriers : List Type) :
    mkCrateAdtCarrierMapAux krate aliasFuel (fun _ _ _ => none) (adtFuel + 1) id argCarriers cs =
      some (EnumCarrier (vRawTys.map fun rawTys =>
        rightProdType (rawTys.map (evalSymTyCarrier krate aliasFuel (fun _ _ _ => none) argCarriers adtFuel)))) := by
  dsimp only [checkCrateAdtEnumOk, gtEnumAllRawFieldTys?] at h
  cases htd : (krate.typeDecls[id]?).join with
  | none => simp [htd] at h
  | some td =>
    simp only [htd, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    rcases h with ⟨⟨⟨hnop, hcs⟩, hnrec⟩, hv⟩
    simp only [Bind.bind, Option.bind, hnop, Bool.false_eq_true, ↓reduceIte] at hv
    cases hkd : td.kind with
    | Enum variants =>
      simp only [hkd] at hv
      rw [mkCrateAdtCarrierMapAux.eq_def]
      simp only [htd, hnop, hcs, hnrec, hkd, hv, Bool.false_eq_true, ↓reduceIte]
      congr 2
      rw [attach_map_val_eq vRawTys (fun rawTys => rightProdType (rawTys.attach.map fun x_1 => evalSymTyCarrier krate aliasFuel (fun _ _ _ => none) argCarriers adtFuel x_1.val))]
      refine List.map_congr_left fun rawTys _ => ?_
      rw [attach_map_val_eq rawTys (evalSymTyCarrier krate aliasFuel (fun _ _ _ => none) argCarriers adtFuel)]
    | _ => simp [hkd] at hv

def checkCrateAdtStructOk (krate : Crate) (aliasFuel : Nat) (id : TypeDeclId) (cs : List Int)
    (rawTys : List SymTy) : Bool :=
  match (krate.typeDecls[id]?).join with
  | none => false
  | some td =>
    !isCrateOpaqueOrBuiltinAdt krate td &&
    !(cs.length != td.generics.numConsts) &&
    !isAdtRecursive krate id &&
    (gtStructRawFieldTys? krate aliasFuel id cs == some rawTys)

theorem mkCrateAdtCarrierMap_of_struct {krate : Crate} {aliasFuel adtFuel : Nat} {id : TypeDeclId}
    {cs : List Int} {rawTys : List SymTy}
    (h : checkCrateAdtStructOk krate aliasFuel id cs rawTys = true)
    (argCarriers : List Type) :
    mkCrateAdtCarrierMapAux krate aliasFuel (fun _ _ _ => none) (adtFuel + 1) id argCarriers cs =
      some (rightProdType (rawTys.map (evalSymTyCarrier krate aliasFuel (fun _ _ _ => none) argCarriers adtFuel))) := by
  dsimp only [checkCrateAdtStructOk, gtStructRawFieldTys?] at h
  cases htd : (krate.typeDecls[id]?).join with
  | none => simp [htd] at h
  | some td =>
    simp only [htd, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    rcases h with ⟨⟨⟨hnop, hcs⟩, hnrec⟩, hr⟩
    simp only [Bind.bind, Option.bind, hnop, Bool.false_eq_true, ↓reduceIte] at hr
    cases hkd : td.kind with
    | Struct fields =>
      simp only [hkd] at hr
      rw [mkCrateAdtCarrierMapAux.eq_def]
      simp only [htd, hnop, hcs, hnrec, hkd, hr, Bool.false_eq_true, ↓reduceIte]
      rw [attach_map_val_eq rawTys (evalSymTyCarrier krate aliasFuel (fun _ _ _ => none) argCarriers adtFuel)]
    | _ => simp [hkd] at hr

def checkConcreteFnSigSlots (krate : Crate) (fd : FunDecl)
    (inTys : List SymTy) (outTy : SymTy) (hasMut : Bool)
    (regSlots : List (Bool × List SymTy × List SymTy × List SymTy × List SymTy)) : Bool :=
  match inferSigSlots? krate 64 fd with
  | none => false
  | some info =>
    (info.sig.inputs == inTys) &&
    (info.sig.output == outTy) &&
    (info.sig.hasNonStaticMutSignature == hasMut) &&
    ((info.outlivesDagOrder.map fun ρ =>
      (info.sig.nestedInnerRegions.contains ρ,
       pipeInSlotTysAt info ρ, pipeOutSlotTysAt info ρ,
       mainInSlotTysAt info ρ, mainOutSlotTysAt info ρ)) == regSlots)

@[reducible] def evalConcreteBackRegion (Eff : Effect.{0}) (krate : Crate) (fd : FunDecl)
    (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
    {lay : Fin fd.generics.numTypes → RustLayout} (dicts : TraitDictTuple Eff krate fd tc cv lay)
    (adtMap : AdtCarrierMap)
    (entry : Bool × List SymTy × List SymTy × List SymTy × List SymTy) : Type :=
  let (isNested, pIn, pOut, mIn, mOut) := entry
  if isNested then
    BackSlotClosure Eff krate fd tc cv dicts pIn pOut adtMap ×
    BackSlotClosure Eff krate fd tc cv dicts mIn mOut adtMap
  else
    BackSlotClosure Eff krate fd tc cv dicts mIn mOut adtMap

@[reducible] def evalConcreteReturnAndBack (Eff : Effect.{0}) (krate : Crate) (fd : FunDecl)
    (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
    {lay : Fin fd.generics.numTypes → RustLayout} (dicts : TraitDictTuple Eff krate fd tc cv lay)
    (adtMap : AdtCarrierMap)
    (outTy : SymTy) (hasMut : Bool)
    (regSlots : List (Bool × List SymTy × List SymTy × List SymTy × List SymTy)) : Type :=
  let retTy := evalHiCarrier krate fd tc cv dicts outTy adtMap 64
  if hasMut then
    retTy × rightProdType (regSlots.map (evalConcreteBackRegion Eff krate fd tc cv dicts adtMap))
  else
    retTy

theorem concreteParamTuple_eq {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {inTys : List SymTy} {outTy : SymTy} {hasMut : Bool}
    {regSlots : List (Bool × List SymTy × List SymTy × List SymTy × List SymTy)}
    (h : checkConcreteFnSigSlots krate fd inTys outTy hasMut regSlots = true)
    (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
    {lay : Fin fd.generics.numTypes → RustLayout} (dicts : TraitDictTuple Eff krate fd tc cv lay)
    (adtMap : AdtCarrierMap) :
    rightProdType (inTys.map (evalHiCarrier krate fd tc cv dicts · adtMap 64)) =
      ParamTuple krate fd tc cv dicts adtMap 64 := by
  dsimp only [checkConcreteFnSigSlots] at h
  cases hinf : inferSigSlots? krate 64 fd with
  | none => simp [hinf] at h
  | some info =>
    simp only [hinf, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hin, _⟩, _⟩, _⟩
    subst hin
    simp [ParamTuple, hinf]

theorem concreteReturnTuple_eq {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {inTys : List SymTy} {outTy : SymTy} {hasMut : Bool}
    {regSlots : List (Bool × List SymTy × List SymTy × List SymTy × List SymTy)}
    (h : checkConcreteFnSigSlots krate fd inTys outTy hasMut regSlots = true)
    (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
    {lay : Fin fd.generics.numTypes → RustLayout} (dicts : TraitDictTuple Eff krate fd tc cv lay)
    (adtMap : AdtCarrierMap) :
    evalConcreteReturnAndBack Eff krate fd tc cv dicts adtMap outTy hasMut regSlots =
      ReturnAndBackTuple Eff krate fd tc cv dicts adtMap 64 := by
  dsimp only [checkConcreteFnSigSlots] at h
  cases hinf : inferSigSlots? krate 64 fd with
  | none => simp [hinf] at h
  | some info =>
    simp only [hinf, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨_, hout⟩, hmut⟩, hregs⟩
    subst hout; subst hmut; subst hregs
    simp only [evalConcreteReturnAndBack, ReturnAndBackTuple, hinf, BackClosureTuple, List.map_map]
    rfl

@[cbv_eval] theorem cbv_cast_same.{u} {α : Sort u} (h : α = α) (a : α) :
    cast h a = a :=
  cast_same h a

@[cbv_eval] theorem cbv_cast_trans_eq.{u} {α β γ : Sort u} (h₁ : α = β) (h₂ : β = γ) (a : α) :
    cast h₂ (cast h₁ a) = cast (h₁.trans h₂) a :=
  cast_trans_eq h₁ h₂ a

@[cbv_eval] theorem cbv_evalIntBinOp_eq_u {ptrBits : Nat} (ty : UIntTy) (l r : UScalar ptrBits ty) :
    evalIntBinOp .Eq (.unsigned ty l) (.unsigned ty r) = .ok (.bool (l == r)) := by
  simp [evalIntBinOp, evalRelBinOp, ord_compare_eq_beq_u]

@[cbv_eval] theorem cbv_evalIntBinOp_ne_u {ptrBits : Nat} (ty : UIntTy) (l r : UScalar ptrBits ty) :
    evalIntBinOp .Ne (.unsigned ty l) (.unsigned ty r) = .ok (.bool (l != r)) := by
  simp [evalIntBinOp, evalRelBinOp, ord_compare_ne_bne_u]

@[cbv_eval] theorem cbv_evalIntBinOp_lt_u {ptrBits : Nat} (ty : UIntTy) (l r : UScalar ptrBits ty) :
    evalIntBinOp .Lt (.unsigned ty l) (.unsigned ty r) = .ok (.bool (decide (l < r))) := by
  simp [evalIntBinOp, evalRelBinOp, ord_compare_lt_u]

@[cbv_eval] theorem cbv_evalIntBinOp_le_u {ptrBits : Nat} (ty : UIntTy) (l r : UScalar ptrBits ty) :
    evalIntBinOp .Le (.unsigned ty l) (.unsigned ty r) = .ok (.bool (decide (l ≤ r))) := by
  simp [evalIntBinOp, evalRelBinOp, ord_compare_le_u]

@[cbv_eval] theorem cbv_evalIntBinOp_gt_u {ptrBits : Nat} (ty : UIntTy) (l r : UScalar ptrBits ty) :
    evalIntBinOp .Gt (.unsigned ty l) (.unsigned ty r) = .ok (.bool (decide (r < l))) := by
  simp [evalIntBinOp, evalRelBinOp, ord_compare_gt_u]

@[cbv_eval] theorem cbv_evalIntBinOp_ge_u {ptrBits : Nat} (ty : UIntTy) (l r : UScalar ptrBits ty) :
    evalIntBinOp .Ge (.unsigned ty l) (.unsigned ty r) = .ok (.bool (decide (r ≤ l))) := by
  simp [evalIntBinOp, evalRelBinOp, ord_compare_ge_u]

@[cbv_eval] theorem cbv_evalIntBinOp_eq_i {ptrBits : Nat} (ty : IntTy) (l r : IScalar ptrBits ty) :
    evalIntBinOp .Eq (.signed ty l) (.signed ty r) = .ok (.bool (l == r)) := by
  simp [evalIntBinOp, evalRelBinOp, ord_compare_eq_beq_i]

@[cbv_eval] theorem cbv_evalIntBinOp_ne_i {ptrBits : Nat} (ty : IntTy) (l r : IScalar ptrBits ty) :
    evalIntBinOp .Ne (.signed ty l) (.signed ty r) = .ok (.bool (l != r)) := by
  simp [evalIntBinOp, evalRelBinOp, ord_compare_ne_bne_i]

@[cbv_eval] theorem cbv_evalIntBinOp_lt_i {ptrBits : Nat} (ty : IntTy) (l r : IScalar ptrBits ty) :
    evalIntBinOp .Lt (.signed ty l) (.signed ty r) = .ok (.bool (decide (l < r))) := by
  simp [evalIntBinOp, evalRelBinOp, ord_compare_lt_i]

@[cbv_eval] theorem cbv_evalIntBinOp_le_i {ptrBits : Nat} (ty : IntTy) (l r : IScalar ptrBits ty) :
    evalIntBinOp .Le (.signed ty l) (.signed ty r) = .ok (.bool (decide (l ≤ r))) := by
  simp [evalIntBinOp, evalRelBinOp, ord_compare_le_i]

@[cbv_eval] theorem cbv_evalIntBinOp_gt_i {ptrBits : Nat} (ty : IntTy) (l r : IScalar ptrBits ty) :
    evalIntBinOp .Gt (.signed ty l) (.signed ty r) = .ok (.bool (decide (r < l))) := by
  simp [evalIntBinOp, evalRelBinOp, ord_compare_gt_i]

@[cbv_eval] theorem cbv_evalIntBinOp_ge_i {ptrBits : Nat} (ty : IntTy) (l r : IScalar ptrBits ty) :
    evalIntBinOp .Ge (.signed ty l) (.signed ty r) = .ok (.bool (decide (r ≤ l))) := by
  simp [evalIntBinOp, evalRelBinOp, ord_compare_ge_i]

end PureNormAndCarrierSteps

/-! ## Section 6: Marker-Clause-Permissive Mode-1 `evalHiCarrier` Substitution Bridge -/

section Mode1CarrierSubst

def shallowEmptyTraitDictTupleAux (Eff : Effect.{0}) (krate : Crate)
    {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type)
    (constVals : Fin numConsts → Int) (layouts : Fin numTypes → RustLayout) :
    (n : Nat) → TraitDictTupleAux Eff krate tyCarriers constVals layouts n
  | 0 => PUnit.unit
  | 1 => .empty
  | n + 2 => ⟨.empty, shallowEmptyTraitDictTupleAux Eff krate tyCarriers constVals layouts (n + 1)⟩

private theorem sh_map_attach_snd_eq {α β γ : Type _} (xs : List (α × β)) (f : β → γ) :
    (xs.attach.map fun ⟨⟨a, b⟩, _⟩ => (a, f b)) = xs.map fun (a, b) => (a, f b) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg ((p.1, f p.2) :: ·) ih

private theorem sh_findSome?_assoc_map {α : Type} (xs : List (AssocTypeId × α))
    (f : α → α) (g₁ g₂ : α → Type) (aid : AssocTypeId)
    (h : ∀ p ∈ xs, g₁ (f p.2) = g₂ p.2) :
    ((xs.map fun p => (p.1, f p.2)).attach.findSome? fun p => if p.1.1 == aid then some (g₁ p.1.2) else none) =
    (xs.attach.findSome? fun p => if p.1.1 == aid then some (g₂ p.1.2) else none) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a, x⟩
    rw [List.map_cons, List.attach_cons, List.attach_cons, List.findSome?_cons, List.findSome?_cons,
      List.findSome?_map, List.findSome?_map]
    dsimp only [Function.comp_def]
    by_cases ha : (a == aid) = true
    · simp [ha, h (a, x) (.head _)]
    · have hbf : (a == aid) = false := Bool.eq_false_iff.mpr ha
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q hq => h q (.tail _ hq))

private theorem sh_flatMap_attach_eq {α β : Type _} (xs : List α) (g : α → List β) :
    (xs.attach.flatMap fun x => g x.val) = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (g x ++ ·) ih

private theorem sh_flatMap_attach_snd_eq {α β γ : Type _} (xs : List (α × β)) (g : β → List γ) :
    (xs.attach.flatMap fun x => g x.val.2) = xs.flatMap (fun x => g x.2) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (g p.2 ++ ·) ih

private theorem sh_flatMap_eq_of_mem {α β : Type _} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]

mutual
  private theorem sh_allTraitClauses_substRegion (f : RegionVar → RegionVar) (tr : SymTraitRef) :
      (tr.substRegion f).allTraitClauses = tr.allTraitClauses := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.substRegion, SymTraitRef.allTraitClauses]
    | parentClause b _ | itemClause b _ _ =>
      subst htr
      simpa [SymTraitRef.substRegion, SymTraitRef.allTraitClauses] using sh_allTraitClauses_substRegion f b
    | traitImpl id rs ts cs trs =>
      subst htr; simp only [SymTraitRef.substRegion, SymTraitRef.allTraitClauses]
      rw [sh_flatMap_attach_eq _ SymTy.allTraitClauses,
          sh_flatMap_attach_eq _ SymTraitRef.allTraitClauses,
          sh_flatMap_attach_eq ts SymTy.allTraitClauses,
          sh_flatMap_attach_eq trs SymTraitRef.allTraitClauses,
          attach_map_cases_eq ts (SymTy.substRegion f),
          attach_map_cases_eq trs (SymTraitRef.substRegion f),
          List.flatMap_map, List.flatMap_map]
      exact congr (congrArg (· ++ ·) (sh_flatMap_eq_of_mem fun t ht => by
          have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
            SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
          exact shSymTy_allTraitClauses_substRegion f t))
        (sh_flatMap_eq_of_mem fun r hr => by
          have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
            SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
          exact sh_allTraitClauses_substRegion f r)
    | builtinOrAuto tid assocTys =>
      subst htr; simp only [SymTraitRef.substRegion, SymTraitRef.allTraitClauses]
      rw [sh_flatMap_attach_snd_eq _ SymTy.allTraitClauses,
          sh_flatMap_attach_snd_eq assocTys SymTy.allTraitClauses,
          sh_map_attach_snd_eq assocTys (SymTy.substRegion f),
          List.flatMap_map]
      exact sh_flatMap_eq_of_mem fun ⟨aid, t⟩ ht => by
        have h1 : sizeOf t < sizeOf (aid, t) := by simp_wf; omega
        have h2 := list_mem_sizeOf_lt ht
        have : sizeOf t < 1 + tid + sizeOf assocTys := by omega
        exact shSymTy_allTraitClauses_substRegion f t
  termination_by sizeOf tr

  private theorem shSymTy_allTraitClauses_substRegion (f : RegionVar → RegionVar) (t : SymTy) :
      (t.substRegion f).allTraitClauses = t.allTraitClauses := by
    cases ht : t with
    | scalar _ | typeVar _ | never | fnDef _ _ => simp [SymTy.substRegion, SymTy.allTraitClauses]
    | tuple elems =>
      subst ht; simp only [SymTy.substRegion, SymTy.allTraitClauses]
      rw [sh_flatMap_attach_eq _ SymTy.allTraitClauses,
          sh_flatMap_attach_eq elems SymTy.allTraitClauses,
          attach_map_cases_eq elems (SymTy.substRegion f), List.flatMap_map]
      exact sh_flatMap_eq_of_mem fun e he => by
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        exact shSymTy_allTraitClauses_substRegion f e
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ | ref _ e _ =>
      subst ht; simpa [SymTy.substRegion, SymTy.allTraitClauses] using shSymTy_allTraitClauses_substRegion f e
    | fnPtr inputs output =>
      subst ht; simp only [SymTy.substRegion, SymTy.allTraitClauses]
      rw [sh_flatMap_attach_eq _ SymTy.allTraitClauses,
          sh_flatMap_attach_eq inputs SymTy.allTraitClauses,
          attach_map_cases_eq inputs (SymTy.substRegion f), List.flatMap_map]
      congr 1
      · exact sh_flatMap_eq_of_mem fun e he => by
          have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
          exact shSymTy_allTraitClauses_substRegion f e
      · exact shSymTy_allTraitClauses_substRegion f output
    | adt id rs ts cs trs =>
      subst ht; simp only [SymTy.substRegion, SymTy.allTraitClauses]
      rw [sh_flatMap_attach_eq _ SymTy.allTraitClauses,
          sh_flatMap_attach_eq _ SymTraitRef.allTraitClauses,
          sh_flatMap_attach_eq ts SymTy.allTraitClauses,
          sh_flatMap_attach_eq trs SymTraitRef.allTraitClauses,
          attach_map_cases_eq ts (SymTy.substRegion f),
          attach_map_cases_eq trs (SymTraitRef.substRegion f),
          List.flatMap_map, List.flatMap_map]
      congr 1
      · exact sh_flatMap_eq_of_mem fun e he => by
          have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
          exact shSymTy_allTraitClauses_substRegion f e
      · exact sh_flatMap_eq_of_mem fun r hr => by
          have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
          exact sh_allTraitClauses_substRegion f r
    | traitType tr _ =>
      subst ht; simpa [SymTy.substRegion, SymTy.allTraitClauses] using sh_allTraitClauses_substRegion f tr
  termination_by sizeOf t
end

private theorem sh_resolveTraitDict?_eq_none_of_noClauses {Eff : Effect.{0}} {krate : Crate}
    {nt nc : Nat} {tyC : Fin nt → Type} {cV : Fin nc → Int} {lay : Fin nt → RustLayout}
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay)) :
    ∀ tr : SymTraitRef, tr.allTraitClauses = [] → resolveTraitDict? cd? tr = none
  | .clause _, h => by simp [SymTraitRef.allTraitClauses] at h
  | .selfId, _ => rfl
  | .traitImpl _ _ _ _ _, _ | .builtinOrAuto _ _, _ => by simp [resolveTraitDict?]
  | .parentClause b _, h | .itemClause b _ _, h => by
    simp only [SymTraitRef.allTraitClauses] at h
    simp [resolveTraitDict?, sh_resolveTraitDict?_eq_none_of_noClauses cd? b h]

private theorem sh_resolveTraitDict?_substGenerics_eq_none {Eff : Effect.{0}} {krate : Crate}
    {nt nc : Nat} {tyC : Fin nt → Type} {cV : Fin nc → Int} {lay : Fin nt → RustLayout}
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay))
    (regArgs : List RegionVar) (tyArgs : List SymTy) :
    ∀ tr : SymTraitRef, tr.allTraitClauses = [] →
      resolveTraitDict? cd? (tr.substGenerics regArgs tyArgs []) = none
  | .clause _, h => by simp [SymTraitRef.allTraitClauses] at h
  | .selfId, _ => by simp [SymTraitRef.substGenerics, resolveTraitDict?]
  | .traitImpl _ _ _ _ _, _ | .builtinOrAuto _ _, _ => by simp [SymTraitRef.substGenerics, resolveTraitDict?]
  | .parentClause b _, h | .itemClause b _ _, h => by
    simp only [SymTraitRef.allTraitClauses] at h
    simp only [SymTraitRef.substGenerics, resolveTraitDict?]
    rw [sh_resolveTraitDict?_substGenerics_eq_none cd? regArgs tyArgs b h]; rfl

private theorem sh_evalHiCarrierCore_tuple {Eff : Effect.{0}}
    (krate : Crate) {nt nc : Nat} (tyC : Fin nt → Type) (cV : Fin nc → Int) (lay : Fin nt → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay)) (adtMap : AdtCarrierMap) (fuel : Nat) (elems : List SymTy) :
    evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.tuple elems) =
      rightProdType (elems.map (evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel)) := by
  rw [show evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.tuple elems) =
      rightProdType (elems.attach.map fun ⟨e, _⟩ => evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel e)
    from by rw [evalHiCarrierCore.eq_def], attach_map_cases_eq]

private theorem sh_evalHiCarrierCore_fnPtr {Eff : Effect.{0}}
    (krate : Crate) {nt nc : Nat} (tyC : Fin nt → Type) (cV : Fin nc → Int) (lay : Fin nt → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay)) (adtMap : AdtCarrierMap) (fuel : Nat) (inputs : List SymTy) (output : SymTy) :
    evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.fnPtr inputs output) =
      (rightProdType (inputs.map (evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel)) →
        evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel output) := by
  rw [show evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.fnPtr inputs output) =
      (rightProdType (inputs.attach.map fun ⟨e, _⟩ => evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel e) →
        evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel output)
    from by rw [evalHiCarrierCore.eq_def], attach_map_cases_eq]

private theorem sh_evalHiCarrierCore_adt_congr {Eff : Effect.{0}}
    (krate : Crate) {nt₁ nc₁ nt₂ nc₂ : Nat}
    (tyC₁ : Fin nt₁ → Type) (cV₁ : Fin nc₁ → Int) (lay₁ : Fin nt₁ → RustLayout) (cd₁? : TraitClauseId → Option (TraitClauseDict Eff krate tyC₁ cV₁ lay₁))
    (tyC₂ : Fin nt₂ → Type) (cV₂ : Fin nc₂ → Int) (lay₂ : Fin nt₂ → RustLayout) (cd₂? : TraitClauseId → Option (TraitClauseDict Eff krate tyC₂ cV₂ lay₂))
    (adtMap : AdtCarrierMap) (fuel : Nat) (id : TypeDeclId) (rs₁ rs₂ : List RegionVar) (ts₁ ts₂ : List SymTy) (cs : List Int) (trs₁ trs₂ : List SymTraitRef)
    (h : ts₁.map (evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel) = ts₂.map (evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel)) :
    evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel (.adt id rs₁ ts₁ cs trs₁) =
      evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel (.adt id rs₂ ts₂ cs trs₂) := by
  rw [evalHiCarrierCore_adt, evalHiCarrierCore_adt, h]

private theorem sh_evalHiCarrierCore_builtinOrAuto {Eff : Effect.{0}}
    (krate : Crate) {nt nc : Nat} (tyC : Fin nt → Type) (cV : Fin nc → Int) (lay : Fin nt → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay)) (adtMap : AdtCarrierMap) (fuel : Nat) (tid : TraitDeclId)
    (assocTys : List (AssocTypeId × SymTy)) (aid : AssocTypeId) :
    evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.traitType (.builtinOrAuto tid assocTys) aid) =
      (assocTys.attach.findSome? fun p => if p.1.1 == aid then some (evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel p.1.2) else none).getD Unit := by
  rw [evalHiCarrierCore.eq_def]

private theorem sh_evalHiCarrierCore_substGenerics_noClauses {Eff : _root_.ITree.Effect.{0}}
    (krate : Crate) {nt_p nc_p nt_c nc_c : Nat}
    (tyCarriers_p : Fin nt_p → Type) (constVals_p : Fin nc_p → Int) (layouts_p : Fin nt_p → RustLayout)
    (clauseDict_p? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers_p constVals_p layouts_p))
    (tyCarriers_c : Fin nt_c → Type) (constVals_c : Fin nc_c → Int) (layouts_c : Fin nt_c → RustLayout)
    (clauseDict_c? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers_c constVals_c layouts_c))
    (adtMap : AdtCarrierMap) (fuel : Nat) (regArgs : List RegionVar) (tyArgs : List SymTy)
    (hty : ∀ (vid : Nat) (h : vid < nt_p), ∃ u, tyArgs[vid]? = some u ∧
      evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel u = tyCarriers_p ⟨vid, h⟩)
    (t : SymTy) (hno : Gen.instSigGTyHasNoTraitImpl t = true)
    (hclauses : t.allTraitClauses = []) (htv : ∀ vid ∈ t.allTypeVars, vid < nt_p) :
    evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel
        (t.substGenerics regArgs tyArgs []) =
      evalHiCarrierCore Eff krate tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel t := by
  cases ht : t with
  | scalar s =>
    simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    cases s with | Integer i => cases i <;> rfl | Bool => rfl | Char => rfl | Float _ => rfl
  | rawPtr _ _ | fnDef _ _ | never =>
    simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
  | typeVar vid =>
    rw [ht] at htv
    have hlt := htv vid (by simp [SymTy.allTypeVars]); obtain ⟨u, hget, hu⟩ := hty vid hlt
    rw [SymTy.substGenerics, hget]; dsimp only [Option.getD]; rw [hu]; symm; rw [evalHiCarrierCore.eq_def]; simp [hlt]
  | array e _ =>
    rw [ht] at hno hclauses htv; simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact congrArg List (sh_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e
      (by simpa [Gen.instSigGTyHasNoTraitImpl] using hno)
      (by simpa [SymTy.allTraitClauses] using hclauses) (by simpa [SymTy.allTypeVars] using htv))
  | slice e =>
    rw [ht] at hno hclauses htv; simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact congrArg List (sh_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e
      (by simpa [Gen.instSigGTyHasNoTraitImpl] using hno)
      (by simpa [SymTy.allTraitClauses] using hclauses) (by simpa [SymTy.allTypeVars] using htv))
  | box e | ref _ e _ | pattern e _ =>
    rw [ht] at hno hclauses htv; simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact sh_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e
      (by simpa [Gen.instSigGTyHasNoTraitImpl] using hno)
      (by simpa [SymTy.allTraitClauses] using hclauses) (by simpa [SymTy.allTypeVars] using htv)
  | tuple elems =>
    rw [ht] at hno hclauses htv
    simp only [Gen.instSigGTyHasNoTraitImpl] at hno
    have hno' : ∀ e ∈ elems, Gen.instSigGTyHasNoTraitImpl e = true := by
      simpa [List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] using hno
    have hcl' : ∀ e ∈ elems, e.allTraitClauses = [] := by
      simpa [SymTy.allTraitClauses, sh_flatMap_attach_eq, List.flatMap_eq_nil_iff] using hclauses
    rw [SymTy.substGenerics, attach_map_cases_eq elems (SymTy.substGenerics regArgs tyArgs []),
      sh_evalHiCarrierCore_tuple, sh_evalHiCarrierCore_tuple, List.map_map]
    congr 1; refine List.map_congr_left fun e he => ?_; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    exact sh_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e (hno' e he) (hcl' e he)
      (fun v hv => htv v (by simp only [SymTy.allTypeVars, sh_flatMap_attach_eq, List.mem_flatMap]; exact ⟨e, he, hv⟩))
  | fnPtr inputs output =>
    rw [ht] at hno hclauses htv
    simp only [Gen.instSigGTyHasNoTraitImpl, Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at hno
    simp only [SymTy.allTraitClauses, sh_flatMap_attach_eq, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hclauses
    rw [SymTy.substGenerics, attach_map_cases_eq inputs (SymTy.substGenerics regArgs tyArgs []),
      sh_evalHiCarrierCore_fnPtr, sh_evalHiCarrierCore_fnPtr, List.map_map]
    have hin : List.map (evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel ∘
        SymTy.substGenerics regArgs tyArgs []) inputs =
        List.map (evalHiCarrierCore Eff krate tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel) inputs :=
      List.map_congr_left fun e he => by
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        exact sh_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
          tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e (hno.1 e he) (hclauses.1 e he)
          (fun v hv => htv v (by simp only [SymTy.allTypeVars, sh_flatMap_attach_eq, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨e, he, hv⟩))
    have hout := sh_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty output hno.2 hclauses.2
      (fun v hv => htv v (by simp only [SymTy.allTypeVars, sh_flatMap_attach_eq, List.mem_append]; exact Or.inr hv))
    rw [hin, hout]
  | adt id rs ts cs trs =>
    rw [ht] at hno hclauses htv
    simp only [Gen.instSigGTyHasNoTraitImpl, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at hno
    simp only [SymTy.allTraitClauses, sh_flatMap_attach_eq, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hclauses
    rw [SymTy.substGenerics, attach_map_cases_eq ts (SymTy.substGenerics regArgs tyArgs [])]
    refine sh_evalHiCarrierCore_adt_congr krate tyCarriers_c constVals_c layouts_c clauseDict_c?
      tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel id _ rs _ ts cs _ trs ?_
    rw [List.map_map]; exact List.map_congr_left fun e he => by
      have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      exact sh_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
        tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e (hno e he) (hclauses.1 e he)
        (fun v hv => htv v (by simp only [SymTy.allTypeVars, sh_flatMap_attach_eq, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨e, he, hv⟩))
  | traitType tr aid =>
    rw [ht] at hno hclauses htv
    simp only [Gen.instSigGTyHasNoTraitImpl] at hno
    simp only [SymTy.allTraitClauses] at hclauses
    cases htr_c : tr with
    | traitImpl _ _ _ _ _ => rw [htr_c] at hno; simp [Gen.instSigGTraitHasNoTraitImpl] at hno
    | selfId => simp [SymTy.substGenerics, SymTraitRef.substGenerics]; rw [evalHiCarrierCore.eq_def]; symm; rw [evalHiCarrierCore.eq_def]
    | clause _ => rw [htr_c] at hclauses; simp [SymTraitRef.allTraitClauses] at hclauses
    | parentClause b_tr _ | itemClause b_tr _ _ =>
      subst htr_c
      simp only [SymTraitRef.allTraitClauses] at hclauses
      have hL := sh_resolveTraitDict?_substGenerics_eq_none clauseDict_c? regArgs tyArgs b_tr hclauses
      have hR := sh_resolveTraitDict?_eq_none_of_noClauses clauseDict_p? b_tr hclauses
      rw [SymTy.substGenerics, SymTraitRef.substGenerics]
      conv => lhs; rw [evalHiCarrierCore.eq_def]
      conv => rhs; rw [evalHiCarrierCore.eq_def]
      simp only [resolveTraitDict?, hL, hR]; rfl
    | builtinOrAuto tid assocTys =>
      rw [htr_c] at hno hclauses htv
      simp only [Gen.instSigGTraitHasNoTraitImpl, List.all_eq_true] at hno
      simp only [SymTraitRef.allTraitClauses, sh_flatMap_attach_snd_eq, List.flatMap_eq_nil_iff] at hclauses
      rw [SymTy.substGenerics, SymTraitRef.substGenerics, sh_map_attach_snd_eq assocTys (SymTy.substGenerics regArgs tyArgs []),
        sh_evalHiCarrierCore_builtinOrAuto, sh_evalHiCarrierCore_builtinOrAuto]
      exact congrArg (Option.getD · Unit) (sh_findSome?_assoc_map assocTys (SymTy.substGenerics regArgs tyArgs [])
        (evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel)
        (evalHiCarrierCore Eff krate tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel) aid
        fun ⟨aid₀, t₀⟩ ht₀ => by
          have : sizeOf t₀ < sizeOf (SymTy.traitType (SymTraitRef.builtinOrAuto tid assocTys) aid) :=
            Nat.lt_of_lt_of_le (SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht₀) (by simp only [SymTy.traitType.sizeOf_spec]; omega)
          exact sh_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
            tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty t₀
            (hno ⟨(aid₀, t₀), ht₀⟩ (List.mem_attach _ _)) (hclauses (aid₀, t₀) ht₀)
            (fun v hv => htv v (by simp only [SymTy.allTypeVars, SymTraitRef.allTypeVars, List.mem_flatMap]; exact ⟨⟨(aid₀, t₀), ht₀⟩, List.mem_attach _ _, hv⟩)))
termination_by sizeOf t

theorem shallow_evalHiCarrier_substSymTy_noClauses {Eff : _root_.ITree.Effect.{0}}
    (krate : Crate) (fd_poly fd_inst : FunDecl) (gs : Gen.GenSubst)
    (hnt_le : fd_poly.generics.numTypes ≤ gs.numTypes)
    (tyCarriers_c : Fin fd_inst.generics.numTypes → Type) (constVals_c : Fin fd_inst.generics.numConsts → Int)
    (layouts_c : Fin fd_inst.generics.numTypes → RustLayout) (dicts_c : TraitDictTuple Eff krate fd_inst tyCarriers_c constVals_c layouts_c)
    (constVals_p : Fin fd_poly.generics.numConsts → Int) (layouts_p : Fin fd_poly.generics.numTypes → RustLayout)
    (adtMap : AdtCarrierMap)
    (dicts_p : TraitDictTuple Eff krate fd_poly
      (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap 64) constVals_p layouts_p)
    (τ : SymTy) (hno : Gen.instSigGTyHasNoTraitImpl τ = true)
    (hclauses : τ.allTraitClauses = []) (htv : ∀ vid ∈ τ.allTypeVars, vid < fd_poly.generics.numTypes) :
    evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.substSymTy 0 τ) adtMap 64 =
      evalHiCarrier krate fd_poly
        (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap 64)
        constVals_p (layouts := layouts_p) dicts_p τ adtMap 64 := by
  dsimp only [evalHiCarrier, Gen.GenSubst.substSymTy, Gen.GenSubst.trArgs, List.range_zero, List.map_nil]
  have h1 := sh_evalHiCarrierCore_substGenerics_noClauses krate
    (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap 64)
    constVals_p layouts_p (TraitDictTupleAux.get? fd_poly.generics.numTraitClauses dicts_p)
    tyCarriers_c constVals_c layouts_c (TraitDictTupleAux.get? fd_inst.generics.numTraitClauses dicts_c)
    adtMap 64 gs.regArgs gs.tyArgs
    (fun vid h => ⟨gs.tySubst vid, by simp [gs.getElem?_tyArgs, Nat.lt_of_lt_of_le h hnt_le], rfl⟩)
    (τ.substRegion gs.substBodyRegion) (Gen.instSigGTyHasNoTraitImpl_substRegion gs.substBodyRegion τ hno)
    (by rw [shSymTy_allTraitClauses_substRegion]; exact hclauses)
    (by simpa [Gen.SymTy.allTypeVars_substRegion] using htv)
  have h2 := Gen.evalHiCarrierCore_substRegion krate
    (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap 64)
    constVals_p layouts_p (TraitDictTupleAux.get? fd_poly.generics.numTraitClauses dicts_p) adtMap 64 gs.substBodyRegion τ hno
  exact h1.trans h2

end Mode1CarrierSubst

end Aeneas.Elab
