import Proofs.Aeneas.Std.ScalarOps
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.HiRel.HiTyRelLaws

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

/-!
# Bridge Between `Aeneas.Std`, `ITree` Weakest Preconditions, and `X86_64` `HiTyRel` (`Proofs.Aeneas.Std.AeneasStdBridge`)

Completes Wave-1 Track `1A` (`M11`) by providing:
1. **`Aeneas`-Compatible `Error` / `Result` Monad & `liftAeneasResult` Bridge**:
   - `Error` (`assertionFailure`, `integerOverflow`, `divisionByZero`, `arrayOutOfBounds`,
     `maximumSizeExceeded`, `panic`, `undef`), `Result α` (`ok`, `fail`, `ret` aliases + `Monad`
     and `LawfulMonad`), conversions `ScalarResult.toAeneasResult` / `Result.toScalarResult`, and
     `liftAeneasResult` into `_root_.ITree.ITree (termE ⊕ₑ Eff) α` (`Error.undef ↦ Aeneas.ITree.ub`,
     all panicking errors `↦ Aeneas.ITree.panic`) with `liftAeneasResult_ok`, `liftAeneasResult_bind`,
     and `wpWith_liftAeneasResult` / `wp_liftAeneasResult` laws.
2. **Zero-Cost `X86_64` ↔ Canonical 64-Bit (`U8..Usize`, `I8..Isize`) `HiTyRel` Transport**:
   - `uScalarHiTyRel64` / `iScalarHiTyRel64` and `X86_64`-specialized abbreviations
     `u8HiTyRel`..`usizeHiTyRel` and `i8HiTyRel`..`isizeHiTyRel` whose `.HiTy` is definitionally
     `U8..Usize` / `I8..Isize`, with `[HiPureDrop]`, `[HiCopy]`, `[HiSend]`, `[HiSync]`, and
     `[HiAgree]` instances.
3. **Slice/Array Bounds Check & `wpWith` / `wp` Step Specs**:
   - `indexList? (xs : List α) (idx : Usize) : Result α` and `wpWith`/`wp` specs for checked,
     wrapping, and mode-dispatched `UScalar`/`IScalar` operations plus `evalIntBinOpITree` and
     `evalIntUnOpITree`.
-/

namespace Aeneas.Std

universe u v

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.ITree (Effect Subeffect ITree)
open _root_.MiniRust (TerminationInfo Target X86_64)
open _root_.MiniRust.LLBC
open _root_.MiniRust.Iris (termE)
open _root_.Aeneas.ITree
open _root_.Aeneas.HiRel

/-! ## 1. `Aeneas`-Compatible `Error`, `Result`, and `ScalarResult` Conversions -/

section AeneasErrorAndResult

/-- Errors matching `Aeneas.Std.Error` in the Aeneas Lean standard library. -/
inductive Error where
  | assertionFailure
  | integerOverflow
  | divisionByZero
  | arrayOutOfBounds
  | maximumSizeExceeded
  | panic
  | undef
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Decidable predicate identifying `Error.undef` (which lifts to `ub`, unlike panicking errors). -/
def Error.isUndef : Error → Bool
  | .undef => true
  | _ => false

@[simp] theorem Error.isUndef_undef : Error.undef.isUndef = true := rfl
@[simp] theorem Error.isUndef_assertionFailure : Error.assertionFailure.isUndef = false := rfl
@[simp] theorem Error.isUndef_integerOverflow : Error.integerOverflow.isUndef = false := rfl
@[simp] theorem Error.isUndef_divisionByZero : Error.divisionByZero.isUndef = false := rfl
@[simp] theorem Error.isUndef_arrayOutOfBounds : Error.arrayOutOfBounds.isUndef = false := rfl
@[simp] theorem Error.isUndef_maximumSizeExceeded : Error.maximumSizeExceeded.isUndef = false := rfl
@[simp] theorem Error.isUndef_panic : Error.panic.isUndef = false := rfl

theorem Error.isUndef_eq_true_iff (e : Error) : e.isUndef = true ↔ e = .undef := by
  cases e <;> simp

theorem Error.isUndef_eq_false_iff (e : Error) : e.isUndef = false ↔ e ≠ .undef := by
  cases e <;> simp

/-- Convert a `ScalarError` into an `Aeneas.Std.Error`. -/
def ScalarError.toAeneasError : ScalarError → Error
  | .integerOverflow => .integerOverflow
  | .divisionByZero => .divisionByZero
  | .outOfBounds => .arrayOutOfBounds
  | .panic => .panic
  | .undef => .undef

/-- Convert an `Aeneas.Std.Error` into a `ScalarError` (collapsing panic-kind variants to `.panic`). -/
def Error.toScalarError : Error → ScalarError
  | .assertionFailure => .panic
  | .integerOverflow => .integerOverflow
  | .divisionByZero => .divisionByZero
  | .arrayOutOfBounds => .outOfBounds
  | .maximumSizeExceeded => .panic
  | .panic => .panic
  | .undef => .undef

@[simp] theorem ScalarError.toAeneasError_toScalarError (e : ScalarError) :
    e.toAeneasError.toScalarError = e := by
  cases e <;> rfl

@[simp] theorem ScalarError.toAeneasError_eq_undef_iff (e : ScalarError) :
    e.toAeneasError = .undef ↔ e = .undef := by
  cases e <;> simp [ScalarError.toAeneasError]

@[simp] theorem Error.toScalarError_eq_undef_iff (e : Error) :
    e.toScalarError = .undef ↔ e = .undef := by
  cases e <;> simp [Error.toScalarError]

/-- `Aeneas`-compatible pure monadic result type (`ok` / `fail` / `ret`). -/
inductive Result (α : Type u) : Type u where
  | ok (a : α) : Result α
  | fail (e : Error) : Result α
  deriving Repr, BEq, DecidableEq

namespace Result

/-- `ret` match-pattern alias for `Result.ok`. -/
@[match_pattern] abbrev ret {α : Type u} (a : α) : Result α := .ok a

/-- `error` match-pattern alias for `Result.fail`. -/
@[match_pattern] abbrev error {α : Type u} (e : Error) : Result α := .fail e

/-- Monadic bind for `Result`. -/
protected def bind {α : Type u} {β : Type v} : Result α → (α → Result β) → Result β
  | .ok a, k => k a
  | .fail e, _ => .fail e

/-- Convert an `Option α` into `Result α`, failing with `e` on `none`. -/
def ofOption {α : Type u} (o : Option α) (e : Error) : Result α :=
  match o with
  | some a => .ok a
  | none => .fail e

/-- Forget the error payload of a `Result α` into `Option α`. -/
def toOption {α : Type u} : Result α → Option α
  | .ok a => some a
  | .fail _ => none

/-- Downgrade any `Result` error into `.undef` (for `OverflowMode.UB` operations). -/
def toUb {α : Type u} : Result α → Result α
  | .ok a => .ok a
  | .fail _ => .fail .undef

@[simp] theorem bind_ok {α : Type u} {β : Type v} (a : α) (k : α → Result β) :
    Result.bind (.ok a) k = k a := rfl

@[simp] theorem bind_fail {α : Type u} {β : Type v} (e : Error) (k : α → Result β) :
    Result.bind (.fail e) k = .fail e := rfl

@[simp] theorem ofOption_some {α : Type u} (a : α) (e : Error) :
    Result.ofOption (some a) e = .ok a := rfl

@[simp] theorem ofOption_none {α : Type u} (e : Error) :
    (Result.ofOption none e : Result α) = .fail e := rfl

@[simp] theorem toOption_ok {α : Type u} (a : α) :
    Result.toOption (.ok a) = some a := rfl

@[simp] theorem toOption_fail {α : Type u} (e : Error) :
    (Result.toOption (.fail e) : Option α) = none := rfl

@[simp] theorem toUb_ok {α : Type u} (a : α) :
    Result.toUb (.ok a) = .ok a := rfl

@[simp] theorem toUb_fail {α : Type u} (e : Error) :
    (Result.toUb (.fail e) : Result α) = .fail .undef := rfl

theorem ofOption_ne_undef {α : Type u} {e : Error} (he : e ≠ .undef) (o : Option α) :
    Result.ofOption o e ≠ .fail .undef := by
  cases o <;> simp [Result.ofOption, he]

end Result

instance : Monad Result where
  pure := Result.ok
  bind := Result.bind

instance : LawfulMonad Result := LawfulMonad.mk' Result
  (id_map := by intro α x; cases x <;> rfl)
  (pure_bind := by intro α β a f; rfl)
  (bind_assoc := by intro α β γ x f g; cases x <;> rfl)

instance (α : Type u) : Inhabited (Result α) := ⟨.fail .panic⟩

@[simp] theorem Result.pure_eq_ok {α : Type u} (a : α) :
    (pure a : Result α) = .ok a := rfl

@[simp] theorem Result.bind_eq_bind {α β : Type u} (r : Result α) (k : α → Result β) :
    (r >>= k) = Result.bind r k := rfl

@[simp] theorem Result.ok_bind {α β : Type u} (a : α) (k : α → Result β) :
    ((.ok a : Result α) >>= k) = k a := rfl

@[simp] theorem Result.fail_bind {α β : Type u} (e : Error) (k : α → Result β) :
    ((.fail e : Result α) >>= k) = .fail e := rfl

/-- Convert a `ScalarResult α` (`Except ScalarError α`) into `Aeneas.Std.Result α`. -/
def ScalarResult.toAeneasResult {α : Type} : ScalarResult α → Result α
  | .ok a => .ok a
  | .error e => .fail e.toAeneasError

/-- Convert an `Aeneas.Std.Result α` into a `ScalarResult α` (`Except ScalarError α`). -/
def Result.toScalarResult {α : Type} : Result α → ScalarResult α
  | .ok a => .ok a
  | .fail e => .error e.toScalarError

@[simp] theorem ScalarResult.toAeneasResult_ok {α : Type} (a : α) :
    ScalarResult.toAeneasResult (.ok a) = .ok a := rfl

@[simp] theorem ScalarResult.toAeneasResult_error {α : Type} (e : ScalarError) :
    (ScalarResult.toAeneasResult (.error e) : Result α) = .fail e.toAeneasError := rfl

@[simp] theorem Result.toScalarResult_ok {α : Type} (a : α) :
    Result.toScalarResult (.ok a) = .ok a := rfl

@[simp] theorem Result.toScalarResult_fail {α : Type} (e : Error) :
    (Result.toScalarResult (.fail e) : ScalarResult α) = .error e.toScalarError := rfl

@[simp] theorem ScalarResult.toAeneasResult_toScalarResult {α : Type} (r : ScalarResult α) :
    r.toAeneasResult.toScalarResult = r := by
  cases r with
  | ok a => rfl
  | error e => simp

theorem ScalarResult.toAeneasResult_bind {α β : Type} (r : ScalarResult α) (k : α → ScalarResult β) :
    (r >>= k).toAeneasResult = r.toAeneasResult >>= fun a => (k a).toAeneasResult := by
  cases r <;> rfl

theorem Result.toScalarResult_bind {α β : Type} (r : Result α) (k : α → Result β) :
    (r >>= k).toScalarResult = r.toScalarResult >>= fun a => (k a).toScalarResult := by
  cases r <;> rfl

theorem ScalarResult.toAeneasResult_map {α β : Type} (f : α → β) (r : ScalarResult α) :
    (f <$> r).toAeneasResult = f <$> r.toAeneasResult := by
  cases r <;> rfl

theorem Result.toScalarResult_map {α β : Type} (f : α → β) (r : Result α) :
    (f <$> r).toScalarResult = f <$> r.toScalarResult := by
  cases r <;> rfl

@[simp] theorem ScalarResult.toAeneasResult_eq_ok_iff {α : Type} (r : ScalarResult α) (a : α) :
    r.toAeneasResult = .ok a ↔ r = .ok a := by
  cases r <;> simp

@[simp] theorem ScalarResult.toAeneasResult_eq_undef_iff {α : Type} (r : ScalarResult α) :
    r.toAeneasResult = .fail .undef ↔ r = .error .undef := by
  cases r <;> simp

@[simp] theorem Result.toScalarResult_eq_ok_iff {α : Type} (r : Result α) (a : α) :
    r.toScalarResult = .ok a ↔ r = .ok a := by
  cases r <;> simp

@[simp] theorem Result.toScalarResult_eq_undef_iff {α : Type} (r : Result α) :
    r.toScalarResult = .error .undef ↔ r = .fail .undef := by
  cases r <;> simp

end AeneasErrorAndResult

/-! ## 2. `liftAeneasResult` Bridge & `wpWith` / `wp` Laws -/

section LiftAeneasResult

/-- Lift an `Aeneas.Std.Result α` into any coinductive `ITree` containing `MiniRust.Iris.termE`.
    `Error.undef` lifts to `Aeneas.ITree.ub "Aeneas undef"`, while all panicking `Error`
    constructors lift to `Aeneas.ITree.panic`. -/
def liftAeneasResult {E : Effect.{0}} [termE -< E] {α : Type} :
    Result α → _root_.ITree.ITree E α
  | .ok a => pure a
  | .fail .undef => Aeneas.ITree.ub "Aeneas undef"
  | .fail .assertionFailure
  | .fail .integerOverflow
  | .fail .divisionByZero
  | .fail .arrayOutOfBounds
  | .fail .maximumSizeExceeded
  | .fail .panic => Aeneas.ITree.panic

@[simp] theorem liftAeneasResult_ok {E : Effect.{0}} [termE -< E] {α : Type} (a : α) :
    (liftAeneasResult (.ok a) : _root_.ITree.ITree E α) = pure a := rfl

@[simp] theorem liftAeneasResult_ret {E : Effect.{0}} [termE -< E] {α : Type} (a : α) :
    (liftAeneasResult (Result.ret a) : _root_.ITree.ITree E α) = pure a := rfl

@[simp] theorem liftAeneasResult_undef {E : Effect.{0}} [termE -< E] {α : Type} :
    (liftAeneasResult (.fail .undef) : _root_.ITree.ITree E α) =
      Aeneas.ITree.ub "Aeneas undef" := rfl

@[simp] theorem liftAeneasResult_assertionFailure {E : Effect.{0}} [termE -< E] {α : Type} :
    (liftAeneasResult (.fail .assertionFailure) : _root_.ITree.ITree E α) =
      Aeneas.ITree.panic := rfl

@[simp] theorem liftAeneasResult_integerOverflow {E : Effect.{0}} [termE -< E] {α : Type} :
    (liftAeneasResult (.fail .integerOverflow) : _root_.ITree.ITree E α) =
      Aeneas.ITree.panic := rfl

@[simp] theorem liftAeneasResult_divisionByZero {E : Effect.{0}} [termE -< E] {α : Type} :
    (liftAeneasResult (.fail .divisionByZero) : _root_.ITree.ITree E α) =
      Aeneas.ITree.panic := rfl

@[simp] theorem liftAeneasResult_arrayOutOfBounds {E : Effect.{0}} [termE -< E] {α : Type} :
    (liftAeneasResult (.fail .arrayOutOfBounds) : _root_.ITree.ITree E α) =
      Aeneas.ITree.panic := rfl

@[simp] theorem liftAeneasResult_maximumSizeExceeded {E : Effect.{0}} [termE -< E] {α : Type} :
    (liftAeneasResult (.fail .maximumSizeExceeded) : _root_.ITree.ITree E α) =
      Aeneas.ITree.panic := rfl

@[simp] theorem liftAeneasResult_panic {E : Effect.{0}} [termE -< E] {α : Type} :
    (liftAeneasResult (.fail .panic) : _root_.ITree.ITree E α) =
      Aeneas.ITree.panic := rfl

theorem liftAeneasResult_fail_ne_undef {E : Effect.{0}} [termE -< E] {α : Type}
    {e : Error} (hne : e ≠ .undef) :
    (liftAeneasResult (.fail e) : _root_.ITree.ITree E α) = Aeneas.ITree.panic := by
  cases e with
  | undef => exact absurd rfl hne
  | assertionFailure | integerOverflow | divisionByZero
  | arrayOutOfBounds | maximumSizeExceeded | panic => rfl

@[simp] theorem liftAeneasResult_toAeneasResult {E : Effect.{0}} [termE -< E] {α : Type}
    (r : ScalarResult α) :
    (liftAeneasResult r.toAeneasResult : _root_.ITree.ITree E α) = liftScalarResult r := by
  cases r with
  | ok a => rfl
  | error e => cases e <;> rfl

@[simp] theorem liftScalarResult_toScalarResult {E : Effect.{0}} [termE -< E] {α : Type}
    (r : Result α) :
    (liftScalarResult r.toScalarResult : _root_.ITree.ITree E α) = liftAeneasResult r := by
  cases r with
  | ok a => rfl
  | fail e => cases e <;> rfl

theorem liftAeneasResult_bind {E : Effect.{0}} [termE -< E] {α β : Type}
    (r : Result α) (k : α → Result β) :
    (liftAeneasResult (r >>= k) : _root_.ITree.ITree E β) =
      liftAeneasResult r >>= fun a => liftAeneasResult (k a) := by
  cases r with
  | ok a =>
    change liftAeneasResult (k a) = (pure a : _root_.ITree.ITree E α) >>= fun a => liftAeneasResult (k a)
    exact (LawfulMonad.pure_bind a (fun a => liftAeneasResult (k a))).symm
  | fail e =>
    cases e <;>
      first
      | exact (Aeneas.ITree.ub_bind "Aeneas undef" _).symm
      | exact (Aeneas.ITree.panic_bind _).symm

theorem liftAeneasResult_map {E : Effect.{0}} [termE -< E] {α β : Type}
    (f : α → β) (r : Result α) :
    (liftAeneasResult (f <$> r) : _root_.ITree.ITree E β) = f <$> liftAeneasResult r := by
  cases r with
  | ok a =>
    change liftAeneasResult (.ok (f a)) = f <$> (pure a : _root_.ITree.ITree E α)
    change (pure (f a) : _root_.ITree.ITree E β) = (_root_.ITree.ITree.ret a).bind (_root_.ITree.ITree.ret ∘ f)
    exact (_root_.ITree.itree_ret_bind a (_root_.ITree.ITree.ret ∘ f)).symm
  | fail e =>
    cases e <;> simp only [Functor.map, liftAeneasResult]
    all_goals first | exact (Aeneas.ITree.panic_map f).symm | exact (Aeneas.ITree.ub_map "Aeneas undef" f).symm

@[simp] theorem liftAeneasResult_ok_bind {E : Effect.{0}} [termE -< E] {α β : Type}
    (a : α) (k : α → _root_.ITree.ITree E β) :
    (liftAeneasResult (.ok a) : _root_.ITree.ITree E α) >>= k = k a := by
  rw [liftAeneasResult_ok, LawfulMonad.pure_bind]

@[simp] theorem liftAeneasResult_undef_bind {E : Effect.{0}} [termE -< E] {α β : Type}
    (k : α → _root_.ITree.ITree E β) :
    (liftAeneasResult (.fail .undef) : _root_.ITree.ITree E α) >>= k =
      Aeneas.ITree.ub "Aeneas undef" := by
  rw [liftAeneasResult_undef, Aeneas.ITree.ub_bind]

theorem liftAeneasResult_fail_ne_undef_bind {E : Effect.{0}} [termE -< E] {α β : Type}
    {e : Error} (he : e ≠ .undef) (k : α → _root_.ITree.ITree E β) :
    (liftAeneasResult (.fail e) : _root_.ITree.ITree E α) >>= k = Aeneas.ITree.panic := by
  rw [liftAeneasResult_fail_ne_undef he, Aeneas.ITree.panic_bind]

section WpLiftAeneasResult

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF} {α β : Type}

/-! ### `wpWith` and `wp` Laws for `liftAeneasResult` -/

theorem wpWith_liftAeneasResult_ok_eq {r : Result α} {a : α} (hr : r = .ok a)
    (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (liftAeneasResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ =
      iprop(|={M}=> Φ a) := by
  subst hr; rw [liftAeneasResult_ok, wpWith_pure]

theorem wp_liftAeneasResult_ok_eq {r : Result α} {a : α} (hr : r = .ok a)
    (Φ : α → IProp GF) :
    wp MSpecs M (liftAeneasResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ =
      iprop(|={M}=> Φ a) :=
  wpWith_liftAeneasResult_ok_eq hr Φ

theorem wpWith_liftAeneasResult_ok {r : Result α} {a : α} (hr : r = .ok a)
    (Φ : α → IProp GF) :
    Φ a ⊢ wpWith MSpecs M TermPost (liftAeneasResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ := by
  rw [wpWith_liftAeneasResult_ok_eq hr]; exact fupd_intro

theorem wp_liftAeneasResult_ok {r : Result α} {a : α} (hr : r = .ok a)
    (Φ : α → IProp GF) :
    Φ a ⊢ wp MSpecs M (liftAeneasResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ :=
  wpWith_liftAeneasResult_ok hr Φ

theorem wpWith_liftAeneasResult_ok_bind_eq {r : Result α} {a : α} (hr : r = .ok a)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftAeneasResult r >>= k) Φ =
      wpWith MSpecs M TermPost (k a) Φ := by
  subst hr; rw [liftAeneasResult_ok_bind]

theorem wp_liftAeneasResult_ok_bind_eq {r : Result α} {a : α} (hr : r = .ok a)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wp MSpecs M (liftAeneasResult r >>= k) Φ = wp MSpecs M (k a) Φ :=
  wpWith_liftAeneasResult_ok_bind_eq hr k Φ

theorem wpWith_liftAeneasResult_ok_bind {r : Result α} {a : α} (hr : r = .ok a)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (k a) Φ ⊢
      wpWith MSpecs M TermPost (liftAeneasResult r >>= k) Φ := by
  rw [wpWith_liftAeneasResult_ok_bind_eq hr]

theorem wp_liftAeneasResult_ok_bind {r : Result α} {a : α} (hr : r = .ok a)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wp MSpecs M (k a) Φ ⊢ wp MSpecs M (liftAeneasResult r >>= k) Φ :=
  wpWith_liftAeneasResult_ok_bind hr k Φ

@[simp] theorem wpWith_liftAeneasResult_ok_lit (a : α) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (liftAeneasResult (.ok a) : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ =
      iprop(|={M}=> Φ a) :=
  wpWith_liftAeneasResult_ok_eq rfl Φ

@[simp] theorem wp_liftAeneasResult_ok_lit (a : α) (Φ : α → IProp GF) :
    wp MSpecs M (liftAeneasResult (.ok a) : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ =
      iprop(|={M}=> Φ a) :=
  wpWith_liftAeneasResult_ok_lit a Φ

@[simp] theorem wpWith_liftAeneasResult_ok_lit_bind (a : α)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftAeneasResult (.ok a) >>= k) Φ =
      wpWith MSpecs M TermPost (k a) Φ :=
  wpWith_liftAeneasResult_ok_bind_eq rfl k Φ

@[simp] theorem wp_liftAeneasResult_ok_lit_bind (a : α)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wp MSpecs M (liftAeneasResult (.ok a) >>= k) Φ = wp MSpecs M (k a) Φ :=
  wpWith_liftAeneasResult_ok_lit_bind a k Φ

theorem wpWith_liftAeneasResult_undef_eq {r : Result α} (hr : r = .fail .undef)
    (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (liftAeneasResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ =
      iprop(|={M}=> TermPost (.Ub "Aeneas undef")) := by
  subst hr; rw [liftAeneasResult_undef, wpWith_ub]

theorem wpWith_liftAeneasResult_undef {r : Result α} (hr : r = .fail .undef)
    (Φ : α → IProp GF) :
    TermPost (.Ub "Aeneas undef") ⊢
      wpWith MSpecs M TermPost (liftAeneasResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ := by
  rw [wpWith_liftAeneasResult_undef_eq hr]; exact fupd_intro

theorem wpWith_liftAeneasResult_undef_bind_eq {r : Result α} (hr : r = .fail .undef)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftAeneasResult r >>= k) Φ =
      iprop(|={M}=> TermPost (.Ub "Aeneas undef")) := by
  subst hr; rw [liftAeneasResult_undef_bind, wpWith_ub]

theorem wpWith_liftAeneasResult_undef_bind {r : Result α} (hr : r = .fail .undef)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    TermPost (.Ub "Aeneas undef") ⊢ wpWith MSpecs M TermPost (liftAeneasResult r >>= k) Φ := by
  rw [wpWith_liftAeneasResult_undef_bind_eq hr]; exact fupd_intro

theorem wpWith_liftAeneasResult_panic_eq {r : Result α} {e : Error}
    (hr : r = .fail e) (he : e ≠ .undef) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (liftAeneasResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ =
      iprop(|={M}=> TermPost .Abort) := by
  subst hr; rw [liftAeneasResult_fail_ne_undef he, wpWith_panic]

theorem wpWith_liftAeneasResult_panic {r : Result α} {e : Error}
    (hr : r = .fail e) (he : e ≠ .undef) (Φ : α → IProp GF) :
    TermPost .Abort ⊢
      wpWith MSpecs M TermPost (liftAeneasResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ := by
  rw [wpWith_liftAeneasResult_panic_eq hr he]; exact fupd_intro

theorem wpWith_liftAeneasResult_panic_bind_eq {r : Result α} {e : Error}
    (hr : r = .fail e) (he : e ≠ .undef)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftAeneasResult r >>= k) Φ =
      iprop(|={M}=> TermPost .Abort) := by
  subst hr; rw [liftAeneasResult_fail_ne_undef_bind he, wpWith_panic]

theorem wpWith_liftAeneasResult_panic_bind {r : Result α} {e : Error}
    (hr : r = .fail e) (he : e ≠ .undef)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    TermPost .Abort ⊢ wpWith MSpecs M TermPost (liftAeneasResult r >>= k) Φ := by
  rw [wpWith_liftAeneasResult_panic_bind_eq hr he]; exact fupd_intro

theorem wpWith_liftAeneasResult_allowAbort_of_ne_undef
    (hpanic : ⊢ TermPost .Abort) {r : Result α} (hne : r ≠ .fail .undef)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    (∀ a, ⌜r = .ok a⌝ -∗ wpWith MSpecs M TermPost (k a) Φ) ⊢
      wpWith MSpecs M TermPost (liftAeneasResult r >>= k) Φ := by
  cases hr : r with
  | ok a =>
    refine .trans ?_ (wpWith_liftAeneasResult_ok_bind rfl k Φ)
    iintro H; iapply H $$ %a; ipureintro; rfl
  | fail e =>
    have he : e ≠ .undef := fun h => hne (by subst h; exact hr)
    refine (affine.trans hpanic).trans (wpWith_liftAeneasResult_panic_bind rfl he k Φ)

theorem wpWith_liftAeneasResult_allowAbort_of_ne_undef_ret
    (hpanic : ⊢ TermPost .Abort) {r : Result α} (hne : r ≠ .fail .undef)
    (Φ : α → IProp GF) :
    (∀ a, ⌜r = .ok a⌝ -∗ Φ a) ⊢
      wpWith MSpecs M TermPost (liftAeneasResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ := by
  cases hr : r with
  | ok a =>
    refine .trans ?_ (wpWith_liftAeneasResult_ok rfl Φ)
    iintro H; iapply H $$ %a; ipureintro; rfl
  | fail e =>
    have he : e ≠ .undef := fun h => hne (by subst h; exact hr)
    refine (affine.trans hpanic).trans (wpWith_liftAeneasResult_panic rfl he Φ)

theorem wpWith_liftAeneasResult_split (r : Result α)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    iprop((∀ a, ⌜r = .ok a⌝ -∗ wpWith MSpecs M TermPost (k a) Φ) ∧
      (⌜r = .fail .undef⌝ -∗ TermPost (.Ub "Aeneas undef")) ∧
      (⌜∃ e, r = .fail e ∧ e ≠ .undef⌝ -∗ TermPost .Abort)) ⊢
      wpWith MSpecs M TermPost (liftAeneasResult r >>= k) Φ := by
  cases hr : r with
  | ok a =>
    refine and_elim_l.trans (.trans ?_ (wpWith_liftAeneasResult_ok_bind rfl k Φ))
    iintro H; iapply H $$ %a; ipureintro; rfl
  | fail e =>
    cases e with
    | undef =>
      refine and_elim_r.trans (and_elim_l.trans (.trans ?_
        (wpWith_liftAeneasResult_undef_bind rfl k Φ)))
      iintro H; iapply H; ipureintro; rfl
    | assertionFailure | integerOverflow | divisionByZero
    | arrayOutOfBounds | maximumSizeExceeded | panic =>
      refine and_elim_r.trans (and_elim_r.trans (.trans ?_
        (wpWith_liftAeneasResult_panic_bind rfl (by decide) k Φ)))
      iintro H; iapply H; ipureintro; exact ⟨_, rfl, by decide⟩

theorem wpWith_liftAeneasResult_ret_split (r : Result α) (Φ : α → IProp GF) :
    iprop((∀ a, ⌜r = .ok a⌝ -∗ Φ a) ∧
      (⌜r = .fail .undef⌝ -∗ TermPost (.Ub "Aeneas undef")) ∧
      (⌜∃ e, r = .fail e ∧ e ≠ .undef⌝ -∗ TermPost .Abort)) ⊢
      wpWith MSpecs M TermPost (liftAeneasResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ := by
  cases hr : r with
  | ok a =>
    refine and_elim_l.trans (.trans ?_ (wpWith_liftAeneasResult_ok rfl Φ))
    iintro H; iapply H $$ %a; ipureintro; rfl
  | fail e =>
    cases e with
    | undef =>
      refine and_elim_r.trans (and_elim_l.trans (.trans ?_
        (wpWith_liftAeneasResult_undef rfl Φ)))
      iintro H; iapply H; ipureintro; rfl
    | assertionFailure | integerOverflow | divisionByZero
    | arrayOutOfBounds | maximumSizeExceeded | panic =>
      refine and_elim_r.trans (and_elim_r.trans (.trans ?_
        (wpWith_liftAeneasResult_panic rfl (by decide) Φ)))
      iintro H; iapply H; ipureintro; exact ⟨_, rfl, by decide⟩

theorem wp_liftAeneasResult_split (r : Result α)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    (∃ a, ⌜r = .ok a⌝ ∧ wp MSpecs M (k a) Φ) ⊢
      wp MSpecs M (liftAeneasResult r >>= k) Φ := by
  iintro ⟨%a, %ha, Hk⟩
  iapply (wpWith_liftAeneasResult_ok_bind ha k Φ)
  iexact Hk

theorem wp_liftAeneasResult_ret_split (r : Result α) (Φ : α → IProp GF) :
    (∃ a, ⌜r = .ok a⌝ ∧ Φ a) ⊢
      wp MSpecs M (liftAeneasResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ := by
  iintro ⟨%a, %ha, HΦ⟩
  iapply (wpWith_liftAeneasResult_ok ha Φ)
  iexact HΦ

/-! ### `wpWith` and `wp` Laws for `liftScalarResult` -/

theorem wpWith_liftScalarResult_ok_eq {r : ScalarResult α} {a : α} (hr : r = .ok a)
    (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ =
      iprop(|={M}=> Φ a) := by
  subst hr; rw [liftScalarResult_ok, wpWith_pure]

theorem wp_liftScalarResult_ok_eq {r : ScalarResult α} {a : α} (hr : r = .ok a)
    (Φ : α → IProp GF) :
    wp MSpecs M (liftScalarResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ =
      iprop(|={M}=> Φ a) :=
  wpWith_liftScalarResult_ok_eq hr Φ

theorem wpWith_liftScalarResult_ok {r : ScalarResult α} {a : α} (hr : r = .ok a)
    (Φ : α → IProp GF) :
    Φ a ⊢ wpWith MSpecs M TermPost (liftScalarResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ := by
  rw [wpWith_liftScalarResult_ok_eq hr]; exact fupd_intro

theorem wp_liftScalarResult_ok {r : ScalarResult α} {a : α} (hr : r = .ok a)
    (Φ : α → IProp GF) :
    Φ a ⊢ wp MSpecs M (liftScalarResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ :=
  wpWith_liftScalarResult_ok hr Φ

theorem wpWith_liftScalarResult_ok_bind_eq {r : ScalarResult α} {a : α} (hr : r = .ok a)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult r >>= k) Φ =
      wpWith MSpecs M TermPost (k a) Φ := by
  subst hr; rw [liftScalarResult_ok, LawfulMonad.pure_bind]

theorem wp_liftScalarResult_ok_bind_eq {r : ScalarResult α} {a : α} (hr : r = .ok a)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wp MSpecs M (liftScalarResult r >>= k) Φ = wp MSpecs M (k a) Φ :=
  wpWith_liftScalarResult_ok_bind_eq hr k Φ

theorem wpWith_liftScalarResult_ok_bind {r : ScalarResult α} {a : α} (hr : r = .ok a)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (k a) Φ ⊢
      wpWith MSpecs M TermPost (liftScalarResult r >>= k) Φ := by
  rw [wpWith_liftScalarResult_ok_bind_eq hr]

theorem wp_liftScalarResult_ok_bind {r : ScalarResult α} {a : α} (hr : r = .ok a)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wp MSpecs M (k a) Φ ⊢ wp MSpecs M (liftScalarResult r >>= k) Φ :=
  wpWith_liftScalarResult_ok_bind hr k Φ

theorem wpWith_liftScalarResult_undef_eq {r : ScalarResult α} (hr : r = .error .undef)
    (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ =
      iprop(|={M}=> TermPost (.Ub "Aeneas undef")) := by
  subst hr; rw [liftScalarResult_undef, wpWith_term_eq]

theorem wpWith_liftScalarResult_undef {r : ScalarResult α} (hr : r = .error .undef)
    (Φ : α → IProp GF) :
    TermPost (.Ub "Aeneas undef") ⊢
      wpWith MSpecs M TermPost (liftScalarResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ := by
  rw [wpWith_liftScalarResult_undef_eq hr]; exact fupd_intro

theorem wpWith_liftScalarResult_undef_bind_eq {r : ScalarResult α} (hr : r = .error .undef)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult r >>= k) Φ =
      iprop(|={M}=> TermPost (.Ub "Aeneas undef")) := by
  subst hr; rw [liftScalarResult_undef, MiniRust.Iris.TermE.term_bind, wpWith_term_eq]

theorem wpWith_liftScalarResult_undef_bind {r : ScalarResult α} (hr : r = .error .undef)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    TermPost (.Ub "Aeneas undef") ⊢ wpWith MSpecs M TermPost (liftScalarResult r >>= k) Φ := by
  rw [wpWith_liftScalarResult_undef_bind_eq hr]; exact fupd_intro

theorem wpWith_liftScalarResult_panic_eq {r : ScalarResult α} {e : ScalarError}
    (hr : r = .error e) (he : e ≠ .undef) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ =
      iprop(|={M}=> TermPost .Abort) := by
  subst hr; rw [liftScalarResult_eq_panic_of_ne_undef he, wpWith_panic]

theorem wpWith_liftScalarResult_panic {r : ScalarResult α} {e : ScalarError}
    (hr : r = .error e) (he : e ≠ .undef) (Φ : α → IProp GF) :
    TermPost .Abort ⊢
      wpWith MSpecs M TermPost (liftScalarResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ := by
  rw [wpWith_liftScalarResult_panic_eq hr he]; exact fupd_intro

theorem wpWith_liftScalarResult_panic_bind_eq {r : ScalarResult α} {e : ScalarError}
    (hr : r = .error e) (he : e ≠ .undef)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult r >>= k) Φ =
      iprop(|={M}=> TermPost .Abort) := by
  subst hr; rw [liftScalarResult_eq_panic_of_ne_undef he, panic_bind, wpWith_panic]

theorem wpWith_liftScalarResult_panic_bind {r : ScalarResult α} {e : ScalarError}
    (hr : r = .error e) (he : e ≠ .undef)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    TermPost .Abort ⊢ wpWith MSpecs M TermPost (liftScalarResult r >>= k) Φ := by
  rw [wpWith_liftScalarResult_panic_bind_eq hr he]; exact fupd_intro

theorem wpWith_liftScalarResult_allowAbort_of_ne_undef
    (hpanic : ⊢ TermPost .Abort) {r : ScalarResult α} (hne : r ≠ .error .undef)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    (∀ a, ⌜r = .ok a⌝ -∗ wpWith MSpecs M TermPost (k a) Φ) ⊢
      wpWith MSpecs M TermPost (liftScalarResult r >>= k) Φ := by
  rw [← liftAeneasResult_toAeneasResult]
  have hne' : r.toAeneasResult ≠ .fail .undef := by
    intro hbad; exact hne ((ScalarResult.toAeneasResult_eq_undef_iff r).mp hbad)
  refine .trans ?_ (wpWith_liftAeneasResult_allowAbort_of_ne_undef hpanic hne' k Φ)
  iintro H %a %ha
  iapply H $$ %a
  ipureintro
  exact (ScalarResult.toAeneasResult_eq_ok_iff r a).mp ha

theorem wpWith_liftScalarResult_allowAbort_of_ne_undef_ret
    (hpanic : ⊢ TermPost .Abort) {r : ScalarResult α} (hne : r ≠ .error .undef)
    (Φ : α → IProp GF) :
    (∀ a, ⌜r = .ok a⌝ -∗ Φ a) ⊢
      wpWith MSpecs M TermPost (liftScalarResult r : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ := by
  rw [← liftAeneasResult_toAeneasResult]
  have hne' : r.toAeneasResult ≠ .fail .undef := by
    intro hbad; exact hne ((ScalarResult.toAeneasResult_eq_undef_iff r).mp hbad)
  refine .trans ?_ (wpWith_liftAeneasResult_allowAbort_of_ne_undef_ret hpanic hne' Φ)
  iintro H %a %ha
  iapply H $$ %a
  ipureintro
  exact (ScalarResult.toAeneasResult_eq_ok_iff r a).mp ha

end WpLiftAeneasResult

end LiftAeneasResult

/-! ## 3. Zero-Cost `X86_64` ↔ Canonical 64-Bit `HiTyRel` Carrier Transport -/

section X86_64ScalarHiTyRelTransport

/-- Definitional pointer-width identity for `X86_64` (`(Target.ptrSize X86_64).bytesNat * 8 = 64`). -/
theorem x86_64_ptrBits_eq : (Target.ptrSize X86_64).bytesNat * 8 = 64 := rfl

/-- Zero-cost cast between `UScalar ptrBits₁ uty` and `UScalar ptrBits₂ uty` along `ptrBits₁ = ptrBits₂`. -/
@[reducible] def UScalar.castPtrBits {ptrBits₁ ptrBits₂ : Nat} {uty : MiniRust.LLBC.UIntTy}
    (h : ptrBits₁ = ptrBits₂) (x : UScalar ptrBits₁ uty) : UScalar ptrBits₂ uty :=
  h ▸ x

/-- Zero-cost cast between `IScalar ptrBits₁ ity` and `IScalar ptrBits₂ ity` along `ptrBits₁ = ptrBits₂`. -/
@[reducible] def IScalar.castPtrBits {ptrBits₁ ptrBits₂ : Nat} {ity : MiniRust.LLBC.IntTy}
    (h : ptrBits₁ = ptrBits₂) (x : IScalar ptrBits₁ ity) : IScalar ptrBits₂ ity :=
  h ▸ x

@[simp] theorem UScalar.castPtrBits_rfl {ptrBits : Nat} {uty : MiniRust.LLBC.UIntTy}
    (x : UScalar ptrBits uty) : x.castPtrBits rfl = x := rfl

@[simp] theorem IScalar.castPtrBits_rfl {ptrBits : Nat} {ity : MiniRust.LLBC.IntTy}
    (x : IScalar ptrBits ity) : x.castPtrBits rfl = x := rfl

@[simp] theorem UScalar.castPtrBits_val {ptrBits₁ ptrBits₂ : Nat} {uty : MiniRust.LLBC.UIntTy}
    (h : ptrBits₁ = ptrBits₂) (x : UScalar ptrBits₁ uty) :
    (x.castPtrBits h).val = x.val := by subst h; rfl

@[simp] theorem IScalar.castPtrBits_val {ptrBits₁ ptrBits₂ : Nat} {ity : MiniRust.LLBC.IntTy}
    (h : ptrBits₁ = ptrBits₂) (x : IScalar ptrBits₁ ity) :
    (x.castPtrBits h).val = x.val := by subst h; rfl

/-- Definitional zero-cost transport from `UScalar ((Target.ptrSize X86_64).bytesNat * 8) uty`
    to canonical 64-bit `UScalar 64 uty`. -/
@[reducible] def UScalar.to64 {uty : MiniRust.LLBC.UIntTy}
    (x : UScalar ((Target.ptrSize X86_64).bytesNat * 8) uty) : UScalar 64 uty := x

/-- Definitional zero-cost transport from canonical 64-bit `UScalar 64 uty`
    to `UScalar ((Target.ptrSize X86_64).bytesNat * 8) uty`. -/
@[reducible] def UScalar.of64 {uty : MiniRust.LLBC.UIntTy}
    (x : UScalar 64 uty) : UScalar ((Target.ptrSize X86_64).bytesNat * 8) uty := x

/-- Definitional zero-cost transport from `IScalar ((Target.ptrSize X86_64).bytesNat * 8) ity`
    to canonical 64-bit `IScalar 64 ity`. -/
@[reducible] def IScalar.to64 {ity : MiniRust.LLBC.IntTy}
    (x : IScalar ((Target.ptrSize X86_64).bytesNat * 8) ity) : IScalar 64 ity := x

/-- Definitional zero-cost transport from canonical 64-bit `IScalar 64 ity`
    to `IScalar ((Target.ptrSize X86_64).bytesNat * 8) ity`. -/
@[reducible] def IScalar.of64 {ity : MiniRust.LLBC.IntTy}
    (x : IScalar 64 ity) : IScalar ((Target.ptrSize X86_64).bytesNat * 8) ity := x

section HiTyRel64

open _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  [BasicMemGS X86_64 GF] [LLBCBaseGS GF] {Eff : Effect.{0}}

/-- Underlying `uScalarHiTyRel` instantiated at `X86_64` with canonical alignment. -/
@[reducible] private def uScalarHiTyRelX86_64 (pc : ProgCtx X86_64) (uty : MiniRust.LLBC.UIntTy) :
    HiTyRel X86_64 GF Eff pc :=
  uScalarHiTyRel (GF := GF) (Eff := Eff) pc uty
    ⟨(UIntTy.toMiniIntType X86_64 uty).size.bytesNat.log2⟩
    (UIntTy.toMiniIntType_validSize_x86_64 uty)
    (UIntTy.toMiniIntType_align?_x86_64 uty)

/-- Underlying `iScalarHiTyRel` instantiated at `X86_64` with canonical alignment. -/
@[reducible] private def iScalarHiTyRelX86_64 (pc : ProgCtx X86_64) (ity : MiniRust.LLBC.IntTy) :
    HiTyRel X86_64 GF Eff pc :=
  iScalarHiTyRel (GF := GF) (Eff := Eff) pc ity
    ⟨(IntTy.toMiniIntType X86_64 ity).size.bytesNat.log2⟩
    (IntTy.toMiniIntType_validSize_x86_64 ity)
    (IntTy.toMiniIntType_align?_x86_64 ity)

/-- `X86_64` unsigned scalar `HiTyRel` whose `.HiTy` is definitionally `UScalar 64 uty`. -/
@[reducible] def uScalarHiTyRel64 (pc : ProgCtx X86_64) (uty : MiniRust.LLBC.UIntTy) :
    HiTyRel X86_64 GF Eff pc where
  HiTy := UScalar 64 uty
  ShrWit := Unit
  inh := inferInstance
  semInterp := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).semInterp
  zeroShareSteps := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).zeroShareSteps
  ownRel := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).ownRel
  hiOwnVal := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).hiOwnVal
  shrRel := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).shrRel
  ownRel_wf := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).ownRel_wf
  shrRel_wf := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).shrRel_wf
  shrRel_fractional := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).shrRel_fractional
  hiUnshareMask := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).hiUnshareMask
  hiUnshareMask_sub := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).hiUnshareMask_sub
  hi_share := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).hi_share
  hi_unshare := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).hi_unshare
  hi_load_val := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).hi_load_val
  hiDerefTok := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).hiDerefTok
  hiDerefTok_timeless := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).hiDerefTok_timeless
  hiOwnVal_acc_deref := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).hiOwnVal_acc_deref
  hi_check_deref := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).hi_check_deref
  hi_store_val := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).hi_store_val
  dropItree := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).dropItree
  deinitPlace := (uScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc uty).deinitPlace

/-- `X86_64` signed scalar `HiTyRel` whose `.HiTy` is definitionally `IScalar 64 ity`. -/
@[reducible] def iScalarHiTyRel64 (pc : ProgCtx X86_64) (ity : MiniRust.LLBC.IntTy) :
    HiTyRel X86_64 GF Eff pc where
  HiTy := IScalar 64 ity
  ShrWit := Unit
  inh := inferInstance
  semInterp := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).semInterp
  zeroShareSteps := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).zeroShareSteps
  ownRel := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).ownRel
  hiOwnVal := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).hiOwnVal
  shrRel := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).shrRel
  ownRel_wf := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).ownRel_wf
  shrRel_wf := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).shrRel_wf
  shrRel_fractional := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).shrRel_fractional
  hiUnshareMask := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).hiUnshareMask
  hiUnshareMask_sub := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).hiUnshareMask_sub
  hi_share := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).hi_share
  hi_unshare := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).hi_unshare
  hi_load_val := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).hi_load_val
  hiDerefTok := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).hiDerefTok
  hiDerefTok_timeless := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).hiDerefTok_timeless
  hiOwnVal_acc_deref := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).hiOwnVal_acc_deref
  hi_check_deref := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).hi_check_deref
  hi_store_val := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).hi_store_val
  dropItree := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).dropItree
  deinitPlace := (iScalarHiTyRelX86_64 (GF := GF) (Eff := Eff) pc ity).deinitPlace

instance instHiPureDropUScalarHiTyRel64 (pc : ProgCtx X86_64) (uty : MiniRust.LLBC.UIntTy) :
    HiPureDrop (uScalarHiTyRel64 (GF := GF) (Eff := Eff) pc uty) :=
  ⟨fun a =>
    (instHiPureDropUScalarHiTyRel (GF := GF) (Eff := Eff) pc uty
      ⟨(UIntTy.toMiniIntType X86_64 uty).size.bytesNat.log2⟩
      (UIntTy.toMiniIntType_validSize_x86_64 uty)
      (UIntTy.toMiniIntType_align?_x86_64 uty)).dropItree_eq a⟩

instance instHiCopyUScalarHiTyRel64 (pc : ProgCtx X86_64) (uty : MiniRust.LLBC.UIntTy) :
    HiCopy (uScalarHiTyRel64 (GF := GF) (Eff := Eff) pc uty) :=
  letI hc := instHiCopyUScalarHiTyRel (GF := GF) (Eff := Eff) pc uty
    ⟨(UIntTy.toMiniIntType X86_64 uty).size.bytesNat.log2⟩
    (UIntTy.toMiniIntType_validSize_x86_64 uty)
    (UIntTy.toMiniIntType_align?_x86_64 uty)
  { ownRel_persistent := hc.ownRel_persistent
    ownRel_timeless := hc.ownRel_timeless
    hiOwnVal_persistent := hc.hiOwnVal_persistent
    hiOwnVal_timeless := hc.hiOwnVal_timeless
    ownRel_deepFreeze := hc.ownRel_deepFreeze }

instance instHiSendUScalarHiTyRel64 (pc : ProgCtx X86_64) (uty : MiniRust.LLBC.UIntTy) :
    HiSend (uScalarHiTyRel64 (GF := GF) (Eff := Eff) pc uty) :=
  letI hs := instHiSendUScalarHiTyRel (GF := GF) (Eff := Eff) pc uty
    ⟨(UIntTy.toMiniIntType X86_64 uty).size.bytesNat.log2⟩
    (UIntTy.toMiniIntType_validSize_x86_64 uty)
    (UIntTy.toMiniIntType_align?_x86_64 uty)
  { sem_send := hs.sem_send
    ownRel_send := hs.ownRel_send
    hiOwnVal_send := hs.hiOwnVal_send }

instance instHiSyncUScalarHiTyRel64 (pc : ProgCtx X86_64) (uty : MiniRust.LLBC.UIntTy) :
    HiSync (uScalarHiTyRel64 (GF := GF) (Eff := Eff) pc uty) :=
  letI hs := instHiSyncUScalarHiTyRel (GF := GF) (Eff := Eff) pc uty
    ⟨(UIntTy.toMiniIntType X86_64 uty).size.bytesNat.log2⟩
    (UIntTy.toMiniIntType_validSize_x86_64 uty)
    (UIntTy.toMiniIntType_align?_x86_64 uty)
  { sem_sync := hs.sem_sync
    shrRel_sync := hs.shrRel_sync
    shrRel_split_timeless := hs.shrRel_split_timeless
    shrPlace_split_timeless := hs.shrPlace_split_timeless }

instance instHiAgreeUScalarHiTyRel64 (pc : ProgCtx X86_64) (uty : MiniRust.LLBC.UIntTy) :
    HiAgree (uScalarHiTyRel64 (GF := GF) (Eff := Eff) pc uty) :=
  letI ha := instHiAgreeUScalarHiTyRel (GF := GF) (Eff := Eff) pc uty
    ⟨(UIntTy.toMiniIntType X86_64 uty).size.bytesNat.log2⟩
    (UIntTy.toMiniIntType_validSize_x86_64 uty)
    (UIntTy.toMiniIntType_align?_x86_64 uty)
  { ownRel_agree := ha.ownRel_agree
    shrRel_agree := ha.shrRel_agree }

instance instHiPureDropIScalarHiTyRel64 (pc : ProgCtx X86_64) (ity : MiniRust.LLBC.IntTy) :
    HiPureDrop (iScalarHiTyRel64 (GF := GF) (Eff := Eff) pc ity) :=
  ⟨fun a =>
    (instHiPureDropIScalarHiTyRel (GF := GF) (Eff := Eff) pc ity
      ⟨(IntTy.toMiniIntType X86_64 ity).size.bytesNat.log2⟩
      (IntTy.toMiniIntType_validSize_x86_64 ity)
      (IntTy.toMiniIntType_align?_x86_64 ity)).dropItree_eq a⟩

instance instHiCopyIScalarHiTyRel64 (pc : ProgCtx X86_64) (ity : MiniRust.LLBC.IntTy) :
    HiCopy (iScalarHiTyRel64 (GF := GF) (Eff := Eff) pc ity) :=
  letI hc := instHiCopyIScalarHiTyRel (GF := GF) (Eff := Eff) pc ity
    ⟨(IntTy.toMiniIntType X86_64 ity).size.bytesNat.log2⟩
    (IntTy.toMiniIntType_validSize_x86_64 ity)
    (IntTy.toMiniIntType_align?_x86_64 ity)
  { ownRel_persistent := hc.ownRel_persistent
    ownRel_timeless := hc.ownRel_timeless
    hiOwnVal_persistent := hc.hiOwnVal_persistent
    hiOwnVal_timeless := hc.hiOwnVal_timeless
    ownRel_deepFreeze := hc.ownRel_deepFreeze }

instance instHiSendIScalarHiTyRel64 (pc : ProgCtx X86_64) (ity : MiniRust.LLBC.IntTy) :
    HiSend (iScalarHiTyRel64 (GF := GF) (Eff := Eff) pc ity) :=
  letI hs := instHiSendIScalarHiTyRel (GF := GF) (Eff := Eff) pc ity
    ⟨(IntTy.toMiniIntType X86_64 ity).size.bytesNat.log2⟩
    (IntTy.toMiniIntType_validSize_x86_64 ity)
    (IntTy.toMiniIntType_align?_x86_64 ity)
  { sem_send := hs.sem_send
    ownRel_send := hs.ownRel_send
    hiOwnVal_send := hs.hiOwnVal_send }

instance instHiSyncIScalarHiTyRel64 (pc : ProgCtx X86_64) (ity : MiniRust.LLBC.IntTy) :
    HiSync (iScalarHiTyRel64 (GF := GF) (Eff := Eff) pc ity) :=
  letI hs := instHiSyncIScalarHiTyRel (GF := GF) (Eff := Eff) pc ity
    ⟨(IntTy.toMiniIntType X86_64 ity).size.bytesNat.log2⟩
    (IntTy.toMiniIntType_validSize_x86_64 ity)
    (IntTy.toMiniIntType_align?_x86_64 ity)
  { sem_sync := hs.sem_sync
    shrRel_sync := hs.shrRel_sync
    shrRel_split_timeless := hs.shrRel_split_timeless
    shrPlace_split_timeless := hs.shrPlace_split_timeless }

instance instHiAgreeIScalarHiTyRel64 (pc : ProgCtx X86_64) (ity : MiniRust.LLBC.IntTy) :
    HiAgree (iScalarHiTyRel64 (GF := GF) (Eff := Eff) pc ity) :=
  letI ha := instHiAgreeIScalarHiTyRel (GF := GF) (Eff := Eff) pc ity
    ⟨(IntTy.toMiniIntType X86_64 ity).size.bytesNat.log2⟩
    (IntTy.toMiniIntType_validSize_x86_64 ity)
    (IntTy.toMiniIntType_align?_x86_64 ity)
  { ownRel_agree := ha.ownRel_agree
    shrRel_agree := ha.shrRel_agree }

@[simp] theorem uScalarHiTyRel64_resolvedTy (pc : ProgCtx X86_64) (uty : MiniRust.LLBC.UIntTy) :
    (uScalarHiTyRel64 (GF := GF) (Eff := Eff) pc uty).semInterp.resolvedTy =
      intResolvedTy (UIntTy.toMiniIntType X86_64 uty)
        ⟨(UIntTy.toMiniIntType X86_64 uty).size.bytesNat.log2⟩ := rfl

@[simp] theorem uScalarHiTyRel64_ownRel (pc : ProgCtx X86_64) (uty : MiniRust.LLBC.UIntTy)
    (γt : _root_.LLBC.LLBCThreadId) (a : UScalar 64 uty) (v : _root_.LLBC.LLBCVal) :
    (uScalarHiTyRel64 (GF := GF) (Eff := Eff) pc uty).ownRel γt a v =
      iprop(⌜v = .int a.val⌝) := rfl

@[simp] theorem uScalarHiTyRel64_shrRel (pc : ProgCtx X86_64) (uty : MiniRust.LLBC.UIntTy)
    (γt : _root_.LLBC.LLBCThreadId) (q : Qp) (a : UScalar 64 uty) (w : Unit)
    (u : _root_.LLBC.LLBCVal) :
    (uScalarHiTyRel64 (GF := GF) (Eff := Eff) pc uty).shrRel γt q a w u =
      iprop(⌜u = .int a.val⌝) := rfl

theorem uScalarHiTyRel64_hiOwnVal_iff (pc : ProgCtx X86_64) (uty : MiniRust.LLBC.UIntTy)
    (γt : _root_.LLBC.LLBCThreadId) (a : UScalar 64 uty) (mv : MrValue) :
    (uScalarHiTyRel64 (GF := GF) (Eff := Eff) pc uty).hiOwnVal γt a mv ⊣⊢@{IProp GF}
      ⌜mv = .Int a.val⌝ :=
  uScalarHiTyRel_hiOwnVal_iff pc uty _ _ _ γt a mv

@[simp] theorem iScalarHiTyRel64_resolvedTy (pc : ProgCtx X86_64) (ity : MiniRust.LLBC.IntTy) :
    (iScalarHiTyRel64 (GF := GF) (Eff := Eff) pc ity).semInterp.resolvedTy =
      intResolvedTy (IntTy.toMiniIntType X86_64 ity)
        ⟨(IntTy.toMiniIntType X86_64 ity).size.bytesNat.log2⟩ := rfl

@[simp] theorem iScalarHiTyRel64_ownRel (pc : ProgCtx X86_64) (ity : MiniRust.LLBC.IntTy)
    (γt : _root_.LLBC.LLBCThreadId) (a : IScalar 64 ity) (v : _root_.LLBC.LLBCVal) :
    (iScalarHiTyRel64 (GF := GF) (Eff := Eff) pc ity).ownRel γt a v =
      iprop(⌜v = .int a.val⌝) := rfl

@[simp] theorem iScalarHiTyRel64_shrRel (pc : ProgCtx X86_64) (ity : MiniRust.LLBC.IntTy)
    (γt : _root_.LLBC.LLBCThreadId) (q : Qp) (a : IScalar 64 ity) (w : Unit)
    (u : _root_.LLBC.LLBCVal) :
    (iScalarHiTyRel64 (GF := GF) (Eff := Eff) pc ity).shrRel γt q a w u =
      iprop(⌜u = .int a.val⌝) := rfl

theorem iScalarHiTyRel64_hiOwnVal_iff (pc : ProgCtx X86_64) (ity : MiniRust.LLBC.IntTy)
    (γt : _root_.LLBC.LLBCThreadId) (a : IScalar 64 ity) (mv : MrValue) :
    (iScalarHiTyRel64 (GF := GF) (Eff := Eff) pc ity).hiOwnVal γt a mv ⊣⊢@{IProp GF}
      ⌜mv = .Int a.val⌝ :=
  iScalarHiTyRel_hiOwnVal_iff pc ity _ _ _ γt a mv

/-- Canonical `X86_64` `u8` `HiTyRel` (`HiTy` is definitionally `U8`). -/
abbrev u8HiTyRel (pc : ProgCtx X86_64) : HiTyRel X86_64 GF Eff pc := uScalarHiTyRel64 pc .U8
/-- Canonical `X86_64` `u16` `HiTyRel` (`HiTy` is definitionally `U16`). -/
abbrev u16HiTyRel (pc : ProgCtx X86_64) : HiTyRel X86_64 GF Eff pc := uScalarHiTyRel64 pc .U16
/-- Canonical `X86_64` `u32` `HiTyRel` (`HiTy` is definitionally `U32`). -/
abbrev u32HiTyRel (pc : ProgCtx X86_64) : HiTyRel X86_64 GF Eff pc := uScalarHiTyRel64 pc .U32
/-- Canonical `X86_64` `u64` `HiTyRel` (`HiTy` is definitionally `U64`). -/
abbrev u64HiTyRel (pc : ProgCtx X86_64) : HiTyRel X86_64 GF Eff pc := uScalarHiTyRel64 pc .U64
/-- Canonical `X86_64` `u128` `HiTyRel` (`HiTy` is definitionally `U128`). -/
abbrev u128HiTyRel (pc : ProgCtx X86_64) : HiTyRel X86_64 GF Eff pc := uScalarHiTyRel64 pc .U128
/-- Canonical `X86_64` `usize` `HiTyRel` (`HiTy` is definitionally `Usize`). -/
abbrev usizeHiTyRel (pc : ProgCtx X86_64) : HiTyRel X86_64 GF Eff pc := uScalarHiTyRel64 pc .Usize

/-- Canonical `X86_64` `i8` `HiTyRel` (`HiTy` is definitionally `I8`). -/
abbrev i8HiTyRel (pc : ProgCtx X86_64) : HiTyRel X86_64 GF Eff pc := iScalarHiTyRel64 pc .I8
/-- Canonical `X86_64` `i16` `HiTyRel` (`HiTy` is definitionally `I16`). -/
abbrev i16HiTyRel (pc : ProgCtx X86_64) : HiTyRel X86_64 GF Eff pc := iScalarHiTyRel64 pc .I16
/-- Canonical `X86_64` `i32` `HiTyRel` (`HiTy` is definitionally `I32`). -/
abbrev i32HiTyRel (pc : ProgCtx X86_64) : HiTyRel X86_64 GF Eff pc := iScalarHiTyRel64 pc .I32
/-- Canonical `X86_64` `i64` `HiTyRel` (`HiTy` is definitionally `I64`). -/
abbrev i64HiTyRel (pc : ProgCtx X86_64) : HiTyRel X86_64 GF Eff pc := iScalarHiTyRel64 pc .I64
/-- Canonical `X86_64` `i128` `HiTyRel` (`HiTy` is definitionally `I128`). -/
abbrev i128HiTyRel (pc : ProgCtx X86_64) : HiTyRel X86_64 GF Eff pc := iScalarHiTyRel64 pc .I128
/-- Canonical `X86_64` `isize` `HiTyRel` (`HiTy` is definitionally `Isize`). -/
abbrev isizeHiTyRel (pc : ProgCtx X86_64) : HiTyRel X86_64 GF Eff pc := iScalarHiTyRel64 pc .Isize

theorem u8HiTyRel_hiTy (pc : ProgCtx X86_64) :
    (u8HiTyRel (GF := GF) (Eff := Eff) pc).HiTy = U8 := rfl
theorem u16HiTyRel_hiTy (pc : ProgCtx X86_64) :
    (u16HiTyRel (GF := GF) (Eff := Eff) pc).HiTy = U16 := rfl
theorem u32HiTyRel_hiTy (pc : ProgCtx X86_64) :
    (u32HiTyRel (GF := GF) (Eff := Eff) pc).HiTy = U32 := rfl
theorem u64HiTyRel_hiTy (pc : ProgCtx X86_64) :
    (u64HiTyRel (GF := GF) (Eff := Eff) pc).HiTy = U64 := rfl
theorem u128HiTyRel_hiTy (pc : ProgCtx X86_64) :
    (u128HiTyRel (GF := GF) (Eff := Eff) pc).HiTy = U128 := rfl
theorem usizeHiTyRel_hiTy (pc : ProgCtx X86_64) :
    (usizeHiTyRel (GF := GF) (Eff := Eff) pc).HiTy = Usize := rfl
theorem i8HiTyRel_hiTy (pc : ProgCtx X86_64) :
    (i8HiTyRel (GF := GF) (Eff := Eff) pc).HiTy = I8 := rfl
theorem i16HiTyRel_hiTy (pc : ProgCtx X86_64) :
    (i16HiTyRel (GF := GF) (Eff := Eff) pc).HiTy = I16 := rfl
theorem i32HiTyRel_hiTy (pc : ProgCtx X86_64) :
    (i32HiTyRel (GF := GF) (Eff := Eff) pc).HiTy = I32 := rfl
theorem i64HiTyRel_hiTy (pc : ProgCtx X86_64) :
    (i64HiTyRel (GF := GF) (Eff := Eff) pc).HiTy = I64 := rfl
theorem i128HiTyRel_hiTy (pc : ProgCtx X86_64) :
    (i128HiTyRel (GF := GF) (Eff := Eff) pc).HiTy = I128 := rfl
theorem isizeHiTyRel_hiTy (pc : ProgCtx X86_64) :
    (isizeHiTyRel (GF := GF) (Eff := Eff) pc).HiTy = Isize := rfl

end HiTyRel64

end X86_64ScalarHiTyRelTransport

/-! ## 4. Slice/Array Bounds Check `indexList?` & `wpWith` / `wp` Specs -/

section IndexList

/-- Slice/array bounds-checked indexing for `List α` indexed by 64-bit `Usize`.
    Returns `.ok xs[idx.toNat]` if `idx.toNat < xs.length`, and `.fail .arrayOutOfBounds` otherwise. -/
def indexList? {α : Type} (xs : List α) (idx : Usize) : Result α :=
  match xs[idx.toNat]? with
  | some a => .ok a
  | none => .fail .arrayOutOfBounds

theorem indexList?_of_lt {α : Type} (xs : List α) (idx : Usize) (h : idx.toNat < xs.length) :
    indexList? xs idx = .ok xs[idx.toNat] := by
  simp [indexList?, List.getElem?_eq_getElem h]

theorem indexList?_of_ge {α : Type} (xs : List α) (idx : Usize) (h : xs.length ≤ idx.toNat) :
    indexList? xs idx = .fail .arrayOutOfBounds := by
  simp [indexList?, List.getElem?_eq_none h]

theorem indexList?_eq_ok_iff {α : Type} (xs : List α) (idx : Usize) (a : α) :
    indexList? xs idx = .ok a ↔ ∃ h : idx.toNat < xs.length, xs[idx.toNat] = a := by
  by_cases h : idx.toNat < xs.length
  · rw [indexList?_of_lt xs idx h]
    constructor
    · intro hok; cases hok; exact ⟨h, rfl⟩
    · rintro ⟨_, ha⟩; exact congrArg Result.ok ha
  · have hge : xs.length ≤ idx.toNat := Nat.le_of_not_lt h
    rw [indexList?_of_ge xs idx hge]
    constructor
    · intro hbad; cases hbad
    · rintro ⟨hlt, _⟩; exact absurd hlt h

theorem indexList?_ne_undef {α : Type} (xs : List α) (idx : Usize) :
    indexList? xs idx ≠ .fail .undef := by
  unfold indexList?
  cases xs[idx.toNat]? <;> simp

section IndexListWp

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF} {α β : Type}

theorem wpWith_indexList?_inBounds_eq (xs : List α) (idx : Usize)
    (h : idx.toNat < xs.length) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost
        (liftAeneasResult (indexList? xs idx) : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ =
      iprop(|={M}=> Φ xs[idx.toNat]) :=
  wpWith_liftAeneasResult_ok_eq (indexList?_of_lt xs idx h) Φ

theorem wp_indexList?_inBounds_eq (xs : List α) (idx : Usize)
    (h : idx.toNat < xs.length) (Φ : α → IProp GF) :
    wp MSpecs M
        (liftAeneasResult (indexList? xs idx) : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ =
      iprop(|={M}=> Φ xs[idx.toNat]) :=
  wpWith_indexList?_inBounds_eq xs idx h Φ

theorem wpWith_indexList?_inBounds (xs : List α) (idx : Usize)
    (h : idx.toNat < xs.length) (Φ : α → IProp GF) :
    Φ xs[idx.toNat] ⊢
      wpWith MSpecs M TermPost
        (liftAeneasResult (indexList? xs idx) : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ :=
  wpWith_liftAeneasResult_ok (indexList?_of_lt xs idx h) Φ

theorem wp_indexList?_inBounds (xs : List α) (idx : Usize)
    (h : idx.toNat < xs.length) (Φ : α → IProp GF) :
    Φ xs[idx.toNat] ⊢
      wp MSpecs M
        (liftAeneasResult (indexList? xs idx) : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ :=
  wpWith_indexList?_inBounds xs idx h Φ

theorem wpWith_indexList?_inBounds_bind_eq (xs : List α) (idx : Usize)
    (h : idx.toNat < xs.length) (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β)
    (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftAeneasResult (indexList? xs idx) >>= k) Φ =
      wpWith MSpecs M TermPost (k xs[idx.toNat]) Φ :=
  wpWith_liftAeneasResult_ok_bind_eq (indexList?_of_lt xs idx h) k Φ

theorem wp_indexList?_inBounds_bind_eq (xs : List α) (idx : Usize)
    (h : idx.toNat < xs.length) (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β)
    (Φ : β → IProp GF) :
    wp MSpecs M (liftAeneasResult (indexList? xs idx) >>= k) Φ =
      wp MSpecs M (k xs[idx.toNat]) Φ :=
  wpWith_indexList?_inBounds_bind_eq xs idx h k Φ

theorem wpWith_indexList?_inBounds_bind (xs : List α) (idx : Usize)
    (h : idx.toNat < xs.length) (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β)
    (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (k xs[idx.toNat]) Φ ⊢
      wpWith MSpecs M TermPost (liftAeneasResult (indexList? xs idx) >>= k) Φ :=
  wpWith_liftAeneasResult_ok_bind (indexList?_of_lt xs idx h) k Φ

theorem wp_indexList?_inBounds_bind (xs : List α) (idx : Usize)
    (h : idx.toNat < xs.length) (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β)
    (Φ : β → IProp GF) :
    wp MSpecs M (k xs[idx.toNat]) Φ ⊢
      wp MSpecs M (liftAeneasResult (indexList? xs idx) >>= k) Φ :=
  wpWith_indexList?_inBounds_bind xs idx h k Φ

theorem wpWith_indexList?_oob_eq (xs : List α) (idx : Usize)
    (h : xs.length ≤ idx.toNat) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost
        (liftAeneasResult (indexList? xs idx) : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ =
      iprop(|={M}=> TermPost .Abort) :=
  wpWith_liftAeneasResult_panic_eq (indexList?_of_ge xs idx h) (by decide) Φ

theorem wpWith_indexList?_oob (xs : List α) (idx : Usize)
    (h : xs.length ≤ idx.toNat) (Φ : α → IProp GF) :
    TermPost .Abort ⊢
      wpWith MSpecs M TermPost
        (liftAeneasResult (indexList? xs idx) : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ :=
  wpWith_liftAeneasResult_panic (indexList?_of_ge xs idx h) (by decide) Φ

theorem wpWith_indexList?_oob_bind_eq (xs : List α) (idx : Usize)
    (h : xs.length ≤ idx.toNat) (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β)
    (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftAeneasResult (indexList? xs idx) >>= k) Φ =
      iprop(|={M}=> TermPost .Abort) :=
  wpWith_liftAeneasResult_panic_bind_eq (indexList?_of_ge xs idx h) (by decide) k Φ

theorem wpWith_indexList?_allowAbort (hpanic : ⊢ TermPost .Abort) (xs : List α) (idx : Usize)
    (Φ : α → IProp GF) :
    (∀ h : idx.toNat < xs.length, Φ xs[idx.toNat]) ⊢
      wpWith MSpecs M TermPost
        (liftAeneasResult (indexList? xs idx) : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ := by
  by_cases h : idx.toNat < xs.length
  · refine .trans ?_ (wpWith_indexList?_inBounds xs idx h Φ)
    iintro H; iapply H $$ %h
  · exact (affine.trans hpanic).trans (wpWith_indexList?_oob xs idx (Nat.le_of_not_lt h) Φ)

theorem wpWith_indexList?_allowAbort_bind (hpanic : ⊢ TermPost .Abort) (xs : List α) (idx : Usize)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    (∀ h : idx.toNat < xs.length, wpWith MSpecs M TermPost (k xs[idx.toNat]) Φ) ⊢
      wpWith MSpecs M TermPost (liftAeneasResult (indexList? xs idx) >>= k) Φ := by
  by_cases h : idx.toNat < xs.length
  · refine .trans ?_ (wpWith_indexList?_inBounds_bind xs idx h k Φ)
    iintro H; iapply H $$ %h
  · exact (affine.trans hpanic).trans
      (wpWith_liftAeneasResult_panic_bind (indexList?_of_ge xs idx (Nat.le_of_not_lt h)) (by decide) k Φ)

theorem wpWith_indexList? (xs : List α) (idx : Usize) (Φ : α → IProp GF) :
    iprop((∀ h : idx.toNat < xs.length, Φ xs[idx.toNat]) ∧
      (⌜xs.length ≤ idx.toNat⌝ -∗ TermPost .Abort)) ⊢
      wpWith MSpecs M TermPost
        (liftAeneasResult (indexList? xs idx) : _root_.ITree.ITree (termE ⊕ₑ Eff) α) Φ := by
  by_cases h : idx.toNat < xs.length
  · refine and_elim_l.trans (.trans ?_ (wpWith_indexList?_inBounds xs idx h Φ))
    iintro H; iapply H $$ %h
  · have hge : xs.length ≤ idx.toNat := Nat.le_of_not_lt h
    refine and_elim_r.trans (.trans ?_ (wpWith_indexList?_oob xs idx hge Φ))
    iintro H; iapply H; ipureintro; exact hge

end IndexListWp

end IndexList

/-! ## 5. `wpWith` & `wp` Specs for `UScalar` / `IScalar` Checked & Wrapping Operations -/

section ScalarOpsWp

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF} {ptrBits : Nat}

private theorem uscalar_add_of_inBounds {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (h : UScalar.canRepresent ptrBits ty (l.val + r.val) = true) :
    UScalar.add l r = .ok (UScalar.addWrap l r) :=
  (UScalar.add_eq_ok_iff l r (UScalar.addWrap l r)).mpr ⟨h, UScalar.addWrap_val_of_inBounds h⟩

private theorem uscalar_sub_of_inBounds {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (h : UScalar.canRepresent ptrBits ty (l.val - r.val) = true) :
    UScalar.sub l r = .ok (UScalar.subWrap l r) := by
  have hr : r.val ≤ l.val := (UScalar.canRepresent_iff ptrBits ty _).mp h |>.1 |> fun h0 => by omega
  exact (UScalar.sub_eq_ok_iff l r (UScalar.subWrap l r)).mpr ⟨h, UScalar.subWrap_val_of_le hr⟩

private theorem uscalar_mul_of_inBounds {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (h : UScalar.canRepresent ptrBits ty (l.val * r.val) = true) :
    UScalar.mul l r = .ok (UScalar.mulWrap l r) :=
  (UScalar.mul_eq_ok_iff l r (UScalar.mulWrap l r)).mpr ⟨h, UScalar.mulWrap_val_of_inBounds h⟩

private theorem iscalar_add_of_inBounds {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (h : IScalar.canRepresent ptrBits ty (l.val + r.val) = true) :
    IScalar.add l r = .ok (IScalar.addWrap l r) :=
  (IScalar.add_eq_ok_iff l r (IScalar.addWrap l r)).mpr ⟨h, IScalar.addWrap_val_of_inBounds hw h⟩

private theorem iscalar_sub_of_inBounds {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (h : IScalar.canRepresent ptrBits ty (l.val - r.val) = true) :
    IScalar.sub l r = .ok (IScalar.subWrap l r) :=
  (IScalar.sub_eq_ok_iff l r (IScalar.subWrap l r)).mpr ⟨h, IScalar.subWrap_val_of_inBounds hw h⟩

private theorem iscalar_mul_of_inBounds {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (h : IScalar.canRepresent ptrBits ty (l.val * r.val) = true) :
    IScalar.mul l r = .ok (IScalar.mulWrap l r) :=
  (IScalar.mul_eq_ok_iff l r (IScalar.mulWrap l r)).mpr ⟨h, IScalar.mulWrap_val_of_inBounds hw h⟩

private theorem uscalar_div_ne_zero {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (hr : r.val ≠ 0) : UScalar.div l r = .ok ⟨BitVec.udiv l.bv r.bv⟩ := by
  unfold UScalar.div; simp [hr]

private theorem uscalar_rem_ne_zero {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (hr : r.val ≠ 0) : UScalar.rem l r = .ok ⟨BitVec.umod l.bv r.bv⟩ := by
  unfold UScalar.rem; simp [hr]

private theorem uscalar_divWrap_ne_zero {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (hr : r.val ≠ 0) : UScalar.divWrap l r = .ok ⟨BitVec.udiv l.bv r.bv⟩ := by
  unfold UScalar.divWrap; simp [hr]

private theorem uscalar_remWrap_ne_zero {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (hr : r.val ≠ 0) : UScalar.remWrap l r = .ok ⟨BitVec.umod l.bv r.bv⟩ := by
  unfold UScalar.remWrap; simp [hr]

private theorem iscalar_div_ok {ty : MiniRust.LLBC.IntTy} {l r : IScalar ptrBits ty}
    (hr : r.val ≠ 0) (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1)) :
    IScalar.div l r = .ok ⟨BitVec.sdiv l.bv r.bv⟩ := by
  unfold IScalar.div
  have h1 : (r.val == 0) = false := beq_false_of_ne hr
  have h2 : (l.val == IScalar.min ptrBits ty && r.val == -1) = false := by
    rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
    by_cases hl : l.val = IScalar.min ptrBits ty
    · right; exact fun hr1 => hov ⟨hl, hr1⟩
    · left; exact hl
  rw [h1, h2]; rfl

private theorem iscalar_rem_ok {ty : MiniRust.LLBC.IntTy} {l r : IScalar ptrBits ty}
    (hr : r.val ≠ 0) (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1)) :
    IScalar.rem l r = .ok ⟨BitVec.srem l.bv r.bv⟩ := by
  unfold IScalar.rem
  have h1 : (r.val == 0) = false := beq_false_of_ne hr
  have h2 : (l.val == IScalar.min ptrBits ty && r.val == -1) = false := by
    rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
    by_cases hl : l.val = IScalar.min ptrBits ty
    · right; exact fun hr1 => hov ⟨hl, hr1⟩
    · left; exact hl
  rw [h1, h2]; rfl

private theorem iscalar_divWrap_ok {ty : MiniRust.LLBC.IntTy} {l r : IScalar ptrBits ty}
    (hr : r.val ≠ 0) (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1)) :
    IScalar.divWrap l r = .ok ⟨BitVec.sdiv l.bv r.bv⟩ := by
  unfold IScalar.divWrap
  have h1 : (r.val == 0) = false := beq_false_of_ne hr
  have h2 : (l.val == IScalar.min ptrBits ty && r.val == -1) = false := by
    rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
    by_cases hl : l.val = IScalar.min ptrBits ty
    · right; exact fun hr1 => hov ⟨hl, hr1⟩
    · left; exact hl
  rw [h1, h2]; rfl

private theorem iscalar_remWrap_ok {ty : MiniRust.LLBC.IntTy} {l r : IScalar ptrBits ty}
    (hr : r.val ≠ 0) (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1)) :
    IScalar.remWrap l r = .ok ⟨BitVec.srem l.bv r.bv⟩ := by
  unfold IScalar.remWrap
  have h1 : (r.val == 0) = false := beq_false_of_ne hr
  have h2 : (l.val == IScalar.min ptrBits ty && r.val == -1) = false := by
    rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
    by_cases hl : l.val = IScalar.min ptrBits ty
    · right; exact fun hr1 => hov ⟨hl, hr1⟩
    · left; exact hl
  rw [h1, h2]; rfl

/-! ### Checked `UScalar` Operations (`wpWith` & `wp`) -/

theorem wpWith_uscalar_add {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (h : UScalar.canRepresent ptrBits ty (l.val + r.val) = true)
    (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = l.val + r.val⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (UScalar.add l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ := by
  refine .trans ?_ (wpWith_liftScalarResult_ok (uscalar_add_of_inBounds h) Φ)
  iintro H; iapply H $$ %(UScalar.addWrap l r)
  ipureintro; exact UScalar.addWrap_val_of_inBounds h

theorem wp_uscalar_add {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (h : UScalar.canRepresent ptrBits ty (l.val + r.val) = true)
    (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = l.val + r.val⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (liftScalarResult (UScalar.add l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ :=
  wpWith_uscalar_add h Φ

theorem wpWith_uscalar_sub {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (h : UScalar.canRepresent ptrBits ty (l.val - r.val) = true)
    (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = l.val - r.val⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (UScalar.sub l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ := by
  have hr : r.val ≤ l.val := (UScalar.canRepresent_iff ptrBits ty _).mp h |>.1 |> fun h0 => by omega
  refine .trans ?_ (wpWith_liftScalarResult_ok (uscalar_sub_of_inBounds h) Φ)
  iintro H; iapply H $$ %(UScalar.subWrap l r)
  ipureintro; exact UScalar.subWrap_val_of_le hr

theorem wp_uscalar_sub {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (h : UScalar.canRepresent ptrBits ty (l.val - r.val) = true)
    (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = l.val - r.val⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (liftScalarResult (UScalar.sub l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ :=
  wpWith_uscalar_sub h Φ

theorem wpWith_uscalar_mul {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (h : UScalar.canRepresent ptrBits ty (l.val * r.val) = true)
    (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = l.val * r.val⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (UScalar.mul l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ := by
  refine .trans ?_ (wpWith_liftScalarResult_ok (uscalar_mul_of_inBounds h) Φ)
  iintro H; iapply H $$ %(UScalar.mulWrap l r)
  ipureintro; exact UScalar.mulWrap_val_of_inBounds h

theorem wp_uscalar_mul {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (h : UScalar.canRepresent ptrBits ty (l.val * r.val) = true)
    (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = l.val * r.val⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (liftScalarResult (UScalar.mul l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ :=
  wpWith_uscalar_mul h Φ

theorem wpWith_uscalar_div {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (hr : r.val ≠ 0) (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = Int.tdiv l.val r.val⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (UScalar.div l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ := by
  have hok := uscalar_div_ne_zero (l := l) hr
  refine .trans ?_ (wpWith_liftScalarResult_ok hok Φ)
  iintro H; iapply H $$ %⟨BitVec.udiv l.bv r.bv⟩
  ipureintro; exact UScalar.div_val hok

theorem wp_uscalar_div {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (hr : r.val ≠ 0) (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = Int.tdiv l.val r.val⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (liftScalarResult (UScalar.div l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ :=
  wpWith_uscalar_div hr Φ

theorem wpWith_uscalar_rem {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (hr : r.val ≠ 0) (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = Int.tmod l.val r.val⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (UScalar.rem l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ := by
  have hok := uscalar_rem_ne_zero (l := l) hr
  refine .trans ?_ (wpWith_liftScalarResult_ok hok Φ)
  iintro H; iapply H $$ %⟨BitVec.umod l.bv r.bv⟩
  ipureintro; exact UScalar.rem_val hok

theorem wp_uscalar_rem {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (hr : r.val ≠ 0) (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = Int.tmod l.val r.val⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (liftScalarResult (UScalar.rem l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ :=
  wpWith_uscalar_rem hr Φ

theorem wpWith_uscalar_div_zero {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (hr : r.val = 0) (Φ : UScalar ptrBits ty → IProp GF) :
    TermPost .Abort ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (UScalar.div l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ :=
  wpWith_liftScalarResult_panic (UScalar.div_zero l r hr) (by decide) Φ

theorem wpWith_uscalar_rem_zero {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (hr : r.val = 0) (Φ : UScalar ptrBits ty → IProp GF) :
    TermPost .Abort ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (UScalar.rem l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ :=
  wpWith_liftScalarResult_panic (UScalar.rem_zero l r hr) (by decide) Φ

theorem wpWith_uscalar_divWrap {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (hr : r.val ≠ 0) (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = Int.tdiv l.val r.val⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (UScalar.divWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ := by
  have hok := uscalar_divWrap_ne_zero (l := l) hr
  refine .trans ?_ (wpWith_liftScalarResult_ok hok Φ)
  iintro H; iapply H $$ %⟨BitVec.udiv l.bv r.bv⟩
  ipureintro; exact ((UScalar.divWrap_ok_iff l r _).mp hok).2

theorem wp_uscalar_divWrap {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (hr : r.val ≠ 0) (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = Int.tdiv l.val r.val⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (liftScalarResult (UScalar.divWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ :=
  wpWith_uscalar_divWrap hr Φ

theorem wpWith_uscalar_divWrap_zero {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (hr : r.val = 0) (Φ : UScalar ptrBits ty → IProp GF) :
    TermPost (.Ub "Aeneas undef") ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (UScalar.divWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ :=
  wpWith_liftScalarResult_undef (UScalar.divWrap_zero l r hr) Φ

theorem wpWith_uscalar_remWrap {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (hr : r.val ≠ 0) (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = Int.tmod l.val r.val⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (UScalar.remWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ := by
  have hok := uscalar_remWrap_ne_zero (l := l) hr
  refine .trans ?_ (wpWith_liftScalarResult_ok hok Φ)
  iintro H; iapply H $$ %⟨BitVec.umod l.bv r.bv⟩
  ipureintro; exact ((UScalar.remWrap_ok_iff l r _).mp hok).2

theorem wp_uscalar_remWrap {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (hr : r.val ≠ 0) (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = Int.tmod l.val r.val⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (liftScalarResult (UScalar.remWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ :=
  wpWith_uscalar_remWrap hr Φ

theorem wpWith_uscalar_remWrap_zero {ty : MiniRust.LLBC.UIntTy} {l r : UScalar ptrBits ty}
    (hr : r.val = 0) (Φ : UScalar ptrBits ty → IProp GF) :
    TermPost (.Ub "Aeneas undef") ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (UScalar.remWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ :=
  wpWith_liftScalarResult_undef (UScalar.remWrap_zero l r hr) Φ

/-! ### Checked & Wrapping `IScalar` Operations (`wpWith` & `wp`) -/

theorem wpWith_iscalar_add {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {l r : IScalar ptrBits ty} (h : IScalar.canRepresent ptrBits ty (l.val + r.val) = true)
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = l.val + r.val⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (IScalar.add l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ := by
  refine .trans ?_ (wpWith_liftScalarResult_ok (iscalar_add_of_inBounds hw h) Φ)
  iintro H; iapply H $$ %(IScalar.addWrap l r)
  ipureintro; exact IScalar.addWrap_val_of_inBounds hw h

theorem wp_iscalar_add {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {l r : IScalar ptrBits ty} (h : IScalar.canRepresent ptrBits ty (l.val + r.val) = true)
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = l.val + r.val⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (liftScalarResult (IScalar.add l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ :=
  wpWith_iscalar_add hw h Φ

theorem wpWith_iscalar_sub {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {l r : IScalar ptrBits ty} (h : IScalar.canRepresent ptrBits ty (l.val - r.val) = true)
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = l.val - r.val⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (IScalar.sub l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ := by
  refine .trans ?_ (wpWith_liftScalarResult_ok (iscalar_sub_of_inBounds hw h) Φ)
  iintro H; iapply H $$ %(IScalar.subWrap l r)
  ipureintro; exact IScalar.subWrap_val_of_inBounds hw h

theorem wp_iscalar_sub {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {l r : IScalar ptrBits ty} (h : IScalar.canRepresent ptrBits ty (l.val - r.val) = true)
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = l.val - r.val⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (liftScalarResult (IScalar.sub l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ :=
  wpWith_iscalar_sub hw h Φ

theorem wpWith_iscalar_mul {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {l r : IScalar ptrBits ty} (h : IScalar.canRepresent ptrBits ty (l.val * r.val) = true)
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = l.val * r.val⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (IScalar.mul l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ := by
  refine .trans ?_ (wpWith_liftScalarResult_ok (iscalar_mul_of_inBounds hw h) Φ)
  iintro H; iapply H $$ %(IScalar.mulWrap l r)
  ipureintro; exact IScalar.mulWrap_val_of_inBounds hw h

theorem wp_iscalar_mul {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {l r : IScalar ptrBits ty} (h : IScalar.canRepresent ptrBits ty (l.val * r.val) = true)
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = l.val * r.val⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (liftScalarResult (IScalar.mul l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ :=
  wpWith_iscalar_mul hw h Φ

theorem wpWith_iscalar_div {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {l r : IScalar ptrBits ty} (hr : r.val ≠ 0)
    (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1))
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = Int.tdiv l.val r.val⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (IScalar.div l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ := by
  have hok := iscalar_div_ok (l := l) hr hov
  refine .trans ?_ (wpWith_liftScalarResult_ok hok Φ)
  iintro H; iapply H $$ %⟨BitVec.sdiv l.bv r.bv⟩
  ipureintro; exact (IScalar.div_val hw hok).2.2

theorem wp_iscalar_div {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {l r : IScalar ptrBits ty} (hr : r.val ≠ 0)
    (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1))
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = Int.tdiv l.val r.val⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (liftScalarResult (IScalar.div l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ :=
  wpWith_iscalar_div hw hr hov Φ

theorem wpWith_iscalar_rem {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {l r : IScalar ptrBits ty} (hr : r.val ≠ 0)
    (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1))
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = Int.tmod l.val r.val⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (IScalar.rem l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ := by
  have hok := iscalar_rem_ok (l := l) hr hov
  refine .trans ?_ (wpWith_liftScalarResult_ok hok Φ)
  iintro H; iapply H $$ %⟨BitVec.srem l.bv r.bv⟩
  ipureintro; exact (IScalar.rem_val hw hok).2.2

theorem wp_iscalar_rem {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {l r : IScalar ptrBits ty} (hr : r.val ≠ 0)
    (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1))
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = Int.tmod l.val r.val⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (liftScalarResult (IScalar.rem l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ :=
  wpWith_iscalar_rem hw hr hov Φ

theorem wpWith_iscalar_divWrap {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {l r : IScalar ptrBits ty} (hr : r.val ≠ 0)
    (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1))
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = Int.tdiv l.val r.val⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (IScalar.divWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ := by
  have hok := iscalar_divWrap_ok (l := l) hr hov
  refine .trans ?_ (wpWith_liftScalarResult_ok hok Φ)
  iintro H; iapply H $$ %⟨BitVec.sdiv l.bv r.bv⟩
  ipureintro; exact (IScalar.divWrap_val hw hok).2.2

theorem wp_iscalar_divWrap {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {l r : IScalar ptrBits ty} (hr : r.val ≠ 0)
    (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1))
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = Int.tdiv l.val r.val⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (liftScalarResult (IScalar.divWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ :=
  wpWith_iscalar_divWrap hw hr hov Φ

theorem wpWith_iscalar_divWrap_ub {ty : MiniRust.LLBC.IntTy} {l r : IScalar ptrBits ty}
    (h : r.val = 0 ∨ (l.val = IScalar.min ptrBits ty ∧ r.val = -1))
    (Φ : IScalar ptrBits ty → IProp GF) :
    TermPost (.Ub "Aeneas undef") ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (IScalar.divWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ :=
  wpWith_liftScalarResult_undef ((IScalar.divWrap_err_iff l r).mpr h) Φ

theorem wpWith_iscalar_remWrap {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {l r : IScalar ptrBits ty} (hr : r.val ≠ 0)
    (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1))
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = Int.tmod l.val r.val⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (IScalar.remWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ := by
  have hok := iscalar_remWrap_ok (l := l) hr hov
  refine .trans ?_ (wpWith_liftScalarResult_ok hok Φ)
  iintro H; iapply H $$ %⟨BitVec.srem l.bv r.bv⟩
  ipureintro; exact (IScalar.remWrap_val hw hok).2.2

theorem wp_iscalar_remWrap {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {l r : IScalar ptrBits ty} (hr : r.val ≠ 0)
    (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1))
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = Int.tmod l.val r.val⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (liftScalarResult (IScalar.remWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ :=
  wpWith_iscalar_remWrap hw hr hov Φ

theorem wpWith_iscalar_remWrap_ub {ty : MiniRust.LLBC.IntTy} {l r : IScalar ptrBits ty}
    (h : r.val = 0 ∨ (l.val = IScalar.min ptrBits ty ∧ r.val = -1))
    (Φ : IScalar ptrBits ty → IProp GF) :
    TermPost (.Ub "Aeneas undef") ⊢
      wpWith MSpecs M TermPost
        (liftScalarResult (IScalar.remWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ :=
  wpWith_liftScalarResult_undef ((IScalar.remWrap_err_iff l r).mpr h) Φ

/-! ### Pure Wrapping `UScalar` / `IScalar` Step Rules (`wpWith` & `wp`) -/

theorem wpWith_uscalar_addWrap {ty : MiniRust.LLBC.UIntTy} (l r : UScalar ptrBits ty)
    (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = (l.val + r.val) % (2 : Int) ^ UIntTy.numBits ptrBits ty⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (pure (UScalar.addWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ := by
  rw [wpWith_pure]
  refine .trans ?_ fupd_intro
  iintro H; iapply H $$ %(UScalar.addWrap l r)
  ipureintro; exact UScalar.addWrap_val l r

theorem wp_uscalar_addWrap {ty : MiniRust.LLBC.UIntTy} (l r : UScalar ptrBits ty)
    (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = (l.val + r.val) % (2 : Int) ^ UIntTy.numBits ptrBits ty⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (pure (UScalar.addWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ :=
  wpWith_uscalar_addWrap l r Φ

theorem wpWith_uscalar_subWrap {ty : MiniRust.LLBC.UIntTy} (l r : UScalar ptrBits ty)
    (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = (l.val - r.val) % (2 : Int) ^ UIntTy.numBits ptrBits ty⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (pure (UScalar.subWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ := by
  rw [wpWith_pure]
  refine .trans ?_ fupd_intro
  iintro H; iapply H $$ %(UScalar.subWrap l r)
  ipureintro; exact UScalar.subWrap_val l r

theorem wp_uscalar_subWrap {ty : MiniRust.LLBC.UIntTy} (l r : UScalar ptrBits ty)
    (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = (l.val - r.val) % (2 : Int) ^ UIntTy.numBits ptrBits ty⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (pure (UScalar.subWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ :=
  wpWith_uscalar_subWrap l r Φ

theorem wpWith_uscalar_mulWrap {ty : MiniRust.LLBC.UIntTy} (l r : UScalar ptrBits ty)
    (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = (l.val * r.val) % (2 : Int) ^ UIntTy.numBits ptrBits ty⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (pure (UScalar.mulWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ := by
  rw [wpWith_pure]
  refine .trans ?_ fupd_intro
  iintro H; iapply H $$ %(UScalar.mulWrap l r)
  ipureintro; exact UScalar.mulWrap_val l r

theorem wp_uscalar_mulWrap {ty : MiniRust.LLBC.UIntTy} (l r : UScalar ptrBits ty)
    (Φ : UScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = (l.val * r.val) % (2 : Int) ^ UIntTy.numBits ptrBits ty⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (pure (UScalar.mulWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (UScalar ptrBits ty)) Φ :=
  wpWith_uscalar_mulWrap l r Φ

theorem wpWith_iscalar_addWrap {ty : MiniRust.LLBC.IntTy} (l r : IScalar ptrBits ty)
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = (l.val + r.val).bmod (2 ^ IntTy.numBits ptrBits ty)⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (pure (IScalar.addWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ := by
  rw [wpWith_pure]
  refine .trans ?_ fupd_intro
  iintro H; iapply H $$ %(IScalar.addWrap l r)
  ipureintro; exact IScalar.addWrap_val l r

theorem wp_iscalar_addWrap {ty : MiniRust.LLBC.IntTy} (l r : IScalar ptrBits ty)
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = (l.val + r.val).bmod (2 ^ IntTy.numBits ptrBits ty)⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (pure (IScalar.addWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ :=
  wpWith_iscalar_addWrap l r Φ

theorem wpWith_iscalar_subWrap {ty : MiniRust.LLBC.IntTy} (l r : IScalar ptrBits ty)
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = (l.val - r.val).bmod (2 ^ IntTy.numBits ptrBits ty)⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (pure (IScalar.subWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ := by
  rw [wpWith_pure]
  refine .trans ?_ fupd_intro
  iintro H; iapply H $$ %(IScalar.subWrap l r)
  ipureintro; exact IScalar.subWrap_val l r

theorem wp_iscalar_subWrap {ty : MiniRust.LLBC.IntTy} (l r : IScalar ptrBits ty)
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = (l.val - r.val).bmod (2 ^ IntTy.numBits ptrBits ty)⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (pure (IScalar.subWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ :=
  wpWith_iscalar_subWrap l r Φ

theorem wpWith_iscalar_mulWrap {ty : MiniRust.LLBC.IntTy} (l r : IScalar ptrBits ty)
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = (l.val * r.val).bmod (2 ^ IntTy.numBits ptrBits ty)⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost
        (pure (IScalar.mulWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ := by
  rw [wpWith_pure]
  refine .trans ?_ fupd_intro
  iintro H; iapply H $$ %(IScalar.mulWrap l r)
  ipureintro; exact IScalar.mulWrap_val l r

theorem wp_iscalar_mulWrap {ty : MiniRust.LLBC.IntTy} (l r : IScalar ptrBits ty)
    (Φ : IScalar ptrBits ty → IProp GF) :
    (∀ z, ⌜z.val = (l.val * r.val).bmod (2 ^ IntTy.numBits ptrBits ty)⌝ -∗ Φ z) ⊢
      wp MSpecs M
        (pure (IScalar.mulWrap l r) : _root_.ITree.ITree (termE ⊕ₑ Eff) (IScalar ptrBits ty)) Φ :=
  wpWith_iscalar_mulWrap l r Φ

end ScalarOpsWp

/-! ## 6. `wpWith` & `wp` Specs for `evalIntBinOpITree` and `evalIntUnOpITree` -/

section EvalIntOpITreeWp

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF} {ptrBits : Nat}

/-! ### Helper Pure Evaluator Characterization Lemmas -/

private theorem evalIntBinOp_sub_inBounds_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (h : UScalar.canRepresent ptrBits ty (l.val - r.val) = true) :
    ∃ z, evalIntBinOp (.Sub mode) (.unsigned ty l) (.unsigned ty r) = .ok (.unsigned ty z) ∧
      z.val = l.val - r.val := by
  have hr : r.val ≤ l.val := (UScalar.canRepresent_iff ptrBits ty _).mp h |>.1 |> fun h0 => by omega
  simp only [evalIntBinOp, ↓reduceDIte]
  cases mode with
  | Wrap => exact ⟨UScalar.subWrap l r, rfl, UScalar.subWrap_val_of_le hr⟩
  | Panic =>
    obtain ⟨u, hu⟩ : ∃ u, UScalar.ofInt? ptrBits ty (l.val - r.val) = some u := by
      unfold UScalar.ofInt?; simp [h]
    have hsub : UScalar.sub l r = .ok u := by simp [UScalar.sub, ScalarResult.ofOption, hu]
    exact ⟨u, by simp [UScalar.subMode, hsub, Except.map], UScalar.sub_val hsub⟩
  | UB =>
    obtain ⟨u, hu⟩ : ∃ u, UScalar.ofInt? ptrBits ty (l.val - r.val) = some u := by
      unfold UScalar.ofInt?; simp [h]
    have hsub : UScalar.subUnchecked l r = .ok u := by
      simp [UScalar.subUnchecked, UScalar.sub, ScalarResult.ofOption, ScalarResult.toUb, hu]
    exact ⟨u, by simp [UScalar.subMode, hsub, Except.map], UScalar.ofInt?_val hu⟩

private theorem evalIntBinOp_sub_inBounds_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (h : IScalar.canRepresent ptrBits ty (l.val - r.val) = true) :
    ∃ z, evalIntBinOp (.Sub mode) (.signed ty l) (.signed ty r) = .ok (.signed ty z) ∧
      z.val = l.val - r.val := by
  simp only [evalIntBinOp, ↓reduceDIte]
  cases mode with
  | Wrap => exact ⟨IScalar.subWrap l r, rfl, IScalar.subWrap_val_of_inBounds hw h⟩
  | Panic =>
    obtain ⟨u, hu⟩ : ∃ u, IScalar.ofInt? ptrBits ty (l.val - r.val) = some u := by
      unfold IScalar.ofInt?; simp [h]
    have hsub : IScalar.sub l r = .ok u := by simp [IScalar.sub, ScalarResult.ofOption, hu]
    exact ⟨u, by simp [IScalar.subMode, hsub, Except.map], IScalar.sub_val hsub⟩
  | UB =>
    obtain ⟨u, hu⟩ : ∃ u, IScalar.ofInt? ptrBits ty (l.val - r.val) = some u := by
      unfold IScalar.ofInt?; simp [h]
    have hsub : IScalar.subUnchecked l r = .ok u := by
      simp [IScalar.subUnchecked, IScalar.sub, ScalarResult.ofOption, ScalarResult.toUb, hu]
    exact ⟨u, by simp [IScalar.subMode, hsub, Except.map], IScalar.ofInt?_val hu⟩

private theorem evalIntBinOp_mul_inBounds_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (h : UScalar.canRepresent ptrBits ty (l.val * r.val) = true) :
    ∃ z, evalIntBinOp (.Mul mode) (.unsigned ty l) (.unsigned ty r) = .ok (.unsigned ty z) ∧
      z.val = l.val * r.val := by
  simp only [evalIntBinOp, ↓reduceDIte]
  cases mode with
  | Wrap => exact ⟨UScalar.mulWrap l r, rfl, UScalar.mulWrap_val_of_inBounds h⟩
  | Panic =>
    obtain ⟨u, hu⟩ : ∃ u, UScalar.ofInt? ptrBits ty (l.val * r.val) = some u := by
      unfold UScalar.ofInt?; simp [h]
    have hmul : UScalar.mul l r = .ok u := by simp [UScalar.mul, ScalarResult.ofOption, hu]
    exact ⟨u, by simp [UScalar.mulMode, hmul, Except.map], UScalar.mul_val hmul⟩
  | UB =>
    obtain ⟨u, hu⟩ : ∃ u, UScalar.ofInt? ptrBits ty (l.val * r.val) = some u := by
      unfold UScalar.ofInt?; simp [h]
    have hmul : UScalar.mulUnchecked l r = .ok u := by
      simp [UScalar.mulUnchecked, UScalar.mul, ScalarResult.ofOption, ScalarResult.toUb, hu]
    exact ⟨u, by simp [UScalar.mulMode, hmul, Except.map], UScalar.ofInt?_val hu⟩

private theorem evalIntBinOp_mul_inBounds_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (h : IScalar.canRepresent ptrBits ty (l.val * r.val) = true) :
    ∃ z, evalIntBinOp (.Mul mode) (.signed ty l) (.signed ty r) = .ok (.signed ty z) ∧
      z.val = l.val * r.val := by
  simp only [evalIntBinOp, ↓reduceDIte]
  cases mode with
  | Wrap => exact ⟨IScalar.mulWrap l r, rfl, IScalar.mulWrap_val_of_inBounds hw h⟩
  | Panic =>
    obtain ⟨u, hu⟩ : ∃ u, IScalar.ofInt? ptrBits ty (l.val * r.val) = some u := by
      unfold IScalar.ofInt?; simp [h]
    have hmul : IScalar.mul l r = .ok u := by simp [IScalar.mul, ScalarResult.ofOption, hu]
    exact ⟨u, by simp [IScalar.mulMode, hmul, Except.map], IScalar.mul_val hmul⟩
  | UB =>
    obtain ⟨u, hu⟩ : ∃ u, IScalar.ofInt? ptrBits ty (l.val * r.val) = some u := by
      unfold IScalar.ofInt?; simp [h]
    have hmul : IScalar.mulUnchecked l r = .ok u := by
      simp [IScalar.mulUnchecked, IScalar.mul, ScalarResult.ofOption, ScalarResult.toUb, hu]
    exact ⟨u, by simp [IScalar.mulMode, hmul, Except.map], IScalar.ofInt?_val hu⟩

private theorem evalIntBinOp_div_ok_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (hr : r.val ≠ 0) :
    ∃ z, evalIntBinOp (.Div mode) (.unsigned ty l) (.unsigned ty r) = .ok (.unsigned ty z) ∧
      z.val = Int.tdiv l.val r.val := by
  rw [evalIntBinOp_div_u]
  cases mode with
  | Wrap | UB =>
    have hok : UScalar.divWrap l r = .ok ⟨BitVec.udiv l.bv r.bv⟩ := by
      unfold UScalar.divWrap; simp [hr]
    exact ⟨⟨BitVec.udiv l.bv r.bv⟩, by simp [UScalar.divMode, hok, Except.map],
      ((UScalar.divWrap_ok_iff l r _).mp hok).2⟩
  | Panic =>
    have hok : UScalar.div l r = .ok ⟨BitVec.udiv l.bv r.bv⟩ := by
      unfold UScalar.div; simp [hr]
    exact ⟨⟨BitVec.udiv l.bv r.bv⟩, by simp [UScalar.divMode, hok, Except.map], UScalar.div_val hok⟩

private theorem evalIntBinOp_rem_ok_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (hr : r.val ≠ 0) :
    ∃ z, evalIntBinOp (.Rem mode) (.unsigned ty l) (.unsigned ty r) = .ok (.unsigned ty z) ∧
      z.val = Int.tmod l.val r.val := by
  rw [evalIntBinOp_rem_u]
  cases mode with
  | Wrap | UB =>
    have hok : UScalar.remWrap l r = .ok ⟨BitVec.umod l.bv r.bv⟩ := by
      unfold UScalar.remWrap; simp [hr]
    exact ⟨⟨BitVec.umod l.bv r.bv⟩, by simp [UScalar.remMode, hok, Except.map],
      ((UScalar.remWrap_ok_iff l r _).mp hok).2⟩
  | Panic =>
    have hok : UScalar.rem l r = .ok ⟨BitVec.umod l.bv r.bv⟩ := by
      unfold UScalar.rem; simp [hr]
    exact ⟨⟨BitVec.umod l.bv r.bv⟩, by simp [UScalar.remMode, hok, Except.map], UScalar.rem_val hok⟩

private theorem evalIntBinOp_div_ok_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (hr : r.val ≠ 0) (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1)) :
    ∃ z, evalIntBinOp (.Div mode) (.signed ty l) (.signed ty r) = .ok (.signed ty z) ∧
      z.val = Int.tdiv l.val r.val := by
  rw [evalIntBinOp_div_i]
  cases mode with
  | Wrap | UB =>
    have hok : IScalar.divWrap l r = .ok ⟨BitVec.sdiv l.bv r.bv⟩ := by
      unfold IScalar.divWrap
      have h1 : (r.val == 0) = false := beq_false_of_ne hr
      have h2 : (l.val == IScalar.min ptrBits ty && r.val == -1) = false := by
        rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
        by_cases hl : l.val = IScalar.min ptrBits ty
        · right; exact fun hr1 => hov ⟨hl, hr1⟩
        · left; exact hl
      rw [h1, h2]; rfl
    exact ⟨⟨BitVec.sdiv l.bv r.bv⟩, by simp [IScalar.divMode, hok, Except.map],
      (IScalar.divWrap_val hw hok).2.2⟩
  | Panic =>
    have hok : IScalar.div l r = .ok ⟨BitVec.sdiv l.bv r.bv⟩ := by
      unfold IScalar.div
      have h1 : (r.val == 0) = false := beq_false_of_ne hr
      have h2 : (l.val == IScalar.min ptrBits ty && r.val == -1) = false := by
        rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
        by_cases hl : l.val = IScalar.min ptrBits ty
        · right; exact fun hr1 => hov ⟨hl, hr1⟩
        · left; exact hl
      rw [h1, h2]; rfl
    exact ⟨⟨BitVec.sdiv l.bv r.bv⟩, by simp [IScalar.divMode, hok, Except.map],
      (IScalar.div_val hw hok).2.2⟩

private theorem evalIntBinOp_rem_ok_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (hr : r.val ≠ 0) (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1)) :
    ∃ z, evalIntBinOp (.Rem mode) (.signed ty l) (.signed ty r) = .ok (.signed ty z) ∧
      z.val = Int.tmod l.val r.val := by
  rw [evalIntBinOp_rem_i]
  cases mode with
  | Wrap | UB =>
    have hok : IScalar.remWrap l r = .ok ⟨BitVec.srem l.bv r.bv⟩ := by
      unfold IScalar.remWrap
      have h1 : (r.val == 0) = false := beq_false_of_ne hr
      have h2 : (l.val == IScalar.min ptrBits ty && r.val == -1) = false := by
        rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
        by_cases hl : l.val = IScalar.min ptrBits ty
        · right; exact fun hr1 => hov ⟨hl, hr1⟩
        · left; exact hl
      rw [h1, h2]; rfl
    exact ⟨⟨BitVec.srem l.bv r.bv⟩, by simp [IScalar.remMode, hok, Except.map],
      (IScalar.remWrap_val hw hok).2.2⟩
  | Panic =>
    have hok : IScalar.rem l r = .ok ⟨BitVec.srem l.bv r.bv⟩ := by
      unfold IScalar.rem
      have h1 : (r.val == 0) = false := beq_false_of_ne hr
      have h2 : (l.val == IScalar.min ptrBits ty && r.val == -1) = false := by
        rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
        by_cases hl : l.val = IScalar.min ptrBits ty
        · right; exact fun hr1 => hov ⟨hl, hr1⟩
        · left; exact hl
      rw [h1, h2]; rfl
    exact ⟨⟨BitVec.srem l.bv r.bv⟩, by simp [IScalar.remMode, hok, Except.map],
      (IScalar.rem_val hw hok).2.2⟩

/-! ### General `wpWith` & `wp` Specs for `evalIntBinOpITree` and `evalIntUnOpITree` -/

theorem wpWith_evalIntBinOpITree_ok_eq {op : MiniRust.LLBC.BinOp}
    {lhs rhs z : ScalarVal ptrBits} (h : evalIntBinOp op lhs rhs = .ok z)
    (Φ : ScalarVal ptrBits → IProp GF) :
    wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) op lhs rhs) Φ = iprop(|={M}=> Φ z) :=
  wpWith_liftScalarResult_ok_eq h Φ

theorem wp_evalIntBinOpITree_ok_eq {op : MiniRust.LLBC.BinOp}
    {lhs rhs z : ScalarVal ptrBits} (h : evalIntBinOp op lhs rhs = .ok z)
    (Φ : ScalarVal ptrBits → IProp GF) :
    wp MSpecs M (evalIntBinOpITree (E := termE ⊕ₑ Eff) op lhs rhs) Φ = iprop(|={M}=> Φ z) :=
  wpWith_evalIntBinOpITree_ok_eq h Φ

theorem wpWith_evalIntBinOpITree_ok {op : MiniRust.LLBC.BinOp}
    {lhs rhs z : ScalarVal ptrBits} (h : evalIntBinOp op lhs rhs = .ok z)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ z ⊢ wpWith MSpecs M TermPost
      (evalIntBinOpITree (E := termE ⊕ₑ Eff) op lhs rhs) Φ :=
  wpWith_liftScalarResult_ok h Φ

theorem wp_evalIntBinOpITree_ok {op : MiniRust.LLBC.BinOp}
    {lhs rhs z : ScalarVal ptrBits} (h : evalIntBinOp op lhs rhs = .ok z)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ z ⊢ wp MSpecs M (evalIntBinOpITree (E := termE ⊕ₑ Eff) op lhs rhs) Φ :=
  wpWith_evalIntBinOpITree_ok h Φ

theorem wpWith_evalIntBinOpITree_ok_bind_eq {β : Type} {op : MiniRust.LLBC.BinOp}
    {lhs rhs z : ScalarVal ptrBits} (h : evalIntBinOp op lhs rhs = .ok z)
    (k : ScalarVal ptrBits → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (evalIntBinOpITree op lhs rhs >>= k) Φ =
      wpWith MSpecs M TermPost (k z) Φ :=
  wpWith_liftScalarResult_ok_bind_eq h k Φ

theorem wp_evalIntBinOpITree_ok_bind_eq {β : Type} {op : MiniRust.LLBC.BinOp}
    {lhs rhs z : ScalarVal ptrBits} (h : evalIntBinOp op lhs rhs = .ok z)
    (k : ScalarVal ptrBits → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wp MSpecs M (evalIntBinOpITree op lhs rhs >>= k) Φ = wp MSpecs M (k z) Φ :=
  wpWith_evalIntBinOpITree_ok_bind_eq h k Φ

theorem wpWith_evalIntBinOpITree_undef {op : MiniRust.LLBC.BinOp}
    {lhs rhs : ScalarVal ptrBits} (h : evalIntBinOp op lhs rhs = .error .undef)
    (Φ : ScalarVal ptrBits → IProp GF) :
    TermPost (.Ub "Aeneas undef") ⊢
      wpWith MSpecs M TermPost (evalIntBinOpITree (E := termE ⊕ₑ Eff) op lhs rhs) Φ :=
  wpWith_liftScalarResult_undef h Φ

theorem wpWith_evalIntBinOpITree_panic {op : MiniRust.LLBC.BinOp}
    {lhs rhs : ScalarVal ptrBits} {e : ScalarError}
    (h : evalIntBinOp op lhs rhs = .error e) (he : e ≠ .undef)
    (Φ : ScalarVal ptrBits → IProp GF) :
    TermPost .Abort ⊢
      wpWith MSpecs M TermPost (evalIntBinOpITree (E := termE ⊕ₑ Eff) op lhs rhs) Φ :=
  wpWith_liftScalarResult_panic h he Φ

theorem wpWith_evalIntBinOpITree_allowAbort_of_ne_undef
    (hpanic : ⊢ TermPost .Abort) {op : MiniRust.LLBC.BinOp}
    {lhs rhs : ScalarVal ptrBits} (hne : evalIntBinOp op lhs rhs ≠ .error .undef)
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z, ⌜evalIntBinOp op lhs rhs = .ok z⌝ -∗ Φ z) ⊢
      wpWith MSpecs M TermPost (evalIntBinOpITree (E := termE ⊕ₑ Eff) op lhs rhs) Φ :=
  wpWith_liftScalarResult_allowAbort_of_ne_undef_ret hpanic hne Φ

theorem wpWith_evalIntUnOpITree_ok_eq {op : MiniRust.LLBC.UnOp}
    {x z : ScalarVal ptrBits} (h : evalIntUnOp op x = .ok z)
    (Φ : ScalarVal ptrBits → IProp GF) :
    wpWith MSpecs M TermPost
        (evalIntUnOpITree (E := termE ⊕ₑ Eff) op x) Φ = iprop(|={M}=> Φ z) :=
  wpWith_liftScalarResult_ok_eq h Φ

theorem wp_evalIntUnOpITree_ok_eq {op : MiniRust.LLBC.UnOp}
    {x z : ScalarVal ptrBits} (h : evalIntUnOp op x = .ok z)
    (Φ : ScalarVal ptrBits → IProp GF) :
    wp MSpecs M (evalIntUnOpITree (E := termE ⊕ₑ Eff) op x) Φ = iprop(|={M}=> Φ z) :=
  wpWith_evalIntUnOpITree_ok_eq h Φ

theorem wpWith_evalIntUnOpITree_ok {op : MiniRust.LLBC.UnOp}
    {x z : ScalarVal ptrBits} (h : evalIntUnOp op x = .ok z)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ z ⊢ wpWith MSpecs M TermPost
      (evalIntUnOpITree (E := termE ⊕ₑ Eff) op x) Φ :=
  wpWith_liftScalarResult_ok h Φ

theorem wp_evalIntUnOpITree_ok {op : MiniRust.LLBC.UnOp}
    {x z : ScalarVal ptrBits} (h : evalIntUnOp op x = .ok z)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ z ⊢ wp MSpecs M (evalIntUnOpITree (E := termE ⊕ₑ Eff) op x) Φ :=
  wpWith_evalIntUnOpITree_ok h Φ

theorem wpWith_evalIntUnOpITree_ok_bind_eq {β : Type} {op : MiniRust.LLBC.UnOp}
    {x z : ScalarVal ptrBits} (h : evalIntUnOp op x = .ok z)
    (k : ScalarVal ptrBits → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (evalIntUnOpITree op x >>= k) Φ =
      wpWith MSpecs M TermPost (k z) Φ :=
  wpWith_liftScalarResult_ok_bind_eq h k Φ

theorem wpWith_evalIntUnOpITree_undef {op : MiniRust.LLBC.UnOp}
    {x : ScalarVal ptrBits} (h : evalIntUnOp op x = .error .undef)
    (Φ : ScalarVal ptrBits → IProp GF) :
    TermPost (.Ub "Aeneas undef") ⊢
      wpWith MSpecs M TermPost (evalIntUnOpITree (E := termE ⊕ₑ Eff) op x) Φ :=
  wpWith_liftScalarResult_undef h Φ

theorem wpWith_evalIntUnOpITree_panic {op : MiniRust.LLBC.UnOp}
    {x : ScalarVal ptrBits} {e : ScalarError}
    (h : evalIntUnOp op x = .error e) (he : e ≠ .undef)
    (Φ : ScalarVal ptrBits → IProp GF) :
    TermPost .Abort ⊢
      wpWith MSpecs M TermPost (evalIntUnOpITree (E := termE ⊕ₑ Eff) op x) Φ :=
  wpWith_liftScalarResult_panic h he Φ

/-! ### Operation-Specific `wpWith` & `wp` Specs (`Add`/`Sub`/`Mul`/`Div`/`Rem`/`Bit`/`Rel`/`UnOp`) -/

theorem wpWith_evalIntBinOpITree_add_inBounds_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (h : UScalar.canRepresent ptrBits ty (l.val + r.val) = true)
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : UScalar ptrBits ty, ⌜z.val = l.val + r.val⌝ -∗ Φ (.unsigned ty z)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Add mode) (.unsigned ty l) (.unsigned ty r)) Φ := by
  obtain ⟨z, hok, hz⟩ := evalIntBinOp_add_inBounds_u mode ty h
  refine .trans ?_ (wpWith_evalIntBinOpITree_ok hok Φ)
  iintro H; iapply H $$ %z; ipureintro; exact hz

theorem wp_evalIntBinOpITree_add_inBounds_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (h : UScalar.canRepresent ptrBits ty (l.val + r.val) = true)
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : UScalar ptrBits ty, ⌜z.val = l.val + r.val⌝ -∗ Φ (.unsigned ty z)) ⊢
      wp MSpecs M
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Add mode) (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_add_inBounds_u mode ty h Φ

theorem wpWith_evalIntBinOpITree_add_inBounds_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (h : IScalar.canRepresent ptrBits ty (l.val + r.val) = true)
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : IScalar ptrBits ty, ⌜z.val = l.val + r.val⌝ -∗ Φ (.signed ty z)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Add mode) (.signed ty l) (.signed ty r)) Φ := by
  obtain ⟨z, hok, hz⟩ := evalIntBinOp_add_inBounds_i mode ty hw h
  refine .trans ?_ (wpWith_evalIntBinOpITree_ok hok Φ)
  iintro H; iapply H $$ %z; ipureintro; exact hz

theorem wp_evalIntBinOpITree_add_inBounds_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (h : IScalar.canRepresent ptrBits ty (l.val + r.val) = true)
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : IScalar ptrBits ty, ⌜z.val = l.val + r.val⌝ -∗ Φ (.signed ty z)) ⊢
      wp MSpecs M
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Add mode) (.signed ty l) (.signed ty r)) Φ :=
  wpWith_evalIntBinOpITree_add_inBounds_i mode ty hw h Φ

theorem wpWith_evalIntBinOpITree_sub_inBounds_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (h : UScalar.canRepresent ptrBits ty (l.val - r.val) = true)
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : UScalar ptrBits ty, ⌜z.val = l.val - r.val⌝ -∗ Φ (.unsigned ty z)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Sub mode) (.unsigned ty l) (.unsigned ty r)) Φ := by
  obtain ⟨z, hok, hz⟩ := evalIntBinOp_sub_inBounds_u mode ty h
  refine .trans ?_ (wpWith_evalIntBinOpITree_ok hok Φ)
  iintro H; iapply H $$ %z; ipureintro; exact hz

theorem wp_evalIntBinOpITree_sub_inBounds_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (h : UScalar.canRepresent ptrBits ty (l.val - r.val) = true)
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : UScalar ptrBits ty, ⌜z.val = l.val - r.val⌝ -∗ Φ (.unsigned ty z)) ⊢
      wp MSpecs M
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Sub mode) (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_sub_inBounds_u mode ty h Φ

theorem wpWith_evalIntBinOpITree_sub_inBounds_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (h : IScalar.canRepresent ptrBits ty (l.val - r.val) = true)
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : IScalar ptrBits ty, ⌜z.val = l.val - r.val⌝ -∗ Φ (.signed ty z)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Sub mode) (.signed ty l) (.signed ty r)) Φ := by
  obtain ⟨z, hok, hz⟩ := evalIntBinOp_sub_inBounds_i mode ty hw h
  refine .trans ?_ (wpWith_evalIntBinOpITree_ok hok Φ)
  iintro H; iapply H $$ %z; ipureintro; exact hz

theorem wp_evalIntBinOpITree_sub_inBounds_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (h : IScalar.canRepresent ptrBits ty (l.val - r.val) = true)
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : IScalar ptrBits ty, ⌜z.val = l.val - r.val⌝ -∗ Φ (.signed ty z)) ⊢
      wp MSpecs M
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Sub mode) (.signed ty l) (.signed ty r)) Φ :=
  wpWith_evalIntBinOpITree_sub_inBounds_i mode ty hw h Φ

theorem wpWith_evalIntBinOpITree_mul_inBounds_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (h : UScalar.canRepresent ptrBits ty (l.val * r.val) = true)
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : UScalar ptrBits ty, ⌜z.val = l.val * r.val⌝ -∗ Φ (.unsigned ty z)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Mul mode) (.unsigned ty l) (.unsigned ty r)) Φ := by
  obtain ⟨z, hok, hz⟩ := evalIntBinOp_mul_inBounds_u mode ty h
  refine .trans ?_ (wpWith_evalIntBinOpITree_ok hok Φ)
  iintro H; iapply H $$ %z; ipureintro; exact hz

theorem wp_evalIntBinOpITree_mul_inBounds_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (h : UScalar.canRepresent ptrBits ty (l.val * r.val) = true)
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : UScalar ptrBits ty, ⌜z.val = l.val * r.val⌝ -∗ Φ (.unsigned ty z)) ⊢
      wp MSpecs M
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Mul mode) (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_mul_inBounds_u mode ty h Φ

theorem wpWith_evalIntBinOpITree_mul_inBounds_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (h : IScalar.canRepresent ptrBits ty (l.val * r.val) = true)
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : IScalar ptrBits ty, ⌜z.val = l.val * r.val⌝ -∗ Φ (.signed ty z)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Mul mode) (.signed ty l) (.signed ty r)) Φ := by
  obtain ⟨z, hok, hz⟩ := evalIntBinOp_mul_inBounds_i mode ty hw h
  refine .trans ?_ (wpWith_evalIntBinOpITree_ok hok Φ)
  iintro H; iapply H $$ %z; ipureintro; exact hz

theorem wp_evalIntBinOpITree_mul_inBounds_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (h : IScalar.canRepresent ptrBits ty (l.val * r.val) = true)
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : IScalar ptrBits ty, ⌜z.val = l.val * r.val⌝ -∗ Φ (.signed ty z)) ⊢
      wp MSpecs M
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Mul mode) (.signed ty l) (.signed ty r)) Φ :=
  wpWith_evalIntBinOpITree_mul_inBounds_i mode ty hw h Φ

theorem wpWith_evalIntBinOpITree_div_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (hr : r.val ≠ 0) (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : UScalar ptrBits ty, ⌜z.val = Int.tdiv l.val r.val⌝ -∗ Φ (.unsigned ty z)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Div mode) (.unsigned ty l) (.unsigned ty r)) Φ := by
  obtain ⟨z, hok, hz⟩ := evalIntBinOp_div_ok_u mode ty hr
  refine .trans ?_ (wpWith_evalIntBinOpITree_ok hok Φ)
  iintro H; iapply H $$ %z; ipureintro; exact hz

theorem wp_evalIntBinOpITree_div_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (hr : r.val ≠ 0) (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : UScalar ptrBits ty, ⌜z.val = Int.tdiv l.val r.val⌝ -∗ Φ (.unsigned ty z)) ⊢
      wp MSpecs M
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Div mode) (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_div_u mode ty hr Φ

theorem wpWith_evalIntBinOpITree_rem_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (hr : r.val ≠ 0) (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : UScalar ptrBits ty, ⌜z.val = Int.tmod l.val r.val⌝ -∗ Φ (.unsigned ty z)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Rem mode) (.unsigned ty l) (.unsigned ty r)) Φ := by
  obtain ⟨z, hok, hz⟩ := evalIntBinOp_rem_ok_u mode ty hr
  refine .trans ?_ (wpWith_evalIntBinOpITree_ok hok Φ)
  iintro H; iapply H $$ %z; ipureintro; exact hz

theorem wp_evalIntBinOpITree_rem_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (hr : r.val ≠ 0) (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : UScalar ptrBits ty, ⌜z.val = Int.tmod l.val r.val⌝ -∗ Φ (.unsigned ty z)) ⊢
      wp MSpecs M
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Rem mode) (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_rem_u mode ty hr Φ

theorem wpWith_evalIntBinOpITree_div_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (hr : r.val ≠ 0) (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1))
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : IScalar ptrBits ty, ⌜z.val = Int.tdiv l.val r.val⌝ -∗ Φ (.signed ty z)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Div mode) (.signed ty l) (.signed ty r)) Φ := by
  obtain ⟨z, hok, hz⟩ := evalIntBinOp_div_ok_i mode ty hw hr hov
  refine .trans ?_ (wpWith_evalIntBinOpITree_ok hok Φ)
  iintro H; iapply H $$ %z; ipureintro; exact hz

theorem wp_evalIntBinOpITree_div_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (hr : r.val ≠ 0) (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1))
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : IScalar ptrBits ty, ⌜z.val = Int.tdiv l.val r.val⌝ -∗ Φ (.signed ty z)) ⊢
      wp MSpecs M
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Div mode) (.signed ty l) (.signed ty r)) Φ :=
  wpWith_evalIntBinOpITree_div_i mode ty hw hr hov Φ

theorem wpWith_evalIntBinOpITree_rem_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (hr : r.val ≠ 0) (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1))
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : IScalar ptrBits ty, ⌜z.val = Int.tmod l.val r.val⌝ -∗ Φ (.signed ty z)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Rem mode) (.signed ty l) (.signed ty r)) Φ := by
  obtain ⟨z, hok, hz⟩ := evalIntBinOp_rem_ok_i mode ty hw hr hov
  refine .trans ?_ (wpWith_evalIntBinOpITree_ok hok Φ)
  iintro H; iapply H $$ %z; ipureintro; exact hz

theorem wp_evalIntBinOpITree_rem_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (hr : r.val ≠ 0) (hov : ¬(l.val = IScalar.min ptrBits ty ∧ r.val = -1))
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : IScalar ptrBits ty, ⌜z.val = Int.tmod l.val r.val⌝ -∗ Φ (.signed ty z)) ⊢
      wp MSpecs M
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Rem mode) (.signed ty l) (.signed ty r)) Φ :=
  wpWith_evalIntBinOpITree_rem_i mode ty hw hr hov Φ

theorem wpWith_evalIntBinOpITree_divWrap_zero_u (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (hr : r.val = 0) (Φ : ScalarVal ptrBits → IProp GF) :
    TermPost (.Ub "Aeneas undef") ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Div .Wrap) (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_undef ((evalIntBinOp_divWrap_undef_iff_u ty l r).mpr hr) Φ

theorem wpWith_evalIntBinOpITree_remWrap_zero_u (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (hr : r.val = 0) (Φ : ScalarVal ptrBits → IProp GF) :
    TermPost (.Ub "Aeneas undef") ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Rem .Wrap) (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_undef ((evalIntBinOp_remWrap_undef_iff_u ty l r).mpr hr) Φ

theorem wpWith_evalIntBinOpITree_divWrap_ub_i (ty : MiniRust.LLBC.IntTy)
    {l r : IScalar ptrBits ty} (h : r.val = 0 ∨ (l.val = IScalar.min ptrBits ty ∧ r.val = -1))
    (Φ : ScalarVal ptrBits → IProp GF) :
    TermPost (.Ub "Aeneas undef") ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Div .Wrap) (.signed ty l) (.signed ty r)) Φ :=
  wpWith_evalIntBinOpITree_undef ((evalIntBinOp_divWrap_undef_iff_i ty l r).mpr h) Φ

theorem wpWith_evalIntBinOpITree_remWrap_ub_i (ty : MiniRust.LLBC.IntTy)
    {l r : IScalar ptrBits ty} (h : r.val = 0 ∨ (l.val = IScalar.min ptrBits ty ∧ r.val = -1))
    (Φ : ScalarVal ptrBits → IProp GF) :
    TermPost (.Ub "Aeneas undef") ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Rem .Wrap) (.signed ty l) (.signed ty r)) Φ :=
  wpWith_evalIntBinOpITree_undef ((evalIntBinOp_remWrap_undef_iff_i ty l r).mpr h) Φ

theorem wpWith_evalIntBinOpITree_div_panic_zero_u (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (hr : r.val = 0) (Φ : ScalarVal ptrBits → IProp GF) :
    TermPost .Abort ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Div .Panic) (.unsigned ty l) (.unsigned ty r)) Φ := by
  have herr : evalIntBinOp (.Div .Panic) (.unsigned ty l) (.unsigned ty r) = .error .divisionByZero := by
    simp [UScalar.divMode, UScalar.div_zero l r hr, Except.map]
  exact wpWith_evalIntBinOpITree_panic herr (by decide) Φ

theorem wpWith_evalIntBinOpITree_rem_panic_zero_u (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (hr : r.val = 0) (Φ : ScalarVal ptrBits → IProp GF) :
    TermPost .Abort ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) (.Rem .Panic) (.unsigned ty l) (.unsigned ty r)) Φ := by
  have herr : evalIntBinOp (.Rem .Panic) (.unsigned ty l) (.unsigned ty r) = .error .divisionByZero := by
    simp [UScalar.remMode, UScalar.rem_zero l r hr, Except.map]
  exact wpWith_evalIntBinOpITree_panic herr (by decide) Φ

theorem wpWith_evalIntBinOpITree_addChecked_u (ty : MiniRust.LLBC.UIntTy)
    (l r : UScalar ptrBits ty) (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.intWithOverflow (.Unsigned ty) (UScalar.addWrap l r)
        (!UScalar.canRepresent ptrBits ty (l.val + r.val))) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .AddChecked (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (evalIntBinOp_addChecked_u ty l r) Φ

theorem wpWith_evalIntBinOpITree_subChecked_u (ty : MiniRust.LLBC.UIntTy)
    (l r : UScalar ptrBits ty) (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.intWithOverflow (.Unsigned ty) (UScalar.subWrap l r)
        (!UScalar.canRepresent ptrBits ty (l.val - r.val))) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .SubChecked (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (evalIntBinOp_subChecked_u ty l r) Φ

theorem wpWith_evalIntBinOpITree_mulChecked_u (ty : MiniRust.LLBC.UIntTy)
    (l r : UScalar ptrBits ty) (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.intWithOverflow (.Unsigned ty) (UScalar.mulWrap l r)
        (!UScalar.canRepresent ptrBits ty (l.val * r.val))) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .MulChecked (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (evalIntBinOp_mulChecked_u ty l r) Φ

theorem wpWith_evalIntBinOpITree_addChecked_i (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) (l r : IScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.intWithOverflow (.Signed ty) (IScalar.addWrap l r)
        (!IScalar.canRepresent ptrBits ty (l.val + r.val))) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .AddChecked (.signed ty l) (.signed ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (evalIntBinOp_addChecked_i ty hw l r) Φ

theorem wpWith_evalIntBinOpITree_subChecked_i (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) (l r : IScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.intWithOverflow (.Signed ty) (IScalar.subWrap l r)
        (!IScalar.canRepresent ptrBits ty (l.val - r.val))) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .SubChecked (.signed ty l) (.signed ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (evalIntBinOp_subChecked_i ty hw l r) Φ

theorem wpWith_evalIntBinOpITree_mulChecked_i (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) (l r : IScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.intWithOverflow (.Signed ty) (IScalar.mulWrap l r)
        (!IScalar.canRepresent ptrBits ty (l.val * r.val))) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .MulChecked (.signed ty l) (.signed ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (evalIntBinOp_mulChecked_i ty hw l r) Φ

theorem wpWith_evalIntBinOpITree_bitAnd_u (ty : MiniRust.LLBC.UIntTy) (l r : UScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.unsigned ty (l &&& r)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .BitAnd (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (by simp [evalIntBinOp]) Φ

theorem wpWith_evalIntBinOpITree_bitOr_u (ty : MiniRust.LLBC.UIntTy) (l r : UScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.unsigned ty (l ||| r)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .BitOr (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (by simp [evalIntBinOp]) Φ

theorem wpWith_evalIntBinOpITree_bitXor_u (ty : MiniRust.LLBC.UIntTy) (l r : UScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.unsigned ty (l ^^^ r)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .BitXor (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (by simp [evalIntBinOp]) Φ

theorem wpWith_evalIntBinOpITree_bitAnd_i (ty : MiniRust.LLBC.IntTy) (l r : IScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.signed ty (l &&& r)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .BitAnd (.signed ty l) (.signed ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (by simp [evalIntBinOp]) Φ

theorem wpWith_evalIntBinOpITree_bitOr_i (ty : MiniRust.LLBC.IntTy) (l r : IScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.signed ty (l ||| r)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .BitOr (.signed ty l) (.signed ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (by simp [evalIntBinOp]) Φ

theorem wpWith_evalIntBinOpITree_bitXor_i (ty : MiniRust.LLBC.IntTy) (l r : IScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.signed ty (l ^^^ r)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .BitXor (.signed ty l) (.signed ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (by simp [evalIntBinOp]) Φ

theorem wpWith_evalIntBinOpITree_eq_u (ty : MiniRust.LLBC.UIntTy) (l r : UScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.bool (l == r)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .Eq (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (evalIntBinOp_eq_u ty l r) Φ

theorem wpWith_evalIntBinOpITree_lt_u (ty : MiniRust.LLBC.UIntTy) (l r : UScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.bool (UScalar.lt l r)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .Lt (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (evalIntBinOp_lt_u ty l r) Φ

theorem wpWith_evalIntBinOpITree_le_u (ty : MiniRust.LLBC.UIntTy) (l r : UScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.bool (UScalar.le l r)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .Le (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (evalIntBinOp_le_u ty l r) Φ

theorem wpWith_evalIntBinOpITree_gt_u (ty : MiniRust.LLBC.UIntTy) (l r : UScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.bool (UScalar.gt l r)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .Gt (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (evalIntBinOp_gt_u ty l r) Φ

theorem wpWith_evalIntBinOpITree_ge_u (ty : MiniRust.LLBC.UIntTy) (l r : UScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.bool (UScalar.ge l r)) ⊢
      wpWith MSpecs M TermPost
        (evalIntBinOpITree (E := termE ⊕ₑ Eff) .Ge (.unsigned ty l) (.unsigned ty r)) Φ :=
  wpWith_evalIntBinOpITree_ok (evalIntBinOp_ge_u ty l r) Φ

theorem wpWith_evalIntUnOpITree_not_u (ty : MiniRust.LLBC.UIntTy) (x : UScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.unsigned ty (~~~x)) ⊢
      wpWith MSpecs M TermPost (evalIntUnOpITree (E := termE ⊕ₑ Eff) .Not (.unsigned ty x)) Φ :=
  wpWith_evalIntUnOpITree_ok (by simp [evalIntUnOp]) Φ

theorem wpWith_evalIntUnOpITree_not_i (ty : MiniRust.LLBC.IntTy) (x : IScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.signed ty (~~~x)) ⊢
      wpWith MSpecs M TermPost (evalIntUnOpITree (E := termE ⊕ₑ Eff) .Not (.signed ty x)) Φ :=
  wpWith_evalIntUnOpITree_ok (by simp [evalIntUnOp]) Φ

theorem wpWith_evalIntUnOpITree_not_bool (b : Bool) (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.bool (!b)) ⊢
      wpWith MSpecs M TermPost (evalIntUnOpITree (E := termE ⊕ₑ Eff) .Not (.bool b)) Φ :=
  wpWith_evalIntUnOpITree_ok (by simp [evalIntUnOp]) Φ

theorem wpWith_evalIntUnOpITree_neg_wrap_i (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) (x : IScalar ptrBits ty)
    (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : IScalar ptrBits ty,
        ⌜z.val = if x.val = IScalar.min ptrBits ty then IScalar.min ptrBits ty else -x.val⌝ -∗
          Φ (.signed ty z)) ⊢
      wpWith MSpecs M TermPost
        (evalIntUnOpITree (E := termE ⊕ₑ Eff) (.Neg .Wrap) (.signed ty x)) Φ := by
  have hok : evalIntUnOp (.Neg .Wrap) (.signed ty x) = .ok (.signed ty (IScalar.negWrap x)) := by
    simp [evalIntUnOp, IScalar.negMode, Except.map]
  refine .trans ?_ (wpWith_evalIntUnOpITree_ok hok Φ)
  iintro H; iapply H $$ %(IScalar.negWrap x)
  ipureintro; exact IScalar.negWrap_val hw x

theorem wpWith_evalIntUnOpITree_neg_inBounds_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) {x : IScalar ptrBits ty}
    (hne : x.val ≠ IScalar.min ptrBits ty) (Φ : ScalarVal ptrBits → IProp GF) :
    (∀ z : IScalar ptrBits ty, ⌜z.val = -x.val⌝ -∗ Φ (.signed ty z)) ⊢
      wpWith MSpecs M TermPost
        (evalIntUnOpITree (E := termE ⊕ₑ Eff) (.Neg mode) (.signed ty x)) Φ := by
  have hok : evalIntUnOp (.Neg mode) (.signed ty x) = .ok (.signed ty (IScalar.negWrap x)) := by
    cases mode with
    | Wrap => simp [evalIntUnOp, IScalar.negMode, Except.map]
    | Panic =>
      have hneg := (IScalar.neg_ok_iff hw x (IScalar.negWrap x)).mpr
        ⟨hne, by rw [IScalar.negWrap_val hw]; simp [hne]⟩
      simp [evalIntUnOp, IScalar.negMode, hneg, Except.map]
    | UB =>
      have hneg := (IScalar.negUnchecked_ok_iff hw x (IScalar.negWrap x)).mpr
        ⟨hne, by rw [IScalar.negWrap_val hw]; simp [hne]⟩
      simp [evalIntUnOp, IScalar.negMode, hneg, Except.map]
  refine .trans ?_ (wpWith_evalIntUnOpITree_ok hok Φ)
  iintro H; iapply H $$ %(IScalar.negWrap x)
  ipureintro; rw [IScalar.negWrap_val hw]; simp [hne]

theorem wpWith_evalIntUnOpITree_cast_uu (src dst : MiniRust.LLBC.UIntTy)
    (x : UScalar ptrBits src) (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.unsigned dst (x.castU dst)) ⊢
      wpWith MSpecs M TermPost
        (evalIntUnOpITree (E := termE ⊕ₑ Eff) (.Cast (.Scalar (.Integer (.Unsigned dst))))
          (.unsigned src x)) Φ :=
  wpWith_evalIntUnOpITree_ok (by simp [evalIntUnOp, castScalarVal]) Φ

theorem wpWith_evalIntUnOpITree_cast_ui (src : MiniRust.LLBC.UIntTy) (dst : MiniRust.LLBC.IntTy)
    (x : UScalar ptrBits src) (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.signed dst (x.castI dst)) ⊢
      wpWith MSpecs M TermPost
        (evalIntUnOpITree (E := termE ⊕ₑ Eff) (.Cast (.Scalar (.Integer (.Signed dst))))
          (.unsigned src x)) Φ :=
  wpWith_evalIntUnOpITree_ok (by simp [evalIntUnOp, castScalarVal]) Φ

theorem wpWith_evalIntUnOpITree_cast_iu (src : MiniRust.LLBC.IntTy) (dst : MiniRust.LLBC.UIntTy)
    (x : IScalar ptrBits src) (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.unsigned dst (x.castU dst)) ⊢
      wpWith MSpecs M TermPost
        (evalIntUnOpITree (E := termE ⊕ₑ Eff) (.Cast (.Scalar (.Integer (.Unsigned dst))))
          (.signed src x)) Φ :=
  wpWith_evalIntUnOpITree_ok (by simp [evalIntUnOp, castScalarVal]) Φ

theorem wpWith_evalIntUnOpITree_cast_ii (src dst : MiniRust.LLBC.IntTy)
    (x : IScalar ptrBits src) (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.signed dst (x.castI dst)) ⊢
      wpWith MSpecs M TermPost
        (evalIntUnOpITree (E := termE ⊕ₑ Eff) (.Cast (.Scalar (.Integer (.Signed dst))))
          (.signed src x)) Φ :=
  wpWith_evalIntUnOpITree_ok (by simp [evalIntUnOp, castScalarVal]) Φ

theorem wpWith_evalIntUnOpITree_cast_bu (dst : MiniRust.LLBC.UIntTy)
    (b : Bool) (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.unsigned dst (Bool.toUScalar ptrBits dst b)) ⊢
      wpWith MSpecs M TermPost
        (evalIntUnOpITree (E := termE ⊕ₑ Eff) (.Cast (.Scalar (.Integer (.Unsigned dst))))
          (.bool b)) Φ :=
  wpWith_evalIntUnOpITree_ok (by simp [evalIntUnOp, castScalarVal]) Φ

theorem wpWith_evalIntUnOpITree_cast_bi (dst : MiniRust.LLBC.IntTy)
    (b : Bool) (Φ : ScalarVal ptrBits → IProp GF) :
    Φ (.signed dst (Bool.toIScalar ptrBits dst b)) ⊢
      wpWith MSpecs M TermPost
        (evalIntUnOpITree (E := termE ⊕ₑ Eff) (.Cast (.Scalar (.Integer (.Signed dst))))
          (.bool b)) Φ :=
  wpWith_evalIntUnOpITree_ok (by simp [evalIntUnOp, castScalarVal]) Φ

end EvalIntOpITreeWp

end Aeneas.Std
