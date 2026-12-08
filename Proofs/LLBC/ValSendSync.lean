/-
  Conditional Semantic `Send` / `Sync` & Cross-Thread Loan Transport (`LLBC/ValSendSync.lean`).

  Implements:
  - Section 1: Step-Indexed & Predicate-Level `Send` / `Sync` (`EntailsAt`, `IsPredsSend`,
      `IsPredsSync`, `IsPredsSendAt`, `IsPredsSyncAt`) and Open Custom ADT Conditions
      (`AdtSendSyncSpec`, `SemCtxSendSyncSpec`, `SemAdtEntrySendSyncWf`, `SemCtxSendSyncWf`)
  - Section 2: General `TyApp` `Send` / `Sync` Theorems (`TyAppSend`, `TyAppSync`,
      `evalTyAppPreds_send`, `evalTyAppPreds_sync`, and direct single-constructor lemmas
      including `.bot`, `.loanMut`, `.loanShr`, `.Ref`, `.Box`, and `PolyTyId` wrappers)
  - Section 3: Cross-Thread Transport for Detached Loan Tokens (`loanMutAppTok_send`,
      `loanMutTok_send`, `loanShrAppTok_send`, `loanShrTok_send`)
-/
import Proofs.LLBC.ValOwnFix
import Proofs.LLBC.Frame

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly

/-! ## Section 1: Predicate-Level `IsPredsSend` / `IsPredsSync` & Custom ADT Condition -/

section StepIndexedEntails

/-- Step-indexed BI entailment up to step `n` on `IProp GF` (= `UPred (IResUR GF)`). -/
def EntailsAt {GF : BundledGFunctors} (n : Nat) (P Q : IProp GF) : Prop :=
  ∀ (m : Nat) (x : ValidAt (IResUR GF) m), m ≤ n → P m x → Q m x

theorem entailsAt_iff_entails {GF : BundledGFunctors} {P Q : IProp GF} :
    (∀ n, EntailsAt n P Q) ↔ (P ⊢@{IProp GF} Q) := by
  constructor
  · intro h n x hp
    exact h n n x (Nat.le_refl n) hp
  · intro h n m x _ hp
    exact h m x hp

namespace EntailsAt

variable {GF : BundledGFunctors}

theorem rfl {n : Nat} {P : IProp GF} : EntailsAt n P P :=
  fun _ _ _ h => h

theorem trans {n : Nat} {P Q R : IProp GF}
    (h₁ : EntailsAt n P Q) (h₂ : EntailsAt n Q R) : EntailsAt n P R :=
  fun m x hm hp => h₂ m x hm (h₁ m x hm hp)

theorem le {m n : Nat} {P Q : IProp GF} (hmn : m ≤ n) (h : EntailsAt n P Q) :
    EntailsAt m P Q :=
  fun k x hk hp => h k x (Nat.le_trans hk hmn) hp

theorem of_entails {n : Nat} {P Q : IProp GF} (h : P ⊢@{IProp GF} Q) :
    EntailsAt n P Q :=
  fun m x _ hp => h m x hp

theorem of_dist {n : Nat} {P Q : IProp GF} (h : P ≡{n}≡ Q) :
    EntailsAt n P Q :=
  fun m x hm hp => (h m x.val hm x.property).mp hp

theorem of_dist_symm {n : Nat} {P Q : IProp GF} (h : P ≡{n}≡ Q) :
    EntailsAt n Q P :=
  fun m x hm hq => (h m x.val hm x.property).mpr hq

theorem dist_iff {n : Nat} {P Q : IProp GF} :
    (P ≡{n}≡ Q) ↔ (EntailsAt n P Q ∧ EntailsAt n Q P) := by
  constructor
  · intro h; exact ⟨of_dist h, of_dist_symm h⟩
  · rintro ⟨h₁, h₂⟩ m x hm hx
    exact ⟨fun hp => h₁ m ⟨x, hx⟩ hm hp, fun hq => h₂ m ⟨x, hx⟩ hm hq⟩

theorem congr {n : Nat} {P₁ P₂ Q₁ Q₂ : IProp GF}
    (hp : P₁ ≡{n}≡ P₂) (hq : Q₁ ≡{n}≡ Q₂) (h : EntailsAt n P₁ Q₁) :
    EntailsAt n P₂ Q₂ :=
  (of_dist_symm hp).trans (h.trans (of_dist hq))

theorem sep_mono {n : Nat} {P₁ P₂ Q₁ Q₂ : IProp GF}
    (hp : EntailsAt n P₁ P₂) (hq : EntailsAt n Q₁ Q₂) :
    EntailsAt n iprop(P₁ ∗ Q₁) iprop(P₂ ∗ Q₂) := by
  intro m x hm ⟨x₁, x₂, hx, hp₁, hq₁⟩
  exact ⟨x₁, x₂, hx, hp m _ hm hp₁, hq m _ hm hq₁⟩

theorem exist_mono {n : Nat} {α : Sort _} {P Q : α → IProp GF}
    (h : ∀ a, EntailsAt n (P a) (Q a)) :
    EntailsAt n iprop(∃ a, P a) iprop(∃ a, Q a) := by
  intro m x hm ⟨p, ⟨a, ha⟩, hpa⟩
  subst ha
  exact ⟨Q a, ⟨a, _root_.rfl⟩, h a m x hm hpa⟩

theorem sep_mono_right {n : Nat} {P Q₁ Q₂ : IProp GF}
    (hq : EntailsAt n Q₁ Q₂) :
    EntailsAt n iprop(P ∗ Q₁) iprop(P ∗ Q₂) :=
  sep_mono rfl hq

theorem sep_mono_left {n : Nat} {P₁ P₂ Q : IProp GF}
    (hp : EntailsAt n P₁ P₂) :
    EntailsAt n iprop(P₁ ∗ Q) iprop(P₂ ∗ Q) :=
  sep_mono hp rfl

theorem later_of_lt {n : Nat} {P Q : IProp GF}
    (h : ∀ m, m < n → EntailsAt m P Q) :
    EntailsAt n iprop(▷ P) iprop(▷ Q) := by
  intro m x hm hp
  cases m with
  | zero => exact True.intro
  | succ m' =>
    have hlt : m' < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self m') hm
    exact h m' hlt m' (x.le (Nat.le_succ m')) (Nat.le_refl m') hp

theorem later_succ {n : Nat} {P Q : IProp GF} (h : EntailsAt n P Q) :
    EntailsAt (n + 1) iprop(▷ P) iprop(▷ Q) :=
  later_of_lt (fun _ hm => h.le (Nat.le_of_lt_succ hm))

theorem later_zero {P Q : IProp GF} : EntailsAt 0 iprop(▷ P) iprop(▷ Q) :=
  later_of_lt (fun _ hm => absurd hm (Nat.not_lt_zero _))

end EntailsAt

end StepIndexedEntails

section PredsSendSync

/-- Predicate-level `Send`: `ownPlace` and `ownNoAddr` are invariant across threads `γt₁`, `γt₂`. -/
def IsPredsSend {GF : BundledGFunctors} (P : SemTyPreds GF) : Prop :=
  (∀ γt₁ γt₂ p v, P.ownPlace γt₁ p v ⊢@{IProp GF} P.ownPlace γt₂ p v) ∧
  (∀ γt₁ γt₂ v, P.ownNoAddr γt₁ v ⊢@{IProp GF} P.ownNoAddr γt₂ v)

/-- Predicate-level `Sync`: `shrPlace` is invariant across threads `γt₁`, `γt₂`. -/
def IsPredsSync {GF : BundledGFunctors} (P : SemTyPreds GF) : Prop :=
  ∀ γt₁ γt₂ q p v, P.shrPlace γt₁ q p v ⊢@{IProp GF} P.shrPlace γt₂ q p v

/-- Step-indexed predicate-level `Send` up to step `n`. -/
def IsPredsSendAt {GF : BundledGFunctors} (n : Nat) (P : SemTyPreds GF) : Prop :=
  (∀ γt₁ γt₂ p v, EntailsAt n (P.ownPlace γt₁ p v) (P.ownPlace γt₂ p v)) ∧
  (∀ γt₁ γt₂ v, EntailsAt n (P.ownNoAddr γt₁ v) (P.ownNoAddr γt₂ v))

/-- Step-indexed predicate-level `Sync` up to step `n`. -/
def IsPredsSyncAt {GF : BundledGFunctors} (n : Nat) (P : SemTyPreds GF) : Prop :=
  ∀ γt₁ γt₂ q p v, EntailsAt n (P.shrPlace γt₁ q p v) (P.shrPlace γt₂ q p v)

section PredsSendSyncCorollaries

variable {GF : BundledGFunctors}

theorem IsPredsSend.ownPlace_iff {P : SemTyPreds GF} (h : IsPredsSend P)
    (γt₁ γt₂ : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    P.ownPlace γt₁ p v ⊣⊢@{IProp GF} P.ownPlace γt₂ p v :=
  ⟨h.1 γt₁ γt₂ p v, h.1 γt₂ γt₁ p v⟩

theorem IsPredsSend.ownNoAddr_iff {P : SemTyPreds GF} (h : IsPredsSend P)
    (γt₁ γt₂ : LLBCThreadId) (v : LLBCVal) :
    P.ownNoAddr γt₁ v ⊣⊢@{IProp GF} P.ownNoAddr γt₂ v :=
  ⟨h.2 γt₁ γt₂ v, h.2 γt₂ γt₁ v⟩

theorem IsPredsSync.shrPlace_iff {P : SemTyPreds GF} (h : IsPredsSync P)
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    P.shrPlace γt₁ q p v ⊣⊢@{IProp GF} P.shrPlace γt₂ q p v :=
  ⟨h γt₁ γt₂ q p v, h γt₂ γt₁ q p v⟩

theorem isSemSend_iff_preds {T : Type} [Target T] {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (I : SemTyInterp T GF pc) :
    IsSemSend I ↔ IsPredsSend I.preds :=
  Iff.rfl

theorem isSemSync_iff_preds {T : Type} [Target T] {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (I : SemTyInterp T GF pc) :
    IsSemSync I ↔ IsPredsSync I.preds :=
  Iff.rfl

theorem IsPredsSend.later {P : SemTyPreds GF} (h : IsPredsSend P) :
    IsPredsSend P.later := by
  refine ⟨fun γt₁ γt₂ p v => later_mono (h.1 γt₁ γt₂ p v),
    fun γt₁ γt₂ v => later_mono (h.2 γt₁ γt₂ v)⟩

theorem IsPredsSync.later {P : SemTyPreds GF} (h : IsPredsSync P) :
    IsPredsSync P.later :=
  fun γt₁ γt₂ q p v => later_mono (h γt₁ γt₂ q p v)

theorem IsPredsSend.of_forall_dist {P Q : SemTyPreds GF}
    (hdist : ∀ n, P ≡{n}≡ Q) (h : IsPredsSend P) :
    IsPredsSend Q := by
  have heq : P = Q := OFE.eq_dist.mpr hdist
  subst heq
  exact h

theorem IsPredsSend.dist_iff {P Q : SemTyPreds GF} (hdist : ∀ n, P ≡{n}≡ Q) :
    IsPredsSend P ↔ IsPredsSend Q :=
  ⟨IsPredsSend.of_forall_dist hdist,
   IsPredsSend.of_forall_dist (fun n => (hdist n).symm)⟩

theorem IsPredsSync.of_forall_dist {P Q : SemTyPreds GF}
    (hdist : ∀ n, P ≡{n}≡ Q) (h : IsPredsSync P) :
    IsPredsSync Q := by
  have heq : P = Q := OFE.eq_dist.mpr hdist
  subst heq
  exact h

theorem IsPredsSync.dist_iff {P Q : SemTyPreds GF} (hdist : ∀ n, P ≡{n}≡ Q) :
    IsPredsSync P ↔ IsPredsSync Q :=
  ⟨IsPredsSync.of_forall_dist hdist,
   IsPredsSync.of_forall_dist (fun n => (hdist n).symm)⟩

theorem isPredsSend_iff_forall_at {P : SemTyPreds GF} :
    IsPredsSend P ↔ ∀ n, IsPredsSendAt n P := by
  constructor
  · intro ⟨hp, hn⟩ m
    exact ⟨fun γt₁ γt₂ p v => EntailsAt.of_entails (hp γt₁ γt₂ p v),
      fun γt₁ γt₂ v => EntailsAt.of_entails (hn γt₁ γt₂ v)⟩
  · intro h
    refine ⟨fun γt₁ γt₂ p v => entailsAt_iff_entails.mp (fun n => (h n).1 γt₁ γt₂ p v),
      fun γt₁ γt₂ v => entailsAt_iff_entails.mp (fun n => (h n).2 γt₁ γt₂ v)⟩

theorem isPredsSync_iff_forall_at {P : SemTyPreds GF} :
    IsPredsSync P ↔ ∀ n, IsPredsSyncAt n P := by
  constructor
  · intro hs m γt₁ γt₂ q p v
    exact EntailsAt.of_entails (hs γt₁ γt₂ q p v)
  · intro h γt₁ γt₂ q p v
    exact entailsAt_iff_entails.mp (fun n => h n γt₁ γt₂ q p v)

theorem IsPredsSendAt.le {m n : Nat} {P : SemTyPreds GF} (hmn : m ≤ n)
    (h : IsPredsSendAt n P) : IsPredsSendAt m P :=
  ⟨fun γt₁ γt₂ p v => (h.1 γt₁ γt₂ p v).le hmn,
   fun γt₁ γt₂ v => (h.2 γt₁ γt₂ v).le hmn⟩

theorem IsPredsSyncAt.le {m n : Nat} {P : SemTyPreds GF} (hmn : m ≤ n)
    (h : IsPredsSyncAt n P) : IsPredsSyncAt m P :=
  fun γt₁ γt₂ q p v => (h γt₁ γt₂ q p v).le hmn

theorem IsPredsSendAt.of_dist {n : Nat} {P Q : SemTyPreds GF}
    (hd : P ≡{n}≡ Q) (h : IsPredsSendAt n P) : IsPredsSendAt n Q := by
  have h' := SemTyPreds.dist_iff.mp hd
  refine ⟨fun γt₁ γt₂ p v => ?_, fun γt₁ γt₂ v => ?_⟩
  · exact (h.1 γt₁ γt₂ p v).congr (h'.2.2.1 γt₁ p v) (h'.2.2.1 γt₂ p v)
  · exact (h.2 γt₁ γt₂ v).congr (h'.2.1 γt₁ v) (h'.2.1 γt₂ v)

theorem IsPredsSyncAt.of_dist {n : Nat} {P Q : SemTyPreds GF}
    (hd : P ≡{n}≡ Q) (h : IsPredsSyncAt n P) : IsPredsSyncAt n Q := by
  have h' := SemTyPreds.dist_iff.mp hd
  intro γt₁ γt₂ q p v
  exact (h γt₁ γt₂ q p v).congr (h'.2.2.2 γt₁ q p v) (h'.2.2.2 γt₂ q p v)

theorem IsPredsSendAt.later_of_lt {n : Nat} {P : SemTyPreds GF}
    (h : ∀ m, m < n → IsPredsSendAt m P) : IsPredsSendAt n P.later :=
  ⟨fun γt₁ γt₂ p v => EntailsAt.later_of_lt fun m hm => (h m hm).1 γt₁ γt₂ p v,
   fun γt₁ γt₂ v => EntailsAt.later_of_lt fun m hm => (h m hm).2 γt₁ γt₂ v⟩

theorem IsPredsSyncAt.later_of_lt {n : Nat} {P : SemTyPreds GF}
    (h : ∀ m, m < n → IsPredsSyncAt m P) : IsPredsSyncAt n P.later :=
  fun γt₁ γt₂ q p v => EntailsAt.later_of_lt fun m hm => h m hm γt₁ γt₂ q p v

theorem isPredsSendAt_iff_dist {n : Nat} {P : SemTyPreds GF} :
    IsPredsSendAt n P ↔
      (∀ γt₁ γt₂ p v, P.ownPlace γt₁ p v ≡{n}≡ P.ownPlace γt₂ p v) ∧
      (∀ γt₁ γt₂ v, P.ownNoAddr γt₁ v ≡{n}≡ P.ownNoAddr γt₂ v) := by
  constructor
  · intro ⟨hp, hn⟩
    exact ⟨fun γt₁ γt₂ p v => EntailsAt.dist_iff.mpr ⟨hp γt₁ γt₂ p v, hp γt₂ γt₁ p v⟩,
      fun γt₁ γt₂ v => EntailsAt.dist_iff.mpr ⟨hn γt₁ γt₂ v, hn γt₂ γt₁ v⟩⟩
  · intro ⟨hp, hn⟩
    exact ⟨fun γt₁ γt₂ p v => EntailsAt.of_dist (hp γt₁ γt₂ p v),
      fun γt₁ γt₂ v => EntailsAt.of_dist (hn γt₁ γt₂ v)⟩

theorem isPredsSyncAt_iff_dist {n : Nat} {P : SemTyPreds GF} :
    IsPredsSyncAt n P ↔
      ∀ γt₁ γt₂ q p v, P.shrPlace γt₁ q p v ≡{n}≡ P.shrPlace γt₂ q p v := by
  constructor
  · intro hs γt₁ γt₂ q p v
    exact EntailsAt.dist_iff.mpr ⟨hs γt₁ γt₂ q p v, hs γt₂ γt₁ q p v⟩
  · intro hs γt₁ γt₂ q p v
    exact EntailsAt.of_dist (hs γt₁ γt₂ q p v)

end PredsSendSyncCorollaries

/-! ### Custom ADT Conditional `Send` / `Sync` Specification & Well-Formedness -/

/-- Monotonicity for a custom ADT's argument-level `Send`/`Sync` requirement
    `req : List (Prop × Prop) → Prop`, where each pair is `(argIsSend, argIsSync)`. -/
def AdtReqMonotone (req : List (Prop × Prop) → Prop) : Prop :=
  ∀ xs ys : List (Prop × Prop),
    List.Forall₂ (fun x y => (x.1 → y.1) ∧ (x.2 → y.2)) xs ys →
    req xs → req ys

/-- Conditional `Send`/`Sync` specification for a custom ADT override, parameterized by
    `(argIsSend, argIsSync)` pairs for each type argument.
    For example:
    - `Mutex<T>`: `reqSend [(s, _)] := s`, `reqSync [(s, _)] := s`
    - `Arc<T>`: `reqSend [(s, y)] := s ∧ y`, `reqSync [(s, y)] := s ∧ y`
    - `Rc<T>`: `reqSend _ := False`, `reqSync _ := False` -/
structure AdtSendSyncSpec where
  reqSend : List (Prop × Prop) → Prop
  reqSync : List (Prop × Prop) → Prop
  reqSend_mono : AdtReqMonotone reqSend
  reqSync_mono : AdtReqMonotone reqSync

namespace AdtSendSyncSpec

/-- Custom ADT is unconditionally `Send` and `Sync` regardless of type arguments. -/
def always : AdtSendSyncSpec where
  reqSend _ := True
  reqSync _ := True
  reqSend_mono _ _ _ h := h
  reqSync_mono _ _ _ h := h

/-- Custom ADT is never `Send` or `Sync` (e.g. `Rc<T>`). -/
def never : AdtSendSyncSpec where
  reqSend _ := False
  reqSync _ := False
  reqSend_mono _ _ _ h := h
  reqSync_mono _ _ _ h := h

/-- Custom ADT is `Send` iff all type arguments are `Send`, and `Sync` iff all are `Sync`. -/
def sendSyncArgs : AdtSendSyncSpec where
  reqSend ps := ∀ p ∈ ps, p.1
  reqSync ps := ∀ p ∈ ps, p.2
  reqSend_mono := by
    intro xs ys hfor h y hy
    induction hfor generalizing y with
    | nil => cases hy
    | @cons x y' xs' ys' hxy _ ih =>
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact hxy.1 (h x (by simp))
      · exact ih (fun z hz => h z (by simp [hz])) y hy'
  reqSync_mono := by
    intro xs ys hfor h y hy
    induction hfor generalizing y with
    | nil => cases hy
    | @cons x y' xs' ys' hxy _ ih =>
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact hxy.2 (h x (by simp))
      · exact ih (fun z hz => h z (by simp [hz])) y hy'

/-- `Mutex<T>` rule: `Send` iff `T : Send`, `Sync` iff `T : Send`. -/
def mutex : AdtSendSyncSpec where
  reqSend ps := ∃ s y, ps = [(s, y)] ∧ s
  reqSync ps := ∃ s y, ps = [(s, y)] ∧ s
  reqSend_mono := by
    rintro xs ys hfor ⟨s, y, rfl, hs⟩
    cases hfor with
    | cons hxy hnil =>
      cases hnil
      exact ⟨_, _, rfl, hxy.1 hs⟩
  reqSync_mono := by
    rintro xs ys hfor ⟨s, y, rfl, hs⟩
    cases hfor with
    | cons hxy hnil =>
      cases hnil
      exact ⟨_, _, rfl, hxy.1 hs⟩

/-- `Arc<T>` rule: `Send` iff `T : Send ∧ T : Sync`, `Sync` iff `T : Send ∧ T : Sync`. -/
def arc : AdtSendSyncSpec where
  reqSend ps := ∃ s y, ps = [(s, y)] ∧ s ∧ y
  reqSync ps := ∃ s y, ps = [(s, y)] ∧ s ∧ y
  reqSend_mono := by
    rintro xs ys hfor ⟨s, y, rfl, hs, hy⟩
    cases hfor with
    | cons hxy hnil =>
      cases hnil
      exact ⟨_, _, rfl, hxy.1 hs, hxy.2 hy⟩
  reqSync_mono := by
    rintro xs ys hfor ⟨s, y, rfl, hs, hy⟩
    cases hfor with
    | cons hxy hnil =>
      cases hnil
      exact ⟨_, _, rfl, hxy.1 hs, hxy.2 hy⟩

end AdtSendSyncSpec

/-- Specification map assigning `AdtSendSyncSpec` rules to custom ADT `declId`s. -/
structure SemCtxSendSyncSpec where
  adtSpec : Nat → Option AdtSendSyncSpec

namespace SemCtxSendSyncSpec

/-- Empty custom ADT `Send`/`Sync` specification. -/
def empty : SemCtxSendSyncSpec where
  adtSpec _ := none

/-- Register a custom ADT `Send`/`Sync` specification for `declId`. -/
def register (spec : SemCtxSendSyncSpec) (declId : Nat) (aspec : AdtSendSyncSpec) :
    SemCtxSendSyncSpec where
  adtSpec id := if id == declId then some aspec else spec.adtSpec id

end SemCtxSendSyncSpec

/-- Predicate-level `Send`/`Sync` preservation law for a `SemAdtEntry` against `aspec`:
    at any step index `n`, `e.mkPreds` preserves `IsPredsSendAt n` (resp. `IsPredsSyncAt n`)
    whenever `aspec.reqSend` (resp. `aspec.reqSync`) holds of the argument predicates at step `n`. -/
structure SemAdtEntrySendSyncWf {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (e : SemAdtEntry T GF pc) (aspec : AdtSendSyncSpec) : Prop where
  mkPreds_send :
    ∀ (n : Nat) (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy),
      aspec.reqSend (args.map fun (_, P) => (IsPredsSendAt n P, IsPredsSyncAt n P)) →
      IsPredsSendAt n (e.mkPreds args cs rty)
  mkPreds_sync :
    ∀ (n : Nat) (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy),
      aspec.reqSync (args.map fun (_, P) => (IsPredsSendAt n P, IsPredsSyncAt n P)) →
      IsPredsSyncAt n (e.mkPreds args cs rty)

/-- Well-formedness of a `SemCtx` with respect to a `SemCtxSendSyncSpec`. -/
def SemCtxSendSyncWf {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (sem : SemCtx T GF pc) (spec : SemCtxSendSyncSpec) : Prop :=
  ∀ declId e aspec,
    sem.adtEnv declId = some e →
    spec.adtSpec declId = some aspec →
    SemAdtEntrySendSyncWf e aspec

theorem SemCtxSendSyncWf.empty {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (spec : SemCtxSendSyncSpec := SemCtxSendSyncSpec.empty) :
    SemCtxSendSyncWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)) spec := by
  intro _ _ _ h
  cases h

end PredsSendSync

/-! ## Section 2: General `TyApp` `Send` / `Sync` Theorems -/

section TyAppSendSync

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Shared one-step ADT closure condition parameterized by target predicate `S` (`S_send` or
    `S_sync`) and custom-ADT requirement selector (`reqSend` or `reqSync`). -/
def AdtSendSyncStep (_κ : InstCtx T GF pc sem) (spec : SemCtxSendSyncSpec)
    (req : AdtSendSyncSpec → List (Prop × Prop) → Prop)
    (S_send S_sync S : TyApp → Prop)
    (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (declId : Nat) (tArgs : List PolyTyId) (cArgs' : List PolyConst) (trArgs' : List TraitRefId) :
    Prop :=
  let monoEnv : MonoEnv := { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
  match findAdt? pc.bundle declId,
        resolveConstsAndTraitsLocal T pc.bundle monoEnv cArgs' trArgs' 63 with
  | .ok adt, .ok (mConsts', rTraits') =>
    let subApps := tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    match adt.kind with
    | .Alias inner => S (.poly inner subApps mConsts' subTrArgs)
    | _ =>
      match sem.adtEnv declId with
      | some _ =>
        match spec.adtSpec declId with
        | some aspec => req aspec (subApps.map fun a => (S_send a, S_sync a))
        | none => False
      | none =>
        if adt.isBox then ∀ innerApp, subApps[0]? = some innerApp → S innerApp
        else if adt.isUnsafeCell then True
        else
          match adt.kind with
          | .Struct fields => ∀ fid ∈ fields, S (.poly fid subApps mConsts' subTrArgs)
          | .Enum variants => ∀ var ∈ variants, ∀ fid ∈ var.2.2,
              S (.poly fid subApps mConsts' subTrArgs)
          | .Union _ | .Opaque | .Alias _ => True
  | _, _ => True

/-- One-step `Send` closure condition on a `TyApp` given candidate `(S_send, S_sync)`. -/
def TyAppSendStep (κ : InstCtx T GF pc sem) (spec : SemCtxSendSyncSpec)
    (S_send S_sync : TyApp → Prop) (t : TyApp) : Prop :=
  match t with
  | .base i => ∀ I, κ.tyArgs[i]? = some I → IsSemSend I
  | .assoc c a => ∀ I, κ.traitArgs[c]?.bind (·.assocSem a) = some I → IsSemSend I
  | .stripTrees inner => S_send inner
  | .poly id tyApps cArgs trArgs =>
    match TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64,
          TyApp.resolveList? T pc κ tyApps true 64,
          TyApp.resolveTraitArgs? T pc κ trArgs,
          getPolyTy? pc.bundle id with
    | .ok rty, .ok rTys, .ok rTrs, .ok pty =>
      match pty with
      | .Ref .Mutable inner => S_send (.poly inner tyApps cArgs trArgs)
      | .Box inner _ => S_send (.poly inner tyApps cArgs trArgs)
      | .Array elem _ => S_send (.poly elem tyApps cArgs trArgs)
      | .Pattern base _ => S_send (.poly base tyApps cArgs trArgs)
      | .TypeVar depth vid => depth == 0 → ∀ a, tyApps[vid]? = some a → S_send a
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                trId assocId extraTys extraConsts extraTrs with
        | some a => S_send a
        | none => isPureScalarTy rty.ty = true
      | .Adt declId tArgs cArgs' trArgs' =>
        AdtSendSyncStep κ spec AdtSendSyncSpec.reqSend S_send S_sync S_send
          rTys tyApps cArgs rTrs trArgs declId tArgs cArgs' trArgs'
      | _ => True
    | _, _, _, _ => True

/-- One-step `Sync` closure condition on a `TyApp` given candidate `(S_send, S_sync)`. -/
def TyAppSyncStep (κ : InstCtx T GF pc sem) (spec : SemCtxSendSyncSpec)
    (S_send S_sync : TyApp → Prop) (t : TyApp) : Prop :=
  match t with
  | .base i => ∀ I, κ.tyArgs[i]? = some I → IsSemSync I
  | .assoc c a => ∀ I, κ.traitArgs[c]?.bind (·.assocSem a) = some I → IsSemSync I
  | .stripTrees inner => S_sync inner
  | .poly id tyApps cArgs trArgs =>
    match TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64,
          TyApp.resolveList? T pc κ tyApps true 64,
          TyApp.resolveTraitArgs? T pc κ trArgs,
          getPolyTy? pc.bundle id with
    | .ok rty, .ok rTys, .ok rTrs, .ok pty =>
      match pty with
      | .Ref .Mutable inner => S_sync (.poly inner tyApps cArgs trArgs)
      | .Box inner _ => S_sync (.poly inner tyApps cArgs trArgs)
      | .Array elem _ => S_sync (.poly elem tyApps cArgs trArgs)
      | .TypeVar depth vid => depth == 0 → ∀ a, tyApps[vid]? = some a → S_sync a
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                trId assocId extraTys extraConsts extraTrs with
        | some a => S_sync a
        | none => isPureScalarTy rty.ty = true
      | .Adt declId tArgs cArgs' trArgs' =>
        AdtSendSyncStep κ spec AdtSendSyncSpec.reqSync S_send S_sync S_sync
          rTys tyApps cArgs rTrs trArgs declId tArgs cArgs' trArgs'
      | _ => True
    | _, _, _, _ => True

/-- Coinductive closure invariant for `(S_send, S_sync)`. -/
def SendSyncClosed (κ : InstCtx T GF pc sem) (spec : SemCtxSendSyncSpec)
    (S_send S_sync : TyApp → Prop) : Prop :=
  (∀ t, S_send t → TyAppSendStep κ spec S_send S_sync t) ∧
  (∀ t, S_sync t → TyAppSyncStep κ spec S_send S_sync t)

/-- Conditional `Send` on `TyApp` (greatest fixpoint of `TyAppSendStep`). -/
def TyAppSend (κ : InstCtx T GF pc sem) (spec : SemCtxSendSyncSpec) (t : TyApp) : Prop :=
  ∃ S_send S_sync, SendSyncClosed κ spec S_send S_sync ∧ S_send t

/-- Conditional `Sync` on `TyApp` (greatest fixpoint of `TyAppSyncStep`). -/
def TyAppSync (κ : InstCtx T GF pc sem) (spec : SemCtxSendSyncSpec) (t : TyApp) : Prop :=
  ∃ S_send S_sync, SendSyncClosed κ spec S_send S_sync ∧ S_sync t

private theorem map_forall₂_sendSync {α : Type _} (f g : α → Prop × Prop)
    (h : ∀ a, ((f a).1 → (g a).1) ∧ ((f a).2 → (g a).2)) :
    ∀ xs : List α,
      List.Forall₂ (fun x y => (x.1 → y.1) ∧ (x.2 → y.2)) (xs.map f) (xs.map g)
  | [] => .nil
  | x :: xs => .cons (h x) (map_forall₂_sendSync f g h xs)

private theorem AdtSendSyncStep.mono {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec}
    {req : AdtSendSyncSpec → List (Prop × Prop) → Prop}
    (hreq : ∀ aspec, AdtReqMonotone (req aspec))
    {S₁ S₂ Y₁ Y₂ Z₁ Z₂ : TyApp → Prop}
    (hs : ∀ a, S₁ a → S₂ a) (hy : ∀ a, Y₁ a → Y₂ a)
    (hz : ∀ a, Z₁ a → Z₂ a)
    {rTys : List ResolvedTy} {tyApps : List TyApp} {cArgs : List Int}
    {rTrs : List ResolvedTraitRef} {trArgs : List (TraitArg TyApp)} {declId : Nat} {tArgs : List PolyTyId}
    {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    (h : AdtSendSyncStep κ spec req S₁ Y₁ Z₁ rTys tyApps cArgs rTrs trArgs declId tArgs cArgs' trArgs') :
    AdtSendSyncStep κ spec req S₂ Y₂ Z₂ rTys tyApps cArgs rTrs trArgs declId tArgs cArgs' trArgs' := by
  unfold AdtSendSyncStep at h ⊢
  cases hadt : findAdt? pc.bundle declId with
  | error _ => simp only [hadt] at h ⊢; try exact h
  | ok adt =>
    cases hct : resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
    | error _ => simp only [hadt, hct] at h ⊢; try exact h
    | ok cr =>
      rcases cr with ⟨mConsts', rTraits'⟩
      simp only [hadt, hct] at h ⊢
      cases hk : adt.kind with
      | Alias inner => simp only [hk] at h ⊢; exact hz _ h
      | _ =>
        all_goals
          simp only [hk] at h ⊢
          cases hent : sem.adtEnv declId with
          | some _ =>
            simp only [hent] at h ⊢
            cases hasp : spec.adtSpec declId with
            | none => simp only [hasp] at h ⊢; try exact h
            | some aspec =>
              simp only [hasp] at h ⊢
              exact hreq aspec _ _ (map_forall₂_sendSync _ _ (fun a => ⟨hs a, hy a⟩) _) h
          | none =>
            simp only [hent] at h ⊢
            by_cases hbox : adt.isBox
            · simp only [hbox, ↓reduceIte] at h ⊢; intro innerApp hi; exact hz _ (h innerApp hi)
            · simp only [hbox, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases huc : adt.isUnsafeCell
              · simp only [huc, ↓reduceIte] at h ⊢; try exact h
              · simp only [huc, Bool.false_eq_true, ↓reduceIte] at h ⊢
                try
                  first
                  | (intro fid hmem; exact hz _ (h fid hmem))
                  | (intro var hvar fid hmem; exact hz _ (h var hvar fid hmem))

theorem TyAppSendStep.mono {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec}
    {S₁ S₂ Y₁ Y₂ : TyApp → Prop}
    (hs : ∀ a, S₁ a → S₂ a) (hy : ∀ a, Y₁ a → Y₂ a) {t : TyApp}
    (h : TyAppSendStep κ spec S₁ Y₁ t) :
    TyAppSendStep κ spec S₂ Y₂ t := by
  cases t with
  | base _ | assoc _ _ => exact h
  | stripTrees _ => exact hs _ h
  | poly id tyApps cArgs trArgs =>
    unfold TyAppSendStep at h ⊢
    cases hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
    | error _ => simp only [hres] at h ⊢; try exact h
    | ok rty =>
      cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => simp only [hres, hrl] at h ⊢; try exact h
      | ok rTys =>
        cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => simp only [hres, hrl, htrs] at h ⊢; try exact h
        | ok rTrs =>
          cases hgp : getPolyTy? pc.bundle id with
          | error _ => simp only [hres, hrl, htrs, hgp] at h ⊢; try exact h
          | ok pty =>
            simp only [hres, hrl, htrs, hgp] at h ⊢
            cases pty with
            | Ref rk _ => cases rk with | Mutable => exact hs _ h | Immutable => exact h
            | Box _ _ | Array _ _ | Pattern _ _ => exact hs _ h
            | TypeVar _ _ => intro hd a harg; exact hs _ (h hd a harg)
            | TraitType trId assocId extraTys extraConsts extraTrs =>
              dsimp only at h ⊢
              cases htrait : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                  trId assocId extraTys extraConsts extraTrs with
              | some a => simp only [htrait] at h ⊢; exact hs _ h
              | none => simp only [htrait] at h ⊢; exact h
            | Adt _ _ _ _ => exact AdtSendSyncStep.mono (fun a => a.reqSend_mono) hs hy hs h
            | _ => exact h

theorem TyAppSyncStep.mono {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec}
    {S₁ S₂ Y₁ Y₂ : TyApp → Prop}
    (hs : ∀ a, S₁ a → S₂ a) (hy : ∀ a, Y₁ a → Y₂ a) {t : TyApp}
    (h : TyAppSyncStep κ spec S₁ Y₁ t) :
    TyAppSyncStep κ spec S₂ Y₂ t := by
  cases t with
  | base _ | assoc _ _ => exact h
  | stripTrees _ => exact hy _ h
  | poly id tyApps cArgs trArgs =>
    unfold TyAppSyncStep at h ⊢
    cases hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
    | error _ => simp only [hres] at h ⊢; try exact h
    | ok rty =>
      cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => simp only [hres, hrl] at h ⊢; try exact h
      | ok rTys =>
        cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => simp only [hres, hrl, htrs] at h ⊢; try exact h
        | ok rTrs =>
          cases hgp : getPolyTy? pc.bundle id with
          | error _ => simp only [hres, hrl, htrs, hgp] at h ⊢; try exact h
          | ok pty =>
            simp only [hres, hrl, htrs, hgp] at h ⊢
            cases pty with
            | Ref rk _ => cases rk with | Mutable => exact hy _ h | Immutable => exact h
            | Box _ _ | Array _ _ => exact hy _ h
            | TypeVar _ _ => intro hd a harg; exact hy _ (h hd a harg)
            | TraitType trId assocId extraTys extraConsts extraTrs =>
              dsimp only at h ⊢
              cases htrait : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                  trId assocId extraTys extraConsts extraTrs with
              | some a => simp only [htrait] at h ⊢; exact hy _ h
              | none => simp only [htrait] at h ⊢; exact h
            | Adt _ _ _ _ =>
              exact AdtSendSyncStep.mono (fun a => a.reqSync_mono) hs hy hy h
            | _ => exact h

theorem SendSyncClosed.send {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec}
    {S_send S_sync : TyApp → Prop} (hc : SendSyncClosed κ spec S_send S_sync)
    {t : TyApp} (ht : S_send t) : TyAppSend κ spec t :=
  ⟨S_send, S_sync, hc, ht⟩

theorem SendSyncClosed.sync {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec}
    {S_send S_sync : TyApp → Prop} (hc : SendSyncClosed κ spec S_send S_sync)
    {t : TyApp} (ht : S_sync t) : TyAppSync κ spec t :=
  ⟨S_send, S_sync, hc, ht⟩

theorem sendSyncClosed_tyAppSendSync (κ : InstCtx T GF pc sem) (spec : SemCtxSendSyncSpec) :
    SendSyncClosed κ spec (TyAppSend κ spec) (TyAppSync κ spec) := by
  refine ⟨?_, ?_⟩
  · rintro t ⟨S_send, S_sync, hc, ht⟩
    exact TyAppSendStep.mono (fun a ha => hc.send ha) (fun a ha => hc.sync ha) (hc.1 t ht)
  · rintro t ⟨S_send, S_sync, hc, ht⟩
    exact TyAppSyncStep.mono (fun a ha => hc.send ha) (fun a ha => hc.sync ha) (hc.2 t ht)

theorem tyAppSend_of_step {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec} {t : TyApp}
    (h : TyAppSendStep κ spec (TyAppSend κ spec) (TyAppSync κ spec) t) :
    TyAppSend κ spec t := by
  let S_send := fun u => u = t ∨ TyAppSend κ spec u
  let S_sync := TyAppSync κ spec
  have hcl := sendSyncClosed_tyAppSendSync κ spec
  refine ⟨S_send, S_sync, ⟨?_, ?_⟩, Or.inl rfl⟩
  · intro u hu
    rcases hu with rfl | hu'
    · exact TyAppSendStep.mono (fun a ha => Or.inr ha) (fun a ha => ha) h
    · exact TyAppSendStep.mono (fun a ha => Or.inr ha) (fun a ha => ha) (hcl.1 u hu')
  · intro u hu
    exact TyAppSyncStep.mono (fun a ha => Or.inr ha) (fun a ha => ha) (hcl.2 u hu)

theorem tyAppSync_of_step {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec} {t : TyApp}
    (h : TyAppSyncStep κ spec (TyAppSend κ spec) (TyAppSync κ spec) t) :
    TyAppSync κ spec t := by
  let S_send := TyAppSend κ spec
  let S_sync := fun u => u = t ∨ TyAppSync κ spec u
  have hcl := sendSyncClosed_tyAppSendSync κ spec
  refine ⟨S_send, S_sync, ⟨?_, ?_⟩, Or.inl rfl⟩
  · intro u hu
    exact TyAppSendStep.mono (fun a ha => ha) (fun a ha => Or.inr ha) (hcl.1 u hu)
  · intro u hu
    rcases hu with rfl | hu'
    · exact TyAppSyncStep.mono (fun a ha => ha) (fun a ha => Or.inr ha) h
    · exact TyAppSyncStep.mono (fun a ha => ha) (fun a ha => Or.inr ha) (hcl.2 u hu')

theorem tyAppSend_iff {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec} {t : TyApp} :
    TyAppSend κ spec t ↔
      TyAppSendStep κ spec (TyAppSend κ spec) (TyAppSync κ spec) t :=
  ⟨fun h => (sendSyncClosed_tyAppSendSync κ spec).1 t h, tyAppSend_of_step⟩

theorem tyAppSync_iff {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec} {t : TyApp} :
    TyAppSync κ spec t ↔
      TyAppSyncStep κ spec (TyAppSend κ spec) (TyAppSync κ spec) t :=
  ⟨fun h => (sendSyncClosed_tyAppSendSync κ spec).2 t h, tyAppSync_of_step⟩

/-! ### Direct `TyAppSend` / `TyAppSync` Intro Lemmas -/

theorem tyAppSend_base {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec} {i : Nat}
    (h : ∀ I, κ.tyArgs[i]? = some I → IsSemSend I) :
    TyAppSend κ spec (.base i) :=
  tyAppSend_of_step h

theorem tyAppSync_base {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec} {i : Nat}
    (h : ∀ I, κ.tyArgs[i]? = some I → IsSemSync I) :
    TyAppSync κ spec (.base i) :=
  tyAppSync_of_step h

theorem tyAppSend_assoc {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec} {c a : Nat}
    (h : ∀ I, κ.traitArgs[c]?.bind (·.assocSem a) = some I → IsSemSend I) :
    TyAppSend κ spec (.assoc c a) :=
  tyAppSend_of_step h

theorem tyAppSync_assoc {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec} {c a : Nat}
    (h : ∀ I, κ.traitArgs[c]?.bind (·.assocSem a) = some I → IsSemSync I) :
    TyAppSync κ spec (.assoc c a) :=
  tyAppSync_of_step h

theorem tyAppSend_refMut {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec}
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId} (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (hinner : TyAppSend κ spec (.poly inner tyApps cArgs trArgs)) :
    TyAppSend κ spec (.poly id tyApps cArgs trArgs) := by
  apply tyAppSend_of_step; unfold TyAppSendStep; dsimp only
  cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 <;>
    cases TyApp.resolveList? T pc κ tyApps true 64 <;>
    cases TyApp.resolveTraitArgs? T pc κ trArgs <;> simp only [hgp]; exact hinner

theorem tyAppSync_refMut {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec}
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId} (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (hinner : TyAppSync κ spec (.poly inner tyApps cArgs trArgs)) :
    TyAppSync κ spec (.poly id tyApps cArgs trArgs) := by
  apply tyAppSync_of_step; unfold TyAppSyncStep; dsimp only
  cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 <;>
    cases TyApp.resolveList? T pc κ tyApps true 64 <;>
    cases TyApp.resolveTraitArgs? T pc κ trArgs <;> simp only [hgp]; exact hinner

theorem tyAppSend_refShr {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec}
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId} (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Immutable inner)) :
    TyAppSend κ spec (.poly id tyApps cArgs trArgs) := by
  apply tyAppSend_of_step; unfold TyAppSendStep; dsimp only
  cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 <;>
    cases TyApp.resolveList? T pc κ tyApps true 64 <;>
    cases TyApp.resolveTraitArgs? T pc κ trArgs <;> simp only [hgp]

theorem tyAppSync_refShr {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec}
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId} (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Immutable inner)) :
    TyAppSync κ spec (.poly id tyApps cArgs trArgs) := by
  apply tyAppSync_of_step; unfold TyAppSyncStep; dsimp only
  cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 <;>
    cases TyApp.resolveList? T pc κ tyApps true 64 <;>
    cases TyApp.resolveTraitArgs? T pc κ trArgs <;> simp only [hgp]

theorem tyAppSend_box {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec}
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId} {alloc : Option PolyTyId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc))
    (hinner : TyAppSend κ spec (.poly inner tyApps cArgs trArgs)) :
    TyAppSend κ spec (.poly id tyApps cArgs trArgs) := by
  apply tyAppSend_of_step; unfold TyAppSendStep; dsimp only
  cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 <;>
    cases TyApp.resolveList? T pc κ tyApps true 64 <;>
    cases TyApp.resolveTraitArgs? T pc κ trArgs <;> simp only [hgp]; exact hinner

theorem tyAppSync_box {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec}
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId} {alloc : Option PolyTyId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc))
    (hy : TyAppSync κ spec (.poly inner tyApps cArgs trArgs)) :
    TyAppSync κ spec (.poly id tyApps cArgs trArgs) := by
  apply tyAppSync_of_step; unfold TyAppSyncStep; dsimp only
  cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 <;>
    cases TyApp.resolveList? T pc κ tyApps true 64 <;>
    cases TyApp.resolveTraitArgs? T pc κ trArgs <;> simp only [hgp]; exact hy

theorem tyAppSend_array {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec}
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {elem : PolyTyId} {len : PolyConst} (hgp : getPolyTy? pc.bundle id = .ok (.Array elem len))
    (helem : TyAppSend κ spec (.poly elem tyApps cArgs trArgs)) :
    TyAppSend κ spec (.poly id tyApps cArgs trArgs) := by
  apply tyAppSend_of_step; unfold TyAppSendStep; dsimp only
  cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 <;>
    cases TyApp.resolveList? T pc κ tyApps true 64 <;>
    cases TyApp.resolveTraitArgs? T pc κ trArgs <;> simp only [hgp]; exact helem

theorem tyAppSync_array {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec}
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {elem : PolyTyId} {len : PolyConst} (hgp : getPolyTy? pc.bundle id = .ok (.Array elem len))
    (helem : TyAppSync κ spec (.poly elem tyApps cArgs trArgs)) :
    TyAppSync κ spec (.poly id tyApps cArgs trArgs) := by
  apply tyAppSync_of_step; unfold TyAppSyncStep; dsimp only
  cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 <;>
    cases TyApp.resolveList? T pc κ tyApps true 64 <;>
    cases TyApp.resolveTraitArgs? T pc κ trArgs <;> simp only [hgp]; exact helem

theorem tyAppSend_typeVar {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec}
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {depth vid : Nat} (hgp : getPolyTy? pc.bundle id = .ok (.TypeVar depth vid))
    (harg : depth = 0 → ∀ a, tyApps[vid]? = some a → TyAppSend κ spec a) :
    TyAppSend κ spec (.poly id tyApps cArgs trArgs) := by
  apply tyAppSend_of_step; unfold TyAppSendStep; dsimp only
  cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 <;>
    cases TyApp.resolveList? T pc κ tyApps true 64 <;>
    cases TyApp.resolveTraitArgs? T pc κ trArgs <;> simp only [hgp]
  intro hd a ha; exact harg (beq_iff_eq.mp hd) a ha

theorem tyAppSync_typeVar {κ : InstCtx T GF pc sem} {spec : SemCtxSendSyncSpec}
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {depth vid : Nat} (hgp : getPolyTy? pc.bundle id = .ok (.TypeVar depth vid))
    (harg : depth = 0 → ∀ a, tyApps[vid]? = some a → TyAppSync κ spec a) :
    TyAppSync κ spec (.poly id tyApps cArgs trArgs) := by
  apply tyAppSync_of_step; unfold TyAppSyncStep; dsimp only
  cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 <;>
    cases TyApp.resolveList? T pc κ tyApps true 64 <;>
    cases TyApp.resolveTraitArgs? T pc κ trArgs <;> simp only [hgp]
  intro hd a ha; exact harg (beq_iff_eq.mp hd) a ha

/-! ### Step-Indexed Soundness of `evalTyAppPreds` -/

private theorem resolveList?_length (κ : InstCtx T GF pc sem) :
    ∀ (ts : List TyApp) (allowPo : Bool) (fuel : Nat) (rs : List ResolvedTy),
      TyApp.resolveList? T pc κ ts allowPo fuel = .ok rs →
      rs.length = ts.length
  | [], _, _, rs, h => by
    simp only [TyApp.resolveList?, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | t :: ts, allowPo, fuel, rs, h => by
    simp only [TyApp.resolveList?, bind, Except.bind] at h
    cases hr : TyApp.resolve? T pc κ t allowPo fuel with
    | error e => simp [hr] at h
    | ok r =>
      simp only [hr] at h
      cases hrs : TyApp.resolveList? T pc κ ts allowPo fuel with
      | error e => simp [hrs] at h
      | ok rs' =>
        simp only [hrs, Pure.pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp [resolveList?_length κ ts allowPo fuel rs' hrs]

private theorem zip_map_fst_eq {α β : Type _} :
    ∀ (xs : List α) (ys : List β), ys.length = xs.length → (xs.zip ys).map (·.1) = xs
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zip_cons_cons, List.map_cons, zip_map_fst_eq xs ys h]

private theorem zip_map_snd_eq {α β : Type _} :
    ∀ (xs : List α) (ys : List β), ys.length = xs.length → (xs.zip ys).map (·.2) = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zip_cons_cons, List.map_cons, zip_map_snd_eq xs ys h]

private noncomputable def pinPreds (S_send S_sync : TyApp → Prop)
    (γt₀ : LLBCThreadId) (a : TyApp) (P : SemTyPreds GF) : SemTyPreds GF where
  concretizes := P.concretizes
  ownNoAddr γt v :=
    if @ite Prop (S_send a) (Classical.propDecidable _) True False then P.ownNoAddr γt₀ v
    else P.ownNoAddr γt v
  ownPlace γt p v :=
    if @ite Prop (S_send a) (Classical.propDecidable _) True False then P.ownPlace γt₀ p v
    else P.ownPlace γt p v
  shrPlace γt q p v :=
    if @ite Prop (S_sync a) (Classical.propDecidable _) True False then P.shrPlace γt₀ q p v
    else P.shrPlace γt q p v

omit [LLBCBaseGS GF] in
private theorem pinPreds_send {S_send S_sync : TyApp → Prop}
    {γt₀ : LLBCThreadId} {a : TyApp} {P : SemTyPreds GF} (n : Nat)
    (ha : S_send a) :
    IsPredsSendAt n (pinPreds S_send S_sync γt₀ a P) := by
  constructor
  · intro γt₁ γt₂ p v
    simp only [pinPreds, ha, ↓reduceIte]
    exact EntailsAt.rfl
  · intro γt₁ γt₂ v
    simp only [pinPreds, ha, ↓reduceIte]
    exact EntailsAt.rfl

omit [LLBCBaseGS GF] in
private theorem pinPreds_sync {S_send S_sync : TyApp → Prop}
    {γt₀ : LLBCThreadId} {a : TyApp} {P : SemTyPreds GF} (n : Nat)
    (ha : S_sync a) :
    IsPredsSyncAt n (pinPreds S_send S_sync γt₀ a P) := by
  intro γt₁ γt₂ q p v
  simp only [pinPreds, ha, ↓reduceIte]
  exact EntailsAt.rfl

private theorem pinPreds_distLater {n : Nat} {κ : InstCtx T GF pc sem}
    {S_send S_sync : TyApp → Prop}
    (ih_send : ∀ m, m < n → ∀ a, S_send a → IsPredsSendAt m (evalTyAppPreds κ a))
    (ih_sync : ∀ m, m < n → ∀ a, S_sync a → IsPredsSyncAt m (evalTyAppPreds κ a))
    (γt₀ : LLBCThreadId) (a : TyApp) :
    OFE.DistLater n
      { evalTyAppPreds κ a with concretizes := concretizesApp κ a }
      (pinPreds S_send S_sync γt₀ a { evalTyAppPreds κ a with concretizes := concretizesApp κ a }) := by
  intro m hm
  rw [SemTyPreds.dist_iff]
  refine ⟨fun _ _ => .rfl, ?_, ?_, ?_⟩
  · intro γt v
    dsimp only [pinPreds]
    by_cases hs : S_send a
    · simp only [hs, ↓reduceIte]
      exact (isPredsSendAt_iff_dist.mp (ih_send m hm a hs)).2 γt γt₀ v
    · simp only [hs, ↓reduceIte]
      exact .rfl
  · intro γt p v
    dsimp only [pinPreds]
    by_cases hs : S_send a
    · simp only [hs, ↓reduceIte]
      exact (isPredsSendAt_iff_dist.mp (ih_send m hm a hs)).1 γt γt₀ p v
    · simp only [hs, ↓reduceIte]
      exact .rfl
  · intro γt q p v
    dsimp only [pinPreds]
    by_cases hy : S_sync a
    · simp only [hy, ↓reduceIte]
      exact isPredsSyncAt_iff_dist.mp (ih_sync m hm a hy) γt γt₀ q p v
    · simp only [hy, ↓reduceIte]
      exact .rfl

private theorem customAdt_sendSync_aux {n : Nat} (κ : InstCtx T GF pc sem)
    {entry : SemAdtEntry T GF pc} {aspec : AdtSendSyncSpec}
    (hwf : SemAdtEntrySendSyncWf entry aspec)
    {S_send S_sync : TyApp → Prop}
    (ih_send : ∀ m, m < n → ∀ a, S_send a → IsPredsSendAt m (evalTyAppPreds κ a))
    (ih_sync : ∀ m, m < n → ∀ a, S_sync a → IsPredsSyncAt m (evalTyAppPreds κ a))
    (subApps : List TyApp) (rSub : List ResolvedTy) (hlen : rSub.length = subApps.length)
    (mConsts' : List Int) (rty : ResolvedTy) :
    let argPreds := (subApps.zip rSub).map fun (a, r) =>
      (r, if entry.isContractive then { evalTyAppPreds κ a with concretizes := concretizesApp κ a }
          else { (evalTyAppPreds κ a).later with concretizes := concretizesApp κ a })
    (aspec.reqSend (subApps.map fun a => (S_send a, S_sync a)) →
      IsPredsSendAt n (entry.mkPreds argPreds mConsts' rty)) ∧
    (aspec.reqSync (subApps.map fun a => (S_send a, S_sync a)) →
      IsPredsSyncAt n (entry.mkPreds argPreds mConsts' rty)) := by
  intro argPreds
  cases hc : entry.isContractive
  · have hzip : (subApps.zip rSub).map (·.1) = subApps := zip_map_fst_eq subApps rSub hlen
    have hmap :
        List.Forall₂ (fun x y => (x.1 → y.1) ∧ (x.2 → y.2))
          (subApps.map fun a => (S_send a, S_sync a))
          (argPreds.map fun (_, P) => (IsPredsSendAt n P, IsPredsSyncAt n P)) := by
      have heq : argPreds.map (fun (_, P) => (IsPredsSendAt n P, IsPredsSyncAt n P)) =
          (subApps.zip rSub).map fun (a, _) =>
            (IsPredsSendAt n { (evalTyAppPreds κ a).later with concretizes := concretizesApp κ a },
             IsPredsSyncAt n { (evalTyAppPreds κ a).later with concretizes := concretizesApp κ a }) := by
        simp only [argPreds, hc, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
      rw [heq]
      conv => lhs; rw [← hzip]
      simp only [List.map_map, Function.comp_def]
      refine map_forall₂_sendSync _ _ (fun ⟨a, _⟩ => ⟨fun hs => ?_, fun hy => ?_⟩) (subApps.zip rSub)
      · exact IsPredsSendAt.later_of_lt (fun m hm => ih_send m hm a hs)
      · exact IsPredsSyncAt.later_of_lt (fun m hm => ih_sync m hm a hy)
    exact ⟨fun hreq => hwf.mkPreds_send n argPreds mConsts' rty (aspec.reqSend_mono _ _ hmap hreq),
      fun hreq => hwf.mkPreds_sync n argPreds mConsts' rty (aspec.reqSync_mono _ _ hmap hreq)⟩
  · have hzip : (subApps.zip rSub).map (·.1) = subApps := zip_map_fst_eq subApps rSub hlen
    have hfst : argPreds.map (·.1) = rSub := by
      simp only [argPreds, List.map_map, Function.comp_def]
      exact zip_map_snd_eq subApps rSub hlen
    have hpinned_mk : ∀ (γt₀ : LLBCThreadId),
        let pinnedArgs := (subApps.zip rSub).map fun (a, r) =>
          (r, pinPreds S_send S_sync γt₀ a { evalTyAppPreds κ a with concretizes := concretizesApp κ a })
        entry.mkPreds argPreds mConsts' rty ≡{n}≡ entry.mkPreds pinnedArgs mConsts' rty := by
      intro γt₀ pinnedArgs
      refine entry.mkPreds_contractive hc ?_ ?_
      · rw [hfst]
        simp only [pinnedArgs, List.map_map, Function.comp_def]
        exact (zip_map_snd_eq subApps rSub hlen).symm
      · simp only [argPreds, pinnedArgs, hc, ↓reduceIte]
        clear hfst
        induction (subApps.zip rSub) with
        | nil => exact .nil
        | cons hd tl ih =>
          rcases hd with ⟨a, r⟩
          exact .cons (pinPreds_distLater ih_send ih_sync γt₀ a) ih
    have hpinned_wf : ∀ (γt₀ : LLBCThreadId),
        let pinnedArgs := (subApps.zip rSub).map fun (a, r) =>
          (r, pinPreds S_send S_sync γt₀ a { evalTyAppPreds κ a with concretizes := concretizesApp κ a })
        (aspec.reqSend (subApps.map fun a => (S_send a, S_sync a)) →
          IsPredsSendAt n (entry.mkPreds pinnedArgs mConsts' rty)) ∧
        (aspec.reqSync (subApps.map fun a => (S_send a, S_sync a)) →
          IsPredsSyncAt n (entry.mkPreds pinnedArgs mConsts' rty)) := by
      intro γt₀ pinnedArgs
      have hmap :
          List.Forall₂ (fun x y => (x.1 → y.1) ∧ (x.2 → y.2))
            (subApps.map fun a => (S_send a, S_sync a))
            (pinnedArgs.map fun (_, P) => (IsPredsSendAt n P, IsPredsSyncAt n P)) := by
        rw [← hzip]
        simp only [pinnedArgs, List.map_map, Function.comp_def]
        refine map_forall₂_sendSync _ _ (fun ⟨a, _⟩ => ⟨fun hs => ?_, fun hy => ?_⟩) (subApps.zip rSub)
        · exact pinPreds_send n hs
        · exact pinPreds_sync n hy
      exact ⟨fun hreq => hwf.mkPreds_send n pinnedArgs mConsts' rty (aspec.reqSend_mono _ _ hmap hreq),
        fun hreq => hwf.mkPreds_sync n pinnedArgs mConsts' rty (aspec.reqSync_mono _ _ hmap hreq)⟩
    constructor
    · intro hreq
      constructor
      · intro γt₁ γt₂ p v
        exact IsPredsSendAt.of_dist (hpinned_mk γt₁).symm ((hpinned_wf γt₁).1 hreq) |>.1 γt₁ γt₂ p v
      · intro γt₁ γt₂ v
        exact IsPredsSendAt.of_dist (hpinned_mk γt₁).symm ((hpinned_wf γt₁).1 hreq) |>.2 γt₁ γt₂ v
    · intro hreq γt₁ γt₂ q p v
      exact IsPredsSyncAt.of_dist (hpinned_mk γt₁).symm ((hpinned_wf γt₁).2 hreq) γt₁ γt₂ q p v

private theorem list_mem_of_find?_eq_some {α : Type _} {p : α → Bool} {x : α} :
    ∀ {xs : List α}, xs.find? p = some x → x ∈ xs
  | [], h => by simp at h
  | a :: xs, h => by
    simp only [List.find?] at h
    cases hp : p a
    · simp only [hp] at h
      exact List.mem_cons_of_mem a (list_mem_of_find?_eq_some h)
    · simp only [hp, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self

private theorem list_mem_replicate_eq {α : Type _} {n : Nat} {a x : α}
    (hx : x ∈ List.replicate n a) : x = a := by
  induction n with
  | zero => simp at hx
  | succ n ih =>
    simp only [List.replicate_succ, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · rfl
    · exact ih hx'

mutual
  private theorem evalOwnNoAddr_sendAt {n : Nat} (κ : InstCtx T GF pc sem)
      {spec : SemCtxSendSyncSpec} (hsem : SemCtxSendSyncWf sem spec)
      {S_send S_sync : TyApp → Prop} (hcl : SendSyncClosed κ spec S_send S_sync)
      (ih_send : ∀ m, m < n → ∀ a, S_send a → IsPredsSendAt m (evalTyAppPreds κ a))
      (ih_sync : ∀ m, m < n → ∀ a, S_sync a → IsPredsSyncAt m (evalTyAppPreds κ a))
      (t : TyApp) (v : LLBCVal) (aliasFuel : Nat) (γt₁ γt₂ : LLBCThreadId)
      (ht : S_send t) :
      EntailsAt n
        (evalOwnNoAddr κ (evalTyAppPreds κ) t γt₁ v aliasFuel)
        (evalOwnNoAddr κ (evalTyAppPreds κ) t γt₂ v aliasFuel) := by
    have hstep := hcl.1 t ht
    cases ht_eq : t with
    | base i =>
      rw [ht_eq] at hstep
      unfold evalOwnNoAddr
      unfold TyAppSendStep at hstep
      cases hi : κ.tyArgs[i]? with
      | none => exact EntailsAt.rfl
      | some I => exact EntailsAt.of_entails ((hstep I hi).2 γt₁ γt₂ v)
    | assoc c a =>
      rw [ht_eq] at hstep
      unfold evalOwnNoAddr
      unfold TyAppSendStep at hstep
      cases ha : κ.traitArgs[c]?.bind (·.assocSem a) with
      | none => exact EntailsAt.rfl
      | some I => exact EntailsAt.of_entails ((hstep I ha).2 γt₁ γt₂ v)
    | stripTrees inner =>
      rw [ht_eq] at hstep
      unfold evalOwnNoAddr
      unfold TyAppSendStep at hstep
      have _hlt : sizeOf inner < sizeOf t := by
        rw [ht_eq, TyApp.stripTrees.sizeOf_spec]
        omega
      exact evalOwnNoAddr_sendAt κ hsem hcl ih_send ih_sync inner v aliasFuel γt₁ γt₂ hstep
    | poly id tyApps cArgs trArgs =>
      rw [ht_eq] at hstep
      unfold evalOwnNoAddr
      unfold TyAppSendStep at hstep
      cases hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
      | error _ => exact EntailsAt.rfl
      | ok rty =>
        cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
        | error _ => exact EntailsAt.rfl
        | ok rTys =>
          cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
          | error _ => exact EntailsAt.rfl
          | ok rTrs =>
            cases hgp : getPolyTy? pc.bundle id with
            | error _ => exact EntailsAt.rfl
            | ok pty =>
              simp only [hres, hrl, htrs, hgp] at hstep ⊢
              split
              · exact EntailsAt.rfl
              · cases pty with
                | Ref rk inner =>
                  cases rk with
                  | Immutable => exact EntailsAt.rfl
                  | Mutable =>
                    cases v with
                    | borrowMut ℓ v_in =>
                      refine EntailsAt.exist_mono fun p' => EntailsAt.sep_mono_right ?_
                      exact evalOwnPlace_sendAt κ hsem hcl ih_send ih_sync
                        (.poly inner tyApps cArgs trArgs) p' v_in 64 γt₁ γt₂ hstep
                    | _ => exact EntailsAt.rfl
                | Box inner _ =>
                  cases v with
                  | box p' inner_v =>
                    refine EntailsAt.exist_mono fun _ => EntailsAt.exist_mono fun _ =>
                      EntailsAt.exist_mono fun _ => ?_
                    refine EntailsAt.sep_mono_right (EntailsAt.sep_mono_right ?_)
                    exact evalOwnPlace_sendAt κ hsem hcl ih_send ih_sync
                      (.poly inner tyApps cArgs trArgs) p' inner_v 64 γt₁ γt₂ hstep
                  | _ => exact EntailsAt.rfl
                | Array elem _ =>
                  cases rty.ty with
                  | Array _ mCount =>
                    cases v with
                    | array vs =>
                      refine EntailsAt.sep_mono_right ?_
                      exact evalOwnNoAddrList_sendAt κ hsem hcl ih_send ih_sync
                        (List.replicate vs.length (.poly elem tyApps cArgs trArgs))
                        vs 64 γt₁ γt₂ (fun a ha => by
                          rw [list_mem_replicate_eq ha]; exact hstep)
                    | _ => exact EntailsAt.rfl
                  | _ => exact EntailsAt.rfl
                | Pattern base _ =>
                  cases aliasFuel with
                  | zero => exact EntailsAt.rfl
                  | succ aliasFuel' =>
                    exact evalOwnNoAddr_sendAt κ hsem hcl ih_send ih_sync
                      (.poly base tyApps cArgs trArgs) v aliasFuel' γt₁ γt₂ hstep
                | TypeVar depth vid =>
                  by_cases hd : depth == 0
                  · simp only [hd, ↓reduceIte]
                    cases harg : tyApps[vid]? with
                    | none => exact EntailsAt.rfl
                    | some a =>
                      dsimp only
                      have _hlt : sizeOf a < sizeOf t := by
                        have := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                        rw [ht_eq, TyApp.poly.sizeOf_spec]
                        omega
                      exact evalOwnNoAddr_sendAt κ hsem hcl ih_send ih_sync
                        a v aliasFuel γt₁ γt₂ (hstep hd a harg)
                  · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact EntailsAt.rfl
                | TraitType trId assocId extraTys extraConsts extraTrs =>
                  cases aliasFuel with
                  | zero => exact EntailsAt.rfl
                  | succ aliasFuel' =>
                    dsimp only at hstep ⊢
                    cases htrait : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                        trId assocId extraTys extraConsts extraTrs with
                    | none =>
                      simp only [htrait] at hstep ⊢
                      split <;> exact EntailsAt.rfl
                    | some a =>
                      simp only [htrait] at hstep ⊢
                      refine EntailsAt.sep_mono_right ?_
                      exact evalOwnNoAddr_sendAt κ hsem hcl ih_send ih_sync a v aliasFuel' γt₁ γt₂ hstep
                | Adt declId tArgs cArgs' trArgs' =>
                  dsimp only
                  unfold AdtSendSyncStep at hstep
                  dsimp only at hstep
                  cases hadt : findAdt? pc.bundle declId with
                  | error _ => exact EntailsAt.rfl
                  | ok adt =>
                    cases hct : resolveConstsAndTraitsLocal T pc.bundle
                        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                        cArgs' trArgs' 63 with
                    | error _ => exact EntailsAt.rfl
                    | ok cr =>
                      rcases cr with ⟨mConsts', rTraits'⟩
                      simp only [hadt, hct] at hstep
                      cases hk : adt.kind with
                      | Alias inner =>
                        simp only [hk] at hstep ⊢
                        cases aliasFuel with
                        | zero => exact EntailsAt.rfl
                        | succ aliasFuel' =>
                          exact evalOwnNoAddr_sendAt κ hsem hcl ih_send ih_sync
                            (.poly inner (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))
                              mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                            v aliasFuel' γt₁ γt₂ hstep
                      | _ =>
                        all_goals
                          simp only [hk] at hstep ⊢
                          cases hent : sem.adtEnv declId with
                          | some entry =>
                            simp only [hent] at hstep ⊢
                            cases hasp : spec.adtSpec declId with
                            | none => simp only [hasp] at hstep
                            | some aspec =>
                              simp only [hasp] at hstep
                              cases hsub : TyApp.resolveList? T pc κ
                                  (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))
                                  true 64 with
                              | error _ => exact EntailsAt.rfl
                              | ok rSub =>
                                have hlen := resolveList?_length κ _ true 64 rSub hsub
                                have hcustom := (customAdt_sendSync_aux κ (hsem declId entry aspec hent hasp)
                                  ih_send ih_sync _ rSub hlen mConsts' rty).1 hstep
                                exact hcustom.2 γt₁ γt₂ v
                          | none =>
                            simp only [hent] at hstep ⊢
                            by_cases hbox : adt.isBox
                            · simp only [hbox, ↓reduceIte] at hstep ⊢
                              cases hi : (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))[0]? with
                              | none => exact EntailsAt.rfl
                              | some innerApp =>
                                cases v with
                                | box p' inner_v =>
                                  refine EntailsAt.exist_mono fun _ => EntailsAt.exist_mono fun _ =>
                                    EntailsAt.exist_mono fun _ => ?_
                                  refine EntailsAt.sep_mono_right (EntailsAt.sep_mono_right ?_)
                                  exact evalOwnPlace_sendAt κ hsem hcl ih_send ih_sync
                                    innerApp p' inner_v 64 γt₁ γt₂ (hstep innerApp hi)
                                | _ => exact EntailsAt.rfl
                            · simp only [hbox, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
                              by_cases huc : adt.isUnsafeCell
                              · simp only [huc, ↓reduceIte]; exact EntailsAt.rfl
                              · simp only [huc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
                                first
                                | exact EntailsAt.rfl
                                | (rename_i fields
                                   cases rty.ty with
                                   | Tuple _ _ tail =>
                                     cases tail with
                                     | some _ => exact EntailsAt.rfl
                                     | none =>
                                       cases v with
                                       | tuple vs =>
                                         refine EntailsAt.sep_mono_right ?_
                                         refine evalOwnNoAddrList_sendAt κ hsem hcl ih_send ih_sync
                                           _ vs 64 γt₁ γt₂ (fun a ha => ?_)
                                         simp only [List.mem_map] at ha
                                         rcases ha with ⟨fid, hfid, rfl⟩
                                         exact hstep fid hfid
                                       | _ => exact EntailsAt.rfl
                                   | _ => exact EntailsAt.rfl)
                                | (rename_i variants
                                   cases rty.ty with
                                   | Enum vmap _ _ _ _ =>
                                     cases v with
                                     | variant d vs =>
                                       dsimp only
                                       cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
                                       | none => exact EntailsAt.rfl
                                       | some vf =>
                                         rcases vf with ⟨vName, vd, vFields⟩
                                         cases vmap.get d with
                                         | none => exact EntailsAt.rfl
                                         | some _ =>
                                           refine EntailsAt.sep_mono_right ?_
                                           refine evalOwnNoAddrList_sendAt κ hsem hcl ih_send ih_sync
                                             _ vs 64 γt₁ γt₂ (fun a ha => ?_)
                                           simp only [List.mem_map] at ha
                                           rcases ha with ⟨fid, hfid, rfl⟩
                                           exact hstep (vName, vd, vFields)
                                             (list_mem_of_find?_eq_some hvf) fid hfid
                                     | _ => exact EntailsAt.rfl
                                   | _ => exact EntailsAt.rfl)
                | _ => exact EntailsAt.rfl
  termination_by (sizeOf v, aliasFuel, sizeOf t, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; change _ < _; first
          | (simp only [LLBCVal.borrowMut.sizeOf_spec]; omega)
          | (simp only [LLBCVal.box.sizeOf_spec]; omega)
          | (simp only [LLBCVal.array.sizeOf_spec]; omega)
          | (simp only [LLBCVal.tuple.sizeOf_spec]; omega)
          | (simp only [LLBCVal.variant.sizeOf_spec]; omega))
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)

  private theorem evalOwnPlace_sendAt {n : Nat} (κ : InstCtx T GF pc sem)
      {spec : SemCtxSendSyncSpec} (hsem : SemCtxSendSyncWf sem spec)
      {S_send S_sync : TyApp → Prop} (hcl : SendSyncClosed κ spec S_send S_sync)
      (ih_send : ∀ m, m < n → ∀ a, S_send a → IsPredsSendAt m (evalTyAppPreds κ a))
      (ih_sync : ∀ m, m < n → ∀ a, S_sync a → IsPredsSyncAt m (evalTyAppPreds κ a))
      (t : TyApp) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) (γt₁ γt₂ : LLBCThreadId)
      (ht : S_send t) :
      EntailsAt n
        (evalOwnPlace κ (evalTyAppPreds κ) t γt₁ p v aliasFuel)
        (evalOwnPlace κ (evalTyAppPreds κ) t γt₂ p v aliasFuel) := by
    have hstep := hcl.1 t ht
    cases ht_eq : t with
    | base i =>
      rw [ht_eq] at hstep
      unfold evalOwnPlace
      unfold TyAppSendStep at hstep
      cases hi : κ.tyArgs[i]? with
      | none => exact EntailsAt.rfl
      | some I => exact EntailsAt.of_entails ((hstep I hi).1 γt₁ γt₂ p v)
    | assoc c a =>
      rw [ht_eq] at hstep
      unfold evalOwnPlace
      unfold TyAppSendStep at hstep
      cases ha : κ.traitArgs[c]?.bind (·.assocSem a) with
      | none => exact EntailsAt.rfl
      | some I => exact EntailsAt.of_entails ((hstep I ha).1 γt₁ γt₂ p v)
    | stripTrees inner =>
      rw [ht_eq] at hstep
      unfold evalOwnPlace
      unfold TyAppSendStep at hstep
      have _hlt : sizeOf inner < sizeOf t := by
        rw [ht_eq, TyApp.stripTrees.sizeOf_spec]
        omega
      exact evalOwnPlace_sendAt κ hsem hcl ih_send ih_sync inner p v aliasFuel γt₁ γt₂ hstep
    | poly id tyApps cArgs trArgs =>
      rw [ht_eq] at hstep
      unfold evalOwnPlace
      unfold TyAppSendStep at hstep
      cases hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
      | error _ => exact EntailsAt.rfl
      | ok rty =>
        cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
        | error _ => exact EntailsAt.rfl
        | ok rTys =>
          cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
          | error _ => exact EntailsAt.rfl
          | ok rTrs =>
            cases hgp : getPolyTy? pc.bundle id with
            | error _ => exact EntailsAt.rfl
            | ok pty =>
              simp only [hres, hrl, htrs, hgp] at hstep ⊢
              split
              · exact EntailsAt.rfl
              · cases pty with
                | Ref rk inner =>
                  cases rk with
                  | Immutable => exact EntailsAt.rfl
                  | Mutable =>
                    cases v with
                    | borrowMut ℓ v_in =>
                      refine EntailsAt.exist_mono fun p' =>
                        EntailsAt.sep_mono_right (EntailsAt.sep_mono_right ?_)
                      exact evalOwnPlace_sendAt κ hsem hcl ih_send ih_sync
                        (.poly inner tyApps cArgs trArgs) p' v_in 64 γt₁ γt₂ hstep
                    | _ => exact EntailsAt.rfl
                | Box inner _ =>
                  cases v with
                  | box p' inner_v =>
                    refine EntailsAt.exist_mono fun _ => EntailsAt.exist_mono fun _ =>
                      EntailsAt.exist_mono fun _ => ?_
                    refine EntailsAt.sep_mono_right (EntailsAt.sep_mono_right
                      (EntailsAt.sep_mono_right ?_))
                    exact evalOwnPlace_sendAt κ hsem hcl ih_send ih_sync
                      (.poly inner tyApps cArgs trArgs) p' inner_v 64 γt₁ γt₂ hstep
                  | _ => exact EntailsAt.rfl
                | Array elem _ =>
                  cases rty.ty with
                  | Array mElem mCount =>
                    cases v with
                    | array vs =>
                      dsimp only
                      cases mElem.layout? T with
                      | none => exact EntailsAt.rfl
                      | some lay =>
                        cases lay with
                        | Sized elemSz _ =>
                          dsimp only
                          by_cases hlen : (vs.length == mCount.toNat)
                          · simp only [hlen, ↓reduceIte]
                            refine EntailsAt.exist_mono fun _ => EntailsAt.exist_mono fun _ =>
                              EntailsAt.sep_mono_right ?_
                            exact evalOwnPlaceArrayElems_sendAt κ hsem hcl ih_send ih_sync
                              (.poly elem tyApps cArgs trArgs) p elemSz 0 vs 64 γt₁ γt₂ hstep
                          · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact EntailsAt.rfl
                        | _ => exact EntailsAt.rfl
                    | _ => exact EntailsAt.rfl
                  | _ => exact EntailsAt.rfl
                | Pattern base _ =>
                  cases aliasFuel with
                  | zero => exact EntailsAt.rfl
                  | succ aliasFuel' =>
                    refine EntailsAt.exist_mono fun _ =>
                      EntailsAt.sep_mono_right (EntailsAt.sep_mono_right ?_)
                    exact evalOwnNoAddr_sendAt κ hsem hcl ih_send ih_sync
                      (.poly base tyApps cArgs trArgs) v aliasFuel' γt₁ γt₂ hstep
                | TypeVar depth vid =>
                  by_cases hd : depth == 0
                  · simp only [hd, ↓reduceIte]
                    cases harg : tyApps[vid]? with
                    | none => exact EntailsAt.rfl
                    | some a =>
                      dsimp only
                      have _hlt : sizeOf a < sizeOf t := by
                        have := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                        rw [ht_eq, TyApp.poly.sizeOf_spec]
                        omega
                      exact evalOwnPlace_sendAt κ hsem hcl ih_send ih_sync
                        a p v aliasFuel γt₁ γt₂ (hstep hd a harg)
                  · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact EntailsAt.rfl
                | TraitType trId assocId extraTys extraConsts extraTrs =>
                  cases aliasFuel with
                  | zero => exact EntailsAt.rfl
                  | succ aliasFuel' =>
                    dsimp only at hstep ⊢
                    cases htrait : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                        trId assocId extraTys extraConsts extraTrs with
                    | none =>
                      simp only [htrait] at hstep ⊢
                      split <;> exact EntailsAt.rfl
                    | some a =>
                      simp only [htrait] at hstep ⊢
                      refine EntailsAt.sep_mono_right ?_
                      exact evalOwnPlace_sendAt κ hsem hcl ih_send ih_sync a p v aliasFuel' γt₁ γt₂ hstep
                | Adt declId tArgs cArgs' trArgs' =>
                  dsimp only
                  unfold AdtSendSyncStep at hstep
                  dsimp only at hstep
                  cases hadt : findAdt? pc.bundle declId with
                  | error _ => exact EntailsAt.rfl
                  | ok adt =>
                    cases hct : resolveConstsAndTraitsLocal T pc.bundle
                        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                        cArgs' trArgs' 63 with
                    | error _ => exact EntailsAt.rfl
                    | ok cr =>
                      rcases cr with ⟨mConsts', rTraits'⟩
                      simp only [hadt, hct] at hstep
                      cases hk : adt.kind with
                      | Alias inner =>
                        simp only [hk] at hstep ⊢
                        cases aliasFuel with
                        | zero => exact EntailsAt.rfl
                        | succ aliasFuel' =>
                          exact evalOwnPlace_sendAt κ hsem hcl ih_send ih_sync
                            (.poly inner (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))
                              mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                            p v aliasFuel' γt₁ γt₂ hstep
                      | _ =>
                        all_goals
                          simp only [hk] at hstep ⊢
                          cases hent : sem.adtEnv declId with
                          | some entry =>
                            simp only [hent] at hstep ⊢
                            cases hasp : spec.adtSpec declId with
                            | none => simp only [hasp] at hstep
                            | some aspec =>
                              simp only [hasp] at hstep
                              cases hsub : TyApp.resolveList? T pc κ
                                  (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))
                                  true 64 with
                              | error _ => exact EntailsAt.rfl
                              | ok rSub =>
                                have hlen := resolveList?_length κ _ true 64 rSub hsub
                                have hcustom := (customAdt_sendSync_aux κ (hsem declId entry aspec hent hasp)
                                  ih_send ih_sync _ rSub hlen mConsts' rty).1 hstep
                                exact hcustom.1 γt₁ γt₂ p v
                          | none =>
                            simp only [hent] at hstep ⊢
                            by_cases hbox : adt.isBox
                            · simp only [hbox, ↓reduceIte] at hstep ⊢
                              cases hi : (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))[0]? with
                              | none => exact EntailsAt.rfl
                              | some innerApp =>
                                cases v with
                                | box p' inner_v =>
                                  refine EntailsAt.exist_mono fun _ => EntailsAt.exist_mono fun _ =>
                                    EntailsAt.exist_mono fun _ => ?_
                                  refine EntailsAt.sep_mono_right (EntailsAt.sep_mono_right
                                    (EntailsAt.sep_mono_right ?_))
                                  exact evalOwnPlace_sendAt κ hsem hcl ih_send ih_sync
                                    innerApp p' inner_v 64 γt₁ γt₂ (hstep innerApp hi)
                                | _ => exact EntailsAt.rfl
                            · simp only [hbox, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
                              by_cases huc : adt.isUnsafeCell
                              · simp only [huc, ↓reduceIte]; exact EntailsAt.rfl
                              · simp only [huc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
                                first
                                | exact EntailsAt.rfl
                                | (rename_i fields
                                   cases rty.ty with
                                   | Tuple sizedFields _ tail =>
                                     cases tail with
                                     | some _ => exact EntailsAt.rfl
                                     | none =>
                                       cases v with
                                       | tuple vs =>
                                         dsimp only
                                         split
                                         · split
                                           · refine EntailsAt.exist_mono fun _ =>
                                               EntailsAt.exist_mono fun _ =>
                                               EntailsAt.sep_mono_right (EntailsAt.sep_mono_left ?_)
                                             refine evalOwnPlaceFieldList_sendAt κ hsem hcl ih_send ih_sync
                                               _ p sizedFields vs 64 γt₁ γt₂ (fun a ha => ?_)
                                             simp only [List.mem_map] at ha
                                             rcases ha with ⟨fid, hfid, rfl⟩
                                             exact hstep fid hfid
                                           · refine EntailsAt.exist_mono fun _ =>
                                               EntailsAt.sep_mono_right (EntailsAt.sep_mono_right
                                                 (EntailsAt.sep_mono_right ?_))
                                             refine evalOwnNoAddrList_sendAt κ hsem hcl ih_send ih_sync
                                               _ vs 64 γt₁ γt₂ (fun a ha => ?_)
                                             simp only [List.mem_map] at ha
                                             rcases ha with ⟨fid, hfid, rfl⟩
                                             exact hstep fid hfid
                                         · exact EntailsAt.rfl
                                       | _ => exact EntailsAt.rfl
                                   | _ => exact EntailsAt.rfl)
                                | (rename_i variants
                                   cases rty.ty with
                                   | Enum vmap _ _ _ _ =>
                                     cases v with
                                     | variant d vs =>
                                       dsimp only
                                       cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
                                       | none => exact EntailsAt.rfl
                                       | some vf =>
                                         rcases vf with ⟨vName, vd, vFields⟩
                                         cases vmap.get d with
                                         | none => exact EntailsAt.rfl
                                         | some var =>
                                           dsimp only
                                           cases var.ty with
                                           | Tuple vSized _ tail =>
                                             cases tail with
                                             | some _ => exact EntailsAt.rfl
                                             | none =>
                                               dsimp only
                                               split
                                               · split
                                                 · refine EntailsAt.exist_mono fun _ =>
                                                     EntailsAt.exist_mono fun _ =>
                                                     EntailsAt.sep_mono_right (EntailsAt.sep_mono_left ?_)
                                                   refine evalOwnPlaceFieldList_sendAt κ hsem hcl ih_send ih_sync
                                                     _ p vSized vs 64 γt₁ γt₂ (fun a ha => ?_)
                                                   simp only [List.mem_map] at ha
                                                   rcases ha with ⟨fid, hfid, rfl⟩
                                                   exact hstep (vName, vd, vFields)
                                                     (list_mem_of_find?_eq_some hvf) fid hfid
                                                 · refine EntailsAt.exist_mono fun _ =>
                                                     EntailsAt.sep_mono_right (EntailsAt.sep_mono_right
                                                       (EntailsAt.sep_mono_right ?_))
                                                   refine evalOwnNoAddrList_sendAt κ hsem hcl ih_send ih_sync
                                                     _ vs 64 γt₁ γt₂ (fun a ha => ?_)
                                                   simp only [List.mem_map] at ha
                                                   rcases ha with ⟨fid, hfid, rfl⟩
                                                   exact hstep (vName, vd, vFields)
                                                     (list_mem_of_find?_eq_some hvf) fid hfid
                                               · exact EntailsAt.rfl
                                           | _ => exact EntailsAt.rfl
                                     | _ => exact EntailsAt.rfl
                                   | _ => exact EntailsAt.rfl)
                | _ => exact EntailsAt.rfl
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; change _ < _; first
          | (simp only [LLBCVal.borrowMut.sizeOf_spec]; omega)
          | (simp only [LLBCVal.box.sizeOf_spec]; omega)
          | (simp only [LLBCVal.array.sizeOf_spec]; omega)
          | (simp only [LLBCVal.tuple.sizeOf_spec]; omega)
          | (simp only [LLBCVal.variant.sizeOf_spec]; omega))
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)

  private theorem evalOwnNoAddrList_sendAt {n : Nat} (κ : InstCtx T GF pc sem)
      {spec : SemCtxSendSyncSpec} (hsem : SemCtxSendSyncWf sem spec)
      {S_send S_sync : TyApp → Prop} (hcl : SendSyncClosed κ spec S_send S_sync)
      (ih_send : ∀ m, m < n → ∀ a, S_send a → IsPredsSendAt m (evalTyAppPreds κ a))
      (ih_sync : ∀ m, m < n → ∀ a, S_sync a → IsPredsSyncAt m (evalTyAppPreds κ a)) :
      ∀ (ts : List TyApp) (vs : List LLBCVal) (aliasFuel : Nat) (γt₁ γt₂ : LLBCThreadId),
        (∀ t ∈ ts, S_send t) →
        EntailsAt n (evalOwnNoAddrList κ (evalTyAppPreds κ) ts γt₁ vs aliasFuel)
          (evalOwnNoAddrList κ (evalTyAppPreds κ) ts γt₂ vs aliasFuel)
    | [], [], _, _, _, _ => by unfold evalOwnNoAddrList; exact EntailsAt.rfl
    | t :: ts, v :: vs, aliasFuel, γt₁, γt₂, hts => by
      unfold evalOwnNoAddrList
      exact EntailsAt.sep_mono
        (evalOwnNoAddr_sendAt κ hsem hcl ih_send ih_sync t v aliasFuel γt₁ γt₂ (hts t (by simp)))
        (evalOwnNoAddrList_sendAt κ hsem hcl ih_send ih_sync ts vs aliasFuel γt₁ γt₂ (fun a ha => hts a (by simp [ha])))
    | _ :: _, [], _, _, _, _ | [], _ :: _, _, _, _, _ => by unfold evalOwnNoAddrList; exact EntailsAt.rfl
  termination_by _ vs aliasFuel _ _ _ => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by all_goals (apply Prod.Lex.left; simp_wf; omega)

  private theorem evalOwnPlaceFieldList_sendAt {n : Nat} (κ : InstCtx T GF pc sem)
      {spec : SemCtxSendSyncSpec} (hsem : SemCtxSendSyncWf sem spec)
      {S_send S_sync : TyApp → Prop} (hcl : SendSyncClosed κ spec S_send S_sync)
      (ih_send : ∀ m, m < n → ∀ a, S_send a → IsPredsSendAt m (evalTyAppPreds κ a))
      (ih_sync : ∀ m, m < n → ∀ a, S_sync a → IsPredsSyncAt m (evalTyAppPreds κ a)) :
      ∀ (ts : List TyApp) (p : MrPlace) (fs : List (Offset × Ty))
        (vs : List LLBCVal) (aliasFuel : Nat) (γt₁ γt₂ : LLBCThreadId), (∀ t ∈ ts, S_send t) →
        EntailsAt n (evalOwnPlaceFieldList κ (evalTyAppPreds κ) ts p fs γt₁ vs aliasFuel)
          (evalOwnPlaceFieldList κ (evalTyAppPreds κ) ts p fs γt₂ vs aliasFuel)
    | [], _, [], [], _, _, _, _ => by unfold evalOwnPlaceFieldList; exact EntailsAt.rfl
    | t :: ts, p, f :: fs, v :: vs, aliasFuel, γt₁, γt₂, hts => by
      unfold evalOwnPlaceFieldList
      exact EntailsAt.sep_mono
        (evalOwnPlace_sendAt κ hsem hcl ih_send ih_sync t (placeOffset p f.1) v aliasFuel γt₁ γt₂ (hts t (by simp)))
        (evalOwnPlaceFieldList_sendAt κ hsem hcl ih_send ih_sync ts p fs vs aliasFuel γt₁ γt₂ (fun a ha => hts a (by simp [ha])))
    | [], _, _ :: _, _, _, _, _, _ | _ :: _, _, [], _, _, _, _, _
    | [], _, [], _ :: _, _, _, _, _ | _ :: _, _, _ :: _, [], _, _, _, _ => by
      unfold evalOwnPlaceFieldList; exact EntailsAt.rfl
  termination_by _ _ _ vs aliasFuel _ _ _ => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by all_goals (apply Prod.Lex.left; simp_wf; omega)

  private theorem evalOwnPlaceArrayElems_sendAt {n : Nat} (κ : InstCtx T GF pc sem)
      {spec : SemCtxSendSyncSpec} (hsem : SemCtxSendSyncWf sem spec)
      {S_send S_sync : TyApp → Prop} (hcl : SendSyncClosed κ spec S_send S_sync)
      (ih_send : ∀ m, m < n → ∀ a, S_send a → IsPredsSendAt m (evalTyAppPreds κ a))
      (ih_sync : ∀ m, m < n → ∀ a, S_sync a → IsPredsSyncAt m (evalTyAppPreds κ a))
      (elemApp : TyApp) (p : MrPlace) (elemSz : Size) :
      ∀ (idx : Nat) (vs : List LLBCVal) (aliasFuel : Nat) (γt₁ γt₂ : LLBCThreadId), S_send elemApp →
        EntailsAt n (evalOwnPlaceArrayElems κ (evalTyAppPreds κ) elemApp p elemSz idx γt₁ vs aliasFuel)
          (evalOwnPlaceArrayElems κ (evalTyAppPreds κ) elemApp p elemSz idx γt₂ vs aliasFuel)
    | _, [], _, _, _, _ => by unfold evalOwnPlaceArrayElems; exact EntailsAt.rfl
    | idx, v :: vs, aliasFuel, γt₁, γt₂, h => by
      unfold evalOwnPlaceArrayElems
      exact EntailsAt.sep_mono
        (evalOwnPlace_sendAt κ hsem hcl ih_send ih_sync elemApp (placeOffset p ⟨idx * elemSz.raw⟩) v aliasFuel γt₁ γt₂ h)
        (evalOwnPlaceArrayElems_sendAt κ hsem hcl ih_send ih_sync elemApp p elemSz (idx + 1) vs aliasFuel γt₁ γt₂ h)
  termination_by _ vs aliasFuel _ _ _ => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by all_goals (apply Prod.Lex.left; simp_wf; omega)
end

mutual
  private theorem evalShrPlace_syncAt {n : Nat} (κ : InstCtx T GF pc sem)
      {spec : SemCtxSendSyncSpec} (hsem : SemCtxSendSyncWf sem spec)
      {S_send S_sync : TyApp → Prop} (hcl : SendSyncClosed κ spec S_send S_sync)
      (ih_send : ∀ m, m < n → ∀ a, S_send a → IsPredsSendAt m (evalTyAppPreds κ a))
      (ih_sync : ∀ m, m < n → ∀ a, S_sync a → IsPredsSyncAt m (evalTyAppPreds κ a))
      (t : TyApp) (q : Qp) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat)
      (γt₁ γt₂ : LLBCThreadId) (ht : S_sync t) :
      EntailsAt n
        (evalShrPlace κ (evalTyAppPreds κ) t γt₁ q p v aliasFuel)
        (evalShrPlace κ (evalTyAppPreds κ) t γt₂ q p v aliasFuel) := by
    have hstep := hcl.2 t ht
    cases ht_eq : t with
    | base i =>
      rw [ht_eq] at hstep
      unfold evalShrPlace
      unfold TyAppSyncStep at hstep
      cases hi : κ.tyArgs[i]? with
      | none => exact EntailsAt.rfl
      | some I => exact EntailsAt.of_entails (hstep I hi γt₁ γt₂ q p v)
    | assoc c a =>
      rw [ht_eq] at hstep
      unfold evalShrPlace
      unfold TyAppSyncStep at hstep
      cases ha : κ.traitArgs[c]?.bind (·.assocSem a) with
      | none => exact EntailsAt.rfl
      | some I => exact EntailsAt.of_entails (hstep I ha γt₁ γt₂ q p v)
    | stripTrees inner =>
      rw [ht_eq] at hstep
      unfold evalShrPlace
      unfold TyAppSyncStep at hstep
      have _hlt : sizeOf inner < sizeOf t := by
        rw [ht_eq, TyApp.stripTrees.sizeOf_spec]
        omega
      exact evalShrPlace_syncAt κ hsem hcl ih_send ih_sync inner q p v aliasFuel γt₁ γt₂ hstep
    | poly id tyApps cArgs trArgs =>
      rw [ht_eq] at hstep
      unfold evalShrPlace
      unfold TyAppSyncStep at hstep
      cases hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
      | error _ => exact EntailsAt.rfl
      | ok rty =>
        cases hrl : TyApp.resolveList? T pc κ tyApps true 64 with
        | error _ => exact EntailsAt.rfl
        | ok rTys =>
          cases htrs : TyApp.resolveTraitArgs? T pc κ trArgs with
          | error _ => exact EntailsAt.rfl
          | ok rTrs =>
            cases hgp : getPolyTy? pc.bundle id with
            | error _ => exact EntailsAt.rfl
            | ok pty =>
              simp only [hres, hrl, htrs, hgp] at hstep ⊢
              cases pty with
              | Ref rk inner =>
                cases rk with
                | Immutable => exact EntailsAt.rfl
                | Mutable =>
                  cases v with
                  | borrowMut ℓ v_in =>
                    refine EntailsAt.exist_mono fun p' =>
                      EntailsAt.sep_mono_right (EntailsAt.sep_mono_right ?_)
                    exact evalShrPlace_syncAt κ hsem hcl ih_send ih_sync
                      (.poly inner tyApps cArgs trArgs) q p' v_in 64 γt₁ γt₂ hstep
                  | _ => exact EntailsAt.rfl
              | Box inner _ =>
                cases v with
                | box p' inner_v =>
                  refine EntailsAt.exist_mono fun _ => EntailsAt.exist_mono fun _ =>
                    EntailsAt.exist_mono fun _ => ?_
                  refine EntailsAt.sep_mono_right (EntailsAt.sep_mono_right
                    (EntailsAt.sep_mono_right (EntailsAt.sep_mono_right ?_)))
                  exact evalShrPlace_syncAt κ hsem hcl ih_send ih_sync
                    (.poly inner tyApps cArgs trArgs) q p' inner_v 64 γt₁ γt₂ hstep
                | _ => exact EntailsAt.rfl
              | Array elem _ =>
                cases rty.ty with
                | Array mElem mCount =>
                  cases v with
                  | array vs =>
                    dsimp only
                    cases mElem.layout? T with
                    | none => exact EntailsAt.rfl
                    | some lay =>
                      cases lay with
                      | Sized elemSz _ =>
                        dsimp only
                        by_cases hlen : (vs.length == mCount.toNat)
                        · simp only [hlen, ↓reduceIte]
                          refine EntailsAt.exist_mono fun _ => EntailsAt.exist_mono fun _ =>
                            EntailsAt.sep_mono_right ?_
                          exact evalShrPlaceArrayElems_syncAt κ hsem hcl ih_send ih_sync
                            (.poly elem tyApps cArgs trArgs) q p elemSz 0 vs 64 γt₁ γt₂ hstep
                        · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact EntailsAt.rfl
                      | _ => exact EntailsAt.rfl
                  | _ => exact EntailsAt.rfl
                | _ => exact EntailsAt.rfl
              | Pattern _ _ =>
                cases aliasFuel <;> exact EntailsAt.rfl
              | TypeVar depth vid =>
                by_cases hd : depth == 0
                · simp only [hd, ↓reduceIte]
                  cases harg : tyApps[vid]? with
                  | none => exact EntailsAt.rfl
                  | some a =>
                    dsimp only
                    have _hlt : sizeOf a < sizeOf t := by
                      have := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                      rw [ht_eq, TyApp.poly.sizeOf_spec]
                      omega
                    exact evalShrPlace_syncAt κ hsem hcl ih_send ih_sync
                      a q p v aliasFuel γt₁ γt₂ (hstep hd a harg)
                · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact EntailsAt.rfl
              | TraitType trId assocId extraTys extraConsts extraTrs =>
                cases aliasFuel with
                | zero => exact EntailsAt.rfl
                | succ aliasFuel' =>
                  dsimp only at hstep ⊢
                  cases htrait : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                      trId assocId extraTys extraConsts extraTrs with
                  | none =>
                    simp only [htrait] at hstep ⊢
                    split <;> exact EntailsAt.rfl
                  | some a =>
                    simp only [htrait] at hstep ⊢
                    refine EntailsAt.sep_mono_right ?_
                    exact evalShrPlace_syncAt κ hsem hcl ih_send ih_sync a q p v aliasFuel' γt₁ γt₂ hstep
              | Adt declId tArgs cArgs' trArgs' =>
                dsimp only
                unfold AdtSendSyncStep at hstep
                dsimp only at hstep
                cases hadt : findAdt? pc.bundle declId with
                | error _ => exact EntailsAt.rfl
                | ok adt =>
                  cases hct : resolveConstsAndTraitsLocal T pc.bundle
                      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                      cArgs' trArgs' 63 with
                  | error _ => exact EntailsAt.rfl
                  | ok cr =>
                    rcases cr with ⟨mConsts', rTraits'⟩
                    simp only [hadt, hct] at hstep
                    cases hk : adt.kind with
                    | Alias inner =>
                      simp only [hk] at hstep ⊢
                      cases aliasFuel with
                      | zero => exact EntailsAt.rfl
                      | succ aliasFuel' =>
                        exact evalShrPlace_syncAt κ hsem hcl ih_send ih_sync
                          (.poly inner (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))
                            mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                          q p v aliasFuel' γt₁ γt₂ hstep
                    | _ =>
                      all_goals
                        simp only [hk] at hstep ⊢
                        cases hent : sem.adtEnv declId with
                        | some entry =>
                          simp only [hent] at hstep ⊢
                          cases hasp : spec.adtSpec declId with
                          | none => simp only [hasp] at hstep
                          | some aspec =>
                            simp only [hasp] at hstep
                            cases hsub : TyApp.resolveList? T pc κ
                                (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))
                                true 64 with
                            | error _ => exact EntailsAt.rfl
                            | ok rSub =>
                              have hlen := resolveList?_length κ _ true 64 rSub hsub
                              have hcustom := (customAdt_sendSync_aux κ (hsem declId entry aspec hent hasp)
                                ih_send ih_sync _ rSub hlen mConsts' rty).2 hstep
                              exact hcustom γt₁ γt₂ q p v
                        | none =>
                          simp only [hent] at hstep ⊢
                          by_cases hbox : adt.isBox
                          · simp only [hbox, ↓reduceIte] at hstep ⊢
                            cases hi : (tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs))[0]? with
                            | none => exact EntailsAt.rfl
                            | some innerApp =>
                              cases v with
                              | box p' inner_v =>
                                refine EntailsAt.exist_mono fun _ => EntailsAt.exist_mono fun _ =>
                                  EntailsAt.exist_mono fun _ => ?_
                                refine EntailsAt.sep_mono_right (EntailsAt.sep_mono_right
                                  (EntailsAt.sep_mono_right (EntailsAt.sep_mono_right ?_)))
                                exact evalShrPlace_syncAt κ hsem hcl ih_send ih_sync
                                  innerApp q p' inner_v 64 γt₁ γt₂ (hstep innerApp hi)
                              | _ => exact EntailsAt.rfl
                          · simp only [hbox, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
                            by_cases huc : adt.isUnsafeCell
                            · simp only [huc, ↓reduceIte]; exact EntailsAt.rfl
                            · simp only [huc, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
                              first
                              | exact EntailsAt.rfl
                              | (rename_i fields
                                 cases rty.ty with
                                 | Tuple sizedFields _ tail =>
                                   cases tail with
                                   | some _ => exact EntailsAt.rfl
                                   | none =>
                                     cases v with
                                     | tuple vs =>
                                       dsimp only
                                       split
                                       · split
                                         · refine EntailsAt.exist_mono fun _ =>
                                             EntailsAt.exist_mono fun _ =>
                                             EntailsAt.sep_mono_right (EntailsAt.sep_mono_left ?_)
                                           refine evalShrPlaceFieldList_syncAt κ hsem hcl ih_send ih_sync
                                             _ q p sizedFields vs 64 γt₁ γt₂ (fun a ha => ?_)
                                           simp only [List.mem_map] at ha
                                           rcases ha with ⟨fid, hfid, rfl⟩
                                           exact hstep fid hfid
                                         · exact EntailsAt.rfl
                                       · exact EntailsAt.rfl
                                     | _ => exact EntailsAt.rfl
                                 | _ => exact EntailsAt.rfl)
                              | (rename_i variants
                                 cases rty.ty with
                                 | Enum vmap _ _ _ _ =>
                                   cases v with
                                   | variant d vs =>
                                     dsimp only
                                     cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
                                     | none => exact EntailsAt.rfl
                                     | some vf =>
                                       rcases vf with ⟨vName, vd, vFields⟩
                                       cases vmap.get d with
                                       | none => exact EntailsAt.rfl
                                       | some var =>
                                         dsimp only
                                         cases var.ty with
                                         | Tuple vSized _ tail =>
                                           cases tail with
                                           | some _ => exact EntailsAt.rfl
                                           | none =>
                                             dsimp only
                                             split
                                             · split
                                               · refine EntailsAt.exist_mono fun _ =>
                                                   EntailsAt.exist_mono fun _ =>
                                                   EntailsAt.sep_mono_right (EntailsAt.sep_mono_left ?_)
                                                 refine evalShrPlaceFieldList_syncAt κ hsem hcl ih_send ih_sync
                                                   _ q p vSized vs 64 γt₁ γt₂ (fun a ha => ?_)
                                                 simp only [List.mem_map] at ha
                                                 rcases ha with ⟨fid, hfid, rfl⟩
                                                 exact hstep (vName, vd, vFields)
                                                   (list_mem_of_find?_eq_some hvf) fid hfid
                                               · exact EntailsAt.rfl
                                             · exact EntailsAt.rfl
                                         | _ => exact EntailsAt.rfl
                                   | _ => exact EntailsAt.rfl
                                 | _ => exact EntailsAt.rfl)
              | _ => exact EntailsAt.rfl
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; change _ < _; first
          | (simp only [LLBCVal.borrowMut.sizeOf_spec]; omega)
          | (simp only [LLBCVal.box.sizeOf_spec]; omega)
          | (simp only [LLBCVal.array.sizeOf_spec]; omega)
          | (simp only [LLBCVal.tuple.sizeOf_spec]; omega)
          | (simp only [LLBCVal.variant.sizeOf_spec]; omega))
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)

  private theorem evalShrPlaceFieldList_syncAt {n : Nat} (κ : InstCtx T GF pc sem)
      {spec : SemCtxSendSyncSpec} (hsem : SemCtxSendSyncWf sem spec)
      {S_send S_sync : TyApp → Prop} (hcl : SendSyncClosed κ spec S_send S_sync)
      (ih_send : ∀ m, m < n → ∀ a, S_send a → IsPredsSendAt m (evalTyAppPreds κ a))
      (ih_sync : ∀ m, m < n → ∀ a, S_sync a → IsPredsSyncAt m (evalTyAppPreds κ a)) :
      ∀ (ts : List TyApp) (q : Qp) (p : MrPlace) (fs : List (Offset × Ty))
        (vs : List LLBCVal) (aliasFuel : Nat) (γt₁ γt₂ : LLBCThreadId), (∀ t ∈ ts, S_sync t) →
        EntailsAt n (evalShrPlaceFieldList κ (evalTyAppPreds κ) ts q p fs γt₁ vs aliasFuel)
          (evalShrPlaceFieldList κ (evalTyAppPreds κ) ts q p fs γt₂ vs aliasFuel)
    | [], _, _, [], [], _, _, _, _ => by unfold evalShrPlaceFieldList; exact EntailsAt.rfl
    | t :: ts, q, p, f :: fs, v :: vs, aliasFuel, γt₁, γt₂, hts => by
      unfold evalShrPlaceFieldList
      exact EntailsAt.sep_mono
        (evalShrPlace_syncAt κ hsem hcl ih_send ih_sync t q (placeOffset p f.1) v aliasFuel γt₁ γt₂ (hts t (by simp)))
        (evalShrPlaceFieldList_syncAt κ hsem hcl ih_send ih_sync ts q p fs vs aliasFuel γt₁ γt₂ (fun a ha => hts a (by simp [ha])))
    | [], _, _, _ :: _, _, _, _, _, _ | _ :: _, _, _, [], _, _, _, _, _
    | [], _, _, [], _ :: _, _, _, _, _ | _ :: _, _, _, _ :: _, [], _, _, _, _ => by
      unfold evalShrPlaceFieldList; exact EntailsAt.rfl
  termination_by _ _ _ _ vs aliasFuel _ _ _ => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by all_goals (apply Prod.Lex.left; simp_wf; omega)

  private theorem evalShrPlaceArrayElems_syncAt {n : Nat} (κ : InstCtx T GF pc sem)
      {spec : SemCtxSendSyncSpec} (hsem : SemCtxSendSyncWf sem spec)
      {S_send S_sync : TyApp → Prop} (hcl : SendSyncClosed κ spec S_send S_sync)
      (ih_send : ∀ m, m < n → ∀ a, S_send a → IsPredsSendAt m (evalTyAppPreds κ a))
      (ih_sync : ∀ m, m < n → ∀ a, S_sync a → IsPredsSyncAt m (evalTyAppPreds κ a))
      (elemApp : TyApp) (q : Qp) (p : MrPlace) (elemSz : Size) :
      ∀ (idx : Nat) (vs : List LLBCVal) (aliasFuel : Nat) (γt₁ γt₂ : LLBCThreadId), S_sync elemApp →
        EntailsAt n (evalShrPlaceArrayElems κ (evalTyAppPreds κ) elemApp q p elemSz idx γt₁ vs aliasFuel)
          (evalShrPlaceArrayElems κ (evalTyAppPreds κ) elemApp q p elemSz idx γt₂ vs aliasFuel)
    | _, [], _, _, _, _ => by unfold evalShrPlaceArrayElems; exact EntailsAt.rfl
    | idx, v :: vs, aliasFuel, γt₁, γt₂, h => by
      unfold evalShrPlaceArrayElems
      exact EntailsAt.sep_mono
        (evalShrPlace_syncAt κ hsem hcl ih_send ih_sync elemApp q (placeOffset p ⟨idx * elemSz.raw⟩) v aliasFuel γt₁ γt₂ h)
        (evalShrPlaceArrayElems_syncAt κ hsem hcl ih_send ih_sync elemApp q p elemSz (idx + 1) vs aliasFuel γt₁ γt₂ h)
  termination_by _ vs aliasFuel _ _ _ => (sizeOf vs, aliasFuel, 0, 2)
  decreasing_by all_goals (apply Prod.Lex.left; simp_wf; omega)
end

private theorem evalTyAppPreds_sendSyncAt (κ : InstCtx T GF pc sem)
    {spec : SemCtxSendSyncSpec} (hsem : SemCtxSendSyncWf sem spec)
    {S_send S_sync : TyApp → Prop} (hcl : SendSyncClosed κ spec S_send S_sync) :
    ∀ n : Nat,
      (∀ t, S_send t → IsPredsSendAt n (evalTyAppPreds κ t)) ∧
      (∀ t, S_sync t → IsPredsSyncAt n (evalTyAppPreds κ t)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have ih_send : ∀ m, m < n → ∀ a, S_send a → IsPredsSendAt m (evalTyAppPreds κ a) :=
      fun m hm => (ih m hm).1
    have ih_sync : ∀ m, m < n → ∀ a, S_sync a → IsPredsSyncAt m (evalTyAppPreds κ a) :=
      fun m hm => (ih m hm).2
    refine ⟨?_, ?_⟩
    · intro t ht
      refine ⟨fun γt₁ γt₂ p v => ?_, fun γt₁ γt₂ v => ?_⟩
      · rw [evalTyAppPreds_ownPlace, evalTyAppPreds_ownPlace]
        exact evalOwnPlace_sendAt κ hsem hcl ih_send ih_sync t p v 64 γt₁ γt₂ ht
      · rw [evalTyAppPreds_ownNoAddr, evalTyAppPreds_ownNoAddr]
        exact evalOwnNoAddr_sendAt κ hsem hcl ih_send ih_sync t v 64 γt₁ γt₂ ht
    · intro t ht γt₁ γt₂ q p v
      rw [evalTyAppPreds_shrPlace, evalTyAppPreds_shrPlace]
      exact evalShrPlace_syncAt κ hsem hcl ih_send ih_sync t q p v 64 γt₁ γt₂ ht

/-- Main conditional `Send` soundness theorem for `evalTyAppPreds κ t`. -/
theorem evalTyAppPreds_send (κ : InstCtx T GF pc sem)
    {spec : SemCtxSendSyncSpec} (hsem : SemCtxSendSyncWf sem spec) {t : TyApp}
    (ht : TyAppSend κ spec t) :
    IsPredsSend (evalTyAppPreds κ t) := by
  rcases ht with ⟨S_send, S_sync, hcl, hst⟩
  exact isPredsSend_iff_forall_at.mpr fun n =>
    (evalTyAppPreds_sendSyncAt κ hsem hcl n).1 t hst

/-- Main conditional `Sync` soundness theorem for `evalTyAppPreds κ t`. -/
theorem evalTyAppPreds_sync (κ : InstCtx T GF pc sem)
    {spec : SemCtxSendSyncSpec} (hsem : SemCtxSendSyncWf sem spec) {t : TyApp}
    (ht : TyAppSync κ spec t) :
    IsPredsSync (evalTyAppPreds κ t) := by
  rcases ht with ⟨S_send, S_sync, hcl, hst⟩
  exact isPredsSync_iff_forall_at.mpr fun n =>
    (evalTyAppPreds_sendSyncAt κ hsem hcl n).2 t hst

/-! ### Direct Single-Constructor & `PolyTyId` Theorems -/

private theorem ownValPlace_outer_send (κ : InstCtx T GF pc sem)
    (γt₁ γt₂ : LLBCThreadId) (p : MrPlace) (pty : PolyTyId) (v : LLBCVal)
    (hv : v = .bot ∨ (∃ ℓ, v = .loanMut ℓ) ∨ (∃ ℓ s, v = .loanShr ℓ s)) :
    ownValPlace κ γt₁ p pty v ⊢@{IProp GF} ownValPlace κ γt₂ p pty v := by
  unfold ownValPlace TyApp.ofPoly
  rw [evalTyAppPreds_ownPlace, evalTyAppPreds_ownPlace]
  unfold evalOwnPlace
  cases TyApp.resolve? T pc κ (.poly pty ((List.range κ.tyArgs.length).map .base)
      κ.constArgs ((List.range κ.traitArgs.length).map .clause)) false 64 with
  | error _ => exact BIBase.Entails.rfl
  | ok _ =>
    cases TyApp.resolveList? T pc κ ((List.range κ.tyArgs.length).map .base) true 64 with
    | error _ => exact BIBase.Entails.rfl
    | ok _ =>
      cases TyApp.resolveTraitArgs? T pc κ ((List.range κ.traitArgs.length).map .clause) with
      | error _ => exact BIBase.Entails.rfl
      | ok _ =>
        cases getPolyTy? pc.bundle pty with
        | error _ => exact BIBase.Entails.rfl
        | ok _ =>
          rcases hv with rfl | ⟨ℓ, rfl⟩ | ⟨ℓ, s, rfl⟩ <;> exact BIBase.Entails.rfl

/-- `.bot` (`ownValPlace`) is unconditionally thread-independent. -/
theorem ownValPlace_bot_send (κ : InstCtx T GF pc sem)
    (γt₁ γt₂ : LLBCThreadId) (p : MrPlace) (pty : PolyTyId) :
    ownValPlace κ γt₁ p pty .bot ⊢@{IProp GF} ownValPlace κ γt₂ p pty .bot :=
  ownValPlace_outer_send κ γt₁ γt₂ p pty .bot (Or.inl rfl)

/-- `.loanMut ℓ` (`ownValPlace`) is unconditionally thread-independent. -/
theorem ownValPlace_loanMut_send (κ : InstCtx T GF pc sem)
    (γt₁ γt₂ : LLBCThreadId) (p : MrPlace) (pty : PolyTyId) (ℓ : Loan) :
    ownValPlace κ γt₁ p pty (.loanMut ℓ) ⊢@{IProp GF}
      ownValPlace κ γt₂ p pty (.loanMut ℓ) :=
  ownValPlace_outer_send κ γt₁ γt₂ p pty (.loanMut ℓ) (Or.inr (Or.inl ⟨ℓ, rfl⟩))

/-- `.loanShr ℓ snap` (`ownValPlace`) is unconditionally thread-independent. -/
theorem ownValPlace_loanShr_send (κ : InstCtx T GF pc sem)
    (γt₁ γt₂ : LLBCThreadId) (p : MrPlace) (pty : PolyTyId) (ℓ : Loan) (snap : LLBCVal) :
    ownValPlace κ γt₁ p pty (.loanShr ℓ snap) ⊢@{IProp GF}
      ownValPlace κ γt₂ p pty (.loanShr ℓ snap) :=
  ownValPlace_outer_send κ γt₁ γt₂ p pty (.loanShr ℓ snap) (Or.inr (Or.inr ⟨ℓ, snap, rfl⟩))

/-- Conditional cross-thread transport for `ownValPlace` via `TyAppSend`. -/
theorem ownValPlace_send (κ : InstCtx T GF pc sem)
    {spec : SemCtxSendSyncSpec} (hsem : SemCtxSendSyncWf sem spec)
    {pty : PolyTyId} (hs : TyAppSend κ spec (TyApp.ofPoly κ pty))
    (γt₁ γt₂ : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    ownValPlace κ γt₁ p pty v ⊢@{IProp GF} ownValPlace κ γt₂ p pty v :=
  (evalTyAppPreds_send κ hsem hs).1 γt₁ γt₂ p v

/-- Conditional cross-thread transport for `ownValNoAddr` via `TyAppSend`. -/
theorem ownValNoAddr_send (κ : InstCtx T GF pc sem)
    {spec : SemCtxSendSyncSpec} (hsem : SemCtxSendSyncWf sem spec)
    {pty : PolyTyId} (hs : TyAppSend κ spec (TyApp.ofPoly κ pty))
    (γt₁ γt₂ : LLBCThreadId) (v : LLBCVal) :
    ownValNoAddr κ γt₁ pty v ⊢@{IProp GF} ownValNoAddr κ γt₂ pty v :=
  (evalTyAppPreds_send κ hsem hs).2 γt₁ γt₂ v

/-- Conditional cross-thread transport for `shrValPlace` via `TyAppSync`. -/
theorem shrValPlace_sync (κ : InstCtx T GF pc sem)
    {spec : SemCtxSendSyncSpec} (hsem : SemCtxSendSyncWf sem spec)
    {pty : PolyTyId} (hy : TyAppSync κ spec (TyApp.ofPoly κ pty))
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    shrValPlace κ γt₁ q p pty v ⊢@{IProp GF} shrValPlace κ γt₂ q p pty v :=
  evalTyAppPreds_sync κ hsem hy γt₁ γt₂ q p v

/-- Direct predicate-level `Send` for `.Ref .Mutable inner` from `IsPredsSend` of `inner`. -/
theorem evalTyAppPreds_refMut_send (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (hinner : IsPredsSend (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs))) :
    IsPredsSend (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)) := by
  refine ⟨fun γt₁ γt₂ p v => ?_, fun γt₁ γt₂ v => ?_⟩
  · rw [evalTyAppPreds_ownPlace, evalTyAppPreds_ownPlace]
    unfold evalOwnPlace
    cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
    | error _ => exact BIBase.Entails.rfl
    | ok rty =>
      cases TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => exact BIBase.Entails.rfl
      | ok _ =>
        cases TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => exact BIBase.Entails.rfl
        | ok _ =>
          simp only [hgp]
          split
          · exact BIBase.Entails.rfl
          · cases v with
            | borrowMut ℓ v_in =>
              refine exists_mono fun p' => sep_mono BIBase.Entails.rfl (sep_mono BIBase.Entails.rfl ?_)
              rw [← evalTyAppPreds_ownPlace, ← evalTyAppPreds_ownPlace]
              exact hinner.1 γt₁ γt₂ p' v_in
            | _ => exact BIBase.Entails.rfl
  · rw [evalTyAppPreds_ownNoAddr, evalTyAppPreds_ownNoAddr]
    unfold evalOwnNoAddr
    cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
    | error _ => exact BIBase.Entails.rfl
    | ok rty =>
      cases TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => exact BIBase.Entails.rfl
      | ok _ =>
        cases TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => exact BIBase.Entails.rfl
        | ok _ =>
          simp only [hgp]
          split
          · exact BIBase.Entails.rfl
          · cases v with
            | borrowMut ℓ v_in =>
              refine exists_mono fun p' => sep_mono BIBase.Entails.rfl ?_
              rw [← evalTyAppPreds_ownPlace, ← evalTyAppPreds_ownPlace]
              exact hinner.1 γt₁ γt₂ p' v_in
            | _ => exact BIBase.Entails.rfl

/-- Direct predicate-level `Sync` for `.Ref .Mutable inner` from `IsPredsSync` of `inner`. -/
theorem evalTyAppPreds_refMut_sync (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (hinner : IsPredsSync (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs))) :
    IsPredsSync (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)) := by
  intro γt₁ γt₂ q p v
  rw [evalTyAppPreds_shrPlace, evalTyAppPreds_shrPlace]
  unfold evalShrPlace
  cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
  | error _ => exact BIBase.Entails.rfl
  | ok rty =>
    cases TyApp.resolveList? T pc κ tyApps true 64 with
    | error _ => exact BIBase.Entails.rfl
    | ok _ =>
      cases TyApp.resolveTraitArgs? T pc κ trArgs with
      | error _ => exact BIBase.Entails.rfl
      | ok _ =>
        simp only [hgp]
        cases v with
        | borrowMut ℓ v_in =>
          refine exists_mono fun p' => sep_mono BIBase.Entails.rfl (sep_mono BIBase.Entails.rfl ?_)
          rw [← evalTyAppPreds_shrPlace, ← evalTyAppPreds_shrPlace]
          exact hinner γt₁ γt₂ q p' v_in
        | _ => exact BIBase.Entails.rfl

/-- Direct predicate-level `Send` for `.Ref .Immutable inner` (unconditionally `Send`). -/
theorem evalTyAppPreds_refShr_send (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Immutable inner)) :
    IsPredsSend (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)) := by
  refine ⟨fun γt₁ γt₂ p v => ?_, fun γt₁ γt₂ v => ?_⟩
  · rw [evalTyAppPreds_ownPlace, evalTyAppPreds_ownPlace]
    unfold evalOwnPlace
    cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
    | error _ => exact BIBase.Entails.rfl
    | ok _ =>
      cases TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => exact BIBase.Entails.rfl
      | ok _ =>
        cases TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => exact BIBase.Entails.rfl
        | ok _ => simp only [hgp]; split <;> exact BIBase.Entails.rfl
  · rw [evalTyAppPreds_ownNoAddr, evalTyAppPreds_ownNoAddr]
    unfold evalOwnNoAddr
    cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
    | error _ => exact BIBase.Entails.rfl
    | ok _ =>
      cases TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => exact BIBase.Entails.rfl
      | ok _ =>
        cases TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => exact BIBase.Entails.rfl
        | ok _ => simp only [hgp]; split <;> exact BIBase.Entails.rfl

/-- Direct predicate-level `Sync` for `.Ref .Immutable inner` (unconditionally `Sync` at place level). -/
theorem evalTyAppPreds_refShr_sync (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Immutable inner)) :
    IsPredsSync (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)) := by
  intro γt₁ γt₂ q p v
  rw [evalTyAppPreds_shrPlace, evalTyAppPreds_shrPlace]
  unfold evalShrPlace
  cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
  | error _ => exact BIBase.Entails.rfl
  | ok _ =>
    cases TyApp.resolveList? T pc κ tyApps true 64 with
    | error _ => exact BIBase.Entails.rfl
    | ok _ =>
      cases TyApp.resolveTraitArgs? T pc κ trArgs with
      | error _ => exact BIBase.Entails.rfl
      | ok _ => simp only [hgp]; exact BIBase.Entails.rfl

/-- Direct predicate-level `Send` for `.Box inner alloc` from `IsPredsSend` of `inner`. -/
theorem evalTyAppPreds_box_send (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId} {alloc : Option PolyTyId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc))
    (hinner : IsPredsSend (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs))) :
    IsPredsSend (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)) := by
  refine ⟨fun γt₁ γt₂ p v => ?_, fun γt₁ γt₂ v => ?_⟩
  · rw [evalTyAppPreds_ownPlace, evalTyAppPreds_ownPlace]
    unfold evalOwnPlace
    cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
    | error _ => exact BIBase.Entails.rfl
    | ok _ =>
      cases TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => exact BIBase.Entails.rfl
      | ok _ =>
        cases TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => exact BIBase.Entails.rfl
        | ok _ =>
          simp only [hgp]
          split
          · exact BIBase.Entails.rfl
          · cases v with
            | box p' inner_v =>
              refine exists_mono fun _ => exists_mono fun _ => exists_mono fun _ => ?_
              refine sep_mono BIBase.Entails.rfl (sep_mono BIBase.Entails.rfl
                (sep_mono BIBase.Entails.rfl ?_))
              rw [← evalTyAppPreds_ownPlace, ← evalTyAppPreds_ownPlace]
              exact hinner.1 γt₁ γt₂ p' inner_v
            | _ => exact BIBase.Entails.rfl
  · rw [evalTyAppPreds_ownNoAddr, evalTyAppPreds_ownNoAddr]
    unfold evalOwnNoAddr
    cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
    | error _ => exact BIBase.Entails.rfl
    | ok _ =>
      cases TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => exact BIBase.Entails.rfl
      | ok _ =>
        cases TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => exact BIBase.Entails.rfl
        | ok _ =>
          simp only [hgp]
          split
          · exact BIBase.Entails.rfl
          · cases v with
            | box p' inner_v =>
              refine exists_mono fun _ => exists_mono fun _ => exists_mono fun _ => ?_
              refine sep_mono BIBase.Entails.rfl (sep_mono BIBase.Entails.rfl ?_)
              rw [← evalTyAppPreds_ownPlace, ← evalTyAppPreds_ownPlace]
              exact hinner.1 γt₁ γt₂ p' inner_v
            | _ => exact BIBase.Entails.rfl

/-- Direct predicate-level `Sync` for `.Box inner alloc` from `IsPredsSync` of `inner`. -/
theorem evalTyAppPreds_box_sync (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId} {alloc : Option PolyTyId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc))
    (hy : IsPredsSync (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs))) :
    IsPredsSync (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)) := by
  intro γt₁ γt₂ q p v
  rw [evalTyAppPreds_shrPlace, evalTyAppPreds_shrPlace]
  unfold evalShrPlace
  cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
  | error _ => exact BIBase.Entails.rfl
  | ok _ =>
    cases TyApp.resolveList? T pc κ tyApps true 64 with
    | error _ => exact BIBase.Entails.rfl
    | ok _ =>
      cases TyApp.resolveTraitArgs? T pc κ trArgs with
      | error _ => exact BIBase.Entails.rfl
      | ok _ =>
        simp only [hgp]
        cases v with
        | box p' inner_v =>
          refine exists_mono fun _ => exists_mono fun _ => exists_mono fun _ => ?_
          refine sep_mono BIBase.Entails.rfl (sep_mono BIBase.Entails.rfl
            (sep_mono BIBase.Entails.rfl (sep_mono BIBase.Entails.rfl ?_)))
          rw [← evalTyAppPreds_shrPlace, ← evalTyAppPreds_shrPlace]
          exact hy γt₁ γt₂ q p' inner_v
        | _ => exact BIBase.Entails.rfl

end TyAppSendSync

/-! ## Section 3: Cross-Thread Transport for Detached Loan Tokens -/

section DetachedLoanTransport

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Transfer a detached mutable loan token `loanMutAppTok` across threads when `t` is `Send`. -/
theorem loanMutAppTok_send (κ : InstCtx T GF pc sem)
    (γt₁ γt₂ : LLBCThreadId) (ℓ : Loan) (t : TyApp) (v : LLBCVal)
    (hs : IsPredsSend (evalTyAppPreds κ t)) :
    loanMutAppTok κ γt₁ ℓ t v ⊢@{IProp GF} loanMutAppTok κ γt₂ ℓ t v := by
  unfold loanMutAppTok
  exact exists_mono fun p => sep_mono BIBase.Entails.rfl (hs.1 γt₁ γt₂ p v)

/-- Bi-entailment variant of `loanMutAppTok_send`. -/
theorem loanMutAppTok_iff (κ : InstCtx T GF pc sem)
    (γt₁ γt₂ : LLBCThreadId) (ℓ : Loan) (t : TyApp) (v : LLBCVal)
    (hs : IsPredsSend (evalTyAppPreds κ t)) :
    loanMutAppTok κ γt₁ ℓ t v ⊣⊢@{IProp GF} loanMutAppTok κ γt₂ ℓ t v :=
  ⟨loanMutAppTok_send κ γt₁ γt₂ ℓ t v hs, loanMutAppTok_send κ γt₂ γt₁ ℓ t v hs⟩

/-- Transfer a detached mutable loan token `ℓ ↦mut[κ, γt, pty] v` across threads when `pty` is `Send`. -/
theorem loanMutTok_send (κ : InstCtx T GF pc sem)
    (γt₁ γt₂ : LLBCThreadId) (ℓ : Loan) (pty : PolyTyId) (v : LLBCVal)
    (hs : IsPredsSend (evalTyAppPreds κ (TyApp.ofPoly κ pty))) :
    (ℓ ↦mut[κ, γt₁, pty] v) ⊢@{IProp GF} (ℓ ↦mut[κ, γt₂, pty] v) :=
  loanMutAppTok_send κ γt₁ γt₂ ℓ (TyApp.ofPoly κ pty) v hs

/-- Bi-entailment variant of `loanMutTok_send`. -/
theorem loanMutTok_iff (κ : InstCtx T GF pc sem)
    (γt₁ γt₂ : LLBCThreadId) (ℓ : Loan) (pty : PolyTyId) (v : LLBCVal)
    (hs : IsPredsSend (evalTyAppPreds κ (TyApp.ofPoly κ pty))) :
    (ℓ ↦mut[κ, γt₁, pty] v) ⊣⊢@{IProp GF} (ℓ ↦mut[κ, γt₂, pty] v) :=
  loanMutAppTok_iff κ γt₁ γt₂ ℓ (TyApp.ofPoly κ pty) v hs

/-- Transfer a detached shared loan token `loanShrAppTok` across threads when the pointee `t`
    is `Sync` (`&T : Send ↔ T : Sync`). -/
theorem loanShrAppTok_send (κ : InstCtx T GF pc sem)
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (ℓ : Loan) (t : TyApp) (v : LLBCVal)
    (hy : IsPredsSync (evalTyAppPreds κ t)) :
    loanShrAppTok κ γt₁ q ℓ t v ⊢@{IProp GF} loanShrAppTok κ γt₂ q ℓ t v := by
  unfold loanShrAppTok
  exact exists_mono fun p => sep_mono BIBase.Entails.rfl (hy γt₁ γt₂ q p v)

/-- Bi-entailment variant of `loanShrAppTok_send`. -/
theorem loanShrAppTok_iff (κ : InstCtx T GF pc sem)
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (ℓ : Loan) (t : TyApp) (v : LLBCVal)
    (hy : IsPredsSync (evalTyAppPreds κ t)) :
    loanShrAppTok κ γt₁ q ℓ t v ⊣⊢@{IProp GF} loanShrAppTok κ γt₂ q ℓ t v :=
  ⟨loanShrAppTok_send κ γt₁ γt₂ q ℓ t v hy, loanShrAppTok_send κ γt₂ γt₁ q ℓ t v hy⟩

/-- Transfer a detached shared loan token `ℓ ↦shr[κ, γt, q, pty] v` across threads when the
    pointee `pty` is `Sync` (`&T : Send ↔ T : Sync`). -/
theorem loanShrTok_send (κ : InstCtx T GF pc sem)
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (ℓ : Loan) (pty : PolyTyId) (v : LLBCVal)
    (hy : IsPredsSync (evalTyAppPreds κ (TyApp.ofPoly κ pty))) :
    (ℓ ↦shr[κ, γt₁, q, pty] v) ⊢@{IProp GF} (ℓ ↦shr[κ, γt₂, q, pty] v) :=
  loanShrAppTok_send κ γt₁ γt₂ q ℓ (TyApp.ofPoly κ pty) v hy

/-- Bi-entailment variant of `loanShrTok_send`. -/
theorem loanShrTok_iff (κ : InstCtx T GF pc sem)
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (ℓ : Loan) (pty : PolyTyId) (v : LLBCVal)
    (hy : IsPredsSync (evalTyAppPreds κ (TyApp.ofPoly κ pty))) :
    (ℓ ↦shr[κ, γt₁, q, pty] v) ⊣⊢@{IProp GF} (ℓ ↦shr[κ, γt₂, q, pty] v) :=
  loanShrAppTok_iff κ γt₁ γt₂ q ℓ (TyApp.ofPoly κ pty) v hy

end DetachedLoanTransport

end LLBC
