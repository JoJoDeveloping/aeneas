import Proofs.MiniRust.Iris.ITreeBase

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Aeneas `ITree` Effects, Productive Loop, and Stdlib Safe-Bound Helpers (`Proofs.Aeneas.ITree.Effects`)

Foundation layer (`M01`) for Aeneas-extracted functional `ITree` programs over `minirust-lean`:
1. Termination convenience triggers (`panic`, `ub`, `exitStop`) over `MiniRust.Iris.termE`
   (reusing upstream `_root_.ITree.ITree` and `MiniRust.Iris.termE`, with no duplicate `ITree`/`BaseE`).
2. Standard library magic-effect signatures (`EmptyE`, `PrintE`, `CellE`, `MutexE`) with
   `unif_hint`s and smart trigger wrappers (`Arc<T>` is 100% pure-erased, so there is no `ArcE`).
3. Productive `.tau`-guarded `loopStep` / `loopAux` / `loop` via `Coinductive.CoInd.cofix`
   matching `LAstWP`'s per-iteration `.tau` step (`Goto headerBb`), together with `loop_unfold`,
   constructor step equations, bind-unfolding equations, and congruence helpers.
4. `RustLayout`, `minNonZeroCap`, `vecPushSafeBound`, `vec_push_itree`, and `box_new_itree`.
-/

namespace Aeneas.ITree

open _root_.ITree (Effect Subeffect ITree ITreeF)
open _root_.MiniRust (TerminationInfo)
open _root_.MiniRust.Iris (termE)

/-! ## 1. Termination Convenience Triggers (`termE`) -/

section TerminationTriggers

/-- Abort/panic termination trigger (`TerminationInfo.Abort`) over `termE`. -/
def panic {E : Effect.{0}} [termE -< E] {α : Type} : ITree E α :=
  MiniRust.Iris.TermE.term .Abort

/-- Undefined-behavior termination trigger (`TerminationInfo.Ub msg`) over `termE`. -/
def ub {E : Effect.{0}} [termE -< E] {α : Type} (msg : String) : ITree E α :=
  MiniRust.Iris.TermE.term (.Ub msg)

/-- Normal machine-stop termination trigger (`TerminationInfo.MachineStop`) over `termE`. -/
def exitStop {E : Effect.{0}} [termE -< E] {α : Type} : ITree E α :=
  MiniRust.Iris.TermE.term .MachineStop

@[simp] theorem panic_bind {E : Effect.{0}} [termE -< E] {α β : Type} (k : α → ITree E β) :
    (panic : ITree E α) >>= k = panic :=
  MiniRust.Iris.TermE.term_bind .Abort k

@[simp] theorem ub_bind {E : Effect.{0}} [termE -< E] {α β : Type} (msg : String)
    (k : α → ITree E β) :
    (ub msg : ITree E α) >>= k = ub msg :=
  MiniRust.Iris.TermE.term_bind (.Ub msg) k

@[simp] theorem exitStop_bind {E : Effect.{0}} [termE -< E] {α β : Type} (k : α → ITree E β) :
    (exitStop : ITree E α) >>= k = exitStop :=
  MiniRust.Iris.TermE.term_bind .MachineStop k

@[simp] theorem panic_map {E : Effect.{0}} [termE -< E] {α β : Type} (f : α → β) :
    f <$> (panic : ITree E α) = panic := by
  change (panic : ITree E α) >>= (fun a => pure (f a)) = panic
  exact panic_bind _

@[simp] theorem ub_map {E : Effect.{0}} [termE -< E] {α β : Type} (msg : String) (f : α → β) :
    f <$> (ub msg : ITree E α) = ub msg := by
  change (ub msg : ITree E α) >>= (fun a => pure (f a)) = ub msg
  exact ub_bind msg _

@[simp] theorem exitStop_map {E : Effect.{0}} [termE -< E] {α β : Type} (f : α → β) :
    f <$> (exitStop : ITree E α) = exitStop := by
  change (exitStop : ITree E α) >>= (fun a => pure (f a)) = exitStop
  exact exitStop_bind _

theorem term_eq_vis {E : Effect.{0}} [sub : termE -< E] {α : Type}
    (info : TerminationInfo) :
    (MiniRust.Iris.TermE.term info : ITree E α) =
      ITree.vis (sub.map info).1 (fun o => PEmpty.elim ((sub.map info).2 o)) := by
  unfold MiniRust.Iris.TermE.term Effect.trigger
  rw [_root_.ITree.vis_bind]
  congr 1
  funext o
  simp only [Pure.pure]
  exact PEmpty.elim ((sub.map info).2 o)

@[simp]
theorem term_sumE_inl {Eff : Effect.{0}} {α : Type} (info : TerminationInfo) :
    (MiniRust.Iris.TermE.term info : ITree (termE ⊕ₑ Eff) α) =
      ITree.vis (Sum.inl info) (fun o => PEmpty.elim o) :=
  term_eq_vis (E := termE ⊕ₑ Eff) info

@[simp]
theorem panic_sumE_inl {Eff : Effect.{0}} {α : Type} :
    (panic : ITree (termE ⊕ₑ Eff) α) =
      ITree.vis (Sum.inl .Abort) (fun o => PEmpty.elim o) :=
  term_sumE_inl .Abort

@[simp]
theorem ub_sumE_inl {Eff : Effect.{0}} {α : Type} (msg : String) :
    (ub msg : ITree (termE ⊕ₑ Eff) α) =
      ITree.vis (Sum.inl (.Ub msg)) (fun o => PEmpty.elim o) :=
  term_sumE_inl (.Ub msg)

@[simp]
theorem exitStop_sumE_inl {Eff : Effect.{0}} {α : Type} :
    (exitStop : ITree (termE ⊕ₑ Eff) α) =
      ITree.vis (Sum.inl .MachineStop) (fun o => PEmpty.elim o) :=
  term_sumE_inl .MachineStop

end TerminationTriggers

/-! ## 2. Standard Library Magic-Effect Signatures (`_root_.ITree.Effect.{0}`) -/

section StdEffects

/-! ### `EmptyE` -/

/-- Empty effect signature with no operations. -/
@[implicit_reducible]
def EmptyE : Effect.{0} where
  I := PEmpty
  O := nofun

@[simp]
theorem EmptyE_I : EmptyE.I = PEmpty := rfl

instance (priority := low) instSubeffectEmptyE {E : Effect.{0}} : EmptyE -< E where
  map i := PEmpty.elim i

/-- Embed a pure `EmptyE` interaction tree into any effect signature `E`. -/
def EmptyE.elim {E : Effect.{0}} {α : Type} (t : ITree EmptyE α) : ITree E α :=
  ITree.interp (fun i => PEmpty.elim i) t

@[simp]
theorem EmptyE.elim_pure {E : Effect.{0}} {α : Type} (a : α) :
    EmptyE.elim (E := E) (pure a) = pure a :=
  _root_.ITree.interp_pure _ a

@[simp]
theorem EmptyE.elim_ret {E : Effect.{0}} {α : Type} (a : α) :
    EmptyE.elim (E := E) (.ret a) = .ret a :=
  _root_.ITree.interp_pure _ a

@[simp]
theorem EmptyE.elim_tau {E : Effect.{0}} {α : Type} (t : ITree EmptyE α) :
    EmptyE.elim (E := E) (.tau t) = .tau (EmptyE.elim t) :=
  _root_.ITree.interp_tau _ t

/-! ### `PrintE` -/

/-- Request type for standard output/error printing effects. -/
inductive PrintReq : Type where
  | printStdout (s : String)
  | printStderr (s : String)
  deriving DecidableEq, Repr, BEq

/-- Response type for `PrintReq`. -/
@[reducible]
def PrintResp : PrintReq → Type
  | .printStdout _ => Unit
  | .printStderr _ => Unit

/-- Effect signature for `stdout` / `stderr` printing. -/
@[implicit_reducible]
def PrintE : Effect.{0} where
  I := PrintReq
  O := PrintResp

unif_hint (s : String) where
  |- PrintE.O (.printStdout s) ≟ Unit
unif_hint (s : String) where
  |- PrintE.O (.printStderr s) ≟ Unit

@[simp]
theorem PrintE_I : PrintE.I = PrintReq := rfl

@[simp]
theorem PrintE_O (q : PrintReq) : PrintE.O q = Unit := by
  cases q <;> rfl

/-- Trigger a `stdout` print operation in any effect stack containing `PrintE`. -/
def PrintE.printStdout {E : Effect.{0}} [PrintE -< E] (s : String) : ITree E Unit :=
  PrintE.trigger (.printStdout s)

/-- Trigger a `stderr` print operation in any effect stack containing `PrintE`. -/
def PrintE.printStderr {E : Effect.{0}} [PrintE -< E] (s : String) : ITree E Unit :=
  PrintE.trigger (.printStderr s)

/-! ### `CellE` -/

/-- Logical cell identifier for `Cell<Val>` in extracted `ITree` models. -/
abbrev CellId := Nat

/-- Request type for interior-mutable `Cell<Val>` operations. -/
inductive CellReq (Val : Type) : Type where
  | new (v : Val)
  | get (id : CellId)
  | set (id : CellId) (v : Val)
  deriving DecidableEq, Repr, BEq

/-- Response type for `CellReq Val`. -/
@[reducible]
def CellResp (Val : Type) : CellReq Val → Type
  | .new _ => CellId
  | .get _ => Val
  | .set _ _ => Unit

/-- Effect signature for `Cell<Val>` (`new`, `get`, `set`). -/
@[implicit_reducible]
def CellE (Val : Type) : Effect.{0} where
  I := CellReq Val
  O := CellResp Val

unif_hint (Val : Type) (v : Val) where
  |- (CellE Val).O (.new v) ≟ CellId
unif_hint (Val : Type) (id : CellId) where
  |- (CellE Val).O (.get id) ≟ Val
unif_hint (Val : Type) (id : CellId) (v : Val) where
  |- (CellE Val).O (.set id v) ≟ Unit

@[simp]
theorem CellE_I (Val : Type) : (CellE Val).I = CellReq Val := rfl

@[simp]
theorem CellE_O_new (Val : Type) (v : Val) : (CellE Val).O (.new v) = CellId := rfl

@[simp]
theorem CellE_O_get (Val : Type) (id : CellId) : (CellE Val).O (.get id) = Val := rfl

@[simp]
theorem CellE_O_set (Val : Type) (id : CellId) (v : Val) :
    (CellE Val).O (.set id v) = Unit := rfl

/-- Allocate a new logical `Cell<Val>` initialized to `v`. -/
def CellE.new {Val : Type} {E : Effect.{0}} [CellE Val -< E] (v : Val) : ITree E CellId :=
  (CellE Val).trigger (.new v)

/-- Read the current value of logical `Cell<Val>` `id`. -/
def CellE.get {Val : Type} {E : Effect.{0}} [CellE Val -< E] (id : CellId) : ITree E Val :=
  (CellE Val).trigger (.get id)

/-- Overwrite logical `Cell<Val>` `id` with `v`. -/
def CellE.set {Val : Type} {E : Effect.{0}} [CellE Val -< E] (id : CellId) (v : Val) :
    ITree E Unit :=
  (CellE Val).trigger (.set id v)

/-! ### `MutexE` -/

/-- Logical mutex identifier for `SpinMutex<Val>` in extracted `ITree` models. -/
abbrev MutexId := Nat

/-- Request type for `SpinMutex<Val>` operations. -/
inductive MutexReq (Val : Type) : Type where
  | new (v : Val)
  | acquire (id : MutexId)
  | release (id : MutexId) (v : Val)
  deriving DecidableEq, Repr, BEq

/-- Response type for `MutexReq Val`. -/
@[reducible]
def MutexResp (Val : Type) : MutexReq Val → Type
  | .new _ => MutexId
  | .acquire _ => Val
  | .release _ _ => Unit

/-- Effect signature for `SpinMutex<Val>` (`new`, `acquire`, `release`). -/
@[implicit_reducible]
def MutexE (Val : Type) : Effect.{0} where
  I := MutexReq Val
  O := MutexResp Val

unif_hint (Val : Type) (v : Val) where
  |- (MutexE Val).O (.new v) ≟ MutexId
unif_hint (Val : Type) (id : MutexId) where
  |- (MutexE Val).O (.acquire id) ≟ Val
unif_hint (Val : Type) (id : MutexId) (v : Val) where
  |- (MutexE Val).O (.release id v) ≟ Unit

@[simp]
theorem MutexE_I (Val : Type) : (MutexE Val).I = MutexReq Val := rfl

@[simp]
theorem MutexE_O_new (Val : Type) (v : Val) : (MutexE Val).O (.new v) = MutexId := rfl

@[simp]
theorem MutexE_O_acquire (Val : Type) (id : MutexId) :
    (MutexE Val).O (.acquire id) = Val := rfl

@[simp]
theorem MutexE_O_release (Val : Type) (id : MutexId) (v : Val) :
    (MutexE Val).O (.release id v) = Unit := rfl

/-- Allocate a new logical `SpinMutex<Val>` initialized to `v`. -/
def MutexE.new {Val : Type} {E : Effect.{0}} [MutexE Val -< E] (v : Val) : ITree E MutexId :=
  (MutexE Val).trigger (.new v)

/-- Acquire logical `SpinMutex<Val>` `id`, returning its protected value. -/
def MutexE.acquire {Val : Type} {E : Effect.{0}} [MutexE Val -< E] (id : MutexId) : ITree E Val :=
  (MutexE Val).trigger (.acquire id)

/-- Release logical `SpinMutex<Val>` `id`, storing the updated value `v`. -/
def MutexE.release {Val : Type} {E : Effect.{0}} [MutexE Val -< E] (id : MutexId) (v : Val) :
    ITree E Unit :=
  (MutexE Val).trigger (.release id v)

end StdEffects

/-! ## 3. Productive `.tau`-Guarded Loop (`loopStep`, `loopAux`, `loop`) -/

section Loops

section TreeHelpers

@[simp] theorem ITreeF_map_ret {E : Effect.{0}} {R α β : Type} (f : α → β) (r : R) :
    Coinductive.PF.map (ITreeF E R) f (.ret r) = .ret r := rfl

@[simp] theorem ITreeF_map_tau {E : Effect.{0}} {R α β : Type} (f : α → β) (x : α) :
    Coinductive.PF.map (ITreeF E R) f (.tau x) = .tau (f x) := rfl

@[simp] theorem ITreeF_map_vis {E : Effect.{0}} {R α β : Type} (f : α → β) (i : E.I)
    (k : E.O i → α) :
    Coinductive.PF.map (ITreeF E R) f (.vis i k) = .vis i (fun o => f (k o)) := rfl

theorem pure_eq_ret {E : Effect.{0}} {R : Type} (r : R) :
    (pure r : ITree E R) = ITree.ret r := rfl

theorem bind_eq_bind {E : Effect.{0}} {R S : Type} (t : ITree E R) (k : R → ITree E S) :
    (t >>= k) = ITree.bind t k := rfl

@[simp] theorem bind_ret_right {E : Effect.{0}} {R : Type} (t : ITree E R) :
    (t >>= ITree.ret) = t := by
  simpa [Pure.pure] using bind_pure t

theorem bind_congr {E : Effect.{0}} {R S : Type} {t₁ t₂ : ITree E R} {k₁ k₂ : R → ITree E S}
    (ht : t₁ = t₂) (hk : ∀ r, k₁ r = k₂ r) :
    (t₁ >>= k₁) = (t₂ >>= k₂) := by
  subst ht
  congr 1
  funext r
  exact hk r

theorem bind_congr_left {E : Effect.{0}} {R S : Type} {t₁ t₂ : ITree E R}
    (ht : t₁ = t₂) (k : R → ITree E S) :
    (t₁ >>= k) = (t₂ >>= k) :=
  congrArg (fun t => t >>= k) ht

theorem bind_congr_right {E : Effect.{0}} {R S : Type} (t : ITree E R)
    {k₁ k₂ : R → ITree E S} (hk : ∀ r, k₁ r = k₂ r) :
    (t >>= k₁) = (t >>= k₂) :=
  bind_congr rfl hk

end TreeHelpers

/-- One-step coalgebra for `.tau`-guarded `loop`: inserts an explicit `.tau` on every
    `.ret (.inl a')` back-edge so iteration matches `LAstWP`'s `Goto headerBb` later step. -/
def loopStep {E : Effect.{0}} {A B : Type} (body : A → ITree E (A ⊕ B))
    (t : ITree E (A ⊕ B)) : ITreeF E B (ITree E (A ⊕ B)) :=
  match t.unfold with
  | .ret (.inl a') => .tau (body a')
  | .ret (.inr b) => .ret b
  | .tau t' => .tau t'
  | .vis i k => .vis i k

/-- Auxiliary continuation-tree form of `.tau`-guarded `loop`. -/
def loopAux {E : Effect.{0}} {A B : Type} (body : A → ITree E (A ⊕ B)) :
    ITree E (A ⊕ B) → ITree E B :=
  Coinductive.cofix (ITreeF E B) (loopStep body)

/-- Productive `.tau`-guarded loop over `ITree E`: emits one explicit `.tau` on every
    `.inl` iteration back-edge and exits directly on `.inr`. -/
def loop {E : Effect.{0}} {A B : Type} (body : A → ITree E (A ⊕ B)) (init : A) :
    ITree E B :=
  loopAux body (body init)

theorem loop_eq_loopAux {E : Effect.{0}} {A B : Type}
    (body : A → ITree E (A ⊕ B)) (init : A) :
    loop body init = loopAux body (body init) := rfl

@[simp]
theorem loopAux_ret_inl {E : Effect.{0}} {A B : Type}
    (body : A → ITree E (A ⊕ B)) (a' : A) :
    loopAux body (ITree.ret (.inl a')) = ITree.tau (loop body a') := by
  rw [loopAux, Coinductive.cofix_eq]
  simp only [loopStep, _root_.ITree.unfold_ret, ITreeF_map_tau]
  rfl

@[simp]
theorem loopAux_pure_inl {E : Effect.{0}} {A B : Type}
    (body : A → ITree E (A ⊕ B)) (a' : A) :
    loopAux body (pure (.inl a')) = ITree.tau (loop body a') :=
  loopAux_ret_inl body a'

@[simp]
theorem loopAux_ret_inr {E : Effect.{0}} {A B : Type}
    (body : A → ITree E (A ⊕ B)) (b : B) :
    loopAux body (ITree.ret (.inr b)) = ITree.ret b := by
  rw [loopAux, Coinductive.cofix_eq]
  simp only [loopStep, _root_.ITree.unfold_ret, ITreeF_map_ret]
  rfl

@[simp]
theorem loopAux_pure_inr {E : Effect.{0}} {A B : Type}
    (body : A → ITree E (A ⊕ B)) (b : B) :
    loopAux body (pure (.inr b)) = pure b :=
  loopAux_ret_inr body b

@[simp]
theorem loopAux_tau {E : Effect.{0}} {A B : Type}
    (body : A → ITree E (A ⊕ B)) (t : ITree E (A ⊕ B)) :
    loopAux body (ITree.tau t) = ITree.tau (loopAux body t) := by
  rw [loopAux, Coinductive.cofix_eq]
  simp only [loopStep, _root_.ITree.unfold_tau, ITreeF_map_tau]
  rfl

@[simp]
theorem loopAux_vis {E : Effect.{0}} {A B : Type}
    (body : A → ITree E (A ⊕ B)) (i : E.I) (k : E.O i → ITree E (A ⊕ B)) :
    loopAux body (ITree.vis i k) = ITree.vis i (fun o => loopAux body (k o)) := by
  rw [loopAux, Coinductive.cofix_eq]
  simp only [loopStep, _root_.ITree.unfold_vis, ITreeF_map_vis]
  rfl

theorem loopAux_unfold {E : Effect.{0}} {A B : Type}
    (body : A → ITree E (A ⊕ B)) (t : ITree E (A ⊕ B)) :
    (loopAux body t).unfold =
      match t.unfold with
      | .ret (.inl a') => .tau (loop body a')
      | .ret (.inr b) => .ret b
      | .tau t' => .tau (loopAux body t')
      | .vis i k => .vis i (fun o => loopAux body (k o)) := by
  rw [loopAux, Coinductive.cofix_eq]
  change Coinductive.CoInd.unfold (ITreeF E B)
      (Coinductive.CoInd.fold (ITreeF E B)
        (Coinductive.PF.map (ITreeF E B) (loopAux body) (loopStep body t))) = _
  rw [Coinductive.unfold_fold]
  dsimp only [loopStep]
  cases t.unfold with
  | ret r =>
    cases r with
    | inl a' => rfl
    | inr b => rfl
  | tau t' => rfl
  | vis i k => rfl

theorem loop_unfold {E : Effect.{0}} {A B : Type}
    (body : A → ITree E (A ⊕ B)) (init : A) :
    (loop body init).unfold =
      match (body init).unfold with
      | .ret (.inl a') => .tau (loop body a')
      | .ret (.inr b) => .ret b
      | .tau t' => .tau (loopAux body t')
      | .vis i k => .vis i (fun o => loopAux body (k o)) :=
  loopAux_unfold body (body init)

theorem loop_ret_inl {E : Effect.{0}} {A B : Type}
    (body : A → ITree E (A ⊕ B)) (init a' : A) (h : body init = ITree.ret (.inl a')) :
    loop body init = ITree.tau (loop body a') := by
  rw [loop_eq_loopAux, h, loopAux_ret_inl]

theorem loop_ret_inr {E : Effect.{0}} {A B : Type}
    (body : A → ITree E (A ⊕ B)) (init : A) (b : B) (h : body init = ITree.ret (.inr b)) :
    loop body init = ITree.ret b := by
  rw [loop_eq_loopAux, h, loopAux_ret_inr]

theorem loop_tau {E : Effect.{0}} {A B : Type}
    (body : A → ITree E (A ⊕ B)) (init : A) (t' : ITree E (A ⊕ B))
    (h : body init = ITree.tau t') :
    loop body init = ITree.tau (loopAux body t') := by
  rw [loop_eq_loopAux, h, loopAux_tau]

theorem loop_vis {E : Effect.{0}} {A B : Type}
    (body : A → ITree E (A ⊕ B)) (init : A) (i : E.I) (k : E.O i → ITree E (A ⊕ B))
    (h : body init = ITree.vis i k) :
    loop body init = ITree.vis i (fun o => loopAux body (k o)) := by
  rw [loop_eq_loopAux, h, loopAux_vis]

theorem loopAux_eq_bind {E : Effect.{0}} {A B : Type}
    (body : A → ITree E (A ⊕ B)) (t : ITree E (A ⊕ B)) :
    loopAux body t =
      t >>= fun
        | .inl a' => ITree.tau (loop body a')
        | .inr b => ITree.ret b := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [← _root_.ITree.ITree.unfold_fold t]
    cases t.unfold with
    | ret r =>
      cases r with
      | inl a' =>
        change (loopAux body (ITree.ret (.inl a'))).approx (n + 1) =
          (ITree.ret (.inl a') >>= fun | Sum.inl a' => ITree.tau (loop body a') | Sum.inr b => ITree.ret b).approx (n + 1)
        simp only [loopAux_ret_inl, bind_eq_bind, _root_.ITree.itree_ret_bind]
      | inr b =>
        change (loopAux body (ITree.ret (.inr b))).approx (n + 1) =
          (ITree.ret (.inr b) >>= fun | Sum.inl a' => ITree.tau (loop body a') | Sum.inr b => ITree.ret b).approx (n + 1)
        simp only [loopAux_ret_inr, bind_eq_bind, _root_.ITree.itree_ret_bind]
    | tau t' =>
      change (loopAux body (ITree.tau t')).approx (n + 1) =
        (ITree.tau t' >>= fun | .inl a' => ITree.tau (loop body a') | .inr b => ITree.ret b).approx (n + 1)
      simp only [loopAux_tau, _root_.ITree.tau_bind, _root_.ITree.tau_approx_1]
      exact congrArg ITreeF.tau (ih t')
    | vis i k =>
      change (loopAux body (ITree.vis i k)).approx (n + 1) =
        (ITree.vis i k >>= fun | .inl a' => ITree.tau (loop body a') | .inr b => ITree.ret b).approx (n + 1)
      simp only [loopAux_vis, _root_.ITree.vis_bind, _root_.ITree.vis_approx_1]
      exact congrArg (ITreeF.vis i) (funext fun o => ih (k o))

theorem loop_eq_bind {E : Effect.{0}} {A B : Type}
    (body : A → ITree E (A ⊕ B)) (init : A) :
    loop body init =
      body init >>= fun
        | .inl a' => ITree.tau (loop body a')
        | .inr b => ITree.ret b :=
  loopAux_eq_bind body (body init)

theorem loopAux_bind {E : Effect.{0}} {A B C : Type}
    (body : A → ITree E (A ⊕ B)) (t : ITree E C) (f : C → ITree E (A ⊕ B)) :
    loopAux body (t >>= f) = t >>= fun c => loopAux body (f c) := by
  rw [loopAux_eq_bind, LawfulMonad.bind_assoc]
  apply bind_congr_right
  intro c
  exact (loopAux_eq_bind body (f c)).symm

theorem loop_bind_body {E : Effect.{0}} {A B C : Type}
    (body : A → ITree E (A ⊕ B)) (init : A) (t : ITree E C) (f : C → ITree E (A ⊕ B))
    (h : body init = t >>= f) :
    loop body init = t >>= fun c => loopAux body (f c) := by
  rw [loop_eq_loopAux, h, loopAux_bind]

theorem loopAux_bind_cont {E : Effect.{0}} {A B C : Type}
    (body : A → ITree E (A ⊕ B)) (t : ITree E (A ⊕ B)) (f : B → ITree E C) :
    loopAux body t >>= f =
      t >>= fun
        | .inl a' => ITree.tau (loop body a' >>= f)
        | .inr b => f b := by
  rw [loopAux_eq_bind, LawfulMonad.bind_assoc]
  apply bind_congr_right
  intro x
  cases x with
  | inl a' => simp
  | inr b => simp [bind_eq_bind, _root_.ITree.itree_ret_bind]

theorem loop_bind_cont {E : Effect.{0}} {A B C : Type}
    (body : A → ITree E (A ⊕ B)) (init : A) (f : B → ITree E C) :
    loop body init >>= f =
      body init >>= fun
        | .inl a' => ITree.tau (loop body a' >>= f)
        | .inr b => f b :=
  loopAux_bind_cont body (body init) f

theorem loopAux_congr {E : Effect.{0}} {A B : Type}
    {body₁ body₂ : A → ITree E (A ⊕ B)} (h : ∀ a, body₁ a = body₂ a)
    (t : ITree E (A ⊕ B)) :
    loopAux body₁ t = loopAux body₂ t := by
  have hb : body₁ = body₂ := funext h
  subst hb
  rfl

theorem loop_congr {E : Effect.{0}} {A B : Type}
    {body₁ body₂ : A → ITree E (A ⊕ B)} (h : ∀ a, body₁ a = body₂ a)
    (init : A) :
    loop body₁ init = loop body₂ init := by
  have hb : body₁ = body₂ := funext h
  subst hb
  rfl

@[simp]
theorem loopAux_term {E : Effect.{0}} [termE -< E] {A B : Type}
    (body : A → ITree E (A ⊕ B)) (info : TerminationInfo) :
    loopAux body (MiniRust.Iris.TermE.term info) = (MiniRust.Iris.TermE.term info : ITree E B) := by
  rw [loopAux_eq_bind, MiniRust.Iris.TermE.term_bind]

@[simp]
theorem loopAux_panic {E : Effect.{0}} [termE -< E] {A B : Type}
    (body : A → ITree E (A ⊕ B)) :
    loopAux body panic = (panic : ITree E B) :=
  loopAux_term body .Abort

@[simp]
theorem loopAux_ub {E : Effect.{0}} [termE -< E] {A B : Type}
    (body : A → ITree E (A ⊕ B)) (msg : String) :
    loopAux body (ub msg) = (ub msg : ITree E B) :=
  loopAux_term body (.Ub msg)

@[simp]
theorem loopAux_exitStop {E : Effect.{0}} [termE -< E] {A B : Type}
    (body : A → ITree E (A ⊕ B)) :
    loopAux body exitStop = (exitStop : ITree E B) :=
  loopAux_term body .MachineStop

theorem loop_of_term {E : Effect.{0}} [termE -< E] {A B : Type}
    (body : A → ITree E (A ⊕ B)) (init : A) (info : TerminationInfo)
    (h : body init = MiniRust.Iris.TermE.term info) :
    loop body init = MiniRust.Iris.TermE.term info := by
  rw [loop_eq_loopAux, h, loopAux_term]

end Loops

/-! ## 4. Layout & Deterministic `Vec::push` / `Box::new` Safe-Bound Helpers -/

section LayoutAndAllocHelpers

/-- High-level `(size, align)` layout metadata passed into polymorphic `ITree` models. -/
structure RustLayout where
  size  : Nat
  align : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Minimum non-zero capacity heuristic from `alloc::raw_vec::RawVecInner::min_non_zero_cap`. -/
def minNonZeroCap (elemSz : Nat) : Nat :=
  if elemSz == 1 then 8 else if elemSz ≤ 1024 then 4 else 1

/-- Exact `RawVec::grow_amortized` capacity-overflow safety bound for `Vec::push`. -/
def vecPushSafeBound (lay : RustLayout) (curLen : Nat) : Bool :=
  if lay.size == 0 then
    decide (curLen < 2^64 - 1)
  else
    decide (Nat.max (minNonZeroCap lay.size) (2 * curLen) * lay.size ≤ (2^63 - 1) - (lay.align - 1))

/-- Pure `ITree` model of `Vec::push`, emitting deterministic `panic` when `vecPushSafeBound` fails. -/
def vec_push_itree {E : Effect.{0}} {α : Type} [termE -< E]
    (lay_T : RustLayout) (xs : List α) (x : α) : ITree E (Unit × List α) :=
  if vecPushSafeBound lay_T xs.length then
    pure ((), xs ++ [x])
  else
    panic

/-- Pure `ITree` model of `Box::new`, guarding ZSTs (`lay_T.size == 0`) with deterministic `panic`. -/
def box_new_itree {E : Effect.{0}} {α : Type} [termE -< E]
    (lay_T : RustLayout) (x : α) : ITree E α :=
  if lay_T.size == 0 then
    panic
  else
    pure x

theorem minNonZeroCap_pos (elemSz : Nat) : 0 < minNonZeroCap elemSz := by
  unfold minNonZeroCap
  by_cases h1 : elemSz == 1
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : elemSz ≤ 1024 <;> simp [h2]

theorem minNonZeroCap_ge_one (elemSz : Nat) : 1 ≤ minNonZeroCap elemSz :=
  minNonZeroCap_pos elemSz

theorem vecPushSafeBound_zst {lay : RustLayout} {curLen : Nat} (hz : lay.size = 0) :
    vecPushSafeBound lay curLen = decide (curLen < 2^64 - 1) := by
  simp [vecPushSafeBound, hz]

theorem vecPushSafeBound_nonZst {lay : RustLayout} {curLen : Nat} (hnz : lay.size ≠ 0) :
    vecPushSafeBound lay curLen =
      decide (Nat.max (minNonZeroCap lay.size) (2 * curLen) * lay.size ≤ (2^63 - 1) - (lay.align - 1)) := by
  simp [vecPushSafeBound, hnz]

theorem curLen_succ_le_growCap (elemSz curLen : Nat) :
    curLen + 1 ≤ Nat.max (minNonZeroCap elemSz) (2 * curLen) := by
  cases curLen with
  | zero =>
    exact Nat.le_trans (minNonZeroCap_ge_one elemSz) (Nat.le_max_left _ _)
  | succ n =>
    exact Nat.le_trans (by omega) (Nat.le_max_right (minNonZeroCap elemSz) (2 * (n + 1)))

theorem vecPushSafeBound_nextLen_mul_le {lay : RustLayout} {curLen : Nat}
    (hnz : lay.size ≠ 0) (hsafe : vecPushSafeBound lay curLen = true) :
    (curLen + 1) * lay.size ≤ (2^63 - 1) - (lay.align - 1) := by
  rw [vecPushSafeBound_nonZst hnz, decide_eq_true_eq] at hsafe
  exact Nat.le_trans (Nat.mul_le_mul_right lay.size (curLen_succ_le_growCap lay.size curLen)) hsafe

theorem vecPushSafeBound_nextLen_lt_isize {lay : RustLayout} {curLen : Nat}
    (hnz : lay.size ≠ 0) (hsafe : vecPushSafeBound lay curLen = true) :
    curLen + 1 ≤ 2^63 - 1 := by
  have hmul := vecPushSafeBound_nextLen_mul_le hnz hsafe
  have hpos : 1 ≤ lay.size := Nat.pos_of_ne_zero hnz
  have h1 : curLen + 1 ≤ (curLen + 1) * lay.size := Nat.le_mul_of_pos_right _ hpos
  omega

@[simp] theorem vec_push_itree_safe {E : Effect.{0}} {α : Type} [termE -< E]
    {lay_T : RustLayout} {xs : List α} {x : α}
    (hsafe : vecPushSafeBound lay_T xs.length = true) :
    vec_push_itree (E := E) lay_T xs x = pure ((), xs ++ [x]) := by
  simp [vec_push_itree, hsafe]

@[simp] theorem vec_push_itree_unsafe {E : Effect.{0}} {α : Type} [termE -< E]
    {lay_T : RustLayout} {xs : List α} {x : α}
    (hunsafe : vecPushSafeBound lay_T xs.length = false) :
    vec_push_itree (E := E) lay_T xs x = panic := by
  simp [vec_push_itree, hunsafe]

@[simp] theorem box_new_itree_zst {E : Effect.{0}} {α : Type} [termE -< E]
    {lay_T : RustLayout} (x : α) (hz : lay_T.size = 0) :
    box_new_itree (E := E) lay_T x = panic := by
  simp [box_new_itree, hz]

@[simp] theorem box_new_itree_nonZst {E : Effect.{0}} {α : Type} [termE -< E]
    {lay_T : RustLayout} (x : α) (hnz : lay_T.size ≠ 0) :
    box_new_itree (E := E) lay_T x = pure x := by
  simp [box_new_itree, hnz]

end LayoutAndAllocHelpers

end Aeneas.ITree
