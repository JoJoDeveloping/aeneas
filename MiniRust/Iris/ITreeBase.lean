import Iris.BI
import Iris.ProofMode
import Iris.Instances.Lib.FUpd
import Iris.Instances.Lib.GhostMap
import Iris.Instances.Lib.Invariants
import Iris.Std.HeapInstances
import IrisITree.Core.Handler
import IrisITree.Core.Wpi
import IrisITree.Core.WpiExec
import IrisITree.Effects.Step
import Specr.ITree
import MiniRustSpec.Lang.Machine

/-!
# MiniRust Base `IrisITree` Layer (`MiniRust.Iris.ITreeBase`)

Connects `tcb/Specr/ITree.lean` (kept zero-dependency and total for `minirun-lean`) to
upstream `IrisITree` (`iris-lean` PR #733):
1. `toEffect`, `toCoITree`, and `embedResultITree` embedding finite `Specr.ITree` computations
   into coinductive `ITree.ITree` with `termE` handling whole-machine `TerminationInfo`.
2. `OutputPreG` / `OutputGS` (`output_interp`, `output_is`) for `Stdout`/`Stderr` tracking.
3. `termE` + `miniRustBaseE Prov` (`panic`, `write`, `pick`, `predict`) with mask-native
   `IrisITree.IHandler`s (`termH`, `miniRustBaseH`), dual executable `SEHandler` (`baseTermEH`),
   and `SEHandlerAdequate` proof.
4. `SafeStepsIOTree`, `SafeStepsION`, `FinitelyBranchingTree`, `TreePostSat`, and König's lemma
   (`safeStepsIO_of_safeStepsION_inv`) for lifting bounded `n`-step adequacy to coinductive
   `SafeStepsIO` / `SafeSteps`.
-/

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.ITree (ITreeF Effect Subeffect)
open _root_.ITree.Effects
open MiniRust

/-! ## 1. Embedding `Specr.EffectSig` & `Specr.ITree` into `Coinductive.ITree` -/

section EffectEmbedding

/-- Lift a `Type 0` `Specr.EffectSig` into an `ITree.Effect.{0}`. -/
@[implicit_reducible]
def toEffect (E : Specr.EffectSig) : ITree.Effect.{0} where
  I := E.Req
  O := E.Resp

unif_hint (E : Specr.EffectSig) (T : Type) (q : E.Req) where
  E.Resp q ≟ T |- (toEffect E).O q ≟ T

/-- Embed a finite inductive `Specr.ITree` into a coinductive `ITree.ITree`. -/
def toCoITree {E : Specr.EffectSig} {R : Type} :
    Specr.ITree E R → ITree.ITree (toEffect E) R
  | .ret r => ITree.ITree.ret r
  | .vis q k => ITree.ITree.vis q (fun r => toCoITree (k r))

@[simp] theorem toCoITree_ret {E : Specr.EffectSig} {R : Type} (r : R) :
    toCoITree (E := E) (.ret r) = pure r := rfl

@[simp] theorem toCoITree_pure {E : Specr.EffectSig} {R : Type} (r : R) :
    toCoITree (E := E) (pure r) = pure r := rfl

@[simp] theorem toCoITree_vis {E : Specr.EffectSig} {R : Type}
    (q : E.Req) (k : E.Resp q → Specr.ITree E R) :
    toCoITree (.vis q k) = ITree.ITree.vis q (fun r => toCoITree (k r)) := rfl

@[simp] theorem toCoITree_bind {E : Specr.EffectSig} {α β : Type}
    (t : Specr.ITree E α) (f : α → Specr.ITree E β) :
    toCoITree (t.bind f) = toCoITree t >>= fun a => toCoITree (f a) := by
  induction t with
  | ret a =>
    simp [Specr.ITree.bind, toCoITree, Bind.bind]
  | vis q k ih =>
    simp only [Specr.ITree.bind, toCoITree, ITree.vis_bind]
    congr 1
    funext r
    exact ih r

/-! ### Whole-Machine Termination Effect (`termE`) -/

/-- Empty-output effect for whole-machine termination (`MachineStop`, `MemoryLeak`,
`Deadlock`, `Ub`, `Abort`, `IllFormed`). Using an empty-output effect allows both thread `0`
and spawned child threads (whose `WPi` spawn postcondition is `False`) to terminate cleanly. -/
@[implicit_reducible]
def termE : ITree.Effect.{0} where
  I := TerminationInfo
  O _ := PEmpty

unif_hint (info : TerminationInfo) where
  |- termE.O info ≟ PEmpty

/-- Trigger whole-machine termination with `info` in any effect stack containing `termE`. -/
def TermE.term {E : ITree.Effect.{0}} [termE -< E] {α : Type}
    (info : TerminationInfo) : ITree.ITree E α :=
  termE.trigger info >>= nofun

@[simp] theorem TermE.term_bind {E : ITree.Effect.{0}} [termE -< E] {α β : Type}
    (info : TerminationInfo) (k : α → ITree.ITree E β) :
    TermE.term info >>= k = TermE.term info := by
  unfold TermE.term
  rw [LawfulMonad.bind_assoc]
  congr 1
  funext x
  exact nomatch x

/-- Embed a finite `Specr.ITree E (Except TerminationInfo α)` into an arbitrary `ITree.ITree GE α`
by mapping each request `q : E.Req` via `f q` and each `.error info` into `TermE.term info`. -/
def embedResultITree {E : Specr.EffectSig} {GE : ITree.Effect.{0}}
    [termE -< GE] (f : (q : E.Req) → ITree.ITree GE (E.Resp q)) {α : Type} :
    Specr.ITree E (Except TerminationInfo α) → ITree.ITree GE α
  | .ret (.ok a) => pure a
  | .ret (.error info) => TermE.term info
  | .vis q k => f q >>= fun r => embedResultITree f (k r)

@[simp] theorem embedResultITree_ret_ok {E : Specr.EffectSig} {GE : ITree.Effect.{0}}
    [termE -< GE] (f : (q : E.Req) → ITree.ITree GE (E.Resp q)) {α : Type} (a : α) :
    embedResultITree f (.ret (.ok a)) = pure a := rfl

@[simp] theorem embedResultITree_ret_error {E : Specr.EffectSig} {GE : ITree.Effect.{0}}
    [termE -< GE] (f : (q : E.Req) → ITree.ITree GE (E.Resp q)) {α : Type}
    (info : TerminationInfo) :
    embedResultITree f (α := α) (.ret (.error info)) = TermE.term info := rfl

@[simp] theorem embedResultITree_vis {E : Specr.EffectSig} {GE : ITree.Effect.{0}}
    [termE -< GE] (f : (q : E.Req) → ITree.ITree GE (E.Resp q)) {α : Type}
    (q : E.Req) (k : E.Resp q → Specr.ITree E (Except TerminationInfo α)) :
    embedResultITree f (.vis q k) = f q >>= fun r => embedResultITree f (k r) := rfl

@[simp] theorem embedResultITree_pure {E : Specr.EffectSig} {GE : ITree.Effect.{0}}
    [termE -< GE] (f : (q : E.Req) → ITree.ITree GE (E.Resp q)) {α : Type} (a : α) :
    embedResultITree f (pure a : ExceptT TerminationInfo (Specr.ITree E) α).run = pure a := rfl

@[simp] theorem embedResultITree_bind {E : Specr.EffectSig} {GE : ITree.Effect.{0}}
    [termE -< GE] (f : (q : E.Req) → ITree.ITree GE (E.Resp q)) {α β : Type}
    (t : ExceptT TerminationInfo (Specr.ITree E) α)
    (g : α → ExceptT TerminationInfo (Specr.ITree E) β) :
    embedResultITree f (t >>= g).run =
      embedResultITree f t.run >>= fun a => embedResultITree f (g a).run := by
  have aux : ∀ tr : Specr.ITree E (Except TerminationInfo α),
      embedResultITree f (tr.bind fun | .ok a => (g a).run | .error e => .ret (.error e)) =
        embedResultITree f tr >>= fun a => embedResultITree f (g a).run := by
    intro tr
    induction tr with
    | ret res =>
      cases res with
      | ok a =>
        simp [Specr.ITree.bind, embedResultITree, LawfulMonad.pure_bind]
      | error info =>
        simp [Specr.ITree.bind, embedResultITree, TermE.term_bind]
    | vis q k ih =>
      simp only [Specr.ITree.bind, embedResultITree, LawfulMonad.bind_assoc]
      congr 1
      funext r
      exact ih r
  have hbind : (t >>= g).run = t.run.bind fun
      | .ok a => (g a).run
      | .error e => .ret (.error e) := by
    change Specr.ITree.bind t.run (ExceptT.bindCont fun a => (g a).run) = _
    congr 1
    funext x
    cases x <;> rfl
  rw [hbind]
  exact aux t.run

end EffectEmbedding

/-! ## 2. Output Stream Ghost State (`OutputPreG` / `OutputGS`) -/

section OutputGhostState

instance : Std.TransOrd Specr.DynWrite where
  eq_swap {a b} := by cases a <;> cases b <;> rfl
  isLE_trans {a b c} h1 h2 := by
    cases a <;> cases b <;> cases c <;> revert h1 h2 <;> decide

instance : Std.LawfulEqOrd Specr.DynWrite where
  eq_of_compare {a b} h := by
    cases a <;> cases b <;> revert h <;> decide

/-- Map representation for per-stream (`Stdout`/`Stderr`) ghost output state. -/
abbrev OutputMapF (V : Type _) := Std.ExtTreeMap Specr.DynWrite V compare

/-- Pre-instantiation camera requirement for output stream ghost state. -/
abbrev OutputPreG (GF : BundledGFunctors) := GhostMapG GF Specr.DynWrite String OutputMapF

/-- Instantiated ghost state for tracking `Stdout` and `Stderr` output strings. -/
class OutputGS (GF : BundledGFunctors) extends OutputPreG GF where
  output_name : GName

/-- Update the `(stdout, stderr)` accumulator pair for a single `.write` event. -/
def appendOutput (st : Specr.DynWrite) (text : String) (s : String × String) : String × String :=
  match st with
  | .Stdout => (s.1 ++ text, s.2)
  | .Stderr => (s.1, s.2 ++ text)

/-- Ghost map contents corresponding to accumulated `Stdout` and `Stderr` strings. -/
def outputMap (out err : String) : OutputMapF String :=
  Iris.Std.insert (Iris.Std.insert (∅ : OutputMapF String) Specr.DynWrite.Stdout out)
    Specr.DynWrite.Stderr err

/-- Authoritative output-stream ghost state (held by adequacy). -/
def output_interp {GF : BundledGFunctors} [G : OutputGS GF] (out err : String) : IProp GF :=
  iprop(G.output_name ↪●MAP (outputMap out err))

/-- Exclusive token asserting the current accumulated string for stream `st`. -/
def output_is {GF : BundledGFunctors} [G : OutputGS GF] (st : Specr.DynWrite) (s : String) :
    IProp GF :=
  iprop(G.output_name ↪◯MAP[st] s)

theorem output_alloc {GF : BundledGFunctors} [OutputPreG GF] (out err : String) :
    ⊢@{IProp GF} |==> ∃ (G : OutputGS GF),
      @output_interp GF G out err ∗ @output_is GF G .Stdout out ∗ @output_is GF G .Stderr err := by
  istart
  ihave Halloc := ghost_map_alloc_empty (GF := GF) (K := Specr.DynWrite) (V := String) (H := OutputMapF)
  imod Halloc with ⟨%γ, Hγ⟩
  ihave H1 := ghost_map_insert (γ := γ) Specr.DynWrite.Stdout out (get?_empty Specr.DynWrite.Stdout) $$ Hγ
  imod H1 with ⟨Hγ, Hout⟩
  have hne : get? (Iris.Std.insert (∅ : OutputMapF String) Specr.DynWrite.Stdout out) Specr.DynWrite.Stderr = none := by
    rw [get?_insert_ne (by decide), get?_empty]
  ihave H2 := ghost_map_insert (γ := γ) Specr.DynWrite.Stderr err hne $$ Hγ
  imod H2 with ⟨Hγ, Herr⟩
  let inst : OutputGS GF := ⟨γ⟩
  iexists inst
  imodintro
  unfold output_interp output_is outputMap
  isplitl [Hγ]
  · iexact Hγ
  · isplitl [Hout] <;> iassumption

theorem output_agree {GF : BundledGFunctors} [OutputGS GF]
    (st : Specr.DynWrite) (out err s : String) :
    ⊢@{IProp GF} output_interp out err -∗ output_is st s -∗
      ⌜match st with | .Stdout => s = out | .Stderr => s = err⌝ := by
  unfold output_interp output_is
  iintro Hauth Hfrag
  ihave %h := ghost_map_lookup $$ Hauth Hfrag
  ipureintro
  cases st
  · simp [outputMap, get?_insert_ne, get?_insert_eq] at h
    exact h.symm
  · simp [outputMap, get?_insert_eq] at h
    exact h.symm

theorem output_update {GF : BundledGFunctors} [OutputGS GF]
    (st : Specr.DynWrite) (out err s text : String) :
    ⊢@{IProp GF} output_interp out err -∗ output_is st s ==∗
      iprop(⌜s = (match st with | .Stdout => out | .Stderr => err)⌝ ∗
      output_interp (appendOutput st text (out, err)).1 (appendOutput st text (out, err)).2 ∗
      output_is st (s ++ text)) := by
  unfold output_interp output_is appendOutput
  iintro Hauth Hfrag
  ihave %h := ghost_map_lookup $$ Hauth Hfrag
  ihave Hup := ghost_map_update (s ++ text) $$ Hauth Hfrag
  imod Hup with ⟨Hauth', Hfrag'⟩
  imodintro
  cases st <;> dsimp only
  · simp [outputMap, get?_insert_ne, get?_insert_eq] at h
    subst h
    have hmap : outputMap (out ++ text) err =
        Iris.Std.insert (outputMap out err) Specr.DynWrite.Stdout (out ++ text) := by
      apply Std.ExtTreeMap.ext_getElem?
      intro k
      cases k <;> rfl
    rw [hmap]
    isplitr
    · ipureintro; rfl
    · isplitl [Hauth'] <;> iassumption
  · simp [outputMap, get?_insert_eq] at h
    subst h
    have hmap : outputMap out (err ++ text) =
        Iris.Std.insert (outputMap out err) Specr.DynWrite.Stderr (err ++ text) := by
      apply Std.ExtTreeMap.ext_getElem?
      intro k
      cases k <;> rfl
    rw [hmap]
    isplitr
    · ipureintro; rfl
    · isplitl [Hauth'] <;> iassumption

end OutputGhostState

/-! ## 3. Base MiniRust `IrisITree` Effects, Handlers, & `SEHandlerAdequate` -/

section BaseHandlers

/-- Base `MiniRustSig Prov` lifted directly to `ITree.Effect.{0}` (`panic`, `write`, `pick`, `predict`). -/
@[implicit_reducible]
def miniRustBaseE (Prov : Type) : ITree.Effect.{0} where
  I := Specr.MiniRustReq Prov
  O := Specr.MiniRustResp Prov

unif_hint (Prov : Type) (msg : String) where
  |- (miniRustBaseE Prov).O (.panic msg) ≟ Empty
unif_hint (Prov : Type) (st : Specr.DynWrite) (text : String) where
  |- (miniRustBaseE Prov).O (.write st text) ≟ Unit
unif_hint (Prov : Type) (dom : Specr.ChoiceType Prov) (distr : Option dom.Distr)
    (pred : dom.Carrier → Bool) where
  |- (miniRustBaseE Prov).O (.pick dom distr pred) ≟ { x : dom.Carrier // pred x = true }
unif_hint (Prov : Type) (dom : Specr.ChoiceType Prov) (pred : dom.Carrier → Bool) where
  |- (miniRustBaseE Prov).O (.predict dom pred) ≟ { x : dom.Carrier // pred x = true }

/-- Combined base + termination effect for MiniRust (`termE ⊕ₑ miniRustBaseE Prov`). -/
abbrev miniRustBaseTermE (Prov : Type) : ITree.Effect.{0} :=
  termE ⊕ₑ miniRustBaseE Prov

/-- Standard termination postconditions. -/
def NoErrPost {GF : BundledGFunctors} : TerminationInfo → IProp GF :=
  fun _ => iprop(False)

def TermOkPred : TerminationInfo → Prop
  | .MachineStop => True
  | _ => False

def TermOkModLeakPred : TerminationInfo → Prop
  | .MachineStop | .MemoryLeak => True
  | _ => False

def TermOkModLeakAndDeadlockPred : TerminationInfo → Prop
  | .MachineStop | .MemoryLeak | .Deadlock => True
  | _ => False

def TermOkPost {GF : BundledGFunctors} (info : TerminationInfo) : IProp GF :=
  iprop(⌜TermOkPred info⌝)

def TermOkModLeakPost {GF : BundledGFunctors} (info : TerminationInfo) : IProp GF :=
  iprop(⌜TermOkModLeakPred info⌝)

def TermOkModLeakAndDeadlockPost {GF : BundledGFunctors} (info : TerminationInfo) : IProp GF :=
  iprop(⌜TermOkModLeakAndDeadlockPred info⌝)

/-- Logical handler for `termE`: opens mask `∅ → ⊤` and requires `TermPost info`. -/
def termH {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (TermPost : TerminationInfo → IProp GF) : IrisITree.IHandler (IProp GF) termE where
  ihandle info _ _ := iprop(|={∅, ⊤}=> TermPost info)
  ihandle_mono _ _ _ _ _ := by
    iintro _ _ H
    iexact H

instance termH_sequential {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (TermPost : TerminationInfo → IProp GF) : Sequential (termH TermPost) where
  is_seq := by
    unfold termH
    iintro %_ %_ %_ H
    iexact H

theorem termH_wandH {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {T₁ T₂ : TerminationInfo → IProp GF} (h : ∀ info, T₁ info ⊢ T₂ info) :
    WandH (termH T₁) (termH T₂) where
  is_wandH := by
    unfold termH
    iintro %info %_ %_ H
    imod H
    imodintro
    iapply h $$ H

instance termH_noErr_wandH {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (TermPost : TerminationInfo → IProp GF) :
    WandH (termH (GF := GF) NoErrPost) (termH TermPost) :=
  termH_wandH (fun _ => false_elim)

/-- Logical handler for `miniRustBaseE Prov` (`panic`, `write`, `pick`, `predict`). -/
def miniRustBaseH (Prov : Type) {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] : IrisITree.IHandler (IProp GF) (miniRustBaseE Prov) where
  ihandle
    | .panic _, _, _ => iprop(False)
    | .write st text, Φ, _ =>
        iprop(∀ out err, output_interp out err ={∅}=∗
          output_interp (appendOutput st text (out, err)).1 (appendOutput st text (out, err)).2 ∗
          Φ ())
    | .pick _ _ _, Φ, _ => iprop(∀ x, Φ x)
    | .predict _ _, Φ, _ => iprop(∃ x, Φ x)
  ihandle_mono i Φ Φ' s s' := by
    cases i with
    | panic _ => iintro _ _ ⟨⟩
    | write st text =>
      iintro HΦ _ H %out %err Hout
      imod H $$ Hout with ⟨Hout', Hk⟩
      imodintro
      isplitl [Hout']; · iexact Hout'
      iapply (forall_elim (Ψ := fun a => iprop(Φ a -∗ Φ' a)) ()) $$ HΦ Hk
    | pick _ _ _ =>
      iintro HΦ _ H %x
      iapply HΦ $$ (H $$ %x)
    | predict _ _ =>
      iintro HΦ _ ⟨%x, Hk⟩
      iexists x
      iapply HΦ $$ Hk

instance miniRustBaseH_sequential (Prov : Type) {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] : Sequential (miniRustBaseH Prov (GF := GF)) where
  is_seq := by
    unfold miniRustBaseH
    iintro %i %Φ %s H
    cases i <;> iexact H

/-- Combined logical handler for `miniRustBaseTermE Prov`. -/
abbrev baseTermH (Prov : Type) {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF]
    (TermPost : TerminationInfo → IProp GF) :
    IrisITree.IHandler (IProp GF) (miniRustBaseTermE Prov) :=
  termH TermPost ⊕ₕ miniRustBaseH Prov

section BaseWpiRules

variable {Prov : Type} {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [OutputGS GF]
  {E : ITree.Effect.{0}} {H : IrisITree.IHandler (IProp GF) E}

omit [OutputGS GF] in
theorem wpi_term {TermPost : TerminationInfo → IProp GF}
    [termE -< E] [InH (termH TermPost) H]
    {R : Type} (Me : CoPset) (info : TerminationInfo) (Φ : R → IProp GF) :
    TermPost info -∗
    WPi (TermE.term info : ITree.ITree E R) @> H; ⊤, Me {{ Φ }} := by
  iintro Hterm
  unfold TermE.term
  iapply wpi_trigger_bind
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [termH]
  imod Hclose
  imodintro
  iexact Hterm

theorem wpi_panic [miniRustBaseE Prov -< E] [InH (miniRustBaseH Prov) H]
    {R : Type} (Ms Me : CoPset) (msg : String) (Φ : R → IProp GF) :
    WPi ((miniRustBaseE Prov).trigger (.panic msg) >>= (Empty.elim : Empty → ITree.ITree E R))
      @> H; Ms, Me {{ Φ }} ={Ms}=∗ False := by
  iintro Hwp
  unfold ITree.Effect.trigger
  dsimp only
  rw [ITree.vis_bind]
  icases wpi_vis (H := H) (Ms := Ms) (Me := Me) _ _ _ $$ Hwp with >Hwp
  have hin := InH.is_inH (H1 := miniRustBaseH Prov) (H2 := H) (.panic msg)
    (fun _ => iprop(False)) (fun _ => iprop(False))
  dsimp only [miniRustBaseH] at hin
  iapply (hin.mpr.trans false_elim)
  iapply H.ihandle_mono $$ [] [] Hwp
  · iintro %a _
    exact ((Subeffect.map (E₁ := miniRustBaseE Prov) (E₂ := E) (.panic msg)).snd a).elim
  · iintro !> %a _
    exact ((Subeffect.map (E₁ := miniRustBaseE Prov) (E₂ := E) (.panic msg)).snd a).elim

theorem wpi_write [miniRustBaseE Prov -< E] [InH (miniRustBaseH Prov) H]
    (Ms Me : CoPset) (st : Specr.DynWrite) (s text : String) (Φ : Unit → IProp GF) :
    output_is st s -∗
    (output_is st (s ++ text) ={Ms, Me}=∗ Φ ()) -∗
    WPi ((miniRustBaseE Prov).trigger (.write st text)) @> H; Ms, Me {{ Φ }} := by
  iintro Hout Hk
  iapply (wpi_trigger (H' := miniRustBaseH Prov))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [miniRustBaseH]
  iintro %out %err Hauth
  ihave Hup := output_update st out err s text $$ Hauth Hout
  imod (BIUpdateFUpdate.fupd_of_bupd (E := ∅) (P := _)) $$ Hup with ⟨%_, Hauth', Hout'⟩
  imodintro
  isplitl [Hauth']; · iexact Hauth'
  imod Hclose
  iapply Hk $$ Hout'

theorem wpi_pick [miniRustBaseE Prov -< E] [InH (miniRustBaseH Prov) H]
    (Ms Me : CoPset) (dom : Specr.ChoiceType Prov) (distr : Option dom.Distr)
    (pred : dom.Carrier → Bool) (Φ : { x : dom.Carrier // pred x = true } → IProp GF) :
    (∀ x, |={Ms, Me}=> Φ x) -∗
    WPi ((miniRustBaseE Prov).trigger (.pick dom distr pred)) @> H; Ms, Me {{ Φ }} := by
  iintro HΦ
  iapply (wpi_trigger (H' := miniRustBaseH Prov))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [miniRustBaseH]
  iintro %x
  imod Hclose
  iapply HΦ

theorem wpi_predict [miniRustBaseE Prov -< E] [InH (miniRustBaseH Prov) H]
    (Ms Me : CoPset) (dom : Specr.ChoiceType Prov) (pred : dom.Carrier → Bool)
    (x : { x : dom.Carrier // pred x = true })
    (Φ : { x : dom.Carrier // pred x = true } → IProp GF) :
    (|={Ms, Me}=> Φ x) -∗
    WPi ((miniRustBaseE Prov).trigger (.predict dom pred)) @> H; Ms, Me {{ Φ }} := by
  iintro HΦ
  iapply (wpi_trigger (H' := miniRustBaseH Prov))
  iapply fupd_mask_intro (by simp)
  iintro Hclose
  dsimp only [miniRustBaseH]
  iexists x
  imod Hclose
  iexact HΦ

end BaseWpiRules

/-! ### Dual Executable `SEHandler` & Adequacy (`baseTermEH`) -/

/-- Dual adversarial executable handler for `termE ⊕ₑ miniRustBaseE Prov` tracking `(stdout, stderr)`.
- `term info` wins (`True`) iff `¬ TermOk info out err` (so `exec ... (fun _ _ => False)` is true on bad termination);
- `panic` always wins (`True`);
- `write` updates `(out, err)`;
- `pick` is demonic (`∃ x`);
- `predict` is angelic (`∀ x`). -/
def baseTermEH (Prov : Type) (TermOk : TerminationInfo → String → String → Prop) :
    ITree.Exec.SEHandler (miniRustBaseTermE Prov) (String × String) where
  handle
    | .inl info, s, _ => ¬ TermOk info s.1 s.2
    | .inr (.panic _), _, _ => True
    | .inr (.write st text), s, p => p () (appendOutput st text s)
    | .inr (.pick _ _ _), s, p => ∃ x, p x s
    | .inr (.predict _ _), s, p => ∀ x, p x s
  handle_mono := by
    intro i s p q h hpq
    cases i with
    | inl _ => exact h
    | inr q' =>
      cases q' with
      | panic _ => trivial
      | write _ _ => exact hpq () _ h
      | pick _ _ _ =>
        rcases h with ⟨x, hx⟩
        exact ⟨x, hpq x s hx⟩
      | predict _ _ =>
        intro x
        exact hpq x s (h x)

/-- `SEHandlerAdequate` linking `baseTermH` (`termH TermPost ⊕ₕ miniRustBaseH`) to `baseTermEH`. -/
@[instance_reducible]
def baseTermEH_adequate (Prov : Type) {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF]
    (TermPost : TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝) :
    SEHandlerAdequate (baseTermH Prov TermPost) (baseTermEH Prov TermOk) where
  inv s := output_interp s.1 s.2
  adequate := by
    intro i s C Φ₁ Φ₂ Hhandle
    cases i with
    | inl info =>
      dsimp only [baseTermH, sumH, termH, baseTermEH] at Hhandle ⊢
      iintro Hterm Hout
      imod Hterm
      imod (hTerm info s.1 s.2) $$ [Hout Hterm] with %hok
      · isplitl [Hout] <;> iassumption
      exfalso
      exact Hhandle hok
    | inr q =>
      cases q with
      | panic _ =>
        dsimp only [baseTermH, sumH, miniRustBaseH]
        iintro ⟨⟩
      | write st text =>
        dsimp only [baseTermH, sumH, miniRustBaseH, baseTermEH] at Hhandle ⊢
        iintro Hw Hout
        imod Hw $$ Hout with ⟨Hout', Hϕ⟩
        imodintro
        iexists (), appendOutput st text s
        isplit
        · ipureintro; exact Hhandle
        · isplitl [Hout'] <;> iassumption
      | pick _ _ _ =>
        dsimp only [baseTermH, sumH, miniRustBaseH, baseTermEH] at Hhandle ⊢
        rcases Hhandle with ⟨x, hx⟩
        iintro Hall Hout
        imodintro
        iexists x, s
        isplit
        · ipureintro; exact hx
        · isplitl [Hout]
          · iexact Hout
          · iapply Hall
      | predict _ _ =>
        dsimp only [baseTermH, sumH, miniRustBaseH, baseTermEH] at Hhandle ⊢
        iintro ⟨%x, Hϕ⟩ Hout
        imodintro
        iexists x, s
        isplit
        · ipureintro; exact Hhandle x
        · isplitl [Hout] <;> iassumption

end BaseHandlers

/-! ## 4. Bounded I/O Safety & König's Lemma (`SafeStepsION` → `SafeStepsIO`) -/

section KonigBridge

/-- Single-step I/O-tracking tree safety given continuation predicate `next : S → String → String → Prop`. -/
def SafeStepsIOTree {Prov S ERes : Type}
    (next : S → String → String → Prop) (TermOk : ERes → String → String → Prop) :
    String → String → Specr.SpecTree Prov (Except ERes S) → Prop
  | out, err, .ret (.error e) => TermOk e out err
  | out, err, .ret (.ok s') => next s' out err
  | _, _, .vis (.panic _) _ => False
  | out, err, .vis (.write st text) k =>
    SafeStepsIOTree next TermOk
      (appendOutput st text (out, err)).1
      (appendOutput st text (out, err)).2
      (k ())
  | out, err, .vis (.pick _ _ _) k => ∀ x, SafeStepsIOTree next TermOk out err (k x)
  | out, err, .vis (.predict _ _) k => ∃ x, SafeStepsIOTree next TermOk out err (k x)

/-- Bounded `n`-step I/O-tracking operational safety predicate over `SpecTree`. -/
def SafeStepsION {Prov S ERes : Type} :
    Nat → (S → Specr.SpecTree Prov (Except ERes S)) → (ERes → String → String → Prop) →
    String → String → Specr.SpecTree Prov (Except ERes S) → Prop
  | 0, _, _, _, _, _ => True
  | n + 1, step, TermOk, out, err, t =>
    SafeStepsIOTree (fun s' out' err' => SafeStepsION n step TermOk out' err' (step s'))
      TermOk out err t

theorem SafeStepsIOTree.mono {Prov S ERes : Type}
    {next₁ next₂ : S → String → String → Prop} {TermOk : ERes → String → String → Prop}
    (h : ∀ s out err, next₁ s out err → next₂ s out err)
    {out err : String} {t : Specr.SpecTree Prov (Except ERes S)}
    (ht : SafeStepsIOTree next₁ TermOk out err t) :
    SafeStepsIOTree next₂ TermOk out err t := by
  induction t generalizing out err with
  | ret res =>
    cases res with
    | error _ => exact ht
    | ok s' => exact h s' out err ht
  | vis q k ih =>
    cases q with
    | panic _ => exact ht
    | write _ _ => exact ih () ht
    | pick _ _ _ => exact fun x => ih x (ht x)
    | predict _ _ =>
      rcases ht with ⟨x, hx⟩
      exact ⟨x, ih x hx⟩

theorem SafeStepsION_mono {Prov S ERes : Type}
    (step : S → Specr.SpecTree Prov (Except ERes S)) (TermOk : ERes → String → String → Prop) :
    ∀ {m n : Nat}, m ≤ n → ∀ {out err : String} {t : Specr.SpecTree Prov (Except ERes S)},
      SafeStepsION n step TermOk out err t → SafeStepsION m step TermOk out err t
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, 0, hle, _, _, _, _ => absurd hle (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, hle, _, _, _, ht =>
    SafeStepsIOTree.mono
      (fun _ _ _ => SafeStepsION_mono step TermOk (Nat.le_of_succ_le_succ hle)) ht

/-- Finite-branching predicate for `SpecTree`: every angelic `.predict` node has a finite list
cover of valid choices. -/
def FinitelyBranchingTree {Prov R : Type} : Specr.SpecTree Prov R → Prop
  | .ret _ => True
  | .vis (.panic _) _ => True
  | .vis (.write _ _) k => FinitelyBranchingTree (k ())
  | .vis (.pick _ _ _) k => ∀ x, FinitelyBranchingTree (k x)
  | .vis (.predict dom pred) k =>
    (∃ cs : List dom.Carrier, ∀ x, pred x = true → x ∈ cs) ∧
    ∀ x, FinitelyBranchingTree (k x)

/-- Predicate asserting that every `.ret (.ok s)` leaf reachable in `t` satisfies `P s`. -/
def TreePostSat {Prov ERes S : Type} (P : S → Prop) :
    Specr.SpecTree Prov (Except ERes S) → Prop
  | .ret (.ok s) => P s
  | .ret (.error _) => True
  | .vis _ k => ∀ r, TreePostSat P (k r)

private theorem exists_mem_forall_nat {α : Type} (P : α → Nat → Prop)
    (hanti : ∀ a {m n}, m ≤ n → P a n → P a m) :
    ∀ (xs : List α), (∀ n, ∃ a ∈ xs, P a n) → ∃ a ∈ xs, ∀ n, P a n
  | [], h => by
    obtain ⟨a, ha, _⟩ := h 0
    cases ha
  | a :: rest, h => by
    by_cases ha : ∀ n, P a n
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨n₀, hn₀⟩ := Classical.not_forall.mp ha
      have hrest : ∀ n, ∃ b ∈ rest, P b n := by
        intro n
        obtain ⟨b, hb, hbp⟩ := h (max n n₀)
        rcases List.mem_cons.mp hb with rfl | hb_rest
        · exact absurd (hanti b (Nat.le_max_right n n₀) hbp) hn₀
        · exact ⟨b, hb_rest, hanti b (Nat.le_max_left n n₀) hbp⟩
      obtain ⟨b, hb_rest, hball⟩ := exists_mem_forall_nat P hanti rest hrest
      exact ⟨b, List.mem_cons_of_mem a hb_rest, hball⟩

/-- König's lemma lifting bounded `∀ n, SafeStepsION n ...` to coinductive `SafeStepsIO` under
an inductive state invariant `Inv` ensuring finite branching on reachable states. -/
theorem safeStepsIO_of_safeStepsION_inv {Prov S ERes : Type}
    (step : S → Specr.SpecTree Prov (Except ERes S)) (TermOk : ERes → String → String → Prop)
    (Inv : S → Prop)
    {out₀ err₀ : String} {t₀ : Specr.SpecTree Prov (Except ERes S)}
    (hfb₀ : FinitelyBranchingTree t₀)
    (hInv₀ : TreePostSat Inv t₀)
    (hfb_step : ∀ s, Inv s → FinitelyBranchingTree (step s))
    (hInv_step : ∀ s, Inv s → TreePostSat Inv (step s))
    (hsafe : ∀ n, SafeStepsION n step TermOk out₀ err₀ t₀) :
    Specr.SafeStepsIO step TermOk out₀ err₀ t₀ := by
  let Cand : String → String → Specr.SpecTree Prov (Except ERes S) → Prop :=
    fun out err t => FinitelyBranchingTree t ∧ TreePostSat Inv t ∧ ∀ n, SafeStepsION n step TermOk out err t
  refine Specr.SafeStepsIO.coinduct step TermOk Cand ?_ out₀ err₀ t₀ ⟨hfb₀, hInv₀, hsafe⟩
  rintro out err t ⟨hfb, hinv, hall⟩
  cases t with
  | ret res =>
    cases res with
    | error e => exact Or.inl ⟨e, hall 1, rfl⟩
    | ok s' =>
      exact Or.inr (Or.inl ⟨s', ⟨hfb_step s' hinv, hInv_step s' hinv, fun n => hall (n + 1)⟩, rfl⟩)
  | vis q k =>
    cases q with
    | panic _ => exact False.elim (hall 1)
    | write st text =>
      cases st
      · refine Or.inr (Or.inr (Or.inl ⟨.Stdout, text, k, ⟨hfb, hinv (), fun n => ?_⟩, rfl⟩))
        have hk : SafeStepsION (n + 1) step TermOk (out ++ text) err (k ()) := hall (n + 1)
        exact SafeStepsION_mono step TermOk (Nat.le_succ n) hk
      · refine Or.inr (Or.inr (Or.inl ⟨.Stderr, text, k, ⟨hfb, hinv (), fun n => ?_⟩, rfl⟩))
        have hk : SafeStepsION (n + 1) step TermOk out (err ++ text) (k ()) := hall (n + 1)
        exact SafeStepsION_mono step TermOk (Nat.le_succ n) hk
    | pick dom distr pred =>
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨dom, distr, pred, k,
        fun x => ⟨hfb x, hinv x, fun n => ?_⟩, rfl⟩)))
      exact SafeStepsION_mono step TermOk (Nat.le_succ n) (t := k x) (hall (n + 1) x)
    | predict dom pred =>
      rcases hfb with ⟨⟨cs, hcs⟩, hfk⟩
      let xs : List { x : dom.Carrier // pred x = true } :=
        cs.filterMap (fun a => if h : pred a = true then some ⟨a, h⟩ else none)
      have hxs : ∀ x : { x : dom.Carrier // pred x = true }, x ∈ xs := by
        intro ⟨a, ha⟩
        exact List.mem_filterMap.mpr ⟨a, hcs a ha, by simp [ha]⟩
      have hfin : ∀ n, ∃ x ∈ xs, SafeStepsION n step TermOk out err (k x) := by
        intro n
        obtain ⟨x, hx⟩ := hall (n + 1)
        exact ⟨x, hxs x, SafeStepsION_mono step TermOk (Nat.le_succ n) hx⟩
      obtain ⟨x, _, hx_all⟩ := exists_mem_forall_nat (fun x n => SafeStepsION n step TermOk out err (k x))
        (fun x _ _ hle => SafeStepsION_mono step TermOk hle) xs hfin
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨dom, pred, k, ⟨x, ⟨hfk x, hinv x, hx_all⟩⟩, rfl⟩)))

theorem safeSteps_of_safeStepsIO {Prov S ERes : Type}
    {step : S → Specr.SpecTree Prov (Except ERes S)} {TermOk : ERes → Prop}
    {out₀ err₀ : String} {t₀ : Specr.SpecTree Prov (Except ERes S)}
    (h : Specr.SafeStepsIO step (fun e _ _ => TermOk e) out₀ err₀ t₀) :
    Specr.SafeSteps step TermOk t₀ :=
  Specr.SafeStepsIO.toSafeSteps h

end KonigBridge

/-! ## 5. Base Contrapositive `exec` Bridge & Whole-Step `IrisITree` Adequacy -/

section BaseAdequacy

/-- Trigger a `Specr.MiniRustSig Prov` request inside any effect stack containing `miniRustBaseE Prov`. -/
def triggerMiniRustBase {Prov : Type} {GE : ITree.Effect.{0}} [miniRustBaseE Prov -< GE]
    (q : (Specr.MiniRustSig Prov).Req) : ITree.ITree GE ((Specr.MiniRustSig Prov).Resp q) :=
  (miniRustBaseE Prov).trigger q

/-- Coinductive `ITree` iterating `step : S → SpecTree Prov (Except TerminationInfo S)`
with a `stepE` tick before each subsequent machine transition. -/
def stepLoopITree {Prov S : Type}
    (step : S → Specr.SpecTree Prov (Except TerminationInfo S))
    (t₀ : Specr.SpecTree Prov (Except TerminationInfo S)) :
    ITree.ITree (stepE ⊕ₑ miniRustBaseTermE Prov) PEmpty :=
  ITree.ITree.iter (fun t => do
    let s' ← embedResultITree triggerMiniRustBase t
    StepE.step
    return Sum.inl (step s')) t₀

/-- Contrapositive single-tree bridge: `¬ SafeStepsIOTree` yields an `exec` trace reaching `next`
or terminating badly (`p` postcondition), preserving any state invariant `Pst` invariant under
`hin.putState`. -/
theorem exec_of_not_safeStepsIOTree {Prov S : Type}
    {GE : ITree.Effect.{0}} {GR σ : Type}
    [termE -< GE] [miniRustBaseE Prov -< GE]
    {sub : miniRustBaseTermE Prov -< GE}
    {TermOk : TerminationInfo → String → String → Prop}
    (eh : ITree.Exec.EHandler GE GE GR σ)
    (hin : @ITree.Exec.InEH (miniRustBaseTermE Prov) GE GE GR (String × String) σ sub
      (baseTermEH Prov TermOk).toEHandler eh)
    (hsub_term : ∀ info, (termE.trigger info : ITree.ITree GE PEmpty) =
      @ITree.Effect.trigger (miniRustBaseTermE Prov) GE sub (.inl info))
    (hsub_base : ∀ q, ((miniRustBaseE Prov).trigger q : ITree.ITree GE ((miniRustBaseE Prov).O q)) =
      @ITree.Effect.trigger (miniRustBaseTermE Prov) GE sub (.inr q))
    {Pst : σ → Prop}
    (hPst : ∀ io st, Pst st → Pst (hin.putState io st))
    {next : S → String → String → Prop}
    {k_ok : S → ITree.ITree GE GR}
    {p : ITree.ITree GE GR → σ → Prop}
    (hnext : ∀ s' st, Pst st → ¬ next s' (hin.getState st).1 (hin.getState st).2 →
      ITree.Exec.exec eh (k_ok s') st p) :
    ∀ (t : Specr.SpecTree Prov (Except TerminationInfo S)) (st : σ),
      Pst st →
      ¬ SafeStepsIOTree next TermOk (hin.getState st).1 (hin.getState st).2 t →
      ITree.Exec.exec eh
        (embedResultITree triggerMiniRustBase t >>= k_ok) st p := by
  letI : miniRustBaseTermE Prov -< GE := sub
  letI : ITree.Exec.InEH (baseTermEH Prov TermOk).toEHandler eh := hin
  intro t
  induction t with
  | ret res =>
    intro st hst hnot
    cases res with
    | ok s' =>
      simp only [embedResultITree, pure_bind]
      exact hnext s' st hst hnot
    | error info =>
      simp only [embedResultITree, TermE.term_bind]
      unfold TermE.term
      rw [hsub_term info]
      apply ITree.Exec.exec.trigger (baseTermEH Prov TermOk).toEHandler
      simpa [SafeStepsIOTree, baseTermEH] using hnot
  | vis q k ih =>
    intro st hst hnot
    simp only [embedResultITree]
    rw [bind_assoc]
    cases q with
    | panic msg =>
      dsimp only [triggerMiniRustBase]
      rw [hsub_base (.panic msg)]
      apply ITree.Exec.exec.trigger (baseTermEH Prov TermOk).toEHandler
      trivial
    | write writeSt text =>
      dsimp only [triggerMiniRustBase]
      rw [hsub_base (.write writeSt text)]
      apply ITree.Exec.exec.dup
      apply ITree.Exec.exec.trigger (baseTermEH Prov TermOk).toEHandler
      change ITree.Exec.exec eh _ (hin.putState (appendOutput writeSt text (hin.getState st)) st) p
      have hget : hin.getState (hin.putState (appendOutput writeSt text (hin.getState st)) st) =
          appendOutput writeSt text (hin.getState st) := hin.get_put _ _
      apply ih () (hin.putState (appendOutput writeSt text (hin.getState st)) st) (hPst _ st hst)
      rw [hget]
      exact hnot
    | pick dom distr pred =>
      dsimp only [triggerMiniRustBase]
      rw [hsub_base (.pick dom distr pred)]
      apply ITree.Exec.exec.dup
      apply ITree.Exec.exec.trigger (baseTermEH Prov TermOk).toEHandler
      obtain ⟨x, hx⟩ := Classical.not_forall.mp hnot
      refine ⟨x, ?_⟩
      change ITree.Exec.exec eh _ (hin.putState (hin.getState st) st) p
      rw [hin.put_get]
      exact ih x st hst hx
    | predict dom pred =>
      dsimp only [triggerMiniRustBase]
      rw [hsub_base (.predict dom pred)]
      apply ITree.Exec.exec.dup
      apply ITree.Exec.exec.trigger (baseTermEH Prov TermOk).toEHandler
      intro x
      change ITree.Exec.exec eh _ (hin.putState (hin.getState st) st) p
      rw [hin.put_get]
      exact ih x st hst (fun h => hnot ⟨x, h⟩)

/-- Contrapositive bounded-step bridge: `¬ SafeStepsION` implies an adversarial `exec` trace
on `stepLoopITree` with `n` step credits reaching `False`. -/
theorem exec_of_not_safeStepsION {Prov S : Type}
    (step : S → Specr.SpecTree Prov (Except TerminationInfo S))
    (TermOk : TerminationInfo → String → String → Prop) :
    ∀ (n steps : Nat) (out err : String) (t : Specr.SpecTree Prov (Except TerminationInfo S)),
      ¬ SafeStepsION n step TermOk out err t →
      ITree.Exec.exec
        ((stepEH (fun _ => 1) ⊕ₛₑₕ baseTermEH Prov TermOk).toEHandler)
        (stepLoopITree step t)
        ((ULift.up steps, ULift.up n), (out, err))
        (fun _ _ => False) := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ hnot
    exact absurd trivial hnot
  | succ n ih =>
    intro steps out err t hnot
    unfold stepLoopITree
    rw [ITree.ITree.iter]
    simp only [bind_assoc]
    let hinRefl := @ITree.Exec.inEHRefl (miniRustBaseTermE Prov)
      (stepE ⊕ₑ miniRustBaseTermE Prov) PEmpty (String × String)
      (baseTermEH Prov TermOk).toEHandler
    let hinBase : @ITree.Exec.InEH (miniRustBaseTermE Prov)
        (stepE ⊕ₑ miniRustBaseTermE Prov) (stepE ⊕ₑ miniRustBaseTermE Prov) PEmpty
        (String × String) ((ULift Nat × ULift Nat) × (String × String))
        (@ITree.instSubSumR (miniRustBaseTermE Prov) (miniRustBaseTermE Prov) stepE
          (@ITree.instSubeffect (miniRustBaseTermE Prov)))
        (baseTermEH Prov TermOk).toEHandler
        ((stepEH (fun _ => 1) ⊕ₛₑₕ baseTermEH Prov TermOk).toEHandler) :=
      @ITree.Exec.sumInSEHR
        (miniRustBaseTermE Prov) stepE (miniRustBaseTermE Prov)
        (stepE ⊕ₑ miniRustBaseTermE Prov) PEmpty
        (String × String) (ULift Nat × ULift Nat) (String × String)
        (@ITree.instSubeffect (miniRustBaseTermE Prov))
        (baseTermEH Prov TermOk).toEHandler (stepEH (fun _ => 1)) (baseTermEH Prov TermOk)
        hinRefl
    have hstep := exec_of_not_safeStepsIOTree (Prov := Prov) (S := S)
      (TermOk := TermOk)
      (eh := (stepEH (fun _ => 1) ⊕ₛₑₕ baseTermEH Prov TermOk).toEHandler)
      hinBase
      (fun _ => rfl)
      (fun _ => rfl)
      (Pst := fun st => st.1 = (ULift.up steps, ULift.up (n + 1)))
      (hPst := fun _ _ h => h)
      (next := fun s' out' err' => SafeStepsION n step TermOk out' err' (step s'))
      (k_ok := fun s' => StepE.step >>= fun _ => stepLoopITree step (step s'))
      (p := fun _ _ => False)
      (fun s' st hst hnext => by
        rcases st with ⟨st_step, ⟨out', err'⟩⟩
        dsimp only at hst
        subst hst
        apply ITree.Effects.exec_step (fun _ => 1)
        · simp
        · simpa using ih (steps + 1) out' err' (step s') hnext)
      t ((ULift.up steps, ULift.up (n + 1)), (out, err))
      rfl
      hnot
    simpa [stepLoopITree] using hstep

/-- Closed bounded `SafeStepsION` adequacy directly from upstream `IrisITree.wpi_adequate_pure`,
supporting `numLC` user later credits alongside the `n` per-step later credits. -/
theorem wpi_stepLoop_safeStepsION {Prov S : Type} {GF : BundledGFunctors}
    [InvGpreS GF] [OutputPreG GF]
    (step : S → Specr.SpecTree Prov (Except TerminationInfo S))
    (TermOk : TerminationInfo → String → String → Prop)
    (out₀ err₀ : String)
    (t₀ : Specr.SpecTree Prov (Except TerminationInfo S))
    (numLC : Nat)
    (hWP : ∀ (_ : InvGS_gen .hasLC GF) (_ : OutputGS GF),
      iprop(£ numLC ∗ output_is .Stdout out₀ ∗ output_is .Stderr err₀) ⊢
        |={⊤}=> ∃ (TermPost : TerminationInfo → IProp GF),
          ⌜∀ info out err,
            iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝⌝ ∗
          WPi (stepLoopITree step t₀) @>
            (stepH BI.later ⊕ₕ baseTermH Prov TermPost); ⊤ {{ _v, False }}) :
    ∀ n, SafeStepsION n step TermOk out₀ err₀ t₀ := by
  intro n
  apply Classical.byContradiction
  intro hnot
  have hexec := exec_of_not_safeStepsION step TermOk n 0 out₀ err₀ t₀ hnot
  exact IrisITree.wpi_adequate_pure (GF := GF) .hasLC (n + numLC) ⊤
    ((stepEH (fun _ => 1) ⊕ₛₑₕ baseTermEH Prov TermOk).toEHandler)
    (stepLoopITree step t₀)
    ((ULift.up 0, ULift.up n), (out₀, err₀))
    (fun _ _ => False)
    False
    hexec
    (fun Hinv => by
      iintro Hlc
      icases lc_split.mp $$ Hlc with ⟨Hlc_n, Hlc_user⟩
      ihave Halloc := output_alloc (GF := GF) out₀ err₀
      imod (BIUpdateFUpdate.fupd_of_bupd (E := ⊤) (P := _)) $$ Halloc
        with ⟨%HoutGS, Hauth, Hout, Herr⟩
      imod (hWP Hinv HoutGS) $$ [Hlc_user Hout Herr] with ⟨%TermPost, %hTerm, Hwpi⟩
      · isplitl [Hlc_user]; · iexact Hlc_user
        isplitl [Hout] <;> iassumption
      letI A_base : SEHandlerAdequate (baseTermH Prov TermPost) (baseTermEH Prov TermOk) :=
        baseTermEH_adequate Prov TermPost TermOk hTerm
      letI A_all : EHandlerAdequate
          (GE := stepE ⊕ₑ miniRustBaseTermE Prov) (R := PEmpty)
          (stepH BI.later ⊕ₕ baseTermH Prov TermPost)
          ((stepEH (fun _ => 1) ⊕ₛₑₕ baseTermEH Prov TermOk).toEHandler) := inferInstance
      imodintro
      iexists (stepH BI.later ⊕ₕ baseTermH Prov TermPost), A_all, (fun _ => iprop(False))
      isplitl [Hwpi]; · iexact Hwpi
      isplitl [Hlc_n Hauth]
      · simp only [EHandlerAdequate.inv.eq_def, A_all, inferInstance, EH_of_SEH_adequate,
          SEHandlerAdequate.inv.eq_def, sumSEH_adequate, stepEH_later_adequate, A_base,
          baseTermEH_adequate]
        isplit; · ipureintro; trivial
        isplitl [Hlc_n] <;> iassumption
      · iintro %_ %_ %_ %_ %hF _ _
        exfalso; exact hF)

end BaseAdequacy

end MiniRust.Iris
