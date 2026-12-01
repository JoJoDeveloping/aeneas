import Iris
import Specr.ITree
import MiniRustSpec.Lang.Machine

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std Specr MiniRust

section LogicalHandler

/-- Iris-Lean logical effect handler for an effect signature `E` in `IProp GF`. -/
structure iHandler (E : EffectSig) (GF : BundledGFunctors) where
  handle : (q : E.Req) → (E.Resp q → IProp GF) → IProp GF
  mono : ∀ q (Φ Ψ : E.Resp q → IProp GF),
    ⊢ (∀ r, Φ r -∗ Ψ r) -∗ handle q Φ -∗ handle q Ψ
  handle_ne : ∀ q {n} {Φ Ψ : E.Resp q → IProp GF},
    (∀ r, Φ r ≡{n}≡ Ψ r) → handle q Φ ≡{n}≡ handle q Ψ

namespace iHandler

/-- External monotonicity derived from internal wand monotonicity. -/
theorem mono_ext {E : EffectSig} {GF : BundledGFunctors} (H : iHandler E GF)
    (q : E.Req) {Φ Ψ : E.Resp q → IProp GF} (h : ∀ r, Φ r ⊢ Ψ r) :
    H.handle q Φ ⊢ H.handle q Ψ := by
  iintro Hh
  iapply H.mono $$ [] Hh
  iintro %r Hr
  iapply h $$ Hr

/-- Frame a resource context `C` into `H.handle` when `C` turns `Φ` into `Ψ`. -/
theorem frame_wand {E : EffectSig} {GF : BundledGFunctors} (H : iHandler E GF)
    (q : E.Req) {C : IProp GF} {Φ Ψ : E.Resp q → IProp GF}
    (h : ∀ r, iprop(C ∗ Φ r) ⊢ Ψ r) :
    iprop(C ∗ H.handle q Φ) ⊢ H.handle q Ψ := by
  iintro ⟨HC, Hh⟩
  iapply H.mono $$ [HC] Hh
  iintro %r Hr
  iapply h
  isplitl [HC] <;> iassumption

/-- Disjoint sum of two logical handlers (`Program Logics à la Carte`). -/
def sum {E₁ E₂ : EffectSig} {GF : BundledGFunctors}
    (H₁ : iHandler E₁ GF) (H₂ : iHandler E₂ GF) : iHandler (E₁ ⊕ₑ E₂) GF where
  handle
    | .inl q₁, Φ => H₁.handle q₁ Φ
    | .inr q₂, Φ => H₂.handle q₂ Φ
  mono := by
    intro q Φ Ψ
    cases q with
    | inl q₁ => exact H₁.mono q₁ Φ Ψ
    | inr q₂ => exact H₂.mono q₂ Φ Ψ
  handle_ne := by
    intro q n Φ Ψ h
    cases q with
    | inl q₁ => exact H₁.handle_ne q₁ h
    | inr q₂ => exact H₂.handle_ne q₂ h

end iHandler

instance : Std.TransOrd DynWrite where
  eq_swap {a b} := by cases a <;> cases b <;> rfl
  isLE_trans {a b c} h1 h2 := by
    cases a <;> cases b <;> cases c <;> revert h1 h2 <;> decide

instance : Std.LawfulEqOrd DynWrite where
  eq_of_compare {a b} h := by
    cases a <;> cases b <;> revert h <;> decide

/-- Map representation for per-stream (`Stdout`/`Stderr`) ghost output state. -/
abbrev OutputMapF (V : Type _) := Std.ExtTreeMap DynWrite V compare

/-- Pre-instantiation camera requirement for output stream ghost state. -/
abbrev OutputPreG (GF : BundledGFunctors) := GhostMapG GF DynWrite String OutputMapF

/-- Instantiated ghost state for tracking `Stdout` and `Stderr` output strings. -/
class OutputGS (GF : BundledGFunctors) extends OutputPreG GF where
  output_name : GName

/-- Ghost map contents corresponding to accumulated `Stdout` and `Stderr` strings. -/
def outputMap (out err : String) : OutputMapF String :=
  Std.insert (Std.insert (∅ : OutputMapF String) DynWrite.Stdout out) DynWrite.Stderr err

/-- Authoritative output-stream ghost state (held by adequacy). -/
def output_interp {GF : BundledGFunctors} [G : OutputGS GF] (out err : String) : IProp GF :=
  iprop(G.output_name ↪●MAP (outputMap out err))

/-- Exclusive token asserting the current accumulated string for stream `st`. -/
def output_is {GF : BundledGFunctors} [G : OutputGS GF] (st : DynWrite) (s : String) : IProp GF :=
  iprop(G.output_name ↪◯MAP[st] s)

theorem output_alloc {GF : BundledGFunctors} [OutputPreG GF] (out err : String) :
    ⊢@{IProp GF} |==> ∃ (G : OutputGS GF),
      @output_interp GF G out err ∗ @output_is GF G .Stdout out ∗ @output_is GF G .Stderr err := by
  istart
  ihave Halloc := ghost_map_alloc_empty (GF := GF) (K := DynWrite) (V := String) (H := OutputMapF)
  imod Halloc with ⟨%γ, Hγ⟩
  ihave H1 := ghost_map_insert (γ := γ) DynWrite.Stdout out (get?_empty DynWrite.Stdout) $$ Hγ
  imod H1 with ⟨Hγ, Hout⟩
  have hne : get? (Std.insert (∅ : OutputMapF String) DynWrite.Stdout out) DynWrite.Stderr = none := by
    rw [get?_insert_ne (by decide), get?_empty]
  ihave H2 := ghost_map_insert (γ := γ) DynWrite.Stderr err hne $$ Hγ
  imod H2 with ⟨Hγ, Herr⟩
  let inst : OutputGS GF := ⟨γ⟩
  iexists inst
  imodintro
  unfold output_interp output_is outputMap
  isplitl [Hγ]
  · iexact Hγ
  · isplitl [Hout] <;> iassumption

theorem output_agree {GF : BundledGFunctors} [OutputGS GF]
    (st : DynWrite) (out err s : String) :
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
    (st : DynWrite) (out err s text : String) :
    ⊢@{IProp GF} output_interp out err -∗ output_is st s ==∗
      iprop(⌜s = (match st with | .Stdout => out | .Stderr => err)⌝ ∗
      output_interp
        (match st with | .Stdout => out ++ text | .Stderr => out)
        (match st with | .Stdout => err | .Stderr => err ++ text) ∗
      output_is st (s ++ text)) := by
  unfold output_interp output_is
  iintro Hauth Hfrag
  ihave %h := ghost_map_lookup $$ Hauth Hfrag
  ihave Hup := ghost_map_update (s ++ text) $$ Hauth Hfrag
  imod Hup with ⟨Hauth', Hfrag'⟩
  imodintro
  cases st <;> dsimp only
  · simp [outputMap, get?_insert_ne, get?_insert_eq] at h
    subst h
    have hmap : outputMap (out ++ text) err = Std.insert (outputMap out err) DynWrite.Stdout (out ++ text) := by
      apply Std.ExtTreeMap.ext_getElem?
      intro k
      cases k <;> rfl
    rw [hmap]
    isplitr
    · ipureintro; rfl
    · isplitl [Hauth'] <;> iassumption
  · simp [outputMap, get?_insert_eq] at h
    subst h
    have hmap : outputMap out (err ++ text) = Std.insert (outputMap out err) DynWrite.Stderr (err ++ text) := by
      apply Std.ExtTreeMap.ext_getElem?
      intro k
      cases k <;> rfl
    rw [hmap]
    isplitr
    · ipureintro; rfl
    · isplitl [Hauth'] <;> iassumption

/-- Base logical effect handler for `MiniRustSig Prov` over `IProp GF`
(`panic ↦ False`, `write st text ↦ |={⊤, ∅}=> ∃ s, output_is st s ∗ (output_is st (s ++ text) ={∅, ⊤}=∗ Φ ())`,
`pick ↦ ∀ x, Φ x`, `predict ↦ ∃ x, Φ x`). -/
def base_iHandler (Prov : Type) {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] : iHandler (MiniRustSig Prov) GF where
  handle
    | .panic _, _ => iprop(False)
    | .write st text, Φ =>
        iprop(|={⊤, ∅}=> ∃ s, output_is st s ∗ (output_is st (s ++ text) ={∅, ⊤}=∗ Φ ()))
    | .pick _ _ _, Φ => iprop(∀ x, Φ x)
    | .predict _ _, Φ => iprop(∃ x, Φ x)
  mono := by
    intro q Φ Ψ
    cases q <;> dsimp only
    · iintro _ %Hf
      exfalso; exact Hf
    · iintro Hw Hupd
      imod Hupd with ⟨%s, Hs, Hk⟩
      imodintro
      iexists s
      isplitl [Hs]
      · iexact Hs
      · iintro Hs'
        ihave Hφ := Hk $$ Hs'
        imod Hφ
        imodintro
        ispecialize Hw $$ %()
        iapply Hw $$ Hφ
    · iintro Hw Hφ %x
      iapply Hw $$ (Hφ $$ %x)
    · iintro Hw ⟨%x, Hφ⟩
      iexists x
      iapply Hw $$ Hφ
  handle_ne := by
    intro q n Φ Ψ h
    cases q with
    | panic _ => exact .rfl
    | write st text =>
      refine fupd_ne.ne <| exists_ne fun s => sep_ne.ne .rfl ?_
      exact wand_ne.ne .rfl (fupd_ne.ne (h ()))
    | pick _ _ _ => exact forall_ne fun x => h x
    | predict _ _ => exact exists_ne fun x => h x

/-- Convenience lemma for discharging `base_iHandler.handle (.write st text) Φ`. -/
theorem base_iHandler_write (Prov : Type) {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] (st : DynWrite) (s text : String) (Φ : Unit → IProp GF) :
    ⊢@{IProp GF} output_is st s -∗ (output_is st (s ++ text) ={⊤}=∗ Φ ()) -∗
      (base_iHandler Prov).handle (.write st text) Φ := by
  iintro Hs Hk
  dsimp [base_iHandler]
  ihave Hmask := fupd_mask_intro (PROP := IProp GF) (E1 := ⊤) (E2 := ∅)
    (P := iprop(∃ s', output_is st s' ∗ (output_is st (s' ++ text) ={∅, ⊤}=∗ Φ ())))
    (fun _ h => absurd h CoPset.mem_empty)
  iapply Hmask
  iintro Hclose
  iexists s
  isplitl [Hs]
  · iexact Hs
  · iintro Hs'
    imod Hclose
    iapply Hk $$ Hs'

end LogicalHandler

section SingleStepWP

/-- Termination postcondition requiring `.MachineStop`. -/
def TermOkPred : TerminationInfo → Prop
  | .MachineStop => True
  | _ => False

/-- Termination postcondition allowing `.MachineStop` and `.MemoryLeak`. -/
def TermOkModLeakPred : TerminationInfo → Prop
  | .MachineStop | .MemoryLeak => True
  | _ => False

def TermOkPost {GF : BundledGFunctors} (info : TerminationInfo) : IProp GF :=
  iprop(⌜TermOkPred info⌝)

def TermOkModLeakPost {GF : BundledGFunctors} (info : TerminationInfo) : IProp GF :=
  iprop(⌜TermOkModLeakPred info⌝)

/-- Single-step Iris-Lean weakest precondition over a finite `ITree E (Except TerminationInfo α)`
with fancy updates `|={⊤}=>` at returns and events. -/
def iwp_itree {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ITree E (Except TerminationInfo α)) (Φ : α → IProp GF) : IProp GF :=
  match t with
  | .ret (.ok a) => iprop(|={⊤}=> Φ a)
  | .ret (.error info) => iprop(|={⊤}=> TermPost info)
  | .vis q k => iprop(|={⊤}=> H.handle q (fun r => iwp_itree H TermPost (k r) Φ))

theorem iwp_itree_ne {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ITree E (Except TerminationInfo α)) {n : Nat} {Φ Ψ : α → IProp GF}
    (h : ∀ a, Φ a ≡{n}≡ Ψ a) :
    iwp_itree H TermPost t Φ ≡{n}≡ iwp_itree H TermPost t Ψ := by
  induction t with
  | ret res =>
    cases res with
    | ok a => exact BIFUpdate.ne.ne (h a)
    | error _ => exact .rfl
  | vis q k ih =>
    exact BIFUpdate.ne.ne (H.handle_ne q fun r => ih r)

instance iwp_itree_nonExpansive {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ITree E (Except TerminationInfo α)) :
    NonExpansive (iwp_itree H TermPost t) where
  ne _ _ _ h := iwp_itree_ne H TermPost t h

theorem fupd_iwp_itree {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ITree E (Except TerminationInfo α)) (Φ : α → IProp GF) :
    iprop(|={⊤}=> iwp_itree H TermPost t Φ) ⊢ iwp_itree H TermPost t Φ := by
  cases t with
  | ret res =>
    cases res with
    | ok a => exact BIFUpdate.trans
    | error info => exact BIFUpdate.trans
  | vis q k => exact BIFUpdate.trans

/-- Convenience rule for stepping `iwp_itree (base_iHandler Prov)` across a `.write` event. -/
theorem iwp_base_write {Prov : Type} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF]
    (TermPost : TerminationInfo → IProp GF) (st : DynWrite) (s text : String)
    (k : Unit → ITree (MiniRustSig Prov) (Except TerminationInfo α)) (Φ : α → IProp GF) :
    ⊢@{IProp GF} output_is st s -∗
      (output_is st (s ++ text) ={⊤}=∗ iwp_itree (base_iHandler Prov) TermPost (k ()) Φ) -∗
      iwp_itree (base_iHandler Prov) TermPost (.vis (.write st text) k) Φ := by
  have h := base_iHandler_write Prov st s text
    (fun (r : (MiniRustSig Prov).Resp (.write st text)) =>
      iwp_itree (base_iHandler Prov) TermPost (k r) Φ)
  iintro Hs Hk
  dsimp only [iwp_itree]
  imodintro
  ihave Hdone := h $$ Hs Hk
  iexact Hdone

theorem iwp_itree_wand {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ITree E (Except TerminationInfo α)) (Φ Ψ : α → IProp GF) :
    ⊢ (∀ a, Φ a ={⊤}=∗ Ψ a) -∗ iwp_itree H TermPost t Φ -∗ iwp_itree H TermPost t Ψ := by
  induction t with
  | ret res =>
    cases res with
    | ok a =>
      dsimp only [iwp_itree]
      iintro Hw >Hφ
      iapply Hw $$ Hφ
    | error info =>
      dsimp only [iwp_itree]
      iintro _ >Ht
      imodintro; iexact Ht
  | vis q k ih =>
    dsimp only [iwp_itree]
    iintro Hw >Hh
    imodintro
    iapply H.mono $$ [Hw] Hh
    iintro %r Hr
    iapply ih $$ Hw Hr

theorem iwp_itree_mono {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ITree E (Except TerminationInfo α)) {Φ Ψ : α → IProp GF}
    (h : ∀ a, Φ a ⊢ Ψ a) :
    iwp_itree H TermPost t Φ ⊢ iwp_itree H TermPost t Ψ := by
  iintro Ht
  iapply iwp_itree_wand $$ [] Ht
  iintro %a Ha
  imodintro
  iapply h $$ Ha

theorem iwp_itree_fupd {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ITree E (Except TerminationInfo α)) (Φ : α → IProp GF) :
    iwp_itree H TermPost t (fun a => iprop(|={⊤}=> Φ a)) ⊢ iwp_itree H TermPost t Φ := by
  iintro Ht
  iapply iwp_itree_wand $$ [] Ht
  iintro %a Hφ
  iexact Hφ

theorem iwp_itree_frame_r {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ITree E (Except TerminationInfo α)) (Φ : α → IProp GF) (R : IProp GF) :
    ⊢ R -∗ iwp_itree H TermPost t Φ -∗ iwp_itree H TermPost t (fun a => iprop(Φ a ∗ R)) := by
  iintro HR Ht
  iapply iwp_itree_wand $$ [HR] Ht
  iintro %a Ha
  imodintro
  iframe HR Ha

theorem iwp_itree_frame_l {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ITree E (Except TerminationInfo α)) (R : IProp GF) (Φ : α → IProp GF) :
    ⊢ R -∗ iwp_itree H TermPost t Φ -∗ iwp_itree H TermPost t (fun a => iprop(R ∗ Φ a)) := by
  iintro HR Ht
  iapply iwp_itree_wand $$ [HR] Ht
  iintro %a Ha
  imodintro
  iframe HR Ha

theorem iwp_itree_bind_raw {E : EffectSig} {α β : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ITree E (Except TerminationInfo α))
    (f : α → ExceptT TerminationInfo (ITree E) β) (Φ : β → IProp GF) :
    iwp_itree H TermPost t (fun a => iwp_itree H TermPost (f a).run Φ) ⊢
      iwp_itree H TermPost (ITree.bind t (ExceptT.bindCont f)) Φ := by
  induction t with
  | ret res =>
    cases res with
    | ok a => exact fupd_iwp_itree H TermPost (f a).run Φ
    | error info => exact .rfl
  | vis q k ih =>
    dsimp only [iwp_itree, ITree.bind]
    exact BIFUpdate.mono (H.mono_ext q ih)

theorem iwp_itree_bind {E : EffectSig} {α β : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ExceptT TerminationInfo (ITree E) α)
    (f : α → ExceptT TerminationInfo (ITree E) β) (Φ : β → IProp GF) :
    iwp_itree H TermPost t.run (fun a => iwp_itree H TermPost (f a).run Φ) ⊢
      iwp_itree H TermPost (t >>= f).run Φ :=
  iwp_itree_bind_raw H TermPost t.run f Φ

section StatefulHandlers

/-- Operational handler soundness in `IProp GF`: every `H₁` obligation justifies stepping `opH`
under `iwp_itree H₂` while preserving `state_interp`. -/
def StatefulHandlerSound {E₁ E₂ : EffectSig} {S : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (state_interp : S → IProp GF)
    (opH : S → (q : E₁.Req) → ExceptT TerminationInfo (ITree E₂) (E₁.Resp q × S))
    (H₁ : iHandler E₁ GF) (H₂ : iHandler E₂ GF) (TermPost : TerminationInfo → IProp GF) : Prop :=
  ∀ s q (Φ : E₁.Resp q → IProp GF),
    iprop(state_interp s ∗ H₁.handle q Φ) ⊢
      iwp_itree H₂ TermPost (opH s q).run (fun (r, s') => iprop(state_interp s' ∗ Φ r))

/-- Interpret the left effect `E₁` in `E₁ ⊕ₑ E₂` using stateful handler `opH`. -/
def interpStateTree {E₁ E₂ : EffectSig} {S α : Type}
    (opH : S → (q : E₁.Req) → ExceptT TerminationInfo (ITree E₂) (E₁.Resp q × S)) :
    ITree (E₁ ⊕ₑ E₂) (Except TerminationInfo α) → S →
    ITree E₂ (Except TerminationInfo (α × S))
  | .ret (.ok a), s => .ret (.ok (a, s))
  | .ret (.error info), _ => .ret (.error info)
  | .vis (.inl q₁) k, s =>
    (opH s q₁).run >>= fun
      | .ok (resp, s') => interpStateTree opH (k resp) s'
      | .error info => .ret (.error info)
  | .vis (.inr q₂) k, s => .vis q₂ (fun r => interpStateTree opH (k r) s)

@[inline] def interpState {E₁ E₂ : EffectSig} {S α : Type}
    (opH : S → (q : E₁.Req) → ExceptT TerminationInfo (ITree E₂) (E₁.Resp q × S))
    (s : S) (t : ExceptT TerminationInfo (ITree (E₁ ⊕ₑ E₂)) α) :
    ExceptT TerminationInfo (ITree E₂) (α × S) :=
  ExceptT.mk (interpStateTree opH t.run s)

/-- Interpret the right effect `E₂` in `E₁ ⊕ₑ E₂` (matching `SharedMem.interpTree` and `SchedulerPool.interpConcTree`). -/
def interpStateTreeR {E₁ E₂ : EffectSig} {S α : Type}
    (opH : S → (q : E₂.Req) → ExceptT TerminationInfo (ITree E₁) (E₂.Resp q × S)) :
    ITree (E₁ ⊕ₑ E₂) (Except TerminationInfo α) → S →
    ITree E₁ (Except TerminationInfo (α × S))
  | .ret (.ok a), s => .ret (.ok (a, s))
  | .ret (.error info), _ => .ret (.error info)
  | .vis (.inl q₁) k, s => .vis q₁ (fun r => interpStateTreeR opH (k r) s)
  | .vis (.inr q₂) k, s =>
    (opH s q₂).run >>= fun
      | .ok (resp, s') => interpStateTreeR opH (k resp) s'
      | .error info => .ret (.error info)

theorem iwp_itree_elim_state_tree {E₁ E₂ : EffectSig} {S α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    {state_interp : S → IProp GF}
    {opH : S → (q : E₁.Req) → ExceptT TerminationInfo (ITree E₂) (E₁.Resp q × S)}
    {H₁ : iHandler E₁ GF} {H₂ : iHandler E₂ GF} {TermPost : TerminationInfo → IProp GF}
    (hSound : StatefulHandlerSound state_interp opH H₁ H₂ TermPost)
    (s : S) (t : ITree (E₁ ⊕ₑ E₂) (Except TerminationInfo α)) (Φ : α → IProp GF) :
    iprop(state_interp s ∗ iwp_itree (H₁.sum H₂) TermPost t Φ) ⊢
      iwp_itree H₂ TermPost (interpStateTree opH t s) (fun (a, s') => iprop(state_interp s' ∗ Φ a)) := by
  induction t generalizing s with
  | ret res =>
    cases res with
    | ok a =>
      dsimp only [interpStateTree, iwp_itree]
      iintro ⟨Hs, >Hφ⟩
      imodintro; iframe Hs Hφ
    | error info =>
      dsimp only [interpStateTree, iwp_itree]
      iintro ⟨_, Hinfo⟩
      iexact Hinfo
  | vis q k ih =>
    cases q with
    | inl q₁ =>
      change iprop(state_interp s ∗ |={⊤}=> H₁.handle q₁ (fun r => iwp_itree (H₁.sum H₂) TermPost (k r) Φ)) ⊢ _
      iintro ⟨Hs, Hh⟩
      iapply fupd_iwp_itree
      imod Hh
      ihave Hstep := hSound s q₁ (fun r => iwp_itree (H₁.sum H₂) TermPost (k r) Φ) $$ [Hs Hh]
      · iframe Hs Hh
      have hbind := iwp_itree_bind H₂ TermPost (opH s q₁)
        (fun p => ExceptT.mk (interpStateTree opH (k p.1) p.2))
        (fun (a, s') => iprop(state_interp s' ∗ Φ a))
      have heq : (opH s q₁ >>= fun p => ExceptT.mk (interpStateTree opH (k p.1) p.2)).run =
          interpStateTree opH (.vis (.inl q₁) k) s := by
        simp only [interpStateTree, Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk]
        exact congrArg (ITree.bind (opH s q₁).run) (funext fun x => by cases x with | ok p => rfl | error e => rfl)
      rw [heq] at hbind
      imodintro
      iapply hbind
      iapply iwp_itree_mono $$ Hstep
      intro p
      exact ih p.1 p.2
    | inr q₂ =>
      change iprop(state_interp s ∗ |={⊤}=> H₂.handle q₂ (fun r => iwp_itree (H₁.sum H₂) TermPost (k r) Φ)) ⊢ _
      dsimp only [interpStateTree, iwp_itree]
      iintro ⟨Hs, >Hh⟩
      imodintro
      iapply H₂.mono $$ [Hs] Hh
      iintro %r Hr
      iapply ih
      iframe Hs Hr

theorem iwp_itree_elim_state {E₁ E₂ : EffectSig} {S α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    {state_interp : S → IProp GF}
    {opH : S → (q : E₁.Req) → ExceptT TerminationInfo (ITree E₂) (E₁.Resp q × S)}
    {H₁ : iHandler E₁ GF} {H₂ : iHandler E₂ GF} {TermPost : TerminationInfo → IProp GF}
    (hSound : StatefulHandlerSound state_interp opH H₁ H₂ TermPost)
    (s : S) (t : ExceptT TerminationInfo (ITree (E₁ ⊕ₑ E₂)) α) (Φ : α → IProp GF) :
    iprop(state_interp s ∗ iwp_itree (H₁.sum H₂) TermPost t.run Φ) ⊢
      iwp_itree H₂ TermPost (interpState opH s t).run (fun (a, s') => iprop(state_interp s' ∗ Φ a)) :=
  iwp_itree_elim_state_tree hSound s t.run Φ

theorem iwp_itree_elim_state_tree_r {E₁ E₂ : EffectSig} {S α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    {state_interp : S → IProp GF}
    {opH : S → (q : E₂.Req) → ExceptT TerminationInfo (ITree E₁) (E₂.Resp q × S)}
    {H₁ : iHandler E₁ GF} {H₂ : iHandler E₂ GF} {TermPost : TerminationInfo → IProp GF}
    (hSound : StatefulHandlerSound state_interp opH H₂ H₁ TermPost)
    (s : S) (t : ITree (E₁ ⊕ₑ E₂) (Except TerminationInfo α)) (Φ : α → IProp GF) :
    iprop(state_interp s ∗ iwp_itree (H₁.sum H₂) TermPost t Φ) ⊢
      iwp_itree H₁ TermPost (interpStateTreeR opH t s) (fun (a, s') => iprop(state_interp s' ∗ Φ a)) := by
  induction t generalizing s with
  | ret res =>
    cases res with
    | ok a =>
      dsimp only [interpStateTreeR, iwp_itree]
      iintro ⟨Hs, >Hφ⟩
      imodintro; iframe Hs Hφ
    | error info =>
      dsimp only [interpStateTreeR, iwp_itree]
      iintro ⟨_, Hinfo⟩
      iexact Hinfo
  | vis q k ih =>
    cases q with
    | inl q₁ =>
      change iprop(state_interp s ∗ |={⊤}=> H₁.handle q₁ (fun r => iwp_itree (H₁.sum H₂) TermPost (k r) Φ)) ⊢ _
      dsimp only [interpStateTreeR, iwp_itree]
      iintro ⟨Hs, >Hh⟩
      imodintro
      iapply H₁.mono $$ [Hs] Hh
      iintro %r Hr
      iapply ih
      iframe Hs Hr
    | inr q₂ =>
      change iprop(state_interp s ∗ |={⊤}=> H₂.handle q₂ (fun r => iwp_itree (H₁.sum H₂) TermPost (k r) Φ)) ⊢ _
      iintro ⟨Hs, Hh⟩
      iapply fupd_iwp_itree
      imod Hh
      ihave Hstep := hSound s q₂ (fun r => iwp_itree (H₁.sum H₂) TermPost (k r) Φ) $$ [Hs Hh]
      · iframe Hs Hh
      have hbind := iwp_itree_bind H₁ TermPost (opH s q₂)
        (fun p => ExceptT.mk (interpStateTreeR opH (k p.1) p.2))
        (fun (a, s') => iprop(state_interp s' ∗ Φ a))
      have heq : (opH s q₂ >>= fun p => ExceptT.mk (interpStateTreeR opH (k p.1) p.2)).run =
          interpStateTreeR opH (.vis (.inr q₂) k) s := by
        simp only [interpStateTreeR, Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk]
        exact congrArg (ITree.bind (opH s q₂).run) (funext fun x => by cases x with | ok p => rfl | error e => rfl)
      rw [heq] at hbind
      imodintro
      iapply hbind
      iapply iwp_itree_mono $$ Hstep
      intro p
      exact ih p.1 p.2

end StatefulHandlers

end SingleStepWP

section StepIndexedWP

/-- Wrapper equipping any plain type `α` with the discrete OFE. -/
structure DiscreteO (α : Type _) where
  car : α

instance {α : Type _} : OFE (DiscreteO α) := OFE.ofDiscrete (DiscreteO α)
instance {α : Type _} : OFE.Discrete (DiscreteO α) := ⟨fun h => h⟩

instance discreteFun_nonExpansive {α β : Type _} [OFE β] (f : DiscreteO α → β) :
    NonExpansive f where
  ne _ _ _ h := by rw [h]

/-- Guarded single-step functor for `iwp_steps` with a mask-dropping `▷` between steps. -/
def iwpStepPre {E : EffectSig} {S : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (step : S → ITree E (Except TerminationInfo S))
    (Ψ : DiscreteO S → IProp GF) (s : DiscreteO S) : IProp GF :=
  iwp_itree H TermPost (step s.car) (fun s' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> Ψ ⟨s'⟩))

instance iwpStepPre_nonExpansive {E : EffectSig} {S : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (step : S → ITree E (Except TerminationInfo S)) :
    NonExpansive (iwpStepPre H TermPost step) where
  ne _ _ _ h s :=
    iwp_itree_ne H TermPost (step s.car) fun s' =>
      BIFUpdate.ne.ne (later_ne.ne (BIFUpdate.ne.ne (h ⟨s'⟩)))

instance iwpStepPre_monoPred {E : EffectSig} {S : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (step : S → ITree E (Except TerminationInfo S)) :
    BIMonoPred (iwpStepPre H TermPost step) where
  mono_pred {Φ Ψ} _ _ := by
    iintro #Hwand %s Hpre
    dsimp only [iwpStepPre] at *
    iapply iwp_itree_wand $$ [] Hpre
    iintro %s' Hupd
    imodintro
    iapply step_fupd_wand $$ Hupd
    iintro Hφ
    iapply Hwand $$ Hφ
  mono_pred_ne := ⟨fun _ _ _ h => by rw [h]; exact .rfl⟩

/-- Unbounded step-indexed multi-step weakest precondition via Iris's `bi_greatest_fixpoint`. -/
def iwp_steps {E : EffectSig} {S : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (step : S → ITree E (Except TerminationInfo S)) (s : S) : IProp GF :=
  bi_greatest_fixpoint (iwpStepPre H TermPost step) ⟨s⟩

theorem iwp_steps_unfold {E : EffectSig} {S : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (step : S → ITree E (Except TerminationInfo S)) (s : S) :
    iwp_steps H TermPost step s ⊢
      iwp_itree H TermPost (step s) (fun s' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> iwp_steps H TermPost step s')) :=
  greatest_fixpoint_unfold_mp (iwpStepPre H TermPost step)

theorem iwp_steps_coiter {E : EffectSig} {S : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (step : S → ITree E (Except TerminationInfo S)) (Inv : S → IProp GF) :
    ⊢ □ (∀ s, Inv s -∗ iwp_itree H TermPost (step s) (fun s' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> Inv s'))) -∗
      ∀ s, Inv s -∗ iwp_steps H TermPost step s := by
  iintro #Hinv %s HI
  unfold iwp_steps
  iapply greatest_fixpoint_coiter (F := iwpStepPre H TermPost step) (Φ := fun x : DiscreteO S => Inv x.car)
  · iintro !> %x Hx
    dsimp only [iwpStepPre]
    iapply Hinv $$ Hx
  · iexact HI

theorem iwp_steps_coind {E : EffectSig} {S : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (step : S → ITree E (Except TerminationInfo S)) (Inv : S → IProp GF) :
    ⊢ □ (∀ s, Inv s -∗
        iwp_itree H TermPost (step s)
          (fun s' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (Inv s' ∨ iwp_steps H TermPost step s')))) -∗
      ∀ s, Inv s -∗ iwp_steps H TermPost step s := by
  iintro #Hinv %s HI
  unfold iwp_steps
  iapply greatest_fixpoint_coind (F := iwpStepPre H TermPost step) (Φ := fun x : DiscreteO S => Inv x.car)
  · iintro !> %x Hx
    dsimp only [iwpStepPre]
    iapply Hinv $$ Hx
  · iexact HI

theorem iwp_steps_coind_entails {E : EffectSig} {S : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (step : S → ITree E (Except TerminationInfo S)) (Inv : S → IProp GF)
    (hInv : ∀ s, Inv s ⊢
      iwp_itree H TermPost (step s) (fun s' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> Inv s')))
    (s : S) :
    Inv s ⊢ iwp_steps H TermPost step s := by
  iintro HI
  iapply iwp_steps_coiter $$ [] HI
  iintro !> %s' Hs'
  iapply hInv $$ Hs'

theorem iwp_steps_elim {E₁ E₂ : EffectSig} {S₁ SState : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    {state_interp : SState → IProp GF}
    {opH : SState → (q : E₁.Req) → ExceptT TerminationInfo (ITree E₂) (E₁.Resp q × SState)}
    {H₁ : iHandler E₁ GF} {H₂ : iHandler E₂ GF} {TermPost : TerminationInfo → IProp GF}
    (hSound : StatefulHandlerSound state_interp opH H₁ H₂ TermPost)
    (step₁ : S₁ → ITree (E₁ ⊕ₑ E₂) (Except TerminationInfo S₁))
    (σ : SState) (s₁ : S₁) :
    iprop(state_interp σ ∗ iwp_steps (H₁.sum H₂) TermPost step₁ s₁) ⊢
      iwp_steps H₂ TermPost (fun (x, st) => interpStateTree opH (step₁ x) st) (s₁, σ) := by
  let Inv : S₁ × SState → IProp GF := fun (x, st) =>
    iprop(state_interp st ∗ iwp_steps (H₁.sum H₂) TermPost step₁ x)
  change Inv (s₁, σ) ⊢ _
  refine iwp_steps_coind_entails H₂ TermPost _ Inv (fun (x, st) => ?_) (s₁, σ)
  dsimp only [Inv]
  iintro ⟨Hst, Hsteps⟩
  ihave Hunf := iwp_steps_unfold (H₁.sum H₂) TermPost step₁ x $$ Hsteps
  ihave Helim := iwp_itree_elim_state_tree hSound st (step₁ x) _ $$ [Hst Hunf]
  · iframe Hst Hunf
  iapply iwp_itree_mono $$ Helim
  intro ⟨x', st'⟩
  exact step_fupd_frame_left

theorem iwp_steps_elim_r {E₁ E₂ : EffectSig} {S₁ SState : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    {state_interp : SState → IProp GF}
    {opH : SState → (q : E₂.Req) → ExceptT TerminationInfo (ITree E₁) (E₂.Resp q × SState)}
    {H₁ : iHandler E₁ GF} {H₂ : iHandler E₂ GF} {TermPost : TerminationInfo → IProp GF}
    (hSound : StatefulHandlerSound state_interp opH H₂ H₁ TermPost)
    (step₁ : S₁ → ITree (E₁ ⊕ₑ E₂) (Except TerminationInfo S₁))
    (σ : SState) (s₁ : S₁) :
    iprop(state_interp σ ∗ iwp_steps (H₁.sum H₂) TermPost step₁ s₁) ⊢
      iwp_steps H₁ TermPost (fun (x, st) => interpStateTreeR opH (step₁ x) st) (s₁, σ) := by
  let Inv : S₁ × SState → IProp GF := fun (x, st) =>
    iprop(state_interp st ∗ iwp_steps (H₁.sum H₂) TermPost step₁ x)
  change Inv (s₁, σ) ⊢ _
  refine iwp_steps_coind_entails H₁ TermPost _ Inv (fun (x, st) => ?_) (s₁, σ)
  dsimp only [Inv]
  iintro ⟨Hst, Hsteps⟩
  ihave Hunf := iwp_steps_unfold (H₁.sum H₂) TermPost step₁ x $$ Hsteps
  ihave Helim := iwp_itree_elim_state_tree_r hSound st (step₁ x) _ $$ [Hst Hunf]
  · iframe Hst Hunf
  iapply iwp_itree_mono $$ Helim
  intro ⟨x', st'⟩
  exact step_fupd_frame_left

end StepIndexedWP

section Adequacy

/-- Single-step tree safety given continuation predicate `next : S → Prop`. -/
def SafeStepsTree {Prov S ERes : Type}
    (next : S → Prop) (TermOk : ERes → Prop) :
    SpecTree Prov (Except ERes S) → Prop
  | .ret (.error e) => TermOk e
  | .ret (.ok s') => next s'
  | .vis (.panic _) _ => False
  | .vis (.write _ _) k => SafeStepsTree next TermOk (k ())
  | .vis (.pick _ _ _) k => ∀ x, SafeStepsTree next TermOk (k x)
  | .vis (.predict _ _) k => ∃ x, SafeStepsTree next TermOk (k x)

/-- Bounded `n`-step operational safety predicate over `SpecTree`. -/
def SafeStepsN {Prov S ERes : Type} :
    Nat → (S → SpecTree Prov (Except ERes S)) → (ERes → Prop) →
    SpecTree Prov (Except ERes S) → Prop
  | 0, _, _, _ => True
  | n + 1, step, TermOk, t =>
    SafeStepsTree (fun s' => SafeStepsN n step TermOk (step s')) TermOk t

theorem SafeStepsTree.mono {Prov S ERes : Type}
    {next₁ next₂ : S → Prop} {TermOk : ERes → Prop}
    (h : ∀ s, next₁ s → next₂ s)
    {t : SpecTree Prov (Except ERes S)}
    (ht : SafeStepsTree next₁ TermOk t) :
    SafeStepsTree next₂ TermOk t := by
  induction t with
  | ret res =>
    cases res with
    | error e => exact ht
    | ok s' => exact h s' ht
  | vis q k ih =>
    cases q with
    | panic msg => exact ht
    | write msg val => exact ih () ht
    | pick dom distr pred => exact fun x => ih x (ht x)
    | predict dom pred =>
      rcases ht with ⟨x, hx⟩
      exact ⟨x, ih x hx⟩

theorem SafeStepsN_mono {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S)) (TermOk : ERes → Prop) :
    ∀ {m n : Nat}, m ≤ n → ∀ {t : SpecTree Prov (Except ERes S)},
      SafeStepsN n step TermOk t → SafeStepsN m step TermOk t
  | 0, _, _, _, _ => trivial
  | _ + 1, 0, hle, _, _ => absurd hle (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, hle, _, ht =>
    SafeStepsTree.mono (fun _ => SafeStepsN_mono step TermOk (Nat.le_of_succ_le_succ hle)) ht

/-- Finite-branching predicate for `SpecTree`: every angelic `.predict` node has a finite list
cover of valid choices. -/
def FinitelyBranchingTree {Prov R : Type} : SpecTree Prov R → Prop
  | .ret _ => True
  | .vis (.panic _) _ => True
  | .vis (.write _ _) k => FinitelyBranchingTree (k ())
  | .vis (.pick _ _ _) k => ∀ x, FinitelyBranchingTree (k x)
  | .vis (.predict dom pred) k =>
    (∃ cs : List dom.Carrier, ∀ x, pred x = true → x ∈ cs) ∧
    ∀ x, FinitelyBranchingTree (k x)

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

/-- König's lemma lifting bounded `∀ n, SafeStepsN n ...` to coinductive `SafeSteps` under
finite-branching angelic choices. -/
theorem safeSteps_of_safeStepsN {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S)) (TermOk : ERes → Prop)
    {t₀ : SpecTree Prov (Except ERes S)}
    (hfb₀ : FinitelyBranchingTree t₀)
    (hfb_step : ∀ s, FinitelyBranchingTree (step s))
    (hsafe : ∀ n, SafeStepsN n step TermOk t₀) :
    SafeSteps step TermOk t₀ := by
  let Cand : SpecTree Prov (Except ERes S) → Prop :=
    fun t => FinitelyBranchingTree t ∧ ∀ n, SafeStepsN n step TermOk t
  refine SafeSteps.coinduct step TermOk Cand ?_ t₀ ⟨hfb₀, hsafe⟩
  rintro t ⟨hfb, hall⟩
  cases t with
  | ret res =>
    cases res with
    | error e => exact Or.inl ⟨e, hall 1, rfl⟩
    | ok s' => exact Or.inr (Or.inl ⟨s', ⟨hfb_step s', fun n => hall (n + 1)⟩, rfl⟩)
  | vis q k =>
    cases q with
    | panic _ => exact False.elim (hall 1)
    | write st text =>
      refine Or.inr (Or.inr (Or.inl ⟨st, text, k, ⟨hfb, fun n => ?_⟩, rfl⟩))
      exact SafeStepsN_mono step TermOk (Nat.le_succ n) (hall (n + 1))
    | pick dom distr pred =>
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨dom, distr, pred, k, fun x => ⟨hfb x, fun n => ?_⟩, rfl⟩)))
      exact SafeStepsN_mono step TermOk (Nat.le_succ n) (hall (n + 1) x)
    | predict dom pred =>
      rcases hfb with ⟨⟨cs, hcs⟩, hfk⟩
      let xs : List { x : dom.Carrier // pred x = true } :=
        cs.filterMap (fun a => if h : pred a = true then some ⟨a, h⟩ else none)
      have hxs : ∀ x : { x : dom.Carrier // pred x = true }, x ∈ xs := by
        intro ⟨a, ha⟩
        exact List.mem_filterMap.mpr ⟨a, hcs a ha, by simp [ha]⟩
      have hfin : ∀ n, ∃ x ∈ xs, SafeStepsN n step TermOk (k x) := by
        intro n
        obtain ⟨x, hx⟩ := hall (n + 1)
        exact ⟨x, hxs x, SafeStepsN_mono step TermOk (Nat.le_succ n) hx⟩
      obtain ⟨x, _, hx_all⟩ := exists_mem_forall_nat (fun x n => SafeStepsN n step TermOk (k x))
        (fun x _ _ hle => SafeStepsN_mono step TermOk hle) xs hfin
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨dom, pred, k, ⟨x, ⟨hfk x, hx_all⟩⟩, rfl⟩)))

/-- Single-step I/O-tracking tree safety given continuation predicate `next : S → String → String → Prop`. -/
def SafeStepsIOTree {Prov S ERes : Type}
    (next : S → String → String → Prop) (TermOk : ERes → String → String → Prop) :
    String → String → SpecTree Prov (Except ERes S) → Prop
  | out, err, .ret (.error e) => TermOk e out err
  | out, err, .ret (.ok s') => next s' out err
  | _, _, .vis (.panic _) _ => False
  | out, err, .vis (.write st text) k =>
    SafeStepsIOTree next TermOk
      (match st with | .Stdout => out ++ text | .Stderr => out)
      (match st with | .Stdout => err | .Stderr => err ++ text)
      (k ())
  | out, err, .vis (.pick _ _ _) k => ∀ x, SafeStepsIOTree next TermOk out err (k x)
  | out, err, .vis (.predict _ _) k => ∃ x, SafeStepsIOTree next TermOk out err (k x)

/-- Bounded `n`-step I/O-tracking operational safety predicate over `SpecTree`. -/
def SafeStepsION {Prov S ERes : Type} :
    Nat → (S → SpecTree Prov (Except ERes S)) → (ERes → String → String → Prop) →
    String → String → SpecTree Prov (Except ERes S) → Prop
  | 0, _, _, _, _, _ => True
  | n + 1, step, TermOk, out, err, t =>
    SafeStepsIOTree (fun s' out' err' => SafeStepsION n step TermOk out' err' (step s'))
      TermOk out err t

theorem SafeStepsIOTree.mono {Prov S ERes : Type}
    {next₁ next₂ : S → String → String → Prop} {TermOk : ERes → String → String → Prop}
    (h : ∀ s out err, next₁ s out err → next₂ s out err)
    {out err : String} {t : SpecTree Prov (Except ERes S)}
    (ht : SafeStepsIOTree next₁ TermOk out err t) :
    SafeStepsIOTree next₂ TermOk out err t := by
  induction t generalizing out err with
  | ret res =>
    cases res with
    | error e => exact ht
    | ok s' => exact h s' out err ht
  | vis q k ih =>
    cases q with
    | panic _ => exact ht
    | write st text => exact ih () ht
    | pick _ _ _ => exact fun x => ih x (ht x)
    | predict _ _ =>
      rcases ht with ⟨x, hx⟩
      exact ⟨x, ih x hx⟩

theorem SafeStepsION_mono {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S)) (TermOk : ERes → String → String → Prop) :
    ∀ {m n : Nat}, m ≤ n → ∀ {out err : String} {t : SpecTree Prov (Except ERes S)},
      SafeStepsION n step TermOk out err t → SafeStepsION m step TermOk out err t
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, 0, hle, _, _, _, _ => absurd hle (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, hle, _, _, _, ht =>
    SafeStepsIOTree.mono
      (fun _ _ _ => SafeStepsION_mono step TermOk (Nat.le_of_succ_le_succ hle)) ht

/-- Predicate asserting that every `.ret (.ok s)` leaf reachable in `t` satisfies `P s`. -/
def TreePostSat {Prov ERes S : Type} (P : S → Prop) : SpecTree Prov (Except ERes S) → Prop
  | .ret (.ok s) => P s
  | .ret (.error _) => True
  | .vis _ k => ∀ r, TreePostSat P (k r)

/-- König's lemma lifting bounded `∀ n, SafeStepsION n ...` to coinductive `SafeStepsIO` under
an inductive state invariant `Inv` ensuring finite branching on reachable states. -/
theorem safeStepsIO_of_safeStepsION_inv {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S)) (TermOk : ERes → String → String → Prop)
    (Inv : S → Prop)
    {out₀ err₀ : String} {t₀ : SpecTree Prov (Except ERes S)}
    (hfb₀ : FinitelyBranchingTree t₀)
    (hInv₀ : TreePostSat Inv t₀)
    (hfb_step : ∀ s, Inv s → FinitelyBranchingTree (step s))
    (hInv_step : ∀ s, Inv s → TreePostSat Inv (step s))
    (hsafe : ∀ n, SafeStepsION n step TermOk out₀ err₀ t₀) :
    SafeStepsIO step TermOk out₀ err₀ t₀ := by
  let Cand : String → String → SpecTree Prov (Except ERes S) → Prop :=
    fun out err t => FinitelyBranchingTree t ∧ TreePostSat Inv t ∧ ∀ n, SafeStepsION n step TermOk out err t
  refine SafeStepsIO.coinduct step TermOk Cand ?_ out₀ err₀ t₀ ⟨hfb₀, hInv₀, hsafe⟩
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

/-- König's lemma lifting bounded `∀ n, SafeStepsION n ...` to coinductive `SafeStepsIO` under
finite-branching angelic choices. -/
theorem safeStepsIO_of_safeStepsION {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S)) (TermOk : ERes → String → String → Prop)
    {out₀ err₀ : String} {t₀ : SpecTree Prov (Except ERes S)}
    (hfb₀ : FinitelyBranchingTree t₀)
    (hfb_step : ∀ s, FinitelyBranchingTree (step s))
    (hsafe : ∀ n, SafeStepsION n step TermOk out₀ err₀ t₀) :
    SafeStepsIO step TermOk out₀ err₀ t₀ :=
  safeStepsIO_of_safeStepsION_inv step TermOk (fun _ => True) hfb₀
    (by
      have htrue : ∀ t : SpecTree Prov (Except ERes S), TreePostSat (fun _ => True) t := by
        intro t; induction t with
        | ret res => cases res <;> trivial
        | vis _ _ ih => intro r; exact ih r
      exact htrue t₀)
    (fun s _ => hfb_step s)
    (fun s _ => by
      have htrue : ∀ t : SpecTree Prov (Except ERes S), TreePostSat (fun _ => True) t := by
        intro t; induction t with
        | ret res => cases res <;> trivial
        | vis _ _ ih => intro r; exact ih r
      exact htrue (step s))
    hsafe

private theorem pure_forall_entails {PROP : Type _} [BI PROP] {α : Type _} (φ : α → Prop) :
    (∀ a, (⌜φ a⌝ : PROP)) ⊢ ⌜∀ a, φ a⌝ :=
  pure_forall.mpr

private theorem pure_exists_entails {PROP : Type _} [BI PROP] {α : Type _} (φ : α → Prop) :
    (∃ a, (⌜φ a⌝ : PROP)) ⊢ ⌜∃ a, φ a⌝ :=
  pure_exists.mp

private theorem except0_exists_entails {PROP : Type _} [BI PROP] {α : Type _} (Φ : α → PROP) :
    (∃ a, ◇ Φ a) ⊢ ◇ (∃ a, Φ a) :=
  exists_elim fun a => or_elim or_intro_l ((exists_intro a).trans or_intro_r)

private theorem laterN_exists_mp {PROP : Type _} [BI PROP] {α : Type _} :
    ∀ (n : Nat) (Φ : α → PROP), (∃ a, ▷^[n] Φ a) ⊢ ▷^[n] (∃ a, Φ a)
  | 0, _ => .rfl
  | n + 1, Φ => by
    calc
      (∃ a, ▷ ▷^[n] Φ a : PROP)
        ⊢ ▷ (∃ a, ▷^[n] Φ a) := later_exists_mp
      _ ⊢ ▷ ▷^[n] (∃ a, Φ a) := later_mono (laterN_exists_mp n Φ)

private theorem laterN_forall_mpr {PROP : Type _} [BI PROP] {α : Type _} :
    ∀ (n : Nat) (Φ : α → PROP), (∀ a, ▷^[n] Φ a) ⊢ ▷^[n] (∀ a, Φ a)
  | 0, _ => .rfl
  | n + 1, Φ => by
    calc
      (∀ a, ▷ ▷^[n] Φ a : PROP)
        ⊢ ▷ (∀ a, ▷^[n] Φ a) := later_forall.mpr
      _ ⊢ ▷ ▷^[n] (∀ a, Φ a) := later_mono (laterN_forall_mpr n Φ)

private instance instPlainLaterN {PROP : Type _} [Sbi PROP] :
    ∀ (n : Nat) (P : PROP) [Plain P], Plain iprop(▷^[n] P)
  | 0, _, hp => hp
  | n + 1, P, _ => by
    haveI : Plain iprop(▷^[n] P) := instPlainLaterN n P
    change Plain iprop(▷ ▷^[n] P)
    infer_instance

private theorem fupd_finally_laterN_except0_soundness {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF]
    (n : Nat) (φ : Prop)
    (h : ∀ (_ : InvGS_gen hlc GF), ⊢ (|={⊤|}=> ▷^[n] ◇ ⌜φ⌝ : IProp GF)) : φ := by
  apply pure_soundness (PROP := IProp GF)
  apply laterN_soundness (n := n + 1)
  rw [(laterN_succ_right n).to_eq]
  refine Entails.trans ?_ (laterN_mono n except0_into_later)
  apply fupd_finally_soundness hlc 0 ⊤
  intro Hinv
  iintro _
  iapply (h Hinv)

private theorem fupd_finally_laterN_except0_soundness_lc {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF]
    (lcInit n : Nat) (φ : Prop)
    (h : ∀ (_ : InvGS_gen hlc GF), £ lcInit ⊢ (|={⊤|}=> ▷^[n] ◇ ⌜φ⌝ : IProp GF)) : φ := by
  apply pure_soundness (PROP := IProp GF)
  apply laterN_soundness (n := n + 1)
  rw [(laterN_succ_right n).to_eq]
  refine Entails.trans ?_ (laterN_mono n except0_into_later)
  apply fupd_finally_soundness hlc lcInit ⊤
  exact h

private theorem SafeStepsIOTree.toSafeStepsTree {Prov S ERes : Type}
    {next : S → Prop} {TermOk : ERes → Prop}
    {out err : String} {t : SpecTree Prov (Except ERes S)}
    (h : SafeStepsIOTree (fun s _ _ => next s) (fun e _ _ => TermOk e) out err t) :
    SafeStepsTree next TermOk t := by
  induction t generalizing out err with
  | ret res => cases res <;> exact h
  | vis q k ih =>
    cases q with
    | panic _ => exact h
    | write _ _ => exact ih () h
    | pick _ _ _ => exact fun x => ih x (h x)
    | predict _ _ => rcases h with ⟨x, hx⟩; exact ⟨x, ih x hx⟩

private theorem SafeStepsION.toSafeStepsN {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S)) (TermOk : ERes → Prop) :
    ∀ {n : Nat} {out err : String} {t : SpecTree Prov (Except ERes S)},
      SafeStepsION n step (fun e _ _ => TermOk e) out err t → SafeStepsN n step TermOk t
  | 0, _, _, _, _ => trivial
  | _n + 1, _, _, _, ht =>
    SafeStepsIOTree.toSafeStepsTree
      (SafeStepsIOTree.mono (fun _ _ _ => SafeStepsION.toSafeStepsN step TermOk) ht)

private theorem iwp_itree_to_fupd_laterN_io_step {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] {Prov S : Type}
    {TermPost : TerminationInfo → IProp GF} {TermOk : TerminationInfo → String → String → Prop}
    (hTerm : ∀ info out err, iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    {n : Nat} {next : S → IProp GF} {nextP : S → String → String → Prop}
    (hNext : ∀ s' out err, iprop(output_interp out err ∗ next s') ⊢ |={⊤|}=> ▷^[n] ◇ ⌜nextP s' out err⌝)
    (out err : String) (t : SpecTree Prov (Except TerminationInfo S)) :
    iprop(output_interp out err ∗ iwp_itree (base_iHandler Prov) TermPost t next) ⊢
      |={⊤|}=> ▷^[n] ◇ ⌜SafeStepsIOTree nextP TermOk out err t⌝ := by
  induction t generalizing out err with
  | ret res =>
    cases res with
    | error info =>
      dsimp only [SafeStepsIOTree]
      change iprop(output_interp out err ∗ |={⊤}=> TermPost info) ⊢ _
      iintro ⟨Hauth, Hwp⟩
      imod Hwp
      ihave Hterm := hTerm info out err $$ [Hauth Hwp]
      · isplitl [Hauth] <;> iassumption
      imod Hterm with %hok
      iapply fupd_finally_intro
      iintro !>
      iapply laterN_intro
      iapply except0_intro
      ipureintro; exact hok
    | ok s' =>
      dsimp only [SafeStepsIOTree]
      change iprop(output_interp out err ∗ |={⊤}=> next s') ⊢ _
      iintro ⟨Hauth, Hwp⟩
      imod Hwp
      iapply (hNext s' out err)
      isplitl [Hauth] <;> iassumption
  | vis q k ih =>
    cases q with
    | panic msg =>
      dsimp only [SafeStepsIOTree]
      change iprop(output_interp out err ∗ |={⊤}=> iprop(False)) ⊢ _
      iintro ⟨_, Hwp⟩
      imod Hwp with %hf
      exfalso; exact hf
    | write st text =>
      dsimp only [SafeStepsIOTree]
      change iprop(output_interp out err ∗ |={⊤}=> |={⊤, ∅}=> ∃ s, output_is st s ∗
        (output_is st (s ++ text) ={∅, ⊤}=∗ iwp_itree (base_iHandler Prov) TermPost (k ()) next)) ⊢ _
      iintro ⟨Hauth, Hwp⟩
      imod Hwp
      imod Hwp with ⟨%s, Hs, Hk⟩
      ihave Hup := output_update st out err s text $$ Hauth Hs
      imod Hup with ⟨_, Hauth', Hs'⟩
      ihave Hrest := Hk $$ Hs'
      imod Hrest
      cases st <;> dsimp only
      · iapply (ih () (out ++ text) err)
        isplitl [Hauth'] <;> iassumption
      · iapply (ih () out (err ++ text))
        isplitl [Hauth'] <;> iassumption
    | pick dom distr pred =>
      dsimp only [SafeStepsIOTree]
      change iprop(output_interp out err ∗ |={⊤}=> ∀ x, iwp_itree (base_iHandler Prov) TermPost (k x) next) ⊢ _
      iintro ⟨Hauth, Hwp⟩
      imod Hwp
      iapply fupd_finally_mono
        ((laterN_forall_mpr n _).trans
          (laterN_mono n (except0_forall.mpr.trans (except0_mono (pure_forall_entails _)))))
      iapply fupd_finally_forall
      iintro %x
      ispecialize Hwp $$ %x
      iapply (ih x out err)
      isplitl [Hauth] <;> iassumption
    | predict dom pred =>
      dsimp only [SafeStepsIOTree]
      change iprop(output_interp out err ∗ |={⊤}=> ∃ x, iwp_itree (base_iHandler Prov) TermPost (k x) next) ⊢ _
      iintro ⟨Hauth, Hwp⟩
      imod Hwp with ⟨%x, Hx⟩
      iapply fupd_finally_mono (laterN_mono n (except0_mono (pure_mono fun hx => ⟨x, hx⟩)))
      iapply (ih x out err)
      isplitl [Hauth] <;> iassumption

private theorem iwp_steps_to_fupd_laterN_io {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] {Prov S : Type}
    (TermPost : TerminationInfo → IProp GF) (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ info out err, iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S)) :
    ∀ (n : Nat) (s : S) (out err : String),
      iprop(output_interp out err ∗ iwp_steps (base_iHandler Prov) TermPost step s) ⊢
        |={⊤|}=> ▷^[n] ◇ ⌜SafeStepsION n step TermOk out err (step s)⌝
  | 0, _, _, _ => by
    simp only [SafeStepsION]
    iintro _
    iapply fupd_finally_intro
    iintro !>
    iapply except0_intro
    itrivial
  | n + 1, s, out, err => by
    have ih := iwp_steps_to_fupd_laterN_io TermPost TermOk hTerm step n
    refine (sep_mono .rfl (iwp_steps_unfold (base_iHandler Prov) TermPost step s)).trans ?_
    refine iwp_itree_to_fupd_laterN_io_step hTerm (n := n + 1)
      (nextP := fun s' out' err' => SafeStepsION n step TermOk out' err' (step s')) ?_ out err (step s)
    intro s' out' err'
    have hstep :
        iprop(output_interp out' err' ∗ |={⊤,∅}=> ▷ |={∅,⊤}=> iwp_steps (base_iHandler Prov) TermPost step s') ⊢
          (iprop(|={⊤,∅}=> ▷ |={∅|}=> ▷^[n] ◇ ⌜SafeStepsION n step TermOk out' err' (step s')⌝) : IProp GF) := by
      refine step_fupd_frame_left.trans (BIFUpdate.mono (later_mono ?_))
      exact (BIFUpdate.mono (ih s' out' err')).trans (fupd_fupd_finally ∅ ⊤ _)
    have hfin :
        (iprop(|={⊤,∅}=> ▷ |={∅|}=> ▷^[n] ◇ ⌜SafeStepsION n step TermOk out' err' (step s')⌝) : IProp GF) ⊢
          iprop(|={⊤|}=> ▷ ◇ ▷^[n] ◇ ⌜SafeStepsION n step TermOk out' err' (step s')⌝) :=
      (BIFUpdate.mono (fupd_finally_later ∅ _)).trans (fupd_fupd_finally ⊤ ∅ _)
    refine hstep.trans (hfin.trans (fupd_finally_mono ?_))
    exact later_mono ((except0_laterN n).trans (laterN_mono n except0_idem.mp))

private theorem iwp_init_to_fupd_laterN_io {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] {Prov S : Type}
    (TermPost : TerminationInfo → IProp GF) (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ info out err, iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (init : SpecTree Prov (Except TerminationInfo S)) :
    ∀ (n : Nat) (out err : String),
      iprop(output_interp out err ∗ iwp_itree (base_iHandler Prov) TermPost init
          (fun s₀ => iwp_steps (base_iHandler Prov) TermPost step s₀)) ⊢
        |={⊤|}=> ▷^[n] ◇ ⌜SafeStepsION n step TermOk out err init⌝
  | 0, _, _ => by
    simp only [SafeStepsION]
    iintro _
    iapply fupd_finally_intro
    iintro !>
    iapply except0_intro
    itrivial
  | n + 1, out, err => by
    refine iwp_itree_to_fupd_laterN_io_step hTerm (n := n + 1)
      (nextP := fun s₀ out' err' => SafeStepsION n step TermOk out' err' (step s₀)) ?_ out err init
    intro s₀ out' err'
    exact (iwp_steps_to_fupd_laterN_io TermPost TermOk hTerm step n s₀ out' err').trans
      (fupd_finally_mono later_intro)

/-- I/O-tracking single-tree adequacy (generic over `hlc : HasLC`): allocates
`output_is .Stdout out₀ ∗ output_is .Stderr err₀` and extracts `SafeStepsIOTree P TermOk out₀ err₀ t`. -/
theorem iwp_itree_io_adequacy_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov α : Type}
    (out₀ err₀ : String)
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (Φ : ∀ [InvGS_gen hlc GF] [OutputGS GF], α → IProp GF)
    (P : α → String → String → Prop)
    (hPost : ∀ [InvGS_gen hlc GF] [OutputGS GF] a out err,
      iprop(output_interp out err ∗ Φ a) ⊢ |={⊤}=> ⌜P a out err⌝)
    (t : SpecTree Prov (Except TerminationInfo α))
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      iprop(output_is .Stdout out₀ ∗ output_is .Stderr err₀) ⊢
        |={⊤}=> iwp_itree (base_iHandler Prov) TermPost t Φ) :
    SafeStepsIOTree P TermOk out₀ err₀ t := by
  refine fupd_finally_laterN_except0_soundness (hlc := hlc) (GF := GF) 0 (SafeStepsIOTree P TermOk out₀ err₀ t) ?_
  intro Hinv
  letI := Hinv
  istart
  ihave Halloc := output_alloc out₀ err₀ (GF := GF)
  imod Halloc with ⟨%Hout, Hauth, Hstdout, Hstderr⟩
  letI := Hout
  ihave Hwp := @hWP Hinv Hout $$ [Hstdout Hstderr]
  · isplitl [Hstdout] <;> iassumption
  imod Hwp
  have hNext : ∀ a out err, iprop(output_interp out err ∗ @Φ Hinv Hout a) ⊢
      |={⊤|}=> ▷^[0] ◇ ⌜P a out err⌝ := by
    intro a out err
    iintro H
    imod (@hPost Hinv Hout a out err) $$ H with %hp
    iapply fupd_finally_intro
    iintro !>
    iapply except0_intro
    ipureintro; exact hp
  ihave Hres := iwp_itree_to_fupd_laterN_io_step (TermPost := @TermPost Hinv Hout)
    (@hTerm Hinv Hout) (n := 0) hNext out₀ err₀ t $$ [Hauth Hwp]
  · isplitl [Hauth] <;> iassumption
  iexact Hres

/-- I/O-tracking single-tree adequacy: allocates `output_is .Stdout out₀ ∗ output_is .Stderr err₀`
and extracts `SafeStepsIOTree P TermOk out₀ err₀ t`. -/
theorem iwp_itree_io_adequacy {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov α : Type}
    (out₀ err₀ : String)
    (TermPost : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (Φ : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF], α → IProp GF)
    (P : α → String → String → Prop)
    (hPost : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF] a out err,
      iprop(output_interp out err ∗ Φ a) ⊢ |={⊤}=> ⌜P a out err⌝)
    (t : SpecTree Prov (Except TerminationInfo α))
    (hWP : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF],
      iprop(output_is .Stdout out₀ ∗ output_is .Stderr err₀) ⊢
        |={⊤}=> iwp_itree (base_iHandler Prov) TermPost t Φ) :
    SafeStepsIOTree P TermOk out₀ err₀ t :=
  iwp_itree_io_adequacy_gen (hlc := .hasNoLC) out₀ err₀ TermPost TermOk hTerm Φ P hPost t hWP

/-- Bounded I/O-tracking step-indexed adequacy for `init >>= iwp_steps` (generic over `hlc : HasLC`). -/
theorem iwp_steps_io_adequacy_N_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (out₀ err₀ : String)
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (init : SpecTree Prov (Except TerminationInfo S))
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      iprop(output_is .Stdout out₀ ∗ output_is .Stderr err₀) ⊢
        |={⊤}=> iwp_itree (base_iHandler Prov) TermPost init
          (fun s₀ => iwp_steps (base_iHandler Prov) TermPost step s₀))
    (n : Nat) :
    SafeStepsION n step TermOk out₀ err₀ init := by
  refine fupd_finally_laterN_except0_soundness (hlc := hlc) (GF := GF) n (SafeStepsION n step TermOk out₀ err₀ init) ?_
  intro Hinv
  letI := Hinv
  istart
  ihave Halloc := output_alloc out₀ err₀ (GF := GF)
  imod Halloc with ⟨%Hout, Hauth, Hstdout, Hstderr⟩
  letI := Hout
  ihave Hwp := @hWP Hinv Hout $$ [Hstdout Hstderr]
  · isplitl [Hstdout] <;> iassumption
  imod Hwp
  ihave Hres := iwp_init_to_fupd_laterN_io (@TermPost Hinv Hout) TermOk (@hTerm Hinv Hout)
    step init n out₀ err₀ $$ [Hauth Hwp]
  · isplitl [Hauth] <;> iassumption
  iexact Hres

/-- Bounded I/O-tracking step-indexed adequacy for `init >>= iwp_steps`. -/
theorem iwp_steps_io_adequacy_N {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (out₀ err₀ : String)
    (TermPost : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (init : SpecTree Prov (Except TerminationInfo S))
    (hWP : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF],
      iprop(output_is .Stdout out₀ ∗ output_is .Stderr err₀) ⊢
        |={⊤}=> iwp_itree (base_iHandler Prov) TermPost init
          (fun s₀ => iwp_steps (base_iHandler Prov) TermPost step s₀))
    (n : Nat) :
    SafeStepsION n step TermOk out₀ err₀ init :=
  iwp_steps_io_adequacy_N_gen (hlc := .hasNoLC) out₀ err₀ TermPost TermOk hTerm step init hWP n

/-- Full coinductive I/O-tracking adequacy for `init >>= iwp_steps` under an inductive
state invariant `Inv` guaranteeing finite branching on reachable states (generic over `hlc : HasLC`). -/
theorem iwp_steps_io_adequacy_inv_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (out₀ err₀ : String)
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (init : SpecTree Prov (Except TerminationInfo S))
    (Inv : S → Prop)
    (hfbInit : FinitelyBranchingTree init)
    (hInvInit : TreePostSat Inv init)
    (hfbStep : ∀ s, Inv s → FinitelyBranchingTree (step s))
    (hInvStep : ∀ s, Inv s → TreePostSat Inv (step s))
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      iprop(output_is .Stdout out₀ ∗ output_is .Stderr err₀) ⊢
        |={⊤}=> iwp_itree (base_iHandler Prov) TermPost init
          (fun s₀ => iwp_steps (base_iHandler Prov) TermPost step s₀)) :
    SafeStepsIO step TermOk out₀ err₀ init :=
  safeStepsIO_of_safeStepsION_inv step TermOk Inv hfbInit hInvInit hfbStep hInvStep
    (iwp_steps_io_adequacy_N_gen (hlc := hlc) out₀ err₀ TermPost TermOk hTerm step init hWP)

/-- Full coinductive I/O-tracking adequacy for `init >>= iwp_steps` under an inductive
state invariant `Inv` guaranteeing finite branching on reachable states. -/
theorem iwp_steps_io_adequacy_inv {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (out₀ err₀ : String)
    (TermPost : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (init : SpecTree Prov (Except TerminationInfo S))
    (Inv : S → Prop)
    (hfbInit : FinitelyBranchingTree init)
    (hInvInit : TreePostSat Inv init)
    (hfbStep : ∀ s, Inv s → FinitelyBranchingTree (step s))
    (hInvStep : ∀ s, Inv s → TreePostSat Inv (step s))
    (hWP : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF],
      iprop(output_is .Stdout out₀ ∗ output_is .Stderr err₀) ⊢
        |={⊤}=> iwp_itree (base_iHandler Prov) TermPost init
          (fun s₀ => iwp_steps (base_iHandler Prov) TermPost step s₀)) :
    SafeStepsIO step TermOk out₀ err₀ init :=
  iwp_steps_io_adequacy_inv_gen (hlc := .hasNoLC)
    out₀ err₀ TermPost TermOk hTerm step init Inv hfbInit hInvInit hfbStep hInvStep hWP

/-- Bounded I/O-tracking step-indexed adequacy for `init >>= iwp_steps` with `lcInit` initial
later credits (generic over `hlc : HasLC`). -/
theorem iwp_steps_io_adequacy_N_lc {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (lcInit : Nat)
    (out₀ err₀ : String)
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (init : SpecTree Prov (Except TerminationInfo S))
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      iprop(£ lcInit ∗ output_is .Stdout out₀ ∗ output_is .Stderr err₀) ⊢
        |={⊤}=> iwp_itree (base_iHandler Prov) TermPost init
          (fun s₀ => iwp_steps (base_iHandler Prov) TermPost step s₀))
    (n : Nat) :
    SafeStepsION n step TermOk out₀ err₀ init := by
  refine fupd_finally_laterN_except0_soundness_lc (hlc := hlc) (GF := GF) lcInit n
    (SafeStepsION n step TermOk out₀ err₀ init) ?_
  intro Hinv
  letI := Hinv
  iintro HlcInit
  ihave Halloc := output_alloc out₀ err₀ (GF := GF)
  imod Halloc with ⟨%Hout, Hauth, Hstdout, Hstderr⟩
  letI := Hout
  ihave Hwp := @hWP Hinv Hout $$ [HlcInit Hstdout Hstderr]
  · isplitl [HlcInit]; · iexact HlcInit
    isplitl [Hstdout] <;> iassumption
  imod Hwp
  ihave Hres := iwp_init_to_fupd_laterN_io (@TermPost Hinv Hout) TermOk (@hTerm Hinv Hout)
    step init n out₀ err₀ $$ [Hauth Hwp]
  · isplitl [Hauth] <;> iassumption
  iexact Hres

/-- Full coinductive I/O-tracking adequacy for `init >>= iwp_steps` under an inductive
state invariant `Inv` guaranteeing finite branching on reachable states, with `lcInit` initial
later credits (generic over `hlc : HasLC`). -/
theorem iwp_steps_io_adequacy_inv_lc {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (lcInit : Nat)
    (out₀ err₀ : String)
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (init : SpecTree Prov (Except TerminationInfo S))
    (Inv : S → Prop)
    (hfbInit : FinitelyBranchingTree init)
    (hInvInit : TreePostSat Inv init)
    (hfbStep : ∀ s, Inv s → FinitelyBranchingTree (step s))
    (hInvStep : ∀ s, Inv s → TreePostSat Inv (step s))
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      iprop(£ lcInit ∗ output_is .Stdout out₀ ∗ output_is .Stderr err₀) ⊢
        |={⊤}=> iwp_itree (base_iHandler Prov) TermPost init
          (fun s₀ => iwp_steps (base_iHandler Prov) TermPost step s₀)) :
    SafeStepsIO step TermOk out₀ err₀ init :=
  safeStepsIO_of_safeStepsION_inv step TermOk Inv hfbInit hInvInit hfbStep hInvStep
    (iwp_steps_io_adequacy_N_lc (hlc := hlc) lcInit out₀ err₀ TermPost TermOk hTerm step init hWP)

/-- Full coinductive I/O-tracking adequacy for `init >>= iwp_steps` on finitely branching trees
(generic over `hlc : HasLC`). -/
theorem iwp_steps_io_adequacy_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (out₀ err₀ : String)
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (init : SpecTree Prov (Except TerminationInfo S))
    (hfbInit : FinitelyBranchingTree init)
    (hfbStep : ∀ s, FinitelyBranchingTree (step s))
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      iprop(output_is .Stdout out₀ ∗ output_is .Stderr err₀) ⊢
        |={⊤}=> iwp_itree (base_iHandler Prov) TermPost init
          (fun s₀ => iwp_steps (base_iHandler Prov) TermPost step s₀)) :
    SafeStepsIO step TermOk out₀ err₀ init :=
  safeStepsIO_of_safeStepsION step TermOk hfbInit hfbStep
    (iwp_steps_io_adequacy_N_gen (hlc := hlc) out₀ err₀ TermPost TermOk hTerm step init hWP)

/-- Full coinductive I/O-tracking adequacy for `init >>= iwp_steps` on finitely branching trees. -/
theorem iwp_steps_io_adequacy {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (out₀ err₀ : String)
    (TermPost : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (init : SpecTree Prov (Except TerminationInfo S))
    (hfbInit : FinitelyBranchingTree init)
    (hfbStep : ∀ s, FinitelyBranchingTree (step s))
    (hWP : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF],
      iprop(output_is .Stdout out₀ ∗ output_is .Stderr err₀) ⊢
        |={⊤}=> iwp_itree (base_iHandler Prov) TermPost init
          (fun s₀ => iwp_steps (base_iHandler Prov) TermPost step s₀)) :
    SafeStepsIO step TermOk out₀ err₀ init :=
  iwp_steps_io_adequacy_gen (hlc := .hasNoLC)
    out₀ err₀ TermPost TermOk hTerm step init hfbInit hfbStep hWP

/-- Full coinductive I/O-tracking adequacy starting directly from a machine state `s₀ : S`
(generic over `hlc : HasLC`). -/
theorem iwp_run_io_adequacy_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (out₀ err₀ : String)
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (s0 : S)
    (hfbStep : ∀ s, FinitelyBranchingTree (step s))
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      iprop(output_is .Stdout out₀ ∗ output_is .Stderr err₀) ⊢
        |={⊤}=> iwp_steps (base_iHandler Prov) TermPost step s0) :
    SafeStepsIO step TermOk out₀ err₀ (step s0) := by
  refine safeStepsIO_of_safeStepsION step TermOk (hfbStep s0) hfbStep ?_
  intro n
  refine fupd_finally_laterN_except0_soundness (hlc := hlc) (GF := GF) n (SafeStepsION n step TermOk out₀ err₀ (step s0)) ?_
  intro Hinv
  letI := Hinv
  istart
  ihave Halloc := output_alloc out₀ err₀ (GF := GF)
  imod Halloc with ⟨%Hout, Hauth, Hstdout, Hstderr⟩
  letI := Hout
  ihave Hwp := @hWP Hinv Hout $$ [Hstdout Hstderr]
  · isplitl [Hstdout] <;> iassumption
  imod Hwp
  ihave Hres := iwp_steps_to_fupd_laterN_io (@TermPost Hinv Hout) TermOk (@hTerm Hinv Hout)
    step n s0 out₀ err₀ $$ [Hauth Hwp]
  · isplitl [Hauth] <;> iassumption
  iexact Hres

/-- Full coinductive I/O-tracking adequacy starting directly from a machine state `s₀ : S`. -/
theorem iwp_run_io_adequacy {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (out₀ err₀ : String)
    (TermPost : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (s0 : S)
    (hfbStep : ∀ s, FinitelyBranchingTree (step s))
    (hWP : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF],
      iprop(output_is .Stdout out₀ ∗ output_is .Stderr err₀) ⊢
        |={⊤}=> iwp_steps (base_iHandler Prov) TermPost step s0) :
    SafeStepsIO step TermOk out₀ err₀ (step s0) :=
  iwp_run_io_adequacy_gen (hlc := .hasNoLC) out₀ err₀ TermPost TermOk hTerm step s0 hfbStep hWP

/-- Single-tree adequacy (generic over `hlc : HasLC`): proving
`⊢ |={⊤}=> iwp_itree (base_iHandler Prov) TermPost t Φ` against any Iris invariant/ghost-state
signature extracts `SafeStepsTree P TermOk t`. -/
theorem iwp_itree_adequacy_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov α : Type}
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF] info, TermPost info ⊢ ⌜TermOk info⌝)
    (Φ : ∀ [InvGS_gen hlc GF] [OutputGS GF], α → IProp GF)
    (P : α → Prop)
    (hPost : ∀ [InvGS_gen hlc GF] [OutputGS GF] a, Φ a ⊢ ⌜P a⌝)
    (t : SpecTree Prov (Except TerminationInfo α))
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      ⊢ |={⊤}=> iwp_itree (base_iHandler Prov) TermPost t Φ) :
    SafeStepsTree P TermOk t :=
  SafeStepsIOTree.toSafeStepsTree <|
    iwp_itree_io_adequacy_gen (hlc := hlc) "" "" TermPost (fun info _ _ => TermOk info)
      (fun info _ _ => by iintro ⟨_, H⟩; imodintro; iapply (hTerm info) $$ H)
      Φ (fun a _ _ => P a)
      (fun a _ _ => by iintro ⟨_, H⟩; imodintro; iapply (hPost a) $$ H)
      t (fun {Hinv} {Hout} => by iintro _; iapply (@hWP Hinv Hout))

/-- Single-tree adequacy: proving `⊢ |={⊤}=> iwp_itree (base_iHandler Prov) TermPost t Φ`
against any Iris invariant/ghost-state signature extracts `SafeStepsTree P TermOk t`. -/
theorem iwp_itree_adequacy {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov α : Type}
    (TermPost : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → Prop)
    (hTerm : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF] info, TermPost info ⊢ ⌜TermOk info⌝)
    (Φ : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF], α → IProp GF)
    (P : α → Prop)
    (hPost : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF] a, Φ a ⊢ ⌜P a⌝)
    (t : SpecTree Prov (Except TerminationInfo α))
    (hWP : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF],
      ⊢ |={⊤}=> iwp_itree (base_iHandler Prov) TermPost t Φ) :
    SafeStepsTree P TermOk t :=
  iwp_itree_adequacy_gen (hlc := .hasNoLC) TermPost TermOk hTerm Φ P hPost t hWP

/-- Bounded step-indexed adequacy for `init >>= iwp_steps` (generic over `hlc : HasLC`). -/
theorem iwp_steps_adequacy_N_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF] info, TermPost info ⊢ ⌜TermOk info⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (init : SpecTree Prov (Except TerminationInfo S))
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      ⊢ |={⊤}=> iwp_itree (base_iHandler Prov) TermPost init
        (fun s₀ => iwp_steps (base_iHandler Prov) TermPost step s₀))
    (n : Nat) :
    SafeStepsN n step TermOk init :=
  SafeStepsION.toSafeStepsN step TermOk <|
    iwp_steps_io_adequacy_N_gen (hlc := hlc) "" "" TermPost (fun info _ _ => TermOk info)
      (fun info _ _ => by iintro ⟨_, H⟩; imodintro; iapply (hTerm info) $$ H)
      step init (fun {Hinv} {Hout} => by iintro _; iapply (@hWP Hinv Hout)) n

/-- Bounded step-indexed adequacy for `init >>= iwp_steps`. -/
theorem iwp_steps_adequacy_N {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (TermPost : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → Prop)
    (hTerm : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF] info, TermPost info ⊢ ⌜TermOk info⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (init : SpecTree Prov (Except TerminationInfo S))
    (hWP : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF],
      ⊢ |={⊤}=> iwp_itree (base_iHandler Prov) TermPost init
        (fun s₀ => iwp_steps (base_iHandler Prov) TermPost step s₀))
    (n : Nat) :
    SafeStepsN n step TermOk init :=
  iwp_steps_adequacy_N_gen (hlc := .hasNoLC) TermPost TermOk hTerm step init hWP n

/-- Full coinductive adequacy for `init >>= iwp_steps` under an inductive finite-branching
invariant `Inv` (generic over `hlc : HasLC`). -/
theorem iwp_steps_adequacy_inv_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF] info, TermPost info ⊢ ⌜TermOk info⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (init : SpecTree Prov (Except TerminationInfo S))
    (Inv : S → Prop)
    (hfbInit : FinitelyBranchingTree init)
    (hInvInit : TreePostSat Inv init)
    (hfbStep : ∀ s, Inv s → FinitelyBranchingTree (step s))
    (hInvStep : ∀ s, Inv s → TreePostSat Inv (step s))
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      ⊢ |={⊤}=> iwp_itree (base_iHandler Prov) TermPost init
        (fun s₀ => iwp_steps (base_iHandler Prov) TermPost step s₀)) :
    SafeSteps step TermOk init :=
  SafeStepsIO.toSafeSteps <|
    iwp_steps_io_adequacy_inv_gen (hlc := hlc) "" "" TermPost (fun info _ _ => TermOk info)
      (fun info _ _ => by iintro ⟨_, H⟩; imodintro; iapply (hTerm info) $$ H)
      step init Inv hfbInit hInvInit hfbStep hInvStep
      (fun {Hinv} {Hout} => by iintro _; iapply (@hWP Hinv Hout))

/-- Full coinductive adequacy for `init >>= iwp_steps` under an inductive finite-branching invariant `Inv`. -/
theorem iwp_steps_adequacy_inv {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (TermPost : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → Prop)
    (hTerm : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF] info, TermPost info ⊢ ⌜TermOk info⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (init : SpecTree Prov (Except TerminationInfo S))
    (Inv : S → Prop)
    (hfbInit : FinitelyBranchingTree init)
    (hInvInit : TreePostSat Inv init)
    (hfbStep : ∀ s, Inv s → FinitelyBranchingTree (step s))
    (hInvStep : ∀ s, Inv s → TreePostSat Inv (step s))
    (hWP : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF],
      ⊢ |={⊤}=> iwp_itree (base_iHandler Prov) TermPost init
        (fun s₀ => iwp_steps (base_iHandler Prov) TermPost step s₀)) :
    SafeSteps step TermOk init :=
  iwp_steps_adequacy_inv_gen (hlc := .hasNoLC)
    TermPost TermOk hTerm step init Inv hfbInit hInvInit hfbStep hInvStep hWP

/-- Full coinductive adequacy for `init >>= iwp_steps` on finitely branching `SpecTree`s
(generic over `hlc : HasLC`). -/
theorem iwp_steps_adequacy_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF] info, TermPost info ⊢ ⌜TermOk info⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (init : SpecTree Prov (Except TerminationInfo S))
    (hfbInit : FinitelyBranchingTree init)
    (hfbStep : ∀ s, FinitelyBranchingTree (step s))
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      ⊢ |={⊤}=> iwp_itree (base_iHandler Prov) TermPost init
        (fun s₀ => iwp_steps (base_iHandler Prov) TermPost step s₀)) :
    SafeSteps step TermOk init :=
  SafeStepsIO.toSafeSteps <|
    iwp_steps_io_adequacy_gen (hlc := hlc) "" "" TermPost (fun info _ _ => TermOk info)
      (fun info _ _ => by iintro ⟨_, H⟩; imodintro; iapply (hTerm info) $$ H)
      step init hfbInit hfbStep (fun {Hinv} {Hout} => by iintro _; iapply (@hWP Hinv Hout))

/-- Full coinductive adequacy for `init >>= iwp_steps` on finitely branching `SpecTree`s. -/
theorem iwp_steps_adequacy {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (TermPost : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → Prop)
    (hTerm : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF] info, TermPost info ⊢ ⌜TermOk info⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (init : SpecTree Prov (Except TerminationInfo S))
    (hfbInit : FinitelyBranchingTree init)
    (hfbStep : ∀ s, FinitelyBranchingTree (step s))
    (hWP : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF],
      ⊢ |={⊤}=> iwp_itree (base_iHandler Prov) TermPost init
        (fun s₀ => iwp_steps (base_iHandler Prov) TermPost step s₀)) :
    SafeSteps step TermOk init :=
  iwp_steps_adequacy_gen (hlc := .hasNoLC) TermPost TermOk hTerm step init hfbInit hfbStep hWP

/-- Full coinductive adequacy starting directly from a machine state `s₀ : S`
(generic over `hlc : HasLC`). -/
theorem iwp_run_adequacy_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF] info, TermPost info ⊢ ⌜TermOk info⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (s0 : S)
    (hfbStep : ∀ s, FinitelyBranchingTree (step s))
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      ⊢ |={⊤}=> iwp_steps (base_iHandler Prov) TermPost step s0) :
    SafeRun step TermOk s0 :=
  SafeStepsIO.toSafeSteps <|
    iwp_run_io_adequacy_gen (hlc := hlc) "" "" TermPost (fun info _ _ => TermOk info)
      (fun info _ _ => by iintro ⟨_, H⟩; imodintro; iapply (hTerm info) $$ H)
      step s0 hfbStep (fun {Hinv} {Hout} => by iintro _; iapply (@hWP Hinv Hout))

/-- Full coinductive adequacy starting directly from a machine state `s₀ : S`. -/
theorem iwp_run_adequacy {GF : BundledGFunctors} [InvGpreS GF] [OutputPreG GF]
    {Prov S : Type}
    (TermPost : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → Prop)
    (hTerm : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF] info, TermPost info ⊢ ⌜TermOk info⌝)
    (step : S → SpecTree Prov (Except TerminationInfo S))
    (s0 : S)
    (hfbStep : ∀ s, FinitelyBranchingTree (step s))
    (hWP : ∀ [InvGS_gen .hasNoLC GF] [OutputGS GF],
      ⊢ |={⊤}=> iwp_steps (base_iHandler Prov) TermPost step s0) :
    SafeRun step TermOk s0 :=
  iwp_run_adequacy_gen (hlc := .hasNoLC) TermPost TermOk hTerm step s0 hfbStep hWP

end Adequacy

/-- Lift any concurrency handler `H_conc : iHandler (ConcSig M) GF` to `RaceConcSig M`,
handling cooperative `.yield` via a step-fupd `|={⊤,∅}=> ▷ |={∅,⊤}=> Φ ()`. -/
def raceConc_iHandler {M : Type} [Memory M] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] (H_conc : iHandler (ConcSig M) GF) :
    iHandler (RaceConcSig M) GF where
  handle
    | .yield, Φ => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> Φ ())
    | .base q, Φ => H_conc.handle q Φ
  mono := by
    intro q Φ Ψ
    cases q with
    | yield =>
      dsimp only
      iintro Hw Hupd
      imod Hupd with Hlat
      imodintro
      inext
      imod Hlat with Hφ
      imodintro
      ispecialize Hw $$ %()
      iapply Hw $$ Hφ
    | base cq => exact H_conc.mono cq Φ Ψ
  handle_ne := by
    intro q n Φ Ψ h
    cases q with
    | yield => exact BIFUpdate.ne.ne (later_ne.ne (BIFUpdate.ne.ne (h ())))
    | base cq => exact H_conc.handle_ne cq h

end MiniRust.Iris