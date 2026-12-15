/-
  Unified Phase-2 `CharonSimInv`, `CharonStateInterpPending` (`PendingRuntimeMatch`), &
  Sealed `CharonStateInterp` Operational Bridge (`Aeneas.IrisWP.CharonStateOps`, Wave-3B/3C).

  Target module path: `Proofs.Aeneas.IrisWP.CharonStateOps`
  Incorporates all Phase-2 & Adversarial Audit Fixes (`[P1-7..12]`, `[P2-4]`, `[P1-B1..B6]`):
  1. **Section 1 — Canonical `CharonExtPinInv`, `CharonSimInv`, `PendingRuntimeMatch`,
     `CharonStateInterpPending`, `CharonSimInvPending`, `CharonDestFocused`, & `CharonDestPre`**:
     - `PendingRuntimeMatch` lives **inside the same `∃ wit` scope** as `CharonStateInterpBody`
       on `pushPendingAnons Ω (pending.map Prod.fst)`, coupling `wit.llbcAnon u_i` directly to
       `concretizesApp ctx.κ t_i (wit.llbcAnon u_i) mv_i 64 ∗ val_valid T pc.env mv_i ty_mr_i`
       and reducing to `CharonStateInterp` / `CharonSimInv` at `pending = []`.
     - `[P1-7]` & `[P1-8]`: `CharonDestFocused` pops pending `u_pend := Ω₂.freshAnon` while
       writing `(v_new, F_sub_new)` into `h_dest` with ONLY `v_new.hasLoans = false` (supporting
       arbitrary `&T`, `&mut T`, `&mut [T]`, `Wrap { r: &x }`, and `.symB` values), preserves
       raw-`Ω₂` non-static root-loan injectivity alongside `ExtRootLoanMapInj`, and scopes `Γ'`
       agreement to `(containsSymB s_b ∨ s_b ∈ complSyms)` with plain-symbol `symValContainsSymTy`.
     - `[P1-B1]`: Zero persistent `□ LPlaceWP` — `CharonDestFocused`'s `withRetag` `.Validate`
       replay threads linear `(P_ctx ∗ NaPool ci.γt (↑unsyncN) ∗ live_place_pts)` so `.Deref`
       and `.Index` evaluate linearly, and `CharonDestPre` links `(dest, sp, h_dest)` explicitly.
  2. **Section 2 — Directly-Proved `CharonStateInterp` Context & Storage Operations**:
     `local_info_ok_of_mem_sbLocals`, `storageDead_param_ok_id`, `shallowBoxBot_extract_from_ownValPlace`.
  3. **Section 3 — Operational Adapter Structures (`BorrowsOps`, `ExpandRefOps`, `PlaceOpOps`,
     `StmtStateOps`, `DropPlaceOps`, `CharonB3aOps`)**:
     - `[P1-12]` & `[P1-B4]`: `BorrowsOps` & `ExpandRefOps` place `CharonStateInterpBody ... -∗`
       outermost with `∃ a_sl / a_l1 / a_ref` inside `LUpd1` (matching `ReorgSoundBorrows` &
       `ReorgSoundExpandRef` 1-for-1).
     - `[P1-B1]`: `PlaceOpOps.evalPlaceStepWP` runs synchronously on `(Ω, pending)` without a
       separate `□ LPlaceWP` premise in the continuation.
     - `[P1-9]` & `[P1-B2]`: `StmtStateOps.deinit_place_stmt` replaces stack-only `HasHolePlace`
       `deinit_loc_hole_focus` so `.Deinit` works on locals, `*(&mut T)`, `*Box<T>`, `&mut [T]`
       slice elements, and `drop_glue`'s `(*_1).field`.
     - `[P1-11]`: `DropPlaceOps.shallowBoxDrop_exec` takes the call-site `(fnName, mfn_sh, H_box, H_in)`.
  4. **Section 4 — Silent Kernel Sanity Canaries (`0` banned tokens, `0` placeholders)**.
-/
import Proofs.Aeneas.IrisWP.OwnState
import Proofs.Aeneas.IrisWP.OwnValReorgAux
import Proofs.Aeneas.IrisWP.OwnStatePlaceAndAnon
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.ITree.Tactics
import Proofs.Aeneas.Sym.SemanticsITreeStmts
import Proofs.Aeneas.Sym.StateWF.SymEvalStmtsWF
import Proofs.LLBC.AstWP
import Proofs.LLBC.ValOwnHoles

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg hiding TypePattern FnPtr
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-- 4-tuple tracked per in-flight pending anonymous slot (`[P0]`):
    `(v_sym, τ_sym, mv, ty_mr)` where `MrValue = MiniRust.Value (BasicProvenance Unit)`. -/
abbrev PendingEntry (T : Type) [Target T] : Type :=
  SymVal × SymTy × MrValue × _root_.MiniRust.Ty

/-! ### Pure Structural Place-Root & Projection Coupling (`[XM-EPO-1]`) -/

/-- Structural projection-element compatibility between `MiniRust.LLBC.Reg.ProjectionElem` and `SymProjElem`. -/
def projElemMatchesSymProj : MiniRust.LLBC.Reg.ProjectionElem → SymProjElem → Bool
  | .Deref, .deref => true
  | .Field v₁ f₁, .field v₂ f₂ => decide (v₁ = v₂ ∧ f₁ = f₂)
  | .Index _ fe₁, .index _ fe₂ => decide (fe₁ = fe₂)
  | .Subslice _ _ fe₁, .subslice _ _ fe₂ => decide (fe₁ = fe₂)
  | .PtrMetadata, .ptrMetadata => true
  | _, _ => false

/-- Left-to-right structural projection-list compatibility. -/
def projListMatchesSymProj : List MiniRust.LLBC.Reg.ProjectionElem → List SymProjElem → Bool
  | [], [] => true
  | e :: es, se :: ses => projElemMatchesSymProj e se && projListMatchesSymProj es ses
  | _, _ => false

/-- Decompose `pl : MiniRust.LLBC.Reg.Place` into its `SymPlaceRoot` and left-to-right projection list. -/
def placeRootAndProjs (pl : MiniRust.LLBC.Reg.Place) :
    SymPlaceRoot × List MiniRust.LLBC.Reg.ProjectionElem :=
  match pl with
  | ⟨.Local x, _⟩ => (.loc x, [])
  | ⟨.Global gid _, _⟩ => (.global gid, [])
  | ⟨.Projection base elem, _⟩ =>
    let rp := placeRootAndProjs base
    (rp.1, rp.2 ++ [elem])
termination_by sizeOf pl
decreasing_by
  simp_wf; omega

/-- Pure structural coupling predicate (`[XM-EPO-1]`): `sp` has the exact root (`.loc x` / `.global gid`)
    and projection sequence shape of `pl` (`EvalPlaceExpr*` always produces `symPlaceMatchesPlace pl sp = true`). -/
def symPlaceMatchesPlace (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) : Bool :=
  let rp := placeRootAndProjs pl
  decide (rp.1 = sp.root) && projListMatchesSymProj rp.2 sp.proj

theorem projListMatchesSymProj_append_singleton
    (es : List MiniRust.LLBC.Reg.ProjectionElem) (ses : List SymProjElem)
    (e : MiniRust.LLBC.Reg.ProjectionElem) (se : SymProjElem) :
    projListMatchesSymProj (es ++ [e]) (ses ++ [se]) =
      (projListMatchesSymProj es ses && projElemMatchesSymProj e se) := by
  induction es generalizing ses with
  | nil =>
    cases ses with
    | nil => simp [projListMatchesSymProj]
    | cons se₀ ses₀ => cases ses₀ <;> simp [projListMatchesSymProj]
  | cons e₀ es₀ ih =>
    cases ses with
    | nil => simp [projListMatchesSymProj]
    | cons se₀ ses₀ => simp [projListMatchesSymProj, ih, Bool.and_assoc]

theorem symPlaceMatchesPlace_projection
    (base : MiniRust.LLBC.Reg.Place) (elem : MiniRust.LLBC.Reg.ProjectionElem) (ty : MiniRust.LLBC.Reg.Ty)
    (sp : SymPlace) (se : SymProjElem) :
    symPlaceMatchesPlace ⟨.Projection base elem, ty⟩ (sp.push se) =
      (symPlaceMatchesPlace base sp && projElemMatchesSymProj elem se) := by
  simp [symPlaceMatchesPlace, placeRootAndProjs, SymPlace.push,
    projListMatchesSymProj_append_singleton, Bool.and_assoc]

theorem symPlaceMatchesPlace_local_iff
    (x : LocalId) (ty : MiniRust.LLBC.Reg.Ty) (sp : SymPlace) :
    symPlaceMatchesPlace ⟨.Local x, ty⟩ sp = true ↔ sp = .ofLocal x := by
  rcases sp with ⟨r, ps⟩
  constructor
  · intro h
    cases ps with
    | nil =>
      simp [symPlaceMatchesPlace, placeRootAndProjs, projListMatchesSymProj, SymPlace.ofLocal] at h ⊢
      exact h.symm
    | cons _ _ => simp [symPlaceMatchesPlace, placeRootAndProjs, projListMatchesSymProj] at h
  · rintro ⟨rfl, rfl⟩
    simp [symPlaceMatchesPlace, placeRootAndProjs, projListMatchesSymProj]

theorem symPlaceMatchesPlace_global_iff
    (gid : GlobalDeclId) (gs : GenericArgs) (ty : MiniRust.LLBC.Reg.Ty) (sp : SymPlace) :
    symPlaceMatchesPlace ⟨.Global gid gs, ty⟩ sp = true ↔ sp = .ofGlobal gid := by
  rcases sp with ⟨r, ps⟩
  constructor
  · intro h
    cases ps with
    | nil =>
      simp [symPlaceMatchesPlace, placeRootAndProjs, projListMatchesSymProj, SymPlace.ofGlobal] at h ⊢
      exact h.symm
    | cons _ _ => simp [symPlaceMatchesPlace, placeRootAndProjs, projListMatchesSymProj] at h
  · rintro ⟨rfl, rfl⟩
    simp [symPlaceMatchesPlace, placeRootAndProjs, projListMatchesSymProj]

theorem projListMatchesSymProj_append_singleton_inv
    {es : List MiniRust.LLBC.Reg.ProjectionElem} {e : MiniRust.LLBC.Reg.ProjectionElem}
    {ps : List SymProjElem}
    (h : projListMatchesSymProj (es ++ [e]) ps = true) :
    ∃ ses se, ps = ses ++ [se] ∧
      projListMatchesSymProj es ses = true ∧ projElemMatchesSymProj e se = true := by
  induction es generalizing ps with
  | nil =>
    cases ps with
    | nil => simp [projListMatchesSymProj] at h
    | cons se rest =>
      cases rest with
      | nil =>
        simp [projListMatchesSymProj] at h
        exact ⟨[], se, rfl, rfl, h⟩
      | cons _ _ => simp [projListMatchesSymProj] at h
  | cons e₀ es₀ ih =>
    cases ps with
    | nil => simp [projListMatchesSymProj] at h
    | cons se₀ rest =>
      simp only [List.cons_append, projListMatchesSymProj, Bool.and_eq_true] at h
      obtain ⟨ses, se, rfl, h1, h2⟩ := ih h.2
      exact ⟨se₀ :: ses, se, rfl, by simp [projListMatchesSymProj, h.1, h1], h2⟩

theorem symPlaceMatchesPlace_projection_inv
    {base : MiniRust.LLBC.Reg.Place} {elem : MiniRust.LLBC.Reg.ProjectionElem}
    {ty : MiniRust.LLBC.Reg.Ty} {sp : SymPlace}
    (h : symPlaceMatchesPlace ⟨.Projection base elem, ty⟩ sp = true) :
    ∃ sp₀ se, sp = sp₀.push se ∧
      symPlaceMatchesPlace base sp₀ = true ∧ projElemMatchesSymProj elem se = true := by
  rcases sp with ⟨r, ps⟩
  simp only [symPlaceMatchesPlace, placeRootAndProjs, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ses, se, rfl, hm, he⟩ := projListMatchesSymProj_append_singleton_inv h.2
  exact ⟨⟨r, ses⟩, se, rfl, by simp [symPlaceMatchesPlace, h.1, hm], he⟩

theorem symPlaceMatchesPlace_of_evalPlaceWithRange
    {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {evalOp : SymId → SymId → SymState → MiniRust.LLBC.Reg.Operand → SymVal → (τ : SymTy) → SymState →
      (SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)) → Prop}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : EvalPlaceExprWithRange krate ctx evalOp s₀ s₁ Ω pl sp Ω' it) :
    symPlaceMatchesPlace pl sp = true := by
  induction h with
  | «local» => simp [symPlaceMatchesPlace_local_iff]
  | global => simp [symPlaceMatchesPlace_global_iff]
  | deref _ _ _ _ _ ih => simp [symPlaceMatchesPlace_projection, ih, projElemMatchesSymProj]
  | field _ _ _ _ _ _ _ ih => simp [symPlaceMatchesPlace_projection, ih, projElemMatchesSymProj]
  | index _ _ _ ih => simp [symPlaceMatchesPlace_projection, ih, projElemMatchesSymProj]
  | subslice _ _ _ _ _ ih => simp [symPlaceMatchesPlace_projection, ih, projElemMatchesSymProj]
  | ptrMetadata _ _ _ _ _ ih => simp [symPlaceMatchesPlace_projection, ih, projElemMatchesSymProj]

theorem symPlaceMatchesPlace_of_evalPlaceAtRange
    {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {n : Nat} {s₀ s₁ : SymId} {Ω Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : EvalPlaceExprAtRange krate ctx sglob opaqueAdts n s₀ s₁ Ω pl sp Ω' it) :
    symPlaceMatchesPlace pl sp = true := by
  cases n with
  | zero => exact False.elim h
  | succ n' => exact symPlaceMatchesPlace_of_evalPlaceWithRange h

theorem symPlaceMatchesPlace_of_evalPlaceRange
    {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω' it) :
    symPlaceMatchesPlace pl sp = true := by
  obtain ⟨_, hn⟩ := h
  exact symPlaceMatchesPlace_of_evalPlaceAtRange hn

theorem symPlaceMatchesPlace_of_evalPlaceExpr
    {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω' it) :
    symPlaceMatchesPlace pl sp = true := by
  obtain ⟨_, _, _, hr⟩ := h
  exact symPlaceMatchesPlace_of_evalPlaceRange hr

/-! ## Section 1: Canonical `CharonExtPinInv`, `CharonSimInv`, `CharonStateInterpPending`, & `CharonDestPre` -/

section CanonicalSimInv

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

/-- Canonical Wave-3B/3C external-pin invariant wrapper threaded untouched across body steps (`M64`). -/
structure CharonExtPinInv (GF : BundledGFunctors) : Type _ where
  pinInv : IProp GF := iprop(emp)

def CharonExtPinInv.empty {GF : BundledGFunctors} : CharonExtPinInv GF := {}

def CharonExtPinInv.ofProp {GF : BundledGFunctors} (P : IProp GF) : CharonExtPinInv GF :=
  { pinInv := P }

def CharonExtPinInv.sep {GF : BundledGFunctors}
    (a b : CharonExtPinInv GF) : CharonExtPinInv GF :=
  { pinInv := iprop(a.pinInv ∗ b.pinInv) }

/-- Canonical Wave-3B/3C simulation invariant bundling:
    1. Strict UB prohibition (`∀ msg, TermPost (.Ub msg) ⊢ ⌜False⌝`),
    2. Sealed `CharonStateInterp sc ci.γt ci.γf fr Ω env_exec extPinHook`,
    3. `NaPool ci.γt (↑unsyncN)` (strictly outside `LAstWP`'s `ci.entryMask`), and
    4. Caller/drop-glue `extPin.pinInv`. -/
noncomputable def CharonSimInv
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
    CharonStateInterp sc ci.γt ci.γf fr Ω env_exec extPinHook ∗
    NaPool ci.γt (↑unsyncN) ∗
    extPin.pinInv)

theorem CharonSimInv_intro
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {extPinHook : CharonExtPinHook T GF sc}
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝) :
    CharonStateInterp sc ci.γt ci.γf fr Ω env_exec extPinHook -∗
      NaPool ci.γt (↑unsyncN) -∗
      extPin.pinInv -∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook := by
  iintro Hstate Hpool Hext
  unfold CharonSimInv
  isplitr; · ipureintro; exact hNoUb
  iframe Hstate Hpool Hext

theorem CharonSimInv_elim
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {extPinHook : CharonExtPinHook T GF sc} :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      ⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      CharonStateInterp sc ci.γt ci.γf fr Ω env_exec extPinHook ∗
      NaPool ci.γt (↑unsyncN) ∗
      extPin.pinInv := by
  unfold CharonSimInv; exact .rfl

/-- Project `CharonSimInv` to the lighter `(CharonStateInterp ∗ NaPool)` pair (used e.g. by `M61`),
    keeping `⌜hNoUb⌝ ∗ extPin.pinInv` in a restitutable remainder wand. -/
theorem CharonSimInv_splitBasicPair
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {extPinHook : CharonExtPinHook T GF sc} :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      (CharonStateInterp sc ci.γt ci.γf fr Ω env_exec extPinHook ∗ NaPool ci.γt (↑unsyncN)) ∗
      (∀ fr' Ω' env',
        CharonStateInterp sc ci.γt ci.γf fr' Ω' env' extPinHook -∗
        NaPool ci.γt (↑unsyncN) -∗
        CharonSimInv sc ci TermPost extPin fr' Ω' env' extPinHook) := by
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hstate, Hpool, Hext⟩
  isplitl [Hstate Hpool]
  · iframe Hstate Hpool
  · iintro %fr' %Ω' %env' Hstate' Hpool'
    isplitr; · ipureintro; exact hNoUb
    iframe Hstate' Hpool' Hext

theorem CharonSimInv_extract_noUb
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {extPinHook : CharonExtPinHook T GF sc} :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      ⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook := by
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hrest⟩
  isplitr; · ipureintro; exact hNoUb
  isplitr; · ipureintro; exact hNoUb
  iexact Hrest

theorem CharonSimInv_stateWF
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {extPinHook : CharonExtPinHook T GF sc} :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ ∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook := by
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hstate, Hpool, Hext⟩
  icases CharonStateInterp_stateWF sc ci.γt ci.γf fr Ω env_exec extPinHook $$ Hstate with ⟨%hwf, Hstate'⟩
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hNoUb
  iframe Hstate' Hpool Hext

theorem CharonSimInv_sglob_inv
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {extPinHook : CharonExtPinHook T GF sc} :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      sc.sglob.inv ∗ CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook := by
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hstate, Hpool, Hext⟩
  icases CharonStateInterp_sglob_inv sc ci.γt ci.γf fr Ω env_exec extPinHook $$ Hstate with ⟨#Hsglob, Hstate'⟩
  isplitr; · iexact Hsglob
  isplitr; · ipureintro; exact hNoUb
  iframe Hstate' Hpool Hext

theorem CharonSimInv_boxDerefPtrsAlive
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {extPinHook : CharonExtPinHook T GF sc} :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      ⌜Ω.boxDerefPtrsAlive⌝ ∗ CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook := by
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hstate, Hpool, Hext⟩
  icases CharonStateInterp_boxDerefPtrsAlive sc ci.γt ci.γf fr Ω env_exec extPinHook $$ Hstate with
    ⟨%halive, Hstate'⟩
  isplitr; · ipureintro; exact halive
  isplitr; · ipureintro; exact hNoUb
  iframe Hstate' Hpool Hext

theorem CharonSimInv_evalSymVal_total
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {extPinHook : CharonExtPinHook T GF sc}
    {v : SymVal} {τ : SymTy}
    (hinΩ : (∃ x, Ω.getLocal? x = some (.live v)) ∨ (∃ u, Ω.getAnon? u = some v))
    (hty : SymValTypedForEval krate sc.opaqueAdts sc.ctx env_exec.vals v τ) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      ⌜∃ a_l1, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v τ a_l1⌝ ∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook := by
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hstate, Hpool, Hext⟩
  icases CharonStateInterp_evalSymVal_total sc ci.γt ci.γf fr Ω env_exec hinΩ hty extPinHook $$ Hstate with
    ⟨%heval, Hstate'⟩
  isplitr; · ipureintro; exact heval
  isplitr; · ipureintro; exact hNoUb
  iframe Hstate' Hpool Hext

theorem CharonSimInv_frame
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr fr' : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {extPinHook : CharonExtPinHook T GF sc}
    (hp : ∀ x, FramePreservesLocal fr fr' x) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      CharonSimInv sc ci TermPost extPin fr' Ω env_exec extPinHook := by
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hstate, Hpool, Hext⟩
  isplitr; · ipureintro; exact hNoUb
  isplitl [Hstate]
  · iapply (CharonStateInterp_frame sc ci.γt ci.γf Ω env_exec hp extPinHook); iexact Hstate
  · iframe Hpool Hext

theorem FramePreservesLocal_of_sameRuntime
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {fr fr' : StackFrame (BasicMem T)}
    (hsame : Thread.SameRuntime
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }) :
    ∀ x, FramePreservesLocal fr fr' x := by
  rcases hsame with ⟨callers', fr1, fr2, up', h1, h2, hfn, hloc, _, _⟩
  have hfr1 : fr = fr1 := by
    have := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) h1
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at this
    exact this.1
  have hfr2 : fr' = fr2 := by
    have := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) h2
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at this
    exact this.1
  subst hfr1 hfr2
  intro x
  exact ⟨by rw [hfn], by rw [hloc]⟩

theorem CharonSimInv_frame_sameRuntime
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr fr' : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {extPinHook : CharonExtPinHook T GF sc}
    (hsame : Thread.SameRuntime
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      CharonSimInv sc ci TermPost extPin fr' Ω env_exec extPinHook :=
  CharonSimInv_frame (FramePreservesLocal_of_sameRuntime hsame)

theorem charonSimInv_sameRuntime
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {th' : Thread (BasicMem T)}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {extPinHook : CharonExtPinHook T GF sc}
    (hsame : Thread.SameRuntime
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
      th') :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      ∃ fr' : StackFrame (BasicMem T),
        ⌜th' = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                 state := .Enabled, unwind_payloads := ci.up }⌝ ∗
        CharonSimInv sc ci TermPost extPin fr' Ω env_exec extPinHook := by
  have hsame₀ := hsame
  obtain ⟨callers', fr₁, fr', up', h1, h2, _, _, _, _⟩ := hsame
  injection h1 with hstk1 _ hu1
  have hlen_fr : [fr].length = [fr₁].length := rfl
  obtain ⟨hstk_eq, hfr_eq⟩ := List.append_inj' hstk1 hlen_fr
  injection hfr_eq with hfr_eq
  cases hstk_eq; cases hfr_eq; subst hu1
  iintro Hsim
  iexists fr'
  isplitr; · ipureintro; exact h2
  iapply CharonSimInv_frame_sameRuntime
  · exact h2 ▸ hsame₀
  · iexact Hsim

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem wpWith_ub_elim_of_noUb
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    {R : Type} (msg : String) (Φ : R → IProp GF) :
    wpWith MSpecs ⊤ TermPost (Aeneas.ITree.ub msg) Φ ⊢@{IProp GF} |={⊤}=> ⌜False⌝ := by
  rw [wpWith_ub]
  iintro >Hub
  ihave %hf := hNoUb msg $$ Hub
  exact False.elim hf

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem wpWith_bind_prod_inv
    (MSpecs : MagicSpecs GF Eff) (M : CoPset) (TermPost : TerminationInfo → IProp GF)
    {A B C : Type} (t : _root_.ITree.ITree (termE ⊕ₑ Eff) (A × B))
    (k : A → B → _root_.ITree.ITree (termE ⊕ₑ Eff) C) (Φ : C → IProp GF) :
    wpWith MSpecs M TermPost (do let p ← t; k p.1 p.2) Φ ⊢@{IProp GF}
      wpWith MSpecs M TermPost t (fun p => wpWith MSpecs M TermPost (k p.1 p.2) Φ) :=
  wpWith_bind_inv t (fun p => k p.1 p.2) Φ

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem LUpd1_of_fupd {κ : InstCtx T GF pc sem} {γt : LLBCThreadId} {γf : GName}
    {F : CoPset} {P : IProp GF} :
    (|={⊤}=> P) ⊢@{IProp GF} LUpd1 κ γt γf ⊤ F P := by
  iintro Hupd
  iapply (LUpd_fupd κ γt γf ⊤ ⊤ F)
  imod Hupd; imodintro; iexact Hupd

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem LUpd1_run_with_unsyncPool (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (F : CoPset) (P : IProp GF) :
    LUpd1 κ γt γf ⊤ (↑unsyncN) P -∗
      NaPool γt (↑unsyncN) -∗
      LUpd1 κ γt γf ⊤ F iprop(P ∗ NaPool γt (↑unsyncN)) := by
  unfold LUpd1 LUpd
  iintro Hupd Hpool_u Hframe Hpool_F
  ihave Hrun := Hupd $$ Hframe Hpool_u
  imod Hrun with ⟨Hframe', Hpool_u', HP⟩
  imodintro
  iframe Hframe' Hpool_F HP Hpool_u'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem LUpd1Steps_run_with_unsyncPool (n : Nat) (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (F : CoPset) (P : IProp GF) :
    LUpd1Steps n κ γt γf ⊤ (↑unsyncN) P -∗
      NaPool γt (↑unsyncN) -∗
      LUpd1Steps n κ γt γf ⊤ F iprop(P ∗ NaPool γt (↑unsyncN)) := by
  unfold LUpd1Steps
  iintro Hupd Hpool_u Hframe Hpool_F
  ihave Hrun := Hupd $$ Hframe Hpool_u
  have hstep :
      NaPool γt F ∗ (|={⊤}[∅]▷=>^[n] |={⊤}=> (LLBCFrame κ γt γf ∗ NaPool γt (↑unsyncN) ∗ P)) ⊢@{IProp GF}
        |={⊤}[∅]▷=>^[n] |={⊤}=> (LLBCFrame κ γt γf ∗ NaPool γt F ∗ P ∗ NaPool γt (↑unsyncN)) :=
    step_fupdN_frame_left.trans (step_fupdN_mono (fupd_frame_left.trans (BIFUpdate.mono (by
      iintro ⟨HpF, Hfr', Hp_u', HP⟩; iframe Hfr' HpF HP Hp_u'))))
  iapply hstep
  isplitl [Hpool_F]; · iexact Hpool_F
  iexact Hrun

theorem CharonSimInv_lupd1
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr fr' : StackFrame (BasicMem T)} {Ω Ω' : SymState} {env env' : SymExecEnv sc.ctx}
    {extPinHook₁ extPinHook₂ : CharonExtPinHook T GF sc}
    (hκ : sc.env.hκ.toInstCtx = ctx.κ) (F : CoPset)
    (hstep : CharonStateInterp sc ci.γt ci.γf fr Ω env extPinHook₁ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ (↑unsyncN)
        (CharonStateInterp sc ci.γt ci.γf fr' Ω' env' extPinHook₂)) :
    CharonSimInv sc ci TermPost extPin fr Ω env extPinHook₁ ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ F (CharonSimInv sc ci TermPost extPin fr' Ω' env' extPinHook₂) := by
  let _ := hκ
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hstate, Hpool, Hext⟩
  ihave Hupd := hstep $$ Hstate
  ihave Hupd2 := LUpd1_run_with_unsyncPool ctx.κ ci.γt ci.γf F _ $$ Hupd Hpool
  iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hext] Hupd2
  iintro ⟨Hstate', Hpool'⟩
  isplitr; · ipureintro; exact hNoUb
  iframe Hstate' Hpool' Hext

theorem CharonSimInv_lupd1_steps
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr fr' : StackFrame (BasicMem T)} {Ω Ω' : SymState} {env env' : SymExecEnv sc.ctx}
    {extPinHook₁ extPinHook₂ : CharonExtPinHook T GF sc}
    (n : Nat) (hκ : sc.env.hκ.toInstCtx = ctx.κ) (F : CoPset)
    (hstep : CharonStateInterp sc ci.γt ci.γf fr Ω env extPinHook₁ -∗
      LUpd1Steps n ctx.κ ci.γt ci.γf ⊤ (↑unsyncN)
        (CharonStateInterp sc ci.γt ci.γf fr' Ω' env' extPinHook₂)) :
    CharonSimInv sc ci TermPost extPin fr Ω env extPinHook₁ ⊢@{IProp GF}
      LUpd1Steps n ctx.κ ci.γt ci.γf ⊤ F
        (CharonSimInv sc ci TermPost extPin fr' Ω' env' extPinHook₂) := by
  let _ := hκ
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hstate, Hpool, Hext⟩
  ihave Hupd := hstep $$ Hstate
  ihave Hupd2 := LUpd1Steps_run_with_unsyncPool n ctx.κ ci.γt ci.γf F _ $$ Hupd Hpool
  iapply (LUpd1Steps_mono n ctx.κ ci.γt ci.γf) $$ [Hext] Hupd2
  iintro ⟨Hstate', Hpool'⟩
  isplitr; · ipureintro; exact hNoUb
  iframe Hstate' Hpool' Hext

theorem CharonSimInv_lupd1_steps_exists
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr fr' : StackFrame (BasicMem T)} {Ω Ω' : SymState} {env env' : SymExecEnv sc.ctx}
    {extPinHook₁ extPinHook₂ : CharonExtPinHook T GF sc}
    (hκ : sc.env.hκ.toInstCtx = ctx.κ) (F : CoPset)
    (hstep : CharonStateInterp sc ci.γt ci.γf fr Ω env extPinHook₁ -∗
      LLBCFrame ctx.κ ci.γt ci.γf -∗
      NaPool ci.γt (↑unsyncN) -∗
      ∃ n : Nat,
        |={⊤}[∅]▷=>^[n] |={⊤}=>
          (LLBCFrame ctx.κ ci.γt ci.γf ∗
           NaPool ci.γt (↑unsyncN) ∗
           CharonStateInterp sc ci.γt ci.γf fr' Ω' env' extPinHook₂)) :
    CharonSimInv sc ci TermPost extPin fr Ω env extPinHook₁ -∗
      LLBCFrame ctx.κ ci.γt ci.γf -∗
      NaPool ci.γt F -∗
      ∃ n : Nat,
        |={⊤}[∅]▷=>^[n] |={⊤}=>
          (LLBCFrame ctx.κ ci.γt ci.γf ∗
           NaPool ci.γt F ∗
           CharonSimInv sc ci TermPost extPin fr' Ω' env' extPinHook₂) := by
  let _ := hκ
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hstate, Hpool_u, Hext⟩ Hframe Hpool_F
  icases hstep $$ Hstate Hframe Hpool_u with ⟨%n, Hsteps⟩
  iexists n
  have hwrap :
      (⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗ extPin.pinInv ∗ NaPool ci.γt F) ∗
        (|={⊤}[∅]▷=>^[n] |={⊤}=>
          (LLBCFrame ctx.κ ci.γt ci.γf ∗ NaPool ci.γt (↑unsyncN) ∗
            CharonStateInterp sc ci.γt ci.γf fr' Ω' env' extPinHook₂)) ⊢@{IProp GF}
        |={⊤}[∅]▷=>^[n] |={⊤}=>
          (LLBCFrame ctx.κ ci.γt ci.γf ∗ NaPool ci.γt F ∗
            (⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
              CharonStateInterp sc ci.γt ci.γf fr' Ω' env' extPinHook₂ ∗
              NaPool ci.γt (↑unsyncN) ∗ extPin.pinInv)) := by
    refine step_fupdN_frame_left.trans (step_fupdN_mono (fupd_frame_left.trans (BIFUpdate.mono ?_)))
    iintro ⟨⟨%hnb, Hext', HpF⟩, Hfr', Hp_u', Hst'⟩
    iframe Hfr' HpF
    isplitr; · ipureintro; exact hnb
    iframe Hst' Hp_u' Hext'
  iapply hwrap
  isplitl [Hext Hpool_F]
  · isplitr; · ipureintro; exact hNoUb
    iframe Hext Hpool_F
  · iexact Hsteps

theorem last_lupd_steps_exists
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    [BIFUpdLaterCredits (IProp GF)]
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {P : IProp GF}
    {stmts : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci stmts} :
    ⊢@{IProp GF}
      (∃ n : Nat, £ n ∗ LUpd1Steps n ctx.κ ci.γt ci.γf ⊤ F P) -∗
      (P -∗ LAstWP ctx ci TermPost F stmts post st) -∗
      LAstWP ctx ci TermPost F stmts post st := by
  unfold LUpd1Steps
  iintro ⟨%n, Hlc, Hsteps⟩ Hcont
  iapply (last_lupd_steps (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := F) (n := n) (P := P))
    $$ Hlc Hsteps Hcont

theorem CharonSimInv_fupd
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr fr' : StackFrame (BasicMem T)} {Ω Ω' : SymState} {env env' : SymExecEnv sc.ctx}
    {extPinHook₁ extPinHook₂ : CharonExtPinHook T GF sc}
    (F : CoPset)
    (hstep : CharonStateInterp sc ci.γt ci.γf fr Ω env extPinHook₁ -∗
      NaPool ci.γt (↑unsyncN) -∗
      |={⊤}=> (NaPool ci.γt (↑unsyncN) ∗ CharonStateInterp sc ci.γt ci.γf fr' Ω' env' extPinHook₂)) :
    CharonSimInv sc ci TermPost extPin fr Ω env extPinHook₁ ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ F (CharonSimInv sc ci TermPost extPin fr' Ω' env' extPinHook₂) := by
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hstate, Hpool, Hext⟩
  ihave Hf := hstep $$ Hstate Hpool
  ihave Hupd := LUpd1_of_fupd (κ := ctx.κ) (γt := ci.γt) (γf := ci.γf) (F := F) $$ Hf
  iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hext] Hupd
  iintro ⟨Hpool', Hstate'⟩
  isplitr; · ipureintro; exact hNoUb
  iframe Hstate' Hpool' Hext

theorem CharonSimInv_wpWith_step
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω Ω' : SymState} {env : SymExecEnv sc.ctx}
    {extPinHook₁ extPinHook₂ : CharonExtPinHook T GF sc}
    {R : Type} (t : _root_.ITree.ITree (termE ⊕ₑ Eff) R)
    (Ψ : R → SymExecEnv sc.ctx → IProp GF)
    (Φ : R → IProp GF) (F : CoPset)
    (hstep : CharonStateInterp sc ci.γt ci.γf fr Ω env extPinHook₁ -∗
      NaPool ci.γt (↑unsyncN) -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost t Φ -∗
      |={⊤}=> ∃ r env',
        NaPool ci.γt (↑unsyncN) ∗
        CharonStateInterp sc ci.γt ci.γf fr Ω' env' extPinHook₂ ∗
        Φ r ∗ Ψ r env') :
    CharonSimInv sc ci TermPost extPin fr Ω env extPinHook₁ -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost t Φ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ F
        (iprop(∃ r env', Φ r ∗ Ψ r env' ∗ CharonSimInv sc ci TermPost extPin fr Ω' env' extPinHook₂)) := by
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hstate, Hpool, Hext⟩ Hwp
  ihave Hf := hstep $$ Hstate Hpool Hwp
  ihave Hupd := LUpd1_of_fupd (κ := ctx.κ) (γt := ci.γt) (γf := ci.γf) (F := F) $$ Hf
  iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hext] Hupd
  iintro ⟨%r, %env', Hpool', Hstate', Hφ, Hψ⟩
  iexists r, env'
  iframe Hφ Hψ
  isplitr; · ipureintro; exact hNoUb
  iframe Hstate' Hpool' Hext

noncomputable def charonAstPost
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : LAstPost T GF where
  normal th := iprop(∃ (fr : StackFrame (BasicMem T)) (Ω : SymState) (env : SymExecEnv sc.ctx),
    ⌜th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }⌝ ∗
    CharonSimInv sc ci TermPost extPin fr Ω env extPinHook ∗
    Ψ (.normal env))
  ret _ := iprop(⌜False⌝)
  abort _ := TermPost .Abort
  brk d th := iprop(∃ (fr : StackFrame (BasicMem T)) (Ω : SymState) (env : SymExecEnv sc.ctx),
    ⌜th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
      AstThreadAtEntry ctx ci th⌝ ∗
    CharonSimInv sc ci TermPost extPin fr Ω env extPinHook ∗
    Ψ (.brk d env))
  cont d th := iprop(∃ (fr : StackFrame (BasicMem T)) (Ω : SymState) (env : SymExecEnv sc.ctx),
    ⌜th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
      AstThreadAtEntry ctx ci th⌝ ∗
    CharonSimInv sc ci TermPost extPin fr Ω env extPinHook ∗
    Ψ (.contLoop d env))

noncomputable def lfnSpecChoice {GF : BundledGFunctors} {ι : Type _}
    (spec : ι → LFnSpec GF) (Q : LLBCThreadId → MrValue → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(∃ i : ι, (spec i).Pre γt args ∗ (∀ rv, (spec i).Post γt rv -∗ Q γt rv))
  Post γt rv := Q γt rv

theorem lfn_spec_choice (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) {ι : Type _} (spec : ι → LFnSpec GF)
    (Q : LLBCThreadId → MrValue → IProp GF) :
    iprop(□ ∀ i : ι, lfn_spec pc TermPost func (spec i)) ⊢@{IProp GF}
      lfn_spec pc TermPost func (lfnSpecChoice spec Q) := by
  unfold lfn_spec lfn_wp live_fn_wp lfnSpecChoice
  iintro #Hall
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
    ⟨⟨%i, Hpre_i, Hwand⟩, Hpool⟩ Hret Hargs Hdst Hcont
  ihave #Hi := Hall $$ %i
  iapply Hi $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre_i Hpool] Hret Hargs Hdst [Hcont Hwand]
  · ipureintro; exact hp
  · dsimp only; iframe Hpre_i Hpool
  · iintro %rv %cth %hjmp ⟨Hpost_i, Hpool'⟩ Hpts
    ihave HQ := Hwand $$ %rv Hpost_i
    iapply Hcont $$ [] [HQ Hpool'] Hpts
    · ipureintro; exact hjmp
    · dsimp only; iframe HQ Hpool'

/-! ### `CharonStateInterpBodyPending`, `PendingRuntimeMatch`, `CharonStateInterpPending`, & `CharonSimInvPending` -/

/-- Unsealed pending-value state interpretation body (`[P1-5]`, `[P1-B108-1]`, `[P1-B108-2]`):
    matches `CharonStateInterpBody` on `Ω_p := pushPendingAnons Ω pendingVs` across all 17
    non-anon conjuncts while running `OwnAnonSlots`, `OwnAnonPolyVals`, and `AnonMutPayloads`
    strictly over **base `Ω`** (evacuated `StorageDead` anons), so in-flight pending slots `u`
    own their linear resources (both Mode-B `OwnValLoanFrac ∗ concretizesApp ∗ ownNoAddr` and
    non-freeze `HiTyRel` `H.hiOwnVal` such as `SpinMutex<T>` / `Cell<T>`) directly inside
    `PendingRuntimeMatch`. Definitionally equal to `CharonStateInterpBody` when `pendingVs = []`. -/
noncomputable def CharonStateInterpBodyPending
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (pendingVs : List SymVal) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt (pushPendingAnons Ω pendingVs) env_exec)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  let Ω_p := pushPendingAnons Ω pendingVs
  iprop(
    ⌜StateWF krate sc.opaqueAdts sc.ext Ω_p⌝ ∗
    ⌜SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω_p wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans⌝ ∗
    ⌜ExtRootLoanMapInj sc.ext Ω_p sc.sglob wit.L⌝ ∗
    ⌜CharonWireCoherent Ω_p env_exec.innerOrigin wit.ectx ∧
      AllShrRefLoansPinned Ω_p wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω_p ∧
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω_p wit.Γ wit.Γ_symB wit.vals_symB env_exec ∧
      (∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true) ∧
      wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins) ∧
      wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit.callShrBag.addrPins) ∧
      CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag ∧
      CallShrWandsBag.fAbsFreeCoherent Ω_p wit.F_abs wit.F_abs_free wit.callShrBag ∧
      extPin Ω_p wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired⌝ ∗
    sc.sglob.inv ∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω_p ∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω_p ∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω_p env_exec ∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω_p ∗
    wit.callShrBag.inv ∗
    wit.ledger.inv ∗
    wit.absLedger.inv ∗
    wit.statRes.inv ∗
    wit.dynStatRes.inv ∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms ∗
    LoanPlaceBounds T wit.loanTy? ∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
@[simp] theorem CharonStateInterpBodyPending_nil
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBodyPending sc γt γf fr Ω [] env_exec wit extPin =
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := rfl

/-- Syntactic check for pending values guaranteed to carry in-register Mode-B
    `(concretizesApp ∗ ownNoAddr ∗ OwnValLoanFrac)` inside `P_val` (references, raw pointers,
    boxes, scalars, function pointers/defs, and 0-field ZST tuples — strictly excluding `UnsafeCell`
    ADTs, `opaqueAdts` such as `SpinMutex<T>`, and `.typeVar` / `.traitType`). -/
def isDirectModeBPending (v : SymVal) (τ : SymTy) : Bool :=
  (match v with
   | .borrowShr _ _ | .borrowMut _ _ | .borrowRes _ _ | .borrowFake _
   | .box _ | .boxDerefPtr _ _ | .bool _ | .int _ _ | .char _ | .fnDef _ | .tuple [] => true
   | _ => false) ||
  (match τ.stripPatterns with
   | .ref _ _ _ | .rawPtr _ _ | .box _ | .scalar _ | .fnDef _ _ | .fnPtr _ _ => true
   | _ => false)

/-- Single-slot pending value ownership & runtime match for cofinite pending anonymous slot `u`
    inside `∃ wit` (`[P0]`, `[P1-5]`, `[P1-B108-1]`, `[P1-B108-2]`):
    - Drops all `hasNoOuterUnsafeCell` and `freeze = true ∨ hasNoOuterAdt = true` guards so both
      Mode-B values (scalars, `&T`, `&mut T`, `Box<T>`, copied ADTs) and moved non-freeze `HiTyRel`
      values (`SpinMutex<T>`, `Cell<T>`, generic `T`, or tuples/enums/arrays containing them)
      inhabit `P_val` uniformly.
    - `P_val` provides (1) `checkValueDerefLang` preservation for `withRetag` / `return` /
      transmute checks, (2) `|={⊤}=>` place materialization into `(evalTyAppPreds ctx.κ t_dst).ownPlace`
      + `OwnValLoanFrac` at any compatible `(τ_dst, t_dst)` (executing `H.hi_store_val` on moved
      `HiTyRel` leaves and Mode-B `ownPlace` assembly on Mode-B leaves), and (3) direct in-register
      Mode-B decomposition whenever `isDirectModeBPending v τ_i = true` (e.g. `&[T; N]` unsizing). -/
noncomputable def PendingRuntimeOne
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (u : LLBC.Unnamed) (v : SymVal) (τ : SymTy) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) : IProp GF :=
  iprop(∃ (τ_i : SymTy) (t_i : TyApp) (rty_i : ResolvedTy) (P_val : IProp GF),
    ⌜anonTy? u = some τ_i ∧
      τ_i.eqUpToRegions τ = true ∧
      anonApp? u = some t_i ∧
      SymTyAppCompat sc.env τ_i t_i ∧
      TyApp.TraitRefsWf T pc.env.prog t_i ∧
      TyAppNoCycleStubs t_i ∧
      TyApp.resolve? T pc ctx.κ t_i false 64 = .ok rty_i ∧
      rty_i.ty = ty_mr ∧
      rty_i.pointee.layout.isSized = true ∧
      Target.WidePtrWf T ∧
      ty_mr.Wf T pc.env.prog ∧
      v.hasLoans = false ∧
      llbcAnon u ≠ .bot ∧
      (llbcAnon u).hasOuterLoan = false ∧
      (∀ p_h v_in, llbcAnon u = .box p_h v_in →
        (∃ inner_s, v = .box inner_s) ∨ (∃ σ ty_b, v = .sym σ ty_b) ∨ (∃ σ ty_b, v = .symB σ ty_b)) ∧
      (P_val ⊢@{IProp GF}
        WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv ty_mr).run) @>
          langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
          {{ fun () => P_val }}) ∧
      (∀ (p_dst : MrPlace) (τ_dst : SymTy) (t_dst : TyApp) (rty_dst : ResolvedTy),
        τ_i.eqUpToRegions τ_dst = true →
        SymTyAppCompat sc.env τ_dst t_dst →
        TyApp.TraitRefsWf T pc.env.prog t_dst →
        TyAppNoCycleStubs t_dst →
        TyApp.resolve? T pc ctx.κ t_dst false 64 = .ok rty_dst →
        rty_dst.ty = ty_mr →
        rty_dst.pointee.layout.isSized = true →
        (iprop(live_place_pts T pc.env p_dst (.own 1) mv ty_mr ∗ P_val) ⊢@{IProp GF}
          |={⊤}=> ∃ v_llbc' : LLBCVal,
            ⌜v_llbc' ≠ .bot ∧
              v_llbc'.hasOuterLoan = false ∧
              (∀ C bp it, C.extract? v = some (.boxDerefPtr bp it) →
                symValCtxLLBC? C v_llbc' = symValCtxLLBC? C (llbcAnon u)) ∧
              (∀ p_h v_in, v_llbc' = .box p_h v_in →
                (∃ inner_s, v = .box inner_s) ∨
                (∃ σ ty_b, v = .sym σ ty_b) ∨
                (∃ σ ty_b, v = .symB σ ty_b))⌝ ∗
            (evalTyAppPreds ctx.κ t_dst).ownPlace ci.γt p_dst v_llbc' ∗
            OwnValLoanFrac sc.env L Γ Γ_symB S ci.γt (F_anon u) v τ_dst v_llbc')) ∧
      (isDirectModeBPending v τ_i = true →
        (llbcAnon u).hasNoBot = true ∧
        (llbcAnon u).hasNoOuterUnsafeCell = true ∧
        (rty_i.pointee.freeze = true ∨ (llbcAnon u).hasNoOuterAdt = true) ∧
        ∃ D_deref : IProp GF,
          (iprop(concretizesApp ctx.κ t_i (llbcAnon u) mv 64 ∗
              (evalTyAppPreds ctx.κ t_i).ownNoAddr ci.γt (llbcAnon u) ∗
              OwnValLoanFrac sc.env L Γ Γ_symB S ci.γt (F_anon u) v τ_i (llbcAnon u) ∗
              D_deref) ⊢@{IProp GF}
            WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv ty_mr).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
              {{ fun () => iprop(concretizesApp ctx.κ t_i (llbcAnon u) mv 64 ∗
                (evalTyAppPreds ctx.κ t_i).ownNoAddr ci.γt (llbcAnon u) ∗
                OwnValLoanFrac sc.env L Γ Γ_symB S ci.γt (F_anon u) v τ_i (llbcAnon u) ∗
                D_deref) }}) ∧
          (P_val ⊢@{IProp GF}
            concretizesApp ctx.κ t_i (llbcAnon u) mv 64 ∗
            (evalTyAppPreds ctx.κ t_i).ownNoAddr ci.γt (llbcAnon u) ∗
            OwnValLoanFrac sc.env L Γ Γ_symB S ci.γt (F_anon u) v τ_i (llbcAnon u) ∗
            D_deref))⌝ ∗
    val_valid T pc.env mv ty_mr ∗
    P_val)

/-- Left-to-right runtime match over `pending : List (PendingEntry T)` aligned
    with the cofinite anonymous slot IDs allocated by `pushPendingAnons Ω (pending.map Prod.fst)`. -/
noncomputable def PendingRuntimeMatch
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal) :
    SymState → List (PendingEntry T) → IProp GF
  | _, [] => iprop(emp)
  | Ω, (v, τ, mv, ty_mr) :: rest =>
    iprop(PendingRuntimeOne sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon
        Ω.freshAnon v τ mv ty_mr ∗
      PendingRuntimeMatch sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon
        (pushPendingAnon Ω v) rest)

@[simp] theorem PendingRuntimeMatch_nil
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) :
    PendingRuntimeMatch sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon Ω [] = iprop(emp) := rfl

@[simp] theorem PendingRuntimeMatch_singleton
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState)
    (v : SymVal) (τ : SymTy) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) :
    PendingRuntimeMatch sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon Ω [(v, τ, mv, ty_mr)] =
      iprop(PendingRuntimeOne sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon
          Ω.freshAnon v τ mv ty_mr ∗ emp) := rfl

/-- Because `freshAnon` depends strictly on `Ω.anons`, `PendingRuntimeMatch` is definitionally
    equal across any symbolic step (`EvalPlaceExpr`, local `.bot` writes) preserving `Ω.anons`. -/
theorem PendingRuntimeMatch_congr_anons
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    {Ω₁ Ω₂ : SymState} (han : Ω₁.anons = Ω₂.anons)
    (pending : List (PendingEntry T)) :
    PendingRuntimeMatch sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon Ω₁ pending =
      PendingRuntimeMatch sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon Ω₂ pending := by
  induction pending generalizing Ω₁ Ω₂ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨v, τ, mv, ty_mr⟩
    have hfr : Ω₁.freshAnon = Ω₂.freshAnon := by
      unfold SymState.freshAnon SymState.allAnonIds; rw [han]
    have han' : (pushPendingAnon Ω₁ v).anons = (pushPendingAnon Ω₂ v).anons := by
      unfold pushPendingAnon SymState.setAnon; dsimp only; rw [hfr, han]
    simp only [PendingRuntimeMatch, hfr, ih han']

/-- Coupled pending-value state interpretation placing `PendingRuntimeMatch` **inside the same
    `∃ wit` scope** as `CharonStateInterpBodyPending` on `(Ω, pending.map Prod.fst)`. -/
noncomputable def CharonStateInterpPending
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState)
    (pending : List (PendingEntry T))
    (env_exec : SymExecEnv sc.ctx)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  let Ω_p := pushPendingAnons Ω (pending.map Prod.fst)
  iprop(∃ wit : CharonStateWit sc ci.γt Ω_p env_exec,
    CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω (pending.map Prod.fst) env_exec wit extPinHook ∗
    PendingRuntimeMatch sc ci TermPost wit.L wit.Γ wit.Γ_symB wit.S
      wit.anonTy? wit.anonApp? wit.F_anon wit.llbcAnon Ω pending)

theorem CharonStateInterpPending_nil_iff
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpPending sc ci TermPost fr Ω [] env_exec extPinHook ⊣⊢@{IProp GF}
      CharonStateInterp sc ci.γt ci.γf fr Ω env_exec extPinHook := by
  change iprop(∃ wit : CharonStateWit sc ci.γt Ω env_exec,
      CharonStateInterpBody sc ci.γt ci.γf fr Ω env_exec wit extPinHook ∗ emp) ⊣⊢
    CharonStateInterp sc ci.γt ci.γf fr Ω env_exec extPinHook
  constructor
  · iintro ⟨%wit, Hbody, _⟩; iapply (CharonStateInterp_intro wit); iexact Hbody
  · refine CharonStateInterp_elim (GF := GF) fun wit => ?_
    iintro Hbody
    iexists wit
    isplitl [Hbody]
    · iexact Hbody
    · itrivial

/-- Pending-value extension of `CharonSimInv` across sub-expression / operand / rvalue / destination
    place evaluation (`StateWFWithPending`), keeping `PendingRuntimeMatch` inside `∃ wit`. -/
noncomputable def CharonSimInvPending
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState)
    (pending : List (PendingEntry T))
    (env_exec : SymExecEnv sc.ctx)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
    CharonStateInterpPending sc ci TermPost fr Ω pending env_exec extPinHook ∗
    NaPool ci.γt (↑unsyncN) ∗
    extPin.pinInv)

theorem CharonSimInvPending_nil_iff
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonSimInvPending sc ci TermPost extPin fr Ω [] env_exec extPinHook ⊣⊢@{IProp GF}
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook := by
  unfold CharonSimInvPending CharonSimInv
  isplit
  · iintro ⟨%hNoUb, Hst, Hp, He⟩
    ihave Hst' := (CharonStateInterpPending_nil_iff sc ci TermPost fr Ω env_exec extPinHook).mp $$ Hst
    isplitr; · ipureintro; exact hNoUb
    iframe Hst' Hp He
  · iintro ⟨%hNoUb, Hst, Hp, He⟩
    ihave Hst' := (CharonStateInterpPending_nil_iff sc ci TermPost fr Ω env_exec extPinHook).mpr $$ Hst
    isplitr; · ipureintro; exact hNoUb
    iframe Hst' Hp He

theorem CharonSimInvPending_extract_noUb
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState}
    {pending : List (PendingEntry T)}
    {env_exec : SymExecEnv sc.ctx} {extPinHook : CharonExtPinHook T GF sc} :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extPinHook ⊢@{IProp GF}
      ⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extPinHook := by
  unfold CharonSimInvPending
  iintro ⟨%hNoUb, Hrest⟩
  isplitr; · ipureintro; exact hNoUb
  isplitr; · ipureintro; exact hNoUb
  iexact Hrest

theorem CharonSimInvPending_stateWF
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState}
    {pending : List (PendingEntry T)}
    {env_exec : SymExecEnv sc.ctx} {extPinHook : CharonExtPinHook T GF sc} :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extPinHook ⊢@{IProp GF}
      ⌜StateWFWithPending krate sc.opaqueAdts sc.ext Ω (pending.map Prod.fst)⌝ ∗
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extPinHook := by
  unfold CharonSimInvPending CharonStateInterpPending CharonStateInterpBodyPending
  iintro ⟨%hNoUb, ⟨%wit, ⟨%hwf, Hrest⟩, Hpend⟩, Hp, He⟩
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hNoUb
  isplitl [Hrest Hpend]
  · iexists wit; isplitl [Hrest]; · { isplitr; · { ipureintro; exact hwf }; iexact Hrest }; · iexact Hpend
  · iframe Hp He

/-! ### `[P1-7]`, `[P1-8]`, & `[P1-B1]` Linear `CharonDestFocused` & `CharonDestPre` -/

/-- Non-static physical root-loan predicate on raw `Ω` (`[P1-8]`): coincides between `Ω` and
    `Ω.crateStaticView sc.sglobSig` while making raw-`Ω` root-loan injectivity explicit. -/
def NonStaticRootLoanIn (ext : ExtSigEnv) (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState ext Ω ℓ

/-- Scoped plain-symbol occurrence predicate for `Γ'` agreement (`[P1-8]`):
    scopes `.symB` entries `s_b` to `Ω.containsSymB s_b ∨ s_b ∈ complSyms` and checks strictly
    **plain** symbol containment (`SymStateContainsEnvSymTy` / `symValContainsSymTy`), never
    conflating `.sym` with `.symB`. -/
def ActivePlainSymIn
    (Ω : SymState) (Γ_symB : SymBValEnv) (complSyms : List SymId) (σ : SymId) : Prop :=
  (∃ τ₀, SymStateContainsEnvSymTy Ω σ τ₀) ∨
  ∃ s_b entry, (Ω.containsSymB s_b ∨ s_b ∈ complSyms) ∧
    Γ_symB.get? s_b = some entry ∧
    ((∃ τ₀, symValContainsSymTy σ τ₀ entry.valSym) ∨
      ∃ τ₀, entry.inner.ContainsPlainSymTy σ τ₀)

/-- Linear 1-hole destination checkout state at `(p_mr, ty_mr)` produced from
    `CharonSimInvPending sc ci TermPost extPin fr Ω₂ pending env₂`:
    - `[P1-7]` + `[P1-5]` + `[P1-B108-1]`: When `pending = [(v_new, τ_new, mv_rhs, ty_rhs)]`, pops
      `u_pend := Ω₂.freshAnon` and exposes linear `P_val` (supporting both Mode-B values and moved
      non-freeze `HiTyRel` values such as `SpinMutex<T>` / `Cell<T>`), discharging `checkValueDerefLang`
      and closing into `CharonSimInv ... Ω₃ env₂` under ONLY `v_new.hasLoans = false`.
    - `[P1-8]`: Preserves raw-`Ω₂` root-loan injectivity + `ExtRootLoanMapInj` and uses
      `ActivePlainSymIn` (`containsSymB ∨ ∈ complSyms` + plain `symValContainsSymTy`).
    - `[P1-B1]`: `withRetag` `.Validate` replay threads **linear**
      `(P_core ∗ NaPool ci.γt (↑unsyncN) ∗ live_place_pts T pc.env p_mr (.own 1) mv ty_mr)`
      without requiring `concretizesApp` or `ownNoAddr` at the leaf `p_mr`. -/
noncomputable def CharonDestFocused
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (Ω₂ : SymState) (env₂ : SymExecEnv sc.ctx)
    (h_dest : SymHole) (τ_dest : SymTy) (mDest : PolyPlaceExpr)
    (p_mr : MrPlace) (ty_mr : _root_.MiniRust.Ty) (t_dst : TyApp)
    (pending : List (PendingEntry T) := [])
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  let Ω₂_p := pushPendingAnons Ω₂ (pending.map Prod.fst)
  iprop(∃ (wit₂ : CharonStateWit sc ci.γt Ω₂_p env₂) (P_core P_pop : IProp GF),
    ⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
    ⌜StateWF krate sc.opaqueAdts sc.ext Ω₂_p ∧
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω₂_p wit₂.Γ wit₂.Γ_symB wit₂.S wit₂.L env₂ wit₂.vals_symB wit₂.extShrLoans ∧
      ExtRootLoanMapInj sc.ext Ω₂_p sc.sglob wit₂.L ∧
      (∀ ℓ₁ ℓ₂, NonStaticRootLoanIn sc.ext Ω₂_p ℓ₁ → NonStaticRootLoanIn sc.ext Ω₂_p ℓ₂ →
        wit₂.L ℓ₁ = wit₂.L ℓ₂ → ℓ₁ = ℓ₂) ∧
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω₂_p wit₂.Γ wit₂.Γ_symB wit₂.vals_symB env₂ ∧
      (∃ x C v_old, h_dest = .localHole x C ∧ C.insideLoanShr = false ∧
        h_dest.read? Ω₂ = some v_old ∧ v_old.hasNoLoansOrBorrows = true)⌝ ∗
    NaPool ci.γt (↑unsyncN) ∗
    extPin.pinInv ∗
    P_core ∗
    P_pop ∗
    PendingRuntimeMatch sc ci TermPost wit₂.L wit₂.Γ wit₂.Γ_symB wit₂.S
      wit₂.anonTy? wit₂.anonApp? wit₂.F_anon wit₂.llbcAnon Ω₂ pending ∗
    (∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr) (mv : MrValue),
      ⌜Thread.SameRuntime th thV ∧
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
      P_core -∗
      NaPool ci.γt (↑unsyncN) -∗
      live_place_pts T pc.env p_mr (.own 1) mv ty_mr -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask thV mmDestV
        (fun p' ty' => iprop(⌜p' = p_mr ∧ ty' = ty_mr⌝ ∗
          P_core ∗
          NaPool ci.γt (↑unsyncN) ∗
          live_place_pts T pc.env p' (.own 1) mv ty'))) ∗
    -- Branch A (`[P1-7]` + `[P0]` + `[P1-5]` + `[P1-B108-1]`):
    -- Pop single pending anon `pending = [(v_new, τ_new, mv_rhs, ty_rhs)]` & write `h_dest`
    (∀ (Ω₃ : SymState) (v_new : SymVal) (τ_new : SymTy) (mv_rhs : MrValue) (ty_rhs : _root_.MiniRust.Ty),
      ⌜pending = [(v_new, τ_new, mv_rhs, ty_rhs)] ∧
        τ_new.eqUpToRegions τ_dest = true ∧
        h_dest.write? Ω₂ v_new = some Ω₃⌝ -∗
      P_core -∗
      P_pop -∗
      PendingRuntimeMatch sc ci TermPost wit₂.L wit₂.Γ wit₂.Γ_symB wit₂.S
        wit₂.anonTy? wit₂.anonApp? wit₂.F_anon wit₂.llbcAnon Ω₂ pending -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (P_val : IProp GF),
          ⌜ty_mr = ty_rhs ∧
            (P_val ⊢@{IProp GF}
              WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv_rhs ty_mr).run) @>
                langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
                {{ fun () => P_val }})⌝ ∗
          val_valid T pc.env mv_rhs ty_mr ∗
          P_val ∗
          P_core ∗
          (P_core -∗
            NaPool ci.γt (↑unsyncN) -∗
            extPin.pinInv -∗
            P_val -∗
            live_place_pts T pc.env p_mr (.own 1) mv_rhs ty_mr -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInv sc ci TermPost extPin fr Ω₃ env₂ extPinHook))))) ∧
    -- Branch B (`[P1-8]`): Direct write at `pending = []` (plain literals / `SetDiscriminant` / `.bot`)
    (∀ (Ω₃ : SymState) (v_new : SymVal) (v_llbc : LLBCVal) (mv : MrValue)
       (F_sub_new : BorShrFracMap)
       (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
       (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
       (vals_symB' : SymValEnv sc.ctx),
      ⌜pending = [] ∧
        h_dest.write? Ω₂ v_new = some Ω₃ ∧
        StateWF krate sc.opaqueAdts sc.ext Ω₃ ∧
        SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
          Ω₃ Γ' Γ_symB' S' L' env₂ vals_symB' wit₂.extShrLoans ∧
        SymBLeafCoherent sc.env sc.ctx sc.bridge Ω₃ Γ' Γ_symB' vals_symB' env₂ ∧
        v_new.hasLoans = false ∧
        (∀ bp ∈ boxDerefPtrPlacesInVal v_new, bp ∈ Ω₂.allBoxDerefPtrPlaces) ∧
        (∀ ℓ, v_new.containsBorrowMut ℓ = false) ∧
        (∀ ℓ_r, ¬ symValContainsBorrowShrLeaf ℓ_r v_new) ∧
        (∀ s_b, v_new.containsSymB s_b = false) ∧
        (∀ owns Lm ℓ₀, valShrFracSum owns Lm F_sub_new ℓ₀ v_new = 0) ∧
        (∀ owns ℓ_v, valResFracSum owns id F_sub_new ℓ_v v_new = 0) ∧
        v_llbc ≠ .bot ∧ v_llbc.hasOuterLoan = false ∧
        (∀ p_h v_in, v_llbc = .box p_h v_in →
          (∃ inner_s, v_new = .box inner_s) ∨ (∃ σ ty_b, v_new = .sym σ ty_b) ∨ (∃ σ ty_b, v_new = .symB σ ty_b)) ∧
        L' = wit₂.L ∧ Γ_symB' = wit₂.Γ_symB ∧ S' = wit₂.S ∧
        (∀ σ H_s a_s, wit₂.Γ.Binds σ H_s a_s → Γ'.Binds σ H_s a_s) ∧
        (∀ σ, ActivePlainSymIn Ω₂ wit₂.Γ_symB wit₂.complSyms σ →
          Γ'.get? σ = wit₂.Γ.get? σ)⌝ -∗
      P_core -∗
      P_pop -∗
      NaPool ci.γt (↑unsyncN) -∗
      extPin.pinInv -∗
      (evalTyAppPreds ctx.κ t_dst).ownPlace ci.γt p_mr v_llbc -∗
      concretizesApp ctx.κ t_dst v_llbc mv 64 -∗
      OwnValLoanFrac sc.env L' Γ' Γ_symB' S' ci.γt F_sub_new v_new τ_dest v_llbc -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (CharonSimInv sc ci TermPost extPin fr Ω₃ env₂ extPinHook)))

/-- Monotonic symbol-interval disjointness for `EvalPlaceExprRange ... s₁ s₂` with respect to
    in-flight `pending` (`[P1-SSB-2]`, synced with `6b2a35e1`: `Ω₁.freshSym ≤ s₁` and all symbols
    in `pending` are `< s₁`). -/
def EvalPlaceRangePendingDisj
    (pending : List (PendingEntry T)) (s₁ : SymId) : Prop :=
  ∀ e ∈ pending, ∀ σ ∈ symsInVal e.1, σ < s₁

theorem evalPlaceRangePendingDisj_nil (s₁ : SymId) :
    EvalPlaceRangePendingDisj (T := T) [] s₁ :=
  fun _ h => False.elim (List.not_mem_nil h)

/-- Persistent pre-Rvalue destination stability resource (`[P1-7]` + `[P1-B1]` + `[P1-SSB-2]` + `[P0]`):
    1. Threads **any** `pending : List (PendingEntry T)` (`[]` or `[(v_new, τ_new, mv, tys)]`)
       across ranged `it_pl` (`EvalPlaceExprRange ... s₁ s₂ Ω₁ dest sp Ω₂ it_pl`) under
       `Ω₁.freshSym ≤ s₁` and `∀ e ∈ pending, ∀ σ ∈ symsInVal e.1, σ < s₁`, and
    2. Checks out `live_place_pts_uninit T pc.env p_mr (.own 1) ty_mr` together with linear
       `CharonDestFocused ... pending` linked explicitly to `(dest, sp, h_dest)`. -/
noncomputable def CharonDestPre
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (dest : MiniRust.LLBC.Reg.Place)
    (p_mr : MrPlace) (ty_mr : _root_.MiniRust.Ty)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  iprop(□ (
    (∀ (pending : List (PendingEntry T))
       (s₁ s₂ : SymId) Ω₁ Ω₂ env₁ sp
       (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
       (Φ_pl : SymExecEnv sc.ctx → IProp GF),
      ⌜Ω₁.freshSym ≤ s₁ ∧
        EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₁ s₂ Ω₁ dest sp Ω₂ it_pl ∧
        (∀ e ∈ pending, ∀ σ ∈ symsInVal e.1, σ < s₁) ∧
        PlaceBoundsOk Ω₂ sp⌝ -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω₁ pending env₁ extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁) Φ_pl -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ env₂, Φ_pl env₂ ∗
          CharonSimInvPending sc ci TermPost extPin fr Ω₂ pending env₂ extPinHook))) ∧
    (∀ (pending : List (PendingEntry T))
       (th : Thread (BasicMem T)) (Ω₁ Ω₂ : SymState) (env₂ : SymExecEnv sc.ctx)
       (τ_dest : SymTy) (sp : SymPlace) (h_dest : SymHole) (v_old : SymVal)
       (mDest : PolyPlaceExpr)
       (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)),
      ⌜th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
        (Ω₁ = Ω ∨ ∃ rv v_new τ_new it_rv,
          EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω rv v_new τ_new Ω₁ it_rv) ∧
        EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl ∧
        PlaceBoundsOk Ω₂ sp ∧ ResolvePlace Ω₂ sp h_dest ∧
        noAliasedBoxDerefPtr (pushPendingAnons Ω₂ (pending.map Prod.fst)) sp = true ∧
        h_dest.insideLoanShr = false ∧
        h_dest.read? Ω₂ = some v_old ∧ v_old.hasNoLoansOrBorrows = true ∧
        placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest ∧
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest⌝ -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω₂ pending env₂ extPinHook -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (t_dst : TyApp) (rty_dst : ResolvedTy),
          ⌜SymTyAppCompat sc.env τ_dest t_dst ∧
            TyApp.resolve? T pc ctx.κ t_dst false 64 = .ok rty_dst ∧
            rty_dst.ty = ty_mr ∧ Target.WidePtrWf T ∧ ty_mr.Wf T pc.env.prog⌝ ∗
          live_place_pts_uninit T pc.env p_mr (.own 1) ty_mr ∗
          CharonDestFocused sc ctx ci TermPost extPin fr th Ω₂ env₂ h_dest τ_dest mDest
            p_mr ty_mr t_dst pending extPinHook)))))

instance CharonDestPre_persistent
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (dest : MiniRust.LLBC.Reg.Place)
    (p_mr : MrPlace) (ty_mr : _root_.MiniRust.Ty)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    Persistent (PROP := IProp GF) (CharonDestPre sc ci TermPost extPin fr Ω dest p_mr ty_mr extPinHook) := by
  unfold CharonDestPre; infer_instance

theorem CharonDestPre_bind_itree_pending
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (pending : List (PendingEntry T))
    (fr : StackFrame (BasicMem T)) (Ω Ω₁ Ω₂ : SymState) (env₁ : SymExecEnv sc.ctx)
    (dest : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
    (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    {s₁ s₂ : SymId} (hs₁ : Ω₁.freshSym ≤ s₁)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₁ s₂ Ω₁ dest sp Ω₂ it_pl)
    (hdisj : ∀ e ∈ pending, ∀ σ ∈ symsInVal e.1, σ < s₁)
    (hbnd : PlaceBoundsOk Ω₂ sp)
    (p : MrPlace) (tyd : _root_.MiniRust.Ty) (Φ_pl : SymExecEnv sc.ctx → IProp GF) :
    CharonDestPre sc ci TermPost extPin fr Ω dest p tyd extPinHook -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω₁ pending env₁ extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁) Φ_pl -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ env₂, Φ_pl env₂ ∗
          CharonSimInvPending sc ci TermPost extPin fr Ω₂ pending env₂ extPinHook)) := by
  unfold CharonDestPre
  iintro #Hdest Hsim Hwp
  ihave Hbind := BI.and_elim_l $$ Hdest
  iapply Hbind $$ %pending %s₁ %s₂ %Ω₁ %Ω₂ %env₁ %sp %it_pl %Φ_pl [] Hsim Hwp
  ipureintro; exact ⟨hs₁, hexpr, hdisj, hbnd⟩

theorem CharonDestPre_bind_itree
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T)) (Ω Ω₁ Ω₂ : SymState) (env₁ : SymExecEnv sc.ctx)
    (dest : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
    (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
    (hbnd : PlaceBoundsOk Ω₂ sp)
    (p : MrPlace) (tyd : _root_.MiniRust.Ty) (Φ_pl : SymExecEnv sc.ctx → IProp GF) :
    CharonDestPre sc ci TermPost extPin fr Ω dest p tyd extPinHook -∗
      CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁) Φ_pl -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ env₂, Φ_pl env₂ ∗ CharonSimInv sc ci TermPost extPin fr Ω₂ env₂ extPinHook)) := by
  obtain ⟨s₁, s₂, hs₁, hexpr_r⟩ := hexpr
  iintro #Hdest Hsim Hwp
  ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω₁ env₁ extPinHook).mpr $$ Hsim
  ihave Hrun := CharonDestPre_bind_itree_pending [] fr Ω Ω₁ Ω₂ env₁ dest sp it_pl
    hs₁ hexpr_r (evalPlaceRangePendingDisj_nil s₁) hbnd p tyd Φ_pl $$ Hdest HsimP Hwp
  iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hrun
  iintro ⟨%env₂, Hφ, HsimP₂⟩
  ihave Hsim₂ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω₂ env₂ extPinHook).mp $$ HsimP₂
  iexists env₂; iframe Hφ Hsim₂

end CanonicalSimInv

/-! ## Section 2: Directly-Proved `CharonStateInterp` Storage & Context Operations -/

section DirectStateOps

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

theorem local_info_ok_of_mem_sbLocals
    {ctx : AstFunCtx T GF pc sem} {loc : LocalId}
    (hmem : loc ∈ ctx.sb.locals.map (·.index))
    (hsized : ∀ pty rty,
      (loc, pty) ∈ ctx.pf.locals →
      ctx.κ.resolvePoly? pty false 64 = .ok rty →
      ∃ sz al, rty.pointee.layout = .Sized sz al) :
    ∃ pty rty sz al,
      (loc, pty) ∈ ctx.pf.locals ∧
      ctx.κ.resolvePoly? pty false 64 = .ok rty ∧
      rty.ty.layout? T = some (.Sized sz al) ∧
      rty.ty.Wf T pc.env.prog ∧
      ctx.mfn.locals.get ⟨mkName loc⟩ = some rty.ty := by
  obtain ⟨pty, rty, _, hmem_pf, hres, hmfn⟩ := astFunLowered_local_info hmem
  have hwf_mfn : rty.ty.Wf T pc.env.prog := ctx.κ.resolvePoly?_ty_wf hres
  have hlay_eq : rty.ty.layout? T = some rty.pointee.layout := ctx.κ.resolvePoly?_layout hres
  obtain ⟨sz, al, hsz⟩ := hsized pty rty hmem_pf hres
  exact ⟨pty, rty, sz, al, hmem_pf, hres, hsz ▸ hlay_eq, hwf_mfn, hmfn⟩

theorem storageDead_param_ok_id
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook :=
  .rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem shallowBoxBot_extract_from_ownValPlace
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {F : BorShrFracMap}
    {p : MrPlace} {innerTy innerTy' : SymTy} {boxPolyTy : PolyTyId} {v_llbc : LLBCVal}
    {I_T boxSem : SemTyInterp T GF pc} (br : BoxSemBridge pc I_T boxSem)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx boxPolyTy boxSem) :
    OwnValPlace env L Γ Γ_symB S γt F p (.box (.bot innerTy)) (.box innerTy') boxPolyTy v_llbc ⊢@{IProp GF}
      ∃ (p_heap : MrPlace) (bid : AllocId) (sz : Size) (al : Align),
        ⌜v_llbc = .box p_heap .bot ∧
          p_heap.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧
          0 < p_heap.ptr.thin_pointer.addr ∧
          al.isAligned p_heap.ptr.thin_pointer.addr = true ∧
          I_T.resolvedTy.ty.layout? T = some (.Sized sz al)⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr p_heap.ptr) boxSem.resolvedTy.ty ∗
        stackSlotTok T bid .Heap p_heap.ptr.thin_pointer.addr sz al ∗
        live_place_pts_uninit T pc.env p_heap (.own 1) I_T.resolvedTy.ty :=
  OwnLocalBoxBot_extract_shallowDrop env L Γ Γ_symB S γt F p innerTy innerTy' boxPolyTy v_llbc br hcoh

end DirectStateOps

/-! ## Section 3: Operational Adapter Structures (`BorrowsOps`, `ExpandRefOps`, `PlaceOpOps`,
    `StmtStateOps`, `DropPlaceOps`) & Unified `CharonB3aOps` -/

section OperationalAdapters

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

/-- Canonical Phase-2 Borrow-Lifecycle B3a operational interface (`M48`: `ReorgSoundBorrows`),
    incorporating `[P1-12]` & `[P1-B4..B6]`:
    - `CharonStateInterpBody ... extPin₁ -∗` is **outermost** on every method,
    - `∃ a_sl ...` / `∃ a_l1 ...` live **inside** `LUpd1`,
    - Eliminates `absLoanShrFlat` (`snap.containsLoanShr ℓ₀ = false` / `AbsBorrowMutPlain`) via
      unified `endShrBorHoleBorrow{Shr,Res}Transport`, `endShrLoanNestedTransport`, and arbitrary
      `C : SymValCtx` on `.absHole`. -/
structure BorrowsOps
    (sc : CharonStateCtx T GF Eff pc krate fd) where
  endShrLoanSymHoleTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h : SymHole) (ℓ : LLBC.Loan) (snap : SymVal)
      (_hlook : h.read? Ω = some (.loanShr ℓ snap))
      (_hnotInShr : h.insideLoanShr = false)
      (_hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (_hnoSelf : snap.containsLoan ℓ = false)
      (_hupd : h.write? Ω snap = some Ω')
      (_hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L →
        (∀ ℓ_p, ℓ_p ≠ wit.L ℓ → S'.get? ℓ_p = wit.S.get? ℓ_p) →
        (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
          S'.get? (wit.L ℓ_b) = wit.S.get? (wit.L ℓ_b)) →
        (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
          S'.get? (wit.L ℓ_now) = wit.S.get? (wit.L ℓ_now)) →
        (∀ r ∈ extRet', S'.get? r.2.1 = wit.S.get? r.2.1) →
        slotRes' = wit.slotRes → U' = wit.U → edges' = wit.edges → ectx' = wit.ectx →
        F_abs' = wit.F_abs → shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)
  endShrLoanAbsHoleTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (aid : AbsId) (idx : Nat) (C : SymValCtx) (ℓ : LLBC.Loan) (snap : SymVal)
      (_hloan : (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanShr ℓ snap))
      (_hnotInShr : C.insideLoanShr = false)
      (_hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (_hnoSelf : snap.containsLoan ℓ = false)
      (_huniqLoan : Ω.UniqueAbsAt aid)
      (_hupd : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω snap = some Ω')
      (_hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L →
        (∀ ℓ_p, ℓ_p ≠ wit.L ℓ → S'.get? ℓ_p = wit.S.get? ℓ_p) →
        (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
          S'.get? (wit.L ℓ_b) = wit.S.get? (wit.L ℓ_b)) →
        (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
          S'.get? (wit.L ℓ_now) = wit.S.get? (wit.L ℓ_now)) →
        (∀ r ∈ extRet', S'.get? r.2.1 = wit.S.get? r.2.1 ∧
          (r ∉ wit.extShrRetired → S'.get? r.2.1 = some r.2.2.2)) →
        slotRes' = wit.slotRes → U' = wit.U → edges' = wit.edges → ectx' = wit.ectx →
        (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
          ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (wit.F_abs B₀.id) →
            (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
        (∀ id p, p ∈ shrReqs' id → p ∈ wit.shrReqs id) →
        (∀ r ∈ wit.extShrRetired, r ∈ extRet') →
        ((∃ A₀ ∈ Ω.abs, A₀.id = aid ∧ A₀.canEnd = false ∧ C = .hole) →
          ∃ (q_tot : Qp) (pin : ShrLoanPinEntry T GF Eff pc),
            wit.S.get? (wit.L ℓ) = some pin ∧
            (pin.isScaledHi = true → q_tot = 1) ∧
            ((ℓ, wit.L ℓ, q_tot, pin) ∈ extRet' ∨ pin.isCallRetHi = true)) →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      NaPool γt (↑unsyncN) -∗
      |={⊤}=> (NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)
  endShrLoanNestedTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_loan : SymLoanTarget) (ℓ : LLBC.Loan) (snap : SymVal)
      (_hlook : h_loan.read? Ω = some (.loanShr ℓ snap))
      (_hInShr : h_loan.insideLoanShr = true)
      (_hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (_hnoSelf : snap.containsLoan ℓ = false)
      (_huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
      (_hupd : h_loan.replaceWithVal? Ω snap = some Ω')
      (_hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L →
        (∀ ℓ_p, ℓ_p ≠ wit.L ℓ → S'.get? ℓ_p = wit.S.get? ℓ_p) →
        (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
          S'.get? (wit.L ℓ_b) = wit.S.get? (wit.L ℓ_b)) →
        (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
          S'.get? (wit.L ℓ_now) = wit.S.get? (wit.L ℓ_now)) →
        (∀ r ∈ extRet', S'.get? r.2.1 = wit.S.get? r.2.1) →
        slotRes' = wit.slotRes → U' = wit.U → edges' = wit.edges → ectx' = wit.ectx →
        (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
          ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (wit.F_abs B₀.id) →
            (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)
  endShrBorHoleBorrowShrTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy)
      (_hlook : h_bor.read? Ω = some (.borrowShr ℓ ty))
      (_hcont : Ω.containsLoanShr ℓ)
      (_hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (_hupd : h_bor.write? Ω (.bot (.ref .erased ty .Shared)) = some Ω')
      (_hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)
  endShrBorHoleBorrowResTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy)
      (_hlook : h_bor.read? Ω = some (.borrowRes ℓ ty))
      (_hcont : Ω.containsLoanShr ℓ)
      (_hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (_hupd : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω')
      (_hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)
  endShrBorHoleBorrowFake :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_bor : SymHole) (ty : SymTy)
      (_hlook : h_bor.read? Ω = some (.borrowFake ty))
      (_hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (_hupd : h_bor.write? Ω (.bot (.ref .erased ty .Shared)) = some Ω')
      (_hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)
  activateResBorTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ Ω₂ Ω₃ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_loan h_bor : SymHole) (ℓ : LLBC.Loan) (ty_bor ty_loan : SymTy) (v v_bor : SymVal)
      (_hloan : h_loan.read? Ω = some (.loanShr ℓ v))
      (_hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
      (_hnotInShrLoan : h_loan.insideLoanShr = false)
      (_hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (_hvalid : v.canEndMutBor = true)
      (_hactCompat : (ty_loan = ty_bor ∧ v_bor = v) ∨
        (∃ elemTy elemTy' elemTy₀ es, ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
          v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧ elemTy'.eqUpToRegions elemTy = true))
      (_hclear₁ : h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) = some Ω₁)
      (_hclear₂ : h_loan.write? Ω₁ v = some Ω₂) (_hfresh : Ω₂.LoanFresh ℓ)
      (_hupd₁ : h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃)
      (_hupd₂ : h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω')
      (_hnoShr : ¬ SymStateContainsBorrowShr Ω ℓ)
      (_hnoRes₁ : ¬ Ω₁.containsBorrowShrRes ℓ)
      (_hnoFin : ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsBorrowShrRes ℓ)
      (_hhostFin : SymHoleHostedLoanMut Ω' ℓ)
      (_hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L →
        (∀ ℓ_p, ℓ_p ≠ wit.L ℓ → S'.get? ℓ_p = wit.S.get? ℓ_p) →
        (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
          S'.get? (wit.L ℓ_b) = wit.S.get? (wit.L ℓ_b)) →
        (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
          S'.get? (wit.L ℓ_now) = wit.S.get? (wit.L ℓ_now)) →
        (∀ r ∈ extRet', S'.get? r.2.1 = wit.S.get? r.2.1) →
        slotRes' = wit.slotRes → U' = wit.U → edges' = wit.edges → ectx' = wit.ectx →
        F_abs' = wit.F_abs → shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)
  endMutLoanLocalPlainTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_loan : SymLoanTarget) (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy) (v_in v_out : SymVal)
      (_hloc : h_loan.absId? = none)
      (_hloan : h_loan.read? Ω = some (.loanMut ℓ ty))
      (_hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
      (_hnotInShrLoan : h_loan.insideLoanShr = false)
      (_hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (_hvalid : v_in.canEndMutBor = true)
      (_hcoerce : coerceEndedMutVal ty v_in = some v_out)
      (_hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
      (_huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
      (_hupd₂ : h_loan.replaceWithVal? Ω₁ v_out = some Ω')
      (_hne : ∀ elemTy len σ elemTy', ty = .array elemTy len →
        v_in ≠ .sym σ (.slice elemTy') ∧ v_in ≠ .symB σ (.slice elemTy'))
      (_hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)
  endMutLoanLocalUnsizeSymTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_loan : SymLoanTarget) (h_bor : SymHole) (ℓ : LLBC.Loan)
      (elemTy elemTy' : SymTy) (len : Nat) (σ : SymId) (v_out : SymVal)
      (_hloc : h_loan.absId? = none)
      (_hloan : h_loan.read? Ω = some (.loanMut ℓ (.array elemTy len)))
      (_hbor : h_bor.read? Ω = some (.borrowMut ℓ (.sym σ (.slice elemTy'))))
      (_hnotInShrLoan : h_loan.insideLoanShr = false)
      (_hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (_hcoerce : coerceEndedMutVal (.array elemTy len) (.sym σ (.slice elemTy')) = some v_out)
      (_hupd₁ : h_bor.write? Ω (.bot (.ref .erased (.array elemTy len) .Mut)) = some Ω₁)
      (_huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
      (_hupd₂ : h_loan.replaceWithVal? Ω₁ v_out = some Ω')
      (_hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes →
        (∀ ℓ_p, wit.U ℓ_p = none → U' ℓ_p = none) →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (iprop(∃ (a_sl : sc.ctx.carrier (.slice elemTy'))
          (he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy)
          (_hlen : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len),
          ⌜env_exec.vals σ (.slice elemTy') = some a_sl⌝ ∗
          (let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
           let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
           let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
           let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
           let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
           CharonStateInterp sc γt γf fr Ω' env' extPin₂)))
  endMutLoanLocalUnsizeSymBTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_loan : SymLoanTarget) (h_bor : SymHole) (ℓ : LLBC.Loan)
      (elemTy elemTy' : SymTy) (len : Nat) (σ : SymId) (v_out : SymVal)
      (_hloc : h_loan.absId? = none)
      (_hloan : h_loan.read? Ω = some (.loanMut ℓ (.array elemTy len)))
      (_hbor : h_bor.read? Ω = some (.borrowMut ℓ (.symB σ (.slice elemTy'))))
      (_hnotInShrLoan : h_loan.insideLoanShr = false)
      (_hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (_hcoerce : coerceEndedMutVal (.array elemTy len) (.symB σ (.slice elemTy')) = some v_out)
      (_hupd₁ : h_bor.write? Ω (.bot (.ref .erased (.array elemTy len) .Mut)) = some Ω₁)
      (_huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
      (_hupd₂ : h_loan.replaceWithVal? Ω₁ v_out = some Ω')
      (_hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes →
        (∀ ℓ_p, wit.U ℓ_p = none → U' ℓ_p = none) →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (iprop(∃ (a_sl : sc.ctx.carrier (.slice elemTy'))
          (he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy)
          (_hlen : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len),
          ⌜env_exec.vals σ (.slice elemTy') = some a_sl⌝ ∗
          (let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
           let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
           let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
           let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
           let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
           CharonStateInterp sc γt γf fr Ω' env' extPin₂)))
  endMutLoanAbsTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (aid : AbsId) (idx : Nat) (C : SymValCtx) (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy) (v_in v_out : SymVal)
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
      (_hloan : (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanMut ℓ ty))
      (_hnotInShrLoan : C.insideLoanShr = false)
      (_hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
      (_hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (_hvalid : v_in.canEndMutBor = true)
      (_huniqLoan : Ω.UniqueAbsAt aid)
      (_hplainAbs : v_in.isPlain = true)
      (_hcoerce : coerceEndedMutVal ty v_in = some v_out)
      (_hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
      (_huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
      (_hupd₂ : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω₁ v_out = some Ω')
      (_hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v_in ty a)
      (_hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx →
        (∀ bid, bid ≠ aid → F_abs' bid = wit.F_abs bid) →
        (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
          ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (wit.F_abs B₀.id) →
            (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (iprop(∃ a_l1 : sc.ctx.carrier ty,
          ⌜valOf env_exec = some a_l1⌝ ∗
          CharonStateInterp sc γt γf fr Ω' (env_exec.partialApplyKey aid (.loan ℓ) ty a_l1) extPin₂))

/-- Canonical Phase-2 `ExpandSymRef` B3a operational interface (`M49b`: `ReorgSoundExpandRef`),
    incorporating `[P1-12]`, `[P1-B4]`, and `[P1-B23-RER-1]`:
    - Removes unused `focusSymHoleLUpd` and duplicate `NaPool -∗ LUpd1`,
    - Places `CharonStateInterpBody ... extPin₁ -∗` **outermost** with `∃ a_ref` **inside** `LUpd1`,
    - Drops `σ_in ∉ wit.complSyms` in favor of internal `evacuateComplSym` + `evacuateFreshSyms`,
    - Syncs `shrReqs' = wit.shrReqs` and `preMapBack` `env₂` fold on `expandSymRefShrTransport`. -/
structure ExpandRefOps
    (sc : CharonStateCtx T GF Eff pc krate fd) where
  expandSymRefMutTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h : SymHole) (σ σ_in : SymId) (ρ : RegionVar) (innerTy : SymTy) (ℓ : LLBC.Loan) (aid : AbsId)
      (_hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
      (_hnotInShr : h.insideLoanShr = false) (_hnoBor : innerTy.hasBorrows = false)
      (_hreg : ρ ≠ .erased) (_hinnerRegs : ∀ r ∈ innerTy.allRegions, r = .erased ∨ r = ρ)
      (_hready : expandSymRefMutReady Ω σ = true)
      (_hfreshLoan : Ω.LoanFresh ℓ) (_hfreshSym : Ω.SymFresh σ_in) (_hfreshAbs : Ω.AbsIdFresh aid)
      (_hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁)
      (_hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        (∀ ℓ₀, ℓ₀ ≠ ℓ → L' ℓ₀ = wit.L ℓ₀) →
        S' = wit.S →
        (∀ ℓ₀, slotRes' (.loan ℓ₀) = wit.slotRes (.loan ℓ₀)) →
        (∀ σ₀ r₀, (σ₀ ≠ σ ∨ r₀ ≠ ρ) → slotRes' (.proj σ₀ r₀) = wit.slotRes (.proj σ₀ r₀)) →
        (∀ B ∈ Ω.abs, B.canEnd = false →
          (.proj σ ρ) ∈ (absInKeys B ++ absOutKeys B).map Prod.fst →
          slotRes' (.proj σ ρ) = wit.slotRes (.proj σ ρ)) →
        (∀ ℓ_p, wit.U ℓ_p = none → U' ℓ_p = none) →
        edges' = wit.edges →
        ectx'.edgeRes = wit.ectx.edgeRes → ectx'.consumers = wit.ectx.consumers →
        (∀ bid, bid ≠ aid → F_abs' bid = wit.F_abs bid) →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂
          (Ω₁.pushAbs (RegionAbs.mk aid [ρ] []
            [.projBorrows σ (.ref ρ innerTy .Mut) [ρ], .loanMut ℓ innerTy] true))
          L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (iprop(∃ (a_ref : sc.ctx.carrier (.ref ρ innerTy .Mut)),
          ⌜env_exec.vals σ (.ref ρ innerTy .Mut) = some a_ref⌝ ∗
          (let a_in := cast (sc.ctx.carrier_ref ρ innerTy .Mut) a_ref
           let env₁ := (env_exec.insertVal σ_in innerTy a_in).mintFreshLoan Ω.allLoans ℓ
           let env' := env₁.insertBack aid fun m_in =>
             match m_in.getTyped? (.loan ℓ) innerTy with
             | some a => pure ((SlotValMap.empty sc.ctx).insert (.proj σ ρ) innerTy a)
             | none => Aeneas.ITree.ub "missing expandSymRefMut input"
           let Ω' := Ω₁.pushAbs (RegionAbs.mk aid [ρ] []
             [.projBorrows σ (.ref ρ innerTy .Mut) [ρ], .loanMut ℓ innerTy] true)
           CharonStateInterp sc γt γf fr Ω' env' extPin₂)))
  expandSymRefShrTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (t : SymLoanTarget) (σ σ_in : SymId) (ρ : RegionVar) (innerTy : SymTy) (ℓ : LLBC.Loan) (aid : AbsId)
      (_hlook : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared)))
      (_huniq : ∀ aid₀, t.absId? = some aid₀ → Ω.UniqueAbsAt aid₀)
      (_hnonHole : ∀ aid₀ idx C, t = .absHole aid₀ idx C → C ≠ .hole)
      (_hflat : innerTy.flatMut = true ∧ innerTy.hasMutBorrow = false)
      (_hreg : ρ ≠ .erased)
      (_halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        ∀ ρ' ∈ e.regions, ρ' = ρ ∨ innerTy.containsRegion ρ' = true)
      (_hfreshLoan : Ω.LoanFresh ℓ) (_hfreshSym : Ω.SymFresh σ_in) (_hfreshAbs : Ω.AbsIdFresh aid)
      (_hupd : t.replaceWithVal? Ω (.borrowShr ℓ innerTy) = some Ω₁)
      (_hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        (∀ ℓ₀, ℓ₀ ≠ ℓ → L' ℓ₀ = wit.L ℓ₀) →
        (∀ ℓ_s, ℓ_s ≠ L' ℓ →
          (t.insideLoanShr = false ∨ wit.S.ownsSnapFn ℓ_s = true ∨
            (∀ ℓ_e, Ω.containsLoanShr ℓ_e = true → wit.L ℓ_e ≠ ℓ_s) ∨
            (∃ B ∈ Ω.abs, B.canEnd = false ∧ ∃ ℓ_b ty, .borrowShr ℓ_b ty ∈ B.entries ∧ wit.L ℓ_b = ℓ_s) ∨
            (∃ A ∈ Ω.abs, A.canEnd = false ∧ ∃ ℓ_now sn, .loanShr ℓ_now sn ∈ A.entries ∧ wit.L ℓ_now = ℓ_s) ∨
            (∃ r ∈ wit.extShrRetired, r.2.1 = ℓ_s)) →
          S'.get? ℓ_s = wit.S.get? ℓ_s) →
        wit.S.get? (L' ℓ) = none →
        (∀ ℓ₀, slotRes' (.loan ℓ₀) = wit.slotRes (.loan ℓ₀)) →
        (∀ σ₀ r₀, slotRes' (.proj σ₀ r₀) = wit.slotRes (.proj σ₀ r₀)) →
        U' = wit.U → edges' = wit.edges →
        ectx'.edgeRes = wit.ectx.edgeRes → ectx'.consumers = wit.ectx.consumers →
        (∀ B ∈ (SymState.pushAbs
            { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
                { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
            (RegionAbs.mk aid [ρ] []
              [.projBorrows σ (.ref ρ innerTy .Shared) [ρ],
               .loanShr ℓ (SymVal.mkSym σ_in innerTy)] true)).abs,
          ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
            ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (wit.F_abs B₀.id) →
              (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
        shrReqs' = wit.shrReqs →
        extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂
          (SymState.pushAbs
            { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
                { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
            (RegionAbs.mk aid [ρ] []
              [.projBorrows σ (.ref ρ innerTy .Shared) [ρ],
               .loanShr ℓ (SymVal.mkSym σ_in innerTy)] true))
          L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (iprop(∃ (a_ref : sc.ctx.carrier (.ref ρ innerTy .Shared)),
          ⌜env_exec.vals σ (.ref ρ innerTy .Shared) = some a_ref⌝ ∗
          (let env₁ := (env_exec.insertVal σ_in innerTy
             (cast (sc.ctx.carrier_ref ρ innerTy .Shared) a_ref)).mintFreshLoan Ω.allLoans ℓ
           let env₂ := if innerTy.hasBorrows then
             Ω.abs.foldl (fun envAcc A =>
               let rem := A.entries.foldl (fun (acc : List RegionVar) e =>
                 match e with
                 | .projLoans σ' _ R | .symProj σ' _ R true =>
                   if σ' == σ then acc ++ R.filter (fun r => innerTy.containsRegion r && (innerTy.giveBackSlotTy? [r]).isSome)
                   else acc
                 | _ => acc) []
               if rem.isEmpty then envAcc
               else envAcc.preMapBack A.id (fun m_in => rem.foldl (fun acc r => acc.erase (.proj σ_in r)) m_in)) env₁
             else env₁
           CharonStateInterp sc γt γf fr
             (SymState.pushAbs
               { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
                   { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
               (RegionAbs.mk aid [ρ] []
                 [.projBorrows σ (.ref ρ innerTy .Shared) [ρ],
                  .loanShr ℓ (SymVal.mkSym σ_in innerTy)] true))
             env₂
             extPin₂)))

/-! ### Computable `fd`-Scoped Place & Operand AST Well-Formedness (`fdPlaceAstWf`, `fdOperandAstWf`) -/

private def cso_regUnwrapPatternTy : MiniRust.LLBC.Reg.Ty → MiniRust.LLBC.Reg.Ty
  | .Pattern inner _ => cso_regUnwrapPatternTy inner
  | t => t

private def cso_checkScalarTyMatchesSym (krate : MiniRust.LLBC.Reg.Crate) (aliasFuel : Nat)
    (ty : MiniRust.LLBC.Reg.Ty) : Bool :=
  match SymTy.ofLLBCTy? krate aliasFuel ty with
  | some (.scalar s) => llbcTyEq ty.erase (.Scalar s)
  | _ => true

private def cso_checkConstExprAstWf (krate : MiniRust.LLBC.Reg.Crate) (aliasFuel : Nat) :
    MiniRust.LLBC.Reg.ConstExpr → Bool
  | ⟨kind, ty⟩ =>
    cso_checkScalarTyMatchesSym krate aliasFuel ty &&
    match kind with
    | .Bool _ => llbcTyEq (unwrapPatternTy ty.erase) (.Scalar .Bool)
    | .Integer iv => llbcTyEq (unwrapPatternTy ty.erase) (.Scalar (.Integer iv.ty))
    | .Char _ => llbcTyEq (unwrapPatternTy ty.erase) (.Scalar .Char)
    | .FnDef _ => match unwrapPatternTy ty.erase with | .FnDef _ => true | _ => false
    | .Repeat v cnt =>
      cso_checkConstExprAstWf krate aliasFuel v && cso_checkConstExprAstWf krate aliasFuel cnt
    | .Adt _ fs => fs.attach.all fun ⟨f, _⟩ => cso_checkConstExprAstWf krate aliasFuel f
    | .Cast inner => cso_checkConstExprAstWf krate aliasFuel inner
    | _ => true
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · have hlt := List.sizeOf_lt_of_mem ‹_›; omega

private def cso_unwrapAliasAndPatternTy (krate : MiniRust.LLBC.Reg.Crate) (aliasFuel : Nat)
    (ty : MiniRust.LLBC.Reg.Ty) : MiniRust.LLBC.Reg.Ty :=
  match aliasFuel with
  | 0 => cso_regUnwrapPatternTy ty
  | fuel' + 1 =>
    let u := cso_regUnwrapPatternTy ty
    match u with
    | .Adt ref =>
      if [isLoweredBoxTy krate.erase u.erase, isNonNullRef krate.erase ref.erase,
          isDynMetadataRef krate.erase ref.erase,
          ref.builtin == some .Str,
          (match ref.builtin with | some (.Tuple _) => true | _ => false)].any id then u
      else match (krate.typeDecls[ref.id]?).join with
        | some td => match td.kind with
          | .Alias inner => cso_unwrapAliasAndPatternTy krate fuel' (substLLBCTy ref.generics inner 0)
          | _ => u
        | none => u
    | _ => u
termination_by aliasFuel

private def cso_checkBoxDerefSrcTy (krate : MiniRust.LLBC.Reg.Crate) (aliasFuel : Nat)
    (ty : MiniRust.LLBC.Reg.Ty) (inner : SymTy) : Bool :=
  match ty with
  | .RawPtr pt _ =>
    match (SymTy.ofLLBCTy? krate aliasFuel pt).map (·.substRegion RegionVar.normalizeSig) with
    | some pt_s => pt_s.eqUpToRegions inner
    | none => false
  | .Pattern base _ =>
    match aliasFuel with
    | 0 => false
    | fuel' + 1 => cso_checkBoxDerefSrcTy krate fuel' base inner
  | .Adt ref =>
    if isNonNullRef krate.erase ref.erase then
      match ref.generics.types.head? with
      | some pt =>
        match (SymTy.ofLLBCTy? krate aliasFuel pt).map (·.substRegion RegionVar.normalizeSig) with
        | some pt_s => pt_s.eqUpToRegions inner
        | none => false
      | none => false
    else
      match aliasFuel with
      | 0 => false
      | fuel' + 1 =>
        match (krate.typeDecls[ref.id]?).join with
        | some td =>
          match td.kind with
          | .Alias innerAlias =>
            cso_checkBoxDerefSrcTy krate fuel' (substLLBCTy ref.generics innerAlias 0) inner
          | .Struct (f :: _) =>
            cso_checkBoxDerefSrcTy krate fuel' (substLLBCTy ref.generics f.ty 0) inner
          | _ => false
        | none => false
  | _ => false
termination_by (aliasFuel, sizeOf ty)

mutual
  /-- Computable `fd`-scoped AST well-formedness check for `MiniRust.LLBC.Reg.Place`
      (aligned 1-for-1 with `EvalRvalSoundArith.checkPlaceAstWf`). -/
  def fdPlaceAstWf (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl)
      (aliasFuel : Nat) : MiniRust.LLBC.Reg.Place → Bool
    | ⟨kind, ty⟩ =>
      cso_checkScalarTyMatchesSym krate aliasFuel ty &&
      match kind with
      | .Local x =>
        ((fd.body.bind fun sb => sb.locals.find? (·.index == x)).map
          fun ld => llbcTyEqModRegions ty.erase ld.ty.erase).getD false
      | .Global gid gs =>
        ((krate.globalDecls[gid]?).join.map fun gd =>
          llbcTyEqModRegions ty.erase
            (if gs.types.isEmpty && gs.constGenerics.isEmpty &&
                gs.traitRefs.isEmpty && gs.regions.isEmpty then gd.ty
             else substLLBCTy gs gd.ty 0).erase).getD false
      | .Projection base elem =>
        fdPlaceAstWf krate fd aliasFuel base &&
        let uBase := cso_unwrapAliasAndPatternTy krate aliasFuel base.ty
        match elem with
        | .Deref =>
          match uBase with
          | .Ref pt _ _ | .RawPtr pt _ => llbcTyEqModRegions ty.erase pt.erase
          | .Adt ref => isLoweredBoxTy krate.erase uBase.erase &&
            (ref.generics.types.head?.map (fun pt => llbcTyEqModRegions ty.erase pt.erase)).getD false
          | _ => false
        | .Field vid? fid =>
          match uBase with
          | .Adt ref =>
            if (match ref.builtin with | some (.Tuple _) => true | _ => false) then
              vid?.isNone && (ref.generics.types[fid]?.map (fun ft => llbcTyEqModRegions ty.erase ft.erase)).getD false
            else match (krate.typeDecls[ref.id]?).join with
              | none => false
              | some td =>
                Bool.or
                (match vid?, td.kind with
                 | none, .Struct fs | none, .Union fs =>
                   (fs[fid]?.map fun f => llbcTyEqModRegions ty.erase (substLLBCTy ref.generics f.ty 0).erase).getD false
                 | none, .Enum [vd] =>
                   (vd.fields[fid]?.map fun f => llbcTyEqModRegions ty.erase (substLLBCTy ref.generics f.ty 0).erase).getD false
                 | some vid, .Enum vs =>
                   ((vs[vid]?.bind fun vd => vd.fields[fid]?).map
                     fun f => llbcTyEqModRegions ty.erase (substLLBCTy ref.generics f.ty 0).erase).getD false
                 | _, _ => false)
                (vid?.isNone && fid == 0 && Bool.or (isLoweredBoxTy krate.erase uBase.erase) (isNonNullRef krate.erase ref.erase) &&
                  match (SymTy.ofLLBCTy? krate aliasFuel (ref.generics.types.head?.getD .Never) 0).map
                      (·.substRegion RegionVar.normalizeSig) with
                  | some pt_s => cso_checkBoxDerefSrcTy krate aliasFuel ty pt_s
                  | none => false)
          | _ => false
        | .Index op _ =>
          fdOperandAstWf krate fd aliasFuel op &&
          match uBase with
          | .Array elem _ | .Slice elem => llbcTyEqModRegions ty.erase elem.erase
          | _ => false
        | .Subslice fOp tOp _ =>
          fdOperandAstWf krate fd aliasFuel fOp && fdOperandAstWf krate fd aliasFuel tOp &&
          match uBase, cso_unwrapAliasAndPatternTy krate aliasFuel ty with
          | .Array elem _, .Slice pe | .Slice elem, .Slice pe => llbcTyEqModRegions pe.erase elem.erase
          | .Array elem _, .Array pe _ => llbcTyEqModRegions pe.erase elem.erase
          | _, _ => false
        | .Offset op _ => fdOperandAstWf krate fd aliasFuel op
        | .PtrMetadata => true
  termination_by pl => sizeOf pl

  /-- Computable `fd`-scoped AST well-formedness check for `MiniRust.LLBC.Reg.Operand`
      (aligned 1-for-1 with `EvalRvalSoundArith.checkOperandAstWf`). -/
  def fdOperandAstWf (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl)
      (aliasFuel : Nat) (op : MiniRust.LLBC.Reg.Operand) : Bool :=
    match op with
    | .Copy pl | .Move pl => fdPlaceAstWf krate fd aliasFuel pl
    | .Const c => cso_checkConstExprAstWf krate aliasFuel c
  termination_by sizeOf op
end

/-- Canonical Phase-2 Place & Operand WP operational interface (`M57`: `EvalPlaceAndOpSound`),
    incorporating `[P1-7]` (`CharonSimInvPending` threading) and `[P1-B1]` (synchronous lockstep
    `evalPlaceStepWP` with NO separate `LPlaceWP` premise in the continuation!). -/
structure PlaceOpOps
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Type _ where
  evalPlaceStepWP :
    ∀ (pending : List (PendingEntry T))
      (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr) (isAddrOf : Bool)
      {s₀ s₁ : SymId}
      (_hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl)
      (_hfresh_range : EvalPlaceRangePendingDisj pending s₀)
      (_hbnd : PlaceBoundsOk Ω₁ sp)
      (_hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
      (_hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
      (_hpi : PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv isAddrOf mPlace mmPlace)
      (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      (∀ env₁ p_mr ty_mr,
        Ψ env₁ -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁ pending env₁ extPinHook -∗
        Φ p_mr ty_mr) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmPlace Φ
  evalOperandCopyWP :
    ∀ (pending : List (PendingEntry T))
      (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω_pl : SymState) (env_exec : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (t : SymReadTarget) (v v_copy : SymVal) (τ : SymTy) (newSyms : List SymId)
      (upd : SymValEnv sc.ctx → SymValEnv sc.ctx)
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier τ))
      (mOp : PolyValueExpr) (mmOp : ValueExpr)
      {s₀ s_pl : SymId}
      (_hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_pl Ω pl sp Ω_pl it_pl)
      (_hfresh_pl : ∀ σ, s₀ ≤ σ → σ < s_pl → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false)
      (_hbounds : PlaceBoundsOk Ω_pl sp)
      (_hres : ResolvePlaceRead Ω_pl sp t)
      (_hread : ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_pl t v τ)
      (_htyPl : ∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ τ.eqUpToRegions ty_pl = true)
      (_hnoLoans : v.hasLoans = false) (_hnoMut : v.hasMutOrResBorrows = false)
      (_hnoBot : v.hasNoBot = true) (_hcopyTy : τ.isCopyable krate sc.opaqueAdts sc.ctx = true)
      (_hrefresh : RefreshCopyVal krate sc.ctx Ω_pl v v_copy newSyms upd)
      (_hfresh_pend : ∀ σ ∈ symsInVal v_copy, ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false)
      (_hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_pl env.vals v τ a)
      (_hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
      (_hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Copy pl.erase) mOp)
      (_hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
      (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
      (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF),
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            match valOf env₁ with
            | some a => pure (env₁.withVals upd, a)
            | none => Aeneas.ITree.ub "missing sym val") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω_pl (pending ++ [(v_copy, τ, mv, ty_mr)]) env_out extPinHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ
  evalOperandCopyStaticWP :
    ∀ (pending : List (PendingEntry T))
      (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω_pl : SymState) (env_exec : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (t : SymReadTarget) (gid : GlobalDeclId)
      (entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd sc.ctx) (σ_new : SymId)
      (mOp : PolyValueExpr) (mmOp : ValueExpr)
      {s₀ s_pl : SymId}
      (_hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_pl Ω pl sp Ω_pl it_pl)
      (_hfresh_pl : ∀ σ, s₀ ≤ σ → σ < s_pl → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false)
      (_hbounds : PlaceBoundsOk Ω_pl sp)
      (_hres : ResolvePlaceRead Ω_pl sp t)
      (_ht : (t = .staticLoan entry.loanId entry.symTy [] ∧
              Ω_pl.getStaticLoan? entry.loanId = some entry.symTy) ∨ t = .global gid [])
      (_hsglob : sc.sglobSig gid = some entry)
      (_htyPl : ∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧
        entry.symTy.eqUpToRegions ty_pl = true)
      (_hcopyTy : entry.symTy.isCopyable krate sc.opaqueAdts sc.ctx = true)
      (_hfresh : (pushPendingAnons Ω_pl (pending.map Prod.fst)).SymFresh σ_new)
      (_hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
      (_hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Copy pl.erase) mOp)
      (_hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
      (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
      (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier entry.symTy) → IProp GF),
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            pure (env₁.insertVal σ_new entry.symTy entry.layer1, entry.layer1)) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω_pl
          (pending ++ [(.sym σ_new entry.symTy, entry.symTy, mv, ty_mr)]) env_out extPinHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ
  evalOperandCopyDynStaticWP :
    ∀ (pending : List (PendingEntry T))
      (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω_pl : SymState) (env_exec : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (ℓ : LLBC.Loan) (ty : SymTy) (σ_new : SymId)
      (mOp : PolyValueExpr) (mmOp : ValueExpr)
      {s₀ s_pl : SymId}
      (_hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_pl Ω pl sp Ω_pl it_pl)
      (_hfresh_pl : ∀ σ, s₀ ≤ σ → σ < s_pl → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false)
      (_hbounds : PlaceBoundsOk Ω_pl sp)
      (_hres : ResolvePlaceRead Ω_pl sp (.staticLoan ℓ ty []))
      (_hstat : Ω_pl.getStaticLoan? ℓ = some ty)
      (_hnotGlob : ∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ)
      (_htyPl : ∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧
        ty.eqUpToRegions ty_pl = true)
      (_hcopyTy : ty.isCopyable krate sc.opaqueAdts sc.ctx = true)
      (_hfresh : (pushPendingAnons Ω_pl (pending.map Prod.fst)).SymFresh σ_new)
      (_hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
      (_hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Copy pl.erase) mOp)
      (_hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
      (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
      (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier ty) → IProp GF),
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            match env₁.vals.stat ℓ ty with
            | some a => pure (env₁.insertVal σ_new ty a, a)
            | none => Aeneas.ITree.ub "missing dynStatic loan val") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω_pl
          (pending ++ [(.sym σ_new ty, ty, mv, ty_mr)]) env_out extPinHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ
  evalOperandMoveWP :
    ∀ (pending : List (PendingEntry T))
      (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω_pl Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (h : SymHole) (v : SymVal) (τ : SymTy)
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier τ))
      (mOp : PolyValueExpr) (mmOp : ValueExpr)
      {s₀ s₁ : SymId}
      (_hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω_pl it_pl)
      (_hfresh_pl : ∀ σ, s₀ ≤ σ → σ < s₁ → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false)
      (_hbounds : PlaceBoundsOk Ω_pl sp) (_hres : ResolvePlace Ω_pl sp h)
      (_hbox : noAliasedBoxDerefPtr (pushPendingAnons Ω_pl (pending.map Prod.fst)) sp = true)
      (_hnotInShr : h.insideLoanShr = false)
      (_hread : h.read? Ω_pl = some v) (_hnoLoans : v.hasLoans = false)
      (_hnoBot : v.srHasNoBot = true) (_hnoIgn : v.hasIgnored = false)
      (_hnoBoxPtr : (boxDerefPtrPlacesInVal v).isEmpty = true)
      (_hty : placeSymTy? krate sc.ctx.aliasFuel pl = some τ)
      (_htym : semValMatchesErasedTy krate sc.opaqueAdts v τ = true)
      (_hwrite : h.write? Ω_pl (.bot τ) = some Ω')
      (_hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_pl env.vals v τ a)
      (_hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
      (_hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Move pl.erase) mOp)
      (_hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
      (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
      (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF),
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            match valOf env₁ with
            | some a => pure (env₁, a)
            | none => Aeneas.ITree.ub "missing sym val") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω' (pending ++ [(v, τ, mv, ty_mr)]) env_out extPinHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ
  evalOperandConstWP :
    ∀ (pending : List (PendingEntry T))
      (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
      (c : MiniRust.LLBC.Reg.ConstExpr) (v : SymVal) (τ : SymTy) (Ω₁ : SymState)
      (it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ))
      (mOp : PolyValueExpr) (mmOp : ValueExpr)
      {s₀ s₁ : SymId}
      (_hconst : EvalOperandWithRange krate sc.opaqueAdts sc.ctx sc.sglobSig
        (EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig) s₀ s₁ Ω (.Const c) v τ Ω₁ it_op)
      (_hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const c.erase) mOp)
      (_hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
      (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
      (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF),
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_op env_exec) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁ (pending ++ [(v, τ, mv, ty_mr)]) env_out extPinHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ
  evalOperandBoolWP :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
      (op : MiniRust.LLBC.Reg.Operand) (v_c : SymVal)
      (it_c : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool)))
      (mOp : PolyValueExpr) (mmOp : ValueExpr)
      (_hcond : EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω op v_c (.scalar .Bool) Ω₁ it_c)
      (_hop_ast : fdOperandAstWf krate fd sc.ctx.aliasFuel op = true)
      (_hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp)
      (_hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
      (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
      (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool)) → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_c env_exec) Ψ -∗
      (∀ env₁ a_b (b : Bool),
        ⌜b = cast sc.ctx.carrier_bool a_b⌝ -∗
        Ψ (env₁, a_b) -∗
        CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extPinHook -∗
        Φ (.Bool b) .Bool) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ
  evalDestPreWP :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
      (dest : MiniRust.LLBC.Reg.Place) (rv : MiniRust.LLBC.Reg.Rvalue)
      (v_new : SymVal) (τ_new : SymTy) (sp : SymPlace) (h_dest : SymHole)
      (it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new))
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (_hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω rv v_new τ_new Ω₁ it_rv)
      (_hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
      (_hbnd : PlaceBoundsOk Ω₂ sp) (_hres : ResolvePlace Ω₂ sp h_dest)
      (_hbox : noAliasedBoxDerefPtr Ω₂ sp = true)
      (mDest : PolyPlaceExpr) (mmDest : PlaceExpr)
      (_hdest_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel dest = true)
      (_hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest)
      (_hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest)
      (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
      (∀ p ty,
        CharonDestPre sc ci TermPost extPin fr Ω dest p ty extPinHook -∗
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
        Φ p ty) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmDest Φ

/-- Canonical Phase-2 `StmtSoundBasic` (`M59`) state operations over `CharonSimInv`,
    `CharonSimInvPending` (`[P1-7]`), `CharonDestPre` (`[P1-Basic-2]`), and `SymCtxPlaceTrace`
    `deinit_place_stmt` (`[P1-9]` + `[P1-B2]`). -/
structure StmtStateOps
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Type 2 where
  hargCount : sc.argCount = ctx.sb.argCount
  ret_slot_ptr :
    ∀ (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
      (_hret0 : (Ω.getLocal? 0).isSome = true),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
        (∃ ret_ptr : ThinPointer (BasicProvenance Unit),
          ⌜fr.locals.get { raw := mkName 0 } = some ret_ptr⌝) ∗
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook
  local_info_ok :
    ∀ (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
      (loc : LocalId) (τ : SymTy),
      Ω.getLocal? loc = some (.dead τ) ∨ (∃ v, Ω.getLocal? loc = some (.live v)) →
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
        ⌜∃ pty rty sz al,
          (loc, pty) ∈ ctx.pf.locals ∧
          ctx.κ.resolvePoly? pty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          rty.ty.Wf T pc.env.prog ∧
          ctx.mfn.locals.get ⟨mkName loc⟩ = some rty.ty⌝ ∗
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook
  storageLive_extra_acc :
    ∀ (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
      {loc : LocalId} {τ_d : SymTy} {pty : PolyTyId} {rty : ResolvedTy} {sz : Size} {al : Align}
      (_hgt : loc > ctx.sb.argCount)
      (_hdead : Ω.getLocal? loc = some (.dead τ_d) ∨ Ω.getLocal? loc = some (.live (.bot τ_d)))
      (_hmem : (loc, pty) ∈ ctx.pf.locals)
      (_hres : ctx.κ.resolvePoly? pty false 64 = .ok rty)
      (_hlay : rty.ty.layout? T = some (.Sized sz al)),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
        ((⌜fr.locals.get ⟨mkName loc⟩ = none⌝ ∗
          (∀ (id : AllocId) (ba : Address) (fr' : StackFrame (BasicMem T)),
            ⌜0 < ba ∧ al.isAligned ba = true ∧
              SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
              fr'.func = ctx.mfn ∧
              fr'.locals = fr.locals.insertOnly ⟨mkName loc⟩ { addr := ba, provenance := some (id, ()) } ∧
              (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y)⌝ -∗
            localPlace T fr' loc id ba rty.ty sz al -∗
            locOwn (GF := GF) ci.γf (.alloc id) pty .bot -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInv sc ci TermPost extPin fr' (Ω.storageLive loc τ_d) env_exec extPinHook))) ∨
         (∃ (old_id : AllocId) (old_ba : Address),
            localPlace T fr loc old_id old_ba rty.ty sz al ∗
            locOwn (GF := GF) ci.γf (.alloc old_id) pty .bot ∗
            (∀ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit))
               (fr' : StackFrame (BasicMem T)),
              ⌜new_ptr.provenance = some (new_id, ()) ∧
                0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
                SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
                fr'.func = ctx.mfn ∧
                fr'.locals = fr.locals.insertOnly ⟨mkName loc⟩ new_ptr ∧
                (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y)⌝ -∗
              localPlace T fr' loc new_id new_ptr.addr rty.ty sz al -∗
              locOwn (GF := GF) ci.γf (.alloc new_id) pty .bot -∗
              LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
                (CharonSimInv sc ci TermPost extPin fr' (Ω.storageLive loc τ_d) env_exec extPinHook))))
  storageDead_extra_acc :
    ∀ (fr : StackFrame (BasicMem T)) (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
      {loc : LocalId} {τ : SymTy} {pty : PolyTyId} {rty : ResolvedTy} {sz : Size} {al : Align}
      (_hgt : loc > ctx.sb.argCount)
      (_hbox : noAliasedBoxDerefPtr Ω (.ofLocal loc) = true)
      (_hty : Ω.localSymTy? loc = some τ)
      (_hdead : Ω.storageDead loc τ = some Ω₁)
      (_hmem : (loc, pty) ∈ ctx.pf.locals)
      (_hres : ctx.κ.resolvePoly? pty false 64 = .ok rty)
      (_hlay : rty.ty.layout? T = some (.Sized sz al)),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          (iprop((⌜fr.locals.get ⟨mkName loc⟩ = none⌝ ∗
            CharonSimInv sc ci TermPost extPin fr Ω₁ env_exec extPinHook) ∨
           (∃ (id : AllocId) (ba : Address) (v : LLBCVal),
              localPlace T fr loc id ba rty.ty sz al ∗
              locOwn (GF := GF) ci.γf (.alloc id) pty v ∗
              (ownValPlace ctx.κ ci.γt (stackPlace id ba) pty v ==∗
                live_place_pts_uninit T pc.env (stackPlace id ba) (.own 1) rty.ty) ∗
              (∀ (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
                 (fr' : StackFrame (BasicMem T)),
                ⌜fr.locals.remove ⟨mkName loc⟩ = (some { addr := ba, provenance := some (id, ()) }, locals') ∧
                  locals'.get ⟨mkName loc⟩ = none ∧
                  (∀ y, y ≠ ⟨mkName loc⟩ → locals'.get y = fr.locals.get y) ∧
                  fr'.func = ctx.mfn ∧ fr'.locals = locals'⌝ -∗
                LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
                  (CharonSimInv sc ci TermPost extPin fr' Ω₁ env_exec extPinHook)))))
  setDiscriminant_acc :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
      {dest : MiniRust.LLBC.Reg.Place} {vid : VariantId} {sp : SymPlace} {h_dest : SymHole}
      {tid : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {td : TypeDecl} {variants : List VariantDecl} {vd : VariantDecl} {v_old : SymVal}
      {ref : MiniRust.LLBC.Reg.TypeDeclRef} {disc : Int}
      {mDest : PolyPlaceExpr} {mmDest : PlaceExpr}
      {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (_hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω dest sp Ω₁ it_pl)
      (_hbounds : PlaceBoundsOk Ω₁ sp) (_hres : ResolvePlace Ω₁ sp h_dest)
      (_hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (_hnotInShr : h_dest.insideLoanShr = false)
      (_hread : h_dest.read? Ω₁ = some v_old) (_hnoLB : v_old.hasNoLoansOrBorrows = true)
      (_hdestTy : placeSymTy? krate sc.ctx.aliasFuel dest = some (.adt tid rs ts cs trs))
      (_htd : (krate.typeDecls[tid]?).join = some td) (_henum : td.kind = .Enum variants)
      (_hvd : variants[vid]? = some vd) (_hfieldless : vd.fields = [])
      (_hwrite : h_dest.write? Ω₁ (.variant tid vid vd.discriminant.value []) = some Ω₂)
      (_hdisc : dest.ty = .Adt ref) (_hvdisc : variantDiscriminant? pc.bundle ref.id vid = .ok disc)
      (_hdest_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel dest = true)
      (_hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest)
      (_hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest)
      (Φ_pl : SymExecEnv sc.ctx → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Φ_pl -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmDest
        (fun p ty => iprop(∃ env₁ mrVariants discr_ty disc0 size align var data,
          Φ_pl env₁ ∗
          ⌜ty = .Enum mrVariants discr_ty disc0 size align ∧
            ty.Wf T pc.env.prog ∧
            mrVariants.get disc = some var ∧
            align.isAligned p.ptr.thin_pointer.addr = true ∧
            SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          live_place_pts T pc.env p (.own 1) data var.ty ∗
          live_place_inbounds T p size ∗
          (live_place_pts T pc.env p (.own 1) (.Variant disc data) ty -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInv sc ci TermPost extPin fr Ω₂ env₁ extPinHook))))
  assign_simple_uninit_acc :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ Ω₂ Ω₃ : SymState) (env₂ : SymExecEnv sc.ctx)
      {dest : MiniRust.LLBC.Reg.Place} {rv : MiniRust.LLBC.Reg.Rvalue}
      {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
      {mDest : PolyPlaceExpr}
      {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
      {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (p : MrPlace) (mv : MrValue) (tyd tys : _root_.MiniRust.Ty)
      (_hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω rv v_new τ_new Ω₁ it_rv)
      (_hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
      (_hbnd : PlaceBoundsOk Ω₂ sp)
      (_hres : ResolvePlace Ω₂ sp h_dest)
      (_hbox : noAliasedBoxDerefPtr (pushPendingAnons Ω₂ [v_new]) sp = true)
      (_hnotInShr : h_dest.insideLoanShr = false)
      (_hread : h_dest.read? Ω₂ = some v_old) (_hnoLB : v_old.hasNoLoansOrBorrows = true)
      (_htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
      (_htyEq : τ_new.eqUpToRegions τ_dest = true)
      (_hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
      (_hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest),
      CharonDestPre sc ci TermPost extPin fr Ω dest p tyd extPinHook -∗
      val_valid T pc.env mv tys -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω₂ [(v_new, τ_new, mv, tys)] env₂ extPinHook -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(⌜tyd = tys ∧ Target.WidePtrWf T ∧ tyd.Wf T pc.env.prog⌝ ∗
          live_place_pts_uninit T pc.env p (.own 1) tyd ∗
          val_valid T pc.env mv tyd ∗
          (if Bool.and (rvalueNeedsRetag rv.erase) (!tyDefinitelyNoRetag ctx.krate dest.ty.erase) then
            iprop(∃ D : IProp GF,
              ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv tyd).run) @>
                langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
              D ∗
              (live_place_pts T pc.env p (.own 1) mv tyd -∗ D -∗
                ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                    ⌜Thread.SameRuntime th thV ∧
                      PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                    LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
                      ⊤ ci.entryMask ci.entryMask thV mmDestV
                      (fun p' ty' => iprop(⌜p' = p ∧ ty' = tyd⌝ ∗
                        live_place_pts T pc.env p' (.own 1) mv ty' ∗ D ∗
                        (live_place_pts T pc.env p' (.own 1) mv ty' -∗ D -∗
                          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
                            (CharonSimInv sc ci TermPost extPin fr Ω₃ env₂ extPinHook))))) ∧
                  (∀ lid lty,
                    ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                      (!tyHasSafePtr lty) = true⌝ -∗
                    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
                      (CharonSimInv sc ci TermPost extPin fr Ω₃ env₂ extPinHook)))))
           else
            (live_place_pts T pc.env p (.own 1) mv tyd -∗
              LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
                (CharonSimInv sc ci TermPost extPin fr Ω₃ env₂ extPinHook)))))
  assign_boxDerefTransmute_stmt :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ Ω₂ Ω₃ : SymState) (env_exec : SymExecEnv sc.ctx)
      {dest : MiniRust.LLBC.Reg.Place} {op : MiniRust.LLBC.Reg.Operand}
      {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
      {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
      {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      {srcPlace boxPlace : MiniRust.LLBC.Reg.Place} {elem : MiniRust.LLBC.Reg.ProjectionElem}
      {mDest : PolyPlaceExpr} {tgt : PolyTyId} {innerVal : PolyValueExpr}
      {mmDest : PlaceExpr} {mmRval : ValueExpr}
      (_hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω
        (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) v_new τ_new Ω₁ it_rv)
      (_hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
      (_hbnd : PlaceBoundsOk Ω₂ sp) (_hres : ResolvePlace Ω₂ sp h_dest)
      (_hbox : noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true)
      (_hnotInShr : h_dest.insideLoanShr = false)
      (_hread : h_dest.read? Ω₂ = some v_old) (_hnoLB : v_old.hasNoLoansOrBorrows = true)
      (_htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
      (_htyEq : τ_new.eqUpToRegions τ_dest = true)
      (_hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
      (_hop : op = .Copy srcPlace ∨ op = .Move srcPlace)
      (_hsrc : srcPlace.kind = .Projection boxPlace elem)
      (_hinner : (∃ mBox, elem = .Field none 0 ∧ isLoweredBoxTy ctx.krate boxPlace.ty.erase = true ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle boxPlace.erase mBox ∧ innerVal = .Load mBox) ∨
        OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase innerVal)
      (_hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest)
      (_hty : TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase tgt)
      (_hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest)
      (_hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
        (.UnOp (.Cast (.Transmute tgt)) innerVal) mmRval)
      (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec) (fun (env₁, _) =>
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁) Ψ) -∗
      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th (.Assign mmDest mmRval)
        (fun th1 => iprop(⌜th1 = th⌝ ∗ ∃ env₂, Ψ env₂ ∗ CharonSimInv sc ci TermPost extPin fr Ω₃ env₂ extPinHook))
  assign_boxAdt_slice_stmt :
    ∀ (fr : StackFrame (BasicMem T)) (Ω Ω₁ Ω₂ Ω₃ : SymState) (env_exec : SymExecEnv sc.ctx)
      {dest : MiniRust.LLBC.Reg.Place} {ref : MiniRust.LLBC.Reg.TypeDeclRef}
      {ptrOp : MiniRust.LLBC.Reg.Operand} {extraOps : List MiniRust.LLBC.Reg.Operand}
      {rest : List _root_.MiniRust.LLBC.Statement}
      {st : AstState T ctx ci (.Assign dest.erase (.Aggregate (.Adt ref.erase none none) (ptrOp.erase :: extraOps.map MiniRust.LLBC.Reg.Operand.erase)) :: rest)}
      (_hst_fr : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
      {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
      {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      {ptrTmp : Nat} {extraTmps : List Nat} {mDest : PolyPlaceExpr} {destTyId : PolyTyId}
      {withRetag : Bool} {initStmts boxSlice : List PolyStatement} {mRestBox : List _root_.MiniRust.Statement}
      (_hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω
        (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) v_new τ_new Ω₁ it_rv)
      (_hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
      (_hbnd : PlaceBoundsOk Ω₂ sp) (_hres : ResolvePlace Ω₂ sp h_dest)
      (_hbox : noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true)
      (_hnotInShr : h_dest.insideLoanShr = false)
      (_hread : h_dest.read? Ω₂ = some v_old) (_hnoLB : v_old.hasNoLoansOrBorrows = true)
      (_htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
      (_htyEq : τ_new.eqUpToRegions τ_dest = true)
      (_hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
      (_hboxTy : isLoweredBoxTy ctx.krate dest.ty.erase = true)
      (_hwt : withRetag = (!tyDefinitelyNoRetag ctx.krate dest.ty.erase))
      (_hnodup : (ptrTmp :: extraTmps).Nodup)
      (_hops : AstBoxAdtOpsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf.locals
        (ctx.sb.locals.map (·.index)) (ptrOp.erase :: extraOps.map MiniRust.LLBC.Reg.Operand.erase) (ptrTmp :: extraTmps) initStmts)
      (_hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest)
      (_hty : TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase destTyId)
      (_hslice : boxSlice = initStmts ++ [.Assign mDest (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local ptrTmp)))] ++
        ((ptrTmp :: extraTmps).map PolyStatement.StorageDead) ++ (if withRetag then [.Validate mDest false] else []))
      (_hinst : StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
        boxSlice (.StorageLive ⟨mkName ptrTmp⟩ :: mRestBox))
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      (Φ_end : StackFrame (BasicMem T) → AstState T ctx ci rest → SymExecEnv sc.ctx → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec) (fun (env₁, _) =>
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁) Ψ) -∗
      (∀ fr_end (st' : AstState T ctx ci rest) env₂,
        ⌜Thread.SameRuntime st.th st'.th ∧
          st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        Ψ env₂ -∗
        CharonSimInv sc ci TermPost extPin fr_end Ω₃ env₂ extPinHook -∗
        Φ_end fr_end st' env₂) -∗
      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask st.th (.StorageLive ⟨mkName ptrTmp⟩)
        (fun th1 => iprop(∃ callers1 fr1 callers0 fr0,
          ⌜st.th.stack = callers0 ++ [fr0] ∧ th1.stack = callers1 ++ [fr1] ∧ th1.state = .Enabled ∧
            fr1.func = fr0.func ∧ fr1.next_block = fr0.next_block ∧ fr1.next_stmt = fr0.next_stmt⌝ ∗
          MonoStmtsWP ctx.κ ci.γt ci.γf TermPost ci.tid ci.entryMask
            { th1 with stack := callers1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }
            mRestBox (fun th_end => iprop(∃ (fr_end : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
              ⌜Thread.SameRuntime st.th th_end ∧
                th_end = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                           state := .Enabled, unwind_payloads := ci.up } ∧
                st'.th = th_end ∧ fr_end.func = ctx.mfn ∧
                fr_end.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
                fr_end.extra = () ∧ LLBC.IrisExt.specMapSorted fr_end.locals ∧
                (∀ l p, fr_end.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)⌝ ∗
              (∃ env₂, Φ_end fr_end st' env₂)))))
  assign_boxAdt_tyLowers_impossible :
    ∀ {dest : MiniRust.LLBC.Reg.Place} {destTyId : PolyTyId} {ref : MiniRust.LLBC.Reg.TypeDeclRef}
      {ptrOp : MiniRust.LLBC.Reg.Operand} {extraOps : List MiniRust.LLBC.Reg.Operand}
      {Ω Ω₁ : SymState} {v_new : SymVal} {τ_new τ_dest : SymTy}
      {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)},
      EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω
        (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) v_new τ_new Ω₁ it_rv →
      placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest →
      τ_new.eqUpToRegions τ_dest = true →
      isLoweredBoxTy ctx.krate dest.ty.erase = true →
      TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase destTyId →
      (∃ rty, ctx.κ.resolvePoly? destTyId false 64 = .ok rty) →
      False
  extract_return_slots :
    ∀ (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
      {v_ret : SymVal}
      (_hfn : fr.func = ctx.mfn)
      (_hsorted : LLBC.IrisExt.specMapSorted fr.locals)
      (_hdom : ∀ l p, fr.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)
      (_hlive : Ω.getLocal? 0 = some (.live v_ret))
      (_howned : v_ret.isOwnedReturned = true)
      (_hrestClean : ∀ x v, x ≠ 0 → Ω.getLocal? x = some (.live v) → v.hasNoLoansOrBorrows = true)
      (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) (Post : MrValue → IProp GF),
      (∀ ret_val : MrValue,
        val_valid T pc.env ret_val ci.callee_ret_ty -∗
        NaPool ci.γt (↑unsyncN) -∗
        extPin.pinInv -∗
        Ψ (.ret env_exec) -∗
        Post ret_val) -∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
      Ψ (.ret env_exec) -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (ret_local_ptr : ThinPointer (BasicProvenance Unit)) (ret_val : MrValue)
            (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
            (rest_slots : List (LocalName × ThinPointer (BasicProvenance Unit))) (D : IProp GF),
          ⌜List.Perm fr.locals.entries ((ctx.mfn.ret, ret_local_ptr) :: rest_slots) ∧
            ret_local_ptr.provenance = some (ret_id, ()) ∧
            ci.callee_ret_ty.layout? T = some (.Sized ret_sz ret_al) ∧
            ci.callee_ret_ty.Wf T pc.env.prog ∧
            (D ⊢@{IProp GF}
              WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val ci.callee_ret_ty).run) @>
                langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          D ∗
          stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
          live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1)
            ret_val ci.callee_ret_ty ∗
          listSep (live_local_slot_res T pc.env ctx.mfn) rest_slots ∗
          (D -∗ Post ret_val)))
  /-- `[P1-9]` & `[P1-B2]` General `SymCtxPlaceTrace`-focused `.Deinit mmPlace` statement transition:
      works uniformly across stack locals, `*(&mut T)`, `*Box<T>`, unsized `&mut [T]` slice elements,
      and `drop_glue`'s `(*_1).field` (`sc.dropRoot? = some cfg`) without stack-only `HasHolePlace`! -/
  deinit_place_stmt :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (mmPlace : PlaceExpr)
      {sp : SymPlace} {mPlace : PolyPlaceExpr}
      {h_pl : SymHole} {τ_pl : SymTy}
      {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (_hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
      (_hbnd : PlaceBoundsOk Ω₁ sp) (_hres : ResolvePlace Ω₁ sp h_pl)
      (_hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (_hnotInShr : h_pl.insideLoanShr = false)
      (_hty : placeSymTy? krate sc.ctx.aliasFuel pl = some τ_pl)
      (_hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
      (_hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
      (_hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace)
      (_hread : ∃ v_old, h_pl.read? Ω₁ = some v_old ∧ v_old.hasNoLoansOrBorrows = true)
      (_hwrite : h_pl.write? Ω₁ (.bot τ_pl) = some Ω')
      (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th (.Deinit mmPlace)
        (fun th1 => iprop(⌜th1 = th⌝ ∗ ∃ env₁, Ψ env₁ ∗
          CharonSimInv sc ci TermPost extPin fr Ω' env₁ extPinHook))

/-- Pure-ITree specialization of `StmtStateOps.deinit_place_stmt` (`M59`). -/
theorem StmtStateOps.deinit_loc_stmt
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (ops : StmtStateOps sc ctx ci TermPost extPin extPinHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Reg.Place) (mmPlace : PlaceExpr)
    {sp : SymPlace} {mPlace : PolyPlaceExpr}
    {h_pl : SymHole} {τ_pl : SymTy} {Ω' : SymState}
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω (fun env => pure env))
    (hbnd : PlaceBoundsOk Ω sp) (hres : ResolvePlace Ω sp h_pl)
    (hbox : noAliasedBoxDerefPtr Ω sp = true) (hnotInShr : h_pl.insideLoanShr = false)
    (hty : placeSymTy? krate sc.ctx.aliasFuel pl = some τ_pl)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
    (hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace)
    (hread : ∃ v_old, h_pl.read? Ω = some v_old ∧ v_old.hasNoLoansOrBorrows = true)
    (hwrite : h_pl.write? Ω (.bot τ_pl) = some Ω') :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th (.Deinit mmPlace)
        (fun th1 => iprop(⌜th1 = th⌝ ∗ CharonSimInv sc ci TermPost extPin fr Ω' env_exec extPinHook)) := by
  iintro Hsim
  have hwp : ⊢@{IProp GF} wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure env_exec) (fun env₁ => iprop(⌜env₁ = env_exec⌝)) := by
    rw [wpWith_pure]; imodintro; ipureintro; rfl
  ihave Hwp := hwp
  ihave Hst := ops.deinit_place_stmt fr th hth Ω Ω Ω' env_exec pl mmPlace
    hexpr hbnd hres hbox hnotInShr hty hpl_ast hpl hpi hread hwrite (fun env₁ => iprop(⌜env₁ = env_exec⌝))
    $$ Hsim Hwp
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ [] Hst
  iintro %th1 ⟨%hth1, %env₁, %heq, Hsim'⟩
  subst heq
  isplitr; · ipureintro; exact hth1
  iexact Hsim'

/-- Canonical Phase-2 `StmtSoundDrop` (`M61`) operational interface over `CharonSimInv`,
    synced 1-for-1 with `DropPlaceOpsHyp` (`StmtSoundDrop_p2_stage.lean:223–470`):
    - `[P0-DROP-TYRES]`: `HiTyRel` existence comes from `DropLoweringAlignHyp.nonNoop_noBorrows`,
    - `[P1-XMOD-DROP-1]` & `[P0-DROP-BOXPTR]`: includes polymorphic pure-drop
      `dropPlace_noop_pure_deinit` and `(boxDerefPtrPlacesInVal v).isEmpty = true` on active drop,
    - `[P1-11]`: Löb-guarded `□ ▷ ∀ fnName ... lfn_spec` and `▷ LUpd1 (... ∃ env_exec ...)` on `shallowBoxDrop_exec`. -/
structure DropPlaceOps
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Type 2 where
  evalPlace_mention_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
      EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
      PlaceBoundsOk Ω₁ sp →
      fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace →
      PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace →
      ∀ (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
        (∀ env₁, Ψ env₁ -∗ CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extPinHook -∗ ∀ p_mr ty_mr, Φ p_mr ty_mr) -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask th mmPlace Φ
  dropPlace_conditional_deinit :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (h_pl : SymHole)
      (v : SymVal) (ty : SymTy)
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr)
      (_hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
      (_hbounds : PlaceBoundsOk Ω₁ sp) (_hres : ResolvePlace Ω₁ sp h_pl)
      (_hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (_hnotInShr : h_pl.insideLoanShr = false)
      (_hread : h_pl.read? Ω₁ = some v) (_hnoLB : v.hasNoLoansOrBorrows = true)
      (_hnotBot : v.isBot = false) (_hty : placeSymTy? krate sc.ctx.aliasFuel pl = some ty)
      (_hwrite : h_pl.write? Ω₁ (.bot ty) = some Ω₂)
      (_hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
      (_hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
      (_hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace)
      (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      (∀ env₁, Ψ env₁ -∗ CharonSimInv sc ci TermPost extPin fr Ω₂ env₁ extPinHook -∗ ∀ p_mr ty_mr, Φ p_mr ty_mr) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmPlace Φ
  dropPlace_noop_deinit :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (h_pl : SymHole)
      (v : SymVal) (ty : SymTy)
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr)
      (fnPtr : MiniRust.LLBC.Reg.FnPtr) (callee : PolyCallee) (resolvedCallee : ResolvedCallee)
      (_hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
      (_hbounds : PlaceBoundsOk Ω₁ sp) (_hres : ResolvePlace Ω₁ sp h_pl)
      (_hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (_hnotInShr : h_pl.insideLoanShr = false)
      (_hread : h_pl.read? Ω₁ = some v) (_hnoLB : v.hasNoLoansOrBorrows = true)
      (_hnotBot : v.isBot = false) (_hty : placeSymTy? krate sc.ctx.aliasFuel pl = some ty)
      (_hwrite : h_pl.write? Ω₁ (.bot ty) = some Ω₂)
      (_hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
      (_hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
      (_hfn : FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee)
      (_hresC : resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee)
      (_hnoopC : dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok false)
      (_hpi : PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace mmPlace)
      (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      (∀ env₁, Ψ env₁ -∗ CharonSimInv sc ci TermPost extPin fr Ω₂ env₁ extPinHook -∗ ∀ p_mr ty_mr, Φ p_mr ty_mr) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmPlace Φ
  dropPlace_noop_pure_deinit :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (h_pl : SymHole)
      (v : SymVal) (ty : SymTy)
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr)
      (fnPtr : MiniRust.LLBC.Reg.FnPtr) (callee : PolyCallee) (resolvedCallee : ResolvedCallee)
      (H : HiTyRel T GF Eff pc)
      (_hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
      (_hbounds : PlaceBoundsOk Ω₁ sp) (_hres : ResolvePlace Ω₁ sp h_pl)
      (_hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (_hnotInShr : h_pl.insideLoanShr = false)
      (_hread : h_pl.read? Ω₁ = some v) (_hnoLB : v.hasNoLoansOrBorrows = true)
      (_hnotBot : v.isBot = false) (_hty : placeSymTy? krate sc.ctx.aliasFuel pl = some ty)
      (_hsrNoBot : v.srHasNoBot = true)
      (_hvalMatch : valMatchesErasedTy krate sc.opaqueAdts v ty = true)
      (_hnoBoxPtr : (boxDerefPtrPlacesInVal v).isEmpty = true)
      (_hwrite : h_pl.write? Ω₁ (.bot ty) = some Ω₂)
      (_hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
      (_hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
      (_hfn : FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee)
      (_hresC : resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee)
      (_hnoopC : dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok false)
      (_hpi : PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace mmPlace)
      (hresH : sc.env.resolve? ty = some H)
      (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      (∀ env₁ (a_l1 : sc.ctx.carrier ty) (a_hi : H.HiTy),
        ⌜EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v ty a_l1 ∧
          sc.bridge.rel ty H hresH a_l1 a_hi⌝ -∗
        Ψ env₁ -∗
        CharonSimInv sc ci TermPost extPin fr Ω₂ env₁ extPinHook -∗
        ∀ p_mr ty_mr, Φ p_mr ty_mr) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmPlace Φ
  dropPlace_glue_focus :
    ∀ (fr : StackFrame (BasicMem T)) (th th1 : Thread (BasicMem T))
      (_hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
      (_hext : Thread.ExtendsLocals th th1)
      (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (h_pl : SymHole)
      (v : SymVal) (ty : SymTy) (pt : PolyTyId) (mk : PointerMetaKind)
      (fnPtr : MiniRust.LLBC.Reg.FnPtr) (callee : PolyCallee) (resolvedCallee : ResolvedCallee)
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (mPlace : PolyPlaceExpr) (argPlace : PlaceExpr)
      (H : HiTyRel T GF Eff pc)
      (_hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
      (_hbounds : PlaceBoundsOk Ω₁ sp) (_hres : ResolvePlace Ω₁ sp h_pl)
      (_hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (_hnotInShr : h_pl.insideLoanShr = false)
      (_hread : h_pl.read? Ω₁ = some v) (_hnoLB : v.hasNoLoansOrBorrows = true)
      (_hnotBot : v.isBot = false) (_hty : placeSymTy? krate sc.ctx.aliasFuel pl = some ty)
      (_hsrNoBot : v.srHasNoBot = true)
      (_hvalMatch : valMatchesErasedTy krate sc.opaqueAdts v ty = true)
      (_hnoBoxPtr : (boxDerefPtrPlacesInVal v).isEmpty = true)
      (_hwrite : h_pl.write? Ω₁ (.bot ty) = some Ω₂)
      (_hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
      (_hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
      (_htyLow : TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase pt)
      (_hfn : FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee)
      (_hresC : resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee)
      (_hneedsC : dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok true)
      (_hpi : PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace argPlace)
      (_hmk : resolveMetaKind? T pc.bundle ctx.κ.monoEnv pt = .ok mk)
      (hresH : sc.env.resolve? ty = some H)
      (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      (∀ env₁ p_mr ty_mr,
        Ψ env₁ -∗
        (∃ (a_l1 : sc.ctx.carrier ty) (a_hi : H.HiTy) (v_llbc : LLBCVal),
          ⌜EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v ty a_l1 ∧
            sc.bridge.rel ty H hresH a_l1 a_hi ∧
            PlaceMetaOkFor mk p_mr ∧
            p_mr.aligned = true ∧
            p_mr.ptr.thin_pointer.addr ≠ 0 ∧
            SpecInt.inBounds p_mr.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            validRawPtrMeta pc.env mk p_mr.ptr.metadata⌝ ∗
          H.ownHiPlace ci.γt p_mr a_hi v_llbc ∗
          PlaceInboundsFor H p_mr ∗
          NaPool ci.γt (↑unsyncN) ∗
          (H.deinitPlace p_mr -∗ NaPool ci.γt (↑unsyncN) -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInv sc ci TermPost extPin fr Ω₂ env₁ extPinHook))) -∗
        Φ p_mr ty_mr) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th1 argPlace Φ
  shallowBoxDrop_exec :
    ∀ (callResolvesTo : FnOperand → FnName → Prop)
      (fr : StackFrame (BasicMem T))
      (Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState)
      (tmpPl bPl destPl : MiniRust.LLBC.Reg.Place) (c : MiniRust.LLBC.Reg.Call) (uw : MiniRust.LLBC.Reg.Block)
      (rest : List _root_.MiniRust.LLBC.Statement) (post : LAstPost T GF)
      (st : AstState T ctx ci (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest))
      (sp_b sp_dest : SymPlace) (tmpLoc : LocalId)
      (it_b it_tmp it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (h_b h_tmp h_dest : SymHole) (innerTy : SymTy) (v_tmp_old v_dest_old : SymVal)
      (Φ : SymExecEnv sc.ctx → IProp GF),
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      isShallowBoxDropCall krate c.func = true →
      c.args = [.Move tmpPl] →
      EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω bPl sp_b Ω_b it_b →
      PlaceBoundsOk Ω_b sp_b → ResolvePlace Ω_b sp_b h_b →
      noAliasedBoxDerefPtr Ω_b sp_b = true → h_b.insideLoanShr = false →
      placeSymTy? krate sc.ctx.aliasFuel bPl = some (.box innerTy) →
      h_b.read? Ω_b = some (.box (.bot innerTy)) →
      EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_b tmpPl (.ofLocal tmpLoc) Ω_tmp it_tmp →
      PlaceBoundsOk Ω_tmp (.ofLocal tmpLoc) → ResolvePlace Ω_tmp (.ofLocal tmpLoc) h_tmp →
      noAliasedBoxDerefPtr Ω_tmp (.ofLocal tmpLoc) = true → h_tmp.insideLoanShr = false →
      (∃ ρ, placeSymTy? krate sc.ctx.aliasFuel tmpPl = some (.ref ρ (.box innerTy) .Mut)) →
      h_tmp.read? Ω_tmp = some v_tmp_old → v_tmp_old.hasNoLoansOrBorrows = true →
      h_b.write? Ω_tmp (.bot (.box innerTy)) = some Ω₁ →
      h_tmp.write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) = some Ω₂ →
      EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ destPl sp_dest Ω_destPre it_dest →
      PlaceBoundsOk Ω_destPre sp_dest → ResolvePlace Ω_destPre sp_dest h_dest →
      noAliasedBoxDerefPtr Ω_destPre sp_dest = true → h_dest.insideLoanShr = false →
      placeSymTy? krate sc.ctx.aliasFuel destPl = some .unit →
      h_dest.read? Ω_destPre = some v_dest_old → v_dest_old.hasNoLoansOrBorrows = true →
      h_dest.write? Ω_destPre (.tuple []) = some Ω₃ →
      (□ ▷ ∀ (fnName : FnName) (mfn_sh : Function) (H_box H_in : HiTyRel T GF Eff pc) (p_b : MrPlace),
        ⌜callResolvesTo c.func fnName ∧
          pc.env.prog.functions.get fnName = some mfn_sh ∧
          sc.env.resolve? (.box innerTy) = some H_box ∧
          sc.env.resolve? innerTy = some H_in⌝ -∗
        lfn_spec pc TermPost mfn_sh
          (shallowBoxDropFnSpec pc H_box.semInterp.resolvedTy.pointee
            H_box.semInterp.resolvedTy.ty H_in.semInterp.resolvedTy.ty p_b)) -∗
      ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do let env₁ ← it_b env_exec; let env₂ ← it_tmp env₁; it_dest env₂) Φ ∗
          (∀ env₃ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜Thread.SameRuntime st.th st'.th ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                         state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            Φ env₃ -∗
            CharonSimInv sc ci TermPost extPin fr' Ω₃ env₃ extPinHook -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st'))) -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest) post st

/-- Derive `evalPlace_mention_sound` for `M59`/`M61` directly from `PlaceOpOps.evalPlaceStepWP`
    at `pending = []` (`isAddrOf = false` place instantiation). -/
theorem DropPlaceOps.evalPlace_mention_of_placeOps
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (pops : PlaceOpOps sc ctx ci TermPost extPin extPinHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                  state := .Enabled, unwind_payloads := ci.up })
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
    (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
    (hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace)
    (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      (∀ env₁, Ψ env₁ -∗ CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extPinHook -∗ ∀ p_mr ty_mr, Φ p_mr ty_mr) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmPlace Φ := by
  obtain ⟨s₀, s₁, _, hexpr_r⟩ := hexpr
  iintro Hsim Hwp Hcont
  ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extPinHook).mpr $$ Hsim
  iapply (pops.evalPlaceStepWP [] fr th hth Ω Ω₁ env_exec pl sp it_pl mPlace mmPlace false
    hexpr_r (evalPlaceRangePendingDisj_nil s₀) hbounds hpl_ast hpl hpi Φ Ψ) $$ HsimP Hwp
  iintro %env₁ %p_mr %ty_mr Hψ HsimP₁
  ihave Hsim₁ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω₁ env₁ extPinHook).mp $$ HsimP₁
  iapply Hcont $$ %env₁ Hψ Hsim₁ %p_mr %ty_mr

/-- Bundled per-function `CharonB3aOps` combining all Wave-3B/3C `B3a`-fold operational
    interfaces (`borrows`, `expandRef`, `placeOp`, `stmtState`, `dropPlace`). -/
structure CharonB3aOps
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Type 2 where
  borrows   : BorrowsOps sc
  expandRef : ExpandRefOps sc
  placeOp   : PlaceOpOps sc ctx ci TermPost extPin extPinHook
  stmtState : StmtStateOps sc ctx ci TermPost extPin extPinHook
  dropPlace : DropPlaceOps sc ctx ci TermPost extPin extPinHook

end OperationalAdapters

/-! ## Section 4: Silent Kernel Sanity Canaries (`private example`) -/

section SanityCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (pending : List (PendingEntry T))
    (fr : StackFrame (BasicMem T)) (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    (dest : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
    (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    {s₁ s₂ : SymId} (hs₁ : Ω.freshSym ≤ s₁)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₁ s₂ Ω dest sp Ω₁ it_pl)
    (hdisj : ∀ e ∈ pending, ∀ σ ∈ symsInVal e.1, σ < s₁)
    (hbnd : PlaceBoundsOk Ω₁ sp) (p : MrPlace) (tyd : _root_.MiniRust.Ty) (Φ_pl : SymExecEnv sc.ctx → IProp GF) :
    CharonDestPre sc ci TermPost extPin fr Ω dest p tyd -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Φ_pl -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ env₁, Φ_pl env₁ ∗ CharonSimInvPending sc ci TermPost extPin fr Ω₁ pending env₁)) :=
  CharonDestPre_bind_itree_pending pending fr Ω Ω Ω₁ env_exec dest sp it_pl hs₁ hexpr hdisj hbnd p tyd Φ_pl

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
    {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx) :
    (CharonSimInv sc ci TermPost extPin fr Ω env_exec ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ ∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec) ∧
    (CharonSimInvPending sc ci TermPost extPin fr Ω [] env_exec ⊣⊢@{IProp GF}
      CharonSimInv sc ci TermPost extPin fr Ω env_exec) :=
  ⟨CharonSimInv_stateWF, CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec⟩

end SanityCanaries

end Aeneas.IrisWP
