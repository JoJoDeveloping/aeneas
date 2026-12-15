/-
  LLBC Polymorphic Function Specifications, Calls, & CFG Block/Terminator Rules (`LLBC/CallWP.lean`).

  Wave 3B Part 2:
  - Section 1: `PolyFnSpec`, `PolySpecTable`, `PolyFnSpecSet`, `LAllPolyAndUnsafeSpecs`,
      `LAllPolyFnSpecs`, Mutual Löb Induction, & Safe+Unsafe Linking
  - Section 2: Callee Context Construction (`buildCalleeInstCtx`), Value-Ownership Transport
      (`buildCalleeInstCtx_*_transport`), & `lfn_spec_of_StandardFunInst`
  - Section 3: Polymorphic Direct Calls, Static Trait Dispatch, Unsafe Calls, Noop Destruct,
      & `dyn` By-Value Calls
  - Section 4: Complete `TermInst` & `BlockInst` Polymorphic CFG Rules
-/
import Proofs.LLBC.CallCoreWP
import Proofs.LLBC.ValShare
import Proofs.LLBC.ValShareSteps

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst
open LLBC.IrisExt

/-! ## Section 1: `PolyFnSpec`, `LAllPolyAndUnsafeSpecs`, Mutual Löb, & Safe+Unsafe Linking -/

section PolyFnSpecsAndLinking

/-- Polymorphic LLBC function specification parameterized over an instantiation context `κ`,
    guarded by an instantiation validity predicate `validInst κ`. -/
structure PolyFnSpec (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (sem : SemCtx T GF pc) where
  validInst : InstCtx T GF pc sem → Prop
  spec : (κ : InstCtx T GF pc sem) → validInst κ → LFnSpec GF

/-- Table mapping polymorphic `funId`s to their `PolyFnSpec` (`none` for functions verified
    at the monomorphic `unsafe` boundary). -/
@[reducible] def PolySpecTable (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (sem : SemCtx T GF pc) :=
  Nat → Option (PolyFnSpec T GF pc sem)

/-- Relational specification membership predicate for `(fnName, s)` across both safe polymorphic
    functions (`polySpecs`) and monomorphic `unsafe` functions / intrinsics (`unsafeSpecs`).
    Using a relation rather than a partial map `FnName → Option (LFnSpec GF)` avoids collisions
    when distinct instantiation contexts `κ₁, κ₂` erase to the same `MonoEnv`. -/
def PolyFnSpecSet {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (sem : SemCtx T GF pc) (tbl : MonoTables)
    (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF))
    (fnName : FnName) (s : LFnSpec GF) : Prop :=
  (∃ funId pspec κ hval,
    polySpecs funId = some pspec ∧
    tbl.fnOfKey { funId, env := κ.monoEnv } = some fnName ∧
    s = pspec.spec κ hval) ∨
  unsafeSpecs fnName = some s

section LAllPolyAndUnsafe

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

/-- Program-wide persistent specification assertion for all safe polymorphic functions in
    `polySpecs` (at every valid instantiation `κ`) and all `unsafe` functions in `unsafeSpecs`. -/
noncomputable def LAllPolyAndUnsafeSpecs (pc : ProgCtx T) (sem : SemCtx T GF pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF)) : IProp GF :=
  iprop(□ ∀ (fnName : FnName) (func : Function) (s : LFnSpec GF),
    ⌜pc.env.prog.functions.get fnName = some func ∧
      PolyFnSpecSet pc sem tbl polySpecs unsafeSpecs fnName s⌝ -∗
      lfn_spec pc TermPost func s)

/-- Purely polymorphic specialization of `LAllPolyAndUnsafeSpecs` (with empty `unsafeSpecs`). -/
noncomputable def LAllPolyFnSpecs (pc : ProgCtx T) (sem : SemCtx T GF pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (polySpecs : PolySpecTable T GF pc sem) : IProp GF :=
  LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs (fun _ => none)

instance LAllPolyAndUnsafeSpecs_persistent (pc : ProgCtx T) (sem : SemCtx T GF pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF)) :
    Persistent (PROP := IProp GF)
      (LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs) := by
  unfold LAllPolyAndUnsafeSpecs; infer_instance

instance LAllPolyFnSpecs_persistent (pc : ProgCtx T) (sem : SemCtx T GF pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (polySpecs : PolySpecTable T GF pc sem) :
    Persistent (PROP := IProp GF) (LAllPolyFnSpecs pc sem tbl TermPost polySpecs) := by
  unfold LAllPolyFnSpecs; infer_instance

/-- Mutual Löb induction for verifying mutually recursive polymorphic functions and `unsafe`
    functions together. -/
theorem LAllPolyAndUnsafeSpecs_loeb (pc : ProgCtx T) (sem : SemCtx T GF pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF)) :
    □ (▷ LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs -∗
      ∀ (fnName : FnName) (func : Function) (s : LFnSpec GF),
        ⌜pc.env.prog.functions.get fnName = some func ∧
          PolyFnSpecSet pc sem tbl polySpecs unsafeSpecs fnName s⌝ -∗
        lfn_wp pc TermPost func s) ⊢@{IProp GF}
      LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically
    (P := LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs))
  imodintro
  iintro #Hlater
  unfold LAllPolyAndUnsafeSpecs
  imodintro
  iintro %fnName %func %s %hp
  unfold lfn_spec
  imodintro
  iapply Hbody $$ Hlater %fnName %func %s []
  ipureintro; exact hp

/-- Split mutual Löb induction separating safe polymorphic function verification obligations
    from `unsafe` function verification obligations. -/
theorem LAllPolyAndUnsafeSpecs_loeb_split (pc : ProgCtx T) (sem : SemCtx T GF pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF)) :
    □ (▷ LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs -∗
      (∀ (funId : Nat) (pspec : PolyFnSpec T GF pc sem) (κ : InstCtx T GF pc sem)
        (hval : pspec.validInst κ) (fnName : FnName) (func : Function),
        ⌜polySpecs funId = some pspec ∧
          tbl.fnOfKey { funId, env := κ.monoEnv } = some fnName ∧
          pc.env.prog.functions.get fnName = some func⌝ -∗
        lfn_wp pc TermPost func (pspec.spec κ hval)) ∧
      (∀ (fnName : FnName) (func : Function) (s : LFnSpec GF),
        ⌜pc.env.prog.functions.get fnName = some func ∧
          unsafeSpecs fnName = some s⌝ -∗
        lfn_wp pc TermPost func s)) ⊢@{IProp GF}
      LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs := by
  iintro #Hsplit
  iapply (LAllPolyAndUnsafeSpecs_loeb pc sem tbl TermPost polySpecs unsafeSpecs)
  imodintro
  iintro #Hlater %fnName %func %s ⟨%hfn, %hmem⟩
  ihave Hboth := Hsplit $$ Hlater
  rcases hmem with ⟨funId, pspec, κ, hval, hps, hkey, rfl⟩ | huns
  · ihave Hpoly := BI.and_elim_l $$ Hboth
    iapply Hpoly $$ %funId %pspec %κ %hval %fnName %func []
    ipureintro; exact ⟨hps, hkey, hfn⟩
  · ihave Huns := BI.and_elim_r $$ Hboth
    iapply Huns $$ %fnName %func %s []
    ipureintro; exact ⟨hfn, huns⟩

/-- Purely polymorphic mutual Löb induction for `LAllPolyFnSpecs`. -/
theorem LAllPolyFnSpecs_loeb (pc : ProgCtx T) (sem : SemCtx T GF pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (polySpecs : PolySpecTable T GF pc sem) :
    □ (▷ LAllPolyFnSpecs pc sem tbl TermPost polySpecs -∗
      ∀ (funId : Nat) (pspec : PolyFnSpec T GF pc sem) (κ : InstCtx T GF pc sem)
        (hval : pspec.validInst κ) (fnName : FnName) (func : Function),
        ⌜polySpecs funId = some pspec ∧
          tbl.fnOfKey { funId, env := κ.monoEnv } = some fnName ∧
          pc.env.prog.functions.get fnName = some func⌝ -∗
        lfn_wp pc TermPost func (pspec.spec κ hval)) ⊢@{IProp GF}
      LAllPolyFnSpecs pc sem tbl TermPost polySpecs := by
  iintro #Hbody
  unfold LAllPolyFnSpecs
  iapply (LAllPolyAndUnsafeSpecs_loeb_split pc sem tbl TermPost polySpecs (fun _ => none))
  imodintro
  iintro #Hlater
  isplit
  · iapply Hbody $$ Hlater
  · iintro %fnName %func %s ⟨_, %huns⟩; cases huns

/-- Look up a `lfn_spec` for any `(fnName, s)` in `PolyFnSpecSet`. -/
theorem LAllPolyAndUnsafeSpecs_lookup (pc : ProgCtx T) (sem : SemCtx T GF pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF))
    {fnName : FnName} {func : Function} {s : LFnSpec GF}
    (hfn : pc.env.prog.functions.get fnName = some func)
    (hset : PolyFnSpecSet pc sem tbl polySpecs unsafeSpecs fnName s) :
    LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs ⊢@{IProp GF}
      lfn_spec pc TermPost func s := by
  unfold LAllPolyAndUnsafeSpecs
  iintro #Hall
  iapply Hall $$ %fnName %func %s []
  ipureintro; exact ⟨hfn, hset⟩

/-- Look up a polymorphic function's `lfn_spec` at instantiation `κ` from
    `LAllPolyAndUnsafeSpecs`. -/
theorem LAllPolyAndUnsafeSpecs_lookup_poly (pc : ProgCtx T) (sem : SemCtx T GF pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF))
    {funId : Nat} {pspec : PolyFnSpec T GF pc sem} {κ : InstCtx T GF pc sem}
    (hval : pspec.validInst κ) {fnName : FnName} {func : Function}
    (hpoly : polySpecs funId = some pspec)
    (hkey : tbl.fnOfKey { funId, env := κ.monoEnv } = some fnName)
    (hfn : pc.env.prog.functions.get fnName = some func) :
    LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs ⊢@{IProp GF}
      lfn_spec pc TermPost func (pspec.spec κ hval) :=
  LAllPolyAndUnsafeSpecs_lookup pc sem tbl TermPost polySpecs unsafeSpecs hfn
    (Or.inl ⟨funId, pspec, κ, hval, hpoly, hkey, rfl⟩)

/-- Look up an `unsafe` function's `lfn_spec` from `LAllPolyAndUnsafeSpecs`. -/
theorem LAllPolyAndUnsafeSpecs_lookup_unsafe (pc : ProgCtx T) (sem : SemCtx T GF pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF))
    {fnName : FnName} {func : Function} {s : LFnSpec GF}
    (hfn : pc.env.prog.functions.get fnName = some func)
    (huns : unsafeSpecs fnName = some s) :
    LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs ⊢@{IProp GF}
      lfn_spec pc TermPost func s :=
  LAllPolyAndUnsafeSpecs_lookup pc sem tbl TermPost polySpecs unsafeSpecs hfn (Or.inr huns)

/-- Look up a polymorphic function's `lfn_spec` from `LAllPolyFnSpecs`. -/
theorem LAllPolyFnSpecs_lookup (pc : ProgCtx T) (sem : SemCtx T GF pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (polySpecs : PolySpecTable T GF pc sem)
    {funId : Nat} {pspec : PolyFnSpec T GF pc sem} {κ : InstCtx T GF pc sem}
    (hval : pspec.validInst κ) {fnName : FnName} {func : Function}
    (hpoly : polySpecs funId = some pspec)
    (hkey : tbl.fnOfKey { funId, env := κ.monoEnv } = some fnName)
    (hfn : pc.env.prog.functions.get fnName = some func) :
    LAllPolyFnSpecs pc sem tbl TermPost polySpecs ⊢@{IProp GF}
      lfn_spec pc TermPost func (pspec.spec κ hval) :=
  LAllPolyAndUnsafeSpecs_lookup_poly pc sem tbl TermPost polySpecs (fun _ => none)
    hval hpoly hkey hfn

/-- Extract a monomorphic `LAllFnSpecs` from `LAllPolyAndUnsafeSpecs` for any partial spec map
    `specs` subsumed by `PolyFnSpecSet`. -/
theorem LAllPolyAndUnsafeSpecs_to_LAllFnSpecs (pc : ProgCtx T) (sem : SemCtx T GF pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF))
    (specs : FnName → Option (LFnSpec GF))
    (hsub : ∀ fnName s, specs fnName = some s →
      PolyFnSpecSet pc sem tbl polySpecs unsafeSpecs fnName s) :
    LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs ⊢@{IProp GF}
      LAllFnSpecs pc TermPost specs := by
  unfold LAllPolyAndUnsafeSpecs LAllFnSpecs
  iintro #Hall
  imodintro
  iintro %fnName %func %spec ⟨%hfn, %hsp⟩
  iapply Hall $$ %fnName %func %spec []
  ipureintro; exact ⟨hfn, hsub fnName spec hsp⟩

/-- Specialize `LAllPolyAndUnsafeSpecs` to a singleton `LAllFnSpecs` for `(fnName, s)`,
    bridging directly to `CallCoreWP` rules such as `lcfg_call_uninit_spec` / `lcfg_call_live_spec`. -/
theorem LAllPolyAndUnsafeSpecs_singleton_LAllFnSpecs (pc : ProgCtx T) (sem : SemCtx T GF pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF))
    {fnName : FnName} {s : LFnSpec GF}
    (hset : PolyFnSpecSet pc sem tbl polySpecs unsafeSpecs fnName s) :
    LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs ⊢@{IProp GF}
      LAllFnSpecs pc TermPost (fun n => if n == fnName then some s else none) := by
  refine LAllPolyAndUnsafeSpecs_to_LAllFnSpecs pc sem tbl TermPost polySpecs unsafeSpecs _ ?_
  intro n s' hs'
  by_cases heq : n = fnName
  · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs'; subst hs'; exact hset
  · have hne : (n == fnName) = false := beq_false_of_ne heq
    simp [hne] at hs'

/-- Lift a monomorphic `LAllFnSpecs` into `LAllPolyAndUnsafeSpecs` whenever `specs` covers
    every `(fnName, s)` in `PolyFnSpecSet`. -/
theorem LAllPolyAndUnsafeSpecs_of_LAllFnSpecs (pc : ProgCtx T) (sem : SemCtx T GF pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF))
    (specs : FnName → Option (LFnSpec GF))
    (hcov : ∀ fnName s, PolyFnSpecSet pc sem tbl polySpecs unsafeSpecs fnName s →
      ∃ s', specs fnName = some s' ∧
        (∀ γt args, s.Pre γt args ⊢@{IProp GF} s'.Pre γt args) ∧
        (∀ γt rv, s'.Post γt rv ⊢@{IProp GF} s.Post γt rv)) :
    LAllFnSpecs pc TermPost specs ⊢@{IProp GF}
      LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs := by
  unfold LAllFnSpecs LAllPolyAndUnsafeSpecs
  iintro #Hall
  imodintro
  iintro %fnName %func %s ⟨%hfn, %hmem⟩
  rcases hcov fnName s hmem with ⟨s', hs', hPre, hPost⟩
  iapply (lfn_spec_mono pc TermPost func s' s hPre hPost)
  iapply Hall $$ %fnName %func %s' []
  ipureintro; exact ⟨hfn, hs'⟩

/-- Link separately verified safe polymorphic specifications (`LAllPolyFnSpecs`) with verified
    unsafe specifications (`LAllFnSpecs pc TermPost unsafeSpecs`) into `LAllPolyAndUnsafeSpecs`. -/
theorem LAllPolyAndUnsafeSpecs_link (pc : ProgCtx T) (sem : SemCtx T GF pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF)) :
    LAllPolyFnSpecs pc sem tbl TermPost polySpecs ∗ LAllFnSpecs pc TermPost unsafeSpecs ⊢@{IProp GF}
      LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs := by
  unfold LAllPolyFnSpecs LAllPolyAndUnsafeSpecs LAllFnSpecs
  iintro ⟨#Hpoly, #Huns⟩
  imodintro
  iintro %fnName %func %s ⟨%hfn, %hmem⟩
  rcases hmem with ⟨funId, pspec, κ, hval, hps, hkey, rfl⟩ | huns
  · iapply Hpoly $$ %fnName %func %(pspec.spec κ hval) []
    ipureintro; exact ⟨hfn, Or.inl ⟨funId, pspec, κ, hval, hps, hkey, rfl⟩⟩
  · iapply Huns $$ %fnName %func %s []
    ipureintro; exact ⟨hfn, huns⟩

/-- Monotonicity of `LAllPolyAndUnsafeSpecs` under refinement of `polySpecs` and `unsafeSpecs`. -/
theorem LAllPolyAndUnsafeSpecs_mono (pc : ProgCtx T) (sem : SemCtx T GF pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (poly₁ poly₂ : PolySpecTable T GF pc sem)
    (unsafe₁ unsafe₂ : FnName → Option (LFnSpec GF))
    (hRef : ∀ fnName s₂, PolyFnSpecSet pc sem tbl poly₂ unsafe₂ fnName s₂ →
      ∃ s₁, PolyFnSpecSet pc sem tbl poly₁ unsafe₁ fnName s₁ ∧
        (∀ γt args, s₂.Pre γt args ⊢@{IProp GF} s₁.Pre γt args) ∧
        (∀ γt rv, s₁.Post γt rv ⊢@{IProp GF} s₂.Post γt rv)) :
    LAllPolyAndUnsafeSpecs pc sem tbl TermPost poly₁ unsafe₁ ⊢@{IProp GF}
      LAllPolyAndUnsafeSpecs pc sem tbl TermPost poly₂ unsafe₂ := by
  unfold LAllPolyAndUnsafeSpecs
  iintro #Hall
  imodintro
  iintro %fnName %func %s₂ ⟨%hfn, %hmem⟩
  rcases hRef fnName s₂ hmem with ⟨s₁, hmem₁, hPre, hPost⟩
  iapply (lfn_spec_mono pc TermPost func s₁ s₂ hPre hPost)
  iapply Hall $$ %fnName %func %s₁ []
  ipureintro; exact ⟨hfn, hmem₁⟩

end LAllPolyAndUnsafe

end PolyFnSpecsAndLinking

/-! ## Section 2: Callee Context Construction (`κ_caller → κ_callee`) & Value-Ownership Transport -/

section CalleeInstCtxAndTransport

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

private theorem mapM_resolvePoly_cons_inv (κ : InstCtx T GF pc sem)
    (pty : PolyTyId) (rest : List PolyTyId) (rTys : List ResolvedTy)
    (h : (pty :: rest).mapM (fun p => κ.resolvePoly? p false 64) = .ok rTys) :
    ∃ rty rRest, κ.resolvePoly? pty false 64 = .ok rty ∧
      rest.mapM (fun p => κ.resolvePoly? p false 64) = .ok rRest ∧
      rTys = rty :: rRest := by
  rw [List.mapM_cons] at h
  cases h1 : κ.resolvePoly? pty false 64 with
  | error e => simp [h1, bind, Except.bind] at h
  | ok rty =>
    rw [h1] at h; dsimp only [bind, Except.bind] at h
    cases h2 : rest.mapM (fun p => κ.resolvePoly? p false 64) with
    | error e => simp [h2] at h
    | ok rRest =>
      rw [h2] at h
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
      exact ⟨rty, rRest, rfl, rfl, h.symm⟩

private theorem mapM_resolvePoly_ok_forall (κ : InstCtx T GF pc sem) :
    ∀ (tArgs : List PolyTyId) (rTys : List ResolvedTy),
      tArgs.mapM (fun pty => κ.resolvePoly? pty false 64) = .ok rTys →
      ∀ pty ∈ tArgs, (κ.resolvePoly? pty false 64).isOk = true
  | [], _, _, _, hmem => by cases hmem
  | p :: ps, rTys, h, q, hmem => by
    obtain ⟨rty, rRest, hp, hps, _⟩ := mapM_resolvePoly_cons_inv κ p ps rTys h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp [hp]; rfl
    · exact mapM_resolvePoly_ok_forall κ ps rRest hps q hmem'

private noncomputable def buildCalleeTyArgsAux
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem) :
    (tArgs : List PolyTyId) →
    (∀ pty ∈ tArgs, (κ_caller.resolvePoly? pty false 64).isOk = true) →
    (∀ pty ∈ tArgs, ShareablePoly κ_caller pty) →
    List (SemTyInterp T GF pc)
  | [], _, _ => []
  | pty :: rest, hOk, hSh =>
    match h1 : κ_caller.resolvePoly? pty false 64 with
    | .error _ =>
      False.elim (by
        have h := hOk pty (List.mem_cons_self ..)
        rw [h1] at h; cases h)
    | .ok _ =>
      evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller h1
        (hSh pty (List.mem_cons_self ..)) ::
      buildCalleeTyArgsAux hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller rest
        (fun p hp => hOk p (List.mem_cons_of_mem _ hp))
        (fun p hp => hSh p (List.mem_cons_of_mem _ hp))

private theorem buildCalleeTyArgsAux_length
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem) :
    ∀ (tArgs : List PolyTyId)
      (hOk : ∀ pty ∈ tArgs, (κ_caller.resolvePoly? pty false 64).isOk = true)
      (hSh : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty),
      (buildCalleeTyArgsAux hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs hOk hSh).length =
        tArgs.length
  | [], _, _ => rfl
  | pty :: rest, hOk, hSh => by
    unfold buildCalleeTyArgsAux
    split
    · contradiction
    · simp only [List.length_cons,
        buildCalleeTyArgsAux_length hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller rest]

private theorem buildCalleeTyArgsAux_map_resolvedTy
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem) :
    ∀ (tArgs : List PolyTyId) (rTys : List ResolvedTy),
      tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys →
      ∀ (hOk : ∀ pty ∈ tArgs, (κ_caller.resolvePoly? pty false 64).isOk = true)
        (hSh : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty),
      (buildCalleeTyArgsAux hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs hOk hSh).map
        (·.resolvedTy) = rTys
  | [], rTys, hRes, _, _ => by
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hRes
    subst hRes; rfl
  | pty :: rest, rTys, hRes, _, hSh => by
    obtain ⟨rty, rRest, hp, hrest, hr⟩ := mapM_resolvePoly_cons_inv κ_caller pty rest rTys hRes
    subst hr
    unfold buildCalleeTyArgsAux
    split
    · contradiction
    · rename_i rty' h1
      have hrty : rty' = rty := by rw [hp] at h1; cases h1; rfl
      subst hrty
      simp only [List.map_cons, evalPolyTySem_resolvedTy,
        buildCalleeTyArgsAux_map_resolvedTy hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
          rest rRest hrest]

private theorem buildCalleeTyArgsAux_getElem?_inv
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem) :
    ∀ (tArgs : List PolyTyId)
      (hOk : ∀ pty ∈ tArgs, (κ_caller.resolvePoly? pty false 64).isOk = true)
      (hSh : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
      (i : Nat) (I : SemTyInterp T GF pc),
      (buildCalleeTyArgsAux hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs hOk hSh)[i]? = some I →
      ∃ (pty : PolyTyId) (rty : ResolvedTy) (h1 : κ_caller.resolvePoly? pty false 64 = .ok rty)
        (hsh : ShareablePoly κ_caller pty),
        tArgs[i]? = some pty ∧
        I = evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller h1 hsh
  | [], _, _, i, I, hget => by simp [buildCalleeTyArgsAux] at hget
  | pty :: rest, hOk, hSh, 0, I, hget => by
    unfold buildCalleeTyArgsAux at hget
    split at hget
    · rename_i h1
      have h := hOk pty (List.mem_cons_self ..)
      rw [h1] at h; cases h
    · rename_i rty h1
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact ⟨pty, rty, h1, hSh pty (List.mem_cons_self ..), rfl, rfl⟩
  | pty :: rest, hOk, hSh, i + 1, I, hget => by
    unfold buildCalleeTyArgsAux at hget
    split at hget
    · rename_i h1
      have h := hOk pty (List.mem_cons_self ..)
      rw [h1] at h; cases h
    · simp only [List.getElem?_cons_succ] at hget
      exact buildCalleeTyArgsAux_getElem?_inv hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller rest
        (fun p hp => hOk p (List.mem_cons_of_mem _ hp))
        (fun p hp => hSh p (List.mem_cons_of_mem _ hp)) i I hget

/-- Construct a callee `InstCtx T GF pc sem` from a caller `κ_caller` by lifting every
    polymorphic type argument `pty ∈ tArgs` via `ValShare.evalPolyTySem` (resolved with
    `allowPointeeOnly := false`, so pointee-only type arguments are excluded; gated by
    `ShareablePoly` / `NonPackedTy`). Const arguments `cArgs` and trait clause specs `trSpecs`
    are stored verbatim and checked against `resolveCalleeFull?` at the call site. -/
noncomputable def buildCalleeInstCtx
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int) (trSpecs : List (TraitClauseSpec T GF pc)) :
    InstCtx T GF pc sem where
  tyArgs := buildCalleeTyArgsAux hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs
    (mapM_resolvePoly_ok_forall κ_caller tArgs rTys hResTys) hShareable
  constArgs := cArgs
  traitArgs := trSpecs

/-- The `MonoEnv` erasure of `buildCalleeInstCtx` matches `{ tyArgs := rTys, constArgs := cArgs, traitArgs := trSpecs.map (·.resolvedRef) }`. -/
theorem buildCalleeInstCtx_monoEnv
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int) (trSpecs : List (TraitClauseSpec T GF pc)) :
    (buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      tArgs rTys hResTys hShareable cArgs trSpecs).monoEnv =
      { tyArgs := rTys, constArgs := cArgs, traitArgs := trSpecs.map (·.resolvedRef) } := by
  unfold buildCalleeInstCtx InstCtx.monoEnv
  dsimp only
  rw [buildCalleeTyArgsAux_map_resolvedTy hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys]

/-- Inversion lemma for `(buildCalleeInstCtx ...).tyArgs[i]? = some I`: returns the
    corresponding `pty` from `tArgs[i]?` and witnesses that `I = evalPolyTySem ...`. -/
theorem buildCalleeInstCtx_tyArgs_getElem?
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int) (trSpecs : List (TraitClauseSpec T GF pc))
    (i : Nat) (I : SemTyInterp T GF pc) :
    (buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      tArgs rTys hResTys hShareable cArgs trSpecs).tyArgs[i]? = some I →
    ∃ (pty : PolyTyId) (rty : ResolvedTy) (h1 : κ_caller.resolvePoly? pty false 64 = .ok rty)
      (hsh : ShareablePoly κ_caller pty),
      tArgs[i]? = some pty ∧
      I = evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller h1 hsh :=
  buildCalleeTyArgsAux_getElem?_inv hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
    tArgs (mapM_resolvePoly_ok_forall κ_caller tArgs rTys hResTys) hShareable i I

/-- Length of `(buildCalleeInstCtx ...).tyArgs` matches `(tArgs.map (TyApp.ofPoly κ_caller)).length`. -/
theorem buildCalleeInstCtx_htyLen
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int) (trSpecs : List (TraitClauseSpec T GF pc)) :
    (buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      tArgs rTys hResTys hShareable cArgs trSpecs).tyArgs.length =
      (tArgs.map (TyApp.ofPoly κ_caller)).length := by
  simp only [buildCalleeInstCtx, List.length_map]
  exact buildCalleeTyArgsAux_length hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs _ _

private theorem buildCalleeInstCtx_hty
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int) (trSpecs : List (TraitClauseSpec T GF pc)) :
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      tArgs rTys hResTys hShareable cArgs trSpecs
    let tySub := tArgs.map (TyApp.ofPoly κ_caller)
    ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy := by
  intro κ_callee tySub i I a hI ha allowPo
  obtain ⟨pty, rty, h1, hsh, hti, rfl⟩ := buildCalleeTyArgsAux_getElem?_inv
    hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs _ hShareable i I hI
  simp only [tySub, List.getElem?_map, hti, Option.map_some, Option.some.injEq] at ha
  subst ha
  have hnotPo : rty.isPointeeOnly = false := resolvePoly?_not_pointeeOnly 64 κ_caller.monoEnv pty rty h1
  simp only [evalPolyTySem_resolvedTy, hnotPo, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [TyApp.resolve?_ofPoly pc κ_caller pty allowPo 64]
  cases allowPo
  · rw [h1]; rfl
  · exact congrArg Except.toOption (resolvePoly?_allowPo_mono 64 κ_caller.monoEnv pty false rty h1)

/-- Each semantic type argument in `(buildCalleeInstCtx ...).tyArgs` has `preds` equal to
    `evalTyAppPreds κ_caller a` for the corresponding `a` in `tArgs.map (TyApp.ofPoly κ_caller)`. -/
theorem buildCalleeInstCtx_htyPreds
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int) (trSpecs : List (TraitClauseSpec T GF pc)) :
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      tArgs rTys hResTys hShareable cArgs trSpecs
    let tySub := tArgs.map (TyApp.ofPoly κ_caller)
    ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      I.preds = evalTyAppPreds κ_caller a := by
  intro κ_callee tySub i I a hI ha
  obtain ⟨pty, rty, h1, hsh, hti, rfl⟩ := buildCalleeTyArgsAux_getElem?_inv
    hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs _ hShareable i I hI
  simp only [tySub, List.getElem?_map, hti, Option.map_some, Option.some.injEq] at ha
  subst ha
  exact evalPolyTySem_preds hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller h1 hsh

/-- Re-indexing `TyApp.ofPoly` through `buildCalleeInstCtx` produces `.base`/`clause` pointers
    for `tArgs.length` and `trSpecs.length`. -/
theorem ofPoly_buildCalleeInstCtx
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int) (trSpecs : List (TraitClauseSpec T GF pc))
    (pty : PolyTyId) :
    TyApp.ofPoly (buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      tArgs rTys hResTys hShareable cArgs trSpecs) pty =
      .poly pty ((List.range tArgs.length).map .base) cArgs ((List.range trSpecs.length).map .clause) := by
  unfold TyApp.ofPoly
  have hlen := buildCalleeInstCtx_htyLen hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
    tArgs rTys hResTys hShareable cArgs trSpecs
  simp only [List.length_map] at hlen
  rw [hlen]
  rfl

/-- If `κ_caller.ShareStepsZero` and every associated-type interpretation in `trSpecs` has zero
    share/unshare steps, then `buildCalleeInstCtx ...` also satisfies `InstCtx.ShareStepsZero`. -/
theorem buildCalleeInstCtx_shareStepsZero
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (hz : κ_caller.ShareStepsZero)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int) (trSpecs : List (TraitClauseSpec T GF pc))
    (htr : ∀ (c a : Nat) (I : SemTyInterp T GF pc),
      (trSpecs[c]?.bind (fun s => s.assocSem a)) = some I →
      ∀ v, I.shareSteps v = 0 ∧ I.unshareSteps v = 0) :
    (buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      tArgs rTys hResTys hShareable cArgs trSpecs).ShareStepsZero := by
  refine ⟨fun i I hget v => ?_, htr⟩
  obtain ⟨pty, rty, h1, hsh, _, rfl⟩ := buildCalleeInstCtx_tyArgs_getElem?
    hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs
    i I hget
  exact ⟨evalPolyTySem_shareSteps_eq_zero hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller hz h1 hsh v,
    evalPolyTySem_unshareSteps_eq_zero hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller hz h1 hsh v⟩

private theorem mapM_resolvePoly_allowPo_true (κ : InstCtx T GF pc sem) :
    ∀ (tArgs : List PolyTyId) (rTys : List ResolvedTy),
      tArgs.mapM (fun pty => κ.resolvePoly? pty false 64) = .ok rTys →
      tArgs.mapM (fun pty => MiniRust.Poly.resolvePoly? T pc.bundle κ.monoEnv pty true) = .ok rTys
  | [], rTys, h => by
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h ⊢
    exact h
  | pty :: rest, rTys, h => by
    obtain ⟨rty, rRest, hp, hrest, hr⟩ := mapM_resolvePoly_cons_inv κ pty rest rTys h
    subst hr
    have hp' := resolvePoly?_allowPo_mono 64 κ.monoEnv pty false rty hp
    have hrest' := mapM_resolvePoly_allowPo_true κ rest rRest hrest
    rw [List.mapM_cons, hp', hrest']
    rfl

/-- Bridge from `buildCalleeInstCtx`'s `hResTys` (`allowPo := false`) plus const/trait resolution
    on `fref` to `resolveCalleeFull? ... (.Fun fref) = .ok (.mono { funId := fref.funId, env := κ_callee.monoEnv })`. -/
theorem resolveCalleeFull?_fun_of_buildCalleeInstCtx
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (fref : PolyFunRef) (rTys : List ResolvedTy)
    (hResTys : fref.typeArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ fref.typeArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int) (trSpecs : List (TraitClauseSpec T GF pc))
    (hc : fref.constArgs.mapM (resolveConstInt? T pc.bundle κ_caller.monoEnv) = .ok cArgs)
    (htr : fref.traitRefs.mapM (MiniRust.Poly.resolveTraitRef? T pc.bundle κ_caller.monoEnv) =
      .ok (trSpecs.map (·.resolvedRef))) :
    resolveCalleeFull? T pc.bundle κ_caller.monoEnv (.Fun fref) =
      .ok (.mono
        { funId := fref.funId,
          env := (buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
            fref.typeArgs rTys hResTys hShareable cArgs trSpecs).monoEnv }) := by
  rw [buildCalleeInstCtx_monoEnv]
  unfold resolveCalleeFull?
  dsimp only [bind, Except.bind, Pure.pure, Except.pure]
  rw [mapM_resolvePoly_allowPo_true κ_caller fref.typeArgs rTys hResTys, hc, htr]

local macro "solve_htrAssoc" h:ident tr:ident : tactic =>
  `(tactic| (
    dsimp only [buildCalleeInstCtx] at $h ⊢
    intro c ta aid hc hta
    have h1 := $h c ta aid hc hta
    cases ta with
    | clause _ => exact h1
    | concrete _ a =>
      dsimp only at h1 ⊢
      cases hm : Option.map (fun x => x.snd) (List.find? (fun x => x.fst == aid) a) with
      | some _ => simp only [hm] at h1 ⊢; exact h1
      | none =>
        simp only [hm] at h1 ⊢
        refine ⟨?_, h1.2⟩
        intro rty v mv hrty
        refine Eq.mp ?_ (h1.1 rty v mv hrty)
        congr 2
        cases ($tr[c]?.bind fun x => x.assocSem aid) <;> rfl))

local macro "solve_htrAssocPreds" h:ident tr:ident : tactic =>
  `(tactic| (
    dsimp only [buildCalleeInstCtx] at $h ⊢
    intro c ta aid hc hta
    have h1 := $h c ta aid hc hta
    cases ta with
    | clause _ => exact h1
    | concrete _ a =>
      dsimp only at h1 ⊢
      cases hm : Option.map (fun x => x.snd) (List.find? (fun x => x.fst == aid) a) with
      | some _ => simp only [hm] at h1 ⊢; exact h1
      | none =>
        simp only [hm] at h1 ⊢
        refine ⟨?_, ?_, ?_⟩
        · intro rty γt v hv hrty
          refine Eq.mp ?_ (h1.1 rty γt v hv hrty)
          congr 2
          cases ($tr[c]?.bind fun x => x.assocSem aid) <;> rfl
        · intro rty γt p v hv hrty
          refine Eq.mp ?_ (h1.2.1 rty γt p v hv hrty)
          congr 2
          cases ($tr[c]?.bind fun x => x.assocSem aid) <;> rfl
        · intro rty γt q p v hrty
          refine Eq.mp ?_ (h1.2.2 rty γt q p v hrty)
          congr 2
          cases ($tr[c]?.bind fun x => x.assocSem aid) <;> rfl))

/-- Transport `ownValPlace` from `κ_callee := buildCalleeInstCtx ...` back to `κ_caller`'s
    `evalTyAppPreds` via `ValOwnSubst.ownValPlace_subst_of_aliasDepthLe`.
    Note: `hdepth` (`TyApp.evalAliasDepthLe`) excludes callee signature types containing
    `Box`/`&mut`-recursive generic ADTs without a custom `sem.adtEnv` entry (e.g. `List<T>`). -/
theorem buildCalleeInstCtx_ownValPlace_transport
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int) (trSpecs : List (TraitClauseSpec T GF pc))
    (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (kCallee kArg : Nat)
    (structFuel : Nat := 64)
    (hk : kCallee + kArg ≤ 64)
    (htyDepth : ∀ pty ∈ tArgs,
      TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ_caller pty) kArg
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (htrLen : trSpecs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      trSpecs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < trSpecs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, trSpecs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < trSpecs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, trSpecs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocDepth : ∀ c aid a, c < trSpecs.length →
      assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a kArg
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (htrAssoc :
      let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
        tArgs rTys hResTys hShareable cArgs trSpecs
      ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < trSpecs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds :
      let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
        tArgs rTys hResTys hShareable cArgs trSpecs
      ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < trSpecs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle
      (.poly pty ((List.range tArgs.length).map .base) cArgs ((List.range trSpecs.length).map .clause))
      kCallee (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      tArgs rTys hResTys hShareable cArgs trSpecs
    ownValPlace κ_callee γt p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty (tArgs.map (TyApp.ofPoly κ_caller)) cArgs trSub)).ownPlace γt p v := by
  dsimp only
  refine ownValPlace_subst_of_aliasDepthLe pc κ_caller
    (buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (tArgs.map (TyApp.ofPoly κ_caller)) cArgs trSub assocSub kCallee kArg structFuel hk
    (buildCalleeInstCtx_htyLen hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (buildCalleeInstCtx_hty hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (buildCalleeInstCtx_htyPreds hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    ?_ htrLen htr hassoc hassocPreds hassocDepth ?_ ?_ pty ?_ γt p v
  · intro a ha
    simp only [List.mem_map] at ha
    rcases ha with ⟨pty', hpty', rfl⟩
    exact htyDepth pty' hpty'
  · solve_htrAssoc htrAssoc trSpecs
  · solve_htrAssocPreds htrAssocPreds trSpecs
  · rw [ofPoly_buildCalleeInstCtx]
    exact hdepth

/-- Transport `ownValNoAddr` from `κ_callee := buildCalleeInstCtx ...` back to `κ_caller`'s
    `evalTyAppPreds` via `ValOwnSubst.ownValNoAddr_subst_of_aliasDepthLe`.
    Note: `hdepth` (`TyApp.evalAliasDepthLe`) excludes callee signature types containing
    `Box`/`&mut`-recursive generic ADTs without a custom `sem.adtEnv` entry (e.g. `List<T>`). -/
theorem buildCalleeInstCtx_ownValNoAddr_transport
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int) (trSpecs : List (TraitClauseSpec T GF pc))
    (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (kCallee kArg : Nat)
    (structFuel : Nat := 64)
    (hk : kCallee + kArg ≤ 64)
    (htyDepth : ∀ pty ∈ tArgs,
      TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ_caller pty) kArg
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (htrLen : trSpecs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      trSpecs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < trSpecs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, trSpecs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < trSpecs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, trSpecs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocDepth : ∀ c aid a, c < trSpecs.length →
      assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a kArg
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (htrAssoc :
      let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
        tArgs rTys hResTys hShareable cArgs trSpecs
      ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < trSpecs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds :
      let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
        tArgs rTys hResTys hShareable cArgs trSpecs
      ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < trSpecs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle
      (.poly pty ((List.range tArgs.length).map .base) cArgs ((List.range trSpecs.length).map .clause))
      kCallee (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (γt : LLBCThreadId) (v : LLBCVal) :
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      tArgs rTys hResTys hShareable cArgs trSpecs
    ownValNoAddr κ_callee γt pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty (tArgs.map (TyApp.ofPoly κ_caller)) cArgs trSub)).ownNoAddr γt v := by
  dsimp only
  refine ownValNoAddr_subst_of_aliasDepthLe pc κ_caller
    (buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (tArgs.map (TyApp.ofPoly κ_caller)) cArgs trSub assocSub kCallee kArg structFuel hk
    (buildCalleeInstCtx_htyLen hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (buildCalleeInstCtx_hty hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (buildCalleeInstCtx_htyPreds hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    ?_ htrLen htr hassoc hassocPreds hassocDepth ?_ ?_ pty ?_ γt v
  · intro a ha
    simp only [List.mem_map] at ha
    rcases ha with ⟨pty', hpty', rfl⟩
    exact htyDepth pty' hpty'
  · solve_htrAssoc htrAssoc trSpecs
  · solve_htrAssocPreds htrAssocPreds trSpecs
  · rw [ofPoly_buildCalleeInstCtx]
    exact hdepth

/-- Transport `shrValPlace` from `κ_callee := buildCalleeInstCtx ...` back to `κ_caller`'s
    `evalTyAppPreds` via `ValOwnSubst.shrValPlace_subst_of_aliasDepthLe`.
    Note: `hdepth` (`TyApp.evalAliasDepthLe`) excludes callee signature types containing
    `Box`/`&mut`-recursive generic ADTs without a custom `sem.adtEnv` entry (e.g. `List<T>`). -/
theorem buildCalleeInstCtx_shrValPlace_transport
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int) (trSpecs : List (TraitClauseSpec T GF pc))
    (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (kCallee kArg : Nat)
    (structFuel : Nat := 64)
    (hk : kCallee + kArg ≤ 64)
    (htyDepth : ∀ pty ∈ tArgs,
      TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ_caller pty) kArg
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (htrLen : trSpecs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      trSpecs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < trSpecs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, trSpecs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < trSpecs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, trSpecs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocDepth : ∀ c aid a, c < trSpecs.length →
      assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a kArg
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (htrAssoc :
      let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
        tArgs rTys hResTys hShareable cArgs trSpecs
      ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < trSpecs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds :
      let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
        tArgs rTys hResTys hShareable cArgs trSpecs
      ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < trSpecs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle
      (.poly pty ((List.range tArgs.length).map .base) cArgs ((List.range trSpecs.length).map .clause))
      kCallee (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      tArgs rTys hResTys hShareable cArgs trSpecs
    shrValPlace κ_callee γt q p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty (tArgs.map (TyApp.ofPoly κ_caller)) cArgs trSub)).shrPlace γt q p v := by
  dsimp only
  refine shrValPlace_subst_of_aliasDepthLe pc κ_caller
    (buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (tArgs.map (TyApp.ofPoly κ_caller)) cArgs trSub assocSub kCallee kArg structFuel hk
    (buildCalleeInstCtx_htyLen hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (buildCalleeInstCtx_hty hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (buildCalleeInstCtx_htyPreds hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    ?_ htrLen htr hassoc hassocPreds hassocDepth ?_ ?_ pty ?_ γt q p v
  · intro a ha
    simp only [List.mem_map] at ha
    rcases ha with ⟨pty', hpty', rfl⟩
    exact htyDepth pty' hpty'
  · solve_htrAssoc htrAssoc trSpecs
  · solve_htrAssocPreds htrAssocPreds trSpecs
  · rw [ofPoly_buildCalleeInstCtx]
    exact hdepth

/-- `noAlias` (`kCallee = kArg = 0`) wrapper for `buildCalleeInstCtx_ownValPlace_transport`.
    Excludes `.Pattern`, `.Alias`, `.TraitType`, and non-contractive ADTs in callee signatures
    (use `buildCalleeInstCtx_ownValPlace_transport` with `kCallee ≥ 1`), as well as `Box`/`&mut`-
    recursive generic ADTs (see `TyApp.evalAliasDepthLe`). -/
theorem buildCalleeInstCtx_ownValPlace_transport_of_noAlias
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int) (trSpecs : List (TraitClauseSpec T GF pc))
    (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyNoAlias : ∀ pty ∈ tArgs,
      TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ_caller pty) 0
        (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (htrLen : trSpecs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      trSpecs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < trSpecs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, trSpecs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < trSpecs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, trSpecs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocNoAlias : ∀ c aid a, c < trSpecs.length →
      assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a 0
        (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (htrAssoc :
      let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
        tArgs rTys hResTys hShareable cArgs trSpecs
      ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < trSpecs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds :
      let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
        tArgs rTys hResTys hShareable cArgs trSpecs
      ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < trSpecs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle
      (.poly pty ((List.range tArgs.length).map .base) cArgs ((List.range trSpecs.length).map .clause))
      0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      tArgs rTys hResTys hShareable cArgs trSpecs
    ownValPlace κ_callee γt p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty (tArgs.map (TyApp.ofPoly κ_caller)) cArgs trSub)).ownPlace γt p v := by
  dsimp only
  refine ownValPlace_subst_of_noAlias pc κ_caller
    (buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (tArgs.map (TyApp.ofPoly κ_caller)) cArgs trSub assocSub
    (buildCalleeInstCtx_htyLen hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (buildCalleeInstCtx_hty hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (buildCalleeInstCtx_htyPreds hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    ?_ htrLen htr hassoc hassocPreds hassocNoAlias ?_ ?_ pty ?_ γt p v
  · intro a ha
    simp only [List.mem_map] at ha
    rcases ha with ⟨pty', hpty', rfl⟩
    exact htyNoAlias pty' hpty'
  · solve_htrAssoc htrAssoc trSpecs
  · solve_htrAssocPreds htrAssocPreds trSpecs
  · rw [ofPoly_buildCalleeInstCtx]
    exact hdepth

/-- `noAlias` (`kCallee = kArg = 0`) wrapper for `buildCalleeInstCtx_ownValNoAddr_transport`.
    Excludes `.Pattern`, `.Alias`, `.TraitType`, and non-contractive ADTs in callee signatures
    (use `buildCalleeInstCtx_ownValNoAddr_transport` with `kCallee ≥ 1`), as well as `Box`/`&mut`-
    recursive generic ADTs (see `TyApp.evalAliasDepthLe`). -/
theorem buildCalleeInstCtx_ownValNoAddr_transport_of_noAlias
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int) (trSpecs : List (TraitClauseSpec T GF pc))
    (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyNoAlias : ∀ pty ∈ tArgs,
      TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ_caller pty) 0
        (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (htrLen : trSpecs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      trSpecs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < trSpecs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, trSpecs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < trSpecs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, trSpecs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocNoAlias : ∀ c aid a, c < trSpecs.length →
      assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a 0
        (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (htrAssoc :
      let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
        tArgs rTys hResTys hShareable cArgs trSpecs
      ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < trSpecs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds :
      let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
        tArgs rTys hResTys hShareable cArgs trSpecs
      ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < trSpecs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle
      (.poly pty ((List.range tArgs.length).map .base) cArgs ((List.range trSpecs.length).map .clause))
      0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (γt : LLBCThreadId) (v : LLBCVal) :
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      tArgs rTys hResTys hShareable cArgs trSpecs
    ownValNoAddr κ_callee γt pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty (tArgs.map (TyApp.ofPoly κ_caller)) cArgs trSub)).ownNoAddr γt v := by
  dsimp only
  refine ownValNoAddr_subst_of_noAlias pc κ_caller
    (buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (tArgs.map (TyApp.ofPoly κ_caller)) cArgs trSub assocSub
    (buildCalleeInstCtx_htyLen hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (buildCalleeInstCtx_hty hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (buildCalleeInstCtx_htyPreds hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    ?_ htrLen htr hassoc hassocPreds hassocNoAlias ?_ ?_ pty ?_ γt v
  · intro a ha
    simp only [List.mem_map] at ha
    rcases ha with ⟨pty', hpty', rfl⟩
    exact htyNoAlias pty' hpty'
  · solve_htrAssoc htrAssoc trSpecs
  · solve_htrAssocPreds htrAssocPreds trSpecs
  · rw [ofPoly_buildCalleeInstCtx]
    exact hdepth

/-- `noAlias` (`kCallee = kArg = 0`) wrapper for `buildCalleeInstCtx_shrValPlace_transport`.
    Excludes `.Pattern`, `.Alias`, `.TraitType`, and non-contractive ADTs in callee signatures
    (use `buildCalleeInstCtx_shrValPlace_transport` with `kCallee ≥ 1`), as well as `Box`/`&mut`-
    recursive generic ADTs (see `TyApp.evalAliasDepthLe`). -/
theorem buildCalleeInstCtx_shrValPlace_transport_of_noAlias
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int) (trSpecs : List (TraitClauseSpec T GF pc))
    (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htyNoAlias : ∀ pty ∈ tArgs,
      TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ_caller pty) 0
        (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (htrLen : trSpecs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      trSpecs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < trSpecs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, trSpecs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocPreds : ∀ (c aid : Nat), c < trSpecs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, trSpecs[c]?.bind (·.assocSem aid) = some I ∧
          I.preds = evalTyAppPreds κ_caller a
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocNoAlias : ∀ c aid a, c < trSpecs.length →
      assocSub c aid = some a →
      TyApp.aliasDepthLe pc.bundle a 0
        (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (htrAssoc :
      let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
        tArgs rTys hResTys hShareable cArgs trSpecs
      ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < trSpecs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          trSpecs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match tys[0]?.map (·.nominalKey) with
                  | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (htrAssocPreds :
      let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
        tArgs rTys hResTys hShareable cArgs trSpecs
      ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < trSpecs.length → trSub[c]? = some ta →
      match ta with
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          (∀ (nst : Bool) (γt : LLBCThreadId) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt v af ⊣⊢@{IProp GF}
             evalOwnNoAddr κ_caller (evalTyAppPreds κ_caller) a γt v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalOwnPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt p v af ⊣⊢@{IProp GF}
             evalOwnPlace κ_caller (evalTyAppPreds κ_caller) a γt p v af)) ∧
          (∀ (nst : Bool) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) (af : Nat),
            af ≤ 64 →
            (evalShrPlace κ_caller (evalTyAppPreds κ_caller) (a.withNst nst) γt q p v af ⊣⊢@{IProp GF}
             evalShrPlace κ_caller (evalTyAppPreds κ_caller) a γt q p v af))
        | none =>
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.ownNoAddr γt v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then iprop(∃ mv, concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
            (match v with | .bot | .loanMut _ | .loanShr _ _ => False | _ => True) →
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.ownPlace γt p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match trSpecs[c]?.bind (·.assocSem aid) with
              | some I => I.shrPlace γt q p v
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then
               iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗
                 concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝))))
      | .clause _ => True)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle
      (.poly pty ((List.range tArgs.length).map .base) cArgs ((List.range trSpecs.length).map .clause))
      0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      tArgs rTys hResTys hShareable cArgs trSpecs
    shrValPlace κ_callee γt q p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty (tArgs.map (TyApp.ofPoly κ_caller)) cArgs trSub)).shrPlace γt q p v := by
  dsimp only
  refine shrValPlace_subst_of_noAlias pc κ_caller
    (buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (tArgs.map (TyApp.ofPoly κ_caller)) cArgs trSub assocSub
    (buildCalleeInstCtx_htyLen hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (buildCalleeInstCtx_hty hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    (buildCalleeInstCtx_htyPreds hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs trSpecs)
    ?_ htrLen htr hassoc hassocPreds hassocNoAlias ?_ ?_ pty ?_ γt q p v
  · intro a ha
    simp only [List.mem_map] at ha
    rcases ha with ⟨pty', hpty', rfl⟩
    exact htyNoAlias pty' hpty'
  · solve_htrAssoc htrAssoc trSpecs
  · solve_htrAssocPreds htrAssocPreds trSpecs
  · rw [ofPoly_buildCalleeInstCtx]
    exact hdepth

/-- Zero-trait-clause `noAlias` specialization of `buildCalleeInstCtx_ownValPlace_transport_of_noAlias`
    (same `kCallee = 0` / `evalAliasDepthLe` scope limits apply). -/
theorem buildCalleeInstCtx_ownValPlace_transport_noTraits
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int)
    (htyNoAlias : ∀ pty ∈ tArgs,
      TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ_caller pty) 0
        (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle
      (.poly pty ((List.range tArgs.length).map .base) cArgs [])
      0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      tArgs rTys hResTys hShareable cArgs []
    ownValPlace κ_callee γt p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty (tArgs.map (TyApp.ofPoly κ_caller)) cArgs [])).ownPlace γt p v :=
  buildCalleeInstCtx_ownValPlace_transport_of_noAlias
    hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs [] []
    (fun _ _ => none) htyNoAlias rfl
    (fun c _ _ hc _ => by simp at hc)
    (fun c _ hc => by simp at hc)
    (fun c _ hc => by simp at hc)
    (fun c _ _ hc => by simp at hc)
    (fun c _ _ hc => by simp at hc)
    (fun c _ _ hc => by simp at hc)
    pty (by simpa using hdepth) γt p v

/-- Zero-trait-clause `noAlias` specialization of `buildCalleeInstCtx_ownValNoAddr_transport_of_noAlias`
    (same `kCallee = 0` / `evalAliasDepthLe` scope limits apply). -/
theorem buildCalleeInstCtx_ownValNoAddr_transport_noTraits
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int)
    (htyNoAlias : ∀ pty ∈ tArgs,
      TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ_caller pty) 0
        (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle
      (.poly pty ((List.range tArgs.length).map .base) cArgs [])
      0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (γt : LLBCThreadId) (v : LLBCVal) :
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      tArgs rTys hResTys hShareable cArgs []
    ownValNoAddr κ_callee γt pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty (tArgs.map (TyApp.ofPoly κ_caller)) cArgs [])).ownNoAddr γt v :=
  buildCalleeInstCtx_ownValNoAddr_transport_of_noAlias
    hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs [] []
    (fun _ _ => none) htyNoAlias rfl
    (fun c _ _ hc _ => by simp at hc)
    (fun c _ hc => by simp at hc)
    (fun c _ hc => by simp at hc)
    (fun c _ _ hc => by simp at hc)
    (fun c _ _ hc => by simp at hc)
    (fun c _ _ hc => by simp at hc)
    pty (by simpa using hdepth) γt v

/-- Zero-trait-clause `noAlias` specialization of `buildCalleeInstCtx_shrValPlace_transport_of_noAlias`
    (same `kCallee = 0` / `evalAliasDepthLe` scope limits apply). -/
theorem buildCalleeInstCtx_shrValPlace_transport_noTraits
    (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ_caller : InstCtx T GF pc sem)
    (tArgs : List PolyTyId) (rTys : List ResolvedTy)
    (hResTys : tArgs.mapM (fun pty => κ_caller.resolvePoly? pty false 64) = .ok rTys)
    (hShareable : ∀ pty ∈ tArgs, ShareablePoly κ_caller pty)
    (cArgs : List Int)
    (htyNoAlias : ∀ pty ∈ tArgs,
      TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ_caller pty) 0
        (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (pty : PolyTyId)
    (hdepth : TyApp.evalAliasDepthLe pc.bundle
      (.poly pty ((List.range tArgs.length).map .base) cArgs [])
      0 (fun id => (sem.adtEnv id).map (·.isContractive)) = true)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    let κ_callee := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller
      tArgs rTys hResTys hShareable cArgs []
    shrValPlace κ_callee γt q p pty v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ_caller
        (.poly pty (tArgs.map (TyApp.ofPoly κ_caller)) cArgs [])).shrPlace γt q p v :=
  buildCalleeInstCtx_shrValPlace_transport_of_noAlias
    hFuel hSemPredsWf hSemOwnWf hShareWf κ_caller tArgs rTys hResTys hShareable cArgs [] []
    (fun _ _ => none) htyNoAlias rfl
    (fun c _ _ hc _ => by simp at hc)
    (fun c _ hc => by simp at hc)
    (fun c _ hc => by simp at hc)
    (fun c _ _ hc => by simp at hc)
    (fun c _ _ hc => by simp at hc)
    (fun c _ _ hc => by simp at hc)
    pty (by simpa using hdepth) γt q p v

section StandardFunInstBridge

variable [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]

/-- Contextual version of `lfn_wp_of_StandardFunInst`: verify `lfn_wp pc TermPost fn spec`
    under an arbitrary Iris context `P : IProp GF` for a standard polymorphic function `pf`
    instantiated at `κ` (`StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv fn`),
    exposing all 11 pure conjuncts of `CallCoreWP.lfn_wp_of_LCfgWP_ctx` (including
    `LLBC.IrisExt.specMapSorted callee_fr.locals`). -/
theorem lfn_wp_of_StandardFunInst_ctx (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (tbl : MonoTables)
    (pf : PolyFunction) (fn : Function) (spec : LFnSpec GF) (P : IProp GF)
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv fn)
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset)
      (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
      (caller_fr callee_fr : StackFrame (BasicMem T))
      (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)) (callee_ret_ty : Ty)
      (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      P -∗
      ⌜st = .Enabled ∧
        fn.locals.get ⟨mkName pf.ret⟩ = some callee_ret_ty ∧
        callee_fr.func = fn ∧
        callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        callee_fr.next_block = ⟨mkName pf.start⟩ ∧
        callee_fr.next_stmt = 0 ∧
        callee_fr.extra = () ∧
        List.Perm callee_fr.locals.entries
          ((⟨mkName pf.ret⟩, ret_ptr) :: (pf.args.map (fun id => ⟨mkName id⟩)).zip arg_ptrs) ∧
        pf.args.length = args.length ∧
        arg_ptrs.length = args.length ∧
        LLBC.IrisExt.specMapSorted callee_fr.locals⌝ -∗
      spec.Pre γt args -∗
      live_frame_ret_pts T pc.env callee_fr ret_ptr callee_ret_ty -∗
      live_frame_args_pts T pc.env callee_fr (pf.args.map (fun id => ⟨mkName id⟩)) arg_ptrs args -∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        spec.Post γt ret_val -∗
        NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
        threadWP pc.env TermPost tid caller_th') -∗
      LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up }) :
    P ⊢@{IProp GF} lfn_wp pc TermPost fn spec := by
  refine lfn_wp_of_LCfgWP_ctx κ TermPost fn spec P ?_
  intro γt γf F tid callers caller_fr callee_fr nb ub crp rp ap args crty st up
  iintro HP %hp Hpre Hret Hargs Hdst Hcont
  rcases hp with ⟨hst, hrloc, hfunc, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsort⟩
  rw [hstd.ret_eq] at hrloc hperm
  rw [hstd.start_eq] at hnb
  rw [hstd.args_eq] at hperm hlen1
  simp only [List.length_map] at hlen1
  iapply (hbody γt γf F tid callers caller_fr callee_fr nb ub crp rp ap args crty st up)
    $$ HP [] Hpre Hret [Hargs] Hdst Hcont
  · ipureintro
    exact ⟨hst, hrloc, hfunc, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsort⟩
  · rw [← hstd.args_eq]; iexact Hargs

/-- Verify `lfn_wp pc TermPost fn spec` for a standard polymorphic function `pf` instantiated
    at `κ` (`StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv fn`), connecting `pf.args`,
    `pf.ret`, and `pf.start` directly to `CallCoreWP.lfn_wp_of_LCfgWP_ctx`
    and exposing all 11 pure conjuncts (including `LLBC.IrisExt.specMapSorted callee_fr.locals`). -/
theorem lfn_wp_of_StandardFunInst (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (tbl : MonoTables)
    (pf : PolyFunction) (fn : Function) (spec : LFnSpec GF) (P : IProp GF)
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv fn)
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset)
      (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
      (caller_fr callee_fr : StackFrame (BasicMem T))
      (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)) (callee_ret_ty : Ty)
      (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      ⌜st = .Enabled ∧
        fn.locals.get ⟨mkName pf.ret⟩ = some callee_ret_ty ∧
        callee_fr.func = fn ∧
        callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        callee_fr.next_block = ⟨mkName pf.start⟩ ∧
        callee_fr.next_stmt = 0 ∧
        callee_fr.extra = () ∧
        List.Perm callee_fr.locals.entries
          ((⟨mkName pf.ret⟩, ret_ptr) :: (pf.args.map (fun id => ⟨mkName id⟩)).zip arg_ptrs) ∧
        pf.args.length = args.length ∧
        arg_ptrs.length = args.length ∧
        LLBC.IrisExt.specMapSorted callee_fr.locals⌝ -∗
      P -∗
      spec.Pre γt args -∗
      live_frame_ret_pts T pc.env callee_fr ret_ptr callee_ret_ty -∗
      live_frame_args_pts T pc.env callee_fr (pf.args.map (fun id => ⟨mkName id⟩)) arg_ptrs args -∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        spec.Post γt ret_val -∗
        NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
        threadWP pc.env TermPost tid caller_th') -∗
      LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up }) :
    P ⊢@{IProp GF} lfn_wp pc TermPost fn spec := by
  refine lfn_wp_of_StandardFunInst_ctx κ TermPost tbl pf fn spec P hstd ?_
  intro γt γf F tid callers caller_fr callee_fr nb ub crp rp ap args crty st up
  iintro HP %hp Hpre Hret Hargs Hdst Hcont
  iapply (hbody γt γf F tid callers caller_fr callee_fr nb ub crp rp ap args crty st up)
    $$ [] HP Hpre Hret Hargs Hdst Hcont
  ipureintro; exact hp

/-- Persistent `lfn_spec pc TermPost fn spec` version of `lfn_wp_of_StandardFunInst`. -/
theorem lfn_spec_of_StandardFunInst (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (tbl : MonoTables)
    (pf : PolyFunction) (fn : Function) (spec : LFnSpec GF) (P : IProp GF)
    [Persistent (PROP := IProp GF) P]
    (hstd : StandardFunInst T pc.bundle pc.env.prog tbl pf κ.monoEnv fn)
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset)
      (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
      (caller_fr callee_fr : StackFrame (BasicMem T))
      (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)) (callee_ret_ty : Ty)
      (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      ⌜st = .Enabled ∧
        fn.locals.get ⟨mkName pf.ret⟩ = some callee_ret_ty ∧
        callee_fr.func = fn ∧
        callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        callee_fr.next_block = ⟨mkName pf.start⟩ ∧
        callee_fr.next_stmt = 0 ∧
        callee_fr.extra = () ∧
        List.Perm callee_fr.locals.entries
          ((⟨mkName pf.ret⟩, ret_ptr) :: (pf.args.map (fun id => ⟨mkName id⟩)).zip arg_ptrs) ∧
        pf.args.length = args.length ∧
        arg_ptrs.length = args.length ∧
        LLBC.IrisExt.specMapSorted callee_fr.locals⌝ -∗
      P -∗
      spec.Pre γt args -∗
      live_frame_ret_pts T pc.env callee_fr ret_ptr callee_ret_ty -∗
      live_frame_args_pts T pc.env callee_fr (pf.args.map (fun id => ⟨mkName id⟩)) arg_ptrs args -∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        spec.Post γt ret_val -∗
        NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
        threadWP pc.env TermPost tid caller_th') -∗
      LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up }) :
    P ⊢@{IProp GF} lfn_spec pc TermPost fn spec := by
  iintro #HP
  unfold lfn_spec
  imodintro
  iapply (lfn_wp_of_StandardFunInst κ TermPost tbl pf fn spec P hstd hbody)
  iexact HP

end StandardFunInstBridge

end CalleeInstCtxAndTransport

/-! ## Section 3: Polymorphic Direct Calls, Static Trait Dispatch, Unsafe Calls, Noop Destruct, & `dyn` By-Value Calls -/

section PolyCallRules

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Function-pointer table membership and injectivity at `fnPtr` for `fnName`
    (discharging `fnFromPtr_of_fn_ptrs_dom_basicMem` and `lval_const_fnPointer`). -/
def FnPtrDomValid (env : GlobalEnv (BasicMem T)) (fnName : FnName) (fnPtr : MrThinPtr) : Prop :=
  env.fn_ptrs.get fnName = some fnPtr ∧
  (∀ name ptr', (name, ptr') ∈ env.fn_ptrs.entries → ptr' = fnPtr → name = fnName)

/-- Any non-noop `CalleeInst ... (some fnName)` provides `prog.functions.get fnName = some fn`. -/
theorem calleeInst_some_fn {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {env : MonoEnv} {callee : PolyCallee} {fnName : FnName}
    (hci : CalleeInst T bundle prog tbl env callee (some fnName)) :
    ∃ fn, prog.functions.get fnName = some fn := by
  cases hci with
  | mono => rename_i hfn; exact ⟨_, hfn⟩
  | dynDispatch => rename_i hfn; exact ⟨_, hfn⟩
  | builtinCopyClone => rename_i hfn; exact ⟨_, hfn⟩
  | staticGlobalGetter => rename_i hfn; exact ⟨_, hfn⟩
  | staticInitAddr => rename_i hfn; exact ⟨_, hfn⟩

private theorem except_bind_eq_ok {α β : Type} {x : Except String α} {f : α → Except String β}
    {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

local macro "dyn_tramp_tail_rawRecv" : tactic => `(tactic| (
  intro h
  split at h <;> try (cases h; done)
  try dsimp only at h
  try simp (config := { zeta := false }) only [bind, Except.bind, Pure.pure, Except.pure, throw,
    MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
  have h2 := except_bind_eq_ok h; clear h; obtain ⟨argTys, _, h⟩ := h2
  have h3 := except_bind_eq_ok h; clear h; obtain ⟨retTy, _, h⟩ := h3
  split at h <;> try (cases h; done)
  revert h
  repeat' (
    split <;> (
      try dsimp only
      try simp (config := { zeta := false }) only [bind, Except.bind, Pure.pure, Except.pure,
        throw, MonadExcept.throw, throwThe, MonadExceptOf.throw]
      try (intro h; cases h; done)
      try (intro h; simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h; exact ⟨_, h.2.1.symm⟩)))))

/-- Whenever `buildDynTrampolineSpec?` succeeds with `some rawRecvTy`, `rawRecvTy` is
    necessarily `.Raw (.VTablePointer tn)` for some trait name `tn`. -/
theorem buildDynTrampolineSpec?_some_rawRecvTy (bundle : PolyBundle)
    (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int) (methodId : Nat)
    (mCallTys : List ResolvedTy) (mCallConsts : List Int)
    (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option NominalTyKey))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
    (dynSuperPath : List Nat)
    (dynAssocTraitArgs : List (Option DynTraitArgKey))
    (dynNonSelfArgKey? : Option DynTraitArgKey)
    (cacheKey : DynTrampKey) (rawRecvTy : PtrType) (fn : Function)
    (h : buildDynTrampolineSpec? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocTraitArgs dynNonSelfArgKey? = .ok (cacheKey, some rawRecvTy, fn)) :
    ∃ tn, rawRecvTy = .Raw (.VTablePointer tn) := by
  unfold buildDynTrampolineSpec? at h
  have h1 := except_bind_eq_ok h; clear h; obtain ⟨td, _, h⟩ := h1
  dsimp (config := { zeta := false }) only at h
  extract_lets _ _ _ _ _ jp at h
  have hjp : ∀ (x : Nat × Nat × List (Nat × Nat) × List Nat),
      jp x = .ok (cacheKey, some rawRecvTy, fn) → ∃ tn, rawRecvTy = .Raw (.VTablePointer tn) := by
    intro x hx
    dsimp only [jp] at hx
    revert hx; dyn_tramp_tail_rawRecv
  simp (config := { zeta := false }) only [bind, Except.bind, Pure.pure,
    throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h0 : dynTys[0]? with
    | none => simp (config := { zeta := false }) only [h0] at h; cases h
    | some dyn0 =>
      simp (config := { zeta := false }) only [h0] at h
      cases h1 : dyn0.pointee.layout <;>
        simp (config := { zeta := false }) only [h1] at h <;> try (cases h; done)
      rename_i tn
      cases h2 : bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn) with
      | none => simp (config := { zeta := false }) only [h2] at h; cases h
      | some vtd =>
        simp (config := { zeta := false }) only [h2] at h
        cases h3 : vtd.dropSlot? with
        | none => simp (config := { zeta := false }) only [h3] at h; cases h
        | some dSlot =>
          simp (config := { zeta := false }) only [h3] at h
          cases h4 : vtd.vtableMethodSlots with
          | some slots =>
            simp (config := { zeta := false }) only [h4] at h
            by_cases h5 : (!slots.contains dSlot) = true
            · simp (config := { zeta := false }) only [h5, ↓reduceIte] at h; cases h
            · simp (config := { zeta := false }) only [h5, Bool.false_eq_true, ↓reduceIte] at h
              exact hjp _ h
          | none =>
            simp (config := { zeta := false }) only [h4] at h
            by_cases h5 : (!(List.range vtd.methods.length).contains dSlot) = true
            · simp (config := { zeta := false }) only [h5, ↓reduceIte] at h; cases h
            · simp (config := { zeta := false }) only [h5, Bool.false_eq_true, ↓reduceIte] at h
              exact hjp _ h
  · cases h0 : td.vtableMethodMap.find? (fun p => p.1 == methodId) with
    | none => simp (config := { zeta := false }) only [h0] at h; cases h
    | some p =>
      simp (config := { zeta := false }) only [h0] at h
      cases h1 : dynTys[0]? with
      | none =>
        simp (config := { zeta := false }) only [h1] at h
        exact hjp _ h
      | some dyn0 =>
        simp (config := { zeta := false }) only [h1] at h
        cases h2 : dyn0.pointee.layout <;>
          simp (config := { zeta := false }) only [h2] at h <;>
          try exact hjp _ h
        rename_i tn
        by_cases h3 : (tn == ({ raw := mkName tid } : TraitName) && dynSuperPath.isEmpty) = true
        · simp (config := { zeta := false }) only [h3, ↓reduceIte] at h
          exact hjp _ h
        · simp (config := { zeta := false }) only [h3, Bool.false_eq_true, ↓reduceIte] at h
          cases h4 : bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn) with
          | none => simp (config := { zeta := false }) only [h4] at h; cases h
          | some vtd =>
            simp (config := { zeta := false }) only [h4] at h
            cases h5 : (if (!dynSuperPath.isEmpty) = true then
                (resolveSuperTraitSlotPathByCids? bundle vtd.id dynSuperPath tid).map (·, dynSuperPath)
              else
                findSuperTraitPaths? bundle vtd.id tid) with
            | none => simp (config := { zeta := false }) only [h5] at h; cases h
            | some spath =>
              simp (config := { zeta := false }) only [h5] at h
              dsimp only at h
              simp only [Except.pure] at h
              exact hjp _ h

abbrev internDynDispatchTrampoline?_some_rawRecvTy := @buildDynTrampolineSpec?_some_rawRecvTy

/-- Shared core rule for calling a known `fnName` (at `fnPtr`) with uninitialized destination
    in `LCfgWP`, given `lfn_spec pc TermPost callee_fn spec` in the step premise. -/
theorem lcfg_call_fnName_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (fnName : FnName) (fnPtrTy : Ty) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (callee_fn : Function) (spec : LFnSpec GF) (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments ret_expr (some nb) ub)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(lfn_spec pc TermPost callee_fn spec ∗
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
              (fun evalArgs => iprop(∃ callee_ret_ty,
                ⌜Function.Wf T callee_fn pc.env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T pc.env.prog)⌝ ∗
                listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                spec.Pre γt evalArgs ∗
                (∀ ret_val caller_th',
                  ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                  spec.Post γt ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  LCfgWP κ γt γf TermPost tid F exits caller_th'))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
  have hfrom := fnFromPtr_of_fn_ptrs_dom_basicMem pc.env fnName callee_fn fnPtr hfn_prog hfn_ptr.1 hfn_ptr.2
  refine lcfg_call_uninit hwide κ γt γf TermPost tid exits callers caller_fr up
    blk (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments ret_expr nb ub callee_fn spec P
    hbb hlen_stmts hterm ?_
  iintro HP
  icases hstep $$ HP with ⟨#Hspec, Hpl⟩
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %ret_ty ⟨%halm, Hun, Hargs⟩
  isplitr; · ipureintro; exact halm
  isplitl [Hun]; · iexact Hun
  ihave Hfn := (lval_const_fnPointer κ γt γf (threadWP pc.env TermPost) NoErrPost tid self
    fnName fnPtrTy fnPtr hfn_ptr.1) $$ []
  · itrivial
  ihave Hfn' := LValWP_frame_r κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    (E := ⊤) (F₁ := F) (F₂ := F) $$ [Hfn Hargs]
  · isplitl [Hfn]; · iexact Hfn
    iexact Hargs
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hfn'
  iintro %callee_val %_ ⟨%⟨hval, _⟩, Hargs'⟩
  subst hval
  isplitr; · ipureintro; exact hfrom
  iapply (LArgListWP_wand κ γt γf (threadWP pc.env TermPost) tid) $$ [] Hargs'
  iintro %evalArgs ⟨%crty, %hpure, Hvals, Hpre, Hret⟩
  iexists crty
  isplitr; · ipureintro; exact hpure
  isplitl [Hvals]; · iexact Hvals
  isplitr [Hpre Hret]; · iexact Hspec
  isplitl [Hpre]; · iexact Hpre
  iexact Hret

/-- Shared core rule for calling a known `fnName` (at `fnPtr`) with initialized destination
    (deinitialized before call) in `LCfgWP`, given `lfn_spec pc TermPost callee_fn spec`. -/
theorem lcfg_call_fnName_live (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (fnName : FnName) (fnPtrTy : Ty) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (callee_fn : Function) (spec : LFnSpec GF) (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments ret_expr (some nb) ub)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(lfn_spec pc TermPost callee_fn spec ∗
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
            LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
              (fun evalArgs => iprop(∃ callee_ret_ty,
                ⌜Function.Wf T callee_fn pc.env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T pc.env.prog)⌝ ∗
                listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                spec.Pre γt evalArgs ∗
                (∀ ret_val caller_th',
                  ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                  spec.Post γt ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  LCfgWP κ γt γf TermPost tid F exits caller_th'))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
  have hfrom := fnFromPtr_of_fn_ptrs_dom_basicMem pc.env fnName callee_fn fnPtr hfn_prog hfn_ptr.1 hfn_ptr.2
  refine lcfg_call_live hwide κ γt γf TermPost tid exits callers caller_fr up
    blk (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments ret_expr nb ub callee_fn spec P
    hbb hlen_stmts hterm ?_
  iintro HP
  icases hstep $$ HP with ⟨#Hspec, Hpl⟩
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %ret_ty ⟨%v_old, %halm, Hlive, Hargs⟩
  iexists v_old
  isplitr; · ipureintro; exact halm
  isplitl [Hlive]; · iexact Hlive
  ihave Hfn := (lval_const_fnPointer κ γt γf (threadWP pc.env TermPost) NoErrPost tid self
    fnName fnPtrTy fnPtr hfn_ptr.1) $$ []
  · itrivial
  ihave Hfn' := LValWP_frame_r κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    (E := ⊤) (F₁ := F) (F₂ := F) $$ [Hfn Hargs]
  · isplitl [Hfn]; · iexact Hfn
    iexact Hargs
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hfn'
  iintro %callee_val %_ ⟨%⟨hval, _⟩, Hargs'⟩
  subst hval
  isplitr; · ipureintro; exact hfrom
  iapply (LArgListWP_wand κ γt γf (threadWP pc.env TermPost) tid) $$ [] Hargs'
  iintro %evalArgs ⟨%crty, %hpure, Hvals, Hpre, Hret⟩
  iexists crty
  isplitr; · ipureintro; exact hpure
  isplitl [Hvals]; · iexact Hvals
  isplitr [Hpre Hret]; · iexact Hspec
  isplitl [Hpre]; · iexact Hpre
  iexact Hret

/-- Polymorphic call rule for any `CalleeInst.mono` callee resolving to `{ funId, env := κ_callee.monoEnv }`
    with uninitialized destination, looking up `pspec` from `polySpecs` inside `LAllPolyAndUnsafeSpecs`. -/
theorem lcfg_call_poly_mono_uninit (hwide : Target.WidePtrWf T)
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF))
    (callee : PolyCallee) (funId : Nat) (fnName : FnName) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (pspec : PolyFnSpec T GF pc sem) (hval : pspec.validInst κ_callee)
    (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) caller_conv arguments ret_expr (some nb) ub)
    (hci : CalleeInst T pc.bundle pc.env.prog tbl κ_caller.monoEnv callee (some fnName))
    (hres : resolveCalleeFull? T pc.bundle κ_caller.monoEnv callee =
      .ok (.mono { funId, env := κ_callee.monoEnv }))
    (hpoly : polySpecs funId = some pspec)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs ∗
        LPlaceWP κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LArgListWP κ_caller γt γf (threadWP pc.env TermPost) tid F F self arguments
              (fun evalArgs => iprop(∃ callee_fn callee_ret_ty,
                ⌜pc.env.prog.functions.get fnName = some callee_fn ∧
                  Function.Wf T callee_fn pc.env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T pc.env.prog)⌝ ∗
                listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                (pspec.spec κ_callee hval).Pre γt evalArgs ∗
                (∀ ret_val caller_th',
                  ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                  (pspec.spec κ_callee hval).Post γt ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  LCfgWP κ_caller γt γf TermPost tid F exits caller_th'))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ_caller γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  cases hci with
  | mono key _ callee_fn hres' hkey hfn_prog =>
    rw [hres] at hres'; cases hres'
    refine lcfg_call_fnName_uninit hwide κ_caller γt γf TermPost tid exits callers caller_fr up
      blk fnName (.Ptr .FnPtr) caller_conv arguments ret_expr nb ub
      callee_fn (pspec.spec κ_callee hval) fnPtr P hbb hlen_stmts hterm hfn_prog hfn_ptr ?_
    iintro HP
    icases hstep $$ HP with ⟨#Hall, Hpl⟩
    isplitr
    · iapply (LAllPolyAndUnsafeSpecs_lookup_poly pc sem tbl TermPost polySpecs unsafeSpecs
        hval hpoly hkey hfn_prog)
      iexact Hall
    · iapply (LPlaceWP_wand κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
      iintro %ret_place %ret_ty ⟨%halm, Hun, Hargs⟩
      isplitr; · ipureintro; exact halm
      isplitl [Hun]; · iexact Hun
      iapply (LArgListWP_wand κ_caller γt γf (threadWP pc.env TermPost) tid) $$ [] Hargs
      iintro %evalArgs ⟨%cfn, %crty, %⟨hfn', hpure⟩, Hvals, Hpre, Hret⟩
      rw [hfn_prog] at hfn'; cases hfn'
      iexists crty
      isplitr; · ipureintro; exact hpure
      isplitl [Hvals]; · iexact Hvals
      isplitl [Hpre]; · iexact Hpre
      iexact Hret
  | dynDispatch => rename_i hres' _ _ _; rw [hres] at hres'; cases hres'
  | builtinCopyClone => rename_i hres' _ _ _; rw [hres] at hres'; cases hres'
  | staticGlobalGetter => rename_i hres' _ _ _ _; rw [hres] at hres'; cases hres'
  | staticInitAddr => rename_i hres' _ _ _; rw [hres] at hres'; cases hres'

/-- Polymorphic call rule for any `CalleeInst.mono` callee resolving to `{ funId, env := κ_callee.monoEnv }`
    with live destination (deinitialized before call). -/
theorem lcfg_call_poly_mono_live (hwide : Target.WidePtrWf T)
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF))
    (callee : PolyCallee) (funId : Nat) (fnName : FnName) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (pspec : PolyFnSpec T GF pc sem) (hval : pspec.validInst κ_callee)
    (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) caller_conv arguments ret_expr (some nb) ub)
    (hci : CalleeInst T pc.bundle pc.env.prog tbl κ_caller.monoEnv callee (some fnName))
    (hres : resolveCalleeFull? T pc.bundle κ_caller.monoEnv callee =
      .ok (.mono { funId, env := κ_callee.monoEnv }))
    (hpoly : polySpecs funId = some pspec)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs ∗
        LPlaceWP κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
            LArgListWP κ_caller γt γf (threadWP pc.env TermPost) tid F F self arguments
              (fun evalArgs => iprop(∃ callee_fn callee_ret_ty,
                ⌜pc.env.prog.functions.get fnName = some callee_fn ∧
                  Function.Wf T callee_fn pc.env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T pc.env.prog)⌝ ∗
                listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                (pspec.spec κ_callee hval).Pre γt evalArgs ∗
                (∀ ret_val caller_th',
                  ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                  (pspec.spec κ_callee hval).Post γt ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  LCfgWP κ_caller γt γf TermPost tid F exits caller_th'))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ_caller γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  cases hci with
  | mono key _ callee_fn hres' hkey hfn_prog =>
    rw [hres] at hres'; cases hres'
    refine lcfg_call_fnName_live hwide κ_caller γt γf TermPost tid exits callers caller_fr up
      blk fnName (.Ptr .FnPtr) caller_conv arguments ret_expr nb ub
      callee_fn (pspec.spec κ_callee hval) fnPtr P hbb hlen_stmts hterm hfn_prog hfn_ptr ?_
    iintro HP
    icases hstep $$ HP with ⟨#Hall, Hpl⟩
    isplitr
    · iapply (LAllPolyAndUnsafeSpecs_lookup_poly pc sem tbl TermPost polySpecs unsafeSpecs
        hval hpoly hkey hfn_prog)
      iexact Hall
    · iapply (LPlaceWP_wand κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
      iintro %ret_place %ret_ty ⟨%v_old, %halm, Hlive, Hargs⟩
      iexists v_old
      isplitr; · ipureintro; exact halm
      isplitl [Hlive]; · iexact Hlive
      iapply (LArgListWP_wand κ_caller γt γf (threadWP pc.env TermPost) tid) $$ [] Hargs
      iintro %evalArgs ⟨%cfn, %crty, %⟨hfn', hpure⟩, Hvals, Hpre, Hret⟩
      rw [hfn_prog] at hfn'; cases hfn'
      iexists crty
      isplitr; · ipureintro; exact hpure
      isplitl [Hvals]; · iexact Hvals
      isplitl [Hpre]; · iexact Hpre
      iexact Hret
  | dynDispatch => rename_i hres' _ _ _; rw [hres] at hres'; cases hres'
  | builtinCopyClone => rename_i hres' _ _ _; rw [hres] at hres'; cases hres'
  | staticGlobalGetter => rename_i hres' _ _ _ _; rw [hres] at hres'; cases hres'
  | staticInitAddr => rename_i hres' _ _ _; rw [hres] at hres'; cases hres'

/-- Polymorphic direct function call rule (uninitialized destination) for
    `PolyCallee.Fun { funId, typeArgs, constArgs, traitRefs }`. -/
theorem lcfg_call_poly_direct_uninit (hwide : Target.WidePtrWf T)
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF))
    (funId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId)
    (fnName : FnName) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (pspec : PolyFnSpec T GF pc sem) (hval : pspec.validInst κ_callee)
    (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) caller_conv arguments ret_expr (some nb) ub)
    (hci : CalleeInst T pc.bundle pc.env.prog tbl κ_caller.monoEnv
      (.Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs }) (some fnName))
    (hres : resolveCalleeFull? T pc.bundle κ_caller.monoEnv
      (.Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs }) =
      .ok (.mono { funId, env := κ_callee.monoEnv }))
    (hpoly : polySpecs funId = some pspec)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs ∗
        LPlaceWP κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LArgListWP κ_caller γt γf (threadWP pc.env TermPost) tid F F self arguments
              (fun evalArgs => iprop(∃ callee_fn callee_ret_ty,
                ⌜pc.env.prog.functions.get fnName = some callee_fn ∧
                  Function.Wf T callee_fn pc.env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T pc.env.prog)⌝ ∗
                listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                (pspec.spec κ_callee hval).Pre γt evalArgs ∗
                (∀ ret_val caller_th',
                  ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                  (pspec.spec κ_callee hval).Post γt ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  LCfgWP κ_caller γt γf TermPost tid F exits caller_th'))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ_caller γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :=
  lcfg_call_poly_mono_uninit hwide κ_caller κ_callee γt γf TermPost tid exits callers caller_fr up
    blk tbl polySpecs unsafeSpecs
    (.Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs })
    funId fnName caller_conv arguments ret_expr nb ub pspec hval fnPtr P
    hbb hlen_stmts hterm hci hres hpoly hfn_ptr hstep

/-- Polymorphic direct function call rule (live destination) for
    `PolyCallee.Fun { funId, typeArgs, constArgs, traitRefs }`. -/
theorem lcfg_call_poly_direct_live (hwide : Target.WidePtrWf T)
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF))
    (funId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId)
    (fnName : FnName) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (pspec : PolyFnSpec T GF pc sem) (hval : pspec.validInst κ_callee)
    (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) caller_conv arguments ret_expr (some nb) ub)
    (hci : CalleeInst T pc.bundle pc.env.prog tbl κ_caller.monoEnv
      (.Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs }) (some fnName))
    (hres : resolveCalleeFull? T pc.bundle κ_caller.monoEnv
      (.Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs }) =
      .ok (.mono { funId, env := κ_callee.monoEnv }))
    (hpoly : polySpecs funId = some pspec)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs ∗
        LPlaceWP κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
            LArgListWP κ_caller γt γf (threadWP pc.env TermPost) tid F F self arguments
              (fun evalArgs => iprop(∃ callee_fn callee_ret_ty,
                ⌜pc.env.prog.functions.get fnName = some callee_fn ∧
                  Function.Wf T callee_fn pc.env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T pc.env.prog)⌝ ∗
                listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                (pspec.spec κ_callee hval).Pre γt evalArgs ∗
                (∀ ret_val caller_th',
                  ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                  (pspec.spec κ_callee hval).Post γt ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  LCfgWP κ_caller γt γf TermPost tid F exits caller_th'))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ_caller γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :=
  lcfg_call_poly_mono_live hwide κ_caller κ_callee γt γf TermPost tid exits callers caller_fr up
    blk tbl polySpecs unsafeSpecs
    (.Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs })
    funId fnName caller_conv arguments ret_expr nb ub pspec hval fnPtr P
    hbb hlen_stmts hterm hci hres hpoly hfn_ptr hstep

/-- Static trait dispatch call rule (uninitialized destination) for
    `PolyCallee.Trait trId methodId tArgs cArgs trArgs` resolving statically to `.mono`
    (covering both concrete trait impls and bounded generic trait clauses). -/
theorem lcfg_call_poly_trait_static_uninit (hwide : Target.WidePtrWf T)
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF))
    (trId methodId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId)
    (implFunId : Nat) (fnName : FnName) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (pspec : PolyFnSpec T GF pc sem) (hval : pspec.validInst κ_callee)
    (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) caller_conv arguments ret_expr (some nb) ub)
    (hci : CalleeInst T pc.bundle pc.env.prog tbl κ_caller.monoEnv
      (.Trait trId methodId tArgs cArgs trArgs) (some fnName))
    (hres : resolveCalleeFull? T pc.bundle κ_caller.monoEnv
      (.Trait trId methodId tArgs cArgs trArgs) =
      .ok (.mono { funId := implFunId, env := κ_callee.monoEnv }))
    (hpoly : polySpecs implFunId = some pspec)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs ∗
        LPlaceWP κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LArgListWP κ_caller γt γf (threadWP pc.env TermPost) tid F F self arguments
              (fun evalArgs => iprop(∃ callee_fn callee_ret_ty,
                ⌜pc.env.prog.functions.get fnName = some callee_fn ∧
                  Function.Wf T callee_fn pc.env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T pc.env.prog)⌝ ∗
                listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                (pspec.spec κ_callee hval).Pre γt evalArgs ∗
                (∀ ret_val caller_th',
                  ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                  (pspec.spec κ_callee hval).Post γt ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  LCfgWP κ_caller γt γf TermPost tid F exits caller_th'))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ_caller γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :=
  lcfg_call_poly_mono_uninit hwide κ_caller κ_callee γt γf TermPost tid exits callers caller_fr up
    blk tbl polySpecs unsafeSpecs (.Trait trId methodId tArgs cArgs trArgs)
    implFunId fnName caller_conv arguments ret_expr nb ub pspec hval fnPtr P
    hbb hlen_stmts hterm hci hres hpoly hfn_ptr hstep

/-- Static trait dispatch call rule (live destination) for
    `PolyCallee.Trait trId methodId tArgs cArgs trArgs` resolving statically to `.mono`. -/
theorem lcfg_call_poly_trait_static_live (hwide : Target.WidePtrWf T)
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF))
    (trId methodId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId)
    (implFunId : Nat) (fnName : FnName) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (pspec : PolyFnSpec T GF pc sem) (hval : pspec.validInst κ_callee)
    (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) caller_conv arguments ret_expr (some nb) ub)
    (hci : CalleeInst T pc.bundle pc.env.prog tbl κ_caller.monoEnv
      (.Trait trId methodId tArgs cArgs trArgs) (some fnName))
    (hres : resolveCalleeFull? T pc.bundle κ_caller.monoEnv
      (.Trait trId methodId tArgs cArgs trArgs) =
      .ok (.mono { funId := implFunId, env := κ_callee.monoEnv }))
    (hpoly : polySpecs implFunId = some pspec)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs ∗
        LPlaceWP κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
            LArgListWP κ_caller γt γf (threadWP pc.env TermPost) tid F F self arguments
              (fun evalArgs => iprop(∃ callee_fn callee_ret_ty,
                ⌜pc.env.prog.functions.get fnName = some callee_fn ∧
                  Function.Wf T callee_fn pc.env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T pc.env.prog)⌝ ∗
                listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                (pspec.spec κ_callee hval).Pre γt evalArgs ∗
                (∀ ret_val caller_th',
                  ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                  (pspec.spec κ_callee hval).Post γt ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  LCfgWP κ_caller γt γf TermPost tid F exits caller_th'))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ_caller γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :=
  lcfg_call_poly_mono_live hwide κ_caller κ_callee γt γf TermPost tid exits callers caller_fr up
    blk tbl polySpecs unsafeSpecs (.Trait trId methodId tArgs cArgs trArgs)
    implFunId fnName caller_conv arguments ret_expr nb ub pspec hval fnPtr P
    hbb hlen_stmts hterm hci hres hpoly hfn_ptr hstep

/-- Polymorphic-to-unsafe call rule (uninitialized destination) for any `CalleeInst ... (some fnName)`
    (covering `.mono`, `.staticGlobalGetter`, `.staticInitAddr`, `.dynDispatch`, and
    `.builtinCopyClone`) whose monomorphized callee `fnName` is verified in `unsafeSpecs`. -/
theorem lcfg_call_poly_unsafe_uninit (hwide : Target.WidePtrWf T)
    (κ_caller : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF))
    (callee : PolyCallee) (fnName : FnName) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (spec : LFnSpec GF) (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) caller_conv arguments ret_expr (some nb) ub)
    (hci : CalleeInst T pc.bundle pc.env.prog tbl κ_caller.monoEnv callee (some fnName))
    (huns : unsafeSpecs fnName = some spec)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs ∗
        LPlaceWP κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LArgListWP κ_caller γt γf (threadWP pc.env TermPost) tid F F self arguments
              (fun evalArgs => iprop(∃ callee_fn callee_ret_ty,
                ⌜pc.env.prog.functions.get fnName = some callee_fn ∧
                  Function.Wf T callee_fn pc.env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T pc.env.prog)⌝ ∗
                listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                spec.Pre γt evalArgs ∗
                (∀ ret_val caller_th',
                  ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                  spec.Post γt ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  LCfgWP κ_caller γt γf TermPost tid F exits caller_th'))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ_caller γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  obtain ⟨callee_fn, hfn_prog⟩ := calleeInst_some_fn hci
  refine lcfg_call_fnName_uninit hwide κ_caller γt γf TermPost tid exits callers caller_fr up
    blk fnName (.Ptr .FnPtr) caller_conv arguments ret_expr nb ub callee_fn spec fnPtr P
    hbb hlen_stmts hterm hfn_prog hfn_ptr ?_
  iintro HP
  icases hstep $$ HP with ⟨#Hall, Hpl⟩
  isplitr
  · iapply (LAllPolyAndUnsafeSpecs_lookup_unsafe pc sem tbl TermPost polySpecs unsafeSpecs
      hfn_prog huns)
    iexact Hall
  · iapply (LPlaceWP_wand κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
    iintro %ret_place %ret_ty ⟨%halm, Hun, Hargs⟩
    isplitr; · ipureintro; exact halm
    isplitl [Hun]; · iexact Hun
    iapply (LArgListWP_wand κ_caller γt γf (threadWP pc.env TermPost) tid) $$ [] Hargs
    iintro %evalArgs ⟨%cfn, %crty, %⟨hfn', hpure⟩, Hvals, Hpre, Hret⟩
    rw [hfn_prog] at hfn'; cases hfn'
    iexists crty
    isplitr; · ipureintro; exact hpure
    isplitl [Hvals]; · iexact Hvals
    isplitl [Hpre]; · iexact Hpre
    iexact Hret

/-- Polymorphic-to-unsafe call rule (live destination) for any `CalleeInst ... (some fnName)`. -/
theorem lcfg_call_poly_unsafe_live (hwide : Target.WidePtrWf T)
    (κ_caller : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (polySpecs : PolySpecTable T GF pc sem)
    (unsafeSpecs : FnName → Option (LFnSpec GF))
    (callee : PolyCallee) (fnName : FnName) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (spec : LFnSpec GF) (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) caller_conv arguments ret_expr (some nb) ub)
    (hci : CalleeInst T pc.bundle pc.env.prog tbl κ_caller.monoEnv callee (some fnName))
    (huns : unsafeSpecs fnName = some spec)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllPolyAndUnsafeSpecs pc sem tbl TermPost polySpecs unsafeSpecs ∗
        LPlaceWP κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
            LArgListWP κ_caller γt γf (threadWP pc.env TermPost) tid F F self arguments
              (fun evalArgs => iprop(∃ callee_fn callee_ret_ty,
                ⌜pc.env.prog.functions.get fnName = some callee_fn ∧
                  Function.Wf T callee_fn pc.env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T pc.env.prog)⌝ ∗
                listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                spec.Pre γt evalArgs ∗
                (∀ ret_val caller_th',
                  ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                  spec.Post γt ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  LCfgWP κ_caller γt γf TermPost tid F exits caller_th'))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ_caller γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  obtain ⟨callee_fn, hfn_prog⟩ := calleeInst_some_fn hci
  refine lcfg_call_fnName_live hwide κ_caller γt γf TermPost tid exits callers caller_fr up
    blk fnName (.Ptr .FnPtr) caller_conv arguments ret_expr nb ub callee_fn spec fnPtr P
    hbb hlen_stmts hterm hfn_prog hfn_ptr ?_
  iintro HP
  icases hstep $$ HP with ⟨#Hall, Hpl⟩
  isplitr
  · iapply (LAllPolyAndUnsafeSpecs_lookup_unsafe pc sem tbl TermPost polySpecs unsafeSpecs
      hfn_prog huns)
    iexact Hall
  · iapply (LPlaceWP_wand κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
    iintro %ret_place %ret_ty ⟨%v_old, %halm, Hlive, Hargs⟩
    iexists v_old
    isplitr; · ipureintro; exact halm
    isplitl [Hlive]; · iexact Hlive
    iapply (LArgListWP_wand κ_caller γt γf (threadWP pc.env TermPost) tid) $$ [] Hargs
    iintro %evalArgs ⟨%cfn, %crty, %⟨hfn', hpure⟩, Hvals, Hpre, Hret⟩
    rw [hfn_prog] at hfn'; cases hfn'
    iexists crty
    isplitr; · ipureintro; exact hpure
    isplitl [Hvals]; · iexact Hvals
    isplitl [Hpre]; · iexact Hpre
    iexact Hret

/-- No-op `Destruct` rule (returning `some nb` → `.Goto ⟨mkName nb⟩`) in `LCfgWP`. -/
theorem lcfg_call_poly_noop_destruct_goto
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (callee : PolyCallee) (nb : Nat)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (_hci : CalleeInst T pc.bundle pc.env.prog tbl κ.monoEnv callee none)
    (hterm : blk.terminator = .Goto ⟨mkName nb⟩) :
    ▷ LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr.jumpToBlock ⟨mkName nb⟩], state := .Enabled, unwind_payloads := up } ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :=
  lcfg_goto κ γt γf TermPost tid exits callers caller_fr up blk ⟨mkName nb⟩ hbb hlen_stmts hterm

/-- No-op `Destruct` rule (diverging `none` → `.Unreachable`) in `LCfgWP`. -/
theorem lcfg_call_poly_noop_destruct_unreachable
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (callee : PolyCallee)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (_hci : CalleeInst T pc.bundle pc.env.prog tbl κ.monoEnv callee none)
    (hterm : blk.terminator = .Unreachable) :
    iprop(False) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :=
  lcfg_unreachable κ γt γf TermPost tid exits callers caller_fr up blk hbb hlen_stmts hterm

/-- General `TermInst.callNoopDestruct` rule handling both `some nb` (`.Goto`) and `none` (`.Unreachable`). -/
theorem lcfg_call_poly_noop_destruct
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (callee : PolyCallee) (nextOpt : Option Nat)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hci : CalleeInst T pc.bundle pc.env.prog tbl κ.monoEnv callee none)
    (hterm : blk.terminator = match nextOpt with | some nb => .Goto ⟨mkName nb⟩ | none => .Unreachable) :
    (match nextOpt with
     | some nb =>
       ▷ LCfgWP κ γt γf TermPost tid F exits
           { stack := callers ++ [caller_fr.jumpToBlock ⟨mkName nb⟩], state := .Enabled, unwind_payloads := up }
     | none => iprop(False)) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  cases nextOpt with
  | some nb =>
    exact lcfg_call_poly_noop_destruct_goto κ γt γf TermPost tid exits callers caller_fr up
      blk tbl callee nb hbb hlen_stmts hci hterm
  | none =>
    exact lcfg_call_poly_noop_destruct_unreachable κ γt γf TermPost tid exits callers caller_fr up
      blk tbl callee hbb hlen_stmts hci hterm

/-- Metadata validity predicate matching `lval_addrOf_raw` and `ptr_valid` for `.Raw mk`. -/
def validRawPtrMeta (env : GlobalEnv (BasicMem T)) (mk : PointerMetaKind)
    (pm : Option (PointerMeta (BasicProvenance Unit))) : Prop :=
  match mk, pm with
  | .None, none => True
  | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
  | .VTablePointer trait_name, some (.VTablePointer vptr) =>
    SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
    ∃ vt, (env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
  | _, _ => False

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem listSep_cons_intro {α : Type} (f : α → IProp GF) (x : α) (xs : List α) :
    BI.sep (PROP := IProp GF) (f x) (listSep f xs) ⊢@{IProp GF} listSep f (x :: xs) := by
  cases xs <;> unfold listSep <;> exact BI.entails_refl (PROP := IProp GF)

/-- By-value `dyn` trait dispatch call rule (`R12-M3`, uninitialized destination):
    evaluates the lowered receiver argument `.ByValue (.AddrOf recvPlace (.Raw mk))` via
    `larg_byValue` + `lval_addrOf_raw` followed by `rest` via `LArgListWP`, calling the interned
    dyn-dispatch trampoline `fnName` at `spec`. -/
theorem lcfg_call_poly_dyn_byval_uninit (hwide : Target.WidePtrWf T)
    (κ_caller : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (fnName : FnName) (caller_conv : CallingConvention)
    (recvPlace : PlaceExpr) (mk : PointerMetaKind) (rest : List ArgumentExpr)
    (ret_expr : PlaceExpr) (nb : BbName) (ub : Option BbName)
    (callee_fn : Function) (spec : LFnSpec GF) (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) caller_conv
        (.ByValue (.AddrOf recvPlace (.Raw mk)) :: rest) ret_expr (some nb) ub)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(lfn_spec pc TermPost callee_fn spec ∗
        LPlaceWP κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LPlaceWP κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self recvPlace
              (fun p _ => iprop(
                ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
                  validRawPtrMeta pc.env mk p.ptr.metadata⌝ ∗
                LArgListWP κ_caller γt γf (threadWP pc.env TermPost) tid F F self rest
                  (fun evalRest => iprop(∃ callee_ret_ty,
                    ⌜Function.Wf T callee_fn pc.env.prog ∧
                      Function.localsValidSize T callee_fn = true ∧
                      caller_conv = callee_fn.calling_convention ∧
                      callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                      checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                      callee_fn.args.length = 1 + evalRest.length ∧
                      (∀ loc cval cty,
                        (loc, cval, cty) ∈ callee_fn.args.zip ((.Ptr p.ptr, .Ptr (.Raw mk)) :: evalRest) →
                        ∃ aty, callee_fn.locals.get loc = some aty ∧
                          checkAbiCompatibility cty aty = .ret true ∧
                          cty.Wf T pc.env.prog) ∧
                      (.Ptr (.Raw mk) : Ty).Wf T pc.env.prog⌝ ∗
                    listSep (fun (v, ty) => val_valid T pc.env v ty) evalRest ∗
                    spec.Pre γt ((.Ptr p.ptr, .Ptr (.Raw mk)) :: evalRest) ∗
                    (∀ ret_val caller_th',
                      ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                      spec.Post γt ret_val -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                      LCfgWP κ_caller γt γf TermPost tid F exits caller_th'))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ_caller γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
  refine lcfg_call_fnName_uninit hwide κ_caller γt γf TermPost tid exits callers caller_fr up
    blk fnName (.Ptr .FnPtr) caller_conv (.ByValue (.AddrOf recvPlace (.Raw mk)) :: rest)
    ret_expr nb ub callee_fn spec fnPtr P hbb hlen_stmts hterm hfn_prog hfn_ptr ?_
  iintro HP
  icases hstep $$ HP with ⟨#Hspec, Hpl⟩
  isplitr; · iexact Hspec
  iapply (LPlaceWP_wand κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %ret_ty ⟨%halm, Hun, Hrecv⟩
  isplitr; · ipureintro; exact halm
  isplitl [Hun]; · iexact Hun
  iapply (LArgListWP_cons κ_caller γt γf (threadWP pc.env TermPost) tid self
    (.ByValue (.AddrOf recvPlace (.Raw mk))) rest _ _ BI.entails_refl)
  iapply (larg_byValue κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid)
  iapply (lval_addrOf_raw κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid
    self recvPlace mk _ _ BI.entails_refl)
  iapply (LPlaceWP_wand κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hrecv
  iintro %p %_ ⟨%⟨hinb, hmeta⟩, Hrest⟩
  isplitr
  · ipureintro; exact ⟨by simp [self], hinb, hmeta⟩
  iapply (LArgListWP_wand κ_caller γt γf (threadWP pc.env TermPost) tid) $$ [] Hrest
  iintro %evalRest ⟨%crty,
    %⟨hwf_fn, hloc_sz, hcc, hret_loc, hcompat, hlen_args, hargs_compat, hwf_raw⟩,
    Hvals, Hpre, Hret⟩
  iexists crty
  isplitr
  · ipureintro
    refine ⟨hwf_fn, hloc_sz, hcc, hret_loc, hcompat, ?_, hargs_compat⟩
    simpa [List.length_cons, Nat.add_comm] using hlen_args
  isplitl [Hvals]
  · iapply listSep_cons_intro
    isplitr
    · unfold val_valid ptr_valid PtrType.metaKind PtrType.safePointee
      isplitr; · ipureintro; exact hinb
      isplitr; · ipureintro; exact hmeta
      itrivial
    · iexact Hvals
  · isplitl [Hpre]; · iexact Hpre
    iexact Hret

/-- By-value `dyn` trait dispatch call rule (`R12-M3`, live destination deinitialized first). -/
theorem lcfg_call_poly_dyn_byval_live (hwide : Target.WidePtrWf T)
    (κ_caller : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (fnName : FnName) (caller_conv : CallingConvention)
    (recvPlace : PlaceExpr) (mk : PointerMetaKind) (rest : List ArgumentExpr)
    (ret_expr : PlaceExpr) (nb : BbName) (ub : Option BbName)
    (callee_fn : Function) (spec : LFnSpec GF) (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) caller_conv
        (.ByValue (.AddrOf recvPlace (.Raw mk)) :: rest) ret_expr (some nb) ub)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(lfn_spec pc TermPost callee_fn spec ∗
        LPlaceWP κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
            LPlaceWP κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self recvPlace
              (fun p _ => iprop(
                ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
                  validRawPtrMeta pc.env mk p.ptr.metadata⌝ ∗
                LArgListWP κ_caller γt γf (threadWP pc.env TermPost) tid F F self rest
                  (fun evalRest => iprop(∃ callee_ret_ty,
                    ⌜Function.Wf T callee_fn pc.env.prog ∧
                      Function.localsValidSize T callee_fn = true ∧
                      caller_conv = callee_fn.calling_convention ∧
                      callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                      checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                      callee_fn.args.length = 1 + evalRest.length ∧
                      (∀ loc cval cty,
                        (loc, cval, cty) ∈ callee_fn.args.zip ((.Ptr p.ptr, .Ptr (.Raw mk)) :: evalRest) →
                        ∃ aty, callee_fn.locals.get loc = some aty ∧
                          checkAbiCompatibility cty aty = .ret true ∧
                          cty.Wf T pc.env.prog) ∧
                      (.Ptr (.Raw mk) : Ty).Wf T pc.env.prog⌝ ∗
                    listSep (fun (v, ty) => val_valid T pc.env v ty) evalRest ∗
                    spec.Pre γt ((.Ptr p.ptr, .Ptr (.Raw mk)) :: evalRest) ∗
                    (∀ ret_val caller_th',
                      ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                      spec.Post γt ret_val -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                      LCfgWP κ_caller γt γf TermPost tid F exits caller_th'))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ_caller γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
  refine lcfg_call_fnName_live hwide κ_caller γt γf TermPost tid exits callers caller_fr up
    blk fnName (.Ptr .FnPtr) caller_conv (.ByValue (.AddrOf recvPlace (.Raw mk)) :: rest)
    ret_expr nb ub callee_fn spec fnPtr P hbb hlen_stmts hterm hfn_prog hfn_ptr ?_
  iintro HP
  icases hstep $$ HP with ⟨#Hspec, Hpl⟩
  isplitr; · iexact Hspec
  iapply (LPlaceWP_wand κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %ret_ty ⟨%v_old, %halm, Hlive, Hrecv⟩
  iexists v_old
  isplitr; · ipureintro; exact halm
  isplitl [Hlive]; · iexact Hlive
  iapply (LArgListWP_cons κ_caller γt γf (threadWP pc.env TermPost) tid self
    (.ByValue (.AddrOf recvPlace (.Raw mk))) rest _ _ BI.entails_refl)
  iapply (larg_byValue κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid)
  iapply (lval_addrOf_raw κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid
    self recvPlace mk _ _ BI.entails_refl)
  iapply (LPlaceWP_wand κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hrecv
  iintro %p %_ ⟨%⟨hinb, hmeta⟩, Hrest⟩
  isplitr
  · ipureintro; exact ⟨by simp [self], hinb, hmeta⟩
  iapply (LArgListWP_wand κ_caller γt γf (threadWP pc.env TermPost) tid) $$ [] Hrest
  iintro %evalRest ⟨%crty,
    %⟨hwf_fn, hloc_sz, hcc, hret_loc, hcompat, hlen_args, hargs_compat, hwf_raw⟩,
    Hvals, Hpre, Hret⟩
  iexists crty
  isplitr
  · ipureintro
    refine ⟨hwf_fn, hloc_sz, hcc, hret_loc, hcompat, ?_, hargs_compat⟩
    simpa [List.length_cons, Nat.add_comm] using hlen_args
  isplitl [Hvals]
  · iapply listSep_cons_intro
    isplitr
    · unfold val_valid ptr_valid PtrType.metaKind PtrType.safePointee
      isplitr; · ipureintro; exact hinb
      isplitr; · ipureintro; exact hmeta
      itrivial
    · iexact Hvals
  · isplitl [Hpre]; · iexact Hpre
    iexact Hret

end PolyCallRules

/-! ## Section 4: Complete `TermInst` & `BlockInst` Polymorphic CFG Rules -/

section PolyTermAndBlockRules

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- `TermInst.goto` wrapper in `LCfgWP`. -/
theorem lcfg_termInst_goto
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (target : Nat) (mTerm : Terminator)
    (hbb : fr.func.blocks.get fr.next_block = some blk)
    (hlen : (fr.next_stmt == blk.statements.len) = true)
    (ht : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Goto target) mTerm)
    (hterm : blk.terminator = mTerm) :
    ▷ LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr.jumpToBlock ⟨mkName target⟩], state := .Enabled, unwind_payloads := up } ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases ht
  exact lcfg_goto κ γt γf TermPost tid exits callers fr up blk ⟨mkName target⟩ hbb hlen hterm

/-- `TermInst.switch` wrapper in `LCfgWP` (delegating to `lcfg_switch_val`). -/
theorem lcfg_termInst_switch
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (pVal : PolyValueExpr) (pCases : List (Int × Nat)) (pFallback : Nat)
    (mVal : ValueExpr) (mCases : SpecMap Int BbName) (mFallback : BbName)
    (mTerm : Terminator) (P : IProp GF)
    (hbb : fr.func.blocks.get fr.next_block = some blk)
    (hlen : (fr.next_stmt == blk.statements.len) = true)
    (_ht : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Switch pVal pCases pFallback) mTerm)
    (hm : mTerm = .Switch mVal mCases mFallback)
    (hterm : blk.terminator = mTerm)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } mVal
        (fun val _ => iprop(∃ v th2,
          ⌜val = .Int v ∧
            ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
              Thread (BasicMem T)).jumpToBlock ((mCases.get v).getD mFallback) = .ret th2 ∧
            th2.state = .Enabled⌝ ∗
          LCfgWP κ γt γf TermPost tid F exits th2))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hm
  exact lcfg_switch_val κ γt γf TermPost tid exits callers fr up blk mVal mCases mFallback
    hbb hlen hterm P hstep

/-- `TermInst.unreachable` wrapper in `LCfgWP`. -/
theorem lcfg_termInst_unreachable
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (mTerm : Terminator)
    (hbb : fr.func.blocks.get fr.next_block = some blk)
    (hlen : (fr.next_stmt == blk.statements.len) = true)
    (ht : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv .Unreachable mTerm)
    (hterm : blk.terminator = mTerm) :
    iprop(False) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases ht
  exact lcfg_unreachable κ γt γf TermPost tid exits callers fr up blk hbb hlen hterm

/-- `TermInst.return` wrapper (raw return-slot tokens) in `LCfgWP`. -/
theorem lcfg_termInst_return_raw (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (tbl : MonoTables) (mTerm : Terminator)
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : MrValue)
    (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit))) (D : IProp GF)
    (hbb : fr.func.blocks.get fr.next_block = some blk)
    (hlen : (fr.next_stmt == blk.statements.len) = true)
    (ht : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv .Return mTerm)
    (hterm : blk.terminator = mTerm)
    (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty)
    (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hentries : fr.locals.entries = pref ++ (fr.func.ret, ret_local_ptr) :: suff)
    (hwf : Ty.Wf T pc.env.prog callee_ty)
    (hDeref : D ⊢@{IProp GF}
      WPi embedLangStep tid (ExceptT.run (pc.env.checkValueDerefLang ret_val callee_ty)) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤{{ _x, D }}) :
    D ∗
      (∃ ret_id ret_sz ret_al,
          ⌜ret_local_ptr.provenance = some (ret_id, ()) ∧
                Ty.layout? T callee_ty = some (LayoutStrategy.Sized ret_sz ret_al)⌝ ∗
            alloc_info ret_id AllocationKind.Stack ret_local_ptr.addr ret_sz ret_al ∗
              alloc_alive ret_id AllocationKind.Stack ret_sz) ∗
        place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (DFrac.own 1) ret_val callee_ty ∗
          listSep (local_slot_res T pc.env fr.func) (pref ++ suff) ∗
            place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (DFrac.own 1) callee_ty ∗
              (D -∗
                NaPool γt F -∗
                  place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (DFrac.own 1) ret_val
                      callee_ty -∗
                    threadWP pc.env TermPost tid
                      { stack := callers ++ [caller_fr.jumpToBlock nb], state := ThreadState.Enabled,
                        unwind_payloads := up }) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  cases ht
  exact lcfg_return_raw hwide κ γt γf TermPost tid exits caller_fr fr callers up blk nb ub
    caller_ret_ptr ret_local_ptr callee_ty ret_val pref suff D hbb hlen hterm hpop hret hloc
    hentries hwf hDeref

/-- `TermInst.return` wrapper (live return-slot tokens) in `LCfgWP`. -/
theorem lcfg_termInst_return_live (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (tbl : MonoTables) (mTerm : Terminator)
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : MrValue)
    (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit))) (D : IProp GF)
    (hbb : fr.func.blocks.get fr.next_block = some blk)
    (hlen : (fr.next_stmt == blk.statements.len) = true)
    (ht : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv .Return mTerm)
    (hterm : blk.terminator = mTerm)
    (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty)
    (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hentries : fr.locals.entries = pref ++ (fr.func.ret, ret_local_ptr) :: suff)
    (hwf : Ty.Wf T pc.env.prog callee_ty)
    (hDeref : D ⊢@{IProp GF}
      WPi embedLangStep tid (ExceptT.run (pc.env.checkValueDerefLang ret_val callee_ty)) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤{{ _x, D }}) :
    D ∗
      (∃ ret_id ret_sz ret_al,
          ⌜ret_local_ptr.provenance = some (ret_id, ()) ∧
                Ty.layout? T callee_ty = some (LayoutStrategy.Sized ret_sz ret_al)⌝ ∗
            stackSlotTok T ret_id AllocationKind.Stack ret_local_ptr.addr ret_sz ret_al) ∗
        live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (DFrac.own 1) ret_val callee_ty ∗
          listSep (live_local_slot_res T pc.env fr.func) (pref ++ suff) ∗
            live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (DFrac.own 1) callee_ty ∗
              (D -∗
                NaPool γt F -∗
                  live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (DFrac.own 1) ret_val
                      callee_ty -∗
                    threadWP pc.env TermPost tid
                      { stack := callers ++ [caller_fr.jumpToBlock nb], state := ThreadState.Enabled,
                        unwind_payloads := up }) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  cases ht
  exact lcfg_return_live hwide κ γt γf TermPost tid exits caller_fr fr callers up blk nb ub
    caller_ret_ptr ret_local_ptr callee_ty ret_val pref suff D hbb hlen hterm hpop hret hloc
    hentries hwf hDeref

/-- `TermInst.intrinsic` wrapper in `LCfgWP` (for `next_block = some nb`). -/
theorem lcfg_termInst_intrinsic (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (pOp : PolyIntrinsicOp) (pArgs : SpecList PolyValueExpr) (pRet : PolyPlaceExpr)
    (nb : Nat)
    (mOp : IntrinsicOp) (mArgs : SpecList ValueExpr) (mRet : PlaceExpr) (mTerm : Terminator) (P : IProp GF)
    (hbb : fr.func.blocks.get fr.next_block = some blk)
    (hlen : (fr.next_stmt == blk.statements.len) = true)
    (_ht : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Intrinsic pOp pArgs pRet (some nb)) mTerm)
    (hm : mTerm = .Intrinsic mOp mArgs mRet (some ⟨mkName nb⟩))
    (hterm : blk.terminator = mTerm)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      iprop(LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
        (fun ret_place ret_ty => iprop(
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mArgs
            (fun evalArgs => iprop(
              WPi embedLangStep tid (ExceptT.run (self.evalIntrinsicLang pc.env mOp evalArgs ret_ty)) @>
                langH T (threadWP pc.env TermPost) NoErrPost; ⊤{{ res,
                match res with
                | (value, th3) => iprop(
                  ∃ th4,
                    ⌜ret_ty.Wf T pc.env.prog ∧ th3.state = .Enabled ∧
                      th3.jumpToBlock ⟨mkName nb⟩ = .ret th4⌝ ∗
                    val_valid T pc.env value ret_ty ∗
                    live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                    (live_place_pts T pc.env ret_place (.own 1) value ret_ty -∗
                      LCfgWP κ γt γf TermPost tid F exits th4)) }})))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hm
  exact lcfg_intrinsic_step hwide κ γt γf TermPost tid exits callers fr up blk mOp mArgs mRet
    ⟨mkName nb⟩ hbb hlen hterm P hstep

/-- `TermInst.call` wrapper (uninitialized destination) for a monomorphized `fnName` call. -/
theorem lcfg_termInst_call_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (callee : PolyCallee) (pConv : CallingConvention)
    (pArgs : List PolyArgumentExpr) (pRet : PolyPlaceExpr)
    (nb : Nat) (ub : Option Nat) (fnName : FnName) (caller_conv : CallingConvention)
    (mArgs : SpecList ArgumentExpr) (mRet : PlaceExpr) (mTerm : Terminator)
    (callee_fn : Function) (spec : LFnSpec GF) (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (_ht : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Call callee pConv pArgs pRet (some nb) ub) mTerm)
    (hm : mTerm = .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) caller_conv
      mArgs mRet (some ⟨mkName nb⟩) (ub.map (fun b => ⟨mkName b⟩)))
    (hterm : blk.terminator = mTerm)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(lfn_spec pc TermPost callee_fn spec ∗
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self mArgs
              (fun evalArgs => iprop(∃ callee_ret_ty,
                ⌜Function.Wf T callee_fn pc.env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T pc.env.prog)⌝ ∗
                listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                spec.Pre γt evalArgs ∗
                (∀ ret_val caller_th',
                  ⌜self.jumpToBlock ⟨mkName nb⟩ = .ret caller_th'⌝ -∗
                  spec.Post γt ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  LCfgWP κ γt γf TermPost tid F exits caller_th'))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  subst hm
  exact lcfg_call_fnName_uninit hwide κ γt γf TermPost tid exits callers caller_fr up blk
    fnName (.Ptr .FnPtr) caller_conv mArgs mRet ⟨mkName nb⟩ (ub.map (fun b => ⟨mkName b⟩))
    callee_fn spec fnPtr P hbb hlen hterm hfn_prog hfn_ptr hstep

/-- `TermInst.call` wrapper (live destination, deinitialized first) for a monomorphized `fnName` call. -/
theorem lcfg_termInst_call_live (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (callee : PolyCallee) (pConv : CallingConvention)
    (pArgs : List PolyArgumentExpr) (pRet : PolyPlaceExpr)
    (nb : Nat) (ub : Option Nat) (fnName : FnName) (caller_conv : CallingConvention)
    (mArgs : SpecList ArgumentExpr) (mRet : PlaceExpr) (mTerm : Terminator)
    (callee_fn : Function) (spec : LFnSpec GF) (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (_ht : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Call callee pConv pArgs pRet (some nb) ub) mTerm)
    (hm : mTerm = .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) caller_conv
      mArgs mRet (some ⟨mkName nb⟩) (ub.map (fun b => ⟨mkName b⟩)))
    (hterm : blk.terminator = mTerm)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(lfn_spec pc TermPost callee_fn spec ∗
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
            LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self mArgs
              (fun evalArgs => iprop(∃ callee_ret_ty,
                ⌜Function.Wf T callee_fn pc.env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T pc.env.prog)⌝ ∗
                listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                spec.Pre γt evalArgs ∗
                (∀ ret_val caller_th',
                  ⌜self.jumpToBlock ⟨mkName nb⟩ = .ret caller_th'⌝ -∗
                  spec.Post γt ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  LCfgWP κ γt γf TermPost tid F exits caller_th'))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  subst hm
  exact lcfg_call_fnName_live hwide κ γt γf TermPost tid exits callers caller_fr up blk
    fnName (.Ptr .FnPtr) caller_conv mArgs mRet ⟨mkName nb⟩ (ub.map (fun b => ⟨mkName b⟩))
    callee_fn spec fnPtr P hbb hlen hterm hfn_prog hfn_ptr hstep

/-- `TermInst.callNoopDestruct` wrapper in `LCfgWP`. -/
theorem lcfg_termInst_call_noop_destruct
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (callee : PolyCallee) (pConv : CallingConvention)
    (pArgs : List PolyArgumentExpr) (pRet : PolyPlaceExpr)
    (nextOpt : Option Nat) (ub : Option Nat) (mTerm : Terminator)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (_ht : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Call callee pConv pArgs pRet nextOpt ub) mTerm)
    (hci : CalleeInst T pc.bundle pc.env.prog tbl κ.monoEnv callee none)
    (hm : mTerm = match nextOpt with | some nb => .Goto ⟨mkName nb⟩ | none => .Unreachable)
    (hterm : blk.terminator = mTerm) :
    (match nextOpt with
     | some nb =>
       ▷ LCfgWP κ γt γf TermPost tid F exits
           { stack := callers ++ [caller_fr.jumpToBlock ⟨mkName nb⟩], state := .Enabled, unwind_payloads := up }
     | none => iprop(False)) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  rw [hm] at hterm
  cases nextOpt with
  | some nb =>
    exact lcfg_call_poly_noop_destruct_goto κ γt γf TermPost tid exits callers caller_fr up
      blk tbl callee nb hbb hlen hci hterm
  | none =>
    exact lcfg_call_poly_noop_destruct_unreachable κ γt γf TermPost tid exits callers caller_fr up
      blk tbl callee hbb hlen hci hterm

/-- `TermInst.callDynByVal` wrapper (`R12-M3`, uninitialized destination) in `LCfgWP`.
    Derives `rawRecvTy = .Raw (.VTablePointer tn)` from `internDynDispatchTrampoline?_some_rawRecvTy`
    (eliminating `TermInst.call` automatically since `ArgInst` cannot map `.InPlace` to `.ByValue`). -/
theorem lcfg_termInst_call_dyn_byval_uninit (hwide : Target.WidePtrWf T)
    (κ_caller : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (callee : PolyCallee) (pConv : CallingConvention)
    (polyRecv : PolyPlaceExpr) (polyRest : List PolyArgumentExpr) (pRet : PolyPlaceExpr)
    (nb : Nat) (ub : Option Nat)
    (fnName : FnName) (caller_conv : CallingConvention)
    (recvPlace : PlaceExpr) (rawRecvTy : PtrType) (rest : List ArgumentExpr)
    (mRet : PlaceExpr) (mTerm : Terminator)
    (callee_fn : Function) (spec : LFnSpec GF) (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (ht : TermInst T pc.bundle pc.env.prog tbl κ_caller.monoEnv
      (.Call callee pConv (.InPlace polyRecv :: polyRest) pRet (some nb) ub) mTerm)
    (hm : mTerm = .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) caller_conv
      (.ByValue (.AddrOf recvPlace rawRecvTy) :: rest) mRet
      (some ⟨mkName nb⟩) (ub.map (fun b => ⟨mkName b⟩)))
    (hterm : blk.terminator = mTerm)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : ∀ tn, rawRecvTy = .Raw (.VTablePointer tn) → P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      let mk := PointerMetaKind.VTablePointer tn
      iprop(lfn_spec pc TermPost callee_fn spec ∗
        LPlaceWP κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LPlaceWP κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self recvPlace
              (fun p _ => iprop(
                ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
                  validRawPtrMeta pc.env mk p.ptr.metadata⌝ ∗
                LArgListWP κ_caller γt γf (threadWP pc.env TermPost) tid F F self rest
                  (fun evalRest => iprop(∃ callee_ret_ty,
                    ⌜Function.Wf T callee_fn pc.env.prog ∧
                      Function.localsValidSize T callee_fn = true ∧
                      caller_conv = callee_fn.calling_convention ∧
                      callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                      checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                      callee_fn.args.length = 1 + evalRest.length ∧
                      (∀ loc cval cty,
                        (loc, cval, cty) ∈ callee_fn.args.zip ((.Ptr p.ptr, .Ptr (.Raw mk)) :: evalRest) →
                        ∃ aty, callee_fn.locals.get loc = some aty ∧
                          checkAbiCompatibility cty aty = .ret true ∧
                          cty.Wf T pc.env.prog) ∧
                      (.Ptr (.Raw mk) : Ty).Wf T pc.env.prog⌝ ∗
                    listSep (fun (v, ty) => val_valid T pc.env v ty) evalRest ∗
                    spec.Pre γt ((.Ptr p.ptr, .Ptr (.Raw mk)) :: evalRest) ∗
                    (∀ ret_val caller_th',
                      ⌜self.jumpToBlock ⟨mkName nb⟩ = .ret caller_th'⌝ -∗
                      spec.Post γt ret_val -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                      LCfgWP κ_caller γt γf TermPost tid F exits caller_th'))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ_caller γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  subst hm
  cases ht with
  | call =>
    have hargs : ListRel (ArgInst T pc.bundle pc.env.prog tbl κ_caller.monoEnv)
        (.InPlace polyRecv :: polyRest) (.ByValue (.AddrOf recvPlace rawRecvTy) :: rest) := by
      assumption
    cases hargs with
    | cons harg0 _ => cases harg0
  | callNoopDestruct => contradiction
  | callDynByVal =>
    rename_i htramp _ _
    obtain ⟨tn, htn⟩ := buildDynTrampolineSpec?_some_rawRecvTy pc.bundle _ _ _ _ _ _ _ _ _ _ _ _ _
      rawRecvTy _ htramp
    subst htn
    exact lcfg_call_poly_dyn_byval_uninit hwide κ_caller γt γf TermPost tid exits callers caller_fr up
      blk fnName pConv recvPlace (.VTablePointer tn) rest mRet ⟨mkName nb⟩
      (ub.map (fun b => ⟨mkName b⟩)) callee_fn spec fnPtr P hbb hlen hterm hfn_prog hfn_ptr
      (hstep tn rfl)

/-- `TermInst.callDynByVal` wrapper (`R12-M3`, live destination deinitialized first) in `LCfgWP`. -/
theorem lcfg_termInst_call_dyn_byval_live (hwide : Target.WidePtrWf T)
    (κ_caller : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (callee : PolyCallee) (pConv : CallingConvention)
    (polyRecv : PolyPlaceExpr) (polyRest : List PolyArgumentExpr) (pRet : PolyPlaceExpr)
    (nb : Nat) (ub : Option Nat)
    (fnName : FnName) (caller_conv : CallingConvention)
    (recvPlace : PlaceExpr) (rawRecvTy : PtrType) (rest : List ArgumentExpr)
    (mRet : PlaceExpr) (mTerm : Terminator)
    (callee_fn : Function) (spec : LFnSpec GF) (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (ht : TermInst T pc.bundle pc.env.prog tbl κ_caller.monoEnv
      (.Call callee pConv (.InPlace polyRecv :: polyRest) pRet (some nb) ub) mTerm)
    (hm : mTerm = .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) caller_conv
      (.ByValue (.AddrOf recvPlace rawRecvTy) :: rest) mRet
      (some ⟨mkName nb⟩) (ub.map (fun b => ⟨mkName b⟩)))
    (hterm : blk.terminator = mTerm)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : ∀ tn, rawRecvTy = .Raw (.VTablePointer tn) → P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      let mk := PointerMetaKind.VTablePointer tn
      iprop(lfn_spec pc TermPost callee_fn spec ∗
        LPlaceWP κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
            LPlaceWP κ_caller γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self recvPlace
              (fun p _ => iprop(
                ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
                  validRawPtrMeta pc.env mk p.ptr.metadata⌝ ∗
                LArgListWP κ_caller γt γf (threadWP pc.env TermPost) tid F F self rest
                  (fun evalRest => iprop(∃ callee_ret_ty,
                    ⌜Function.Wf T callee_fn pc.env.prog ∧
                      Function.localsValidSize T callee_fn = true ∧
                      caller_conv = callee_fn.calling_convention ∧
                      callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                      checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                      callee_fn.args.length = 1 + evalRest.length ∧
                      (∀ loc cval cty,
                        (loc, cval, cty) ∈ callee_fn.args.zip ((.Ptr p.ptr, .Ptr (.Raw mk)) :: evalRest) →
                        ∃ aty, callee_fn.locals.get loc = some aty ∧
                          checkAbiCompatibility cty aty = .ret true ∧
                          cty.Wf T pc.env.prog) ∧
                      (.Ptr (.Raw mk) : Ty).Wf T pc.env.prog⌝ ∗
                    listSep (fun (v, ty) => val_valid T pc.env v ty) evalRest ∗
                    spec.Pre γt ((.Ptr p.ptr, .Ptr (.Raw mk)) :: evalRest) ∗
                    (∀ ret_val caller_th',
                      ⌜self.jumpToBlock ⟨mkName nb⟩ = .ret caller_th'⌝ -∗
                      spec.Post γt ret_val -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                      LCfgWP κ_caller γt γf TermPost tid F exits caller_th'))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ_caller γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  subst hm
  cases ht with
  | call =>
    have hargs : ListRel (ArgInst T pc.bundle pc.env.prog tbl κ_caller.monoEnv)
        (.InPlace polyRecv :: polyRest) (.ByValue (.AddrOf recvPlace rawRecvTy) :: rest) := by
      assumption
    cases hargs with
    | cons harg0 _ => cases harg0
  | callNoopDestruct => contradiction
  | callDynByVal =>
    rename_i htramp _ _
    obtain ⟨tn, htn⟩ := buildDynTrampolineSpec?_some_rawRecvTy pc.bundle _ _ _ _ _ _ _ _ _ _ _ _ _
      rawRecvTy _ htramp
    subst htn
    exact lcfg_call_poly_dyn_byval_live hwide κ_caller γt γf TermPost tid exits callers caller_fr up
      blk fnName pConv recvPlace (.VTablePointer tn) rest mRet ⟨mkName nb⟩
      (ub.map (fun b => ⟨mkName b⟩)) callee_fn spec fnPtr P hbb hlen hterm hfn_prog hfn_ptr
      (hstep tn rfl)

/-- `TermInst.callIndirect` wrapper (uninitialized destination) in `LCfgWP`. -/
theorem lcfg_termInst_call_indirect_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (pFn : PolyValueExpr) (cc : CallingConvention)
    (pArgs : List PolyArgumentExpr) (pRet : PolyPlaceExpr) (nb : Nat) (ub : Option Nat)
    (mFn : ValueExpr) (mArgs : SpecList ArgumentExpr) (mRet : PlaceExpr) (mTerm : Terminator)
    (callee_fn : Function) (spec : LFnSpec GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (_ht : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv (.CallIndirect pFn cc pArgs pRet (some nb) ub) mTerm)
    (hm : mTerm = .Call mFn cc mArgs mRet (some ⟨mkName nb⟩) (ub.map (fun b => ⟨mkName b⟩)))
    (hterm : blk.terminator = mTerm)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
        (fun ret_place ret_ty => iprop(
          ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
          LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mFn
            (fun callee_val _ => iprop(
              ⌜ExceptT.run (pc.env.fnFromPtr callee_val) = .ret (.ok callee_fn)⌝ ∗
              LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self mArgs
                (fun evalArgs => iprop(∃ callee_ret_ty,
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    cc = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                    checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  lfn_spec pc TermPost callee_fn spec ∗
                  spec.Pre γt evalArgs ∗
                  (∀ ret_val caller_th',
                    ⌜self.jumpToBlock ⟨mkName nb⟩ = .ret caller_th'⌝ -∗
                    spec.Post γt ret_val -∗
                    live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                    LCfgWP κ γt γf TermPost tid F exits caller_th'))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  subst hm
  exact lcfg_call_uninit hwide κ γt γf TermPost tid exits callers caller_fr up blk
    mFn cc mArgs mRet ⟨mkName nb⟩ (ub.map (fun b => ⟨mkName b⟩)) callee_fn spec P
    hbb hlen hterm hstep

/-- `TermInst.callIndirect` wrapper (live destination, deinitialized first) in `LCfgWP`. -/
theorem lcfg_termInst_call_indirect_live (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (tbl : MonoTables) (pFn : PolyValueExpr) (cc : CallingConvention)
    (pArgs : List PolyArgumentExpr) (pRet : PolyPlaceExpr) (nb : Nat) (ub : Option Nat)
    (mFn : ValueExpr) (mArgs : SpecList ArgumentExpr) (mRet : PlaceExpr) (mTerm : Terminator)
    (callee_fn : Function) (spec : LFnSpec GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (_ht : TermInst T pc.bundle pc.env.prog tbl κ.monoEnv (.CallIndirect pFn cc pArgs pRet (some nb) ub) mTerm)
    (hm : mTerm = .Call mFn cc mArgs mRet (some ⟨mkName nb⟩) (ub.map (fun b => ⟨mkName b⟩)))
    (hterm : blk.terminator = mTerm)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mRet
        (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
          ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
          live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
          LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self mFn
            (fun callee_val _ => iprop(
              ⌜ExceptT.run (pc.env.fnFromPtr callee_val) = .ret (.ok callee_fn)⌝ ∗
              LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self mArgs
                (fun evalArgs => iprop(∃ callee_ret_ty,
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    cc = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                    checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  lfn_spec pc TermPost callee_fn spec ∗
                  spec.Pre γt evalArgs ∗
                  (∀ ret_val caller_th',
                    ⌜self.jumpToBlock ⟨mkName nb⟩ = .ret caller_th'⌝ -∗
                    spec.Post γt ret_val -∗
                    live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                    LCfgWP κ γt γf TermPost tid F exits caller_th'))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  subst hm
  exact lcfg_call_live hwide κ γt γf TermPost tid exits callers caller_fr up blk
    mFn cc mArgs mRet ⟨mkName nb⟩ (ub.map (fun b => ⟨mkName b⟩)) callee_fn spec P
    hbb hlen hterm hstep

/-! ### Block-Level Statement-List & Terminator Execution (`BlockInst`) -/

private theorem specList_len_append_nil {α : Type} (pref : List α) :
    ((Int.ofNat pref.length : Int) == SpecList.len (pref ++ ([] : List α))) = true := by
  simp [SpecList.len]

private theorem specList_len_append_cons {α : Type} (pref : List α) (x : α) (rest : List α) :
    ((Int.ofNat pref.length : Int) == SpecList.len (pref ++ x :: rest)) = false := by
  simp only [SpecList.len, List.length_append, List.length_cons, beq_eq_false_iff_ne]
  intro h
  have := congrArg Int.toNat h
  simp at this
  omega

private theorem specList_indexAtM_append_cons {α : Type} (pref : List α) (x : α) (rest : List α) :
    SpecList.indexAtM (pref ++ x :: rest) (Int.ofNat pref.length) = .ret x := by
  unfold SpecList.indexAtM
  simp [assertM, Option.unwrapM, bind, Pure.pure, ITree.bind, ITree.pure]

/-- Sequential weakest-precondition judgment executing a list of monomorphic statements `mStmts`
    in `LStmtWP`, preserving the current frame identity and `next_stmt` counter, and handing the
    final thread state (at `next_stmt == blk.statements.len`) to `TermCont`. -/
noncomputable def MonoStmtsWP (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (F : CoPset)
    (th : Thread (BasicMem T)) :
    List Statement → (Thread (BasicMem T) → IProp GF) → IProp GF
  | [], TermCont => TermCont th
  | mStmt :: mRest, TermCont =>
    iprop(▷ LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th mStmt
      (fun th1 => iprop(∃ callers1 fr1 callers0 fr0,
        ⌜th.stack = callers0 ++ [fr0] ∧
          th1.stack = callers1 ++ [fr1] ∧ th1.state = .Enabled ∧
          fr1.func = fr0.func ∧ fr1.next_block = fr0.next_block ∧ fr1.next_stmt = fr0.next_stmt⌝ ∗
        MonoStmtsWP κ γt γf TermPost tid F
          { th1 with stack := callers1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }
          mRest TermCont)))

/-- Soundness of `MonoStmtsWP` along a suffix `mStmts` of `blk.statements = pref ++ mStmts`
    starting at `fr.next_stmt = Int.ofNat pref.length`. -/
theorem lcfg_monoStmtsWP_sound
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (blk : BasicBlock) (TermCont : Thread (BasicMem T) → IProp GF)
    (hTerm : ∀ callers' fr' up',
      fr'.func.blocks.get fr'.next_block = some blk →
      (fr'.next_stmt == blk.statements.len) = true →
      TermCont { stack := callers' ++ [fr'], state := .Enabled, unwind_payloads := up' } ⊢@{IProp GF}
        LCfgWP κ γt γf TermPost tid F exits
          { stack := callers' ++ [fr'], state := .Enabled, unwind_payloads := up' }) :
    ∀ (mStmts pref : List Statement) (callers : SpecList (StackFrame (BasicMem T)))
      (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      blk.statements = pref ++ mStmts →
      fr.func.blocks.get fr.next_block = some blk →
      fr.next_stmt = Int.ofNat pref.length →
      MonoStmtsWP κ γt γf TermPost tid F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        mStmts TermCont ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  | [], pref, callers, fr, up, hsplit, hbb, hidx => by
    unfold MonoStmtsWP
    have hlen : (fr.next_stmt == blk.statements.len) = true := by
      rw [hidx, hsplit]; exact specList_len_append_nil pref
    exact hTerm callers fr up hbb hlen
  | mStmt :: mRest, pref, callers, fr, up, hsplit, hbb, hidx => by
    unfold MonoStmtsWP
    have hne : (fr.next_stmt == blk.statements.len) = false := by
      rw [hidx, hsplit]; exact specList_len_append_cons pref mStmt mRest
    have hstmt_at : blk.statements.indexAtM fr.next_stmt = .ret mStmt := by
      rw [hidx, hsplit]; exact specList_indexAtM_append_cons pref mStmt mRest
    refine (BI.later_mono ?_).trans
      (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up blk mStmt hbb hne hstmt_at)
    iintro Hstmt
    iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hstmt
    iintro %th1 ⟨%callers1, %fr1, %callers0, %fr0,
      %⟨hstk0, hstk1, hst1, hfn1, hnb1, hns1⟩, Hcont⟩
    have hfr0 : fr0 = fr := by
      have := congrArg List.reverse hstk0
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.cons.injEq] at this
      exact this.1.symm
    subst hfr0
    iexists callers1, fr1
    isplitr; · ipureintro; exact ⟨hstk1, hst1⟩
    have hsplit' : blk.statements = (pref ++ [mStmt]) ++ mRest := by
      simpa [List.append_assoc] using hsplit
    have hbb' : fr1.func.blocks.get fr1.next_block = some blk := by
      rw [hfn1, hnb1]; exact hbb
    have hns1' : fr1.next_stmt + 1 = Int.ofNat (pref ++ [mStmt]).length := by
      rw [hns1, hidx]; simp [List.length_append]
    rcases th1 with ⟨stk1, st1, up1⟩
    simp only at hst1
    subst hst1
    iapply (lcfg_monoStmtsWP_sound κ γt γf TermPost tid exits blk TermCont hTerm
      mRest (pref ++ [mStmt]) callers1 { fr1 with next_stmt := fr1.next_stmt + 1 }
      up1 hsplit' hbb' hns1')
    iexact Hcont

/-- Compatibility sequential weakest-precondition judgment (retained for `PolySwapAndEnumAdequacy`)
    executing a `ListRel StmtInst` pair `(pStmts, mStmts)` in `LStmtWP`. Prefer `MonoStmtsWP` and
    `lcfg_blockInst_step` for general `BlockInst` (which also handles skipped non-entry local
    `.Validate`). -/
noncomputable def PolyStmtsWP (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (F : CoPset)
    (th : Thread (BasicMem T)) :
    List PolyStatement → List Statement → (Thread (BasicMem T) → IProp GF) → IProp GF
  | [], [], TermCont => TermCont th
  | _ :: pRest, mStmt :: mRest, TermCont =>
    iprop(▷ LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th mStmt
      (fun th1 => iprop(∃ callers1 fr1 callers0 fr0,
        ⌜th.stack = callers0 ++ [fr0] ∧
          th1.stack = callers1 ++ [fr1] ∧ th1.state = .Enabled ∧
          fr1.func = fr0.func ∧ fr1.next_block = fr0.next_block ∧ fr1.next_stmt = fr0.next_stmt⌝ ∗
        PolyStmtsWP κ γt γf TermPost tid F
          { th1 with stack := callers1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }
          pRest mRest TermCont)))
  | _, _, _ => iprop(False)

/-- Compatibility soundness of `PolyStmtsWP` along a suffix `mStmts` of `blk.statements = pref ++ mStmts`
    starting at `fr.next_stmt = Int.ofNat pref.length` (retained for `PolySwapAndEnumAdequacy`). -/
theorem lcfg_polyStmtsWP_sound
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (tbl : MonoTables) (blk : BasicBlock) (TermCont : Thread (BasicMem T) → IProp GF)
    (hTerm : ∀ callers' fr' up',
      fr'.func.blocks.get fr'.next_block = some blk →
      (fr'.next_stmt == blk.statements.len) = true →
      TermCont { stack := callers' ++ [fr'], state := .Enabled, unwind_payloads := up' } ⊢@{IProp GF}
        LCfgWP κ γt γf TermPost tid F exits
          { stack := callers' ++ [fr'], state := .Enabled, unwind_payloads := up' })
    {pStmts : List PolyStatement} {mStmts : List Statement}
    (hstmts : ListRel (StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv) pStmts mStmts) :
    ∀ (pref : List Statement) (callers : SpecList (StackFrame (BasicMem T)))
      (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      blk.statements = pref ++ mStmts →
      fr.func.blocks.get fr.next_block = some blk →
      fr.next_stmt = Int.ofNat pref.length →
      PolyStmtsWP κ γt γf TermPost tid F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        pStmts mStmts TermCont ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  induction hstmts with
  | nil =>
    intro pref callers fr up hsplit hbb hidx
    unfold PolyStmtsWP
    have hlen : (fr.next_stmt == blk.statements.len) = true := by
      rw [hidx, hsplit]; exact specList_len_append_nil pref
    exact hTerm callers fr up hbb hlen
  | @cons pStmt mStmt pRest mRest _ hrest ih =>
    intro pref callers fr up hsplit hbb hidx
    unfold PolyStmtsWP
    have hne : (fr.next_stmt == blk.statements.len) = false := by
      rw [hidx, hsplit]; exact specList_len_append_cons pref mStmt mRest
    have hstmt_at : blk.statements.indexAtM fr.next_stmt = .ret mStmt := by
      rw [hidx, hsplit]; exact specList_indexAtM_append_cons pref mStmt mRest
    refine (BI.later_mono ?_).trans
      (LCfgWP_stmt κ γt γf TermPost tid exits callers fr up blk mStmt hbb hne hstmt_at)
    iintro Hstmt
    iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hstmt
    iintro %th1 ⟨%callers1, %fr1, %callers0, %fr0,
      %⟨hstk0, hstk1, hst1, hfn1, hnb1, hns1⟩, Hcont⟩
    have hfr0 : fr0 = fr := by
      have := congrArg List.reverse hstk0
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.cons.injEq] at this
      exact this.1.symm
    subst hfr0
    iexists callers1, fr1
    isplitr; · ipureintro; exact ⟨hstk1, hst1⟩
    have hsplit' : blk.statements = (pref ++ [mStmt]) ++ mRest := by
      simpa [List.append_assoc] using hsplit
    have hbb' : fr1.func.blocks.get fr1.next_block = some blk := by
      rw [hfn1, hnb1]; exact hbb
    have hns1' : fr1.next_stmt + 1 = Int.ofNat (pref ++ [mStmt]).length := by
      rw [hns1, hidx]; simp [List.length_append]
    rcases th1 with ⟨stk1, st1, up1⟩
    simp only at hst1
    subst hst1
    iapply (ih (pref ++ [mStmt]) callers1 { fr1 with next_stmt := fr1.next_stmt + 1 }
      up1 hsplit' hbb' hns1')
    iexact Hcont

/-- Full `BlockInst` step rule in `LCfgWP`: given a `BlockInst` witness relating a polymorphic
    block `pbb` to `bb` (at `fn.blocks.get ⟨mkName bid⟩ = some bb`), executes all monomorphic
    statements in `bb.statements` via `MonoStmtsWP` (supporting arbitrary `StmtListInst` witnesses,
    including kept or skipped `.Validate (.Local lid) false` statements) and hands the end-of-block
    state (with `bb.terminator` related to `pbb.terminator` by `blk_inst.term_ok` and
    `(fr'.next_stmt == bb.statements.len) = true`) to `TermCont` (which is discharged by any
    `lcfg_termInst_*` rule). -/
theorem lcfg_blockInst_step
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (tbl : MonoTables) (fnLocals : SpecMap LocalName Ty) (pbb : PolyBasicBlock) (bb : BasicBlock)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk_inst : BlockInst T pc.bundle pc.env.prog tbl κ.monoEnv fnLocals pbb bb)
    (hbb : fr.func.blocks.get fr.next_block = some bb)
    (hzero : fr.next_stmt = 0)
    (TermCont : Thread (BasicMem T) → IProp GF)
    (hTerm : ∀ callers' fr' up',
      fr'.func.blocks.get fr'.next_block = some bb →
      (fr'.next_stmt == bb.statements.len) = true →
      TermInst T pc.bundle pc.env.prog tbl κ.monoEnv pbb.terminator bb.terminator →
      TermCont { stack := callers' ++ [fr'], state := .Enabled, unwind_payloads := up' } ⊢@{IProp GF}
        LCfgWP κ γt γf TermPost tid F exits
          { stack := callers' ++ [fr'], state := .Enabled, unwind_payloads := up' }) :
    MonoStmtsWP κ γt γf TermPost tid F
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      bb.statements TermCont ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  lcfg_monoStmtsWP_sound κ γt γf TermPost tid exits bb TermCont
    (fun callers' fr' up' hbb' hlen' => hTerm callers' fr' up' hbb' hlen' blk_inst.term_ok)
    bb.statements [] callers fr up rfl hbb (by simpa using hzero)

end PolyTermAndBlockRules

end LLBC
