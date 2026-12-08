/-
  Instantiation-Parametric Frame & Update Layer (`LLBC/Frame.lean`).

  Implements:
  - Section 1: Detached Loan Tokens (`loanMutTok`, `loanShrTok`, `loanMutAppTok`, `loanShrAppTok`)
      & Frame Cell Ownership (`stackPlace`, `ownValNoAddrOpt`, `locCells`, `ownFrameCells`,
      `LLBCFrame`, `LLBCState`, `locOwn`, `locOwnQ`, and lifecycle lemmas).
  - Section 2: Two-Mask `LUpd` Modality (`LUpd`, `LUpd1`) & Full Combinator Suite
      (monadic laws, mask/NaPool framing, `NaCInv.acc`, `CancelableInvariant.acc`, `inv_acc`).
  - Section 3: Frame Slot Operations in `LUpd` (lookup, access, update, register, unregister
      for both `.alloc` stack slots and `.anon` ghost slots).
-/
import Proofs.LLBC.ValOwnFix
import Proofs.LLBC.LivePlaceWP

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly

/-! ## Section 1: Detached Loan Tokens & Frame Cell Ownership -/

section DetachedLoans

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Detached mutable loan token at syntactic `TyApp` `t`. -/
noncomputable def loanMutAppTok (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (ℓ : Loan) (t : TyApp) (v : LLBCVal) : IProp GF :=
  iprop(∃ p : MrPlace, (ℓ ↦addr p) ∗ (evalTyAppPreds κ t).ownPlace γt p v)

/-- Detached shared loan token at syntactic `TyApp` `t` and fraction `q`. -/
noncomputable def loanShrAppTok (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (q : Qp) (ℓ : Loan) (t : TyApp) (v : LLBCVal) : IProp GF :=
  iprop(∃ p : MrPlace, (ℓ ↦addr p) ∗ (evalTyAppPreds κ t).shrPlace γt q p v)

/-- Detached mutable loan token at polymorphic type `pty`. -/
noncomputable def loanMutTok (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (ℓ : Loan) (pty : PolyTyId) (v : LLBCVal) : IProp GF :=
  iprop(∃ p : MrPlace, (ℓ ↦addr p) ∗ ownValPlace κ γt p pty v)

/-- Detached shared loan token at polymorphic type `pty` and fraction `q`. -/
noncomputable def loanShrTok (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (q : Qp) (ℓ : Loan) (pty : PolyTyId) (v : LLBCVal) : IProp GF :=
  iprop(∃ p : MrPlace, (ℓ ↦addr p) ∗ shrValPlace κ γt q p pty v)

scoped notation:50 ℓ:50 " ↦mut[" κ ", " γt ", " pty "] " v:50 =>
  loanMutTok κ γt ℓ pty v

scoped notation:50 ℓ:50 " ↦shr[" κ ", " γt ", " q ", " pty "] " v:50 =>
  loanShrTok κ γt q ℓ pty v

theorem loanMutTok_eq_app (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (ℓ : Loan) (pty : PolyTyId) (v : LLBCVal) :
    loanMutTok κ γt ℓ pty v = loanMutAppTok κ γt ℓ (TyApp.ofPoly κ pty) v :=
  rfl

theorem loanShrTok_eq_app (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (q : Qp) (ℓ : Loan) (pty : PolyTyId) (v : LLBCVal) :
    loanShrTok κ γt q ℓ pty v = loanShrAppTok κ γt q ℓ (TyApp.ofPoly κ pty) v :=
  rfl

/-- Extract persistent `ℓ ↦addr p` from `loanMutAppTok` while retaining the token. -/
theorem loanMutAppTok_addr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (ℓ : Loan) (t : TyApp) (v : LLBCVal) :
    loanMutAppTok κ γt ℓ t v ⊢@{IProp GF}
      ∃ p : MrPlace, (ℓ ↦addr p) ∗ loanMutAppTok κ γt ℓ t v := by
  unfold loanMutAppTok
  iintro ⟨%p, #Hp, Hown⟩
  iexists p
  isplitr
  · iexact Hp
  · iexists p; iframe Hp Hown

/-- Extract persistent `ℓ ↦addr p` from `loanShrAppTok` while retaining the token. -/
theorem loanShrAppTok_addr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (q : Qp) (ℓ : Loan) (t : TyApp) (v : LLBCVal) :
    loanShrAppTok κ γt q ℓ t v ⊢@{IProp GF}
      ∃ p : MrPlace, (ℓ ↦addr p) ∗ loanShrAppTok κ γt q ℓ t v := by
  unfold loanShrAppTok
  iintro ⟨%p, #Hp, Hshr⟩
  iexists p
  isplitr
  · iexact Hp
  · iexists p; iframe Hp Hshr

/-- Extract persistent `ℓ ↦addr p` from `loanMutTok` while retaining the token. -/
theorem loanMutTok_addr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (ℓ : Loan) (pty : PolyTyId) (v : LLBCVal) :
    loanMutTok κ γt ℓ pty v ⊢@{IProp GF}
      ∃ p : MrPlace, (ℓ ↦addr p) ∗ loanMutTok κ γt ℓ pty v :=
  loanMutAppTok_addr κ γt ℓ (TyApp.ofPoly κ pty) v

/-- Extract persistent `ℓ ↦addr p` from `loanShrTok` while retaining the token. -/
theorem loanShrTok_addr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (q : Qp) (ℓ : Loan) (pty : PolyTyId) (v : LLBCVal) :
    loanShrTok κ γt q ℓ pty v ⊢@{IProp GF}
      ∃ p : MrPlace, (ℓ ↦addr p) ∗ loanShrTok κ γt q ℓ pty v :=
  loanShrAppTok_addr κ γt q ℓ (TyApp.ofPoly κ pty) v

/-- Pin `loanMutAppTok` at a known place `p` using `loanAddrTok_agree`. -/
theorem loanMutAppTok_at_place (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ : Loan} {p : MrPlace} {t : TyApp} {v : LLBCVal} :
    ⊢@{IProp GF} (ℓ ↦addr p) -∗ loanMutAppTok κ γt ℓ t v -∗
      (evalTyAppPreds κ t).ownPlace γt p v := by
  unfold loanMutAppTok
  iintro #Hp ⟨%p', #Hp', Hown⟩
  icases (loanAddrTok_agree_wand (GF := GF)) $$ Hp Hp' with %heq
  subst p'
  iexact Hown

/-- Pin `loanShrAppTok` at a known place `p` using `loanAddrTok_agree`. -/
theorem loanShrAppTok_at_place (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {q : Qp} {ℓ : Loan} {p : MrPlace} {t : TyApp} {v : LLBCVal} :
    ⊢@{IProp GF} (ℓ ↦addr p) -∗ loanShrAppTok κ γt q ℓ t v -∗
      (evalTyAppPreds κ t).shrPlace γt q p v := by
  unfold loanShrAppTok
  iintro #Hp ⟨%p', #Hp', Hshr⟩
  icases (loanAddrTok_agree_wand (GF := GF)) $$ Hp Hp' with %heq
  subst p'
  iexact Hshr

/-- Pin `loanMutTok` at a known place `p` using `loanAddrTok_agree`. -/
theorem loanMutTok_at_place (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ : Loan} {p : MrPlace} {pty : PolyTyId} {v : LLBCVal} :
    ⊢@{IProp GF} (ℓ ↦addr p) -∗ loanMutTok κ γt ℓ pty v -∗
      ownValPlace κ γt p pty v :=
  loanMutAppTok_at_place κ γt

/-- Pin `loanShrTok` at a known place `p` using `loanAddrTok_agree`. -/
theorem loanShrTok_at_place (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {q : Qp} {ℓ : Loan} {p : MrPlace} {pty : PolyTyId} {v : LLBCVal} :
    ⊢@{IProp GF} (ℓ ↦addr p) -∗ loanShrTok κ γt q ℓ pty v -∗
      shrValPlace κ γt q p pty v :=
  loanShrAppTok_at_place κ γt

/-- Package place ownership with `ℓ ↦addr p` into `loanMutAppTok`. -/
theorem loanMutAppTok_of_place (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ : Loan} {p : MrPlace} {t : TyApp} {v : LLBCVal} :
    ⊢@{IProp GF} (ℓ ↦addr p) -∗ (evalTyAppPreds κ t).ownPlace γt p v -∗
      loanMutAppTok κ γt ℓ t v := by
  unfold loanMutAppTok
  iintro #Hp Hown
  iexists p
  iframe Hp Hown

/-- Package shared place ownership with `ℓ ↦addr p` into `loanShrAppTok`. -/
theorem loanShrAppTok_of_place (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {q : Qp} {ℓ : Loan} {p : MrPlace} {t : TyApp} {v : LLBCVal} :
    ⊢@{IProp GF} (ℓ ↦addr p) -∗ (evalTyAppPreds κ t).shrPlace γt q p v -∗
      loanShrAppTok κ γt q ℓ t v := by
  unfold loanShrAppTok
  iintro #Hp Hshr
  iexists p
  iframe Hp Hshr

/-- Package place ownership with `ℓ ↦addr p` into `loanMutTok`. -/
theorem loanMutTok_of_place (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ : Loan} {p : MrPlace} {pty : PolyTyId} {v : LLBCVal} :
    ⊢@{IProp GF} (ℓ ↦addr p) -∗ ownValPlace κ γt p pty v -∗
      loanMutTok κ γt ℓ pty v :=
  loanMutAppTok_of_place κ γt

/-- Package shared place ownership with `ℓ ↦addr p` into `loanShrTok`. -/
theorem loanShrTok_of_place (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {q : Qp} {ℓ : Loan} {p : MrPlace} {pty : PolyTyId} {v : LLBCVal} :
    ⊢@{IProp GF} (ℓ ↦addr p) -∗ shrValPlace κ γt q p pty v -∗
      loanShrTok κ γt q ℓ pty v :=
  loanShrAppTok_of_place κ γt

end DetachedLoans

section FrameCellsAndState

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Canonical wide place at offset 0 of stack allocation `id` with base address `baseAddr`. -/
def stackPlace (id : AllocId) (baseAddr : Address) : MrPlace :=
  { ptr := ({ addr := baseAddr, provenance := some (id, ()) } : MrThinPtr).widen none
    aligned := true }

theorem stackPlace_eq (id : AllocId) (baseAddr : Address) :
    stackPlace id baseAddr = ⟨⟨⟨baseAddr, some (id, ())⟩, .none⟩, true⟩ :=
  rfl

/-- Address-free ownership allowing `.bot` (`emp`) for uninitialized anonymous ghost slots. -/
noncomputable def ownValNoAddrOpt (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (pty : PolyTyId) (v : LLBCVal) : IProp GF :=
  match v with
  | .bot => iprop(emp)
  | _ => ownValNoAddr κ γt pty v

@[simp]
theorem ownValNoAddrOpt_bot (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (pty : PolyTyId) :
    ownValNoAddrOpt κ γt pty .bot = iprop(emp) :=
  rfl

/-- Per-slot ownership predicate for runtime location `loc` storing `slot : GhostSlotVal`. -/
noncomputable def locCells (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (loc : RtLoc) (slot : GhostSlotVal) : IProp GF :=
  match loc with
  | .alloc id =>
    iprop(∃ (baseAddr : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
      ⌜κ.resolvePoly? slot.pty false 64 = .ok rty ∧
        rty.ty.layout? T = some (.Sized sz al)⌝ ∗
      stackSlotTok T id .Stack baseAddr sz al ∗
      ownValPlace κ γt (stackPlace id baseAddr) slot.pty slot.val)
  | .anon _ => ownValNoAddrOpt κ γt slot.pty slot.val

@[simp]
theorem locCells_anon (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (u : Unnamed) (slot : GhostSlotVal) :
    locCells κ γt (.anon u) slot = ownValNoAddrOpt κ γt slot.pty slot.val :=
  rfl

/-- Ownership of all slots in frame ghost map `Ω`. -/
noncomputable def ownFrameCells (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (Ω : RtLocMap GhostSlotVal) : IProp GF :=
  iprop([∗map] loc ↦ slot ∈ Ω, locCells κ γt loc slot)

theorem ownFrameCells_empty (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) :
    ownFrameCells κ γt (∅ : RtLocMap GhostSlotVal) ⊣⊢@{IProp GF} iprop(emp) :=
  BigSepM.bigSepM_empty

theorem ownFrameCells_insert (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {Ω : RtLocMap GhostSlotVal} {loc : RtLoc} {slot : GhostSlotVal}
    (hnone : Iris.Std.get? Ω loc = none) :
    ownFrameCells κ γt (Iris.Std.insert Ω loc slot) ⊣⊢@{IProp GF}
      iprop(locCells κ γt loc slot ∗ ownFrameCells κ γt Ω) :=
  BigSepM.bigSepM_insert hnone

theorem ownFrameCells_insert_delete (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {Ω : RtLocMap GhostSlotVal} {loc : RtLoc} {slot : GhostSlotVal} :
    ownFrameCells κ γt (Iris.Std.insert Ω loc slot) ⊣⊢@{IProp GF}
      iprop(locCells κ γt loc slot ∗ ownFrameCells κ γt (Iris.Std.delete Ω loc)) :=
  BigSepM.bigSepM_insert_delete

theorem ownFrameCells_delete (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {Ω : RtLocMap GhostSlotVal} {loc : RtLoc} {slot : GhostSlotVal}
    (hsome : Iris.Std.get? Ω loc = some slot) :
    ownFrameCells κ γt Ω ⊣⊢@{IProp GF}
      iprop(locCells κ γt loc slot ∗ ownFrameCells κ γt (Iris.Std.delete Ω loc)) :=
  BigSepM.bigSepM_delete hsome

theorem ownFrameCells_lookup_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {Ω : RtLocMap GhostSlotVal} {loc : RtLoc} {slot : GhostSlotVal}
    (hsome : Iris.Std.get? Ω loc = some slot) :
    ownFrameCells κ γt Ω ⊣⊢@{IProp GF}
      iprop(locCells κ γt loc slot ∗ (locCells κ γt loc slot -∗ ownFrameCells κ γt Ω)) :=
  BigSepM.bigSepM_lookup_acc hsome

theorem ownFrameCells_update (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {Ω : RtLocMap GhostSlotVal} {loc : RtLoc} {slot : GhostSlotVal}
    (hsome : Iris.Std.get? Ω loc = some slot) :
    ownFrameCells κ γt Ω ⊢@{IProp GF}
      iprop(locCells κ γt loc slot ∗
        (∀ slot' : GhostSlotVal, locCells κ γt loc slot' -∗
          ownFrameCells κ γt (Iris.Std.insert Ω loc slot'))) :=
  BigSepM.bigSepM_insert_acc hsome

/-- Per-frame LLBC state invariant (`frameMapAuth γf Ω ∗ ownFrameCells κ γt Ω`), cleanly
    decoupled from the thread-wide non-atomic invariant pool `NaPool γt F`. -/
noncomputable def LLBCFrame (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) :
    IProp GF :=
  iprop(∃ Ω : RtLocMap GhostSlotVal, frameMapAuth γf Ω ∗ ownFrameCells κ γt Ω)

/-- Combined per-frame LLBC state and thread-wide non-atomic invariant pool permission. -/
noncomputable def LLBCState (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (F : CoPset := ⊤) : IProp GF :=
  iprop(LLBCFrame κ γt γf ∗ NaPool γt F)

/-- Exclusive slot ownership token for location `loc` in frame `γf`. -/
def locOwn (γf : GName) (loc : RtLoc) (pty : PolyTyId) (v : LLBCVal) : IProp GF :=
  frameMapFrag γf loc (.own 1) ⟨pty, v⟩

/-- Fractional/discardable slot ownership token for location `loc` in frame `γf`. -/
def locOwnQ (γf : GName) (loc : RtLoc) (dq : DFrac) (pty : PolyTyId) (v : LLBCVal) : IProp GF :=
  frameMapFrag γf loc dq ⟨pty, v⟩

theorem locOwn_eq_locOwnQ (γf : GName) (loc : RtLoc) (pty : PolyTyId) (v : LLBCVal) :
    locOwn (GF := GF) γf loc pty v = locOwnQ (GF := GF) γf loc (.own 1) pty v :=
  rfl

instance instTimelessLocOwn (γf : GName) (loc : RtLoc) (pty : PolyTyId) (v : LLBCVal) :
    Timeless (PROP := IProp GF) (locOwn γf loc pty v) := by
  unfold locOwn; infer_instance

instance instTimelessLocOwnQ (γf : GName) (loc : RtLoc) (dq : DFrac) (pty : PolyTyId)
    (v : LLBCVal) :
    Timeless (PROP := IProp GF) (locOwnQ γf loc dq pty v) := by
  unfold locOwnQ; infer_instance

instance instPersistentLocOwnQDiscard (γf : GName) (loc : RtLoc) (pty : PolyTyId)
    (v : LLBCVal) :
    Persistent (PROP := IProp GF) (locOwnQ γf loc .discard pty v) := by
  unfold locOwnQ; infer_instance

theorem locOwnQ_agree {γf : GName} {loc : RtLoc} {dq1 dq2 : DFrac}
    {pty1 pty2 : PolyTyId} {v1 v2 : LLBCVal} :
    ⊢@{IProp GF} locOwnQ γf loc dq1 pty1 v1 -∗ locOwnQ γf loc dq2 pty2 v2 -∗
      ⌜pty1 = pty2 ∧ v1 = v2⌝ := by
  unfold locOwnQ
  iintro H1 H2
  icases frameMap_frag_agree $$ H1 H2 with %heq
  ipureintro
  cases heq
  exact ⟨rfl, rfl⟩

theorem locOwn_agree {γf : GName} {loc : RtLoc} {pty1 pty2 : PolyTyId} {v1 v2 : LLBCVal} :
    ⊢@{IProp GF} locOwn γf loc pty1 v1 -∗ locOwn γf loc pty2 v2 -∗
      ⌜pty1 = pty2 ∧ v1 = v2⌝ :=
  locOwnQ_agree

theorem locOwnQ_split {γf : GName} {loc : RtLoc} {q1 q2 : Qp} {pty : PolyTyId} {v : LLBCVal} :
    locOwnQ (GF := GF) γf loc (.own (q1 + q2)) pty v ⊣⊢@{IProp GF}
      locOwnQ γf loc (.own q1) pty v ∗ locOwnQ γf loc (.own q2) pty v :=
  frameMap_frag_split

theorem locOwnQ_combine {γf : GName} {loc : RtLoc} {dq1 dq2 : DFrac}
    {pty1 pty2 : PolyTyId} {v1 v2 : LLBCVal} :
    ⊢@{IProp GF} locOwnQ γf loc dq1 pty1 v1 -∗ locOwnQ γf loc dq2 pty2 v2 -∗
      locOwnQ γf loc (dq1 • dq2) pty1 v1 ∗ ⌜pty1 = pty2 ∧ v1 = v2⌝ := by
  unfold locOwnQ
  iintro H1 H2
  icases frameMap_frag_combine $$ H1 H2 with ⟨Hc, %heq⟩
  cases heq
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

/-- Allocate an empty `LLBCFrame κ γt γf`. -/
theorem LLBCFrame.alloc_empty (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) :
    ⊢@{IProp GF} |==> ∃ γf : GName, LLBCFrame κ γt γf := by
  imod (frameMap_alloc (GF := GF)) with ⟨%γf, Hauth⟩
  imodintro
  iexists γf
  unfold LLBCFrame
  iexists (∅ : RtLocMap GhostSlotVal)
  iframe Hauth
  iapply (ownFrameCells_empty κ γt).mpr
  itrivial

/-- Frame a caller's `LLBCFrame` unchanged across any callee update operating on `NaPool γt`. -/
theorem LLBCFrame.frame_across_call (κ_caller : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {γf_caller : GName}
    {E₁ E₂ F₁ F₂ : CoPset} {P : IProp GF} :
    LLBCFrame κ_caller γt γf_caller -∗
    (NaPool γt F₁ -∗ |={E₁, E₂}=> (NaPool γt F₂ ∗ P)) -∗
    (NaPool γt F₁ -∗ |={E₁, E₂}=> (LLBCFrame κ_caller γt γf_caller ∗ NaPool γt F₂ ∗ P)) := by
  iintro Hcaller Hcall Hpool
  ihave Hupd := Hcall $$ Hpool
  iapply (BIFUpdate.mono (E1 := E₁) (E2 := E₂)
    (P := iprop(LLBCFrame κ_caller γt γf_caller ∗ (NaPool γt F₂ ∗ P)))
    (Q := iprop(LLBCFrame κ_caller γt γf_caller ∗ NaPool γt F₂ ∗ P)))
  · iintro ⟨Hcaller', Hpool', HP⟩; iframe Hcaller' Hpool' HP
  · iapply fupd_frame_left; iframe Hcaller Hupd

/-- Allocate a fresh callee `LLBCFrame κ_callee γt γf_callee`, run a callee update against
    `NaPool γt`, and restore the caller's `LLBCFrame κ_caller γt γf_caller` unchanged. -/
theorem LLBCFrame.with_callee_frame (κ_caller : InstCtx T GF pc sem)
    {sem_callee : SemCtx T GF pc} (κ_callee : InstCtx T GF pc sem_callee)
    {γt : LLBCThreadId} {γf_caller : GName}
    {E₁ E₂ F₁ F₂ : CoPset} {P : IProp GF} :
    LLBCFrame κ_caller γt γf_caller -∗
    NaPool γt F₁ -∗
    (∀ γf_callee : GName, LLBCFrame κ_callee γt γf_callee -∗ NaPool γt F₁ -∗
      |={E₁, E₂}=> (LLBCFrame κ_callee γt γf_callee ∗ NaPool γt F₂ ∗ P)) -∗
    |={E₁, E₂}=> (LLBCFrame κ_caller γt γf_caller ∗ NaPool γt F₂ ∗ P) := by
  iintro Hcaller Hpool Hcallee
  imod (LLBCFrame.alloc_empty κ_callee γt) with ⟨%γf_callee, Hcf⟩
  imod Hcallee $$ %γf_callee Hcf Hpool with ⟨_, Hpool', HP⟩
  imodintro
  iframe Hcaller Hpool' HP

/-- Extract `getPolyTy?` witness from successful `κ.resolvePoly?` at positive fuel. -/
theorem getPolyTy?_of_resolvePoly? (κ : InstCtx T GF pc sem) {pty : PolyTyId} {allowPo : Bool}
    {fuel : Nat} {rty : ResolvedTy}
    (h : κ.resolvePoly? pty allowPo (fuel + 1) = .ok rty) :
    ∃ ptyDef, getPolyTy? pc.bundle pty = .ok ptyDef := by
  unfold InstCtx.resolvePoly? MiniRust.Poly.resolvePoly? at h
  cases hgp : getPolyTy? pc.bundle pty with
  | error _ => simp [hgp, bind, Except.bind] at h
  | ok ptyDef => exact ⟨ptyDef, rfl⟩

/-- Constructively compute a fresh `Unnamed` ghost slot ID outside `Ω`. -/
def nextAnonId (Ω : RtLocMap GhostSlotVal) : Unnamed :=
  Ω.toList.foldl
    (fun acc kv => match kv.1 with | .anon u => max acc (u + 1) | .alloc _ => acc) 0

private theorem le_foldl_nextAnonId (l : List (RtLoc × GhostSlotVal)) (acc : Unnamed) :
    acc ≤ l.foldl
      (fun a kv => match kv.1 with | .anon u => max a (u + 1) | .alloc _ => a) acc := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons kv tl ih =>
    simp only [List.foldl_cons]
    refine Nat.le_trans ?_ (ih _)
    cases kv.1 with
    | alloc _ => exact Nat.le_refl acc
    | anon u => exact Nat.le_max_left acc (u + 1)

private theorem lt_foldl_nextAnonId_of_mem {l : List (RtLoc × GhostSlotVal)} {acc : Unnamed}
    {u : Unnamed} {slot : GhostSlotVal} (hmem : (RtLoc.anon u, slot) ∈ l) :
    u < l.foldl
      (fun a kv => match kv.1 with | .anon u => max a (u + 1) | .alloc _ => a) acc := by
  induction l generalizing acc with
  | nil => cases hmem
  | cons kv tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self u) (Nat.le_max_right acc (u + 1)))
        (le_foldl_nextAnonId tl _)
    · exact ih htl

theorem get?_nextAnonId_none (Ω : RtLocMap GhostSlotVal) :
    Iris.Std.get? Ω (.anon (nextAnonId Ω)) = none := by
  cases h : Iris.Std.get? Ω (.anon (nextAnonId Ω)) with
  | none => rfl
  | some slot =>
    have hmem :=
      (LawfulFiniteMap.toList_get (m := Ω) (k := .anon (nextAnonId Ω)) (v := slot)).mpr h
    exact absurd (lt_foldl_nextAnonId_of_mem hmem) (Nat.lt_irrefl _)

/-- Register a freshly allocated stack slot `.alloc id` into `LLBCFrame` given an exclusivity
    witness proving `locCells κ γt (.alloc id) slot` cannot coexist with `R`. -/
theorem LLBCFrame.register_stack_slot_of_loc_excl (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    {id : AllocId} {baseAddr : Address} {sz : Size} {al : Align}
    {pty : PolyTyId} {rty : ResolvedTy} {R : IProp GF}
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hexcl : ∀ slot : GhostSlotVal,
      locCells κ γt (.alloc id) slot ∗ R ⊢@{IProp GF} False) :
    ⊢@{IProp GF} R -∗
      stackSlotTok T id .Stack baseAddr sz al -∗
      live_place_pts_uninit T pc.env (stackPlace id baseAddr) (.own 1) rty.ty -∗
      LLBCFrame κ γt γf ==∗
        LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf (.alloc id) pty .bot := by
  obtain ⟨ptyDef, hgp⟩ := getPolyTy?_of_resolvePoly? κ hres
  unfold LLBCFrame
  iintro HR Htok Huninit ⟨%Ω, Hauth, Hcells⟩
  cases hget : Iris.Std.get? Ω (.alloc id) with
  | none =>
    imod frameMap_insert (.alloc id) ⟨pty, .bot⟩ hget $$ Hauth with ⟨Hauth', Hfrag⟩
    imodintro
    isplitl [Hauth' Hcells Htok Huninit]
    · iexists (Iris.Std.insert Ω (.alloc id) ⟨pty, .bot⟩)
      iframe Hauth'
      iapply (ownFrameCells_insert κ γt hget).mpr
      isplitr [Hcells]
      · unfold locCells
        iexists baseAddr, sz, al, rty
        isplitr; · ipureintro; exact ⟨hres, hlay⟩
        isplitl [Htok]; · iexact Htok
        rw [ownValPlace_bot κ hres hgp γt (stackPlace id baseAddr)]
        iexact Huninit
      · iexact Hcells
    · unfold locOwn; iexact Hfrag
  | some slot =>
    icases (ownFrameCells_delete κ γt hget).mp $$ Hcells with ⟨Hslot, _⟩
    iexfalso
    iapply hexcl slot
    iframe Hslot HR

/-- Register a freshly allocated stack slot `.alloc id` into `LLBCFrame` given an exclusivity
    witness over `locCells` and the incoming `stackSlotTok ∗ live_place_pts_uninit`. -/
theorem LLBCFrame.register_stack_slot_of_excl (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    {id : AllocId} {baseAddr : Address} {sz : Size} {al : Align}
    {pty : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hexcl : ∀ slot : GhostSlotVal,
      locCells κ γt (.alloc id) slot ∗
      stackSlotTok T id .Stack baseAddr sz al ∗
      live_place_pts_uninit T pc.env (stackPlace id baseAddr) (.own 1) rty.ty ⊢@{IProp GF} False) :
    ⊢@{IProp GF}
      stackSlotTok T id .Stack baseAddr sz al -∗
      live_place_pts_uninit T pc.env (stackPlace id baseAddr) (.own 1) rty.ty -∗
      LLBCFrame κ γt γf ==∗
        LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf (.alloc id) pty .bot := by
  obtain ⟨ptyDef, hgp⟩ := getPolyTy?_of_resolvePoly? κ hres
  unfold LLBCFrame
  iintro Htok Huninit ⟨%Ω, Hauth, Hcells⟩
  cases hget : Iris.Std.get? Ω (.alloc id) with
  | none =>
    imod frameMap_insert (.alloc id) ⟨pty, .bot⟩ hget $$ Hauth with ⟨Hauth', Hfrag⟩
    imodintro
    isplitl [Hauth' Hcells Htok Huninit]
    · iexists (Iris.Std.insert Ω (.alloc id) ⟨pty, .bot⟩)
      iframe Hauth'
      iapply (ownFrameCells_insert κ γt hget).mpr
      isplitr [Hcells]
      · unfold locCells
        iexists baseAddr, sz, al, rty
        isplitr; · ipureintro; exact ⟨hres, hlay⟩
        isplitl [Htok]; · iexact Htok
        rw [ownValPlace_bot κ hres hgp γt (stackPlace id baseAddr)]
        iexact Huninit
      · iexact Hcells
    · unfold locOwn; iexact Hfrag
  | some slot =>
    icases (ownFrameCells_delete κ γt hget).mp $$ Hcells with ⟨Hslot, _⟩
    iexfalso
    iapply hexcl slot
    iframe Hslot Htok Huninit

/-- Register a freshly allocated stack slot `.alloc id` into `LLBCFrame` using an `alloc_info`
    contradiction witness `P`. -/
theorem LLBCFrame.register_stack_slot_of_info_excl (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    {id : AllocId} {baseAddr : Address} {sz : Size} {al : Align}
    {pty : PolyTyId} {rty : ResolvedTy} {P : IProp GF}
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hexcl : ∀ ba' sz' al', alloc_info (T := T) id .Stack ba' sz' al' ∗ P ⊢@{IProp GF} False) :
    ⊢@{IProp GF} P -∗
      stackSlotTok T id .Stack baseAddr sz al -∗
      live_place_pts_uninit T pc.env (stackPlace id baseAddr) (.own 1) rty.ty -∗
      LLBCFrame κ γt γf ==∗
        LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf (.alloc id) pty .bot := by
  refine LLBCFrame.register_stack_slot_of_loc_excl κ γt γf hres hlay ?_
  intro slot
  unfold locCells stackSlotTok
  iintro ⟨⟨%ba', %sz', %al', %rty', _, ⟨#Hinfo', _⟩, _⟩, HP⟩
  iapply (hexcl ba' sz' al')
  iframe Hinfo' HP

/-- Zero-assumption stack-slot registration for ZST allocations (`sz.bytesNat = 0`), where
    `stackSlotTok` permanently owns `alloc_alive id .Stack sz (.own 1)`. -/
theorem LLBCFrame.register_stack_slot_zst (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    {id : AllocId} {baseAddr : Address} {sz : Size} {al : Align}
    {pty : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hz : sz.bytesNat = 0) :
    ⊢@{IProp GF}
      stackSlotTok T id .Stack baseAddr sz al -∗
      live_place_pts_uninit T pc.env (stackPlace id baseAddr) (.own 1) rty.ty -∗
      LLBCFrame κ γt γf ==∗
        LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf (.alloc id) pty .bot := by
  refine LLBCFrame.register_stack_slot_of_excl κ γt γf hres hlay ?_
  intro slot
  unfold locCells stackSlotTok
  iintro ⟨⟨%ba', %sz', %al', %rty', _, ⟨#Hinfo', Hal'⟩, _⟩, ⟨#Hinfo, Hal⟩, _⟩
  icases alloc_info_agree (T := T) id .Stack .Stack ba' baseAddr sz' sz al' al $$
    Hinfo' Hinfo with ⟨_, %hba, %hsz, _⟩
  subst hsz
  simp only [hz, ↓reduceIte]
  icombine Hal' Hal gives %hv
  ipureintro
  have hlt : (1 : Qp).val < 1 := DFrac.valid_own_op hv
  exact (by decide : ¬ ((1 : Rat) < 1)) hlt

/-- Extract all allocated stack IDs `.alloc id` present in `Ω`. -/
def allocIdsOf (Ω : RtLocMap GhostSlotVal) : List AllocId :=
  Ω.toList.filterMap fun (k, _) => match k with | .alloc id => some id | .anon _ => none

/-- If `id ∉ allocIdsOf Ω`, then `.alloc id` is absent from `Ω`. -/
theorem allocIdsOf_not_mem_get_none (Ω : RtLocMap GhostSlotVal) (id : AllocId)
    (h : id ∉ allocIdsOf Ω) :
    Iris.Std.get? Ω (.alloc id) = none := by
  cases hget : Iris.Std.get? Ω (.alloc id) with
  | none => rfl
  | some slot =>
    have hmem : (RtLoc.alloc id, slot) ∈ Ω.toList :=
      (LawfulFiniteMap.toList_get (m := Ω) (k := .alloc id) (v := slot)).mpr hget
    have hmem' : id ∈ allocIdsOf Ω :=
      List.mem_filterMap.mpr ⟨(RtLoc.alloc id, slot), hmem, rfl⟩
    exact absurd hmem' h

private theorem locCells_extract_alloc_info (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (kv : RtLoc × GhostSlotVal) :
    locCells κ γt kv.1 kv.2 ⊢@{IProp GF}
      locCells κ γt kv.1 kv.2 ∗
        ((match kv.1 with | .alloc id => some id | .anon _ => none).elim iprop(emp)
          (fun id' => iprop(∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al'))) := by
  cases hloc : kv.1 with
  | anon u =>
    dsimp only [Option.elim]
    iintro Hcell
    iframe Hcell
  | alloc id =>
    dsimp only [Option.elim]
    unfold locCells
    iintro ⟨%ba, %sz, %al, %rty, %hmeta, Htok, Hval⟩
    icases stackSlotTok_extract_info id .Stack ba sz al $$ Htok with ⟨Htok', #Hinfo⟩
    isplitl [Htok' Hval]
    · iexists ba, sz, al, rty
      isplitr; · ipureintro; exact hmeta
      iframe Htok' Hval
    · iexists .Stack, ba, sz, al
      iexact Hinfo

/-- Extract persistent `alloc_info` witnesses for every `.alloc id'` in `Ω` while preserving
    `ownFrameCells κ γt Ω` intact. -/
theorem ownFrameCells_alloc_infos (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (Ω : RtLocMap GhostSlotVal) :
    ownFrameCells κ γt Ω ⊢@{IProp GF}
      ownFrameCells κ γt Ω ∗
        ([∗list] id' ∈ allocIdsOf Ω, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') := by
  unfold ownFrameCells allocIdsOf
  refine BigSepM.bigSepM_toList.1.trans ?_
  refine (BigSepL.bigSepL_mono (fun {_ kv} _ => locCells_extract_alloc_info κ γt kv)).trans ?_
  refine BigSepL.bigSepL_sep_eqv.1.trans ?_
  refine sep_mono BigSepM.bigSepM_toList.2 ?_
  rw [BigSepL.bigSepL_filterMap]
  exact .rfl

/-- Unconditional fresh-ID insertion of a stack slot `.alloc id` into unpacked
    `frameMapAuth γf Ω ∗ ownFrameCells κ γt Ω` for any `v : LLBCVal`, given `id ∉ allocIdsOf Ω`. -/
theorem frame_insert_fresh_stack_slot (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (Ω : RtLocMap GhostSlotVal)
    {id : AllocId} {ba : Address} {sz : Size} {al : Align}
    {pty : PolyTyId} {rty : ResolvedTy} {v : LLBCVal}
    (hfresh : id ∉ allocIdsOf Ω)
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al)) :
    ⊢@{IProp GF}
      frameMapAuth (GF := GF) γf Ω -∗
      ownFrameCells κ γt Ω -∗
      stackSlotTok T id .Stack ba sz al -∗
      ownValPlace κ γt (stackPlace id ba) pty v ==∗
        LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf (.alloc id) pty v := by
  have hnone : Iris.Std.get? Ω (.alloc id) = none := allocIdsOf_not_mem_get_none Ω id hfresh
  iintro Hauth Hcells Htok Hval
  imod frameMap_insert (.alloc id) ⟨pty, v⟩ hnone $$ Hauth with ⟨Hauth', Hfrag⟩
  imodintro
  isplitl [Hauth' Hcells Htok Hval]
  · unfold LLBCFrame
    iexists (Iris.Std.insert Ω (.alloc id) ⟨pty, v⟩)
    iframe Hauth'
    iapply (ownFrameCells_insert κ γt hnone).mpr
    isplitr [Hcells]
    · unfold locCells
      iexists ba, sz, al, rty
      isplitr; · ipureintro; exact ⟨hres, hlay⟩
      iframe Htok Hval
    · iexact Hcells
  · unfold locOwn; iexact Hfrag

/-- Uninitialized specialization of `frame_insert_fresh_stack_slot` taking
    `live_place_pts_uninit` and producing `locOwn γf (.alloc id) pty .bot`. -/
theorem frame_insert_fresh_stack_slot_uninit (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (Ω : RtLocMap GhostSlotVal)
    {id : AllocId} {ba : Address} {sz : Size} {al : Align}
    {pty : PolyTyId} {rty : ResolvedTy}
    (hfresh : id ∉ allocIdsOf Ω)
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al)) :
    ⊢@{IProp GF}
      frameMapAuth (GF := GF) γf Ω -∗
      ownFrameCells κ γt Ω -∗
      stackSlotTok T id .Stack ba sz al -∗
      live_place_pts_uninit T pc.env (stackPlace id ba) (.own 1) rty.ty ==∗
        LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf (.alloc id) pty .bot := by
  obtain ⟨ptyDef, hgp⟩ := getPolyTy?_of_resolvePoly? κ hres
  iintro Hauth Hcells Htok Huninit
  iapply (frame_insert_fresh_stack_slot κ γt γf Ω hfresh hres hlay) $$ Hauth Hcells Htok
  rw [ownValPlace_bot κ hres hgp γt (stackPlace id ba)]
  iexact Huninit

/-- Unpack `LLBCFrame κ γt γf` together with persistent `alloc_info` witnesses for all
    currently-live `.alloc` slots in `allocIdsOf Ω`. -/
theorem LLBCFrame.alloc_infos_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) :
    LLBCFrame κ γt γf ⊢@{IProp GF}
      ∃ Ω : RtLocMap GhostSlotVal,
        ([∗list] id' ∈ allocIdsOf Ω, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ∗
        frameMapAuth (GF := GF) γf Ω ∗ ownFrameCells κ γt Ω := by
  unfold LLBCFrame
  iintro ⟨%Ω, Hauth, Hcells⟩
  icases ownFrameCells_alloc_infos κ γt Ω $$ Hcells with ⟨Hcells', #Hinfos⟩
  iexists Ω
  isplitr; · iexact Hinfos
  iframe Hauth Hcells'

/-- One-shot accessor unpacking `LLBCFrame`, exposing `alloc_info` witnesses for `allocIdsOf Ω`
    and a closing update accepting any fresh `id ∉ allocIdsOf Ω` stack slot. -/
theorem LLBCFrame.open_for_fresh_stack_slot (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) :
    LLBCFrame κ γt γf ⊢@{IProp GF}
      ∃ Ω : RtLocMap GhostSlotVal,
        ([∗list] id' ∈ allocIdsOf Ω, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ∗
        (∀ (id : AllocId) (ba : Address) (sz : Size) (al : Align)
           (pty : PolyTyId) (rty : ResolvedTy) (v : LLBCVal),
          ⌜id ∉ allocIdsOf Ω ∧ κ.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al)⌝ -∗
          stackSlotTok T id .Stack ba sz al -∗
          ownValPlace κ γt (stackPlace id ba) pty v ==∗
            LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf (.alloc id) pty v) := by
  iintro Hframe
  icases LLBCFrame.alloc_infos_acc κ γt γf $$ Hframe with ⟨%Ω, #Hinfos, Hauth, Hcells⟩
  iexists Ω
  isplitr; · iexact Hinfos
  iintro %id %ba %sz %al %pty %rty %v ⟨%hfresh, %hres, %hlay⟩ Htok Hval
  iapply (frame_insert_fresh_stack_slot κ γt γf Ω hfresh hres hlay) $$ Hauth Hcells Htok Hval

end FrameCellsAndState

/-! ## Section 2: Two-Mask `LUpd` Modality & Full Combinator Suite -/

section LUpdModality

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Two-mask LLBC frame & non-atomic pool update modality `LUpd κ γt γf E₁ E₂ F₁ F₂ P`,
    threading per-frame `LLBCFrame κ γt γf` across invariant mask `E₁ → E₂` and thread-local
    non-atomic invariant pool mask `F₁ → F₂`. -/
noncomputable def LUpd (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (E₁ E₂ F₁ F₂ : CoPset) (P : IProp GF) : IProp GF :=
  iprop(LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗ |={E₁, E₂}=> (LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ P))

/-- Single-mask shorthand `LUpd1 κ γt γf E F P`. -/
noncomputable abbrev LUpd1 (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (E F : CoPset) (P : IProp GF) : IProp GF :=
  LUpd κ γt γf E E F F P

instance LUpd_ne (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (E₁ E₂ F₁ F₂ : CoPset) : OFE.NonExpansive (LUpd κ γt γf E₁ E₂ F₁ F₂) where
  ne {_ _ _} h := by
    unfold LUpd
    refine wand_ne.ne .rfl <| wand_ne.ne .rfl ?_
    refine BIFUpdate.ne.ne ?_
    exact sep_ne.ne .rfl (sep_ne.ne .rfl h)

theorem LUpd_intro (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (E F : CoPset) (P : IProp GF) :
    P ⊢@{IProp GF} LUpd1 κ γt γf E F P := by
  unfold LUpd1 LUpd
  iintro HP Hframe Hpool
  imodintro
  iframe Hframe Hpool HP

theorem LUpd_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ F₁ F₂ : CoPset} {P Q : IProp GF} :
    ⊢@{IProp GF} (P -∗ Q) -∗ LUpd κ γt γf E₁ E₂ F₁ F₂ P -∗ LUpd κ γt γf E₁ E₂ F₁ F₂ Q := by
  unfold LUpd
  iintro Hpq Hupd Hframe Hpool
  imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', HP⟩
  imodintro
  iframe Hframe' Hpool'
  iapply Hpq $$ HP

theorem LUpd_mono' (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ F₁ F₂ : CoPset} {P Q : IProp GF} (h : P ⊢@{IProp GF} Q) :
    LUpd κ γt γf E₁ E₂ F₁ F₂ P ⊢@{IProp GF} LUpd κ γt γf E₁ E₂ F₁ F₂ Q := by
  iintro Hupd
  iapply (LUpd_mono κ γt γf) $$ [] Hupd
  iintro HP; iapply h $$ HP

theorem LUpd_bind (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ E₃ F₁ F₂ F₃ : CoPset} {P Q : IProp GF} :
    ⊢@{IProp GF} LUpd κ γt γf E₁ E₂ F₁ F₂ P -∗
      (P -∗ LUpd κ γt γf E₂ E₃ F₂ F₃ Q) -∗
      LUpd κ γt γf E₁ E₃ F₁ F₃ Q := by
  unfold LUpd
  iintro Hupd1 Hcont Hframe Hpool
  imod Hupd1 $$ Hframe Hpool with ⟨Hframe', Hpool', HP⟩
  iapply Hcont $$ HP Hframe' Hpool'

theorem LUpd_bupd (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (E F : CoPset) (P : IProp GF) :
    (|==> P) ⊢@{IProp GF} LUpd1 κ γt γf E F P := by
  unfold LUpd1 LUpd
  iintro Hb Hframe Hpool
  imod Hb with HP
  imodintro
  iframe Hframe Hpool HP

theorem LUpd_fupd (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (E₁ E₂ F : CoPset) (P : IProp GF) :
    (|={E₁, E₂}=> P) ⊢@{IProp GF} LUpd κ γt γf E₁ E₂ F F P := by
  unfold LUpd
  iintro Hf Hframe Hpool
  imod Hf with HP
  imodintro
  iframe Hframe Hpool HP

theorem LUpd_except0 (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (E₁ E₂ F₁ F₂ : CoPset) (P : IProp GF) :
    (◇ LUpd κ γt γf E₁ E₂ F₁ F₂ P) ⊢@{IProp GF} LUpd κ γt γf E₁ E₂ F₁ F₂ P := by
  unfold LUpd
  iintro Hupd Hframe Hpool
  iapply BIFUpdate.except0
  imod Hupd
  iapply Hupd $$ Hframe Hpool

theorem LUpd_mask_frame_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ E_ext F₁ F₂ : CoPset} {P : IProp GF} (hdisj : E₁ ## E_ext) :
    LUpd κ γt γf E₁ E₂ F₁ F₂ P ⊢@{IProp GF}
      LUpd κ γt γf (E₁ ∪ E_ext) (E₂ ∪ E_ext) F₁ F₂ P := by
  unfold LUpd
  iintro Hupd Hframe Hpool
  iapply (fupd_mask_frame_right hdisj)
  iapply Hupd $$ Hframe Hpool

theorem LUpd_mask_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₁' F₁ F₂ : CoPset} {P : IProp GF} (hsub : E₁ ⊆ E₁') :
    LUpd κ γt γf E₁ E₁ F₁ F₂ P ⊢@{IProp GF} LUpd κ γt γf E₁' E₁' F₁ F₂ P := by
  unfold LUpd
  iintro Hupd Hframe Hpool
  iapply (fupd_mask_mono hsub)
  iapply Hupd $$ Hframe Hpool

theorem LUpd_mask_subseteq (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ : CoPset} (F : CoPset) (hsub : E₂ ⊆ E₁) :
    ⊢@{IProp GF} LUpd κ γt γf E₁ E₂ F F (LUpd κ γt γf E₂ E₁ F F emp) := by
  unfold LUpd
  iintro Hframe Hpool
  iapply (fupd_mask_intro hsub)
  iintro Hclose
  iframe Hframe Hpool
  iintro Hframe' Hpool'
  imod Hclose
  imodintro
  iframe Hframe' Hpool'

theorem LUpd_naPool_frame (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ F₁ F₂ F_ext : CoPset} {P : IProp GF} (hdisj : F₁ ## F_ext) :
    LUpd κ γt γf E₁ E₂ F₁ F₂ P ⊢@{IProp GF}
      LUpd κ γt γf E₁ E₂ (F₁ ∪ F_ext) (F₂ ∪ F_ext) P := by
  unfold LUpd
  iintro Hupd Hframe HpoolU
  icases (NaPool_union hdisj).mp $$ HpoolU with ⟨Hpool1, HpoolExt⟩
  imod Hupd $$ Hframe Hpool1 with ⟨Hframe', Hpool2, HP⟩
  icases NaPool_disjoint $$ Hpool2 HpoolExt with %hdisj2
  imodintro
  iframe Hframe' HP
  iapply (NaPool_union hdisj2).mpr
  iframe Hpool2 HpoolExt

theorem LUpd_naPool_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ F₁ F₁' : CoPset} {P : IProp GF} (hsub : F₁ ⊆ F₁') :
    LUpd κ γt γf E₁ E₂ F₁ F₁ P ⊢@{IProp GF} LUpd κ γt γf E₁ E₂ F₁' F₁' P := by
  rw [← LawfulSet.subset_union_diff hsub]
  exact LUpd_naPool_frame κ γt γf LawfulSet.disjoint_diff_right

theorem LUpd_frame_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ F₁ F₂ : CoPset} {R P : IProp GF} :
    ⊢@{IProp GF} R ∗ LUpd κ γt γf E₁ E₂ F₁ F₂ P -∗ LUpd κ γt γf E₁ E₂ F₁ F₂ iprop(R ∗ P) := by
  iintro ⟨HR, Hupd⟩
  iapply (LUpd_mono κ γt γf) $$ [HR] Hupd
  iintro HP; iframe HR HP

theorem LUpd_frame_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ F₁ F₂ : CoPset} {P R : IProp GF} :
    ⊢@{IProp GF} LUpd κ γt γf E₁ E₂ F₁ F₂ P ∗ R -∗ LUpd κ γt γf E₁ E₂ F₁ F₂ iprop(P ∗ R) := by
  iintro ⟨Hupd, HR⟩
  iapply (LUpd_mono κ γt γf) $$ [HR] Hupd
  iintro HP; iframe HP HR

theorem LUpd_wand_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ F₁ F₂ : CoPset} {P Q : IProp GF} :
    ⊢@{IProp GF} (P -∗ Q) -∗ LUpd κ γt γf E₁ E₂ F₁ F₂ P -∗ LUpd κ γt γf E₁ E₂ F₁ F₂ Q :=
  LUpd_mono κ γt γf

theorem LUpd_wand_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ F₁ F₂ : CoPset} {P Q : IProp GF} :
    ⊢@{IProp GF} LUpd κ γt γf E₁ E₂ F₁ F₂ P -∗ (P -∗ Q) -∗ LUpd κ γt γf E₁ E₂ F₁ F₂ Q := by
  iintro Hupd Hpq
  iapply (LUpd_mono κ γt γf) $$ Hpq Hupd

theorem LUpd_exist (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {A : Type _} {E₁ E₂ F₁ F₂ : CoPset} {Φ : A → IProp GF} :
    (∃ a : A, LUpd κ γt γf E₁ E₂ F₁ F₂ (Φ a)) ⊢@{IProp GF}
      LUpd κ γt γf E₁ E₂ F₁ F₂ (∃ a : A, Φ a) := by
  iintro ⟨%a, Hupd⟩
  iapply (LUpd_mono' κ γt γf (exists_intro a))
  iexact Hupd

theorem LUpd_pure (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (E F : CoPset) (φ : Prop) :
    iprop(⌜φ⌝) ⊢@{IProp GF} LUpd1 κ γt γf E F iprop(⌜φ⌝) :=
  LUpd_intro κ γt γf E F iprop(⌜φ⌝)

theorem LUpd_frame_only (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ : CoPset} (F : CoPset) {P : IProp GF} :
    (LLBCFrame κ γt γf -∗ |={E₁, E₂}=> (LLBCFrame κ γt γf ∗ P)) ⊢@{IProp GF}
      LUpd κ γt γf E₁ E₂ F F P := by
  unfold LUpd
  iintro H Hframe Hpool
  imod H $$ Hframe with ⟨Hframe', HP⟩
  imodintro
  iframe Hframe' Hpool HP

/-- Lift `NaCInv.acc` into two-mask `LUpd`, checking out `↑N` from `NaPool γt F` at mask `E`
    while preserving `LLBCFrame κ γt γf`. -/
theorem LUpd_naCInv_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {N : Namespace} {γ : GName} {q : Qp} {P : IProp GF}
    (HNE : ↑N ⊆ E) (HNF : ↑N ⊆ F) :
    ⊢@{IProp GF} NaCInv.na_cinv γt.naPool N γ P -∗ NaCInv.own γ q -∗
      LUpd κ γt γf E E F (F \ ↑N)
        (iprop(▷ P ∗ (▷ P -∗ LUpd κ γt γf E E (F \ ↑N) F (NaCInv.own γ q)))) := by
  unfold LUpd NaPool
  iintro #Hinv Hown Hframe Hpool
  imod NaCInv.acc HNE HNF $$ Hinv Hown Hpool with ⟨HP, Hpool', Hclose⟩
  imodintro
  iframe Hframe Hpool' HP
  iintro HP' Hframe' Hpool''
  imod Hclose $$ [HP' Hpool''] with ⟨Hown', HpoolBack⟩
  · iframe HP' Hpool''
  imodintro
  iframe Hframe' HpoolBack Hown'

/-- Scoped opening helper for `NaCInv.na_cinv` inside `LUpd`. -/
theorem LUpd_naCInv_open (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {N : Namespace} {γ : GName} {q : Qp} {P Q : IProp GF}
    (HNE : ↑N ⊆ E) (HNF : ↑N ⊆ F) :
    ⊢@{IProp GF} NaCInv.na_cinv γt.naPool N γ P -∗ NaCInv.own γ q -∗
      (▷ P -∗ LUpd1 κ γt γf E (F \ ↑N) (iprop(▷ P ∗ Q))) -∗
      LUpd1 κ γt γf E F (iprop(NaCInv.own γ q ∗ Q)) := by
  iintro #Hinv Hown Hbody
  ihave Hacc := LUpd_naCInv_acc κ γt γf HNE HNF $$ Hinv Hown
  iapply (LUpd_bind κ γt γf
    (P := iprop(▷ P ∗ (▷ P -∗ LUpd κ γt γf E E (F \ ↑N) F (NaCInv.own γ q))))) $$ Hacc
  iintro ⟨HP, Hclose⟩
  ihave Hstep := Hbody $$ HP
  iapply (LUpd_bind κ γt γf (P := iprop(▷ P ∗ Q))) $$ Hstep
  iintro ⟨HP', HQ⟩
  ihave Hcl := Hclose $$ HP'
  iapply (LUpd_mono κ γt γf) $$ [HQ] Hcl
  iintro Hown'; iframe Hown' HQ

/-- Cancel `NaCInv.na_cinv` inside `LUpd` using full cancellation token `NaCInv.own γ 1`. -/
theorem LUpd_naCInv_cancel (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {N : Namespace} {γ : GName} {P : IProp GF}
    (HNE : ↑N ⊆ E) :
    ⊢@{IProp GF} NaCInv.na_cinv γt.naPool N γ P -∗ NaCInv.own γ (1 : Qp) -∗
      LUpd1 κ γt γf E F (iprop(▷ P)) := by
  iintro #Hinv Hown1
  iapply (LUpd_fupd κ γt γf E E F iprop(▷ P))
  iapply (NaCInv.cancel HNE) $$ Hinv Hown1

/-- Lift `CancelableInvariant.acc` into two-mask `LUpd`, opening `↑N` in `E` while preserving
    `NaPool γt F` and `LLBCFrame κ γt γf`. -/
theorem LUpd_cinv_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {N : Namespace} {γ : GName} {q : Qp} {P : IProp GF}
    (HNE : ↑N ⊆ E) :
    ⊢@{IProp GF} CancelableInvariant.cinv N γ P -∗ CancelableInvariant.own γ q -∗
      LUpd κ γt γf E (E \ ↑N) F F
        (iprop(▷ P ∗ CancelableInvariant.own γ q ∗
          (▷ P -∗ LUpd κ γt γf (E \ ↑N) E F F emp))) := by
  unfold LUpd
  iintro #Hinv Hown Hframe Hpool
  imod CancelableInvariant.acc HNE $$ Hinv Hown with ⟨HP, Hown', Hclose⟩
  imodintro
  iframe Hframe Hpool HP Hown'
  iintro HP' Hframe' Hpool'
  imod Hclose $$ HP' with _
  imodintro
  iframe Hframe' Hpool'

/-- Scoped opening helper for `CancelableInvariant.cinv` inside `LUpd`. -/
theorem LUpd_cinv_open (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {N : Namespace} {γ : GName} {q : Qp} {P Q : IProp GF}
    (HNE : ↑N ⊆ E) :
    ⊢@{IProp GF} CancelableInvariant.cinv N γ P -∗ CancelableInvariant.own γ q -∗
      (▷ P -∗ CancelableInvariant.own γ q -∗ LUpd1 κ γt γf (E \ ↑N) F (iprop(▷ P ∗ Q))) -∗
      LUpd1 κ γt γf E F Q := by
  iintro #Hinv Hown Hbody
  ihave Hacc := LUpd_cinv_acc κ γt γf (F := F) HNE $$ Hinv Hown
  iapply (LUpd_bind κ γt γf
    (P := iprop(▷ P ∗ CancelableInvariant.own γ q ∗
      (▷ P -∗ LUpd κ γt γf (E \ ↑N) E F F emp)))) $$ Hacc
  iintro ⟨HP, Hown', Hclose⟩
  ihave Hstep := Hbody $$ HP Hown'
  iapply (LUpd_bind κ γt γf (P := iprop(▷ P ∗ Q))) $$ Hstep
  iintro ⟨HP', HQ⟩
  ihave Hcl := Hclose $$ HP'
  iapply (LUpd_mono κ γt γf) $$ [HQ] Hcl
  iintro _; iexact HQ

/-- Cancel `CancelableInvariant.cinv` inside `LUpd` using `CancelableInvariant.own γ 1`. -/
theorem LUpd_cinv_cancel (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {N : Namespace} {γ : GName} {P : IProp GF}
    (HNE : ↑N ⊆ E) :
    ⊢@{IProp GF} CancelableInvariant.cinv N γ P -∗ CancelableInvariant.own γ (1 : Qp) -∗
      LUpd1 κ γt γf E F (iprop(▷ P)) := by
  iintro #Hinv Hown1
  iapply (LUpd_fupd κ γt γf E E F iprop(▷ P))
  iapply (CancelableInvariant.cancel E HNE) $$ Hinv Hown1

/-- Lift standard `Iris.inv` access (`inv_acc`) into two-mask `LUpd`. -/
theorem LUpd_inv_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {N : Namespace} {P : IProp GF}
    (HNE : ↑N ⊆ E) :
    ⊢@{IProp GF} inv N P -∗
      LUpd κ γt γf E (E \ ↑N) F F
        (iprop(▷ P ∗ (▷ P -∗ LUpd κ γt γf (E \ ↑N) E F F emp))) := by
  unfold LUpd
  iintro #Hinv Hframe Hpool
  imod inv_acc HNE $$ Hinv with ⟨HP, Hclose⟩
  imodintro
  iframe Hframe Hpool HP
  iintro HP' Hframe' Hpool'
  imod Hclose $$ HP' with _
  imodintro
  iframe Hframe' Hpool'

/-- Lift timeless `Iris.inv` access (`inv_acc_timeless`) into two-mask `LUpd`. -/
theorem LUpd_inv_acc_timeless (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {N : Namespace} {P : IProp GF} [Timeless P]
    (HNE : ↑N ⊆ E) :
    ⊢@{IProp GF} inv N P -∗
      LUpd κ γt γf E (E \ ↑N) F F
        (iprop(P ∗ (P -∗ LUpd κ γt γf (E \ ↑N) E F F emp))) := by
  unfold LUpd
  iintro #Hinv Hframe Hpool
  imod inv_acc_timeless HNE $$ Hinv with ⟨HP, Hclose⟩
  imodintro
  iframe Hframe Hpool HP
  iintro HP' Hframe' Hpool'
  imod Hclose $$ HP' with _
  imodintro
  iframe Hframe' Hpool'

/-- Scoped opening helper for `Iris.inv` inside `LUpd`. -/
theorem LUpd_inv_open (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {N : Namespace} {P Q : IProp GF}
    (HNE : ↑N ⊆ E) :
    ⊢@{IProp GF} inv N P -∗
      (▷ P -∗ LUpd1 κ γt γf (E \ ↑N) F (iprop(▷ P ∗ Q))) -∗
      LUpd1 κ γt γf E F Q := by
  iintro #Hinv Hbody
  ihave Hacc := LUpd_inv_acc κ γt γf (F := F) HNE $$ Hinv
  iapply (LUpd_bind κ γt γf
    (P := iprop(▷ P ∗ (▷ P -∗ LUpd κ γt γf (E \ ↑N) E F F emp)))) $$ Hacc
  iintro ⟨HP, Hclose⟩
  ihave Hstep := Hbody $$ HP
  iapply (LUpd_bind κ γt γf (P := iprop(▷ P ∗ Q))) $$ Hstep
  iintro ⟨HP', HQ⟩
  ihave Hcl := Hclose $$ HP'
  iapply (LUpd_mono κ γt γf) $$ [HQ] Hcl
  iintro _; iexact HQ

end LUpdModality

/-! ## Section 3: Frame Slot Operations in `LUpd` -/

section FrameSlotOps

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Two `locOwnQ` tokens for the same `loc` agree on `(pty, v)`. -/
theorem lupd_loc_agree (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {loc : RtLoc} {dq1 dq2 : DFrac}
    {pty1 pty2 : PolyTyId} {v1 v2 : LLBCVal} :
    ⊢@{IProp GF} locOwnQ (GF := GF) γf loc dq1 pty1 v1 -∗
      locOwnQ (GF := GF) γf loc dq2 pty2 v2 -∗
      LUpd1 κ γt γf E F iprop(⌜pty1 = pty2 ∧ v1 = v2⌝) := by
  iintro H1 H2
  iapply LUpd_intro
  iapply locOwnQ_agree $$ H1 H2

/-- Primitive frame-level checkout of `locCells κ γt loc ⟨pty, v⟩` from `LLBCFrame`,
    deleting `loc` temporarily so the closing wand can re-insert `⟨pty, v'⟩` unconditionally. -/
theorem LLBCFrame.loc_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (loc : RtLoc) (pty : PolyTyId) (v : LLBCVal) :
    ⊢@{IProp GF} locOwn (GF := GF) γf loc pty v -∗ LLBCFrame κ γt γf ==∗
      locCells κ γt loc ⟨pty, v⟩ ∗
      (∀ v' : LLBCVal, locCells κ γt loc ⟨pty, v'⟩ ==∗
        LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf loc pty v') := by
  unfold LLBCFrame locOwn
  iintro Hfrag ⟨%Ω, Hauth, Hcells⟩
  icases frameMap_lookup $$ Hauth Hfrag with %hget
  icases (ownFrameCells_delete κ γt hget).mp $$ Hcells with ⟨Hcell, Hrest⟩
  imod frameMap_delete loc ⟨pty, v⟩ $$ Hauth Hfrag with Hauth'
  imodintro
  iframe Hcell
  iintro %v' Hcell'
  imod frameMap_insert loc ⟨pty, v'⟩ (LawfulPartialMap.get?_delete_eq rfl) $$ Hauth'
    with ⟨Hauth'', Hfrag'⟩
  imodintro
  isplitl [Hauth'' Hcell' Hrest]
  · iexists (Iris.Std.insert (Iris.Std.delete Ω loc) loc ⟨pty, v'⟩)
    iframe Hauth''
    iapply (ownFrameCells_insert κ γt (LawfulPartialMap.get?_delete_eq rfl)).mpr
    iframe Hcell' Hrest
  · iexact Hfrag'

/-- Primitive frame-level checkout specialized to stack allocation `.alloc id`. -/
theorem LLBCFrame.stack_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (id : AllocId) (pty : PolyTyId) (v : LLBCVal) :
    ⊢@{IProp GF} locOwn (GF := GF) γf (.alloc id) pty v -∗ LLBCFrame κ γt γf ==∗
      ∃ (baseAddr : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
        ⌜κ.resolvePoly? pty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al)⌝ ∗
        stackSlotTok T id .Stack baseAddr sz al ∗
        ownValPlace κ γt (stackPlace id baseAddr) pty v ∗
        (∀ v' : LLBCVal,
          stackSlotTok T id .Stack baseAddr sz al -∗
          ownValPlace κ γt (stackPlace id baseAddr) pty v' ==∗
            LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf (.alloc id) pty v') := by
  iintro Hown Hframe
  imod LLBCFrame.loc_acc κ γt γf (.alloc id) pty v $$ Hown Hframe with ⟨Hcell, Hclose⟩
  unfold locCells
  icases Hcell with ⟨%baseAddr, %sz, %al, %rty, %hmeta, Htok, Hval⟩
  imodintro
  iexists baseAddr, sz, al, rty
  isplitr; · ipureintro; exact hmeta
  iframe Htok Hval
  iintro %v' Htok' Hval'
  iapply Hclose $$ [Htok' Hval']
  iexists baseAddr, sz, al, rty
  isplitr; · ipureintro; exact hmeta
  iframe Htok' Hval'

/-- 0-step in-place update of slot `loc` inside `LLBCFrame`. -/
theorem lupd_loc_update (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} (loc : RtLoc) (pty : PolyTyId) (v v' : LLBCVal) :
    ⊢@{IProp GF} locOwn (GF := GF) γf loc pty v -∗
      (locCells κ γt loc ⟨pty, v⟩ -∗ locCells κ γt loc ⟨pty, v'⟩) -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf loc pty v') := by
  unfold LUpd1 LUpd LLBCFrame locOwn
  iintro Hfrag Hupd ⟨%Ω, Hauth, Hcells⟩ Hpool
  icases frameMap_lookup $$ Hauth Hfrag with %hget
  icases (ownFrameCells_update κ γt hget) $$ Hcells with ⟨Hcell, Hcells_upd⟩
  imod frameMap_update ⟨pty, v'⟩ $$ Hauth Hfrag with ⟨Hauth', Hfrag'⟩
  imodintro
  isplitl [Hauth' Hcells_upd Hupd Hcell]
  · iexists (Iris.Std.insert Ω loc ⟨pty, v'⟩)
    iframe Hauth'
    iapply Hcells_upd
    iapply Hupd $$ Hcell
  · iframe Hpool Hfrag'

/-- Borrow `locCells κ γt loc ⟨pty, v⟩` out of `LLBCFrame` across a `NaPool`/`fupd` body,
    updating `v` to any `v'` and returning `locOwn γf loc pty v'`. -/
theorem lupd_loc_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ F₁ F₂ : CoPset} (loc : RtLoc) (pty : PolyTyId) (v : LLBCVal)
    {Q : LLBCVal → IProp GF} :
    ⊢@{IProp GF} locOwn (GF := GF) γf loc pty v -∗
      (locCells κ γt loc ⟨pty, v⟩ -∗ NaPool γt F₁ -∗
        |={E₁, E₂}=> ∃ v' : LLBCVal, locCells κ γt loc ⟨pty, v'⟩ ∗ NaPool γt F₂ ∗ Q v') -∗
      LUpd κ γt γf E₁ E₂ F₁ F₂ iprop(∃ v' : LLBCVal, locOwn (GF := GF) γf loc pty v' ∗ Q v') := by
  unfold LUpd
  iintro Hown Hbody Hframe Hpool
  imod LLBCFrame.loc_acc κ γt γf loc pty v $$ Hown Hframe with ⟨Hcell, Hclose⟩
  imod Hbody $$ Hcell Hpool with ⟨%v', Hcell', Hpool', HQ⟩
  imod Hclose $$ Hcell' with ⟨Hframe', Hown'⟩
  imodintro
  iframe Hframe' Hpool'
  iexists v'
  iframe Hown' HQ

/-- Fixed-post-value variant of `lupd_loc_acc`. -/
theorem lupd_loc_acc_fixed (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ F₁ F₂ : CoPset} (loc : RtLoc) (pty : PolyTyId) (v v' : LLBCVal)
    {Q : IProp GF} :
    ⊢@{IProp GF} locOwn (GF := GF) γf loc pty v -∗
      (locCells κ γt loc ⟨pty, v⟩ -∗ NaPool γt F₁ -∗
        |={E₁, E₂}=> locCells κ γt loc ⟨pty, v'⟩ ∗ NaPool γt F₂ ∗ Q) -∗
      LUpd κ γt γf E₁ E₂ F₁ F₂ (iprop(locOwn (GF := GF) γf loc pty v' ∗ Q)) := by
  iintro Hown Hbody
  ihave Hupd := lupd_loc_acc κ γt γf loc pty v (Q := fun w => iprop(⌜w = v'⌝ ∗ Q)) $$ Hown
    [Hbody]
  · iintro Hcell Hpool
    imod Hbody $$ Hcell Hpool with ⟨Hcell', Hpool', HQ⟩
    imodintro
    iexists v'
    iframe Hcell' Hpool' HQ
    ipureintro; rfl
  iapply (LUpd_mono κ γt γf) $$ [] Hupd
  iintro ⟨%w, Hown', %heq, HQ⟩
  subst heq
  iframe Hown' HQ

/-- Simultaneously access two distinct slots `loc₁` and `loc₂` inside `LUpd`. -/
theorem lupd_loc_acc2 (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ F₁ F₂ : CoPset} (loc₁ loc₂ : RtLoc) (pty₁ pty₂ : PolyTyId) (v₁ v₂ : LLBCVal)
    {Q : LLBCVal → LLBCVal → IProp GF} :
    ⊢@{IProp GF} locOwn (GF := GF) γf loc₁ pty₁ v₁ -∗
      locOwn (GF := GF) γf loc₂ pty₂ v₂ -∗
      (locCells κ γt loc₁ ⟨pty₁, v₁⟩ -∗ locCells κ γt loc₂ ⟨pty₂, v₂⟩ -∗ NaPool γt F₁ -∗
        |={E₁, E₂}=> ∃ v₁' v₂' : LLBCVal,
          locCells κ γt loc₁ ⟨pty₁, v₁'⟩ ∗
          locCells κ γt loc₂ ⟨pty₂, v₂'⟩ ∗
          NaPool γt F₂ ∗ Q v₁' v₂') -∗
      LUpd κ γt γf E₁ E₂ F₁ F₂
        iprop(∃ v₁' v₂' : LLBCVal,
          locOwn (GF := GF) γf loc₁ pty₁ v₁' ∗
          locOwn (GF := GF) γf loc₂ pty₂ v₂' ∗ Q v₁' v₂') := by
  unfold LUpd LLBCFrame locOwn
  iintro Hown1 Hown2 Hbody ⟨%Ω, Hauth, Hcells⟩ Hpool
  icases (ghost_map_elem_ne (GF := GF) (H := RtLocMap) γf loc₁ loc₂ (.own 1) ⟨pty₁, v₁⟩ ⟨pty₂, v₂⟩) $$
    Hown1 Hown2 with %hne
  icases frameMap_lookup $$ Hauth Hown1 with %hget1
  icases frameMap_lookup $$ Hauth Hown2 with %hget2
  have hget2' : Iris.Std.get? (Iris.Std.delete Ω loc₁) loc₂ = some ⟨pty₂, v₂⟩ :=
    (LawfulPartialMap.get?_delete_ne hne).trans hget2
  icases (ownFrameCells_delete κ γt hget1).mp $$ Hcells with ⟨Hcell1, Hrest1⟩
  icases (ownFrameCells_delete κ γt hget2').mp $$ Hrest1 with ⟨Hcell2, Hrest2⟩
  imod frameMap_delete loc₁ ⟨pty₁, v₁⟩ $$ Hauth Hown1 with Hauth1
  imod frameMap_delete loc₂ ⟨pty₂, v₂⟩ $$ Hauth1 Hown2 with Hauth2
  imod Hbody $$ Hcell1 Hcell2 Hpool with ⟨%v₁', %v₂', Hcell1', Hcell2', Hpool', HQ⟩
  have hnone2 : Iris.Std.get? (Iris.Std.delete (Iris.Std.delete Ω loc₁) loc₂) loc₂ = none :=
    LawfulPartialMap.get?_delete_eq rfl
  imod frameMap_insert loc₂ ⟨pty₂, v₂'⟩ hnone2 $$ Hauth2 with ⟨Hauth2', Hown2'⟩
  have hnone1 :
      Iris.Std.get?
        (Iris.Std.insert (Iris.Std.delete (Iris.Std.delete Ω loc₁) loc₂) loc₂ ⟨pty₂, v₂'⟩)
        loc₁ = none :=
    (LawfulPartialMap.get?_insert_ne hne.symm).trans
      ((LawfulPartialMap.get?_delete_ne hne.symm).trans (LawfulPartialMap.get?_delete_eq rfl))
  imod frameMap_insert loc₁ ⟨pty₁, v₁'⟩ hnone1 $$ Hauth2' with ⟨Hauth', Hown1'⟩
  imodintro
  isplitl [Hauth' Hcell1' Hcell2' Hrest2]
  · iexists (Iris.Std.insert
      (Iris.Std.insert (Iris.Std.delete (Iris.Std.delete Ω loc₁) loc₂) loc₂ ⟨pty₂, v₂'⟩)
      loc₁ ⟨pty₁, v₁'⟩)
    iframe Hauth'
    iapply (ownFrameCells_insert κ γt hnone1).mpr
    isplitl [Hcell1']; · iexact Hcell1'
    iapply (ownFrameCells_insert κ γt hnone2).mpr
    iframe Hcell2' Hrest2
  · iframe Hpool'
    iexists v₁', v₂'
    iframe Hown1' Hown2' HQ

/-- Access a stack allocation slot `.alloc id` in `LUpd`, exposing `(baseAddr, sz, al, rty,
    stackSlotTok, ownValPlace κ γt (stackPlace id baseAddr) pty v)` and allowing update to `v'`. -/
theorem lupd_loc_stack_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ F₁ F₂ : CoPset} (id : AllocId) (pty : PolyTyId) (v : LLBCVal)
    {Q : LLBCVal → IProp GF} :
    ⊢@{IProp GF} locOwn (GF := GF) γf (.alloc id) pty v -∗
      (∀ (baseAddr : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
        ⌜κ.resolvePoly? pty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al)⌝ -∗
        stackSlotTok T id .Stack baseAddr sz al -∗
        ownValPlace κ γt (stackPlace id baseAddr) pty v -∗
        NaPool γt F₁ -∗ |={E₁, E₂}=>
          ∃ v' : LLBCVal,
            stackSlotTok T id .Stack baseAddr sz al ∗
            ownValPlace κ γt (stackPlace id baseAddr) pty v' ∗
            NaPool γt F₂ ∗ Q v') -∗
      LUpd κ γt γf E₁ E₂ F₁ F₂
        iprop(∃ v' : LLBCVal, locOwn (GF := GF) γf (.alloc id) pty v' ∗ Q v') := by
  iintro Hown Hbody
  iapply (lupd_loc_acc κ γt γf (.alloc id) pty v) $$ Hown
  unfold locCells
  iintro ⟨%baseAddr, %sz, %al, %rty, %hmeta, Htok, Hval⟩ Hpool
  imod Hbody $$ %baseAddr %sz %al %rty %hmeta Htok Hval Hpool with ⟨%v', Htok', Hval', Hpool', HQ⟩
  imodintro
  iexists v'
  iframe Hpool' HQ
  iexists baseAddr, sz, al, rty
  isplitr; · ipureintro; exact hmeta
  iframe Htok' Hval'

/-- Fixed-post-value variant of `lupd_loc_stack_acc`. -/
theorem lupd_loc_stack_acc_fixed (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ F₁ F₂ : CoPset} (id : AllocId) (pty : PolyTyId) (v v' : LLBCVal)
    {Q : IProp GF} :
    ⊢@{IProp GF} locOwn (GF := GF) γf (.alloc id) pty v -∗
      (∀ (baseAddr : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
        ⌜κ.resolvePoly? pty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al)⌝ -∗
        stackSlotTok T id .Stack baseAddr sz al -∗
        ownValPlace κ γt (stackPlace id baseAddr) pty v -∗
        NaPool γt F₁ -∗ |={E₁, E₂}=>
          stackSlotTok T id .Stack baseAddr sz al ∗
          ownValPlace κ γt (stackPlace id baseAddr) pty v' ∗
          NaPool γt F₂ ∗ Q) -∗
      LUpd κ γt γf E₁ E₂ F₁ F₂ (iprop(locOwn (GF := GF) γf (.alloc id) pty v' ∗ Q)) := by
  iintro Hown Hbody
  ihave Hupd := lupd_loc_stack_acc κ γt γf id pty v
    (Q := fun w => iprop(⌜w = v'⌝ ∗ Q)) $$ Hown [Hbody]
  · iintro %ba %sz %al %rty %hmeta Htok Hval Hpool
    imod Hbody $$ %ba %sz %al %rty %hmeta Htok Hval Hpool with ⟨Htok', Hval', Hpool', HQ⟩
    imodintro
    iexists v'
    iframe Htok' Hval' Hpool' HQ
    ipureintro; rfl
  iapply (LUpd_mono κ γt γf) $$ [] Hupd
  iintro ⟨%w, Hown', %heq, HQ⟩
  subst heq
  iframe Hown' HQ

/-- Read persistent metadata (`baseAddr`, `sz`, `al`, `rty`, `alloc_info`) from a stack slot
    without modifying or consuming `locOwn`. -/
theorem lupd_loc_stack_info (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} (id : AllocId) (pty : PolyTyId) (v : LLBCVal) :
    ⊢@{IProp GF} locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F
        (iprop(locOwn (GF := GF) γf (.alloc id) pty v ∗
          ∃ (baseAddr : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
            ⌜κ.resolvePoly? pty false 64 = .ok rty ∧
              rty.ty.layout? T = some (.Sized sz al)⌝ ∗
            alloc_info (T := T) id .Stack baseAddr sz al)) := by
  iintro Hown
  iapply (lupd_loc_stack_acc_fixed κ γt γf id pty v v) $$ Hown
  iintro %ba %sz %al %rty %hmeta Htok Hval Hpool
  icases stackSlotTok_extract_info id .Stack ba sz al $$ Htok with ⟨Htok', #Hinfo⟩
  imodintro
  iframe Htok' Hval Hpool
  iexists ba, sz, al, rty
  isplitr; · ipureintro; exact hmeta
  iexact Hinfo

/-- Access an anonymous ghost slot `.anon u` in `LUpd`, exposing `ownValNoAddrOpt κ γt pty v`
    and allowing update to any `v'`. -/
theorem lupd_loc_anon_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ F₁ F₂ : CoPset} (u : Unnamed) (pty : PolyTyId) (v : LLBCVal)
    {Q : LLBCVal → IProp GF} :
    ⊢@{IProp GF} locOwn (GF := GF) γf (.anon u) pty v -∗
      (ownValNoAddrOpt κ γt pty v -∗ NaPool γt F₁ -∗
        |={E₁, E₂}=> ∃ v' : LLBCVal, ownValNoAddrOpt κ γt pty v' ∗ NaPool γt F₂ ∗ Q v') -∗
      LUpd κ γt γf E₁ E₂ F₁ F₂
        iprop(∃ v' : LLBCVal, locOwn (GF := GF) γf (.anon u) pty v' ∗ Q v') := by
  iintro Hown Hbody
  iapply (lupd_loc_acc κ γt γf (.anon u) pty v) $$ Hown
  simp only [locCells_anon]
  iexact Hbody

/-- Fixed-post-value variant of `lupd_loc_anon_acc`. -/
theorem lupd_loc_anon_acc_fixed (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E₁ E₂ F₁ F₂ : CoPset} (u : Unnamed) (pty : PolyTyId) (v v' : LLBCVal)
    {Q : IProp GF} :
    ⊢@{IProp GF} locOwn (GF := GF) γf (.anon u) pty v -∗
      (ownValNoAddrOpt κ γt pty v -∗ NaPool γt F₁ -∗
        |={E₁, E₂}=> ownValNoAddrOpt κ γt pty v' ∗ NaPool γt F₂ ∗ Q) -∗
      LUpd κ γt γf E₁ E₂ F₁ F₂ (iprop(locOwn (GF := GF) γf (.anon u) pty v' ∗ Q)) :=
  lupd_loc_acc_fixed κ γt γf (.anon u) pty v v'

/-- Re-entrant `LUpd1` accessor for anonymous ghost slots `.anon u`, keeping `.anon u ↦ ⟨pty, .bot⟩`
    (`emp`) in `LLBCFrame` while checked out so arbitrary frame/anon operations remain valid. -/
theorem lupd_loc_anon_acc_reentrant (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} (u : Unnamed) (pty : PolyTyId) (v : LLBCVal) :
    locOwn (GF := GF) γf (.anon u) pty v ⊢@{IProp GF}
      LUpd1 κ γt γf E F
        (iprop(ownValNoAddrOpt κ γt pty v ∗
          (∀ v' : LLBCVal, ownValNoAddrOpt κ γt pty v' -∗
            LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.anon u) pty v')))) := by
  iintro Hown
  ihave Hstep :
      LUpd1 κ γt γf E F
        iprop(locOwn (GF := GF) γf (.anon u) pty .bot ∗ ownValNoAddrOpt κ γt pty v) $$ [Hown]
  · unfold LUpd1 LUpd LLBCFrame locOwn
    iintro ⟨%Ω, Hauth, Hcells⟩ Hpool
    icases frameMap_lookup $$ Hauth Hown with %hget
    icases (ownFrameCells_update κ γt hget) $$ Hcells with ⟨Hcell, Hcells_upd⟩
    imod frameMap_update ⟨pty, .bot⟩ $$ Hauth Hown with ⟨Hauth', Hbot⟩
    imodintro
    isplitl [Hauth' Hcells_upd]
    · iexists (Iris.Std.insert Ω (.anon u) ⟨pty, .bot⟩)
      iframe Hauth'
      iapply Hcells_upd
      simp only [locCells_anon, ownValNoAddrOpt_bot]
      itrivial
    · iframe Hpool Hbot
      simp only [locCells_anon]
      iexact Hcell
  iapply (LUpd_mono κ γt γf) $$ [] Hstep
  iintro ⟨Hbot, Hval⟩
  iframe Hval
  iintro %v' Hval'
  iapply (lupd_loc_update κ γt γf (.anon u) pty .bot v') $$ Hbot
  iintro _
  simp only [locCells_anon]
  iexact Hval'

/-- Allocate a guaranteed-fresh anonymous ghost slot `.anon u` in `LLBCFrame` from
    `ownValNoAddrOpt κ γt pty v` (zero freshness assumptions). -/
theorem lupd_loc_alloc_anon (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} (pty : PolyTyId) (v : LLBCVal) :
    ownValNoAddrOpt κ γt pty v ⊢@{IProp GF}
      LUpd1 κ γt γf E F iprop(∃ u : Unnamed, locOwn (GF := GF) γf (.anon u) pty v) := by
  unfold LUpd1 LUpd LLBCFrame
  iintro Hval ⟨%Ω, Hauth, Hcells⟩ Hpool
  let u : Unnamed := nextAnonId Ω
  have hnone : Iris.Std.get? Ω (.anon u) = none := get?_nextAnonId_none Ω
  imod frameMap_insert (.anon u) ⟨pty, v⟩ hnone $$ Hauth with ⟨Hauth', Hfrag⟩
  imodintro
  isplitl [Hauth' Hcells Hval]
  · iexists (Iris.Std.insert Ω (.anon u) ⟨pty, v⟩)
    iframe Hauth'
    iapply (ownFrameCells_insert κ γt hnone).mpr
    isplitl [Hval]; · simp only [locCells_anon]; iexact Hval
    iexact Hcells
  · iframe Hpool
    iexists u
    unfold locOwn; iexact Hfrag

/-- Free an anonymous ghost slot `.anon u` given `locOwn γf (.anon u) pty v`, recovering
    `ownValNoAddrOpt κ γt pty v`. -/
theorem lupd_loc_free_anon (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} (u : Unnamed) (pty : PolyTyId) (v : LLBCVal) :
    locOwn (GF := GF) γf (.anon u) pty v ⊢@{IProp GF}
      LUpd1 κ γt γf E F (ownValNoAddrOpt κ γt pty v) := by
  unfold LUpd1 LUpd LLBCFrame locOwn
  iintro Hfrag ⟨%Ω, Hauth, Hcells⟩ Hpool
  icases frameMap_lookup $$ Hauth Hfrag with %hget
  icases (ownFrameCells_delete κ γt hget).mp $$ Hcells with ⟨Hcell, Hrest⟩
  imod frameMap_delete (.anon u) ⟨pty, v⟩ $$ Hauth Hfrag with Hauth'
  imodintro
  isplitl [Hauth' Hrest]
  · iexists (Iris.Std.delete Ω (.anon u))
    iframe Hauth' Hrest
  · iframe Hpool
    simp only [locCells_anon]
    iexact Hcell

/-- Register a freshly allocated stack slot `.alloc id` into `LLBCFrame` inside `LUpd`,
    given an exclusivity witness over `locCells`. -/
theorem lupd_loc_alloc_stack_of_excl (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {baseAddr : Address} {sz : Size} {al : Align}
    (pty : PolyTyId) {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hexcl : ∀ slot : GhostSlotVal,
      locCells κ γt (.alloc id) slot ∗
      stackSlotTok T id .Stack baseAddr sz al ∗
      live_place_pts_uninit T pc.env (stackPlace id baseAddr) (.own 1) rty.ty ⊢@{IProp GF} False) :
    ⊢@{IProp GF}
      stackSlotTok T id .Stack baseAddr sz al -∗
      live_place_pts_uninit T pc.env (stackPlace id baseAddr) (.own 1) rty.ty -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty .bot) := by
  iintro Htok Huninit
  iapply (LUpd_frame_only κ γt γf F)
  iintro Hframe
  imod (LLBCFrame.register_stack_slot_of_excl κ γt γf hres hlay hexcl) $$ Htok Huninit Hframe
    with ⟨Hframe', Hown⟩
  imodintro
  iframe Hframe' Hown

/-- Register a freshly allocated stack slot `.alloc id` into `LLBCFrame` inside `LUpd`
    using an `alloc_info` contradiction witness `P`. -/
theorem lupd_loc_alloc_stack_of_info_excl (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (γf : GName) {E F : CoPset} {id : AllocId} {baseAddr : Address} {sz : Size} {al : Align}
    (pty : PolyTyId) {rty : ResolvedTy} {P : IProp GF}
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hexcl : ∀ ba' sz' al', alloc_info (T := T) id .Stack ba' sz' al' ∗ P ⊢@{IProp GF} False) :
    ⊢@{IProp GF} P -∗
      stackSlotTok T id .Stack baseAddr sz al -∗
      live_place_pts_uninit T pc.env (stackPlace id baseAddr) (.own 1) rty.ty -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty .bot) := by
  iintro HP Htok Huninit
  iapply (LUpd_frame_only κ γt γf F)
  iintro Hframe
  imod (LLBCFrame.register_stack_slot_of_info_excl κ γt γf hres hlay hexcl) $$
    HP Htok Huninit Hframe with ⟨Hframe', Hown⟩
  imodintro
  iframe Hframe' Hown

/-- Zero-assumption stack-slot registration inside `LUpd` for ZST allocations (`sz.bytesNat = 0`). -/
theorem lupd_loc_alloc_stack_zst (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {baseAddr : Address} {sz : Size} {al : Align}
    (pty : PolyTyId) {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hz : sz.bytesNat = 0) :
    ⊢@{IProp GF}
      stackSlotTok T id .Stack baseAddr sz al -∗
      live_place_pts_uninit T pc.env (stackPlace id baseAddr) (.own 1) rty.ty -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty .bot) := by
  iintro Htok Huninit
  iapply (LUpd_frame_only κ γt γf F)
  iintro Hframe
  imod (LLBCFrame.register_stack_slot_zst κ γt γf hres hlay hz) $$ Htok Huninit Hframe
    with ⟨Hframe', Hown⟩
  imodintro
  iframe Hframe' Hown

/-- Unregister a stack slot `.alloc id` holding `.bot` from `LLBCFrame`, returning
    `stackSlotTok ∗ live_place_pts_uninit` ready for `StorageDead`. -/
theorem lupd_loc_free_stack (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} (id : AllocId) (pty : PolyTyId) :
    locOwn (GF := GF) γf (.alloc id) pty .bot ⊢@{IProp GF}
      LUpd1 κ γt γf E F
        iprop(∃ (baseAddr : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜κ.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al)⌝ ∗
          stackSlotTok T id .Stack baseAddr sz al ∗
          live_place_pts_uninit T pc.env (stackPlace id baseAddr) (.own 1) rty.ty) := by
  unfold LUpd1 LUpd LLBCFrame locOwn
  iintro Hfrag ⟨%Ω, Hauth, Hcells⟩ Hpool
  icases frameMap_lookup $$ Hauth Hfrag with %hget
  icases (ownFrameCells_delete κ γt hget).mp $$ Hcells with ⟨Hcell, Hrest⟩
  imod frameMap_delete (.alloc id) ⟨pty, .bot⟩ $$ Hauth Hfrag with Hauth'
  imodintro
  isplitl [Hauth' Hrest]
  · iexists (Iris.Std.delete Ω (.alloc id))
    iframe Hauth' Hrest
  · iframe Hpool
    unfold locCells
    icases Hcell with ⟨%baseAddr, %sz, %al, %rty, ⟨%hres, %hlay⟩, Htok, Hval⟩
    obtain ⟨ptyDef, hgp⟩ := getPolyTy?_of_resolvePoly? κ hres
    iexists baseAddr, sz, al, rty
    isplitr; · ipureintro; exact ⟨hres, hlay⟩
    isplitl [Htok]; · iexact Htok
    rw [← ownValPlace_bot κ hres hgp γt (stackPlace id baseAddr)]
    iexact Hval

end FrameSlotOps

end LLBC
