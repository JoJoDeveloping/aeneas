import Proofs.Aeneas.Sym.SemanticsITreeCore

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

/-! ## Section 3: Structured `SymOutcome`, `SymPost`, `Reorg`/`StateRel`, & `SymEvalStmtsCharon` -/

section StmtsAndControl

/-- Symbolic control-flow outcome matching `LAstPost` 1-to-1. -/
inductive SymOutcome where
  | cont_normal
  | brk (depth : Nat)
  | cont_loop (depth : Nat)
  | ret
  deriving DecidableEq, Repr, Inhabited

/-- Structured exit-state postcondition bundle mirroring `LAstPost` 1-to-1. -/
structure SymPost where
  normal? : Option SymState := none
  ret?    : Option SymState := none
  brk     : Nat → Option SymState := fun _ => none
  cont    : Nat → Option SymState := fun _ => none

namespace SymPost

/-- Look up the target symbolic state for outcome `o`. -/
def get (post : SymPost) : SymOutcome → Option SymState
  | .cont_normal => post.normal?
  | .ret => post.ret?
  | .brk d => post.brk d
  | .cont_loop d => post.cont d

/-- Construct a `SymPost` with only `.cont_normal` set. -/
def ofNormal (Ω : SymState) : SymPost := { normal? := some Ω }

/-- Construct a `SymPost` with only `.ret` set. -/
def ofRet (Ω : SymState) : SymPost := { ret? := some Ω }

/-- Override the `.cont_normal` exit state while preserving `ret`, `brk`, `cont`. -/
def withNormal (post : SymPost) (Ω : SymState) : SymPost := { post with normal? := some Ω }

/-- Loop-body `SymPost` matching `LAstPost.enterLoop` 1-to-1:
    - normal fallthrough and `Continue 0` target `Ω_inv`,
    - `Break 0` targets `post.normal?`,
    - `Break (d + 1)` / `Continue (d + 1)` shift down to `post.brk d` / `post.cont d`. -/
def enterLoop (post : SymPost) (Ω_inv : SymState) : SymPost where
  normal? := some Ω_inv
  ret?    := post.ret?
  brk     := fun d => match d with | 0 => post.normal? | d' + 1 => post.brk d'
  cont    := fun d => match d with | 0 => some Ω_inv | d' + 1 => post.cont d'

@[simp] theorem get_withNormal_normal (post : SymPost) (Ω : SymState) :
    (post.withNormal Ω).get .cont_normal = some Ω := rfl
@[simp] theorem get_withNormal_ret (post : SymPost) (Ω : SymState) :
    (post.withNormal Ω).get .ret = post.get .ret := rfl
@[simp] theorem get_withNormal_brk (post : SymPost) (Ω : SymState) (d : Nat) :
    (post.withNormal Ω).get (.brk d) = post.get (.brk d) := rfl
@[simp] theorem get_withNormal_cont (post : SymPost) (Ω : SymState) (d : Nat) :
    (post.withNormal Ω).get (.cont_loop d) = post.get (.cont_loop d) := rfl

@[simp] theorem get_enterLoop_normal (post : SymPost) (Ω_inv : SymState) :
    (post.enterLoop Ω_inv).get .cont_normal = some Ω_inv := rfl
@[simp] theorem get_enterLoop_cont_zero (post : SymPost) (Ω_inv : SymState) :
    (post.enterLoop Ω_inv).get (.cont_loop 0) = some Ω_inv := rfl
@[simp] theorem get_enterLoop_brk_zero (post : SymPost) (Ω_inv : SymState) :
    (post.enterLoop Ω_inv).get (.brk 0) = post.get .cont_normal := rfl
@[simp] theorem get_enterLoop_brk_succ (post : SymPost) (Ω_inv : SymState) (d : Nat) :
    (post.enterLoop Ω_inv).get (.brk (d + 1)) = post.get (.brk d) := rfl
@[simp] theorem get_enterLoop_cont_succ (post : SymPost) (Ω_inv : SymState) (d : Nat) :
    (post.enterLoop Ω_inv).get (.cont_loop (d + 1)) = post.get (.cont_loop d) := rfl

end SymPost

/-- Layer-1 `ITree` execution exit tag paired with the updated `SymValEnv ctx`. -/
inductive SymExitVal (A : Type) : Type where
  | normal   (env : A)
  | brk      (depth : Nat) (env : A)
  | contLoop (depth : Nat) (env : A)
  | ret      (env : A)

/-- Helper to bind a list of `(σ, τ)` pairs from a `rightProdType` tuple into `SymValEnv ctx`. -/
def bindSymsRightProd? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    List SymId → (τs : List SymTy) → rightProdType (τs.map ctx.carrier) →
    SymValEnv ctx → Option (SymValEnv ctx)
  | [], [], _, Γ => some Γ
  | [σ], [τ], a, Γ => some (Γ.insert σ τ a)
  | σ :: σ' :: σs, τ₁ :: τ₂ :: τs, (a₁, tl), Γ =>
    bindSymsRightProd? ctx (σ' :: σs) (τ₂ :: τs) tl (Γ.insert σ τ₁ a₁)
  | _, _, _, _ => none

/-- Helper to bind a list of `(σ, τ)` pairs from `List (Σ τ, ctx.carrier τ)`. -/
def bindSymPairsTyped? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    List (SymId × SymTy) → List (Σ τ : SymTy, ctx.carrier τ) →
    SymValEnv ctx → Option (SymValEnv ctx)
  | [], [], Γ => some Γ
  | (σ, ty) :: fs, ⟨τ, a⟩ :: vs, Γ =>
    if h : τ = ty then
      bindSymPairsTyped? ctx fs vs (Γ.insert σ ty (cast (congrArg ctx.carrier h) a))
    else none
  | _, _, _ => none

/-- Read a list of `(BackSlotKey, SymTy)` pairs from `m : SlotValMap ctx` into `rightProdType`. -/
def readSlotKeysRightProd? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (m : SlotValMap ctx) :
    List BackSlotKey → (τs : List SymTy) → Option (rightProdType (τs.map ctx.carrier))
  | [], [] => some ()
  | [k], [τ] => m.getTyped? k τ
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs => do
    let a₁ ← m.getTyped? k₁ τ₁
    let tl ← readSlotKeysRightProd? ctx m (k₂ :: ks) (τ₂ :: τs)
    return (a₁, tl)
  | _, _ => none

/-- Write a `rightProdType` tuple into `m : SlotValMap ctx` along `keys` and `τs`. -/
def writeSlotKeysRightProd {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (m : SlotValMap ctx) :
    List BackSlotKey → (τs : List SymTy) → rightProdType (τs.map ctx.carrier) →
    Option (SlotValMap ctx)
  | [], [], _ => some m
  | [k], [τ], a => some (m.insert k τ a)
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, (a₁, tl) =>
    writeSlotKeysRightProd ctx (m.insert k₁ τ₁ a₁) (k₂ :: ks) (τ₂ :: τs) tl
  | _, _, _ => none

/-- Extract the active-loan backward-input `(BackSlotKey, SymTy)` from an `AbsProjEntry` at `ρ`. -/
def inSlotKeyOfEntry? (ρ : RegionVar) : AbsProjEntry → Option (BackSlotKey × SymTy)
  | .loanMut ℓ τ => some (.loan ℓ, τ)
  | .projLoans σ τ _ => (τ.giveBackSlotTy? [ρ]).map fun τ_s => (.proj σ ρ, τ_s)
  | .symProj σ τ _ true => (τ.giveBackSlotTy? [ρ]).map fun τ_s => (.proj σ ρ, τ_s)
  | _ => none

/-- Extract the borrow backward-output `(BackSlotKey, SymTy)` from an `AbsProjEntry` at `ρ`. -/
def outSlotKeyOfEntry? (ρ : RegionVar) : AbsProjEntry → Option (BackSlotKey × SymTy)
  | .borrowMut ℓ (.ignored τ) => some (.loan ℓ, τ)
  | .borrowMut ℓ v => v.ty?.map fun τ => (.loan ℓ, τ)
  | .projBorrows σ τ _ => (τ.giveBackSlotTy? [ρ]).map fun τ_s => (.proj σ ρ, τ_s)
  | .symProj σ τ _ false => (τ.giveBackSlotTy? [ρ]).map fun τ_s => (.proj σ ρ, τ_s)
  | _ => none

/-- Partition `(loan _)` keys before `(proj _ _)` keys, matching `directMut ++ projMut` slot order. -/
def partitionLoanBeforeProj (ks : List (BackSlotKey × SymTy)) : List (BackSlotKey × SymTy) :=
  ks.filter (fun p => match p.1 with | .loan _ => true | _ => false) ++
  ks.filter (fun p => match p.1 with | .proj _ _ => true | _ => false)

/-- `ReleaseAbsEntriesSyms`: mirrors `ReleaseAbsEntries` while recording the sequence of
    `(ℓ, σ, ty)` triples minted by `.borrowMut` releases and `(ancId, σ, R')` ancestor links
    minted by `.projBorrows` / `.symProj` releases. -/
inductive ReleaseAbsEntriesSyms (allowNested : Bool) (releasingAid : AbsId) :
    SymState → List AbsProjEntry → List (LLBC.Loan × SymId × SymTy) →
    List (AbsId × SymId × List RegionVar) → SymState → Prop where
  | nil (Ω : SymState) :
      ReleaseAbsEntriesSyms allowNested releasingAid Ω [] [] [] Ω
  | borrowShr {Ω Ω' : SymState} {ℓ : LLBC.Loan} {ty : SymTy}
      {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)} {u : LLBC.Unnamed}
      (hfresh : Ω.AnonFresh u)
      (hrest : ReleaseAbsEntriesSyms allowNested releasingAid (Ω.setAnon u (.borrowShr ℓ ty)) es outSyms projLinks Ω') :
      ReleaseAbsEntriesSyms allowNested releasingAid Ω (.borrowShr ℓ ty :: es) outSyms projLinks Ω'
  | borrowMut {Ω Ω' : SymState} {ℓ : LLBC.Loan} {v' : SymVal} {ty : SymTy}
      {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)} {u : LLBC.Unnamed} {σ : SymId}
      (hty : v'.absBorrowMutPointeeTy? = some ty)
      (hclean : v'.hasLoans = false ∧ v'.hasBorrows = false)
      (hflat : allowNested = false → ty.hasBorrows = false)
      (hfreshAnon : Ω.AnonFresh u)
      (hfreshSym : Ω.SymFresh σ)
      (hgtSym : ∀ s ∈ Ω.allSyms, s < σ)
      (hcover : ty.hasBorrows = true → childProjLoansCover releasingAid ty Ω.abs = true)
      (hrest : ReleaseAbsEntriesSyms allowNested releasingAid
        (let Ω₁ := Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))
         if ty.hasBorrows then { Ω₁ with abs := depositChildProjLoans releasingAid σ ty Ω₁.abs }
         else Ω₁) es outSyms projLinks Ω') :
      ReleaseAbsEntriesSyms allowNested releasingAid Ω (.borrowMut ℓ v' :: es) ((ℓ, σ, ty) :: outSyms) projLinks Ω'
  | projBorrows {Ω Ω' : SymState} {σ : SymId} {ty ty' : SymTy} {R R' : List RegionVar}
      {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)} {ancId : AbsId}
      {A_anc : RegionAbs} {pre suf : List AbsProjEntry}
      (hanc : Ω.findAbs? ancId = some A_anc)
      (huniq : Ω.UniqueAbsAt ancId)
      (hentries : A_anc.entries = pre ++ [.projLoans σ ty' R'] ++ suf)
      (huniqSlot : ∀ e ∈ pre ++ suf, ¬ (e.kind = .projLoans ∧ e.symId? = some σ ∧ e.regions = R'))
      (huniqLender : ∀ B ∈ Ω.abs, B.id ≠ ancId → ∀ e ∈ B.entries,
        ¬ (e.kind = .projLoans ∧ e.symId? = some σ ∧ e.regions = R'))
      (hmask : projMaskMatch ty R ty' R' = true)
      (hrest : ReleaseAbsEntriesSyms allowNested releasingAid (Ω.updateAbsEntries ancId (pre ++ suf)) es outSyms projLinks Ω') :
      ReleaseAbsEntriesSyms allowNested releasingAid Ω (.projBorrows σ ty R :: es) outSyms ((ancId, σ, R') :: projLinks) Ω'
  | symProjBorrow {Ω Ω' : SymState} {σ : SymId} {ty ty' : SymTy} {R R' : List RegionVar}
      {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)} {ancId : AbsId}
      {A_anc : RegionAbs} {pre suf : List AbsProjEntry}
      (hanc : Ω.findAbs? ancId = some A_anc)
      (huniq : Ω.UniqueAbsAt ancId)
      (hentries : A_anc.entries = pre ++ [.symProj σ ty' R' true] ++ suf)
      (huniqSlot : ∀ e ∈ pre ++ suf,
        ¬ (e.kind = .symProj ∧ e.symId? = some σ ∧ e.regions = R' ∧ e.isActiveLoan = true))
      (huniqLender : ∀ B ∈ Ω.abs, B.id ≠ ancId → ∀ e ∈ B.entries,
        ¬ (e.kind = .symProj ∧ e.symId? = some σ ∧ e.regions = R' ∧ e.isActiveLoan = true))
      (hmask : projMaskMatch ty R ty' R' = true)
      (hrest : ReleaseAbsEntriesSyms allowNested releasingAid (Ω.updateAbsEntries ancId (pre ++ suf)) es outSyms projLinks Ω') :
      ReleaseAbsEntriesSyms allowNested releasingAid Ω (.symProj σ ty R false :: es) outSyms ((ancId, σ, R') :: projLinks) Ω'

theorem ReleaseAbsEntriesSyms.to_release {allowNested : Bool} {releasingAid : AbsId}
    {Ω Ω' : SymState} {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (h : ReleaseAbsEntriesSyms allowNested releasingAid Ω es outSyms projLinks Ω') :
    ReleaseAbsEntries allowNested releasingAid Ω es Ω' := by
  induction h with
  | nil _ => exact .nil _
  | borrowShr hfr _ ih => exact .borrowShr hfr ih
  | borrowMut hty hcl hfl hfa hfs _ hcov _ ih => exact .borrowMut hty hcl hfl hfa hfs hcov ih
  | projBorrows ha hu he hus hul hm _ ih => exact .projBorrows ha hu he hus hul hm ih
  | symProjBorrow ha hu he hus hul hm _ ih => exact .symProjBorrow ha hu he hus hul hm ih

/-- Bind released `.borrowMut` output `SymId`s into `env.vals` from `m_out`. -/
def bindReleasedMutSyms? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (m_out : SlotValMap ctx) :
    SymValEnv ctx → List (LLBC.Loan × SymId × SymTy) → Option (SymValEnv ctx)
  | Γ, [] => some Γ
  | Γ, (ℓ, σ, ty) :: rest =>
    match m_out.getTyped? (.loan ℓ) ty with
    | none => none
    | some a => bindReleasedMutSyms? ctx m_out (Γ.insert σ ty a) rest

/-- Pack a heterogeneous list of `ctx.carrier` values into `rightProdType (τs.map ctx.carrier)`. -/
def rightProdOfTypedList? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    (τs : List SymTy) → List (Σ τ : SymTy, ctx.carrier τ) →
    Option (rightProdType (τs.map ctx.carrier))
  | [], [] => some ()
  | [τ], [⟨τ', a⟩] =>
    if h : τ' = τ then some (cast (congrArg ctx.carrier h) a) else none
  | τ₁ :: τ₂ :: rest, ⟨τ', a⟩ :: vs =>
    if h : τ' = τ₁ then
      (rightProdOfTypedList? ctx (τ₂ :: rest) vs).map fun tl => (cast (congrArg ctx.carrier h) a, tl)
    else none
  | _, _ => none

def takeSlotArgForActiveTys? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (activeTys : List SymTy)
    (slotTy : SymTy) (a_slot : ctx.carrier slotTy) :
    Option (List (Σ τ : SymTy, ctx.carrier τ)) :=
  match activeTys with
  | [] => some []
  | [t₀] =>
    if h : slotTy = t₀ then some [⟨t₀, cast (congrArg ctx.carrier h) a_slot⟩]
    else if he : slotTy.eraseSlotTy = t₀.eraseSlotTy then
      some [⟨t₀, cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot⟩]
    else none
  | t₁ :: t₂ :: ts =>
    let tupTy := SymTy.tuple (t₁ :: t₂ :: ts)
    if h : slotTy = tupTy then
      some (unpackRightProd ctx (t₁ :: t₂ :: ts) (cast (ctx.carrier_tuple _) (cast (congrArg ctx.carrier h) a_slot)))
    else if he : slotTy.eraseSlotTy = tupTy.eraseSlotTy then
      some (unpackRightProd ctx (t₁ :: t₂ :: ts)
        (cast (ctx.carrier_tuple _) (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot)))
    else none

def takeSlotArgForTuple? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) (elems : List SymTy)
    (slotTy : SymTy) (a_slot : ctx.carrier slotTy) :
    Option (List (Σ τ : SymTy, ctx.carrier τ)) :=
  takeSlotArgForActiveTys? ctx (elems.filterMap (·.giveBackSlotTy? [r])) slotTy a_slot

def mergeGiveBackListAux? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (r : RegionVar)
    (mergeOne : (ty : SymTy) → ctx.carrier ty → (slotTy : SymTy) → ctx.carrier slotTy → Option (ctx.carrier ty)) :
    List SymTy → List (Σ τ : SymTy, ctx.carrier τ) → List (Σ τ : SymTy, ctx.carrier τ) →
    Option (List (Σ τ : SymTy, ctx.carrier τ))
  | [], [], _ => some []
  | e :: es, ⟨τ', a⟩ :: origRest, slots =>
    if h : τ' = e then
      let a_e : ctx.carrier e := cast (congrArg ctx.carrier h) a
      match e.giveBackSlotTy? [r], slots with
      | some _, ⟨sTy, a_s⟩ :: slotsRest => do
        let a_new ← mergeOne e a_e sTy a_s
        let tl ← mergeGiveBackListAux? ctx r mergeOne es origRest slotsRest
        return ⟨e, a_new⟩ :: tl
      | none, _ => do
        let tl ← mergeGiveBackListAux? ctx r mergeOne es origRest slots
        return ⟨e, a_e⟩ :: tl
      | some _, [] => none
    else none
  | _, _, _ => none

def mergeGiveBackSeq? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {elem t_s : SymTy}
    (f : ctx.carrier elem → ctx.carrier t_s → Option (ctx.carrier elem)) :
    List (ctx.carrier elem) → List (ctx.carrier t_s) → Option (List (ctx.carrier elem))
  | [], [] => some []
  | x :: xs, y :: ys => do
    let z ← f x y
    let zs ← mergeGiveBackSeq? ctx f xs ys
    return z :: zs
  | _, _ => none

/-- Merge a projected `slotTy` give-back value at region `r` into an existing `ctx.carrier ty`. -/
def mergeGiveBackSlot? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) :
    Nat → (ty : SymTy) → ctx.carrier ty → (slotTy : SymTy) → ctx.carrier slotTy → Option (ctx.carrier ty)
  | 0, _, a, _, _ => some a
  | fuel' + 1, ty, a, slotTy, a_slot =>
    match ty with
    | .ref ρ' inner .Mut =>
      if ρ' == r then
        if he : slotTy.eraseSlotTy = (SymTy.ref ρ' inner .Mut).eraseSlotTy then
          some (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot)
        else none
      else
        (mergeGiveBackSlot? ctx r fuel' inner (cast (ctx.carrier_ref ρ' inner .Mut) a) slotTy a_slot).map
          (cast (ctx.carrier_ref ρ' inner .Mut).symm)
    | .box inner =>
      (mergeGiveBackSlot? ctx r fuel' inner (cast (ctx.carrier_box inner) a) slotTy a_slot).map
        (cast (ctx.carrier_box inner).symm)
    | .pattern base pat =>
      (mergeGiveBackSlot? ctx r fuel' base (cast (ctx.carrier_pattern base pat) a) slotTy a_slot).map
        (cast (ctx.carrier_pattern base pat).symm)
    | .array elem len =>
      match slotTy with
      | .array t_s len' =>
        let xs := cast (ctx.carrier_array elem len) a
        let ys := cast (ctx.carrier_array t_s len') a_slot
        if xs.length == ys.length then
          (mergeGiveBackSeq? ctx (mergeGiveBackSlot? ctx r fuel' elem · t_s ·) xs ys).map
            (cast (ctx.carrier_array elem len).symm)
        else none
      | _ => none
    | .slice elem =>
      match slotTy with
      | .slice t_s =>
        let xs := cast (ctx.carrier_slice elem) a
        let ys := cast (ctx.carrier_slice t_s) a_slot
        if xs.length == ys.length then
          (mergeGiveBackSeq? ctx (mergeGiveBackSlot? ctx r fuel' elem · t_s ·) xs ys).map
            (cast (ctx.carrier_slice elem).symm)
        else none
      | _ => none
    | .tuple elems =>
      match takeSlotArgForTuple? ctx r elems slotTy a_slot with
      | none => none
      | some slots =>
        let origVals := unpackRightProd ctx elems (cast (ctx.carrier_tuple elems) a)
        match mergeGiveBackListAux? ctx r (mergeGiveBackSlot? ctx r fuel') elems origVals slots with
        | none => none
        | some merged =>
          (rightProdOfTypedList? ctx elems merged).map (cast (ctx.carrier_tuple elems).symm)
    | .adt id rs ts cs trs =>
      if ((SymTy.adt id rs ts cs trs).giveBackSlotTy? [r]).isSome then
        if he : slotTy.eraseSlotTy = (SymTy.adt id rs ts cs trs).eraseSlotTy then
          some (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot)
        else none
      else some a
    | _ => some a
termination_by fuel _ _ _ _ => fuel

def extractGiveBackSeq? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {elem t_s : SymTy}
    (f : ctx.carrier elem → Option (ctx.carrier t_s)) :
    List (ctx.carrier elem) → Option (List (ctx.carrier t_s))
  | [] => some []
  | x :: xs => do
    let y ← f x
    let ys ← extractGiveBackSeq? ctx f xs
    return y :: ys

def extractGiveBackActive? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (r : RegionVar)
    (extractOne : (ty : SymTy) → ctx.carrier ty → (slotTy : SymTy) → Option (ctx.carrier slotTy)) :
    List SymTy → List (Σ τ : SymTy, ctx.carrier τ) → Option (List (Σ τ : SymTy, ctx.carrier τ))
  | [], [] => some []
  | e :: es, ⟨τ', a_e⟩ :: rest => do
    let tl ← extractGiveBackActive? ctx r extractOne es rest
    match e.giveBackSlotTy? [r] with
    | none => some tl
    | some sTy =>
      if h : τ' = e then
        (extractOne e (cast (congrArg ctx.carrier h) a_e) sTy).map fun a_s => ⟨sTy, a_s⟩ :: tl
      else none
  | _, _ => none

/-- Extract the projected `slotTy` give-back carrier at region `r` directly from an un-expanded `ctx.carrier ty`. -/
def extractGiveBackSlotFromCarrier? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) :
    Nat → (ty : SymTy) → ctx.carrier ty → (slotTy : SymTy) → Option (ctx.carrier slotTy)
  | 0, _, _, _ => none
  | fuel' + 1, ty, a, slotTy =>
    match ty with
    | .ref ρ' inner .Mut =>
      if ρ' == r then
        if he : (SymTy.ref ρ' inner .Mut).eraseSlotTy = slotTy.eraseSlotTy then
          some (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a)
        else none
      else
        extractGiveBackSlotFromCarrier? ctx r fuel' inner (cast (ctx.carrier_ref ρ' inner .Mut) a) slotTy
    | .box inner =>
      extractGiveBackSlotFromCarrier? ctx r fuel' inner (cast (ctx.carrier_box inner) a) slotTy
    | .pattern base pat =>
      extractGiveBackSlotFromCarrier? ctx r fuel' base (cast (ctx.carrier_pattern base pat) a) slotTy
    | .array elem len =>
      match slotTy with
      | .array t_s len' =>
        let xs := cast (ctx.carrier_array elem len) a
        (extractGiveBackSeq? ctx (extractGiveBackSlotFromCarrier? ctx r fuel' elem · t_s) xs).map
          (cast (ctx.carrier_array t_s len').symm)
      | _ => none
    | .slice elem =>
      match slotTy with
      | .slice t_s =>
        let xs := cast (ctx.carrier_slice elem) a
        (extractGiveBackSeq? ctx (extractGiveBackSlotFromCarrier? ctx r fuel' elem · t_s) xs).map
          (cast (ctx.carrier_slice t_s).symm)
      | _ => none
    | .tuple elems =>
      let origVals := unpackRightProd ctx elems (cast (ctx.carrier_tuple elems) a)
      match extractGiveBackActive? ctx r (extractGiveBackSlotFromCarrier? ctx r fuel') elems origVals with
      | none => none
      | some [] => none
      | some [⟨t₀, a₀⟩] =>
        if he : t₀.eraseSlotTy = slotTy.eraseSlotTy then
          some (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a₀)
        else none
      | some (p₁ :: p₂ :: ps) =>
        let ts := (p₁ :: p₂ :: ps).map Sigma.fst
        match rightProdOfTypedList? ctx ts (p₁ :: p₂ :: ps) with
        | none => none
        | some tup =>
          if he : (SymTy.tuple ts).eraseSlotTy = slotTy.eraseSlotTy then
            some (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) (cast (ctx.carrier_tuple ts).symm tup))
          else none
    | .adt id rs ts cs trs =>
      if ((SymTy.adt id rs ts cs trs).giveBackSlotTy? [r]).isSome then
        if he : (SymTy.adt id rs ts cs trs).eraseSlotTy = slotTy.eraseSlotTy then
          some (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a)
        else none
      else none
    | _ => none
termination_by fuel _ _ _ => fuel

def collectActiveProjSlots? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) (m : SlotValMap ctx) :
    List (SymId × SymTy) → Option (List (Σ τ : SymTy, ctx.carrier τ))
  | [] => some []
  | (σ_f, ty_f) :: rest => do
    let tl ← collectActiveProjSlots? ctx r m rest
    match ty_f.giveBackSlotTy? [r] with
    | none => some tl
    | some slotTy =>
      match m.getTyped? (.proj σ_f r) slotTy with
      | some a => some (⟨slotTy, a⟩ :: tl)
      | none => none

def packActiveProjTuple {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (r : RegionVar)
    (fields : List (SymId × SymTy)) (_origVals : List (Σ τ : SymTy, ctx.carrier τ))
    (m : SlotValMap ctx) : SlotValMap ctx :=
  match collectActiveProjSlots? ctx r m fields with
  | none | some [] => m
  | some [⟨ty_s, a⟩] => m.insert (.proj σ r) ty_s a
  | some (p₁ :: p₂ :: ps) =>
    let ts := (p₁ :: p₂ :: ps).map Sigma.fst
    match rightProdOfTypedList? ctx ts (p₁ :: p₂ :: ps) with
    | some tup => m.insert (.proj σ r) (.tuple ts) (cast (ctx.carrier_tuple ts).symm tup)
    | none => m

def prePackBoxBacks {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (abs : List RegionAbs) (σ σ' : SymId) (innerTy : SymTy)
    (env : SymExecEnv ctx) : SymExecEnv ctx :=
  abs.foldl (fun envAcc A =>
    let regs := A.entries.flatMap fun
      | .projLoans σ₀ (.box _) R => if σ₀ == σ then R else []
      | _ => []
    if regs.isEmpty then envAcc
    else
      envAcc.preMapBack A.id fun m =>
        regs.foldl (fun acc r =>
          match innerTy.giveBackSlotTy? [r] with
          | some ty_r =>
            match acc.getTyped? (.proj σ' r) ty_r with
            | some a => acc.insert (.proj σ r) ty_r a
            | none => acc
          | none => acc) m) env

def prePackTupleBacks {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (abs : List RegionAbs) (σ : SymId)
    (σs : List SymId) (elemTys : List SymTy) (origTup : rightProdType (elemTys.map ctx.carrier))
    (env : SymExecEnv ctx) : SymExecEnv ctx :=
  let origVals := unpackRightProd ctx elemTys origTup
  abs.foldl (fun envAcc A =>
    let regs := A.entries.flatMap fun
      | .projLoans σ₀ (.tuple _) R => if σ₀ == σ then R else []
      | _ => []
    if regs.isEmpty then envAcc
    else
      envAcc.preMapBack A.id fun m =>
        regs.foldl (fun acc r => packActiveProjTuple ctx σ r (σs.zip elemTys) origVals acc) m) env

def collectAdtUpdFields? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) (acc : SlotValMap ctx) :
    List ((SymId × SymTy) × (Σ τ : SymTy, ctx.carrier τ)) →
    Option (List (Σ τ : SymTy, ctx.carrier τ))
  | [] => some []
  | ((σ_f, ty_f), ⟨τ', a_f⟩) :: rest => do
    let tl ← collectAdtUpdFields? ctx r acc rest
    if h : τ' = ty_f then
      let a_orig : ctx.carrier ty_f := cast (congrArg ctx.carrier h) a_f
      match ty_f.giveBackSlotTy? [r] with
      | none => some (⟨ty_f, a_orig⟩ :: tl)
      | some slotTy =>
        let a_slot ← acc.getTyped? (.proj σ_f r) slotTy
        let a_upd ← mergeGiveBackSlot? ctx r 32 ty_f a_orig slotTy a_slot
        some (⟨ty_f, a_upd⟩ :: tl)
    else none

def prePackAdtBacks {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (abs : List RegionAbs) (σ : SymId)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (vid? : Option VariantId) (fieldTys : List SymTy) (origTup : rightProdType (fieldTys.map ctx.carrier))
    (fields : List (SymId × SymTy)) (env : SymExecEnv ctx) : SymExecEnv ctx :=
  let adtTy : SymTy := .adt id rs ts cs trs
  let origVals := unpackRightProd ctx fieldTys origTup
  abs.foldl (fun envAcc A =>
    let regs := A.entries.flatMap fun
      | .projLoans σ₀ ty R => if σ₀ == σ && ty.eqUpToErasedRegions adtTy then R else []
      | _ => []
    if regs.isEmpty then envAcc
    else
      envAcc.preMapBack A.id fun m =>
        regs.foldl (fun acc r =>
          match adtTy.giveBackSlotTy? [r] with
          | none => acc
          | some slotAdtTy =>
            match collectAdtUpdFields? ctx r acc (fields.zip origVals) with
            | none => acc
            | some updVals =>
              match rightProdOfTypedList? ctx fieldTys updVals with
              | none => acc
              | some tup' =>
                let packed? := match vid? with
                  | none => ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup'
                  | some vid => ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup'
                match packed? with
                | some a_new =>
                  if he : adtTy.eraseSlotTy = slotAdtTy.eraseSlotTy then
                    acc.insert (.proj σ r) slotAdtTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_new)
                  else acc
                | none => acc) m) env

def splitPendingRelayAtSlot {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) :
    Nat → SymVal → (ty : SymTy) → (slotTy : SymTy) → ctx.carrier slotTy →
    SlotValMap ctx → SlotValMap ctx
  | 0, _, _, _, _, acc => acc
  | fuel' + 1, v, ty, slotTy, a_slot, acc =>
    match v, ty with
    | .borrowMut ℓ_in w, .ref ρ' ty' .Mut =>
      if ρ' == r then
        if he : slotTy.eraseSlotTy = ty'.eraseSlotTy then
          acc.insert (.loan ℓ_in) ty' (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot)
        else acc
      else splitPendingRelayAtSlot ctx r fuel' w ty' slotTy a_slot acc
    | .symB σ_in _, _ =>
      if ty.containsRegion r then acc.insert (.proj σ_in r) slotTy a_slot else acc
    | .box w, .box ty' => splitPendingRelayAtSlot ctx r fuel' w ty' slotTy a_slot acc
    | .box w, .pattern base _ => splitPendingRelayAtSlot ctx r fuel' (.box w) base slotTy a_slot acc
    | w, .pattern base _ => splitPendingRelayAtSlot ctx r fuel' w base slotTy a_slot acc
    | .tuple vs, .tuple ts =>
      let activePairs := (vs.zip ts).filter (fun (_, t) => (t.giveBackSlotTy? [r]).isSome)
      match takeSlotArgForTuple? ctx r ts slotTy a_slot with
      | none => acc
      | some slotVals =>
        (activePairs.zip slotVals).foldl (fun mAcc ((vᵢ, tᵢ), ⟨sTy, aᵢ⟩) =>
          splitPendingRelayAtSlot ctx r fuel' vᵢ tᵢ sTy aᵢ mAcc) acc
    | .array _ vs, .array ty' _ =>
      match slotTy with
      | .array t_s len' =>
        let as_list := cast (ctx.carrier_array t_s len') a_slot
        (vs.zip as_list).foldl (fun mAcc (vᵢ, aᵢ) =>
          splitPendingRelayAtSlot ctx r fuel' vᵢ ty' t_s aᵢ mAcc) acc
      | _ => acc
    | .slice _ vs, .slice ty' =>
      match slotTy with
      | .slice t_s =>
        let as_list := cast (ctx.carrier_slice t_s) a_slot
        (vs.zip as_list).foldl (fun mAcc (vᵢ, aᵢ) =>
          splitPendingRelayAtSlot ctx r fuel' vᵢ ty' t_s aᵢ mAcc) acc
      | _ => acc
    | _, _ => acc

mutual
  def symValFuelSize : SymVal → Nat
    | .box inner | .borrowMut _ inner | .loanShr _ inner => 1 + symValFuelSize inner
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs => 1 + symValListFuelSize fs
    | _ => 1

  def symValListFuelSize : List SymVal → Nat
    | [] => 0
    | f :: fs => symValFuelSize f + symValListFuelSize fs
end

mutual
  def symTyFuelSize : SymTy → Nat
    | .ref _ inner _ | .box inner | .pattern inner _ | .array inner _ | .slice inner =>
      1 + symTyFuelSize inner
    | .tuple elems => 1 + symTyListFuelSize elems
    | .adt _ _ ts _ _ => 1 + symTyListFuelSize ts
    | _ => 1

  def symTyListFuelSize : List SymTy → Nat
    | [] => 0
    | t :: ts => symTyFuelSize t + symTyListFuelSize ts
end

def splitPendingOuterMapAux {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (R : List RegionVar) :
    Nat → (v : SymVal) → (ty : SymTy) → ctx.carrier ty → SlotValMap ctx → SlotValMap ctx
  | 0, _, _, _, acc => acc
  | fuel' + 1, v, .pattern base pat, a, acc =>
    splitPendingOuterMapAux ctx R fuel' v base (cast (ctx.carrier_pattern base pat) a) acc
  | _ + 1, .symB σ _, ty_s, a_s, acc =>
    if !ty_s.containsAnyRegion R then
      (ty_s.allRegions.eraseDups.filter (· != .erased)).foldl (fun acc' r =>
        match ty_s.giveBackSlotTy? [r] with
        | some slotTy =>
          match extractGiveBackSlotFromCarrier? ctx r (symTyFuelSize ty_s + 32) ty_s a_s slotTy with
          | some a_slot => acc'.insert (.proj σ r) slotTy a_slot
          | none => acc'
        | none => acc') acc
    else acc
  | fuel' + 1, .borrowMut _ w, .ref ρ' ty' .Mut, a, acc =>
    splitPendingOuterMapAux ctx R fuel' w ty' (cast (ctx.carrier_ref ρ' ty' .Mut) a) acc
  | fuel' + 1, .box w, .box ty', a, acc =>
    splitPendingOuterMapAux ctx R fuel' w ty' (cast (ctx.carrier_box ty') a) acc
  | fuel' + 1, .tuple vs, .tuple ts, a, acc =>
    let xs := unpackRightProd ctx ts (cast (ctx.carrier_tuple ts) a)
    ((vs.zip ts).zip xs).foldl (fun acc' ((vᵢ, tᵢ), ⟨τ', aᵢ⟩) =>
      if h : τ' = tᵢ then
        splitPendingOuterMapAux ctx R fuel' vᵢ tᵢ (cast (congrArg ctx.carrier h) aᵢ) acc'
      else acc') acc
  | fuel' + 1, .array _ vs, .array elem len, a, acc =>
    let xs := cast (ctx.carrier_array elem len) a
    (vs.zip xs).foldl (fun acc' (vᵢ, aᵢ) =>
      splitPendingOuterMapAux ctx R fuel' vᵢ elem aᵢ acc') acc
  | fuel' + 1, .slice _ vs, .slice elem, a, acc =>
    let xs := cast (ctx.carrier_slice elem) a
    (vs.zip xs).foldl (fun acc' (vᵢ, aᵢ) =>
      splitPendingOuterMapAux ctx R fuel' vᵢ elem aᵢ acc') acc
  | _, _, _, _, acc => acc

def splitPendingOuterMap {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (R : List RegionVar)
    (v_inner : SymVal) (ty_in : SymTy) (a : ctx.carrier ty_in) : SlotValMap ctx :=
  splitPendingOuterMapAux ctx R (symValFuelSize v_inner + symTyFuelSize ty_in + 1) v_inner ty_in a
    (SlotValMap.empty ctx)

def splitPendingPostMap {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (ℓ_orig : LLBC.Loan) (regs : List RegionVar)
    (v_inner : SymVal) (ty_in : SymTy) (m_out : SlotValMap ctx) : SlotValMap ctx :=
  let m_clean : SlotValMap ctx :=
    (regs.filter fun r => (ty_in.giveBackSlotTy? [r]).isSome).foldl
      (fun acc r => acc.erase (.loanInner ℓ_orig r)) m_out
  regs.foldl (fun acc r =>
    match ty_in.giveBackSlotTy? [r] with
    | some slotTy =>
      match m_out.getTyped? (.loanInner ℓ_orig r) slotTy with
      | some a_slot =>
        splitPendingRelayAtSlot ctx r (symValFuelSize v_inner + symTyFuelSize ty_in + 1)
          v_inner ty_in slotTy a_slot acc
      | none => acc
    | none => acc) m_clean

/-- Execute an ended abstraction's single-shot backward closure `env.backs aid (SlotValMap.empty ctx)`,
    bind every minted output `SymId` into `env.vals` (emitting `ITree.ub` if missing), partially
    apply released `.proj` slots into ancestor abstractions `projLinks`, and wire edge / inner-loan
    inputs onto surviving children `childIds`. -/
def execEndAbsBack {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (aid : AbsId)
    (outSyms : List (LLBC.Loan × SymId × SymTy))
    (projLinks : List (AbsId × SymId × List RegionVar) := [])
    (childIds : List AbsId := [])
    (env : SymExecEnv ctx) : ITree (termE ⊕ₑ Eff) (SymExecEnv ctx) := do
  let m_out ← env.backs aid (SlotValMap.empty ctx)
  match bindReleasedMutSyms? ctx m_out env.vals outSyms with
  | none => Aeneas.ITree.ub "missing abs backward output for loan"
  | some Γ' =>
    let env₁ := { (env.removeBack aid) with vals := Γ' }
    let env₂ := projLinks.foldl (fun eAcc (ancId, σ, R') =>
      let m_proj : SlotValMap ctx := fun
        | .proj σ' r => if σ' == σ && R'.contains r then m_out (.proj σ' r) else none
        | _ => none
      eAcc.partialApplyMap ancId m_proj) env₁
    let env₃ := childIds.foldl (fun eAcc cid =>
      let m_edge : SlotValMap ctx := fun
        | .edge p c k => if p == aid && c == cid then m_out (.edge p c k) else none
        | .outerToPipe ℓ r => m_out (.outerToPipe ℓ r)
        | _ => none
      let routeProjToInner (m_c : SlotValMap ctx) : SlotValMap ctx :=
        outSyms.foldl (fun acc (ℓ, σ, ty) =>
          if ty.hasBorrows then
            (ty.allRegions.eraseDups.filter (· != .erased)).foldl (fun acc₂ r =>
              match ty.giveBackSlotTy? [r] with
              | some ty_r =>
                match acc₂.getTyped? (.proj σ r) ty_r with
                | some a_r => acc₂.insert (.loanInner (env.innerOrigin ℓ) r) ty_r a_r
                | none => acc₂
              | none => acc₂) acc
          else acc) m_c
      eAcc.preMapBack cid (fun m_c => m_edge.union (routeProjToInner m_c))) env₂
    pure env₃

/-- Update `env.vals` when `endMutLoanLocal` closes an `unsizeArrayMut` borrow
    (`.loanMut ℓ (.array elemTy len)` against `.borrowMut ℓ (.sym σ (.slice elemTy'))`) by
    binding `σ` at `.array elemTy len` after checking `eraseSlotTy` and length `len`. -/
def endMutLoanLocalEnv {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (ty : SymTy) (v_in : SymVal)
    (env : SymExecEnv ctx) : ITree (termE ⊕ₑ Eff) (SymExecEnv ctx) :=
  match ty, v_in with
  | .array elemTy len, .sym σ (.slice elemTy')
  | .array elemTy len, .symB σ (.slice elemTy') =>
    match env.vals σ (.slice elemTy') with
    | some a_sl =>
      if he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy then
        let xs : List (ctx.carrier elemTy') := cast (ctx.carrier_slice elemTy') a_sl
        if xs.length == len then
          let xs' : List (ctx.carrier elemTy) :=
            cast (congrArg List (ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
          let a_arr' : ctx.carrier (.array elemTy' len) := cast (ctx.carrier_array elemTy' len).symm xs
          let a_arr : ctx.carrier (.array elemTy len) := cast (ctx.carrier_array elemTy len).symm xs'
          pure ((env.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr)
        else Aeneas.ITree.ub "endMutLoanLocal length mismatch"
      else Aeneas.ITree.ub "endMutLoanLocal carrier mismatch"
    | none => Aeneas.ITree.ub "missing endMutLoanLocal slice sym"
  | _, _ => pure env

/-- Output `(BackSlotKey, SymTy)` pairs extracted from a single `AbsProjEntry` (definitionally equal to `absOutKeysOfEntry`). -/
def symAbsOutKeysOfEntry : AbsProjEntry → List (BackSlotKey × SymTy)
  | .borrowMut ℓ v => (v.absBorrowMutPointeeTy?).toList.map fun τ => (.loan ℓ, τ)
  | .projBorrows σ τ rs => rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)
  | .symProj σ τ rs false => rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)
  | _ => []

/-- Single-step `ITree`-coupled borrow reorganization (`ReorgOneWithEnv`), updating `SymExecEnv`
    genuinely for `endMutLoan`, `expandSym*`, and `endAbs*` (`[P1-3]`, `[P1-6]`). -/
inductive ReorgOneWithEnv {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx) :
    SymState → SymState → (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop where
  | endShrLoan {Ω Ω' : SymState} {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
      (hloan : h_loan.read? Ω = some (.loanShr ℓ snap))
      (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (hnoSelf : snap.containsLoan ℓ = false)
      (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
      (hupd : h_loan.replaceWithVal? Ω snap = some Ω') :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω' (fun env => pure env)
  | endShrBorHole {Ω Ω' : SymState} {h_bor : SymHole} {v v_bot : SymVal}
      (hlook : h_bor.read? Ω = some v)
      (hv : (∃ ℓ ty, v = .borrowShr ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Shared)) ∨
            (∃ ℓ ty, v = .borrowRes ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Mut)) ∨
            (∃ ty, v = .borrowFake ty ∧ v_bot = .bot (.ref .erased ty .Shared)))
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hupd : h_bor.write? Ω v_bot = some Ω') :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω' (fun env => pure env)
  | activateResBor {Ω Ω₁ Ω₂ Ω₃ Ω' : SymState} {h_loan h_bor : SymHole}
      {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal}
      (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
      (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
      (hcompat : (ty_loan = ty_bor ∧ v_bor = v) ∨
        ∃ elemTy elemTy' elemTy₀ es,
          ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
          v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧
          elemTy'.eqUpToRegions elemTy = true)
      (hnotInShrLoan : h_loan.insideLoanShr = false)
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hvalid : v.canEndMutBor = true)
      (hclear₁ : h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) = some Ω₁)
      (hclear₂ : h_loan.write? Ω₁ v = some Ω₂) (hfresh : Ω₂.LoanFresh ℓ)
      (hupd₁ : h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃)
      (hupd₂ : h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω') :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω' (fun env => pure env)
  | splitPendingMutBorrow {Ω Ω₁ Ω₂ : SymState} {outerId pipeId : AbsId}
      {idx : Nat} {h_bor : SymHole} {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
      {R_reg : List RegionVar} {A_pipe : RegionAbs}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty_in))
      (hne : outerId ≠ pipeId)
      (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
      (huniqOuter : Ω.UniqueAbsAt outerId)
      (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hborTy : ty_in.hasBorrows = true ∧ ty_in.flatMut = true)
      (hvalid : v_inner.canSplitPendingMut = true ∧
        (boxDerefPtrPlacesInVal v_inner).isEmpty = true ∧ noBoxDerefIntoMutHole Ω h_bor = true)
      (hsplitOK : splitPendingArgOK R_reg v_inner ty_in = true)
      (hreg : R_reg.Nodup ∧ .erased ∉ R_reg)
      (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
      (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
      (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
        (splitPendingByTy R_reg v_inner ty_in).1 = some Ω₂)
      (hpipe : Ω₂.findAbs? pipeId = some A_pipe) (huniqPipe : Ω₂.UniqueAbsAt pipeId)
      (hparent : outerId ∈ A_pipe.parents)
      (huniqPipeReg : ∀ r ∈ R_reg,
        (Ω.abs.countP fun P => P.parents.contains outerId && P.regions.contains r) == 1)
      (hpipe_regs : ∃ A_p, Ω.findAbs? pipeId = some A_p ∧ ∀ r ∈ R_reg, r ∈ A_p.regions)
      (hcover_regs : ∃ A_outer, Ω.findAbs? outerId = some A_outer ∧
        ∀ r ∈ ty_in.allRegions, r ≠ .erased → (ty_in.giveBackSlotTy? [r]).isSome → r ∈ A_outer.regions ++ R_reg)
      (hvo_no_out : ∀ outerEs, valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs →
        outerEs.flatMap symAbsOutKeysOfEntry = [])
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω env.vals v_inner ty_in a) :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω (Ω₂.updateAbsEntries pipeId
        (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2))
        (fun env => match valOf env with
          | none => Aeneas.ITree.ub "missing splitPendingMutBorrow value"
          | some a =>
            let vo := (splitPendingByTy R_reg v_inner ty_in).1
            let env_pa := env.partialApplyKey outerId (.loan ℓ) ty_in a
            let env₁ :=
              if vo.hasBorrows then
                env_pa.postMapBack outerId
                  (fun m_out => (splitPendingOuterMap ctx R_reg v_inner ty_in a).union m_out)
              else env_pa
            pure (env₁.postMapBack pipeId
              (splitPendingPostMap ctx (env.innerOrigin ℓ) R_reg v_inner ty_in)))
  | splitPendingMutBorrowMulti {Ω Ω₁ Ω₂ : SymState} {outerId : AbsId}
      {idx : Nat} {h_bor : SymHole} {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
      {targets : List SplitPendingTarget}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty_in))
      (htargets_ne : targets ≠ []) (htargets_nd : (targets.map SplitPendingTarget.pipeId).Nodup)
      (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
      (htargets_reg : ∀ t ∈ targets, t.R_reg.Nodup ∧ .erased ∉ t.R_reg)
      (hnes : ∀ t ∈ targets, outerId ≠ t.pipeId)
      (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
      (huniqOuter : Ω.UniqueAbsAt outerId)
      (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hborTy : ty_in.hasBorrows = true ∧ ty_in.nestedMutShapeOk = true)
      (hvalid : v_inner.canSplitPendingMut = true ∧
        (boxDerefPtrPlacesInVal v_inner).isEmpty = true ∧ noBoxDerefIntoMutHole Ω h_bor = true)
      (hsplitOK : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
      (htargetNoOverlap : ∀ t ∈ targets, splitPendingTargetNoOverlap t.R_reg v_inner ty_in = true)
      (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
      (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
      (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
        (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some Ω₂)
      (hpipes : ∀ t ∈ targets, ∃ A_pipe,
        Ω₂.findAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧ outerId ∈ A_pipe.parents)
      (huniqPipeReg : ∀ t ∈ targets, ∀ r ∈ t.R_reg,
        (Ω.abs.countP fun P => P.parents.contains outerId && P.regions.contains r) == 1)
      (hpipe_regs : ∀ t ∈ targets, ∃ A_p, Ω.findAbs? t.pipeId = some A_p ∧ ∀ r ∈ t.R_reg, r ∈ A_p.regions)
      (hcover_regs : ∃ A_outer, Ω.findAbs? outerId = some A_outer ∧
        ∀ r ∈ ty_in.allRegions, r ≠ .erased → (ty_in.giveBackSlotTy? [r]).isSome →
          r ∈ A_outer.regions ++ targets.flatMap SplitPendingTarget.R_reg)
      (hvo_no_out : ∀ outerEs, valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some outerEs →
        outerEs.flatMap symAbsOutKeysOfEntry = [])
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω env.vals v_inner ty_in a) :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω (updateAbsListMultiSplit Ω₂ targets v_inner ty_in)
        (fun env => match valOf env with
          | none => Aeneas.ITree.ub "missing splitPendingMutBorrowMulti value"
          | some a =>
            let R_all := targets.flatMap SplitPendingTarget.R_reg
            let vo := (splitPendingByTyDag R_all v_inner ty_in).1
            let env_pa := env.partialApplyKey outerId (.loan ℓ) ty_in a
            let env₁ :=
              if vo.hasBorrows then
                env_pa.postMapBack outerId
                  (fun m_out => (splitPendingOuterMap ctx R_all v_inner ty_in a).union m_out)
              else env_pa
            let ℓ_orig := env.innerOrigin ℓ
            pure (targets.foldl (fun envAcc t =>
              envAcc.postMapBack t.pipeId
                (splitPendingPostMap ctx ℓ_orig t.R_reg v_inner ty_in)) env₁))
  | endMutLoanLocal {Ω Ω₁ Ω' : SymState} {h_loan : SymLoanTarget} {h_bor : SymHole}
      {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
      (hloc : h_loan.absId? = none)
      (hloan : h_loan.read? Ω = some (.loanMut ℓ ty))
      (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
      (hnotInShrLoan : h_loan.insideLoanShr = false)
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hvalid : v_in.canEndMutBor = true)
      (hcoerce : coerceEndedMutVal ty v_in = some v_out)
      (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
      (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
      (hupd₂ : h_loan.replaceWithVal? Ω₁ v_out = some Ω') :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω' (endMutLoanLocalEnv ctx ty v_in)
  | endMutLoanAbs {Ω Ω₁ Ω' : SymState} {aid : AbsId} {idx : Nat} {C : SymValCtx}
      {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hloan : (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanMut ℓ ty))
      (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
      (hnotInShrLoan : (SymLoanTarget.absHole aid idx C).insideLoanShr = false)
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hvalid : v_in.canEndMutBor = true)
      (huniqLoan : Ω.UniqueAbsAt aid)
      (hplainAbs : v_in.isPlain = true)
      (hcoerce : coerceEndedMutVal ty v_in = some v_out)
      (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
      (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
      (hupd₂ : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω₁ v_out = some Ω')
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω env.vals v_in ty a) :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω'
        (fun env => match valOf env with
          | some a => pure (env.partialApplyKey aid (.loan ℓ) ty a)
          | none => Aeneas.ITree.ub "missing endMutLoan value")
  | expandSymTuple {Ω Ω' : SymState} {t : SymLoanTarget} {σ : SymId}
      {elemTys : List SymTy} {σs : List SymId}
      (hlook : t.read? Ω = some (.sym σ (.tuple elemTys)))
      (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
      (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
      (hnoBor : ∀ ty ∈ elemTys, ty.hasBorrows = false ∧ ty.isSlice = false)
      (hlen : σs.length = elemTys.length)
      (hnodup : σs.Nodup)
      (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
      (hupd : t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)) = some Ω') :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω'
        (fun env => match env.vals σ (.tuple elemTys) with
          | none => Aeneas.ITree.ub "missing sym tuple"
          | some a_tup =>
            let tup := cast (ctx.carrier_tuple elemTys) a_tup
            match bindSymsRightProd? ctx σs elemTys tup env.vals with
            | some Γ' => pure (env.withVals (fun _ => Γ'))
            | none => Aeneas.ITree.ub "tuple arity mismatch")
  | expandSymBTuple {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ : SymId}
      {elemTys : List SymTy} {σs : List SymId}
      (hlook : t.read? Ω = some (.symB σ (.tuple elemTys)))
      (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
      (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
      (hlen : σs.length = elemTys.length)
      (hnodup : σs.Nodup)
      (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
      (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans ∧
          (SymTy.tuple ts').eqUpToRegions (.tuple elemTys) = true) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple elemTys).containsRegion ρ = true))
      (hupd : t.replaceWithVal? Ω
        (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) = some Ω₁) :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω
        { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } }
        (fun env => match env.vals σ (.tuple elemTys) with
          | none => Aeneas.ITree.ub "missing symB tuple"
          | some a_tup =>
            let tup := cast (ctx.carrier_tuple elemTys) a_tup
            match bindSymsRightProd? ctx σs elemTys tup env.vals with
            | some Γ' =>
              pure (prePackTupleBacks ctx Ω₁.abs σ σs elemTys tup (env.withVals (fun _ => Γ')))
            | none => Aeneas.ITree.ub "tuple arity mismatch")
  | expandSymStruct {Ω Ω' : SymState} {t : SymLoanTarget} {σ : SymId}
      {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
      {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
      {σs : List SymId}
      (hlook : t.read? Ω = some (.sym σ (.adt id rs ts cs trs)))
      (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
      (hnonHole : (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
        (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in)))
      (hadt : structAdtFields? krate opaqueAdts id rs ts cs trs = some (var?, fieldTys))
      (hnoBor : (SymTy.adt id rs ts cs trs).hasBorrows = false ∧
        ∀ ty ∈ fieldTys, ty.hasBorrows = false ∧ ty.isSlice = false)
      (hlen : σs.length = fieldTys.length)
      (hnodup : σs.Nodup)
      (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
      (hupd : t.replaceWithVal? Ω
        (let fs := (σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty
         match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs) = some Ω') :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω'
        (fun env => match env.vals σ (.adt id rs ts cs trs) with
          | none => Aeneas.ITree.ub "missing sym struct"
          | some a_adt =>
            match var? with
            | none =>
              match ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt with
              | some tup =>
                match bindSymsRightProd? ctx σs fieldTys tup env.vals with
                | some Γ' => pure (env.withVals (fun _ => Γ'))
                | none => Aeneas.ITree.ub "struct arity mismatch"
              | none => Aeneas.ITree.ub "unpackStruct failed"
            | some _ =>
              match ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt with
              | some (_, _, ⟨fts, tup⟩) =>
                match bindSymPairsTyped? ctx (σs.zip fieldTys) (unpackRightProd ctx fts tup) env.vals with
                | some Γ' => pure (env.withVals (fun _ => Γ'))
                | none => Aeneas.ITree.ub "variant struct arity mismatch"
              | none => Aeneas.ITree.ub "unpackVariant failed")
  | expandSymBStruct {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ : SymId}
      {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
      {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
      {σs : List SymId}
      (hlook : t.read? Ω = some (.symB σ (.adt id rs ts cs trs)))
      (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
      (hnonHole : (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
        (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in)))
      (hadt : structAdtFields? krate opaqueAdts id rs ts cs trs = some (var?, fieldTys))
      (hlen : σs.length = fieldTys.length)
      (hnodup : σs.Nodup)
      (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
      (hsub : ∀ tᵢ ∈ fieldTys, ∀ ρ ∈ tᵢ.allRegions,
        ρ = .erased ∨ (SymTy.adt id rs ts cs trs).containsRegion ρ = true)
      (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ id' rs' ts' cs' trs', e.ty? = some (.adt id' rs' ts' cs' trs') ∧ e.kind = .projLoans ∧
          (SymTy.adt id' rs' ts' cs' trs').eqUpToRegions (.adt id rs ts cs trs) = true) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple fieldTys).containsRegion ρ = true))
      (hupd : t.replaceWithVal? Ω
        (let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
         match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs) = some Ω₁) :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω
        { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } }
        (fun env => match env.vals σ (.adt id rs ts cs trs) with
          | none => Aeneas.ITree.ub "missing symB struct"
          | some a_adt =>
            match var? with
            | none =>
              match ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt with
              | some tup =>
                match bindSymsRightProd? ctx σs fieldTys tup env.vals with
                | some Γ' =>
                  pure (prePackAdtBacks ctx Ω₁.abs σ id rs ts cs trs none fieldTys tup
                    (σs.zip fieldTys) (env.withVals (fun _ => Γ')))
                | none => Aeneas.ITree.ub "struct arity mismatch"
              | none => Aeneas.ITree.ub "unpackStruct failed"
            | some (vid, _) =>
              match ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt with
              | some (_, _, ⟨fts, tup⟩) =>
                match bindSymPairsTyped? ctx (σs.zip fieldTys) (unpackRightProd ctx fts tup) env.vals with
                | some Γ' =>
                  pure (prePackAdtBacks ctx Ω₁.abs σ id rs ts cs trs (some vid) fts tup
                    (σs.zip fieldTys) (env.withVals (fun _ => Γ')))
                | none => Aeneas.ITree.ub "variant struct arity mismatch"
              | none => Aeneas.ITree.ub "unpackVariant failed")
  | expandSymBox {Ω Ω' : SymState} {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy}
      (hlook : t.read? Ω = some (.sym σ (.box innerTy)))
      (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
      (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
      (hnoBor : innerTy.hasBorrows = false ∧ innerTy.isSlice = false)
      (hfresh : Ω.SymFresh σ')
      (hupd : t.replaceWithVal? Ω (.box (.sym σ' innerTy)) = some Ω') :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω'
        (fun env => match env.vals σ (.box innerTy) with
          | some a_box => pure (env.insertVal σ' innerTy (cast (ctx.carrier_box innerTy) a_box))
          | none => Aeneas.ITree.ub "missing sym box")
  | expandSymBBox {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy}
      (hlook : t.read? Ω = some (.symB σ (.box innerTy)))
      (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
      (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
      (hfresh : Ω.SymFresh σ')
      (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans ∧
          (SymTy.box bt).eqUpToRegions (.box innerTy) = true) ∧
        (∀ ρ ∈ e.regions, innerTy.containsRegion ρ = true))
      (hupd : t.replaceWithVal? Ω (.box (SymVal.mkSym σ' innerTy)) = some Ω₁) :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω
        { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } }
        (fun env => match env.vals σ (.box innerTy) with
          | some a_box =>
            let env₁ := env.insertVal σ' innerTy (cast (ctx.carrier_box innerTy) a_box)
            pure (prePackBoxBacks ctx Ω₁.abs σ σ' innerTy env₁)
          | none => Aeneas.ITree.ub "missing symB box")
  | expandSymRefMut {Ω Ω₁ : SymState} {h : SymHole} {σ σ_in : SymId}
      {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
      (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
      (hnotInShr : h.insideLoanShr = false)
      (hnoBor : innerTy.hasBorrows = false)
      (hreg : ρ ≠ .erased)
      (hinnerRegs : ∀ r ∈ innerTy.allRegions, r = .erased ∨ r = ρ)
      (hfreshLoan : Ω.LoanFresh ℓ) (hfreshSym : Ω.SymFresh σ_in) (hfreshAbs : Ω.AbsIdFresh aid)
      (hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁)
      (hready : expandSymRefMutReady Ω σ = true) :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω
        (Ω₁.pushAbs (RegionAbs.mk aid [ρ] [] [.projBorrows σ (.ref ρ innerTy .Mut) [ρ], .loanMut ℓ innerTy] true))
        (fun env => match env.vals σ (.ref ρ innerTy .Mut) with
          | some a_ref =>
            let env₁ := (env.insertVal σ_in innerTy (cast (ctx.carrier_ref ρ innerTy .Mut) a_ref)).mintFreshLoan Ω.allLoans ℓ
            pure (env₁.insertBack aid fun m_in =>
              match m_in.getTyped? (.loan ℓ) innerTy with
              | some a => pure ((SlotValMap.empty ctx).insert (.proj σ ρ) innerTy a)
              | none => Aeneas.ITree.ub "missing expandSymRefMut input")
          | none => Aeneas.ITree.ub "missing symB mut ref")
  | expandSymRefShr {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ σ_in : SymId}
      {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
      (hlook : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared)))
      (huniq : ∀ aid₀, t.absId? = some aid₀ → Ω.UniqueAbsAt aid₀)
      (hnonHole : ∀ aid₀ idx C, t = .absHole aid₀ idx C → C ≠ .hole)
      (hflat : innerTy.flatMut = true ∧ innerTy.hasMutBorrow = false)
      (hreg : ρ ≠ .erased)
      (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∀ ρ' ∈ e.regions, ρ' = ρ ∨ innerTy.containsRegion ρ' = true) ∧
        (∃ ρ₀ inner₀, e.ty? = some (.ref ρ₀ inner₀ .Shared)))
      (hfreshLoan : Ω.LoanFresh ℓ) (hfreshSym : Ω.SymFresh σ_in) (hfreshAbs : Ω.AbsIdFresh aid)
      (hupd : t.replaceWithVal? Ω (.borrowShr ℓ innerTy) = some Ω₁) :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω
        (SymState.pushAbs
          { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
              { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
          (RegionAbs.mk aid [ρ] [] [.projBorrows σ (.ref ρ innerTy .Shared) [ρ], .loanShr ℓ (SymVal.mkSym σ_in innerTy)] true))
        (fun env => match env.vals σ (.ref ρ innerTy .Shared) with
          | some a_ref =>
            let env₁ := (env.insertVal σ_in innerTy (cast (ctx.carrier_ref ρ innerTy .Shared) a_ref)).mintFreshLoan Ω.allLoans ℓ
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
            pure env₂
          | none => Aeneas.ITree.ub "missing symB shr ref")
  | endAbsFlat {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)}
      (hA : Ω.findAbs? aid = some A)
      (huniq : Ω.UniqueAbsAt aid)
      (hcanEnd : A.canEndNow = true)
      (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents)
      (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω') :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω' (execEndAbsBack ctx aid outSyms projLinks [])
  | endAbsDag {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)}
      (hA : Ω.findAbs? aid = some A)
      (huniq : Ω.UniqueAbsAt aid)
      (hcanEnd : A.canEndNow = true)
      (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid) :
      ReorgOneWithEnv krate opaqueAdts ctx sglob Ω (Ω_mid.removeParentAll aid)
        (execEndAbsBack ctx aid outSyms projLinks
          ((Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id))

theorem ReorgOneWithEnv.to_reorgOne {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω' xf) :
    ReorgOne krate opaqueAdts Ω Ω' := by
  cases h with
  | endShrLoan h1 h2 h3 h4 h5 => exact .endShrLoan h1 h2 h3 h4 h5
  | endShrBorHole h1 h2 h3 h4 => exact .endShrBorHole h1 h2 h3 h4
  | activateResBor h1 h2 hc h3 h4 h5 h6 h7 h8 h9 h10 => exact .activateResBor h1 h2 hc h3 h4 h5 h6 h7 h8 h9 h10
  | splitPendingMutBorrow _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hu _ _ _ _ =>
    exact .splitPendingMutBorrow h1 h2 h3 h4 h5 h6 h7.1 h8 h9 h10 h11 h12 h13 h14 h15 hu
  | splitPendingMutBorrowMulti _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 hu _ _ _ _ =>
    exact .splitPendingMutBorrowMulti h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11.1 h12 h13 h14 h15 h16 h17 hu
  | endMutLoanLocal hloc hl hb hns hnb hv hco hu₁ hub hu₂ =>
    exact .endMutLoan hl hb hns hnb hv (fun aid ha => by rw [hloc] at ha; cases ha)
      (fun ha => by cases ‹SymLoanTarget› <;> simp [SymLoanTarget.insideAbs, SymLoanTarget.absId?] at ha hloc)
      hco hu₁ hub hu₂
  | endMutLoanAbs _ hl hb hns hnb hv hu hp hco hu₁ hub hu₂ _ =>
    exact .endMutLoan hl hb hns hnb hv (fun aid ha => by cases ha; exact hu) (fun _ => hp) hco hu₁ hub hu₂
  | expandSymTuple h1 h2 h3 h4 h5 h6 h7 h8 =>
    exact .expandSymTuple h1 h2 h3 (fun ty h => (h4 ty h).1) h5 h6 h7 h8
  | expandSymBTuple h1 h2 h3 h4 h5 h6 h7 h8 =>
    exact .expandSymBTuple h1 h2 h3 h4 h5 h6
      (fun A hA e he hs ha => let ⟨⟨ts', ht, hk, _⟩, hr⟩ := h7 A hA e he hs ha; ⟨⟨ts', ht, hk⟩, hr⟩) h8
  | expandSymStruct h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    exact .expandSymStruct h1 h2 h3 h4 (fun ty h => (h5.2 ty h).1) h6 h7 h8 h9
  | expandSymBStruct h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact .expandSymBStruct h1 h2 h3 h4 h5 h6 h7 h8
      (fun A hA e he hs ha => let ⟨⟨i', r', t', c', tr', ht, hk, _⟩, hr⟩ := h9 A hA e he hs ha; ⟨⟨i', r', t', c', tr', ht, hk⟩, hr⟩) h10
  | expandSymBox h1 h2 h3 h4 h5 h6 => exact .expandSymBox h1 h2 h3 h4.1 h5 h6
  | expandSymBBox h1 h2 h3 h4 h5 h6 =>
    exact .expandSymBBox h1 h2 h3 h4
      (fun A hA e he hs ha => let ⟨⟨bt, ht, hk, _⟩, hr⟩ := h5 A hA e he hs ha; ⟨⟨bt, ht, hk⟩, hr⟩) h6
  | expandSymRefMut h1 h2 h3 h4 h5 h6 h7 h8 h9 _ => exact .expandSymRefMut h1 h2 h3 h4 h5 h6 h7 h8 h9
  | expandSymRefShr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .expandSymRefShr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | endAbsFlat h1 h2 h3 h4 h5 => exact .endAbsFlat h1 h2 h3 h4 h5.to_release
  | endAbsDag h1 h2 h3 h4 => exact .endAbsDag h1 h2 h3 h4.to_release

/-- Layer-1 `ITree`-coupled borrow reorganization (`ReorgWithEnv`), closing `[P1-3]` and `[P1-6]`
    (`Ω'.boxDerefPtrsAlive`). -/
inductive ReorgWithEnv {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx) :
    SymState → SymState → (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop where
  | nil (Ω : SymState) (halive : Ω.boxDerefPtrsAlive) :
      ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω (fun env => pure env)
  | cons {Ω₀ Ω₁ Ω₂ : SymState}
      {xf₁ xf₂ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      (hstep : ReorgOneWithEnv krate opaqueAdts ctx sglob Ω₀ Ω₁ xf₁)
      (hrest : ReorgWithEnv krate opaqueAdts ctx sglob Ω₁ Ω₂ xf₂) :
      ReorgWithEnv krate opaqueAdts ctx sglob Ω₀ Ω₂ (fun env => xf₁ env >>= xf₂)

theorem ReorgWithEnv.to_reorg {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf) :
    Reorg krate opaqueAdts Ω Ω' ∧ Ω'.boxDerefPtrsAlive := by
  induction h with
  | nil _ ha => exact ⟨.nil _, ha⟩
  | cons hs _ ih => exact ⟨.cons hs.to_reorgOne ih.1, ih.2⟩

/-- Helper checking whether `.symB σ ty` appears in `Ω.locals` or `Ω.anons`. -/
def SymState.hasSymBAt (Ω : SymState) (σ : SymId) (ty : SymTy) : Prop :=
  (∃ x v, Ω.getLocal? x = some (.live v) ∧ (v = .symB σ ty ∨ v.containsSymB σ = true)) ∨
  (∃ u v, Ω.getAnon? u = some v ∧ (v = .symB σ ty ∨ v.containsSymB σ = true))

def relayValToSymBFull {Eff : Effect.{0}} {krate : Crate} (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) :
    Nat → (ty : SymTy) → SymVal → ctx.carrier ty → SlotValMap ctx → SlotValMap ctx
  | 0, _, _, _, acc => acc
  | fuel' + 1, ty, v, a, acc =>
    match ty, v with
    | .ref ρ' inner .Mut, .borrowMut ℓ _ =>
      if ρ' == r then acc.insert (.loan ℓ) inner (cast (ctx.carrier_ref ρ' inner .Mut) a) else acc
    | .box inner, .box v_in =>
      relayValToSymBFull opaqueAdts ctx r fuel' inner v_in (cast (ctx.carrier_box inner) a) acc
    | .pattern base pat, v =>
      relayValToSymBFull opaqueAdts ctx r fuel' base v (cast (ctx.carrier_pattern base pat) a) acc
    | .array elem len, .array _ vs =>
      let xs := cast (ctx.carrier_array elem len) a
      (vs.zip xs).foldl (fun mAcc (vᵢ, aᵢ) =>
        relayValToSymBFull opaqueAdts ctx r fuel' elem vᵢ aᵢ mAcc) acc
    | .slice elem, .slice _ vs =>
      let xs := cast (ctx.carrier_slice elem) a
      (vs.zip xs).foldl (fun mAcc (vᵢ, aᵢ) =>
        relayValToSymBFull opaqueAdts ctx r fuel' elem vᵢ aᵢ mAcc) acc
    | .tuple elems, .tuple vs =>
      let xs := unpackRightProd ctx elems (cast (ctx.carrier_tuple elems) a)
      ((elems.zip vs).zip xs).foldl (fun mAcc ((eᵢ, vᵢ), ⟨τ', aᵢ⟩) =>
        if h : τ' = eᵢ then
          relayValToSymBFull opaqueAdts ctx r fuel' eᵢ vᵢ (cast (congrArg ctx.carrier h) aᵢ) mAcc
        else mAcc) acc
    | .adt id rs ts cs trs, .tuple fs =>
      match structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel with
      | some (none, fieldTys) =>
        match ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a with
        | some tup =>
          let xs := unpackRightProd ctx fieldTys tup
          ((fieldTys.zip fs).zip xs).foldl (fun mAcc ((fTy, fVal), ⟨τ', aᵢ⟩) =>
            if h : τ' = fTy then
              relayValToSymBFull opaqueAdts ctx r fuel' fTy fVal (cast (congrArg ctx.carrier h) aᵢ) mAcc
            else mAcc) acc
        | none => acc
      | _ => acc
    | .adt id rs ts cs trs, .variant _ vid disc fs =>
      match enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) ctx.aliasFuel with
      | some (_, _) =>
        match ctx.adtCodec.unpackVariant? id rs ts cs trs a with
        | some (_, _, ⟨fts, tup⟩) =>
          let xs := unpackRightProd ctx fts tup
          ((fts.zip fs).zip xs).foldl (fun mAcc ((fTy, fVal), ⟨τ', aᵢ⟩) =>
            if h : τ' = fTy then
              relayValToSymBFull opaqueAdts ctx r fuel' fTy fVal (cast (congrArg ctx.carrier h) aᵢ) mAcc
            else mAcc) acc
        | none => acc
      | none => acc
    | _, _ => acc

def relayValToSymBAtSlot {Eff : Effect.{0}} {krate : Crate} (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) :
    Nat → (ty : SymTy) → SymVal → (slotTy : SymTy) → ctx.carrier slotTy →
    SlotValMap ctx → SlotValMap ctx
  | 0, _, _, _, _, acc => acc
  | fuel' + 1, ty, v, slotTy, a_slot, acc =>
    match ty, v with
    | .ref ρ' inner .Mut, .borrowMut ℓ _ =>
      if ρ' == r then
        if he : slotTy.eraseSlotTy = inner.eraseSlotTy then
          acc.insert (.loan ℓ) inner (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot)
        else acc
      else acc
    | .box inner, .box v_in =>
      relayValToSymBAtSlot opaqueAdts ctx r fuel' inner v_in slotTy a_slot acc
    | .pattern base _, v =>
      relayValToSymBAtSlot opaqueAdts ctx r fuel' base v slotTy a_slot acc
    | .array elem _, .array _ vs =>
      match slotTy with
      | .array t_s len' =>
        let as_l := cast (ctx.carrier_array t_s len') a_slot
        (vs.zip as_l).foldl (fun mAcc (vᵢ, aᵢ) =>
          relayValToSymBAtSlot opaqueAdts ctx r fuel' elem vᵢ t_s aᵢ mAcc) acc
      | _ => acc
    | .slice elem, .slice _ vs =>
      match slotTy with
      | .slice t_s =>
        let as_l := cast (ctx.carrier_slice t_s) a_slot
        (vs.zip as_l).foldl (fun mAcc (vᵢ, aᵢ) =>
          relayValToSymBAtSlot opaqueAdts ctx r fuel' elem vᵢ t_s aᵢ mAcc) acc
      | _ => acc
    | .tuple elems, .tuple vs =>
      let activePairs := (elems.zip vs).filter (fun (e, _) => (e.giveBackSlotTy? [r]).isSome)
      match takeSlotArgForTuple? ctx r elems slotTy a_slot with
      | none => acc
      | some slotVals =>
        (activePairs.zip slotVals).foldl (fun mAcc ((eᵢ, vᵢ), ⟨sTy, aᵢ⟩) =>
          relayValToSymBAtSlot opaqueAdts ctx r fuel' eᵢ vᵢ sTy aᵢ mAcc) acc
    | .adt id rs ts cs trs, _ =>
      if ((SymTy.adt id rs ts cs trs).giveBackSlotTy? [r]).isSome then
        if he : slotTy.eraseSlotTy = ty.eraseSlotTy then
          relayValToSymBFull opaqueAdts ctx r fuel' ty v (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot) acc
        else acc
      else acc
    | _, _ => acc

/-- Build key-indexed `backs` relay for `valToSymB aid` mapping each `(.proj σ r)` to moved `.loan ℓ`s
    across `.ref`, `.box`, `.tuple`, `.array`, `.slice`, and `.adt` (structs & enums). -/
def valToSymBRelay {Eff : Effect.{0}} {krate : Crate} (opaqueAdts : List TypeDeclId := [])
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (ty : SymTy) (v : SymVal)
    (m_in : SlotValMap ctx) : SlotValMap ctx :=
  ty.projRegions.foldl (fun acc r =>
    match ty.giveBackSlotTy? [r] with
    | some ty_r =>
      match m_in.getTyped? (.proj σ r) ty_r with
      | some a => relayValToSymBAtSlot opaqueAdts ctx r 32 ty v ty_r a acc
      | none => acc
    | none => acc) (SlotValMap.empty ctx)

mutual
  /-- Synchronizes `SymExecEnv.backs` for every `ToAbs` value moved into abstractions
      (`borToAbs`, `anonToAbs`), supporting plain payloads, `.loanMut` relays (`rebor`), and containers. -/
  inductive ToAbsBackSync {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) :
      SymVal → List RegionAbs → (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop where
    | empty {v : SymVal} (hplain : v.hasNoLoansOrBorrows = true) :
        ToAbsBackSync krate opaqueAdts ctx sglob Ω v [] (fun env => pure env)
    | borrowFake (ty : SymTy) :
        ToAbsBackSync krate opaqueAdts ctx sglob Ω (.borrowFake ty) [] (fun env => pure env)
    | box {v : SymVal} {As : List RegionAbs}
        {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
        (h : ToAbsBackSync krate opaqueAdts ctx sglob Ω v As xf) :
        ToAbsBackSync krate opaqueAdts ctx sglob Ω (.box v) As xf
    | container {v : SymVal} {fs : List SymVal} {As : List RegionAbs}
        {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
        (hfs : v = .tuple fs ∨ (∃ tid vid disc, v = .variant tid vid disc fs) ∨
          (∃ ty, v = .array ty fs) ∨ (∃ ty, v = .slice ty fs))
        (hlist : ToAbsListBackSync krate opaqueAdts ctx sglob Ω fs As xf) :
        ToAbsBackSync krate opaqueAdts ctx sglob Ω v As xf
    | sharedBorrow (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (ty : SymTy) :
        ToAbsBackSync krate opaqueAdts ctx sglob Ω (.borrowShr ℓ ty)
          [{ id := aid, regions, entries := [.borrowShr ℓ ty] }] (fun env => pure env)
    | sharedLoan (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (snap : SymVal)
        (hnoMut : snap.hasMutOrResBorrows = false) (hnoSymB : snap.hasNoSymB = true) :
        ToAbsBackSync krate opaqueAdts ctx sglob Ω (.loanShr ℓ snap)
          [{ id := aid, regions, entries := [.loanShr ℓ snap] }] (fun env => pure env)
    | mutLoan (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (ty : SymTy) :
        ToAbsBackSync krate opaqueAdts ctx sglob Ω (.loanMut ℓ ty)
          [{ id := aid, regions, entries := [.loanMut ℓ ty] }] (fun env => pure env)
    | mutBorrowPlain (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan)
        (v : SymVal) (ty : SymTy) (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
        (hplain : v.hasNoLoansOrBorrows = true)
        (hbox_empty : (boxDerefPtrPlacesInVal v).isEmpty = true)
        (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω env.vals v ty a) :
        ToAbsBackSync krate opaqueAdts ctx sglob Ω (.borrowMut ℓ v)
          [{ id := aid, regions, entries := [.borrowMut ℓ (.ignored ty)] }]
          (fun env => match valOf env with
            | some a => pure (env.insertBack aid (fun _ => pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)))
            | none => Aeneas.ITree.ub "missing ToAbs mutBorrow value")
    | mutBorrowLoan (aid : AbsId) (regions : List RegionVar) (ℓ ℓ_in : LLBC.Loan) (ty : SymTy) :
        ToAbsBackSync krate opaqueAdts ctx sglob Ω (.borrowMut ℓ (.loanMut ℓ_in ty))
          [{ id := aid, regions, entries := [.borrowMut ℓ (.ignored ty), .loanMut ℓ_in ty] }]
          (fun env =>
            let env₁ :=
              if ty.hasBorrows then
                if Ω.abs.any (fun A => A.containsLoanMut ℓ) then env.aliasInnerLoan ℓ_in ℓ
                else env.mintFreshLoan (Ω.allLoans.filter (· != ℓ_in)) ℓ_in
              else env
            pure (env₁.insertBack aid fun m_in =>
              match m_in.getTyped? (.loan ℓ_in) ty with
              | some a => pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)
              | none => Aeneas.ITree.ub "missing ToAbs mutBorrowLoan input"))
    | mutBorrowNested (aid : AbsId) (regions : List RegionVar) (ℓ ℓ_in : LLBC.Loan)
        (ty_outer : SymTy) (ρ_o : RegionVar) (τ_o : SymTy)
        (hty_outer : ty_outer.stripPatterns = .ref ρ_o τ_o .Mut)
        (inner : SymVal) (As_in : List RegionAbs)
        (hrelay : As_in.any (fun A => A.entries.any (fun e => match e with | .borrowMut ℓ' _ => ℓ' == ℓ_in | _ => false)) = true)
        (hmem_in : ∃ A ∈ As_in, ∃ v_in τ_in, .borrowMut ℓ_in v_in ∈ A.entries ∧
          v_in.absBorrowMutPointeeTy? = some τ_in ∧ τ_in.eraseSlotTy = τ_o.eraseSlotTy)
        (xf_in : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))
        (hinner : ToAbsBackSync krate opaqueAdts ctx sglob Ω (.borrowMut ℓ_in inner) As_in xf_in) :
        ToAbsBackSync krate opaqueAdts ctx sglob Ω (.borrowMut ℓ (.borrowMut ℓ_in inner))
          [{ id := aid, regions, entries := .borrowMut ℓ (.ignored ty_outer) :: As_in.flatMap RegionAbs.entries }]
          (fun env => do
            let env₁ ← xf_in env
            let f_in : LocalBackClosure ctx := fun m_in =>
              As_in.foldl (fun accM A => do
                let m_acc ← accM
                let m_a ← env₁.backs A.id (m_acc.union m_in)
                pure (m_a.union m_acc)) (pure (SlotValMap.empty ctx))
            let env₂ := As_in.foldl (fun e A => e.removeBack A.id) env₁
            pure (env₂.insertBack aid fun m_in => do
              let m_out_in ← f_in m_in
              match m_out_in.getTyped? (.loan ℓ_in) τ_o with
              | some a =>
                let a_ref : ctx.carrier (.ref ρ_o τ_o .Mut) := cast (ctx.carrier_ref ρ_o τ_o .Mut).symm a
                let a_outer : ctx.carrier ty_outer :=
                  ctx.castOfStripPatterns ty_outer (cast (congrArg ctx.carrier hty_outer.symm) a_ref)
                pure (m_out_in.insert (.loan ℓ) ty_outer a_outer)
              | none => Aeneas.ITree.ub "missing ToAbs mutBorrowNested input"))
    | symB (aid : AbsId) (regions : List RegionVar) (σ : SymId) (ty : SymTy) :
        ToAbsBackSync krate opaqueAdts ctx sglob Ω (.symB σ ty)
          [{ id := aid, regions, entries := ty.projRegions.map (fun r => .projBorrows σ ty [r]) }]
          (fun env => match env.vals σ ty with
            | none => Aeneas.ITree.ub "missing ToAbs symB value"
            | some a =>
              pure (env.insertBack aid fun _ =>
                pure (ty.projRegions.foldl (fun acc r =>
                  match ty.giveBackSlotTy? [r] with
                  | some ty_r =>
                    match extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with
                    | some a_r => acc.insert (.proj σ r) ty_r a_r
                    | none => acc
                  | none => acc) (SlotValMap.empty ctx))))

  inductive ToAbsListBackSync {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) :
      List SymVal → List RegionAbs → (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop where
    | nil : ToAbsListBackSync krate opaqueAdts ctx sglob Ω [] [] (fun env => pure env)
    | cons {f : SymVal} {fs : List SymVal} {As₁ As₂ : List RegionAbs}
        {xf₁ xf₂ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
        (hd : ToAbsBackSync krate opaqueAdts ctx sglob Ω f As₁ xf₁)
        (tl : ToAbsListBackSync krate opaqueAdts ctx sglob Ω fs As₂ xf₂) :
        ToAbsListBackSync krate opaqueAdts ctx sglob Ω (f :: fs) (As₁ ++ As₂) (fun env => xf₁ env >>= xf₂)
end

def splitProjAdtMergeFields? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) {fSlotTy : SymTy} (a_field : ctx.carrier fSlotTy) :
    List (SymTy × (Σ τ : SymTy, ctx.carrier τ)) → Option (List (Σ τ : SymTy, ctx.carrier τ))
  | [] => some []
  | (fTy, ⟨τ', a_f⟩) :: rest => do
    let tl ← splitProjAdtMergeFields? ctx r a_field rest
    if h : τ' = fTy then
      let a_orig : ctx.carrier fTy := cast (congrArg ctx.carrier h) a_f
      if fTy.hasBorrows && fTy.containsRegion r then
        let a_upd ← mergeGiveBackSlot? ctx r 32 fTy a_orig fSlotTy a_field
        some (⟨fTy, a_upd⟩ :: tl)
      else
        some (⟨fTy, a_orig⟩ :: tl)
    else none

def splitProjAdtExtractField? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) (fSlotTy : SymTy) :
    List (SymTy × (Σ τ : SymTy, ctx.carrier τ)) → Option (ctx.carrier fSlotTy)
  | [] => none
  | (fTy, ⟨τ', a_f⟩) :: rest =>
    if fTy.hasBorrows && fTy.containsRegion r then
      if h : τ' = fTy then
        extractGiveBackSlotFromCarrier? ctx r 32 fTy (cast (congrArg ctx.carrier h) a_f) fSlotTy
      else none
    else splitProjAdtExtractField? ctx r fSlotTy rest

def splitProjAdtBackWrap {Eff : Effect.{0}} (krate : Crate)
    (opaqueAdts : List TypeDeclId) {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (aid : AbsId) (e : AbsProjEntry)
    (env : SymExecEnv ctx) : ITree (termE ⊕ₑ Eff) (SymExecEnv ctx) :=
  match e with
  | .projLoans σ (.adt id rsArgs tsArgs csArgs trsArgs) rs =>
    let adtTy : SymTy := .adt id rsArgs tsArgs csArgs trsArgs
    match structFieldSymTys? krate opaqueAdts 16 id rsArgs tsArgs csArgs trsArgs, env.vals σ adtTy with
    | some fieldTys, some a_orig =>
      match ctx.adtCodec.unpackStruct? id rsArgs tsArgs csArgs trsArgs fieldTys a_orig with
      | none => pure env
      | some origTup =>
        let origVals := unpackRightProd ctx fieldTys origTup
        pure (env.preMapBack aid fun m_in =>
          rs.foldl (fun accM r =>
            match fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r),
                  adtTy.giveBackSlotTy? [r] with
            | some ty_f, some adtSlotTy =>
              match ty_f.giveBackSlotTy? [r] with
              | none =>
                if he : adtTy.eraseSlotTy = adtSlotTy.eraseSlotTy then
                  accM.insert (.proj σ r) adtSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_orig)
                else accM
              | some fSlotTy =>
                match accM.getTyped? (.proj σ r) fSlotTy with
                | none => accM
                | some a_field =>
                  match splitProjAdtMergeFields? ctx r a_field (fieldTys.zip origVals) with
                  | none => accM
                  | some updVals =>
                    match rightProdOfTypedList? ctx fieldTys updVals with
                    | none => accM
                    | some tup' =>
                      match ctx.adtCodec.packStruct? id rsArgs tsArgs csArgs trsArgs fieldTys tup' with
                      | none => accM
                      | some a_new =>
                        if he : adtTy.eraseSlotTy = adtSlotTy.eraseSlotTy then
                          let a_adt : ctx.carrier adtSlotTy := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_new
                          accM.insert (.proj σ r) adtSlotTy a_adt
                        else accM
            | _, _ => accM) m_in)
    | _, _ => pure env
  | .projBorrows σ (.adt id rsArgs tsArgs csArgs trsArgs) rs =>
    let adtTy : SymTy := .adt id rsArgs tsArgs csArgs trsArgs
    match structFieldSymTys? krate opaqueAdts 16 id rsArgs tsArgs csArgs trsArgs with
    | none => pure env
    | some fieldTys =>
      pure (env.postMapBack aid fun m_out =>
        let m_clean := rs.foldl (fun accM r => accM.erase (.proj σ r)) m_out
        rs.foldl (fun accM r =>
          match fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r),
                adtTy.giveBackSlotTy? [r] with
          | some ty_f, some adtSlotTy =>
            match ty_f.giveBackSlotTy? [r] with
            | none => accM
            | some fSlotTy =>
              match m_out.getTyped? (.proj σ r) adtSlotTy with
              | none => accM
              | some a_adt =>
                if he : adtSlotTy.eraseSlotTy = adtTy.eraseSlotTy then
                  let a_adt' : ctx.carrier adtTy := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_adt
                  match ctx.adtCodec.unpackStruct? id rsArgs tsArgs csArgs trsArgs fieldTys a_adt' with
                  | none => accM
                  | some tup =>
                    let origVals := unpackRightProd ctx fieldTys tup
                    match splitProjAdtExtractField? ctx r fSlotTy (fieldTys.zip origVals) with
                    | none => accM
                    | some a_field => accM.insert (.proj σ r) fSlotTy a_field
                else accM
          | _, _ => accM) m_clean)
  | _ => pure env

/-- Compatibility between a `.borrowMut ℓ v` pointee type `ty` and a `.loanMut ℓ τ_l` type `τ_l`:
    either `ty.eqUpToRegions τ_l = true` (preventing 0-field enum `.ref` vs non-`.ref` spoofing
    while implying `ty.eraseSlotTy = τ_l.eraseSlotTy`), or `ty = .slice e₁` and
    `τ_l = .array e₂ len` with `e₁.eqUpToRegions e₂ = true` (for `EvalRval.unsizeArrayMut`). -/
def mutBorrowLoanTyCompat (ty τ_l : SymTy) : Bool :=
  ty.eqUpToRegions τ_l ||
  match ty, τ_l with
  | .slice e₁, .array e₂ _ => e₁.eqUpToRegions e₂
  | _, _ => false

mutual
  def valLoanMutCompat (ℓ : LLBC.Loan) (ty : SymTy) : SymVal → Bool
    | .loanMut ℓ' τ_l => if ℓ' == ℓ then mutBorrowLoanTyCompat ty τ_l else true
    | .borrowMut _ v | .loanShr _ v | .box v => valLoanMutCompat ℓ ty v
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs => valListLoanMutCompat ℓ ty fs
    | _ => true

  def valListLoanMutCompat (ℓ : LLBC.Loan) (ty : SymTy) : List SymVal → Bool
    | [] => true
    | v :: vs => valLoanMutCompat ℓ ty v && valListLoanMutCompat ℓ ty vs
end

/-- Ensure every `.loanMut ℓ τ_l` anywhere in `Ω` (`locals`, `anons`, `abs`) is compatible with `ty`. -/
def loanMutEraseTyCompat (Ω : SymState) (ℓ : LLBC.Loan) (ty : SymTy) : Bool :=
  (Ω.locals.toList.all fun (_, slot) =>
    match slot with | .live v => valLoanMutCompat ℓ ty v | .dead _ => true) &&
  (Ω.anons.toList.all fun (_, v) => valLoanMutCompat ℓ ty v) &&
  (Ω.abs.all fun A => A.entries.all fun
    | .loanMut ℓ' τ_l => if ℓ' == ℓ then mutBorrowLoanTyCompat ty τ_l else true
    | .borrowMut _ v | .loanShr _ v => valLoanMutCompat ℓ ty v
    | _ => true)

/-- Check `loanMutEraseTyCompat` on every `.borrowMut ℓ v'` entry emitted in `As` against `Ω`. -/
def absListLoanCompat (Ω : SymState) (As : List RegionAbs) : Bool :=
  As.all fun A => A.entries.all fun
    | .borrowMut ℓ v' =>
      match v'.absBorrowMutPointeeTy? with
      | some ty => loanMutEraseTyCompat Ω ℓ ty
      | none => false
    | _ => true

/-- Keep only non-edge keys that remain live outputs of `A_merged` (or `.loanInner`/`.outerToPipe` wires)
    when composing `mergeAbs` / `mergeParentChild`. -/
def keepMergedNonEdge (A_merged : RegionAbs) : BackSlotKey → Bool
  | .loan ℓ => A_merged.entries.any (fun | .borrowMut ℓ' _ => ℓ' == ℓ | _ => false)
  | .proj σ r => A_merged.entries.any (fun
      | .projBorrows σ' _ rs | .symProj σ' _ rs false => σ' == σ && rs.contains r
      | _ => false)
  | _ => true

/-- Ensure `A_merged.entries` contains no uncancelled overlap between active loan projectors and
    borrow projectors sharing `(σ, r)`. -/
def noSelfProjConflict (A : RegionAbs) : Bool :=
  A.entries.all fun
    | .projLoans σ _ R₁ | .symProj σ _ R₁ true =>
      A.entries.all fun
        | .projBorrows σ' _ R₂ | .symProj σ' _ R₂ false =>
          !(σ' == σ && R₁.any (fun r => R₂.contains r))
        | _ => true
    | _ => true

/-- Forbid merging child `A₁` into parent `A₂` while `A₂` still holds an unsplit nested
    `.borrowMut` or `.loanMut` mentioning `A₁.regions` (`[P1-Leaf-3]`). -/
def noUnsplitParentNestedFor (childRegions : List RegionVar) (A_parent : RegionAbs) : Bool :=
  A_parent.entries.all fun
    | .borrowMut _ v =>
      match v.absBorrowMutPointeeTy? with
      | some ty => !ty.hasBorrows || !ty.containsAnyRegion childRegions
      | none => true
    | .loanMut _ ty => !ty.hasBorrows || !ty.containsAnyRegion childRegions
    | _ => true

/-- Forbid cancelling a nested (`ty.hasBorrows = true`) `.loanMut` during `mergeAbs` /
    `mergeParentChild` when `A_merged` is endable (`canEnd = true`) with surviving children
    or when `A₂` has surviving children (`[P1-1]`). -/
def noOrphanNestedMutCancel (Ω : SymState) (A₁ A₂ A_merged : RegionAbs) : Bool :=
  let hasNestedCancel := A₁.entries.any fun
    | .loanMut ℓ ty =>
      (ty.hasBorrows || A₂.entries.any fun
        | .borrowMut ℓ' v₀ =>
          ℓ' == ℓ && match v₀.absBorrowMutPointeeTy? with | some ty₀ => ty₀.hasBorrows | none => false
        | _ => false) &&
      A₂.containsBorrowMut ℓ && !A_merged.containsLoanMut ℓ
    | _ => false
  if !hasNestedCancel then true
  else if A_merged.canEnd then
    !Ω.abs.any (fun C => C.id != A₁.id && C.id != A₂.id &&
      (C.parents.contains A₁.id || C.parents.contains A₂.id))
  else
    !Ω.abs.any (fun C => C.id != A₁.id && C.id != A₂.id && C.parents.contains A₂.id)

mutual
  def _root_.Aeneas.Sym.SymVal.isMoveToAnonModeBOk : SymVal → Bool
    | .borrowMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .borrowFake _
    | .bool _ | .int _ _ | .char _ | .fnDef _ => true
    | .box inner => inner.isMoveToAnonModeBOk
    | .tuple fs => isMoveToAnonModeBOkList fs
    | _ => false
  termination_by v => sizeOf v

  def isMoveToAnonModeBOkList : List SymVal → Bool
    | [] => true
    | f :: fs => f.isMoveToAnonModeBOk && isMoveToAnonModeBOkList fs
  termination_by fs => sizeOf fs
end

mutual
  def _root_.Aeneas.Sym.SymTy.isMoveToAnonModeBTy : SymTy → Bool
    | .ref _ _ _ | .box _ | .scalar _ | .fnDef _ _ => true
    | .pattern b _ => b.isMoveToAnonModeBTy
    | .tuple ts => isMoveToAnonModeBTyList ts
    | _ => false
  termination_by τ => sizeOf τ

  def isMoveToAnonModeBTyList : List SymTy → Bool
    | [] => true
    | t :: ts => t.isMoveToAnonModeBTy && isMoveToAnonModeBTyList ts
  termination_by ts => sizeOf ts
end

def PureStateRelStepOk (Ω Ω' : SymState) : StateRelStep → Prop
  | .weakenToBot h _ =>
    Ω'.boxDerefPtrsAlive ∧
    match h with
    | .localHole _ C => C.hasNoSlice = true
    | .anonHole _ C => C = .hole
  | .moveToAnon h _ ty =>
    Ω'.boxDerefPtrsAlive ∧
    match h, h.read? Ω with
    | .localHole _ C, some v =>
      C.hasNoSlice = true ∧ v.hasLoans = false ∧ (mutBorrowsInVal v).all Ω.hasLoanMut = true ∧
      (C = .hole ∨ boxDerefPtrPlacesInVal v = []) ∧
      ((mutBorrowsInVal v).isEmpty || (v.isMoveToAnonModeBOk && ty.isMoveToAnonModeBTy)) = true
    | .anonHole _ C, some v =>
      C = .hole ∧ v.hasLoans = false ∧ (mutBorrowsInVal v).all Ω.hasLoanMut = true
    | _, none => False
  | .splitProjTuple .. => checkProjSlotTyCoherentWith SymTy.eqUpToRegions Ω' = true
  | .freshSharedBorrow .. => False
  | _ => True

abbrev checkProjSlotTyCoherent (Ω : SymState) : Bool :=
  checkProjSlotTyCoherentWith SymTy.eqUpToRegions Ω

/-- Single-step `ITree`-coupled state coarsening (`StateRelStepWithEnv`), updating `SymExecEnv`
    genuinely on `valToSym`, `valToSymB`, `substSymB`, `substLoan`, `ToAbs`, `reborrow*`, `splitProjAdt`, `clearAbs`, and `mergeAbs*`. -/
inductive StateRelStepWithEnv {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx) :
    SymState → StateRelStep → SymState →
    (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop where
  | pureStep {Ω Ω' : SymState} {step : StateRelStep}
      (hstep : StateRelStepRel krate opaqueAdts Ω step Ω')
      (hpure : match step with
        | .weakenToBot .. | .moveToAnon .. | .eraseAnon .. | .eraseAllAnons
        | .splitProjTuple .. | .splitProjRegions ..
        | .absEndSharedLoanDrop .. | .absEndDupSharedBorrow ..
        | .absPerm .. | .pushEmptyAbs .. => True
        | _ => False)
      (hpureOk : PureStateRelStepOk Ω Ω' step) :
      StateRelStepWithEnv krate opaqueAdts ctx sglob Ω step Ω' (fun env => pure env)
  | freshSharedBorrow {Ω : SymState} {h : SymHole} {ℓ : LLBC.Loan} {snap : SymVal}
      {u : LLBC.Unnamed} {ty : SymTy}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hstep : StateRelStepRel krate opaqueAdts Ω (.freshSharedBorrow h ℓ u ty) (Ω.setAnon u (.borrowShr ℓ ty)))
      (hlook : h.read? Ω = some (.loanShr ℓ snap))
      (hnotInShr : h.insideLoanShr = false)
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω env.vals snap ty a) :
      StateRelStepWithEnv krate opaqueAdts ctx sglob Ω (.freshSharedBorrow h ℓ u ty)
        (Ω.setAnon u (.borrowShr ℓ ty))
        (fun env => match valOf env with
          | some _ => pure env
          | none => Aeneas.ITree.ub "freshSharedBorrow snapshot eval failed")
  | freshSharedLoan {Ω Ω' : SymState} {h : SymHole} {v : SymVal} {ℓ_new : LLBC.Loan}
      (hread : h.read? Ω = some v) (hloc : h.isLocal = true) (hnoSlice : h.ctx.hasNoSlice = true)
      (hnotInShr : h.insideLoanShr = false ∧ Ω'.boxDerefPtrsAlive) (hnotLoanShr : v.isLoanShr = false)
      (hnoLoans : v.hasLoans = false) (hnoBot : v.srHasNoBot = true)
      (hnoRes : v.hasResBorrow = false) (hnoIgn : v.hasIgnored = false)
      (hnoSymB : v.hasNoSymB = true)
      (hbackedMut : (mutBorrowsInVal v).all Ω.hasLoanMut = true)
      (hfreshLoan : Ω.LoanFresh ℓ_new) (hwrite : h.write? Ω (.loanShr ℓ_new v) = some Ω') :
      StateRelStepWithEnv krate opaqueAdts ctx sglob Ω (.freshSharedLoan h ℓ_new) Ω'
        (fun env => pure (env.mintFreshLoan Ω.allLoans ℓ_new))
  | clearAbs {Ω : SymState} {A : RegionAbs}
      (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
      (hempty : A.entries = []) (hparents : A.parents = []) (hcanEnd : A.canEnd = true)
      (hnoWaiter : ∀ C ∈ Ω.abs, A.id ∉ C.parents) :
      StateRelStepWithEnv krate opaqueAdts ctx sglob Ω (.clearAbs A.id) (Ω.removeAbs A.id)
        (execEndAbsBack ctx A.id [] [] [])
  | splitProjAdt {Ω : SymState} {A : RegionAbs} {idx : Nat} {e : AbsProjEntry}
      {pre suf repl : List AbsProjEntry}
      (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
      (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
      (hsplit : splitProjAdtEntry? krate opaqueAdts 16 e = some repl)
      (hprojCoh : checkProjSlotTyCoherent (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)) = true) :
      StateRelStepWithEnv krate opaqueAdts ctx sglob Ω (.splitProjAdt A.id idx)
        (Ω.updateAbsEntries A.id (pre ++ repl ++ suf))
        (splitProjAdtBackWrap krate opaqueAdts ctx A.id e)
  | valToSym {Ω Ω' : SymState} {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hread : h.read? Ω = some v) (hnoLB : v.hasNoLoansOrBorrows = true)
      (hbox_empty : (boxDerefPtrPlacesInVal v).isEmpty = true)
      (hplain : v.isPlain = true ∧ Ω'.boxDerefPtrsAlive ∧
        (h.insideLoanShr = false ∨ ∃ σ_cur, v = .sym σ_cur ty ∧ ty.isSlice = false))
      (hnoBorTy : ty.hasBorrows = false)
      (hty : valMatchesErasedTy krate opaqueAdts v ty = true ∧
        fdHoleMatchesStaticTy krate ctx.aliasFuel fd h ty = true)
      (hfresh : Ω.SymFresh σ) (hwrite : h.write? Ω (.sym σ ty) = some Ω')
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω env.vals v ty a) :
      StateRelStepWithEnv krate opaqueAdts ctx sglob Ω (.valToSym h σ ty) Ω'
        (fun env => match valOf env with
          | some a => pure (env.insertVal σ ty a)
          | none => Aeneas.ITree.ub "missing valToSym value")
  | valToSymB {Ω Ω_mid : SymState} {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
      {aid : AbsId} {regions : List RegionVar} {As : List RegionAbs}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hread : h.read? Ω = some v) (hnotInBor : h.insideBorrowMut = false)
      (hnotInShr : h.insideLoanShr = false ∧ Ω_mid.boxDerefPtrsAlive) (hnoLoans : v.hasNoLoans = true)
      (hbox_empty : (boxDerefPtrPlacesInVal v).isEmpty = true)
      (hnoSymB : v.hasNoSymB = true) (hmutPlain : v.mutBorrowPayloadsPlain = true)
      (hcanMove : v.canMove = true) (hbor : ty.hasBorrows = true)
      (hproj : ty.projRegions ≠ [])
      (hflat : ty.flatMut = true) (hnoErased : regions.all (· != .erased) = true)
      (htyNoErased : ty.allRegions.all (· != .erased) = true)
      (hty : valMatchesErasedTy krate opaqueAdts v ty = true ∧
        fdHoleMatchesStaticTy krate ctx.aliasFuel fd h ty = true)
      (hbackedMut : (mutBorrowsInVal v).all Ω.hasLoanMut = true)
      (hfreshSym : Ω.SymFresh σ) (hfreshAbs : Ω.AbsIdFresh aid)
      (htoAbs : ToAbs krate opaqueAdts v As) (hwrite : h.write? Ω (.symB σ ty) = some Ω_mid)
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω env.vals v ty a)
      (hcompat : absListLoanCompat Ω_mid As = true) :
      StateRelStepWithEnv krate opaqueAdts ctx sglob Ω (.valToSymB h σ ty aid regions)
        (Ω_mid.pushAbs
          { id := aid, regions
            entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) })
        (fun env => match valOf env with
          | some a => pure ((env.insertVal σ ty a).insertBack aid
              (fun m => pure (valToSymBRelay opaqueAdts ctx σ ty v m)))
          | none => Aeneas.ITree.ub "missing valToSymB value")
  | substSymB {Ω : SymState} {σ_new σ_old : SymId}
      (hbound : Ω.containsSymB σ_old) (hfresh : Ω.SymFresh σ_new)
      (hvalid : Ω.ValidSubstSymB σ_old) :
      StateRelStepWithEnv krate opaqueAdts ctx sglob Ω (.substSymB σ_new σ_old) (Ω.substSymB σ_new σ_old)
        (fun env => pure ((env.copySymBindings σ_new σ_old).renameSymBKey σ_new σ_old))
  | substLoan {Ω : SymState} {ℓ_new ℓ_old : LLBC.Loan}
      (hfresh : Ω.LoanFresh ℓ_new) (hvalid : Ω.ValidSubstLoan ℓ_old)
      (hnotStatic : Ω.getStaticLoan? ℓ_old = none) :
      StateRelStepWithEnv krate opaqueAdts ctx sglob Ω (.substLoan ℓ_new ℓ_old) (Ω.substLoan ℓ_new ℓ_old)
        (fun env => pure (env.renameLoanKey Ω.allLoans ℓ_new ℓ_old))
  | anonToAbs {Ω : SymState} {u : LLBC.Unnamed} {v : SymVal} {aidBase : AbsId}
      {regions : List RegionVar} {As : List RegionAbs}
      {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      (hlook : Ω.getAnon? u = some v) (hbox_empty : (boxDerefPtrPlacesInVal v).isEmpty = true)
      (hnoErased : regions.all (· != .erased) = true)
      (htoAbs : ToAbs krate opaqueAdts v As) (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id)
      (hsync : ToAbsBackSync krate opaqueAdts ctx sglob Ω v As xf)
      (hcompat : absListLoanCompat ((Ω.eraseAnon u).pushAbsList As) As = true) :
      StateRelStepWithEnv krate opaqueAdts ctx sglob Ω (.anonToAbs u aidBase regions)
        ((Ω.eraseAnon u).pushAbsList As) xf
  | borToAbs {Ω Ω₁ : SymState} {h : SymHole} {v : SymVal} {aidBase : AbsId}
      {regions : List RegionVar} {ty : SymTy} {As : List RegionAbs}
      {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      (hread : h.read? Ω = some v) (hbox_empty : (boxDerefPtrPlacesInVal v).isEmpty = true)
      (hnoOut : v.hasOuterLoan = false) (hnotBot : v.isBot = false)
      (hnotInBor : h.insideBorrowMut = false) (hnotInShr : h.insideLoanShr = false ∧ Ω₁.boxDerefPtrsAlive)
      (hnoErased : regions.all (· != .erased) = true)
      (hty : valMatchesErasedTy krate opaqueAdts v ty = true ∧
        fdHoleMatchesStaticTy krate ctx.aliasFuel fd h ty = true)
      (hbackedMut : (mutBorrowsInVal v).all Ω.hasLoanMut = true)
      (htoAbs : ToAbs krate opaqueAdts v As) (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id)
      (hwrite : h.write? Ω (.bot ty) = some Ω₁)
      (hsync : ToAbsBackSync krate opaqueAdts ctx sglob Ω v As xf)
      (hcompat : absListLoanCompat (Ω₁.pushAbsList As) As = true) :
      StateRelStepWithEnv krate opaqueAdts ctx sglob Ω (.borToAbs h aidBase regions ty)
        (Ω₁.pushAbsList As) xf
  | freshMutLoanAbs {Ω Ω₁ : SymState} {h : SymHole} {v : SymVal} {ℓ_new : LLBC.Loan}
      {aid : AbsId} {regions : List RegionVar} {ty? : Option SymTy} {ty : SymTy}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hread : h.read? Ω = some v) (hphys : h.hasPhysicalPlace = true)
      (hnotInShr : h.insideLoanShr = false ∧ Ω₁.boxDerefPtrsAlive) (hplain : v.isPlain = true)
      (hbox_empty : (boxDerefPtrPlacesInVal v).isEmpty = true)
      (hty : ty?.orElse (fun _ => v.ty?) = some ty) (hnoBorTy : ty.hasBorrows = false)
      (hmatch : valMatchesErasedTy krate opaqueAdts v ty = true ∧
        fdHoleMatchesStaticTy krate ctx.aliasFuel fd h ty = true)
      (hnoErased : regions.all (· != .erased) = true)
      (hfreshLoan : Ω.LoanFresh ℓ_new) (hfreshAbs : Ω.AbsIdFresh aid)
      (hwrite : h.write? Ω (.loanMut ℓ_new ty) = some Ω₁)
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω env.vals v ty a) :
      StateRelStepWithEnv krate opaqueAdts ctx sglob Ω (.freshMutLoanAbs h ℓ_new aid regions ty?)
        (Ω₁.pushAbs { id := aid, regions, entries := [.borrowMut ℓ_new (.ignored ty)] })
        (fun env => match valOf env with
          | some a => pure ((env.mintFreshLoan Ω.allLoans ℓ_new).insertBack aid
              (fun _ => pure ((SlotValMap.empty ctx).insert (.loan ℓ_new) ty a)))
          | none => Aeneas.ITree.ub "missing freshMutLoanAbs value")
  | reborrowMutBorAbs {Ω Ω₁ : SymState} {h : SymHole} {ℓ₀ ℓ_new : LLBC.Loan} {v : SymVal}
      {aid : AbsId} {regions : List RegionVar} {ty? : Option SymTy} {ty : SymTy}
      (hread : h.read? Ω = some (.borrowMut ℓ₀ v)) (hnotInShr : h.insideLoanShr = false)
      (hnoBot : v.srHasNoBot = true) (hty : ty?.orElse (fun _ => v.ty?) = some ty)
      (hnested : (!ty.hasBorrows || ty.nestedMutShapeOk) = true)
      (hmatch : valMatchesErasedTy krate opaqueAdts v ty = true)
      (hnoErased : regions.all (· != .erased) = true)
      (hbackedMut : Ω.hasLoanMut ℓ₀ = true)
      (hfreshLoan : Ω.LoanFresh ℓ_new) (hfreshAbs : Ω.AbsIdFresh aid)
      (hwrite : h.write? Ω (.borrowMut ℓ_new v) = some Ω₁)
      (hcompat : loanMutEraseTyCompat Ω ℓ₀ ty = true) :
      StateRelStepWithEnv krate opaqueAdts ctx sglob Ω (.reborrowMutBorAbs h ℓ_new aid regions ty?)
        (Ω₁.pushAbs { id := aid, regions, entries := [.borrowMut ℓ₀ (.ignored ty), .loanMut ℓ_new ty] })
        (fun env =>
          let env₀ := env.mintFreshLoan Ω.allLoans ℓ_new
          let env₁ :=
            if ty.hasBorrows && Ω.abs.any (fun A => A.containsLoanMut ℓ₀) then env₀.aliasInnerLoan ℓ_new ℓ₀
            else env₀
          pure (env₁.insertBack aid fun m_in =>
            match m_in.getTyped? (.loan ℓ_new) ty with
            | some a => pure ((SlotValMap.empty ctx).insert (.loan ℓ₀) ty a)
            | none => Aeneas.ITree.ub "missing reborrowMutBorAbs input"))
  | reborrowMutLoanAbs {Ω Ω₁ : SymState} {h : SymHole} {ℓ₀ ℓ_new : LLBC.Loan} {ty : SymTy}
      {aid : AbsId} {regions : List RegionVar}
      (hread : h.read? Ω = some (.loanMut ℓ₀ ty)) (hphys : h.hasPhysicalPlace = true)
      (hnotInShr : h.insideLoanShr = false)
      (hnested : (!ty.hasBorrows || ty.nestedMutShapeOk) = true)
      (hnoErased : regions.all (· != .erased) = true)
      (hfreshLoan : Ω.LoanFresh ℓ_new) (hfreshAbs : Ω.AbsIdFresh aid)
      (hwrite : h.write? Ω (.loanMut ℓ_new ty) = some Ω₁) :
      StateRelStepWithEnv krate opaqueAdts ctx sglob Ω (.reborrowMutLoanAbs h ℓ_new aid regions)
        (Ω₁.pushAbs { id := aid, regions, entries := [.borrowMut ℓ_new (.ignored ty), .loanMut ℓ₀ ty] })
        (fun env =>
          let env₀ := env.mintFreshLoan Ω.allLoans ℓ_new
          let env₁ :=
            if ty.hasBorrows && Ω.abs.any (fun A => A.containsLoanMut ℓ₀) then env₀.aliasInnerLoan ℓ_new ℓ₀
            else env₀
          pure (env₁.insertBack aid fun m_in =>
            match m_in.getTyped? (.loan ℓ₀) ty with
            | some a => pure ((SlotValMap.empty ctx).insert (.loan ℓ_new) ty a)
            | none => Aeneas.ITree.ub "missing reborrowMutLoanAbs input"))
  | mergeAbs {Ω : SymState} {A₁ A₂ A_merged : RegionAbs}
      (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
      (hstep : StateRelStepRel krate opaqueAdts Ω (.mergeAbs A₁.id A₂.id A_merged.id)
        (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
      (hnoConflict : noSelfProjConflict A_merged = true)
      (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
      (hnoCrossWire : noCrossWireMerge Ω A₁ A₂ = true)
      (hcanEnd_ne : (!A₁.canEnd && !A₂.canEnd) = false)
      (hnonEnd₁ : !A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents)
      (hnonEnd₂ : !A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents)
      (hnoDualBor : noDualNestedMutBorPostCancel Ω A₁ A₂ = true) :
      StateRelStepWithEnv krate opaqueAdts ctx sglob Ω (.mergeAbs A₁.id A₂.id A_merged.id)
        (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
        (fun env =>
          let childIds := ((Ω.abs.filter (fun B =>
            B.id != A₁.id && B.id != A₂.id &&
            (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
          let parentIds := ((A₁.parents ++ A₂.parents).filter
            (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
          pure (env.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)))
  | mergeParentChild {Ω : SymState} {A₁ A₂ A_merged : RegionAbs}
      (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
      (hstep : StateRelStepRel krate opaqueAdts Ω (.mergeParentChild A₁.id A₂.id A_merged.id)
        (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
      (hnoConflict : noSelfProjConflict A_merged = true)
      (hnoNestedParent : noUnsplitParentNestedFor A₁.regions A₂ = true)
      (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
      (hparentCanEnd : A₂.canEnd = true)
      (hnoCrossWire : noCrossWireMerge Ω A₁ A₂ = true)
      (hcanEnd_ne : (!A₁.canEnd && !A₂.canEnd) = false)
      (hnonEnd₁ : !A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents)
      (hnonEnd₂ : !A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents)
      (hnoDualBor : noDualNestedMutBorPostCancel Ω A₁ A₂ = true) :
      StateRelStepWithEnv krate opaqueAdts ctx sglob Ω (.mergeParentChild A₁.id A₂.id A_merged.id)
        (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
        (fun env =>
          let childIds := ((Ω.abs.filter (fun B =>
            B.id != A₁.id && B.id != A₂.id &&
            (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
          let parentIds := ((A₁.parents ++ A₂.parents).filter
            (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
          pure (env.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)))

theorem StateRelStepWithEnv.to_stepRel {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {step : StateRelStep}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : StateRelStepWithEnv krate opaqueAdts ctx sglob Ω step Ω' xf) :
    StateRelStepRel krate opaqueAdts Ω step Ω' := by
  cases h with
  | pureStep hs _ _ | freshSharedBorrow _ hs _ _ _ | mergeAbs _ _ hs _ _ _ _ _ _ _ | mergeParentChild _ _ hs _ _ _ _ _ _ _ _ _ => exact hs
  | freshSharedLoan h1 hloc _ h3 h4 h5 h6 h7 h8 h9 _ h10 h11 =>
    exact .freshSharedLoan h1 (by simp [SymHole.hasPhysicalPlace, hloc]) h3.1 h4 h5 h6 h7 h8 h9 h10 h11
  | clearAbs h1 h2 h3 h4 h5 h6 => exact .clearAbs h1 h2 h3 h4 h5 h6
  | splitProjAdt h1 h2 h3 h4 h5 _ => exact .splitProjAdt h1 h2 h3 h4 h5
  | valToSym _ h1 h2 _ h3 h4 h5 h6 h7 _ => exact .valToSym h1 h2 h3.1 h4 h5.1 h6 h7
  | valToSymB _ h1 h2 h3 h4 _ h5 h6 h7 h8 h9 h10 h11 _ h12 _ h13 h14 h15 h16 _ _ =>
    exact .valToSymB h1 h2 h3.1 h4 h5 h6 h7 h8 h9 h10 h11 h12.1 h13 h14 h15 h16
  | substSymB h1 h2 h3 => exact .substSymB h1 h2 h3
  | substLoan h1 h2 h3 => exact .substLoan h1 h2 h3
  | anonToAbs h1 _ h2 h3 h4 _ _ => exact .anonToAbs h1 h2 h3 h4
  | borToAbs h1 _ h2 h3 h4 h5 h6 h7 _ h8 h9 h10 _ _ => exact .borToAbs h1 h2 h3 h4 h5.1 h6 h7.1 h8 h9 h10
  | freshMutLoanAbs _ h1 h2 h3 h4 _ h5 h6 h7 h8 h9 h10 h11 _ =>
    exact .freshMutLoanAbs h1 h2 h3.1 h4 h5 h6 h7.1 h8 h9 h10 h11
  | reborrowMutBorAbs h1 h2 h3 h4 h5 h6 h7 _ h8 h9 h10 _ =>
    exact .reborrowMutBorAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | reborrowMutLoanAbs h1 h2 h3 h4 h5 h6 h7 h8 =>
    exact .reborrowMutLoanAbs h1 h2 h3 h4 h5 h6 h7 h8

/-- Reflexive-transitive `ITree`-coupled state coarsening (`StateRelWithEnv`), enforcing
    `Ω'.boxDerefPtrsAlive` (`[P1-6]`) and genuine `SymExecEnv` transformers (`[P1-3]`). -/
inductive StateRelWithEnv {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx) :
    SymState → SymState → (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop where
  | nil (Ω : SymState) (halive : Ω.boxDerefPtrsAlive) :
      StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω (fun env => pure env)
  | cons {Ω₀ Ω₁ Ω₂ : SymState} {step : StateRelStep}
      {xf₁ xf₂ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      (hstep : StateRelStepWithEnv krate opaqueAdts ctx sglob Ω₀ step Ω₁ xf₁)
      (hrest : StateRelWithEnv krate opaqueAdts ctx sglob Ω₁ Ω₂ xf₂) :
      StateRelWithEnv krate opaqueAdts ctx sglob Ω₀ Ω₂ (fun env => xf₁ env >>= xf₂)

theorem StateRelWithEnv.to_stateRel {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω' xf) :
    StateRel krate opaqueAdts Ω Ω' ∧ Ω'.boxDerefPtrsAlive := by
  induction h with
  | nil _ ha => exact ⟨.nil _, ha⟩
  | cons hs _ ih => exact ⟨.cons _ hs.to_stepRel ih.1, ih.2⟩

/-- Outcome-wise `StateRelWithEnv` weakening between two `SymPost`s (`JoinBranches`-compatible). -/
def SymPostRefines {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (p₁ p₂ : SymPost)
    (xf : SymOutcome → SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) : Prop :=
  ∀ o Ω₁, p₁.get o = some Ω₁ →
    ∃ Ω₂, p₂.get o = some Ω₂ ∧ StateRelWithEnv krate opaqueAdts ctx sglob Ω₁ Ω₂ (xf o)

/-- Predicate recognizing Charon's `<Box<T, Global> as Drop>::drop` shallow box-drop call (`R3-P1-2`). -/
def isShallowBoxDropCall (krate : Crate) (fnOp : FnOperand) : Bool :=
  match fnOp with
  | .Regular fp =>
    match fp.kind with
    | .Fun fid =>
      match (krate.funDecls[fid]?).join with
      | some fd =>
        (fd.itemMeta.name.startsWith "alloc::boxed::Box" ||
         fd.itemMeta.shortName == "drop") &&
        fd.itemMeta.langItem == some "drop"
      | none => false
    | .Trait tr 0 =>
      match (krate.traitDecls[tr.traitDeclId]?).join with
      | some trd => trd.itemMeta.langItem == some "drop"
      | none => false
    | _ => false
  | _ => false

/-- Dual-path Layer-1 destructor / `Drop` specification oracle (`dropNoop` vs `dropCall`, §4.3 item 9). -/
structure DropSpecOracle (Eff : Effect.{0}) (krate : Crate) {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) where
  isNoopDrop : FnPtr → SymTy → Bool
  dropItree  : FnPtr → (τ : SymTy) → ctx.carrier τ → ITree (termE ⊕ₑ Eff) Unit

/-- Return type of a callee's `callModel` matching `ReturnAndBackTuple` (`[P1-3]`). -/
@[reducible] def CallSpecResult (Eff : Effect.{0}) (krate : Crate) {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (info : InferredSigSlots) (outputTy : SymTy) : Type :=
  if info.sig.hasNonStaticMutSignature then
    ctx.carrier outputTy ×
      BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
  else ctx.carrier outputTy

/-- Function-call specification oracle for `Call` (`fnPtr ↦ (info, fModel)`), covering direct,
    generic, DAG multi-region, and trait-clause calls (`§4.3` item 10 & `DagAndSig.lean`). -/
structure CallSpecEntry (Eff : Effect.{0}) (krate : Crate) {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) where
  info       : InferredSigSlots
  isDag      : info.isDag = true
  inputTys   : List SymTy
  outputTy   : SymTy
  hsigIn     : info.sig.inputs = inputTys
  hsigOut    : info.sig.output = outputTy
  callModel  :
    rightProdType (inputTys.map ctx.carrier) →
    ITree (termE ⊕ₑ Eff) (CallSpecResult Eff krate ctx info outputTy)

/-- Oracle mapping `FnOperand` to its instantiated `CallSpecEntry`. -/
abbrev CallSpecOracle (Eff : Effect.{0}) (krate : Crate) {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :=
  FnOperand → Option (CallSpecEntry Eff krate ctx)

mutual
  /-- Caller-side argument matching consuming `argVal : SymVal` at `inputTy` into `(A_in, P_in)`
      for callee DAG abstractions (`[P1-2]`, `[P1-3]`). -/
  inductive CallArgToAbs (krate : Crate) (opaqueAdts : List TypeDeclId := []) (Ω_in : SymState) :
      SymTy → SymVal → (RegionVar → List AbsProjEntry) → (RegionVar → List AbsProjEntry) → Prop where
    | plain {τ : SymTy} {v : SymVal}
        (hnoBor : τ.hasBorrows = false)
        (hnoLB : v.hasNoLoansOrBorrows = true)
        (htym : valMatchesErasedTy krate opaqueAdts v τ = true) :
        CallArgToAbs krate opaqueAdts Ω_in τ v (fun _ => []) (fun _ => [])
    | tuple {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry}
        (h : CallArgsToAbs krate opaqueAdts Ω_in τs vs A P) :
        CallArgToAbs krate opaqueAdts Ω_in (.tuple τs) (.tuple vs) A P
    | box {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry}
        (hbor : τ.hasBorrows = true)
        (hinner : CallArgToAbs krate opaqueAdts Ω_in τ v A P) :
        CallArgToAbs krate opaqueAdts Ω_in (.box τ) (.box v) A P
    | pattern {τ : SymTy} {pat : TcbTypePattern} {v : SymVal} {A P : RegionVar → List AbsProjEntry}
        (hbor : τ.hasBorrows = true)
        (hinner : CallArgToAbs krate opaqueAdts Ω_in τ v A P) :
        CallArgToAbs krate opaqueAdts Ω_in (.pattern τ pat) v A P
    | sharedStatic {τ ty' : SymTy} {ℓ : LLBC.Loan}
        (hnoBor : τ.hasBorrows = false)
        (heq : τ.eqUpToRegions ty' = true ∧ (Ω_in.getStaticLoan? ℓ).isSome = true) :
        CallArgToAbs krate opaqueAdts Ω_in (.ref .erased τ .Shared) (.borrowShr ℓ ty')
          (fun _ => []) (fun _ => [])
    | shared {ρ : RegionVar} {τ ty' : SymTy} {ℓ : LLBC.Loan}
        (hne : ρ ≠ .erased) (hnoBor : τ.hasBorrows = false) (heq : τ.eqUpToRegions ty' = true) :
        CallArgToAbs krate opaqueAdts Ω_in (.ref ρ τ .Shared) (.borrowShr ℓ ty')
          (fun ρ' => if ρ' == ρ then [.borrowShr ℓ τ] else []) (fun _ => [])
    | sharedUnfold {ρ : RegionVar} {τ ty' : SymTy} {ℓ : LLBC.Loan}
        {t_loan : SymReadTarget} {snap : SymVal}
        {A_inner P_inner : RegionVar → List AbsProjEntry}
        (hne : ρ ≠ .erased) (hbor : τ.hasBorrows = true) (hunf : τ.canUnfoldShared = true)
        (heq : τ.eqUpToRegions ty' = true)
        (hfind : findLoanShr? Ω_in ℓ = some t_loan)
        (ht : t_loan.isHoleTarget = true)
        (hread : t_loan.read? Ω_in = some (.loanShr ℓ snap))
        (hinner : CallArgToAbs krate opaqueAdts Ω_in τ snap A_inner P_inner) :
        CallArgToAbs krate opaqueAdts Ω_in (.ref ρ τ .Shared) (.borrowShr ℓ ty')
          (fun ρ' => dagAppendDedupLoanShr (if ρ' == ρ then [.borrowShr ℓ τ] else []) (A_inner ρ'))
          P_inner
    | «mut» {ρ : RegionVar} {τ : SymTy} {ℓ : LLBC.Loan} {v_in : SymVal}
        (hne : ρ ≠ .erased) (hnoBor : τ.hasBorrows = false)
        (hclean : v_in.hasLoans = false ∧ v_in.hasBorrows = false)
        (htym : valMatchesErasedTy krate opaqueAdts v_in τ = true) :
        CallArgToAbs krate opaqueAdts Ω_in (.ref ρ τ .Mut) (.borrowMut ℓ v_in)
          (fun ρ' => if ρ' == ρ then [.borrowMut ℓ (.ignored τ)] else []) (fun _ => [])
    | refMutNestedSym {ρ' : RegionVar} {τ_in τ_sv : SymTy} {ℓ : LLBC.Loan} {σ : SymId}
        (hne : ρ' ≠ .erased) (hbor : τ_in.hasBorrows = true)
        (hshape : τ_in.nestedMutShapeOk = true)
        (hnoSelf : τ_in.containsRegion ρ' = false) (hnoSelfRec : τ_in.dagNoSelfNestedMut = true)
        (hnoRefInRef : τ_in.noRefInRef = true) (heq : τ_in = τ_sv) :
        CallArgToAbs krate opaqueAdts Ω_in (.ref ρ' τ_in .Mut) (.borrowMut ℓ (.symB σ τ_sv))
          (fun ρ => (if ρ == ρ' then [.borrowMut ℓ (.ignored τ_in)] else []) ++
                    (if ρ != .erased && τ_in.containsRegion ρ then [.projBorrows σ τ_in [ρ]] else []))
          (fun _ => [])
    | symProj {τ τ_sv : SymTy} {σ : SymId}
        (hbor : τ.hasBorrows = true) (hflat : τ.flatMut = true)
        (hhead : τ.isSymProjHeadDag = true) (hnoRefInRef : τ.noRefInRef = true)
        (heq : τ = τ_sv) :
        CallArgToAbs krate opaqueAdts Ω_in τ (.symB σ τ_sv)
          (fun ρ => if ρ != .erased && τ.containsRegion ρ then [.projBorrows σ τ [ρ]] else [])
          (fun _ => [])

  /-- List-wise caller argument matching (`CallArgsToAbs`). -/
  inductive CallArgsToAbs (krate : Crate) (opaqueAdts : List TypeDeclId := []) (Ω_in : SymState) :
      List SymTy → List SymVal → (RegionVar → List AbsProjEntry) → (RegionVar → List AbsProjEntry) → Prop where
    | nil : CallArgsToAbs krate opaqueAdts Ω_in [] [] (fun _ => []) (fun _ => [])
    | cons {τ : SymTy} {τs : List SymTy} {v : SymVal} {vs : List SymVal}
        {Ah Ph At Pt : RegionVar → List AbsProjEntry}
        (hhd : CallArgToAbs krate opaqueAdts Ω_in τ v Ah Ph)
        (htl : CallArgsToAbs krate opaqueAdts Ω_in τs vs At Pt) :
        CallArgsToAbs krate opaqueAdts Ω_in (τ :: τs) (v :: vs)
          (fun ρ => Ah ρ ++ At ρ) (fun ρ => Ph ρ ++ Pt ρ)
end

/-- Fuel-bounded transitive reachability along normalized `fd.generics.regionsOutlive` pairs (`rl : rs`). -/
def fdRegionsOutliveReachableAux (edges : List (MiniRust.LLBC.Reg.Region × MiniRust.LLBC.Reg.Region)) :
    Nat → RegionVar → RegionVar → Bool
  | 0, _, _ => false
  | fuel + 1, cur, dst =>
    edges.any fun p =>
      (RegionVar.ofLLBCRegion p.1).normalizeSig == cur &&
      ((RegionVar.ofLLBCRegion p.2).normalizeSig == dst ||
        fdRegionsOutliveReachableAux edges fuel (RegionVar.ofLLBCRegion p.2).normalizeSig dst)

def fdRegionsOutliveReachable (edges : List (MiniRust.LLBC.Reg.Region × MiniRust.LLBC.Reg.Region))
    (rl rs : RegionVar) : Bool :=
  fdRegionsOutliveReachableAux edges (edges.length + 1) rl rs

/-- Caller-side outlives satisfaction check for callee signature `outlives` constraints (`[P1-3]`, `[P1-B112-4]`, `[P2-B112-3]`). -/
def CallerOutlivesOk (fd : FunDecl) (Ω : SymState) (rl rs : RegionVar) : Prop :=
  (match rs with | .body _ => true | _ => false) = true ∨
  rl = rs ∨ rs = .erased ∨
  fdRegionsOutliveReachable fd.generics.regionsOutlive rl rs = true ∨
  (∃ A_l A_s, A_l ∈ Ω.abs ∧ A_s ∈ Ω.abs ∧ rl ∈ A_l.regions ∧ rs ∈ A_s.regions ∧
    Ω.parentsReachable A_l.id A_s.id = true)

/-- Bind fresh `SymId`s created in `ProjOutputDag` (`v_ret`, `A_out`) from the callee return carrier `a_ret`. -/
def bindProjOutput {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (mainPairs : List (RegionVar × AbsId))
    (A_out : RegionVar → List AbsProjEntry) :
    (τ : SymTy) → SymVal → ctx.carrier τ → SymValEnv ctx → SymValEnv ctx
  | τ, .sym σ _, a, Γ => Γ.insert σ τ a
  | τ, .symB σ _, a, Γ => Γ.insert σ τ a
  | .tuple τs, .tuple vs, a, Γ =>
    bindProjOutputList ctx mainPairs A_out τs vs (unpackRightProd ctx τs (cast (ctx.carrier_tuple τs) a)) Γ
  | .box τ, .box v_in, a, Γ =>
    bindProjOutput ctx mainPairs A_out τ v_in (cast (ctx.carrier_box τ) a) Γ
  | .pattern base pat, v, a, Γ =>
    bindProjOutput ctx mainPairs A_out base v (cast (ctx.carrier_pattern base pat) a) Γ
  | .ref ρ τ .Mut, .borrowMut _ v_in, a, Γ =>
    bindProjOutput ctx mainPairs A_out τ v_in (cast (ctx.carrier_ref ρ τ .Mut) a) Γ
  | .ref ρ τ .Shared, .borrowShr ℓ _, a, Γ =>
    if ρ == .erased then Γ.insertStat ℓ τ (cast (ctx.carrier_ref ρ τ .Shared) a)
    else match (A_out ρ).findSome? (fun | .loanShr ℓ' snap => if ℓ' == ℓ then some snap else none | _ => none) with
      | some snap => bindProjOutput ctx mainPairs A_out τ snap (cast (ctx.carrier_ref ρ τ .Shared) a) Γ
      | none => Γ
  | _, _, _, Γ => Γ
where
  bindProjOutputList {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
      (ctx : PolyTyCtx Eff krate fd) (mainPairs : List (RegionVar × AbsId))
      (A_out : RegionVar → List AbsProjEntry) :
      List SymTy → List SymVal → List (Σ τ : SymTy, ctx.carrier τ) → SymValEnv ctx → SymValEnv ctx
    | τ :: τs, v :: vs, ⟨τ', a⟩ :: as', Γ =>
      let Γ₁ := if h : τ' = τ then
        bindProjOutput ctx mainPairs A_out τ v (cast (congrArg ctx.carrier h) a) Γ else Γ
      bindProjOutputList ctx mainPairs A_out τs vs as' Γ₁
    | _, _, _, Γ => Γ

/-- Wrap a `BackSlotClosure` into a single-shot output-only `LocalBackClosure` for `registerCallBacks`. -/
def makeCallBack {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd)
    (inKeys outKeys : List BackSlotKey) (inSlots outSlots : List SymTy)
    (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts inSlots outSlots ctx.adtMap) :
    LocalBackClosure ctx :=
  fun m_in =>
    match readSlotKeysRightProd? ctx m_in inKeys inSlots with
    | none => Aeneas.ITree.ub "missing call backward input"
    | some a_in => do
      let a_out ← cl a_in
      match writeSlotKeysRightProd ctx (SlotValMap.empty ctx) outKeys outSlots a_out with
      | none => Aeneas.ITree.ub "call backward output arity mismatch"
      | some m_out => pure m_out

mutual
  def callDirectMutKeysAt (ρ : RegionVar) : SymTy → SymVal → List BackSlotKey
    | .tuple τs, .tuple vs => callDirectMutKeysAtList ρ τs vs
    | .box τ, .box v => callDirectMutKeysAt ρ τ v
    | .pattern τ _, v => callDirectMutKeysAt ρ τ v
    | .ref ρ' _ .Mut, .borrowMut ℓ _ => if ρ' == ρ then [.loan ℓ] else []
    | _, _ => []
  termination_by τ _ => sizeOf τ

  def callDirectMutKeysAtList (ρ : RegionVar) : List SymTy → List SymVal → List BackSlotKey
    | t :: ts, v :: vs => callDirectMutKeysAt ρ t v ++ callDirectMutKeysAtList ρ ts vs
    | _, _ => []
  termination_by τs _ => sizeOf τs
end

mutual
  def callProjMutKeysAt (ρ : RegionVar) : SymTy → SymVal → List BackSlotKey
    | .tuple τs, .tuple vs => callProjMutKeysAtList ρ τs vs
    | .box τ, .box v => callProjMutKeysAt ρ τ v
    | .pattern τ _, v => callProjMutKeysAt ρ τ v
    | .adt id rs ts cs trs, .symB σ _ =>
      if ((SymTy.adt id rs ts cs trs).giveBackSlotTy? [ρ]).isSome then [.proj σ ρ] else []
    | _, _ => []
  termination_by τ _ => sizeOf τ

  def callProjMutKeysAtList (ρ : RegionVar) : List SymTy → List SymVal → List BackSlotKey
    | t :: ts, v :: vs => callProjMutKeysAt ρ t v ++ callProjMutKeysAtList ρ ts vs
    | _, _ => []
  termination_by τs _ => sizeOf τs
end

mutual
  def callNestedMutInnerKeysAt (ρ : RegionVar) : SymTy → SymVal → List BackSlotKey
    | .tuple τs, .tuple vs => callNestedMutInnerKeysAtList ρ τs vs
    | .box τ, .box v => callNestedMutInnerKeysAt ρ τ v
    | .pattern τ _, v => callNestedMutInnerKeysAt ρ τ v
    | .ref ρ' inner .Mut, .borrowMut _ (.symB σ _) =>
      if ρ != .erased && ρ' != .erased && ρ' != ρ && inner.hasBorrows &&
         inner.nestedMutShapeOk && inner.containsRegion ρ &&
         (inner.giveBackSlotTy? [ρ]).isSome then [.proj σ ρ]
      else []
    | _, _ => []
  termination_by τ _ => sizeOf τ

  def callNestedMutInnerKeysAtList (ρ : RegionVar) : List SymTy → List SymVal → List BackSlotKey
    | t :: ts, v :: vs => callNestedMutInnerKeysAt ρ t v ++ callNestedMutInnerKeysAtList ρ ts vs
    | _, _ => []
  termination_by τs _ => sizeOf τs
end

mutual
  def callOuterToPipeKeysAt (innerOrigin : LLBC.Loan → LLBC.Loan)
      (ρ_out ρ_in : RegionVar) : SymTy → SymVal → List BackSlotKey
    | .tuple τs, .tuple vs => callOuterToPipeKeysAtList innerOrigin ρ_out ρ_in τs vs
    | .box τ, .box v => callOuterToPipeKeysAt innerOrigin ρ_out ρ_in τ v
    | .pattern τ _, v => callOuterToPipeKeysAt innerOrigin ρ_out ρ_in τ v
    | .ref ρ' inner .Mut, .borrowMut ℓ_r _ =>
      if ρ' == ρ_out && ρ' != ρ_in && inner.hasBorrows && inner.nestedMutShapeOk &&
         inner.containsRegion ρ_in && (inner.giveBackSlotTy? [ρ_in]).isSome then
        [.outerToPipe (innerOrigin ℓ_r) ρ_in]
      else []
    | _, _ => []
  termination_by τ _ => sizeOf τ

  def callOuterToPipeKeysAtList (innerOrigin : LLBC.Loan → LLBC.Loan)
      (ρ_out ρ_in : RegionVar) : List SymTy → List SymVal → List BackSlotKey
    | t :: ts, v :: vs =>
      callOuterToPipeKeysAt innerOrigin ρ_out ρ_in t v ++
      callOuterToPipeKeysAtList innerOrigin ρ_out ρ_in ts vs
    | _, _ => []
  termination_by τs _ => sizeOf τs
end

mutual
  def callPipeArgKeysAt (innerOrigin : LLBC.Loan → LLBC.Loan) (ρ : RegionVar) :
      SymTy → SymVal → List BackSlotKey
    | .tuple τs, .tuple vs => callPipeArgKeysAtList innerOrigin ρ τs vs
    | .box τ, .box v => callPipeArgKeysAt innerOrigin ρ τ v
    | .pattern τ _, v => callPipeArgKeysAt innerOrigin ρ τ v
    | .ref ρ' inner .Mut, .borrowMut ℓ_pp _ =>
      if ρ != .erased && ρ' != .erased && ρ' != ρ && inner.hasBorrows &&
         inner.nestedMutShapeOk && inner.containsRegion ρ &&
         (inner.giveBackSlotTy? [ρ]).isSome then [.loanInner (innerOrigin ℓ_pp) ρ]
      else []
    | .ref ρ' inner .Mut, .symB σ _ =>
      if ρ != .erased && ρ' != .erased && ρ' != ρ && inner.hasBorrows &&
         inner.nestedMutShapeOk && inner.containsRegion ρ &&
         (inner.giveBackSlotTy? [ρ]).isSome then [.proj σ ρ]
      else []
    | _, _ => []
  termination_by τ _ => sizeOf τ

  def callPipeArgKeysAtList (innerOrigin : LLBC.Loan → LLBC.Loan) (ρ : RegionVar) :
      List SymTy → List SymVal → List BackSlotKey
    | t :: ts, v :: vs => callPipeArgKeysAt innerOrigin ρ t v ++ callPipeArgKeysAtList innerOrigin ρ ts vs
    | _, _ => []
  termination_by τs _ => sizeOf τs
end

mutual
  def callPipeOutKeysAt (innerOrigin : LLBC.Loan → LLBC.Loan) (ρ : RegionVar) :
      SymTy → SymVal → List BackSlotKey
    | .tuple τs, .tuple vs => callPipeOutKeysAtList innerOrigin ρ τs vs
    | .box τ, .box v => callPipeOutKeysAt innerOrigin ρ τ v
    | .pattern τ _, v => callPipeOutKeysAt innerOrigin ρ τ v
    | .ref ρ' inner .Mut, .borrowMut ℓ_r _ =>
      if ρ != .erased && ρ' != .erased && ρ' != ρ && inner.hasBorrows &&
         inner.nestedMutShapeOk && inner.containsRegion ρ &&
         (inner.giveBackSlotTy? [ρ]).isSome then [.loanInner (innerOrigin ℓ_r) ρ]
      else []
    | _, _ => []
  termination_by τ _ => sizeOf τ

  def callPipeOutKeysAtList (innerOrigin : LLBC.Loan → LLBC.Loan) (ρ : RegionVar) :
      List SymTy → List SymVal → List BackSlotKey
    | t :: ts, v :: vs => callPipeOutKeysAt innerOrigin ρ t v ++ callPipeOutKeysAtList innerOrigin ρ ts vs
    | _, _ => []
  termination_by τs _ => sizeOf τs
end

/-- Register key-indexed backward closures from `BackClosureTuple` into `env.backs` along `info.outlivesDagOrder`,
    matching `pipeInSlotTysAt`, `pipeOutSlotTysAt`, `mainInSlotTysAt`, and `mainOutSlotTysAt` 1-to-1. -/
def registerCallBacksAux {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (info : InferredSigSlots)
    (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (argVals? : Option (List SymVal) := none) (retVal? : Option SymVal := none) :
    (regs : List RegionVar) →
    rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)) →
    SymExecEnv ctx → SymExecEnv ctx
  | [], _, env => env
  | [ρ], br, env =>
    match lookupDagAbsId? mainPairs ρ with
    | some id_m =>
      let regs := info.sig.activeRegions
      let ni := info.sig.nestedInnerRegions
      let outerOf := info.sig.outerRegionsOfInner
      let outlChildren := outlivesChildrenFor info.sig
      let mainRetKeys := match retVal? with
        | some v_ret => callDirectMutKeysAt ρ info.sig.output v_ret ++ callProjMutKeysAt ρ info.sig.output v_ret
        | none => (partitionLoanBeforeProj ((A_out ρ).filterMap (inSlotKeyOfEntry? ρ))).map Prod.fst
      let n_ret_nest := (info.sig.output.nestedMutInnerSlotsAt ρ).length
      let n_rem := (info.remSlotTysFor ρ).length
      let mainPipeInKeys :=
        if ni.contains ρ then
          let retNestKeys := match retVal? with
            | some v_ret => callNestedMutInnerKeysAt ρ info.sig.output v_ret
            | none =>
              (((A_out ρ).filterMap (inSlotKeyOfEntry? ρ)).filterMap fun
                | (.proj σ r, _) => some (BackSlotKey.proj σ r)
                | _ => none).take n_ret_nest
          let remKeys := match lookupDagAbsId? pipePairs ρ with
            | some id_p => (List.range n_rem).map (BackSlotKey.edge id_p id_m)
            | none => []
          retNestKeys ++ remKeys
        else []
      let mainOutlInKeys := (outlChildren ρ).flatMap fun r_short =>
        match lookupDagAbsId? mainPairs r_short with
        | some id_s => (List.range (info.remEdgeSlotTysFor r_short ρ).length).map (BackSlotKey.edge id_s id_m)
        | none => []
      let mainInKeys := mainRetKeys ++ mainPipeInKeys ++ mainOutlInKeys
      let mainBackOutKeys := match argVals? with
        | some argVals =>
          (info.sig.inputs.zip argVals).flatMap (fun (t, v) => callDirectMutKeysAt ρ t v) ++
          (info.sig.inputs.zip argVals).flatMap (fun (t, v) => callProjMutKeysAt ρ t v)
        | none => (partitionLoanBeforeProj ((A_in ρ).filterMap (outSlotKeyOfEntry? ρ))).map Prod.fst
      let mainNestedOutKeys :=
        if ni.contains ρ then
          match argVals? with
          | some argVals => (info.sig.inputs.zip argVals).flatMap (fun (t, v) => callNestedMutInnerKeysAt ρ t v)
          | none => []
        else []
      let mainOuterToPipeKeys := (ni.filter (fun ρ_in => (outerOf ρ_in).contains ρ)).flatMap fun ρ_in =>
        match retVal? with
        | some v_ret => callOuterToPipeKeysAt env.innerOrigin ρ ρ_in info.sig.output v_ret
        | none =>
          match lookupDagAbsId? pipePairs ρ_in with
          | some id_p_in =>
            (List.range (info.sig.output.dagOuterEdgeSlotTysFor ρ ρ_in).length).map
              (BackSlotKey.edge id_m id_p_in)
          | none => []
      let mainOutlEdgeKeys := (regs.filter (fun r_long => (outlChildren r_long).contains ρ)).flatMap fun r_long =>
        match lookupDagAbsId? mainPairs r_long with
        | some id_l => (List.range (info.remEdgeSlotTysFor ρ r_long).length).map (BackSlotKey.edge id_m id_l)
        | none => []
      let mainOutKeys := mainBackOutKeys ++ mainNestedOutKeys ++ mainOuterToPipeKeys ++ mainOutlEdgeKeys
      if hni : ni.contains ρ then
        let p : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) ctx.adtMap ×
            BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
          cast (by
            dsimp only [List.map, rightProdType, BackRegionClosure]
            exact ite_eq_left_of_eq_true _ _ (eq_true hni)) br
        let env_m := env.insertBack id_m
          (makeCallBack ctx mainInKeys mainOutKeys
            (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) p.2)
        match lookupDagAbsId? pipePairs ρ with
        | some id_p =>
          let pipeArgKeys := match argVals? with
            | some argVals => (info.sig.inputs.zip argVals).flatMap (fun (t, v) => callPipeArgKeysAt env.innerOrigin ρ t v)
            | none => ((P_in ρ).filterMap (inSlotKeyOfEntry? ρ)).map Prod.fst
          let pipeOuterInKeys := ((outerOf ρ).filter (regs.contains ·)).flatMap fun ρ' =>
            match retVal? with
            | some v_ret => callOuterToPipeKeysAt env.innerOrigin ρ' ρ info.sig.output v_ret
            | none =>
              match lookupDagAbsId? mainPairs ρ' with
              | some id_m_p =>
                (List.range (info.sig.output.dagOuterEdgeSlotTysFor ρ' ρ).length).map
                  (BackSlotKey.edge id_m_p id_p)
              | none => []
          let pipeInKeys := pipeArgKeys ++ pipeOuterInKeys
          let pipeRetNestKeys := match retVal? with
            | some v_ret => callPipeOutKeysAt env.innerOrigin ρ info.sig.output v_ret
            | none => (List.range n_ret_nest).map (BackSlotKey.edge id_p id_p)
          let pipeOutKeys :=
            pipeRetNestKeys ++
            (List.range n_rem).map (BackSlotKey.edge id_p id_m)
          env_m.insertBack id_p
            (makeCallBack ctx pipeInKeys pipeOutKeys
              (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) p.1)
        | none => env_m
      else
        let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
          cast (by
            dsimp only [List.map, rightProdType, BackRegionClosure]
            exact ite_eq_right_of_eq_false _ _ (eq_false hni)) br
        env.insertBack id_m
          (makeCallBack ctx mainInKeys mainOutKeys
            (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) cl)
    | none => env
  | ρ₁ :: ρ₂ :: rest, (br₁, tl), env =>
    let env₁ := registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? [ρ₁] br₁ env
    registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? (ρ₂ :: rest) tl env₁
termination_by regs _ _ => regs.length

def registerCallBacks {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (info : InferredSigSlots)
    (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (backs : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap)
    (env : SymExecEnv ctx)
    (argVals? : Option (List SymVal) := none) (retVal? : Option SymVal := none) : SymExecEnv ctx :=
  registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal?
    info.outlivesDagOrder backs env

/-- Caller-side argument matching & loan/borrow consumption against callee entry projections
    (`CallSiteAbsMatch`), producing `A_call` / `P_call` entries for `buildDagAbsList ... (canEnd := true)`
    and enforcing `CallArgsToAbs`, `ProjOutputDag`, disjointness, `locals`/`anons` preservation, `staticLoans`, and outlives. -/
structure CallSiteAbsMatch (krate : Crate) (opaqueAdts : List TypeDeclId) (fd : FunDecl)
    (Ω_in Ω_post : SymState) (info : InferredSigSlots)
    (argVals : List SymVal) (retVal : SymVal) : Type where
  mainPairs   : List (RegionVar × AbsId)
  pipePairs   : List (RegionVar × AbsId)
  A_in        : RegionVar → List AbsProjEntry
  P_in        : RegionVar → List AbsProjEntry
  A_out       : RegionVar → List AbsProjEntry
  P_out       : RegionVar → List AbsProjEntry
  S_ret       : List (LLBC.Loan × SymTy)
  pipeEntries : RegionVar → List AbsProjEntry
  mainEntries : RegionVar → List AbsProjEntry
  hmain_keys  : mainPairs.map Prod.fst = info.outlivesDagOrder
  hpipe_keys  : pipePairs.map Prod.fst = info.sig.nestedInnerRegions
  hall_nd     : (mainPairs.map Prod.snd ++ pipePairs.map Prod.snd).Nodup
  hargs_abs   : CallArgsToAbs krate opaqueAdts Ω_in info.sig.inputs argVals A_in P_in
  hret_proj   : ProjOutputDag Ω_in info.sig.output retVal A_out P_out S_ret
  hdisjLoan   : DisjAbsDagLoan A_in P_in A_out P_out
  hdisjSym    : DisjAbsDagSym A_in P_in A_out P_out
  hdisjInRet  : (∀ σ, (AbsMapDag.containsSym A_in σ ∨ AbsMapDag.containsSym P_in σ) →
                    retVal.containsSym σ = false) ∧
                (∀ ℓ, (AbsMapDag.containsLoan A_in ℓ ∨ AbsMapDag.containsLoan P_in ℓ) →
                    retVal.containsLoan ℓ = false ∧ ℓ ∉ S_ret.map Prod.fst)
  hstat_nd    : (S_ret.map Prod.fst).Nodup
  hmain_ent   : ∀ ρ, mainEntries ρ = dagAppendDedupLoanShr (A_in ρ) (A_out ρ)
  hpipe_ent   : ∀ ρ, pipeEntries ρ = P_in ρ ++ P_out ρ
  habs_fresh  : ∀ A ∈ buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries true,
                  Ω_in.AbsIdFresh A.id
  hret_fresh  : ∀ σ, retVal.containsSym σ = true → Ω_in.SymFresh σ
  hret_loans  : ∀ ℓ, retVal.containsLoan ℓ = true → Ω_in.LoanFresh ℓ
  hstat_fresh : ∀ p ∈ S_ret, Ω_in.LoanFresh p.1
  hpost_loc   : Ω_post.locals = Ω_in.locals
  hpost_anon  : Ω_post.anons = Ω_in.anons
  hpost_stat  : Ω_post.staticLoans = S_ret.foldl (fun m (ℓ, ty) => m.insert ℓ ty) Ω_in.staticLoans
  hpost_abs   : Ω_post.abs = Ω_in.abs ++ buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries true
  houtlives   : ∀ p ∈ info.sig.outlives, CallerOutlivesOk fd Ω_in p.1 p.2

/-- Helper dispatching `Switch` target block index from concrete discriminant/int value. -/
def switchTargetIdx (branches : List (ConstExpr × Nat)) (fallback : Nat)
    (matchPred : ConstExpr → Bool) : Nat :=
  match branches.find? (fun (c, _) => matchPred c) with
  | some (_, idx) => idx
  | none => fallback

/-- Helper extracting `Enum` discriminant / switch integer value from `ConstExpr`. -/
def constExprMatchInt? (krate : Crate) : ConstExpr → Option Int
  | ⟨.Integer iv, _⟩ => some iv.value
  | ⟨.Bool b, _⟩ => some (if b then 1 else 0)
  | ⟨.Char c, _⟩ => some (Int.ofNat c.val.toNat)
  | ⟨.Discriminant tref vid, _⟩ =>
    match (krate.typeDecls[tref.id]?).join with
    | some td => match td.kind with | .Enum vs => (vs[vid]?).map (·.discriminant.value) | _ => none
    | none => none
  | _ => none

/-- Discriminator for unified `SymEval` judgment (`stmt`, `stmts`, `intArms`, `enumArms`). -/
inductive SymEvalTarget {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) where
  | stmt     (s : Statement)
  | stmts    (ss : List Statement)
  | intArms  (rem : List (ConstExpr × Nat)) (allBranches : List Block)
      (arms : List (Int × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))))
  | enumArms (rem : List ExpandEnumBranch) (dataBranches : List (ConstExpr × Nat))
      (fallback : Nat) (allBranches : List Block)
      (arms : List (Int × (List (Σ τ : SymTy, ctx.carrier τ) →
        SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))))

/-- Whether `tgt` is a statement or statement list (canonical target for `reorgPre`/`stateRelPre`/`postWeaken`). -/
def SymEvalTarget.isStmtOrStmts {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} : SymEvalTarget ctx → Bool
  | .stmt _ | .stmts _ => true
  | _ => false

/- Unified declarative `ITree`-coupled symbolic execution for structured Charon `0.1.340`
   statements and statement lists (`SymEvalStmt` / `SymEvalStmtsCharon`). -/
inductive SymEval {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    (argCount : Nat) :
    SymState → SymEvalTarget ctx → SymPost →
    (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) → Prop where
  | assign {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {dest : MiniRust.LLBC.Reg.Place} {rv : Rvalue}
      {sp : SymPlace} {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {v_new v_old : SymVal} {τ_new τ_dest : SymTy} {h_dest : SymHole}
      {it_rv : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ_new)}
      {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} {post : SymPost}
      {s₀ s₁ s₂ : SymId} (hs₀ : Ω.freshSym ≤ s₀)
      (hrv : EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v_new τ_new Ω₁ it_rv)
      (hexpr : EvalPlaceExprRange krate opaqueAdts ctx sglob s₁ s₂ Ω₁ dest sp Ω₂ it_pl)
      (hbounds : PlaceBoundsOk Ω₂ sp)
      (hres : ResolvePlace Ω₂ sp h_dest)
      (hbox : noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true)
      (hnotInShr : h_dest.insideLoanShr = false)
      (hread : h_dest.read? Ω₂ = some v_old)
      (hnoLB : v_old.hasNoLoansOrBorrows = true)
      (htyDest : placeSymTy? krate ctx.aliasFuel dest = some τ_dest)
      (htyEq : τ_new.eqUpToRegions τ_dest = true)
      (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
      (hpost : post.get .cont_normal = some Ω₄)
      (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω₃ Ω₄ xf_rel) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Assign dest rv)) post
        (fun env => do
          let (env₁, _) ← it_rv env
          let env₂ ← it_pl env₁
          let env₃ ← xf_rel env₂
          pure (.normal env₃))
  | setDiscriminant {Ω Ω₁ Ω₂ Ω₃ : SymState} {dest : MiniRust.LLBC.Reg.Place} {vid : VariantId}
      {sp : SymPlace} {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_dest : SymHole} {v_old : SymVal}
      {tid : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {td : TypeDecl} {variants : List VariantDecl} {vd : VariantDecl}
      {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} {post : SymPost}
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω dest sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlace Ω₁ sp h_dest)
      (hbox : noAliasedBoxDerefPtr Ω₁ sp = true)
      (hnotInShr : h_dest.insideLoanShr = false)
      (hread : h_dest.read? Ω₁ = some v_old)
      (hnoLB : v_old.hasNoLoansOrBorrows = true)
      (hdestTy : placeSymTy? krate ctx.aliasFuel dest = some (.adt tid rs ts cs trs))
      (hnotOp : opaqueAdts.contains tid = false)
      (htd : (krate.typeDecls[tid]?).join = some td)
      (henum : td.kind = .Enum variants)
      (hvd : variants[vid]? = some vd)
      (hfieldless : vd.fields = [])
      (hwrite : h_dest.write? Ω₁ (.variant tid vid vd.discriminant.value []) = some Ω₂)
      (hpost : post.get .cont_normal = some Ω₃)
      (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω₂ Ω₃ xf_rel) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.SetDiscriminant dest vid)) post
        (fun env => do
          let env₁ ← it_pl env
          let env₂ ← xf_rel env₁
          pure (.normal env₂))
  | storageLiveExtra {Ω Ω₁ : SymState} {loc : LocalId} {ty : SymTy} {post : SymPost}
      {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      (hgt : loc > argCount)
      (hdead : Ω.getLocal? loc = some (.dead ty) ∨ Ω.getLocal? loc = some (.live (.bot ty)))
      (hpost : post.get .cont_normal = some Ω₁)
      (hrel : StateRelWithEnv krate opaqueAdts ctx sglob (Ω.storageLive loc ty) Ω₁ xf_rel) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.StorageLive loc)) post (fun env => do let env₁ ← xf_rel env; pure (.normal env₁))
  | storageLiveParam {Ω : SymState} {loc : LocalId} {v : SymVal} {post : SymPost}
      (hle : loc ≤ argCount)
      (hlive : Ω.getLocal? loc = some (.live v))
      (hpost : post.get .cont_normal = some Ω) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.StorageLive loc)) post (fun env => pure (.normal env))
  | storageDead {Ω Ω₁ Ω₂ : SymState} {loc : LocalId} {ty : SymTy} {post : SymPost}
      {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      (hgt : loc > argCount)
      (hbox : noAliasedBoxDerefPtr Ω (.ofLocal loc) = true)
      (hty : Ω.localSymTy? loc = some ty)
      (hdead : Ω.storageDead loc ty = some Ω₁)
      (hpost : post.get .cont_normal = some Ω₂)
      (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω₁ Ω₂ xf_rel) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.StorageDead loc)) post (fun env => do let env₁ ← xf_rel env; pure (.normal env₁))
  | storageDeadParam {Ω : SymState} {loc : LocalId} {post : SymPost}
      (hle : loc ≤ argCount)
      (hpost : post.get .cont_normal = some Ω) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.StorageDead loc)) post (fun env => pure (.normal env))
  | placeMention {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} {post : SymPost}
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hpost : post.get .cont_normal = some Ω₁) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.PlaceMention pl)) post (fun env => do let env₁ ← it_pl env; pure (.normal env₁))
  | dropConditionalBot {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {fnPtr : FnPtr}
      {uw : Block} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_pl : SymHole} {ty : SymTy} {post : SymPost}
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlace Ω₁ sp h_pl)
      (hbox : noAliasedBoxDerefPtr Ω₁ sp = true)
      (hbot : h_pl.read? Ω₁ = some (.bot ty))
      (hpost : post.get .cont_normal = some Ω₁) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Drop pl fnPtr .Conditional uw)) post
        (fun env => do let env₁ ← it_pl env; pure (.normal env₁))
  | dropActive {Ω Ω₁ Ω₂ Ω₃ : SymState} {pl : MiniRust.LLBC.Reg.Place} {fnPtr : FnPtr}
      {kind : DropKind} {uw : Block} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_pl : SymHole} {v : SymVal} {ty : SymTy} {post : SymPost}
      {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlace Ω₁ sp h_pl)
      (hbox : noAliasedBoxDerefPtr Ω₁ sp = true)
      (hnotInShr : h_pl.insideLoanShr = false)
      (hread : h_pl.read? Ω₁ = some v)
      (hnoLB : v.hasNoLoansOrBorrows = true)
      (hnotBot : v.isBot = false)
      (hty : placeSymTy? krate ctx.aliasFuel pl = some ty)
      (hnonNoop : dropOracle.isNoopDrop fnPtr ty = false →
        v.srHasNoBot = true ∧ valMatchesErasedTy krate opaqueAdts v ty = true ∧
        (boxDerefPtrPlacesInVal v).isEmpty = true)
      (hwrite : h_pl.write? Ω₁ (.bot ty) = some Ω₂)
      (hpost : post.get .cont_normal = some Ω₃)
      (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω₂ Ω₃ xf_rel)
      (hval : ∀ env (a : ctx.carrier ty),
        valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω₁ env.vals v ty a) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Drop pl fnPtr kind uw)) post
        (fun env => do
          let env₁ ← it_pl env
          if dropOracle.isNoopDrop fnPtr ty then do
            let env₂ ← xf_rel env₁
            pure (.normal env₂)
          else
            match valOf env₁ with
            | none => Aeneas.ITree.ub "missing sym drop val"
            | some a => do
              dropOracle.dropItree fnPtr ty a
              let env₂ ← xf_rel env₁
              pure (.normal env₂))
  | «assert» {Ω Ω₁ : SymState} {data : AssertData} {uw : Block}
      {v_c : SymVal} {it_c : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar .Bool))}
      {post : SymPost}
      (hcond : EvalOperand krate opaqueAdts ctx sglob Ω data.cond v_c (.scalar .Bool) Ω₁ it_c)
      (hpost : post.get .cont_normal = some Ω₁) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Assert data uw)) post
        (fun env => do
          let (env₁, a_b) ← it_c env
          let b : Bool := cast ctx.carrier_bool a_b
          if b == data.expected then pure (.normal env₁)
          else if data.onFailureIsUb then Aeneas.ITree.ub "LLBC assert UB"
          else Aeneas.ITree.panic)
  | call {Ω Ω_destPre Ω_preArgs Ω_args Ω_mid Ω_dest Ω_fin : SymState} {c : Call}
      {dest : MiniRust.LLBC.Reg.Place} {uw : Block}
      {entry : CallSpecEntry Eff krate ctx}
      {sp_dest : SymPlace} {it_dest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_destPre h_destPost : SymHole} {v_old : SymVal} {τ_dest : SymTy}
      {argVals : List SymVal} {v_ret : SymVal}
      {it_args : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (entry.inputTys.map ctx.carrier))}
      {matchAbs : CallSiteAbsMatch krate opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret}
      {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} {post : SymPost}
      (hspec : callOracle c.func = some entry)
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω dest sp_dest Ω_destPre it_dest)
      (hbounds : PlaceBoundsOk Ω_destPre sp_dest)
      (hresPre : ResolvePlace Ω_destPre sp_dest h_destPre)
      (hbox : noAliasedBoxDerefPtr Ω_destPre sp_dest = true)
      (hnotInShrPre : h_destPre.insideLoanShr = false)
      (hread : h_destPre.read? Ω_destPre = some v_old)
      (hnoLB : v_old.hasNoLoansOrBorrows = true)
      (htyDest : placeSymTy? krate ctx.aliasFuel dest = some τ_dest)
      (hdeinit : h_destPre.write? Ω_destPre (.bot τ_dest) = some Ω_preArgs)
      (hargs : EvalOperands krate opaqueAdts ctx sglob Ω_preArgs c.args argVals entry.inputTys Ω_args it_args)
      (hresPost : ResolvePlace Ω_mid sp_dest h_destPost)
      (hnotInShrPost : h_destPost.insideLoanShr = false)
      (htyEq : entry.outputTy.eqUpToRegions τ_dest = true)
      (hwrite : h_destPost.write? Ω_mid v_ret = some Ω_dest)
      (hpost : post.get .cont_normal = some Ω_fin)
      (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω_dest Ω_fin xf_rel) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Call c dest uw)) post
        (fun env => do
          let env₀ ← it_dest env
          let (env₁, argTup) ← it_args env₀
          let callRes ← entry.callModel argTup
          let callFreshLoans :=
            (loansInVal v_ret ++
              (entry.info.outlivesDagOrder.flatMap fun ρ => (matchAbs.A_out ρ).flatMap loansInAbsEntry) ++
              matchAbs.S_ret.map Prod.fst).eraseDups
          let env₁_mint := callFreshLoans.foldl (fun e ℓ => e.mintFreshLoan Ω_args.allLoans ℓ) env₁
          let env_call : SymExecEnv ctx :=
            if hmut : entry.info.sig.hasNonStaticMutSignature then
              let resPair : ctx.carrier entry.outputTy ×
                  BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts entry.info ctx.adtMap :=
                cast (by simp [CallSpecResult, hmut]) callRes
              let env₁' := env₁_mint.withVals
                (bindProjOutput ctx matchAbs.mainPairs matchAbs.A_out entry.outputTy v_ret resPair.1)
              registerCallBacks ctx entry.info matchAbs.mainPairs matchAbs.pipePairs
                matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out resPair.2 env₁'
                (some argVals) (some v_ret)
            else
              let a_ret : ctx.carrier entry.outputTy := cast (by simp [CallSpecResult, hmut]) callRes
              env₁_mint.withVals (bindProjOutput ctx matchAbs.mainPairs matchAbs.A_out entry.outputTy v_ret a_ret)
          let env₂ ← xf_rel env_call
          pure (.normal env₂))
  | panicStmt {Ω : SymState} {c : Call} {uw : Block} {post : SymPost} :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Panic c uw)) post (fun _ => Aeneas.ITree.panic)
  | switchConcreteBool {Ω Ω₁ : SymState} {data : SwitchData} {branches : List Block}
      {v_s : SymVal} {b : Bool} {blk : Block} {post : SymPost}
      {it_s : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar .Bool))}
      {it_br : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hscrut : EvalOperand krate opaqueAdts ctx sglob Ω data.scrutinee v_s (.scalar .Bool) Ω₁ it_s)
      (hbool : v_s = .bool b)
      (hget : branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false)]? = some blk)
      (hbr : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω₁ (.stmts blk.statements) post it_br) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Switch data branches)) post
        (fun env => do let (env₁, _) ← it_s env; it_br env₁)
  | switchSymBool {Ω Ω₁ : SymState} {data : SwitchData} {branches : List Block}
      {σ : SymId} {blkT blkF : Block} {post : SymPost}
      {it_s : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar .Bool))}
      {it_T it_F : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hscrut : EvalOperand krate opaqueAdts ctx sglob Ω data.scrutinee (.sym σ (.scalar .Bool)) (.scalar .Bool) Ω₁ it_s)
      (hgetT : branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? krate c with | some n => n == 1 | none => false)]? = some blkT)
      (hgetF : branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? krate c with | some n => n == 0 | none => false)]? = some blkF)
      (hbrT : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blkT.statements) post it_T)
      (hbrF : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blkF.statements) post it_F) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Switch data branches)) post
        (fun env => do
          let (env₁, a_b) ← it_s env
          let b : Bool := cast ctx.carrier_bool a_b
          if b then it_T env₁ else it_F env₁)
  | intArmsNil {Ω₁ : SymState} {allBranches : List Block} {post : SymPost} :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.intArms [] allBranches []) post (fun env => pure (.normal env))
  | intArmsCons {Ω₁ : SymState} {c : ConstExpr} {brIdx : Nat} {rest : List (ConstExpr × Nat)}
      {allBranches : List Block} {k : Int} {blk : Block} {post : SymPost}
      {it_k it_rest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {restArms : List (Int × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      (hk : constExprMatchInt? krate c = some k)
      (hblk : allBranches[brIdx]? = some blk)
      (hbr : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk.statements) post it_k)
      (hrest : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.intArms rest allBranches restArms) post it_rest) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.intArms ((c, brIdx) :: rest) allBranches ((k, it_k) :: restArms)) post (fun env => pure (.normal env))
  | switchInt {Ω Ω₁ : SymState} {data : SwitchData} {branches : List Block}
      {v_s : SymVal} {ity : IntegerTy} {post : SymPost}
      {it_s : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar (.Integer ity)))}
      {it_arms : List (Int × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      {it_arms_ign it_def : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {blk_d : Block}
      (hscrut : EvalOperand krate opaqueAdts ctx sglob Ω data.scrutinee v_s (.scalar (.Integer ity)) Ω₁ it_s)
      (harms : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.intArms data.branches branches it_arms) post it_arms_ign)
      (hget_d : branches[data.fallback]? = some blk_d)
      (hdef : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk_d.statements) post it_def) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Switch data branches)) post
        (fun env => do
          let (env₁, a_i) ← it_s env
          match carrierToScalarVal? ctx (.Integer ity) a_i with
          | some sv =>
            match sv.intVal? with
            | some n =>
              match it_arms.find? (fun p => p.1 == n) with
              | some (_, it_k) => it_k env₁
              | none => it_def env₁
            | none => Aeneas.ITree.ub "non-integer scalar in switchInt"
          | none => Aeneas.ITree.ub "invalid scalar carrier in switchInt")
  | switchEnumConcrete {Ω Ω₁ : SymState} {data : SwitchData} {branches : List Block}
      {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {tyId : TypeDeclId} {vid : VariantId} {disc : Int} {fs : List SymVal}
      {adtTy : SymTy} {blk : Block} {post : SymPost}
      {it_br : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hcopy : data.scrutinee = .Copy pl)
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp t)
      (hread : ReadTargetVal krate opaqueAdts ctx sglob Ω₁ t (.variant tyId vid disc fs) adtTy)
      (hget : branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? krate c with | some n => n == disc | none => false)]? = some blk)
      (hbr : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk.statements) post it_br) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Switch data branches)) post
        (fun env => do let env₁ ← it_pl env; it_br env₁)
  | enumArmsNil {Ω : SymState} (dataBranches : List (ConstExpr × Nat)) (fallback : Nat)
      (allBranches : List Block) {post : SymPost} :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.enumArms [] dataBranches fallback allBranches []) post (fun env => pure (.normal env))
  | enumArmsCons {Ω : SymState} {br : ExpandEnumBranch} {rest : List ExpandEnumBranch}
      {dataBranches : List (ConstExpr × Nat)} {fallback : Nat} {allBranches : List Block}
      {blk : Block} {post : SymPost}
      {it_br it_rest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {restArms : List (Int × (List (Σ τ : SymTy, ctx.carrier τ) →
        SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      (hblk : allBranches[switchTargetIdx dataBranches fallback (fun c =>
        match constExprMatchInt? krate c with | some n => n == br.disc | none => false)]? = some blk)
      (hbr : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        br.state (.stmts blk.statements) post it_br)
      (hrest : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.enumArms rest dataBranches fallback allBranches restArms) post it_rest) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.enumArms (br :: rest) dataBranches fallback allBranches
          ((br.disc, fun fieldVals env =>
            match bindSymPairsTyped? ctx br.fields fieldVals env.vals with
            | some Γ_br => it_br (env.withVals (fun _ => Γ_br))
            | none => Aeneas.ITree.ub "enum field mismatch") :: restArms)) post
        (fun env => pure (.normal env))
  | switchEnumSym {Ω Ω₁ : SymState} {data : SwitchData} {branches : List Block}
      {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_scrut : SymHole} {tyId : TypeDeclId}
      {σ : SymId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {enumBranches : List ExpandEnumBranch}
      {it_arms : List (Int × (List (Σ τ : SymTy, ctx.carrier τ) →
        SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      {it_arms_ign : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {post : SymPost}
      (hcopy : data.scrutinee = .Copy pl)
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlace Ω₁ sp h_scrut)
      (hread : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨
        h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)))
      (hexp : ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches)
      (harms : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.enumArms enumBranches data.branches data.fallback branches it_arms) post it_arms_ign) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Switch data branches)) post
        (fun env => do
          let env₁ ← it_pl env
          match env₁.vals σ (.adt tyId rs ts cs trs) with
          | none => Aeneas.ITree.ub "missing sym enum"
          | some a_enum =>
            match ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum with
            | none => Aeneas.ITree.ub "invalid enum variant"
            | some (_vid, d, ⟨fieldTys, tup⟩) =>
              let env₁' := match h_scrut.read? Ω₁ with
                | some (.symB _ _) =>
                  match enumBranches.find? (fun br => br.disc == d) with
                  | some br =>
                    prePackAdtBacks ctx Ω₁.abs σ tyId rs ts cs trs (some br.variantId) fieldTys tup br.fields env₁
                  | none => env₁
                | _ => env₁
              match it_arms.find? (fun p => p.1 == d) with
              | some (_, it_br_fn) => it_br_fn (unpackRightProd ctx fieldTys tup) env₁'
              | none => Aeneas.ITree.ub "missing sym enum arm")
  | loop {Ω Ω_inv : SymState} {body : Block} {post : SymPost}
      {xf_init : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it_body : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hinit : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω_inv xf_init)
      (hbody : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω_inv (.stmts body.statements) (post.enterLoop Ω_inv) it_body) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Loop body)) post
        (fun env => do
          let env_inv ← xf_init env
          Aeneas.ITree.loop (fun env_cur => do
            match ← it_body env_cur with
            | .normal env' => pure (.inl env')
            | .contLoop 0 env' => pure (.inl env')
            | .brk 0 env' => pure (.inr (.normal env'))
            | .brk (d + 1) env' => pure (.inr (.brk d env'))
            | .contLoop (d + 1) env' => pure (.inr (.contLoop d env'))
            | .ret env' => pure (.inr (.ret env'))) env_inv)
  | «break» {Ω : SymState} (d : Nat) {post : SymPost}
      (hpost : post.get (.brk d) = some Ω) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Break d)) post (fun env => pure (.brk d env))
  | «continue» {Ω : SymState} (d : Nat) {post : SymPost}
      (hpost : post.get (.cont_loop d) = some Ω) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Continue d)) post (fun env => pure (.contLoop d env))
  | «return» {Ω : SymState} {v_ret : SymVal} {post : SymPost}
      (hlive : Ω.getLocal? 0 = some (.live v_ret))
      (howned : v_ret.isOwnedReturned = true)
      (hpost : post.get .ret = some Ω) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt .Return) post (fun env => pure (.ret env))
  | unwindTerminate {Ω : SymState} (fid : FunDeclId) {post : SymPost} :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.UnwindTerminate fid)) post (fun _ => Aeneas.ITree.panic)
  | unwindResume {Ω : SymState} {post : SymPost} :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt .UnwindResume) post (fun _ => Aeneas.ITree.panic)
  | undefinedBehavior {Ω : SymState} {post : SymPost} :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt .UndefinedBehavior) post (fun _ => Aeneas.ITree.ub "LLBC UndefinedBehavior")
  | nop {Ω : SymState} {post : SymPost}
      (hpost : post.get .cont_normal = some Ω) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt .Nop) post (fun env => pure (.normal env))
  | unsupported {Ω : SymState} (tag : String) {post : SymPost}
      (hpost : post.normal? = none) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Unsupported tag)) post (fun _ => Aeneas.ITree.ub ("LLBC Unsupported: " ++ tag))
  | nil {Ω : SymState} {post : SymPost}
      (hpost : post.get .cont_normal = some Ω) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmts []) post (fun env => pure (.normal env))
  | cons {Ω Ω_mid : SymState} {s : Statement} {ss : List Statement} {post : SymPost}
      {it_s it_ss : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hs : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmt s) (post.withNormal Ω_mid) it_s)
      (hss : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω_mid (.stmts ss) post it_ss) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmts (s :: ss)) post
        (fun env => do
          match ← it_s env with
          | .normal env' => it_ss env'
          | .brk d env' => pure (.brk d env')
          | .contLoop d env' => pure (.contLoop d env')
          | .ret env' => pure (.ret env'))
  | consDiverge {Ω : SymState} {s : Statement} {ss : List Statement} {post : SymPost}
      {it_s : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hs : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmt s) { post with normal? := none } it_s) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmts (s :: ss)) post it_s
  | shallowBoxDrop {Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState}
      {tmpPl bPl destPl : MiniRust.LLBC.Reg.Place} {c : Call} {uw : Block}
      {rest : List Statement} {post : SymPost}
      {sp_b sp_dest : SymPlace} {tmpLoc : LocalId}
      {it_b it_tmp it_dest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_b h_tmp h_dest : SymHole} {innerTy : SymTy} {v_tmp_old v_dest_old : SymVal}
      {it_rest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hdropCall : isShallowBoxDropCall krate c.func = true)
      (hargs : c.args = [.Move tmpPl])
      (hb_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω bPl sp_b Ω_b it_b)
      (hb_bounds : PlaceBoundsOk Ω_b sp_b)
      (hb_res : ResolvePlace Ω_b sp_b h_b)
      (hb_box : noAliasedBoxDerefPtr Ω_b sp_b = true)
      (hb_notInShr : h_b.insideLoanShr = false)
      (hb_ty : placeSymTy? krate ctx.aliasFuel bPl = some (.box innerTy))
      (hb_read : h_b.read? Ω_b = some (.box (.bot innerTy)))
      (htmp_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω_b tmpPl (.ofLocal tmpLoc) Ω_tmp it_tmp)
      (htmp_bounds : PlaceBoundsOk Ω_tmp (.ofLocal tmpLoc))
      (htmp_res : ResolvePlace Ω_tmp (.ofLocal tmpLoc) h_tmp)
      (htmp_box : noAliasedBoxDerefPtr Ω_tmp (.ofLocal tmpLoc) = true)
      (htmp_notInShr : h_tmp.insideLoanShr = false)
      (htmp_ty : ∃ ρ, placeSymTy? krate ctx.aliasFuel tmpPl = some (.ref ρ (.box innerTy) .Mut))
      (htmp_read : h_tmp.read? Ω_tmp = some v_tmp_old)
      (htmp_noLB : v_tmp_old.hasNoLoansOrBorrows = true)
      (hw_b : h_b.write? Ω_tmp (.bot (.box innerTy)) = some Ω₁)
      (hw_tmp : h_tmp.write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) = some Ω₂)
      (hdest_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω₂ destPl sp_dest Ω_destPre it_dest)
      (hdest_bounds : PlaceBoundsOk Ω_destPre sp_dest)
      (hdest_res : ResolvePlace Ω_destPre sp_dest h_dest)
      (hdest_box : noAliasedBoxDerefPtr Ω_destPre sp_dest = true)
      (hdest_notInShr : h_dest.insideLoanShr = false)
      (hdest_ty : placeSymTy? krate ctx.aliasFuel destPl = some .unit)
      (hdest_read : h_dest.read? Ω_destPre = some v_dest_old)
      (hdest_noLB : v_dest_old.hasNoLoansOrBorrows = true)
      (hw_dest : h_dest.write? Ω_destPre (.tuple []) = some Ω₃)
      (hrest : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω₃ (.stmts rest) post it_rest) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmts (.Assign tmpPl (.Ref bPl .Mut) :: .Call c destPl uw :: rest)) post
        (fun env => do
          let env₁ ← it_b env
          let env₂ ← it_tmp env₁
          let env₃ ← it_dest env₂
          it_rest env₃)
  | reorgPre {Ω Ω' : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
      {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hreorg : ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf)
      (hrest : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω' tgt post it)
      (htgt : tgt.isStmtOrStmts = true := by rfl) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω tgt post (fun env => xf env >>= it)
  | stateRelPre {Ω Ω' : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
      {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω' xf)
      (hrest : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω' tgt post it)
      (htgt : tgt.isStmtOrStmts = true := by rfl) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω tgt post (fun env => xf env >>= it)
  | postWeaken {Ω : SymState} {tgt : SymEvalTarget ctx} {post₁ post₂ : SymPost}
      {xf : SymOutcome → SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hbody : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω tgt post₁ it)
      (hweak : SymPostRefines krate opaqueAdts ctx sglob post₁ post₂ xf)
      (htgt : tgt.isStmtOrStmts = true := by rfl) :
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω tgt post₂
        (fun env => do
          match ← it env with
          | .normal env' => do let env'' ← xf .cont_normal env'; pure (.normal env'')
          | .brk d env' => do let env'' ← xf (.brk d) env'; pure (.brk d env'')
          | .contLoop d env' => do let env'' ← xf (.cont_loop d) env'; pure (.contLoop d env'')
          | .ret env' => do let env'' ← xf .ret env'; pure (.ret env''))

/-- Symbolic evaluation judgment for a single structured statement `s`. -/
@[reducible] def SymEvalStmt {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    (argCount : Nat) (Ω : SymState) (s : Statement) (post : SymPost)
    (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) : Prop :=
  SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.stmt s) post it

/-- Symbolic evaluation judgment for a structured statement list `ss`. -/
@[reducible] def SymEvalStmtsCharon {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    (argCount : Nat) (Ω : SymState) (ss : List Statement) (post : SymPost)
    (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) : Prop :=
  SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.stmts ss) post it

/-- Convenience theorem: lift a single `SymEvalStmt` directly into `SymEvalStmtsCharon` on `[s]`. -/
theorem SymEvalStmtsCharon.single {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {Ω Ω_mid : SymState} {s : Statement} {post : SymPost}
    {it_s : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hs : SymEvalStmt krate opaqueAdts ctx sglob dropOracle callOracle argCount
      Ω s (post.withNormal Ω_mid) it_s)
    (hpost : post.get .cont_normal = some Ω_mid) :
    SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω [s] post
      (fun env => do
        match ← it_s env with
        | .normal env' => pure (.normal env')
        | .brk d env' => pure (.brk d env')
        | .contLoop d env' => pure (.contLoop d env')
        | .ret env' => pure (.ret env')) :=
  SymEval.cons hs (SymEval.nil hpost)

end StmtsAndControl

end Aeneas.Sym
