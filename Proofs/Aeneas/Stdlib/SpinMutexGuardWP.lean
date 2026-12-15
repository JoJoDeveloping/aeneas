/-
  High-Level `OwnStateSpecs` & `OpaqueBorrowAdtSpec` Bridges for `SpinMutexGuard<'a, T>` (`M73`):
  `SpinMutex::{lock, try_lock}` (Mode-1), `SpinMutexGuard::{deref, deref_mut, drop, drop_glue}`
  (1-region & 2-region `[ρ_a, ρ_g]`), `spinMutexOpaqueHooks`, and `SpinMutexGuardConcreteResolved`.
-/
import Proofs.Aeneas.Stdlib.SpinMutexGuardWPCore
import Proofs.Aeneas.Stdlib.SpinMutexOpsWP
import Proofs.Aeneas.IrisWP.OwnStateSpecs

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.IrisWP _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Post-`B3a` Item 6/8 Contracts, `OpaqueBorrowAdtSpec` Hooks, & Instantiation Bundles -/

section SpinMutexGuardWPHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem smg_carrier_adtMap_eq {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap) :
    (fun x => evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts x adtMap 64) =
      hvalid.ctx.carrier := by
  funext x; unfold PolyTyCtx.carrier; rw [hadt]
omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem smg_entails_to_wand {P Q : IProp GF} (h : P ⊢@{IProp GF} Q) : ⊢@{IProp GF} P -∗ Q := by
  iintro HP; iapply h; iexact HP
/-- Pure caller-side bind cursor for post-`B3a` Item 8 (`mutBinds`, `nestedMutBinds`,
    `shrBinds`, `compoundShrBinds`, `projMutBinds`). -/
structure SmgCallBindCursor (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 2 where
  mutBinds         : RegionVar → List (MutPlaceBind T GF Eff pc) := fun _ => []
  nestedMutBinds   : RegionVar → List (MutPlaceBind T GF Eff pc) := fun _ => []
  shrBinds         : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => []
  compoundShrBinds : RegionVar → List (MrPlace × LLBC.Loan × Qp × MrValue × _root_.MiniRust.Ty × SymTy) := fun _ => []
  projMutBinds     : RegionVar → List (List (MutPlaceBind T GF Eff pc)) := fun _ => []
/-- Pop the next `MutPlaceBind` from `mutBinds ρ` (direct) or `nestedMutBinds ρ` (nested). -/
def smgPopCallMutBind (underMut : Bool) (cur : SmgCallBindCursor T GF Eff pc) (ρ : RegionVar) :
    Option (MutPlaceBind T GF Eff pc) × SmgCallBindCursor T GF Eff pc :=
  if underMut then
    match cur.nestedMutBinds ρ with
    | [] => (none, cur)
    | b :: rest => (some b, { cur with nestedMutBinds := fun r => if r == ρ then rest else cur.nestedMutBinds r })
  else
    match cur.mutBinds ρ with
    | [] => (none, cur)
    | b :: rest => (some b, { cur with mutBinds := fun r => if r == ρ then rest else cur.mutBinds r })
/-- Pop the next flat `ShrPlaceBind` from `shrBinds ρ`. -/
def smgPopCallShrBind (cur : SmgCallBindCursor T GF Eff pc) (ρ : RegionVar) :
    Option (ShrPlaceBind T GF Eff pc) × SmgCallBindCursor T GF Eff pc :=
  match cur.shrBinds ρ with
  | [] => (none, cur)
  | b :: rest => (some b, { cur with shrBinds := fun r => if r == ρ then rest else cur.shrBinds r })
/-- Pop the next `CompoundShrPlaceBind` tuple `(place, loan, q, mv_in, ty_in, innerTy)` from `ρ`. -/
def smgPopCallCompoundShrBind (cur : SmgCallBindCursor T GF Eff pc) (ρ : RegionVar) :
    Option (MrPlace × LLBC.Loan × Qp × MrValue × _root_.MiniRust.Ty × SymTy) × SmgCallBindCursor T GF Eff pc :=
  match cur.compoundShrBinds ρ with
  | [] => (none, cur)
  | b :: rest => (some b, { cur with compoundShrBinds := fun r => if r == ρ then rest else cur.compoundShrBinds r })
/-- Post-`B3a` Item-8 `OpaqueBorrowAdtSpec` interface (`ownAdt?`, `ownProjSlot?`, `popAdt?`, `ownShrAdt?`),
    with `(ctx, a_l1)` threaded to `ownAdt?`/`popAdt?`/`ownShrAdt?` so both Mode-1 `SpinMutex::{lock, try_lock}`
    and `SpinMutexGuard::{deref, deref_mut, drop}` tie Layer-1 values to `spinMutexGuardRel`. -/
structure SmgOpaqueBorrowAdtSpec (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 2 where
  ownAdt? :
    ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd),
      LLBCThreadId → (id : TypeDeclId) → (rs : List RegionVar) → (ts : List SymTy) →
      (cs : List Int) → (trs : List SymTraitRef) →
      ctx.carrier (.adt id rs ts cs trs) → MrValue → _root_.MiniRust.Ty →
      SmgCallBindCursor T GF Eff pc → Option (IProp GF × SmgCallBindCursor T GF Eff pc) :=
    fun _ _ _ _ _ _ _ _ _ _ _ => none
  ownProjSlot? :
    ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd),
      LLBCThreadId → RegionVar → TypeDeclId → List RegionVar → List SymTy →
      List Int → List SymTraitRef → (τ_slot : SymTy) → ctx.carrier τ_slot →
      List (MutPlaceBind T GF Eff pc) → Option (IProp GF) :=
    fun _ _ _ _ _ _ _ _ _ _ _ => none
  popAdt? :
    ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd),
      (id : TypeDeclId) → (rs : List RegionVar) → (ts : List SymTy) →
      (cs : List Int) → (trs : List SymTraitRef) →
      ctx.carrier (.adt id rs ts cs trs) → SmgCallBindCursor T GF Eff pc →
      Option (SmgCallBindCursor T GF Eff pc) :=
    fun _ _ _ _ _ _ _ _ => none
  ownShrAdt? :
    ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd),
      LLBCThreadId → RegionVar → (id : TypeDeclId) → (rs : List RegionVar) → (ts : List SymTy) →
      (cs : List Int) → (trs : List SymTraitRef) →
      ctx.carrier (.adt id rs ts cs trs) →
      (MrPlace × LLBC.Loan × Qp × MrValue × _root_.MiniRust.Ty × SymTy) →
      SmgCallBindCursor T GF Eff pc → Option (IProp GF × SmgCallBindCursor T GF Eff pc) :=
    fun _ _ _ _ _ _ _ _ _ _ _ => none
def SmgOpaqueBorrowAdtSpec.empty : SmgOpaqueBorrowAdtSpec T GF Eff pc := {}
private def smgCompoundBindToTuple6 (b : CompoundShrPlaceBind T) :
    MrPlace × LLBC.Loan × Qp × MrValue × _root_.MiniRust.Ty × SymTy :=
  (b.place, b.loan, b.q, b.mv_in, b.ty_in, b.innerTy)
private def smgTuple6ToCompoundBind (t : MrPlace × LLBC.Loan × Qp × MrValue × _root_.MiniRust.Ty × SymTy) :
    CompoundShrPlaceBind T where
  place    := t.1
  loan     := t.2.1
  q        := t.2.2.1
  mv_in    := t.2.2.2.1
  ty_in    := t.2.2.2.2.1
  innerTy  := t.2.2.2.2.2
  boxHeap? := none
private def smgCallBindCursorOfOwn (c : CallBindCursor T GF Eff pc) :
    SmgCallBindCursor T GF Eff pc where
  mutBinds         := c.mutBinds
  nestedMutBinds   := c.nestedMutBinds
  shrBinds         := c.shrBinds
  compoundShrBinds := fun r => (c.compoundShrBinds r).map smgCompoundBindToTuple6
  projMutBinds     := c.projMutBinds
private def smgCallBindCursorMergeToOwn (c₀ : CallBindCursor T GF Eff pc)
    (s : SmgCallBindCursor T GF Eff pc) : CallBindCursor T GF Eff pc where
  mutBinds           := s.mutBinds
  nestedMutBinds     := s.nestedMutBinds
  shrBinds           := s.shrBinds
  compoundShrBinds   := fun r => (s.compoundShrBinds r).map smgTuple6ToCompoundBind
  projMutBinds       := s.projMutBinds
  nestedProjMutBinds := c₀.nestedProjMutBinds
/-- Convert a `SmgOpaqueBorrowAdtSpec` into `OwnStateSpecs.OpaqueBorrowAdtSpec` so
    `SmgMainBackClosureSpec` matches `OwnStateSpecs.MainBackClosureSpec` definitionally. -/
noncomputable def smgToOwnOpaqueSpec (s : SmgOpaqueBorrowAdtSpec T GF Eff pc) :
    OpaqueBorrowAdtSpec T GF Eff pc where
  ownAdt? := fun ctx γt id rs ts cs trs a_l1 mv ty_mr cur =>
    (s.ownAdt? ctx γt id rs ts cs trs a_l1 mv ty_mr (smgCallBindCursorOfOwn cur)).map
      fun (P, s₁) => (P, smgCallBindCursorMergeToOwn cur s₁)
  ownProjSlot? := s.ownProjSlot?
  popAdt? := fun ctx id rs ts cs trs a_l1 cur =>
    (s.popAdt? ctx id rs ts cs trs a_l1 (smgCallBindCursorOfOwn cur)).map
      (smgCallBindCursorMergeToOwn cur)
  ownShrAdt? := fun ctx γt ρ id rs ts cs trs a_l1 b cur =>
    if b.boxHeap?.isSome then some (iprop(⌜False⌝), cur)
    else
      (s.ownShrAdt? ctx γt ρ id rs ts cs trs a_l1 (smgCompoundBindToTuple6 b) (smgCallBindCursorOfOwn cur)).map
        fun (P, s₁) => (P, smgCallBindCursorMergeToOwn cur s₁)
/-- Guard relation wrapper parameterized by `useLater : Bool` (`false` = `spinMutexGuardRel` for
    `Deref`/`DerefMut`/`Drop`/`DropGlue`; `true` = `▷ spinMutexGuardRel` for `SpinMutex::{lock, try_lock}`). -/
noncomputable def smgGuardRelOpt {H_T : HiTyRel T GF Eff pc}
    (useLater : Bool) (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon γt : LLBCThreadId) (q : Qp) (a : SpinMutexId) (u : LLBCVal)
    (p_mtx : MrPlace) (x : H_T.HiTy) (mv_g : MrValue) : IProp GF :=
  if useLater then iprop(▷ spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_g)
  else spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_g
/-- Tie a popped `ShrPlaceBind` (when non-`'static` top-level `SpinMutexGuard<'a, T>` drains `cur.shrBinds ρ_a`)
    to the underlying mutex place/fraction/HiTyRel so by-value `SpinMutex::unlock` restores `ShrReturnWands`. -/
noncomputable def smgOptShrBindMatchesMtx {H_T : HiTyRel T GF Eff pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (ob : Option (ShrPlaceBind T GF Eff pc)) (q : Qp) (p_mtx : MrPlace)
    (a : SpinMutexId) (u : LLBCVal) : IProp GF :=
  match ob with
  | none => iprop(emp)
  | some b =>
    iprop(⌜b.place = p_mtx ∧ b.q = q ∧ b.u = u ∧
        ∃ hH : b.H_in = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br,
          cast (congrArg HiTyRel.HiTy hH) b.a_hi = a⌝ ∗
      (b.loan ↦addr b.place))
/-- Post-`B3a` Item-8 `OpaqueBorrowAdtSpec` instantiation for `SpinMutex<'a, T>`,
    `SpinMutexGuard<'a, T>`, and `Option<SpinMutexGuard<'a, T>>`:
    - `ownAdt?` handles both `SpinMutexGuard<'a, T>` (`guardId`) and `Option<SpinMutexGuard<'a, T>>`
      (`optGuardId`, unpacking `Option (SpinMutexGuardVal Val)` and tying `some g` to
      `spinMutexGuardRel` / `ocfg.someDisc` and `none` to `ocfg.noneDisc`);
    - `ownProjSlot?` handles empty mutable-projection slots `bs = []` on `guardId` / `optGuardId`
      for 2-region `DerefMut::deref_mut` (`'a ∈ nestedInnerRegions`);
    - `popAdt?` drains `cur.shrBinds ρ_a` when `SpinMutexGuard<'a, T>` (or `Option.some`) carries a
      non-`'static` region `ρ_a ≠ .erased`, leaving `cur` unchanged for `Option.none` or `'static`;
    - `ownShrAdt?` unpacks `&'ρ_g SpinMutexGuard<'a, T>`'s `spinMutexGuardRel` for `Deref::deref`. -/
noncomputable def spinMutexOpaqueHooks {Val : Type} {H_T : HiTyRel T GF Eff pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hHi_T : H_T.HiTy = Val) (guardId optGuardId : TypeDeclId)
    (decodeGuard? : ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx.carrier (.adt guardId rs ts cs trs) → Option (SpinMutexGuardVal Val))
    (decodeOptGuard? : ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx.carrier (.adt optGuardId rs ts cs trs) → Option (Option (SpinMutexGuardVal Val)))
    (useLater : Bool := false) :
    SmgOpaqueBorrowAdtSpec T GF Eff pc where
  ownAdt? {_ _} ctx γt id rs ts cs trs a_l1 mv ty_mr cur :=
    if hid : id = guardId then
      let a_g : ctx.carrier (.adt guardId rs ts cs trs) :=
        cast (congrArg (fun d => ctx.carrier (.adt d rs ts cs trs)) hid) a_l1
      match decodeGuard? ctx rs ts cs trs a_g with
      | none => some (iprop(⌜False⌝), cur)
      | some g =>
        let popRes : Option (ShrPlaceBind T GF Eff pc) × SmgCallBindCursor T GF Eff pc :=
          match rs with
          | [ρ_a] => if ρ_a != RegionVar.erased then smgPopCallShrBind cur ρ_a else (none, cur)
          | _ => (none, cur)
        some (iprop(∃ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy),
          ⌜g = SpinMutexGuardVal.mk a.mutexId (cast hHi_T x) ∧
            SizedPlaceAddrBounds T p_mtx cfg.head.headSizeAndAlign.1 cfg.head.align ∧
            mv = Value.Tuple [Value.Ptr p_mtx.ptr] ∧ ty_mr = gcfg.guardTy⌝ ∗
          smgOptShrBindMatchesMtx cfg Inv γt_canon mtxSem br popRes.1 q p_mtx a u ∗
          smgGuardRelOpt useLater cfg Inv γt_canon γt q a u p_mtx x mv), popRes.2)
    else if hoid : id = optGuardId then
      let a_o : ctx.carrier (.adt optGuardId rs ts cs trs) :=
        cast (congrArg (fun d => ctx.carrier (.adt d rs ts cs trs)) hoid) a_l1
      match decodeOptGuard? ctx rs ts cs trs a_o with
      | none => none
      | some none =>
        some (iprop(⌜mv = Value.Variant ocfg.noneDisc unitValue ∧ ty_mr = ocfg.optTy⌝), cur)
      | some (some g) =>
        let popRes : Option (ShrPlaceBind T GF Eff pc) × SmgCallBindCursor T GF Eff pc :=
          match ts with
          | [.adt gId [ρ_a] _ _ _] =>
            if (gId == guardId) && (ρ_a != RegionVar.erased) then smgPopCallShrBind cur ρ_a else (none, cur)
          | _ => (none, cur)
        some (iprop(∃ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy),
          ⌜g = SpinMutexGuardVal.mk a.mutexId (cast hHi_T x) ∧
            SizedPlaceAddrBounds T p_mtx cfg.head.headSizeAndAlign.1 cfg.head.align ∧
            mv = Value.Variant ocfg.someDisc (Value.Tuple [Value.Ptr p_mtx.ptr]) ∧ ty_mr = ocfg.optTy⌝ ∗
          smgOptShrBindMatchesMtx cfg Inv γt_canon mtxSem br popRes.1 q p_mtx a u ∗
          smgGuardRelOpt useLater cfg Inv γt_canon γt q a u p_mtx x (Value.Tuple [Value.Ptr p_mtx.ptr])), popRes.2)
    else none
  ownProjSlot? {_ _} _ctx _γt _ρ id _rs ts _cs _trs _τ_slot _a_slot bs :=
    let isOptGuardTs := match ts with | [.adt gId _ _ _ _] => gId == guardId | _ => false
    if ((id == guardId) || (id == optGuardId && isOptGuardTs)) && bs.isEmpty then some (iprop(emp))
    else none
  popAdt? {_ _} ctx id rs ts cs trs a_l1 cur :=
    if _hid : id = guardId then
      match rs with
      | [ρ_a] =>
        if ρ_a != .erased then
          match smgPopCallShrBind cur ρ_a with
          | (some _, cur₁) => some cur₁
          | (none, _) => none
        else some cur
      | _ => some cur
    else if hoid : id = optGuardId then
      let a_o : ctx.carrier (.adt optGuardId rs ts cs trs) :=
        cast (congrArg (fun d => ctx.carrier (.adt d rs ts cs trs)) hoid) a_l1
      match decodeOptGuard? ctx rs ts cs trs a_o with
      | none => none
      | some none => some cur
      | some (some _) =>
        match ts with
        | [.adt gId [ρ_a] _ _ _] =>
          if gId == guardId && ρ_a != .erased then
            match smgPopCallShrBind cur ρ_a with
            | (some _, cur₁) => some cur₁
            | (none, _) => none
          else some cur
        | _ => some cur
    else none
  ownShrAdt? {_ _} ctx γt _ρ id rs ts cs trs a_l1 b cur :=
    if hid : id = guardId then
      let a_g : ctx.carrier (.adt guardId rs ts cs trs) :=
        cast (congrArg (fun d => ctx.carrier (.adt d rs ts cs trs)) hid) a_l1
      match decodeGuard? ctx rs ts cs trs a_g with
      | none => some (iprop(⌜False⌝), cur)
      | some g =>
        some (iprop(∃ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy),
          ⌜g = ⟨a.mutexId, cast hHi_T x⟩ ∧ b.2.2.1 = 1 ∧
            SizedPlaceAddrBounds T p_mtx cfg.head.headSizeAndAlign.1 cfg.head.align ∧
            b.2.2.2.1 = .Tuple [.Ptr p_mtx.ptr] ∧ b.2.2.2.2.1 = gcfg.guardTy⌝ ∗
          smgGuardRelOpt useLater cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])), cur)
    else none
/-- Caller-side call bindings for post-`B3a` Item 6/8 (`SmgSigFnSpec` / `SmgPolyFnSpec`). -/
structure SmgCallBinds (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (info : InferredSigSlots) : Type 2 where
  a_args           : rightProdType (info.sig.inputs.map ctx.carrier)
  mutBinds         : RegionVar → List (MutPlaceBind T GF Eff pc) := fun _ => []
  nestedMutBinds   : RegionVar → List (MutPlaceBind T GF Eff pc) := fun _ => []
  shrBinds         : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => []
  compoundShrBinds : RegionVar → List (MrPlace × LLBC.Loan × Qp × MrValue × _root_.MiniRust.Ty × SymTy) := fun _ => []
  projMutBinds     : RegionVar → List (List (MutPlaceBind T GF Eff pc)) := fun _ => []
  Ψ :
    (if info.sig.hasNonStaticMutSignature then
      ctx.carrier info.sig.output ×
      BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
    else ctx.carrier info.sig.output) → IProp GF
def SmgCallBinds.toCursor {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {info : InferredSigSlots} (binds : SmgCallBinds T GF Eff pc ctx info) :
    SmgCallBindCursor T GF Eff pc where
  mutBinds         := binds.mutBinds
  nestedMutBinds   := binds.nestedMutBinds
  shrBinds         := binds.shrBinds
  compoundShrBinds := binds.compoundShrBinds
  projMutBinds     := binds.projMutBinds
/-- Post-`B3a` cursor stepper matching Item 8.2 (`popAdt?` + `ownShrAdt?` + `compoundShrBinds`). -/
def smgPopCallValBindsVal {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (underMut : Bool) :
    (τ : SymTy) → ctx.carrier τ → SmgCallBindCursor T GF Eff pc → Bool × SmgCallBindCursor T GF Eff pc
  | τ, a_l1, cur =>
    if !τ.hasBorrows then (true, cur)
    else
      match τ with
      | .pattern base pat => smgPopCallValBindsVal ctx opaqueSpec γt underMut base (cast (ctx.carrier_pattern base pat) a_l1) cur
      | .box inner => smgPopCallValBindsVal ctx opaqueSpec γt underMut inner (cast (ctx.carrier_box inner) a_l1) cur
      | .ref ρ inner .Mut =>
        if ρ == .erased then (false, cur)
        else
          let (ob, cur₁) := smgPopCallMutBind underMut cur ρ
          match ob with
          | none => (false, cur₁)
          | some _ =>
            if !inner.hasBorrows then (true, cur₁)
            else smgPopCallValBindsVal ctx opaqueSpec γt true inner (cast (ctx.carrier_ref ρ inner .Mut) a_l1) cur₁
      | .ref ρ inner .Shared =>
        if !inner.hasBorrows then
          let (ob, cur₁) := smgPopCallShrBind cur ρ
          (ob.isSome, cur₁)
        else if ρ != .erased then
          match inner with
          | .adt id rs ts cs trs =>
            let (ob, cur₁) := smgPopCallCompoundShrBind cur ρ
            match ob with
            | none => (false, cur₁)
            | some b =>
              match opaqueSpec.ownShrAdt? ctx γt ρ id rs ts cs trs (cast (ctx.carrier_ref ρ _ .Shared) a_l1) b cur₁ with
              | some (_, cur₂) => (true, cur₂)
              | none => (false, cur₁)
          | _ => (false, cur)
        else (false, cur)
      | .adt id rs ts cs trs =>
        if underMut then (true, cur)
        else
          match opaqueSpec.popAdt? ctx id rs ts cs trs a_l1 cur with
          | some cur₁ => (true, cur₁)
          | none => (false, cur)
      | _ => (false, cur)
/-- Post-`B3a` Item-8 `OwnCallVal` judgment for 1-arg/return `SpinMutex*` signatures,
    matching `OwnCallValCore` + Item 8 (`ownAdt?`, `ownShrAdt?`, `b.innerTy.hasBorrows`,
    `env.resolve? b.innerTy = none`). -/
noncomputable def smgOwnCallValCore {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (underMut : Bool) (τ : SymTy) (a_l1 : ctx.carrier τ) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur : SmgCallBindCursor T GF Eff pc) : IProp GF :=
  if !τ.hasBorrows then
    OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr
  else
    match τ with
    | .ref ρ inner .Mut =>
      if ρ == .erased then iprop(⌜False⌝)
      else
        let (ob, cur₁) := smgPopCallMutBind underMut cur ρ
        match ob with
        | none => iprop(⌜False⌝)
        | some b =>
          if !inner.hasBorrows then
            match hres : env.resolve? inner with
            | none => iprop(⌜False⌝)
            | some H_in =>
              iprop(∃ (v_in : LLBCVal) (a_hi : H_in.HiTy),
                ⌜mv = .Ptr b.place.ptr ∧
                  ty_mr = .Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee) ∧
                  b.place.aligned = true ∧
                  b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
                  b.innerTy.hasBorrows = false ∧
                  b.H_in = H_in ∧
                  bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Mut) a_l1) a_hi⌝ ∗
                (b.loan ↦addr b.place) ∗ H_in.ownHiPlace γt b.place a_hi v_in ∗ PlaceInboundsFor H_in b.place)
          else
            match inner with
            | .adt id rs ts cs trs =>
              iprop(∃ (pt : PointeeInfo) (mv_in : MrValue),
                ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Mutable pt) ∧
                  b.ty_mr.layout? T = some pt.layout ∧ b.place.aligned = true ∧
                  b.innerTy = .adt id rs ts cs trs ∧ b.innerTy.hasBorrows = true ∧
                  env.resolve? b.innerTy = none ∧
                  b.H_in.semInterp.resolvedTy.ty.layout? T = some pt.layout⌝ ∗
                (b.loan ↦addr b.place) ∗ liveOwnedPointeePts pc b.place mv_in b.ty_mr ∗
                PlaceInboundsForTy T b.ty_mr b.place ∗
                match opaqueSpec.ownAdt? ctx γt id rs ts cs trs
                    (cast (ctx.carrier_ref ρ (.adt id rs ts cs trs) .Mut) a_l1) mv_in b.ty_mr cur₁ with
                | some (P_op, _) => P_op
                | none => iprop(⌜False⌝))
            | _ => iprop(⌜False⌝)
    | .ref ρ inner .Shared =>
      if !inner.hasBorrows then
        let (ob, _) := smgPopCallShrBind cur ρ
        match ob with
        | none => iprop(⌜False⌝)
        | some b =>
          match hres : env.resolve? inner with
          | none => iprop(⌜False⌝)
          | some H_in =>
            iprop(∃ hH : b.H_in = H_in,
              ⌜mv = .Ptr b.place.ptr ∧
                ty_mr = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) ∧
                b.place.aligned = true ∧
                b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
                b.innerTy.hasBorrows = false ∧
                bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Shared) a_l1) (hH ▸ b.a_hi)⌝ ∗
              (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗ PlaceInboundsFor b.H_in b.place)
      else if ρ != .erased then
        match inner with
        | .adt id rs ts cs trs =>
          let (ob, cur₁) := smgPopCallCompoundShrBind cur ρ
          match ob with
          | none => iprop(⌜False⌝)
          | some b =>
            match opaqueSpec.ownShrAdt? ctx γt ρ id rs ts cs trs
                (cast (ctx.carrier_ref ρ (.adt id rs ts cs trs) .Shared) a_l1) b cur₁ with
            | some (P_op, _) =>
              iprop(∃ pt : PointeeInfo,
                ⌜mv = .Ptr b.1.ptr ∧ ty_mr = .Ptr (.Ref .Immutable pt) ∧
                  b.2.2.2.2.1.layout? T = some pt.layout ∧ b.1.aligned = true ∧
                  b.2.2.2.2.2.eraseSlotTy = (SymTy.adt id rs ts cs trs).eraseSlotTy ∧
                  b.2.2.2.2.2.hasBorrows = true⌝ ∗
                (b.2.1 ↦addr b.1) ∗
                live_place_pts T pc.env b.1 (.own b.2.2.1) b.2.2.2.1 b.2.2.2.2.1 ∗
                live_place_inbounds T b.1 (Target.ptrSize T) ∗
                P_op)
            | none => iprop(⌜False⌝)
        | _ => iprop(⌜False⌝)
      else iprop(⌜False⌝)
    | .adt id rs ts cs trs =>
      match opaqueSpec.ownAdt? ctx γt id rs ts cs trs a_l1 mv ty_mr cur with
      | some (P_op, _) => P_op
      | none => iprop(⌜False⌝)
    | _ => iprop(⌜False⌝)
/-- Exact post-`B3a` Item-8 `OwnOpaqueShrAdtInputs` collector over signature inputs (`[τ₀]`):
    only collects `opaqueSpec.ownShrAdt?` when `inner.hasBorrows = true` and `ρ' != .erased`
    (borrow-free `&'ρ SpinMutex<T>` has `inner.hasBorrows = false`, returning `emp`). -/
noncomputable def smgOwnOpaqueShrAdtInputs {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : SmgCallBinds T GF Eff pc ctx info)
    (γt : LLBCThreadId) (ρ : RegionVar) : IProp GF :=
  match h : info.sig.inputs with
  | [.ref ρ' inner .Shared] =>
    if !inner.hasBorrows then iprop(emp)
    else if ρ' == ρ && ρ' != .erased then
      let a_ref : ctx.carrier inner :=
        cast (ctx.carrier_ref ρ' inner .Shared) (cast (by rw [h]; rfl) binds.a_args)
      match hinner : inner with
      | .adt id rs ts cs trs =>
        let a_adt : ctx.carrier (.adt id rs ts cs trs) := cast (congrArg ctx.carrier hinner) a_ref
        let (ob, cur₁) := smgPopCallCompoundShrBind binds.toCursor ρ'
        match ob with
        | none => iprop(⌜False⌝)
        | some b =>
          match opaqueSpec.ownShrAdt? ctx γt ρ' id rs ts cs trs a_adt b cur₁ with
          | some (P_op, _) => P_op
          | none => iprop(⌜False⌝)
      | _ => iprop(emp)
    else iprop(emp)
  | _ => iprop(emp)
/-- Post-`B3a` Item-8 `ShrReturnWands` with `NaPool γt (↑unsyncN)`, `|={⊤}=>`, and `smgOwnOpaqueShrAdtInputs`. -/
noncomputable def SmgShrReturnWands {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : SmgCallBinds T GF Eff pc ctx info)
    (retCur : SmgCallBindCursor T GF Eff pc) (γt : LLBCThreadId) : IProp GF :=
  iprop([∗list] ρ ∈ info.sig.activeRegions,
    (NaPool γt (↑unsyncN) -∗
      (([∗list] b_ret ∈ retCur.shrBinds ρ,
          (b_ret.loan ↦addr b_ret.place) ∗
          b_ret.H_in.shrHiPlace γt b_ret.q b_ret.place b_ret.a_hi b_ret.w b_ret.u) ∗
        ([∗list] b_ret ∈ retCur.compoundShrBinds ρ,
          (b_ret.2.1 ↦addr b_ret.1) ∗
          live_place_pts T pc.env b_ret.1 (.own b_ret.2.2.1) b_ret.2.2.2.1 b_ret.2.2.2.2.1)) -∗
      |={⊤}=> NaPool γt (↑unsyncN) ∗
        (([∗list] b_in ∈ binds.shrBinds ρ,
            (b_in.loan ↦addr b_in.place) ∗
            b_in.H_in.shrHiPlace γt b_in.q b_in.place b_in.a_hi b_in.w b_in.u) ∗
          ([∗list] b_in ∈ binds.compoundShrBinds ρ,
            (b_in.2.1 ↦addr b_in.1) ∗
            live_place_pts T pc.env b_in.1 (.own b_in.2.2.1) b_in.2.2.2.1 b_in.2.2.2.2.1) ∗
          smgOwnOpaqueShrAdtInputs ctx opaqueSpec binds γt ρ)))
/-- Post-`B3a` Item-6 consuming-`wpWith` `MainBackClosureSpec` (`naPool`, `OwnMainSlotTuple`,
    `∀ TermPost', ... wpWith ... TermPost' (cl a_in) Ψ_back -∗ |={⊤}=> ∃ a_out, naPool ∗ OwnMainSlotTuple ∗ Ψ_back a_out`). -/
noncomputable def SmgMainBackClosureSpec {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (_TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : SmgCallBinds T GF Eff pc ctx info)
    (retCur : SmgCallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (ρ : RegionVar)
    (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
      (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap) : IProp GF :=
  let ownOp := smgToOwnOpaqueSpec opaqueSpec
  let inDirLen := (info.sig.output.directMutSlotTysAt ρ).length
  let inProjLen := (info.sig.output.projMutSlotTysAt ρ).length
  let inProjOrig := info.sig.output.projMutOrigAdtTysAt ρ
  let inNestLen := (if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutInnerSlotsAt ρ else []).length
  let inNestOrig := if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutOrigInnerTysAt ρ else []
  let outDirLen := (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length
  let outProjLen := (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length
  let outProjOrig := info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt ρ)
  let outNestLen := (if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) else []).length
  let outNestOrig := if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ) else []
  iprop(∀ (TermPost' : TerminationInfo → IProp GF)
      (a_in : rightProdType ((mainInSlotTysAt info ρ).map ctx.carrier))
      (Ψ_back : rightProdType ((mainOutSlotTysAt info ρ).map ctx.carrier) → IProp GF),
    NaPool γt (↑unsyncN) -∗
    OwnMainSlotTuple env ctx bridge ownOp γt ρ inDirLen inProjLen inNestLen
      inProjOrig inNestOrig (retCur.mutBinds ρ) (retCur.projMutBinds ρ)
      (retCur.nestedMutBinds ρ) []
      (wirePreds.mainInWire ρ) (unpackRightProd ctx (mainInSlotTysAt info ρ) a_in) -∗
    wpWith (MSpecs γt) ⊤ TermPost' (cl a_in) Ψ_back -∗
    |={⊤}=> ∃ a_out,
      NaPool γt (↑unsyncN) ∗
      OwnMainSlotTuple env ctx bridge ownOp γt ρ outDirLen outProjLen outNestLen
        outProjOrig outNestOrig (binds.mutBinds ρ) (binds.projMutBinds ρ)
        (binds.nestedMutBinds ρ) []
        (wirePreds.mainOutWire ρ) (unpackRightProd ctx (mainOutSlotTysAt info ρ) a_out)
        (fun r => binds.shrBinds r ++ retCur.shrBinds r) wirePreds.nestedInTicket ∗
      Ψ_back a_out)
/-- Post-`B3a` 1-arg `OwnCallArgs` (`smgPopCallValBindsVal`, 5 empty-queue checks, `smgOwnCallValCore`). -/
noncomputable def SmgOwnCallArgs1 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : SmgCallBinds T GF Eff pc ctx info)
    (γt : LLBCThreadId) (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (τ₀ : SymTy) (h_in : info.sig.inputs = [τ₀]) : IProp GF :=
  let a₀ : ctx.carrier τ₀ := cast (by rw [h_in]; rfl) binds.a_args
  let (ok, cur_rem) := smgPopCallValBindsVal ctx opaqueSpec γt false τ₀ a₀ binds.toCursor
  iprop(∃ (mv0 : MrValue) (ty0 : _root_.MiniRust.Ty),
    ⌜args = [(mv0, ty0)] ∧ ok = true ∧
      ∀ ρ, cur_rem.mutBinds ρ = [] ∧ cur_rem.nestedMutBinds ρ = [] ∧ cur_rem.shrBinds ρ = [] ∧
        cur_rem.compoundShrBinds ρ = [] ∧ cur_rem.projMutBinds ρ = []⌝ ∗
    smgOwnCallValCore env ctx bridge opaqueSpec γt false τ₀ a₀ mv0 ty0 binds.toCursor)
/-- Post-`B3a` `OwnCallRet` (`smgPopCallValBindsVal`, 5 empty-queue checks, `smgOwnCallValCore`). -/
noncomputable def SmgOwnCallRet {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (retCur : SmgCallBindCursor T GF Eff pc)
    (γt : LLBCThreadId) (a_ret : ctx.carrier info.sig.output) (rv : MrValue) : IProp GF :=
  let (ok, cur_rem) := smgPopCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret retCur
  iprop(∃ ty_ret : _root_.MiniRust.Ty,
    ⌜ok = true ∧ ∀ ρ, cur_rem.mutBinds ρ = [] ∧ cur_rem.nestedMutBinds ρ = [] ∧ cur_rem.shrBinds ρ = [] ∧
      cur_rem.compoundShrBinds ρ = [] ∧ cur_rem.projMutBinds ρ = []⌝ ∗
    smgOwnCallValCore env ctx bridge opaqueSpec γt false info.sig.output a_ret rv ty_ret retCur)
/-- Convert `SmgCallBinds` to `OwnStateSpecs.AeneasCallBinds` (`nestedProjMutBinds := fun _ => []`). -/
noncomputable def smgBindsToOwn {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {info : InferredSigSlots}
    (binds : SmgCallBinds T GF Eff pc ctx info) : AeneasCallBinds T GF Eff pc ctx info where
  a_args             := binds.a_args
  mutBinds           := binds.mutBinds
  nestedMutBinds     := binds.nestedMutBinds
  shrBinds           := binds.shrBinds
  compoundShrBinds   := fun r => (binds.compoundShrBinds r).map smgTuple6ToCompoundBind
  projMutBinds       := binds.projMutBinds
  nestedProjMutBinds := fun _ => []
  Ψ                  := binds.Ψ
/-- Post-`B3a` `BackTupleSpecAux` aligned with `OwnStateSpecs.BackTupleSpecAux` and consuming-`wpWith`
    `SmgMainBackClosureSpec` (including 2-region `nestedInnerRegions` via `PipeBackClosureSpec ∗ MainBackClosureSpec`). -/
noncomputable def SmgBackTupleSpecAux {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : SmgCallBinds T GF Eff pc ctx info)
    (retCur : SmgCallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) :
    (regs : List RegionVar) →
    rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)) →
    IProp GF
  | [], _ => iprop(emp)
  | [ρ], br =>
    if hni : info.sig.nestedInnerRegions.contains ρ then
      let ownOp := smgToOwnOpaqueSpec opaqueSpec
      let ownBinds := smgBindsToOwn binds
      let ownRet := smgCallBindCursorMergeToOwn {} retCur
      let p : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) ctx.adtMap ×
          BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
        cast (by
          dsimp only [List.map, rightProdType, BackRegionClosure]
          exact ite_eq_left_of_eq_true _ _ (eq_true hni)) br
      iprop(PipeBackClosureSpec env ctx bridge ownOp MSpecs TermPost ownBinds ownRet wirePreds γt ρ p.1 ∗
        MainBackClosureSpec env ctx bridge ownOp MSpecs TermPost ownBinds ownRet wirePreds γt ρ p.2)
    else
      let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
          (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
        cast (by
          dsimp only [List.map, rightProdType, BackRegionClosure]
          exact ite_eq_right_of_eq_false _ _ (eq_false hni)) br
      SmgMainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ cl
  | ρ₁ :: ρ₂ :: rest, (br₁, tl) =>
    iprop(SmgBackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt [ρ₁] br₁ ∗
      SmgBackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt (ρ₂ :: rest) tl)
termination_by regs _ => regs.length
/-- Post-`B3a` full `BackTupleSpec`. -/
noncomputable def SmgBackTupleSpec {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : SmgCallBinds T GF Eff pc ctx info)
    (retCur : SmgCallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId)
    (backs : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap) :
    IProp GF :=
  SmgBackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt info.outlivesDagOrder backs
/-- Post-`B3a` combined return-value, consuming backward-closure, and `|={⊤}=>` shared-return ownership. -/
noncomputable def SmgOwnCallRetAndBacks {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : SmgCallBinds T GF Eff pc ctx info)
    (retCur : SmgCallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId)
    (res :
      if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output)
    (rv : MrValue) : IProp GF :=
  match hmut : info.sig.hasNonStaticMutSignature with
  | true =>
    let pair : ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap :=
      cast (by simp [hmut]) res
    iprop(SmgOwnCallRet env ctx bridge opaqueSpec retCur γt pair.1 rv ∗
      SmgBackTupleSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt pair.2 ∗
      SmgShrReturnWands ctx opaqueSpec binds retCur γt)
  | false =>
    let a_ret : ctx.carrier info.sig.output := cast (by simp [hmut]) res
    iprop(SmgOwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv ∗
      SmgShrReturnWands ctx opaqueSpec binds retCur γt)
/-- Post-`B3a` Item 6/8 signature-level `LFnSpec GF` matching `OwnStateSpecs.aeneasSigFnSpec`. -/
noncomputable def smgB3aSigFnSpec
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (τ₀ : SymTy) (h_in : info.sig.inputs = [τ₀])
    (f_itree :
      rightProdType (info.sig.inputs.map ctx.carrier) →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
        else ctx.carrier info.sig.output))
    (binds : SmgCallBinds T GF Eff pc ctx info)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc := SmgOpaqueBorrowAdtSpec.empty) : LFnSpec GF where
  Pre γt args := iprop(
    SmgOwnCallArgs1 env ctx bridge opaqueSpec binds γt args τ₀ h_in ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost (f_itree binds.a_args) binds.Ψ)
  Post γt rv := iprop(
    ∃ res, ∃ retCur : SmgCallBindCursor T GF Eff pc, ∃ wirePreds : DagWirePreds T GF Eff pc ctx,
      binds.Ψ res ∗
      NaPool γt (↑unsyncN) ∗
      SmgOwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt res rv)
/-- Post-`B3a` Item 6/8 polymorphic `LFnSpec GF` matching `OwnStateSpecs.aeneasPolyFnSpec`. -/
noncomputable def smgB3aPolyFnSpec
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (τ₀ : SymTy) (h_in : info.sig.inputs = [τ₀])
    (f_poly : PolyFnITreeModel Eff krate fd adtMap aliasFuel)
    (binds : SmgCallBinds T GF Eff pc hvalid.ctx info)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc := SmgOpaqueBorrowAdtSpec.empty) : LFnSpec GF :=
  smgB3aSigFnSpec hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost info τ₀ h_in
    (fun a_args =>
      cast (sm_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
        (f_poly hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
          (cast (sm_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args)))
    binds opaqueSpec
/-- Post-`B3a` Item 6/8 `ExternFunCharon`-shaped contract with 5-arg guarded `hResolved`
    (`SmgExternFunSpec`, 2-line drop-in to `OwnStateSpecs.ExternFunCharon` at `B3a`). -/
structure SmgExternFunSpec (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc) : Type 2 where
  funId     : MiniRust.LLBC.FunDeclId
  fd        : MiniRust.LLBC.Reg.FunDecl
  hfind     : krate.funDecls[funId]? = some (some fd)
  adtMap    : AdtCarrierMap := fun _ _ _ => none
  aliasFuel : Nat := 64
  l1Env     : CrateL1Env Eff krate fd adtMap aliasFuel := {}
  info      : InferredSigSlots
  hinf      : inferSigSlots? krate aliasFuel fd = some info
  τ₀        : SymTy
  h_in      : info.sig.inputs = [τ₀]
  fModel    : PolyFnITreeModel Eff krate fd adtMap aliasFuel
  hSound    :
    sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function)
        (binds : SmgCallBinds T GF Eff pc hvalid.ctx info),
        ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
          pc.env.prog.functions.get fnName = some mfn⌝ -∗
        lfn_wp pc TermPost mfn
          (smgB3aPolyFnSpec MSpecs TermPost hvalid info hinf τ₀ h_in fModel binds hadt opaqueSpec)
/-- Concrete `ValidHiInst` resolution bundle for `SpinMutexGuard<'a, T>` operations (`[P1-1]`
    per-instantiation `Val` + arbitrary `Inv : H_T.HiTy → IProp GF`, projection-only on `ValidHiInst`). -/
structure SpinMutexGuardConcreteResolved {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (elemTy mtxTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap) : Type 2 where
  Val      : Type
  hcar_el  : hvalid.ctx.carrier elemTy = Val
  H_T      : HiTyRel T GF Eff pc
  hs_T     : HiSend H_T
  H_mtx    : HiTyRel T GF Eff pc
  hres_T   : hvalid.env.resolve? elemTy = some H_T
  hres_mtx : hvalid.env.resolve? mtxTy = some H_mtx
  cfg      : SpinMutexLayoutCfg T pc H_T
  dtBr     : SpinMutexDtPlaceBridge cfg
  gcfg     : SpinMutexGuardLayoutCfg T cfg
  ocfg     : SpinMutexOptionGuardLayoutCfg T cfg gcfg
  hpt_mtx  : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee
  Inv      : H_T.HiTy → IProp GF
  γt_canon : LLBCThreadId
  mtxSem   : SemTyInterp T GF pc
  br       : SpinMutexSemBridge cfg mtxSem
  hH_mtx   : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br
  hHi_T    : H_T.HiTy = Val
  hbr_T    : ∀ (a_l1 : hvalid.ctx.carrier elemTy) (a_hi : H_T.HiTy),
    hvalid.bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1
  hbr_mtx  : SpinMutexBridgeRel hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx hres_mtx
    (by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _) (by rw [hH_mtx]; rfl)
  hfit_dt  : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw
  decodeGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
    ctx2.carrier (.adt guardId rs ts cs trs) → Option (SpinMutexGuardVal Val)
  decodeOptGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
    ctx2.carrier (.adt optGuardId rs ts cs trs) → Option (Option (SpinMutexGuardVal Val))
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem smg_ownCallRetAndBacks_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : SmgCallBinds T GF Eff pc ctx info)
    (retCur : SmgCallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (hno : info.sig.hasNonStaticMutSignature = false)
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue) :
    SmgOwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt
      (cast (by simp [hno]) a_ret) rv =
      iprop(SmgOwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv ∗
        SmgShrReturnWands ctx opaqueSpec binds retCur γt) := by
  unfold SmgOwnCallRetAndBacks; split
  · rename_i ht; rw [hno] at ht; cases ht
  · simp [cast_cast]
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem smg_ownCallRetAndBacks_true {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : SmgCallBinds T GF Eff pc ctx info)
    (retCur : SmgCallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (hmut : info.sig.hasNonStaticMutSignature = true)
    (a_ret : ctx.carrier info.sig.output)
    (bk : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap)
    (rv : MrValue) :
    SmgOwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt
      (cast (by simp [hmut]) (a_ret, bk)) rv =
      iprop(SmgOwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv ∗
        SmgBackTupleSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt bk ∗
        SmgShrReturnWands ctx opaqueSpec binds retCur γt) := by
  unfold SmgOwnCallRetAndBacks; split
  · simp [cast_cast]
  · rename_i hf; rw [hmut] at hf; cases hf
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem smg_backTupleSpec_single {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : SmgCallBinds T GF Eff pc ctx info)
    (retCur : SmgCallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) {ρ : RegionVar} (hdag : info.outlivesDagOrder = [ρ])
    (hni : info.sig.nestedInnerRegions.contains ρ = false)
    (backs : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap) :
    SmgBackTupleSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt backs =
      SmgMainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ
        (cast (by
          unfold BackClosureTuple; rw [hdag]
          dsimp only [List.map, rightProdType, BackRegionClosure]
          simp only [hni, Bool.false_eq_true, ↓reduceIte]) backs) := by
  unfold SmgBackTupleSpec
  have h1 : ∀ (regs : List RegionVar) (h : regs = [ρ])
      (b : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap))),
      SmgBackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt regs b =
        SmgMainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ
          (cast (by rw [h]; dsimp only [List.map, rightProdType, BackRegionClosure]; simp only [hni, Bool.false_eq_true, ↓reduceIte]) b) := by
    intro regs h b; subst h; rw [SmgBackTupleSpecAux.eq_def]; dsimp only; simp only [hni, Bool.false_eq_true]; rfl
  exact h1 info.outlivesDagOrder hdag backs
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem smg_shrHiPlace_of_bind {H_T H_mtx : HiTyRel T GF Eff pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (γt : LLBCThreadId) (b : ShrPlaceBind T GF Eff pc) (a_id : SpinMutexId)
    (ha : ∃ hH : b.H_in = H_mtx, cast (by rw [hH_mtx]; rfl) (hH ▸ b.a_hi) = a_id) :
    b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ⊢@{IProp GF}
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt b.q b.place a_id () b.u := by
  obtain ⟨hH, ha_eq⟩ := ha
  rcases b with ⟨_, b_H, b_pl, _, b_q, b_ahi, b_w, b_u⟩
  dsimp only at hH ha_eq ⊢; subst hH
  have hbw : b_w = cast (by rw [hH_mtx]; rfl) () := by subst hH_mtx; cases b_w; rfl
  have hba : b_ahi = cast (by rw [hH_mtx]; rfl) a_id := by
    dsimp only at ha_eq; rw [← ha_eq, cast_cast, cast_eq]
  subst hH_mtx; rw [hbw, hba]; exact .rfl
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem smg_ownOpaqueShrAdtInputs_borrowFree {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : SmgCallBinds T GF Eff pc ctx info)
    (γt : LLBCThreadId) (ρ ρ' : RegionVar) (inner : SymTy)
    (h : info.sig.inputs = [.ref ρ' inner .Shared]) (hnb : inner.hasBorrows = false) :
    smgOwnOpaqueShrAdtInputs ctx opaqueSpec binds γt ρ = iprop(emp) := by
  unfold smgOwnOpaqueShrAdtInputs
  split
  · rename_i heq; rw [h] at heq; cases heq; simp [hnb]
  · rfl
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem smg_popCallValBindsVal_ref_shr_bf {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a : ctx.carrier (.ref ρ inner .Shared)) (cur : SmgCallBindCursor T GF Eff pc)
    (hnb : inner.hasBorrows = false) :
    smgPopCallValBindsVal ctx opaqueSpec γt false (.ref ρ inner .Shared) a cur =
      let (ob, cur₁) := smgPopCallShrBind cur ρ
      (ob.isSome, cur₁) := by
  have hsh : (SymTy.ref ρ inner .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [smgPopCallValBindsVal.eq_def]; dsimp only
  simp only [hsh, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hnb]
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem smg_ownCallValCore_ref_shr_bf {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (ρ : RegionVar) (inner : SymTy) (a : ctx.carrier (.ref ρ inner .Shared))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur : SmgCallBindCursor T GF Eff pc)
    (hnb : inner.hasBorrows = false) :
    smgOwnCallValCore env ctx bridge opaqueSpec γt false (.ref ρ inner .Shared) a mv ty_mr cur =
      let (ob, _) := smgPopCallShrBind cur ρ
      match ob with
      | none => iprop(⌜False⌝)
      | some b =>
        match hres : env.resolve? inner with
        | none => iprop(⌜False⌝)
        | some H_in =>
          iprop(∃ hH : b.H_in = H_in,
            ⌜mv = .Ptr b.place.ptr ∧
              ty_mr = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) ∧
              b.place.aligned = true ∧ b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
              b.innerTy.hasBorrows = false ∧
              bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Shared) a) (hH ▸ b.a_hi)⌝ ∗
            (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗ PlaceInboundsFor b.H_in b.place) := by
  have hsh : (SymTy.ref ρ inner .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [smgOwnCallValCore.eq_def]; dsimp only
  simp only [hsh, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnb]
  cases smgPopCallShrBind cur ρ; rfl
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem smg_ownCallArgs_1_shr_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : SmgCallBinds T GF Eff pc ctx info)
    (γt : LLBCThreadId) (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (ρ : RegionVar) (mtxTy : SymTy) (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Shared])
    (hmtx_nb : mtxTy.hasBorrows = false) (hcar_mtx : ctx.carrier mtxTy = MutexId)
    {H_T H_mtx : HiTyRel T GF Eff pc} (hres_mtx : env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (hpt_mtx : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (hbr_mtx : SpinMutexBridgeRel env ctx bridge mtxTy H_mtx hres_mtx hcar_mtx (by rw [hH_mtx]; rfl)) :
    SmgOwnCallArgs1 env ctx bridge opaqueSpec binds γt args (.ref ρ mtxTy .Shared) hsigIn ⊢@{IProp GF}
      ∃ (b_mtx : ShrPlaceBind T GF Eff pc) (q : Qp) (p_mtx : MrPlace) (a_id : SpinMutexId) (u : LLBCVal),
        ⌜args = [(.Ptr p_mtx.ptr, .Ptr (.Ref .Immutable gcfg.mtxPointee))] ∧
          binds.shrBinds ρ = [b_mtx] ∧ binds.compoundShrBinds ρ = [] ∧
          b_mtx.place = p_mtx ∧ b_mtx.H_in = H_mtx ∧ b_mtx.q = q ∧ b_mtx.u = u ∧
          (∃ hH : b_mtx.H_in = H_mtx, cast (by rw [hH_mtx]; rfl) (hH ▸ b_mtx.a_hi) = a_id) ∧
          a_id.mutexId = cast hcar_mtx (cast (ctx.carrier_ref ρ mtxTy .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args)) ∧
          p_mtx.aligned = true ∧
          SizedPlaceAddrBounds T p_mtx cfg.head.headSizeAndAlign.1 cfg.head.align⌝ ∗
        (b_mtx.loan ↦addr b_mtx.place) ∗
        (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a_id () u ∗
        live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 := by
  unfold SmgOwnCallArgs1; dsimp only
  rw [smg_popCallValBindsVal_ref_shr_bf ctx opaqueSpec γt ρ mtxTy _ binds.toCursor hmtx_nb]
  cases hpop : smgPopCallShrBind binds.toCursor ρ with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      dsimp only; iintro ⟨%mv0, %ty0, %hp, _⟩; exact False.elim (by cases hp.2.1)
    | some b =>
      dsimp only; iintro ⟨%mv0, %ty0, %⟨hargs, _, hrem⟩, Hcore⟩
      subst hargs; irevert Hcore
      rw [smg_ownCallValCore_ref_shr_bf env ctx bridge opaqueSpec γt ρ mtxTy _ mv0 ty0 binds.toCursor hmtx_nb, hpop]
      dsimp only
      split
      · rename_i hn; rw [hres_mtx] at hn; cases hn
      · rename_i H' h'; rw [hres_mtx] at h'; cases h'
        iintro ⟨%hH, %⟨hmv, hty, hal_b, _, _, hrel⟩, #Haddr, Hshr, #Hinb⟩
        subst hmv; subst hty
        have hshr_eq : binds.shrBinds ρ = [b] := by
          unfold smgPopCallShrBind SmgCallBinds.toCursor at hpop; dsimp only at hpop
          cases hlist : binds.shrBinds ρ with
          | nil => rw [hlist] at hpop; cases hpop
          | cons b' tl =>
            rw [hlist] at hpop; dsimp only at hpop; injection hpop with hb' hcur₁
            have := (hrem ρ).2.2.1; rw [← hcur₁] at this
            have htl : tl = [] := by simpa using this
            cases hb'; subst htl; rfl
        have hcomp_eq : binds.compoundShrBinds ρ = [] := by
          unfold smgPopCallShrBind SmgCallBinds.toCursor at hpop; dsimp only at hpop
          cases hlist : binds.shrBinds ρ with
          | nil => rw [hlist] at hpop; cases hpop
          | cons _ _ =>
            rw [hlist] at hpop; dsimp only at hpop; injection hpop with _ hcur₁
            have := (hrem ρ).2.2.2.1; rw [← hcur₁] at this; exact this
        let a_mtx : H_mtx.HiTy := hH ▸ b.a_hi
        let a_id : SpinMutexId := cast (by rw [hH_mtx]; rfl) a_mtx
        have hmid_eq : a_id.mutexId = cast hcar_mtx (cast (ctx.carrier_ref ρ mtxTy .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args)) :=
          (hbr_mtx _ a_mtx).mp hrel
        have hinb_conv : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF}
            ⌜SizedPlaceAddrBounds T b.place cfg.head.headSizeAndAlign.1 cfg.head.align⌝ ∗
            live_place_inbounds T b.place cfg.head.headSizeAndAlign.1 := by
          rw [hH, hH_mtx, placeInboundsFor_spinMutex]
        icases hinb_conv $$ Hinb with ⟨%hb_mtx, #Hinb'⟩
        have hshr_conv := smg_shrHiPlace_of_bind cfg Inv γt_canon mtxSem br hH_mtx γt b a_id ⟨hH, rfl⟩
        iexists b, b.q, b.place, a_id, b.u
        isplitr; · ipureintro; exact ⟨by rw [hpt_mtx], hshr_eq, hcomp_eq, rfl, hH, rfl, rfl, ⟨hH, rfl⟩, hmid_eq, hal_b, hb_mtx⟩
        isplitr; · iexact Haddr
        isplitl [Hshr]; · iapply hshr_conv; iexact Hshr
        · iexact Hinb'
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem smg_shrHiPlace_to_bind {H_T H_mtx : HiTyRel T GF Eff pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (γt : LLBCThreadId) (b : ShrPlaceBind T GF Eff pc) (q : Qp) (p_mtx : MrPlace)
    (a_id : SpinMutexId) (u : LLBCVal)
    (hp : b.place = p_mtx) (hq : b.q = q) (hu : b.u = u)
    (ha : ∃ hH : b.H_in = H_mtx, cast (by rw [hH_mtx]; rfl) (hH ▸ b.a_hi) = a_id) :
    (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a_id () u ⊢@{IProp GF}
      b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
  obtain ⟨hH, ha_eq⟩ := ha
  rcases b with ⟨_, b_H, b_pl, _, b_q, b_ahi, b_w, b_u⟩
  dsimp only at hH hp hq hu ha_eq ⊢
  subst hH hp hq hu
  have hbw : b_w = cast (by rw [hH_mtx]; rfl) () := by subst hH_mtx; cases b_w; rfl
  have hba : b_ahi = cast (by rw [hH_mtx]; rfl) a_id := by
    dsimp only at ha_eq; rw [← ha_eq, cast_cast, cast_eq]
  subst hH_mtx
  rw [hbw, hba]; exact .rfl

end SpinMutexGuardWPHelpers

/-! ## Section 2: Mode-1 (`ρ = .free 0`) `SpinMutex<T>::lock` & `SpinMutex<T>::try_lock` via `OpaqueBorrowAdtSpec` -/

section SpinMutexMode1LockSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem smg_cast_subeff_lock_itree {α β : Type} (h : α = β) (s : SpinMutexE β -< Eff)
    (hT : _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal β) = _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal α))
    (mid : MutexId) :
    cast hT (@spin_mutex_lock_itree Eff β s mid) = @spin_mutex_lock_itree Eff α (sm_cast_subeff h s) mid := by
  subst h; rfl
omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem smg_cast_subeff_try_lock_itree {α β : Type} (h : α = β) (s : SpinMutexE β -< Eff)
    (hT : _root_.ITree.ITree (termE ⊕ₑ Eff) (Option (SpinMutexGuardVal β)) =
      _root_.ITree.ITree (termE ⊕ₑ Eff) (Option (SpinMutexGuardVal α)))
    (mid : MutexId) :
    cast hT (@spin_mutex_try_lock_itree Eff β s mid) = @spin_mutex_try_lock_itree Eff α (sm_cast_subeff h s) mid := by
  subst h; rfl
/-- Mode-1 (`ρ ≠ .erased`) lifting of `spinMutexLockWpSpec` into post-`B3a` Item-8 `smgB3aSigFnSpec`
    over `spinMutexOpaqueHooks` (`useLater := true`), moving `b_mtx` into `retCur.shrBinds ρ` so
    `SmgShrReturnWands` at `ρ` is the exact identity wand `[b_mtx] ={⊤}=∗ [b_mtx]`. -/
theorem spinMutexLock_mode1_postB3a_sig_wp {Val : Type} [subVal : SpinMutexE Val -< Eff]
    {krate : Crate} {fd : FunDecl} {guardTrs : List SymTraitRef}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (_ms : ∀ γt, SpinMutexMagicSub GF Eff Val (MSpecs γt))
    (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (ρ : RegionVar) (hne : ρ ≠ .erased)
    (mtxTy elemTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Shared])
    (hsigOut : info.sig.output = .adt guardId [ρ] [elemTy] [] guardTrs)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ])
    (hmtx_nb : mtxTy.hasBorrows = false)
    (hcar_mtx : ctx.carrier mtxTy = MutexId)
    (hcar_gd : ctx.carrier (.adt guardId [ρ] [elemTy] [] guardTrs) = SpinMutexGuardVal Val)
    {H_T H_mtx : HiTyRel T GF Eff pc} (hres_mtx : env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (hpt_mtx : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (hHi_T : H_T.HiTy = Val)
    (hbr_mtx : SpinMutexBridgeRel env ctx bridge mtxTy H_mtx hres_mtx hcar_mtx (by rw [hH_mtx]; rfl))
    (decodeGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx2.carrier (.adt guardId rs ts cs trs) → Option (SpinMutexGuardVal Val))
    (decodeOptGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx2.carrier (.adt optGuardId rs ts cs trs) → Option (Option (SpinMutexGuardVal Val)))
    (hdec_gd : ∀ (a_gd : ctx.carrier (.adt guardId [ρ] [elemTy] [] guardTrs)),
      decodeGuard? ctx [ρ] [elemTy] [] guardTrs a_gd = some (cast hcar_gd a_gd))
    (binds : SmgCallBinds T GF Eff pc ctx info) (func : Function) :
    let opaqueSpec := spinMutexOpaqueHooks cfg gcfg ocfg Inv γt_canon mtxSem br hHi_T guardId optGuardId decodeGuard? decodeOptGuard? false
    (∀ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (γt_call : LLBCThreadId)
        (Φ : SpinMutexGuardVal H_T.HiTy → IProp GF)
        (_ : p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧
          SizedPlaceAddrBounds T p_mtx cfg.head.headSizeAndAlign.1 cfg.head.align),
      letI : SpinMutexE H_T.HiTy -< Eff := sm_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func
        (spinMutexLockWpSpec cfg gcfg Inv γt_canon mtxSem br (MSpecs γt_call) TermPost Φ q p_mtx a u)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (smgB3aSigFnSpec env ctx bridge MSpecs TermPost info (.ref ρ mtxTy .Shared) hsigIn
          (fun a_args =>
            let mid : MutexId := cast hcar_mtx (cast (ctx.carrier_ref ρ mtxTy .Shared) (cast (by rw [hsigIn]; rfl) a_args))
            cast (by simp only [hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut, hcar_gd])
              (@spin_mutex_lock_itree Eff Val subVal mid))
          binds opaqueSpec) := by
  intro opaqueSpec
  iintro Hcore
  unfold lfn_wp live_fn_wp
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold smgB3aSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (smg_ownCallArgs_1_shr_elim env ctx bridge opaqueSpec binds γt args ρ mtxTy hsigIn
      hmtx_nb hcar_mtx hres_mtx cfg gcfg hpt_mtx Inv γt_canon mtxSem br hH_mtx hbr_mtx) $$ HownArgs with
    ⟨%b_mtx, %q, %p_mtx, %a_id, %u, %⟨hargs_eq, hshr_eq, hcomp_eq, hp_eq, hH_eq, hq_eq, hu_eq, ha_eq, hmid_eq, hal_mtx, hb_mtx⟩, #Haddr_b, Hshr, #Hinb⟩
  subst hargs_eq
  icases (sm_extract_ptr_meta_of_frame_args1_any .Immutable gcfg.mtxPointee
      (by rw [gcfg.hmtx_pt_lay]; rfl) callee_fr func.args arg_ptrs p_mtx hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1) $$ Hargs with
    ⟨%⟨hmeta_m, _⟩, Hargs⟩
  let h_ty_res : SpinMutexGuardVal Val =
      (if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output) := by
    simp only [hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut, hcar_gd]
  let h_cast_hi : _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal Val) =
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal H_T.HiTy) :=
    congrArg (fun X => _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal X)) hHi_T.symm
  let Φ_hi : SpinMutexGuardVal H_T.HiTy → IProp GF := fun g_hi =>
    binds.Ψ (cast h_ty_res ⟨g_hi.mutexId, cast hHi_T g_hi.val⟩)
  letI subHi : SpinMutexE H_T.HiTy -< Eff := sm_cast_subeff hHi_T subVal
  have hwp_cast :
      wpWith (MSpecs γt) ⊤ TermPost
        (cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h_ty_res)
          (@spin_mutex_lock_itree Eff Val subVal (cast hcar_mtx (cast (ctx.carrier_ref ρ mtxTy .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args)))))
        binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost
        (@spin_mutex_lock_itree Eff H_T.HiTy subHi a_id.mutexId) Φ_hi := by
    rw [sm_wpWith_cast_eq (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h_ty_res) h_ty_res, ← hmid_eq]
    rw [← smg_cast_subeff_lock_itree hHi_T subVal h_cast_hi a_id.mutexId]
    have h_sym := (sm_wpWith_cast_eq (MSpecs := MSpecs γt) (M := ⊤) (TermPost := TermPost)
      h_cast_hi (congrArg SpinMutexGuardVal hHi_T.symm) (@spin_mutex_lock_itree Eff Val subVal a_id.mutexId) Φ_hi).symm
    refine Eq.trans ?_ h_sym
    congr 1; funext ⟨m, v⟩; dsimp only [Φ_hi]
    have hg_eq : (⟨m, v⟩ : SpinMutexGuardVal Val) =
        ⟨(cast (congrArg SpinMutexGuardVal hHi_T.symm) ⟨m, v⟩).mutexId,
         cast hHi_T (cast (congrArg SpinMutexGuardVal hHi_T.symm) ⟨m, v⟩).val⟩ := by
      cases hHi_T; rfl
    rw [← hg_eq]
  irevert Hwp; rw [hwp_cast]; iintro Hwp
  iapply Hcore $$ %q %p_mtx %a_id %u %γt %Φ_hi %(⟨hal_mtx, hmeta_m, hb_mtx⟩) %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([(.Ptr p_mtx.ptr, .Ptr (.Ref .Immutable gcfg.mtxPointee))]) %callee_ret_ty
    [] [Hshr Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold spinMutexLockWpSpec spinMutexUnsyncSpec
      isplitl [Hshr Hwp]; { isplitr; { ipureintro; rfl }; isplitl [Hshr]; { iexact Hshr }; isplitr; { iexact Hinb }; iexact Hwp }; iexact Hpool_u
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    irevert Hpost; unfold spinMutexLockWpSpec spinMutexUnsyncSpec
    iintro ⟨⟨%hrv, %x, Hgd, HΦ⟩, Hpu'⟩
    iapply Hcont $$ %rv %cth [] [HΦ Hpu' Hgd Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold smgB3aSigFnSpec
        let h_no : ctx.carrier info.sig.output =
            (if info.sig.hasNonStaticMutSignature then
              ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
            else ctx.carrier info.sig.output) := by simp [hnoMut]
        let a_gd : ctx.carrier (.adt guardId [ρ] [elemTy] [] guardTrs) := cast hcar_gd.symm ⟨a_id.mutexId, cast hHi_T x⟩
        let a_out : ctx.carrier info.sig.output := cast (by rw [hsigOut]) a_gd
        let res_out := cast h_no a_out
        let retCur : SmgCallBindCursor T GF Eff pc := { shrBinds := fun r => if r == ρ then [b_mtx] else [] }
        iexists res_out, retCur, ({} : DagWirePreds T GF Eff pc ctx)
        isplitl [HΦ]; {
          have hfx : cast h_ty_res ⟨a_id.mutexId, cast hHi_T x⟩ = res_out := by
            dsimp only [res_out, a_out, a_gd]; apply eq_of_heq
            exact (cast_heq _ _).trans ((cast_heq h_no _).trans ((cast_heq _ _).trans (cast_heq hcar_gd.symm _))).symm
          irevert HΦ; dsimp only [Φ_hi]; rw [hfx]; iintro HΦ; iexact HΦ
        }
        isplitl [Hpu']; { iexact Hpu' }
        dsimp only [res_out]; rw [smg_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
        isplitl [Hgd]
        · unfold SmgOwnCallRet
          have h_adt_bor : (SymTy.adt guardId [ρ] [elemTy] [] guardTrs).hasBorrows = true := by
            rw [SymTy.hasBorrows.eq_def]; simp
          have hne_er : (ρ != .erased) = true := bne_iff_ne.mpr hne
          have hpop_ret : smgPopCallShrBind retCur ρ = (some b_mtx, ({ shrBinds := fun _ => [] } : SmgCallBindCursor T GF Eff pc)) := by
            unfold smgPopCallShrBind retCur; simp only [beq_self_eq_true, ↓reduceIte]
            congr 2; funext r; split <;> simp_all
          have hpop_val : smgPopCallValBindsVal ctx opaqueSpec γt false info.sig.output a_out retCur =
              (true, ({ shrBinds := fun _ => [] } : SmgCallBindCursor T GF Eff pc)) := by
            have h1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
                smgPopCallValBindsVal ctx opaqueSpec γt false τ₁ v₁ retCur =
                smgPopCallValBindsVal ctx opaqueSpec γt false τ₂ v₂ retCur := by
              intro τ₁ τ₂ h v₁ v₂ he; subst h; cases he; rfl
            rw [h1 _ _ hsigOut a_out a_gd (cast_heq (congrArg ctx.carrier hsigOut.symm) a_gd), smgPopCallValBindsVal]
            simp [h_adt_bor, opaqueSpec, spinMutexOpaqueHooks, hne, hpop_ret]
          have hcore_eq :
              ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
                smgOwnCallValCore env ctx bridge opaqueSpec γt false τ₁ v₁ rv gcfg.guardTy retCur =
                smgOwnCallValCore env ctx bridge opaqueSpec γt false τ₂ v₂ rv gcfg.guardTy retCur := by
            intro τ₁ τ₂ h v₁ v₂ he; subst h; cases he; rfl
          iexists gcfg.guardTy; rw [hpop_val]; isplitr
          · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
          · rw [hcore_eq _ _ hsigOut a_out a_gd (cast_heq (congrArg ctx.carrier hsigOut.symm) a_gd), smgOwnCallValCore]
            simp only [h_adt_bor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, opaqueSpec,
              spinMutexOpaqueHooks, ↓reduceDIte, cast_eq, hdec_gd, smgGuardRelOpt, hne_er, hpop_ret,
              smgOptShrBindMatchesMtx]
            iexists q, p_mtx, a_id, u, x
            isplitr
            · ipureintro; refine ⟨?_, hb_mtx, hrv, trivial⟩; dsimp only [a_gd]; rw [cast_cast, cast_eq]
            · isplitr [Hgd]
              · isplitr
                · ipureintro
                  obtain ⟨hH', ha'⟩ := ha_eq
                  refine ⟨hp_eq, hq_eq, hu_eq, hH_eq.trans hH_mtx, ?_⟩
                  apply eq_of_heq
                  refine (cast_heq _ _).trans ?_
                  rw [← ha']
                  exact ((cast_heq _ _).trans (eqRec_heq hH' b_mtx.a_hi)).symm
                · iexact Haddr_b
              · rw [hrv]; iexact Hgd
        · unfold SmgShrReturnWands; rw [hact]
          iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
          iintro Hpool_s ⟨Hshr_ret, _Hcomp_ret⟩
          have hret_r : retCur.shrBinds ρ = [b_mtx] := by simp [retCur]
          have h_inp := smg_ownOpaqueShrAdtInputs_borrowFree ctx opaqueSpec binds γt ρ ρ mtxTy hsigIn hmtx_nb
          rw [hret_r, hshr_eq, hcomp_eq, h_inp]
          imodintro; isplitl [Hpool_s]; { iexact Hpool_s }
          isplitl [Hshr_ret]; { iexact Hshr_ret }
          isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
          itrivial
      · iexact Hpool'
private noncomputable def spinMutexLockMode1PolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat} {guardTrs : List SymTraitRef}
    (dispatch : SpinMutexEffDispatch Eff) (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (mtxTy elemTy : SymTy) (guardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Shared]) (hsigOut : info.sig.output = .adt guardId [ρ] [elemTy] [] guardTrs)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hgd_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt guardId [ρ] [elemTy] [] guardTrs) adtMap 64 =
        SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tc cv lay d param =>
    match dispatch (evalHiCarrier krate fd tc cv d elemTy adtMap 64) with
    | none => _root_.Aeneas.ITree.ub "unsupported SpinMutex<T> carrier"
    | some ⟨Val, ⟨hEq⟩, subVal⟩ =>
      letI : SpinMutexE Val -< Eff := subVal
      let mid : MutexId := cast (hmtx_car tc cv lay d)
        (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType, sm_evalHiCarrier_ref_adt]) param)
      cast (by
        simp only [ReturnAndBackTuple, hinf, hnoMut, Bool.false_eq_true, ↓reduceIte]
        change _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal Val) = _
        rw [hsigOut, hgd_car, hEq]) (@spin_mutex_lock_itree Eff Val subVal mid)
/-- Mode-1 (`ρ ≠ .erased`) polymorphic lifting of `spinMutexLockWpSpec` via `SpinMutexEffDispatch` (`[P1-1]`). -/
theorem spinMutexLock_mode1_postB3a_poly_wp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {guardTrs : List SymTraitRef}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : SpinMutexEffDispatch Eff) (ρ : RegionVar) (hne : ρ ≠ .erased) (mtxTy elemTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Shared]) (hsigOut : info.sig.output = .adt guardId [ρ] [elemTy] [] guardTrs)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (hmtx_nb : mtxTy.hasBorrows = false) (hadt : hvalid.ctx.adtMap = adtMap)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hgd_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt guardId [ρ] [elemTy] [] guardTrs) adtMap 64 =
        SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64))
    {Val : Type} (subVal : SpinMutexE Val -< Eff) (ms : ∀ γt, SpinMutexMagicSub GF Eff Val (MSpecs γt))
    (hcar_el : hvalid.ctx.carrier elemTy = Val)
    (hdisp : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64) =
      some ⟨Val, ⟨(congrFun (smg_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, subVal⟩)
    {H_T H_mtx : HiTyRel T GF Eff pc} (hres_mtx : hvalid.env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (hpt_mtx : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (hHi_T : H_T.HiTy = Val)
    (hbr_mtx : SpinMutexBridgeRel hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx hres_mtx
      (by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _) (by rw [hH_mtx]; rfl))
    (decodeGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx2.carrier (.adt guardId rs ts cs trs) → Option (SpinMutexGuardVal Val))
    (decodeOptGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx2.carrier (.adt optGuardId rs ts cs trs) → Option (Option (SpinMutexGuardVal Val)))
    (hdec_gd : ∀ (a_gd : hvalid.ctx.carrier (.adt guardId [ρ] [elemTy] [] guardTrs)),
      decodeGuard? hvalid.ctx [ρ] [elemTy] [] guardTrs a_gd =
        some (cast (by unfold PolyTyCtx.carrier; rw [hadt, hgd_car]; exact congrArg SpinMutexGuardVal ((congrFun (smg_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el)) a_gd))
    (binds : SmgCallBinds T GF Eff pc hvalid.ctx info) (func : Function) :
    let opaqueSpec := spinMutexOpaqueHooks cfg gcfg ocfg Inv γt_canon mtxSem br hHi_T guardId optGuardId decodeGuard? decodeOptGuard? false
    (∀ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (γt_call : LLBCThreadId) (Φ : SpinMutexGuardVal H_T.HiTy → IProp GF)
        (_ : p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧
          SizedPlaceAddrBounds T p_mtx cfg.head.headSizeAndAlign.1 cfg.head.align),
      letI : SpinMutexE H_T.HiTy -< Eff := sm_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func (spinMutexLockWpSpec cfg gcfg Inv γt_canon mtxSem br (MSpecs γt_call) TermPost Φ q p_mtx a u)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (smgB3aPolyFnSpec MSpecs TermPost hvalid info hinf (.ref ρ mtxTy .Shared) hsigIn
          (spinMutexLockMode1PolyITreeModel dispatch info hinf ρ mtxTy elemTy guardId hsigIn hsigOut hnoMut hmtx_car hgd_car)
          binds hadt opaqueSpec) := by
  intro opaqueSpec
  letI : SpinMutexE Val -< Eff := subVal
  have hcar_mtx : hvalid.ctx.carrier mtxTy = MutexId := by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _
  have hcar_gd : hvalid.ctx.carrier (.adt guardId [ρ] [elemTy] [] guardTrs) = SpinMutexGuardVal Val := by
    unfold PolyTyCtx.carrier; rw [hadt, hgd_car]; exact congrArg SpinMutexGuardVal ((congrFun (smg_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el)
  have hSig := spinMutexLock_mode1_postB3a_sig_wp hvalid.env hvalid.ctx hvalid.bridge MSpecs ms TermPost
    info ρ hne mtxTy elemTy guardId optGuardId hsigIn hsigOut hnoMut hact hmtx_nb
    hcar_mtx hcar_gd hres_mtx cfg gcfg ocfg hpt_mtx Inv γt_canon mtxSem br hH_mtx hHi_T hbr_mtx
    decodeGuard? decodeOptGuard? hdec_gd binds func
  refine hSig.trans ?_
  have heq :
      smgB3aSigFnSpec hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost info (.ref ρ mtxTy .Shared) hsigIn
        (fun a_args =>
          let mid : MutexId := cast hcar_mtx (cast (hvalid.ctx.carrier_ref ρ mtxTy .Shared) (cast (by rw [hsigIn]; rfl) a_args))
          cast (by simp only [hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut, hcar_gd]) (@spin_mutex_lock_itree Eff Val subVal mid))
        binds opaqueSpec =
      smgB3aPolyFnSpec MSpecs TermPost hvalid info hinf (.ref ρ mtxTy .Shared) hsigIn
        (spinMutexLockMode1PolyITreeModel dispatch info hinf ρ mtxTy elemTy guardId hsigIn hsigOut hnoMut hmtx_car hgd_car)
        binds hadt opaqueSpec := by
    unfold smgB3aPolyFnSpec spinMutexLockMode1PolyITreeModel; congr 1; funext a_args; dsimp only
    rw [hdisp]; dsimp only
    have hmid :
        cast (hmtx_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType, sm_evalHiCarrier_ref_adt])
            (cast (sm_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args)) =
        cast hcar_mtx (cast (hvalid.ctx.carrier_ref ρ mtxTy .Shared) (cast (by rw [hsigIn]; rfl) a_args)) := by
      apply eq_of_heq
      exact ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).trans
        ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).symm
    rw [hmid]; apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
  rw [heq]
/-- Mode-1 (`ρ ≠ .erased`) lifting of `spinMutexTryLockWpSpec` into post-`B3a` Item-8 `smgB3aSigFnSpec`
    over `spinMutexOpaqueHooks` (`useLater := true`): `some g` pops `b_mtx` from `retCur` (`popAdt?`)
    leaving identity `SmgShrReturnWands`; `none` pops nothing (`retCur = {}`) and returns `b_mtx` immediately. -/
theorem spinMutexTryLock_mode1_postB3a_sig_wp {Val : Type} [subVal : SpinMutexE Val -< Eff]
    {krate : Crate} {fd : FunDecl} {guardTrs optTrs : List SymTraitRef}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (_ms : ∀ γt, SpinMutexMagicSub GF Eff Val (MSpecs γt))
    (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (ρ : RegionVar) (hne : ρ ≠ .erased)
    (mtxTy elemTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Shared])
    (hsigOut : info.sig.output = .adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ])
    (hmtx_nb : mtxTy.hasBorrows = false)
    (hcar_mtx : ctx.carrier mtxTy = MutexId)
    (hcar_opt : ctx.carrier (.adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs) = Option (SpinMutexGuardVal Val))
    {H_T H_mtx : HiTyRel T GF Eff pc} (hres_mtx : env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (hpt_mtx : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (hHi_T : H_T.HiTy = Val)
    (hbr_mtx : SpinMutexBridgeRel env ctx bridge mtxTy H_mtx hres_mtx hcar_mtx (by rw [hH_mtx]; rfl))
    (decodeGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx2.carrier (.adt guardId rs ts cs trs) → Option (SpinMutexGuardVal Val))
    (decodeOptGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx2.carrier (.adt optGuardId rs ts cs trs) → Option (Option (SpinMutexGuardVal Val)))
    (hdec_opt : ∀ (a_o : ctx.carrier (.adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs)),
      decodeOptGuard? ctx [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs a_o = some (cast hcar_opt a_o))
    (hne_ids : optGuardId ≠ guardId)
    (binds : SmgCallBinds T GF Eff pc ctx info) (func : Function) :
    let opaqueSpec := spinMutexOpaqueHooks cfg gcfg ocfg Inv γt_canon mtxSem br hHi_T guardId optGuardId decodeGuard? decodeOptGuard? false
    (∀ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (γt_call : LLBCThreadId)
        (Φ : Option (SpinMutexGuardVal H_T.HiTy) → IProp GF)
        (_ : p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧
          SizedPlaceAddrBounds T p_mtx cfg.head.headSizeAndAlign.1 cfg.head.align),
      letI : SpinMutexE H_T.HiTy -< Eff := sm_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func
        (spinMutexTryLockWpSpec cfg gcfg ocfg Inv γt_canon mtxSem br (MSpecs γt_call) TermPost Φ q p_mtx a u)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (smgB3aSigFnSpec env ctx bridge MSpecs TermPost info (.ref ρ mtxTy .Shared) hsigIn
          (fun a_args =>
            let mid : MutexId := cast hcar_mtx (cast (ctx.carrier_ref ρ mtxTy .Shared) (cast (by rw [hsigIn]; rfl) a_args))
            cast (by simp only [hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut, hcar_opt])
              (@spin_mutex_try_lock_itree Eff Val subVal mid))
          binds opaqueSpec) := by
  intro opaqueSpec
  iintro Hcore
  unfold lfn_wp live_fn_wp
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold smgB3aSigFnSpec at Hpre; icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (smg_ownCallArgs_1_shr_elim env ctx bridge opaqueSpec binds γt args ρ mtxTy hsigIn
      hmtx_nb hcar_mtx hres_mtx cfg gcfg hpt_mtx Inv γt_canon mtxSem br hH_mtx hbr_mtx) $$ HownArgs with
    ⟨%b_mtx, %q, %p_mtx, %a_id, %u, %⟨hargs_eq, hshr_eq, hcomp_eq, hp_eq, hH_eq, hq_eq, hu_eq, ha_eq, hmid_eq, hal_mtx, hb_mtx⟩, #Haddr_b, Hshr, #Hinb⟩
  subst hargs_eq
  icases (sm_extract_ptr_meta_of_frame_args1_any .Immutable gcfg.mtxPointee
      (by rw [gcfg.hmtx_pt_lay]; rfl) callee_fr func.args arg_ptrs p_mtx hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1) $$ Hargs with
    ⟨%⟨hmeta_m, _⟩, Hargs⟩
  let optSymTy := SymTy.adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs
  let h_ty_res : Option (SpinMutexGuardVal Val) = (if info.sig.hasNonStaticMutSignature then
      ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) := by
    simp only [hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut, hcar_opt]
  let h_cast_hi : _root_.ITree.ITree (termE ⊕ₑ Eff) (Option (SpinMutexGuardVal Val)) = _root_.ITree.ITree (termE ⊕ₑ Eff) (Option (SpinMutexGuardVal H_T.HiTy)) :=
    congrArg (fun X => _root_.ITree.ITree (termE ⊕ₑ Eff) (Option (SpinMutexGuardVal X))) hHi_T.symm
  let Φ_hi : Option (SpinMutexGuardVal H_T.HiTy) → IProp GF := fun og_hi =>
    binds.Ψ (cast h_ty_res (og_hi.map fun g => ⟨g.mutexId, cast hHi_T g.val⟩))
  letI subHi : SpinMutexE H_T.HiTy -< Eff := sm_cast_subeff hHi_T subVal
  have hwp_cast : wpWith (MSpecs γt) ⊤ TermPost (cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h_ty_res)
      (@spin_mutex_try_lock_itree Eff Val subVal (cast hcar_mtx (cast (ctx.carrier_ref ρ mtxTy .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args))))) binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost (@spin_mutex_try_lock_itree Eff H_T.HiTy subHi a_id.mutexId) Φ_hi := by
    rw [sm_wpWith_cast_eq (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h_ty_res) h_ty_res, ← hmid_eq]
    rw [← smg_cast_subeff_try_lock_itree hHi_T subVal h_cast_hi a_id.mutexId]
    have h_sym := (sm_wpWith_cast_eq (MSpecs := MSpecs γt) (M := ⊤) (TermPost := TermPost)
      h_cast_hi (congrArg (fun X => Option (SpinMutexGuardVal X)) hHi_T.symm) (@spin_mutex_try_lock_itree Eff Val subVal a_id.mutexId) Φ_hi).symm
    refine Eq.trans ?_ h_sym; congr 1; funext og; dsimp only [Φ_hi]
    have hog_eq : og = (cast (congrArg (fun X => Option (SpinMutexGuardVal X)) hHi_T.symm) og).map (fun g => ⟨g.mutexId, cast hHi_T g.val⟩) := by
      cases hHi_T; cases og <;> rfl
    rw [← hog_eq]
  irevert Hwp; rw [hwp_cast]; iintro Hwp
  iapply Hcore $$ %q %p_mtx %a_id %u %γt %Φ_hi %(⟨hal_mtx, hmeta_m, hb_mtx⟩) %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([(.Ptr p_mtx.ptr, .Ptr (.Ref .Immutable gcfg.mtxPointee))]) %callee_ret_ty [] [Hshr Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold spinMutexTryLockWpSpec spinMutexUnsyncSpec
      isplitl [Hshr Hwp]; { isplitr; { ipureintro; rfl }; isplitl [Hshr]; { iexact Hshr }; isplitr; { iexact Hinb }; iexact Hwp }; iexact Hpool_u
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts; irevert Hpost; unfold spinMutexTryLockWpSpec spinMutexUnsyncSpec
    iintro ⟨⟨%acq, %hrv, Hbranch⟩, Hpu'⟩
    have h_opt_bor : (SymTy.adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs).hasBorrows = true := by
      have hg_bor : (SymTy.adt guardId [ρ] [elemTy] [] guardTrs).hasBorrows = true := by
        rw [SymTy.hasBorrows.eq_def]; simp
      rw [SymTy.hasBorrows.eq_def]; simp [hg_bor]
    have h_inp := smg_ownOpaqueShrAdtInputs_borrowFree ctx opaqueSpec binds γt ρ ρ mtxTy hsigIn hmtx_nb
    have hpop_eq_helper : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) rc (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
        smgPopCallValBindsVal ctx opaqueSpec γt false τ₁ v₁ rc =
        smgPopCallValBindsVal ctx opaqueSpec γt false τ₂ v₂ rc := by
      intro τ₁ τ₂ h rc v₁ v₂ he; subst h; cases he; rfl
    have hcore_eq_helper : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) rc (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
        smgOwnCallValCore env ctx bridge opaqueSpec γt false τ₁ v₁ rv ocfg.optTy rc =
        smgOwnCallValCore env ctx bridge opaqueSpec γt false τ₂ v₂ rv ocfg.optTy rc := by
      intro τ₁ τ₂ h rc v₁ v₂ he; subst h; cases he; rfl
    cases acq
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrv; irevert Hbranch; simp only [Bool.false_eq_true, ↓reduceIte]; iintro ⟨Hshr_out, HΦ⟩
      iapply Hcont $$ %rv %cth [] [HΦ Hpu' Hshr_out Hpool'] Hpts; { ipureintro; exact hjmp }; isplitr [Hpool']
      · iunfold smgB3aSigFnSpec
        let h_no : ctx.carrier info.sig.output = (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) := by simp [hnoMut]
        let a_opt : ctx.carrier optSymTy := cast hcar_opt.symm none
        let a_out : ctx.carrier info.sig.output := cast (by rw [hsigOut]) a_opt
        let res_out := cast h_no a_out
        iexists res_out, ({} : SmgCallBindCursor T GF Eff pc), ({} : DagWirePreds T GF Eff pc ctx)
        isplitl [HΦ]; {
          have hfx : cast h_ty_res (Option.map (fun g : SpinMutexGuardVal H_T.HiTy => (⟨g.mutexId, cast hHi_T g.val⟩ : SpinMutexGuardVal Val)) none) = res_out := by
            dsimp only [res_out, a_out, a_opt, Option.map]; apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq h_no _).trans ((cast_heq _ _).trans (cast_heq hcar_opt.symm _))).symm
          irevert HΦ; dsimp only [Φ_hi]; rw [hfx]; iintro HΦ; iexact HΦ }
        isplitl [Hpu']; { iexact Hpu' }; dsimp only [res_out]; rw [smg_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
        isplitl []
        · unfold SmgOwnCallRet
          have h_none : decodeOptGuard? ctx [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs a_opt = some none := by
            rw [hdec_opt]; dsimp only [a_opt]; rw [cast_cast, cast_eq]
          have hpop_val : smgPopCallValBindsVal ctx opaqueSpec γt false info.sig.output a_out ({} : SmgCallBindCursor T GF Eff pc) =
              (true, ({} : SmgCallBindCursor T GF Eff pc)) := by
            rw [hpop_eq_helper _ _ hsigOut _ a_out a_opt (cast_heq (congrArg ctx.carrier hsigOut.symm) a_opt), smgPopCallValBindsVal]
            simp only [h_opt_bor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, opaqueSpec, spinMutexOpaqueHooks,
              hne_ids, ↓reduceDIte, cast_eq, h_none]
          iexists ocfg.optTy; rw [hpop_val]; isplitr
          · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
          · rw [hcore_eq_helper _ _ hsigOut _ a_out a_opt (cast_heq (congrArg ctx.carrier hsigOut.symm) a_opt), smgOwnCallValCore]
            simp only [h_opt_bor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, opaqueSpec, spinMutexOpaqueHooks,
              hne_ids, ↓reduceDIte, cast_eq, h_none]
            ipureintro; exact ⟨hrv, trivial⟩
        · unfold SmgShrReturnWands; rw [hact]
          iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
          iintro Hpool_s _; rw [hshr_eq, hcomp_eq, h_inp]
          ihave Hshr_b := (smg_shrHiPlace_to_bind cfg Inv γt_canon mtxSem br hH_mtx γt b_mtx q p_mtx a_id u hp_eq hq_eq hu_eq ha_eq) $$ Hshr_out
          imodintro; isplitl [Hpool_s]; { iexact Hpool_s }
          isplitl [Hshr_b]; { iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; isplitr; { iexact Haddr_b }; iexact Hshr_b }
          isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
          itrivial
      · iexact Hpool'
    · simp only [↓reduceIte] at hrv; irevert Hbranch; simp only [↓reduceIte]; iintro ⟨%x, Hgd, HΦ⟩
      iapply Hcont $$ %rv %cth [] [HΦ Hpu' Hgd Hpool'] Hpts; { ipureintro; exact hjmp }; isplitr [Hpool']
      · iunfold smgB3aSigFnSpec
        let h_no : ctx.carrier info.sig.output = (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) := by simp [hnoMut]
        let a_opt : ctx.carrier optSymTy := cast hcar_opt.symm (some ⟨a_id.mutexId, cast hHi_T x⟩)
        let a_out : ctx.carrier info.sig.output := cast (by rw [hsigOut]) a_opt
        let res_out := cast h_no a_out
        let retCur : SmgCallBindCursor T GF Eff pc := { shrBinds := fun r => if r == ρ then [b_mtx] else [] }
        iexists res_out, retCur, ({} : DagWirePreds T GF Eff pc ctx)
        isplitl [HΦ]; {
          have hfx : cast h_ty_res (Option.map (fun g : SpinMutexGuardVal H_T.HiTy => (⟨g.mutexId, cast hHi_T g.val⟩ : SpinMutexGuardVal Val)) (some ⟨a_id.mutexId, x⟩)) = res_out := by
            dsimp only [res_out, a_out, a_opt, Option.map]; apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq h_no _).trans ((cast_heq _ _).trans (cast_heq hcar_opt.symm _))).symm
          irevert HΦ; dsimp only [Φ_hi]; rw [hfx]; iintro HΦ; iexact HΦ }
        isplitl [Hpu']; { iexact Hpu' }; dsimp only [res_out]; rw [smg_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
        isplitl [Hgd]
        · unfold SmgOwnCallRet
          have h_some : decodeOptGuard? ctx [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs a_opt = some (some ⟨a_id.mutexId, cast hHi_T x⟩) := by
            rw [hdec_opt]; dsimp only [a_opt]; rw [cast_cast, cast_eq]
          have hpop_ret : smgPopCallShrBind retCur ρ = (some b_mtx, ({ shrBinds := fun _ => [] } : SmgCallBindCursor T GF Eff pc)) := by
            unfold smgPopCallShrBind retCur; simp only [beq_self_eq_true, ↓reduceIte]
            congr 2; funext r; split <;> simp_all
          have hpop_val : smgPopCallValBindsVal ctx opaqueSpec γt false info.sig.output a_out retCur =
              (true, ({ shrBinds := fun _ => [] } : SmgCallBindCursor T GF Eff pc)) := by
            rw [hpop_eq_helper _ _ hsigOut _ a_out a_opt (cast_heq (congrArg ctx.carrier hsigOut.symm) a_opt), smgPopCallValBindsVal]
            simp [h_opt_bor, opaqueSpec, spinMutexOpaqueHooks, hne_ids, h_some, hne, hpop_ret]
          iexists ocfg.optTy; rw [hpop_val]; isplitr
          · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
          · rw [hcore_eq_helper _ _ hsigOut _ a_out a_opt (cast_heq (congrArg ctx.carrier hsigOut.symm) a_opt), smgOwnCallValCore]
            have hne_er : (ρ != .erased) = true := bne_iff_ne.mpr hne
            simp only [h_opt_bor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, opaqueSpec, spinMutexOpaqueHooks,
              hne_ids, ↓reduceDIte, cast_eq, h_some, smgGuardRelOpt, beq_self_eq_true, hne_er, Bool.true_and,
              hpop_ret, smgOptShrBindMatchesMtx]
            iexists q, p_mtx, a_id, u, x
            isplitr; · { ipureintro; exact ⟨rfl, hb_mtx, hrv, trivial⟩ }
            isplitr [Hgd]
            · isplitr
              · ipureintro
                obtain ⟨hH', ha'⟩ := ha_eq
                refine ⟨hp_eq, hq_eq, hu_eq, hH_eq.trans hH_mtx, ?_⟩
                apply eq_of_heq
                refine (cast_heq _ _).trans ?_
                rw [← ha']
                exact ((cast_heq _ _).trans (eqRec_heq hH' b_mtx.a_hi)).symm
              · iexact Haddr_b
            · iexact Hgd
        · unfold SmgShrReturnWands; rw [hact]
          iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
          iintro Hpool_s ⟨Hshr_ret, _⟩
          have hret_r : retCur.shrBinds ρ = [b_mtx] := by simp [retCur]
          rw [hret_r, hshr_eq, hcomp_eq, h_inp]
          imodintro; isplitl [Hpool_s]; { iexact Hpool_s }
          isplitl [Hshr_ret]; { iexact Hshr_ret }
          isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
          itrivial
      · iexact Hpool'
private noncomputable def spinMutexTryLockMode1PolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat} {guardTrs optTrs : List SymTraitRef}
    (dispatch : SpinMutexEffDispatch Eff) (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (mtxTy elemTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Shared])
    (hsigOut : info.sig.output = .adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hopt_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs) adtMap 64 =
        Option (SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64))) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tc cv lay d param =>
    match dispatch (evalHiCarrier krate fd tc cv d elemTy adtMap 64) with
    | none => _root_.Aeneas.ITree.ub "unsupported SpinMutex<T> carrier"
    | some ⟨Val, ⟨hEq⟩, subVal⟩ =>
      letI : SpinMutexE Val -< Eff := subVal
      let mid : MutexId := cast (hmtx_car tc cv lay d)
        (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType, sm_evalHiCarrier_ref_adt]) param)
      cast (by
        simp only [ReturnAndBackTuple, hinf, hnoMut, Bool.false_eq_true, ↓reduceIte]
        change _root_.ITree.ITree (termE ⊕ₑ Eff) (Option (SpinMutexGuardVal Val)) = _
        rw [hsigOut, hopt_car, hEq]) (@spin_mutex_try_lock_itree Eff Val subVal mid)
/-- Mode-1 (`ρ ≠ .erased`) polymorphic lifting of `spinMutexTryLockWpSpec` via `SpinMutexEffDispatch` (`[P1-1]`). -/
theorem spinMutexTryLock_mode1_postB3a_poly_wp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {guardTrs optTrs : List SymTraitRef}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : SpinMutexEffDispatch Eff) (ρ : RegionVar) (hne : ρ ≠ .erased) (mtxTy elemTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Shared])
    (hsigOut : info.sig.output = .adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (hmtx_nb : mtxTy.hasBorrows = false) (hadt : hvalid.ctx.adtMap = adtMap)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hopt_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs) adtMap 64 =
        Option (SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64)))
    {Val : Type} (subVal : SpinMutexE Val -< Eff) (ms : ∀ γt, SpinMutexMagicSub GF Eff Val (MSpecs γt))
    (hcar_el : hvalid.ctx.carrier elemTy = Val)
    (hdisp : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64) =
      some ⟨Val, ⟨(congrFun (smg_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, subVal⟩)
    {H_T H_mtx : HiTyRel T GF Eff pc} (hres_mtx : hvalid.env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (hpt_mtx : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (hHi_T : H_T.HiTy = Val)
    (hbr_mtx : SpinMutexBridgeRel hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx hres_mtx
      (by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _) (by rw [hH_mtx]; rfl))
    (decodeGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx2.carrier (.adt guardId rs ts cs trs) → Option (SpinMutexGuardVal Val))
    (decodeOptGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx2.carrier (.adt optGuardId rs ts cs trs) → Option (Option (SpinMutexGuardVal Val)))
    (hdec_opt : ∀ (a_o : hvalid.ctx.carrier (.adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs)),
      decodeOptGuard? hvalid.ctx [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs a_o =
        some (cast (by unfold PolyTyCtx.carrier; rw [hadt, hopt_car]; exact congrArg (fun X => Option (SpinMutexGuardVal X)) ((congrFun (smg_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el)) a_o))
    (hne_ids : optGuardId ≠ guardId) (binds : SmgCallBinds T GF Eff pc hvalid.ctx info) (func : Function) :
    let opaqueSpec := spinMutexOpaqueHooks cfg gcfg ocfg Inv γt_canon mtxSem br hHi_T guardId optGuardId decodeGuard? decodeOptGuard? false
    (∀ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (γt_call : LLBCThreadId)
        (Φ : Option (SpinMutexGuardVal H_T.HiTy) → IProp GF)
        (_ : p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧
          SizedPlaceAddrBounds T p_mtx cfg.head.headSizeAndAlign.1 cfg.head.align),
      letI : SpinMutexE H_T.HiTy -< Eff := sm_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func (spinMutexTryLockWpSpec cfg gcfg ocfg Inv γt_canon mtxSem br (MSpecs γt_call) TermPost Φ q p_mtx a u)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (smgB3aPolyFnSpec MSpecs TermPost hvalid info hinf (.ref ρ mtxTy .Shared) hsigIn
          (spinMutexTryLockMode1PolyITreeModel dispatch info hinf ρ mtxTy elemTy guardId optGuardId hsigIn hsigOut hnoMut hmtx_car hopt_car)
          binds hadt opaqueSpec) := by
  intro opaqueSpec
  letI : SpinMutexE Val -< Eff := subVal
  have hcar_mtx : hvalid.ctx.carrier mtxTy = MutexId := by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _
  have hcar_opt : hvalid.ctx.carrier (.adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs) = Option (SpinMutexGuardVal Val) := by
    unfold PolyTyCtx.carrier; rw [hadt, hopt_car]; exact congrArg (fun X => Option (SpinMutexGuardVal X)) ((congrFun (smg_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el)
  have hSig := spinMutexTryLock_mode1_postB3a_sig_wp hvalid.env hvalid.ctx hvalid.bridge MSpecs ms TermPost
    info ρ hne mtxTy elemTy guardId optGuardId hsigIn hsigOut hnoMut hact hmtx_nb
    hcar_mtx hcar_opt hres_mtx cfg gcfg ocfg hpt_mtx Inv γt_canon mtxSem br hH_mtx hHi_T hbr_mtx
    decodeGuard? decodeOptGuard? hdec_opt hne_ids binds func
  refine hSig.trans ?_
  have heq :
      smgB3aSigFnSpec hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost info (.ref ρ mtxTy .Shared) hsigIn
        (fun a_args =>
          let mid : MutexId := cast hcar_mtx (cast (hvalid.ctx.carrier_ref ρ mtxTy .Shared) (cast (by rw [hsigIn]; rfl) a_args))
          cast (by simp only [hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut, hcar_opt]) (@spin_mutex_try_lock_itree Eff Val subVal mid))
        binds opaqueSpec =
      smgB3aPolyFnSpec MSpecs TermPost hvalid info hinf (.ref ρ mtxTy .Shared) hsigIn
        (spinMutexTryLockMode1PolyITreeModel dispatch info hinf ρ mtxTy elemTy guardId optGuardId hsigIn hsigOut hnoMut hmtx_car hopt_car)
        binds hadt opaqueSpec := by
    unfold smgB3aPolyFnSpec spinMutexTryLockMode1PolyITreeModel; congr 1; funext a_args; dsimp only
    rw [hdisp]; dsimp only
    have hmid :
        cast (hmtx_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType, sm_evalHiCarrier_ref_adt])
            (cast (sm_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args)) =
        cast hcar_mtx (cast (hvalid.ctx.carrier_ref ρ mtxTy .Shared) (cast (by rw [hsigIn]; rfl) a_args)) := by
      apply eq_of_heq
      exact ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).trans
        ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).symm
    rw [hmid]; apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
  rw [heq]
/-- Package Mode-1 `SpinMutex<T>::lock(&'0 self) -> SpinMutexGuard<'0, T>` via `SpinMutexEffDispatch` (`[P1-1]`)
    with 5-arg guarded `hResolved` and arbitrary `Inv`. -/
noncomputable def mkSpinMutexLockMode1PostB3aExternSpec
    {guardTrs : List SymTraitRef}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : SpinMutexEffDispatch Eff) (ρ : RegionVar) (hne : ρ ≠ .erased) (elemTy mtxTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Shared]) (hsigOut : info.sig.output = .adt guardId [ρ] [elemTy] [] guardTrs)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (hmtx_nb : mtxTy.hasBorrows = false)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hgd_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt guardId [ρ] [elemTy] [] guardTrs) adtMap 64 =
        SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64))
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    (hCore : sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function) (rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt)
        (subVal : SpinMutexE rw.Val -< Eff),
        ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
          pc.env.prog.functions.get fnName = some mfn ∧
          hvalid.env.resolve? elemTy = some rw.H_T ∧
          hvalid.env.resolve? mtxTy = some rw.H_mtx⌝ -∗
        ∀ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (γt_call : LLBCThreadId) (Φ : SpinMutexGuardVal rw.H_T.HiTy → IProp GF)
          (_ : p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧
            SizedPlaceAddrBounds T p_mtx rw.cfg.head.headSizeAndAlign.1 rw.cfg.head.align),
          letI : SpinMutexE rw.H_T.HiTy -< Eff := sm_cast_subeff rw.hHi_T subVal
          lfn_wp pc TermPost mfn (spinMutexLockWpSpec rw.cfg rw.gcfg rw.Inv rw.γt_canon rw.mtxSem rw.br (MSpecs γt_call) TermPost Φ q p_mtx a u))
    (hResolved : ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
      tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some mfn →
      Σ' (rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt)
          (subVal : SpinMutexE rw.Val -< Eff) (_ms : ∀ γt, SpinMutexMagicSub GF Eff rw.Val (MSpecs γt)),
        dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64) =
          some ⟨rw.Val, ⟨(congrFun (smg_carrier_adtMap_eq hvalid hadt) elemTy).trans rw.hcar_el⟩, subVal⟩ ∧
        opaqueSpec = spinMutexOpaqueHooks rw.cfg rw.gcfg rw.ocfg rw.Inv rw.γt_canon rw.mtxSem rw.br rw.hHi_T guardId optGuardId rw.decodeGuard? rw.decodeOptGuard? false ∧
        ∀ (a_gd : hvalid.ctx.carrier (.adt guardId [ρ] [elemTy] [] guardTrs)),
          rw.decodeGuard? hvalid.ctx [ρ] [elemTy] [] guardTrs a_gd =
            some (cast (by unfold PolyTyCtx.carrier; rw [hadt, hgd_car]; exact congrArg SpinMutexGuardVal ((congrFun (smg_carrier_adtMap_eq hvalid hadt) elemTy).trans rw.hcar_el)) a_gd)) :
    SmgExternFunSpec T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv opaqueSpec where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel; l1Env := l1Env
  info := info; hinf := hinf; τ₀ := .ref ρ mtxTy .Shared; h_in := hsigIn
  fModel := spinMutexLockMode1PolyITreeModel dispatch info hinf ρ mtxTy elemTy guardId hsigIn hsigOut hnoMut hmtx_car hgd_car
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨rw, subVal, ms, hdisp, hop, hdec_gd⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    rw [hop]
    iapply (spinMutexLock_mode1_postB3a_poly_wp MSpecs TermPost hvalid info hinf dispatch ρ hne mtxTy elemTy guardId optGuardId
      hsigIn hsigOut hnoMut hact hmtx_nb hadt hmtx_car hgd_car subVal ms rw.hcar_el hdisp rw.hres_mtx rw.cfg rw.gcfg rw.ocfg rw.hpt_mtx
      rw.Inv rw.γt_canon rw.mtxSem rw.br rw.hH_mtx rw.hHi_T rw.hbr_mtx rw.decodeGuard? rw.decodeOptGuard? hdec_gd binds mfn)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw %subVal []
    · isplitr; · { iexact Hsglob }; iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn, rw.hres_T, rw.hres_mtx⟩
/-- Package Mode-1 `SpinMutex<T>::try_lock(&'0 self) -> Option<SpinMutexGuard<'0, T>>` via
    `SpinMutexEffDispatch` (`[P1-1]`) with 5-arg guarded `hResolved` and arbitrary `Inv`. -/
noncomputable def mkSpinMutexTryLockMode1PostB3aExternSpec
    {guardTrs optTrs : List SymTraitRef}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : SpinMutexEffDispatch Eff) (ρ : RegionVar) (hne : ρ ≠ .erased) (elemTy mtxTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hne_ids : optGuardId ≠ guardId)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Shared])
    (hsigOut : info.sig.output = .adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (hmtx_nb : mtxTy.hasBorrows = false)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hopt_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs) adtMap 64 =
        Option (SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64)))
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    (hCore : sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function) (rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt)
        (subVal : SpinMutexE rw.Val -< Eff),
        ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
          pc.env.prog.functions.get fnName = some mfn ∧
          hvalid.env.resolve? elemTy = some rw.H_T ∧
          hvalid.env.resolve? mtxTy = some rw.H_mtx⌝ -∗
        ∀ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (γt_call : LLBCThreadId) (Φ : Option (SpinMutexGuardVal rw.H_T.HiTy) → IProp GF)
          (_ : p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧
            SizedPlaceAddrBounds T p_mtx rw.cfg.head.headSizeAndAlign.1 rw.cfg.head.align),
          letI : SpinMutexE rw.H_T.HiTy -< Eff := sm_cast_subeff rw.hHi_T subVal
          lfn_wp pc TermPost mfn (spinMutexTryLockWpSpec rw.cfg rw.gcfg rw.ocfg rw.Inv rw.γt_canon rw.mtxSem rw.br (MSpecs γt_call) TermPost Φ q p_mtx a u))
    (hResolved : ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
      tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some mfn →
      Σ' (rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt)
          (subVal : SpinMutexE rw.Val -< Eff) (_ms : ∀ γt, SpinMutexMagicSub GF Eff rw.Val (MSpecs γt)),
        dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64) =
          some ⟨rw.Val, ⟨(congrFun (smg_carrier_adtMap_eq hvalid hadt) elemTy).trans rw.hcar_el⟩, subVal⟩ ∧
        opaqueSpec = spinMutexOpaqueHooks rw.cfg rw.gcfg rw.ocfg rw.Inv rw.γt_canon rw.mtxSem rw.br rw.hHi_T guardId optGuardId rw.decodeGuard? rw.decodeOptGuard? false ∧
        ∀ (a_o : hvalid.ctx.carrier (.adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs)),
          rw.decodeOptGuard? hvalid.ctx [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs a_o =
            some (cast (by unfold PolyTyCtx.carrier; rw [hadt, hopt_car]; exact congrArg (fun X => Option (SpinMutexGuardVal X)) ((congrFun (smg_carrier_adtMap_eq hvalid hadt) elemTy).trans rw.hcar_el)) a_o)) :
    SmgExternFunSpec T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv opaqueSpec where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel; l1Env := l1Env
  info := info; hinf := hinf; τ₀ := .ref ρ mtxTy .Shared; h_in := hsigIn
  fModel := spinMutexTryLockMode1PolyITreeModel dispatch info hinf ρ mtxTy elemTy guardId optGuardId hsigIn hsigOut hnoMut hmtx_car hopt_car
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨rw, subVal, ms, hdisp, hop, hdec_opt⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    rw [hop]
    iapply (spinMutexTryLock_mode1_postB3a_poly_wp MSpecs TermPost hvalid info hinf dispatch ρ hne mtxTy elemTy guardId optGuardId
      hsigIn hsigOut hnoMut hact hmtx_nb hadt hmtx_car hopt_car subVal ms rw.hcar_el hdisp rw.hres_mtx rw.cfg rw.gcfg rw.ocfg rw.hpt_mtx
      rw.Inv rw.γt_canon rw.mtxSem rw.br rw.hH_mtx rw.hHi_T rw.hbr_mtx rw.decodeGuard? rw.decodeOptGuard? hdec_opt hne_ids binds mfn)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw %subVal []
    · isplitr; · { iexact Hsglob }; iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn, rw.hres_T, rw.hres_mtx⟩

end SpinMutexMode1LockSection

/-! ## Section 3: `<SpinMutexGuard<'a, T> as Deref>::deref(&'0 self) -> &'0 T` -/

section SpinMutexGuardDerefSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem smg_ownOpaqueShrAdtInputs_shr_adt_ne {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : SmgCallBinds T GF Eff pc ctx info)
    (γt : LLBCThreadId) (ρ ρ' : RegionVar) (inner : SymTy)
    (h : info.sig.inputs = [.ref ρ' inner .Shared]) (hne : ρ' ≠ ρ) :
    smgOwnOpaqueShrAdtInputs ctx opaqueSpec binds γt ρ = iprop(emp) := by
  unfold smgOwnOpaqueShrAdtInputs; split
  · rename_i heq; rw [h] at heq; cases heq; have hbf : (ρ' == ρ) = false := beq_false_of_ne hne; simp [hbf]
  · rfl
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem smg_ownOpaqueShrAdtInputs_shr_adt_eq {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : SmgCallBinds T GF Eff pc ctx info)
    (γt : LLBCThreadId) (ρ : RegionVar) (hne : ρ ≠ .erased)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (h : info.sig.inputs = [.ref ρ (.adt id rs ts cs trs) .Shared])
    (hbor : (SymTy.adt id rs ts cs trs).hasBorrows = true)
    (b : MrPlace × LLBC.Loan × Qp × MrValue × _root_.MiniRust.Ty × SymTy) (cur₁ : SmgCallBindCursor T GF Eff pc)
    (hpop : smgPopCallCompoundShrBind binds.toCursor ρ = (some b, cur₁)) :
    smgOwnOpaqueShrAdtInputs ctx opaqueSpec binds γt ρ =
      match opaqueSpec.ownShrAdt? ctx γt ρ id rs ts cs trs
          (cast (ctx.carrier_ref ρ (.adt id rs ts cs trs) .Shared) (cast (by rw [h]; rfl) binds.a_args)) b cur₁ with
      | some (P_op, _) => P_op
      | none => iprop(⌜False⌝) := by
  unfold smgOwnOpaqueShrAdtInputs; split
  · rename_i heq; rw [h] at heq; cases heq
    have hne_er : (ρ != .erased) = true := bne_iff_ne.mpr hne
    simp only [hbor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hne_er, Bool.and_self]
    rw [hpop]; rfl
  · rename_i hno; exact False.elim (hno ρ (.adt id rs ts cs trs) h)
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem smg_popCallValBindsVal_ref_shr_adt {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (hne : ρ ≠ .erased)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (a : ctx.carrier (.ref ρ (.adt id rs ts cs trs) .Shared)) (cur : SmgCallBindCursor T GF Eff pc)
    (hbor : (SymTy.adt id rs ts cs trs).hasBorrows = true) :
    smgPopCallValBindsVal ctx opaqueSpec γt false (.ref ρ (.adt id rs ts cs trs) .Shared) a cur =
      let (ob, cur₁) := smgPopCallCompoundShrBind cur ρ
      match ob with
      | none => (false, cur₁)
      | some b =>
        match opaqueSpec.ownShrAdt? ctx γt ρ id rs ts cs trs (cast (ctx.carrier_ref ρ _ .Shared) a) b cur₁ with
        | some (_, cur₂) => (true, cur₂)
        | none => (false, cur₁) := by
  have hsh : (SymTy.ref ρ (.adt id rs ts cs trs) .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  have hne_er : (ρ != .erased) = true := bne_iff_ne.mpr hne
  rw [smgPopCallValBindsVal.eq_def]; dsimp only
  simp only [hsh, hbor, hne_er, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem smg_ownCallValCore_ref_shr_adt {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (ρ : RegionVar) (hne : ρ ≠ .erased)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (a : ctx.carrier (.ref ρ (.adt id rs ts cs trs) .Shared))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur : SmgCallBindCursor T GF Eff pc)
    (hbor : (SymTy.adt id rs ts cs trs).hasBorrows = true) :
    smgOwnCallValCore env ctx bridge opaqueSpec γt false (.ref ρ (.adt id rs ts cs trs) .Shared) a mv ty_mr cur =
      let (ob, cur₁) := smgPopCallCompoundShrBind cur ρ
      match ob with
      | none => iprop(⌜False⌝)
      | some b =>
        match opaqueSpec.ownShrAdt? ctx γt ρ id rs ts cs trs (cast (ctx.carrier_ref ρ _ .Shared) a) b cur₁ with
        | some (P_op, _) =>
          iprop(∃ pt : PointeeInfo,
            ⌜mv = .Ptr b.1.ptr ∧ ty_mr = .Ptr (.Ref .Immutable pt) ∧
              b.2.2.2.2.1.layout? T = some pt.layout ∧ b.1.aligned = true ∧
              b.2.2.2.2.2.eraseSlotTy = (SymTy.adt id rs ts cs trs).eraseSlotTy ∧
              b.2.2.2.2.2.hasBorrows = true⌝ ∗
            (b.2.1 ↦addr b.1) ∗
            live_place_pts T pc.env b.1 (.own b.2.2.1) b.2.2.2.1 b.2.2.2.2.1 ∗
            live_place_inbounds T b.1 (Target.ptrSize T) ∗ P_op)
        | none => iprop(⌜False⌝) := by
  have hsh : (SymTy.ref ρ (.adt id rs ts cs trs) .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  have hne_er : (ρ != .erased) = true := bne_iff_ne.mpr hne
  rw [smgOwnCallValCore.eq_def]; dsimp only
  simp only [hsh, hbor, hne_er, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
/-- Lift `spinMutexGuardDerefAuthSpec` into post-`B3a` Item-8 `smgB3aSigFnSpec` over `spinMutexOpaqueHooks`,
    returning `H_T.shrHiPlace` and restoring `spinMutexGuardRel` inside `SmgShrReturnWands` (`|={⊤}=>` + `NaPool`). -/
theorem spinMutexGuardDeref_postB3a_sig_wp {Val : Type}
    {krate : Crate} {fd : FunDecl} {guardTrs : List SymTraitRef}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (ρ_g ρ_a : RegionVar) (hne_g : ρ_g ≠ .erased)
    (elemTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs) .Shared])
    (hsigOut : info.sig.output = .ref ρ_g elemTy .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ_g] ∨ (ρ_a ≠ ρ_g ∧ info.sig.activeRegions = [ρ_a, ρ_g]))
    (helem_nb : elemTy.hasBorrows = false)
    (hcar_el : ctx.carrier elemTy = Val)
    (hcar_gd : ctx.carrier (.adt guardId [ρ_a] [elemTy] [] guardTrs) = SpinMutexGuardVal Val)
    {H_T : HiTyRel T GF Eff pc} (hres_T : env.resolve? elemTy = some H_T)
    (cfg : SpinMutexLayoutCfg T pc H_T) (dtBr : SpinMutexDtPlaceBridge cfg)
    (gcfg : SpinMutexGuardLayoutCfg T cfg) (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) (hHi_T : H_T.HiTy = Val)
    (hbr_T : ∀ (a_l1 : ctx.carrier elemTy) (a_hi : H_T.HiTy),
      bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (decodeGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx2.carrier (.adt guardId rs ts cs trs) → Option (SpinMutexGuardVal Val))
    (decodeOptGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx2.carrier (.adt optGuardId rs ts cs trs) → Option (Option (SpinMutexGuardVal Val)))
    (hdec_gd : ∀ (a_gd : ctx.carrier (.adt guardId [ρ_a] [elemTy] [] guardTrs)),
      decodeGuard? ctx [ρ_a] [elemTy] [] guardTrs a_gd = some (cast hcar_gd a_gd))
    (binds : SmgCallBinds T GF Eff pc ctx info) (func : Function) :
    let guardSymTy := SymTy.adt guardId [ρ_a] [elemTy] [] guardTrs
    let opaqueSpec := spinMutexOpaqueHooks cfg gcfg ocfg Inv γt_canon mtxSem br hHi_T guardId optGuardId decodeGuard? decodeOptGuard? false
    (∀ (gdPt : PointeeInfo) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
        (_ : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T) ∧
          p_gd.aligned = true ∧ p_gd.ptr.metadata = none ∧
          p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧
          SizedPlaceAddrBounds T p_mtx cfg.head.headSizeAndAlign.1 cfg.head.align),
      lfn_wp pc TermPost func
        (spinMutexGuardDerefAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (smgB3aSigFnSpec env ctx bridge MSpecs TermPost info (.ref ρ_g guardSymTy .Shared) hsigIn
          (fun a_args =>
            let g : SpinMutexGuardVal Val := cast hcar_gd (cast (ctx.carrier_ref ρ_g guardSymTy .Shared) (cast (by rw [hsigIn]; rfl) a_args))
            cast (by rw [hnoMut, hsigOut]; simp [ctx.carrier_ref, hcar_el]) (@spin_mutex_guard_deref_itree Eff Val g))
          binds opaqueSpec) := by
  intro guardSymTy opaqueSpec
  have hgd_bor : guardSymTy.hasBorrows = true := by dsimp only [guardSymTy]; rw [SymTy.hasBorrows.eq_def]; simp
  iintro Hcore
  unfold lfn_wp live_fn_wp
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold smgB3aSigFnSpec at Hpre; icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  irevert HownArgs; unfold SmgOwnCallArgs1; dsimp only
  rw [smg_popCallValBindsVal_ref_shr_adt ctx opaqueSpec γt ρ_g hne_g guardId [ρ_a] [elemTy] [] guardTrs _ binds.toCursor hgd_bor]
  iintro HownArgs
  cases hpop : smgPopCallCompoundShrBind binds.toCursor ρ_g with
  | mk ob cur₁ =>
    cases ob with
    | none => irevert HownArgs; dsimp only; iintro ⟨%mv0, %ty0, %hp_bad, _⟩; exact False.elim (by cases hp_bad.2.1)
    | some b_in =>
      let a_gd_in : ctx.carrier guardSymTy :=
        cast (ctx.carrier_ref ρ_g guardSymTy .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args)
      have h_op_eq : opaqueSpec.ownShrAdt? ctx γt ρ_g guardId [ρ_a] [elemTy] [] guardTrs a_gd_in b_in cur₁ =
          some (iprop(∃ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy),
            ⌜cast hcar_gd a_gd_in = ⟨a.mutexId, cast hHi_T x⟩ ∧ b_in.2.2.1 = 1 ∧
              SizedPlaceAddrBounds T p_mtx cfg.head.headSizeAndAlign.1 cfg.head.align ∧
              b_in.2.2.2.1 = .Tuple [.Ptr p_mtx.ptr] ∧ b_in.2.2.2.2.1 = gcfg.guardTy⌝ ∗
            spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])), cur₁) := by
        simp [opaqueSpec, spinMutexOpaqueHooks, hdec_gd, smgGuardRelOpt]
      irevert HownArgs; dsimp only; rw [h_op_eq]; dsimp only
      iintro ⟨%mv0, %ty0, %⟨hargs_eq, _, hrem⟩, Hcore_arg⟩
      subst hargs_eq; irevert Hcore_arg
      rw [smg_ownCallValCore_ref_shr_adt env ctx bridge opaqueSpec γt ρ_g hne_g guardId [ρ_a] [elemTy] [] guardTrs _ mv0 ty0 binds.toCursor hgd_bor, hpop]
      dsimp only; rw [h_op_eq]; dsimp only
      iintro ⟨%gdPt, %⟨hmv0, hty0, hlay_b, hal_gd, _her_gd, _hbor_b⟩, #Haddr_gd, Hpts_gd, #Hinb_gd,
        %q, %p_mtx, %a_id, %u, %x, %⟨hg_eq, hq1, hb_mtx, hmv_in, hty_in⟩, Hgd⟩
      subst hmv0 hty0
      have hcomp_eq : binds.compoundShrBinds ρ_g = [b_in] := by
        unfold smgPopCallCompoundShrBind SmgCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.compoundShrBinds ρ_g with
        | nil => rw [hlist] at hpop; cases hpop
        | cons b' tl =>
          rw [hlist] at hpop; dsimp only at hpop; injection hpop with hb' hcur₁
          have := (hrem ρ_g).2.2.2.1; rw [← hcur₁] at this; have htl : tl = [] := by simpa using this
          cases hb'; subst htl; rfl
      have hshr_eq : binds.shrBinds ρ_g = [] := by
        unfold smgPopCallCompoundShrBind SmgCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.compoundShrBinds ρ_g with
        | nil => rw [hlist] at hpop; cases hpop
        | cons _ _ =>
          rw [hlist] at hpop; dsimp only at hpop; injection hpop with _ hcur₁
          have := (hrem ρ_g).2.2.1; rw [← hcur₁] at this; exact this
      rcases b_in with ⟨p_gd, ℓ_gd, q_gd, mv_gd, ty_gd, inner_gd⟩
      dsimp only at hq1 hmv_in hty_in hg_eq hlay_b hal_gd ⊢; subst hq1 hmv_in hty_in
      have hgd_pt_lay : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T) :=
        Option.some.inj (hlay_b.symm.trans gcfg.hguard_lay)
      icases (sm_extract_ptr_meta_of_frame_args1_any .Immutable gdPt
          (by rw [hgd_pt_lay]; rfl) callee_fr func.args arg_ptrs p_gd hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1) $$ Hargs with
        ⟨%⟨hgd_meta, _⟩, Hargs⟩
      have h_pop_b : smgPopCallCompoundShrBind binds.toCursor ρ_g =
          (some ⟨p_gd, ℓ_gd, 1, .Tuple [.Ptr p_mtx.ptr], gcfg.guardTy, inner_gd⟩, cur₁) := hpop
      icases (show spinMutexGuardRel cfg Inv γt_canon γt q a_id u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ⊢@{IProp GF}
          ⌜p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none⌝ ∗ spinMutexGuardRel cfg Inv γt_canon γt q a_id u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) from by
        unfold spinMutexGuardRel; iintro ⟨%g1, %g2, %gc, %bs, %imv, %im, %om, %id, %od, %hp', Hrest⟩
        isplitr; · { ipureintro; exact hp'.2.2 }
        iexists g1, g2, gc, bs, imv, im, om, id, od; isplitr; · { ipureintro; exact hp' }; iexact Hrest) $$ Hgd with ⟨%⟨hal_m, hmeta_m⟩, Hgd⟩
      let p_dt := placeOffset p_mtx cfg.off_dt
      let h_ty_res : Val = (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) := by
        rw [hnoMut, hsigOut]; simp [ctx.carrier_ref, hcar_el]
      let Φ_hi : H_T.HiTy → IProp GF := fun x_hi => binds.Ψ (cast h_ty_res (cast hHi_T x_hi))
      have hwp_pure :
          wpWith (MSpecs γt) ⊤ TermPost
            (cast (by rw [hnoMut, hsigOut]; simp [ctx.carrier_ref, hcar_el])
              (@spin_mutex_guard_deref_itree Eff Val (cast hcar_gd a_gd_in))) binds.Ψ ⊢@{IProp GF}
            |={⊤}=> Φ_hi x := by
        rw [sm_wpWith_cast_eq _ h_ty_res]; unfold spin_mutex_guard_deref_itree; rw [wpWith_pure]
        have hx_val : (cast hcar_gd a_gd_in).val = cast hHi_T x := by rw [hg_eq]
        rw [hx_val]
      iapply threadWP_fupd; imod hwp_pure $$ Hwp with HΦ; imodintro
      ihave Hauth := Hcore $$ %gdPt %q %p_gd %p_mtx %a_id %u %x %(⟨hgd_pt_lay, hal_gd, hgd_meta, hal_m, hmeta_m, hb_mtx⟩)
      iapply Hauth $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %arg_ptrs %([(.Ptr p_gd.ptr, .Ptr (.Ref .Immutable gdPt))]) %callee_ret_ty
        [] [Hpts_gd Hgd Hpool_u Hpool] Hret Hargs Hdst [HΦ Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold spinMutexGuardDerefAuthSpec spinMutexGuardDerefGenAuthSpec spinMutexUnsyncSpec
          isplitl [Hpts_gd Hgd]
          · isplitr; · ipureintro; rfl
            isplitl [Hpts_gd]; · iexact Hpts_gd
            isplitr; · iexact Hinb_gd
            iexact Hgd
          · iexact Hpool_u
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        irevert Hpost; unfold spinMutexGuardDerefAuthSpec spinMutexGuardDerefGenAuthSpec spinMutexUnsyncSpec
        iintro ⟨⟨%inner_mv, %dq_dt, %hrv, Hpts_dt, Hpi_dt, Hx, HInv, _, Hback⟩, Hpu'⟩
        ihave ⟨Hgd_pts, Hgd_rel⟩ := Hback $$ %x %inner_mv Hpts_dt Hpi_dt Hx HInv
        iapply threadWP_fupd
        imod (spinMutexGuardRel_acc_hiShrPlace cfg dtBr Inv γt_canon γt q a_id u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) hfit_dt) $$ [Hgd_rel Hpu'] with
          ⟨%w_dt, %u_dt, _, Hshr_dt, #Hinb_dt', Hpu'', Hclose⟩; · iframe Hgd_rel Hpu'
        imod (loanAddrTok_alloc p_dt) with ⟨%ℓ_ret, #Haddr_ret⟩; imodintro
        let b_ret : ShrPlaceBind T GF Eff pc :=
          { innerTy := elemTy, H_in := H_T, place := p_dt, loan := ℓ_ret, q := 1, a_hi := x, w := w_dt, u := u_dt }
        let retCur : SmgCallBindCursor T GF Eff pc := { shrBinds := fun r => if r == ρ_g then [b_ret] else [] }
        let a_el_ref : ctx.carrier (.ref ρ_g elemTy .Shared) :=
          cast (ctx.carrier_ref ρ_g elemTy .Shared).symm (cast hcar_el.symm (cast hHi_T x))
        let a_out : ctx.carrier info.sig.output := cast (by rw [hsigOut]) a_el_ref
        let h_no : ctx.carrier info.sig.output = (if info.sig.hasNonStaticMutSignature then
            ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) := by simp [hnoMut]
        let res_out := cast h_no a_out
        iapply Hcont $$ %rv %cth [] [HΦ Hpu'' Hgd_pts Hshr_dt Hclose Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold smgB3aSigFnSpec
            iexists res_out, retCur, ({} : DagWirePreds T GF Eff pc ctx)
            isplitl [HΦ]
            · have hfx : cast h_ty_res (cast hHi_T x) = res_out := by
                dsimp only [res_out, a_out, a_el_ref]; apply eq_of_heq
                exact (cast_heq h_ty_res _).trans (((cast_heq h_no _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq hcar_el.symm _))))).symm
              irevert HΦ; dsimp only [Φ_hi]; rw [hfx]; iintro HΦ; iexact HΦ
            isplitl [Hpu'']; { iexact Hpu'' }
            dsimp only [res_out]; rw [smg_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
            isplitl [Hshr_dt]
            · unfold SmgOwnCallRet
              have hpop_ret : smgPopCallShrBind retCur ρ_g = (some b_ret, ({ shrBinds := fun _ => [] } : SmgCallBindCursor T GF Eff pc)) := by
                unfold smgPopCallShrBind retCur; simp only [beq_self_eq_true, ↓reduceIte]
                congr 2; funext r; split <;> simp_all
              have hpop_val : smgPopCallValBindsVal ctx opaqueSpec γt false info.sig.output a_out retCur =
                  (true, ({ shrBinds := fun _ => [] } : SmgCallBindCursor T GF Eff pc)) := by
                have h1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
                    smgPopCallValBindsVal ctx opaqueSpec γt false τ₁ v₁ retCur =
                    smgPopCallValBindsVal ctx opaqueSpec γt false τ₂ v₂ retCur := by
                  intro τ₁ τ₂ h v₁ v₂ he; subst h; cases he; rfl
                rw [h1 _ _ hsigOut a_out a_el_ref (cast_heq (congrArg ctx.carrier hsigOut.symm) a_el_ref)]
                rw [smg_popCallValBindsVal_ref_shr_bf ctx opaqueSpec γt ρ_g elemTy _ retCur helem_nb, hpop_ret]; rfl
              have hcore_eq : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
                  smgOwnCallValCore env ctx bridge opaqueSpec γt false τ₁ v₁ rv (.Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee)) retCur =
                  smgOwnCallValCore env ctx bridge opaqueSpec γt false τ₂ v₂ rv (.Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee)) retCur := by
                intro τ₁ τ₂ h v₁ v₂ he; subst h; cases he; rfl
              iexists (.Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee)); rw [hpop_val]; isplitr
              · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
              · rw [hcore_eq _ _ hsigOut a_out a_el_ref (cast_heq (congrArg ctx.carrier hsigOut.symm) a_el_ref)]
                rw [smg_ownCallValCore_ref_shr_bf env ctx bridge opaqueSpec γt ρ_g elemTy _ rv _ retCur helem_nb, hpop_ret]
                dsimp only; split
                · rename_i hn; rw [hres_T] at hn; cases hn
                · rename_i H' h'; rw [hres_T] at h'; cases h'
                  iexists rfl; isplitr
                  · ipureintro; refine ⟨hrv, rfl, hal_m, rfl, helem_nb, ?_⟩
                    apply (hbr_T _ x).mpr; dsimp only [a_el_ref]
                    exact eq_of_heq (((cast_heq hcar_el _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq hcar_el.symm _))))).symm
                  isplitr; · iexact Haddr_ret
                  isplitl [Hshr_dt]; · iexact Hshr_dt
                  rw [placeInboundsFor_sized_spinMutex_T H_T cfg.hT_lay]
                  isplitr; · { ipureintro; exact sm_dt_sizedPlaceAddrBounds cfg p_mtx hb_mtx hfit_dt }; iexact Hinb_dt'
            · unfold SmgShrReturnWands
              let W_g : IProp GF := iprop(NaPool γt (↑unsyncN) -∗
                (([∗list] b_ret ∈ retCur.shrBinds ρ_g,
                    (b_ret.loan ↦addr b_ret.place) ∗ b_ret.H_in.shrHiPlace γt b_ret.q b_ret.place b_ret.a_hi b_ret.w b_ret.u) ∗
                  ([∗list] b_ret ∈ retCur.compoundShrBinds ρ_g,
                    (b_ret.2.1 ↦addr b_ret.1) ∗ live_place_pts T pc.env b_ret.1 (.own b_ret.2.2.1) b_ret.2.2.2.1 b_ret.2.2.2.2.1)) -∗
                |={⊤}=> NaPool γt (↑unsyncN) ∗
                  (([∗list] b_in ∈ binds.shrBinds ρ_g,
                      (b_in.loan ↦addr b_in.place) ∗ b_in.H_in.shrHiPlace γt b_in.q b_in.place b_in.a_hi b_in.w b_in.u) ∗
                    ([∗list] b_in ∈ binds.compoundShrBinds ρ_g,
                      (b_in.2.1 ↦addr b_in.1) ∗ live_place_pts T pc.env b_in.1 (.own b_in.2.2.1) b_in.2.2.2.1 b_in.2.2.2.2.1) ∗
                    smgOwnOpaqueShrAdtInputs ctx opaqueSpec binds γt ρ_g))
              have hW_g :
                  ((ℓ_gd ↦addr p_gd) ∗ live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
                   (∀ F_end : CoPset, H_T.shrHiPlace γt 1 p_dt x w_dt u_dt -∗ NaPool γt F_end ={⊤}=∗
                     spinMutexGuardRel cfg Inv γt_canon γt q a_id u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗ NaPool γt F_end)) ⊢@{IProp GF} W_g := by
                iintro ⟨#Haddr_gd', Hgd_pts, Hclose⟩ Hpool_e ⟨Hshr_r, _⟩
                have hret_r : retCur.shrBinds ρ_g = [b_ret] := by simp [retCur]
                rw [hret_r, hshr_eq, hcomp_eq]
                icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).mp $$ Hshr_r with ⟨_, Hshr_ret⟩
                imod Hclose $$ %(↑unsyncN) Hshr_ret Hpool_e with ⟨Hgd_rel', Hpool_e'⟩
                have h_inp := smg_ownOpaqueShrAdtInputs_shr_adt_eq ctx opaqueSpec binds γt ρ_g hne_g
                  guardId [ρ_a] [elemTy] [] guardTrs hsigIn hgd_bor _ cur₁ h_pop_b
                have h_inp_eq : smgOwnOpaqueShrAdtInputs ctx opaqueSpec binds γt ρ_g =
                    iprop(∃ (q' : Qp) (p_m' : MrPlace) (a' : SpinMutexId) (u' : LLBCVal) (x' : H_T.HiTy),
                      ⌜cast hcar_gd a_gd_in = ⟨a'.mutexId, cast hHi_T x'⟩ ∧ (1 : Qp) = 1 ∧
                        SizedPlaceAddrBounds T p_m' cfg.head.headSizeAndAlign.1 cfg.head.align ∧
                        (.Tuple [.Ptr p_mtx.ptr] : MrValue) = .Tuple [.Ptr p_m'.ptr] ∧ gcfg.guardTy = gcfg.guardTy⌝ ∗
                      spinMutexGuardRel cfg Inv γt_canon γt q' a' u' p_m' x' (.Tuple [.Ptr p_m'.ptr])) := by
                  rw [h_inp]; simp only [opaqueSpec, spinMutexOpaqueHooks, ↓reduceDIte, cast_eq, hdec_gd, smgGuardRelOpt]; rfl
                imodintro; isplitl [Hpool_e']; { iexact Hpool_e' }
                isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
                isplitl [Hgd_pts]
                · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                  isplitr; · { iexact Haddr_gd' }; iexact Hgd_pts
                · rw [h_inp_eq]; iexists q, p_mtx, a_id, u, x
                  isplitr; · { ipureintro; exact ⟨hg_eq, rfl, hb_mtx, rfl, rfl⟩ }; iexact Hgd_rel'
              rcases hact with hact_1 | ⟨hne_ag, hact_2⟩
              · rw [hact_1]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; iapply hW_g; iframe Haddr_gd Hgd_pts Hclose
              · rw [hact_2, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
                isplitr [Hgd_pts Hclose]
                · have hshr_a : binds.shrBinds ρ_a = [] := by
                    have h0 := (hrem ρ_a).2.2.1
                    unfold smgPopCallCompoundShrBind at hpop
                    rw [show binds.toCursor.compoundShrBinds ρ_g = binds.compoundShrBinds ρ_g from rfl] at hpop
                    cases hlist : binds.compoundShrBinds ρ_g <;> rw [hlist] at hpop <;> cases hpop; exact h0
                  have hcomp_a : binds.compoundShrBinds ρ_a = [] := by
                    have h0 := (hrem ρ_a).2.2.2.1
                    unfold smgPopCallCompoundShrBind at hpop
                    rw [show binds.toCursor.compoundShrBinds ρ_g = binds.compoundShrBinds ρ_g from rfl] at hpop
                    cases hlist : binds.compoundShrBinds ρ_g <;> rw [hlist] at hpop <;> cases hpop
                    have hne_beq : (ρ_a == ρ_g) = false := beq_false_of_ne hne_ag
                    simp only [hne_beq, Bool.false_eq_true, ↓reduceIte] at h0; exact h0
                  have hret_s_a : retCur.shrBinds ρ_a = [] := by simp [retCur, beq_false_of_ne hne_ag]
                  have h_inp_a := smg_ownOpaqueShrAdtInputs_shr_adt_ne ctx opaqueSpec binds γt ρ_a ρ_g guardSymTy hsigIn hne_ag.symm
                  iintro Hpool_a _; rw [hshr_a, hcomp_a, hret_s_a, h_inp_a]
                  imodintro; isplitl [Hpool_a]; { iexact Hpool_a }
                  isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
                  isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
                  itrivial
                · isplitl [Hgd_pts Hclose]; · { iapply hW_g; iframe Haddr_gd Hgd_pts Hclose }; rw [BigSepL.bigSepL_nil.to_eq]; itrivial
          · iexact Hpool'
private noncomputable def spinMutexGuardDerefPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat} {guardTrs : List SymTraitRef}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ_g ρ_a : RegionVar) (elemTy : SymTy) (guardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs) .Shared])
    (hsigOut : info.sig.output = .ref ρ_g elemTy .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hgd_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt guardId [ρ_a] [elemTy] [] guardTrs) adtMap 64 =
        SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tc cv lay d param =>
    let El := evalHiCarrier krate fd tc cv d elemTy adtMap 64
    let g : SpinMutexGuardVal El := cast (hgd_car tc cv lay d)
      (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType, sm_evalHiCarrier_ref_adt]) param)
    cast (by
      simp only [ReturnAndBackTuple, hinf, hnoMut, Bool.false_eq_true, ↓reduceIte]
      rw [hsigOut, sm_evalHiCarrier_ref_adt]) (@spin_mutex_guard_deref_itree Eff El g)
omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem smg_guard_deref_itree_cast {α β R : Type} (h : α = β)
    (hA : _root_.ITree.ITree (termE ⊕ₑ Eff) α = R) (hB : _root_.ITree.ITree (termE ⊕ₑ Eff) β = R)
    (gA : SpinMutexGuardVal α) (gB : SpinMutexGuardVal β) (hg : HEq gA gB) :
    cast hA (@spin_mutex_guard_deref_itree Eff α gA) = cast hB (@spin_mutex_guard_deref_itree Eff β gB) := by
  subst h; cases hg; rfl
/-- Polymorphic lifting of `spinMutexGuardDerefAuthSpec` into post-`B3a` Item-8 `smgB3aPolyFnSpec` (`[P1-1]`). -/
theorem spinMutexGuardDeref_postB3a_poly_wp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {guardTrs : List SymTraitRef}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ_g ρ_a : RegionVar) (hne_g : ρ_g ≠ .erased) (elemTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs) .Shared])
    (hsigOut : info.sig.output = .ref ρ_g elemTy .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ_g] ∨ (ρ_a ≠ ρ_g ∧ info.sig.activeRegions = [ρ_a, ρ_g]))
    (helem_nb : elemTy.hasBorrows = false) (hadt : hvalid.ctx.adtMap = adtMap)
    (hgd_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt guardId [ρ_a] [elemTy] [] guardTrs) adtMap 64 =
        SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64))
    {Val : Type} (hcar_el : hvalid.ctx.carrier elemTy = Val)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? elemTy = some H_T)
    (cfg : SpinMutexLayoutCfg T pc H_T) (dtBr : SpinMutexDtPlaceBridge cfg)
    (gcfg : SpinMutexGuardLayoutCfg T cfg) (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) (hHi_T : H_T.HiTy = Val)
    (hbr_T : ∀ (a_l1 : hvalid.ctx.carrier elemTy) (a_hi : H_T.HiTy),
      hvalid.bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (decodeGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx2.carrier (.adt guardId rs ts cs trs) → Option (SpinMutexGuardVal Val))
    (decodeOptGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx2.carrier (.adt optGuardId rs ts cs trs) → Option (Option (SpinMutexGuardVal Val)))
    (hdec_gd : ∀ (a_gd : hvalid.ctx.carrier (.adt guardId [ρ_a] [elemTy] [] guardTrs)),
      decodeGuard? hvalid.ctx [ρ_a] [elemTy] [] guardTrs a_gd =
        some (cast (by unfold PolyTyCtx.carrier; rw [hadt, hgd_car]; exact congrArg SpinMutexGuardVal ((congrFun (smg_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el)) a_gd))
    (binds : SmgCallBinds T GF Eff pc hvalid.ctx info) (func : Function) :
    let guardSymTy := SymTy.adt guardId [ρ_a] [elemTy] [] guardTrs
    let opaqueSpec := spinMutexOpaqueHooks cfg gcfg ocfg Inv γt_canon mtxSem br hHi_T guardId optGuardId decodeGuard? decodeOptGuard? false
    (∀ (gdPt : PointeeInfo) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
        (_ : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T) ∧
          p_gd.aligned = true ∧ p_gd.ptr.metadata = none ∧
          p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧
          SizedPlaceAddrBounds T p_mtx cfg.head.headSizeAndAlign.1 cfg.head.align),
      lfn_wp pc TermPost func
        (spinMutexGuardDerefAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (smgB3aPolyFnSpec MSpecs TermPost hvalid info hinf (.ref ρ_g guardSymTy .Shared) hsigIn
          (spinMutexGuardDerefPolyITreeModel info hinf ρ_g ρ_a elemTy guardId hsigIn hsigOut hnoMut hgd_car)
          binds hadt opaqueSpec) := by
  intro guardSymTy opaqueSpec
  have hEl : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64 = Val :=
    (congrFun (smg_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el
  have hcar_gd : hvalid.ctx.carrier guardSymTy = SpinMutexGuardVal Val := by
    unfold PolyTyCtx.carrier; rw [hadt, hgd_car]; exact congrArg SpinMutexGuardVal hEl
  have hSig := spinMutexGuardDeref_postB3a_sig_wp hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost
    info ρ_g ρ_a hne_g elemTy guardId optGuardId hsigIn hsigOut hnoMut hact helem_nb
    hcar_el hcar_gd hres_T cfg dtBr gcfg ocfg Inv γt_canon mtxSem br hHi_T hbr_T hfit_dt
    decodeGuard? decodeOptGuard? hdec_gd binds func
  refine hSig.trans ?_
  have heq :
      smgB3aSigFnSpec hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost info (.ref ρ_g guardSymTy .Shared) hsigIn
        (fun a_args =>
          let g : SpinMutexGuardVal Val := cast hcar_gd (cast (hvalid.ctx.carrier_ref ρ_g guardSymTy .Shared) (cast (by rw [hsigIn]; rfl) a_args))
          cast (by rw [hnoMut, hsigOut]; simp [hvalid.ctx.carrier_ref, hcar_el]) (@spin_mutex_guard_deref_itree Eff Val g))
        binds opaqueSpec =
      smgB3aPolyFnSpec MSpecs TermPost hvalid info hinf (.ref ρ_g guardSymTy .Shared) hsigIn
        (spinMutexGuardDerefPolyITreeModel info hinf ρ_g ρ_a elemTy guardId hsigIn hsigOut hnoMut hgd_car)
        binds hadt opaqueSpec := by
    unfold smgB3aPolyFnSpec spinMutexGuardDerefPolyITreeModel; congr 1; funext a_args; dsimp only
    conv => rhs; rw [cast_cast]
    refine smg_guard_deref_itree_cast hEl.symm _ _ _ _ ?_
    exact ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).trans
      ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).symm
  rw [heq]
/-- Package `<SpinMutexGuard<'a, T> as Deref>::deref(&'0 self) -> &'0 T` polymorphically (`[P1-1]`)
    as a post-`B3a` `SmgExternFunSpec` with 5-arg guarded `hResolved` and arbitrary `Inv`. -/
noncomputable def mkSpinMutexGuardDerefPostB3aExternSpec
    {guardTrs : List SymTraitRef}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ_g ρ_a : RegionVar) (hne_g : ρ_g ≠ .erased) (elemTy mtxTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs) .Shared])
    (hsigOut : info.sig.output = .ref ρ_g elemTy .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ_g] ∨ (ρ_a ≠ ρ_g ∧ info.sig.activeRegions = [ρ_a, ρ_g]))
    (helem_nb : elemTy.hasBorrows = false)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hgd_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt guardId [ρ_a] [elemTy] [] guardTrs) adtMap 64 =
        SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64))
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    (hCore : sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function) (rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt),
        ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
          pc.env.prog.functions.get fnName = some mfn ∧
          hvalid.env.resolve? elemTy = some rw.H_T ∧
          hvalid.env.resolve? mtxTy = some rw.H_mtx⌝ -∗
        ∀ (gdPt : PointeeInfo) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : rw.H_T.HiTy)
          (_ : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T) ∧
            p_gd.aligned = true ∧ p_gd.ptr.metadata = none ∧
            p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧
            SizedPlaceAddrBounds T p_mtx rw.cfg.head.headSizeAndAlign.1 rw.cfg.head.align),
          lfn_wp pc TermPost mfn (spinMutexGuardDerefAuthSpec rw.cfg rw.gcfg rw.Inv rw.γt_canon rw.mtxSem rw.br gdPt q p_gd p_mtx a u x))
    (hResolved : ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
      tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some mfn →
      Σ' rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt,
        opaqueSpec = spinMutexOpaqueHooks rw.cfg rw.gcfg rw.ocfg rw.Inv rw.γt_canon rw.mtxSem rw.br rw.hHi_T guardId optGuardId rw.decodeGuard? rw.decodeOptGuard? false ∧
        ∀ (a_gd : hvalid.ctx.carrier (.adt guardId [ρ_a] [elemTy] [] guardTrs)),
          rw.decodeGuard? hvalid.ctx [ρ_a] [elemTy] [] guardTrs a_gd =
            some (cast (by unfold PolyTyCtx.carrier; rw [hadt, hgd_car]; exact congrArg SpinMutexGuardVal ((congrFun (smg_carrier_adtMap_eq hvalid hadt) elemTy).trans rw.hcar_el)) a_gd)) :
    SmgExternFunSpec T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv opaqueSpec where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel; l1Env := l1Env
  info := info; hinf := hinf; τ₀ := .ref ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs) .Shared; h_in := hsigIn
  fModel := spinMutexGuardDerefPolyITreeModel info hinf ρ_g ρ_a elemTy guardId hsigIn hsigOut hnoMut hgd_car
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨rw, hop, hdec_gd⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    rw [hop]
    iapply (spinMutexGuardDeref_postB3a_poly_wp MSpecs TermPost hvalid info hinf ρ_g ρ_a hne_g elemTy guardId optGuardId
      hsigIn hsigOut hnoMut hact helem_nb hadt hgd_car rw.hcar_el rw.hres_T rw.cfg rw.dtBr rw.gcfg rw.ocfg
      rw.Inv rw.γt_canon rw.mtxSem rw.br rw.hHi_T rw.hbr_T rw.hfit_dt rw.decodeGuard? rw.decodeOptGuard? hdec_gd binds mfn)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · { iexact Hsglob }; iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn, rw.hres_T, rw.hres_mtx⟩

end SpinMutexGuardDerefSection

/-! ## Section 4: `<SpinMutexGuard<'a, T> as DerefMut>::deref_mut` in Consuming-`wpWith` Polarity -/

section SpinMutexGuardDerefMutSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem smg_popCallValBindsVal_ref_mut_adt {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (hne : ρ ≠ .erased)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (a : ctx.carrier (.ref ρ (.adt id rs ts cs trs) .Mut)) (cur : SmgCallBindCursor T GF Eff pc)
    (hbor : (SymTy.adt id rs ts cs trs).hasBorrows = true) :
    smgPopCallValBindsVal ctx opaqueSpec γt false (.ref ρ (.adt id rs ts cs trs) .Mut) a cur =
      let (ob, cur₁) := smgPopCallMutBind false cur ρ
      match ob with
      | none => (false, cur₁)
      | some _ => (true, cur₁) := by
  have hmut : (SymTy.ref ρ (.adt id rs ts cs trs) .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  have hne_er : (ρ == .erased) = false := beq_false_of_ne hne
  rw [smgPopCallValBindsVal.eq_def]; dsimp only
  simp only [hmut, hne_er, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbor]
  cases smgPopCallMutBind false cur ρ with
  | mk ob cur₁ =>
    cases ob
    · rfl
    · dsimp only; rw [smgPopCallValBindsVal.eq_def]; dsimp only; simp [hbor]
omit [InvGS_gen hlc GF] [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem smg_liveOwnedPointeePts_of_sized {ty_mr : _root_.MiniRust.Ty} {sz : Size} {al : Align}
    (hlay : ty_mr.layout? T = some (.Sized sz al)) (p : MrPlace) (mv : MrValue) :
    liveOwnedPointeePts (GF := GF) pc p mv ty_mr = live_place_pts (GF := GF) T pc.env p (.own 1) mv ty_mr := by
  cases ty_mr with
  | Slice elemTy_mr =>
    rw [Ty.layout?.eq_def] at hlay; dsimp only at hlay
    split at hlay <;> cases hlay
  | _ => rfl
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem smg_ownCallValCore_ref_mut_adt {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (ρ : RegionVar) (hne : ρ ≠ .erased)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (a : ctx.carrier (.ref ρ (.adt id rs ts cs trs) .Mut))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur : SmgCallBindCursor T GF Eff pc)
    (hbor : (SymTy.adt id rs ts cs trs).hasBorrows = true) :
    smgOwnCallValCore env ctx bridge opaqueSpec γt false (.ref ρ (.adt id rs ts cs trs) .Mut) a mv ty_mr cur =
      let (ob, cur₁) := smgPopCallMutBind false cur ρ
      match ob with
      | none => iprop(⌜False⌝)
      | some b =>
        iprop(∃ (pt : PointeeInfo) (mv_in : MrValue),
          ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Mutable pt) ∧
            b.ty_mr.layout? T = some pt.layout ∧ b.place.aligned = true ∧
            b.innerTy = .adt id rs ts cs trs ∧ b.innerTy.hasBorrows = true ∧
            env.resolve? b.innerTy = none ∧
            b.H_in.semInterp.resolvedTy.ty.layout? T = some pt.layout⌝ ∗
          (b.loan ↦addr b.place) ∗ liveOwnedPointeePts pc b.place mv_in b.ty_mr ∗
          PlaceInboundsForTy T b.ty_mr b.place ∗
          match opaqueSpec.ownAdt? ctx γt id rs ts cs trs
              (cast (ctx.carrier_ref ρ (.adt id rs ts cs trs) .Mut) a) mv_in b.ty_mr cur₁ with
          | some (P_op, _) => P_op
          | none => iprop(⌜False⌝)) := by
  have hmut : (SymTy.ref ρ (.adt id rs ts cs trs) .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  have hne_er : (ρ == .erased) = false := beq_false_of_ne hne
  rw [smgOwnCallValCore.eq_def]; dsimp only
  simp only [hmut, hne_er, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbor]
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem smg_ownNestedMutTarget_adt_opaque {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (ownOp : OpaqueBorrowAdtSpec T GF Eff pc)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (γt : LLBCThreadId) (ℓ : LLBC.Loan) (fuel : Nat)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (a_adt : ctx.carrier (.adt id rs ts cs trs)) (mv_in : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (nextIdx : RegionVar → Nat)
    (hbor : (SymTy.adt id rs ts cs trs).hasBorrows = true)
    (P_op : IProp GF) (cur_op : CallBindCursor T GF Eff pc)
    (hop : ownOp.ownAdt? ctx γt id rs ts cs trs a_adt mv_in ty_mr {} = some (P_op, cur_op)) :
    ownNestedMutTargetValCore env ctx bridge ownOp shrPool mutNestedTicket γt ℓ (fuel + 1)
      (.adt id rs ts cs trs) a_adt mv_in ty_mr nextIdx = P_op := by
  rw [ownNestedMutTargetValCore.eq_def]
  simp only [hbor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hop]
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem smg_ownMutBindPlace_adt_opaque_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b : MutPlaceBind T GF Eff pc)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (slotTy : SymTy) (a_slot : ctx.carrier slotTy)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ownOp : OpaqueBorrowAdtSpec T GF Eff pc)
    (hb_eq : b.innerTy = .adt id rs ts cs trs)
    (hbor : (SymTy.adt id rs ts cs trs).hasBorrows = true)
    (hnone : env.resolve? b.innerTy = none)
    (he : slotTy.eraseSlotTy = b.innerTy.eraseSlotTy)
    (hal : b.place.aligned = true)
    (mv_in : MrValue) (P_op : IProp GF) (cur_op : CallBindCursor T GF Eff pc)
    (hop : ownOp.ownAdt? ctx γt id rs ts cs trs
      (cast (congrArg ctx.carrier hb_eq) (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot))
      mv_in b.ty_mr {} = some (P_op, cur_op)) :
    (b.loan ↦addr b.place) ∗ liveOwnedPointeePts pc b.place mv_in b.ty_mr ∗
      PlaceInboundsForTy T b.ty_mr b.place ∗ P_op ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b slotTy a_slot shrPool mutNestedTicket ownOp := by
  rcases b with ⟨b_inner, b_H, b_pl, b_ln, b_ty⟩
  change b_inner = .adt id rs ts cs trs at hb_eq
  subst hb_eq
  change env.resolve? (.adt id rs ts cs trs) = none at hnone
  change slotTy.eraseSlotTy = (SymTy.adt id rs ts cs trs).eraseSlotTy at he
  change b_pl.aligned = true at hal
  change ownOp.ownAdt? ctx γt id rs ts cs trs
    (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot) mv_in b_ty {} = some (P_op, cur_op) at hop
  unfold OwnMutBindPlace
  split
  · rename_i H' h'; change env.resolve? (.adt id rs ts cs trs) = some H' at h'; rw [hnone] at h'; cases h'
  · rw [dite_eq_left he]
    change _ ⊢ iprop(∃ mv_in' : MrValue,
      ⌜b_pl.aligned = true⌝ ∗ (b_ln ↦addr b_pl) ∗
      liveOwnedPointeePts pc b_pl mv_in' b_ty ∗ PlaceInboundsForTy T b_ty b_pl ∗
      ownNestedMutTargetValCore env ctx bridge ownOp shrPool mutNestedTicket γt b_ln
        (31 + 1) (.adt id rs ts cs trs) (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot) mv_in' b_ty (fun _ => 0))
    iintro ⟨#Haddr, Hpts, #Hinb, HP⟩
    iexists mv_in
    rw [smg_ownNestedMutTarget_adt_opaque env ctx bridge ownOp shrPool mutNestedTicket γt b_ln 31
      id rs ts cs trs _ mv_in b_ty (fun _ => 0) hbor P_op cur_op hop]
    isplitr; · ipureintro; exact hal
    isplitr; · iexact Haddr
    isplitl [Hpts]; · iexact Hpts
    isplitr; · iexact Hinb
    iexact HP
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem smg_ownMainSlotTuple_direct_singleton_mp {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (ownOp : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ : RegionVar)
    (dirLen projLen nestLen : Nat) (projOrig nestOrig : List SymTy)
    (hd1 : dirLen = 1) (hp0 : projLen = 0) (hn0 : nestLen = 0)
    (hpOrig : projOrig = []) (hnOrig : nestOrig = [])
    (b : MutPlaceBind T GF Eff pc) (τ : SymTy) (x : ctx.carrier τ)
    (wirePred : Nat → (τ' : SymTy) → ctx.carrier τ' → IProp GF) :
    OwnMainSlotTuple env ctx bridge ownOp γt ρ dirLen projLen nestLen projOrig nestOrig
      [b] [] [] [] wirePred [⟨τ, x⟩] ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b τ x (fun _ => []) (fun _ _ _ _ => iprop(emp)) ownOp := by
  subst hd1; subst hp0; subst hn0; subst hpOrig; subst hnOrig
  simp only [OwnMainSlotTuple, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, OwnMutBindSlotsExact]
  iintro ⟨⟨Hp, _⟩, _⟩; iexact Hp
/-- Region-DAG layout certificate for `<SpinMutexGuard<'a, T> as DerefMut>::deref_mut`:
    either 1-region (`'static` / `[ρ_g]`) or Charon 2-region (`[ρ_a, ρ_g]` with `ρ_a ∈ nestedInnerRegions`). -/
inductive SmgDerefMutRegShape (info : InferredSigSlots) (ρ_a ρ_g : RegionVar) (guardSymTy : SymTy) : Type where
  | oneReg (hact : info.sig.activeRegions = [ρ_g]) (hdag : info.outlivesDagOrder = [ρ_g])
  | twoReg (hne_a : ρ_a ≠ .erased) (hne_ag : ρ_a ≠ ρ_g)
      (hact : info.sig.activeRegions = [ρ_a, ρ_g]) (hdag : info.outlivesDagOrder = [ρ_a, ρ_g])
      (hni_a : info.sig.nestedInnerRegions.contains ρ_a = true)
      (hpi_a : pipeInSlotTysAt info ρ_a = [guardSymTy.eraseSlotTy])
      (hpo_a : pipeOutSlotTysAt info ρ_a = [guardSymTy.eraseSlotTy])
      (hmi_a : mainInSlotTysAt info ρ_a = [guardSymTy.eraseSlotTy])
      (hmo_a : mainOutSlotTysAt info ρ_a = [guardSymTy.eraseSlotTy])
      (hn_out_a : (info.sig.output.nestedMutInnerSlotsAt ρ_a).length = 0)
      (hn_out_orig_a : info.sig.output.nestedMutOrigInnerTysAt ρ_a = [])
      (hn_in_a : (info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ_a)).length = 1)
      (hn_in_orig_a : info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ_a) = [guardSymTy])
/-- Assemble `BackClosureTuple` for 1-region (`[ρ_g]`) or 2-region (`[ρ_a, ρ_g]`) `DerefMut::deref_mut`. -/
noncomputable def smgMkDerefMutBackTuple
    {krate : Crate} {fd : FunDecl} (tc : Fin fd.generics.numTypes → Type)
    (cv : Fin fd.generics.numConsts → Int) {lay : Fin fd.generics.numTypes → RustLayout}
    (d : TraitDictTuple Eff krate fd tc cv lay) (adtMap : AdtCarrierMap)
    {info : InferredSigSlots} {ρ_a ρ_g : RegionVar} {guardSymTy : SymTy}
    (hShape : SmgDerefMutRegShape info ρ_a ρ_g guardSymTy)
    (hno_ni : info.sig.nestedInnerRegions.contains ρ_g = false)
    (cl_g : BackSlotClosure Eff krate fd tc cv d (mainInSlotTysAt info ρ_g) (mainOutSlotTysAt info ρ_g) adtMap) :
    BackClosureTuple Eff krate fd tc cv d info adtMap :=
  match hShape with
  | .oneReg _ hdag =>
    cast (by
      unfold BackClosureTuple; rw [hdag]; dsimp only [List.map, rightProdType, BackRegionClosure]
      exact (ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)).symm) cl_g
  | .twoReg _ _ _ hdag hni_a hpi_a hpo_a hmi_a hmo_a _ _ _ _ =>
    let cl_pipe_a : BackSlotClosure Eff krate fd tc cv d (pipeInSlotTysAt info ρ_a) (pipeOutSlotTysAt info ρ_a) adtMap :=
      fun a_in => pure (cast (by rw [hpi_a, hpo_a]) a_in)
    let cl_main_a : BackSlotClosure Eff krate fd tc cv d (mainInSlotTysAt info ρ_a) (mainOutSlotTysAt info ρ_a) adtMap :=
      fun a_in => pure (cast (by rw [hmi_a, hmo_a]) a_in)
    let br_a : BackRegionClosure Eff krate fd tc cv d info ρ_a adtMap :=
      cast (by dsimp only [BackRegionClosure]; exact (ite_eq_left_of_eq_true _ _ (by rw [hni_a]; decide)).symm)
        (cl_pipe_a, cl_main_a)
    let br_g : BackRegionClosure Eff krate fd tc cv d info ρ_g adtMap :=
      cast (by dsimp only [BackRegionClosure]; exact (ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)).symm) cl_g
    cast (by unfold BackClosureTuple; rw [hdag]; rfl) (br_a, br_g)
/-- Direct consuming-`wpWith` lifting (`SmgMainBackClosureSpec`, post-`B3a` Item 6) of
    `spinMutexGuardDerefMutAuthSpec` via `spinMutexGuardDerefMut_hi_back_wp_lfn_wp_of_auth`. -/
theorem spinMutexGuardDerefMut_postB3a_sig_wp {Val : Type}
    {krate : Crate} {fd : FunDecl} {guardTrs : List SymTraitRef}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (ρ_g ρ_a : RegionVar) (hne_g : ρ_g ≠ .erased)
    (elemTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs) .Mut])
    (hsigOut : info.sig.output = .ref ρ_g elemTy .Mut)
    (hmut_true : info.sig.hasNonStaticMutSignature = true)
    (hShape : SmgDerefMutRegShape info ρ_a ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs))
    (hno_ni : info.sig.nestedInnerRegions.contains ρ_g = false)
    (hmi_eq : mainInSlotTysAt info ρ_g = [elemTy.eraseSlotTy])
    (hmo_eq : mainOutSlotTysAt info ρ_g = [(SymTy.adt guardId [ρ_a] [elemTy] [] guardTrs).eraseSlotTy])
    (helem_nb : elemTy.hasBorrows = false)
    (hcar_el : ctx.carrier elemTy = Val)
    (hcar_gd : ctx.carrier (.adt guardId [ρ_a] [elemTy] [] guardTrs) = SpinMutexGuardVal Val)
    {H_T : HiTyRel T GF Eff pc} (hres_T : env.resolve? elemTy = some H_T)
    (cfg : SpinMutexLayoutCfg T pc H_T) (dtBr : SpinMutexDtPlaceBridge cfg)
    (gcfg : SpinMutexGuardLayoutCfg T cfg) (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (Inv : H_T.HiTy → IProp GF) (hInv_emp : ∀ y : H_T.HiTy, ⊢@{IProp GF} Inv y)
    (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) (hHi_T : H_T.HiTy = Val)
    (hbr_T : ∀ (a_l1 : ctx.carrier elemTy) (a_hi : H_T.HiTy),
      bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (decodeGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx2.carrier (.adt guardId rs ts cs trs) → Option (SpinMutexGuardVal Val))
    (decodeOptGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx2.carrier (.adt optGuardId rs ts cs trs) → Option (Option (SpinMutexGuardVal Val)))
    (hdec_gd : ∀ (a_gd : ctx.carrier (.adt guardId [ρ_a] [elemTy] [] guardTrs)),
      decodeGuard? ctx [ρ_a] [elemTy] [] guardTrs a_gd = some (cast hcar_gd a_gd))
    (binds : SmgCallBinds T GF Eff pc ctx info) (func : Function) :
    let guardSymTy := SymTy.adt guardId [ρ_a] [elemTy] [] guardTrs
    let opaqueSpec := spinMutexOpaqueHooks cfg gcfg ocfg Inv γt_canon mtxSem br hHi_T guardId optGuardId decodeGuard? decodeOptGuard? false
    (∀ (gdPt : PointeeInfo) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
        (_ : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T) ∧
          p_gd.aligned = true ∧ p_gd.ptr.metadata = none ∧
          p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧
          SizedPlaceAddrBounds T p_mtx cfg.head.headSizeAndAlign.1 cfg.head.align),
      lfn_wp pc TermPost func
        (spinMutexGuardDerefMutAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (smgB3aSigFnSpec env ctx bridge MSpecs TermPost info (.ref ρ_g guardSymTy .Mut) hsigIn
          (fun a_args =>
            let g : SpinMutexGuardVal Val := cast hcar_gd (cast (ctx.carrier_ref ρ_g guardSymTy .Mut) (cast (by rw [hsigIn]; rfl) a_args))
            let it_raw : _root_.ITree.ITree (termE ⊕ₑ Eff)
                (ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap) :=
              (spin_mutex_guard_deref_mut_back_itree (Eff := Eff) g >>= fun (x_old, k_gd) =>
                let x_ret : ctx.carrier info.sig.output := cast (by rw [hsigOut, ctx.carrier_ref, hcar_el]) x_old
                let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
                    (mainInSlotTysAt info ρ_g) (mainOutSlotTysAt info ρ_g) ctx.adtMap :=
                  fun a_in =>
                    let x_new : Val := cast (by
                      have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem elemTy)
                      rw [hmi_eq]; simp [rightProdType]; exact hc.trans hcar_el) a_in
                    (k_gd x_new >>= fun g_new =>
                      pure (cast (by
                        have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem guardSymTy)
                        rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_gd).symm) g_new))
                pure (x_ret, smgMkDerefMutBackTuple ctx.tyCarriers ctx.constVals ctx.dicts ctx.adtMap hShape hno_ni cl))
            cast (by rw [hmut_true]; rfl) it_raw)
          binds opaqueSpec) := by
  intro guardSymTy opaqueSpec
  have hgd_bor : guardSymTy.hasBorrows = true := by dsimp only [guardSymTy]; rw [SymTy.hasBorrows.eq_def]; simp
  iintro Hcore
  unfold lfn_wp live_fn_wp
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold smgB3aSigFnSpec at Hpre; icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  irevert HownArgs; unfold SmgOwnCallArgs1; dsimp only
  rw [smg_popCallValBindsVal_ref_mut_adt ctx opaqueSpec γt ρ_g hne_g guardId [ρ_a] [elemTy] [] guardTrs _ binds.toCursor hgd_bor]
  iintro HownArgs
  cases hpop : smgPopCallMutBind false binds.toCursor ρ_g with
  | mk ob cur₁ =>
    cases ob with
    | none => irevert HownArgs; dsimp only; iintro ⟨%mv0, %ty0, %hp_bad, _⟩; exact False.elim (by cases hp_bad.2.1)
    | some b_gd =>
      let a_gd_in : ctx.carrier guardSymTy :=
        cast (ctx.carrier_ref ρ_g guardSymTy .Mut) (cast (by rw [hsigIn]; rfl) binds.a_args)
      irevert HownArgs; dsimp only; iintro ⟨%mv0, %ty0, %⟨hargs_eq, _, hrem⟩, Hcore_arg⟩
      subst hargs_eq; irevert Hcore_arg
      rw [smg_ownCallValCore_ref_mut_adt env ctx bridge opaqueSpec γt ρ_g hne_g guardId [ρ_a] [elemTy] [] guardTrs _ mv0 ty0 binds.toCursor hgd_bor, hpop]
      dsimp only
      iintro ⟨%gdPt, %mv_in, %⟨hmv0, hty0, hlay_in, hal_gd, hb_eq, _hb_bor, hnone_gd, _hlay_Hin⟩, #Haddr_gd, Hpts_gd, #Hinb_gd_ty, H_op⟩
      subst hmv0 hty0
      have hpop_shr_none : (if ρ_a != .erased then smgPopCallShrBind cur₁ ρ_a else (none, cur₁)) = (none, cur₁) := by
        split
        · unfold smgPopCallShrBind; rw [(hrem ρ_a).2.2.1]
        · rfl
      have h_op_simpl : opaqueSpec.ownAdt? ctx γt guardId [ρ_a] [elemTy] [] guardTrs a_gd_in mv_in b_gd.ty_mr cur₁ =
          some (iprop(∃ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy),
            ⌜cast hcar_gd a_gd_in = ⟨a.mutexId, cast hHi_T x⟩ ∧
              SizedPlaceAddrBounds T p_mtx cfg.head.headSizeAndAlign.1 cfg.head.align ∧
              mv_in = .Tuple [.Ptr p_mtx.ptr] ∧ b_gd.ty_mr = gcfg.guardTy⌝ ∗
            iprop(emp) ∗
            spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_in), cur₁) := by
        simp only [opaqueSpec, spinMutexOpaqueHooks, ↓reduceDIte, cast_eq, hdec_gd, hpop_shr_none,
          smgOptShrBindMatchesMtx, smgGuardRelOpt]
        rfl
      irevert H_op; rw [h_op_simpl]; dsimp only
      iintro ⟨%q, %p_mtx, %a_id, %u, %x, %⟨hg_eq, hb_mtx, hmv_in, hty_in⟩, _, Hgd⟩
      subst hmv_in
      have hgd_pt_lay : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T) := by
        rw [hty_in] at hlay_in; exact Option.some.inj (hlay_in.symm.trans gcfg.hguard_lay)
      icases (sm_extract_ptr_meta_of_frame_args1_any .Mutable gdPt
          (by rw [hgd_pt_lay]; rfl) callee_fr func.args arg_ptrs b_gd.place hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1) $$ Hargs with
        ⟨%⟨hgd_meta, _⟩, Hargs⟩
      have hinb_gd_live : PlaceInboundsForTy T b_gd.ty_mr b_gd.place ⊢@{IProp GF}
          live_place_inbounds T b_gd.place (Target.ptrSize T) := by
        unfold PlaceInboundsForTy; rw [hty_in, gcfg.hguard_lay]; iintro ⟨_, #H⟩; iexact H
      icases hinb_gd_live $$ Hinb_gd_ty with #Hinb_gd
      irevert Hpts_gd; rw [hty_in, smg_liveOwnedPointeePts_of_sized gcfg.hguard_lay]; iintro Hpts_gd
      have hmut_eq : binds.mutBinds ρ_g = [b_gd] := by
        unfold smgPopCallMutBind SmgCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.mutBinds ρ_g with
        | nil => rw [hlist] at hpop; cases hpop
        | cons b' tl =>
          rw [hlist] at hpop; dsimp only at hpop; injection hpop with hb' hcur₁
          have := (hrem ρ_g).1; rw [← hcur₁] at this; have htl : tl = [] := by simpa using this
          cases hb'; subst htl; rfl
      have hnest_eq : binds.nestedMutBinds ρ_g = [] := by
        have h0 := (hrem ρ_g).2.1
        unfold smgPopCallMutBind SmgCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.mutBinds ρ_g <;> rw [hlist] at hpop <;> cases hpop; exact h0
      have hshr_eq : binds.shrBinds ρ_g = [] := by
        have h0 := (hrem ρ_g).2.2.1
        unfold smgPopCallMutBind SmgCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.mutBinds ρ_g <;> rw [hlist] at hpop <;> cases hpop; simpa using h0
      have hcomp_eq : binds.compoundShrBinds ρ_g = [] := by
        have h0 := (hrem ρ_g).2.2.2.1
        unfold smgPopCallMutBind SmgCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.mutBinds ρ_g <;> rw [hlist] at hpop <;> cases hpop; exact h0
      have hproj_eq : binds.projMutBinds ρ_g = [] := by
        have h0 := (hrem ρ_g).2.2.2.2
        unfold smgPopCallMutBind SmgCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.mutBinds ρ_g <;> rw [hlist] at hpop <;> cases hpop; exact h0
      icases (show spinMutexGuardRel cfg Inv γt_canon γt q a_id u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ⊢@{IProp GF}
          ⌜p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none⌝ ∗ spinMutexGuardRel cfg Inv γt_canon γt q a_id u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) from by
        unfold spinMutexGuardRel; iintro ⟨%g1, %g2, %gc, %bs, %imv, %im, %om, %id, %od, %hp', Hrest⟩
        isplitr; · { ipureintro; exact hp'.2.2 }
        iexists g1, g2, gc, bs, imv, im, om, id, od; isplitr; · { ipureintro; exact hp' }; iexact Hrest) $$ Hgd with ⟨%⟨hal_m, hmeta_m⟩, Hgd⟩
      let p_dt := placeOffset p_mtx cfg.off_dt
      let g_v : SpinMutexGuardVal Val := cast hcar_gd a_gd_in
      let x_ret : ctx.carrier info.sig.output := cast (by rw [hsigOut, ctx.carrier_ref, hcar_el]) (cast hHi_T x)
      let cl_raw : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
          (mainInSlotTysAt info ρ_g) (mainOutSlotTysAt info ρ_g) ctx.adtMap :=
        fun a_in =>
          let x_new : Val := cast (by
            have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem elemTy)
            rw [hmi_eq]; simp [rightProdType]; exact hc.trans hcar_el) a_in
          (pure (SpinMutexGuardVal.setVal ⟨a_id.mutexId, cast hHi_T x⟩ x_new) >>= fun g_new =>
            pure (cast (by
              have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem guardSymTy)
              rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_gd).symm) g_new))
      let bk : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap :=
        smgMkDerefMutBackTuple ctx.tyCarriers ctx.constVals ctx.dicts ctx.adtMap hShape hno_ni cl_raw
      let res_val : (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
        else ctx.carrier info.sig.output) := cast (by rw [hmut_true]; rfl) (x_ret, bk)
      have hwp_pure : wpWith (MSpecs γt) ⊤ TermPost
          (cast (by rw [hmut_true]; rfl)
            (spin_mutex_guard_deref_mut_back_itree (Eff := Eff) g_v >>= fun (x_old, k_gd) =>
              let x_r : ctx.carrier info.sig.output := cast (by rw [hsigOut, ctx.carrier_ref, hcar_el]) x_old
              let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
                  (mainInSlotTysAt info ρ_g) (mainOutSlotTysAt info ρ_g) ctx.adtMap :=
                fun a_in =>
                  let x_new : Val := cast (by
                    have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem elemTy)
                    rw [hmi_eq]; simp [rightProdType]; exact hc.trans hcar_el) a_in
                  (k_gd x_new >>= fun g_new =>
                    pure (cast (by
                      have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem guardSymTy)
                      rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_gd).symm) g_new))
              pure (x_r, smgMkDerefMutBackTuple ctx.tyCarriers ctx.constVals ctx.dicts ctx.adtMap hShape hno_ni cl)))
          binds.Ψ ⊢@{IProp GF} |={⊤}=> binds.Ψ res_val := by
        rw [sm_wpWith_cast_eq _ (by rw [hmut_true]; rfl), wpWith_bind_eq]
        unfold spin_mutex_guard_deref_mut_back_itree; rw [wpWith_pure]
        iintro Hw; imod Hw with Hw'; irevert Hw'; rw [wpWith_pure]; dsimp only
        have hg_v : g_v = ⟨a_id.mutexId, cast hHi_T x⟩ := hg_eq
        rw [hg_v]; dsimp only; iintro Hw'; iexact Hw'
      iapply threadWP_fupd; imod hwp_pure $$ Hwp with HΦ; imodintro
      have h_core_u := spinMutexGuardDerefMut_hi_back_wp_lfn_wp_of_auth cfg gcfg dtBr Inv γt_canon mtxSem br gdPt
        (MSpecs γt) TermPost func (fun _ => binds.Ψ res_val) q b_gd.place p_mtx a_id u x hfit_dt
      unfold lfn_wp live_fn_wp at h_core_u
      have h_core_wand := smg_entails_to_wand h_core_u
      ihave Hauth := Hcore $$ %gdPt %q %b_gd.place %p_mtx %a_id %u %x %(⟨hgd_pt_lay, hal_gd, hgd_meta, hal_m, hmeta_m, hb_mtx⟩)
      ihave Hdm := h_core_wand $$ Hauth
      iapply Hdm $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %arg_ptrs %([(.Ptr b_gd.place.ptr, .Ptr (.Ref .Mutable gdPt))]) %callee_ret_ty
        [] [Hpts_gd Hgd Hpool_u HΦ Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold spinMutexGuardDerefMutHiBackWpSpec spinMutexUnsyncSpec
          isplitl [Hpts_gd Hgd HΦ]
          · isplitr; · ipureintro; rfl
            isplitl [Hpts_gd]; · iexact Hpts_gd
            isplitr; · iexact Hinb_gd
            isplitl [Hgd]; · iexact Hgd
            unfold spin_mutex_guard_deref_mut_back_itree; rw [wpWith_pure]; imodintro; iexact HΦ
          · iexact Hpool_u
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        irevert Hpost; unfold spinMutexGuardDerefMutHiBackWpSpec spinMutexUnsyncSpec
        iintro ⟨⟨%v_dt, %hrv, HΦ, Hown_dt, HInv, #Hinb_dt, Hclose⟩, Hpu'⟩
        iapply threadWP_fupd
        imod (loanAddrTok_alloc p_dt) with ⟨%ℓ_ret, #Haddr_ret⟩; imodintro
        let b_ret : MutPlaceBind T GF Eff pc := { innerTy := elemTy, H_in := H_T, place := p_dt, loan := ℓ_ret }
        let retCur : SmgCallBindCursor T GF Eff pc := { mutBinds := fun r => if r == ρ_g then [b_ret] else [] }
        iapply Hcont $$ %rv %cth [] [HΦ Hpu' Hown_dt HInv Hclose Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold smgB3aSigFnSpec
            iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc ctx)
            isplitl [HΦ]; { iexact HΦ }
            isplitl [Hpu']; { iexact Hpu' }
            dsimp only [res_val]; rw [smg_ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
            isplitl [Hown_dt]
            · unfold SmgOwnCallRet
              have hpop_ret : smgPopCallMutBind false retCur ρ_g = (some b_ret, ({ mutBinds := fun _ => [] } : SmgCallBindCursor T GF Eff pc)) := by
                unfold smgPopCallMutBind retCur; simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                congr 2; funext r; split <;> simp_all
              have h_mut_bor : (SymTy.ref ρ_g elemTy .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
              have hne_er : (ρ_g == .erased) = false := beq_false_of_ne hne_g
              let x_el_ref : ctx.carrier (.ref ρ_g elemTy .Mut) :=
                cast (ctx.carrier_ref ρ_g elemTy .Mut).symm (cast hcar_el.symm (cast hHi_T x))
              have hx_el_heq : HEq x_ret x_el_ref := by
                dsimp only [x_ret, x_el_ref]
                exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq hcar_el.symm _)).symm
              have hpop_val : smgPopCallValBindsVal ctx opaqueSpec γt false info.sig.output x_ret retCur =
                  (true, ({ mutBinds := fun _ => [] } : SmgCallBindCursor T GF Eff pc)) := by
                have h1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
                    smgPopCallValBindsVal ctx opaqueSpec γt false τ₁ v₁ retCur =
                    smgPopCallValBindsVal ctx opaqueSpec γt false τ₂ v₂ retCur := by
                  intro τ₁ τ₂ h v₁ v₂ he; subst h; cases he; rfl
                rw [h1 _ _ hsigOut x_ret x_el_ref hx_el_heq]
                rw [smgPopCallValBindsVal.eq_def]; dsimp only
                simp only [h_mut_bor, hne_er, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, helem_nb, hpop_ret]
              have hcore_eq : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
                  smgOwnCallValCore env ctx bridge opaqueSpec γt false τ₁ v₁ rv (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)) retCur =
                  smgOwnCallValCore env ctx bridge opaqueSpec γt false τ₂ v₂ rv (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)) retCur := by
                intro τ₁ τ₂ h v₁ v₂ he; subst h; cases he; rfl
              iexists (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)); rw [hpop_val]; isplitr
              · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
              · rw [hcore_eq _ _ hsigOut x_ret x_el_ref hx_el_heq]
                rw [smgOwnCallValCore.eq_def]; dsimp only
                simp only [h_mut_bor, hne_er, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, helem_nb, hpop_ret]
                split
                · rename_i hn; rw [hres_T] at hn; cases hn
                · rename_i H' h'; rw [hres_T] at h'; cases h'
                  iexists v_dt, x; isplitr
                  · ipureintro; refine ⟨hrv, rfl, hal_m, rfl, helem_nb, rfl, ?_⟩
                    apply (hbr_T _ x).mpr; dsimp only [x_el_ref]
                    exact eq_of_heq (((cast_heq hcar_el _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq hcar_el.symm _))))).symm
                  isplitr; · iexact Haddr_ret
                  isplitl [Hown_dt]; · iexact Hown_dt
                  rw [placeInboundsFor_sized_spinMutex_T H_T cfg.hT_lay]
                  isplitr; · { ipureintro; exact sm_dt_sizedPlaceAddrBounds cfg p_mtx hb_mtx hfit_dt }; iexact Hinb_dt
            have hMain_g :
                (b_gd.loan ↦addr b_gd.place) ∗ PlaceInboundsForTy T gcfg.guardTy b_gd.place ∗ Inv x ∗
                  (∀ (x_new : H_T.HiTy) (v_dt_new : LLBCVal) (Ψ_hi : SpinMutexGuardVal H_T.HiTy → IProp GF),
                    H_T.ownHiPlace γt p_dt x_new v_dt_new -∗ Inv x_new -∗
                    wpWith (MSpecs γt) ⊤ TermPost (ITree.ITree.ret (SpinMutexGuardVal.setVal ⟨a_id.mutexId, x⟩ x_new)) Ψ_hi -∗
                    |={⊤}=> live_place_pts T pc.env b_gd.place (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
                      spinMutexGuardRel cfg Inv γt_canon γt q a_id u p_mtx x_new (.Tuple [.Ptr p_mtx.ptr]) ∗
                      Ψ_hi (SpinMutexGuardVal.setVal ⟨a_id.mutexId, x⟩ x_new)) ⊢@{IProp GF}
                  SmgMainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur
                    ({} : DagWirePreds T GF Eff pc ctx) γt ρ_g cl_raw := by
              iintro ⟨#Haddr_gd', #Hinb_gd_ty', HInv, Hclose⟩
              unfold SmgMainBackClosureSpec
              iintro %TermPost' %a_in %Ψ_back Hpool_b Hmain_in Hwp_b
              have hret_mut : retCur.mutBinds ρ_g = [b_ret] := by simp [retCur]
              have hdir_in : (info.sig.output.directMutSlotTysAt ρ_g).length = 1 := by
                rw [hsigOut, SymTy.directMutSlotTysAt.eq_def]; simp
              have hproj_in : (info.sig.output.projMutSlotTysAt ρ_g).length = 0 := by
                rw [hsigOut, SymTy.projMutSlotTysAt.eq_def]; rfl
              have hnest_in : (if info.sig.nestedInnerRegions.contains ρ_g then info.sig.output.nestedMutInnerSlotsAt ρ_g else []).length = 0 := by
                rw [hno_ni]; rfl
              have hporig_in : info.sig.output.projMutOrigAdtTysAt ρ_g = [] := by
                rw [hsigOut, SymTy.projMutOrigAdtTysAt.eq_def]
              have hnorig_in : (if info.sig.nestedInnerRegions.contains ρ_g then info.sig.output.nestedMutOrigInnerTysAt ρ_g else []) = [] := by
                rw [hno_ni]; rfl
              have hdir_out : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ_g)).length = 1 := by
                simp only [hsigIn, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [SymTy.directMutSlotTysAt.eq_def]; simp
              have hproj_out : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ_g)).length = 0 := by
                simp only [hsigIn, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [SymTy.projMutSlotTysAt.eq_def]; simp
              have hnest_out : (if info.sig.nestedInnerRegions.contains ρ_g then info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ_g) else []).length = 0 := by
                rw [hno_ni]; rfl
              have hporig_out : info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt ρ_g) = [] := by
                simp only [hsigIn, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [SymTy.projMutOrigAdtTysAt.eq_def]
              have hnorig_out : (if info.sig.nestedInnerRegions.contains ρ_g then info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ_g) else []) = [] := by
                rw [hno_ni]; rfl
              let a_el : ctx.carrier elemTy := cast (by
                have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem elemTy)
                rw [hmi_eq]; simp [rightProdType]; exact hc) a_in
              have hu_in :
                  OwnMainSlotTuple env ctx bridge (smgToOwnOpaqueSpec opaqueSpec) γt ρ_g
                    (info.sig.output.directMutSlotTysAt ρ_g).length (info.sig.output.projMutSlotTysAt ρ_g).length
                    (if info.sig.nestedInnerRegions.contains ρ_g then info.sig.output.nestedMutInnerSlotsAt ρ_g else []).length
                    (info.sig.output.projMutOrigAdtTysAt ρ_g)
                    (if info.sig.nestedInnerRegions.contains ρ_g then info.sig.output.nestedMutOrigInnerTysAt ρ_g else [])
                    (retCur.mutBinds ρ_g) (retCur.projMutBinds ρ_g) (retCur.nestedMutBinds ρ_g) []
                    (({} : DagWirePreds T GF Eff pc ctx).mainInWire ρ_g)
                    (unpackRightProd ctx (mainInSlotTysAt info ρ_g) a_in) ⊢@{IProp GF}
                    OwnMutBindPlace env ctx bridge γt b_ret elemTy.eraseSlotTy (cast (by rw [hmi_eq]; rfl) a_in)
                      (fun _ => []) (fun _ _ _ _ => iprop(emp)) (smgToOwnOpaqueSpec opaqueSpec) := by
                rw [hret_mut, show retCur.projMutBinds ρ_g = [] from rfl, show retCur.nestedMutBinds ρ_g = [] from rfl,
                  sm_unpackRightProd_singleton ctx hmi_eq a_in]
                exact smg_ownMainSlotTuple_direct_singleton_mp env ctx bridge (smgToOwnOpaqueSpec opaqueSpec) γt ρ_g
                  _ _ _ _ _ hdir_in hproj_in hnest_in hporig_in hnorig_in b_ret elemTy.eraseSlotTy _ _
              icases hu_in $$ Hmain_in with Hpl_el
              have hown_el_in :
                  OwnMutBindPlace env ctx bridge γt b_ret elemTy.eraseSlotTy (cast (by rw [hmi_eq]; rfl) a_in)
                    (fun _ => []) (fun _ _ _ _ => iprop(emp)) (smgToOwnOpaqueSpec opaqueSpec) ⊢@{IProp GF}
                    ∃ (v_dt_new : LLBCVal) (x_new : H_T.HiTy),
                      ⌜cast hHi_T x_new = cast hcar_el a_el⌝ ∗ H_T.ownHiPlace γt p_dt x_new v_dt_new := by
                unfold OwnMutBindPlace; split
                · rename_i H' h'; change env.resolve? elemTy = some H' at h'; rw [hres_T] at h'; cases h'
                  have he_el : elemTy.eraseSlotTy.eraseSlotTy = b_ret.innerTy.eraseSlotTy := sm_eraseSlotTy_idem elemTy
                  rw [dite_eq_left he_el]; iintro ⟨%v_dt_new, %x_new, %⟨_, hrel_new⟩, _, Hown_new, _⟩
                  have hx_new_eq : cast hHi_T x_new = cast hcar_el a_el := (hbr_T _ x_new).mp (by
                    have ha_eq : cast (ctx.carrier_eq_of_eraseSlotTy_eq he_el) (cast (by rw [hmi_eq]; rfl) a_in) = a_el := by
                      dsimp only [a_el]; apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                    rw [← ha_eq]; exact hrel_new)
                  iexists v_dt_new, x_new; isplitr; · { ipureintro; exact hx_new_eq }; iexact Hown_new
                · rename_i hn; change env.resolve? elemTy = none at hn; rw [hres_T] at hn; cases hn
              icases hown_el_in $$ Hpl_el with ⟨%v_dt_new, %x_new, %hx_new_eq, Hown_new⟩
              ihave HInv_new := hInv_emp x_new
              let a_out : rightProdType ((mainOutSlotTysAt info ρ_g).map ctx.carrier) :=
                cast (by
                  have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem guardSymTy)
                  rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_gd).symm)
                  (SpinMutexGuardVal.setVal ⟨a_id.mutexId, cast hHi_T x⟩ (cast hHi_T x_new))
              have hcl_eq : cl_raw a_in =
                  (Pure.pure (SpinMutexGuardVal.setVal ⟨a_id.mutexId, cast hHi_T x⟩ (cast hHi_T x_new)) >>= fun g_new =>
                    Pure.pure (cast (by
                      have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem guardSymTy)
                      rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_gd).symm) g_new)) := by
                dsimp only [cl_raw]
                have hx_v : cast (by have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem elemTy); rw [hmi_eq]; simp [rightProdType]; exact hc.trans hcar_el) a_in =
                    cast hHi_T x_new := by
                  rw [hx_new_eq]; dsimp only [a_el]; apply eq_of_heq
                  exact (cast_heq _ _).trans ((cast_heq hcar_el _).trans (cast_heq _ _)).symm
                rw [hx_v]
              irevert Hwp_b; rw [hcl_eq, wpWith_bind_eq, wpWith_pure]; iintro Hwp_b
              imod Hwp_b with Hwp_b'; irevert Hwp_b'; rw [wpWith_pure]; iintro Hwp_b; imod Hwp_b with HΨ_b
              let Ψ_hi : SpinMutexGuardVal H_T.HiTy → IProp GF := fun g_hi =>
                Ψ_back (cast (by
                  have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem guardSymTy)
                  rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_gd).symm)
                  (⟨g_hi.mutexId, cast hHi_T g_hi.val⟩ : SpinMutexGuardVal Val))
              have hΨ_eq : Ψ_hi (SpinMutexGuardVal.setVal ⟨a_id.mutexId, x⟩ x_new) = Ψ_back a_out := by
                dsimp only [Ψ_hi, a_out]; rfl
              imod Hclose $$ %x_new %v_dt_new %Ψ_hi Hown_new HInv_new [HΨ_b] with ⟨Hgd_pts', Hgd_rel', HΨ_b'⟩
              · rw [wpWith_ret]; imodintro; rw [hΨ_eq]; iexact HΨ_b
              irevert HΨ_b'; rw [hΨ_eq]; iintro HΨ_b'
              irevert Hgd_pts'; rw [← smg_liveOwnedPointeePts_of_sized gcfg.hguard_lay, ← hty_in]; iintro Hgd_pts'
              have he_gd : guardSymTy.eraseSlotTy.eraseSlotTy = b_gd.innerTy.eraseSlotTy := by
                rw [hb_eq]; exact sm_eraseSlotTy_idem guardSymTy
              let a_slot_out : ctx.carrier guardSymTy.eraseSlotTy := cast (by rw [hmo_eq]; rfl) a_out
              let a_gd_out : ctx.carrier guardSymTy :=
                cast (congrArg ctx.carrier hb_eq) (cast (ctx.carrier_eq_of_eraseSlotTy_eq he_gd) a_slot_out)
              have ha_gd_out_eq : cast hcar_gd a_gd_out = ⟨a_id.mutexId, cast hHi_T x_new⟩ := by
                change cast hcar_gd a_gd_out = SpinMutexGuardVal.setVal ⟨a_id.mutexId, cast hHi_T x⟩ (cast hHi_T x_new)
                dsimp only [a_gd_out, a_slot_out, a_out]; apply eq_of_heq
                exact (cast_heq hcar_gd _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))))
              let P_op_out : IProp GF :=
                iprop(∃ (q' : Qp) (p_m' : MrPlace) (a' : SpinMutexId) (u' : LLBCVal) (x' : H_T.HiTy),
                  ⌜(⟨a_id.mutexId, cast hHi_T x_new⟩ : SpinMutexGuardVal Val) = ⟨a'.mutexId, cast hHi_T x'⟩ ∧
                    SizedPlaceAddrBounds T p_m' cfg.head.headSizeAndAlign.1 cfg.head.align ∧
                    (.Tuple [.Ptr p_mtx.ptr] : MrValue) = .Tuple [.Ptr p_m'.ptr] ∧
                    b_gd.ty_mr = gcfg.guardTy⌝ ∗
                  iprop(emp) ∗
                  spinMutexGuardRel cfg Inv γt_canon γt q' a' u' p_m' x' (.Tuple [.Ptr p_mtx.ptr]))
              let cur_op_out : CallBindCursor T GF Eff pc := smgCallBindCursorMergeToOwn {} (smgCallBindCursorOfOwn {})
              have hpop_out_none :
                  (if ρ_a != .erased then smgPopCallShrBind (smgCallBindCursorOfOwn ({} : CallBindCursor T GF Eff pc)) ρ_a
                   else (none, smgCallBindCursorOfOwn {})) = (none, smgCallBindCursorOfOwn {}) := by split <;> rfl
              have hop_out :
                  (smgToOwnOpaqueSpec opaqueSpec).ownAdt? ctx γt guardId [ρ_a] [elemTy] [] guardTrs a_gd_out
                      (.Tuple [.Ptr p_mtx.ptr]) b_gd.ty_mr {} = some (P_op_out, cur_op_out) := by
                simp only [smgToOwnOpaqueSpec, opaqueSpec, spinMutexOpaqueHooks, ↓reduceDIte,
                  Bool.false_eq_true, ↓reduceIte, cast_eq, hdec_gd, ha_gd_out_eq, hpop_out_none,
                  smgOptShrBindMatchesMtx, Option.map, smgGuardRelOpt]; rfl
              have hmain_out_intro :
                  (b_gd.loan ↦addr b_gd.place) ∗ liveOwnedPointeePts pc b_gd.place (.Tuple [.Ptr p_mtx.ptr]) b_gd.ty_mr ∗
                    PlaceInboundsForTy T b_gd.ty_mr b_gd.place ∗
                    spinMutexGuardRel cfg Inv γt_canon γt q a_id u p_mtx x_new (.Tuple [.Ptr p_mtx.ptr]) ⊢@{IProp GF}
                    OwnMainSlotTuple env ctx bridge (smgToOwnOpaqueSpec opaqueSpec) γt ρ_g
                      (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ_g)).length
                      (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ_g)).length
                      (if info.sig.nestedInnerRegions.contains ρ_g then info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ_g) else []).length
                      (info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt ρ_g))
                      (if info.sig.nestedInnerRegions.contains ρ_g then info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ_g) else [])
                      (binds.mutBinds ρ_g) (binds.projMutBinds ρ_g) (binds.nestedMutBinds ρ_g) []
                      (({} : DagWirePreds T GF Eff pc ctx).mainOutWire ρ_g)
                      (unpackRightProd ctx (mainOutSlotTysAt info ρ_g) a_out)
                      (fun r => binds.shrBinds r ++ retCur.shrBinds r)
                      ({} : DagWirePreds T GF Eff pc ctx).nestedInTicket := by
                rw [hmut_eq, hproj_eq, hnest_eq, sm_unpackRightProd_singleton ctx hmo_eq a_out]
                refine .trans ?_ (sm_ownMainSlotTuple_direct_singleton_mpr env ctx bridge
                  (smgToOwnOpaqueSpec opaqueSpec) γt ρ_g _ _ _ _ _ hdir_out hproj_out hnest_out hporig_out hnorig_out
                  b_gd guardSymTy.eraseSlotTy a_slot_out (({} : DagWirePreds T GF Eff pc ctx).mainOutWire ρ_g)
                  (fun r => binds.shrBinds r ++ retCur.shrBinds r) ({} : DagWirePreds T GF Eff pc ctx).nestedInTicket)
                iintro ⟨#Ha, Hp, #Hi, Hrel⟩
                iapply (smg_ownMutBindPlace_adt_opaque_intro env ctx bridge γt b_gd
                  guardId [ρ_a] [elemTy] [] guardTrs guardSymTy.eraseSlotTy a_slot_out
                  (fun r => binds.shrBinds r ++ retCur.shrBinds r) ({} : DagWirePreds T GF Eff pc ctx).nestedInTicket
                  (smgToOwnOpaqueSpec opaqueSpec) hb_eq hgd_bor hnone_gd he_gd hal_gd
                  (.Tuple [.Ptr p_mtx.ptr]) P_op_out cur_op_out hop_out)
                isplitr; · iexact Ha
                isplitl [Hp]; · iexact Hp
                isplitr; · iexact Hi
                dsimp only [P_op_out]; iexists q, p_mtx, a_id, u, x_new
                isplitr; · { ipureintro; exact ⟨rfl, hb_mtx, rfl, hty_in⟩ }
                isplitr; · itrivial
                iexact Hrel
              ihave Hout_gd := hmain_out_intro $$ [Hgd_pts' Hgd_rel']
              · isplitr; · { iexact Haddr_gd' }; isplitl [Hgd_pts']; · { iexact Hgd_pts' }
                isplitr; · { rw [hty_in]; iexact Hinb_gd_ty' }; iexact Hgd_rel'
              imodintro; iexists a_out
              isplitl [Hpool_b]; { iexact Hpool_b }
              isplitl [Hout_gd]; { iexact Hout_gd }
              iexact HΨ_b'
            have h_inp_mut : ∀ r, smgOwnOpaqueShrAdtInputs ctx opaqueSpec binds γt r = iprop(emp) := fun r => by
              unfold smgOwnOpaqueShrAdtInputs; split
              · rename_i heq; rw [hsigIn] at heq; cases heq
              · rfl
            isplitl [HInv Hclose]
            · cases hShape with
              | oneReg hact hdag =>
                rw [smg_backTupleSpec_single env ctx bridge opaqueSpec MSpecs TermPost binds retCur ({} : DagWirePreds T GF Eff pc ctx) γt hdag hno_ni bk]
                have h_bk_cast :
                    cast (by unfold BackClosureTuple; rw [hdag]; dsimp only [List.map, rightProdType, BackRegionClosure]; simp only [hno_ni, Bool.false_eq_true, ↓reduceIte]) bk =
                      cl_raw := by
                  dsimp only [bk, smgMkDerefMutBackTuple]; rw [cast_cast, cast_eq]
                rw [h_bk_cast]; iapply hMain_g
                isplitr; · { iexact Haddr_gd }
                isplitr; · { rw [← hty_in]; iexact Hinb_gd_ty }
                iframe HInv Hclose
              | twoReg hne_a hne_ag hact hdag hni_a hpi_a hpo_a hmi_a hmo_a hn_out_a hn_out_orig_a hn_in_a hn_in_orig_a =>
                have hbk2 :
                    SmgBackTupleSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur ({} : DagWirePreds T GF Eff pc ctx) γt bk =
                      iprop((PipeBackClosureSpec env ctx bridge (smgToOwnOpaqueSpec opaqueSpec) MSpecs TermPost
                          (smgBindsToOwn binds) (smgCallBindCursorMergeToOwn {} retCur) ({} : DagWirePreds T GF Eff pc ctx) γt ρ_a
                          (fun a_in => pure (cast (by rw [hpi_a, hpo_a]) a_in)) ∗
                        MainBackClosureSpec env ctx bridge (smgToOwnOpaqueSpec opaqueSpec) MSpecs TermPost
                          (smgBindsToOwn binds) (smgCallBindCursorMergeToOwn {} retCur) ({} : DagWirePreds T GF Eff pc ctx) γt ρ_a
                          (fun a_in => pure (cast (by rw [hmi_a, hmo_a]) a_in))) ∗
                        SmgMainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur
                          ({} : DagWirePreds T GF Eff pc ctx) γt ρ_g cl_raw) := by
                  unfold SmgBackTupleSpec; dsimp only [bk, smgMkDerefMutBackTuple]
                  have h1 : ∀ (regs : List RegionVar) (h : regs = [ρ_a, ρ_g])
                      (br_a : BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ρ_a ctx.adtMap)
                      (br_g : BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ρ_g ctx.adtMap),
                      SmgBackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur ({} : DagWirePreds T GF Eff pc ctx) γt regs
                        (cast (by rw [h]; rfl) (br_a, br_g)) =
                      iprop(SmgBackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur ({} : DagWirePreds T GF Eff pc ctx) γt [ρ_a] br_a ∗
                        SmgBackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur ({} : DagWirePreds T GF Eff pc ctx) γt [ρ_g] br_g) := by
                    intro regs h br_a br_g; subst h; rw [cast_eq, SmgBackTupleSpecAux.eq_def]
                  rw [h1 info.outlivesDagOrder hdag _ _]
                  rw [SmgBackTupleSpecAux.eq_def, SmgBackTupleSpecAux.eq_def]; dsimp only
                  simp only [hni_a, hno_ni, Bool.false_eq_true, ↓reduceDIte, cast_cast, cast_eq]
                rw [hbk2]
                isplitr [HInv Hclose]
                · isplitr
                  · unfold PipeBackClosureSpec
                    iintro %TermPost' %a_in %Ψ_pipe Hpool_p _ _ Hwp_p
                    irevert Hwp_p; dsimp only; rw [wpWith_pure]; iintro Hwp_p
                    imod Hwp_p with HΨ_p; imodintro
                    let a_out_p : rightProdType ((pipeOutSlotTysAt info ρ_a).map ctx.carrier) := cast (by rw [hpi_a, hpo_a]) a_in
                    iexists a_out_p
                    isplitl [Hpool_p]; · iexact Hpool_p
                    isplitr [HΨ_p]
                    · rw [hn_out_orig_a, hn_out_a, List.take_zero]
                      dsimp only [smgCallBindCursorMergeToOwn]
                      simp only [OwnPipeOutNestedSlots]; itrivial
                    isplitr [HΨ_p]
                    · rw [hn_out_a, List.drop_zero, sm_unpackRightProd_singleton ctx hpo_a a_out_p]
                      iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; itrivial
                    · iexact HΨ_p
                  · unfold MainBackClosureSpec
                    iintro %TermPost' %a_in %Ψ_m Hpool_m _ Hwp_m
                    irevert Hwp_m; dsimp only; rw [wpWith_pure]; iintro Hwp_m
                    imod Hwp_m with HΨ_m; imodintro
                    let a_out_m : rightProdType ((mainOutSlotTysAt info ρ_a).map ctx.carrier) := cast (by rw [hmi_a, hmo_a]) a_in
                    have hmut_a : binds.mutBinds ρ_a = [] := by
                      have h0 := (hrem ρ_a).1
                      unfold smgPopCallMutBind SmgCallBinds.toCursor at hpop; dsimp only at hpop
                      cases hlist : binds.mutBinds ρ_g <;> rw [hlist] at hpop <;> cases hpop
                      simp only [beq_false_of_ne hne_ag, Bool.false_eq_true, ↓reduceIte] at h0; exact h0
                    have hproj_a : binds.projMutBinds ρ_a = [] := by
                      have h0 := (hrem ρ_a).2.2.2.2
                      unfold smgPopCallMutBind SmgCallBinds.toCursor at hpop; dsimp only at hpop
                      cases hlist : binds.mutBinds ρ_g <;> rw [hlist] at hpop <;> cases hpop; exact h0
                    have hnest_a : binds.nestedMutBinds ρ_a = [] := by
                      have h0 := (hrem ρ_a).2.1
                      unfold smgPopCallMutBind SmgCallBinds.toCursor at hpop; dsimp only at hpop
                      cases hlist : binds.mutBinds ρ_g <;> rw [hlist] at hpop <;> cases hpop; exact h0
                    have hd0_a : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ_a)).length = 0 := by
                      simp only [hsigIn, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                      rw [SymTy.directMutSlotTysAt.eq_def]; simp [beq_false_of_ne hne_ag.symm]
                    have hp0_a : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ_a)).length = 0 := by
                      simp only [hsigIn, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                      rw [SymTy.projMutSlotTysAt.eq_def]; simp
                    have hpo0_a : info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt ρ_a) = [] := by
                      simp only [hsigIn, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                      rw [SymTy.projMutOrigAdtTysAt.eq_def]
                    iexists a_out_m
                    isplitl [Hpool_m]; · iexact Hpool_m
                    isplitr [HΨ_m]
                    · unfold OwnMainSlotTuple
                      dsimp only [smgBindsToOwn]
                      rw [hd0_a, hp0_a, hpo0_a, hni_a]
                      simp only [↓reduceIte, hn_in_a, hn_in_orig_a, hmut_a, hproj_a, hnest_a,
                        sm_unpackRightProd_singleton ctx hmo_a a_out_m, List.take_zero, List.drop_zero,
                        List.take_succ_cons, List.drop_succ_cons, OwnMutBindSlotsExact, OwnProjAdtSlotsExact]
                      isplitr; · itrivial
                      isplitr; · itrivial
                      isplitr
                      · have he_a : (SymTy.adt guardId [ρ_a] [elemTy] [] guardTrs).eraseSlotTy.eraseSlotTy =
                            (SymTy.adt guardId [ρ_a] [elemTy] [] guardTrs).eraseSlotTy := sm_eraseSlotTy_idem _
                        simp only [OwnNestedMutSlotsExact, he_a, ↓reduceDIte]
                        rw [ownNestedMutVal.eq_def]; dsimp only
                        simp only [smgToOwnOpaqueSpec, opaqueSpec, spinMutexOpaqueHooks, beq_self_eq_true,
                          Bool.true_or, List.isEmpty_nil, Bool.and_self, ↓reduceIte, OwnNestedMutSlotsExact]
                        isplitr <;> itrivial
                      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                    · iexact HΨ_m
                · iapply hMain_g
                  isplitr; · { iexact Haddr_gd }
                  isplitr; · { rw [← hty_in]; iexact Hinb_gd_ty }
                  iframe HInv Hclose
            · unfold SmgShrReturnWands
              cases hShape with
              | oneReg hact _ =>
                rw [hact]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                iintro Hpool_s _; rw [hshr_eq, hcomp_eq, h_inp_mut ρ_g]; imodintro
                isplitl [Hpool_s]; { iexact Hpool_s }
                isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
                isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
                itrivial
              | twoReg _ hne_ag hact _ _ _ _ _ _ _ _ _ _ =>
                have hshr_a : binds.shrBinds ρ_a = [] := by
                  have h0 := (hrem ρ_a).2.2.1
                  unfold smgPopCallMutBind SmgCallBinds.toCursor at hpop; dsimp only at hpop
                  cases hlist : binds.mutBinds ρ_g <;> rw [hlist] at hpop <;> cases hpop; exact h0
                have hcomp_a : binds.compoundShrBinds ρ_a = [] := by
                  have h0 := (hrem ρ_a).2.2.2.1
                  unfold smgPopCallMutBind SmgCallBinds.toCursor at hpop; dsimp only at hpop
                  cases hlist : binds.mutBinds ρ_g <;> rw [hlist] at hpop <;> cases hpop; exact h0
                rw [hact, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_singleton.to_eq]
                isplitr
                · iintro Hpool_s _; rw [hshr_a, hcomp_a, h_inp_mut ρ_a]; imodintro
                  isplitl [Hpool_s]; { iexact Hpool_s }
                  isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
                  isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
                  itrivial
                · iintro Hpool_s _; rw [hshr_eq, hcomp_eq, h_inp_mut ρ_g]; imodintro
                  isplitl [Hpool_s]; { iexact Hpool_s }
                  isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
                  isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
                  itrivial
          · iexact Hpool'
private noncomputable def spinMutexGuardDerefMutPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat} {guardTrs : List SymTraitRef}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ_g ρ_a : RegionVar) (elemTy : SymTy) (guardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs) .Mut])
    (hsigOut : info.sig.output = .ref ρ_g elemTy .Mut) (hmut_true : info.sig.hasNonStaticMutSignature = true)
    (hShape : SmgDerefMutRegShape info ρ_a ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs))
    (hno_ni : info.sig.nestedInnerRegions.contains ρ_g = false)
    (hmi_eq : mainInSlotTysAt info ρ_g = [elemTy.eraseSlotTy])
    (hmo_eq : mainOutSlotTysAt info ρ_g = [(SymTy.adt guardId [ρ_a] [elemTy] [] guardTrs).eraseSlotTy])
    (hgd_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt guardId [ρ_a] [elemTy] [] guardTrs) adtMap 64 =
        SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tc cv lay d param =>
    let guardSymTy := SymTy.adt guardId [ρ_a] [elemTy] [] guardTrs
    let El := evalHiCarrier krate fd tc cv d elemTy adtMap 64
    let g : SpinMutexGuardVal El := cast (hgd_car tc cv lay d)
      (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType, sm_evalHiCarrier_ref_adt]) param)
    let it_raw : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (evalHiCarrier krate fd tc cv d info.sig.output adtMap 64 × BackClosureTuple Eff krate fd tc cv d info adtMap) :=
      (@spin_mutex_guard_deref_mut_back_itree Eff El g >>= fun (x_old, k_gd) =>
        let cl : BackSlotClosure Eff krate fd tc cv d (mainInSlotTysAt info ρ_g) (mainOutSlotTysAt info ρ_g) adtMap :=
          fun a_in =>
            let x_new : El := cast (by
              have hc := sm_evalHiCarrier_eraseSlotTy_eq krate fd tc cv lay d adtMap elemTy
              rw [hmi_eq]; simp [rightProdType]; exact hc) a_in
            (k_gd x_new >>= fun g_new =>
              pure (cast (by
                have hc := sm_evalHiCarrier_eraseSlotTy_eq krate fd tc cv lay d adtMap guardSymTy
                rw [hmo_eq]; simp [rightProdType]; exact (hc.trans (hgd_car tc cv lay d)).symm) g_new))
        pure (cast (by rw [hsigOut, sm_evalHiCarrier_ref_adt]) x_old,
          smgMkDerefMutBackTuple tc cv d adtMap hShape hno_ni cl))
    cast (by simp only [ReturnAndBackTuple, hinf]; rw [hmut_true]; rfl) it_raw
omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem smg_guard_deref_mut_itree_cast {El Val O_l O_r B_l B_r A_l A_r C_l C_r R : Type}
    (hEl : El = Val) (hO : O_l = O_r) (hB : B_l = B_r)
    (hR_l : _root_.ITree.ITree (termE ⊕ₑ Eff) (O_l × B_l) = R)
    (hR_r : _root_.ITree.ITree (termE ⊕ₑ Eff) (O_r × B_r) = R)
    (g_l : SpinMutexGuardVal El) (g_r : SpinMutexGuardVal Val) (hg : HEq g_l g_r)
    (ho_l : El = O_l) (ho_r : Val = O_r)
    (hA : A_l = A_r) (hC : C_l = C_r)
    (hi_l : A_l = El) (hco_l : SpinMutexGuardVal El = C_l)
    (hi_r : A_r = Val) (hco_r : SpinMutexGuardVal Val = C_r)
    (mkBk_l : (A_l → _root_.ITree.ITree (termE ⊕ₑ Eff) C_l) → B_l)
    (mkBk_r : (A_r → _root_.ITree.ITree (termE ⊕ₑ Eff) C_r) → B_r)
    (hmk : ∀ cl_l cl_r, HEq cl_l cl_r → HEq (mkBk_l cl_l) (mkBk_r cl_r)) :
    cast hR_l (@spin_mutex_guard_deref_mut_back_itree Eff El g_l >>= fun (x_old, k_gd) =>
      pure (cast ho_l x_old, mkBk_l (fun a_in => k_gd (cast hi_l a_in) >>= fun g_new => pure (cast hco_l g_new)))) =
    cast hR_r (@spin_mutex_guard_deref_mut_back_itree Eff Val g_r >>= fun (x_old, k_gd) =>
      pure (cast ho_r x_old, mkBk_r (fun a_in => k_gd (cast hi_r a_in) >>= fun g_new => pure (cast hco_r g_new)))) := by
  subst hEl; subst hO; subst hB; subst hA; subst hC; cases hg
  have h1 : ∀ k : El → _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal El),
      mkBk_l (fun a_in => k (cast hi_l a_in) >>= fun g_new => pure (cast hco_l g_new)) =
      mkBk_r (fun a_in => k (cast hi_r a_in) >>= fun g_new => pure (cast hco_r g_new)) := by
    intro k; exact eq_of_heq (hmk _ _ (by subst hi_l; subst hco_l; rfl))
  have h_ho : ho_l = ho_r := Subsingleton.elim _ _
  have h_hR : hR_l = hR_r := Subsingleton.elim _ _
  rw [h_ho, h_hR]; simp only [h1]
omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem smgMkDerefMutBackTuple_heq
    {krate : Crate} {fd : FunDecl} {tc : Fin fd.generics.numTypes → Type}
    {cv : Fin fd.generics.numConsts → Int} {lay : Fin fd.generics.numTypes → RustLayout}
    {d : TraitDictTuple Eff krate fd tc cv lay} {am₁ am₂ : AdtCarrierMap}
    {info : InferredSigSlots} {ρ_a ρ_g : RegionVar} {guardSymTy : SymTy}
    {hShape : SmgDerefMutRegShape info ρ_a ρ_g guardSymTy}
    {hno_ni : info.sig.nestedInnerRegions.contains ρ_g = false}
    (ham : am₁ = am₂)
    {cl₁ : BackSlotClosure Eff krate fd tc cv d (mainInSlotTysAt info ρ_g) (mainOutSlotTysAt info ρ_g) am₁}
    {cl₂ : BackSlotClosure Eff krate fd tc cv d (mainInSlotTysAt info ρ_g) (mainOutSlotTysAt info ρ_g) am₂}
    (hcl : HEq cl₁ cl₂) :
    HEq (smgMkDerefMutBackTuple tc cv d am₁ hShape hno_ni cl₁)
        (smgMkDerefMutBackTuple tc cv d am₂ hShape hno_ni cl₂) := by
  subst ham; cases hcl; rfl
/-- Polymorphic consuming-`wpWith` lifting of `spinMutexGuardDerefMutAuthSpec` into `smgB3aPolyFnSpec` (`[P1-1]`, `[P1-2]`). -/
theorem spinMutexGuardDerefMut_postB3a_poly_wp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {guardTrs : List SymTraitRef}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ_g ρ_a : RegionVar) (hne_g : ρ_g ≠ .erased) (elemTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs) .Mut])
    (hsigOut : info.sig.output = .ref ρ_g elemTy .Mut) (hmut_true : info.sig.hasNonStaticMutSignature = true)
    (hShape : SmgDerefMutRegShape info ρ_a ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs))
    (hno_ni : info.sig.nestedInnerRegions.contains ρ_g = false)
    (hmi_eq : mainInSlotTysAt info ρ_g = [elemTy.eraseSlotTy])
    (hmo_eq : mainOutSlotTysAt info ρ_g = [(SymTy.adt guardId [ρ_a] [elemTy] [] guardTrs).eraseSlotTy])
    (helem_nb : elemTy.hasBorrows = false) (hadt : hvalid.ctx.adtMap = adtMap)
    (hgd_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt guardId [ρ_a] [elemTy] [] guardTrs) adtMap 64 =
        SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64))
    {Val : Type} (hcar_el : hvalid.ctx.carrier elemTy = Val)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? elemTy = some H_T)
    (cfg : SpinMutexLayoutCfg T pc H_T) (dtBr : SpinMutexDtPlaceBridge cfg)
    (gcfg : SpinMutexGuardLayoutCfg T cfg) (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (Inv : H_T.HiTy → IProp GF) (hInv_emp : ∀ y : H_T.HiTy, ⊢@{IProp GF} Inv y)
    (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) (hHi_T : H_T.HiTy = Val)
    (hbr_T : ∀ (a_l1 : hvalid.ctx.carrier elemTy) (a_hi : H_T.HiTy),
      hvalid.bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (decodeGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx2.carrier (.adt guardId rs ts cs trs) → Option (SpinMutexGuardVal Val))
    (decodeOptGuard? : ∀ {k2 : Crate} {fd2 : FunDecl} (ctx2 : PolyTyCtx Eff k2 fd2)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx2.carrier (.adt optGuardId rs ts cs trs) → Option (Option (SpinMutexGuardVal Val)))
    (hdec_gd : ∀ (a_gd : hvalid.ctx.carrier (.adt guardId [ρ_a] [elemTy] [] guardTrs)),
      decodeGuard? hvalid.ctx [ρ_a] [elemTy] [] guardTrs a_gd =
        some (cast (by unfold PolyTyCtx.carrier; rw [hadt, hgd_car]; exact congrArg SpinMutexGuardVal ((congrFun (smg_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el)) a_gd))
    (binds : SmgCallBinds T GF Eff pc hvalid.ctx info) (func : Function) :
    let guardSymTy := SymTy.adt guardId [ρ_a] [elemTy] [] guardTrs
    let opaqueSpec := spinMutexOpaqueHooks cfg gcfg ocfg Inv γt_canon mtxSem br hHi_T guardId optGuardId decodeGuard? decodeOptGuard? false
    (∀ (gdPt : PointeeInfo) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
        (_ : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T) ∧
          p_gd.aligned = true ∧ p_gd.ptr.metadata = none ∧
          p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧
          SizedPlaceAddrBounds T p_mtx cfg.head.headSizeAndAlign.1 cfg.head.align),
      lfn_wp pc TermPost func (spinMutexGuardDerefMutAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (smgB3aPolyFnSpec MSpecs TermPost hvalid info hinf (.ref ρ_g guardSymTy .Mut) hsigIn
          (spinMutexGuardDerefMutPolyITreeModel info hinf ρ_g ρ_a elemTy guardId hsigIn hsigOut hmut_true hShape hno_ni hmi_eq hmo_eq hgd_car)
          binds hadt opaqueSpec) := by
  intro guardSymTy opaqueSpec
  have hEl : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64 = Val :=
    (congrFun (smg_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el
  have hcar_gd : hvalid.ctx.carrier guardSymTy = SpinMutexGuardVal Val := by
    unfold PolyTyCtx.carrier; rw [hadt, hgd_car]; exact congrArg SpinMutexGuardVal hEl
  have hSig := spinMutexGuardDerefMut_postB3a_sig_wp hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost
    info ρ_g ρ_a hne_g elemTy guardId optGuardId hsigIn hsigOut hmut_true hShape hno_ni hmi_eq hmo_eq
    helem_nb hcar_el hcar_gd hres_T cfg dtBr gcfg ocfg Inv hInv_emp γt_canon mtxSem br hHi_T hbr_T hfit_dt
    decodeGuard? decodeOptGuard? hdec_gd binds func
  refine hSig.trans ?_
  have h_it_fn :
      (fun a_args =>
        cast (sm_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
          (spinMutexGuardDerefMutPolyITreeModel info hinf ρ_g ρ_a elemTy guardId hsigIn hsigOut hmut_true hShape hno_ni hmi_eq hmo_eq hgd_car
            hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
            (cast (sm_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) =
      (fun a_args =>
        let g : SpinMutexGuardVal Val := cast hcar_gd (cast (hvalid.ctx.carrier_ref ρ_g guardSymTy .Mut) (cast (by rw [hsigIn]; rfl) a_args))
        let it_raw : _root_.ITree.ITree (termE ⊕ₑ Eff)
            (hvalid.ctx.carrier info.sig.output × BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap) :=
          (@spin_mutex_guard_deref_mut_back_itree Eff Val g >>= fun (x_old, k_gd) =>
            let x_ret : hvalid.ctx.carrier info.sig.output := cast (by rw [hsigOut, hvalid.ctx.carrier_ref, hcar_el]) x_old
            let cl : BackSlotClosure Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                (mainInSlotTysAt info ρ_g) (mainOutSlotTysAt info ρ_g) hvalid.ctx.adtMap :=
              fun a_in =>
                let x_new : Val := cast (by
                  have hc := hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem elemTy)
                  rw [hmi_eq]; simp [rightProdType]; exact hc.trans hcar_el) a_in
                (k_gd x_new >>= fun g_new =>
                  pure (cast (by
                    have hc := hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem guardSymTy)
                    rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_gd).symm) g_new))
            pure (x_ret, smgMkDerefMutBackTuple hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts hvalid.ctx.adtMap hShape hno_ni cl))
        cast (by rw [hmut_true]; rfl) it_raw) := by
    funext a_args; unfold spinMutexGuardDerefMutPolyITreeModel; dsimp only
    rw [cast_cast]
    have hO : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info.sig.output adtMap 64 =
        hvalid.ctx.carrier info.sig.output := by unfold PolyTyCtx.carrier; rw [hadt]
    have hB : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info adtMap =
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by rw [hadt]
    have hA : rightProdType ((mainInSlotTysAt info ρ_g).map (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts · adtMap 64)) =
        rightProdType ((mainInSlotTysAt info ρ_g).map hvalid.ctx.carrier) := by unfold PolyTyCtx.carrier; rw [hadt]
    have hC : rightProdType ((mainOutSlotTysAt info ρ_g).map (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts · adtMap 64)) =
        rightProdType ((mainOutSlotTysAt info ρ_g).map hvalid.ctx.carrier) := by unfold PolyTyCtx.carrier; rw [hadt]
    refine smg_guard_deref_mut_itree_cast hEl hO hB _ _ _ _
      (((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).trans
        ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).symm)
      _ _ hA hC _ _ _ _
      (smgMkDerefMutBackTuple hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hShape hno_ni)
      (smgMkDerefMutBackTuple hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts hvalid.ctx.adtMap hShape hno_ni)
      (fun _ _ hcl => smgMkDerefMutBackTuple_heq hadt.symm hcl)
  unfold smgB3aPolyFnSpec; rw [← h_it_fn]
/-- Package `<SpinMutexGuard<'a, T> as DerefMut>::deref_mut` polymorphically (`[P1-1]`, `[P1-2]`) as a post-`B3a`
    consuming-`wpWith` `SmgExternFunSpec` with 5-arg guarded `hResolved` (1-region or 2-region `[ρ_a, ρ_g]`). -/
noncomputable def mkSpinMutexGuardDerefMutPostB3aExternSpec
    {guardTrs : List SymTraitRef}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ_g ρ_a : RegionVar) (hne_g : ρ_g ≠ .erased) (elemTy mtxTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs) .Mut])
    (hsigOut : info.sig.output = .ref ρ_g elemTy .Mut) (hmut_true : info.sig.hasNonStaticMutSignature = true)
    (hShape : SmgDerefMutRegShape info ρ_a ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs))
    (hno_ni : info.sig.nestedInnerRegions.contains ρ_g = false)
    (hmi_eq : mainInSlotTysAt info ρ_g = [elemTy.eraseSlotTy])
    (hmo_eq : mainOutSlotTysAt info ρ_g = [(SymTy.adt guardId [ρ_a] [elemTy] [] guardTrs).eraseSlotTy])
    (helem_nb : elemTy.hasBorrows = false)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hgd_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt guardId [ρ_a] [elemTy] [] guardTrs) adtMap 64 =
        SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64))
    (opaqueSpec : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    (hCore : sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function) (rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt),
        ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
          pc.env.prog.functions.get fnName = some mfn ∧
          hvalid.env.resolve? elemTy = some rw.H_T ∧
          hvalid.env.resolve? mtxTy = some rw.H_mtx⌝ -∗
        ∀ (gdPt : PointeeInfo) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : rw.H_T.HiTy)
          (_ : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T) ∧
            p_gd.aligned = true ∧ p_gd.ptr.metadata = none ∧
            p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧
            SizedPlaceAddrBounds T p_mtx rw.cfg.head.headSizeAndAlign.1 rw.cfg.head.align),
          lfn_wp pc TermPost mfn (spinMutexGuardDerefMutAuthSpec rw.cfg rw.gcfg rw.Inv rw.γt_canon rw.mtxSem rw.br gdPt q p_gd p_mtx a u x))
    (hResolved : ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
      tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some mfn →
      Σ' rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt,
        (∀ y : rw.H_T.HiTy, ⊢@{IProp GF} rw.Inv y) ∧
        opaqueSpec = spinMutexOpaqueHooks rw.cfg rw.gcfg rw.ocfg rw.Inv rw.γt_canon rw.mtxSem rw.br rw.hHi_T guardId optGuardId rw.decodeGuard? rw.decodeOptGuard? false ∧
        ∀ (a_gd : hvalid.ctx.carrier (.adt guardId [ρ_a] [elemTy] [] guardTrs)),
          rw.decodeGuard? hvalid.ctx [ρ_a] [elemTy] [] guardTrs a_gd =
            some (cast (by unfold PolyTyCtx.carrier; rw [hadt, hgd_car]; exact congrArg SpinMutexGuardVal ((congrFun (smg_carrier_adtMap_eq hvalid hadt) elemTy).trans rw.hcar_el)) a_gd)) :
    SmgExternFunSpec T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv opaqueSpec where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel; l1Env := l1Env
  info := info; hinf := hinf; τ₀ := .ref ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs) .Mut; h_in := hsigIn
  fModel := spinMutexGuardDerefMutPolyITreeModel info hinf ρ_g ρ_a elemTy guardId hsigIn hsigOut hmut_true hShape hno_ni hmi_eq hmo_eq hgd_car
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨rw, hInv_emp, hop, hdec_gd⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    rw [hop]
    iapply (spinMutexGuardDerefMut_postB3a_poly_wp MSpecs TermPost hvalid info hinf ρ_g ρ_a hne_g elemTy guardId optGuardId
      hsigIn hsigOut hmut_true hShape hno_ni hmi_eq hmo_eq helem_nb hadt hgd_car rw.hcar_el rw.hres_T rw.cfg rw.dtBr rw.gcfg rw.ocfg
      rw.Inv hInv_emp rw.γt_canon rw.mtxSem rw.br rw.hHi_T rw.hbr_T rw.hfit_dt rw.decodeGuard? rw.decodeOptGuard? hdec_gd binds mfn)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · { iexact Hsglob }; iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn, rw.hres_T, rw.hres_mtx⟩

end SpinMutexGuardDerefMutSection

/-! ## Section 5: `<SpinMutexGuard<'a, T> as Drop>::drop` & `SpinMutexGuard` `drop_glue` (`dropGlueFnSpec`) -/

section SpinMutexGuardDropSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff pc}
/-- `PlaceMetaOkFor` / non-null / aligned wrapper around `spinMutexGuardDropGlueWpSpec`
    matching `OwnStateSpecs.dropGlueFnSpec` preconditions. -/
noncomputable def spinMutexGuardDropGlueMetaSpec (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff' : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff'] (MSpecs : MagicSpecs GF Eff') (TermPost : TerminationInfo → IProp GF)
    (mk : PointerMetaKind) (Φ : Unit → IProp GF) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr p_gd.ptr, .Ptr (.Raw mk))] ∧
        PlaceMetaOkFor mk p_gd ∧ mk = .None ∧ p_gd.aligned = true ∧ p_gd.ptr.thin_pointer.addr ≠ 0⌝ ∗
      live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      live_place_inbounds T p_gd (Target.ptrSize T) ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗
      wpWith MSpecs ⊤ TermPost (spin_mutex_guard_drop_itree (Eff := Eff') ⟨a.mutexId, x⟩) Φ))
    (fun γt rv => iprop(⌜rv = unitValue⌝ ∗
      live_place_pts_uninit T pc.env p_gd (.own 1) gcfg.guardTy ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ Φ ()))
theorem spinMutexGuardDropGlue_meta_lfn_wp (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff' : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff'] (MSpecs : MagicSpecs GF Eff') (TermPost : TerminationInfo → IProp GF)
    (func : Function) (mk : PointerMetaKind) (Φ : Unit → IProp GF)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) :
    (⌜p_gd.aligned = true ∧ p_gd.ptr.metadata = none ∧ p_gd.ptr.thin_pointer.addr ≠ 0⌝ -∗
      lfn_wp pc TermPost func (spinMutexGuardDropGlueWpSpec cfg gcfg Inv γt_canon mtxSem br MSpecs TermPost Φ q p_gd p_mtx a u x)) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexGuardDropGlueMetaSpec cfg gcfg Inv γt_canon mtxSem br MSpecs TermPost mk Φ q p_gd p_mtx a u x) := by
  iintro Hcore
  unfold lfn_wp live_fn_wp
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold spinMutexGuardDropGlueMetaSpec at Hpre; iunfold spinMutexUnsyncSpec at Hpre
  icases Hpre with ⟨⟨%⟨hargs, hmeta, hmk, hal, hnz⟩, Hpts, #Hinb, Hgd, Hwp⟩, Hpu⟩
  subst hmk
  have hgd_meta : p_gd.ptr.metadata = none := (placeMetaOkFor_none_iff p_gd).mp hmeta
  iapply Hcore $$ [] %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpts Hgd Hwp Hpu Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact ⟨hal, hgd_meta, hnz⟩
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold spinMutexGuardDropGlueWpSpec spinMutexUnsyncSpec
      isplitl [Hpts Hgd Hwp]; { isplitr; { ipureintro; exact hargs }; isplitl [Hpts]; { iexact Hpts }; isplitr; { iexact Hinb }; iframe Hgd Hwp }
      iexact Hpu
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iapply Hcont $$ %rv %cth [] [Hpost Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · irevert Hpost; dsimp only [spinMutexGuardDropGlueWpSpec, spinMutexGuardDropGlueMetaSpec, spinMutexUnsyncSpec]
        iintro Hpost; iexact Hpost
      · iexact Hpool'
/-- Compatibility witness linking a `HiTyRel T GF Eff pc` for `SpinMutexGuard<'a, H_T.HiTy>`
    to `spinMutexGuardRel`, `gcfg.guardTy`, and `spin_mutex_guard_drop_itree` for `dropGlueFnSpec`. -/
structure SpinMutexGuardDropHiCompat (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    [SpinMutexE H_T.HiTy -< Eff] (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (H_gd : HiTyRel T GF Eff pc) : Type 2 where
  hHi_gd    : H_gd.HiTy = SpinMutexGuardVal H_T.HiTy
  hTy_gd    : H_gd.semInterp.resolvedTy.ty = gcfg.guardTy
  hDrop_gd  : ∀ g : H_gd.HiTy, H_gd.dropItree g = spin_mutex_guard_drop_itree (Eff := Eff) (cast hHi_gd g)
  hDeinit_gd : ∀ p_gd : MrPlace, live_place_pts_uninit T pc.env p_gd (.own 1) gcfg.guardTy ⊢@{IProp GF} H_gd.deinitPlace p_gd
  hOwn_gd   : ∀ (γt : LLBCThreadId) (p_gd : MrPlace) (g : H_gd.HiTy) (v_gd : LLBCVal),
    H_gd.ownHiPlace γt p_gd g v_gd ⊢@{IProp GF}
      ∃ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal),
        ⌜(cast hHi_gd g).mutexId = a.mutexId⌝ ∗
        live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
        spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx (cast hHi_gd g).val (.Tuple [.Ptr p_mtx.ptr])
/-- Lift `spinMutexGuardDropGlueMetaSpec` directly into `OwnStateSpecs.dropGlueFnSpec`. -/
theorem spinMutexGuardDropGlue_dropGlueFnSpec_of_compat (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    [SpinMutexE H_T.HiTy -< Eff] (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {H_gd : HiTyRel T GF Eff pc} (hc : SpinMutexGuardDropHiCompat cfg gcfg Inv γt_canon mtxSem br H_gd)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_gd : MrPlace) (g_hi : H_gd.HiTy) (Ψ : Unit → IProp GF) :
    (∀ (γt_call : LLBCThreadId) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy),
      lfn_wp pc TermPost func (spinMutexGuardDropGlueMetaSpec cfg gcfg Inv γt_canon mtxSem br (MSpecs γt_call) TermPost .None Ψ q p_gd p_mtx a u x)) ⊢@{IProp GF}
      lfn_wp pc TermPost func (dropGlueFnSpec pc MSpecs TermPost H_gd .None p_gd g_hi Ψ) := by
  have hlay_gd : H_gd.semInterp.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    rw [hc.hTy_gd, gcfg.hguard_lay]
  iintro Hcore
  unfold lfn_wp live_fn_wp
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold dropGlueFnSpec at Hpre
  icases Hpre with ⟨%v_gd, %⟨hargs, hmeta, hal, hnz⟩, Hown, #Hinb_raw, Hpu, Hwp⟩
  icases (PlaceInboundsFor_sized_live hlay_gd) $$ Hinb_raw with #Hinb
  icases (hc.hOwn_gd γt p_gd g_hi v_gd) $$ Hown with ⟨%q, %p_mtx, %a_id, %u, %ha_eq, Hgd_pts, Hgd_rel⟩
  let x_val := (cast hc.hHi_gd g_hi).val
  have hg_eq : (⟨a_id.mutexId, x_val⟩ : SpinMutexGuardVal H_T.HiTy) = cast hc.hHi_gd g_hi := by
    dsimp only [x_val]; cases hgv : cast hc.hHi_gd g_hi
    rw [hgv] at ha_eq; dsimp only at ha_eq; rw [ha_eq]
  irevert Hwp; rw [hc.hDrop_gd g_hi, ← hg_eq]; iintro Hwp
  ihave Hmeta := Hcore $$ %γt %q %p_mtx %a_id %u %x_val
  iapply Hmeta $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hgd_pts Hgd_rel Hwp Hpu Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold spinMutexGuardDropGlueMetaSpec spinMutexUnsyncSpec
      isplitl [Hgd_pts Hgd_rel Hwp]
      · isplitr; · ipureintro; exact ⟨hargs, hmeta, rfl, hal, hnz⟩
        isplitl [Hgd_pts]; · iexact Hgd_pts
        isplitr; · iexact Hinb
        iframe Hgd_rel Hwp
      · iexact Hpu
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold spinMutexGuardDropGlueMetaSpec at Hpost; iunfold spinMutexUnsyncSpec at Hpost
    icases Hpost with ⟨⟨%hrv, Hun_gd, _Hshr, HΨ⟩, Hpu'⟩
    iapply Hcont $$ %rv %cth [] [Hun_gd Hpu' HΨ Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · unfold dropGlueFnSpec; isplitr; · ipureintro; exact hrv
        isplitl [Hun_gd]; · iapply hc.hDeinit_gd; iexact Hun_gd
        iframe Hpu' HΨ
      · iexact Hpool'
/-- End-to-end `CrateFnSpecsCharon`-ready `dropGlueFnSpec` verification for `SpinMutexGuard<'a, T>` `drop_glue`
    at arbitrary `Inv` and arbitrary `q : Qp`. -/
theorem spinMutexGuardDropGlue_crate_lfn_wp (hwide : Target.WidePtrWf T)
    {tbl : MonoTables} {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate}
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    [SpinMutexE H_T.HiTy -< Eff] (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {H_gd : HiTyRel T GF Eff pc} (hc : SpinMutexGuardDropHiCompat cfg gcfg Inv γt_canon mtxSem br H_gd)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (ms : ∀ γt, SpinMutexMagicSub GF Eff H_T.HiTy (MSpecs γt))
    (TermPost : TerminationInfo → IProp GF) (func dropFn : Function) (dropName : FnName) (gdPt : PointeeInfo)
    (ret a0 t_ref t_u d0 : LocalName) (b0 b1 : BbName) (u1 : Option BbName) (b1_stmts : List MiniRust.Statement)
    (hgd_pt_lay : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (hgd_pt_inh : gdPt.inhabited = true)
    (hsz_inb_ptr : SpecInt.inBounds (Target.ptrSize T).bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_ref ≠ ret ∧ t_ref ≠ a0 ∧ t_u ≠ ret ∧ t_u ≠ a0 ∧ t_u ≠ t_ref)
    (hfret : func.locals.get ret = some MiniRust.unitTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Raw .None)))
    (hfref : func.locals.get t_ref = some (.Ptr (.Ref .Mutable gdPt))) (hfu : func.locals.get t_u = some MiniRust.unitTy)
    (hcompat_ref : checkAbiCompatibility (.Ptr (.Ref .Mutable gdPt)) (.Ptr (.Ref .Mutable gdPt)) = .ret true)
    (hcompat_u : checkAbiCompatibility MiniRust.unitTy MiniRust.unitTy = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_ref, .StorageLive t_u,
        .Assign (.Local t_ref) (.AddrOf (.Deref (.Load (.Local a0)) gcfg.guardTy) (.Ref .Mutable gdPt))],
      .Call (.Constant (.FnPointer dropName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_ref)] (.Local t_u) (some b1) u1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts ++ [MiniRust.Statement.StorageDead t_u, MiniRust.Statement.StorageDead t_ref, MiniRust.Statement.Assign (.Local ret) (.Tuple [] MiniRust.unitTy)], .Return, .Regular⟩)
    (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_u) false])
    (dropPtr : ThinPointer (BasicProvenance Unit))
    (hDropPtr : pc.env.fn_ptrs.get dropName = some dropPtr) (hDropFrom : (pc.env.fnFromPtr (.Ptr (dropPtr.widen none))).run = .ret (.ok dropFn))
    (hDropWf : Function.Wf T dropFn pc.env.prog) (hDropLoc : dropFn.localsValidSize T = true) (hDropConv : func.calling_convention = dropFn.calling_convention)
    (hDropRet : dropFn.locals.get dropFn.ret = some MiniRust.unitTy) (hDropArgs : dropFn.args = [d0]) (hDropA0 : dropFn.locals.get d0 = some (.Ptr (.Ref .Mutable gdPt)))
    (p_gd : MrPlace) (g_hi : H_gd.HiTy) (Ψ : Unit → IProp GF)
    (hDropSpec : ∀ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy),
      ⊢@{IProp GF} lfn_spec pc TermPost dropFn (spinMutexGuardDropAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x)) :
    □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_wp pc TermPost func (dropGlueFnSpec pc MSpecs TermPost H_gd .None p_gd g_hi Ψ) := by
  iintro #_
  iapply (spinMutexGuardDropGlue_dropGlueFnSpec_of_compat cfg gcfg Inv γt_canon mtxSem br hc MSpecs TermPost func p_gd g_hi Ψ)
  iintro %γt_call %q %p_mtx %a %u %x
  iapply (spinMutexGuardDropGlue_meta_lfn_wp cfg gcfg Inv γt_canon mtxSem br (MSpecs γt_call) TermPost func .None Ψ q p_gd p_mtx a u x)
  iintro ⟨%hgd_al, %hgd_meta, %hgd_nz⟩
  iapply (spinMutexGuardDropGlue_wp_lfn_wp hwide cfg gcfg Inv γt_canon mtxSem br (MSpecs γt_call) (ms γt_call) TermPost
    func dropFn dropName gdPt ret a0 t_ref t_u d0 b0 b1 u1 b1_stmts Ψ q p_gd p_mtx a u x
    hgd_pt_lay hgd_pt_inh hgd_al hgd_meta hgd_nz hsz_inb_ptr hwf hargs hret hstart hdist hfret hfa0 hfref hfu
    hcompat_ref hcompat_u hbb0 hbb1 hb1 dropPtr hDropPtr hDropFrom hDropWf hDropLoc hDropConv hDropRet hDropArgs hDropA0
    (hDropSpec q p_mtx a u x))

end SpinMutexGuardDropSection

end Aeneas.Stdlib
