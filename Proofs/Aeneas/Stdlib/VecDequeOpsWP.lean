/-
  Wave-6A Shared AoC Standard Library Specifications: Verify-Once `VecDeque<T, Global>` Operations
  (`Aeneas.Stdlib.VecDequeOpsWP`, `M85b`, Part 2).

  Builds on `Proofs.Aeneas.Stdlib.VecDequeHiRel` (`M85b`, Part 1), `CoreNumAndCmpWP`, and
  `SliceAndIterOpsWP` to verify once and package crate-parametric `ITree`, `wpWith`/`wp`,
  `ExternFunCharon` (compatible by `rfl` with both `mkCrateAdtCarrierMap` `EnumCarrier [Unit, α]`
  and `_root_.Option α`), `core::mem::swap::<VecDeque<...>>` readiness, AoC pure `List` / marble-zipper
  lemmas (`Aoc2024Day18` `bfs` & `Aoc2018Day09` `play`), and `dropGlueFnSpec` / `CrateDropGlueEntry`
  certificates for all 8 `alloc::collections::vec_deque::VecDeque` items:

  1. `VecDeque::new() -> VecDeque<T, Global>` (`[]`)
  2. `VecDeque::with_capacity(cap: usize) -> VecDeque<T, Global>` (`[]` under `vecWithCapSafeBound`)
  3. `VecDeque::is_empty(&self) -> bool` (`xs.isEmpty`)
  4. `VecDeque::push_front(&mut self, x: T)` (`x :: xs` under `vecPushSafeBound`)
  5. `VecDeque::push_back(&mut self, x: T)` (`xs ++ [x]` under `vecPushSafeBound`)
  6. `VecDeque::pop_front(&mut self) -> Option<T>` (`(none, [])` / `(some x, rest)`)
  7. `VecDeque::pop_back(&mut self) -> Option<T>` (`match xs.reverse ...` = `(xs.getLast?, xs.dropLast)`)
  8. `<VecDeque<T, A> as Destruct>::DropGlue` (`vecDequeDropGlueSpec`, `dropGlueFnSpec_of_vecDequeDropGlueSpec`,
     `vecDequeDropGlue_pureDrop_crate_lfn_wp`, `vecDequeDropGlue_elemLoop_crate_lfn_wp`)
-/
import Proofs.Aeneas.Stdlib.VecDequeHiRel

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

/-! ## Section 0: Reusable 0-Argument By-Value Call Engine & `mkCrateAdtCarrierMap` `EnumCarrier` Adapters -/

section CrateEnumCarrierSimpExtras

@[simp] theorem optionToCrateOption_none {α : Type} :
    optionToCrateOption (none : Option α) = ⟨⟨0, Nat.zero_lt_succ 1⟩, ()⟩ := rfl

@[simp] theorem optionToCrateOption_some {α : Type} (x : α) :
    optionToCrateOption (some x) = ⟨⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩, x⟩ := rfl

end CrateEnumCarrierSimpExtras

section ZeroArgByValCallEngine

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem vdq_wpWith_cast_eq {MSpecs : MagicSpecs GF Eff} {M : CoPset}
    {TermPost : TerminationInfo → IProp GF} {α β : Type}
    (h1 : _root_.ITree.ITree (termE ⊕ₑ Eff) α = _root_.ITree.ITree (termE ⊕ₑ Eff) β)
    (h2 : α = β) (t : _root_.ITree.ITree (termE ⊕ₑ Eff) α) (Ψ : β → IProp GF) :
    wpWith MSpecs M TermPost (cast h1 t) Ψ = wpWith MSpecs M TermPost t (fun a => Ψ (cast h2 a)) := by
  subst h2; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Eliminate `OwnCallArgs` for a 0-argument function (`info.sig.inputs = []`). -/
theorem cnc_ownCallArgs_0_byVal {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) (γt : LLBCThreadId)
    (args : SpecList (MrValue × _root_.MiniRust.Ty)) (hsigIn : info.sig.inputs = []) :
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF} ⌜args = []⌝ := by
  unfold OwnCallArgs
  have hunp : unpackRightProd ctx info.sig.inputs binds.a_args = [] := by
    have h1 : ∀ (ins : List SymTy), ins = [] → ∀ (v : rightProdType (ins.map ctx.carrier)),
        unpackRightProd ctx ins v = [] := by
      rintro _ rfl _; rfl
    exact h1 info.sig.inputs hsigIn binds.a_args
  rw [hunp]; dsimp only
  cases args with
  | nil => iintro _; ipureintro; rfl
  | cons hd tl =>
    have hcore :
        ownCallValListCore env ctx bridge opaqueSpec γt 32 false info.sig.inputs []
          (hd :: tl) binds.toCursor = iprop(⌜False⌝) := by
      rw [hsigIn, ownCallValListCore.eq_def]
    rw [hcore]; iintro ⟨_, %hf⟩; exact False.elim hf

/-- Layer-2 `LFnSpec` for a 0-argument borrow-free constructor `fn() -> Out`
    (reusable across `VecDeque::new`, `BinaryHeap::new`, `HashMap::new`, `BTreeMap::new`). -/
def zeroArgByValLFnSpec {OutL1 : Type}
    (H_out : HiTyRel T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (t_out : _root_.ITree.ITree (termE ⊕ₑ Eff) OutL1)
    (relOut : OutL1 → H_out.HiTy → Prop)
    (Ψ : OutL1 → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = []⌝ ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost t_out Ψ)
  Post γt rv := iprop(
    ∃ (y_l1 : OutL1) (y_hi : H_out.HiTy),
      ⌜relOut y_l1 y_hi⌝ ∗
      H_out.hiOwnVal γt y_hi rv ∗
      NaPool γt (↑unsyncN) ∗
      Ψ y_l1)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
/-- Polymorphic Layer-1 `ITree` model for a 0-argument borrow-free function `fn() -> Out`. -/
noncomputable def zeroArgByValPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (τ_out : SymTy) (hsigOut : info.sig.output = τ_out)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (OutCarrier : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar_out : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts τ_out adtMap 64 =
        OutCarrier tyCarriers constVals layouts dicts)
    (fBody : ∀ tyCarriers constVals layouts dicts,
      _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCarrier tyCarriers constVals layouts dicts)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts _param =>
    cast (by
      simp only [ReturnAndBackTuple, hinf, hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut,
        hcar_out tyCarriers constVals layouts dicts])
      (fBody tyCarriers constVals layouts dicts)

/-- Lift `zeroArgByValLFnSpec` cleanly into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem zeroArgByVal_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (τ_out : SymTy)
    (hsigIn : info.sig.inputs = []) (hsigOut : info.sig.output = τ_out)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (hnb_out : τ_out.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (OutCarrier : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int) (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar_out : ∀ tyCarriers constVals layouts dicts,
      evalHiCarrier krate fd tyCarriers constVals dicts τ_out adtMap 64 =
        OutCarrier tyCarriers constVals layouts dicts)
    (fBody : ∀ tyCarriers constVals layouts dicts,
      _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCarrier tyCarriers constVals layouts dicts))
    {H_out : HiTyRel T GF Eff pc}
    (hres_out : hvalid.env.resolve? τ_out = some H_out)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    let OutT := OutCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
    let hOutEq : hvalid.ctx.carrier τ_out = OutT := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_out _ _ _ _
    (∀ (Ψ : OutT → IProp GF),
      lfn_wp pc TermPost func
        (zeroArgByValLFnSpec H_out MSpecs TermPost
          (fBody hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
          (fun y_l1 y_hi => hvalid.bridge.rel τ_out H_out hres_out (cast hOutEq.symm y_l1) y_hi) Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (zeroArgByValPolyITreeModel info hinf τ_out hsigOut hnoMut OutCarrier hcar_out fBody)
          binds hadt opaqueSpec) := by
  intro OutT hOutEq
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (cnc_ownCallArgs_0_byVal hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      hsigIn) $$ HownArgs with %hargs_eq
  subst hargs_eq
  have hT0 : OutT =
      ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
    dsimp only [OutT]; simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, hcar_out]
  have hT_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
    unfold ReturnAndBackTuple; rw [hinf]; dsimp only
    have hc := congrFun (mem_carrier_adtMap_eq hvalid hadt) info.sig.output
    unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]
  let Ψ_out : OutT → IProp GF := fun y => binds.Ψ (cast (hT0.trans hT_out) y)
  have hwp_eq :
      wpWith (MSpecs γt) ⊤ TermPost
        ((fun a_args =>
          cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (zeroArgByValPolyITreeModel info hinf τ_out hsigOut hnoMut OutCarrier hcar_out fBody
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args) binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost
        (fBody hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts) Ψ_out := by
    dsimp only [zeroArgByValPolyITreeModel]
    rw [vdq_wpWith_cast_eq _ hT_out, vdq_wpWith_cast_eq _ hT0]
    congr 1; funext y; dsimp only [Ψ_out]; rw [cast_cast]
  irevert Hwp; rw [hwp_eq]; iintro Hwp
  ihave Hc := Hcore $$ %Ψ_out
  irevert Hc; try unfold lfn_wp live_fn_wp
  iintro Hc
  iapply Hc $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([] : SpecList (MrValue × _root_.MiniRust.Ty)) %callee_ret_ty
    [] [Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold zeroArgByValLFnSpec
      isplitr; · ipureintro; rfl
      iframe Hpool_u Hwp
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold zeroArgByValLFnSpec at Hpost
    icases Hpost with ⟨%y_l1, %y_hi, %hrel_y, Hown_out, Hpool_u', Hψ⟩
    let res_val := cast (hT0.trans hT_out) y_l1
    iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hown_out Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
        iexists res_val, ({} : CallBindCursor T GF Eff pc), ({} : DagWirePreds T GF Eff pc hvalid.ctx)
        isplitl [Hψ]; · iexact Hψ
        isplitl [Hpool_u']; · iexact Hpool_u'
        rw [cnc_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]; dsimp only
        let a_ret : hvalid.ctx.carrier info.sig.output := cast (by rw [hnoMut]; rfl) res_val
        isplitl [Hown_out]
        · have hret_eq : cast (by rw [hsigOut]) a_ret = cast hOutEq.symm y_l1 := by
            dsimp only [a_ret, res_val]; apply eq_of_heq
            exact (cast_heq _ _).trans ((cast_heq _ _).trans
              ((cast_heq (hT0.trans hT_out) _).trans (cast_heq hOutEq.symm _).symm))
          iapply (cnc_ownCallRet_borrowFree_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info
            a_ret rv τ_out hsigOut hnb_out hres_out y_hi (by rw [hret_eq]; exact hrel_y))
          iexact Hown_out
        · unfold ShrReturnWands; rw [hact]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hpool'

end ZeroArgByValCallEngine

/-! ## Section 1: Layer-1 `ITree` Models, `wpWith` / `wp` Laws, & Shared AoC Logical `List` / Zipper Lemmas -/

section VecDequeLayer1Models

/-- 1. `VecDeque::new() -> VecDeque<T, Global>` (`Aoc2024Day18` `FD[21]`). -/
def vec_deque_new_result {α : Type} : _root_.Aeneas.Std.Result (List α) :=
  .ok []

def vec_deque_new_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (List α) :=
  Pure.pure []

@[simp] theorem vec_deque_new_itree_eq {Eff : _root_.ITree.Effect.{0}} {α : Type} :
    vec_deque_new_itree (Eff := Eff) (α := α) = Pure.pure [] := rfl

/-- Exact `RawVecInner::with_capacity_in` safety bound for `VecDeque::with_capacity(cap)`:
    ZSTs (`lay_T.size == 0`) succeed for all `cap`; non-ZSTs require
    `cap * lay_T.size ≤ (2^63 - 1) - (lay_T.align - 1)`. -/
def vecDequeWithCapSafeBound (lay_T : RustLayout) (cap : Nat) : Bool :=
  if lay_T.size == 0 then
    true
  else
    decide (cap * lay_T.size ≤ (2^63 - 1) - (lay_T.align - 1))

theorem vecDequeWithCapSafeBound_zst {lay_T : RustLayout} (cap : Nat) (hz : lay_T.size = 0) :
    vecDequeWithCapSafeBound lay_T cap = true := by simp [vecDequeWithCapSafeBound, hz]

theorem vecDequeWithCapSafeBound_nonZst {lay_T : RustLayout} (cap : Nat) (hnz : lay_T.size ≠ 0) :
    vecDequeWithCapSafeBound lay_T cap = decide (cap * lay_T.size ≤ (2^63 - 1) - (lay_T.align - 1)) := by
  simp [vecDequeWithCapSafeBound, hnz]

/-- 2. `VecDeque::with_capacity(cap: usize) -> VecDeque<T, Global>` (`Aoc2018Day09` `FD[17]`),
    enforcing the `RawVecInner::with_capacity_in` safety bound `vecDequeWithCapSafeBound`. -/
def vec_deque_with_capacity_result {α : Type} (lay_T : RustLayout) (cap : Usize64) :
    _root_.Aeneas.Std.Result (List α) :=
  if vecDequeWithCapSafeBound lay_T cap.toNat then .ok [] else .fail .panic

def vec_deque_with_capacity_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (lay_T : RustLayout) (cap : Usize64) : _root_.ITree.ITree (termE ⊕ₑ Eff) (List α) :=
  if vecDequeWithCapSafeBound lay_T cap.toNat then Pure.pure [] else _root_.Aeneas.ITree.panic

@[simp] theorem vec_deque_with_capacity_itree_safe {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {lay_T : RustLayout} {cap : Usize64} (hsafe : vecDequeWithCapSafeBound lay_T cap.toNat = true) :
    vec_deque_with_capacity_itree (Eff := Eff) (α := α) lay_T cap = Pure.pure [] := by
  simp [vec_deque_with_capacity_itree, hsafe]

@[simp] theorem vec_deque_with_capacity_itree_overflow {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {lay_T : RustLayout} {cap : Usize64} (hov : vecDequeWithCapSafeBound lay_T cap.toNat = false) :
    vec_deque_with_capacity_itree (Eff := Eff) (α := α) lay_T cap = _root_.Aeneas.ITree.panic := by
  simp [vec_deque_with_capacity_itree, hov]

/-- 3. `VecDeque::is_empty(&self) -> bool` (`Aoc2018Day09` `FD[23]`). -/
def vec_deque_is_empty_result {α : Type} (xs : List α) : _root_.Aeneas.Std.Result Bool :=
  .ok xs.isEmpty

def vec_deque_is_empty_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} (xs : List α) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) Bool :=
  Pure.pure xs.isEmpty

@[simp] theorem vec_deque_is_empty_itree_eq {Eff : _root_.ITree.Effect.{0}} {α : Type} (xs : List α) :
    vec_deque_is_empty_itree (Eff := Eff) xs = Pure.pure xs.isEmpty := rfl

/-- 4. `VecDeque::push_front(&mut self, x: T)` (`Aoc2018Day09` `FD[19]`),
    enforcing the `RawVec` buffer growth bound `vecPushSafeBound lay_T xs.length`. -/
def vec_deque_push_front_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (lay_T : RustLayout) (xs : List α) (x : α) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Unit × List α) :=
  if vecPushSafeBound lay_T xs.length then Pure.pure ((), x :: xs)
  else _root_.Aeneas.ITree.panic

@[simp] theorem vec_deque_push_front_itree_safe {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {lay_T : RustLayout} {xs : List α} (x : α) (hsafe : vecPushSafeBound lay_T xs.length = true) :
    vec_deque_push_front_itree (Eff := Eff) lay_T xs x = Pure.pure ((), x :: xs) := by
  simp [vec_deque_push_front_itree, hsafe]

@[simp] theorem vec_deque_push_front_itree_overflow {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {lay_T : RustLayout} {xs : List α} (x : α) (hov : vecPushSafeBound lay_T xs.length = false) :
    vec_deque_push_front_itree (Eff := Eff) lay_T xs x = _root_.Aeneas.ITree.panic := by
  simp [vec_deque_push_front_itree, hov]

/-- 5. `VecDeque::push_back(&mut self, x: T)` (`Aoc2024Day18` `FD[23]`, `Aoc2018Day09` `FD[31]`). -/
def vec_deque_push_back_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (lay_T : RustLayout) (xs : List α) (x : α) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Unit × List α) :=
  if vecPushSafeBound lay_T xs.length then Pure.pure ((), xs ++ [x])
  else _root_.Aeneas.ITree.panic

@[simp] theorem vec_deque_push_back_itree_safe {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {lay_T : RustLayout} {xs : List α} (x : α) (hsafe : vecPushSafeBound lay_T xs.length = true) :
    vec_deque_push_back_itree (Eff := Eff) lay_T xs x = Pure.pure ((), xs ++ [x]) := by
  simp [vec_deque_push_back_itree, hsafe]

@[simp] theorem vec_deque_push_back_itree_overflow {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {lay_T : RustLayout} {xs : List α} (x : α) (hov : vecPushSafeBound lay_T xs.length = false) :
    vec_deque_push_back_itree (Eff := Eff) lay_T xs x = _root_.Aeneas.ITree.panic := by
  simp [vec_deque_push_back_itree, hov]

/-- 6. `VecDeque::pop_front(&mut self) -> Option<T>` (`Aoc2024Day18` `FD[24]`, `Aoc2018Day09` `FD[27]`),
    matching `aoc-verify`'s `AocStd.VecDeque.pop_front`. -/
def vec_deque_pop_front_pure {α : Type} (xs : List α) : Option α × List α :=
  match xs with
  | [] => (none, [])
  | x :: rest => (some x, rest)

@[simp] theorem vec_deque_pop_front_pure_nil {α : Type} :
    vec_deque_pop_front_pure ([] : List α) = (none, []) := rfl

@[simp] theorem vec_deque_pop_front_pure_cons {α : Type} (x : α) (rest : List α) :
    vec_deque_pop_front_pure (x :: rest) = (some x, rest) := rfl

theorem vec_deque_pop_front_pure_eq_head?_tail {α : Type} (xs : List α) :
    vec_deque_pop_front_pure xs = (xs.head?, xs.tail) := by
  cases xs <;> rfl

def vec_deque_pop_front_result {α : Type} (xs : List α) :
    _root_.Aeneas.Std.Result (Option α × List α) :=
  .ok (vec_deque_pop_front_pure xs)

def vec_deque_pop_front_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} (xs : List α) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Option α × List α) :=
  Pure.pure (vec_deque_pop_front_pure xs)

/-- Carrier-parametric `pop_front` `ITree` model supporting `mkCrateAdtCarrierMap`
    `CrateOptionCarrier α` (`EnumCarrier [Unit, α]`) as well as `_root_.Option α`. -/
def vec_deque_pop_front_carrier_itree {Eff : _root_.ITree.Effect.{0}} {α OptT : Type}
    (ofOpt : Option α → OptT) (xs : List α) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (OptT × List α) :=
  let (o, xs') := vec_deque_pop_front_pure xs
  Pure.pure (ofOpt o, xs')

@[simp] theorem vec_deque_pop_front_itree_nil {Eff : _root_.ITree.Effect.{0}} {α : Type} :
    vec_deque_pop_front_itree (Eff := Eff) ([] : List α) = Pure.pure (none, []) := rfl

@[simp] theorem vec_deque_pop_front_itree_cons {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (x : α) (rest : List α) :
    vec_deque_pop_front_itree (Eff := Eff) (x :: rest) = Pure.pure (some x, rest) := rfl

/-- 7. `VecDeque::pop_back(&mut self) -> Option<T>` (`Aoc2018Day09` `FD[32]`),
    matching `aoc-verify`'s `AocStd.VecDeque.pop_back` (`match xs.reverse ...`) and proved equal
    to `(xs.getLast?, xs.dropLast)`. -/
def vec_deque_pop_back_pure {α : Type} (xs : List α) : Option α × List α :=
  match xs.reverse with
  | [] => (none, [])
  | last :: revRest => (some last, revRest.reverse)

@[simp] theorem vec_deque_pop_back_pure_nil {α : Type} :
    vec_deque_pop_back_pure ([] : List α) = (none, []) := rfl

@[simp] theorem vec_deque_pop_back_pure_append_singleton {α : Type} (init : List α) (last : α) :
    vec_deque_pop_back_pure (init ++ [last]) = (some last, init) := by
  simp [vec_deque_pop_back_pure, List.reverse_append]

private theorem list_exists_snoc_of_ne_nil {α : Type} :
    ∀ {xs : List α}, xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ => by
    obtain ⟨init', last, heq⟩ := list_exists_snoc_of_ne_nil (xs := y :: rest) (by simp)
    exact ⟨x :: init', last, by rw [heq]; rfl⟩

@[simp] theorem vec_deque_pop_back_pure_eq_getLast_dropLast {α : Type} (xs : List α) :
    vec_deque_pop_back_pure xs = (xs.getLast?, xs.dropLast) := by
  by_cases h : xs = []
  · subst h; rfl
  · obtain ⟨init, last, rfl⟩ := list_exists_snoc_of_ne_nil h
    simp

def vec_deque_pop_back_result {α : Type} (xs : List α) :
    _root_.Aeneas.Std.Result (Option α × List α) :=
  .ok (vec_deque_pop_back_pure xs)

def vec_deque_pop_back_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} (xs : List α) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Option α × List α) :=
  Pure.pure (vec_deque_pop_back_pure xs)

/-- Carrier-parametric `pop_back` `ITree` model supporting `mkCrateAdtCarrierMap`
    `CrateOptionCarrier α` (`EnumCarrier [Unit, α]`) as well as `_root_.Option α`. -/
def vec_deque_pop_back_carrier_itree {Eff : _root_.ITree.Effect.{0}} {α OptT : Type}
    (ofOpt : Option α → OptT) (xs : List α) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (OptT × List α) :=
  let (o, xs') := vec_deque_pop_back_pure xs
  Pure.pure (ofOpt o, xs')

@[simp] theorem vec_deque_pop_back_itree_nil {Eff : _root_.ITree.Effect.{0}} {α : Type} :
    vec_deque_pop_back_itree (Eff := Eff) ([] : List α) = Pure.pure (none, []) := rfl

@[simp] theorem vec_deque_pop_back_itree_append_singleton {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (init : List α) (last : α) :
    vec_deque_pop_back_itree (Eff := Eff) (init ++ [last]) = Pure.pure (some last, init) := by
  simp [vec_deque_pop_back_itree]

/-! ### `wpWith` and `wp` Reduction Laws for All 7 Callable `VecDeque` Methods -/

section VecDequeWpLaws

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : _root_.ITree.Effect.{0}}
  {MSpecs : MagicSpecs GF Eff} {M : CoPset} {TermPost : TerminationInfo → IProp GF}

theorem wpWith_vec_deque_new {α : Type} (Φ : List α → IProp GF) :
    Φ [] ⊢@{IProp GF} wpWith MSpecs M TermPost (vec_deque_new_itree (Eff := Eff)) Φ := by
  unfold vec_deque_new_itree; rw [wpWith_pure]; iintro H; imodintro; iexact H

theorem wp_vec_deque_new {α : Type} (Φ : List α → IProp GF) :
    Φ [] ⊢@{IProp GF} wp MSpecs M (vec_deque_new_itree (Eff := Eff)) Φ :=
  wpWith_vec_deque_new Φ

theorem wpWith_vec_deque_with_capacity_safe {α : Type} {lay_T : RustLayout} {cap : Usize64}
    (hsafe : vecDequeWithCapSafeBound lay_T cap.toNat = true) (Φ : List α → IProp GF) :
    Φ [] ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_deque_with_capacity_itree (Eff := Eff) lay_T cap) Φ := by
  rw [vec_deque_with_capacity_itree_safe hsafe, wpWith_pure]; iintro H; imodintro; iexact H

theorem wp_vec_deque_with_capacity_safe {α : Type} {lay_T : RustLayout} {cap : Usize64}
    (hsafe : vecDequeWithCapSafeBound lay_T cap.toNat = true) (Φ : List α → IProp GF) :
    Φ [] ⊢@{IProp GF}
      wp MSpecs M (vec_deque_with_capacity_itree (Eff := Eff) lay_T cap) Φ :=
  wpWith_vec_deque_with_capacity_safe hsafe Φ

theorem wpWith_vec_deque_with_capacity_overflow {α : Type} {lay_T : RustLayout} {cap : Usize64}
    (hov : vecDequeWithCapSafeBound lay_T cap.toNat = false) (Φ : List α → IProp GF) :
    TermPost .Abort ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_deque_with_capacity_itree (Eff := Eff) lay_T cap) Φ := by
  rw [vec_deque_with_capacity_itree_overflow hov]
  unfold _root_.Aeneas.ITree.panic
  rw [wpWith_term_eq]; iintro H; imodintro; iexact H

theorem wpWith_vec_deque_with_capacity {α : Type} (lay_T : RustLayout) (cap : Usize64)
    (Φ : List α → IProp GF) :
    (if vecDequeWithCapSafeBound lay_T cap.toNat then Φ [] else TermPost .Abort) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_deque_with_capacity_itree (Eff := Eff) lay_T cap) Φ := by
  cases h : vecDequeWithCapSafeBound lay_T cap.toNat
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact wpWith_vec_deque_with_capacity_overflow h Φ
  · simp only [↓reduceIte]
    exact wpWith_vec_deque_with_capacity_safe h Φ

theorem wpWith_vec_deque_is_empty {α : Type} (xs : List α) (Φ : Bool → IProp GF) :
    Φ xs.isEmpty ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_deque_is_empty_itree (Eff := Eff) xs) Φ := by
  unfold vec_deque_is_empty_itree; rw [wpWith_pure]; iintro H; imodintro; iexact H

theorem wp_vec_deque_is_empty {α : Type} (xs : List α) (Φ : Bool → IProp GF) :
    Φ xs.isEmpty ⊢@{IProp GF}
      wp MSpecs M (vec_deque_is_empty_itree (Eff := Eff) xs) Φ :=
  wpWith_vec_deque_is_empty xs Φ

theorem wpWith_vec_deque_push_front_safe {α : Type} {lay_T : RustLayout} {xs : List α} (x : α)
    (hsafe : vecPushSafeBound lay_T xs.length = true) (Φ : (Unit × List α) → IProp GF) :
    Φ ((), x :: xs) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_deque_push_front_itree (Eff := Eff) lay_T xs x) Φ := by
  rw [vec_deque_push_front_itree_safe x hsafe, wpWith_pure]; iintro H; imodintro; iexact H

theorem wp_vec_deque_push_front_safe {α : Type} {lay_T : RustLayout} {xs : List α} (x : α)
    (hsafe : vecPushSafeBound lay_T xs.length = true) (Φ : (Unit × List α) → IProp GF) :
    Φ ((), x :: xs) ⊢@{IProp GF}
      wp MSpecs M (vec_deque_push_front_itree (Eff := Eff) lay_T xs x) Φ :=
  wpWith_vec_deque_push_front_safe x hsafe Φ

theorem wpWith_vec_deque_push_front_overflow {α : Type} {lay_T : RustLayout} {xs : List α} (x : α)
    (hov : vecPushSafeBound lay_T xs.length = false) (Φ : (Unit × List α) → IProp GF) :
    TermPost .Abort ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_deque_push_front_itree (Eff := Eff) lay_T xs x) Φ := by
  rw [vec_deque_push_front_itree_overflow x hov]
  unfold _root_.Aeneas.ITree.panic
  rw [wpWith_term_eq]; iintro H; imodintro; iexact H

theorem wpWith_vec_deque_push_front {α : Type} (lay_T : RustLayout) (xs : List α) (x : α)
    (Φ : (Unit × List α) → IProp GF) :
    (if vecPushSafeBound lay_T xs.length then Φ ((), x :: xs) else TermPost .Abort) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_deque_push_front_itree (Eff := Eff) lay_T xs x) Φ := by
  cases h : vecPushSafeBound lay_T xs.length
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact wpWith_vec_deque_push_front_overflow x h Φ
  · simp only [↓reduceIte]
    exact wpWith_vec_deque_push_front_safe x h Φ

theorem wpWith_vec_deque_push_back_safe {α : Type} {lay_T : RustLayout} {xs : List α} (x : α)
    (hsafe : vecPushSafeBound lay_T xs.length = true) (Φ : (Unit × List α) → IProp GF) :
    Φ ((), xs ++ [x]) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_deque_push_back_itree (Eff := Eff) lay_T xs x) Φ := by
  rw [vec_deque_push_back_itree_safe x hsafe, wpWith_pure]; iintro H; imodintro; iexact H

theorem wp_vec_deque_push_back_safe {α : Type} {lay_T : RustLayout} {xs : List α} (x : α)
    (hsafe : vecPushSafeBound lay_T xs.length = true) (Φ : (Unit × List α) → IProp GF) :
    Φ ((), xs ++ [x]) ⊢@{IProp GF}
      wp MSpecs M (vec_deque_push_back_itree (Eff := Eff) lay_T xs x) Φ :=
  wpWith_vec_deque_push_back_safe x hsafe Φ

theorem wpWith_vec_deque_push_back_overflow {α : Type} {lay_T : RustLayout} {xs : List α} (x : α)
    (hov : vecPushSafeBound lay_T xs.length = false) (Φ : (Unit × List α) → IProp GF) :
    TermPost .Abort ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_deque_push_back_itree (Eff := Eff) lay_T xs x) Φ := by
  rw [vec_deque_push_back_itree_overflow x hov]
  unfold _root_.Aeneas.ITree.panic
  rw [wpWith_term_eq]; iintro H; imodintro; iexact H

theorem wpWith_vec_deque_push_back {α : Type} (lay_T : RustLayout) (xs : List α) (x : α)
    (Φ : (Unit × List α) → IProp GF) :
    (if vecPushSafeBound lay_T xs.length then Φ ((), xs ++ [x]) else TermPost .Abort) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_deque_push_back_itree (Eff := Eff) lay_T xs x) Φ := by
  cases h : vecPushSafeBound lay_T xs.length
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact wpWith_vec_deque_push_back_overflow x h Φ
  · simp only [↓reduceIte]
    exact wpWith_vec_deque_push_back_safe x h Φ

theorem wpWith_vec_deque_pop_front {α : Type} (xs : List α)
    (Φ : (Option α × List α) → IProp GF) :
    Φ (vec_deque_pop_front_pure xs) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_deque_pop_front_itree (Eff := Eff) xs) Φ := by
  unfold vec_deque_pop_front_itree; rw [wpWith_pure]; iintro H; imodintro; iexact H

theorem wp_vec_deque_pop_front {α : Type} (xs : List α)
    (Φ : (Option α × List α) → IProp GF) :
    Φ (vec_deque_pop_front_pure xs) ⊢@{IProp GF}
      wp MSpecs M (vec_deque_pop_front_itree (Eff := Eff) xs) Φ :=
  wpWith_vec_deque_pop_front xs Φ

theorem wpWith_vec_deque_pop_front_carrier {α OptT : Type} (ofOpt : Option α → OptT) (xs : List α)
    (Φ : (OptT × List α) → IProp GF) :
    Φ (ofOpt (vec_deque_pop_front_pure xs).1, (vec_deque_pop_front_pure xs).2) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_deque_pop_front_carrier_itree (Eff := Eff) ofOpt xs) Φ := by
  unfold vec_deque_pop_front_carrier_itree; rw [wpWith_pure]; iintro H; imodintro; iexact H

theorem wp_vec_deque_pop_front_carrier {α OptT : Type} (ofOpt : Option α → OptT) (xs : List α)
    (Φ : (OptT × List α) → IProp GF) :
    Φ (ofOpt (vec_deque_pop_front_pure xs).1, (vec_deque_pop_front_pure xs).2) ⊢@{IProp GF}
      wp MSpecs M (vec_deque_pop_front_carrier_itree (Eff := Eff) ofOpt xs) Φ :=
  wpWith_vec_deque_pop_front_carrier ofOpt xs Φ

theorem wpWith_vec_deque_pop_back {α : Type} (xs : List α)
    (Φ : (Option α × List α) → IProp GF) :
    Φ (vec_deque_pop_back_pure xs) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_deque_pop_back_itree (Eff := Eff) xs) Φ := by
  unfold vec_deque_pop_back_itree; rw [wpWith_pure]; iintro H; imodintro; iexact H

theorem wp_vec_deque_pop_back {α : Type} (xs : List α)
    (Φ : (Option α × List α) → IProp GF) :
    Φ (vec_deque_pop_back_pure xs) ⊢@{IProp GF}
      wp MSpecs M (vec_deque_pop_back_itree (Eff := Eff) xs) Φ :=
  wpWith_vec_deque_pop_back xs Φ

theorem wpWith_vec_deque_pop_back_carrier {α OptT : Type} (ofOpt : Option α → OptT) (xs : List α)
    (Φ : (OptT × List α) → IProp GF) :
    Φ (ofOpt (vec_deque_pop_back_pure xs).1, (vec_deque_pop_back_pure xs).2) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_deque_pop_back_carrier_itree (Eff := Eff) ofOpt xs) Φ := by
  unfold vec_deque_pop_back_carrier_itree; rw [wpWith_pure]; iintro H; imodintro; iexact H

theorem wp_vec_deque_pop_back_carrier {α OptT : Type} (ofOpt : Option α → OptT) (xs : List α)
    (Φ : (OptT × List α) → IProp GF) :
    Φ (ofOpt (vec_deque_pop_back_pure xs).1, (vec_deque_pop_back_pure xs).2) ⊢@{IProp GF}
      wp MSpecs M (vec_deque_pop_back_carrier_itree (Eff := Eff) ofOpt xs) Φ :=
  wpWith_vec_deque_pop_back_carrier ofOpt xs Φ

end VecDequeWpLaws

/-! ### Shared AoC Logical `List` & Marble-Zipper Lemmas (`Aoc2024Day18` `bfs` & `Aoc2018Day09` `play`) -/

section AoCQueueAndZipperLemmas

/-- Two-deque circular marble-ring projection (`right` holds current marble at head followed
    clockwise, `left` holds remaining clockwise tail, matching `Aoc2018Day09.Spec.toRing`). -/
def dequeZipperToRing {α : Type} (left right : List α) : List α :=
  right ++ left

/-- Rotate a circular list one step clockwise (head moves to back, matching `Aoc2018Day09.Spec.rotateCW`). -/
def dequeRotateCW {α : Type} : List α → List α
  | [] => []
  | x :: xs => xs ++ [x]

/-- Rotate a circular list one step counter-clockwise (last element moves to front,
    matching `Aoc2018Day09.Spec.rotateCCW`). -/
def dequeRotateCCW {α : Type} (l : List α) : List α :=
  match l.reverse with
  | [] => []
  | x :: xs => x :: xs.reverse

/-- Rotate a circular list `k` steps counter-clockwise (`Aoc2018Day09` 7-step marble removal). -/
def dequeRotateCCWN {α : Type} : Nat → List α → List α
  | 0, l => l
  | k + 1, l => dequeRotateCCWN k (dequeRotateCCW l)

@[simp] theorem dequeRotateCW_nil {α : Type} : dequeRotateCW ([] : List α) = [] := rfl

@[simp] theorem dequeRotateCW_cons {α : Type} (x : α) (xs : List α) :
    dequeRotateCW (x :: xs) = xs ++ [x] := rfl

@[simp] theorem dequeRotateCW_length {α : Type} (l : List α) :
    (dequeRotateCW l).length = l.length := by
  cases l <;> simp [dequeRotateCW]

theorem dequeRotateCW_mem {α : Type} {l : List α} {a : α} :
    a ∈ dequeRotateCW l ↔ a ∈ l := by
  cases l with
  | nil => simp [dequeRotateCW]
  | cons x xs => simp [dequeRotateCW, or_comm]

@[simp] theorem dequeRotateCCW_nil {α : Type} : dequeRotateCCW ([] : List α) = [] := rfl

@[simp] theorem dequeRotateCCW_snoc {α : Type} (init : List α) (last : α) :
    dequeRotateCCW (init ++ [last]) = last :: init := by
  simp [dequeRotateCCW, List.reverse_append]

@[simp] theorem dequeRotateCCW_length {α : Type} (l : List α) :
    (dequeRotateCCW l).length = l.length := by
  by_cases h : l = []
  · subst h; rfl
  · obtain ⟨init, last, rfl⟩ := list_exists_snoc_of_ne_nil h
    simp

theorem dequeRotateCCW_mem {α : Type} {l : List α} {a : α} :
    a ∈ dequeRotateCCW l ↔ a ∈ l := by
  by_cases h : l = []
  · subst h; simp
  · obtain ⟨init, last, rfl⟩ := list_exists_snoc_of_ne_nil h
    simp [or_comm]

@[simp] theorem dequeRotateCCWN_length {α : Type} (k : Nat) (l : List α) :
    (dequeRotateCCWN k l).length = l.length := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => simp [dequeRotateCCWN, ih]

theorem dequeRotateCCWN_mem {α : Type} {k : Nat} {l : List α} {a : α} :
    a ∈ dequeRotateCCWN k l ↔ a ∈ l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => rw [dequeRotateCCWN, ih, dequeRotateCCW_mem]

/-- Pure one-step clockwise two-deque zipper transition (`Aoc2018Day09` `play` clockwise rotation:
    if `right.isEmpty` swap `(left, right)`, then `pop_front` from `right₁`, unwrap, and `push_back`
    onto `left₁`). -/
theorem dequeZipper_cw_step {α : Type} (left right : List α)
    (hlen : 1 ≤ (dequeZipperToRing left right).length) :
    let (left₁, right₁) := if right.isEmpty then (right, left) else (left, right)
    ∃ (x : α) (right₂ : List α),
      vec_deque_pop_front_pure right₁ = (some x, right₂) ∧
      dequeZipperToRing (left₁ ++ [x]) right₂ = dequeRotateCW (dequeZipperToRing left right) := by
  cases right with
  | nil =>
    cases left with
    | nil => simp [dequeZipperToRing] at hlen
    | cons x xs =>
      dsimp only [List.isEmpty_nil, ↓reduceIte]
      exact ⟨x, xs, rfl, by simp [dequeZipperToRing, dequeRotateCW]⟩
  | cons x xs =>
    dsimp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact ⟨x, xs, rfl, by simp [dequeZipperToRing, dequeRotateCW, List.append_assoc]⟩

/-- Pure one-step counter-clockwise two-deque zipper transition (`Aoc2018Day09` `play` 7-step CCW loop:
    if `left.isEmpty` swap `(left, right)`, then `pop_back` from `left₁`, unwrap, and `push_front`
    onto `right₁`). -/
theorem dequeZipper_ccw_step {α : Type} (left right : List α)
    (hlen : 1 ≤ (dequeZipperToRing left right).length) :
    let (left₁, right₁) := if left.isEmpty then (right, left) else (left, right)
    ∃ (x : α) (left₂ : List α),
      vec_deque_pop_back_pure left₁ = (some x, left₂) ∧
      dequeZipperToRing left₂ (x :: right₁) = dequeRotateCCW (dequeZipperToRing left right) ∧
      (x :: right₁) ≠ [] := by
  by_cases hl : left = []
  · subst hl
    have hr_ne : right ≠ [] := by intro hr; subst hr; simp [dequeZipperToRing] at hlen
    obtain ⟨init, last, rfl⟩ := list_exists_snoc_of_ne_nil hr_ne
    dsimp only [List.isEmpty_nil, ↓reduceIte]
    refine ⟨last, init, by simp, ?_, by simp⟩
    simp [dequeZipperToRing]
  · obtain ⟨init, last, rfl⟩ := list_exists_snoc_of_ne_nil hl
    have hne : (init ++ [last]).isEmpty = false := by
      cases init <;> rfl
    rw [hne]
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨last, init, by simp, ?_, by simp⟩
    simp [dequeZipperToRing, ← List.append_assoc]

/-- `Aoc2024Day18` BFS queue `Pairwise` invariant preservation across `VecDeque::push_back`. -/
theorem deque_bfs_pairwise_push_back {α : Type} {R : α → α → Prop} {q : List α} {x : α}
    (hp : q.Pairwise R) (hall : ∀ y ∈ q, R y x) :
    (q ++ [x]).Pairwise R := by
  rw [List.pairwise_append]
  exact ⟨hp, List.pairwise_singleton R x, fun y hy z hz => by
    simp only [List.mem_singleton] at hz; subst hz; exact hall y hy⟩

end AoCQueueAndZipperLemmas

end VecDequeLayer1Models

/-! ## Section 2: Crate-Parametric `ExternFunCharon` Builders for All 7 Callable `VecDeque` Methods -/

section VecDequeExternFunCharonBuilders

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem vdq_hb_bool : (SymTy.scalar .Bool).hasBorrows = false := by
  rw [SymTy.hasBorrows.eq_def]

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem vdq_evalHiCarrier_bool {krate : Crate} {fd : FunDecl} (adtMap : AdtCarrierMap)
    (tyC : Fin fd.generics.numTypes → Type) (cV : Fin fd.generics.numConsts → Int)
    (lay : Fin fd.generics.numTypes → RustLayout)
    (d : TraitDictTuple Eff krate fd tyC cV lay) :
    evalHiCarrier krate fd tyC cV d (.scalar .Bool) adtMap 64 = Bool := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vdq_resolve_bool (env : HiTypeEnv X86_64 GF Eff pc) :
    env.resolve? (.scalar .Bool) = some (boolHiTyRel pc) := by
  dsimp only [HiTypeEnv.resolve?]; rw [resolveSymHiTyRel?_bool]

/-- Shared `ValidHiInst` resolution witness for `VecDeque` methods (`new`, `with_capacity`,
    `is_empty`, `push_front`, `push_back`). -/
structure VecDequeInstResolved
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (deqTy : SymTy) (hnt : 0 < fd.generics.numTypes)
    (hdeq_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d deqTy adtMap = List (tyC ⟨0, hnt⟩))
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) : Type 1 where
  H_T      : HiTyRel X86_64 GF Eff pc
  H_deq    : HiTyRel X86_64 GF Eff pc
  hres_T   : hvalid.env.resolve? (.typeVar 0) = some H_T
  hres_deq : hvalid.env.resolve? deqTy = some H_deq

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem VecDequeInstResolved.h_deq_eq
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {deqTy : SymTy} {hnt : 0 < fd.generics.numTypes}
    {hdeq_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d deqTy adtMap = List (tyC ⟨0, hnt⟩)}
    {hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env}
    {hadt : hvalid.ctx.adtMap = adtMap}
    (_rw : VecDequeInstResolved deqTy hnt hdeq_car hvalid hadt) :
    hvalid.ctx.carrier deqTy = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
  unfold PolyTyCtx.carrier; rw [hadt]; exact hdeq_car _ _ _

/-- `ValidHiInst` resolution witness for mutable `VecDeque` methods (`push_front`, `push_back`),
    adding `SymEraseCompat` for Charon `0.1.341` clause-carrying `VecDeque<T0, Global>` (`Cl = 5`). -/
structure VecDequeMutInstResolved
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (deqTy : SymTy) (hnt : 0 < fd.generics.numTypes)
    (hdeq_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d deqTy adtMap = List (tyC ⟨0, hnt⟩))
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) : Type 1
    extends VecDequeInstResolved deqTy hnt hdeq_car hvalid hadt where
  her_deq : SymEraseCompat hvalid.env hvalid.ctx hvalid.bridge deqTy H_deq

/-- `ValidHiInst` resolution witness for `VecDeque::pop_front` and `VecDeque::pop_back`,
    resolving `deqTy` (`SymEraseCompat`) and `optTy` (`Option<T0>`). -/
structure VecDequePopInstResolved
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (deqTy optTy : SymTy) (hnt : 0 < fd.generics.numTypes)
    (OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hdeq_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d deqTy adtMap = List (tyC ⟨0, hnt⟩))
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = OptCar tyC cV d)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) : Type 1
    extends VecDequeMutInstResolved deqTy hnt hdeq_car hvalid hadt where
  H_opt    : HiTyRel X86_64 GF Eff pc
  hres_opt : hvalid.env.resolve? optTy = some H_opt

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem VecDequePopInstResolved.h_opt_eq
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {deqTy optTy : SymTy} {hnt : 0 < fd.generics.numTypes}
    {OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type}
    {hdeq_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d deqTy adtMap = List (tyC ⟨0, hnt⟩)}
    {hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = OptCar tyC cV d}
    {hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env}
    {hadt : hvalid.ctx.adtMap = adtMap}
    (_rw : VecDequePopInstResolved deqTy optTy hnt OptCar hdeq_car hopt_car hvalid hadt) :
    hvalid.ctx.carrier optTy =
      OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
  unfold PolyTyCtx.carrier; rw [hadt]; exact hopt_car _ _ _

/-- 1. Package `VecDeque::<T0, Global>::new() -> VecDeque<T0, Global>` (`Aoc2024Day18` `FD[21]`)
    as a crate-parametric `ExternFunCharon`. -/
noncomputable def mkVecDequeNewExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (deqTy : SymTy)
    (hsigIn : info.sig.inputs = [])
    (hsigOut : info.sig.output = deqTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [])
    (hnb_deq : deqTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hdeq_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d deqTy adtMap = List (tyC ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecDequeInstResolved deqTy hnt hdeq_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (Ψ : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) → IProp GF),
            lfn_wp pc TermPost mfn
              (zeroArgByValLFnSpec rw.H_deq MSpecs TermPost
                (vec_deque_new_itree (Eff := Eff) (α := hvalid.ctx.tyCarriers ⟨0, hnt⟩))
                (fun ys_l1 ys_hi => hvalid.bridge.rel deqTy rw.H_deq rw.hres_deq
                  (cast rw.h_deq_eq.symm ys_l1) ys_hi)
                Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecDequeInstResolved deqTy hnt hdeq_car hvalid hadt) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := zeroArgByValPolyITreeModel info hinf deqTy hsigOut hnoMut
    (fun tyC _ _ _ => List (tyC ⟨0, hnt⟩))
    (fun tyC cV _lay d => hdeq_car tyC cV d)
    (fun tyC _ _ _ => vec_deque_new_itree (Eff := Eff) (α := tyC ⟨0, hnt⟩))
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (zeroArgByVal_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      deqTy hsigIn hsigOut hnoMut hact hnb_deq hadt
      (fun tyC _ _ _ => List (tyC ⟨0, hnt⟩))
      (fun tyC cV _lay d => hdeq_car tyC cV d)
      (fun tyC _ _ _ => vec_deque_new_itree (Eff := Eff) (α := tyC ⟨0, hnt⟩))
      rw.hres_deq binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-- 2. Package `VecDeque::<T0, Global>::with_capacity(cap: usize) -> VecDeque<T0, Global>`
    (`Aoc2018Day09` `FD[17]`) as a crate-parametric `ExternFunCharon`. -/
noncomputable def mkVecDequeWithCapacityExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (deqTy : SymTy)
    (hsigIn : info.sig.inputs = [.scalar (.Integer (.Unsigned .Usize))])
    (hsigOut : info.sig.output = deqTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [])
    (hnb_deq : deqTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hdeq_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d deqTy adtMap = List (tyC ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecDequeInstResolved deqTy hnt hdeq_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (cap_l1 : Usize64)
            (cap_hi : (x86UScalarHiTyRel (GF := GF) (Eff := Eff) pc .Usize).HiTy)
            (_ : hvalid.bridge.rel (.scalar (.Integer (.Unsigned .Usize)))
              (x86UScalarHiTyRel pc .Usize) (x86_resolve_uint hvalid.env .Usize)
              (cast (sio_carrier_usize_eq hvalid hadt).symm cap_l1) cap_hi)
            (Ψ : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) → IProp GF),
            lfn_wp pc TermPost mfn
              (unaryByValLFnSpec (x86UScalarHiTyRel pc .Usize) rw.H_deq MSpecs TermPost cap_hi
                (vec_deque_with_capacity_itree (Eff := Eff) (hvalid.ctx.layouts ⟨0, hnt⟩) cap_l1)
                (fun ys_l1 ys_hi => hvalid.bridge.rel deqTy rw.H_deq rw.hres_deq
                  (cast rw.h_deq_eq.symm ys_l1) ys_hi)
                Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecDequeInstResolved deqTy hnt hdeq_car hvalid hadt) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := unaryByValPolyITreeModel info hinf
    (.scalar (.Integer (.Unsigned .Usize))) deqTy hsigIn hsigOut hnoMut
    (fun _ _ _ _ => Usize64)
    (fun tyC _ _ _ => List (tyC ⟨0, hnt⟩))
    (fun tyC cV _lay d => slice_evalHiCarrier_usize_adt tyC cV d adtMap)
    (fun tyC cV _lay d => hdeq_car tyC cV d)
    (fun tyC _ lay _ cap => vec_deque_with_capacity_itree (Eff := Eff) (α := tyC ⟨0, hnt⟩) (lay ⟨0, hnt⟩) cap)
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (unaryByVal_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      (.scalar (.Integer (.Unsigned .Usize))) deqTy hsigIn hsigOut hnoMut hact
      sio_hb_usize hnb_deq hadt
      (fun _ _ _ _ => Usize64)
      (fun tyC _ _ _ => List (tyC ⟨0, hnt⟩))
      (fun tyC cV _lay d => slice_evalHiCarrier_usize_adt tyC cV d adtMap)
      (fun tyC cV _lay d => hdeq_car tyC cV d)
      (fun tyC _ lay _ cap => vec_deque_with_capacity_itree (Eff := Eff) (α := tyC ⟨0, hnt⟩) (lay ⟨0, hnt⟩) cap)
      (x86_resolve_uint hvalid.env .Usize) rw.hres_deq binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-- 3. Package `VecDeque::<T0, T1>::is_empty(&'ρ VecDeque<T0, T1>) -> bool`
    (`Aoc2018Day09` `FD[23]`) as a crate-parametric `ExternFunCharon`. -/
noncomputable def mkVecDequeIsEmptyExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (deqTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ deqTy .Shared])
    (hsigOut : info.sig.output = .scalar .Bool)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ])
    (hnb_deq : deqTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hdeq_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d deqTy adtMap = List (tyC ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecDequeInstResolved deqTy hnt hdeq_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (xs_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
            (q : Qp) (p_s : MrPlace) (xs_hi : rw.H_deq.HiTy) (w : rw.H_deq.ShrWit) (u : LLBCVal)
            (_ : hvalid.bridge.rel deqTy rw.H_deq rw.hres_deq (cast rw.h_deq_eq.symm xs_l1) xs_hi)
            (Ψ : Bool → IProp GF),
            lfn_wp pc TermPost mfn
              (oneShrBorrowLFnSpec rw.H_deq (boolHiTyRel pc) MSpecs TermPost q p_s xs_hi w u
                (vec_deque_is_empty_itree (Eff := Eff) xs_l1)
                (fun y_l1 y_hi => hvalid.bridge.rel (.scalar .Bool) (boolHiTyRel pc)
                  (vdq_resolve_bool hvalid.env) (cast hvalid.ctx.carrier_bool.symm y_l1) y_hi)
                Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecDequeInstResolved deqTy hnt hdeq_car hvalid hadt) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := oneShrBorrowPolyITreeModel info hinf ρ deqTy (.scalar .Bool) hsigIn hsigOut hnoMut
    (fun tyC _ _ _ => List (tyC ⟨0, hnt⟩))
    (fun _ _ _ _ => Bool)
    (fun tyC cV _lay d => hdeq_car tyC cV d)
    (vdq_evalHiCarrier_bool adtMap)
    (fun _ _ _ _ xs => vec_deque_is_empty_itree (Eff := Eff) xs)
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (oneShrBorrow_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      ρ deqTy (.scalar .Bool) hsigIn hsigOut hnoMut hact hnb_deq vdq_hb_bool hadt
      (fun tyC _ _ _ => List (tyC ⟨0, hnt⟩))
      (fun _ _ _ _ => Bool)
      (fun tyC cV _lay d => hdeq_car tyC cV d)
      (vdq_evalHiCarrier_bool adtMap)
      (fun _ _ _ _ xs => vec_deque_is_empty_itree (Eff := Eff) xs)
      rw.hres_deq (vdq_resolve_bool hvalid.env) binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-- 4. Package `VecDeque::<T0, T1>::push_front(&'r0 mut VecDeque<T0, T1>, T0) -> ()`
    (`Aoc2018Day09` `FD[19]`) as a crate-parametric `ExternFunCharon`. -/
noncomputable def mkVecDequePushFrontExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (deqTy : SymTy)
    (hsig : info.sig = oneMutBorrowAndByValSig deqTy (.typeVar 0) .unit)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_deq : deqTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hdeq_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d deqTy adtMap = List (tyC ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecDequeMutInstResolved deqTy hnt hdeq_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_st : MrPlace) (xs_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
            (x_l1 : hvalid.ctx.tyCarriers ⟨0, hnt⟩)
            (xs_hi : rw.H_deq.HiTy) (v_st : LLBCVal) (x_hi : rw.H_T.HiTy)
            (_ : hvalid.bridge.rel deqTy rw.H_deq rw.hres_deq (cast rw.h_deq_eq.symm xs_l1) xs_hi)
            (_ : hvalid.bridge.rel (.typeVar 0) rw.H_T rw.hres_T (cast (sio_carrier_tv0_eq hnt hvalid hadt).symm x_l1) x_hi)
            (Ψ : (Unit × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) → IProp GF),
            lfn_wp pc TermPost mfn
              (oneMutBorrowAndByValLFnSpec rw.H_deq rw.H_T (unitHiTyRel pc) MSpecs TermPost
                p_st xs_hi v_st x_hi
                (vec_deque_push_front_itree (Eff := Eff) (hvalid.ctx.layouts ⟨0, hnt⟩) xs_l1 x_l1)
                (fun xs'_l1 xs'_hi => hvalid.bridge.rel deqTy rw.H_deq rw.hres_deq
                  (cast rw.h_deq_eq.symm xs'_l1) xs'_hi)
                (fun u_l1 u_hi => hvalid.bridge.rel .unit (unitHiTyRel pc) (x86_resolve_unit hvalid.env)
                  (cast (sio_carrier_unit_eq hvalid hadt).symm u_l1) u_hi)
                Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecDequeMutInstResolved deqTy hnt hdeq_car hvalid hadt) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := oneMutBorrowAndByValPolyITreeModel info hinf deqTy (.typeVar 0) .unit
    hsig hinfo_eq hnb_deq sio_hb_tv0 sio_hb_unit
    (fun tyC _ {_lay} _ => List (tyC ⟨0, hnt⟩))
    (fun tyC _ {_lay} _ => tyC ⟨0, hnt⟩)
    (fun _ _ {_lay} _ => Unit)
    hdeq_car
    (fun tyC cV {_lay} d => mem_evalHiCarrier_typeVar_adt tyC cV d adtMap hnt)
    (sio_evalHiCarrier_unit adtMap)
    (fun _tyC _cV lay _d xs x => vec_deque_push_front_itree (Eff := Eff) (lay ⟨0, hnt⟩) xs x)
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (oneMutBorrowAndByVal_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      deqTy (.typeVar 0) .unit hsig hinfo_eq hnb_deq sio_hb_tv0 sio_hb_unit hadt
      (fun tyC _ {_lay} _ => List (tyC ⟨0, hnt⟩))
      (fun tyC _ {_lay} _ => tyC ⟨0, hnt⟩)
      (fun _ _ {_lay} _ => Unit)
      hdeq_car
      (fun tyC cV {_lay} d => mem_evalHiCarrier_typeVar_adt tyC cV d adtMap hnt)
      (sio_evalHiCarrier_unit adtMap)
      (fun _tyC _cV lay _d xs x => vec_deque_push_front_itree (Eff := Eff) (lay ⟨0, hnt⟩) xs x)
      rw.hres_deq rw.hres_T (x86_resolve_unit hvalid.env) rw.her_deq binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-- 5. Package `VecDeque::<T0, T1>::push_back(&'r0 mut VecDeque<T0, T1>, T0) -> ()`
    (`Aoc2024Day18` `FD[23]`, `Aoc2018Day09` `FD[31]`) as a crate-parametric `ExternFunCharon`. -/
noncomputable def mkVecDequePushBackExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (deqTy : SymTy)
    (hsig : info.sig = oneMutBorrowAndByValSig deqTy (.typeVar 0) .unit)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_deq : deqTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hdeq_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d deqTy adtMap = List (tyC ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecDequeMutInstResolved deqTy hnt hdeq_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_st : MrPlace) (xs_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
            (x_l1 : hvalid.ctx.tyCarriers ⟨0, hnt⟩)
            (xs_hi : rw.H_deq.HiTy) (v_st : LLBCVal) (x_hi : rw.H_T.HiTy)
            (_ : hvalid.bridge.rel deqTy rw.H_deq rw.hres_deq (cast rw.h_deq_eq.symm xs_l1) xs_hi)
            (_ : hvalid.bridge.rel (.typeVar 0) rw.H_T rw.hres_T (cast (sio_carrier_tv0_eq hnt hvalid hadt).symm x_l1) x_hi)
            (Ψ : (Unit × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) → IProp GF),
            lfn_wp pc TermPost mfn
              (oneMutBorrowAndByValLFnSpec rw.H_deq rw.H_T (unitHiTyRel pc) MSpecs TermPost
                p_st xs_hi v_st x_hi
                (vec_deque_push_back_itree (Eff := Eff) (hvalid.ctx.layouts ⟨0, hnt⟩) xs_l1 x_l1)
                (fun xs'_l1 xs'_hi => hvalid.bridge.rel deqTy rw.H_deq rw.hres_deq
                  (cast rw.h_deq_eq.symm xs'_l1) xs'_hi)
                (fun u_l1 u_hi => hvalid.bridge.rel .unit (unitHiTyRel pc) (x86_resolve_unit hvalid.env)
                  (cast (sio_carrier_unit_eq hvalid hadt).symm u_l1) u_hi)
                Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecDequeMutInstResolved deqTy hnt hdeq_car hvalid hadt) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := oneMutBorrowAndByValPolyITreeModel info hinf deqTy (.typeVar 0) .unit
    hsig hinfo_eq hnb_deq sio_hb_tv0 sio_hb_unit
    (fun tyC _ {_lay} _ => List (tyC ⟨0, hnt⟩))
    (fun tyC _ {_lay} _ => tyC ⟨0, hnt⟩)
    (fun _ _ {_lay} _ => Unit)
    hdeq_car
    (fun tyC cV {_lay} d => mem_evalHiCarrier_typeVar_adt tyC cV d adtMap hnt)
    (sio_evalHiCarrier_unit adtMap)
    (fun _tyC _cV lay _d xs x => vec_deque_push_back_itree (Eff := Eff) (lay ⟨0, hnt⟩) xs x)
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (oneMutBorrowAndByVal_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      deqTy (.typeVar 0) .unit hsig hinfo_eq hnb_deq sio_hb_tv0 sio_hb_unit hadt
      (fun tyC _ {_lay} _ => List (tyC ⟨0, hnt⟩))
      (fun tyC _ {_lay} _ => tyC ⟨0, hnt⟩)
      (fun _ _ {_lay} _ => Unit)
      hdeq_car
      (fun tyC cV {_lay} d => mem_evalHiCarrier_typeVar_adt tyC cV d adtMap hnt)
      (sio_evalHiCarrier_unit adtMap)
      (fun _tyC _cV lay _d xs x => vec_deque_push_back_itree (Eff := Eff) (lay ⟨0, hnt⟩) xs x)
      rw.hres_deq rw.hres_T (x86_resolve_unit hvalid.env) rw.her_deq binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-- 6a. Carrier-parametric `VecDeque::<T0, T1>::pop_front(&'r0 mut VecDeque<T0, T1>) -> Option<T0>`
    `ExternFunCharon` builder over any `OptCar` (`CrateOptionCarrier` or `_root_.Option`). -/
noncomputable def mkVecDequePopFrontExternFunCharon_carrier
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (deqTy optTy : SymTy)
    (hsig : info.sig = oneMutBorrowSig deqTy optTy)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_deq : deqTy.hasBorrows = false)
    (hnb_opt : optTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (ofOption : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      Option (tyC ⟨0, hnt⟩) → OptCar tyC cV d)
    (hdeq_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d deqTy adtMap = List (tyC ⟨0, hnt⟩))
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = OptCar tyC cV d)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecDequePopInstResolved deqTy optTy hnt OptCar hdeq_car hopt_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_st : MrPlace) (xs_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
            (xs_hi : rw.H_deq.HiTy) (v_st : LLBCVal)
            (_ : hvalid.bridge.rel deqTy rw.H_deq rw.hres_deq (cast rw.h_deq_eq.symm xs_l1) xs_hi)
            (Ψ : (OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
                  List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) → IProp GF),
            lfn_wp pc TermPost mfn
              (oneMutBorrowStateLFnSpec rw.H_deq rw.H_opt MSpecs TermPost p_st xs_hi v_st
                (vec_deque_pop_front_carrier_itree (Eff := Eff)
                  (ofOption hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) xs_l1)
                (fun xs'_l1 xs'_hi => hvalid.bridge.rel deqTy rw.H_deq rw.hres_deq
                  (cast rw.h_deq_eq.symm xs'_l1) xs'_hi)
                (fun out_l1 out_hi => hvalid.bridge.rel optTy rw.H_opt rw.hres_opt
                  (cast rw.h_opt_eq.symm out_l1) out_hi)
                Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecDequePopInstResolved deqTy optTy hnt OptCar hdeq_car hopt_car hvalid hadt) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := oneMutBorrowStatePolyITreeModel info hinf deqTy optTy
    hsig hinfo_eq hnb_deq hnb_opt
    (fun tyC _ {_lay} _ => List (tyC ⟨0, hnt⟩))
    OptCar
    hdeq_car
    hopt_car
    (fun tyC cV _lay d xs => vec_deque_pop_front_carrier_itree (Eff := Eff) (ofOption tyC cV d) xs)
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (oneMutBorrowState_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      deqTy optTy hsig hinfo_eq hnb_deq hnb_opt hadt
      (fun tyC _ {_lay} _ => List (tyC ⟨0, hnt⟩))
      OptCar
      hdeq_car
      hopt_car
      (fun tyC cV _lay d xs => vec_deque_pop_front_carrier_itree (Eff := Eff) (ofOption tyC cV d) xs)
      rw.hres_deq rw.hres_opt rw.her_deq binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-- 6. Default `mkCrateAdtCarrierMap`-compatible (`CrateOptionCarrier` = `EnumCarrier [Unit, α]`,
    closing `hopt_car` by `rfl`, `[P1-B148-2]`) `VecDeque::pop_front` `ExternFunCharon` builder
    (`Aoc2024Day18` `FD[24]`, `Aoc2018Day09` `FD[27]`). -/
noncomputable def mkVecDequePopFrontExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (deqTy optTy : SymTy)
    (hsig : info.sig = oneMutBorrowSig deqTy optTy)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_deq : deqTy.hasBorrows = false)
    (hnb_opt : optTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hdeq_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d deqTy adtMap = List (tyC ⟨0, hnt⟩))
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = CrateOptionCarrier (tyC ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecDequePopInstResolved deqTy optTy hnt
            (fun tyC _ {_lay} _ => CrateOptionCarrier (tyC ⟨0, hnt⟩)) hdeq_car hopt_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_st : MrPlace) (xs_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
            (xs_hi : rw.H_deq.HiTy) (v_st : LLBCVal)
            (_ : hvalid.bridge.rel deqTy rw.H_deq rw.hres_deq (cast rw.h_deq_eq.symm xs_l1) xs_hi)
            (Ψ : (CrateOptionCarrier (hvalid.ctx.tyCarriers ⟨0, hnt⟩) ×
                  List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) → IProp GF),
            lfn_wp pc TermPost mfn
              (oneMutBorrowStateLFnSpec rw.H_deq rw.H_opt MSpecs TermPost p_st xs_hi v_st
                (vec_deque_pop_front_carrier_itree (Eff := Eff) optionToCrateOption xs_l1)
                (fun xs'_l1 xs'_hi => hvalid.bridge.rel deqTy rw.H_deq rw.hres_deq
                  (cast rw.h_deq_eq.symm xs'_l1) xs'_hi)
                (fun out_l1 out_hi => hvalid.bridge.rel optTy rw.H_opt rw.hres_opt
                  (cast rw.h_opt_eq.symm out_l1) out_hi)
                Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecDequePopInstResolved deqTy optTy hnt
          (fun tyC _ {_lay} _ => CrateOptionCarrier (tyC ⟨0, hnt⟩)) hdeq_car hopt_car hvalid hadt) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkVecDequePopFrontExternFunCharon_carrier sglob tbl TermPost MSpecs krate fnEnv
    funId fd hfind adtMap aliasFuel l1Env info hinf deqTy optTy hsig hinfo_eq hnb_deq hnb_opt hnt
    (fun tyC _ {_lay} _ => CrateOptionCarrier (tyC ⟨0, hnt⟩))
    (fun _ _ {_lay} _ => optionToCrateOption)
    hdeq_car hopt_car hCore hResolved

/-- 7a. Carrier-parametric `VecDeque::<T0, T1>::pop_back(&'r0 mut VecDeque<T0, T1>) -> Option<T0>`
    `ExternFunCharon` builder over any `OptCar` (`CrateOptionCarrier` or `_root_.Option`). -/
noncomputable def mkVecDequePopBackExternFunCharon_carrier
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (deqTy optTy : SymTy)
    (hsig : info.sig = oneMutBorrowSig deqTy optTy)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_deq : deqTy.hasBorrows = false)
    (hnb_opt : optTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (ofOption : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      Option (tyC ⟨0, hnt⟩) → OptCar tyC cV d)
    (hdeq_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d deqTy adtMap = List (tyC ⟨0, hnt⟩))
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = OptCar tyC cV d)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecDequePopInstResolved deqTy optTy hnt OptCar hdeq_car hopt_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_st : MrPlace) (xs_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
            (xs_hi : rw.H_deq.HiTy) (v_st : LLBCVal)
            (_ : hvalid.bridge.rel deqTy rw.H_deq rw.hres_deq (cast rw.h_deq_eq.symm xs_l1) xs_hi)
            (Ψ : (OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
                  List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) → IProp GF),
            lfn_wp pc TermPost mfn
              (oneMutBorrowStateLFnSpec rw.H_deq rw.H_opt MSpecs TermPost p_st xs_hi v_st
                (vec_deque_pop_back_carrier_itree (Eff := Eff)
                  (ofOption hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) xs_l1)
                (fun xs'_l1 xs'_hi => hvalid.bridge.rel deqTy rw.H_deq rw.hres_deq
                  (cast rw.h_deq_eq.symm xs'_l1) xs'_hi)
                (fun out_l1 out_hi => hvalid.bridge.rel optTy rw.H_opt rw.hres_opt
                  (cast rw.h_opt_eq.symm out_l1) out_hi)
                Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecDequePopInstResolved deqTy optTy hnt OptCar hdeq_car hopt_car hvalid hadt) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := oneMutBorrowStatePolyITreeModel info hinf deqTy optTy
    hsig hinfo_eq hnb_deq hnb_opt
    (fun tyC _ {_lay} _ => List (tyC ⟨0, hnt⟩))
    OptCar
    hdeq_car
    hopt_car
    (fun tyC cV _lay d xs => vec_deque_pop_back_carrier_itree (Eff := Eff) (ofOption tyC cV d) xs)
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (oneMutBorrowState_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      deqTy optTy hsig hinfo_eq hnb_deq hnb_opt hadt
      (fun tyC _ {_lay} _ => List (tyC ⟨0, hnt⟩))
      OptCar
      hdeq_car
      hopt_car
      (fun tyC cV _lay d xs => vec_deque_pop_back_carrier_itree (Eff := Eff) (ofOption tyC cV d) xs)
      rw.hres_deq rw.hres_opt rw.her_deq binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-- 7. Default `mkCrateAdtCarrierMap`-compatible (`CrateOptionCarrier` = `EnumCarrier [Unit, α]`,
    closing `hopt_car` by `rfl`, `[P1-B148-2]`) `VecDeque::pop_back` `ExternFunCharon` builder
    (`Aoc2018Day09` `FD[32]`). -/
noncomputable def mkVecDequePopBackExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (deqTy optTy : SymTy)
    (hsig : info.sig = oneMutBorrowSig deqTy optTy)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_deq : deqTy.hasBorrows = false)
    (hnb_opt : optTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hdeq_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d deqTy adtMap = List (tyC ⟨0, hnt⟩))
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = CrateOptionCarrier (tyC ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecDequePopInstResolved deqTy optTy hnt
            (fun tyC _ {_lay} _ => CrateOptionCarrier (tyC ⟨0, hnt⟩)) hdeq_car hopt_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_st : MrPlace) (xs_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
            (xs_hi : rw.H_deq.HiTy) (v_st : LLBCVal)
            (_ : hvalid.bridge.rel deqTy rw.H_deq rw.hres_deq (cast rw.h_deq_eq.symm xs_l1) xs_hi)
            (Ψ : (CrateOptionCarrier (hvalid.ctx.tyCarriers ⟨0, hnt⟩) ×
                  List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) → IProp GF),
            lfn_wp pc TermPost mfn
              (oneMutBorrowStateLFnSpec rw.H_deq rw.H_opt MSpecs TermPost p_st xs_hi v_st
                (vec_deque_pop_back_carrier_itree (Eff := Eff) optionToCrateOption xs_l1)
                (fun xs'_l1 xs'_hi => hvalid.bridge.rel deqTy rw.H_deq rw.hres_deq
                  (cast rw.h_deq_eq.symm xs'_l1) xs'_hi)
                (fun out_l1 out_hi => hvalid.bridge.rel optTy rw.H_opt rw.hres_opt
                  (cast rw.h_opt_eq.symm out_l1) out_hi)
                Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecDequePopInstResolved deqTy optTy hnt
          (fun tyC _ {_lay} _ => CrateOptionCarrier (tyC ⟨0, hnt⟩)) hdeq_car hopt_car hvalid hadt) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkVecDequePopBackExternFunCharon_carrier sglob tbl TermPost MSpecs krate fnEnv
    funId fd hfind adtMap aliasFuel l1Env info hinf deqTy optTy hsig hinfo_eq hnb_deq hnb_opt hnt
    (fun tyC _ {_lay} _ => CrateOptionCarrier (tyC ⟨0, hnt⟩))
    (fun _ _ {_lay} _ => optionToCrateOption)
    hdeq_car hopt_car hCore hResolved

omit [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Mode-1 `core::mem::swap::<VecDeque<usize, Global>>` readiness witness (`Aoc2018Day09` `FD[24]`):
    `vecDequeHiTyRelWithSem` / `vecDequeHiTyRel` is `Sized` (`isSized = true`, 32 bytes, 0 share steps),
    so `MemAndSliceOpsWP.mkMemSwapExternFunCharon` instantiates directly at `T0 = VecDeque<T, Global>`! -/
theorem vecDequeHiTyRelWithSem_memSwap_isSized
    {T : Type} [Target T] {pc' : ProgCtx T}
    [BasicMemGS T GF]
    (H_T : HiTyRel T GF Eff pc') (elemSz : Size) (elemAl : Align)
    (deqSem : SemTyInterp T GF pc') (br : VecDequeSemBridge pc' deqSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hsized_deq : deqSem.resolvedTy.pointee.layout.isSized = true) :
    (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst).semInterp.resolvedTy.pointee.layout.isSized = true :=
  hsized_deq

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
@[simp] theorem vecDequeHiTyRel_memSwap_isSized
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) :
    (vecDequeHiTyRel H_T elemSz elemAl hZst).semInterp.resolvedTy.pointee.layout.isSized = true :=
  rfl

end VecDequeExternFunCharonBuilders

/-! ## Section 3: `<VecDeque<T, A> as Destruct>::DropGlue` (`VecDequeDropGlueSection`) -/

section VecDequeDropGlueSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
@[simp] theorem vecDequeDropItree_pureDrop
    (H_T : HiTyRel T GF Eff pc) [hd : HiPureDrop H_T] (xs : List H_T.HiTy) :
    vecDropItree H_T xs = Pure.pure () := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    dsimp only [vecDropItree]
    rw [hd.dropItree_eq a, ih, pure_bind]

/-- Concrete `NaPool γt (↑unsyncN)`-absorbing Layer-2 `LFnSpec` for
    `<VecDeque<T, A> as Destruct>::DropGlue(&'0 mut VecDeque<T, A>)`
    (`Aoc2024Day18` `FD[145]`, `Aoc2018Day09` `FD[146]`), parametric over `deqSize`
    (`(Target.ptrSize T).mulNat 4` = 32 bytes on `X86_64`). -/
noncomputable def vecDequeDropGlueSpec
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (deqSem : SemTyInterp T GF pc) (br : VecDequeSemBridge pc deqSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (deqSize : Size)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_d : MrPlace) (xs : List H_T.HiTy) (v_deq : LLBCVal)
    (Ψ : Unit → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p_d.ptr, .Ptr callerPtrTy)] ∧
      p_d.ptr.metadata = none ∧ p_d.aligned = true ∧ p_d.ptr.thin_pointer.addr ≠ 0⌝ ∗
    NaPool γt (↑unsyncN) ∗
    (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst).ownHiPlace γt p_d xs v_deq ∗
    live_place_inbounds T p_d deqSize ∗
    wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ)
  Post γt rv := iprop(
    ⌜rv = .Tuple []⌝ ∗
    NaPool γt (↑unsyncN) ∗
    (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst).deinitPlace p_d ∗
    live_place_inbounds T p_d deqSize ∗
    Ψ ())

/-- Lift `vecDequeDropGlueSpec` (at `callerPtrTy = .Raw .None`) directly into
    `OwnStateSpecs.dropGlueFnSpec` for `vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst`. -/
theorem dropGlueFnSpec_lfn_wp_of_vecDequeDropGlueSpec
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (deqSem : SemTyInterp T GF pc) (br : VecDequeSemBridge pc deqSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (deqSize : Size) (deqAl : Align)
    (hlay_deq : deqSem.resolvedTy.ty.layout? T = some (.Sized deqSize deqAl))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_d : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF) :
    (∀ v_deq : LLBCVal,
      lfn_wp pc TermPost func
        (vecDequeDropGlueSpec H_T elemSz elemAl deqSem br hZst (.Raw .None) deqSize
          MSpecs TermPost p_d xs v_deq Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (dropGlueFnSpec pc MSpecs TermPost
          (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst) .None p_d xs Ψ) := by
  unfold lfn_wp live_fn_wp
  iintro Hwp %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold dropGlueFnSpec at Hpre
  icases Hpre with ⟨%v_deq, %⟨ha, hmeta, hal, hnz⟩, Hown, #Hinb, Hpool_u, Hwp_it⟩
  have hmeta' : p_d.ptr.metadata = none := (placeMetaOkFor_none_iff p_d).mp hmeta
  icases (placeInboundsFor_vecDequeHiTyRelWithSem_live H_T elemSz elemAl deqSem br hZst
      deqSize deqAl hlay_deq p_d) $$ Hinb with #Hinb'
  have h_drop_ent :
      ITREE_WP[MSpecs γt; TermPost]
        ((vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst).dropItree xs) {{ Ψ }} ⊢@{IProp GF}
      wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ := by
    rw [show (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst).dropItree xs =
      vecDropItree H_T xs from rfl]
  icases h_drop_ent $$ Hwp_it with Hwp_it
  iapply Hwp $$ %v_deq %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hown Hpool_u Hwp_it Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · iunfold vecDequeDropGlueSpec
      isplitr; · ipureintro; exact ⟨ha, hmeta', hal, hnz⟩
      iframe Hpool_u Hown Hinb' Hwp_it
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold vecDequeDropGlueSpec at Hpost
    icases Hpost with ⟨%hrv, Hpool_u', Hde, _, Hψ⟩
    iapply Hcont $$ %rv %cth [] [Hpool_u' Hde Hψ Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold dropGlueFnSpec; isplitr; · ipureintro; exact hrv
        iframe Hde Hpool_u' Hψ
      · iexact Hpool'

theorem dropGlueFnSpec_of_vecDequeDropGlueSpec
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (deqSem : SemTyInterp T GF pc) (br : VecDequeSemBridge pc deqSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (deqSize : Size) (deqAl : Align)
    (hlay_deq : deqSem.resolvedTy.ty.layout? T = some (.Sized deqSize deqAl))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_d : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF) :
    (∀ v_deq : LLBCVal,
      lfn_spec pc TermPost func
        (vecDequeDropGlueSpec H_T elemSz elemAl deqSem br hZst (.Raw .None) deqSize
          MSpecs TermPost p_d xs v_deq Ψ)) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (dropGlueFnSpec pc MSpecs TermPost
          (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst) .None p_d xs Ψ) := by
  unfold lfn_spec
  iintro #Hspec; imodintro
  iapply (dropGlueFnSpec_lfn_wp_of_vecDequeDropGlueSpec H_T elemSz elemAl deqSem br hZst
    deqSize deqAl hlay_deq MSpecs TermPost func p_d xs Ψ)
  iintro %v_deq; iapply Hspec

/-- Pure-drop `[HiPureDrop H_T]` `<VecDeque<T, A> as Destruct>::DropGlue` `CrateDropGlueEntry`
    `lfn_wp` bridge inside `CrateFnSpecsCharon_loeb` (covering both `Aoc2024Day18` `(i32, i32, usize)`
    and `Aoc2018Day09` `usize`!). -/
theorem vecDequeDropGlue_pureDrop_crate_lfn_wp
    {tbl : MonoTables} {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate}
    (H_T : HiTyRel T GF Eff pc) [HiPureDrop H_T]
    (elemSz : Size) (elemAl : Align)
    (deqSem : SemTyInterp T GF pc) (br : VecDequeSemBridge pc deqSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (deqSize : Size) (deqAl : Align)
    (hlay_deq : deqSem.resolvedTy.ty.layout? T = some (.Sized deqSize deqAl))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func rawVecDropFn : Function)
    (hRawDrop :
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (p_buf : MrPlace) (mv_raw : MrValue) (needsDealloc : Bool)
          (aid : AllocId) (ptr : MrPtr) (allocSz : Size) (bufTy : _root_.MiniRust.Ty),
          lfn_spec pc TermPost rawVecDropFn
            (rawVecDropSpec pc elemSz elemAl (.Raw .None) deqSem.resolvedTy.ty bufTy
              deqSize p_buf mv_raw needsDealloc aid ptr allocSz))
    (hBody :
      ∀ (p_d : MrPlace) (xs : List H_T.HiTy) (v_deq : LLBCVal) (Ψ : Unit → IProp GF),
        (∀ (mv_raw : MrValue) (needsDealloc : Bool)
            (aid : AllocId) (ptr : MrPtr) (allocSz : Size) (bufTy : _root_.MiniRust.Ty),
          lfn_spec pc TermPost rawVecDropFn
            (rawVecDropSpec pc elemSz elemAl (.Raw .None) deqSem.resolvedTy.ty bufTy
              deqSize p_d mv_raw needsDealloc aid ptr allocSz)) -∗
        lfn_wp pc TermPost func
          (vecDequeDropGlueSpec H_T elemSz elemAl deqSem br hZst (.Raw .None) deqSize
            MSpecs TermPost p_d xs v_deq Ψ)) :
    ∀ (p_d : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF),
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        lfn_wp pc TermPost func
          (dropGlueFnSpec pc MSpecs TermPost
            (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst) .None p_d xs Ψ) := by
  intro p_d xs Ψ
  iintro #Hspecs
  iapply (dropGlueFnSpec_lfn_wp_of_vecDequeDropGlueSpec H_T elemSz elemAl deqSem br hZst
    deqSize deqAl hlay_deq MSpecs TermPost func p_d xs Ψ)
  iintro %v_deq
  iapply (hBody p_d xs v_deq Ψ)
  iintro %mv_raw %nd %aid %ptr %allocSz %bufTy
  ihave #Hraw := hRawDrop $$ Hspecs
  iapply Hraw

/-- Recursive element-destructor `<VecDeque<T, A> as Destruct>::DropGlue` `CrateDropGlueEntry`
    `lfn_wp` bridge inside `CrateFnSpecsCharon_loeb`: looks up `e_elem ∈ fnEnv.dropGlues`
    (`e_elem.H = H_T`) under `□ ▷ CrateFnSpecsCharon` and lifts into `dropGlueFnSpec`. -/
theorem vecDequeDropGlue_elemLoop_crate_lfn_wp
    {tbl : MonoTables} {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate}
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (deqSem : SemTyInterp T GF pc) (br : VecDequeSemBridge pc deqSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (deqSize : Size) (deqAl : Align)
    (hlay_deq : deqSem.resolvedTy.ty.layout? T = some (.Sized deqSize deqAl))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func elemDropFn rawVecDropFn : Function)
    {e_elem : CrateDropGlueEntry T GF Eff pc} (he_elem : e_elem ∈ fnEnv.dropGlues)
    (hH_elem : e_elem.H = H_T) (hmk_elem : e_elem.metaKind = .None)
    (hfn_elem : pc.env.prog.functions.get e_elem.fnName = some elemDropFn)
    (hRawDrop :
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (p_buf : MrPlace) (mv_raw : MrValue) (needsDealloc : Bool)
          (aid : AllocId) (ptr : MrPtr) (allocSz : Size) (bufTy : _root_.MiniRust.Ty),
          lfn_spec pc TermPost rawVecDropFn
            (rawVecDropSpec pc elemSz elemAl (.Raw .None) deqSem.resolvedTy.ty bufTy
              deqSize p_buf mv_raw needsDealloc aid ptr allocSz))
    (hBody :
      ∀ (p_d : MrPlace) (xs : List H_T.HiTy) (v_deq : LLBCVal) (Ψ : Unit → IProp GF),
        (∀ p_el x_el Φ_el,
          ▷ lfn_spec pc TermPost elemDropFn (dropGlueFnSpec pc MSpecs TermPost H_T .None p_el x_el Φ_el)) -∗
        (∀ (mv_raw : MrValue) (needsDealloc : Bool)
            (aid : AllocId) (ptr : MrPtr) (allocSz : Size) (bufTy : _root_.MiniRust.Ty),
          lfn_spec pc TermPost rawVecDropFn
            (rawVecDropSpec pc elemSz elemAl (.Raw .None) deqSem.resolvedTy.ty bufTy
              deqSize p_d mv_raw needsDealloc aid ptr allocSz)) -∗
        lfn_wp pc TermPost func
          (vecDequeDropGlueSpec H_T elemSz elemAl deqSem br hZst (.Raw .None) deqSize
            MSpecs TermPost p_d xs v_deq Ψ)) :
    ∀ (p_d : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF),
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        lfn_wp pc TermPost func
          (dropGlueFnSpec pc MSpecs TermPost
            (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst) .None p_d xs Ψ) := by
  intro p_d xs Ψ
  iintro #Hspecs
  iapply (dropGlueFnSpec_lfn_wp_of_vecDequeDropGlueSpec H_T elemSz elemAl deqSem br hZst
    deqSize deqAl hlay_deq MSpecs TermPost func p_d xs Ψ)
  iintro %v_deq
  iapply (hBody p_d xs v_deq Ψ)
  · iintro %p_el %x_el %Φ_el; inext
    have hlook := CrateFnSpecsCharon.lookup_dropGlue pc tbl TermPost MSpecs krate fnEnv
      he_elem p_el (hH_elem ▸ x_el) Φ_el hfn_elem
    rcases e_elem with ⟨_fn_e, H_e, mk_e⟩
    dsimp only at hH_elem hmk_elem hlook
    subst hH_elem; subst hmk_elem
    iapply hlook; iexact Hspecs
  · iintro %mv_raw %nd %aid %ptr %allocSz %bufTy
    ihave #Hraw := hRawDrop $$ Hspecs
    iapply Hraw

end VecDequeDropGlueSection

section VecDequeDropGlueX86_64

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

/-- Canonical `X86_64` specialization of `dropGlueFnSpec_of_vecDequeDropGlueSpec`
    at `vecDequeHiTyRel` (`(Target.ptrSize X86_64).mulNat 4` = 32 bytes, 8-byte aligned). -/
theorem dropGlueFnSpec_of_vecDequeDropGlueHiRelSpec
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_d : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF) :
    (∀ v_deq : LLBCVal,
      lfn_spec pc TermPost func
        (vecDequeDropGlueSpec H_T elemSz elemAl (vecDequeSemTyInterp_x86_64 pc)
          (vecDequeSemBridge_x86_64 pc) hZst (.Raw .None) ((Target.ptrSize X86_64).mulNat 4)
          MSpecs TermPost p_d xs v_deq Ψ)) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (dropGlueFnSpec pc MSpecs TermPost (vecDequeHiTyRel H_T elemSz elemAl hZst) .None p_d xs Ψ) :=
  dropGlueFnSpec_of_vecDequeDropGlueSpec H_T elemSz elemAl (vecDequeSemTyInterp_x86_64 pc)
    (vecDequeSemBridge_x86_64 pc) hZst ((Target.ptrSize X86_64).mulNat 4) (Target.ptrAlign X86_64)
    (vecDequeResolvedTy_wf_x86_64 pc).layout_eq MSpecs TermPost func p_d xs Ψ

end VecDequeDropGlueX86_64

/-! ## Section 4: Silent Kernel Sanity Canaries (`0` Banned Tokens) -/

section VecDequeOpsCanaries

private example :
    vec_deque_pop_front_pure [10, 20, 30] = (some 10, [20, 30]) ∧
    vec_deque_pop_back_pure [10, 20, 30] = (some 30, [10, 20]) ∧
    dequeRotateCW [0, 2, 1] = [2, 1, 0] ∧
    dequeRotateCCW [0, 2, 1] = [1, 0, 2] ∧
    crateOptionToOption (optionToCrateOption (some 42)) = some 42 := by
  decide

private example {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_d : MrPlace) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF) :
    (∀ v_deq : LLBCVal,
      lfn_spec pc TermPost func
        (vecDequeDropGlueSpec H_T elemSz elemAl (vecDequeSemTyInterp_x86_64 pc)
          (vecDequeSemBridge_x86_64 pc) hZst (.Raw .None) ((Target.ptrSize X86_64).mulNat 4)
          MSpecs TermPost p_d xs v_deq Ψ)) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (dropGlueFnSpec pc MSpecs TermPost (vecDequeHiTyRel H_T elemSz elemAl hZst) .None p_d xs Ψ) :=
  dropGlueFnSpec_of_vecDequeDropGlueHiRelSpec H_T elemSz elemAl hZst MSpecs TermPost func p_d xs Ψ

end VecDequeOpsCanaries

end Aeneas.Stdlib
