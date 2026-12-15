/- Proof-Producing `MetaM` Normalizer for Shallow `ITree` Function Extraction (`NormalizeITree`). -/
import Lean
import Lean.Meta.Tactic.Cbv
import Tools.ImportMeta
import Proofs.Aeneas.Sym.Checker.DagOutlivesPrep
import Proofs.Aeneas.ITree.Delab
import Proofs.Aeneas.Elab.NormalizeITreeCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Elab

open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg Lean Meta Aeneas.Std Aeneas.Sym Aeneas.Sym.Checker Aeneas.ITree
open _root_.ITree (Effect Subeffect ITree ITreeF)
open _root_.MiniRust (TerminationInfo)
open _root_.MiniRust.Iris (termE)

section PureNormHelpers
deriving instance Lean.ToExpr for Aeneas.Sym.RegionVar
deriving instance Lean.ToExpr for Aeneas.Sym.SymTraitRef, Aeneas.Sym.SymTy
deriving instance Lean.ToExpr for Aeneas.Sym.BackSlotKey

theorem eq_ndrec_to_cast {F : Type → Type} {A B : Type} (h : A = B) (x : F A) :
    @Eq.ndrec Type A F x B h = cast (congrArg F h) x := by subst h; rfl
theorem eq_ndrec_cont_to_cast {R : Type → Type} {W : Type} {A B : Type} (h : A = B) (k : R A → W) (r : R B) :
    (@Eq.ndrec Type A (fun X => R X → W) k B h) r = k (cast (congrArg R h.symm) r) := by subst h; rfl

/-- Sanitizes a Charon/Rust short identifier into a clean Lean identifier. -/
def sanitizeShallowIdent (fallback s : String) : String :=
  let cleaned := String.ofList (s.toList.filter fun c => c.isAlphanum || c == '_')
  let reserved := ["def", "theorem", "lemma", "abbrev", "structure", "inductive", "class", "instance",
    "where", "match", "with", "do", "let", "mut", "if", "then", "else", "for", "in", "return", "fun",
    "by", "end", "namespace", "section", "open", "import", "variable", "Type", "Prop", "Sort", "true", "false"]
  if cleaned.isEmpty then fallback
  else if (cleaned.toList.headD '_').isDigit then "_" ++ cleaned
  else if reserved.contains cleaned then cleaned ++ "_"
  else cleaned

/-- Canonical concrete single-output backward-closure relation (`ExactSingleBackRel`). -/
def ExactBackMapRel {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (inKeys : List BackSlotKey) (inTys : List SymTy) (outKeys : List BackSlotKey) (outTys : List SymTy)
    {CleanIn CleanOut : Type} (ofRawIn : rightProdType (inTys.map ctx.carrier) → CleanIn)
    (toRawOut : CleanOut → rightProdType (outTys.map ctx.carrier)) (rawBack : LocalBackClosure ctx)
    (cleanBack : CleanIn → ITree (termE ⊕ₑ Eff) CleanOut) : Prop :=
  ∀ (m : SlotValMap ctx) (vIn : rightProdType (inTys.map ctx.carrier)),
    readSlotKeysRightProd? ctx m inKeys inTys = some vIn →
    rawBack m =
      (cleanBack (ofRawIn vIn) >>= fun cOut =>
        pure ((writeSlotKeysRightProd ctx (SlotValMap.empty ctx) outKeys outTys (toRawOut cOut)).getD
          (SlotValMap.empty ctx)))

private theorem eq_rec_same.{u₁, u₂} {α : Sort u₂} {a : α}
    {motive : (x : α) → a = x → Sort u₁} (val : motive a rfl) (h : a = a) :
    @Eq.rec.{u₁, u₂} α a motive val a h = val := by cases h; rfl

theorem dep_match_congr.{u, v} {D : Sort u} {R : Sort v} {d d' : D}
    (F : (x : D) → d = x → R) (h₀ : d = d) (hd : d = d') :
    F d h₀ = F d' hd := by cases hd; rfl

theorem poly_call_type_transport_fam {E : Effect.{0}} (Out : Type → Type) {T₀ T₁ : Type} (h : T₀ = T₁)
    (G : (T : Type) → T₀ = T → ITree E (Out T)) :
    G T₀ rfl = (G T₁ h >>= fun r : Out T₁ => pure (cast (congrArg Out h.symm) r)) := by
  subst h; simp

theorem poly_call_type_transport_const {E : Effect.{0}} {R T₀ T₁ : Type} (h : T₀ = T₁)
    (G : (T : Type) → T₀ = T → ITree E R) :
    G T₀ rfl = G T₁ h := by
  subst h; rfl

end PureNormHelpers

/-! ## Section 2: Controlled Opacity (`withOpaqueConsts`) & Fast Proof Builders -/

section OpaqueWhnfAndProofBuilders

/-- Built-in shallow helper for `extern "C" fn minirust_print(x: u64)` over `[PrintE -< Eff]`. -/
def minirust_print {Eff : Effect.{0}} [PrintE -< Eff] (x : U64) : ITree (termE ⊕ₑ Eff) Unit :=
  PrintE.printStdout (toString x.toNat ++ "\n")

/-- Built-in set of constants kept opaque during shallow `ITree` extraction so user-facing
    combinators, scalar operations, stdlib models, and `ITree` monadic operations never unfold. -/
def baseShallowOpaqueConsts : NameHashSet :=
  let names : List Name :=
    [ ``Bind.bind, ``_root_.ITree.ITree.bind, ``Pure.pure, ``_root_.ITree.ITree.ret
    , ``_root_.ITree.ITree.tau, ``_root_.ITree.ITree.vis, ``_root_.ITree.ITree.spin
    , ``_root_.ITree.Effect.trigger, ``MiniRust.Iris.TermE.term
    , ``Aeneas.ITree.panic, ``Aeneas.ITree.ub, ``Aeneas.ITree.exitStop
    , ``Aeneas.ITree.loop, ``Aeneas.ITree.loopAux, ``Aeneas.ITree.vec_push_itree, ``Aeneas.ITree.box_new_itree
    , ``Aeneas.ITree.PrintE.printStdout, ``Aeneas.ITree.PrintE.printStderr, ``Aeneas.Elab.minirust_print
    , ``Aeneas.ITree.CellE.new, ``Aeneas.ITree.CellE.get, ``Aeneas.ITree.CellE.set
    , ``Aeneas.ITree.MutexE.new, ``Aeneas.ITree.MutexE.acquire, ``Aeneas.ITree.MutexE.release
    , ``Aeneas.Elab.mrec, ``Aeneas.Elab.mrecFn, ``Aeneas.Elab.recCall, ``Aeneas.Elab.liftRightE
    , ``Aeneas.Std.liftScalarResult, ``Aeneas.Std.UScalar, ``Aeneas.Std.IScalar
    , ``Aeneas.Std.U8, ``Aeneas.Std.U16, ``Aeneas.Std.U32, ``Aeneas.Std.U64, ``Aeneas.Std.U128, ``Aeneas.Std.Usize
    , ``Aeneas.Std.I8, ``Aeneas.Std.I16, ``Aeneas.Std.I32, ``Aeneas.Std.I64, ``Aeneas.Std.I128, ``Aeneas.Std.Isize
    , ``Aeneas.Std.UScalar.add, ``Aeneas.Std.UScalar.sub, ``Aeneas.Std.UScalar.mul
    , ``Aeneas.Std.UScalar.div, ``Aeneas.Std.UScalar.rem, ``Aeneas.Std.UScalar.neg
    , ``Aeneas.Std.UScalar.shl, ``Aeneas.Std.UScalar.shr, ``Aeneas.Std.UScalar.shlInt, ``Aeneas.Std.UScalar.shrInt
    , ``Aeneas.Std.UScalar.addWrap, ``Aeneas.Std.UScalar.subWrap, ``Aeneas.Std.UScalar.mulWrap
    , ``Aeneas.Std.UScalar.divWrap, ``Aeneas.Std.UScalar.remWrap, ``Aeneas.Std.UScalar.negWrap
    , ``Aeneas.Std.UScalar.shlWrap, ``Aeneas.Std.UScalar.shrWrap, ``Aeneas.Std.UScalar.shlWrapInt, ``Aeneas.Std.UScalar.shrWrapInt
    , ``Aeneas.Std.UScalar.addUnchecked, ``Aeneas.Std.UScalar.subUnchecked, ``Aeneas.Std.UScalar.mulUnchecked, ``Aeneas.Std.UScalar.negUnchecked
    , ``Aeneas.Std.UScalar.shlUnchecked, ``Aeneas.Std.UScalar.shrUnchecked, ``Aeneas.Std.UScalar.shlUncheckedInt, ``Aeneas.Std.UScalar.shrUncheckedInt
    , ``Aeneas.Std.UScalar.overflowingAdd, ``Aeneas.Std.UScalar.overflowingSub, ``Aeneas.Std.UScalar.overflowingMul
    , ``Aeneas.Std.UScalar.overflowingDiv, ``Aeneas.Std.UScalar.overflowingRem, ``Aeneas.Std.UScalar.overflowingNeg
    , ``Aeneas.Std.UScalar.bitAnd, ``Aeneas.Std.UScalar.bitOr, ``Aeneas.Std.UScalar.bitXor, ``Aeneas.Std.UScalar.bitNot
    , ``Aeneas.Std.UScalar.castU, ``Aeneas.Std.UScalar.castI
    , ``Aeneas.Std.IScalar.add, ``Aeneas.Std.IScalar.sub, ``Aeneas.Std.IScalar.mul
    , ``Aeneas.Std.IScalar.div, ``Aeneas.Std.IScalar.rem, ``Aeneas.Std.IScalar.neg
    , ``Aeneas.Std.IScalar.shl, ``Aeneas.Std.IScalar.shr, ``Aeneas.Std.IScalar.shlInt, ``Aeneas.Std.IScalar.shrInt
    , ``Aeneas.Std.IScalar.addWrap, ``Aeneas.Std.IScalar.subWrap, ``Aeneas.Std.IScalar.mulWrap
    , ``Aeneas.Std.IScalar.divWrap, ``Aeneas.Std.IScalar.remWrap, ``Aeneas.Std.IScalar.negWrap
    , ``Aeneas.Std.IScalar.shlWrap, ``Aeneas.Std.IScalar.shrWrap, ``Aeneas.Std.IScalar.shlWrapInt, ``Aeneas.Std.IScalar.shrWrapInt
    , ``Aeneas.Std.IScalar.addUnchecked, ``Aeneas.Std.IScalar.subUnchecked, ``Aeneas.Std.IScalar.mulUnchecked, ``Aeneas.Std.IScalar.negUnchecked
    , ``Aeneas.Std.IScalar.shlUnchecked, ``Aeneas.Std.IScalar.shrUnchecked, ``Aeneas.Std.IScalar.shlUncheckedInt, ``Aeneas.Std.IScalar.shrUncheckedInt
    , ``Aeneas.Std.IScalar.overflowingAdd, ``Aeneas.Std.IScalar.overflowingSub, ``Aeneas.Std.IScalar.overflowingMul
    , ``Aeneas.Std.IScalar.overflowingDiv, ``Aeneas.Std.IScalar.overflowingRem, ``Aeneas.Std.IScalar.overflowingNeg
    , ``Aeneas.Std.IScalar.bitAnd, ``Aeneas.Std.IScalar.bitOr, ``Aeneas.Std.IScalar.bitXor, ``Aeneas.Std.IScalar.bitNot
    , ``Aeneas.Std.IScalar.castU, ``Aeneas.Std.IScalar.castI
    , ``Aeneas.Std.UScalar.bv, ``Aeneas.Std.IScalar.bv, ``Aeneas.Std.UScalar.val, ``Aeneas.Std.IScalar.val
    , ``Aeneas.Std.UScalar.toNat, ``Aeneas.Std.IScalar.toNat, ``Aeneas.Elab.instOfNatUScalar, ``Aeneas.Elab.instOfNatIScalar
    , ``BitVec, ``BitVec.ofNat
    , `Aeneas.Stdlib.vec_new_itree, `Aeneas.Stdlib.vec_with_capacity_itree, `Aeneas.Stdlib.vec_len_itree, `Aeneas.Stdlib.vec_is_empty_itree
    , `Aeneas.Stdlib.vec_as_slice_itree, `Aeneas.Stdlib.vec_as_mut_slice_itree, `Aeneas.Stdlib.vec_drop_elems_itree, `Aeneas.Stdlib.vec_clear_itree
    , `Aeneas.Stdlib.vec_pop_itree, `Aeneas.Stdlib.vec_index_shr_itree, `Aeneas.Stdlib.vec_index_mut_itree
    , `Aeneas.Stdlib.cell_new_itree, `Aeneas.Stdlib.cell_get_itree, `Aeneas.Stdlib.cell_set_itree, `Aeneas.Stdlib.cell_replace_itree
    , `Aeneas.Stdlib.cell_get_mut_itree, `Aeneas.Stdlib.cell_get_mut_back_itree, `Aeneas.Stdlib.cell_into_inner_itree
    , `Aeneas.Stdlib.mem_replace_itree, `Aeneas.Stdlib.mem_swap_itree, `Aeneas.Stdlib.mem_take_itree
    , `Aeneas.Stdlib.slice_len_itree, `Aeneas.Stdlib.slice_index_shr_itree, `Aeneas.Stdlib.slice_index_mut_itree
    , `Aeneas.Stdlib.slice_from_raw_parts_itree, `Aeneas.Stdlib.slice_split_at_itree, `Aeneas.Stdlib.slice_split_at_mut_itree
    , `Aeneas.Stdlib.spin_mutex_new_itree, `Aeneas.Stdlib.spin_mutex_lock_itree, `Aeneas.Stdlib.spin_mutex_try_lock_itree
    , `Aeneas.Stdlib.spin_mutex_guard_deref_itree, `Aeneas.Stdlib.spin_mutex_guard_deref_mut_itree, `Aeneas.Stdlib.spin_mutex_guard_drop_itree
    , `Aeneas.Stdlib.spin_mutex_get_mut_itree, `Aeneas.Stdlib.spin_mutex_get_mut_back_itree, `Aeneas.Stdlib.spin_mutex_into_inner_itree
    , `Aeneas.Stdlib.spin_mutex_guard_deref_mut_back_itree, `Aeneas.Stdlib.spin_mutex_get_mut_back_closure_itree ]
  names.foldl (fun s n => s.insert n) {}

/-- Builds the per-function `cbvOpaqueExt` set including `baseShallowOpaqueConsts`, `extra`,
    and the `UScalar`/`IScalar` `BEq`/`LT`/`LE`/`Ord`/`Decidable` instances. -/
def buildShallowCbvOpaqueSet (extra : NameHashSet) : MetaM (Std.HashSet Name) := do
  let mut s := Lean.Meta.Tactic.Cbv.cbvOpaqueExt.getState (← getEnv)
  s := baseShallowOpaqueConsts.fold (fun acc n =>
    if Bool.or (n == ``Bind.bind) (n == ``Pure.pure) then acc else acc.insert n) s
  s := s.insert ``cast
  s := extra.fold (fun acc n => acc.insert n) s
  let uTy := mkApp2 (mkConst ``Aeneas.Std.UScalar) (toExpr (64 : Nat)) (mkConst ``MiniRust.LLBC.UIntTy.U64)
  let iTy := mkApp2 (mkConst ``Aeneas.Std.IScalar) (toExpr (64 : Nat)) (mkConst ``MiniRust.LLBC.IntTy.I64)
  let addInstHead (cur : Std.HashSet Name) (cls : Expr) : MetaM (Std.HashSet Name) := do
    try
      let inst ← synthInstance cls
      if let some nm := inst.getAppFn.constName? then
        if !(← Lean.isReducible nm) then
          return cur.insert nm
      return cur
    catch _ => return cur
  for t in [uTy, iTy] do
    s ← addInstHead s (← mkAppM ``BEq #[t])
    s ← addInstHead s (← mkAppM ``LT #[t])
    s ← addInstHead s (← mkAppM ``LE #[t])
    s ← addInstHead s (← mkAppM ``Ord #[t])
    let d ← mkAppOptM ``Inhabited.default #[some t, none]
    s ← addInstHead s (← mkAppM ``Decidable #[← mkAppM ``LT.lt #[d, d]])
    s ← addInstHead s (← mkAppM ``Decidable #[← mkAppM ``LE.le #[d, d]])
  return s

/-- Registered user-ADT carrier bijection metadata (`<Adt>.toCarrier`, `<Adt>.ofCarrier`,
    `<Adt>.ofCarrier_toCarrier`) discovered from `<Ns>`. -/
structure UserAdtIsoEntry where
  typeDeclId        : TypeDeclId := 0
  adtConst          : Name
  toCarrierConst    : Name
  ofCarrierConst    : Name
  ofToThmConst      : Name
  toOfThmConst?     : Option Name := none
  carrierMapEqConst? : Option Name := none
  deriving Inhabited

/-- Checks whether `nm` is a `WellFounded.fix`-backed carrier/signature reducer that must stay opaque
    during `Meta.whnf` and `Meta.isDefEq` (preventing `._sunfold` blowups on real-Rust crates). -/
def isWhnfBlockedCarrierName (nm : Name) : Bool :=
  nm == ``evalHiCarrierCore || nm == ``EnumCarrier || nm == ``UScalar || nm == ``IScalar ||
  nm == ``ParamTuple || nm == ``ReturnAndBackTuple || nm == ``CallSpecResult ||
  nm == ``BackClosureTuple || nm == ``mkCrateAdtCarrierMapAux || nm == ``mkCrateAdtCodec ||
  nm == ``inferSigSlots? || nm == ``SymFunSig.ofFunDecl? || nm == ``SymTy.ofLLBCTy?

def withKeepCarrierOpaque {α : Type} (m : MetaM α) : MetaM α :=
  withCanUnfoldPred (fun _ ci => pure (!isWhnfBlockedCarrierName ci.name)) m

def whnfKeepCarrier (e : Expr) : MetaM Expr := withKeepCarrierOpaque (Meta.whnf e)
def isDefEqKeepCarrier (a b : Expr) : MetaM Bool := withKeepCarrierOpaque (Meta.isDefEq a b)

/-- One-step propositional unfolding of `evalHiCarrierCore` (11 args) into a concrete head type. -/
partial def unfoldCarrierCoreStep? (adtIsos : Array UserAdtIsoEntry) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let eW ← whnfKeepCarrier e
  if !eW.isAppOfArity ``evalHiCarrierCore 11 then return none
  let args := eW.getAppArgs
  let eff := args[0]!; let krateE := args[1]!; let nT := args[2]!; let nC := args[3]!
  let tc := args[4]!; let cv := args[5]!; let lay := args[6]!; let cd := args[7]!
  let adtMapE := args[8]!; let fuelE := args[9]!; let tyE := args[10]!
  let tyW ← whnfKeepCarrier tyE
  let mkCoreStep (thm : Name) (extraArgs : Array (Option Expr)) : MetaM (Option (Expr × Expr)) := do
    let pf ← mkAppOptM thm
      (#[some eff, some krateE, some nT, some nC, some tc, some cv, some lay, some cd, some adtMapE, some fuelE] ++ extraArgs)
    let some (_, _, rhs) := (← inferType pf).eq? | return none
    return some (rhs, mkApp2 (mkConst ``id [Level.zero]) (← mkEq e rhs) pf)
  if tyW.isAppOfArity ``SymTy.scalar 1 then
    let scW ← whnfKeepCarrier tyW.appArg!
    if scW.isAppOfArity ``MiniRust.LLBC.ScalarTy.Integer 1 then
      let intW ← whnfKeepCarrier scW.appArg!
      if intW.isAppOfArity ``MiniRust.LLBC.IntegerTy.Unsigned 1 then return ← mkCoreStep ``evalHiCarrierCore_uint #[some intW.appArg!]
      if intW.isAppOfArity ``MiniRust.LLBC.IntegerTy.Signed 1 then return ← mkCoreStep ``evalHiCarrierCore_int #[some intW.appArg!]
    if scW.isConstOf ``MiniRust.LLBC.ScalarTy.Bool then return ← mkCoreStep ``evalHiCarrierCore_bool #[]
    if scW.isConstOf ``MiniRust.LLBC.ScalarTy.Char then return ← mkCoreStep ``evalHiCarrierCore_char #[]
    if scW.isAppOfArity ``MiniRust.LLBC.ScalarTy.Float 1 then return ← mkCoreStep ``evalHiCarrierCore_float #[some scW.appArg!]
  if tyW.isAppOfArity ``SymTy.rawPtr 2 then return ← mkCoreStep ``evalHiCarrierCore_rawPtr #[some (tyW.getAppArgs)[0]!, some (tyW.getAppArgs)[1]!]
  if tyW.isAppOfArity ``SymTy.fnDef 2 then return ← mkCoreStep ``evalHiCarrierCore_fnDef #[none, none, some (tyW.getAppArgs)[0]!, some (tyW.getAppArgs)[1]!]
  if tyW.isConstOf ``SymTy.never then return ← mkCoreStep ``evalHiCarrierCore_never #[]
  if tyW.isAppOfArity ``SymTy.ref 3 then let a := tyW.getAppArgs; return ← mkCoreStep ``evalHiCarrierCore_ref #[some a[0]!, some a[1]!, some a[2]!]
  if tyW.isAppOfArity ``SymTy.box 1 then return ← mkCoreStep ``evalHiCarrierCore_box #[some tyW.appArg!]
  if tyW.isAppOfArity ``SymTy.pattern 2 then let a := tyW.getAppArgs; return ← mkCoreStep ``evalHiCarrierCore_pattern #[none, some a[0]!, some a[1]!]
  if tyW.isAppOfArity ``SymTy.typeVar 1 then
    let vidE := tyW.appArg!
    return ← mkCoreStep ``evalHiCarrierCore_typeVar_lt #[some vidE, some (← mkDecideProof (← mkAppM ``LT.lt #[vidE, nT]))]
  if tyW.isAppOfArity ``SymTy.array 2 then let a := tyW.getAppArgs; return ← mkCoreStep ``evalHiCarrierCore_array #[some a[0]!, some a[1]!]
  if tyW.isAppOfArity ``SymTy.slice 1 then return ← mkCoreStep ``evalHiCarrierCore_slice #[some tyW.appArg!]
  if tyW.isAppOfArity ``SymTy.tuple 1 then
    let elemsW ← whnfKeepCarrier tyW.appArg!
    if elemsW.isAppOfArity ``List.nil 1 then return ← mkCoreStep ``evalHiCarrierCore_tuple_nil #[]
    if elemsW.isAppOfArity ``List.cons 3 then
      let ca := elemsW.getAppArgs; let t₁ := ca[1]!; let restW ← whnfKeepCarrier ca[2]!
      if restW.isAppOfArity ``List.nil 1 then return ← mkCoreStep ``evalHiCarrierCore_tuple_singleton #[some t₁]
      if restW.isAppOfArity ``List.cons 3 then let ca2 := restW.getAppArgs; return ← mkCoreStep ``evalHiCarrierCore_tuple_cons2 #[some t₁, some ca2[1]!, some ca2[2]!]
  if tyW.isAppOfArity ``SymTy.adt 5 then
    let a := tyW.getAppArgs; let idE := a[0]!; let rsE := a[1]!; let tsE := a[2]!; let csE := a[3]!; let trsE := a[4]!
    let some (adtRhs, pAdt1) ← mkCoreStep ``evalHiCarrierCore_adt #[some idE, some rsE, some tsE, some csE, some trsE] | return none
    let idW ← Meta.whnf idE
    if let some idNat := idW.rawNatLit? then
      if let some entry := adtIsos.find? (fun e => e.typeDeclId == idNat && e.carrierMapEqConst?.isSome) then
        let cmapThm := entry.carrierMapEqConst?.get!
        let argCarriersE := (adtRhs.getAppArgs)[3]!
        let rec extractListElems (l : Expr) : MetaM (Option (Array Expr)) := do
          let lW ← whnfKeepCarrier l
          if lW.isAppOfArity ``List.nil 1 then return some #[]
          if lW.isAppOfArity ``List.cons 3 then
            let la := lW.getAppArgs
            let some rest ← extractListElems la[2]! | return none
            return some (#[la[1]!] ++ rest)
          return none
        if let some elemExprs ← extractListElems argCarriersE then
          let pMap := mkAppN (mkConst cmapThm) elemExprs
          let some (_, _, optSomeT) := (← inferType pMap).eq? | return some (adtRhs, pAdt1)
          let targetT := optSomeT.appArg!
          let pSome ← mkAppOptM ``evalHiCarrierAdtRhs_of_some #[some krateE, some adtMapE, some idE, some argCarriersE, some csE, some targetT, some pMap]
          return some (targetT, mkApp2 (mkConst ``id [Level.zero]) (← mkEq e targetT) (← mkEqTrans pAdt1 pSome))
    return some (adtRhs, pAdt1)
  return none

mutual
/-- Synthesizes a kernel proof of `A = B` between two `Type 0` carrier expressions
    without ever unfolding `WellFounded.fix` in `Meta.isDefEq`. -/
partial def proveCarrierTypeEq? (adtIsos : Array UserAdtIsoEntry) (A B : Expr) : MetaM (Option Expr) := do
  if ← isDefEqKeepCarrier A B then return some (← mkEqRefl A)
  if let some (A', pA) ← unfoldCarrierCoreStep? adtIsos A then
    let some pRest ← proveCarrierTypeEq? adtIsos A' B | return none
    return some (← mkEqTrans pA pRest)
  if let some (B', pB) ← unfoldCarrierCoreStep? adtIsos B then
    let some pRest ← proveCarrierTypeEq? adtIsos A B' | return none
    return some (← mkEqTrans pRest (← mkEqSymm pB))
  let AW ← whnfKeepCarrier A; let BW ← whnfKeepCarrier B
  if AW.isAppOfArity ``Prod 2 && BW.isAppOfArity ``Prod 2 then
    let aArgs := AW.getAppArgs; let bArgs := BW.getAppArgs
    let some p1 ← proveCarrierTypeEq? adtIsos aArgs[0]! bArgs[0]! | return none
    let some p2 ← proveCarrierTypeEq? adtIsos aArgs[1]! bArgs[1]! | return none
    let f1 ← withLocalDeclD `X (mkSort (Level.succ Level.zero)) fun X => mkLambdaFVars #[X] (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) X aArgs[1]!)
    let f2 ← withLocalDeclD `Y (mkSort (Level.succ Level.zero)) fun Y => mkLambdaFVars #[Y] (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) bArgs[0]! Y)
    return some (mkApp2 (mkConst ``id [Level.zero]) (← mkEq A B) (← mkEqTrans (← mkCongrArg f1 p1) (← mkCongrArg f2 p2)))
  if AW.isAppOfArity ``List 1 && BW.isAppOfArity ``List 1 then
    let some p1 ← proveCarrierTypeEq? adtIsos AW.appArg! BW.appArg! | return none
    let f ← withLocalDeclD `X (mkSort (Level.succ Level.zero)) fun X => mkLambdaFVars #[X] (mkApp (mkConst ``List [Level.zero]) X)
    return some (mkApp2 (mkConst ``id [Level.zero]) (← mkEq A B) (← mkCongrArg f p1))
  if AW.isAppOfArity ``EnumCarrier 1 && BW.isAppOfArity ``EnumCarrier 1 then
    let some pList ← proveCarrierTypeListEq? adtIsos AW.appArg! BW.appArg! | return none
    let f ← withLocalDeclD `xs (mkApp (mkConst ``List [Level.succ Level.zero]) (mkSort (Level.succ Level.zero))) fun xs => mkLambdaFVars #[xs] (mkApp (mkConst ``EnumCarrier) xs)
    return some (mkApp2 (mkConst ``id [Level.zero]) (← mkEq A B) (← mkCongrArg f pList))
  return none

partial def proveCarrierTypeListEq? (adtIsos : Array UserAdtIsoEntry) (L₁ L₂ : Expr) : MetaM (Option Expr) := do
  if ← isDefEqKeepCarrier L₁ L₂ then return some (← mkEqRefl L₁)
  let W₁ ← whnfKeepCarrier L₁; let W₂ ← whnfKeepCarrier L₂
  if W₁.isAppOfArity ``List.nil 1 && W₂.isAppOfArity ``List.nil 1 then
    return some (mkApp2 (mkConst ``id [Level.zero]) (← mkEq L₁ L₂) (← mkEqRefl W₁))
  if W₁.isAppOfArity ``List.cons 3 && W₂.isAppOfArity ``List.cons 3 then
    let a₁ := W₁.getAppArgs; let a₂ := W₂.getAppArgs
    let some pHead ← proveCarrierTypeEq? adtIsos a₁[1]! a₂[1]! | return none
    let some pTail ← proveCarrierTypeListEq? adtIsos a₁[2]! a₂[2]! | return none
    let ty0 := mkSort (Level.succ Level.zero); let listTy0 := mkApp (mkConst ``List [Level.succ Level.zero]) ty0
    let f1 ← withLocalDeclD `X ty0 fun X => mkLambdaFVars #[X] (mkApp3 (mkConst ``List.cons [Level.succ Level.zero]) ty0 X a₁[2]!)
    let f2 ← withLocalDeclD `XS listTy0 fun XS => mkLambdaFVars #[XS] (mkApp3 (mkConst ``List.cons [Level.succ Level.zero]) ty0 a₂[1]! XS)
    return some (mkApp2 (mkConst ``id [Level.zero]) (← mkEq L₁ L₂) (← mkEqTrans (← mkCongrArg f1 pHead) (← mkCongrArg f2 pTail)))
  return none
end

/-- Propositionally unfolds `evalHiCarrier` / `evalHiCarrierCore` into its concrete carrier type in `O(1)`. -/
partial def reduceCarrierTypeExpr (adtIsos : Array UserAdtIsoEntry) (t : Expr) : MetaM (Expr × Expr) := do
  if let some (t₁, p₁) ← unfoldCarrierCoreStep? adtIsos t then
    let (t₂, p₂) ← reduceCarrierTypeExpr adtIsos t₁
    return (t₂, ← mkEqTrans p₁ p₂)
  let tW ← whnfKeepCarrier t
  if tW.isAppOfArity ``Prod 2 then
    let a := tW.getAppArgs
    let (l', pl) ← reduceCarrierTypeExpr adtIsos a[0]!; let (r', pr) ← reduceCarrierTypeExpr adtIsos a[1]!
    if l' == a[0]! && r' == a[1]! then return (t, ← mkEqRefl t)
    let ty0 := mkSort (Level.succ Level.zero)
    let f1 ← withLocalDeclD `X ty0 fun X => mkLambdaFVars #[X] (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) X a[1]!)
    let f2 ← withLocalDeclD `Y ty0 fun Y => mkLambdaFVars #[Y] (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) l' Y)
    let res := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) l' r'
    return (res, mkApp2 (mkConst ``id [Level.zero]) (← mkEq t res) (← mkEqTrans (← mkCongrArg f1 pl) (← mkCongrArg f2 pr)))
  if tW.isAppOfArity ``List 1 then
    let (e', pe) ← reduceCarrierTypeExpr adtIsos tW.appArg!
    if e' == tW.appArg! then return (t, ← mkEqRefl t)
    let f ← withLocalDeclD `X (mkSort (Level.succ Level.zero)) fun X => mkLambdaFVars #[X] (mkApp (mkConst ``List [Level.zero]) X)
    let res := mkApp (mkConst ``List [Level.zero]) e'
    return (res, mkApp2 (mkConst ``id [Level.zero]) (← mkEq t res) (← mkCongrArg f pe))
  return (t, ← mkEqRefl t)

/-- In-memory `cbv_eval` simproc cancelling `@cast A B h a` (and nested `@cast B C h₂ (@cast A B h₁ a)`)
    in `O(1)` using `isDefEqKeepCarrier` inside `cbvEntry`. -/
def shallowCastSimproc : Lean.Meta.Sym.Simp.Simproc := fun e => do
  if !e.isAppOfArity ``cast 4 then return .rfl
  let lvls := e.getAppFn.constLevels!
  let args := e.getAppArgs
  let A := args[0]!; let B := args[1]!; let h := args[2]!; let a := args[3]!
  if ← withDefault (isDefEqKeepCarrier A B) then
    let hTyped := mkApp2 (mkConst ``id [Level.zero]) (← mkEq A A) h
    let pf := mkApp3 (mkConst ``cast_same lvls) A hTyped a
    return .step (← Lean.Meta.Sym.shareCommon a) (mkApp2 (mkConst ``id [Level.zero]) (← mkEq e a) pf)
  if a.isAppOfArity ``cast 4 then
    let inArgs := a.getAppArgs
    let A₀ := inArgs[0]!; let B₀ := inArgs[1]!; let h₀ := inArgs[2]!; let a₀ := inArgs[3]!
    if ← withDefault (isDefEqKeepCarrier B₀ A) then
      let h₀Typed := mkApp2 (mkConst ``id [Level.zero]) (← mkEq A₀ A) h₀
      if ← withDefault (isDefEqKeepCarrier A₀ B) then
        let hTyped := mkApp2 (mkConst ``id [Level.zero]) (← mkEq A A₀) h
        let pf := mkAppN (mkConst ``cast_trans_same lvls) #[A₀, A, h₀Typed, hTyped, a₀]
        return .step (← Lean.Meta.Sym.shareCommon a₀) (mkApp2 (mkConst ``id [Level.zero]) (← mkEq e a₀) pf)
      else
        let pf := mkAppN (mkConst ``cast_trans_eq lvls) #[A₀, A, B, h₀Typed, h, a₀]
        let some (_, _, comb) := (← inferType pf).eq? | return .rfl
        return .step (← Lean.Meta.Sym.shareCommon comb) (mkApp2 (mkConst ``id [Level.zero]) (← mkEq e comb) pf)
  return .rfl

/-- In-memory `cbv_eval` simproc cancelling `@Eq.rec α a motive val b h` when `isDefEqKeepCarrier a b`. -/
def shallowEqRecSimproc : Lean.Meta.Sym.Simp.Simproc := fun e => do
  if !e.isAppOfArity ``Eq.rec 6 then return .rfl
  try
    let lvls := e.getAppFn.constLevels!
    let args := e.getAppArgs
    let α := args[0]!; let a := args[1]!; let motive := args[2]!
    let val := args[3]!; let b := args[4]!; let h := args[5]!
    if ← withDefault (isDefEqKeepCarrier a b) then
      let hTyped := mkApp2 (mkConst ``id [Level.zero]) (mkApp3 (mkConst ``Eq [lvls[1]!]) α a a) h
      let pf := mkAppN (mkConst ``eq_rec_same lvls) #[α, a, motive, val, hTyped]
      return .step (← Lean.Meta.Sym.shareCommon val) (mkApp2 (mkConst ``id [Level.zero]) (← mkEq e val) pf)
    return .rfl
  catch _ => return .rfl

/-- Head-reduces `Option.casesOn` / `Option.rec` on `(mkApp2 G d' hd)` after `dep_match_congr`. -/
private def reduceDepMatchRhs (opqSet : Std.HashSet Name) (e : Expr) : MetaM Expr :=
  withCanUnfoldPred (fun _ ci => pure (!opqSet.contains ci.name)) do
    let mut cur := e.headBeta.consumeMData
    for _ in [:6] do
      let next := cur.headBeta.consumeMData
      if let some r ← withDefault (reduceRecMatcher? next) then
        cur := r.headBeta.consumeMData
      else
        cur := next
        break
    return cur

/-- Fast `O(DAG)` `.mdata`-insensitive syntactic abstraction replacing exact closed occurrences of
    `target` with `.bvar` (`0` `isDefEq`/`whnf` calls). -/
private def abstractExact (root target : Expr) : Expr :=
  let target := target.consumeMData
  let tHash := target.hash
  let rec go (depth : Nat) (e : Expr) : Expr :=
    let ec := e.consumeMData
    if !ec.hasLooseBVars && ec.hash == tHash && ec == target then .bvar depth
    else match e with
      | .app f a => e.updateApp! (go depth f) (go depth a)
      | .lam _ d b _ => e.updateLambdaE! (go depth d) (go (depth + 1) b)
      | .forallE _ d b _ => e.updateForallE! (go depth d) (go (depth + 1) b)
      | .letE _ t v b _ => e.updateLetE! (go depth t) (go depth v) (go (depth + 1) b)
      | .mdata _ b => e.updateMData! (go depth b)
      | .proj _ _ b => e.updateProj! (go depth b)
      | _ => e
  go 0 root

/-- Reduces the first stuck 1-discriminant dependent `match h : d with` outside binders whose `d`
    evaluates propositionally via `evalDiscr` to a constructor `d'`. -/
private partial def tryStepDepMatch? (opqSet : Std.HashSet Name)
    (evalDiscr : Expr → MetaM (Expr × Option Expr)) (root : Expr) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let isCtor (x : Expr) : Bool :=
    match x.consumeMData.getAppFn with
    | .const c _ => match env.find? c with | some (.ctorInfo _) => true | _ => false
    | _ => false
  let visited ← IO.mkRef ({} : Std.HashSet Expr)
  let rec findAndStep (e : Expr) : MetaM (Option (Expr × Expr)) := do
    match e with
    | .lam .. | .forallE .. | .sort .. | .bvar .. | .fvar .. | .mvar .. | .lit .. => return none
    | .mdata _ b | .proj _ _ b => findAndStep b
    | .letE _ _ v _ _ => findAndStep v
    | .app .. =>
      if (← visited.get).contains e then return none
      visited.modify (·.insert e)
      if !e.hasLooseBVars && (← isProof e) then return none
      let fn := e.getAppFn; let args := e.getAppArgs
      if let .const fnName lvls := fn then
        if let some info ← getMatcherInfo? fnName then
          if info.numDiscrs == 1 && info.discrInfos.size == 1 && info.discrInfos[0]!.hName?.isSome &&
             args.size >= info.arity then
            let discrIdx := info.numParams + 1
            let d := args[discrIdx]!
            if !isCtor d then
              if let some inner ← findAndStep d then return some inner
              let (d', hd?) ← evalDiscr d
              if let some hd := hd? then
                if isCtor d' then
                  if let some (.defnInfo mdi) := env.find? fnName then
                    try
                      let baseArgs := args.extract 0 info.arity
                      let sub0 := mkAppN fn baseArgs
                      let unfolded := (mdi.value.instantiateLevelParams mdi.levelParams lvls).beta baseArgs
                      if unfolded.isApp then
                        let h₀ := unfolded.appArg!
                        let casesApp := unfolded.appFn!
                        if let .const casesName _ := casesApp.getAppFn then
                          if casesName.getString! == "casesOn" then
                            if let some (.inductInfo ival) := env.find? casesName.getPrefix then
                              let scrutIdx := ival.numParams + 1
                              let casesArgs := casesApp.getAppArgs
                              if ival.numIndices == 0 && casesArgs.size == scrutIdx + 1 + ival.ctors.length then
                                let motive := casesArgs[ival.numParams]!.consumeMData
                                let nonDepR :=
                                  match motive with
                                  | .lam _ _ (.lam _ _ motBody _) _ => !motBody.hasLooseBVar 0 && !motBody.hasLooseBVar 1
                                  | _ => false
                                if nonDepR && casesArgs[scrutIdx]!.consumeMData == d.consumeMData then
                                  let D ← inferType d; let R ← inferType sub0
                                  let u ← getLevel D; let v ← getLevel R
                                  let F ← withLocalDeclD `_dx D fun dx => do
                                    withLocalDeclD `_dh (← mkEq d dx) fun dh =>
                                      mkLambdaFVars #[dx, dh] (mkApp (mkAppN casesApp.getAppFn (casesArgs.set! scrutIdx dx)) dh)
                                  let pSub := mkAppN (mkConst ``dep_match_congr [u, v]) #[D, R, d, d', F, h₀, hd]
                                  let rhsRed ← reduceDepMatchRhs opqSet (mkApp (mkAppN casesApp.getAppFn (casesArgs.set! scrutIdx d')) hd)
                                  let pSubT := mkApp2 (mkConst ``id [Level.zero]) (← mkEq sub0 rhsRed) pSub
                                  let abst := abstractExact root sub0
                                  if abst.hasLooseBVar 0 then
                                    let curNext := abst.instantiate1 rhsRed
                                    let pFull ← mkCongrArg (Expr.lam `_dm R abst .default) pSubT
                                    return some (curNext, mkApp2 (mkConst ``id [Level.zero]) (← mkEq root curNext) pFull)
                    catch _ => pure ()
      for a in args do
        if let some r ← findAndStep a then return some r
      if !fn.isConst then return ← findAndStep fn
      return none
    | _ => return none
  findAndStep root

/-- Pre-phase `cbv` simproc stripping `.mdata` wrappers produced by `reduceRecMatcher?` before `simpStep`. -/
def shallowStripMDataSimproc : Lean.Meta.Sym.Simp.Simproc := fun e => do
  match e with | .mdata _ b => let b' ← Lean.Meta.Sym.shareCommon b; return .step b' (← Lean.Meta.Sym.mkEqRefl b') | _ => return .rfl

/-- Proof-producing single-pass call-by-value reduction (`cbvEntry` + `tryStepDepMatch?`). -/
def shallowCbv (opqSet : Std.HashSet Name) (e : Expr) : MetaM (Expr × Expr) := do
  if opqSet.isEmpty then return (e, ← mkEqRefl e)
  let iteKeys : Array DiscrTree.Key := #[.const ``ite 5, .star, .star, .star, .star, .star]
  let diteKeys : Array DiscrTree.Key := #[.const ``dite 5, .star, .star, .star, .star, .star]
  let castKeys : Array DiscrTree.Key := #[.const ``cast 4, .star, .star, .star, .star]
  let eqRecKeys : Array DiscrTree.Key := #[.const ``Eq.rec 6, .star, .star, .star, .star, .star, .star]
  let savedOpq := Lean.Meta.Tactic.Cbv.cbvOpaqueExt.getState (← getEnv)
  let savedSp := Lean.Meta.Tactic.Cbv.cbvSimprocExtension.getState (← getEnv)
  let mctx ← getMCtx
  let dummyIte := mkApp5 (mkConst ``ite [Level.one]) (mkConst ``Nat) (mkConst ``True) (mkConst ``instDecidableTrue) (toExpr (0:Nat)) (toExpr (1:Nat))
  let dummyDIte := mkApp5 (mkConst ``dite [Level.one]) (mkConst ``Nat) (mkConst ``True) (mkConst ``instDecidableTrue) (mkConst ``Nat) (mkConst ``Nat)
  let mut newSp := ((savedSp.addCore #[.other] `_shallowStripMDataOther .pre shallowStripMDataSimproc).addCore
    castKeys `_shallowCastSimproc .eval shallowCastSimproc).addCore
    eqRecKeys `_shallowEqRecSimproc .eval shallowEqRecSimproc
  for (tag, dm, ks) in [(`_wIte, dummyIte, iteKeys), (`_wDIte, dummyDIte, diteKeys)] do
    for ent in Lean.Meta.Sym.getMatch mctx savedSp.pre dm do
      newSp := (newSp.erase ent.declName).addCore ks tag .pre fun x => do
        match x with
        | .mdata _ b => let b' ← Lean.Meta.Sym.shareCommon b; return .step b' (← Lean.Meta.Sym.mkEqRefl b')
        | _ => ent.proc x
  let finalSp := newSp
  modifyEnv fun env =>
    let env := Lean.Meta.Tactic.Cbv.cbvOpaqueExt.modifyState env (fun _ => opqSet)
    Lean.Meta.Tactic.Cbv.cbvSimprocExtension.modifyState env (fun _ => finalSp)
  let rec evalLoop (fuel : Nat) (t : Expr) : MetaM (Expr × Option Expr) := do
    let mut cur := t
    let mut totPf? : Option Expr := none
    let chainPf (step : Expr) (curP : Option Expr) : MetaM (Option Expr) := do
      match curP with | none => pure (some step) | some p => pure (some (← mkEqTrans p step))
    for _ in [:fuel] do
      match ← Lean.Meta.Tactic.Cbv.cbvEntry cur with
      | .rfl .. => pure ()
      | .step next stepPf .. =>
        totPf? ← chainPf (mkApp2 (mkConst ``id [Level.zero]) (← mkEq cur next) stepPf) totPf?
        cur := next
      if fuel > 3 then
        if let some (dmNext, dmPf) ← tryStepDepMatch? opqSet (evalLoop 3) cur then
          totPf? ← chainPf dmPf totPf?
          cur := dmNext
        else break
      else break
    return (cur, totPf?)
  try
    withOptions (fun opts => Lean.Meta.Tactic.Cbv.cbv.maxSteps.set opts 1000000) do
      let (cur, totPf?) ← evalLoop 8 e
      return (cur, ← totPf?.getDM (mkEqRefl e))
  finally
    modifyEnv fun env =>
      let env := Lean.Meta.Tactic.Cbv.cbvOpaqueExt.modifyState env (fun _ => savedOpq)
      Lean.Meta.Tactic.Cbv.cbvSimprocExtension.modifyState env (fun _ => savedSp)

/-- Check whether `nm` should remain opaque during `whnf` (only applied when `nm` is NOT applied
    to all-concrete scalar literals, handled selectively via `withOpaqueConsts`). -/
def isShallowOpaqueName (extra : NameHashSet) (nm : Name) : Bool :=
  Bool.or (baseShallowOpaqueConsts.contains nm)
    (Bool.or (extra.contains nm)
      (match nm with
       | .str _ s => s.endsWith "_itree"
       | _ => false))

/-- Run `m` inside `MetaM` keeping `baseShallowOpaqueConsts ∪ extra` and carrier reducers opaque during `whnf`. -/
def withOpaqueConsts {α : Type} (extra : NameHashSet) (m : MetaM α) : MetaM α :=
  withCanUnfoldPred (fun _ cinfo =>
    pure (!isShallowOpaqueName extra cinfo.name && !isWhnfBlockedCarrierName cinfo.name)) m

/-- Weak-head normal form under `withOpaqueConsts extra`. -/
def shallowWhnf (extra : NameHashSet) (e : Expr) : MetaM Expr :=
  withOpaqueConsts extra (Meta.whnf e)

/-- Check if `p` is syntactically `Eq.refl _`. -/
def isReflProof (p : Expr) : Bool :=
  p.isAppOfArity ``Eq.refl 2

/-- Fast `mkEqTrans` avoiding redundant `Eq.trans (Eq.refl _) p` or `Eq.trans p (Eq.refl _)`. -/
def mkEqTransFast (p₁ p₂ : Expr) : MetaM Expr := do
  if isReflProof p₁ then return p₂
  if isReflProof p₂ then return p₁
  mkEqTrans p₁ p₂

/-- Fast `mkCongrArg` skipping `Eq.refl`. -/
def mkCongrArgFast (f p : Expr) : MetaM Expr := do
  if isReflProof p then
    let arg := (p.getAppArgs)[1]!
    mkEqRefl (f.beta #[arg])
  else
    mkCongrArg f p

/-- Configuration & local hypothesis state threaded through `normalizeCharonITree`. -/
structure ShallowNormConfig where
  effExpr      : Expr
  extraOpaque  : NameHashSet := {}
  cbvOpaqueSet : Std.HashSet Name := {}
  adtIsos      : Array UserAdtIsoEntry := #[]
  /-- Local rewrite hypotheses `(lhsPattern, rhsExpr, eqPfExpr)` for symbolic `env.vals σ τ`
      lookups inside loop bodies and post-loop continuations. -/
  localRewrites : Array (Expr × Expr × Expr) := #[]
  loopStatesRef? : Option (IO.Ref (List (SymState × Option SymState))) := none
  allLoopStates  : List (SymState × Option SymState) := []
  fnCtx?       : Option (Crate × FunDecl × InitSymResult × Expr) := none
  symTyListIsoFn? : Option (List SymTy → MetaM (Expr × Expr × Expr)) := none
  alreadyCbv   : Bool := false

end OpaqueWhnfAndProofBuilders

/-! ## Section 3: Pure Expression Simplifier (`cast_same`, Relational Ops, `ofCarrier`/`toCarrier`, & Closures) -/

section SimplifyAndNormalize

/-- Checks if `e` contains any loose bound variables or matches a known `ord_compare_*` pattern,
    returning `some (cleanBoolExpr, eqPf)` when `e` is `(compare l.val r.val == .lt)` etc. -/
private def simplifyOrdCompare? (extra : NameHashSet) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  -- Match `BEq.beq Ordering _ (Ord.compare _ (UScalar.val l) (UScalar.val r)) Ordering.*`
  -- or `bne Ordering _ (Ord.compare _ (UScalar.val l) (UScalar.val r)) Ordering.*`.
  let (isBne, cmpExpr, ordTag) ←
    if e.isAppOfArity ``BEq.beq 4 then
      let args := e.getAppArgs
      if !(args[0]!).isConstOf ``Ordering then return none
      pure (false, args[2]!, args[3]!)
    else if e.isAppOfArity ``bne 4 then
      let args := e.getAppArgs
      if !(args[0]!).isConstOf ``Ordering then return none
      pure (true, args[2]!, args[3]!)
    else
      return none
  let ordTagW ← shallowWhnf extra ordTag
  let .const ordTagName _ := ordTagW.getAppFn | return none
  if !cmpExpr.isAppOfArity ``compare 4 then return none
  let cArgs := cmpExpr.getAppArgs
  let lhsVal ← shallowWhnf extra cArgs[2]!
  let rhsVal ← shallowWhnf extra cArgs[3]!
  if lhsVal.isAppOfArity ``UScalar.val 3 && rhsVal.isAppOfArity ``UScalar.val 3 then
    let lArgs := lhsVal.getAppArgs
    let rArgs := rhsVal.getAppArgs
    let pb := lArgs[0]!; let uty := lArgs[1]!
    let l := lArgs[2]!; let r := rArgs[2]!
    if !((← isDefEq pb rArgs[0]!) && (← isDefEq uty rArgs[1]!)) then return none
    let thm? : Option Name :=
      match isBne, ordTagName with
      | false, ``Ordering.eq => some ``ord_compare_eq_beq_u
      | true,  ``Ordering.eq => some ``ord_compare_ne_bne_u
      | false, ``Ordering.lt => some ``ord_compare_lt_u
      | true,  ``Ordering.gt => some ``ord_compare_le_u
      | false, ``Ordering.gt => some ``ord_compare_gt_u
      | true,  ``Ordering.lt => some ``ord_compare_ge_u
      | _, _ => none
    let some thm := thm? | return none
    let pf ← mkAppOptM thm #[some pb, some uty, some l, some r]
    let some (_, _, rhs) := (← inferType pf).eq? | return none
    return some (rhs, pf)
  else if lhsVal.isAppOfArity ``IScalar.val 3 && rhsVal.isAppOfArity ``IScalar.val 3 then
    let lArgs := lhsVal.getAppArgs
    let rArgs := rhsVal.getAppArgs
    let pb := lArgs[0]!; let ity := lArgs[1]!
    let l := lArgs[2]!; let r := rArgs[2]!
    if !((← isDefEq pb rArgs[0]!) && (← isDefEq ity rArgs[1]!)) then return none
    let thm? : Option Name :=
      match isBne, ordTagName with
      | false, ``Ordering.eq => some ``ord_compare_eq_beq_i
      | true,  ``Ordering.eq => some ``ord_compare_ne_bne_i
      | false, ``Ordering.lt => some ``ord_compare_lt_i
      | true,  ``Ordering.gt => some ``ord_compare_le_i
      | false, ``Ordering.gt => some ``ord_compare_gt_i
      | true,  ``Ordering.lt => some ``ord_compare_ge_i
      | _, _ => none
    let some thm := thm? | return none
    let pf ← mkAppOptM thm #[some pb, some ity, some l, some r]
    let some (_, _, rhs) := (← inferType pf).eq? | return none
    return some (rhs, pf)
  else
    return none

/-- Finds a closed-in-bvars non-constructor expression `scrut` inside `e` occurring as
    `<Adt>.toCarrier ... scrut` where `<Adt>` is a registered user inductive type (e.g. `.fvar o`
    or `Prod.fst s`), used to split symbolic enum/struct matches cleanly via `<Adt>.casesOn`. -/
private partial def findStuckToCarrierExpr? (env : Environment) (cfg : ShallowNormConfig) (e : Expr) :
    Option (Expr × UserAdtIsoEntry × Array Expr) :=
  go e
where
  isCtorHead (x : Expr) : Bool :=
    match x.consumeMData.getAppFn with
    | .const nm _ =>
      match env.find? nm with
      | some (.ctorInfo _) => true
      | _ => false
    | _ => false
  go (cur : Expr) : Option (Expr × UserAdtIsoEntry × Array Expr) :=
    let cur := cur.consumeMData
    let direct? : Option (Expr × UserAdtIsoEntry × Array Expr) :=
      match cur.getAppFn with
      | .const fnName _ =>
        if let some iso := cfg.adtIsos.find? (fun entry => entry.toCarrierConst == fnName) then
          match env.find? iso.adtConst with
          | some (.inductInfo ival) =>
            let args := cur.getAppArgs
            if h : args.size == ival.numParams + 1 then
              let scrut := (args[ival.numParams]'(by simp [beq_iff_eq] at h; omega)).consumeMData
              if !scrut.hasLooseBVars && !isCtorHead scrut then
                some (scrut, iso, args.pop)
              else none
            else none
          | _ => none
        else if Bool.or (fnName.getString! == "casesOn") (fnName.getString! == "rec") then
          let isRec := fnName.getString! == "rec"
          let indName := fnName.getPrefix
          match cfg.adtIsos.find? (fun entry => entry.adtConst == indName), env.find? indName with
          | some iso, some (.inductInfo ival) =>
            let totalArity := ival.numParams + 1 + ival.numIndices + 1 + ival.ctors.length
            let args := cur.getAppArgs
            if ival.numIndices == 0 && args.size == totalArity then
              let motive := args[ival.numParams]!.consumeMData
              let isITreeMotive :=
                match motive with
                | .lam _ _ b _ => Aeneas.ITree.Delab.isITreeTy b
                | _ => false
              let scrutIdx := if isRec then totalArity - 1 else ival.numParams + 1
              let scrut := args[scrutIdx]!.consumeMData
              if !isITreeMotive && !scrut.hasLooseBVars && !isCtorHead scrut then
                some (scrut, iso, args.extract 0 ival.numParams)
              else none
            else none
          | _, _ => none
        else none
      | _ => none
    direct?.orElse fun _ =>
      match cur with
      | .app f a => (go f).orElse (fun _ => go a)
      | .proj _ _ inner => go inner
      | .mdata _ inner => go inner
      | _ => none

/-- Recognizes `@Bind.bind (ITree E) inst α β u k` or `@ITree.ITree.bind α E β u k`,
    returning `(E, α, β, u, k)`. -/
def matchITreeBind? (e : Expr) : Option (Expr × Expr × Expr × Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Bind.bind 6 then
    let args := e.getAppArgs
    let m := (args[0]!).consumeMData
    if m.isAppOfArity ``_root_.ITree.ITree 1 then
      some (m.appArg!, args[2]!, args[3]!, args[4]!, args[5]!)
    else
      none
  else if e.isAppOfArity ``_root_.ITree.ITree.bind 5 then
    let args := e.getAppArgs
    some (args[1]!, args[0]!, args[2]!, args[3]!, args[4]!)
  else
    none

/-- Recognizes `@Pure.pure (ITree E) inst α r` or `@ITree.ITree.ret E α r`, returning `(E, α, r, isRet)`. -/
def matchITreePure? (e : Expr) : Option (Expr × Expr × Expr × Bool) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Pure.pure 4 then
    let args := e.getAppArgs
    let m := (args[0]!).consumeMData
    if m.isAppOfArity ``_root_.ITree.ITree 1 then
      some (m.appArg!, args[2]!, args[3]!, false)
    else
      none
  else if e.isAppOfArity ``_root_.ITree.ITree.ret 3 then
    let args := e.getAppArgs
    some (args[0]!, args[1]!, args[2]!, true)
  else
    none

/-- Constructs `@Pure.pure (ITree E) _ α v`. -/
def mkITreePure (eff α v : Expr) : MetaM Expr := do
  mkAppOptM ``Pure.pure #[some (← mkAppM ``_root_.ITree.ITree #[eff]), none, some α, some v]

/-- Constructs `@Bind.bind (ITree E) _ α β u k`. -/
def mkITreeBind (eff α β u k : Expr) : MetaM Expr := do
  mkAppOptM ``Bind.bind #[some (← mkAppM ``_root_.ITree.ITree #[eff]), none, some α, some β, some u, some k]

/-- Proves `val = toRaw (ofRaw val)` when `rTyW` is `EnumCarrier [Unit, T]` and `toRaw`/`ofRaw`
    compute on the two constructors by `rfl`. -/
def tryEnumCarrierTwoUnitSymm? (toRaw ofRaw rTyW val : Expr) : MetaM (Option Expr) := do
  if !rTyW.isAppOfArity ``EnumCarrier 1 then return none
  try
    let listArg := rTyW.appArg!
    let innerT := ((listArg.getAppArgs)[1]!).getAppArgs[1]!
    let fin2 := mkApp (mkConst ``Fin) (toExpr (2 : Nat))
    let famFn ← withLocalDeclD `i fin2 fun i => do
      mkLambdaFVars #[i] (← mkAppOptM ``List.get #[some (mkSort (Level.succ Level.zero)), some listArg, some i])
    let fin0 ← mkAppOptM ``Fin.mk
      #[some (toExpr (2 : Nat)), some (toExpr (0 : Nat)),
        some (mkApp (mkConst ``Nat.zero_lt_succ) (toExpr (1 : Nat)))]
    let fin1 ← mkAppOptM ``Fin.mk
      #[some (toExpr (2 : Nat)), some (toExpr (1 : Nat)),
        some (mkApp3 (mkConst ``Nat.succ_lt_succ) (toExpr (0 : Nat)) (toExpr (1 : Nat))
          (mkApp (mkConst ``Nat.zero_lt_succ) (toExpr (0 : Nat))))]
    let c0 ← mkAppOptM ``Sigma.mk #[some fin2, some famFn, some fin0, some (mkConst ``Unit.unit)]
    let h0 ← mkEqRefl c0
    let h1 ← withLocalDeclD `v innerT fun v => do
      let c1 ← mkAppOptM ``Sigma.mk #[some fin2, some famFn, some fin1, some v]
      mkLambdaFVars #[v] (← mkEqRefl c1)
    let pRt ← mkAppOptM ``enumCarrier_two_unit_roundtrip
      #[none, some innerT, some toRaw, some ofRaw, some h0, some h1, some val]
    return some (← mkEqSymm pRt)
  catch _ =>
    return none

/-- Checks if `k` is an eta-equivalent identity return lambda `fun x => pure x` / `fun x => ITree.ret x`. -/
def isIdentityPureCont (k : Expr) : Bool :=
  match k.consumeMData with
  | .lam _ _ body _ =>
    match matchITreePure? body with
    | some (_, _, r, _) => r.consumeMData == .bvar 0
    | none => false
  | _ => false

private def mkRightProdVals (tys vals : Array Expr) : MetaM Expr := do
  if vals.isEmpty then return mkConst ``Unit.unit
  let mut acc := vals.back!
  let mut accTy := tys.back!
  for i in [:vals.size - 1] do
    let idx := vals.size - 2 - i
    acc ← mkAppOptM ``Prod.mk #[some tys[idx]!, some accTy, some vals[idx]!, some acc]
    accTy ← mkAppM ``Prod #[tys[idx]!, accTy]
  return acc

private def mkConjProof (pfs : Array Expr) : MetaM Expr := do
  if pfs.isEmpty then return mkConst ``True.intro
  let mut acc := pfs.back!
  for i in [:pfs.size - 1] do
    let idx := pfs.size - 2 - i
    acc ← mkAppM ``And.intro #[pfs[idx]!, acc]
  return acc

mutual

/-- Simplifies a non-`ITree` value or pure sub-expression `e`, eliminating `cast`s (`cast_same`),
    `<Adt>.ofCarrier (<Adt>.toCarrier x)` roundtrips, `ord_compare_*` scalar comparisons,
    `(b == true)`, and normalizing inside every `ITree`-returning backward closure (`fun x' => ...`). -/
partial def simplifyValueExpr (cfg : ShallowNormConfig) (e : Expr) : MetaM (Expr × Expr) := do
  -- 0. Check if `e` has an `ITree` arrow type (`In → ITree E Out`, a backward closure!):
  let ty ← inferType e
  let tyW ← shallowWhnf cfg.extraOpaque ty
  if let .forallE nm dom cod .default := tyW then
    if !cod.hasLooseBVar 0 && Aeneas.ITree.Delab.isITreeTy (← shallowWhnf cfg.extraOpaque cod) then
      let cleanNm := if nm.eraseMacroScopes.isAnonymous then `x' else nm
      return ← withLocalDeclD cleanNm dom fun x' => do
        let appExpr := e.beta #[x']
        let (bodyClean, pfBody) ← normalizeCharonITree { cfg with alreadyCbv := false } appExpr
        let lamClean ← mkLambdaFVars #[x'] bodyClean
        let lamRaw ← mkLambdaFVars #[x'] appExpr
        let pfFunext ← mkLambdaFVars #[x'] pfBody
        let pfExt ← mkAppOptM ``funext #[some dom, some (← mkLambdaFVars #[x'] cod), some lamRaw, some lamClean, some pfFunext]
        -- Note `e` and `lamRaw` are defEq by eta!
        let eqTy ← mkEq e lamClean
        let pfTyped := mkApp2 (mkConst ``id [Level.zero]) eqTy pfExt
        return (lamClean, pfTyped)

  let (eCbv, pfCbv) ← if cfg.alreadyCbv then pure (e, ← mkEqRefl e) else shallowCbv cfg.cbvOpaqueSet e
  let cfg := { cfg with alreadyCbv := true }
  let eW ← shallowWhnf cfg.extraOpaque eCbv
  let wrapValDefEq (res pfW : Expr) : MetaM (Expr × Expr) := do
    let pfMid := mkApp2 (mkConst ``id [Level.zero]) (← mkEq eCbv res) pfW
    let pTot ← mkEqTransFast pfCbv pfMid
    return (res, mkApp2 (mkConst ``id [Level.zero]) (← mkEq e res) pTot)

  -- 0b. Preserve user-facing scalar `==`, `!=`, and `decide (l < r)` / `decide (l ≤ r)` without unfolding `.bv`:
  if eW.isAppOfArity ``Bool.not 1 && (eW.appArg!).isAppOfArity ``BEq.beq 4 then
    let bArgs := (eW.appArg!).getAppArgs
    let tyArgW ← whnfKeepCarrier bArgs[0]!
    if Bool.or (tyArgW.isAppOfArity ``UScalar 2) (tyArgW.isAppOfArity ``IScalar 2) then
      let (l', pl) ← simplifyValueExpr cfg bArgs[2]!
      let (r', pr) ← simplifyValueExpr cfg bArgs[3]!
      let lvls := (eW.appArg!).getAppFn.constLevels!
      let bneFn := mkConst ``bne lvls
      let f1 ← withLocalDeclD `z bArgs[0]! fun z => mkLambdaFVars #[z] (mkApp4 bneFn bArgs[0]! bArgs[1]! z bArgs[3]!)
      let f2 ← withLocalDeclD `z bArgs[0]! fun z => mkLambdaFVars #[z] (mkApp4 bneFn bArgs[0]! bArgs[1]! l' z)
      let p12 ← mkEqTransFast (← mkCongrArgFast f1 pl) (← mkCongrArgFast f2 pr)
      return ← wrapValDefEq (mkApp4 bneFn bArgs[0]! bArgs[1]! l' r') p12
  if Bool.or (eW.isAppOfArity ``BEq.beq 4) (eW.isAppOfArity ``bne 4) then
    let args := eW.getAppArgs
    let tyArgW ← whnfKeepCarrier args[0]!
    if Bool.or (tyArgW.isAppOfArity ``UScalar 2) (tyArgW.isAppOfArity ``IScalar 2) then
      let (l', pl) ← simplifyValueExpr cfg args[2]!
      let (r', pr) ← simplifyValueExpr cfg args[3]!
      let f1 ← withLocalDeclD `z args[0]! fun z => mkLambdaFVars #[z] (mkApp4 eW.getAppFn args[0]! args[1]! z args[3]!)
      let f2 ← withLocalDeclD `z args[0]! fun z => mkLambdaFVars #[z] (mkApp4 eW.getAppFn args[0]! args[1]! l' z)
      let p12 ← mkEqTransFast (← mkCongrArgFast f1 pl) (← mkCongrArgFast f2 pr)
      return ← wrapValDefEq (mkApp4 eW.getAppFn args[0]! args[1]! l' r') p12
  if eW.isAppOfArity ``Decidable.decide 2 then
    let propArg := (eW.getAppArgs)[0]!
    if Bool.or (propArg.isAppOfArity ``LT.lt 4) (propArg.isAppOfArity ``LE.le 4) then
      let pArgs := propArg.getAppArgs
      let tyArgW ← whnfKeepCarrier pArgs[0]!
      if Bool.or (tyArgW.isAppOfArity ``UScalar 2) (tyArgW.isAppOfArity ``IScalar 2) then
        return ← wrapValDefEq eW (← mkEqRefl eW)

  -- 1. Check `@cast u A B h x` (including nested `cast h₂ (cast h₁ a)` & `Prod`/`EnumCarrier` push-through!):
  if eW.isAppOfArity ``cast 4 then
    let lvls := eW.getAppFn.constLevels!
    let args := eW.getAppArgs
    let A := args[0]!; let B := args[1]!; let h := args[2]!; let x := args[3]!
    let (x', px) ← simplifyValueExpr cfg x
    let castF ← withLocalDeclD `z A fun z => mkLambdaFVars #[z] (mkApp4 (mkConst ``cast lvls) A B h z)
    let pCongr ← mkCongrArgFast castF px
    if ← isDefEqKeepCarrier A B then
      let eqAA ← mkEq A A
      let h' := mkApp2 (mkConst ``id [Level.zero]) eqAA h
      let pCast := mkApp3 (mkConst ``cast_same lvls) A h' x'
      return ← wrapValDefEq x' (← mkEqTransFast pCongr pCast)
    let xW ← shallowWhnf cfg.extraOpaque x'
    if xW.isAppOfArity ``cast 4 then
      let inArgs := xW.getAppArgs
      let A₀ := inArgs[0]!; let B₀ := inArgs[1]!; let h₀ := inArgs[2]!; let a₀ := inArgs[3]!
      if ← isDefEqKeepCarrier B₀ A then
        let h₀Typed := mkApp2 (mkConst ``id [Level.zero]) (← mkEq A₀ A) h₀
        if ← isDefEqKeepCarrier A₀ B then
          let hTyped := mkApp2 (mkConst ``id [Level.zero]) (← mkEq A A₀) h
          let pTransSame := mkAppN (mkConst ``cast_trans_same lvls) #[A₀, A, h₀Typed, hTyped, a₀]
          let p12 ← mkEqTransFast pCongr pTransSame
          let (aClean, pA) ← simplifyValueExpr cfg a₀
          return ← wrapValDefEq aClean (← mkEqTransFast p12 pA)
        else
          let pCombine := mkAppN (mkConst ``cast_trans_eq lvls) #[A₀, A, B, h₀Typed, h, a₀]
          let some (_, _, combinedCast) := (← inferType pCombine).eq? | unreachable!
          let p12 ← mkEqTransFast pCongr pCombine
          -- If `a₀` is `Prod.mk` or `Sigma.mk` (`EnumCarrier`), push the combined cast inside!
          let a₀W ← shallowWhnf cfg.extraOpaque a₀
          if Bool.or (a₀W.isAppOfArity ``Prod.mk 4) (a₀W.isAppOfArity ``Sigma.mk 4) then
            let (pushedClean, pPush) ← simplifyValueExpr cfg combinedCast
            return ← wrapValDefEq pushedClean (← mkEqTransFast p12 pPush)
          return ← wrapValDefEq combinedCast p12
    -- Push `cast` through `Prod.mk`:
    let AW ← whnfKeepCarrier A
    let BW ← whnfKeepCarrier B
    if xW.isAppOfArity ``Prod.mk 4 && AW.isAppOfArity ``Prod 2 && BW.isAppOfArity ``Prod 2 then
      let pArgs := xW.getAppArgs
      let aTys := AW.getAppArgs; let bTys := BW.getAppArgs
      if let (some h₁, some h₂) := (← proveCarrierTypeEq? cfg.adtIsos aTys[0]! bTys[0]!,
                                     ← proveCarrierTypeEq? cfg.adtIsos aTys[1]! bTys[1]!) then
        let hProdTyped := mkApp2 (mkConst ``id [Level.zero]) (← mkEq AW BW) h
        let pPush ← mkAppOptM ``cast_prod_mk
          #[some aTys[0]!, some aTys[1]!, some bTys[0]!, some bTys[1]!, some h₁, some h₂,
            some hProdTyped, some pArgs[2]!, some pArgs[3]!]
        let some (_, _, pushed) := (← inferType pPush).eq? | unreachable!
        let (cleanP, pCleanP) ← simplifyValueExpr cfg pushed
        return ← wrapValDefEq cleanP (← mkEqTransFast (← mkEqTransFast pCongr pPush) pCleanP)
    -- Push `cast` through `Sigma.mk` on `EnumCarrier`:
    if xW.isAppOfArity ``Sigma.mk 4 && AW.isAppOfArity ``EnumCarrier 1 && BW.isAppOfArity ``EnumCarrier 1 then
      let sArgs := xW.getAppArgs
      let ts₁ := AW.appArg!; let ts₂ := BW.appArg!
      if let some hTs ← proveCarrierTypeListEq? cfg.adtIsos ts₁ ts₂ then
        let hEnumTyped := mkApp2 (mkConst ``id [Level.zero]) (← mkEq AW BW) h
        let pPush ← mkAppOptM ``cast_enumCarrier_mk
          #[some ts₁, some ts₂, some hTs, some hEnumTyped, some sArgs[2]!, some sArgs[3]!]
        let some (_, _, pushed) := (← inferType pPush).eq? | unreachable!
        let (cleanS, pCleanS) ← simplifyValueExpr cfg pushed
        return ← wrapValDefEq cleanS (← mkEqTransFast (← mkEqTransFast pCongr pPush) pCleanS)
    return ← wrapValDefEq (mkApp4 (mkConst ``cast lvls) A B h x') pCongr

  if eW.isAppOfArity ``Eq.rec 6 then
    let lvls := eW.getAppFn.constLevels!
    let args := eW.getAppArgs
    if ← isDefEqKeepCarrier args[1]! args[4]! then
      let h' := mkApp2 (mkConst ``id [Level.zero]) (mkApp3 (mkConst ``Eq [lvls[1]!]) args[0]! args[1]! args[1]!) args[5]!
      let pRec := mkAppN (mkConst ``eq_rec_same lvls) #[args[0]!, args[1]!, args[2]!, args[3]!, h']
      let (vClean, pV) ← simplifyValueExpr cfg args[3]!
      return ← wrapValDefEq vClean (← mkEqTransFast pRec pV)
    if args[0]! == mkSort (Level.succ Level.zero) then
      if let .lam nm dom (.lam _ _ body _) bi := args[2]!.consumeMData then
        if !body.hasLooseBVar 0 then
          let fLam := Expr.lam nm dom (body.lowerLooseBVars 1 1) bi
          if let some pToCast ← try (some <$> mkAppOptM ``eq_ndrec_to_cast #[some fLam, some args[1]!, some args[4]!, some args[5]!, some args[3]!]) catch _ => pure none then
            let some (_, _, castE) := (← inferType pToCast).eq? | unreachable!
            let (cClean, pC) ← simplifyValueExpr cfg castE
            return ← wrapValDefEq cClean (← mkEqTransFast pToCast pC)

  -- 2. Check `Prod.mk α β a b`:
  if eW.isAppOfArity ``Prod.mk 4 then
    let args := eW.getAppArgs
    let α := args[0]!; let β := args[1]!; let a := args[2]!; let b := args[3]!
    let (a', pa) ← simplifyValueExpr cfg a
    let (b', pb) ← simplifyValueExpr cfg b
    let clean ← mkAppOptM ``Prod.mk #[some α, some β, some a', some b']
    let f1 ← withLocalDeclD `z1 α fun z1 => mkLambdaFVars #[z1] (mkAppN (eW.getAppFn) #[α, β, z1, b])
    let f2 ← withLocalDeclD `z2 β fun z2 => mkLambdaFVars #[z2] (mkAppN (eW.getAppFn) #[α, β, a', z2])
    let p1 ← mkCongrArgFast f1 pa
    let p2 ← mkCongrArgFast f2 pb
    let p12 ← mkEqTransFast p1 p2
    return ← wrapValDefEq clean p12

  -- 3. Check `Sum.inl` / `Sum.inr`:
  if eW.isAppOfArity ``Sum.inl 3 then
    let args := eW.getAppArgs
    let (a', pa) ← simplifyValueExpr cfg args[2]!
    let clean := mkApp3 eW.getAppFn args[0]! args[1]! a'
    let f ← withLocalDeclD `z args[0]! fun z => mkLambdaFVars #[z] (mkApp3 eW.getAppFn args[0]! args[1]! z)
    let p ← mkCongrArgFast f pa
    return ← wrapValDefEq clean p
  if eW.isAppOfArity ``Sum.inr 3 then
    let args := eW.getAppArgs
    let (b', pb) ← simplifyValueExpr cfg args[2]!
    let clean := mkApp3 eW.getAppFn args[0]! args[1]! b'
    let f ← withLocalDeclD `z args[1]! fun z => mkLambdaFVars #[z] (mkApp3 eW.getAppFn args[0]! args[1]! z)
    let p ← mkCongrArgFast f pb
    return ← wrapValDefEq clean p

  -- 4. Check `<Adt>.ofCarrier ... arg` (on `eW` so `CarrierIso.ofRaw` unfolding is caught!):
  if let .const fnName _ := eW.getAppFn then
    if let some iso := cfg.adtIsos.find? (fun entry => entry.ofCarrierConst == fnName) then
      let args := eW.getAppArgs
      if !args.isEmpty then
        let carrierArg := args.back!
        let tyParams := args.pop
        let (cSimp, pcSimp) ← simplifyValueExpr cfg carrierArg
        if cSimp.getAppFn.isConstOf iso.toCarrierConst && cSimp.getAppNumArgs == args.size then
          let innerVal := cSimp.appArg!
          let fOf ← withLocalDeclD `c (← inferType carrierArg) fun c =>
            mkLambdaFVars #[c] (mkApp (mkAppN eW.getAppFn tyParams) c)
          let p1 ← mkCongrArgFast fOf pcSimp
          let p2 ← mkAppM iso.ofToThmConst #[innerVal]
          let (innerClean, pInner) ← simplifyValueExpr cfg innerVal
          return ← wrapValDefEq innerClean (← mkEqTransFast (← mkEqTransFast p1 p2) pInner)
        -- Otherwise try reducing `eW` via `shallowWhnf` (in case `carrierArg` is concrete `⟨⟨i, _⟩, ...⟩`!):
        let cW ← shallowWhnf cfg.extraOpaque cSimp
        let reduced ← shallowWhnf cfg.extraOpaque (mkApp (mkAppN eW.getAppFn tyParams) cW)
        if !reduced.getAppFn.isConstOf iso.ofCarrierConst then
          let fOf ← withLocalDeclD `c (← inferType carrierArg) fun c =>
            mkLambdaFVars #[c] (mkApp (mkAppN eW.getAppFn tyParams) c)
          let p1 ← mkCongrArgFast fOf pcSimp
          let (rClean, pR) ← simplifyValueExpr cfg reduced
          let pMid := mkApp2 (mkConst ``id [Level.zero])
            (← mkEq (mkApp (mkAppN eW.getAppFn tyParams) cSimp) rClean) pR
          return ← wrapValDefEq rClean (← mkEqTransFast p1 pMid)

  -- 5. Check `ord_compare_*` relational scalar comparison:
  if let some (cmpClean, pCmp) ← simplifyOrdCompare? cfg.extraOpaque eW then
    return ← wrapValDefEq cmpClean pCmp

  -- 6. Check `(b == true)` / `(b == false)`:
  if eW.isAppOfArity ``BEq.beq 4 then
    let args := eW.getAppArgs
    if (args[0]!).isConstOf ``Bool then
      let rhsW ← shallowWhnf cfg.extraOpaque args[3]!
      if rhsW.isConstOf ``Bool.true then
        let (b', pb) ← simplifyValueExpr cfg args[2]!
        let f ← withLocalDeclD `b (mkConst ``Bool) fun b =>
          mkLambdaFVars #[b] (mkApp4 eW.getAppFn args[0]! args[1]! b (mkConst ``Bool.true))
        let p1 ← mkCongrArgFast f pb
        let p2 ← mkAppM ``bool_beq_true_eq #[b']
        let p12 ← mkEqTransFast p1 p2
        return ← wrapValDefEq b' p12
      else if rhsW.isConstOf ``Bool.false then
        let (b', pb) ← simplifyValueExpr cfg args[2]!
        let f ← withLocalDeclD `b (mkConst ``Bool) fun b =>
          mkLambdaFVars #[b] (mkApp4 eW.getAppFn args[0]! args[1]! b (mkConst ``Bool.false))
        let p1 ← mkCongrArgFast f pb
        let p2 ← mkAppM ``bool_beq_false_eq #[b']
        let p12 ← mkEqTransFast p1 p2
        let res ← mkAppM ``Bool.not #[b']
        return ← wrapValDefEq res p12

  -- 7. If `eW` is an opaque function/constructor application (e.g. `UScalar.add a b`, `<Adt>.Some v`,
  --    `<Ns>.callee arg₁ arg₂`), recursively simplify its explicit value arguments!
  let fn := eW.getAppFn
  let env ← getEnv
  let skipRec :=
    match fn with
    | .const nm _ =>
      Bool.or (nm.toString.startsWith "MiniRust.LLBC.")
        (Bool.or (isCasesOnRecursor env nm)
          (match env.find? nm with | some (.recInfo _) => true | _ => false))
    | _ => false
  if !skipRec && (fn.isConst || fn.isFVar) then
    let args := eW.getAppArgs
    if !args.isEmpty then
      let mut curFn := fn
      let mut curPf ← mkEqRefl fn
      let mut changed := false
      let mut fnTy ← inferType fn
      for arg in args do
        fnTy ← whnf fnTy
        let isExplicitVal ←
          match fnTy with
          | .forallE _ dom body bi =>
            let nonDep := !body.hasLooseBVar 0
            fnTy := body.instantiate1 arg
            let domSort ← whnf (← inferType dom)
            pure (nonDep && bi == .default && !domSort.isProp && !dom.isSort)
          | _ => pure false
        if isExplicitVal then
          let (arg', pArg) ← simplifyValueExpr cfg arg
          if Bool.or (!isReflProof pArg) (arg' != arg) then
            changed := true
          curPf ← mkCongr curPf pArg
          curFn := mkApp curFn arg'
        else
          curPf ← mkCongrFun curPf arg
          curFn := mkApp curFn arg
      if changed then
        return ← wrapValDefEq curFn curPf

  return ← wrapValDefEq eW (← mkEqRefl eW)

/-- Splits an `ITree` expression `e` across all constructors of an inductive `scrut : <Adt> params`
    when `e` is stuck inspecting `<Adt>.toCarrier params scrut`. -/
partial def splitStuckUserAdt (cfg : ShallowNormConfig) (e : Expr)
    (scrutExpr : Expr) (iso : UserAdtIsoEntry) (tyParams : Array Expr) : MetaM (Expr × Expr) := do
  let env ← getEnv
  let some (.inductInfo ival) := env.find? iso.adtConst
    | throwError "normalizeCharonITree: unknown inductive {iso.adtConst}"
  let eTy ← inferType e
  let xTy ← inferType scrutExpr
  let abst0 := abstractExact e scrutExpr
  let abst ← if abst0.hasLooseBVar 0 then pure abst0 else withOpaqueConsts cfg.extraOpaque (kabstract e scrutExpr)
  let kLam := Expr.lam `_scrut xTy abst .default
  let mut cleanBranches : Array Expr := #[]
  let mut proofBranches : Array Expr := #[]
  let savedLoops? ← cfg.loopStatesRef?.mapM (·.get)
  for (ctorName, cIdx) in ival.ctors.zipIdx do
    if cIdx > 0 then
      if let (some ref, some st) := (cfg.loopStatesRef?, savedLoops?) then ref.set st
    let some (.ctorInfo cval) := env.find? ctorName
      | throwError "normalizeCharonITree: unknown constructor {ctorName}"
    let ctorAppParams := mkAppN (mkConst ctorName (ival.levelParams.map fun _ => Level.zero)) tyParams
    let ctorTy ← inferType ctorAppParams
    let (brClean, brPf) ← forallBoundedTelescope ctorTy (some cval.numFields) fun fvars _ => do
      let ctorVal := mkAppN ctorAppParams fvars
      let branchRaw := kLam.beta #[ctorVal]
      let (cBody, pBody) ← normalizeCharonITree { cfg with alreadyCbv := false } branchRaw
      return (← mkLambdaFVars fvars cBody, ← mkLambdaFVars fvars pBody)
    cleanBranches := cleanBranches.push brClean
    proofBranches := proofBranches.push brPf
  let casesConst := mkConst (Name.mkStr iso.adtConst "casesOn")
    (Level.succ Level.zero :: ival.levelParams.map (fun _ => Level.zero))
  let cleanMotive ← withLocalDeclD `y xTy fun y => mkLambdaFVars #[y] eTy
  let cleanCases := mkAppN casesConst (tyParams ++ #[cleanMotive, scrutExpr] ++ cleanBranches)
  let propCasesConst := mkConst (Name.mkStr iso.adtConst "casesOn")
    (Level.zero :: ival.levelParams.map (fun _ => Level.zero))
  let rhsLam ← withLocalDeclD `y xTy fun y =>
    mkLambdaFVars #[y] (mkAppN casesConst (tyParams ++ #[cleanMotive, y] ++ cleanBranches))
  let propMotive ← withLocalDeclD `y xTy fun y => do
    mkLambdaFVars #[y] (← mkEq (kLam.beta #[y]) (rhsLam.beta #[y]))
  let pfCases := mkAppN propCasesConst (tyParams ++ #[propMotive, scrutExpr] ++ proofBranches)
  let eqGoal ← mkEq e cleanCases
  return (cleanCases, mkApp2 (mkConst ``id [Level.zero]) eqGoal pfCases)

/-- Attempts to apply any local rewrite `(lhs, rhs, pf)` in `cfg.localRewrites` inside `e`
    (used when `e` is stuck on a symbolic loop-state lookup `env_cur.vals σ τ`). -/
partial def tryApplyLocalRewrites? (cfg : ShallowNormConfig) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  if cfg.localRewrites.isEmpty then return none
  for (lhs, rhs, pf) in cfg.localRewrites do
    let abst := abstractExact e lhs
    if abst.hasLooseBVar 0 then
      let fLam := Expr.lam `_rw (← inferType lhs) abst .default
      return some (abst.instantiate1 rhs, ← mkCongrArgFast fLam pf)
  return none

/-- Proof-producing normalizer for an `ITree (termE ⊕ₑ Eff) R` expression `e`,
    returning `(cleanExpr, pf : e = cleanExpr)`. -/
partial def normalizeCharonITree (cfg : ShallowNormConfig) (e : Expr) : MetaM (Expr × Expr) := do
  let (eCbv, pfCbv) ← if cfg.alreadyCbv then pure (e, ← mkEqRefl e) else shallowCbv cfg.cbvOpaqueSet e
  let cfg := { cfg with alreadyCbv := true }
  let w ← shallowWhnf cfg.extraOpaque eCbv
  let wrapDefEq (res pfW : Expr) : MetaM (Expr × Expr) := do
    let pfMid := mkApp2 (mkConst ``id [Level.zero]) (← mkEq eCbv res) pfW
    let pTot ← mkEqTransFast pfCbv pfMid
    return (res, mkApp2 (mkConst ``id [Level.zero]) (← mkEq e res) pTot)
  if w.isAppOfArity ``Eq.rec 7 then
    let args := w.getAppArgs
    if args[0]! == mkSort (Level.succ Level.zero) then
      if let .lam nm dom (.lam _ _ (.forallE _ rDom rCod _) _) bi := args[2]!.consumeMData then
        if !rDom.hasLooseBVar 0 && !rCod.hasLooseBVars then
          let rLam := Expr.lam nm dom (rDom.lowerLooseBVars 1 1) bi
          if let some pCont ← try (some <$> mkAppOptM ``eq_ndrec_cont_to_cast #[some rLam, some rCod, some args[1]!, some args[4]!, some args[5]!, some args[3]!, some args[6]!]) catch _ => pure none then
            let some (_, _, nextE) := (← inferType pCont).eq? | unreachable!
            let (clean, pClean) ← normalizeCharonITree { cfg with alreadyCbv := false } nextE
            return ← wrapDefEq clean (← mkEqTransFast pCont pClean)

  -- 0. Check `@cast u A B h inner` at `ITree` level (including nested `cast h₂ (cast h₁ inner)`!):
  if w.isAppOfArity ``cast 4 then
    let lvls := w.getAppFn.constLevels!
    let args := w.getAppArgs
    let A := args[0]!; let B := args[1]!; let h := args[2]!; let x := args[3]!
    if ← isDefEqKeepCarrier A B then
      let eqAA ← mkEq A A
      let h' := mkApp2 (mkConst ``id [Level.zero]) eqAA h
      let pCast := mkApp3 (mkConst ``cast_same lvls) A h' x
      let (xClean, pX) ← normalizeCharonITree cfg x
      return ← wrapDefEq xClean (← mkEqTransFast pCast pX)
    let xW ← shallowWhnf cfg.extraOpaque x
    if xW.isAppOfArity ``cast 4 then
      let inArgs := xW.getAppArgs
      let A₀ := inArgs[0]!; let B₀ := inArgs[1]!; let h₀ := inArgs[2]!; let a₀ := inArgs[3]!
      if (← isDefEqKeepCarrier B₀ A) && (← isDefEqKeepCarrier A₀ B) then
        let h₀Typed := mkApp2 (mkConst ``id [Level.zero]) (← mkEq A₀ A) h₀
        let hTyped := mkApp2 (mkConst ``id [Level.zero]) (← mkEq A A₀) h
        let pTrans := mkAppN (mkConst ``cast_trans_same lvls) #[A₀, A, h₀Typed, hTyped, a₀]
        let (aClean, pA) ← normalizeCharonITree cfg a₀
        return ← wrapDefEq aClean (← mkEqTransFast pTrans pA)
  if w.isAppOfArity ``Eq.rec 6 then
    let lvls := w.getAppFn.constLevels!
    let args := w.getAppArgs
    if ← isDefEqKeepCarrier args[1]! args[4]! then
      let h' := mkApp2 (mkConst ``id [Level.zero]) (mkApp3 (mkConst ``Eq [lvls[1]!]) args[0]! args[1]! args[1]!) args[5]!
      let pRec := mkAppN (mkConst ``eq_rec_same lvls) #[args[0]!, args[1]!, args[2]!, args[3]!, h']
      let (vClean, pV) ← normalizeCharonITree cfg args[3]!
      return ← wrapDefEq vClean (← mkEqTransFast pRec pV)

  -- 1. Pure / Ret leaf (`pure v` or `ITree.ret v`):
  if let some (eff, α, v, isRet) := matchITreePure? w then
    let (v', pv) ← simplifyValueExpr cfg v
    let clean ← mkITreePure eff α v'
    let pureFn ← withLocalDeclD `z α fun z => do mkLambdaFVars #[z] (← mkITreePure eff α z)
    let pCongr ← mkCongrArgFast pureFn pv
    if isRet then
      let pRet ← mkAppOptM ``itree_ret_eq #[some eff, some α, some v]
      return ← wrapDefEq clean (← mkEqTransFast pRet pCongr)
    else
      return ← wrapDefEq clean pCongr

  -- 2. Termination leaves (`panic`, `ub`, `exitStop`, `TermE.term`):
  if Bool.or (w.isAppOfArity ``Aeneas.ITree.panic 3)
       (Bool.or (w.isAppOfArity ``Aeneas.ITree.ub 4)
         (Bool.or (w.isAppOfArity ``Aeneas.ITree.exitStop 3)
                  (w.isAppOfArity ``MiniRust.Iris.TermE.term 4))) then
    return ← wrapDefEq w (← mkEqRefl w)

  -- 3. `ITree.tau t`:
  if w.isAppOfArity ``_root_.ITree.ITree.tau 3 then
    let args := w.getAppArgs
    let (t', pt) ← normalizeCharonITree cfg args[2]!
    let clean := mkApp3 w.getAppFn args[0]! args[1]! t'
    let pf ← mkAppOptM ``itree_tau_congr #[some args[0]!, some args[1]!, some args[2]!, some t', some pt]
    return ← wrapDefEq clean pf

  -- 4. `Functor.map` (`f <$> t`) on `ITree`:
  if w.isAppOfArity ``Functor.map 6 then
    let args := w.getAppArgs
    let m := (args[0]!).consumeMData
    if m.isAppOfArity ``_root_.ITree.ITree 1 then
      let eff := m.appArg!
      let α := args[2]!; let β := args[3]!; let f := args[4]!; let t := args[5]!
      let pMap ← mkAppOptM ``functor_map_itree_eq #[some eff, some α, some β, some f, some t]
      let some (_, _, rhs) := (← inferType pMap).eq?
        | throwError "normalizeCharonITree: unexpected functor_map_itree_eq type"
      let (clean, pClean) ← normalizeCharonITree cfg rhs
      return ← wrapDefEq clean (← mkEqTransFast pMap pClean)

  -- 5. Standalone `liftScalarResult arg`:
  if w.isAppOfArity ``Aeneas.Std.liftScalarResult 4 then
    let args := w.getAppArgs
    let eff := args[0]!; let instSub := args[1]!; let α := args[2]!; let resArg := args[3]!
    let resW ← shallowWhnf cfg.extraOpaque resArg
    if resW.isAppOfArity ``Except.ok 3 then
      let a := resW.appArg!
      let pOk := mkAppN (mkConst ``Aeneas.Std.liftScalarResult_ok) #[eff, instSub, α, a]
      let some (_, _, rhs) := (← inferType pOk).eq? | unreachable!
      let (clean, pClean) ← normalizeCharonITree cfg rhs
      return ← wrapDefEq clean (← mkEqTransFast pOk pClean)
    else if resW.isAppOfArity ``Except.error 3 then
      let errW ← shallowWhnf cfg.extraOpaque resW.appArg!
      let thm? : Option Name :=
        if errW.isConstOf ``ScalarError.undef then some ``Aeneas.Std.liftScalarResult_undef
        else if errW.isConstOf ``ScalarError.integerOverflow then some ``Aeneas.Std.liftScalarResult_integerOverflow
        else if errW.isConstOf ``ScalarError.divisionByZero then some ``Aeneas.Std.liftScalarResult_divisionByZero
        else if errW.isConstOf ``ScalarError.outOfBounds then some ``Aeneas.Std.liftScalarResult_outOfBounds
        else if errW.isConstOf ``ScalarError.panic then some ``Aeneas.Std.liftScalarResult_panic
        else none
      if let some thm := thm? then
        let pErr := mkAppN (mkConst thm) #[eff, instSub, α]
        let some (_, _, rhs) := (← inferType pErr).eq? | unreachable!
        return ← wrapDefEq rhs pErr
    else if resW.isAppOfArity ``Except.map 5 then
      let mArgs := resW.getAppArgs
      let α₀ := mArgs[1]!; let f := mArgs[3]!; let innerRes := mArgs[4]!
      let pMap := mkAppN (mkConst ``liftScalarResult_except_map) #[eff, instSub, α₀, α, f, innerRes]
      let some (_, _, rhs) := (← inferType pMap).eq? | unreachable!
      let (clean, pClean) ← normalizeCharonITree cfg rhs
      return ← wrapDefEq clean (← mkEqTransFast pMap pClean)
    -- Opaque scalar result (`UScalar.add x y`, etc.): simplify arguments of `resW`!
    let (resClean, pRes) ← simplifyValueExpr cfg resW
    let clean := mkApp4 w.getAppFn eff instSub α resClean
    let liftFn ← withLocalDeclD `r (← inferType resW) fun r =>
      mkLambdaFVars #[r] (mkApp4 w.getAppFn eff instSub α r)
    return ← wrapDefEq clean (← mkCongrArgFast liftFn pRes)

  -- 6. `Bind.bind` / `ITree.bind` (`u >>= k`):
  if let some (eff, α, β, uRaw, kRaw) := matchITreeBind? w then
    -- Normalize `ITree.bind` to `Bind.bind` definitionally if needed
    let uW ← shallowWhnf cfg.extraOpaque uRaw
    -- 6a. `uW = @cast _ A B h uInner`:
    if uW.isAppOfArity ``cast 4 then
      let cArgs := uW.getAppArgs
      let lvls := uW.getAppFn.constLevels!
      if ← isDefEqKeepCarrier cArgs[0]! cArgs[1]! then
        let eqAA ← mkEq cArgs[0]! cArgs[0]!
        let h' := mkApp2 (mkConst ``id [Level.zero]) eqAA cArgs[2]!
        let pCast := mkApp3 (mkConst ``cast_same lvls) cArgs[0]! h' cArgs[3]!
        let pCongr ← mkAppOptM ``itree_bind_congr_left
          #[some eff, some α, some β, some uW, some cArgs[3]!, some kRaw, some pCast]
        let newBind ← mkITreeBind eff α β cArgs[3]! kRaw
        let (clean, pClean) ← normalizeCharonITree cfg newBind
        return ← wrapDefEq clean (← mkEqTransFast pCongr pClean)
      let inW ← shallowWhnf cfg.extraOpaque cArgs[3]!
      if inW.isAppOfArity ``cast 4 then
        let inArgs := inW.getAppArgs
        if (← isDefEqKeepCarrier inArgs[1]! cArgs[0]!) && (← isDefEqKeepCarrier inArgs[0]! cArgs[1]!) then
          let h₀T := mkApp2 (mkConst ``id [Level.zero]) (← mkEq inArgs[0]! cArgs[0]!) inArgs[2]!
          let hT := mkApp2 (mkConst ``id [Level.zero]) (← mkEq cArgs[0]! inArgs[0]!) cArgs[2]!
          let pCast := mkAppN (mkConst ``cast_trans_same lvls) #[inArgs[0]!, cArgs[0]!, h₀T, hT, inArgs[3]!]
          let pCongr ← mkAppOptM ``itree_bind_congr_left
            #[some eff, some α, some β, some uW, some inArgs[3]!, some kRaw, some pCast]
          let newBind ← mkITreeBind eff α β inArgs[3]! kRaw
          let (clean, pClean) ← normalizeCharonITree cfg newBind
          return ← wrapDefEq clean (← mkEqTransFast pCongr pClean)
    if let some (_, _, a, isRet) := matchITreePure? uW then
      let pStep ← mkAppOptM (if isRet then ``bind_ret_eq else ``bind_pure_eq) #[some eff, some α, some β, some a, some kRaw]
      let (clean, pClean) ← normalizeCharonITree { cfg with alreadyCbv := false } (kRaw.beta #[a])
      return ← wrapDefEq clean (← mkEqTransFast pStep pClean)
    if let some (_, α₀, _, u₁, u₂) := matchITreeBind? uW then
      let pStep ← mkAppOptM ``bind_assoc_eq #[some eff, some α₀, some α, some β, some u₁, some u₂, some kRaw]
      let some (_, _, rhs) := (← inferType pStep).eq? | unreachable!
      let (clean, pClean) ← normalizeCharonITree cfg rhs
      return ← wrapDefEq clean (← mkEqTransFast pStep pClean)
    if uW.isAppOfArity ``_root_.ITree.ITree.tau 3 then
      let pStep ← mkAppOptM ``bind_tau_eq #[some eff, some α, some β, some (uW.getAppArgs)[2]!, some kRaw]
      let some (_, _, rhs) := (← inferType pStep).eq? | unreachable!
      let (clean, pClean) ← normalizeCharonITree cfg rhs
      return ← wrapDefEq clean (← mkEqTransFast pStep pClean)
    if uW.isAppOfArity ``Aeneas.ITree.panic 3 then
      let pStep := mkAppN (mkConst ``bind_panic_eq) #[eff, (uW.getAppArgs)[1]!, α, β, kRaw]
      let some (_, _, rhs) := (← inferType pStep).eq? | unreachable!
      return ← wrapDefEq rhs pStep
    if uW.isAppOfArity ``Aeneas.ITree.ub 4 then
      let uArgs := uW.getAppArgs; let pStep := mkAppN (mkConst ``bind_ub_eq) #[eff, uArgs[1]!, α, β, uArgs[3]!, kRaw]
      let some (_, _, rhs) := (← inferType pStep).eq? | unreachable!
      return ← wrapDefEq rhs pStep
    if uW.isAppOfArity ``Aeneas.ITree.exitStop 3 then
      let pStep := mkAppN (mkConst ``bind_exitStop_eq) #[eff, (uW.getAppArgs)[1]!, α, β, kRaw]
      let some (_, _, rhs) := (← inferType pStep).eq? | unreachable!
      return ← wrapDefEq rhs pStep
    if uW.isAppOfArity ``MiniRust.Iris.TermE.term 4 then
      let uArgs := uW.getAppArgs; let pStep := mkAppN (mkConst ``bind_term_eq) #[eff, uArgs[1]!, α, β, uArgs[3]!, kRaw]
      let some (_, _, rhs) := (← inferType pStep).eq? | unreachable!
      return ← wrapDefEq rhs pStep
    if uW.isAppOfArity ``Functor.map 6 && ((uW.getAppArgs)[0]!).consumeMData.isAppOfArity ``_root_.ITree.ITree 1 then
      let mArgs := uW.getAppArgs
      let pMap ← mkAppOptM ``functor_map_itree_eq #[some eff, some mArgs[2]!, some α, some mArgs[4]!, some mArgs[5]!]
      let some (_, _, uMapped) := (← inferType pMap).eq? | unreachable!
      let pCongr ← mkAppOptM ``itree_bind_congr_left #[some eff, some α, some β, some uW, some uMapped, some kRaw, some pMap]
      let (clean, pClean) ← normalizeCharonITree cfg (← mkITreeBind eff α β uMapped kRaw)
      return ← wrapDefEq clean (← mkEqTransFast pCongr pClean)
    if uW.isAppOfArity ``Aeneas.Std.liftScalarResult 4 then
      let resW ← shallowWhnf cfg.extraOpaque (uW.getAppArgs)[3]!
      if Bool.or (resW.isAppOfArity ``Except.ok 3) (Bool.or (resW.isAppOfArity ``Except.error 3) (resW.isAppOfArity ``Except.map 5)) then
        let (uSimp, pU) ← normalizeCharonITree cfg uW
        let pCongr ← mkAppOptM ``itree_bind_congr_left #[some eff, some α, some β, some uW, some uSimp, some kRaw, some pU]
        let (clean, pClean) ← normalizeCharonITree cfg (← mkITreeBind eff α β uSimp kRaw)
        return ← wrapDefEq clean (← mkEqTransFast pCongr pClean)
    if let some (uRw, pURw) ← tryApplyLocalRewrites? cfg uW then
      let pCongr ← mkAppOptM ``itree_bind_congr_left #[some eff, some α, some β, some uW, some uRw, some kRaw, some pURw]
      let (clean, pClean) ← normalizeCharonITree { cfg with alreadyCbv := false } (← mkITreeBind eff α β uRw kRaw)
      return ← wrapDefEq clean (← mkEqTransFast pCongr pClean)
    let runDist (thm : Name) (dArgs : Array (Option Expr)) : MetaM (Expr × Expr) := do
      let pDist ← mkAppOptM thm dArgs
      let some (_, _, rhs) := (← inferType pDist).eq? | unreachable!
      let (clean, pClean) ← normalizeCharonITree cfg rhs
      wrapDefEq clean (← mkEqTransFast pDist pClean)
    if uW.isAppOfArity ``ite 5 then
      let a := uW.getAppArgs; return ← runDist ``bind_ite_dist #[some eff, some α, some β, some a[1]!, some a[2]!, some a[3]!, some a[4]!, some kRaw]
    if uW.isAppOfArity ``dite 5 then
      let a := uW.getAppArgs; return ← runDist ``bind_dite_dist #[some eff, some α, some β, some a[1]!, some a[2]!, some a[3]!, some a[4]!, some kRaw]
    if uW.isAppOfArity ``cond 4 then
      let a := uW.getAppArgs; return ← runDist ``bind_cond_dist #[some eff, some α, some β, some a[1]!, some a[2]!, some a[3]!, some kRaw]
    if uW.isAppOfArity ``Bool.casesOn 4 then
      let a := uW.getAppArgs; return ← runDist ``bind_bool_casesOn #[some eff, some α, some β, some a[1]!, some a[2]!, some a[3]!, some kRaw]
    if uW.isAppOfArity ``Option.casesOn 5 then
      let a := uW.getAppArgs; return ← runDist ``bind_option_casesOn #[some eff, some a[0]!, some α, some β, some a[2]!, some a[3]!, some a[4]!, some kRaw]
    if uW.isAppOfArity ``Sum.casesOn 6 then
      let a := uW.getAppArgs; return ← runDist ``bind_sum_casesOn #[some eff, some a[0]!, some a[1]!, some α, some β, some a[3]!, some a[4]!, some a[5]!, some kRaw]
    if uW.isAppOfArity ``Prod.casesOn 5 then
      let a := uW.getAppArgs; return ← runDist ``bind_prod_casesOn #[some eff, some a[0]!, some a[1]!, some α, some β, some a[3]!, some a[4]!, some kRaw]
    if let .const uFnName _ := uW.getAppFn then
      if uFnName.getString! == "casesOn" then
        let indName := uFnName.getPrefix
        let env ← getEnv
        if let some (.inductInfo ival) := env.find? indName then
          let scrutIdx := ival.numParams + 1 + ival.numIndices
          if ival.numIndices == 0 && uW.getAppNumArgs == scrutIdx + 1 + ival.ctors.length then
            let uArgs := uW.getAppArgs
            let tyParams := uArgs.extract 0 ival.numParams
            let scrut := uArgs[scrutIdx]!
            let scrutTy ← inferType scrut
            let targetTreeTy ← mkAppM ``_root_.ITree.ITree #[eff, β]
            let mut distBrs : Array Expr := #[]
            let mut pfBrs : Array Expr := #[]
            for i in [:ival.ctors.length] do
              let ctorName := ival.ctors[i]!
              let some (.ctorInfo cval) := env.find? ctorName | unreachable!
              let minor := uArgs[scrutIdx + 1 + i]!
              let ctorApp := mkAppN (mkConst ctorName (ival.levelParams.map fun _ => Level.zero)) tyParams
              let (brClean, brPf) ← forallBoundedTelescope (← inferType ctorApp) (some cval.numFields) fun fvars _ => do
                let armBind ← mkITreeBind eff α β (minor.beta fvars) kRaw
                let (cArm, pArm) ← normalizeCharonITree { cfg with alreadyCbv := false } armBind
                return (← mkLambdaFVars fvars cArm, ← mkLambdaFVars fvars pArm)
              distBrs := distBrs.push brClean
              pfBrs := pfBrs.push brPf
            let casesValConst := mkConst uFnName (Level.succ Level.zero :: ival.levelParams.map fun _ => Level.zero)
            let cleanMotive ← withLocalDeclD `y scrutTy fun y => mkLambdaFVars #[y] targetTreeTy
            let cleanCases := mkAppN casesValConst (tyParams ++ #[cleanMotive, scrut] ++ distBrs)
            let propCasesConst := mkConst uFnName (Level.zero :: ival.levelParams.map fun _ => Level.zero)
            let propMotive ← withLocalDeclD `y scrutTy fun y => do
              let lhsY ← mkITreeBind eff α β (mkAppN uW.getAppFn (uArgs.set! scrutIdx y)) kRaw
              let rhsY := mkAppN casesValConst (tyParams ++ #[cleanMotive, y] ++ distBrs)
              mkLambdaFVars #[y] (← mkEq lhsY rhsY)
            let pfCases := mkAppN propCasesConst (tyParams ++ #[propMotive, scrut] ++ pfBrs)
            return ← wrapDefEq cleanCases pfCases

    -- 6i. `Aeneas.ITree.loop rawStep env_inv >>= kRaw` (Loop State Projection!):
    if uW.isAppOfArity ``Aeneas.ITree.loop 5 then
      if let some (loopClean, pLoop) ← normalizeLoopBind? cfg eff α β uW kRaw then
        return ← wrapDefEq loopClean pLoop

    -- 6k. Check if `uW` is stuck on `<Adt>.toCarrier ... scrut`:
    if let some (scrut, iso, tyParams) := findStuckToCarrierExpr? (← getEnv) cfg uW then
      let (clean, pSplit) ← splitStuckUserAdt cfg w scrut iso tyParams
      return ← wrapDefEq clean pSplit

    -- 6k-poly. Transport `evalHiCarrier` Mode-1 type arguments on polymorphic callees (`id_poly`, `*_itree`):
    let uFn := uW.getAppFn
    if uFn.isConst && isShallowOpaqueName cfg.extraOpaque uFn.constName! then
      let uArgs := uW.getAppArgs
      if let some idx := uArgs.findIdx? (fun a =>
          let af := a.consumeMData.getAppFn
          Bool.or (af.isConstOf ``evalHiCarrier) (af.isConstOf ``evalHiCarrierCore)) then
        let rawT := uArgs[idx]!.consumeMData
        let (cleanT, hRawEqClean) ← reduceCarrierTypeExpr cfg.adtIsos rawT
        if cleanT != rawT then
          let preFn := mkAppN uFn (uArgs.extract 0 idx)
          let sort1 := mkSort (Level.succ Level.zero)
          if let some (newBind, pBindCongr) ← withOpaqueConsts cfg.extraOpaque do
              withLocalDeclD `T sort1 fun tv => do
                withLocalDeclD `hEq (← mkEq rawT tv) fun hEq => do
                  let mut curOrig := mkApp preFn rawT; let mut curNew := mkApp preFn tv; let mut ok := true
                  for j in [idx + 1 : uArgs.size] do
                    let aOrig := uArgs[j]!
                    let (.forallE _ _ _ _) ← whnf (← inferType curOrig) | do ok := false
                    let (.forallE _ domNew _ _) ← whnf (← inferType curNew) | do ok := false
                    if ok then
                      let aNew ← if !domNew.containsFVar tv.fvarId! then pure aOrig else do
                        let domFn ← mkLambdaFVars #[tv] domNew
                        mkAppOptM ``Eq.ndrec #[some sort1, some rawT, some domFn, some aOrig, some tv, some hEq]
                      curOrig := mkApp curOrig aOrig; curNew := mkApp curNew aNew
                  if !ok then return none
                  let newTreeTy ← whnf (← inferType curNew)
                  if !newTreeTy.isAppOfArity ``_root_.ITree.ITree 2 then return none
                  let αT := newTreeTy.appArg!
                  let G ← mkLambdaFVars #[tv, hEq] curNew
                  let pUTrans ←
                    if !αT.containsFVar tv.fvarId! then
                      mkAppOptM ``poly_call_type_transport_const #[some eff, some α, some rawT, some cleanT, some hRawEqClean, some G]
                    else
                      let outFam ← mkLambdaFVars #[tv] αT
                      mkAppOptM ``poly_call_type_transport_fam #[some eff, some outFam, some rawT, some cleanT, some hRawEqClean, some G]
                  if !(← Meta.isTypeCorrect pUTrans) then return none
                  let some (_, _, uTrans) := (← inferType pUTrans).eq? | return none
                  let pUTyped := mkApp2 (mkConst ``id [Level.zero]) (← mkEq uW uTrans) pUTrans
                  let pCongr ← mkAppOptM ``itree_bind_congr_left #[some eff, some α, some β, some uW, some uTrans, some kRaw, some pUTyped]
                  let bClean ← mkITreeBind eff α β uTrans kRaw
                  return some (bClean, pCongr) then
            let (clean, pClean) ← normalizeCharonITree { cfg with alreadyCbv := true } newBind
            return ← wrapDefEq clean (← mkEqTransFast pBindCongr pClean)

    -- 6l. General atomic/opaque LHS `uW` (`liftScalarResult (UScalar.add ...)`, `<Ns>.callee ...`, `*_itree`, etc.):
    let (uClean, pU) ←
      if Bool.or (uW.isAppOfArity ``Aeneas.Std.liftScalarResult 4)
                 (uW.isAppOfArity ``Aeneas.ITree.loop 5) then
        normalizeCharonITree cfg uW
      else
        simplifyValueExpr cfg uW
    let bName := match kRaw with | .lam n _ _ _ => if n.eraseMacroScopes.isAnonymous then `x else n | _ => `x
    let (kClean, pKFun) ← withLocalDeclD bName α fun x => do
      let (kxClean, pKx) ← normalizeCharonITree { cfg with alreadyCbv := false } ((mkApp kRaw x).headBeta)
      return (← mkLambdaFVars #[x] kxClean, ← mkLambdaFVars #[x] pKx)
    let pBind ← mkAppOptM ``itree_bind_congr
      #[some eff, some α, some β, some uW, some uClean, some kRaw, some kClean, some pU, some pKFun]
    if ← isDefEqKeepCarrier α β then
      if isIdentityPureCont kClean then
        let pId ← mkAppOptM ``bind_pure_right_eq #[some eff, some α, some uClean]
        -- Type-adjust `pBind` and `pId`:
        let midBind ← mkITreeBind eff α α uClean (← withLocalDeclD `a α fun a => do mkLambdaFVars #[a] (← mkITreePure eff α a))
        let pBindTyped := mkApp2 (mkConst ``id [Level.zero]) (← mkEq w midBind) pBind
        return ← wrapDefEq uClean (← mkEqTransFast pBindTyped pId)
    let cleanBind ← mkITreeBind eff α β uClean kClean
    return ← wrapDefEq cleanBind pBind

  -- 7-pre. Apply local rewrites (`env_cur.vals`) and check for stuck `<Adt>.toCarrier` in head conditions/scrutinees
  --        BEFORE distributing into branches so `Option.casesOn (env_cur.vals ...)` and `Bool.casesOn ((toCarrier x).1 == ...)` collapse!
  if let some (wRw, pWRw) ← tryApplyLocalRewrites? cfg w then
    let (clean, pClean) ← normalizeCharonITree { cfg with alreadyCbv := false } wRw
    return ← wrapDefEq clean (← mkEqTransFast pWRw pClean)

  let headScrut? : Option Expr :=
    if w.isAppOfArity ``Bool.casesOn 4 then some (w.getAppArgs[1]!)
    else if Bool.or (w.isAppOfArity ``ite 5) (w.isAppOfArity ``dite 5) then some (w.getAppArgs[1]!)
    else if w.isAppOfArity ``Option.casesOn 5 then some (w.getAppArgs[2]!)
    else if w.isAppOfArity ``Sum.casesOn 6 then some (w.getAppArgs[3]!)
    else if w.isAppOfArity ``Prod.casesOn 5 then some (w.getAppArgs[3]!)
    else none
  if let some hs := headScrut? then
    if let some (scrut, iso, tyParams) := findStuckToCarrierExpr? (← getEnv) cfg hs then
      let (clean, pSplit) ← splitStuckUserAdt cfg w scrut iso tyParams
      return ← wrapDefEq clean pSplit

  -- 7. Head control flow (`ite`, `dite`, `Bool.casesOn`, `Option.casesOn`, `Sum.casesOn`, `Prod.casesOn`):
  if w.isAppOfArity ``Bool.casesOn 4 then
    let args := w.getAppArgs
    let (bClean, pb) ← simplifyValueExpr cfg args[1]!
    -- Convert `Bool.casesOn (decide P) f t` directly into `if P then t else f`!
    if bClean.isAppOfArity ``Decidable.decide 2 then
      let dArgs := bClean.getAppArgs
      let fCases ← withLocalDeclD `b (mkConst ``Bool) fun b =>
        mkLambdaFVars #[b] (mkApp4 w.getAppFn args[0]! b args[2]! args[3]!)
      let p1 ← mkCongrArgFast fCases pb
      let p2 ← mkAppOptM ``bool_casesOn_decide #[none, some dArgs[0]!, some dArgs[1]!, some args[2]!, some args[3]!]
      let some (_, _, iteExpr) := (← inferType p2).eq? | unreachable!
      let (clean, pClean) ← normalizeCharonITree cfg iteExpr
      return ← wrapDefEq clean (← mkEqTransFast (← mkEqTransFast p1 p2) pClean)
    let (tClean, pt) ← normalizeCharonITree cfg args[3]!
    let (fClean, pf) ← normalizeCharonITree cfg args[2]!
    let fCases ← withLocalDeclD `b (mkConst ``Bool) fun b =>
      mkLambdaFVars #[b] (mkApp4 w.getAppFn args[0]! b args[2]! args[3]!)
    let p1 ← mkCongrArgFast fCases pb
    let p2 ← mkAppOptM ``bool_casesOn_congr #[none, some bClean, some args[2]!, some fClean, some args[3]!, some tClean, some pf, some pt]
    let clean := mkApp4 w.getAppFn args[0]! bClean fClean tClean
    return ← wrapDefEq clean (← mkEqTransFast p1 p2)

  if w.isAppOfArity ``ite 5 then
    let args := w.getAppArgs
    if let some (_, lhsEq, rhsEq) := args[1]!.eq? then
      if (← shallowWhnf cfg.extraOpaque rhsEq).isConstOf ``Bool.true then
        let (lhsClean, pLhs) ← simplifyValueExpr cfg lhsEq
        if lhsClean.isAppOfArity ``Decidable.decide 2 then
          let dArgs := lhsClean.getAppArgs
          let p2 ← mkAppOptM ``decide_eq_true_ite #[none, some dArgs[0]!, some dArgs[1]!, some args[3]!, some args[4]!]
          let some (_, _, newIte) := (← inferType p2).eq? | unreachable!
          let (clean, pClean) ← normalizeCharonITree cfg newIte
          if Bool.or (!isReflProof pLhs) (lhsClean != lhsEq) then
            let iteFn ← withLocalDeclD `b (mkConst ``Bool) fun b => do
              let eqB ← mkEq b (mkConst ``Bool.true)
              mkLambdaFVars #[b] (mkApp5 w.getAppFn args[0]! eqB (← synthInstance (← mkAppM ``Decidable #[eqB])) args[3]! args[4]!)
            return ← wrapDefEq clean (← mkEqTransFast (← mkEqTransFast (← mkCongrArgFast iteFn pLhs) p2) pClean)
          return ← wrapDefEq clean (← mkEqTransFast p2 pClean)
    let (tClean, pt) ← normalizeCharonITree cfg args[3]!
    let (fClean, pf) ← normalizeCharonITree cfg args[4]!
    let pIte ← mkAppOptM ``ite_congr_branches #[none, some args[1]!, some args[2]!, some args[3]!, some tClean, some args[4]!, some fClean, some pt, some pf]
    return ← wrapDefEq (mkApp5 w.getAppFn args[0]! args[1]! args[2]! tClean fClean) pIte

  if w.isAppOfArity ``dite 5 then
    let args := w.getAppArgs; let c := args[1]!; let notC ← mkAppM ``Not #[c]
    let (tClean, pt) ← withLocalDeclD `h c fun h => do
      let (tc, pc) ← normalizeCharonITree { cfg with alreadyCbv := false } (args[3]!.beta #[h]); return (← mkLambdaFVars #[h] tc, ← mkLambdaFVars #[h] pc)
    let (fClean, pf) ← withLocalDeclD `h notC fun h => do
      let (fc, pc) ← normalizeCharonITree { cfg with alreadyCbv := false } (args[4]!.beta #[h]); return (← mkLambdaFVars #[h] fc, ← mkLambdaFVars #[h] pc)
    let pDite ← mkAppOptM ``dite_congr_branches #[none, some c, some args[2]!, some args[3]!, some tClean, some args[4]!, some fClean, some pt, some pf]
    return ← wrapDefEq (mkApp5 w.getAppFn args[0]! c args[2]! tClean fClean) pDite

  if w.isAppOfArity ``Option.casesOn 5 then
    let args := w.getAppArgs; let γ := args[0]!; let scrut := args[2]!
    let (sClean, ps) ← simplifyValueExpr cfg scrut
    let (fnClean, pfn) ← normalizeCharonITree cfg args[3]!
    let bNm := match args[4]! with | .lam n _ _ _ => if n.isAnonymous then `v else n | _ => `v
    let (fsClean, pfs) ← withLocalDeclD bNm γ fun v => do
      let (sc, pc) ← normalizeCharonITree { cfg with alreadyCbv := false } (args[4]!.beta #[v]); return (← mkLambdaFVars #[v] sc, ← mkLambdaFVars #[v] pc)
    let fScrut ← withLocalDeclD `o (← inferType scrut) fun o => mkLambdaFVars #[o] (mkApp5 w.getAppFn γ args[1]! o args[3]! args[4]!)
    let p2 ← mkAppOptM ``option_casesOn_congr #[some γ, none, some sClean, some args[3]!, some fnClean, some args[4]!, some fsClean, some pfn, some pfs]
    return ← wrapDefEq (mkApp5 w.getAppFn γ args[1]! sClean fnClean fsClean) (← mkEqTransFast (← mkCongrArgFast fScrut ps) p2)

  if w.isAppOfArity ``Sum.casesOn 6 then
    let args := w.getAppArgs; let γ₁ := args[0]!; let γ₂ := args[1]!; let scrut := args[3]!
    let (sClean, ps) ← simplifyValueExpr cfg scrut
    let (flClean, pfl) ← withLocalDeclD `a γ₁ fun a => do
      let (lc, pc) ← normalizeCharonITree { cfg with alreadyCbv := false } (args[4]!.beta #[a]); return (← mkLambdaFVars #[a] lc, ← mkLambdaFVars #[a] pc)
    let (frClean, pfr) ← withLocalDeclD `b γ₂ fun b => do
      let (rc, pc) ← normalizeCharonITree { cfg with alreadyCbv := false } (args[5]!.beta #[b]); return (← mkLambdaFVars #[b] rc, ← mkLambdaFVars #[b] pc)
    let fScrut ← withLocalDeclD `s (← inferType scrut) fun s => mkLambdaFVars #[s] (mkApp6 w.getAppFn γ₁ γ₂ args[2]! s args[4]! args[5]!)
    let p2 ← mkAppOptM ``sum_casesOn_congr #[some γ₁, some γ₂, none, some sClean, some args[4]!, some flClean, some args[5]!, some frClean, some pfl, some pfr]
    return ← wrapDefEq (mkApp6 w.getAppFn γ₁ γ₂ args[2]! sClean flClean frClean) (← mkEqTransFast (← mkCongrArgFast fScrut ps) p2)

  if w.isAppOfArity ``Prod.casesOn 5 then
    let args := w.getAppArgs; let γ₁ := args[0]!; let γ₂ := args[1]!; let scrut := args[3]!
    let (sClean, ps) ← simplifyValueExpr cfg scrut
    let (fClean, pf) ← withLocalDeclD `a γ₁ fun a => withLocalDeclD `b γ₂ fun b => do
      let (bc, pc) ← normalizeCharonITree { cfg with alreadyCbv := false } (args[4]!.beta #[a, b]); return (← mkLambdaFVars #[a, b] bc, ← mkLambdaFVars #[a, b] pc)
    let fScrut ← withLocalDeclD `p (← inferType scrut) fun p => mkLambdaFVars #[p] (mkApp5 w.getAppFn γ₁ γ₂ args[2]! p args[4]!)
    let p2 ← mkAppOptM ``prod_casesOn_congr #[some γ₁, some γ₂, none, some sClean, some args[4]!, some fClean, some pf]
    return ← wrapDefEq (mkApp5 w.getAppFn γ₁ γ₂ args[2]! sClean fClean) (← mkEqTransFast (← mkCongrArgFast fScrut ps) p2)

  if let .const wFnName _ := w.getAppFn then
    if wFnName.getString! == "casesOn" then
      let indName := wFnName.getPrefix
      let env ← getEnv
      if let some (.inductInfo ival) := env.find? indName then
        let scrutIdx := ival.numParams + 1 + ival.numIndices
        if ival.numIndices == 0 && w.getAppNumArgs == scrutIdx + 1 + ival.ctors.length then
          let wArgs := w.getAppArgs
          let tyParams := wArgs.extract 0 ival.numParams
          let scrut := wArgs[scrutIdx]!
          let (sClean, ps) ← simplifyValueExpr cfg scrut
          let scrutTy ← inferType sClean
          let wTy ← inferType w
          let mut cleanBrs : Array Expr := #[]
          let mut pfBrs : Array Expr := #[]
          for i in [:ival.ctors.length] do
            let ctorName := ival.ctors[i]!
            let some (.ctorInfo cval) := env.find? ctorName | unreachable!
            let minor := wArgs[scrutIdx + 1 + i]!
            let ctorApp := mkAppN (mkConst ctorName (ival.levelParams.map fun _ => Level.zero)) tyParams
            let (brClean, brPf) ← forallBoundedTelescope (← inferType ctorApp) (some cval.numFields) fun fvars _ => do
              let (cArm, pArm) ← normalizeCharonITree { cfg with alreadyCbv := false } (minor.beta fvars)
              return (← mkLambdaFVars fvars cArm, ← mkLambdaFVars fvars pArm)
            cleanBrs := cleanBrs.push brClean
            pfBrs := pfBrs.push brPf
          let casesValConst := mkConst wFnName (Level.succ Level.zero :: ival.levelParams.map fun _ => Level.zero)
          let cleanMotive ← withLocalDeclD `y scrutTy fun y => mkLambdaFVars #[y] wTy
          let cleanCases := mkAppN casesValConst (tyParams ++ #[cleanMotive, sClean] ++ cleanBrs)
          let fScrut ← withLocalDeclD `y scrutTy fun y =>
            mkLambdaFVars #[y] (mkAppN w.getAppFn (wArgs.set! scrutIdx y))
          let p1 ← mkCongrArgFast fScrut ps
          let propCasesConst := mkConst wFnName (Level.zero :: ival.levelParams.map fun _ => Level.zero)
          let propMotive ← withLocalDeclD `y scrutTy fun y => do
            let lhsY := mkAppN w.getAppFn (wArgs.set! scrutIdx y)
            let rhsY := mkAppN casesValConst (tyParams ++ #[cleanMotive, y] ++ cleanBrs)
            mkLambdaFVars #[y] (← mkEq lhsY rhsY)
          let p2 := mkAppN propCasesConst (tyParams ++ #[propMotive, sClean] ++ pfBrs)
          return ← wrapDefEq cleanCases (← mkEqTransFast p1 p2)

  -- 9. Check if `w` is stuck on `<Adt>.toCarrier ... scrut`:
  if let some (scrut, iso, tyParams) := findStuckToCarrierExpr? (← getEnv) cfg w then
    let (clean, pSplit) ← splitStuckUserAdt cfg w scrut iso tyParams
    return ← wrapDefEq clean pSplit

  -- 10. Atomic opaque `ITree` call (e.g. `<Ns>.callee args`, `*_itree`, `PrintE.printStdout`):
  let (wClean, pW) ← simplifyValueExpr cfg w
  return ← wrapDefEq wClean pW

/-- Projects `Aeneas.ITree.loop rawStep env_inv >>= kRaw` over `SymExecEnv ctx` onto a clean
    typed tuple of live invariant variables + live mutable backward closures via `bind_loop_sim_hom`! -/
partial def normalizeLoopBind? (cfg : ShallowNormConfig)
    (eff _envSumTy rOutTy loopExpr kRaw : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (_krate, fd, initRes, ctxExpr) := cfg.fnCtx? | return none
  let lArgs := loopExpr.getAppArgs
  let rawEnvTy := lArgs[1]!; let rawExitTy := lArgs[2]!; let rawStep := lArgs[3]!; let envInv := lArgs[4]!
  if !(← isDefEq rawEnvTy (← mkAppOptM ``SymExecEnv #[none, none, none, some ctxExpr])) then
    return none
  let mut candPair? : Option (SymState × Option SymState) := none
  if let some ref := cfg.loopStatesRef? then
    match ← ref.get with
    | hd :: tl => ref.set tl; candPair? := some hd
    | [] => pure ()
  if candPair?.isNone then
    candPair? := cfg.allLoopStates.head?
  let some (invState, some Ω_brk) := candPair? | return none
  let cfgInner := cfg
  let collectStateSyms (Ω : SymState) : List (Name × SymId × SymTy) := Id.run do
    let mut out : List (Name × SymId × SymTy) := []; let mut seen : List (SymId × SymTy) := []
    let findLocalName (idx : LocalId) : Name :=
      match fd.body.bind (fun sb => (sb.locals.find? (·.index == idx)).bind (·.name)) with
      | some s => Name.mkSimple (sanitizeShallowIdent s!"v{idx}" s)
      | none => Name.mkSimple s!"v{idx}"
    let rec addValSyms (nmHint : Name) (v : SymVal) (acc : List (Name × SymId × SymTy) × List (SymId × SymTy)) :
        List (Name × SymId × SymTy) × List (SymId × SymTy) :=
      match v with
      | .sym σ τ | .symB σ τ => if acc.2.contains (σ, τ) then acc else (acc.1 ++ [(nmHint, σ, τ)], (σ, τ) :: acc.2)
      | .box inner | .borrowMut _ inner | .loanShr _ inner => addValSyms nmHint inner acc
      | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs => fs.foldl (fun a f => addValSyms nmHint f a) acc
      | _ => acc
    for (locIdx, slot) in Ω.locals.toList do
      if let .live v := slot then let (o', s') := addValSyms (findLocalName locIdx) v (out, seen); out := o'; seen := s'
    for (uIdx, v) in Ω.anons.toList do
      let (o', s') := addValSyms (Name.mkSimple s!"anon{uIdx}") v (out, seen); out := o'; seen := s'
    for A in Ω.abs do
      for ent in A.entries do
        match ent with
        | .loanShr _ snap | .borrowMut _ snap => let (o', s') := addValSyms `snap snap (out, seen); out := o'; seen := s'
        | .projLoans σ τ _ => if !seen.contains (σ, τ) then out := out ++ [(Name.mkSimple s!"s{σ}", σ, τ)]; seen := (σ, τ) :: seen
        | _ => pure ()
    return out
  let collectLiveBacks (Ω : SymState) : List (AbsId × List BackSlotKey × List SymTy × List BackSlotKey × List SymTy) :=
    Ω.abs.filterMap fun A =>
      let ρ := A.regions.headD (.free 0)
      let inPairs := partitionLoanBeforeProj (A.entries.filterMap (finalInSlotKeyOfEntry? ρ))
      let outPairs :=
        let extOut := partitionExtOutKeys ρ (initRes.extEntries ρ)
        if !extOut.isEmpty && (initRes.mainAbsIds.any (fun p => p.2 == A.id)) then extOut
        else partitionLoanBeforeProj (A.entries.filterMap (outSlotKeyOfEntry? ρ))
      if outPairs.isEmpty then none
      else some (A.id, inPairs.map (·.1), inPairs.map (·.2), outPairs.map (·.1), outPairs.map (·.2))
  let invSyms := collectStateSyms invState; let invBacks := collectLiveBacks invState
  let brkSyms := collectStateSyms Ω_brk; let brkBacks := collectLiveBacks Ω_brk
  let resolveCleanIso (rawTy : Expr) : MetaM (Expr × Expr × Expr) := do
    let idFn ← withLocalDeclD `x rawTy fun x => mkLambdaFVars #[x] x
    return (rawTy, idFn, idFn)
  let mkRightProdTys (tys : Array Expr) : MetaM Expr := do
    if tys.isEmpty then return mkConst ``Unit
    let mut acc := tys.back!
    for i in [:tys.size - 1] do acc ← mkAppM ``Prod #[tys[tys.size - 2 - i]!, acc]
    return acc
  let projRightProd (tup : Expr) (total idx : Nat) : MetaM Expr := do
    if total == 0 then return mkConst ``Unit.unit
    if total == 1 then return tup
    let mut cur := tup
    for _ in [:idx] do cur ← mkAppM ``Prod.snd #[cur]
    if idx < total - 1 then cur ← mkAppM ``Prod.fst #[cur]
    return cur
  let resolveTysIso (tys : List SymTy) (rawTyFallback : Expr) : MetaM (Expr × Expr × Expr × Option Expr) := do
    if let some isoFn := cfg.symTyListIsoFn? then
      let (cleanTy, rawTy, isoE) ← isoFn tys
      let toRaw ← mkAppOptM ``CarrierIso.toRaw #[some cleanTy, some rawTy, some isoE]
      let ofRaw ← mkAppOptM ``CarrierIso.ofRaw #[some cleanTy, some rawTy, some isoE]
      return (cleanTy, toRaw, ofRaw, some isoE)
    else
      let (cleanTy, toRaw, ofRaw) ← resolveCleanIso rawTyFallback
      return (cleanTy, toRaw, ofRaw, none)

  let buildSchema (syms : List (Name × SymId × SymTy))
      (backs : List (AbsId × List BackSlotKey × List SymTy × List BackSlotKey × List SymTy)) := do
    let mut compNames : Array Name := #[]
    let mut compTys : Array Expr := #[]
    let mut symMeta : Array (SymId × Expr × Expr × Expr × Expr × Expr × Option Expr) := #[]
    for (nm, σ, τ) in syms do
      let τExpr := toExpr τ
      let rawTy ← mkAppM ``PolyTyCtx.carrier #[ctxExpr, τExpr]
      let (cleanTy, toRaw, ofRaw, isoOpt) ← resolveTysIso [τ] rawTy
      compNames := compNames.push nm
      compTys := compTys.push cleanTy
      symMeta := symMeta.push (σ, τExpr, rawTy, cleanTy, toRaw, ofRaw, isoOpt)
    let mut backMeta : Array (AbsId × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Option Expr) := #[]
    for (aid, inK, inT, outK, outT) in backs do
      let (inKExpr, inTExpr, outKExpr, outTExpr) := (toExpr inK, toExpr inT, toExpr outK, toExpr outT)
      let rawInProdTy ← shallowWhnf cfg.extraOpaque
        (← mkAppM ``rightProdType #[← mkAppM ``List.map #[← mkAppM ``PolyTyCtx.carrier #[ctxExpr], inTExpr]])
      let rawOutProdTy ← shallowWhnf cfg.extraOpaque
        (← mkAppM ``rightProdType #[← mkAppM ``List.map #[← mkAppM ``PolyTyCtx.carrier #[ctxExpr], outTExpr]])
      let (cleanInTy, toRawIn, ofRawIn, _) ← resolveTysIso inT rawInProdTy
      let (cleanOutTy, toRawOut, ofRawOut, isoOutOpt) ← resolveTysIso outT rawOutProdTy
      let cleanBackTy ← mkArrow cleanInTy (← mkAppM ``_root_.ITree.ITree #[eff, cleanOutTy])
      compNames := compNames.push `back; compTys := compTys.push cleanBackTy
      backMeta := backMeta.push (aid, inKExpr, inTExpr, outKExpr, outTExpr,
        cleanInTy, cleanOutTy, toRawIn, ofRawIn, toRawOut, ofRawOut, isoOutOpt)
    return (compNames, compTys, ← mkRightProdTys compTys, symMeta, backMeta)

  let (invNames, invCompTys, cleanSTy, invSymMeta, invBackMeta) ← buildSchema invSyms invBacks
  let (_brkNames, brkCompTys, cleanBTy, brkSymMeta, brkBackMeta) ← buildSchema brkSyms brkBacks

  -- Conjunction of `env.vals σ τ = some (toRaw s_i)` and `ExactBackMapRel ... (env.backs aid) s_back_j`:
  let mkStateRelProp (symM : Array (SymId × Expr × Expr × Expr × Expr × Expr × Option Expr))
      (backM : Array (AbsId × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Option Expr))
      (totalComps : Nat) (envE tupE : Expr) : MetaM (Array Expr × Expr) := do
    let mut props : Array Expr := #[]
    for i in [:symM.size] do
      let (σ, τExpr, rawTy, _, toRaw, _, _) := symM[i]!
      let comp ← projRightProd tupE totalComps i
      let lhs ← mkAppM ``SymValEnv.sym #[← mkAppM ``SymExecEnv.vals #[envE], toExpr σ, τExpr]
      let rhs ← mkAppOptM ``Option.some #[some rawTy, some (mkApp toRaw comp)]
      props := props.push (← mkEq lhs rhs)
    for j in [:backM.size] do
      let (aid, inKE, inTE, outKE, outTE, cleanInTy, cleanOutTy, _, ofRawIn, toRawOut, _, _) := backM[j]!
      let comp ← projRightProd tupE totalComps (symM.size + j)
      let rawBackE := mkApp (← mkAppM ``SymExecEnv.backs #[envE]) (toExpr aid)
      let relP ← mkAppOptM ``ExactBackMapRel
        #[none, none, none, some ctxExpr, some inKE, some inTE, some outKE, some outTE,
          some cleanInTy, some cleanOutTy, some ofRawIn, some toRawOut, some rawBackE, some comp]
      props := props.push relP
    if props.isEmpty then return (#[], mkConst ``True)
    let mut conj := props.back!
    for i in [:props.size - 1] do conj ← mkAppM ``And #[props[props.size - 2 - i]!, conj]
    return (props, conj)

  let unpackConjProof (hConj : Expr) (count : Nat) : MetaM (Array Expr) := do
    if count == 0 then return #[]
    if count == 1 then return #[hConj]
    let mut out : Array Expr := #[]; let mut cur := hConj
    for i in [:count] do
      if i < count - 1 then out := out.push (← mkAppM ``And.left #[cur]); cur ← mkAppM ``And.right #[cur]
      else out := out.push cur
    return out

  let extractCleanTupleAndProof
      (symM : Array (SymId × Expr × Expr × Expr × Expr × Expr × Option Expr))
      (backM : Array (AbsId × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Option Expr))
      (compTys : Array Expr) (localCfg : ShallowNormConfig) (envConcrete : Expr) :
      MetaM (Option (Expr × Expr)) := do
    let mut cleanVals : Array Expr := #[]; let mut propPfs : Array Expr := #[]
    for (σ, τExpr, rawTy, cleanTy, toRaw, ofRaw, isoOpt) in symM do
      let lookupE ← mkAppM ``SymValEnv.sym #[← mkAppM ``SymExecEnv.vals #[envConcrete], toExpr σ, τExpr]
      let (lookupCbv, pCbv0) ← shallowCbv localCfg.cbvOpaqueSet lookupE
      let mut lookupW ← shallowWhnf localCfg.extraOpaque lookupCbv
      let mut pLookup := pCbv0
      if let some (rwE, pRw) ← tryApplyLocalRewrites? localCfg lookupW then
        let (rwCbv, pCbv1) ← shallowCbv localCfg.cbvOpaqueSet rwE
        pLookup ← mkEqTransFast (← mkEqTransFast pLookup pRw) pCbv1
        lookupW ← shallowWhnf localCfg.extraOpaque rwCbv
      if !lookupW.isAppOfArity ``Option.some 2 then return none
      let rawVal := lookupW.appArg!
      let (cleanVal, pCleanSimp) ← simplifyValueExpr localCfg (mkApp ofRaw rawVal)
      let (rawSimp, pRawSimp) ← simplifyValueExpr localCfg rawVal
      let targetRaw := mkApp toRaw cleanVal
      let pValTotal? : Option Expr ←
        if ← isDefEq rawSimp targetRaw then pure (some pRawSimp)
        else if let some isoE := isoOpt then
          let pToOf ← mkAppOptM ``CarrierIso.toRaw_ofRaw #[some cleanTy, some rawTy, some isoE, some rawVal]
          pure (some (← mkEqTransFast (← mkEqSymm pToOf) (← mkCongrArgFast toRaw pCleanSimp)))
        else if cleanVal.getAppFn.isConst && toRaw.getAppFn.isConst then
          match ← tryEnumCarrierTwoUnitSymm? toRaw ofRaw (← shallowWhnf localCfg.extraOpaque rawTy) rawSimp with
          | some pRawEq => pure (some (← mkEqTransFast pRawSimp pRawEq))
          | none => pure none
        else pure none
      let some pValTotal := pValTotal? | return none
      let someFn ← withLocalDeclD `z rawTy fun z => mkLambdaFVars #[z] (mkApp2 (mkConst ``Option.some [Level.zero]) rawTy z)
      let pFull ← mkEqTransFast pLookup (← mkCongrArgFast someFn pValTotal)
      let pTyped := mkApp2 (mkConst ``id [Level.zero]) (← mkEq lookupE (mkApp2 (mkConst ``Option.some [Level.zero]) rawTy targetRaw)) pFull
      cleanVals := cleanVals.push cleanVal; propPfs := propPfs.push pTyped
    for (aid, inKE, inTE, outKE, outTE, cleanInTy, cleanOutTy, toRawIn, ofRawIn, toRawOut, ofRawOut, isoOutOpt) in backM do
      let rawBackE := mkApp (← mkAppM ``SymExecEnv.backs #[envConcrete]) (toExpr aid)
      let cleanBack? ← withLocalDeclD `xIn cleanInTy fun xIn => do
        let mInOpt ← mkAppM ``writeSlotKeysRightProd #[ctxExpr, ← mkAppM ``SlotValMap.empty #[ctxExpr], inKE, inTE, mkApp toRawIn xIn]
        let mIn ← mkAppM ``Option.getD #[mInOpt, ← mkAppM ``SlotValMap.empty #[ctxExpr]]
        let readRaw ← mkITreeBind eff (← mkAppM ``SlotValMap #[ctxExpr]) cleanOutTy (mkApp rawBackE mIn)
          (← withLocalDeclD `mOut (← mkAppM ``SlotValMap #[ctxExpr]) fun mOut => do
            let optOut ← mkAppM ``readSlotKeysRightProd? #[ctxExpr, mOut, outKE, outTE]
            let rawOutTy ← inferType (mkApp toRawOut (← mkFreshExprMVar (some cleanOutTy)))
            let ubBranch ← mkAppOptM ``Aeneas.ITree.ub #[some eff, none, some cleanOutTy, some (toExpr "missing loop back out")]
            let someBranch ← withLocalDeclD `vOut rawOutTy fun vOut => do mkLambdaFVars #[vOut] (← mkITreePure eff cleanOutTy (mkApp ofRawOut vOut))
            let motive ← withLocalDeclD `o (← inferType optOut) fun o => do mkLambdaFVars #[o] (← mkAppM ``_root_.ITree.ITree #[eff, cleanOutTy])
            mkLambdaFVars #[mOut] (← mkAppOptM ``Option.casesOn #[some rawOutTy, some motive, some optOut, some ubBranch, some someBranch]))
        let (cleanBody, _) ← normalizeCharonITree localCfg readRaw
        mkLambdaFVars #[xIn] cleanBody
      let slotMapTy ← mkAppM ``SlotValMap #[ctxExpr]
      let rawInProdTy ← inferType (mkApp toRawIn (← mkFreshExprMVar (some cleanInTy)))
      let pfBack? : Option Expr ← withLocalDeclD `m slotMapTy fun m =>
        withLocalDeclD `vIn rawInProdTy fun vIn => do
          let readLhs ← mkAppM ``readSlotKeysRightProd? #[ctxExpr, m, inKE, inTE]
          withLocalDeclD `hRead (← mkEq readLhs (← mkAppOptM ``Option.some #[some rawInProdTy, some vIn])) fun hRead => do
            let readLhsW ← shallowWhnf localCfg.extraOpaque readLhs
            let mut innerRewrites := localCfg.localRewrites
            if !readLhsW.isAppOfArity ``Option.some 2 then
              let optVIn ← mkAppOptM ``Option.some #[some rawInProdTy, some vIn]
              innerRewrites := innerRewrites.push (readLhsW, optVIn, hRead)
              let (lhsCbv, pLCbv) ← shallowCbv localCfg.cbvOpaqueSet readLhsW
              if lhsCbv != readLhsW then
                innerRewrites := innerRewrites.push (lhsCbv, optVIn, ← mkEqTransFast (← mkEqSymm pLCbv) hRead)
            let cfgM := { localCfg with localRewrites := innerRewrites }
            let lhsTree := mkApp rawBackE m
            let rhsTree ← mkITreeBind eff cleanOutTy slotMapTy (cleanBack?.beta #[mkApp ofRawIn vIn])
              (← withLocalDeclD `cOut cleanOutTy fun cOut => do
                let wOpt ← mkAppM ``writeSlotKeysRightProd #[ctxExpr, ← mkAppM ``SlotValMap.empty #[ctxExpr], outKE, outTE, mkApp toRawOut cOut]
                let wMap ← mkAppM ``Option.getD #[wOpt, ← mkAppM ``SlotValMap.empty #[ctxExpr]]
                mkLambdaFVars #[cOut] (← mkITreePure eff slotMapTy wMap))
            let (lhsNorm, pLhs) ← normalizeCharonITree cfgM lhsTree
            let (rhsNorm, pRhs) ← normalizeCharonITree cfgM rhsTree
            let bridge? ←
              if ← isDefEq lhsNorm rhsNorm then pure (some (← mkEqRefl lhsNorm))
              else tryBridgeSlotMapITree? cfgM eff slotMapTy toRawOut ofRawOut (isoOutOpt.map fun isoE => (cleanOutTy, isoE)) lhsNorm rhsNorm
            let some pBridge := bridge? | return none
            let pEq ← mkEqTransFast (← mkEqTransFast pLhs pBridge) (← mkEqSymm pRhs)
            return some (← mkLambdaFVars #[m, vIn, hRead] (mkApp2 (mkConst ``id [Level.zero]) (← mkEq lhsTree rhsTree) pEq))
      let some pfBack := pfBack? | return none
      cleanVals := cleanVals.push cleanBack?; propPfs := propPfs.push pfBack
    return some (← mkRightProdVals compTys cleanVals, ← mkConjProof propPfs)
  let R_A ← withLocalDeclD `env rawEnvTy fun env => withLocalDeclD `s cleanSTy fun s => do
    let (_, p) ← mkStateRelProp invSymMeta invBackMeta invCompTys.size env s; mkLambdaFVars #[env, s] p
  let R_B ← withLocalDeclD `ex rawExitTy fun ex => withLocalDeclD `b cleanBTy fun b => do
    let pFn ← withLocalDeclD `eb rawEnvTy fun eb => do
      let eqEx ← mkEq ex (← mkAppOptM ``SymExitVal.normal #[some rawEnvTy, some eb])
      let (_, rBrk) ← mkStateRelProp brkSymMeta brkBackMeta brkCompTys.size eb b
      mkLambdaFVars #[eb] (← mkAppM ``And #[eqEx, rBrk])
    mkLambdaFVars #[ex, b] (← mkAppOptM ``Exists #[some rawEnvTy, some pFn])
  let some (s₀, hInitPf) ← extractCleanTupleAndProof invSymMeta invBackMeta invCompTys cfgInner envInv | return none
  let cleanSumTy ← mkAppM ``Sum #[cleanSTy, cleanBTy]
  let sumRelExpr ← mkAppOptM ``SumRel #[some rawEnvTy, some cleanSTy, some rawExitTy, some cleanBTy, some R_A, some R_B]
  let stepRes? ← withLocalDeclD `env_cur rawEnvTy fun envCur =>
    withLocalDeclD `s cleanSTy fun s => do
      let (propTys, rAProp) := (← mkStateRelProp invSymMeta invBackMeta invCompTys.size envCur s)
      withLocalDeclD `hRA rAProp fun hRA => do
        let hProps ← unpackConjProof hRA propTys.size
        -- Build localRewrites from `hProps` (`env_cur.vals σ τ = some ...`) and back-closure hooks!
        let mut stepRewrites := cfgInner.localRewrites
        for i in [:invSymMeta.size] do
          let hP := hProps[i]!
          if let some (_, lhs, rhs) := (← inferType hP).eq? then
            stepRewrites := stepRewrites.push (lhs, rhs, hP)
            let (lhsCbv, pLCbv) ← shallowCbv cfgInner.cbvOpaqueSet lhs
            if lhsCbv != lhs then
              stepRewrites := stepRewrites.push (lhsCbv, rhs, ← mkEqTransFast (← mkEqSymm pLCbv) hP)
        let cfgStep := { cfgInner with localRewrites := stepRewrites }
        let rawBody := rawStep.beta #[envCur]
        let some (cleanBody, simPf) ←
          normalizeLoopStepSim? cfgStep eff rawEnvTy rawExitTy cleanSTy cleanBTy cleanSumTy
            sumRelExpr R_A R_B invSymMeta invBackMeta invCompTys brkSymMeta brkBackMeta brkCompTys
            envCur (hProps.extract invSymMeta.size hProps.size) rawBody
          | return none
        return some (← mkLambdaFVars #[s] cleanBody, ← mkLambdaFVars #[envCur, s, hRA] simPf)
  let some (cleanStep, hStepPf) := stepRes? | return none

  -- 5. Synthesize `cleanCont : CleanB → ITree E R` and prove `hcont`:
  let contRes? ← withLocalDeclD `b cleanBTy fun b =>
    withLocalDeclD `env_brk rawEnvTy fun envBrk => do
      let (brkPropTys, rBrkProp) ← mkStateRelProp brkSymMeta brkBackMeta brkCompTys.size envBrk b
      withLocalDeclD `hRBrk rBrkProp fun hRBrk => do
        let hBrkProps ← unpackConjProof hRBrk brkPropTys.size
        let mut contRewrites := cfgInner.localRewrites
        for i in [:brkSymMeta.size] do
          let hP := hBrkProps[i]!
          if let some (_, lhs, rhs) := (← inferType hP).eq? then
            contRewrites := contRewrites.push (lhs, rhs, hP)
            let (lhsCbv, pLCbv) ← shallowCbv cfgInner.cbvOpaqueSet lhs
            if lhsCbv != lhs then
              contRewrites := contRewrites.push (lhsCbv, rhs, ← mkEqTransFast (← mkEqSymm pLCbv) hP)
        let cfgCont := { cfgInner with localRewrites := contRewrites }
        let normalEx ← mkAppOptM ``SymExitVal.normal #[some rawEnvTy, some envBrk]
        let rawContApp := kRaw.beta #[normalEx]
        let (cleanBodyFinal, pTotal) ← preSubstituteBackCalls cfgCont eff ctxExpr envBrk brkBackMeta
          (hBrkProps.extract brkSymMeta.size hBrkProps.size) rawContApp
        if Bool.or (cleanBodyFinal.containsFVar envBrk.fvarId!) (cleanBodyFinal.containsFVar hRBrk.fvarId!) then
          return none
        let cleanContLam ← mkLambdaFVars #[b] cleanBodyFinal
        -- Lift `∀ envBrk, rBrkProp → kRaw (.normal envBrk) = cleanContLam b` to `∀ ex b, R_B ex b → kRaw ex = cleanContLam b`:
        let pfInner ← mkLambdaFVars #[envBrk, hRBrk] pTotal
        return some (cleanContLam, ← mkLambdaFVars #[b] pfInner)
  let some (cleanCont, hContInnerByB) := contRes? | return none
  let hContPf ← withLocalDeclD `ex rawExitTy fun ex => withLocalDeclD `b cleanBTy fun b => do
    withLocalDeclD `hRB (R_B.beta #[ex, b]) fun hRB => do
      let goalTy ← mkEq (kRaw.beta #[ex]) (cleanCont.beta #[b])
      let motiveEx ← withLocalDeclD `e' rawExitTy fun e' => do mkLambdaFVars #[e'] (← mkEq (kRaw.beta #[e']) (cleanCont.beta #[b]))
      let elimFn ← withLocalDeclD `eb rawEnvTy fun eb => do
        let eqEx ← mkEq ex (← mkAppOptM ``SymExitVal.normal #[some rawEnvTy, some eb])
        let (_, rBrk) ← mkStateRelProp brkSymMeta brkBackMeta brkCompTys.size eb b
        withLocalDeclD `hPair (← mkAppM ``And #[eqEx, rBrk]) fun hPair => do
          let pNormEb := mkApp2 (hContInnerByB.beta #[b]) eb (← mkAppM ``And.right #[hPair])
          let pTrans ← mkAppOptM ``Eq.substr #[some rawExitTy, some motiveEx, none, none, some (← mkEqSymm (← mkAppM ``And.left #[hPair])), some pNormEb]
          mkLambdaFVars #[eb, hPair] (mkApp2 (mkConst ``id [Level.zero]) goalTy pTrans)
      mkLambdaFVars #[ex, b, hRB] (← mkAppOptM ``Exists.elim #[some rawEnvTy, none, some goalTy, some hRB, some elimFn])
  let rec etaTupleLam (nms : List Name) (tys : List Expr) (f : Expr) : MetaM (Expr × Expr) := do
    match nms, tys with
    | [], _ | [_], _ | _, [] | _, [_] =>
      if f.isLambda then
        withLocalDeclD (nms.headD `s) f.bindingDomain! fun x => do
          let lamNamed ← mkLambdaFVars #[x] (f.beta #[x]); return (lamNamed, ← mkEqRefl lamNamed)
      else return (f, ← mkEqRefl f)
    | nm :: restNms, tyHead :: restTys =>
      let .forallE _ dom cod _ ← whnf (← inferType f) | return (f, ← mkEqRefl f)
      if cod.hasLooseBVar 0 || !dom.isAppOfArity ``Prod 2 then return (f, ← mkEqRefl f)
      let tailTy := dom.appArg!
      let pEtaTop ← mkAppOptM ``prod_casesOn_eta #[some tyHead, some tailTy, some cod, some f]
      let (innerLam, pInner) ← withLocalDeclD nm tyHead fun a => do
        let gLam ← withLocalDeclD `_rest tailTy fun r => do mkLambdaFVars #[r] (f.beta #[← mkAppOptM ``Prod.mk #[some tyHead, some tailTy, some a, some r]])
        let (gNamed, pG) ← etaTupleLam restNms restTys gLam
        return (← mkLambdaFVars #[a] gNamed, ← mkLambdaFVars #[a] pG)
      let casesNamed ← withLocalDeclD `_s dom fun p => do
        let motive ← withLocalDeclD `_z dom fun z => mkLambdaFVars #[z] cod
        mkLambdaFVars #[p] (← mkAppOptM ``Prod.casesOn #[some tyHead, some tailTy, some motive, some p, some innerLam])
      let origInner ← withLocalDeclD nm tyHead fun a => withLocalDeclD `_rest tailTy fun r => do
        mkLambdaFVars #[a, r] (f.beta #[← mkAppOptM ``Prod.mk #[some tyHead, some tailTy, some a, some r]])
      let hInnerExt ← withLocalDeclD nm tyHead fun a => mkLambdaFVars #[a] (pInner.beta #[a])
      let pFunext1 ← mkAppOptM ``funext #[some tyHead, none, some origInner, some innerLam, some hInnerExt]
      let wrapCasesFn ← withLocalDeclD `_fn (← inferType origInner) fun fnVar => withLocalDeclD `_s dom fun p => do
        let motive ← withLocalDeclD `_z dom fun z => mkLambdaFVars #[z] cod
        mkLambdaFVars #[fnVar] (← mkLambdaFVars #[p] (← mkAppOptM ``Prod.casesOn #[some tyHead, some tailTy, some motive, some p, some fnVar]))
      return (casesNamed, ← mkEqTransFast (← mkEqSymm pEtaTop) (← mkCongrArgFast wrapCasesFn pFunext1))
  let (namedStep, pStepEta) ← etaTupleLam invNames.toList invCompTys.toList cleanStep
  let (namedCont, pContEta) ← etaTupleLam _brkNames.toList brkCompTys.toList cleanCont
  let pLoopHom ← mkAppOptM ``bind_loop_sim_hom
    #[some eff, some rawEnvTy, some cleanSTy, some rawExitTy, some cleanBTy, some rOutTy,
      some R_A, some R_B, some rawStep, some cleanStep, some kRaw, some cleanCont,
      some envInv, some s₀, some hInitPf, some hStepPf, some hContPf]
  let cleanLoop0 ← mkAppOptM ``Aeneas.ITree.loop #[some eff, some cleanSTy, some cleanBTy, some cleanStep, some s₀]
  let namedLoop ← mkAppOptM ``Aeneas.ITree.loop #[some eff, some cleanSTy, some cleanBTy, some namedStep, some s₀]
  let loopFn ← withLocalDeclD `_st (← inferType cleanStep) fun st => do
    mkLambdaFVars #[st] (← mkAppOptM ``Aeneas.ITree.loop #[some eff, some cleanSTy, some cleanBTy, some st, some s₀])
  let pLoopStep ← mkCongrArgFast loopFn pStepEta
  let pContPt ← withLocalDeclD `b cleanBTy fun b => do mkLambdaFVars #[b] (← mkCongrFun pContEta b)
  let pBindNamed ← mkAppOptM ``itree_bind_congr
    #[some eff, some cleanBTy, some rOutTy, some cleanLoop0, some namedLoop, some cleanCont, some namedCont, some pLoopStep, some pContPt]
  let pNamedHom ← mkEqTransFast pLoopHom pBindNamed
  let cleanFull ← mkITreeBind eff cleanBTy rOutTy namedLoop namedCont
  let (cleanSimplified, pPost) ←
    if ← isDefEq cleanBTy rOutTy then
      let isEtaId ← withLocalDeclD `b cleanBTy fun b => do isDefEq (cleanCont.beta #[b]) (← mkITreePure eff cleanBTy b)
      if isEtaId then
        let idCont ← withLocalDeclD `b cleanBTy fun b => do mkLambdaFVars #[b] (← mkITreePure eff cleanBTy b)
        let pToId ← withLocalDeclD `b cleanBTy fun b => do mkLambdaFVars #[b] (← mkEqRefl (idCont.beta #[b]))
        let pIdCongr ← mkAppOptM ``itree_bind_congr_right
          #[some eff, some cleanBTy, some cleanBTy, some namedLoop, some namedCont, some idCont,
            some (← withLocalDeclD `b cleanBTy fun b => do mkLambdaFVars #[b] (← mkEqTransFast (← mkCongrFun (← mkEqSymm pContEta) b) (pToId.beta #[b])))]
        let pDrop ← mkAppOptM ``bind_pure_right_eq #[some eff, some cleanBTy, some namedLoop]
        let pIdTyped := mkApp2 (mkConst ``id [Level.zero]) (← mkEq cleanFull (← mkITreeBind eff cleanBTy cleanBTy namedLoop idCont)) pIdCongr
        pure (namedLoop, ← mkEqTransFast pIdTyped pDrop)
      else pure (cleanFull, ← mkEqRefl cleanFull)
    else pure (cleanFull, ← mkEqRefl cleanFull)
  return some (cleanSimplified, ← mkEqTransFast pNamedHom pPost)

/-- Rewrites concrete calls `(envSym.backs aid m)` inside `e` using `ExactBackMapRel` hypotheses `hBackProps`. -/
partial def preSubstituteBackCalls (cfg : ShallowNormConfig) (eff ctxExpr envSym : Expr)
    (backM : Array (AbsId × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Option Expr))
    (hBackProps : Array Expr) (e : Expr) : MetaM (Expr × Expr) := do
  let (e₁, p₁) ← normalizeCharonITree cfg e
  let rec rewriteOne? (cur : Expr) : MetaM (Option (Expr × Expr)) := do
    for j in [:backM.size] do
      let (aid, inKE, inTE, _outKE, _outTE, _, _, _, _, _, _, _) := backM[j]!
      let hBack := hBackProps[j]!
      let patHead1 := mkApp (← mkAppM ``SymExecEnv.backs #[envSym]) (toExpr aid)
      let patHead2 := mkApp (.proj ``SymExecEnv 1 envSym) (toExpr aid)
      let foundM? := cur.find? fun sub =>
        sub.isApp && Bool.or (sub.appFn! == patHead1) (sub.appFn! == patHead2) && !sub.appArg!.hasLooseBVars
      if let some callSub := foundM? then
        let mArg := callSub.appArg!
        let readE ← mkAppM ``readSlotKeysRightProd? #[ctxExpr, mArg, inKE, inTE]
        let (readCbv, pReadCbv) ← shallowCbv cfg.cbvOpaqueSet readE
        let readW ← shallowWhnf cfg.extraOpaque readCbv
        if readW.isAppOfArity ``Option.some 2 then
          let vIn := readW.appArg!
          let pSpec := mkApp3 hBack mArg vIn (mkApp2 (mkConst ``id [Level.zero]) (← mkEq readE readW) pReadCbv)
          let some (_, _, rhsCall) := (← inferType pSpec).eq? | continue
          let abst0 := abstractExact cur callSub
          let abst ← if abst0.hasLooseBVar 0 then pure abst0 else withOpaqueConsts cfg.extraOpaque (kabstract cur callSub)
          if abst.hasLooseBVar 0 then
            let fLam := Expr.lam `_bc (← inferType callSub) abst .default
            return some (abst.instantiate1 rhsCall, ← mkCongrArgFast fLam pSpec)
    return none
  if let some (e₂, p₂) ← rewriteOne? e₁ then
    let (e₃, p₃) ← preSubstituteBackCalls { cfg with alreadyCbv := false } eff ctxExpr envSym backM hBackProps e₂
    return (e₃, ← mkEqTransFast (← mkEqTransFast p₁ p₂) p₃)
  return (e₁, p₁)

/-- Bridges two normalized `ITree E (SlotValMap ctx)` expressions that differ only by
    `SlotValMap.swapSym` / `SlotValMap.mergeEdgeOut` / `enumCarrier_two_unit_roundtrip` inside `pure m`. -/
partial def tryBridgeSlotMapITree? (cfg : ShallowNormConfig) (eff slotMapTy toRawOut ofRawOut : Expr)
    (isoOutInfo? : Option (Expr × Expr)) (lhs rhs : Expr) :
    MetaM (Option Expr) := do
  -- Case A: `pure m₁` vs `pure m₂`
  if let (some (_, _, m₁, _), some (_, _, m₂, _)) := (matchITreePure? lhs, matchITreePure? rhs) then
    if let some pm ← tryBridgeSlotMapVal? cfg toRawOut ofRawOut isoOutInfo? m₁ m₂ then
      let pureFn ← withLocalDeclD `m slotMapTy fun m => do mkLambdaFVars #[m] (← mkITreePure eff slotMapTy m)
      return some (← mkCongrArgFast pureFn pm)
  -- Case B: `u >>= fun x => pure (m₁ x)` vs `u >>= fun x => pure (m₂ x)` sharing the same `u`!
  if let (some (_, α₁, _, u₁, k₁), some (_, α₂, _, u₂, k₂)) := (matchITreeBind? lhs, matchITreeBind? rhs) then
    if (← isDefEq α₁ α₂) && (← isDefEq u₁ u₂) then
      let pfK? ← withLocalDeclD `x α₁ fun x => do
        let (b₁, p₁) ← normalizeCharonITree cfg (k₁.beta #[x])
        let (b₂, p₂) ← normalizeCharonITree cfg (k₂.beta #[x])
        let some pMid ← tryBridgeSlotMapITree? cfg eff slotMapTy toRawOut ofRawOut isoOutInfo? b₁ b₂
          | return none
        let pTot ← mkEqTransFast (← mkEqTransFast p₁ pMid) (← mkEqSymm p₂)
        return some (← mkLambdaFVars #[x] pTot)
      if let some pfK := pfK? then
        return some (← mkAppOptM ``itree_bind_congr_right #[some eff, some α₁, some slotMapTy, some u₁, some k₁, some k₂, some pfK])
  return none
where
  tryBridgeSlotMapVal? (cfg : ShallowNormConfig) (toRawOut ofRawOut : Expr)
      (isoOutInfo? : Option (Expr × Expr)) (m₁ m₂ : Expr) : MetaM (Option Expr) := do
    if ← isDefEq m₁ m₂ then return some (← mkEqRefl m₁)
    -- 0a. `SlotValMap.union m (empty)` / `SlotValMap.union (empty) m`:
    if m₁.isAppOfArity ``SlotValMap.union 6 then
      let uArgs := m₁.getAppArgs
      let ctxE := uArgs[3]!; let leftM := uArgs[4]!; let rightM := uArgs[5]!
      let emptyMap ← mkAppM ``SlotValMap.empty #[ctxE]
      if ← isDefEq (← shallowWhnf cfg.extraOpaque rightM) emptyMap then
        let pU ← mkAppOptM ``slotValMap_union_empty_right #[none, none, none, some ctxE, some leftM]
        let some pRest ← tryBridgeSlotMapVal? cfg toRawOut ofRawOut isoOutInfo? leftM m₂ | return none
        return some (← mkEqTransFast pU pRest)
      if ← isDefEq (← shallowWhnf cfg.extraOpaque leftM) emptyMap then
        let pU ← mkAppOptM ``slotValMap_union_empty_left #[none, none, none, some ctxE, some rightM]
        let some pRest ← tryBridgeSlotMapVal? cfg toRawOut ofRawOut isoOutInfo? rightM m₂ | return none
        return some (← mkEqTransFast pU pRest)
    -- 0b. `SlotValMap.swapLoan ℓ₁ ℓ₂ ((empty).insert (.proj σ₀ ρ) τ v)`:
    if m₁.isAppOfArity ``SlotValMap.swapLoan 7 then
      let sArgs := m₁.getAppArgs
      let innerM := sArgs[6]!
      if innerM.isAppOfArity ``SlotValMap.insert 8 then
        let iArgs := innerM.getAppArgs
        if (iArgs[5]!).isAppOfArity ``BackSlotKey.proj 2 then
          let kArgs := (iArgs[5]!).getAppArgs
          let pSw ← mkAppOptM ``slotValMap_swapLoan_single_proj
            #[none, none, none, some iArgs[3]!, some sArgs[4]!, some sArgs[5]!, some kArgs[0]!, some kArgs[1]!, some iArgs[6]!, some iArgs[7]!]
          let some pRest ← tryBridgeSlotMapVal? cfg toRawOut ofRawOut isoOutInfo? innerM m₂ | return none
          return some (← mkEqTransFast pSw pRest)
    -- 1. `SlotValMap.swapSym σ₁ σ₂ ((empty).insert (.proj σ₀ ρ) τ v)`:
    if m₁.isAppOfArity ``SlotValMap.swapSym 7 then
      let sArgs := m₁.getAppArgs
      let σ₁ := sArgs[4]!; let σ₂ := sArgs[5]!; let innerM := sArgs[6]!
      if innerM.isAppOfArity ``SlotValMap.insert 8 then
        let iArgs := innerM.getAppArgs
        let key := iArgs[5]!; let τ := iArgs[6]!; let v := iArgs[7]!
        if key.isAppOfArity ``BackSlotKey.proj 2 then
          let kArgs := key.getAppArgs
          let σ₀ := kArgs[0]!; let ρ := kArgs[1]!
          let pSwap ← mkAppOptM ``slotValMap_swapSym_single_proj_ne
            #[none, none, none, some iArgs[3]!, some σ₀, some σ₁, some σ₂, some ρ, some τ, some v,
              some (← mkEqRefl (mkConst ``Bool.false)), some (← mkEqRefl (mkConst ``Bool.false))]
          let some (_, _, mReduced) := (← inferType pSwap).eq? | return none
          let some pRest ← tryBridgeSlotMapVal? cfg toRawOut ofRawOut isoOutInfo? mReduced m₂ | return none
          return some (← mkEqTransFast pSwap pRest)
    -- 2. `SlotValMap.mergeEdgeOut id₁ id₂ newId mLeft mRight keepNonEdge`:
    if m₁.isAppOfArity ``SlotValMap.mergeEdgeOut 10 then
      let gArgs := m₁.getAppArgs
      let ctxE := gArgs[3]!
      let id₁ := gArgs[4]!; let id₂ := gArgs[5]!; let newId := gArgs[6]!
      let mLeft := gArgs[7]!; let mRight := gArgs[8]!; let keepFn := gArgs[9]!
      -- If `mLeft` itself is a `mergeEdgeOut`, simplify `mLeft` first toward `m₂`:
      if mLeft.isAppOfArity ``SlotValMap.mergeEdgeOut 10 then
        if let some pLeft ← tryBridgeSlotMapVal? cfg toRawOut ofRawOut isoOutInfo? mLeft m₂ then
          let fMerge ← withLocalDeclD `ml (← inferType mLeft) fun ml =>
            mkLambdaFVars #[ml] (mkAppN m₁.getAppFn #[gArgs[0]!, gArgs[1]!, gArgs[2]!, ctxE, id₁, id₂, newId, ml, mRight, keepFn])
          let p1 ← mkCongrArgFast fMerge pLeft
          let mMid := fMerge.beta #[m₂]
          let some p2 ← tryBridgeSlotMapVal? cfg toRawOut ofRawOut isoOutInfo? mMid m₂ | return none
          return some (← mkEqTransFast p1 p2)
      let mRightW ← shallowWhnf cfg.extraOpaque mRight
      let emptyMap ← mkAppM ``SlotValMap.empty #[ctxE]
      if (← isDefEq mRightW emptyMap) && mLeft.isAppOfArity ``SlotValMap.insert 8 then
        let iArgs := mLeft.getAppArgs
        let k₀ := iArgs[5]!; let τ₀ := iArgs[6]!; let v₀ := iArgs[7]!
        let pMerge ← mkAppOptM ``slotValMap_mergeEdgeOut_single_right_empty
          #[none, none, none, some ctxE, some id₁, some id₂, some newId, some k₀, some τ₀, some v₀,
            some keepFn, some (← mkEqRefl (mkConst ``Bool.true)), some (← mkEqRefl (mkConst ``Bool.true))]
        let some (_, _, mReduced) := (← inferType pMerge).eq? | return none
        let some pRest ← tryBridgeSlotMapVal? cfg toRawOut ofRawOut isoOutInfo? mReduced m₂ | return none
        return some (← mkEqTransFast pMerge pRest)
    -- 3. Both `m₁` and `m₂` are `(empty).insert k τ v₁` vs `(empty).insert k τ v₂` where `v₂ = toRaw (ofRaw v₁)`:
    if m₁.isAppOfArity ``SlotValMap.insert 8 && m₂.isAppOfArity ``SlotValMap.insert 8 then
      let a₁ := m₁.getAppArgs; let a₂ := m₂.getAppArgs
      if (← isDefEq a₁[4]! a₂[4]!) && (← isDefEq a₁[5]! a₂[5]!) && (← isDefEq a₁[6]! a₂[6]!) then
        let v₁ := a₁[7]!; let v₂ := a₂[7]!
        let v₁Ty ← inferType v₁
        let pVal? : Option Expr ←
          if let some (cleanOutTy, isoOutE) := isoOutInfo? then
            if ← isDefEq (← inferType (mkApp toRawOut (← mkFreshExprMVar (some cleanOutTy)))) v₁Ty then
              let pToOf ← mkAppOptM ``CarrierIso.toRaw_ofRaw #[some cleanOutTy, some v₁Ty, some isoOutE, some v₁]
              let (cSimp, pCSimp) ← simplifyValueExpr cfg (mkApp ofRawOut v₁)
              if ← isDefEq (mkApp toRawOut cSimp) v₂ then
                let pCongr ← mkCongrArgFast toRawOut pCSimp
                pure (some (← mkEqTransFast (← mkEqSymm pToOf) pCongr))
              else
                pure none
            else
              pure none
          else
            let τTy ← shallowWhnf cfg.extraOpaque v₁Ty
            if let some pVal ← tryEnumCarrierTwoUnitSymm? toRawOut ofRawOut τTy v₁ then
              if ← isDefEq (mkApp toRawOut (mkApp ofRawOut v₁)) v₂ then pure (some pVal) else pure none
            else pure none
        if let some pVal := pVal? then
          let fIns ← withLocalDeclD `v v₁Ty fun v =>
            mkLambdaFVars #[v] (mkAppN m₁.getAppFn #[a₁[0]!, a₁[1]!, a₁[2]!, a₁[3]!, a₁[4]!, a₁[5]!, a₁[6]!, v])
          return some (← mkCongrArgFast fIns pVal)
    return none

/-- Synthesizes `cleanBody : ITree E (CleanS ⊕ CleanB)` and proves
    `ITreeSim (SumRel R_A R_B) rawBody cleanBody` for a single loop iteration! -/
partial def normalizeLoopStepSim? (cfg : ShallowNormConfig)
    (eff rawEnvTy rawExitTy cleanSTy cleanBTy cleanSumTy sumRelExpr R_A R_B : Expr)
    (invSymMeta : Array (SymId × Expr × Expr × Expr × Expr × Expr × Option Expr))
    (invBackMeta : Array (AbsId × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Option Expr))
    (invCompTys : Array Expr)
    (brkSymMeta : Array (SymId × Expr × Expr × Expr × Expr × Expr × Option Expr))
    (brkBackMeta : Array (AbsId × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Option Expr))
    (brkCompTys : Array Expr)
    (envCur : Expr) (hBackProps : Array Expr) (rawBody : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let some (_, _, _, ctxExpr) := cfg.fnCtx? | return none
  let (w, pEq) ← preSubstituteBackCalls cfg eff ctxExpr envCur invBackMeta hBackProps rawBody

  let wrapSimLeft (cleanTree simOnW : Expr) : MetaM (Option (Expr × Expr)) := do
    if isReflProof pEq then
      return some (cleanTree, simOnW)
    let pSim ← mkAppOptM ``ITreeSim.rw_left
      #[some eff, none, some cleanSumTy, some sumRelExpr, some rawBody, some w, some cleanTree, some pEq, some simOnW]
    return some (cleanTree, pSim)

  -- Case 1: `pure (.inl env')` or `pure (.inr (.normal env_brk))`:
  if let some (_, _, leafVal, _) := matchITreePure? w then
    let leafW ← shallowWhnf cfg.extraOpaque leafVal
    if leafW.isAppOfArity ``Sum.inl 3 then
      let envNext := leafW.appArg!
      -- Extract `s' : CleanS` and prove `R_A envNext s'`!
      -- First rewrite any `(envCur.backs aid m)` inside `envNext.backs` via `hBackProps`:
      let some (sNext, hRANext) ←
        extractLoopLeafState? cfg eff ctxExpr envCur invBackMeta hBackProps invSymMeta invBackMeta invCompTys envNext
        | return none
      let inlClean ← mkAppOptM ``Sum.inl #[some cleanSTy, some cleanBTy, some sNext]
      let cleanTree ← mkITreePure eff cleanSumTy inlClean
      let pPure ← mkAppOptM ``ITreeSim.pure
        #[some eff, none, some cleanSumTy, some sumRelExpr, some leafVal, some inlClean, some hRANext]
      return ← wrapSimLeft cleanTree pPure
    else if leafW.isAppOfArity ``Sum.inr 3 then
      let exitValW ← shallowWhnf cfg.extraOpaque leafW.appArg!
      if exitValW.isAppOfArity ``SymExitVal.normal 2 then
        let envBrk := exitValW.appArg!
        let some (bClean, hRBrk) ←
          extractLoopLeafState? cfg eff ctxExpr envCur invBackMeta hBackProps brkSymMeta brkBackMeta brkCompTys envBrk
          | return none
        let inrClean ← mkAppOptM ``Sum.inr #[some cleanSTy, some cleanBTy, some bClean]
        let cleanTree ← mkITreePure eff cleanSumTy inrClean
        let pEx ← mkAppM ``And.intro #[← mkEqRefl exitValW, hRBrk]
        let rBGoal := R_B.beta #[leafW.appArg!, bClean]
        let .app (.app _ _) exPred := rBGoal | return none
        let hRBPf ← mkAppOptM ``Exists.intro #[some rawEnvTy, some exPred, some envBrk, some pEx]
        let pPure ← mkAppOptM ``ITreeSim.pure
          #[some eff, none, some cleanSumTy, some sumRelExpr, some leafVal, some inrClean, some hRBPf]
        return ← wrapSimLeft cleanTree pPure

  -- Case 2: Termination leaves (`panic`, `ub`, `exitStop`):
  if w.isAppOfArity ``Aeneas.ITree.panic 3 then
    let instSub := (w.getAppArgs)[1]!
    let cleanTree := mkApp3 w.getAppFn eff instSub cleanSumTy
    let pSim := mkAppN (mkConst ``ITreeSim.panic) #[eff, instSub, (w.getAppArgs)[2]!, cleanSumTy, sumRelExpr]
    return ← wrapSimLeft cleanTree pSim
  if w.isAppOfArity ``Aeneas.ITree.ub 4 then
    let uArgs := w.getAppArgs
    let cleanTree := mkApp4 w.getAppFn eff uArgs[1]! cleanSumTy uArgs[3]!
    let pSim := mkAppN (mkConst ``ITreeSim.ub) #[eff, uArgs[1]!, uArgs[2]!, cleanSumTy, sumRelExpr, uArgs[3]!]
    return ← wrapSimLeft cleanTree pSim
  if w.isAppOfArity ``MiniRust.Iris.TermE.term 4 then
    let uArgs := w.getAppArgs
    let cleanTree := mkApp4 w.getAppFn eff uArgs[1]! cleanSumTy uArgs[3]!
    let pSim := mkAppN (mkConst ``ITreeSim.term) #[eff, uArgs[1]!, uArgs[2]!, cleanSumTy, sumRelExpr, uArgs[3]!]
    return ← wrapSimLeft cleanTree pSim

  -- Case 3: `Bind.bind` (`u >>= k`) where `u` does NOT depend on `envCur`!
  if let some (_, α, _, u, k) := matchITreeBind? w then
    if !u.containsFVar envCur.fvarId! then
      let bNm := match k with | .lam n _ _ _ => if n.isAnonymous then `x else n | _ => `x
      let kRes? ← withLocalDeclD bNm α fun x => do
        let some (cBody, pSimBody) ←
          normalizeLoopStepSim? cfg eff rawEnvTy rawExitTy cleanSTy cleanBTy cleanSumTy
            sumRelExpr R_A R_B invSymMeta invBackMeta invCompTys brkSymMeta brkBackMeta brkCompTys
            envCur hBackProps (k.beta #[x])
          | return none
        return some (← mkLambdaFVars #[x] cBody, ← mkLambdaFVars #[x] pSimBody)
      let some (kClean, pfKSim) := kRes? | return none
      let cleanTree ← mkITreeBind eff α cleanSumTy u kClean
      let pSim ← mkAppOptM ``ITreeSim.bind_same_left
        #[some eff, some α, none, some cleanSumTy, some sumRelExpr, some u, some k, some kClean, some pfKSim]
      return ← wrapSimLeft cleanTree pSim

  -- Case 4: `ite c t f` where `c` does NOT depend on `envCur`:
  if w.isAppOfArity ``ite 5 then
    let iArgs := w.getAppArgs
    let c := iArgs[1]!; let instDec := iArgs[2]!
    if !c.containsFVar envCur.fvarId! then
      let some (tClean, pSimT) ←
        normalizeLoopStepSim? cfg eff rawEnvTy rawExitTy cleanSTy cleanBTy cleanSumTy
          sumRelExpr R_A R_B invSymMeta invBackMeta invCompTys brkSymMeta brkBackMeta brkCompTys
          envCur hBackProps iArgs[3]!
        | return none
      let some (fClean, pSimF) ←
        normalizeLoopStepSim? cfg eff rawEnvTy rawExitTy cleanSTy cleanBTy cleanSumTy
          sumRelExpr R_A R_B invSymMeta invBackMeta invCompTys brkSymMeta brkBackMeta brkCompTys
          envCur hBackProps iArgs[4]!
        | return none
      let cleanTree ← mkAppOptM ``ite #[some (← mkAppM ``_root_.ITree.ITree #[eff, cleanSumTy]), some c, some instDec, some tClean, some fClean]
      let pT' ← withLocalDeclD `_hc c fun _hc => mkLambdaFVars #[_hc] pSimT
      let pF' ← withLocalDeclD `_hnc (← mkAppM ``Not #[c]) fun _hnc => mkLambdaFVars #[_hnc] pSimF
      let pSim ← mkAppOptM ``ITreeSim.ite
        #[some eff, none, some cleanSumTy, some sumRelExpr, some c, some instDec,
          some iArgs[3]!, some iArgs[4]!, some tClean, some fClean, some pT', some pF']
      return ← wrapSimLeft cleanTree pSim

  -- Case 5: User-ADT / `Option` / `Bool` `<Ind>.casesOn` where scrutinee does NOT depend on `envCur`!
  let .const fnName _ := w.getAppFn | return none
  if fnName.getString! == "casesOn" then
    let indName := fnName.getPrefix
    let env ← getEnv
    if let some (.inductInfo ival) := env.find? indName then
      let scrutIdx := ival.numParams + 1 + ival.numIndices
      if w.getAppNumArgs == scrutIdx + 1 + ival.ctors.length && ival.numIndices == 0 then
        let wArgs := w.getAppArgs
        let tyParams := wArgs.extract 0 ival.numParams
        let scrut := wArgs[scrutIdx]!
        if !scrut.containsFVar envCur.fvarId! then
          let cleanTreeTy ← mkAppM ``_root_.ITree.ITree #[eff, cleanSumTy]
          let mut cleanBrs : Array Expr := #[]
          let mut simBrs : Array Expr := #[]
          for i in [:ival.ctors.length] do
            let ctorName := ival.ctors[i]!
            let some (.ctorInfo cval) := env.find? ctorName | return none
            let minor := wArgs[scrutIdx + 1 + i]!
            let ctorAppParams := mkAppN (mkConst ctorName (ival.levelParams.map fun _ => Level.zero)) tyParams
            let ctorTy ← inferType ctorAppParams
            let brRes? ← forallBoundedTelescope ctorTy (some cval.numFields) fun fvars _ => do
              let rawArm := minor.beta fvars
              let some (cArm, pSimArm) ←
                normalizeLoopStepSim? cfg eff rawEnvTy rawExitTy cleanSTy cleanBTy cleanSumTy
                  sumRelExpr R_A R_B invSymMeta invBackMeta invCompTys brkSymMeta brkBackMeta brkCompTys
                  envCur hBackProps rawArm
                | return none
              return some (← mkLambdaFVars fvars cArm, ← mkLambdaFVars fvars pSimArm)
            let some (cBr, pBr) := brRes? | return none
            cleanBrs := cleanBrs.push cBr
            simBrs := simBrs.push pBr
          let scrutTy ← inferType scrut
          let casesValConst := mkConst fnName (Level.succ Level.zero :: ival.levelParams.map fun _ => Level.zero)
          let cleanMotive ← withLocalDeclD `y scrutTy fun y => mkLambdaFVars #[y] cleanTreeTy
          let cleanCases := mkAppN casesValConst (tyParams ++ #[cleanMotive, scrut] ++ cleanBrs)
          -- Prove `ITreeSim sumRelExpr w cleanCases` directly via `<Ind>.casesOn` into `Prop`,
          -- replacing ONLY argument `scrutIdx` of `w` and `cleanCases`:
          let propCasesConst := mkConst fnName (Level.zero :: ival.levelParams.map fun _ => Level.zero)
          let lhsFn ← withLocalDeclD `y scrutTy fun y =>
            mkLambdaFVars #[y] (mkAppN w.getAppFn ((wArgs.set! scrutIdx y)))
          let rhsFn ← withLocalDeclD `y scrutTy fun y =>
            mkLambdaFVars #[y] (mkAppN casesValConst (tyParams ++ #[cleanMotive, y] ++ cleanBrs))
          let propMotiveExact ← withLocalDeclD `y scrutTy fun y => do
            mkLambdaFVars #[y] (← mkAppOptM ``ITreeSim
              #[some eff, none, some cleanSumTy, some sumRelExpr, some (lhsFn.beta #[y]), some (rhsFn.beta #[y])])
          let pfCases := mkAppN propCasesConst (tyParams ++ #[propMotiveExact, scrut] ++ simBrs)
          let goalSim ← mkAppOptM ``ITreeSim #[some eff, none, some cleanSumTy, some sumRelExpr, some w, some cleanCases]
          return ← wrapSimLeft cleanCases (mkApp2 (mkConst ``id [Level.zero]) goalSim pfCases)

  return none

/-- Extracts `(cleanTuple, rEnvProof)` at a loop back-edge or exit leaf `envLeaf` where `envLeaf`
    was computed from symbolic `envCur` (rewriting any `(envCur.backs aid m)` calls inside
    `envLeaf.backs` via `hBackProps`). -/
partial def extractLoopLeafState? (cfg : ShallowNormConfig) (eff ctxExpr envCur : Expr)
    (invBackMeta : Array (AbsId × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Option Expr))
    (hBackProps : Array Expr)
    (targetSymMeta : Array (SymId × Expr × Expr × Expr × Expr × Expr × Option Expr))
    (targetBackMeta : Array (AbsId × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr × Option Expr))
    (targetCompTys : Array Expr)
    (envLeaf : Expr) : MetaM (Option (Expr × Expr)) := do
  let mut cleanVals : Array Expr := #[]
  let mut propPfs : Array Expr := #[]
  -- 1. Live symbols:
  for (σ, τExpr, rawTy, cleanTy, toRaw, ofRaw, isoOpt) in targetSymMeta do
    let lookupE ← mkAppM ``SymValEnv.sym #[← mkAppM ``SymExecEnv.vals #[envLeaf], toExpr σ, τExpr]
    let (lookupCbv, pCbv0) ← shallowCbv cfg.cbvOpaqueSet lookupE
    let mut lookupW ← shallowWhnf cfg.extraOpaque lookupCbv
    let mut pLookup := pCbv0
    if let some (rwE, pRw) ← tryApplyLocalRewrites? cfg lookupW then
      let (rwCbv, pCbv1) ← shallowCbv cfg.cbvOpaqueSet rwE
      pLookup ← mkEqTransFast (← mkEqTransFast pLookup pRw) pCbv1
      lookupW ← shallowWhnf cfg.extraOpaque rwCbv
    if !lookupW.isAppOfArity ``Option.some 2 then return none
    let rawVal := lookupW.appArg!
    let (cleanVal, pCleanSimp) ← simplifyValueExpr cfg (mkApp ofRaw rawVal)
    if cleanVal.containsFVar envCur.fvarId! then return none
    let (rawSimp, pRawSimp) ← simplifyValueExpr cfg rawVal
    let targetRaw := mkApp toRaw cleanVal
    let pValTotal? : Option Expr ←
      if ← isDefEq rawSimp targetRaw then
        pure (some pRawSimp)
      else if let some isoE := isoOpt then
        let pToOf ← mkAppOptM ``CarrierIso.toRaw_ofRaw #[some cleanTy, some rawTy, some isoE, some rawVal]
        let pCongrTo ← mkCongrArgFast toRaw pCleanSimp
        pure (some (← mkEqTransFast (← mkEqSymm pToOf) pCongrTo))
      else
        let rTyW ← shallowWhnf cfg.extraOpaque rawTy
        match ← tryEnumCarrierTwoUnitSymm? toRaw ofRaw rTyW rawSimp with
        | some pRawEq => pure (some (← mkEqTransFast pRawSimp pRawEq))
        | none => pure none
    let some pValTotal := pValTotal? | return none
    let someFn ← withLocalDeclD `z rawTy fun z =>
      mkLambdaFVars #[z] (mkApp2 (mkConst ``Option.some [Level.zero]) rawTy z)
    let pSome ← mkCongrArgFast someFn pValTotal
    let pFull ← mkEqTransFast pLookup pSome
    let pTyped := mkApp2 (mkConst ``id [Level.zero])
      (← mkEq lookupE (mkApp2 (mkConst ``Option.some [Level.zero]) rawTy targetRaw)) pFull
    cleanVals := cleanVals.push cleanVal
    propPfs := propPfs.push pTyped

  -- 2. Live backward closures:
  let slotMapTy ← mkAppM ``SlotValMap #[ctxExpr]
  for (aid, inKE, inTE, outKE, outTE, cleanInTy, cleanOutTy, toRawIn, ofRawIn, toRawOut, ofRawOut, isoOutOpt) in targetBackMeta do
    let rawBackE := mkApp (← mkAppM ``SymExecEnv.backs #[envLeaf]) (toExpr aid)
    let cleanBack ← withLocalDeclD `xIn cleanInTy fun xIn => do
      let rawInVal := mkApp toRawIn xIn
      let mInOpt ← mkAppM ``writeSlotKeysRightProd
        #[ctxExpr, ← mkAppM ``SlotValMap.empty #[ctxExpr], inKE, inTE, rawInVal]
      let mIn ← mkAppM ``Option.getD #[mInOpt, ← mkAppM ``SlotValMap.empty #[ctxExpr]]
      let callRaw := mkApp rawBackE mIn
      let rawOutTy ← inferType (mkApp toRawOut (← mkFreshExprMVar (some cleanOutTy)))
      let readRaw ← mkITreeBind eff slotMapTy cleanOutTy callRaw
        (← withLocalDeclD `mOut slotMapTy fun mOut => do
          let optOut ← mkAppM ``readSlotKeysRightProd? #[ctxExpr, mOut, outKE, outTE]
          let ubBranch ← mkAppOptM ``Aeneas.ITree.ub #[some eff, none, some cleanOutTy, some (toExpr "missing loop leaf back")]
          let someBranch ← withLocalDeclD `vOut rawOutTy fun vOut => do
            mkLambdaFVars #[vOut] (← mkITreePure eff cleanOutTy (mkApp ofRawOut vOut))
          let motive ← withLocalDeclD `o (← inferType optOut) fun o => do
            mkLambdaFVars #[o] (← mkAppM ``_root_.ITree.ITree #[eff, cleanOutTy])
          let casesE ← mkAppOptM ``Option.casesOn #[some rawOutTy, some motive, some optOut, some ubBranch, some someBranch]
          mkLambdaFVars #[mOut] casesE)
      let (cleanBody, _) ← preSubstituteBackCalls cfg eff ctxExpr envCur invBackMeta hBackProps readRaw
      mkLambdaFVars #[xIn] cleanBody
    if cleanBack.containsFVar envCur.fvarId! then return none

    let rawInProdTy ← inferType (mkApp toRawIn (← mkFreshExprMVar (some cleanInTy)))
    let pfBack? ← withLocalDeclD `m slotMapTy fun m =>
      withLocalDeclD `vIn rawInProdTy fun vIn => do
        let readLhs ← mkAppM ``readSlotKeysRightProd? #[ctxExpr, m, inKE, inTE]
        let hReadTy ← mkEq readLhs (← mkAppOptM ``Option.some #[some rawInProdTy, some vIn])
        withLocalDeclD `hRead hReadTy fun hRead => do
          let readLhsW ← shallowWhnf cfg.extraOpaque readLhs
          let mut innerRewrites := cfg.localRewrites
          if !readLhsW.isAppOfArity ``Option.some 2 then
            let optVIn ← mkAppOptM ``Option.some #[some rawInProdTy, some vIn]
            innerRewrites := innerRewrites.push (readLhsW, optVIn, hRead)
            let (lhsCbv, pLCbv) ← shallowCbv cfg.cbvOpaqueSet readLhsW
            if lhsCbv != readLhsW then
              innerRewrites := innerRewrites.push (lhsCbv, optVIn, ← mkEqTransFast (← mkEqSymm pLCbv) hRead)
          let cfgM := { cfg with localRewrites := innerRewrites }
          let lhsTree := mkApp rawBackE m
          let rhsTree ← mkITreeBind eff cleanOutTy slotMapTy
            (cleanBack.beta #[mkApp ofRawIn vIn])
            (← withLocalDeclD `cOut cleanOutTy fun cOut => do
              let wOpt ← mkAppM ``writeSlotKeysRightProd
                #[ctxExpr, ← mkAppM ``SlotValMap.empty #[ctxExpr], outKE, outTE, mkApp toRawOut cOut]
              let wMap ← mkAppM ``Option.getD #[wOpt, ← mkAppM ``SlotValMap.empty #[ctxExpr]]
              mkLambdaFVars #[cOut] (← mkITreePure eff slotMapTy wMap))
          let (lhsNorm, pLhs) ← preSubstituteBackCalls cfgM eff ctxExpr envCur invBackMeta hBackProps lhsTree
          let (rhsNorm, pRhs) ← normalizeCharonITree cfgM rhsTree
          let bridge? ←
            if ← isDefEq lhsNorm rhsNorm then
              pure (some (← mkEqRefl lhsNorm))
            else
              tryBridgeSlotMapITree? cfgM eff slotMapTy toRawOut ofRawOut
                (isoOutOpt.map fun isoE => (cleanOutTy, isoE)) lhsNorm rhsNorm
          let some pBridge := bridge? | return none
          let pEq ← mkEqTransFast (← mkEqTransFast pLhs pBridge) (← mkEqSymm pRhs)
          let pGoal := mkApp2 (mkConst ``id [Level.zero]) (← mkEq lhsTree rhsTree) pEq
          return some (← mkLambdaFVars #[m, vIn, hRead] pGoal)
    let some pfBack := pfBack? | return none
    cleanVals := cleanVals.push cleanBack
    propPfs := propPfs.push pfBack

  return some (← mkRightProdVals targetCompTys cleanVals, ← mkConjProof propPfs)

end

end SimplifyAndNormalize

/-! ## Section 4: Top-Level `normalizeCharonFn` Entry Point -/

section NormalizeCharonFn

/-- Collects ordered `(invState, brk0Join?)` loop certificates from a statement certificate list. -/
partial def collectLoopCertStates (cs : List SymStmtCert) : List (SymState × Option SymState) :=
  cs.flatMap fun
    | .loop _ _ inv _ body brk0 => (inv, brk0) :: collectLoopCertStates body
    | .switchConcrete _ _ arm _ _ _ => collectLoopCertStates arm
    | .switchSym _ _ tc fc _ _ _ _ _ => collectLoopCertStates tc ++ collectLoopCertStates fc
    | .switchInt _ _ arms defC _ _ _ _ _ =>
      (arms.flatMap collectLoopCertStates) ++ collectLoopCertStates defC
    | .switchEnumSym _ _ arms _ _ _ => arms.flatMap collectLoopCertStates
    | _ => []

/-- Discovers all `#aeneas_gen_types` user-ADT carrier bijections (`<Ns>.<Adt>.toCarrier` / `ofCarrier` /
    `ofCarrier_toCarrier`) in the current `Environment` under namespace `ns`. -/
def discoverNamespaceAdtIsos (env : Environment) (ns : Name) (krate : Crate) : Array UserAdtIsoEntry := Id.run do
  let mut out : Array UserAdtIsoEntry := #[]
  for td? in krate.typeDecls do
    if let some td := td? then
      let adtShort := sanitizeShallowIdent s!"Adt_{td.id}" td.itemMeta.shortName
      for candAdt in [ns ++ Name.mkSimple adtShort, Name.mkSimple adtShort] do
        let toC := candAdt ++ `toCarrier
        let ofC := candAdt ++ `ofCarrier
        let thm := candAdt ++ `ofCarrier_toCarrier
        let toOfC := candAdt ++ `toCarrier_ofCarrier
        let cmapC := candAdt ++ `carrierMap_eq
        if env.contains candAdt && env.contains toC && env.contains ofC && env.contains thm then
          if !out.any (fun e => e.adtConst == candAdt) then
            out := out.push {
              typeDeclId := td.id
              adtConst := candAdt
              toCarrierConst := toC
              ofCarrierConst := ofC
              ofToThmConst := thm
              toOfThmConst? := if env.contains toOfC then some toOfC else none
              carrierMapEqConst? := if env.contains cmapC then some cmapC else none
            }
  return out

/-- Normalizes a fully applied `ITree` body expression `rawBodyExpr : ITree (termE ⊕ₑ Eff) Ret`
    for `fd` certified by `cert`, returning `(cleanBodyExpr, kernelEqPfExpr : rawBodyExpr = cleanBodyExpr)`. -/
def normalizeCharonFn (krate : Crate) (fd : FunDecl) (cert : SymBodyCert)
    (effExpr : Expr) (ctxExpr? : Option Expr)
    (extraOpaque : NameHashSet) (adtIsos : Array UserAdtIsoEntry)
    (rawBodyExpr : Expr)
    (symTyListIsoFn? : Option (List SymTy → MetaM (Expr × Expr × Expr)) := none) :
    MetaM (Expr × Expr) := do
  let fnCtx? :=
    match mkInitSymResult? krate fd 64, ctxExpr? with
    | some initRes, some ctxE => some (krate, fd, initRes, ctxE)
    | _, _ => none
  let cbvOpq ← buildShallowCbvOpaqueSet extraOpaque
  let allLoops := collectLoopCertStates cert.stmts
  let loopRef ← IO.mkRef allLoops
  let cfg : ShallowNormConfig := {
    effExpr := effExpr
    extraOpaque := extraOpaque
    cbvOpaqueSet := cbvOpq
    adtIsos := adtIsos
    loopStatesRef? := some loopRef
    allLoopStates := allLoops
    fnCtx? := fnCtx?
    symTyListIsoFn? := symTyListIsoFn?
  }
  normalizeCharonITree cfg rawBodyExpr

end NormalizeCharonFn

end Aeneas.Elab
