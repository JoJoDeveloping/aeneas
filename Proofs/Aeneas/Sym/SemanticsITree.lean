import Proofs.Aeneas.Sym.SemanticsITreeStmts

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

/-! ## Section 4: Top-Level Certificates (`BorrowChecksCharonGen`, `BorrowChecksDropGlue`) & Litmus Canaries -/

section TopLevelCertificates

/-- Initial `SymValEnv` binding every parameter's symbolic variables from `paramVals` to `args` (`[P1-1]`). -/
inductive InitParamEnv {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω₀ : SymState) (info : InferredSigSlots) (paramVals : List SymVal)
    (args : rightProdType (info.sig.inputs.map ctx.carrier)) (Γ₀ : SymValEnv ctx) : Prop where
  | mk
      (hmatch : ∀ (i : Nat) (v : SymVal) (τ : SymTy) (p : Σ τ' : SymTy, ctx.carrier τ'),
        paramVals[i]? = some v → info.sig.inputs[i]? = some τ →
        (unpackRightProd ctx info.sig.inputs args)[i]? = some p →
        ∃ hτ : p.1 = τ,
          EvalSymVal krate opaqueAdts ctx sglob Ω₀ Γ₀ v τ (cast (congrArg ctx.carrier hτ) p.2))

/-- Table of callee and destructor Layer-1 specifications supplied to `BorrowChecksCharonGen` /
    `BorrowChecksDropGlue` (defaults to empty / noop for leaf functions, `[P1-2]`). -/
structure CalleeSpecTable (Eff : Effect.{0}) (krate : Crate) (fd : FunDecl)
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64) : Type 1 where
  dropOracle : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle},
    DropSpecOracle Eff krate
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd) :=
    fun {_ _ _ _ _ _} => { isNoopDrop := fun _ _ => true, dropItree := fun _ _ _ => pure () }
  callOracle : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle},
    CallSpecOracle Eff krate
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd) :=
    fun {_ _ _ _ _ _} _ => none

private theorem returnAndBackTuple_eq_mut {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {info : InferredSigSlots}
    (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hmut : info.sig.hasNonStaticMutSignature = true) :
    ReturnAndBackTuple Eff krate fd tyCarriers constVals dicts adtMap aliasFuel =
      (evalHiCarrier krate fd tyCarriers constVals dicts info.sig.output adtMap ×
       BackClosureTuple Eff krate fd tyCarriers constVals dicts info adtMap) := by
  simp only [ReturnAndBackTuple, hinf, hmut, ↓reduceIte]

private theorem returnAndBackTuple_eq_nonmut {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {info : InferredSigSlots}
    (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hmut : info.sig.hasNonStaticMutSignature = false) :
    ReturnAndBackTuple Eff krate fd tyCarriers constVals dicts adtMap aliasFuel =
      evalHiCarrier krate fd tyCarriers constVals dicts info.sig.output adtMap := by
  simp only [ReturnAndBackTuple, hinf, hmut, Bool.false_eq_true, ↓reduceIte]

mutual
  def nestedParamPipeSlots (ρ : RegionVar) : SymTy → SymVal → List (LLBC.Loan × SymTy)
    | .ref ρ' inner .Mut, .borrowMut ℓ_out (.symB _ _) =>
      if ρ != .erased && ρ' != .erased && ρ' != ρ && inner.hasBorrows &&
         inner.nestedMutShapeOk && inner.containsRegion ρ then
        (inner.giveBackSlotTy? [ρ]).toList.map (ℓ_out, ·)
      else []
    | .tuple τs, .tuple vs => nestedParamPipeSlotsList ρ τs vs
    | .box τ, .box v => nestedParamPipeSlots ρ τ v
    | .pattern τ _, v => nestedParamPipeSlots ρ τ v
    | _, _ => []

  def nestedParamPipeSlotsList (ρ : RegionVar) : List SymTy → List SymVal → List (LLBC.Loan × SymTy)
    | t :: ts, v :: vs => nestedParamPipeSlots ρ t v ++ nestedParamPipeSlotsList ρ ts vs
    | _, _ => []
end

/-- Initialize `backs` for `InitSymResult` with the parameter-to-external identity relays mapping
    `InitSymDag`'s parameter loans/projs in `A_out ρ` to `InitExternDag`'s external borrows/projs in `A_ext ρ`
    AND `pipeAbsIds`'s `(.proj σ_ext ρ)` in `P_ext ρ` to `(.loanInner ℓ_out ρ)` for nested mutable borrows. -/
def initParamBacks {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (initRes : InitSymResult) :
    AbsId → LocalBackClosure ctx :=
  let mainBacks : AbsId → LocalBackClosure ctx := initRes.mainAbsIds.foldl (fun backs (ρ, id_m) =>
    match initRes.state.findAbs? id_m with
    | none => backs
    | some A_m =>
      let inKeys := A_m.entries.filterMap (inSlotKeyOfEntry? ρ)
      let outKeys := (initRes.extEntries ρ).filterMap (outSlotKeyOfEntry? ρ)
      let pairs := inKeys.zip outKeys
      let fn : LocalBackClosure ctx := fun m =>
        pure (pairs.foldl (fun acc ((k_in, ty_in), (k_out, ty_out)) =>
          match m.getTyped? k_in ty_in with
          | some a =>
            if h : ty_in = ty_out then acc.insert k_out ty_out (cast (congrArg ctx.carrier h) a)
            else if he : ty_in.eraseSlotTy = ty_out.eraseSlotTy then
              acc.insert k_out ty_out (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a)
            else acc
          | none => acc) (SlotValMap.empty ctx))
      fun id => if id == id_m then fn else backs id) (fun _ _ => pure (SlotValMap.empty ctx))
  initRes.pipeAbsIds.foldl (fun backs (ρ, id_p) =>
    let inKeys := (initRes.extEntriesPipe ρ).filterMap (inSlotKeyOfEntry? ρ)
    let outTargets := (initRes.info.sig.inputs.zip initRes.paramVals).flatMap fun (t, v) =>
      nestedParamPipeSlots ρ t v
    let pairs := inKeys.zip outTargets
    let fn : LocalBackClosure ctx := fun m =>
      pure (pairs.foldl (fun acc ((k_in, ty_in), (ℓ_out, ty_out)) =>
        match m.getTyped? k_in ty_in with
        | some a =>
          if h : ty_in = ty_out then acc.insert (.loanInner ℓ_out ρ) ty_out (cast (congrArg ctx.carrier h) a)
          else if he : ty_in.eraseSlotTy = ty_out.eraseSlotTy then
            acc.insert (.loanInner ℓ_out ρ) ty_out (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a)
          else acc
        | none => acc) (SlotValMap.empty ctx))
    fun id => if id == id_p then fn else backs id) mainBacks

/-- Like `inSlotKeyOfEntry?`, but for `outlLinks (rs, ρ)` entries `.projLoans σ τ [r]` /
    `.symProj σ τ [r] true` where `r ≠ ρ`, extracts key `(.proj σ r, τ_s)` at `[r]`. -/
def finalInSlotKeyOfEntry? (ρ : RegionVar) : AbsProjEntry → Option (BackSlotKey × SymTy)
  | .loanMut ℓ τ => some (.loan ℓ, τ)
  | .projLoans σ τ [r] => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)
  | .projLoans σ τ _ => (τ.giveBackSlotTy? [ρ]).map fun τ_s => (.proj σ ρ, τ_s)
  | .symProj σ τ [r] true => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)
  | .symProj σ τ _ true => (τ.giveBackSlotTy? [ρ]).map fun τ_s => (.proj σ ρ, τ_s)
  | _ => none

/-- Order `A_ext` output keys as `directLoanKeys ++ nonNestedProjKeys ++ nestedProjKeys`,
    matching `inputs.backOutSlotTysAt ++ inputs.nestedMutInnerSlotsAt`. -/
def partitionExtOutKeys (ρ : RegionVar) (extEntries : List AbsProjEntry) :
    List (BackSlotKey × SymTy) :=
  let keyed := extEntries.filterMap fun e => (outSlotKeyOfEntry? ρ e).map fun p => (e, p)
  let directLoan := keyed.filterMap fun (_, p) =>
    match p.1 with | .loan _ => some p | _ => none
  let nonNestedProj := keyed.filterMap fun (e, p) =>
    match e, p.1 with
    | .projBorrows _ τ _, .proj _ _ => if τ.isSymProjHeadDag then some p else none
    | _, _ => none
  let nestedProj := keyed.filterMap fun (e, p) =>
    match e, p.1 with
    | .projBorrows _ τ _, .proj _ _ => if !τ.isSymProjHeadDag then some p else none
    | .symProj _ _ _ false, .proj _ _ => some p
    | _, _ => none
  directLoan ++ nonNestedProj ++ nestedProj

mutual
  def retNestedPipeOutKeysAt (innerOrigin : LLBC.Loan → LLBC.Loan) (ρ : RegionVar) :
      SymTy → SymVal → List BackSlotKey
    | .tuple τs, .tuple vs => retNestedPipeOutKeysAtList innerOrigin ρ τs vs
    | .box τ, .box v => retNestedPipeOutKeysAt innerOrigin ρ τ v
    | .pattern τ _, v => retNestedPipeOutKeysAt innerOrigin ρ τ v
    | .ref ρ' inner .Mut, .borrowMut ℓ_r _ =>
      if ρ != .erased && ρ' != .erased && ρ' != ρ && inner.hasBorrows &&
         inner.nestedMutShapeOk && inner.containsRegion ρ &&
         (inner.giveBackSlotTy? [ρ]).isSome then [.loanInner (innerOrigin ℓ_r) ρ]
      else []
    | _, _ => []

  def retNestedPipeOutKeysAtList (innerOrigin : LLBC.Loan → LLBC.Loan) (ρ : RegionVar) :
      List SymTy → List SymVal → List BackSlotKey
    | t :: ts, v :: vs => retNestedPipeOutKeysAt innerOrigin ρ t v ++ retNestedPipeOutKeysAtList innerOrigin ρ ts vs
    | _, _ => []
end

@[simp] theorem retNestedPipeOutKeysAt_unit (innerOrigin : LLBC.Loan → LLBC.Loan) (ρ : RegionVar) (v : SymVal) :
    retNestedPipeOutKeysAt innerOrigin ρ .unit v = [] := by
  cases v with | tuple vs => cases vs <;> rfl | _ => rfl

mutual
  def retOuterToPipeKeysAt (innerOrigin : LLBC.Loan → LLBC.Loan := id)
      (ρ_out ρ_in : RegionVar) : SymTy → SymVal → List BackSlotKey
    | .tuple τs, .tuple vs => retOuterToPipeKeysAtList innerOrigin ρ_out ρ_in τs vs
    | .box τ, .box v => retOuterToPipeKeysAt innerOrigin ρ_out ρ_in τ v
    | .pattern τ _, v => retOuterToPipeKeysAt innerOrigin ρ_out ρ_in τ v
    | .ref ρ' inner .Mut, .borrowMut ℓ_r _ =>
      if ρ' == ρ_out && ρ' != ρ_in && inner.hasBorrows && inner.nestedMutShapeOk &&
         inner.containsRegion ρ_in && (inner.giveBackSlotTy? [ρ_in]).isSome then
        [.outerToPipe (innerOrigin ℓ_r) ρ_in]
      else []
    | _, _ => []

  def retOuterToPipeKeysAtList (innerOrigin : LLBC.Loan → LLBC.Loan := id)
      (ρ_out ρ_in : RegionVar) : List SymTy → List SymVal → List BackSlotKey
    | t :: ts, v :: vs =>
      retOuterToPipeKeysAt innerOrigin ρ_out ρ_in t v ++
      retOuterToPipeKeysAtList innerOrigin ρ_out ρ_in ts vs
    | _, _ => []
end

@[simp] theorem retOuterToPipeKeysAt_unit (innerOrigin : LLBC.Loan → LLBC.Loan)
    (ρ_out ρ_in : RegionVar) (v : SymVal) :
    retOuterToPipeKeysAt innerOrigin ρ_out ρ_in .unit v = [] := by
  cases v with | tuple vs => cases vs <;> rfl | _ => rfl

mutual
  def routeRetNestedLoansAux {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
      (ctx : PolyTyCtx Eff krate fd) (innerOrigin : LLBC.Loan → LLBC.Loan)
      (ni : List RegionVar) (m_in : SlotValMap ctx) :
      SymTy → SymVal → SlotValMap ctx → SlotValMap ctx
    | .tuple τs, .tuple vs, acc => routeRetNestedLoansAuxList ctx innerOrigin ni m_in τs vs acc
    | .box τ, .box v, acc => routeRetNestedLoansAux ctx innerOrigin ni m_in τ v acc
    | .pattern τ _, v, acc => routeRetNestedLoansAux ctx innerOrigin ni m_in τ v acc
    | .ref ρ' inner .Mut, .borrowMut ℓ_r _, acc =>
      if ρ' != .erased && inner.hasBorrows && inner.nestedMutShapeOk then
        match m_in.getTyped? (.loan ℓ_r) inner with
        | none => acc
        | some a_outer =>
          (ni.filter (fun ρ_in => ρ_in != ρ' && inner.containsRegion ρ_in)).foldl (fun acc' ρ_in =>
            match inner.giveBackSlotTy? [ρ_in] with
            | none => acc'
            | some slotTy =>
              match acc'.getTyped? (.outerToPipe (innerOrigin ℓ_r) ρ_in) slotTy with
              | some _ => acc'
              | none =>
                match extractGiveBackSlotFromCarrier? ctx ρ_in 32 inner a_outer slotTy with
                | some a_in => acc'.insert (.outerToPipe (innerOrigin ℓ_r) ρ_in) slotTy a_in
                | none => acc') acc
      else acc
    | _, _, acc => acc

  def routeRetNestedLoansAuxList {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
      (ctx : PolyTyCtx Eff krate fd) (innerOrigin : LLBC.Loan → LLBC.Loan)
      (ni : List RegionVar) (m_in : SlotValMap ctx) :
      List SymTy → List SymVal → SlotValMap ctx → SlotValMap ctx
    | t :: ts, v :: vs, acc =>
      routeRetNestedLoansAuxList ctx innerOrigin ni m_in ts vs
        (routeRetNestedLoansAux ctx innerOrigin ni m_in t v acc)
    | _, _, acc => acc
end

def routeRetNestedLoans {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (ni : List RegionVar)
    (τ : SymTy) (v : SymVal) (m₀ : SlotValMap ctx)
    (innerOrigin : LLBC.Loan → LLBC.Loan := id) : SlotValMap ctx :=
  routeRetNestedLoansAux ctx innerOrigin ni m₀ τ v (SlotValMap.empty ctx)

@[simp] theorem routeRetNestedLoans_unit {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (ni : List RegionVar) (v : SymVal) (m : SlotValMap ctx)
    (innerOrigin : LLBC.Loan → LLBC.Loan := id) :
    routeRetNestedLoans ctx ni .unit v m innerOrigin = SlotValMap.empty ctx := by
  cases v with | tuple vs => cases vs <;> rfl | _ => rfl

/-- Order `A_out_ret` input keys as `directLoanKeys ++ nonNestedProjKeys ++ nestedProjKeys`,
    matching `output.mutBorrowSlotTysAt ++ output.nestedMutInnerSlotsAt`. -/
def partitionRetInKeys (ρ : RegionVar) (retEntries : List AbsProjEntry) :
    List (BackSlotKey × SymTy) :=
  let keyed := retEntries.filterMap fun e => (finalInSlotKeyOfEntry? ρ e).map fun p => (e, p)
  let directLoan := keyed.filterMap fun (_, p) =>
    match p.1 with | .loan _ => some p | _ => none
  let nonNestedProj := keyed.filterMap fun (e, p) =>
    match e, p.1 with
    | .projLoans _ τ _, .proj _ _ => if τ.isSymProjHeadDag then some p else none
    | _, _ => none
  let nestedProj := keyed.filterMap fun (e, p) =>
    match e, p.1 with
    | .projLoans _ τ _, .proj _ _ => if !τ.isSymProjHeadDag then some p else none
    | .symProj _ _ _ true, .proj _ _ => some p
    | _, _ => none
  directLoan ++ nonNestedProj ++ nestedProj

/-- Extract ordered input `BackSlotKey`s from `spec.inEntries`, matching `[r]` on `outlLinks`
    entries and ordering `A_out_ret` in exact `mutBorrowSlotTysAt ++ nestedMutInnerSlotsAt` slot order. -/
def finalSpecInKeys (info : InferredSigSlots) (ρ : RegionVar) (isPipe : Bool)
    (inEntries : List AbsProjEntry) (retVal? : Option SymVal := none)
    (innerOrigin : LLBC.Loan → LLBC.Loan := id) : List BackSlotKey :=
  if isPipe then
    let baseKeys := (inEntries.filterMap (finalInSlotKeyOfEntry? ρ)).map Prod.fst
    let outerInKeys := match retVal? with
      | some v_ret =>
        ((info.sig.outerRegionsOfInner ρ).filter (info.sig.activeRegions.contains ·)).flatMap
          (fun ρ' => retOuterToPipeKeysAt innerOrigin ρ' ρ info.sig.output v_ret)
      | none => []
    baseKeys ++ outerInKeys
  else
    let allKeys := inEntries.filterMap (finalInSlotKeyOfEntry? ρ)
    let n_links := (if info.sig.nestedInnerRegions.contains ρ then (info.remSlotTysFor ρ).length else 0) +
      (outlInSlotTysAt info ρ).length
    let n_ret := allKeys.length - n_links
    let retKeys := match retVal? with
      | some v_ret =>
        callDirectMutKeysAt ρ info.sig.output v_ret ++
        callProjMutKeysAt ρ info.sig.output v_ret ++
        (if info.sig.nestedInnerRegions.contains ρ then callNestedMutInnerKeysAt ρ info.sig.output v_ret else [])
      | none =>
        let retEntries := (inEntries.filter (fun e => (finalInSlotKeyOfEntry? ρ e).isSome)).take n_ret
        (partitionRetInKeys ρ retEntries).map Prod.fst
    retKeys ++ (allKeys.drop n_ret).map Prod.fst

/-- Extract ordered output `BackSlotKey`s from `spec.outEntries`, ordering `A_ext` as
    `directLoanKeys ++ nonNestedProjKeys ++ nestedProjKeys`, wiring returned nested muts
    via `.loanInner (innerOrigin ℓ_r) ρ` / `.outerToPipe (innerOrigin ℓ_r) ρ_in`, and preserving
    trailing `pipeLinks`/`outlLinks`. -/
def finalSpecOutKeys (initRes : InitSymResult) (ρ : RegionVar) (isPipe : Bool)
    (outEntries : List AbsProjEntry) (retVal? : Option SymVal := none)
    (innerOrigin : LLBC.Loan → LLBC.Loan := id) : List BackSlotKey :=
  if isPipe then
    let retNestKeys := match retVal? with
      | some v_ret => retNestedPipeOutKeysAt innerOrigin ρ initRes.info.sig.output v_ret
      | none => []
    let remKeys := (outEntries.filterMap (outSlotKeyOfEntry? ρ)).map Prod.fst
    retNestKeys ++ remKeys
  else
    let allKeys := outEntries.filterMap (outSlotKeyOfEntry? ρ)
    let n_ext := ((initRes.extEntries ρ).filterMap (outSlotKeyOfEntry? ρ)).length
    let extEntries := outEntries.take (initRes.extEntries ρ).length
    let extPart :=
      if extEntries.length == (initRes.extEntries ρ).length &&
         (extEntries.filterMap (outSlotKeyOfEntry? ρ)).length == n_ext then
        partitionExtOutKeys ρ extEntries
      else
        partitionLoanBeforeProj (allKeys.take n_ext)
    let outerToPipeKeys := match retVal? with
      | some v_ret =>
        (initRes.info.sig.nestedInnerRegions.filter (fun ρ_in =>
          (initRes.info.sig.outerRegionsOfInner ρ_in).contains ρ)).flatMap fun ρ_in =>
            retOuterToPipeKeysAt innerOrigin ρ ρ_in initRes.info.sig.output v_ret
      | none => []
    extPart.map Prod.fst ++ outerToPipeKeys ++ (allKeys.drop n_ext).map Prod.fst

/-- Deterministically synthesize a single `BackSlotClosure` for `(ρ, isPipe)` from `(initRes, contract, env_end)`. -/
def synthesizeSlotClosure {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (initRes : InitSymResult) (contract : FinalSymContract)
    (env_end : SymExecEnv ctx) (ρ : RegionVar) (isPipe : Bool)
    (inSlots outSlots : List SymTy) :
    BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts inSlots outSlots ctx.adtMap :=
  fun a_in =>
    match contract.backClosures.find? (fun s => s.region == ρ && s.isPipe == isPipe) with
    | none => Aeneas.ITree.ub "missing BackClosureSpec"
    | some spec =>
      let inKeys := finalSpecInKeys contract.info ρ isPipe spec.inEntries (some contract.retVal) env_end.innerOrigin
      let outKeys := finalSpecOutKeys initRes ρ isPipe spec.outEntries (some contract.retVal) env_end.innerOrigin
      match writeSlotKeysRightProd ctx (SlotValMap.empty ctx) inKeys inSlots a_in with
      | none => Aeneas.ITree.ub "final back input slot arity mismatch"
      | some m₀ => do
        let m_out ← env_end.backs spec.absId m₀
        let m_final := if isPipe then m_out
          else m_out.union (routeRetNestedLoans ctx contract.info.sig.nestedInnerRegions
                 contract.info.sig.output contract.retVal m₀ env_end.innerOrigin)
        match readSlotKeysRightProd? ctx m_final outKeys outSlots with
        | none => Aeneas.ITree.ub "final back output slot missing"
        | some a_out => pure a_out

/-- Recursively synthesize `BackClosureTuple` along `contract.info.outlivesDagOrder`. -/
def synthesizeFinalBackTupleAux {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (initRes : InitSymResult) (contract : FinalSymContract)
    (env_end : SymExecEnv ctx) :
    (regs : List RegionVar) →
    rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts contract.info · ctx.adtMap))
  | [] => ()
  | [ρ] =>
    if hni : contract.info.sig.nestedInnerRegions.contains ρ then
      let p : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (pipeInSlotTysAt contract.info ρ) (pipeOutSlotTysAt contract.info ρ) ctx.adtMap ×
          BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (mainInSlotTysAt contract.info ρ) (mainOutSlotTysAt contract.info ρ) ctx.adtMap :=
        (synthesizeSlotClosure ctx initRes contract env_end ρ true
           (pipeInSlotTysAt contract.info ρ) (pipeOutSlotTysAt contract.info ρ),
         synthesizeSlotClosure ctx initRes contract env_end ρ false
           (mainInSlotTysAt contract.info ρ) (mainOutSlotTysAt contract.info ρ))
      cast (by
        dsimp only [List.map, rightProdType, BackRegionClosure]
        exact (ite_eq_left_of_eq_true _ _ (eq_true hni)).symm) p
    else
      let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
          (mainInSlotTysAt contract.info ρ) (mainOutSlotTysAt contract.info ρ) ctx.adtMap :=
        synthesizeSlotClosure ctx initRes contract env_end ρ false
          (mainInSlotTysAt contract.info ρ) (mainOutSlotTysAt contract.info ρ)
      cast (by
        dsimp only [List.map, rightProdType, BackRegionClosure]
        exact (ite_eq_right_of_eq_false _ _ (eq_false hni)).symm) cl
  | ρ₁ :: ρ₂ :: rest =>
    (synthesizeFinalBackTupleAux ctx initRes contract env_end [ρ₁],
     synthesizeFinalBackTupleAux ctx initRes contract env_end (ρ₂ :: rest))
termination_by regs => regs.length

/-- Deterministically synthesize `BackClosureTuple` from `(initRes, contract, env_end)` (zero oracle!). -/
def synthesizeFinalBackTuple {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (initRes : InitSymResult) (contract : FinalSymContract)
    (env_end : SymExecEnv ctx) :
    BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts contract.info ctx.adtMap :=
  synthesizeFinalBackTupleAux ctx initRes contract env_end contract.info.outlivesDagOrder

/-- Return extraction contract tying symbolic exit `(Ω_end, contract)` to `valOf` (`[P1-1]`, `[P1-2]`). -/
structure FinalRetExtract {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    (fd : FunDecl) (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω_end : SymState) (contract : FinalSymContract)
    (valOf : SymExecEnv ctx → Option (ctx.carrier contract.info.sig.output)) : Prop where
  hinf : inferSigSlots? krate ctx.aliasFuel fd = some contract.info
  hval : ∀ env a,
    valOf env = some a ↔
    EvalSymVal krate opaqueAdts ctx sglob Ω_end env.vals contract.retVal contract.info.sig.output a

/-- Deterministically synthesize `ReturnAndBackTuple` from `(initRes, contract, env_end)` via `valOf`
    and `synthesizeFinalBackTuple` (`[P1-1]`). -/
def evalFinalRetAndBacks {Eff : Effect.{0}} (krate : Crate) (fd : FunDecl)
    (ctx : PolyTyCtx Eff krate fd) (initRes : InitSymResult) (contract : FinalSymContract)
    (hinf : inferSigSlots? krate ctx.aliasFuel fd = some contract.info)
    (valOf : SymExecEnv ctx → Option (ctx.carrier contract.info.sig.output))
    (env_end : SymExecEnv ctx) :
    ITree (termE ⊕ₑ Eff)
      (ReturnAndBackTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts ctx.adtMap ctx.aliasFuel) :=
  match valOf env_end with
  | none => Aeneas.ITree.ub "missing sym ret"
  | some a_ret =>
    if hmut : contract.info.sig.hasNonStaticMutSignature then
      let backs := synthesizeFinalBackTuple ctx initRes contract env_end
      pure (cast (returnAndBackTuple_eq_mut hinf hmut).symm (a_ret, backs))
    else
      pure (cast (returnAndBackTuple_eq_nonmut hinf (Bool.eq_false_iff.mpr hmut)).symm a_ret)

/-- Bundled Layer-1 ADT codec, copy oracle, and `'static` global signature instantiated per
    type/const/layout/dictionary assignment (`BorrowChecksCharonGen` / `BorrowChecksDropGlue`). -/
structure CrateL1Env (Eff : Effect.{0}) (krate : Crate) (fd : FunDecl)
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64) : Type 1 where
  adtCodecOf :
    ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      AdtCodec (evalHiCarrier krate fd tyCarriers constVals dicts · adtMap 64) :=
    fun _ _ _ _ => {}
  copyOracleOf :
    ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout),
      TraitDictTuple Eff krate fd tyCarriers constVals layouts →
      SymTy → Bool :=
    fun _ _ _ _ _ => false
  sglobOf :
    ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      StaticGlobalSig Eff krate fd
        { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel,
          adtCodec := adtCodecOf tyCarriers constVals layouts dicts,
          copyOracle := copyOracleOf tyCarriers constVals layouts dicts } :=
    fun _ _ _ _ => StaticGlobalSig.empty _

/-- Top-level polymorphic borrow-checking certificate `BorrowChecksCharonGen` (`§5.3`, `P1-1`, `P1-2`):
    packages `InitSymDag` (`canEnd = false`) → `SymEvalStmtsCharon` reaching `.ret` at `Ω_end` →
    `FinalSymDag` (`canEnd = false`), witnessing `f_poly_itree : PolyFnITreeModel Eff krate fd adtMap aliasFuel`. -/
structure BorrowChecksCharonGen {Eff : Effect.{0}} (krate : Crate) (fd : FunDecl)
    (adtMap : AdtCarrierMap := fun _ _ _ => none)
    (aliasFuel : Nat := 64)
    (f_poly_itree : PolyFnITreeModel Eff krate fd adtMap aliasFuel)
    (opaqueAdts : List TypeDeclId := [])
    (calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel := {})
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {}) : Type 1 where
  sb       : StructuredBody
  hsb      : fd.body = some sb
  initRes  : InitSymResult
  hinit    : InitSymDag krate fd aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
               initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state
  hcert    :
    ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
      let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
      let ctx : PolyTyCtx Eff krate fd :=
        { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
      let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
      StaticGlobalSigValid initRes.state sglob ∧
      ∃ (Ω_end Ω_fin : SymState) (contract : FinalSymContract)
        (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))
        (valOf : SymExecEnv ctx → Option (ctx.carrier contract.info.sig.output)),
        SymEvalStmtsCharon krate opaqueAdts ctx sglob
          calleeSpecs.dropOracle calleeSpecs.callOracle sb.argCount
          initRes.state sb.body.statements (SymPost.ofRet Ω_end) it ∧
        FinalSymDag krate initRes Ω_end opaqueAdts Ω_fin contract ∧
        FinalRetExtract krate opaqueAdts fd ctx sglob Ω_end contract valOf ∧
        ∀ (args : ParamTuple krate fd tyCarriers constVals dicts adtMap aliasFuel)
          (env₀ : SymExecEnv ctx),
          env₀.innerOrigin = id →
          env₀.usedOrigins = initRes.state.allLoans →
          env₀.backs = initParamBacks ctx initRes →
          (∃ hinf : inferSigSlots? krate aliasFuel fd = some initRes.info,
            InitParamEnv krate opaqueAdts ctx sglob initRes.state initRes.info initRes.paramVals
              (cast (by simp only [ParamTuple, hinf]; rfl) args) env₀.vals) →
          ∀ (hinfC : inferSigSlots? krate aliasFuel fd = some contract.info),
            f_poly_itree tyCarriers constVals layouts dicts args =
              (it env₀ >>= fun
                | .ret env_end => evalFinalRetAndBacks krate fd ctx initRes contract hinfC valOf env_end
                | _ => Aeneas.ITree.ub "non-return exit in fn body")

/-- Top-level `<Ty as Destruct>::drop_glue(*mut Ty)` borrow-checking certificate
    (`InitSymDropGlue` → `SymEvalStmtsCharon` → `FinalSymDropGlue`), coupled to `dropModel`. -/
structure BorrowChecksDropGlue {Eff : Effect.{0}} (krate : Crate) (fd : FunDecl)
    (ty : SymTy) (ptrLoan : LLBC.Loan) (v_init : SymVal)
    (adtMap : AdtCarrierMap := fun _ _ _ => none)
    (aliasFuel : Nat := 64)
    (dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap → ITree (termE ⊕ₑ Eff) Unit)
    (opaqueAdts : List TypeDeclId := [])
    (calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel := {})
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {}) : Type 1 where
  sb    : StructuredBody
  hsb   : fd.body = some sb
  Ω₀    : SymState
  hinit : InitSymDropGlue ty ptrLoan v_init Ω₀
  hcert :
    ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
      let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
      let ctx : PolyTyCtx Eff krate fd :=
        { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
      let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
      StaticGlobalSigValid Ω₀ sglob ∧
      ∃ (Ω_end : SymState)
        (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))),
        SymEvalStmtsCharon krate opaqueAdts ctx sglob
          calleeSpecs.dropOracle calleeSpecs.callOracle sb.argCount
          Ω₀ sb.body.statements (SymPost.ofRet Ω_end) it ∧
        FinalSymDropGlue ty ptrLoan v_init Ω_end ∧
        ∀ (a_self : ctx.carrier ty) (env₀ : SymExecEnv ctx),
          env₀.innerOrigin = id →
          env₀.usedOrigins = Ω₀.allLoans →
          env₀.backs = (fun _ _ => pure (SlotValMap.empty ctx)) →
          EvalSymVal krate opaqueAdts ctx sglob Ω₀ env₀.vals v_init ty a_self →
          dropModel tyCarriers constVals layouts dicts a_self =
            (it env₀ >>= fun | .ret _ => pure () | _ => Aeneas.ITree.ub "non-return exit in drop_glue")

section StructuralLemmas

/-- Convenience rule: prepend a `Reorg` sequence onto `SymEvalStmtsCharon`. -/
theorem SymEvalStmtsCharon.reorg_id {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {Ω Ω' : SymState} {ss : List Statement} {post : SymPost}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hreorg : ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf)
    (hrest : SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω' ss post it) :
    SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount
      Ω ss post (fun env => xf env >>= it) :=
  SymEval.reorgPre hreorg hrest

/-- Convenience rule: join `N` branch evaluations into `post` via `StateRelWithEnv`. -/
theorem SymEvalStmtsCharon.joinBranches_post {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {Ω Ω_br Ω_join : SymState} {ss : List Statement} {post : SymPost}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    {xf_join : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hbody : SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount
      Ω ss (post.withNormal Ω_br) it)
    (hjoin : StateRelWithEnv krate opaqueAdts ctx sglob Ω_br Ω_join xf_join)
    (hpost : post.get .cont_normal = some Ω_join)
    (halive : ∀ o Ω₁, post.get o = some Ω₁ → Ω₁.boxDerefPtrsAlive) :
    ∃ it', SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount
      Ω ss post it' := by
  refine ⟨_, SymEval.postWeaken
    (xf := fun | .cont_normal => xf_join | _ => fun env => pure env) hbody ?_⟩
  intro o Ω₁ ho
  cases o with
  | cont_normal =>
    simp only [SymPost.get_withNormal_normal, Option.some.injEq] at ho
    subst ho
    exact ⟨Ω_join, hpost, hjoin⟩
  | brk d => exact ⟨Ω₁, ho, .nil Ω₁ (halive (.brk d) Ω₁ ho)⟩
  | cont_loop d => exact ⟨Ω₁, ho, .nil Ω₁ (halive (.cont_loop d) Ω₁ ho)⟩
  | ret => exact ⟨Ω₁, ho, .nil Ω₁ (halive .ret Ω₁ ho)⟩

/-- `P1-8`: `Div .Wrap` emits `Aeneas.ITree.ub` when dividing by zero or `(MIN / -1)`. -/
theorem evalIntBinOpITree_div_wrap_ub_u {Eff : Effect.{0}} (ty : UIntTy) (l r : UScalar 64 ty)
    (hr : r.val = 0) :
    (evalIntBinOpITree (.Div .Wrap) (.unsigned ty l) (.unsigned ty r) :
      ITree (termE ⊕ₑ Eff) (ScalarVal 64)) = Aeneas.ITree.ub "Aeneas undef" := by
  simp [evalIntBinOpITree, evalIntBinOp_div_u, UScalar.divMode, UScalar.divWrap_zero l r hr,
    Except.map]

/-- `P1-8`: `Rem .Wrap` emits `Aeneas.ITree.ub` when dividing signed `MIN % -1`. -/
theorem evalIntBinOpITree_rem_wrap_ub_i {Eff : Effect.{0}} (ty : IntTy) (l r : IScalar 64 ty)
    (hl : l.val = IScalar.min 64 ty) (hr : r.val = -1) :
    (evalIntBinOpITree (.Rem .Wrap) (.signed ty l) (.signed ty r) :
      ITree (termE ⊕ₑ Eff) (ScalarVal 64)) = Aeneas.ITree.ub "Aeneas undef" := by
  simp [evalIntBinOpITree, evalIntBinOp_rem_i, IScalar.remMode, IScalar.remWrap_min_negOne l r hl hr,
    Except.map]

end StructuralLemmas

end TopLevelCertificates

end Aeneas.Sym
