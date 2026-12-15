/-
  Shallow Lean Function & Certified `BorrowChecksCharonGen` Crate Compiler (`CompileCrateShallow`).
  Emits curried shallow Lean functions `<Ns>.<fn>`, `<Ns>.<fn>_poly`, `<Ns>.<fn>_model_eq`,
  and `<Ns>.<fn>_borrowChecks` (`0` `sorry`, `0` `axiom`).
-/
import Lean
import Tools.ImportMeta
import Proofs.Aeneas.ITree.Delab
import Proofs.Aeneas.Elab.NormalizeITree
import Proofs.Aeneas.Elab.CompileCrateCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Elab

open Lean Meta Elab Command
open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg
open Aeneas.Std Aeneas.Sym Aeneas.Sym.Checker Aeneas.ITree
open _root_.ITree (Effect Subeffect ITree ITreeF)
open _root_.MiniRust (TerminationInfo)
open _root_.MiniRust.Iris (termE)

macro "shallow_cbv" : tactic =>
  `(tactic| (cbv; first | done | (dsimp; first | done | (cbv; first | done | (dsimp; cbv)))))

@[cbv_eval] theorem shallow_array_getElem?_toList {α : Type _} (a : Array α) (i : Nat) :
    a[i]? = a.toList[i]? := Array.getElem?_toList.symm
@[cbv_eval] theorem shallow_array_size_mk {α : Type _} (l : List α) : (Array.mk l).size = l.length := rfl
@[cbv_eval] theorem shallow_array_getElem_mk {α : Type _} (l : List α) (i : Nat) (h : i < (Array.mk l).size) :
    (Array.mk l)[i]'h = l[i]'h := rfl
deriving instance Lean.ToExpr for SymProjElem
deriving instance Lean.ToExpr for SymPlaceRoot
deriving instance Lean.ToExpr for SymPlace
deriving instance Lean.ToExpr for SymVal
deriving instance Lean.ToExpr for SymValCtx
deriving instance Lean.ToExpr for SymHole
deriving instance Lean.ToExpr for SymLoanTarget
deriving instance Lean.ToExpr for SplitPendingTarget
deriving instance Lean.ToExpr for ReorgStep
deriving instance Lean.ToExpr for AbsProjEntry
deriving instance Lean.ToExpr for RegionAbs
deriving instance Lean.ToExpr for LocalSlot
instance : Lean.ToExpr SymState where
  toTypeExpr := mkConst ``Aeneas.Sym.SymState
  toExpr Ω := mkApp4 (mkConst ``Aeneas.Elab.cccMkSymState)
    (toExpr Ω.locals.toList) (toExpr Ω.anons.toList) (toExpr Ω.staticLoans.toList) (toExpr Ω.abs)
deriving instance Lean.ToExpr for StateRelStep
deriving instance Lean.ToExpr for SymStmtCert
deriving instance Lean.ToExpr for SymBodyCert

/-! ## Section 1: Pure Kernel Bridge Theorems (`Fin` Type Tables, `CarrierIso`, `mrec`, & `minirust_print`) -/

/-- Registers `O(1)` `BorrowKind`-specialized `@[cbv_eval]` `rfl` rules for
    `extractRvalRefRangeITree?` so `cbvEntry` bypasses expensive `getEqnsFor?` synthesis on its
    merged `Sigma`-returning `BorrowKind` patterns without unfolding unreached branches. -/
local elab stx:"#register_rval_ref_cbv_eval" : command => do
  let ns ← getCurrNamespace
  let full := ``Aeneas.Elab.extractRvalRefRangeITree?
  let some (.defnInfo di) := (← getEnv).find? full
    | throwError "missing {full}"
  let bks : List (String × MiniRust.LLBC.BorrowKind) :=
    [ ("shared", .Shared), ("mut", .Mut), ("uniqueImm", .UniqueImmutable)
    , ("twoPhase", .TwoPhaseMut), ("shallow", .Shallow), ("fake", .Fake) ]
  for (tag, bk) in bks do
    let shortId := Name.mkSimple s!"_shallow_cbv_rvalRef_{tag}"
    let thmFull := ns ++ shortId
    liftTermElabM do
      let lvls := di.levelParams.map Level.param
      lambdaTelescope di.value fun xs body => do
        let bkE := toExpr bk
        let args := xs.set! 8 bkE
        let lhs := mkAppN (mkConst full lvls) args
        let rawRhs := (body.replaceFVar xs[8]! bkE).headBeta
        let rhs ← match ← reduceMatcher? rawRhs with
          | .reduced r => pure r.headBeta
          | _ => match ← reduceRecMatcher? rawRhs with
            | some r => pure r.headBeta
            | none => pure rawRhs
        let keptVars := xs.eraseIdx! 8
        let eqTy ← mkForallFVars keptVars (← mkEq lhs rhs)
        let pf ← mkLambdaFVars keptVars (← mkEqRefl lhs)
        addDecl (.thmDecl { name := thmFull, levelParams := di.levelParams, type := eqTy, value := pf })
        addDeclarationRangesFromSyntax thmFull stx
    let thmIdent := mkIdentFrom stx shortId
    elabCommand (← `(command| attribute [cbv_eval] $thmIdent:ident))

#register_rval_ref_cbv_eval

/-- Registers `.mdata`-cleaned `@[cbv_eval]` equation theorems for `SymTy.ofLLBCTy?` and all
    mutual `._sparseCasesOn_*` helpers in `Aeneas.Sym.*` / `Aeneas.Elab.*` so `cbvEntry` reduces
    ADT/enum/place/statement translation in a single pass without `.mdata` blocks. -/
local elab stx:"#register_mdata_clean_cbv_eval " ids:ident+ : command => do
  let ns ← getCurrNamespace
  let mut idx : Nat := 0
  let rec hasMD : Expr → Bool
    | .mdata _ _ => true
    | .app f a => Bool.or (hasMD f) (hasMD a)
    | .lam _ d b _ | .forallE _ d b _ => Bool.or (hasMD d) (hasMD b)
    | .letE _ t v b _ => Bool.or (hasMD t) (Bool.or (hasMD v) (hasMD b))
    | .proj _ _ b => hasMD b
    | _ => false
  let mut idSet : Std.HashSet Name := {}
  for id in ids do
    let full ← liftTermElabM (Lean.resolveGlobalConstNoOverload id)
    idSet := idSet.insert full
    let eqThms ← liftTermElabM do
      match ← Lean.Meta.getEqnsFor? full with
      | some thms => pure thms
      | none => pure #[]
    for eqThm in eqThms do
      let some cinfo := (← getEnv).find? eqThm | continue
      if !hasMD cinfo.type then continue
      let shortId := Name.mkSimple s!"_shallow_cbv_nomdata_eq_{idx}"
      idx := idx + 1
      let thmFull := ns ++ shortId
      liftTermElabM do
        let lvls := cinfo.levelParams.map Level.param
        let cleanTy ← Core.transform cinfo.type (pre := fun s =>
          match s with | .mdata _ b => pure (.visit b) | _ => pure .continue)
        let pf := mkConst eqThm lvls
        addDecl (.thmDecl { name := thmFull, levelParams := cinfo.levelParams, type := cleanTy, value := pf })
        addDeclarationRangesFromSyntax thmFull stx
        Lean.Meta.Tactic.Cbv.cbvEvalExt.add (← Lean.Meta.Tactic.Cbv.mkCbvTheoremFromConst thmFull)
  liftTermElabM do
    let env ← getEnv
    let mut spCands : Array (Name × DefinitionVal) := #[]
    for (n, ci) in env.constants do
      if idSet.contains n.getPrefix then
        if let .defnInfo di := ci then
          let s := n.toString
          if Bool.and ((s.splitOn "_sparseCasesOn_").length > 1)
              (Bool.and ((s.splitOn ".splitter.").length == 1) (hasMD di.value)) then
            spCands := spCands.push (n, di)
    let mut spIdx : Nat := 0
    for (spNm, di) in spCands do
      let shortId := Name.mkSimple s!"_shallow_cbv_nomdata_sp_{spIdx}"
      spIdx := spIdx + 1
      let thmFull := ns ++ shortId
      let lvls := di.levelParams.map Level.param
      let cleanVal ← Core.transform di.value (pre := fun s =>
        match s with | .mdata _ b => pure (.visit b) | _ => pure .continue)
      lambdaTelescope cleanVal fun xs body => do
        let lhs := mkAppN (mkConst spNm lvls) xs
        let eqTy ← mkForallFVars xs (← mkEq lhs body)
        let pf ← mkLambdaFVars xs (← mkEqRefl lhs)
        addDecl (.thmDecl { name := thmFull, levelParams := di.levelParams, type := eqTy, value := pf })
        addDeclarationRangesFromSyntax thmFull stx
        Lean.Meta.Tactic.Cbv.cbvEvalExt.add (← Lean.Meta.Tactic.Cbv.mkCbvTheoremFromConst thmFull)

#register_mdata_clean_cbv_eval Aeneas.Sym.SymTy.ofLLBCTy? Aeneas.Sym.SymTy.ofLLBCOptTy?
  Aeneas.Sym.SymTy.ofLLBCTyList? Aeneas.Sym.SymTraitRef.ofLLBCTraitRef? Aeneas.Sym.SymTraitRef.ofLLBCTraitRefList?

section PureKernelBridges

def finTyNil : Fin 0 → Type := Fin.elim0
def finTyCons {n : Nat} (T : Type) (rest : Fin n → Type) : Fin (n + 1) → Type
  | ⟨0, _⟩ => T | ⟨i + 1, h⟩ => rest ⟨i, Nat.lt_of_succ_lt_succ h⟩
theorem finTyNil_eta (tc : Fin 0 → Type) : finTyNil = tc := funext fun i => Fin.elim0 i
theorem finTyCons_eta {n : Nat} (tc : Fin (n + 1) → Type) (rest : Fin n → Type)
    (h : rest = fun i : Fin n => tc ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) :
    finTyCons (tc ⟨0, Nat.zero_lt_succ n⟩) rest = tc := by
  subst h; funext ⟨i, _⟩; cases i <;> rfl
theorem prod_eta_pair {α β : Type} (p : α × β) : (p.1, p.2) = p := by cases p; rfl
theorem unit_eta_val (u : Unit) : () = u := by cases u; rfl

theorem itree_iso_toRaw_ofRaw {E : Effect.{0}} {Clean Raw : Type}
    (iso : CarrierIso Clean Raw) (u : ITree E Raw) :
    ((u >>= fun r => pure (iso.ofRaw r)) >>= fun c => pure (iso.toRaw c)) = u := by
  rw [LawfulMonad.bind_assoc]
  simp [iso.toRaw_ofRaw]

theorem itree_iso_eq_of_ofRaw_eq {E : Effect.{0}} {Clean Raw : Type}
    (iso : CarrierIso Clean Raw) (u : ITree E Raw) (cleanTree : ITree E Clean)
    (h : (u >>= fun r => pure (iso.ofRaw r)) = cleanTree) :
    u = (cleanTree >>= fun c => pure (iso.toRaw c)) := by
  rw [← h]
  exact (itree_iso_toRaw_ofRaw iso u).symm

theorem mrec_liftScalarResult {F : Type} {Args : F → Type} {Ret : F → Type}
    {E : Effect.{0}} [termE -< E] {α : Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (res : Aeneas.Std.ScalarResult α) :
    mrec D (Aeneas.Std.liftScalarResult (E := CallE F Args Ret ⊕ₑ E) res) =
      Aeneas.Std.liftScalarResult (E := E) res := by
  cases res with
  | ok a => simp [Aeneas.Std.liftScalarResult]
  | error err => cases err <;> simp [Aeneas.Std.liftScalarResult]

/-- Layer-1 `PolyFnITreeModel` adapter for `extern "C" fn minirust_print(x: u64)` over `[PrintE -< Eff]`,
    unfolding directly to `Aeneas.Elab.minirust_print` (kept opaque in `baseShallowOpaqueConsts`). -/
noncomputable def minirustPrintShallowPolyModel {Eff : Effect.{0}} [PrintE -< Eff]
    (krate : Crate) (fd : FunDecl) (adtMap : AdtCarrierMap)
    (info : InferredSigSlots)
    (hinf : inferSigSlots? krate 64 fd = some info)
    (hin : info.sig.inputs = [.scalar (.Integer (.Unsigned .U64))])
    (hout : info.sig.output = .unit)
    (hnomut : info.sig.hasNonStaticMutSignature = false) :
    PolyFnITreeModel Eff krate fd adtMap 64 :=
  fun tyCarriers constVals layouts dicts args =>
    let hInEq : ParamTuple krate fd tyCarriers constVals dicts adtMap 64 = U64 := by
      simp only [ParamTuple, hinf, hin, List.map, rightProdType, evalHiCarrier]
      rw [evalHiCarrierCore.eq_def]
    let hOutEq : Unit = ReturnAndBackTuple Eff krate fd tyCarriers constVals dicts adtMap 64 := by
      simp only [ReturnAndBackTuple, hinf, hnomut, Bool.false_eq_true, ↓reduceIte, hout, evalHiCarrier]
      rw [evalHiCarrierCore.eq_def]; rfl
    let x : U64 := cast hInEq args
    _root_.Functor.map (cast hOutEq) (Aeneas.Elab.minirust_print (Eff := Eff) x)

/-- Transport `BorrowChecksCharonGen` from `f₁` (`rawModel`) to `f₂` (`polyModel`) given `heq : f₁ = f₂`. -/
def BorrowChecksCharonGen.of_fn_eq {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {f₁ f₂ : PolyFnITreeModel Eff krate fd adtMap aliasFuel}
    {opaqueAdts : List TypeDeclId}
    {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (bc : BorrowChecksCharonGen krate fd adtMap aliasFuel f₁ opaqueAdts calleeSpecs l1Env)
    (heq : f₁ = f₂) :
    BorrowChecksCharonGen krate fd adtMap aliasFuel f₂ opaqueAdts calleeSpecs l1Env :=
  Aeneas.Sym.BorrowChecksCharonGen.of_model_eq bc (fun _ _ _ _ _ => by rw [← heq])

/-- Checks whether `fd` declares a `Copy` trait clause in `krate.traitDecls`. -/
def fdHasCopyTraitClause (krate : Crate) (fd : FunDecl) : Bool :=
  fd.traitClauseIds.any fun tid =>
    match (krate.traitDecls[tid]?).join with
    | some trd =>
      Bool.or (trd.itemMeta.langItem == some "copy")
        (Bool.or (trd.itemMeta.diagnosticItem? == some "Copy") (trd.itemMeta.shortName == "Copy"))
    | none => false

/-- Default shallow-compiler `CrateL1Env` supporting `#[derive(Copy)]` ADTs (`hasCopyTraitImpl`)
    and `T: Copy` generic trait-clause parameters (`fdHasCopyTraitClause`). -/
def mkShallowCrateL1Env {Eff : Effect.{0}} (krate : Crate) (fd : FunDecl)
    (aliasFuel : Nat := 64) :
    CrateL1Env Eff krate fd (mkCrateAdtCarrierMap krate 16) aliasFuel where
  adtCodecOf := fun tc cv _ dicts => mkCrateAdtCodec krate 16 fd tc cv dicts
  copyOracleOf := fun _ _ _ _ τ =>
    match τ with
    | .typeVar vid => vid < fd.generics.numTypes && fdHasCopyTraitClause krate fd
    | .adt id _ _ _ _ => hasCopyTraitImpl krate id
    | _ => false
  sglobOf := fun _ _ _ _ => StaticGlobalSig.empty _

/-- Single-pass `cbvEntry`-friendly intra-crate Mode-1 callee specification table
    (zero dependent `match hres :` and zero inline `have` proof bindings). -/
private theorem shallowSlotListMatchesSubst_map_carrier_eq
    {Eff : Effect.{0}} {krate : Crate} {fd_caller fd_callee : FunDecl} {adtMap : AdtCarrierMap}
    (ctx : PolyTyCtx Eff krate fd_caller) (gs : Gen.GenSubst)
    (hnt_le : fd_callee.generics.numTypes ≤ gs.numTypes) (hgs_nt : gs.numTypes = fd_callee.generics.numTypes)
    (hadt : ctx.adtMap = adtMap)
    (cv_p : Fin fd_callee.generics.numConsts → Int) (lay_p : Fin fd_callee.generics.numTypes → RustLayout)
    (dicts_p : TraitDictTuple Eff krate fd_callee
      (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
      cv_p lay_p) :
    ∀ (ts_call ts_callee : List SymTy),
      cccSlotListMatchesSubst gs ts_call ts_callee = true →
      ts_call.map ctx.carrier =
        ts_callee.map (evalHiCarrier krate fd_callee
          (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
          cv_p (layouts := lay_p) dicts_p · adtMap 64)
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by simp [cccSlotListMatchesSubst] at h
  | t_c :: cs, t_p :: ps, h => by
    simp only [cccSlotListMatchesSubst, List.length_cons, Nat.succ.injEq, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    rcases h with ⟨hlen, ⟨⟨⟨hno, hcl⟩, htv⟩, hEq⟩, htl⟩
    have ih := shallowSlotListMatchesSubst_map_carrier_eq ctx gs hnt_le hgs_nt hadt cv_p lay_p dicts_p cs ps (by
      simp only [cccSlotListMatchesSubst, hlen, Bool.and_eq_true, List.all_eq_true,
        List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq]
      exact ⟨trivial, fun ⟨a, b⟩ hab => htl (a, b) hab⟩)
    have hc₁ : ctx.carrier t_c =
        evalHiCarrier krate fd_callee
          (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
          cv_p (layouts := lay_p) dicts_p t_p adtMap 64 := by
      have ha : ctx.carrier t_c = ctx.carrier (gs.substSymTy 0 t_p) :=
        ctx.carrier_eq_of_eraseSlotTy_eq hEq
      have hb : ctx.carrier (gs.substSymTy 0 t_p) =
          evalHiCarrier krate fd_callee
            (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
            cv_p (layouts := lay_p) dicts_p t_p adtMap 64 := by
        dsimp only [PolyTyCtx.carrier]
        rw [hadt]
        exact shallow_evalHiCarrier_substSymTy_noClauses krate fd_callee fd_caller gs hnt_le
          ctx.tyCarriers ctx.constVals ctx.layouts ctx.dicts cv_p lay_p adtMap dicts_p
          t_p hno hcl (fun vid hv => hgs_nt ▸ htv vid hv)
      exact ha.trans hb
    simp only [List.map_cons, hc₁, ih]

private theorem shallowMode1BackSlotsMatch_eq
    {Eff : Effect.{0}} {krate : Crate} {fd_caller fd_callee : FunDecl} {adtMap : AdtCarrierMap}
    (ctx : PolyTyCtx Eff krate fd_caller) (gs : Gen.GenSubst)
    (hnt_le : fd_callee.generics.numTypes ≤ gs.numTypes) (hgs_nt : gs.numTypes = fd_callee.generics.numTypes)
    (hadt : ctx.adtMap = adtMap)
    (cv_p : Fin fd_callee.generics.numConsts → Int) (lay_p : Fin fd_callee.generics.numTypes → RustLayout)
    (dicts_p : TraitDictTuple Eff krate fd_callee
      (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
      cv_p lay_p)
    {info_callee info_call : InferredSigSlots}
    (hm : cccMode1BackSlotsMatch gs info_callee info_call = true) :
    info_call.sig.hasNonStaticMutSignature = info_callee.sig.hasNonStaticMutSignature ∧
    BackClosureTuple Eff krate fd_callee
        (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
        cv_p dicts_p info_callee adtMap =
      BackClosureTuple Eff krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts info_call ctx.adtMap := by
  simp only [cccMode1BackSlotsMatch, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm
  rcases hm with ⟨⟨hmut, hord⟩, hregs⟩
  refine ⟨hmut, ?_⟩
  dsimp only [BackClosureTuple]
  rw [hord, List.map_map]
  refine congrArg rightProdType (List.map_congr_left fun ρ hρ => ?_)
  dsimp only [Function.comp_def]
  have hreg := hregs ρ hρ
  rcases hreg with ⟨⟨⟨hni, hpipe⟩, hmin⟩, hmout⟩
  have hMainIn := shallowSlotListMatchesSubst_map_carrier_eq ctx gs hnt_le hgs_nt hadt cv_p lay_p dicts_p
    (mainInSlotTysAt info_call (gs.mapRegionSingle ρ)) (mainInSlotTysAt info_callee ρ) hmin
  have hMainOut := shallowSlotListMatchesSubst_map_carrier_eq ctx gs hnt_le hgs_nt hadt cv_p lay_p dicts_p
    (mainOutSlotTysAt info_call (gs.mapRegionSingle ρ)) (mainOutSlotTysAt info_callee ρ) hmout
  have hMain : BackSlotClosure Eff krate fd_callee
        (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
        cv_p dicts_p (mainInSlotTysAt info_callee ρ) (mainOutSlotTysAt info_callee ρ) adtMap =
      BackSlotClosure Eff krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts
        (mainInSlotTysAt info_call (gs.mapRegionSingle ρ)) (mainOutSlotTysAt info_call (gs.mapRegionSingle ρ)) ctx.adtMap := by
    dsimp only [BackSlotClosure]
    unfold PolyTyCtx.carrier at hMainIn hMainOut
    rw [hadt] at hMainIn hMainOut ⊢
    rw [← hMainIn, ← hMainOut]
  dsimp only [BackRegionClosure]
  cases hni_c : info_callee.sig.nestedInnerRegions.contains ρ
  · have hni_call : info_call.sig.nestedInnerRegions.contains (gs.mapRegionSingle ρ) = false := hni.trans hni_c
    simp only [hni_call, Bool.false_eq_true, ↓reduceIte, hMain]
  · have hni_call : info_call.sig.nestedInnerRegions.contains (gs.mapRegionSingle ρ) = true := hni.trans hni_c
    simp only [hni_c, ↓reduceIte, Bool.and_eq_true] at hpipe
    have hPipeIn := shallowSlotListMatchesSubst_map_carrier_eq ctx gs hnt_le hgs_nt hadt cv_p lay_p dicts_p
      (pipeInSlotTysAt info_call (gs.mapRegionSingle ρ)) (pipeInSlotTysAt info_callee ρ) hpipe.1
    have hPipeOut := shallowSlotListMatchesSubst_map_carrier_eq ctx gs hnt_le hgs_nt hadt cv_p lay_p dicts_p
      (pipeOutSlotTysAt info_call (gs.mapRegionSingle ρ)) (pipeOutSlotTysAt info_callee ρ) hpipe.2
    have hPipe : BackSlotClosure Eff krate fd_callee
          (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
          cv_p dicts_p (pipeInSlotTysAt info_callee ρ) (pipeOutSlotTysAt info_callee ρ) adtMap =
        BackSlotClosure Eff krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts
          (pipeInSlotTysAt info_call (gs.mapRegionSingle ρ)) (pipeOutSlotTysAt info_call (gs.mapRegionSingle ρ)) ctx.adtMap := by
      dsimp only [BackSlotClosure]
      unfold PolyTyCtx.carrier at hPipeIn hPipeOut
      rw [hadt] at hPipeIn hPipeOut ⊢
      rw [← hPipeIn, ← hPipeOut]
    simp only [hni_call, ↓reduceIte, hPipe, hMain]

def shallowEntryPropsB (krate : Crate) (aliasFuel : Nat) (fd_callee : FunDecl)
    (res : InstIntraCalleeResult) : Bool :=
  (fd_callee.generics.numConsts == 0) &&
  (res.gs.numTypes == fd_callee.generics.numTypes) &&
  match SymFunSig.ofFunDecl? krate aliasFuel fd_callee with
  | some sig_m =>
    decide (res.info_callee = inferSigSlots sig_m) &&
    res.info_call.isDag &&
    decide (res.info_call.sig.inputs = sig_m.inputs.map (res.gs.substSymTy 0)) &&
    decide (res.info_call.sig.output = res.gs.substSymTy 0 sig_m.output) &&
    sig_m.inputs.all (fun t =>
      Gen.instSigGTyHasNoTraitImpl t && t.allTraitClauses.isEmpty &&
      t.allTypeVars.all (fun vid => decide (vid < fd_callee.generics.numTypes))) &&
    Gen.instSigGTyHasNoTraitImpl sig_m.output &&
    sig_m.output.allTraitClauses.isEmpty &&
    sig_m.output.allTypeVars.all (fun vid => decide (vid < fd_callee.generics.numTypes)) &&
    cccMode1BackSlotsMatch res.gs res.info_callee res.info_call
  | none => false

private theorem shallowEntryNoConsts {krate : Crate} {aliasFuel : Nat} {fd_callee : FunDecl}
    {res : InstIntraCalleeResult}
    (hok : shallowEntryPropsB krate aliasFuel fd_callee res = true)
    (i : Fin fd_callee.generics.numConsts) : False := by
  dsimp only [shallowEntryPropsB] at hok
  cases hsig : SymFunSig.ofFunDecl? krate aliasFuel fd_callee with
  | none => simp [hsig] at hok
  | some sig_m =>
    rw [hsig] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    exact Fin.elim0 (hok.1.1 ▸ i)

private theorem shallowEntryIsDag {krate : Crate} {aliasFuel : Nat} {fd_callee : FunDecl}
    {res : InstIntraCalleeResult}
    (hok : shallowEntryPropsB krate aliasFuel fd_callee res = true) :
    res.info_call.isDag = true := by
  dsimp only [shallowEntryPropsB] at hok
  cases hsig : SymFunSig.ofFunDecl? krate aliasFuel fd_callee with
  | none => simp [hsig] at hok
  | some sig_m =>
    rw [hsig] at hok
    simp only [Bool.and_eq_true] at hok
    exact hok.2.1.1.1.1.1.1.1.2

private theorem shallowEntryInEq {Eff : Effect.{0}} {krate : Crate} {fd_caller : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (ctx : PolyTyCtx Eff krate fd_caller) (hctxAdt : ctx.adtMap = adtMap)
    (m : CrateCalleeModel Eff krate adtMap aliasFuel) (res : InstIntraCalleeResult)
    (hok : shallowEntryPropsB krate aliasFuel m.fd res = true)
    (cvM : Fin m.fd.generics.numConsts → Int)
    (lM : Fin m.fd.generics.numTypes → RustLayout)
    (dictsM : TraitDictTuple Eff krate m.fd
      (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (res.gs.tySubst vid.val) adtMap 64)
      cvM lM) :
    rightProdType (res.info_call.sig.inputs.map ctx.carrier) =
      ParamTuple krate m.fd
        (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (res.gs.tySubst vid.val) adtMap 64)
        cvM dictsM adtMap aliasFuel := by
  dsimp only [shallowEntryPropsB] at hok
  cases hsig : SymFunSig.ofFunDecl? krate aliasFuel m.fd with
  | none => simp [hsig] at hok
  | some sig_m =>
    rw [hsig] at hok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.isEmpty_iff] at hok
    rcases hok with ⟨⟨_, hgs_nt⟩, ⟨⟨⟨⟨⟨⟨⟨⟨hinfo_c, _⟩, hinf_c⟩, _⟩, hinM1⟩, _⟩, _⟩, _⟩, _⟩⟩
    have hnt_le : m.fd.generics.numTypes ≤ res.gs.numTypes := Nat.le_of_eq hgs_nt.symm
    have hinf_m : inferSigSlots? krate aliasFuel m.fd = some res.info_callee := by
      simp only [inferSigSlots?, hsig, Option.map_some, hinfo_c]
    simp only [ParamTuple, hinf_m]
    have hmap : (sig_m.inputs.map (res.gs.substSymTy 0)).map ctx.carrier =
        sig_m.inputs.map (evalHiCarrier krate m.fd
          (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (res.gs.tySubst vid.val) adtMap 64)
          cvM dictsM · adtMap 64) := by
      rw [List.map_map]
      refine List.map_congr_left fun t ht => ?_
      have ht' := hinM1 t ht
      dsimp only [Function.comp_def, PolyTyCtx.carrier]
      rw [hctxAdt]
      exact shallow_evalHiCarrier_substSymTy_noClauses krate m.fd fd_caller res.gs hnt_le
        ctx.tyCarriers ctx.constVals ctx.layouts ctx.dicts cvM lM adtMap dictsM
        t ht'.1.1 ht'.1.2 ht'.2
    have hsig_eq : res.info_callee.sig.inputs = sig_m.inputs := by rw [hinfo_c]; rfl
    rw [hinf_c, hsig_eq]
    exact congrArg rightProdType hmap

private theorem shallowEntryRetEq {Eff : Effect.{0}} {krate : Crate} {fd_caller : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (ctx : PolyTyCtx Eff krate fd_caller) (hctxAdt : ctx.adtMap = adtMap)
    (m : CrateCalleeModel Eff krate adtMap aliasFuel) (res : InstIntraCalleeResult)
    (hok : shallowEntryPropsB krate aliasFuel m.fd res = true)
    (cvM : Fin m.fd.generics.numConsts → Int)
    (lM : Fin m.fd.generics.numTypes → RustLayout)
    (dictsM : TraitDictTuple Eff krate m.fd
      (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (res.gs.tySubst vid.val) adtMap 64)
      cvM lM) :
    ReturnAndBackTuple Eff krate m.fd
        (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (res.gs.tySubst vid.val) adtMap 64)
        cvM dictsM adtMap aliasFuel =
      CallSpecResult Eff krate ctx res.info_call res.info_call.sig.output := by
  dsimp only [shallowEntryPropsB] at hok
  cases hsig : SymFunSig.ofFunDecl? krate aliasFuel m.fd with
  | none => simp [hsig] at hok
  | some sig_m =>
    rw [hsig] at hok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.isEmpty_iff] at hok
    rcases hok with ⟨⟨_, hgs_nt⟩, ⟨⟨⟨⟨⟨⟨⟨⟨hinfo_c, _⟩, _⟩, hsig_call_out⟩, _⟩, ho1⟩, ho2⟩, ho3⟩, hback⟩⟩
    have hnt_le : m.fd.generics.numTypes ≤ res.gs.numTypes := Nat.le_of_eq hgs_nt.symm
    have hinf_m : inferSigSlots? krate aliasFuel m.fd = some res.info_callee := by
      simp only [inferSigSlots?, hsig, Option.map_some, hinfo_c]
    simp only [ReturnAndBackTuple, hinf_m, CallSpecResult]
    have hsig_out : res.info_callee.sig.output = sig_m.output := by rw [hinfo_c]; rfl
    have hOutEq : evalHiCarrier krate m.fd
        (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (res.gs.tySubst vid.val) adtMap 64)
        cvM dictsM res.info_callee.sig.output adtMap 64 =
        ctx.carrier res.info_call.sig.output := by
      rw [hsig_out, hsig_call_out]
      dsimp only [PolyTyCtx.carrier]
      symm
      rw [hctxAdt]
      exact shallow_evalHiCarrier_substSymTy_noClauses krate m.fd fd_caller res.gs hnt_le
        ctx.tyCarriers ctx.constVals ctx.layouts ctx.dicts cvM lM adtMap dictsM
        sig_m.output ho1 ho2 ho3
    have hBack := shallowMode1BackSlotsMatch_eq ctx res.gs hnt_le hgs_nt hctxAdt cvM lM dictsM hback
    rw [hBack.1]
    by_cases hmut : res.info_callee.sig.hasNonStaticMutSignature = true
    · simp only [hmut, ↓reduceIte, hOutEq, hBack.2]
    · have hf : res.info_callee.sig.hasNonStaticMutSignature = false := Bool.eq_false_iff.mpr hmut
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hOutEq]

private def shallowListNodupB {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && shallowListNodupB xs

def shallowInstMode1Callee? (krate : Crate) (aliasFuel : Nat) (fd_caller : FunDecl)
    (opaqueFuns availFids : List FunDeclId) (fnOp : FnOperand) : Option InstIntraCalleeResult :=
  match fnOp with
  | .Regular fp =>
    match fp.kind with
    | .Fun fid =>
      if Bool.or (opaqueFuns.contains fid) (!availFids.contains fid) then none
      else match cccLookupFunDecl? krate fid with
      | none => none
      | some fd_callee =>
        if (fd_callee.generics.numConsts == 0) && fp.generics.constGenerics.isEmpty &&
           (fp.generics.traitRefs.length == fd_callee.generics.numTraitClauses) &&
           (fp.generics.regions.length == fd_callee.generics.numRegions) &&
           (fp.generics.types.length == fd_callee.generics.numTypes) then
          match SymFunSig.ofFunDecl? krate aliasFuel fd_callee,
                SymTy.ofLLBCTyList? krate aliasFuel fp.generics.types with
          | some sig_callee, some rawTyArgs =>
            let info_callee := inferSigSlots sig_callee
            let tyArgs := rawTyArgs.map (SymTy.substRegion RegionVar.normalizeSig)
            let gs := cccMkMode1GenSubst fd_callee fp tyArgs
            let callerOutlives := ((SymFunSig.ofFunDecl? krate aliasFuel fd_caller).map (·.outlives)).getD []
            let sig_call := Gen.substGSymFunSig sig_callee gs 0 callerOutlives
            let info_call := inferSigSlots sig_call
            let regsOk := shallowListNodupB sig_callee.regions &&
              sig_callee.regions.all (fun r => r != .erased && gs.mapRegionSingle r != .erased) &&
              sig_callee.regions.all (fun r₁ => sig_callee.regions.all fun r₂ =>
                Bool.or (!(gs.mapRegionSingle r₁ == gs.mapRegionSingle r₂)) (r₁ == r₂))
            let scopeOk :=
              sig_callee.inputs.all (fun t => t.allRegions.all fun r => Bool.or (r == .erased) (sig_callee.regions.contains r)) &&
              sig_callee.output.allRegions.all (fun r => Bool.or (r == .erased) (sig_callee.regions.contains r)) &&
              shallowListNodupB sig_callee.outlives &&
              sig_callee.outlives.all (fun p => p.1 != p.2 && sig_callee.regions.contains p.1 && sig_callee.regions.contains p.2)
            let mode1Ok :=
              tyArgs.all (fun t => t.hasNoRegions && !t.hasBorrows) &&
              sig_callee.inputs.all (fun t => Gen.instSigGTyHasNoTraitImpl t && t.allTraitClauses.isEmpty && t.allTypeVars.all (· < fd_callee.generics.numTypes)) &&
              Gen.instSigGTyHasNoTraitImpl sig_callee.output && sig_callee.output.allTraitClauses.isEmpty &&
              sig_callee.output.allTypeVars.all (· < fd_callee.generics.numTypes)
            if info_callee.isDag && info_call.isDag && regsOk && scopeOk && mode1Ok &&
               cccMode1BackSlotsMatch gs info_callee info_call then
              some { fid, fd_callee, gs, sig_callee, info_callee, sig_call, info_call }
            else none
          | _, _ => none
        else none
    | _ => none
  | _ => none

def shallowInstCallee? (krate : Crate) (aliasFuel : Nat) (fd_caller : FunDecl)
    (opaqueFuns availFids : List FunDeclId) (fnOp : FnOperand) :
    Option InstIntraCalleeResult :=
  match fnOp with
  | .Regular fp =>
    match fp.kind with
    | .Fun fid =>
      if Bool.or (opaqueFuns.contains fid) (!availFids.contains fid) then none
      else
        match cccLookupFunDecl? krate fid,
              shallowInstMode1Callee? krate aliasFuel fd_caller opaqueFuns availFids fnOp with
        | some fd_callee, some res =>
          if (res.fid == fid) && shallowEntryPropsB krate aliasFuel fd_callee res then
            some res
          else none
        | _, _ => none
    | _ => none
  | _ => none

def mkShallowSymOracleSpec (krate : Crate) (fd_caller : FunDecl) (aliasFuel : Nat := 64)
    (opaqueFuns : List FunDeclId := []) (availFids : List FunDeclId := [])
    (isNoopDrop : FnPtr → SymTy → Bool := fun _ _ => true)
    (externCallSig? : FnOperand → Option InferredSigSlots := fun _ => none) :
    SymOracleSpec where
  isNoopDrop := isNoopDrop
  callSig? := fun fnOp =>
    match fnOp with
    | .Regular fp =>
      match fp.kind with
      | .Fun fid =>
        if opaqueFuns.contains fid then externCallSig? fnOp
        else
          match shallowInstCallee? krate aliasFuel fd_caller opaqueFuns availFids fnOp with
          | some res => some res.info_call
          | none => externCallSig? fnOp
      | _ => externCallSig? fnOp
    | _ => externCallSig? fnOp

noncomputable def shallowLookupModelEntry? {Eff : Effect.{0}} {krate : Crate} {fd_caller : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (ctx : PolyTyCtx Eff krate fd_caller)
    (hctxAdt : ctx.adtMap = adtMap)
    (res : InstIntraCalleeResult) :
    List (CrateCalleeModel Eff krate adtMap aliasFuel) → Option (CallSpecEntry Eff krate ctx)
  | [] => none
  | m :: ms =>
    if m.fid == res.fid then
      if hok : shallowEntryPropsB krate aliasFuel m.fd res = true then
        let tcM : Fin m.fd.generics.numTypes → Type := fun vid =>
          evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (res.gs.tySubst vid.val) adtMap 64
        let cvM : Fin m.fd.generics.numConsts → Int := fun i =>
          False.elim (shallowEntryNoConsts hok i)
        let lM : Fin m.fd.generics.numTypes → RustLayout := fun vid =>
          cccLayoutOfSymTy krate
            (fun w => if h : w < fd_caller.generics.numTypes then ctx.layouts ⟨w, h⟩ else default)
            16 (res.gs.tySubst vid.val)
        let dictsM : TraitDictTuple Eff krate m.fd tcM cvM lM :=
          shallowEmptyTraitDictTupleAux Eff krate tcM cvM lM m.fd.generics.numTraitClauses
        some
          { info := res.info_call
            isDag := shallowEntryIsDag hok
            inputTys := res.info_call.sig.inputs
            outputTy := res.info_call.sig.output
            hsigIn := rfl
            hsigOut := rfl
            callModel := fun args =>
              _root_.Functor.map (cast (shallowEntryRetEq ctx hctxAdt m res hok cvM lM dictsM))
                (m.model tcM cvM lM dictsM
                  (cast (shallowEntryInEq ctx hctxAdt m res hok cvM lM dictsM) args)) }
      else none
    else shallowLookupModelEntry? ctx hctxAdt res ms

noncomputable def mkShallowCalleeSpecTable {Eff : Effect.{0}} (krate : Crate) (fd_caller : FunDecl)
    (adtMap : AdtCarrierMap := mkCrateAdtCarrierMap krate 16) (aliasFuel : Nat := 64)
    (opaqueFuns : List FunDeclId := [])
    (isNoopDrop : FnPtr → SymTy → Bool := fun _ _ => true)
    (dropItree : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle},
      FnPtr → (τ : SymTy) →
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller).carrier τ → ITree (termE ⊕ₑ Eff) Unit :=
      fun {_ _ _ _ _ _} _ _ _ => pure ())
    (externCallOracle : ∀ {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx :=
      fun {_} _ _ => none)
    (models : List (CrateCalleeModel Eff krate adtMap aliasFuel) := []) :
    CalleeSpecTable Eff krate fd_caller adtMap aliasFuel where
  dropOracle := fun {_ _ _ _ _ _} => { isNoopDrop := isNoopDrop, dropItree := dropItree }
  callOracle := fun {tyCarriers constVals layouts dicts adtCodec copyOracle} fnOp =>
    let ctx : PolyTyCtx Eff krate fd_caller :=
      { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
    match fnOp with
    | .Regular fp =>
      match fp.kind with
      | .Fun fid =>
        if opaqueFuns.contains fid then externCallOracle ctx fnOp
        else
          match shallowInstCallee? krate aliasFuel fd_caller opaqueFuns (models.map (·.fid)) fnOp with
          | some res =>
            match shallowLookupModelEntry? ctx rfl res models with
            | some entry => some entry
            | none => externCallOracle ctx fnOp
          | none => externCallOracle ctx fnOp
      | _ => externCallOracle ctx fnOp
    | _ => externCallOracle ctx fnOp

private theorem shallowLookupModelEntry?_of_mem {Eff : Effect.{0}} {krate : Crate} {fd_caller : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (ctx : PolyTyCtx Eff krate fd_caller) (hctxAdt : ctx.adtMap = adtMap)
    (res : InstIntraCalleeResult) (fd_callee : FunDecl)
    (hfd_c : cccLookupFunDecl? krate res.fid = some fd_callee)
    (hprops_c : shallowEntryPropsB krate aliasFuel fd_callee res = true) :
    ∀ (models : List (CrateCalleeModel Eff krate adtMap aliasFuel)),
      res.fid ∈ models.map (·.fid) →
      ∃ entry, shallowLookupModelEntry? ctx hctxAdt res models = some entry ∧ entry.info = res.info_call
  | [], hmem => by cases hmem
  | m :: ms, hmem => by
    dsimp only [shallowLookupModelEntry?]
    by_cases heq : (m.fid == res.fid) = true
    · have hfid : m.fid = res.fid := beq_iff_eq.mp heq
      have h1 := m.hfd
      rw [hfid] at h1
      have hm_fd : m.fd = fd_callee := Option.some.inj (h1.symm.trans hfd_c)
      have hok : shallowEntryPropsB krate aliasFuel m.fd res = true := hm_fd ▸ hprops_c
      simp only [heq, ↓reduceIte, hok, ↓reduceDIte]
      exact ⟨_, rfl, rfl⟩
    · have hne : (m.fid == res.fid) = false := Bool.eq_false_iff.mpr heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      simp only [List.map_cons, List.mem_cons] at hmem
      rcases hmem with hEq | htl
      · exact False.elim (heq (beq_iff_eq.mpr hEq.symm))
      · exact shallowLookupModelEntry?_of_mem ctx hctxAdt res fd_callee hfd_c hprops_c ms htl

theorem mkShallowCalleeSpecTable_matches {Eff : Effect.{0}} {krate : Crate} {fd_caller : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {opaqueFuns : List FunDeclId}
    {isNoopDrop : FnPtr → SymTy → Bool}
    {dropItree : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle},
      FnPtr → (τ : SymTy) →
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller).carrier τ → ITree (termE ⊕ₑ Eff) Unit}
    {externCallSig? : FnOperand → Option InferredSigSlots}
    {externCallOracle : ∀ {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx}
    (hextern : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle} fnOp,
      ((externCallOracle ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller) fnOp).map (·.info)) = externCallSig? fnOp := by
      intros; rfl)
    (models : List (CrateCalleeModel Eff krate adtMap aliasFuel)) :
    CalleeSpecTableMatches
      (mkShallowSymOracleSpec krate fd_caller aliasFuel opaqueFuns (models.map (·.fid)) isNoopDrop externCallSig?)
      (mkShallowCalleeSpecTable krate fd_caller adtMap aliasFuel opaqueFuns isNoopDrop dropItree
        externCallOracle models) := by
  intro tc cv layouts dicts adtCodec copyOracle
  dsimp only [mkShallowCalleeSpecTable, mkShallowSymOracleSpec]
  refine ⟨fun _ _ => rfl, fun fnOp => ?_⟩
  cases fnOp with
  | Move _ | Const _ => exact hextern _
  | Regular fp =>
    dsimp only
    cases hkind : fp.kind with
    | Trait _ _ | Builtin _ => dsimp only; exact hextern (.Regular fp)
    | Fun fid =>
      dsimp only
      by_cases hopq : opaqueFuns.contains fid = true
      · simp only [hopq, ↓reduceIte]; exact hextern (.Regular fp)
      · have hopqF : opaqueFuns.contains fid = false := Bool.eq_false_iff.mpr hopq
        simp only [hopqF, Bool.false_eq_true, ↓reduceIte]
        cases hinst : shallowInstCallee? krate aliasFuel fd_caller opaqueFuns (models.map (·.fid)) (.Regular fp) with
        | none => dsimp only; exact hextern (.Regular fp)
        | some res =>
          dsimp only
          have hprops : res.fid ∈ models.map (·.fid) ∧
              ∃ fd_callee, cccLookupFunDecl? krate res.fid = some fd_callee ∧
                shallowEntryPropsB krate aliasFuel fd_callee res = true := by
            dsimp only [shallowInstCallee?] at hinst
            rw [hkind] at hinst; dsimp only at hinst
            split at hinst
            · cases hinst
            · rename_i hguard'
              have havail : (models.map (·.fid)).contains fid = true := by
                cases h1 : (models.map (·.fid)).contains fid <;> simp_all [Bool.or]
              cases hfd : cccLookupFunDecl? krate fid with
              | none => rw [hfd] at hinst; cases hinst
              | some fd_callee =>
                cases hsc : shallowInstMode1Callee? krate aliasFuel fd_caller opaqueFuns (models.map (·.fid)) (.Regular fp) with
                | none => rw [hfd, hsc] at hinst; cases hinst
                | some res' =>
                  rw [hfd, hsc] at hinst; dsimp only at hinst
                  split at hinst
                  · rename_i hok
                    simp only [Option.some.injEq] at hinst; subst hinst
                    simp only [Bool.and_eq_true, beq_iff_eq] at hok
                    exact ⟨hok.1 ▸ List.contains_iff_mem.mp havail, fd_callee, hok.1 ▸ hfd, hok.2⟩
                  · cases hinst
          rcases hprops with ⟨hmem, fd_callee, hfd_c, hprops_c⟩
          let ctx₀ : PolyTyCtx Eff krate fd_caller :=
            { tyCarriers := tc, constVals := cv, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
          obtain ⟨entry, hlook, hinfo⟩ := shallowLookupModelEntry?_of_mem ctx₀ rfl res fd_callee hfd_c hprops_c models hmem
          dsimp only [ctx₀] at hlook
          rw [hlook]
          exact congrArg some hinfo

/-- Direct `MetaM`-friendly `CalleeSpecTable` constructor with standard noop-drop and empty extern oracle. -/
noncomputable def mkSimpleCalleeSpecTable {Eff : Effect.{0}}
    (krate : Crate) (fd_caller : FunDecl) (adtMap : AdtCarrierMap)
    (opaqueFuns : List FunDeclId)
    (models : List (CrateCalleeModel Eff krate adtMap 64)) :
    CalleeSpecTable Eff krate fd_caller adtMap 64 :=
  mkShallowCalleeSpecTable krate fd_caller adtMap 64 opaqueFuns
    (fun _ _ => true) (fun {_ _ _ _ _ _} _ _ _ => pure ()) (fun {_} _ _ => none) models

end PureKernelBridges

/-! ## Section 2: Fast Crate Declaration, Enum Roundtrip Completion, & `CarrierIso` Synthesis -/

section IsoAndSignatureSynthesis

/-- Adds a computable definition directly to the kernel & bytecode compiler environment. -/
private def addShallowCompDef (stx : Syntax) (fullName : Name) (lvlParams : List Name)
    (tyExpr valExpr : Expr) : CommandElabM Unit := do
  liftTermElabM do
    let ty ← instantiateMVars tyExpr
    let val ← instantiateMVars valExpr
    let env ← getEnv
    let height := val.foldConsts 0 fun c h =>
      match env.find? c with
      | some (.defnInfo v) => match v.hints with | .regular h' => max h (h' + 1) | _ => h
      | _ => h
    addAndCompile (.defnDecl {
      name := fullName
      levelParams := lvlParams
      type := ty
      value := val
      hints := .regular height
      safety := .safe
    })
    Lean.enableRealizationsForConst fullName
    addDeclarationRangesFromSyntax fullName stx

/-- Adds a noncomputable definition directly to the kernel environment from `MetaM`. -/
private def addShallowNoncompDefM (stx : Syntax) (fullName : Name) (lvlParams : List Name)
    (tyExpr valExpr : Expr) : MetaM Unit := do
  let ty ← instantiateMVars tyExpr
  let val ← instantiateMVars valExpr
  let env ← getEnv
  let height := val.foldConsts 0 fun c h =>
    match env.find? c with
    | some (.defnInfo v) => match v.hints with | .regular h' => max h (h' + 1) | _ => h
    | _ => h
  addDecl (.defnDecl {
    name := fullName
    levelParams := lvlParams
    type := ty
    value := val
    hints := .regular height
    safety := .safe
  })
  Lean.enableRealizationsForConst fullName
  modifyEnv (Lean.addNoncomputable · fullName)
  addDeclarationRangesFromSyntax fullName stx

/-- Adds a noncomputable definition directly to the kernel environment. -/
private def addShallowNoncompDef (stx : Syntax) (fullName : Name) (lvlParams : List Name)
    (tyExpr valExpr : Expr) : CommandElabM Unit :=
  liftTermElabM (addShallowNoncompDefM stx fullName lvlParams tyExpr valExpr)

/-- Adds a kernel theorem directly to the environment. -/
private def addShallowThm (stx : Syntax) (fullName : Name) (lvlParams : List Name)
    (tyExpr pfExpr : Expr) : CommandElabM Unit := do
  liftTermElabM do
    let ty ← instantiateMVars tyExpr
    let pf ← instantiateMVars pfExpr
    addDecl (.thmDecl {
      name := fullName
      levelParams := lvlParams
      type := ty
      value := pf
    })
    addDeclarationRangesFromSyntax fullName stx

private def addShallowCbvEvalReflThm (stx : Syntax) (ns : Name) (shortName : String)
    (lhsExpr rhsExpr : Expr) : CommandElabM Unit := do
  let thmId := Name.mkSimple shortName
  let fullName := ns ++ thmId
  liftTermElabM do
    let eqTy ← mkEq lhsExpr rhsExpr
    let pf ← mkEqRefl rhsExpr
    addDecl (.thmDecl {
      name := fullName, levelParams := [], type := eqTy, value := pf
    })
    addDeclarationRangesFromSyntax fullName stx
  let identStx := mkIdentFrom stx thmId
  elabCommand (← `(command| attribute [cbv_eval] $identStx:ident))

/-- Emits `<Ns>.crate` with `O(1)` `@[cbv_opaque]` `funDecls` and `@[cbv_eval]` per-function lookup
    theorems so `by shallow_cbv` / `by cbv` finishes in milliseconds even on large real-Rust `.llbc` crates. -/
private def emitFastNamespaceCrate (stx : Syntax) (nsIdent : Ident) (krate : Crate) : CommandElabM Name := do
  let ns := (← getCurrNamespace) ++ nsIdent.getId
  elabCommand (← `(command| namespace $nsIdent:ident))
  let funsShort := Name.mkSimple "crate_funDecls"
  let funsFull := ns ++ funsShort
  let funsTy ← liftTermElabM (Lean.Meta.Sym.unfoldReducible (toTypeExpr (Array (Option MiniRust.LLBC.Reg.FunDecl))))
  let funsVal ← liftTermElabM (Lean.Meta.Sym.unfoldReducible (toExpr krate.funDecls))
  addShallowCompDef stx funsFull [] funsTy funsVal
  let krateFull := ns ++ `crate
  let valExpr ← liftTermElabM do
    let rawExpr ← Lean.Meta.Sym.unfoldReducible (toExpr { krate with funDecls := #[] })
    let fn := rawExpr.getAppFn
    let args := rawExpr.getAppArgs
    pure (mkAppN fn (args.set! 6 (mkConst funsFull)))
  addShallowCompDef stx krateFull [] (mkConst ``MiniRust.LLBC.Reg.Crate) valExpr
  let krateConst := mkConst krateFull
  for (fd?, idx) in krate.funDecls.toList.zipIdx do
    if let some fd := fd? then
      if fd.id == idx then
        let fdShort := Name.mkSimple s!"crate_fd_{idx}"
        let fdFull := ns ++ fdShort
        let fdVal ← liftTermElabM (Lean.Meta.Sym.unfoldReducible (toExpr fd))
        addShallowCompDef stx fdFull [] (mkConst ``MiniRust.LLBC.Reg.FunDecl) fdVal
        let fdConst := mkConst fdFull
        let idxExpr := toExpr idx
        let someFdExpr := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``MiniRust.LLBC.Reg.FunDecl) fdConst
        addShallowCbvEvalReflThm stx ns s!"crate_cbv_lookup_fd_{idx}"
          (mkApp2 (mkConst ``Aeneas.Elab.cccLookupFunDecl?) krateConst idxExpr) someFdExpr
        addShallowCbvEvalReflThm stx ns s!"crate_cbv_lookup_val_fd_{idx}"
          (mkApp2 (mkConst ``Aeneas.Elab.cccLookupFunDecl?) valExpr idxExpr) someFdExpr
        addShallowCbvEvalReflThm stx ns s!"crate_cbv_get_fd_{idx}"
          (mkApp2 (mkConst ``Aeneas.Elab.cccGetFunDecl) krateConst idxExpr) fdConst
        addShallowCbvEvalReflThm stx ns s!"crate_cbv_get_val_fd_{idx}"
          (mkApp2 (mkConst ``Aeneas.Elab.cccGetFunDecl) valExpr idxExpr) fdConst
  let funsIdent := mkIdentFrom stx funsShort
  elabCommand (← `(command| attribute [cbv_opaque] $funsIdent:ident))
  elabCommand (← `(command| end $nsIdent:ident))
  return krateFull

/-- Emits `@[simp] theorem <Adt>.toCarrier_ofCarrier` (for non-recursive enums) AND
    `theorem <Adt>.carrierMap_eq` (for all non-recursive user structs & enums) inside `<Ns>`,
    completing `CarrierIso` and propositional `crateAdtMap` unfolding. -/
private def emitMissingEnumToOfTheorems (stx : Syntax) (nsIdent : Ident) (nsFull : Name) (krate : Crate) :
    CommandElabM Unit := do
  let env ← getEnv
  let isos := discoverNamespaceAdtIsos env nsFull krate
  if isos.isEmpty then return
  let mut cmds : Array (TSyntax `command) := #[]
  let mut prevSimpIds : Array Ident := #[]
  for iso in isos do
    let some (.inductInfo ival) := env.find? iso.adtConst | continue
    let some ofInfo := env.find? iso.ofCarrierConst | continue
    let (tyParamNames, enumCarrierTerm, _) ← liftTermElabM do
      forallTelescope ofInfo.type fun fvars _ => do
        let mut tNames : Array Name := #[]
        for i in [:ival.numParams] do
          let decl ← fvars[i]!.fvarId!.getDecl
          tNames := tNames.push decl.userName
        let cArgTy ← inferType fvars[ival.numParams]!
        let cTerm ← Lean.PrettyPrinter.delab cArgTy
        let aTerm ← Lean.PrettyPrinter.delab (← inferType (mkAppN (mkConst iso.ofCarrierConst) fvars))
        return (tNames, cTerm, aTerm)
    let implBinders ← tyParamNames.mapM fun tn => do
      let id := mkIdent tn
      liftMacroM `(bracketedBinder| {$id:ident : Type})
    let explBinders ← tyParamNames.mapM fun tn => do
      let id := mkIdent tn
      liftMacroM `(bracketedBinder| ($id:ident : Type))
    let tyArgIdents : Array Term := tyParamNames.map fun tn => (mkIdent tn : Term)
    let tyParamListTerm ← liftMacroM ``([$[$tyArgIdents],*])
    let adtShort := iso.adtConst.getString!

    -- 1. Emit `<Adt>.toCarrier_ofCarrier` if not already emitted by `#aeneas_gen_types` (enums):
    let toOfFull := iso.adtConst ++ `toCarrier_ofCarrier
    if !env.contains toOfFull && ival.ctors.length > 0 then
      let toId := mkIdent (Name.mkSimple adtShort ++ `toCarrier)
      let ofId := mkIdent (Name.mkSimple adtShort ++ `ofCarrier)
      let thmId := mkIdent (Name.mkSimple adtShort ++ `toCarrier_ofCarrier)
      let pId := mkIdent `p
      let iId := mkIdent `i
      let hiId := mkIdent `hi
      let pvId := mkIdent `pv
      let rec mkEnumIdxTac (rem : Nat) : MacroM (TSyntax `tactic) := do
        match rem with
        | 0 => `(tactic| exact False.elim (by simp at $hiId:ident; omega))
        | rem' + 1 =>
          let restTac ← mkEnumIdxTac rem'
          `(tactic|
            cases $iId:ident using Nat.casesOn with
            | zero =>
              (try cases (show Unit from $pvId:ident))
              simp [$toId:ident, $ofId:ident]
              (try rfl)
            | succ $iId:ident => $restTac:tactic)
      let tacBody ← liftMacroM (mkEnumIdxTac ival.ctors.length)
      let cmd ← liftMacroM `(command|
        @[simp] theorem $thmId:ident $[$implBinders:bracketedBinder]* ($pId:ident : $enumCarrierTerm) :
            $toId ($ofId $pId) = $pId := by
          rcases $pId:ident with ⟨⟨$iId, $hiId⟩, $pvId⟩
          $tacBody:tactic)
      cmds := cmds.push cmd

    -- 2. Emit `<Adt>.carrierMap_eq` for propositional `crateAdtMap` unfolding:
    let cmapFull := iso.adtConst ++ `carrierMap_eq
    if !env.contains cmapFull then
      let crateLocId := mkIdent `crate
      let adtMapLocId := mkIdent `crateAdtMap
      let idLit : Term := Syntax.mkNumLit (toString iso.typeDeclId)
      let adtOkId := mkIdent (Name.mkSimple (adtShort ++ "_adtOk"))
      let cmapAuxId := mkIdent (Name.mkSimple (adtShort ++ "_cmapAux"))
      let cmapThmId := mkIdent (Name.mkSimple adtShort ++ `carrierMap_eq)
      let fuelVarId := mkIdent `f_adt
      let _ := prevSimpIds
      let auxBase ← liftMacroM ``(@$cmapAuxId 63)
      let auxAppTerm : Term :=
        if tyArgIdents.isEmpty then auxBase else ⟨Lean.Syntax.mkApp auxBase tyArgIdents⟩
      if let some vRawTys := gtEnumAllRawFieldTys? krate 16 iso.typeDeclId [] then
        let rawShort := Name.mkSimple (adtShort ++ "_vRawTys")
        addShallowCompDef stx (nsFull ++ rawShort) []
          (toTypeExpr (List (List SymTy))) (toExpr vRawTys)
        let rawListId := mkIdent rawShort
        cmds := cmds.push (← liftMacroM `(command|
          theorem $adtOkId:ident :
              Aeneas.Elab.checkCrateAdtEnumOk $crateLocId 16 $idLit [] $rawListId = true := by shallow_cbv))
        cmds := cmds.push (← liftMacroM `(command|
          @[simp] theorem $cmapAuxId:ident {$fuelVarId:ident : Nat} $[$explBinders:bracketedBinder]* :
              Aeneas.Elab.mkCrateAdtCarrierMapAux $crateLocId 16 (fun _ _ _ => none) ($fuelVarId + 1) $idLit $tyParamListTerm [] =
                some $enumCarrierTerm := by
            rw [Aeneas.Elab.mkCrateAdtCarrierMap_of_enum $adtOkId]
            dsimp only [$rawListId:ident]
            simp [List.getD]))
        cmds := cmds.push (← liftMacroM `(command|
          theorem $cmapThmId:ident $[$explBinders:bracketedBinder]* :
              $adtMapLocId $idLit $tyParamListTerm [] = some $enumCarrierTerm := by
            rw [$adtMapLocId:ident, Aeneas.Elab.mkCrateAdtCarrierMap, Aeneas.Elab.mkCrateAdtCarrierMapWithExt]
            exact $auxAppTerm))
      else if let some rawTys := gtStructRawFieldTys? krate 16 iso.typeDeclId [] then
        let rawShort := Name.mkSimple (adtShort ++ "_sRawTys")
        addShallowCompDef stx (nsFull ++ rawShort) []
          (toTypeExpr (List SymTy)) (toExpr rawTys)
        let rawListId := mkIdent rawShort
        cmds := cmds.push (← liftMacroM `(command|
          theorem $adtOkId:ident :
              Aeneas.Elab.checkCrateAdtStructOk $crateLocId 16 $idLit [] $rawListId = true := by shallow_cbv))
        cmds := cmds.push (← liftMacroM `(command|
          @[simp] theorem $cmapAuxId:ident {$fuelVarId:ident : Nat} $[$explBinders:bracketedBinder]* :
              Aeneas.Elab.mkCrateAdtCarrierMapAux $crateLocId 16 (fun _ _ _ => none) ($fuelVarId + 1) $idLit $tyParamListTerm [] =
                some $enumCarrierTerm := by
            rw [Aeneas.Elab.mkCrateAdtCarrierMap_of_struct $adtOkId]
            dsimp only [$rawListId:ident]
            simp [List.getD]))
        cmds := cmds.push (← liftMacroM `(command|
          theorem $cmapThmId:ident $[$explBinders:bracketedBinder]* :
              $adtMapLocId $idLit $tyParamListTerm [] = some $enumCarrierTerm := by
            rw [$adtMapLocId:ident, Aeneas.Elab.mkCrateAdtCarrierMap, Aeneas.Elab.mkCrateAdtCarrierMapWithExt]
            exact $auxAppTerm))

  if !cmds.isEmpty then
    elabCommand (← `(command| namespace $nsIdent:ident))
    for c in cmds do
      elabCommand c
    elabCommand (← `(command| end $nsIdent:ident))

/-- Bundle representing a clean-to-raw carrier isomorphism `iso : CarrierIso cleanTy rawTy`. -/
structure SynthIso where
  isRefl  : Bool
  cleanTy : Expr
  rawTy   : Expr
  isoExpr : Expr
  deriving Inhabited

/-- Builds `finTyCons T_0 (finTyCons T_1 ... finTyNil) : Fin n → Type` from `tyVars : Array Expr`. -/
private def mkFinTyTableExpr (tyVars : Array Expr) : MetaM Expr := do
  let mut acc := mkConst ``finTyNil
  for k in [:tyVars.size] do
    let idx := tyVars.size - 1 - k
    let remLen := tyVars.size - 1 - idx
    acc ← mkAppOptM ``finTyCons #[some (toExpr remLen), some tyVars[idx]!, some acc]
  return acc

/-- Proves `finTyCons (tc ⟨0, _⟩) (... finTyNil) = tc` for `tc : Fin n → Type`. -/
private def mkFinTyTableEtaProof (n : Nat) (tcExpr : Expr) : MetaM Expr := do
  let rec go (offset rem : Nat) (subTc : Expr) : MetaM Expr := do
    match rem with
    | 0 => mkAppM ``finTyNil_eta #[subTc]
    | rem' + 1 =>
      let finIdxTy := mkApp (mkConst ``Fin) (toExpr rem')
      let tailTc ← withLocalDeclD `i finIdxTy fun i => do
        let iVal ← mkAppM ``Fin.val #[i]
        let iLt ← mkAppM ``Fin.isLt #[i]
        let succVal ← mkAppM ``HAdd.hAdd #[iVal, toExpr (1 : Nat)]
        let succLt := mkApp3 (mkConst ``Nat.succ_lt_succ) iVal (toExpr rem') iLt
        let finSucc ← mkAppOptM ``Fin.mk #[some (toExpr (rem' + 1)), some succVal, some succLt]
        mkLambdaFVars #[i] (mkApp subTc finSucc)
      let pRest ← go (offset + 1) rem' tailTc
      -- Extract `rest` LHS from `pRest : rest = tailTc`:
      let some (_, restLhs, _) := (← inferType pRest).eq?
        | throwError "mkFinTyTableEtaProof: unexpected equality"
      mkAppOptM ``finTyCons_eta #[some (toExpr rem'), some subTc, some restLhs, some pRest]
  go 0 n tcExpr

/-- Bridges `iso : CarrierIso cleanTy midRawTy` across an explicit equality `hEq : midRawTy = targetRawTy`. -/
private def bridgeIsoWithProof (iso : SynthIso) (targetRawTy hEq : Expr) : MetaM SynthIso := do
  if ← isDefEqKeepCarrier iso.rawTy targetRawTy then
    return { iso with rawTy := targetRawTy }
  let eqIso ← mkAppOptM ``CarrierIso.ofEq #[some iso.rawTy, some targetRawTy, some hEq]
  let fullIso ←
    if iso.isRefl then pure eqIso
    else mkAppOptM ``CarrierIso.trans #[some iso.cleanTy, some iso.rawTy, some targetRawTy, some iso.isoExpr, some eqIso]
  return { isRefl := false, cleanTy := iso.cleanTy, rawTy := targetRawTy, isoExpr := fullIso }

/-- Bridges `iso : CarrierIso cleanTy midRawTy` to `targetRawTy` using `proveCarrierTypeEq?`. -/
private def bridgeIsoToRaw (adtIsos : Array UserAdtIsoEntry) (iso : SynthIso) (targetRawTy : Expr) :
    MetaM SynthIso := do
  if ← isDefEqKeepCarrier iso.rawTy targetRawTy then
    return { iso with rawTy := targetRawTy }
  let some hEq ← proveCarrierTypeEq? adtIsos iso.rawTy targetRawTy
    | throwError "aeneas_compile_shallow: failed to prove carrier type equality:\n  {iso.rawTy}\n=?=\n  {targetRawTy}"
  bridgeIsoWithProof iso targetRawTy hEq

/-- Synthesizes `(isRefl, CleanTy, RawTy, iso : CarrierIso CleanTy RawTy)` for `τ : SymTy`. -/
partial def synthSymTyIso (krate : Crate) (adtIsos : Array UserAdtIsoEntry)
    (extraOpaque : NameHashSet)
    (tyVars : Array Expr) (evalCarrierFn : Expr → MetaM Expr)
    (τ : SymTy) : MetaM SynthIso := do
  let rawTy ← evalCarrierFn (toExpr τ)
  let mkLeaf (cTy : Expr) : MetaM SynthIso := do
    let reflIso ← mkAppM ``CarrierIso.refl #[cTy]
    bridgeIsoToRaw adtIsos { isRefl := true, cleanTy := cTy, rawTy := cTy, isoExpr := reflIso } rawTy
  let mkRawRefl : MetaM SynthIso := do
    return { isRefl := true, cleanTy := rawTy, rawTy := rawTy, isoExpr := ← mkAppM ``CarrierIso.refl #[rawTy] }
  match τ with
  | .scalar (.Integer (.Unsigned uty)) =>
    mkLeaf (mkApp2 (mkConst ``UScalar) (toExpr (64 : Nat)) (toExpr uty))
  | .scalar (.Integer (.Signed ity)) =>
    mkLeaf (mkApp2 (mkConst ``IScalar) (toExpr (64 : Nat)) (toExpr ity))
  | .scalar .Bool => mkLeaf (mkConst ``Bool)
  | .scalar .Char => mkLeaf (mkConst ``Char)
  | .scalar (.Float _) => mkLeaf (mkConst ``Float)
  | .rawPtr _ _ => mkLeaf (mkConst ``Usize)
  | .fnDef _ _ => mkLeaf (mkConst ``Unit)
  | .never => mkLeaf (mkConst ``Empty)
  | .ref _ inner _ | .box inner | .pattern inner _ =>
    let sub ← synthSymTyIso krate adtIsos extraOpaque tyVars evalCarrierFn inner
    bridgeIsoToRaw adtIsos sub rawTy
  | .typeVar vid =>
    if h : vid < tyVars.size then
      mkLeaf tyVars[vid]
    else
      mkLeaf (mkConst ``Unit)
  | .array elem _ | .slice elem =>
    let sub ← synthSymTyIso krate adtIsos extraOpaque tyVars evalCarrierFn elem
    let cleanList ← mkAppM ``List #[sub.cleanTy]
    let midList ← mkAppM ``List #[sub.rawTy]
    let midIso : SynthIso ←
      if sub.isRefl then
        pure { isRefl := true, cleanTy := cleanList, rawTy := cleanList, isoExpr := ← mkAppM ``CarrierIso.refl #[cleanList] }
      else
        let iso ← mkAppOptM ``CarrierIso.list #[some sub.cleanTy, some sub.rawTy, some sub.isoExpr]
        pure { isRefl := false, cleanTy := cleanList, rawTy := midList, isoExpr := iso }
    bridgeIsoToRaw adtIsos midIso rawTy
  | .tuple elems =>
    let pIso ← synthRightProdIso krate adtIsos extraOpaque tyVars evalCarrierFn elems
    bridgeIsoToRaw adtIsos pIso rawTy
  | .adt id _ ts cs _ =>
    match (krate.typeDecls[id]?).join with
    | some td =>
      if isVecTypeDecl krate td then
        if let some elem := ts.head? then
          let sub ← synthSymTyIso krate adtIsos extraOpaque tyVars evalCarrierFn elem
          let cleanList ← mkAppM ``List #[sub.cleanTy]
          let midList ← mkAppM ``List #[sub.rawTy]
          let midIso : SynthIso ←
            if sub.isRefl then
              pure { isRefl := true, cleanTy := cleanList, rawTy := cleanList, isoExpr := ← mkAppM ``CarrierIso.refl #[cleanList] }
            else
              let iso ← mkAppOptM ``CarrierIso.list #[some sub.cleanTy, some sub.rawTy, some sub.isoExpr]
              pure { isRefl := false, cleanTy := cleanList, rawTy := midList, isoExpr := iso }
          bridgeIsoToRaw adtIsos midIso rawTy
        else mkRawRefl
      else if isArcTypeDecl krate td then
        if let some elem := ts.head? then
          let sub ← synthSymTyIso krate adtIsos extraOpaque tyVars evalCarrierFn elem
          bridgeIsoToRaw adtIsos sub rawTy
        else mkRawRefl
      else if isCellTypeDecl krate td then
        mkLeaf (mkConst ``CellId)
      else if isSpinMutexTypeDecl krate td then
        mkLeaf (mkConst ``MutexId)
      else
        let argSubs ← ts.toArray.mapM (synthSymTyIso krate adtIsos extraOpaque tyVars evalCarrierFn)
        let adtShort := sanitizeShallowIdent s!"Adt_{td.id}" td.itemMeta.shortName
        if let some isoEntry := adtIsos.find? (fun e => e.adtConst.getString! == adtShort) then
          let env ← getEnv
          let toOfName := isoEntry.adtConst ++ `toCarrier_ofCarrier
          if cs.isEmpty && env.contains toOfName then
            let cleanArgs := argSubs.map (·.cleanTy)
            let cleanAdt := mkAppN (mkConst isoEntry.adtConst) cleanArgs
            let toC := mkAppN (mkConst isoEntry.toCarrierConst) cleanArgs
            let ofC := mkAppN (mkConst isoEntry.ofCarrierConst) cleanArgs
            let ot := mkAppN (mkConst isoEntry.ofToThmConst) cleanArgs
            let to' := mkAppN (mkConst toOfName) cleanArgs
            let midCarrier ← inferType (mkApp toC (← mkFreshExprMVar (some cleanAdt)))
            let baseIsoE ← mkAppOptM ``CarrierIso.mk
              #[some cleanAdt, some midCarrier, some toC, some ofC, some ot, some to']
            let baseIso : SynthIso := { isRefl := false, cleanTy := cleanAdt, rawTy := midCarrier, isoExpr := baseIsoE }
            if argSubs.size == 1 && !argSubs[0]!.isRefl then
              let a0 := argSubs[0]!
              let ty0 := mkSort (Level.succ Level.zero)
              let expectedMid ← mkAppM ``EnumCarrier #[← mkListLit ty0 [mkConst ``Unit, a0.cleanTy]]
              if ← isDefEq midCarrier expectedMid then
                let mappedMid ← mkAppM ``EnumCarrier #[← mkListLit ty0 [mkConst ``Unit, a0.rawTy]]
                let mapIsoE ← mkAppOptM ``enumCarrierTwoUnitMapIso #[some a0.cleanTy, some a0.rawTy, some a0.isoExpr]
                let trE ← mkAppOptM ``CarrierIso.trans #[some cleanAdt, some midCarrier, some mappedMid, some baseIsoE, some mapIsoE]
                return ← bridgeIsoToRaw adtIsos { isRefl := false, cleanTy := cleanAdt, rawTy := mappedMid, isoExpr := trE } rawTy
            if let some hEq ← proveCarrierTypeEq? adtIsos midCarrier rawTy then
              return ← bridgeIsoWithProof baseIso rawTy hEq
        mkRawRefl
    | none =>
      mkRawRefl
  | _ =>
    mkRawRefl
where
  /-- Synthesizes `CarrierIso` for `rightProdType (tys.map carrier)`. -/
  synthRightProdIso (krate : Crate) (adtIsos : Array UserAdtIsoEntry)
      (extraOpaque : NameHashSet)
      (tyVars : Array Expr) (evalCarrierFn : Expr → MetaM Expr)
      (tys : List SymTy) : MetaM SynthIso := do
    match tys with
    | [] =>
      let u := mkConst ``Unit
      return { isRefl := true, cleanTy := u, rawTy := u, isoExpr := ← mkAppM ``CarrierIso.refl #[u] }
    | [t] =>
      synthSymTyIso krate adtIsos extraOpaque tyVars evalCarrierFn t
    | t :: rest =>
      let headIso ← synthSymTyIso krate adtIsos extraOpaque tyVars evalCarrierFn t
      let tailIso ← synthRightProdIso krate adtIsos extraOpaque tyVars evalCarrierFn rest
      let cleanProd ← mkAppM ``Prod #[headIso.cleanTy, tailIso.cleanTy]
      let rawProd ← mkAppM ``Prod #[headIso.rawTy, tailIso.rawTy]
      if headIso.isRefl && tailIso.isRefl then
        return { isRefl := true, cleanTy := cleanProd, rawTy := rawProd, isoExpr := ← mkAppM ``CarrierIso.refl #[cleanProd] }
      else
        let iso ← mkAppOptM ``CarrierIso.prod
          #[some headIso.cleanTy, some headIso.rawTy, some tailIso.cleanTy, some tailIso.rawTy,
            some headIso.isoExpr, some tailIso.isoExpr]
        return { isRefl := false, cleanTy := cleanProd, rawTy := rawProd, isoExpr := iso }

private def combineProdIso (i₁ i₂ : SynthIso) : MetaM SynthIso := do
  let cleanProd ← mkAppM ``Prod #[i₁.cleanTy, i₂.cleanTy]
  let rawProd ← mkAppM ``Prod #[i₁.rawTy, i₂.rawTy]
  if i₁.isRefl && i₂.isRefl then
    return { isRefl := true, cleanTy := cleanProd, rawTy := rawProd, isoExpr := ← mkAppM ``CarrierIso.refl #[cleanProd] }
  else
    let iso ← mkAppOptM ``CarrierIso.prod
      #[some i₁.cleanTy, some i₁.rawTy, some i₂.cleanTy, some i₂.rawTy, some i₁.isoExpr, some i₂.isoExpr]
    return { isRefl := false, cleanTy := cleanProd, rawTy := rawProd, isoExpr := iso }

/-- Synthesizes `CarrierIso` for `ReturnAndBackTuple Eff krate fd tyCarriers constVals dicts crateAdtMap 64`. -/
private def synthReturnAndBackIso (krate : Crate) (adtIsos : Array UserAdtIsoEntry)
    (extraOpaque : NameHashSet) (treeEffExpr : Expr)
    (tyVars : Array Expr) (evalCarrierFn : Expr → MetaM Expr)
    (info : InferredSigSlots) : MetaM SynthIso := do
  let outIso ← synthSymTyIso krate adtIsos extraOpaque tyVars evalCarrierFn info.sig.output
  if !info.sig.hasNonStaticMutSignature then
    return outIso
  let mkSlotClosureIso (inSlots outSlots : List SymTy) : MetaM SynthIso := do
    let iIn ← synthSymTyIso.synthRightProdIso krate adtIsos extraOpaque tyVars evalCarrierFn inSlots
    let iOut ← synthSymTyIso.synthRightProdIso krate adtIsos extraOpaque tyVars evalCarrierFn outSlots
    let cleanCod ← mkAppM ``_root_.ITree.ITree #[treeEffExpr, iOut.cleanTy]
    let rawCod ← mkAppM ``_root_.ITree.ITree #[treeEffExpr, iOut.rawTy]
    let cleanArr ← mkArrow iIn.cleanTy cleanCod
    let rawArr ← mkArrow iIn.rawTy rawCod
    if iIn.isRefl && iOut.isRefl then
      return { isRefl := true, cleanTy := cleanArr, rawTy := rawArr, isoExpr := ← mkAppM ``CarrierIso.refl #[cleanArr] }
    else
      let iso ← mkAppOptM ``CarrierIso.arrowITree
        #[some treeEffExpr, some iIn.cleanTy, some iIn.rawTy, some iOut.cleanTy, some iOut.rawTy,
          some iIn.isoExpr, some iOut.isoExpr]
      return { isRefl := false, cleanTy := cleanArr, rawTy := rawArr, isoExpr := iso }
  let mkRegionClosureIso (ρ : RegionVar) : MetaM SynthIso := do
    let mainIso ← mkSlotClosureIso (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ)
    if info.sig.nestedInnerRegions.contains ρ then
      let pipeIso ← mkSlotClosureIso (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ)
      combineProdIso pipeIso mainIso
    else
      return mainIso
  let rec mkBackTupleIso : List RegionVar → MetaM SynthIso
    | [] =>
      let u := mkConst ``Unit
      return { isRefl := true, cleanTy := u, rawTy := u, isoExpr := ← mkAppM ``CarrierIso.refl #[u] }
    | [ρ] => mkRegionClosureIso ρ
    | ρ :: rest => do
      let h ← mkRegionClosureIso ρ
      let t ← mkBackTupleIso rest
      combineProdIso h t
  let backIso ← mkBackTupleIso info.outlivesDagOrder
  combineProdIso outIso backIso

/-- Extracts deduplicated clean value parameter names `(arg_0, ...)` from `fd.body.locals[1..argCount]`. -/
private def extractCleanArgNames (fd : FunDecl) (arity : Nat) : Array Name := Id.run do
  let mut used : List String := ["Eff"]
  let mut out : Array Name := #[]
  for k in [:arity] do
    let locIdx := k + 1
    let rawName? : Option String :=
      match fd.body with
      | some sb =>
        match sb.locals.find? (fun l => l.index == locIdx) with
        | some l => l.name
        | none => none
      | none => none
    let base :=
      match rawName? with
      | some s => sanitizeShallowIdent s!"arg{k}" s
      | none => s!"arg{k}"
    let nm := if used.contains base then s!"{base}_{k}" else base
    used := nm :: used
    out := out.push (Name.mkSimple nm)
  return out

/-- Packs `vals : Array Expr` of types `tys : Array Expr` into `rightProdType tys.toList`. -/
private def mkRightProdVal (tys vals : Array Expr) : MetaM Expr := do
  if vals.isEmpty then return mkConst ``Unit.unit
  if vals.size == 1 then return vals[0]!
  let mut acc := vals.back!
  let mut accTy := tys.back!
  for k in [:vals.size - 1] do
    let idx := vals.size - 2 - k
    acc ← mkAppOptM ``Prod.mk #[some tys[idx]!, some accTy, some vals[idx]!, some acc]
    accTy ← mkAppM ``Prod #[tys[idx]!, accTy]
  return acc

/-- Projects component `idx` out of `tup : rightProdType tys.toList` (`total = tys.size`). -/
private def mkRightProdProj (tup : Expr) (total idx : Nat) : MetaM Expr := do
  if total == 0 then return mkConst ``Unit.unit
  if total == 1 then return tup
  let mut cur := tup
  for _ in [:idx] do
    cur ← mkAppM ``Prod.snd #[cur]
  if idx + 1 < total then
    cur ← mkAppM ``Prod.fst #[cur]
  return cur

/-- Proves `mkRightProdVal cleanTys [proj_0 tup, ...] = tup` for any clean right-nested tuple `tup`. -/
private def proveCleanTupleEta (cleanTys : Array Expr) (tup : Expr) : MetaM Expr := do
  let rec go (tys : List Expr) (cur : Expr) : MetaM Expr := do
    match tys with
    | [] => mkAppM ``unit_eta_val #[cur]
    | [_] => mkEqRefl cur
    | tHead :: rest =>
      let fstVal ← mkAppM ``Prod.fst #[cur]
      let sndVal ← mkAppM ``Prod.snd #[cur]
      let pTail ← go rest sndVal
      let tailTy ← inferType sndVal
      let f2 ← withLocalDeclD `b tailTy fun b => do
        mkLambdaFVars #[b] (← mkAppOptM ``Prod.mk #[some tHead, some tailTy, some fstVal, some b])
      let p2 ← mkCongrArgFast f2 pTail
      let pEta ← mkAppOptM ``prod_eta_pair #[some tHead, some tailTy, some cur]
      mkEqTransFast p2 pEta
  go cleanTys.toList tup

/-- Proves `fullParamIso.toRaw (mkRightProdVal cleanTys [proj_0 (fullParamIso.ofRaw args), ...]) = args`! -/
private def proveFullParamPackToOfUnpack (cleanTys : Array Expr) (fullParamIso : SynthIso) (argsExpr : Expr) :
    MetaM Expr := do
  let cleanTup ←
    if fullParamIso.isRefl then pure argsExpr
    else mkAppOptM ``CarrierIso.ofRaw #[some fullParamIso.cleanTy, some fullParamIso.rawTy, some fullParamIso.isoExpr, some argsExpr]
  let pEta ← proveCleanTupleEta cleanTys cleanTup
  if fullParamIso.isRefl then
    return pEta
  else
    let toRawFn ← mkAppOptM ``CarrierIso.toRaw #[some fullParamIso.cleanTy, some fullParamIso.rawTy, some fullParamIso.isoExpr]
    let pCongr ← mkCongrArgFast toRawFn pEta
    let pToOf ← mkAppOptM ``CarrierIso.toRaw_ofRaw
      #[some fullParamIso.cleanTy, some fullParamIso.rawTy, some fullParamIso.isoExpr, some argsExpr]
    mkEqTransFast pCongr pToOf

end IsoAndSignatureSynthesis

/-! ## Section 3: Self-Recursion Lifting (`CallE` / `mrec`) & `#aeneas_compile_shallow` Elaborator -/

section ShallowCompilerElab

/-- Lifts a normalized `ITree E_base R` expression `e` whose self-recursive calls appear as
    `ITree.tau (g recArg)` into `callEExpr : ITree (RecCallE ⊕ₑ E_base) R` (replacing every
    `ITree.tau (g recArg)` by `recCall () recArg` and ambient calls by `liftRightE`), AND proves:
    `pf : ∀ D, mrec D callEExpr = e[g := mrecFn D ()]`! -/
private partial def liftToCallEAndProveMrec (gFVar : FVarId)
    (cleanArgsTy cleanRetTy recCallEff baseEff fullCallEff : Expr)
    (dVar : Expr) (e : Expr) : MetaM (Expr × Expr) := do
  -- Substituted target expression `eSub` where `g` is replaced by `mrecFn dVar ()`:
  let mrecFnG ← mkAppOptM ``mrecFn
    #[some (mkConst ``Unit),
      some (← withLocalDeclD `u (mkConst ``Unit) fun u => mkLambdaFVars #[u] cleanArgsTy),
      some (← withLocalDeclD `u (mkConst ``Unit) fun u => mkLambdaFVars #[u] cleanRetTy),
      some baseEff, some dVar, some (mkConst ``Unit.unit)]
  let substG (x : Expr) : Expr := x.replaceFVarId gFVar mrecFnG

  let unitTy := mkConst ``Unit
  let argsFam ← withLocalDeclD `u unitTy fun u => mkLambdaFVars #[u] cleanArgsTy
  let retFam ← withLocalDeclD `u unitTy fun u => mkLambdaFVars #[u] cleanRetTy

  -- 0. If `e` does NOT contain `gFVar` at all:
  if !e.containsFVar gFVar then
    -- Still lift `pure`, `liftScalarResult`, `panic`, `ub`, `exitStop` natively so `do`-syntax stays crisp
    -- without unnecessary `liftRightE` wrappers!
    if let some (_, α, v, _) := matchITreePure? e then
      let lifted ← mkITreePure fullCallEff α v
      let pf ← mkAppOptM ``mrec_pure #[some unitTy, some argsFam, some retFam, some baseEff, some α, some dVar, some v]
      return (lifted, mkApp2 (mkConst ``id [Level.zero]) (← mkEq (← mkAppOptM ``mrec #[some unitTy, some argsFam, some retFam, some baseEff, some α, some dVar, some lifted]) e) pf)
    if e.isAppOfArity ``Aeneas.Std.liftScalarResult 4 then
      let args := e.getAppArgs
      let α := args[2]!; let res := args[3]!
      let lifted ← mkAppOptM ``Aeneas.Std.liftScalarResult #[some fullCallEff, none, some α, some res]
      let pf ← mkAppOptM ``mrec_liftScalarResult #[some unitTy, some argsFam, some retFam, some baseEff, some args[1]!, some α, some dVar, some res]
      return (lifted, pf)
    if e.isAppOfArity ``Aeneas.ITree.panic 3 then
      let args := e.getAppArgs
      let α := args[2]!
      let lifted ← mkAppOptM ``Aeneas.ITree.panic #[some fullCallEff, none, some α]
      let pf ← mkAppOptM ``mrec_panic #[some unitTy, some argsFam, some retFam, some baseEff, some args[1]!, some α, some dVar]
      return (lifted, pf)
    if e.isAppOfArity ``Aeneas.ITree.ub 4 then
      let args := e.getAppArgs
      let α := args[2]!; let msg := args[3]!
      let lifted ← mkAppOptM ``Aeneas.ITree.ub #[some fullCallEff, none, some α, some msg]
      let pf ← mkAppOptM ``mrec_ub #[some unitTy, some argsFam, some retFam, some baseEff, some args[1]!, some α, some dVar, some msg]
      return (lifted, pf)
    if e.isAppOfArity ``Aeneas.ITree.exitStop 3 then
      let args := e.getAppArgs
      let α := args[2]!
      let lifted ← mkAppOptM ``Aeneas.ITree.exitStop #[some fullCallEff, none, some α]
      let pf ← mkAppOptM ``mrec_exitStop #[some unitTy, some argsFam, some retFam, some baseEff, some args[1]!, some α, some dVar]
      return (lifted, pf)
    -- General `g`-free ambient tree `e : ITree baseEff R`: wrap in `liftRightE e`!
    let eTy ← whnf (← inferType e)
    let rTy := eTy.appArg!
    let lifted ← mkAppOptM ``liftRightE #[some recCallEff, some baseEff, some rTy, some e]
    let pf ← mkAppOptM ``mrec_liftRightE #[some unitTy, some argsFam, some retFam, some baseEff, some rTy, some dVar, some e]
    return (lifted, pf)

  -- 1. Check `ITree.tau (g recArg)` (exact recursive call event!):
  if e.isAppOfArity ``_root_.ITree.ITree.tau 3 then
    let inner := (e.getAppArgs)[2]!.consumeMData
    if inner.isApp && inner.appFn!.consumeMData == .fvar gFVar && !inner.appArg!.containsFVar gFVar then
      let recArg := inner.appArg!
      let lifted ← mkAppOptM ``recCall
        #[some unitTy, some argsFam, some retFam, some fullCallEff, none, some (mkConst ``Unit.unit), some recArg]
      let pf ← mkAppOptM ``mrec_recCall
        #[some unitTy, some argsFam, some retFam, some baseEff, some dVar, some (mkConst ``Unit.unit), some recArg]
      return (lifted, pf)
    else
      let rTy := (e.getAppArgs)[1]!
      let (innerL, pInner) ← liftToCallEAndProveMrec gFVar cleanArgsTy cleanRetTy recCallEff baseEff fullCallEff dVar inner
      let lifted ← mkAppOptM ``_root_.ITree.ITree.tau #[some fullCallEff, some rTy, some innerL]
      let p1 ← mkAppOptM ``mrec_tau #[some unitTy, some argsFam, some retFam, some baseEff, some rTy, some dVar, some innerL]
      let p2 ← mkAppOptM ``itree_tau_congr #[some baseEff, some rTy, none, some (substG inner), some pInner]
      return (lifted, ← mkEqTransFast p1 p2)

  -- 2. `Bind.bind` / `ITree.bind` (`u >>= k`):
  if let some (_, α, β, u, k) := matchITreeBind? e then
    let (uL, pU) ← liftToCallEAndProveMrec gFVar cleanArgsTy cleanRetTy recCallEff baseEff fullCallEff dVar u
    let bNm := match k with | .lam n _ _ _ => if n.isAnonymous then `x else n | _ => `x
    let (kL, pK) ← withLocalDeclD bNm α fun x => do
      let (kxL, pKx) ← liftToCallEAndProveMrec gFVar cleanArgsTy cleanRetTy recCallEff baseEff fullCallEff dVar (k.beta #[x])
      return (← mkLambdaFVars #[x] kxL, ← mkLambdaFVars #[x] pKx)
    let lifted ← mkITreeBind fullCallEff α β uL kL
    let p1 ← mkAppOptM ``mrec_bind #[some unitTy, some argsFam, some retFam, some baseEff, some α, some β, some dVar, some uL, some kL]
    let p2 ← mkAppOptM ``itree_bind_congr
      #[some baseEff, some α, some β, none, some (substG u), none, some (substG k), some pU, some pK]
    let goalEq ← mkEq
      (← mkAppOptM ``mrec #[some unitTy, some argsFam, some retFam, some baseEff, some β, some dVar, some lifted])
      (substG e)
    return (lifted, mkApp2 (mkConst ``id [Level.zero]) goalEq (← mkEqTransFast p1 p2))

  -- 3. `ite c t f`:
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    let rTy := (← whnf args[0]!).appArg!
    let c := args[1]!; let instDec := args[2]!
    let (tL, pT) ← liftToCallEAndProveMrec gFVar cleanArgsTy cleanRetTy recCallEff baseEff fullCallEff dVar args[3]!
    let (fL, pF) ← liftToCallEAndProveMrec gFVar cleanArgsTy cleanRetTy recCallEff baseEff fullCallEff dVar args[4]!
    let liftedTy ← mkAppM ``_root_.ITree.ITree #[fullCallEff, rTy]
    let lifted := mkApp5 e.getAppFn liftedTy c instDec tL fL
    let p1 ← mkAppOptM ``mrec_ite_dist #[some unitTy, some argsFam, some retFam, some baseEff, some rTy, some dVar, some c, some instDec, some tL, some fL]
    let p2 ← mkAppOptM ``ite_congr_branches #[some args[0]!, some c, some instDec, none, some (substG args[3]!), none, some (substG args[4]!), some pT, some pF]
    return (lifted, ← mkEqTransFast p1 p2)

  -- 4. `dite c t f`:
  if e.isAppOfArity ``dite 5 then
    let args := e.getAppArgs
    let rTy := (← whnf args[0]!).appArg!
    let c := args[1]!; let instDec := args[2]!
    let notC ← mkAppM ``Not #[c]
    let (tL, pT) ← withLocalDeclD `h c fun h => do
      let (tl, pt) ← liftToCallEAndProveMrec gFVar cleanArgsTy cleanRetTy recCallEff baseEff fullCallEff dVar (args[3]!.beta #[h])
      return (← mkLambdaFVars #[h] tl, ← mkLambdaFVars #[h] pt)
    let (fL, pF) ← withLocalDeclD `h notC fun h => do
      let (fl, pf) ← liftToCallEAndProveMrec gFVar cleanArgsTy cleanRetTy recCallEff baseEff fullCallEff dVar (args[4]!.beta #[h])
      return (← mkLambdaFVars #[h] fl, ← mkLambdaFVars #[h] pf)
    let liftedTy ← mkAppM ``_root_.ITree.ITree #[fullCallEff, rTy]
    let lifted := mkApp5 e.getAppFn liftedTy c instDec tL fL
    let p1 ← mkAppOptM ``mrec_dite_dist #[some unitTy, some argsFam, some retFam, some baseEff, some rTy, some dVar, some c, some instDec, some tL, some fL]
    let p2 ← mkAppOptM ``dite_congr_branches #[some args[0]!, some c, some instDec, none, some (substG args[3]!), none, some (substG args[4]!), some pT, some pF]
    return (lifted, ← mkEqTransFast p1 p2)

  -- 5. `Aeneas.ITree.loop step init`:
  if e.isAppOfArity ``Aeneas.ITree.loop 5 then
    let args := e.getAppArgs
    let aTy := args[1]!; let bTy := args[2]!; let step := args[3]!; let init := args[4]!
    let sumTy ← mkAppM ``Sum #[aTy, bTy]
    let (stepL, pStep) ← withLocalDeclD `a aTy fun a => do
      let (sl, ps) ← liftToCallEAndProveMrec gFVar cleanArgsTy cleanRetTy recCallEff baseEff fullCallEff dVar (step.beta #[a])
      return (← mkLambdaFVars #[a] sl, ← mkLambdaFVars #[a] ps)
    let lifted ← mkAppOptM ``Aeneas.ITree.loop #[some fullCallEff, some aTy, some bTy, some stepL, some init]
    let p1 ← mkAppOptM ``mrec_loop #[some unitTy, some argsFam, some retFam, some baseEff, some aTy, some bTy, some dVar, some stepL, some init]
    let mrecStepL ← withLocalDeclD `a aTy fun a => do
      mkLambdaFVars #[a] (← mkAppOptM ``mrec #[some unitTy, some argsFam, some retFam, some baseEff, some sumTy, some dVar, some (stepL.beta #[a])])
    let stepSub := substG step
    let pExt ← mkAppOptM ``funext #[some aTy, none, some mrecStepL, some stepSub, some pStep]
    let loopFn ← withLocalDeclD `s (← inferType stepSub) fun s => do
      mkLambdaFVars #[s] (← mkAppOptM ``Aeneas.ITree.loop #[some baseEff, some aTy, some bTy, some s, some init])
    let p2 ← mkCongrArgFast loopFn pExt
    return (lifted, ← mkEqTransFast p1 p2)

  -- 6. Any `<Ind>.casesOn` (`Bool.casesOn`, `Option.casesOn`, `Prod.casesOn`, user `<Adt>.casesOn`):
  if let .const fnName _ := e.getAppFn then
    if fnName.getString! == "casesOn" then
      let indName := fnName.getPrefix
      let env ← getEnv
      if let some (.inductInfo ival) := env.find? indName then
        let scrutIdx := ival.numParams + 1 + ival.numIndices
        if e.getAppNumArgs == scrutIdx + 1 + ival.ctors.length && ival.numIndices == 0 then
          let eArgs := e.getAppArgs
          let tyParams := eArgs.extract 0 ival.numParams
          let scrut := eArgs[scrutIdx]!
          if !scrut.containsFVar gFVar then
            let eTy ← whnf (← inferType e)
            let rTy := eTy.appArg!
            let liftedTreeTy ← mkAppM ``_root_.ITree.ITree #[fullCallEff, rTy]
            let mut liftedBrs : Array Expr := #[]
            let mut pfBrs : Array Expr := #[]
            for i in [:ival.ctors.length] do
              let ctorName := ival.ctors[i]!
              let some (.ctorInfo cval) := env.find? ctorName
                | throwError "liftToCallEAndProveMrec: missing ctor {ctorName}"
              let minor := eArgs[scrutIdx + 1 + i]!
              let ctorApp := mkAppN (mkConst ctorName (ival.levelParams.map fun _ => Level.zero)) tyParams
              let ctorTy ← inferType ctorApp
              let (brL, brP) ← forallBoundedTelescope ctorTy (some cval.numFields) fun fvars _ => do
                let (armL, armP) ← liftToCallEAndProveMrec gFVar cleanArgsTy cleanRetTy recCallEff baseEff fullCallEff dVar (minor.beta fvars)
                return (← mkLambdaFVars fvars armL, ← mkLambdaFVars fvars armP)
              liftedBrs := liftedBrs.push brL
              pfBrs := pfBrs.push brP
            let scrutTy ← inferType scrut
            let casesValConst := mkConst fnName (Level.succ Level.zero :: ival.levelParams.map fun _ => Level.zero)
            let liftedMotive ← withLocalDeclD `y scrutTy fun y => mkLambdaFVars #[y] liftedTreeTy
            let liftedCases := mkAppN casesValConst (tyParams ++ #[liftedMotive, scrut] ++ liftedBrs)
            let propCasesConst := mkConst fnName (Level.zero :: ival.levelParams.map fun _ => Level.zero)
            let subArgs := eArgs.map substG
            let lhsFn ← withLocalDeclD `y scrutTy fun y => do
              let cy := mkAppN casesValConst (tyParams ++ #[liftedMotive, y] ++ liftedBrs)
              mkLambdaFVars #[y] (← mkAppOptM ``mrec #[some unitTy, some argsFam, some retFam, some baseEff, some rTy, some dVar, some cy])
            let rhsFn ← withLocalDeclD `y scrutTy fun y =>
              mkLambdaFVars #[y] (mkAppN e.getAppFn (subArgs.set! scrutIdx y))
            let propMotive ← withLocalDeclD `y scrutTy fun y => do
              mkLambdaFVars #[y] (← mkEq (lhsFn.beta #[y]) (rhsFn.beta #[y]))
            let pfCases := mkAppN propCasesConst (tyParams ++ #[propMotive, scrut] ++ pfBrs)
            let goalEq ← mkEq
              (← mkAppOptM ``mrec #[some unitTy, some argsFam, some retFam, some baseEff, some rTy, some dVar, some liftedCases])
              (substG e)
            return (liftedCases, mkApp2 (mkConst ``id [Level.zero]) goalEq pfCases)

  throwError "liftToCallEAndProveMrec: unsupported recursive expression shape:\n{e}"

/-- Checks whether `fd` is `extern "C" fn minirust_print(x: u64)`. -/
private def isMinirustPrintDecl (krate : Crate) (fd : FunDecl) : Bool :=
  fd.body.isNone && fd.itemMeta.shortName == "minirust_print" &&
  fd.generics.numTypes == 0 && fd.generics.numConsts == 0 && fd.generics.numTraitClauses == 0 &&
  match inferSigSlots? krate 64 fd with
  | some info =>
    info.isDag &&
    info.sig.inputs == [.scalar (.Integer (.Unsigned .U64))] &&
    info.sig.output == .unit &&
    !info.sig.hasNonStaticMutSignature
  | none => false

/-- Computes whether `fid` transitively calls any function in `targetFids` within `krate`. -/
private def reachesAnyCallee (krate : Crate) (targetFids : List FunDeclId) (fid : FunDeclId) : Bool :=
  let rec go (fuel : Nat) (work visited : List FunDeclId) : Bool :=
    match fuel, work with
    | 0, _ | _, [] => false
    | fuel' + 1, cur :: rest =>
      if targetFids.contains cur then true
      else if visited.contains cur then go fuel' rest visited
      else
        let next :=
          match cccLookupFunDecl? krate cur with
          | some fd =>
            match fd.body with
            | some sb => collectStmtsCallees 64 sb.body.statements
            | none => []
          | none => []
        go fuel' (next ++ rest) (cur :: visited)
  match cccLookupFunDecl? krate fid with
  | some fd =>
    match fd.body with
    | some sb => go (krate.funDecls.size + 8) (collectStmtsCallees 64 sb.body.statements) [fid]
    | none => false
  | none => false

/-- Builds deduplicated sanitized function names `(fid, fnName)` in `order`. -/
private def buildShallowFnNames (krate : Crate) (order : List FunDeclId) : List (FunDeclId × String) := Id.run do
  let mut used : List String := []
  let mut out : List (FunDeclId × String) := []
  for fid in order do
    let base :=
      match cccLookupFunDecl? krate fid with
      | some fd => sanitizeShallowIdent s!"fn_{fid}" fd.itemMeta.shortName
      | none => s!"fn_{fid}"
    let nm := if used.contains base then s!"{base}_{fid}" else base
    used := nm :: used
    out := out ++ [(fid, nm)]
  return out

private def shallowNatListTerm (xs : List Nat) : MacroM Term := do
  let ts : Array Term := (xs.map fun n => (Syntax.mkNumLit (toString n) : Term)).toArray
  ``([$[$ts],*])

/-- Core `#aeneas_compile_shallow` elaborator emitting clean shallow Lean functions, `_poly`
    wrappers, `_model_eq` propositional equality proofs, and transported `_borrowChecks` certificates. -/
def emitCompileShallowCommands (stx : Syntax) (krate : Crate)
    (crateSource : Sum Ident (TSyntax `str))
    (ns : Ident) (opaqueAdts : List TypeDeclId) (safeFunIds? : Option (List FunDeclId))
    (customL1Env? : Option Ident := none) :
    CommandElabM Unit := do
  -- 1. Emit `<Ns>.crate` with `@[cbv_opaque]` `funDecls` + `@[cbv_eval]` per-function lookup theorems:
  let krateConstName ← emitFastNamespaceCrate stx ns krate
  let nsFull := (← getCurrNamespace) ++ ns.getId
  let krateIdent := mkIdentFrom ns krateConstName

  -- If `crateSource` was an existing `Ident`, emit `<Ns>.crate_eq : <Ns>.crate = <origIdent> := rfl`!
  if let .inl origId := crateSource then
    let origFull ← liftTermElabM (Lean.resolveGlobalConstNoOverload origId)
    let eqName := nsFull ++ `crate_eq
    addShallowThm stx eqName []
      (← liftTermElabM (mkEq (mkConst krateConstName) (mkConst origFull)))
      (← liftTermElabM (mkEqRefl (mkConst krateConstName)))

  -- 2. Emit `#aeneas_gen_types <Ns>.crate as <Ns>` + enum `toCarrier_ofCarrier` & `carrierMap_eq` lemmas:
  elabCommand (← `(command| #aeneas_gen_types $krateIdent:ident as $ns:ident))
  emitMissingEnumToOfTheorems stx ns nsFull krate

  -- 3. Identify `minirust_print` foreign declarations (if any) and safe functions in topological order:
  let printFids : List FunDeclId :=
    krate.funDecls.toList.filterMap fun fd? =>
      fd?.bind fun fd => if isMinirustPrintDecl krate fd then some fd.id else none

  let safeFunIds :=
    match safeFunIds? with
    | some ids => ids
    | none => defaultSafeFunIds krate []
  let opaqueFuns :=
    krate.funDecls.toList.filterMap fun fd? =>
      fd?.bind fun fd =>
        if Bool.or (safeFunIds.contains fd.id) (printFids.contains fd.id) then none else some fd.id
  let order := topoSortSafeFuns krate safeFunIds
  let fnNames := buildShallowFnNames krate order

  let opaqueAdtsTerm ← liftMacroM (shallowNatListTerm opaqueAdts)
  let opaqueFunsTerm ← liftMacroM (shallowNatListTerm opaqueFuns)
  let crateTerm : Term := mkIdent `crate
  let adtMapId := mkIdent `crateAdtMap
  let l1EnvId := mkIdent `crateL1Env
  let effId := mkIdent `Eff

  elabCommand (← `(command| namespace $ns:ident))
  try
  match customL1Env? with
  | some customEnvId =>
    elabCommand (← liftMacroM `(command|
      noncomputable def $l1EnvId:ident {$effId:ident : _root_.ITree.Effect.{0}} (fd : MiniRust.LLBC.Reg.FunDecl) :
          Aeneas.Sym.CrateL1Env $effId $crateTerm fd $adtMapId 64 :=
        @$customEnvId $effId fd))
  | none =>
    elabCommand (← liftMacroM `(command|
      noncomputable def $l1EnvId:ident {$effId:ident : _root_.ITree.Effect.{0}} (fd : MiniRust.LLBC.Reg.FunDecl) :
          Aeneas.Sym.CrateL1Env $effId $crateTerm fd $adtMapId 64 :=
        Aeneas.Elab.mkShallowCrateL1Env $crateTerm fd 64))

  let mut extraOpaque : NameHashSet := {}
  -- Keep any user-ADT `toCarrier`/`ofCarrier` transparent, and add shallow callees to `extraOpaque` as they are emitted.
  let mut availEntries : Array (FunDeclId × Bool × Term) := #[] -- `(fid, needsPrintE, CrateCalleeModel term)`
  let mut availPureConsts : Array (FunDeclId × Name × Name × Name) := #[]

  -- 3a. Emit `minirust_print` shallow wrapper & `CrateCalleeModel` if present in `krate`:
  for pfid in printFids do
    let fidLit : Term := Syntax.mkNumLit (toString pfid)
    let pDeclId := mkIdent (Name.mkSimple s!"minirust_print_decl")
    let pDeclEqId := mkIdent (Name.mkSimple s!"minirust_print_decl_eq")
    let pInfoId := mkIdent (Name.mkSimple s!"minirust_print_info")
    let pPolyId := mkIdent (Name.mkSimple s!"minirust_print_poly")
    let hasFastFd := (← getEnv).contains (nsFull ++ Name.mkSimple s!"crate_fd_{pfid}")
    let fastFdId := mkIdent (Name.mkSimple s!"crate_fd_{pfid}")
    if hasFastFd then
      elabCommand (← liftMacroM `(command|
        noncomputable def $pDeclId:ident : MiniRust.LLBC.Reg.FunDecl := $fastFdId))
    else
      elabCommand (← liftMacroM `(command|
        noncomputable def $pDeclId:ident : MiniRust.LLBC.Reg.FunDecl := Aeneas.Elab.cccGetFunDecl $crateTerm $fidLit))
    elabCommand (← liftMacroM `(command|
      theorem $pDeclEqId:ident :
          Aeneas.Elab.cccLookupFunDecl? $crateTerm $fidLit = some $pDeclId := by shallow_cbv))
    elabCommand (← liftMacroM `(command|
      noncomputable def $pInfoId:ident : Aeneas.Sym.InferredSigSlots :=
        (Aeneas.Sym.inferSigSlots? $crateTerm 64 $pDeclId).getD default))
    elabCommand (← liftMacroM `(command|
      noncomputable def $pPolyId:ident {$effId:ident : _root_.ITree.Effect.{0}} [Aeneas.ITree.PrintE -< $effId] :
          Aeneas.Sym.PolyFnITreeModel $effId $crateTerm $pDeclId $adtMapId 64 :=
        Aeneas.Elab.minirustPrintShallowPolyModel $crateTerm $pDeclId $adtMapId $pInfoId
          (by shallow_cbv) (by shallow_cbv) (by shallow_cbv) (by shallow_cbv)))
    let entryTerm ← liftMacroM
      ``(Aeneas.Elab.CrateCalleeModel.mk $fidLit $pDeclId $pDeclEqId (@$pPolyId $effId _))
    availEntries := availEntries.push (pfid, true, entryTerm)

  -- 4. Synthesize, normalize, and emit each safe function in topological order:
  let adtIsos := discoverNamespaceAdtIsos (← getEnv) nsFull krate
  let krateConst := mkConst krateConstName
  let adtMapConst := mkConst (nsFull ++ `crateAdtMap)
  let adtCodecConst := mkConst (nsFull ++ `crateAdtCodec)
  let l1EnvConst := mkConst (nsFull ++ `crateL1Env)

  for (fid, fnName) in fnNames do
    let some fd := cccLookupFunDecl? krate fid
      | throwError "aeneas_compile_shallow: unknown FunDeclId {fid}"
    let isSelfRec : Bool :=
      match fd.body with
      | some sb => (collectStmtsCallees 64 sb.body.statements).contains fid
      | none => false
    let needsPrint : Bool := !printFids.isEmpty && reachesAnyCallee krate printFids fid

    -- Filter `availEntries` to callees compatible with `needsPrint`:
    let usableEntries := availEntries.filter fun (_, pReq, _) => Bool.or (!pReq) needsPrint
    let priorFids : List FunDeclId := (usableEntries.toList.map (·.1)) ++ (if isSelfRec then [fid] else [])
    let spec_fn := mkShallowSymOracleSpec krate fd 64 opaqueFuns priorFids
    let some cert₀ := synthBodyCert? krate fd opaqueAdts 64 spec_fn 8
      | throwError "aeneas_compile_shallow: failed to synthesize SymBodyCert for '{fd.itemMeta.shortName}' (id={fid})"
    let cert : SymBodyCert :=
      match mkInitSymResult? krate fd 64 with
      | some initRes =>
        match prepFinalSymDag? krate opaqueAdts initRes cert₀.preRetState cert₀.prepFuel (fdLocalSymTyHint? krate 64 fd) with
        | some prepRes =>
          match cert₀.stmts.reverse with
          | .retPrep preReorg preRel _ :: restRev =>
            let certPlain : SymBodyCert :=
              { stmts := (SymStmtCert.plain (preReorg ++ prepRes.reorgTrace) preRel prepRes.stateRelTrace :: restRev).reverse
                preRetState := prepRes.endState, prepFuel := 1 }
            if checkBorrowChecksCharon? krate fd opaqueAdts 64 spec_fn certPlain &&
               tebCheckCharonExtractCompat? krate fd opaqueAdts 64 spec_fn certPlain then certPlain else cert₀
          | _ => cert₀
        | none => cert₀
      | none => cert₀

    let fidLit : Term := Syntax.mkNumLit (toString fid)
    let declId := mkIdent (Name.mkSimple (fnName ++ "_decl"))
    let declEqId := mkIdent (Name.mkSimple (fnName ++ "_decl_eq"))
    let fnSpecId := mkIdent (Name.mkSimple (fnName ++ "_spec"))
    let certId := mkIdent (Name.mkSimple (fnName ++ "_cert"))
    let chkId := mkIdent (Name.mkSimple (fnName ++ "_chk"))
    let compId := mkIdent (Name.mkSimple (fnName ++ "_comp"))
    let specsId := mkIdent (Name.mkSimple (fnName ++ "_calleeSpecs"))
    let rawModelId := mkIdent (Name.mkSimple (fnName ++ "_model"))
    let rawBcId := mkIdent (Name.mkSimple (fnName ++ "_rawBorrowChecks"))
    let polyId := mkIdent (Name.mkSimple (fnName ++ "_poly"))
    let modelEqId := mkIdent (Name.mkSimple (fnName ++ "_model_eq"))
    let bcId := mkIdent (Name.mkSimple (fnName ++ "_borrowChecks"))

    let priorFidTerms : Array Term := (priorFids.map fun i => (Syntax.mkNumLit (toString i) : Term)).toArray
    let priorFidsListTerm ← liftMacroM ``([$[$priorFidTerms],*])

    let hasFastFd := (← getEnv).contains (nsFull ++ Name.mkSimple s!"crate_fd_{fid}")
    let fastFdId := mkIdent (Name.mkSimple s!"crate_fd_{fid}")
    if hasFastFd then
      elabCommand (← liftMacroM `(command|
        noncomputable def $declId:ident : MiniRust.LLBC.Reg.FunDecl := $fastFdId))
    else
      elabCommand (← liftMacroM `(command|
        noncomputable def $declId:ident : MiniRust.LLBC.Reg.FunDecl := Aeneas.Elab.cccGetFunDecl $crateTerm $fidLit))
    elabCommand (← liftMacroM `(command|
      theorem $declEqId:ident :
          Aeneas.Elab.cccLookupFunDecl? $crateTerm $fidLit = some $declId := by shallow_cbv))
    elabCommand (← liftMacroM `(command|
      noncomputable def $fnSpecId:ident : Aeneas.Sym.Checker.SymOracleSpec :=
        Aeneas.Elab.mkShallowSymOracleSpec $crateTerm $declId 64 $opaqueFunsTerm $priorFidsListTerm))
    addShallowNoncompDef stx (nsFull ++ certId.getId) []
      (mkConst ``Aeneas.Sym.Checker.SymBodyCert) (toExpr cert)
    elabCommand (← liftMacroM `(command|
      theorem $chkId:ident :
          Aeneas.Sym.Checker.checkBorrowChecksCharon? $crateTerm $declId $opaqueAdtsTerm 64 $fnSpecId $certId = true := by
        shallow_cbv))
    elabCommand (← liftMacroM `(command|
      theorem $compId:ident :
          Aeneas.Elab.tebCheckCharonExtractCompat? $crateTerm $declId $opaqueAdtsTerm 64 $fnSpecId $certId = true := by
        shallow_cbv))

    let declConst := mkConst (nsFull ++ declId.getId)
    let declEqConst := mkConst (nsFull ++ declEqId.getId)
    let fnSpecConst := mkConst (nsFull ++ fnSpecId.getId)
    let certConst := mkConst (nsFull ++ certId.getId)
    let SomeInfo := (inferSigSlots? krate 64 fd).getD default
    let sigInTys := SomeInfo.sig.inputs
    let sigOutTy := SomeInfo.sig.output
    let sigHasMut := SomeInfo.sig.hasNonStaticMutSignature
    let sigRegSlots : List (Bool × List SymTy × List SymTy × List SymTy × List SymTy) :=
      SomeInfo.outlivesDagOrder.map fun ρ =>
        (SomeInfo.sig.nestedInnerRegions.contains ρ,
         pipeInSlotTysAt SomeInfo ρ, pipeOutSlotTysAt SomeInfo ρ,
         mainInSlotTysAt SomeInfo ρ, mainOutSlotTysAt SomeInfo ρ)
    let sigInShort := Name.mkSimple (fnName ++ "_sigInTys")
    let sigOutShort := Name.mkSimple (fnName ++ "_sigOutTy")
    let sigRegShort := Name.mkSimple (fnName ++ "_sigRegSlots")
    let sigOkId := mkIdent (Name.mkSimple (fnName ++ "_sigSlots_ok"))
    addShallowCompDef stx (nsFull ++ sigInShort) [] (toTypeExpr (List SymTy)) (toExpr sigInTys)
    addShallowCompDef stx (nsFull ++ sigOutShort) [] (toTypeExpr SymTy) (toExpr sigOutTy)
    addShallowCompDef stx (nsFull ++ sigRegShort) []
      (toTypeExpr (List (Bool × List SymTy × List SymTy × List SymTy × List SymTy))) (toExpr sigRegSlots)
    let sigInId := mkIdent sigInShort
    let sigOutId := mkIdent sigOutShort
    let sigRegId := mkIdent sigRegShort
    let sigHasMutTerm : Term := mkIdent (if sigHasMut then ``Bool.true else ``Bool.false)
    elabCommand (← liftMacroM `(command|
      theorem $sigOkId:ident :
          Aeneas.Elab.checkConcreteFnSigSlots $crateTerm $declId $sigInId $sigOutId $sigHasMutTerm $sigRegId = true := by
        shallow_cbv))
    let sigInConst := mkConst (nsFull ++ sigInShort)
    let sigOutConst := mkConst (nsFull ++ sigOutShort)
    let sigRegConst := mkConst (nsFull ++ sigRegShort)
    let sigOkConst := mkConst (nsFull ++ sigOkId.getId)

    let synthFullParamAndRetIsos (curOpq : NameHashSet) (effV treeEffE tcE cvE layE dictE : Expr)
        (tyElems : Array Expr) : MetaM (Array SynthIso × SynthIso × SynthIso) := do
      let evalCFn (τE : Expr) : MetaM Expr :=
        mkAppOptM ``evalHiCarrier
          #[some effV, some krateConst, some declConst, some tcE, some cvE,
            some layE, some dictE, some τE, some adtMapConst, some (toExpr (64 : Nat))]
      let inIsos ← sigInTys.toArray.mapM (synthSymTyIso krate adtIsos curOpq tyElems evalCFn)
      let inProdIso ← synthSymTyIso.synthRightProdIso krate adtIsos curOpq tyElems evalCFn sigInTys
      let paramTupleTy ← mkAppOptM ``ParamTuple
        #[some effV, some krateConst, some declConst, some tcE, some cvE,
          some layE, some dictE, some adtMapConst, some (toExpr (64 : Nat))]
      let hParamEq ← mkAppOptM ``concreteParamTuple_eq
        #[some effV, some krateConst, some declConst, some sigInConst, some sigOutConst,
          some (toExpr sigHasMut), some sigRegConst, some sigOkConst,
          some tcE, some cvE, some layE, some dictE, some adtMapConst]
      let fullParamIso ← bridgeIsoWithProof inProdIso paramTupleTy hParamEq
      let retConcreteIso ← synthReturnAndBackIso krate adtIsos curOpq treeEffE tyElems evalCFn SomeInfo
      let retTupleTy ← mkAppOptM ``ReturnAndBackTuple
        #[some effV, some krateConst, some declConst, some tcE, some cvE,
          some layE, some dictE, some adtMapConst, some (toExpr (64 : Nat))]
      let hRetEq ← mkAppOptM ``concreteReturnTuple_eq
        #[some effV, some krateConst, some declConst, some sigInConst, some sigOutConst,
          some (toExpr sigHasMut), some sigRegConst, some sigOkConst,
          some tcE, some cvE, some layE, some dictE, some adtMapConst]
      let fullRetIso ← bridgeIsoWithProof retConcreteIso retTupleTy hRetEq
      return (inIsos, fullParamIso, fullRetIso)

    let unpackParamToCleanArgs (inIsosArr : Array SynthIso) (fullParamIso : SynthIso) (argsE : Expr) :
        MetaM (Array Expr) := do
      let cleanTup ←
        if fullParamIso.isRefl then pure argsE
        else mkAppOptM ``CarrierIso.ofRaw #[some fullParamIso.cleanTy, some fullParamIso.rawTy, some fullParamIso.isoExpr, some argsE]
      let mut out : Array Expr := #[]
      for k in [:inIsosArr.size] do
        out := out.push (← mkRightProdProj cleanTup inIsosArr.size k)
      return out

    let packCleanArgsToParam (inIsosArr : Array SynthIso) (fullParamIso : SynthIso) (cleanVars : Array Expr) :
        MetaM Expr := do
      let cleanPacked ← mkRightProdVal (inIsosArr.map (·.cleanTy)) cleanVars
      if fullParamIso.isRefl then return cleanPacked
      else mkAppOptM ``CarrierIso.toRaw #[some fullParamIso.cleanTy, some fullParamIso.rawTy, some fullParamIso.isoExpr, some cleanPacked]

    let nT := fd.generics.numTypes
    let nC := fd.generics.numConsts
    let argNames := extractCleanArgNames fd SomeInfo.sig.inputs.length
    let shallowFnFull := nsFull ++ Name.mkSimple fnName
    let shallowBodyFull := nsFull ++ Name.mkSimple (fnName ++ "_body")
    let polyFull := nsFull ++ polyId.getId
    let modelEqFull := nsFull ++ modelEqId.getId

    if !isSelfRec then
      -- 4A. Non-recursive function emission:
      let usableTerms := usableEntries.map (·.2.2)
      let priorListTerm ← liftMacroM ``([$[$usableTerms],*])
      if needsPrint then
        elabCommand (← liftMacroM `(command|
          noncomputable def $specsId:ident ($effId:ident : _root_.ITree.Effect.{0}) [Aeneas.ITree.PrintE -< $effId] :
              Aeneas.Sym.CalleeSpecTable $effId $crateTerm $declId $adtMapId 64 :=
            Aeneas.Elab.mkShallowCalleeSpecTable $crateTerm $declId $adtMapId 64 $opaqueFunsTerm
              (fun _ _ => true) (fun {_ _ _ _ _ _} _ _ _ => pure ())
              (fun {_} _ _ => none) $priorListTerm))
        elabCommand (← liftMacroM `(command|
          noncomputable def $rawModelId:ident {$effId:ident : _root_.ITree.Effect.{0}} [Aeneas.ITree.PrintE -< $effId] :
              Aeneas.Sym.PolyFnITreeModel $effId $crateTerm $declId $adtMapId 64 :=
            Aeneas.Elab.canonicalPolyFnITreeModel $crateTerm $declId $adtMapId 64 $opaqueAdtsTerm
              ($specsId $effId) ($l1EnvId $declId) $fnSpecId $certId))
      else
        elabCommand (← liftMacroM `(command|
          noncomputable def $specsId:ident ($effId:ident : _root_.ITree.Effect.{0}) :
              Aeneas.Sym.CalleeSpecTable $effId $crateTerm $declId $adtMapId 64 :=
            Aeneas.Elab.mkShallowCalleeSpecTable $crateTerm $declId $adtMapId 64 $opaqueFunsTerm
              (fun _ _ => true) (fun {_ _ _ _ _ _} _ _ _ => pure ())
              (fun {_} _ _ => none) $priorListTerm))
        elabCommand (← liftMacroM `(command|
          noncomputable def $rawModelId:ident {$effId:ident : _root_.ITree.Effect.{0}} :
              Aeneas.Sym.PolyFnITreeModel $effId $crateTerm $declId $adtMapId 64 :=
            Aeneas.Elab.canonicalPolyFnITreeModel $crateTerm $declId $adtMapId 64 $opaqueAdtsTerm
              ($specsId $effId) ($l1EnvId $declId) $fnSpecId $certId))

      let rawModelConst := mkConst (nsFull ++ rawModelId.getId)

      -- Synthesize clean shallow function, `_clean_eq`, `_poly`, and `_model_eq` inside `MetaM`:
      let curOpaque := extraOpaque
      let (eqTy, eqPf) ← liftTermElabM <| withCurrHeartbeats do
        withLocalDecl `Eff .implicit (mkConst ``_root_.ITree.Effect [Level.zero]) fun effVar => do
          let withOptPrint {α : Type} (k : Array Expr → MetaM α) : MetaM α := do
            if needsPrint then
              let subTy ← mkAppM ``_root_.ITree.Subeffect #[mkConst ``Aeneas.ITree.PrintE, effVar]
              withLocalDecl `instPrint .instImplicit subTy fun instP => k #[effVar, instP]
            else
              k #[effVar]
          withOptPrint fun effBinders => do
            let rec withTyVars (idx : Nat) (acc : Array Expr) (k : Array Expr → MetaM (Expr × Expr)) :
                MetaM (Expr × Expr) := do
              if idx < nT then
                withLocalDecl (Name.mkSimple s!"T_{idx}") .implicit (mkSort (Level.succ Level.zero)) fun tv =>
                  withTyVars (idx + 1) (acc.push tv) k
              else k acc
            withTyVars 0 #[] fun tyVars => do
              let tcTable ← mkFinTyTableExpr tyVars
              let cvTy ← mkArrow (mkApp (mkConst ``Fin) (toExpr nC)) (mkConst ``Int)
              let layTy ← mkArrow (mkApp (mkConst ``Fin) (toExpr nT)) (mkConst ``RustLayout)
              withLocalDeclD `constVals cvTy fun cvVar =>
                withLocalDeclD `layouts layTy fun layVar => do
                  let dictTy ← mkAppOptM ``TraitDictTuple
                    #[some effVar, some krateConst, some declConst, some tcTable, some cvVar, some layVar]
                  withLocalDeclD `dicts dictTy fun dictVar => do
                    let evalCarrierFn (τE : Expr) : MetaM Expr :=
                      mkAppOptM ``evalHiCarrier
                        #[some effVar, some krateConst, some declConst, some tcTable, some cvVar,
                          some layVar, some dictVar, some τE, some adtMapConst, some (toExpr (64 : Nat))]
                    let treeEff ← mkAppM ``_root_.ITree.sumE #[mkConst ``termE, effVar]
                    let (inIsos, fullParamIso, retIso) ←
                      synthFullParamAndRetIsos curOpaque effVar treeEff tcTable cvVar layVar dictVar tyVars

                    let rec withCleanArgs (idx : Nat) (acc : Array Expr)
                        (k : Array Expr → MetaM (Expr × Expr × Expr)) : MetaM (Expr × Expr × Expr) := do
                      if idx < inIsos.size then
                        withLocalDeclD argNames[idx]! inIsos[idx]!.cleanTy fun av =>
                          withCleanArgs (idx + 1) (acc.push av) k
                      else k acc
                    let (fnValInner, fnTyInner, cleanEqForAll) ← withCleanArgs 0 #[] fun cleanArgVars => do
                      let packedRawArgs ← packCleanArgsToParam inIsos fullParamIso cleanArgVars
                      let rawModelHead := mkAppN rawModelConst effBinders
                      let rawCall := mkAppN rawModelHead #[tcTable, cvVar, layVar, dictVar, packedRawArgs]
                      let rawTarget ←
                        if retIso.isRefl then pure rawCall
                        else
                          mkITreeBind treeEff retIso.rawTy retIso.cleanTy rawCall
                            (← withLocalDeclD `r retIso.rawTy fun r => do
                              let cVal ← mkAppOptM ``CarrierIso.ofRaw #[some retIso.cleanTy, some retIso.rawTy, some retIso.isoExpr, some r]
                              mkLambdaFVars #[r] (← mkITreePure treeEff retIso.cleanTy cVal))
                      -- Build `ctxExpr` for loop projection (`PolyTyCtx.mk`):
                      let adtCodecApp ← mkAppOptM ``mkCrateAdtCodec
                        #[some effVar, some krateConst, some (toExpr (16 : Nat)), some declConst,
                          some tcTable, some cvVar, some layVar, some dictVar]
                      let copyOracleApp ← mkAppOptM ``CrateL1Env.copyOracleOf
                        #[some effVar, some krateConst, some declConst, some adtMapConst, some (toExpr (64 : Nat)),
                          some (mkApp2 l1EnvConst effVar declConst),
                          some tcTable, some cvVar, some layVar, some dictVar]
                      let ctxExpr ← mkAppOptM ``PolyTyCtx.mk
                        #[some effVar, some krateConst, some declConst, some tcTable, some cvVar, some layVar,
                          some dictVar, some adtMapConst, some (toExpr (64 : Nat)), some (toExpr (64 : Nat)),
                          some adtCodecApp, some copyOracleApp]
                      let _ := adtCodecConst
                      let isoListFn (tys : List SymTy) : MetaM (Expr × Expr × Expr) := do
                        let si ← synthSymTyIso.synthRightProdIso krate adtIsos curOpaque tyVars evalCarrierFn tys
                        return (si.cleanTy, si.rawTy, si.isoExpr)
                      let (cleanBody, pfClean) ←
                        normalizeCharonFn krate fd cert treeEff (some ctxExpr) curOpaque adtIsos rawTarget (some isoListFn)
                      let mut extraGenVars : Array Expr := #[]
                      if cleanBody.containsFVar cvVar.fvarId! then extraGenVars := extraGenVars.push cvVar
                      if cleanBody.containsFVar layVar.fvarId! then extraGenVars := extraGenVars.push layVar
                      if cleanBody.containsFVar dictVar.fvarId! then extraGenVars := extraGenVars.push dictVar
                      let userVars := effBinders ++ tyVars ++ extraGenVars ++ cleanArgVars
                      let fnValE ← mkLambdaFVars userVars cleanBody
                      let fnTyE ← inferType fnValE
                      let pfAll ← mkLambdaFVars (effBinders ++ tyVars ++ #[cvVar, layVar, dictVar] ++ cleanArgVars) pfClean
                      return (fnValE, fnTyE, pfAll)

                    let expectedBaseArity := effBinders.size + nT + inIsos.size
                    let actualArity ← forallTelescope fnTyInner fun fvs _ => pure fvs.size
                    if actualArity != expectedBaseArity then
                      throwError "aeneas_compile_shallow: unexpected auxiliary layout/dict dependency in '{fnName}':\n{fnValInner}"
                    -- Register `<Ns>.<fn_name>` in the kernel environment BEFORE building `<fn>_poly` & `<fn>_model_eq`!
                    addShallowNoncompDefM stx shallowFnFull [] fnTyInner fnValInner

                    -- Now construct `<fn>_poly` and `<fn>_model_eq` over arbitrary `(tc, cv, lay, dicts, args)`!
                    let tcGenTy ← mkArrow (mkApp (mkConst ``Fin) (toExpr nT)) (mkSort (Level.succ Level.zero))
                    let (eqTyE, eqPfE) ←
                      withLocalDeclD `tc tcGenTy fun tcVar =>
                        withLocalDeclD `cv cvTy fun cvVar2 =>
                          withLocalDeclD `lay layTy fun layVar2 => do
                            let dictTy2 ← mkAppOptM ``TraitDictTuple
                              #[some effVar, some krateConst, some declConst, some tcVar, some cvVar2, some layVar2]
                            withLocalDeclD `dicts2 dictTy2 fun dictVar2 => do
                              let paramTupleTy ← mkAppOptM ``ParamTuple
                                #[some effVar, some krateConst, some declConst, some tcVar, some cvVar2,
                                  some layVar2, some dictVar2, some adtMapConst, some (toExpr (64 : Nat))]
                              withLocalDeclD `args paramTupleTy fun argsVar => do
                                let mut tcElems : Array Expr := #[]
                                for idx in [:nT] do
                                  let ltPf ← mkDecideProof (← mkAppM ``LT.lt #[toExpr idx, toExpr nT])
                                  let finIdx ← mkAppOptM ``Fin.mk #[some (toExpr nT), some (toExpr idx), some ltPf]
                                  tcElems := tcElems.push (mkApp tcVar finIdx)
                                let (inIsos2, fullParamIso2, retIso2) ←
                                  synthFullParamAndRetIsos curOpaque effVar treeEff tcVar cvVar2 layVar2 dictVar2 tcElems
                                let cleanCallArgs ← unpackParamToCleanArgs inIsos2 fullParamIso2 argsVar
                                let shallowConstApp := mkAppN (mkConst shallowFnFull) (effBinders ++ tcElems ++ cleanCallArgs)
                                let polyBody ←
                                  if retIso2.isRefl then pure shallowConstApp
                                  else
                                    mkITreeBind treeEff retIso2.cleanTy retIso2.rawTy shallowConstApp
                                      (← withLocalDeclD `c retIso2.cleanTy fun c => do
                                        let rVal ← mkAppOptM ``CarrierIso.toRaw #[some retIso2.cleanTy, some retIso2.rawTy, some retIso2.isoExpr, some c]
                                        mkLambdaFVars #[c] (← mkITreePure treeEff retIso2.rawTy rVal))
                                let polyLam ← mkLambdaFVars (effBinders ++ #[tcVar, cvVar2, layVar2, dictVar2, argsVar]) polyBody
                                let polyFullTy ← mkForallFVars effBinders
                                  (← mkAppOptM ``PolyFnITreeModel
                                    #[some effVar, some krateConst, some declConst, some adtMapConst, some (toExpr (64 : Nat))])
                                -- Register `<Ns>.<fn_name>_poly` BEFORE referencing `mkConst polyFull` in `<fn>_model_eq`!
                                addShallowNoncompDefM stx polyFull [] polyFullTy polyLam

                                -- Unified `nT >= 0` pointwise proof via `mkFinTyTableEtaProof nT tcVar`:
                                let tcTable2 ← mkFinTyTableExpr tcElems
                                let pTcEta ← mkFinTyTableEtaProof nT tcVar
                                let motiveTc ← withLocalDeclD `tc' tcGenTy fun tc' => do
                                  let dTy' ← mkAppOptM ``TraitDictTuple
                                    #[some effVar, some krateConst, some declConst, some tc', some cvVar2, some layVar2]
                                  let propBody ← withLocalDeclD `d' dTy' fun d' => do
                                    let pt' ← mkAppOptM ``ParamTuple
                                      #[some effVar, some krateConst, some declConst, some tc', some cvVar2,
                                        some layVar2, some d', some adtMapConst, some (toExpr (64 : Nat))]
                                    withLocalDeclD `a' pt' fun a' => do
                                      let lhs' := mkAppN (mkAppN rawModelConst effBinders) #[tc', cvVar2, layVar2, d', a']
                                      let mut tcE' : Array Expr := #[]
                                      for idx in [:nT] do
                                        let ltPf ← mkDecideProof (← mkAppM ``LT.lt #[toExpr idx, toExpr nT])
                                        let finIdx ← mkAppOptM ``Fin.mk #[some (toExpr nT), some (toExpr idx), some ltPf]
                                        tcE' := tcE'.push (mkApp tc' finIdx)
                                      let (inIsos', fullParamIso', retIso') ←
                                        synthFullParamAndRetIsos curOpaque effVar treeEff tc' cvVar2 layVar2 d' tcE'
                                      let cArgs' ← unpackParamToCleanArgs inIsos' fullParamIso' a'
                                      let sCall' := mkAppN (mkConst shallowFnFull) (effBinders ++ tcE' ++ cArgs')
                                      let rhs' ←
                                        if retIso'.isRefl then pure sCall'
                                        else
                                          mkITreeBind treeEff retIso'.cleanTy retIso'.rawTy sCall'
                                            (← withLocalDeclD `c retIso'.cleanTy fun c => do
                                              let rVal ← mkAppOptM ``CarrierIso.toRaw #[some retIso'.cleanTy, some retIso'.rawTy, some retIso'.isoExpr, some c]
                                              mkLambdaFVars #[c] (← mkITreePure treeEff retIso'.rawTy rVal))
                                      mkForallFVars #[d', a'] (← mkEq lhs' rhs')
                                  mkLambdaFVars #[tc'] propBody
                                let baseProof ← do
                                  let dTy0 ← mkAppOptM ``TraitDictTuple
                                    #[some effVar, some krateConst, some declConst, some tcTable2, some cvVar2, some layVar2]
                                  withLocalDeclD `d0 dTy0 fun d0 => do
                                    let pt0 ← mkAppOptM ``ParamTuple
                                      #[some effVar, some krateConst, some declConst, some tcTable2, some cvVar2,
                                        some layVar2, some d0, some adtMapConst, some (toExpr (64 : Nat))]
                                    withLocalDeclD `a0 pt0 fun a0 => do
                                      let (inIsos0, fullParamIso0, retIso0) ←
                                        synthFullParamAndRetIsos curOpaque effVar treeEff tcTable2 cvVar2 layVar2 d0 tcElems
                                      let cArgs0 ← unpackParamToCleanArgs inIsos0 fullParamIso0 a0
                                      let pCleanInst := cleanEqForAll.beta (effBinders ++ tcElems ++ #[cvVar2, layVar2, d0] ++ cArgs0)
                                      let pPack ← proveFullParamPackToOfUnpack (inIsos0.map (·.cleanTy)) fullParamIso0 a0
                                      let rawCallFn ← withLocalDeclD `z pt0 fun z => do
                                        let rc := mkAppN (mkAppN rawModelConst effBinders) #[tcTable2, cvVar2, layVar2, d0, z]
                                        if retIso0.isRefl then mkLambdaFVars #[z] rc
                                        else
                                          let bd ← mkITreeBind treeEff retIso0.rawTy retIso0.cleanTy rc
                                            (← withLocalDeclD `r retIso0.rawTy fun r => do
                                              let cVal ← mkAppOptM ``CarrierIso.ofRaw #[some retIso0.cleanTy, some retIso0.rawTy, some retIso0.isoExpr, some r]
                                              mkLambdaFVars #[r] (← mkITreePure treeEff retIso0.cleanTy cVal))
                                          mkLambdaFVars #[z] bd
                                      let pArgCongr ← mkCongrArgFast rawCallFn (← mkEqSymm pPack)
                                      let pTargetEq ← mkEqTransFast pArgCongr pCleanInst
                                      let sCall0 := mkAppN (mkConst shallowFnFull) (effBinders ++ tcElems ++ cArgs0)
                                      let pFinal0 ←
                                        if retIso0.isRefl then
                                          let goal0 ← mkEq (mkAppN (mkAppN rawModelConst effBinders) #[tcTable2, cvVar2, layVar2, d0, a0]) sCall0
                                          pure (mkApp2 (mkConst ``id [Level.zero]) goal0 pTargetEq)
                                        else
                                          mkAppOptM ``itree_iso_eq_of_ofRaw_eq
                                            #[some treeEff, some retIso0.cleanTy, some retIso0.rawTy, some retIso0.isoExpr,
                                              some (mkAppN (mkAppN rawModelConst effBinders) #[tcTable2, cvVar2, layVar2, d0, a0]),
                                              some sCall0, some pTargetEq]
                                      mkLambdaFVars #[d0, a0] pFinal0
                                let pSub ← mkEqNDRec motiveTc baseProof pTcEta
                                let pPointwise := mkApp2 pSub dictVar2 argsVar

                                -- Apply 5-level `funext` (`tc`, `cv`, `lay`, `dicts`, `args`) to obtain `@<fn>_model Eff = @<fn>_poly Eff`!
                                let lhsHead := mkAppN rawModelConst effBinders
                                let rhsHead := mkAppN (mkConst polyFull) effBinders
                                let pArgs ← mkLambdaFVars #[argsVar] pPointwise
                                let pE5 ← mkAppOptM ``funext #[some paramTupleTy, none,
                                  some (mkApp4 lhsHead tcVar cvVar2 layVar2 dictVar2),
                                  some (mkApp4 rhsHead tcVar cvVar2 layVar2 dictVar2), some pArgs]
                                let pDicts ← mkLambdaFVars #[dictVar2] pE5
                                let pE4 ← mkAppOptM ``funext #[some dictTy2, none,
                                  some (mkApp3 lhsHead tcVar cvVar2 layVar2),
                                  some (mkApp3 rhsHead tcVar cvVar2 layVar2), some pDicts]
                                let pLay ← mkLambdaFVars #[layVar2] pE4
                                let pE3 ← mkAppOptM ``funext #[some layTy, none,
                                  some (mkApp2 lhsHead tcVar cvVar2),
                                  some (mkApp2 rhsHead tcVar cvVar2), some pLay]
                                let pCv ← mkLambdaFVars #[cvVar2] pE3
                                let pE2 ← mkAppOptM ``funext #[some cvTy, none,
                                  some (mkApp lhsHead tcVar),
                                  some (mkApp rhsHead tcVar), some pCv]
                                let pTc ← mkLambdaFVars #[tcVar] pE2
                                let pE1 ← mkAppOptM ``funext #[some tcGenTy, none,
                                  some lhsHead, some rhsHead, some pTc]
                                let eqFullTy ← mkForallFVars effBinders (← mkEq lhsHead rhsHead)
                                let eqFullPf ← mkLambdaFVars effBinders pE1
                                return (eqFullTy, eqFullPf)

                    return (eqTyE, eqPfE)

      extraOpaque := extraOpaque.insert shallowFnFull
      addShallowThm stx modelEqFull [] eqTy eqPf

      let usableTermsForMatch := usableEntries.map (·.2.2)
      let priorListForMatch ← liftMacroM ``([$[$usableTermsForMatch],*])
      if needsPrint then
        elabCommand (← liftMacroM `(command|
          noncomputable def $rawBcId:ident ($effId:ident : _root_.ITree.Effect.{0}) [Aeneas.ITree.PrintE -< $effId] :
              Aeneas.Sym.BorrowChecksCharonGen $crateTerm $declId $adtMapId 64
                (@$rawModelId $effId _) $opaqueAdtsTerm ($specsId $effId) ($l1EnvId $declId) :=
            Aeneas.Elab.mkCanonicalBorrowChecksCharonGen
              (Aeneas.Elab.mkShallowCalleeSpecTable_matches (fun {_ _ _ _ _ _} _ => rfl) $priorListForMatch)
              $chkId $compId
              (fun _ _ _ _ _ _ => Aeneas.Sym.StaticGlobalSig.empty_valid _ _)))
        elabCommand (← liftMacroM `(command|
          noncomputable def $bcId:ident ($effId:ident : _root_.ITree.Effect.{0}) [Aeneas.ITree.PrintE -< $effId] :
              Aeneas.Sym.BorrowChecksCharonGen $crateTerm $declId $adtMapId 64
                (@$polyId $effId _) $opaqueAdtsTerm ($specsId $effId) ($l1EnvId $declId) :=
            Aeneas.Elab.BorrowChecksCharonGen.of_fn_eq ($rawBcId $effId) (@$modelEqId $effId _)))
        let entryTerm ← liftMacroM
          ``(Aeneas.Elab.CrateCalleeModel.mk $fidLit $declId $declEqId (@$polyId $effId _))
        availEntries := availEntries.push (fid, true, entryTerm)
      else
        elabCommand (← liftMacroM `(command|
          noncomputable def $rawBcId:ident ($effId:ident : _root_.ITree.Effect.{0}) :
              Aeneas.Sym.BorrowChecksCharonGen $crateTerm $declId $adtMapId 64
                (@$rawModelId $effId) $opaqueAdtsTerm ($specsId $effId) ($l1EnvId $declId) :=
            Aeneas.Elab.mkCanonicalBorrowChecksCharonGen
              (Aeneas.Elab.mkShallowCalleeSpecTable_matches (fun {_ _ _ _ _ _} _ => rfl) $priorListForMatch)
              $chkId $compId
              (fun _ _ _ _ _ _ => Aeneas.Sym.StaticGlobalSig.empty_valid _ _)))
        elabCommand (← liftMacroM `(command|
          noncomputable def $bcId:ident ($effId:ident : _root_.ITree.Effect.{0}) :
              Aeneas.Sym.BorrowChecksCharonGen $crateTerm $declId $adtMapId 64
                (@$polyId $effId) $opaqueAdtsTerm ($specsId $effId) ($l1EnvId $declId) :=
            Aeneas.Elab.BorrowChecksCharonGen.of_fn_eq ($rawBcId $effId) (@$modelEqId $effId)))
        let entryTerm ← liftMacroM
          ``(Aeneas.Elab.CrateCalleeModel.mk $fidLit $declId $declEqId (@$polyId $effId))
        availEntries := availEntries.push (fid, false, entryTerm)
        availPureConsts := availPureConsts.push (fid, nsFull ++ declId.getId, nsFull ++ declEqId.getId, polyFull)

    else
      -- 4B. Self-recursive monomorphic function emission via `.tau`-guarded `mrecFn` (`CallE`)!
      if Bool.or (nT > 0) (Bool.or (nC > 0) needsPrint) then
        throwError "aeneas_compile_shallow: self-recursive mrec currently expects monomorphic pure signature for '{fnName}'"
      let curOpaque := extraOpaque
      let curPureConsts := availPureConsts

      let (eqTy, eqPf) ←
        liftTermElabM <| withCurrHeartbeats <| show MetaM _ from do
          withLocalDecl `Eff .implicit (mkConst ``_root_.ITree.Effect [Level.zero]) fun effVar => do
            let tcTable := mkConst ``finTyNil
            let cvTy ← mkArrow (mkApp (mkConst ``Fin) (toExpr (0 : Nat))) (mkConst ``Int)
            let layTy ← mkArrow (mkApp (mkConst ``Fin) (toExpr (0 : Nat))) (mkConst ``RustLayout)
            let treeEff ← mkAppM ``_root_.ITree.sumE #[mkConst ``termE, effVar]

            -- Compute clean argument & return types (independent of `cv0`, `lay0`, `d0`):
            let (inCleanTys, cleanArgsTupleTy, cleanRetTy) ←
              withLocalDeclD `cv0 cvTy fun cv0 =>
                withLocalDeclD `lay0 layTy fun lay0 => do
                  let dTy0 ← mkAppOptM ``TraitDictTuple
                    #[some effVar, some krateConst, some declConst, some tcTable, some cv0, some lay0]
                  withLocalDeclD `d0 dTy0 fun d0 => do
                    let (ins, fpIso, rIso) ← synthFullParamAndRetIsos curOpaque effVar treeEff tcTable cv0 lay0 d0 #[]
                    return (ins.map (·.cleanTy), fpIso.cleanTy, rIso.cleanTy)

            let unitTy := mkConst ``Unit
            let argsFam ← withLocalDeclD `u unitTy fun u => mkLambdaFVars #[u] cleanArgsTupleTy
            let retFam ← withLocalDeclD `u unitTy fun u => mkLambdaFVars #[u] cleanRetTy
            let recCallEff ← mkAppOptM ``CallE #[some unitTy, some argsFam, some retFam]
            let fullCallEff ← mkAppM ``_root_.ITree.sumE #[recCallEff, treeEff]

            -- Build `polyOfG (g : CleanArgsTuple → ITree treeEff CleanRet) : PolyFnITreeModel Eff crate decl crateAdtMap 64`:
            let gTy ← mkArrow cleanArgsTupleTy (← mkAppM ``_root_.ITree.ITree #[treeEff, cleanRetTy])
            let mkPolyOfG (gExpr : Expr) : MetaM Expr := do
              let tcGenTy ← mkArrow (mkApp (mkConst ``Fin) (toExpr (0 : Nat))) (mkSort (Level.succ Level.zero))
              withLocalDeclD `tc tcGenTy fun tcV =>
                withLocalDeclD `cv cvTy fun cvV =>
                  withLocalDeclD `lay layTy fun layV => do
                    let dTyV ← mkAppOptM ``TraitDictTuple
                      #[some effVar, some krateConst, some declConst, some tcV, some cvV, some layV]
                    withLocalDeclD `d dTyV fun dV => do
                      let (inIsosV, fullParamIsoV, retIsoV) ←
                        synthFullParamAndRetIsos curOpaque effVar treeEff tcV cvV layV dV #[]
                      withLocalDeclD `args fullParamIsoV.rawTy fun argsV => do
                        let cElems ← unpackParamToCleanArgs inIsosV fullParamIsoV argsV
                        let cTup ← mkRightProdVal inCleanTys cElems
                        let callG := mkApp gExpr cTup
                        let bodyG ←
                          if retIsoV.isRefl then pure callG
                          else
                            mkITreeBind treeEff retIsoV.cleanTy retIsoV.rawTy callG
                              (← withLocalDeclD `c retIsoV.cleanTy fun c => do
                                let rVal ← mkAppOptM ``CarrierIso.toRaw #[some retIsoV.cleanTy, some retIsoV.rawTy, some retIsoV.isoExpr, some c]
                                mkLambdaFVars #[c] (← mkITreePure treeEff retIsoV.rawTy rVal))
                        mkLambdaFVars #[tcV, cvV, layV, dV, argsV] bodyG

            let mkSpecsWithPoly (polyModelE : Expr) : MetaM Expr := do
              let tauPoly ← mkAppOptM ``tauWrapPolyModel
                #[some effVar, some krateConst, some declConst, some adtMapConst, some (toExpr (64 : Nat)), some polyModelE]
              let selfEntry ← mkAppOptM ``CrateCalleeModel.mk
                #[some effVar, some krateConst, some adtMapConst, some (toExpr (64 : Nat)),
                  some (toExpr fid), some declConst, some declEqConst, some tauPoly]
              let entryTy ← mkAppOptM ``CrateCalleeModel
                #[some effVar, some krateConst, some adtMapConst, some (toExpr (64 : Nat))]
              let mut allElems : Array Expr := #[]
              for (cFid, cDeclN, cDeclEqN, cPolyN) in curPureConsts do
                let ce ← mkAppOptM ``CrateCalleeModel.mk
                  #[some effVar, some krateConst, some adtMapConst, some (toExpr (64 : Nat)),
                    some (toExpr cFid), some (mkConst cDeclN), some (mkConst cDeclEqN),
                    some (mkApp (mkConst cPolyN) effVar)]
                allElems := allElems.push ce
              allElems := allElems.push selfEntry
              let fullList ← mkListLit entryTy allElems.toList
              mkAppOptM ``mkSimpleCalleeSpecTable
                #[some effVar, some krateConst, some declConst, some adtMapConst,
                  some (toExpr opaqueFuns), some fullList]

            -- Normalize with symbolic `gVar : CleanArgsTuple → ITree treeEff CleanRet`!
            let (callEBodyLam, pfMrecByD, pfNormByG) ←
              withLocalDeclD `g gTy fun gVar => do
                let gPoly ← mkPolyOfG gVar
                let specsG ← mkSpecsWithPoly gPoly
                let rawModG ← mkAppOptM ``canonicalPolyFnITreeModel
                  #[some effVar, some krateConst, some declConst, some adtMapConst, some (toExpr (64 : Nat)),
                    some (toExpr opaqueAdts), some specsG, some (mkApp2 l1EnvConst effVar declConst),
                    some fnSpecConst, some certConst]
                withLocalDeclD `cv cvTy fun cvVar =>
                  withLocalDeclD `lay layTy fun layVar => do
                    let dictTy ← mkAppOptM ``TraitDictTuple
                      #[some effVar, some krateConst, some declConst, some tcTable, some cvVar, some layVar]
                    withLocalDeclD `dicts dictTy fun dictVar => do
                      let (inIsosRec, fullParamIsoRec, retIsoRec) ←
                        synthFullParamAndRetIsos curOpaque effVar treeEff tcTable cvVar layVar dictVar #[]
                      let rec withRecCleanArgs (idx : Nat) (acc : Array Expr)
                          (k : Array Expr → MetaM (Expr × Expr × Expr)) : MetaM (Expr × Expr × Expr) := do
                        if idx < inCleanTys.size then
                          withLocalDeclD argNames[idx]! inCleanTys[idx]! fun av =>
                            withRecCleanArgs (idx + 1) (acc.push av) k
                        else k acc
                      withRecCleanArgs 0 #[] fun cleanArgVars => do
                        let packedRawArgs ← packCleanArgsToParam inIsosRec fullParamIsoRec cleanArgVars
                        let rawCall := mkAppN rawModG #[tcTable, cvVar, layVar, dictVar, packedRawArgs]
                        let rawTarget ←
                          if retIsoRec.isRefl then pure rawCall
                          else
                            mkITreeBind treeEff retIsoRec.rawTy retIsoRec.cleanTy rawCall
                              (← withLocalDeclD `r retIsoRec.rawTy fun r => do
                                let cVal ← mkAppOptM ``CarrierIso.ofRaw #[some retIsoRec.cleanTy, some retIsoRec.rawTy, some retIsoRec.isoExpr, some r]
                                mkLambdaFVars #[r] (← mkITreePure treeEff retIsoRec.cleanTy cVal))
                        let adtCodecApp ← mkAppOptM ``mkCrateAdtCodec
                          #[some effVar, some krateConst, some (toExpr (16 : Nat)), some declConst,
                            some tcTable, some cvVar, some layVar, some dictVar]
                        let copyOracleApp ← mkAppOptM ``CrateL1Env.copyOracleOf
                          #[some effVar, some krateConst, some declConst, some adtMapConst, some (toExpr (64 : Nat)),
                            some (mkApp2 l1EnvConst effVar declConst),
                            some tcTable, some cvVar, some layVar, some dictVar]
                        let ctxExpr ← mkAppOptM ``PolyTyCtx.mk
                          #[some effVar, some krateConst, some declConst, some tcTable, some cvVar, some layVar,
                            some dictVar, some adtMapConst, some (toExpr (64 : Nat)), some (toExpr (64 : Nat)),
                            some adtCodecApp, some copyOracleApp]
                        let evalCarrierRec (τE : Expr) : MetaM Expr :=
                          mkAppOptM ``evalHiCarrier
                            #[some effVar, some krateConst, some declConst, some tcTable, some cvVar,
                              some layVar, some dictVar, some τE, some adtMapConst, some (toExpr (64 : Nat))]
                        let isoListRecFn (tys : List SymTy) : MetaM (Expr × Expr × Expr) := do
                          let si ← synthSymTyIso.synthRightProdIso krate adtIsos curOpaque #[] evalCarrierRec tys
                          return (si.cleanTy, si.rawTy, si.isoExpr)
                        let (phiBody, pfPhi) ←
                          normalizeCharonFn krate fd cert treeEff (some ctxExpr) curOpaque adtIsos rawTarget (some isoListRecFn)
                        if Bool.or (phiBody.containsFVar cvVar.fvarId!)
                             (Bool.or (phiBody.containsFVar layVar.fvarId!) (phiBody.containsFVar dictVar.fvarId!)) then
                          throwError "aeneas_compile_shallow: unexpected auxiliary layout/dict dependency in recursive '{fnName}':\n{phiBody}"
                        let dCod ← mkArrow cleanArgsTupleTy (← mkAppM ``_root_.ITree.ITree #[fullCallEff, cleanRetTy])
                        let dTy := Lean.mkForall `fn .default unitTy dCod
                        let (liftedBody, pfMrecD) ← withLocalDeclD `D dTy fun dVar => do
                          let (lb, pm) ← liftToCallEAndProveMrec gVar.fvarId! cleanArgsTupleTy cleanRetTy
                            recCallEff treeEff fullCallEff dVar phiBody
                          return (lb, ← mkLambdaFVars (#[dVar] ++ cleanArgVars) pm)
                        let bodyLam ← mkLambdaFVars cleanArgVars liftedBody
                        let pfPhiLam ← mkLambdaFVars (#[gVar, cvVar, layVar, dictVar] ++ cleanArgVars) pfPhi
                        return (bodyLam, pfMrecD, pfPhiLam)

            -- Construct `<fn>_body` (`{Eff} → (x_0 : CleanIn_0) → ... → ITree (RecCallE ⊕ₑ (termE ⊕ₑ Eff)) CleanRet`):
            let fullBodyVal ← mkLambdaFVars #[effVar] callEBodyLam
            let fullBodyTy ← inferType fullBodyVal
            addShallowNoncompDefM stx shallowBodyFull [] fullBodyTy fullBodyVal

            -- Uncurried `D_self : (u : Unit) → CleanArgsTuple → ITree fullCallEff CleanRet`:
            let dSelfExpr ← withLocalDeclD `_u unitTy fun u =>
              withLocalDeclD `tup cleanArgsTupleTy fun tup => do
                let mut projs : Array Expr := #[]
                for k in [:inCleanTys.size] do
                  projs := projs.push (← mkRightProdProj tup inCleanTys.size k)
                let bodyCall := mkAppN (mkApp (mkConst shallowBodyFull) effVar) projs
                mkLambdaFVars #[u, tup] bodyCall

            -- Construct `<fn>` (`{Eff} → (x_0 : CleanIn_0) → ... → ITree (termE ⊕ₑ Eff) CleanRet`):
            let rec buildCurriedFn (idx : Nat) (acc : Array Expr) : MetaM Expr := do
              if idx < inCleanTys.size then
                withLocalDeclD argNames[idx]! inCleanTys[idx]! fun av => do
                  let b ← buildCurriedFn (idx + 1) (acc.push av)
                  mkLambdaFVars #[av] b
              else
                let cTup ← mkRightProdVal inCleanTys acc
                mkAppOptM ``mrecFn
                  #[some unitTy, some argsFam, some retFam, some treeEff,
                    some dSelfExpr, some (mkConst ``Unit.unit), some cTup]
            let fnValCurried ← buildCurriedFn 0 #[]
            let fullFnVal ← mkLambdaFVars #[effVar] fnValCurried
            let fullFnTy ← inferType fullFnVal
            addShallowNoncompDefM stx shallowFnFull [] fullFnTy fullFnVal

            let mrecFnSelf ← mkAppOptM ``mrecFn
              #[some unitTy, some argsFam, some retFam, some treeEff,
                some dSelfExpr, some (mkConst ``Unit.unit)]
            let polyDirectAtEff ← do
              let tcGenTy ← mkArrow (mkApp (mkConst ``Fin) (toExpr (0 : Nat))) (mkSort (Level.succ Level.zero))
              withLocalDeclD `tc tcGenTy fun tcV =>
                withLocalDeclD `cv cvTy fun cvV =>
                  withLocalDeclD `lay layTy fun layV => do
                    let dTyV ← mkAppOptM ``TraitDictTuple
                      #[some effVar, some krateConst, some declConst, some tcV, some cvV, some layV]
                    withLocalDeclD `d dTyV fun dV => do
                      let (inIsosV, fullParamIsoV, retIsoV) ←
                        synthFullParamAndRetIsos curOpaque effVar treeEff tcV cvV layV dV #[]
                      withLocalDeclD `args fullParamIsoV.rawTy fun argsV => do
                        let cElems ← unpackParamToCleanArgs inIsosV fullParamIsoV argsV
                        let callFn := mkAppN (mkApp (mkConst shallowFnFull) effVar) cElems
                        let bodyFn ←
                          if retIsoV.isRefl then pure callFn
                          else
                            mkITreeBind treeEff retIsoV.cleanTy retIsoV.rawTy callFn
                              (← withLocalDeclD `c retIsoV.cleanTy fun c => do
                                let rVal ← mkAppOptM ``CarrierIso.toRaw #[some retIsoV.cleanTy, some retIsoV.rawTy, some retIsoV.isoExpr, some c]
                                mkLambdaFVars #[c] (← mkITreePure treeEff retIsoV.rawTy rVal))
                        mkLambdaFVars #[tcV, cvV, layV, dV, argsV] bodyFn
            let fullPolyVal ← mkLambdaFVars #[effVar] polyDirectAtEff
            let fullPolyTy ← mkForallFVars #[effVar]
              (← mkAppOptM ``PolyFnITreeModel
                #[some effVar, some krateConst, some declConst, some adtMapConst, some (toExpr (64 : Nat))])
            addShallowNoncompDefM stx polyFull [] fullPolyTy fullPolyVal

            let polyConstApp := mkApp (mkConst polyFull) effVar
            let specsAtEff ← mkSpecsWithPoly polyConstApp
            let specsLamImpl ← mkLambdaFVars #[effVar] specsAtEff
            let specsTyImpl ← mkForallFVars #[effVar]
              (← mkAppOptM ``CalleeSpecTable
                #[some effVar, some krateConst, some declConst, some adtMapConst, some (toExpr (64 : Nat))])
            let fullSpecsVal := Expr.lam `Eff (mkConst ``_root_.ITree.Effect [Level.zero]) specsLamImpl.bindingBody! .default
            let fullSpecsTy := Expr.forallE `Eff (mkConst ``_root_.ITree.Effect [Level.zero]) specsTyImpl.bindingBody! .default
            addShallowNoncompDefM stx (nsFull ++ specsId.getId) [] fullSpecsTy fullSpecsVal

            let specsConstApp := mkApp (mkConst (nsFull ++ specsId.getId)) effVar
            let rawModAtEff ← mkAppOptM ``canonicalPolyFnITreeModel
              #[some effVar, some krateConst, some declConst, some adtMapConst, some (toExpr (64 : Nat)),
                some (toExpr opaqueAdts), some specsConstApp, some (mkApp2 l1EnvConst effVar declConst),
                some fnSpecConst, some certConst]
            let fullRawModVal ← mkLambdaFVars #[effVar] rawModAtEff
            let fullRawModTy := fullPolyTy
            addShallowNoncompDefM stx (nsFull ++ rawModelId.getId) [] fullRawModTy fullRawModVal

            -- Note `polyConstApp` ≡ `mkPolyOfG mrecFnSelf`, so `pfNormByG` + `pfMrecByD` close `<fn>_model_eq`.
            let tcGenTy ← mkArrow (mkApp (mkConst ``Fin) (toExpr (0 : Nat))) (mkSort (Level.succ Level.zero))
            let rawModelConst := mkConst (nsFull ++ rawModelId.getId)
            let pEqAtEff ←
              withLocalDeclD `tc tcGenTy fun tcVar =>
                withLocalDeclD `cv cvTy fun cvVar2 =>
                  withLocalDeclD `lay layTy fun layVar2 => do
                    let dictTy2 ← mkAppOptM ``TraitDictTuple
                      #[some effVar, some krateConst, some declConst, some tcVar, some cvVar2, some layVar2]
                    withLocalDeclD `dicts2 dictTy2 fun dictVar2 => do
                      let paramTupleTy ← mkAppOptM ``ParamTuple
                        #[some effVar, some krateConst, some declConst, some tcVar, some cvVar2,
                          some layVar2, some dictVar2, some adtMapConst, some (toExpr (64 : Nat))]
                      withLocalDeclD `args paramTupleTy fun argsVar => do
                        let pTcEta ← mkFinTyTableEtaProof 0 tcVar
                        let motiveTc ← withLocalDeclD `tc' tcGenTy fun tc' => do
                          let dTy' ← mkAppOptM ``TraitDictTuple
                            #[some effVar, some krateConst, some declConst, some tc', some cvVar2, some layVar2]
                          let propBody ← withLocalDeclD `d' dTy' fun d' => do
                            let pt' ← mkAppOptM ``ParamTuple
                              #[some effVar, some krateConst, some declConst, some tc', some cvVar2,
                                some layVar2, some d', some adtMapConst, some (toExpr (64 : Nat))]
                            withLocalDeclD `a' pt' fun a' => do
                              let lhs' := mkAppN (mkApp rawModelConst effVar) #[tc', cvVar2, layVar2, d', a']
                              let rhs' := mkAppN polyConstApp #[tc', cvVar2, layVar2, d', a']
                              mkForallFVars #[d', a'] (← mkEq lhs' rhs')
                          mkLambdaFVars #[tc'] propBody
                        let baseProof ← do
                          let dTy0 ← mkAppOptM ``TraitDictTuple
                            #[some effVar, some krateConst, some declConst, some tcTable, some cvVar2, some layVar2]
                          withLocalDeclD `d0 dTy0 fun d0 => do
                            let pt0 ← mkAppOptM ``ParamTuple
                              #[some effVar, some krateConst, some declConst, some tcTable, some cvVar2,
                                some layVar2, some d0, some adtMapConst, some (toExpr (64 : Nat))]
                            withLocalDeclD `a0 pt0 fun a0 => do
                              let (inIsos0, fullParamIso0, retIso0) ←
                                synthFullParamAndRetIsos curOpaque effVar treeEff tcTable cvVar2 layVar2 d0 #[]
                              let cArgs0 ← unpackParamToCleanArgs inIsos0 fullParamIso0 a0
                              let pPack ← proveFullParamPackToOfUnpack inCleanTys fullParamIso0 a0
                              let rawCallFn ← withLocalDeclD `z pt0 fun z => do
                                let rc := mkAppN (mkApp rawModelConst effVar) #[tcTable, cvVar2, layVar2, d0, z]
                                if retIso0.isRefl then mkLambdaFVars #[z] rc
                                else
                                  let bd ← mkITreeBind treeEff retIso0.rawTy retIso0.cleanTy rc
                                    (← withLocalDeclD `r retIso0.rawTy fun r => do
                                      let cVal ← mkAppOptM ``CarrierIso.ofRaw #[some retIso0.cleanTy, some retIso0.rawTy, some retIso0.isoExpr, some r]
                                      mkLambdaFVars #[r] (← mkITreePure treeEff retIso0.cleanTy cVal))
                                  mkLambdaFVars #[z] bd
                              let pArgCongr ← mkCongrArgFast rawCallFn (← mkEqSymm pPack)
                              let pPhi := pfNormByG.beta (#[mrecFnSelf, cvVar2, layVar2, d0] ++ cArgs0)
                              let pMrec := pfMrecByD.beta (#[dSelfExpr] ++ cArgs0)
                              let pTargetEq ← mkEqTransFast (← mkEqTransFast pArgCongr pPhi) (← mkEqSymm pMrec)
                              let sCall0 := mkAppN (mkApp (mkConst shallowFnFull) effVar) cArgs0
                              let pFinal0 ←
                                if retIso0.isRefl then
                                  let goal0 ← mkEq (mkAppN (mkApp rawModelConst effVar) #[tcTable, cvVar2, layVar2, d0, a0]) sCall0
                                  pure (mkApp2 (mkConst ``id [Level.zero]) goal0 pTargetEq)
                                else
                                  mkAppOptM ``itree_iso_eq_of_ofRaw_eq
                                    #[some treeEff, some retIso0.cleanTy, some retIso0.rawTy, some retIso0.isoExpr,
                                      some (mkAppN (mkApp rawModelConst effVar) #[tcTable, cvVar2, layVar2, d0, a0]),
                                      some sCall0, some pTargetEq]
                              mkLambdaFVars #[d0, a0] pFinal0
                        let pSub ← mkEqNDRec motiveTc baseProof pTcEta
                        let pPoint := mkApp2 pSub dictVar2 argsVar
                        let lhsHead := mkApp rawModelConst effVar
                        let rhsHead := polyConstApp
                        let pArgs ← mkLambdaFVars #[argsVar] pPoint
                        let pE5 ← mkAppOptM ``funext #[some paramTupleTy, none,
                          some (mkApp4 lhsHead tcVar cvVar2 layVar2 dictVar2),
                          some (mkApp4 rhsHead tcVar cvVar2 layVar2 dictVar2), some pArgs]
                        let pDicts ← mkLambdaFVars #[dictVar2] pE5
                        let pE4 ← mkAppOptM ``funext #[some dictTy2, none,
                          some (mkApp3 lhsHead tcVar cvVar2 layVar2),
                          some (mkApp3 rhsHead tcVar cvVar2 layVar2), some pDicts]
                        let pLay ← mkLambdaFVars #[layVar2] pE4
                        let pE3 ← mkAppOptM ``funext #[some layTy, none,
                          some (mkApp2 lhsHead tcVar cvVar2),
                          some (mkApp2 rhsHead tcVar cvVar2), some pLay]
                        let pCv ← mkLambdaFVars #[cvVar2] pE3
                        let pE2 ← mkAppOptM ``funext #[some cvTy, none,
                          some (mkApp lhsHead tcVar),
                          some (mkApp rhsHead tcVar), some pCv]
                        let pTc ← mkLambdaFVars #[tcVar] pE2
                        mkAppOptM ``funext #[some tcGenTy, none, some lhsHead, some rhsHead, some pTc]
            let eqFullTy ← mkForallFVars #[effVar] (← mkEq (mkApp rawModelConst effVar) polyConstApp)
            let eqFullPf ← mkLambdaFVars #[effVar] pEqAtEff
            return (eqFullTy, eqFullPf)

      extraOpaque := (extraOpaque.insert shallowBodyFull).insert shallowFnFull
      let usableTerms := usableEntries.map (·.2.2)
      let selfTauTerm ← liftMacroM
        ``(Aeneas.Elab.CrateCalleeModel.mk $fidLit $declId $declEqId
            (Aeneas.Elab.tauWrapPolyModel (@$polyId $effId)))
      let recListTerms := usableTerms.push selfTauTerm
      let recListStx ← liftMacroM ``([$[$recListTerms],*])
      addShallowThm stx modelEqFull [] eqTy eqPf
      elabCommand (← liftMacroM `(command|
        noncomputable def $rawBcId:ident ($effId:ident : _root_.ITree.Effect.{0}) :
            Aeneas.Sym.BorrowChecksCharonGen $crateTerm $declId $adtMapId 64
              (@$rawModelId $effId) $opaqueAdtsTerm ($specsId $effId) ($l1EnvId $declId) :=
          Aeneas.Elab.mkCanonicalBorrowChecksCharonGen
            (Aeneas.Elab.mkShallowCalleeSpecTable_matches (fun {_ _ _ _ _ _} _ => rfl) $recListStx)
            $chkId $compId
            (fun _ _ _ _ _ _ => Aeneas.Sym.StaticGlobalSig.empty_valid _ _)))
      elabCommand (← liftMacroM `(command|
        noncomputable def $bcId:ident ($effId:ident : _root_.ITree.Effect.{0}) :
            Aeneas.Sym.BorrowChecksCharonGen $crateTerm $declId $adtMapId 64
              (@$polyId $effId) $opaqueAdtsTerm ($specsId $effId) ($l1EnvId $declId) :=
          Aeneas.Elab.BorrowChecksCharonGen.of_fn_eq ($rawBcId $effId) (@$modelEqId $effId)))

      let entryTerm ← liftMacroM
        ``(Aeneas.Elab.CrateCalleeModel.mk $fidLit $declId $declEqId (@$polyId $effId))
      availEntries := availEntries.push (fid, false, entryTerm)
      availPureConsts := availPureConsts.push (fid, nsFull ++ declId.getId, nsFull ++ declEqId.getId, polyFull)
  finally
    elabCommand (← `(command| end $ns:ident))

/-- `#aeneas_compile_shallow <crateConst> as <Ns> [opaque [tid₁, ...]] [safe [fid₁, ...]] [l1env <envIdent>]`:
    emits `#aeneas_gen_types`, first-class curried shallow Lean functions `<Ns>.<fn_name>`,
    `<Ns>.<fn_name>_poly`, `<Ns>.<fn_name>_model_eq`, and `<Ns>.<fn_name>_borrowChecks`. -/
syntax (name := aeneasCompileShallowIdentCmd)
  "#aeneas_compile_shallow " ident " as " ident (" opaque " "[" num,* "]")? (" safe " "[" num,* "]")? (" l1env " ident)? : command

/-- `#aeneas_compile_shallow "<path>.llbc" as <Ns> [opaque [tid₁, ...]] [safe [fid₁, ...]] [l1env <envIdent>]`:
    loads a Charon `.llbc` file directly and emits clean shallow Lean functions + certified
    `BorrowChecksCharonGen` theorems. -/
syntax (name := aeneasCompileShallowPathCmd)
  "#aeneas_compile_shallow " str " as " ident (" opaque " "[" num,* "]")? (" safe " "[" num,* "]")? (" l1env " ident)? : command

@[command_elab aeneasCompileShallowIdentCmd]
def elabAeneasCompileShallowIdent : CommandElab := fun stx => do
  match stx with
  | `(command| #aeneas_compile_shallow $id:ident as $ns:ident $[opaque [$[$opqs:num],*]]? $[safe [$[$safes:num],*]]? $[l1env $envId:ident]?) =>
    let constName ← liftTermElabM (Lean.resolveGlobalConstNoOverload id)
    let krate ← loadCrateFromJsonOrConst (.inl constName)
    let opqList := match opqs with | some arr => arr.toList.map fun (n : TSyntax `num) => n.getNat | none => []
    let safeOpt := safes.map fun arr => arr.toList.map fun (n : TSyntax `num) => n.getNat
    let resolvedEnv? ← envId.mapM fun eid => do
      let full ← liftTermElabM (Lean.resolveGlobalConstNoOverload eid)
      pure (mkIdentFrom eid full)
    emitCompileShallowCommands stx krate (.inl id) ns opqList safeOpt resolvedEnv?
  | _ => throwUnsupportedSyntax

@[command_elab aeneasCompileShallowPathCmd]
def elabAeneasCompileShallowPath : CommandElab := fun stx => do
  match stx with
  | `(command| #aeneas_compile_shallow $pathStx:str as $ns:ident $[opaque [$[$opqs:num],*]]? $[safe [$[$safes:num],*]]? $[l1env $envId:ident]?) =>
    let krate ← loadCrateFromJsonOrConst (.inr pathStx.getString)
    let opqList := match opqs with | some arr => arr.toList.map fun (n : TSyntax `num) => n.getNat | none => []
    let safeOpt := safes.map fun arr => arr.toList.map fun (n : TSyntax `num) => n.getNat
    let resolvedEnv? ← envId.mapM fun eid => do
      let full ← liftTermElabM (Lean.resolveGlobalConstNoOverload eid)
      pure (mkIdentFrom eid full)
    emitCompileShallowCommands stx krate (.inr pathStx) ns opqList safeOpt resolvedEnv?
  | _ => throwUnsupportedSyntax

end ShallowCompilerElab

end Aeneas.Elab
