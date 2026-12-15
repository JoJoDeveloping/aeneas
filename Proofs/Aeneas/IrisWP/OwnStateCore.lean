/-
  Wave-3A Physical-Loan Shared Pool, Carrier Bridge, `SymEnvCoherence`, & `LLBCFrame` Slots
  (`Aeneas.IrisWP.OwnStateCore`, Milestone `M47a`, ≤ 3,450 LoC).
-/
import Proofs.Aeneas.IrisWP.OwnValSplit
import Proofs.Aeneas.Sym.SemanticsITree
import Proofs.Aeneas.Sym.StateWF.CountingWF
import Proofs.LLBC.CallCoreWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `HiCarrierBridge` & `ValidHiInst` -/

section CarrierBridgeAndValidInst

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Witness that each symbolic field type in `τs` resolves under `env` in lockstep with `fs`. -/
def FieldHiListResolved (env : HiTypeEnv T GF Eff pc) :
    List SymTy → FieldHiList T GF Eff pc → Prop
  | [], .nil => True
  | τ :: τs, .cons H rest => env.resolve? τ = some H ∧ FieldHiListResolved env τs rest
  | _, _ => False

/-- Structural relation lifting `bridge.rel` pointwise across `FieldHiList` / `rightProdType`. -/
def FieldHiListCarrierRel {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (rel : ∀ (τ : SymTy) (H : HiTyRel T GF Eff pc), env.resolve? τ = some H → ctx.carrier τ → H.HiTy → Prop) :
    ∀ (τs : List SymTy) (fs : FieldHiList T GF Eff pc),
      FieldHiListResolved env τs fs →
      rightProdType (τs.map ctx.carrier) → fs.HiTy → Prop
  | [], .nil, _, _, _ => True
  | [τ], .cons H .nil, hres, a, b => rel τ H hres.1 a b.1
  | τ₁ :: τ₂ :: τs, .cons H₁ (.cons H₂ rest), hres, (a₁, a_rest), (b₁, b_rest) =>
    rel τ₁ H₁ hres.1 a₁ b₁ ∧
    FieldHiListCarrierRel env ctx rel (τ₂ :: τs) (.cons H₂ rest) hres.2 a_rest b_rest
  | _, _, _, _, _ => False

/-- Bridge between Layer-1 `PolyTyCtx.carrier τ` (`evalHiCarrier`) and Layer-2 `H.HiTy`
    for all types resolved by `env : HiTypeEnv`, including erasure and structural combinators
    (`rel_eq_of_eraseSlotTy_eq`, `rel_scalar`, `rel_tuple`, `rel_array`, `rel_slice`, `rel_ref`,
    `rel_box`). -/
structure HiCarrierBridge {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) : Type 2 where
  hptr64 : (Target.ptrSize T).bytesNat * 8 = 64
  rel : ∀ (τ : SymTy) (H : HiTyRel T GF Eff pc), env.resolve? τ = some H → ctx.carrier τ → H.HiTy → Prop
  rel_eq_of_eraseSlotTy_eq :
    ∀ {τ₁ τ₂ : SymTy} {H₁ H₂ : HiTyRel T GF Eff pc}
      (h₁ : env.resolve? τ₁ = some H₁) (h₂ : env.resolve? τ₂ = some H₂)
      (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
      (a₁ : ctx.carrier τ₁) (b₁ : H₁.HiTy),
      rel τ₁ H₁ h₁ a₁ b₁ →
      ∃ b₂ : H₂.HiTy,
        rel τ₂ H₂ h₂ (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) b₂
  rel_bool :
    ∀ (hres : env.resolve? (.scalar .Bool) = some (boolHiTyRel pc))
      (a : ctx.carrier (.scalar .Bool)) (b : Bool),
      rel (.scalar .Bool) (boolHiTyRel pc) hres a b ↔ cast (ctx.carrier_bool) a = b
  rel_uint :
    ∀ (uty : MiniRust.LLBC.UIntTy) (al : Align)
      (hsz : Target.validSize T (UIntTy.toMiniIntType T uty).size = true)
      (hal : (UIntTy.toMiniIntType T uty).align? T = some al)
      (hres : env.resolve? (.scalar (.Integer (.Unsigned uty))) = some (uScalarHiTyRel pc uty al hsz hal))
      (a : ctx.carrier (.scalar (.Integer (.Unsigned uty))))
      (b : _root_.Aeneas.Std.UScalar ((Target.ptrSize T).bytesNat * 8) uty),
      rel (.scalar (.Integer (.Unsigned uty))) (uScalarHiTyRel pc uty al hsz hal) hres a b ↔
        (cast (ctx.carrier_uint uty) a).val = b.val
  rel_sint :
    ∀ (ity : MiniRust.LLBC.IntTy) (al : Align)
      (hsz : Target.validSize T (IntTy.toMiniIntType T ity).size = true)
      (hal : (IntTy.toMiniIntType T ity).align? T = some al)
      (hres : env.resolve? (.scalar (.Integer (.Signed ity))) = some (iScalarHiTyRel pc ity al hsz hal))
      (a : ctx.carrier (.scalar (.Integer (.Signed ity))))
      (b : _root_.Aeneas.Std.IScalar ((Target.ptrSize T).bytesNat * 8) ity),
      rel (.scalar (.Integer (.Signed ity))) (iScalarHiTyRel pc ity al hsz hal) hres a b ↔
        (cast (ctx.carrier_int ity) a).val = b.val
  rel_char :
    ∀ (hres : env.resolve? (.scalar .Char) = some (charHiTyRel pc))
      (a : ctx.carrier (.scalar .Char)) (b : Char),
      rel (.scalar .Char) (charHiTyRel pc) hres a b ↔ cast (ctx.carrier_char) a = b
  rel_unit :
    ∀ (hres : env.resolve? .unit = some (unitHiTyRel pc))
      (a : ctx.carrier .unit) (b : Unit),
      rel .unit (unitHiTyRel pc) hres a b ↔ True
  rel_fnDef :
    ∀ (fp : FnPtr) (rs : List RegionVar)
      (hres : env.resolve? (.fnDef fp rs) = some (fnDefHiTyRel pc))
      (a : ctx.carrier (.fnDef fp rs)) (b : Unit),
      rel (.fnDef fp rs) (fnDefHiTyRel pc) hres a b ↔ True
  rel_rawPtr :
    ∀ (inner : SymTy) (k : RefKind) (mk : PointerMetaKind)
      (hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok ())
      (hres : env.resolve? (.rawPtr inner k) = some (rawPtrHiTyRel pc mk hpt))
      (a : ctx.carrier (.rawPtr inner k)) (b : MrPtr),
      rel (.rawPtr inner k) (rawPtrHiTyRel pc mk hpt) hres a b ↔
        (cast (ctx.carrier_rawPtr inner k) a).val = b.thin_pointer.addr
  rel_box :
    ∀ (inner : SymTy) (H_in : HiTyRel T GF Eff pc)
      (hsz : H_in.semInterp.resolvedTy.pointee.layout.isSized = true)
      (hres_in : env.resolve? inner = some H_in)
      (hres_box : env.resolve? (.box inner) = some (boxHiTyRel H_in hsz))
      (a : ctx.carrier (.box inner)) (b : H_in.HiTy),
      rel (.box inner) (boxHiTyRel H_in hsz) hres_box a b ↔
        rel inner H_in hres_in (cast (ctx.carrier_box inner) a) b
  rel_array :
    ∀ (elem : SymTy) (N : Nat) (H_elem : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
      (helay : H_elem.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
      (hwf : (_root_.MiniRust.Ty.Array H_elem.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
      (hres_el : env.resolve? elem = some H_elem)
      (hres_arr : env.resolve? (.array elem N) = some (arrayHiTyRel H_elem N elemSz elemAl helay hwf))
      (a : ctx.carrier (.array elem N)) (b : { xs : List H_elem.HiTy // xs.length = N }),
      rel (.array elem N) (arrayHiTyRel H_elem N elemSz elemAl helay hwf) hres_arr a b ↔
        List.Forall₂ (rel elem H_elem hres_el) (cast (ctx.carrier_array elem N) a) b.1
  rel_slice :
    ∀ (elem : SymTy) (H_elem : HiTyRel T GF Eff pc)
      (hsz : H_elem.semInterp.resolvedTy.pointee.layout.isSized = true)
      (hres_el : env.resolve? elem = some H_elem)
      (hres_sl : env.resolve? (.slice elem) = some (sliceHiTyRel H_elem hsz))
      (a : ctx.carrier (.slice elem)) (b : List H_elem.HiTy),
      rel (.slice elem) (sliceHiTyRel H_elem hsz) hres_sl a b ↔
        List.Forall₂ (rel elem H_elem hres_el) (cast (ctx.carrier_slice elem) a) b
  rel_tuple :
    ∀ (elems : List SymTy) (fs : FieldHiList T GF Eff pc)
      (sizedFields : List (Offset × _root_.MiniRust.Ty)) (head : TupleHeadLayout)
      (hwf : (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog)
      (htys : sizedFields.map (·.2) = fs.tys)
      (hnp : NonPackedTy T (_root_.MiniRust.Ty.Tuple sizedFields head none) = true)
      (hres_fs : FieldHiListResolved env elems fs)
      (hres_tup : env.resolve? (.tuple elems) = some (tupleHiTyRel fs sizedFields head hwf htys hnp))
      (a : ctx.carrier (.tuple elems)) (b : fs.HiTy),
      rel (.tuple elems) (tupleHiTyRel fs sizedFields head hwf htys hnp) hres_tup a b →
        FieldHiListCarrierRel env ctx rel elems fs hres_fs (cast (ctx.carrier_tuple elems) a) b
  rel_pattern :
    ∀ (base : SymTy) (pat : TypePattern) (H_base H_pat : HiTyRel T GF Eff pc)
      (hres_b : env.resolve? base = some H_base)
      (hres_p : env.resolve? (.pattern base pat) = some H_pat)
      (a : ctx.carrier (.pattern base pat)) (b : H_pat.HiTy),
      rel (.pattern base pat) H_pat hres_p a b →
        ∃ b_base : H_base.HiTy, rel base H_base hres_b (cast (ctx.carrier_pattern base pat) a) b_base

namespace HiCarrierBridge

variable {krate : Crate} {fd : FunDecl}
  {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}

/-- Scalar convenience wrapper unifying `Bool`, unsigned/signed integers, and `Char`. -/
theorem rel_scalar (br : HiCarrierBridge env ctx) :
    ∀ (s : ScalarTy) (H : HiTyRel T GF Eff pc)
      (hres : env.resolve? (.scalar s) = some H)
      (a : ctx.carrier (.scalar s)) (b : H.HiTy),
      (∀ (hs : s = .Bool), ∃ (heq : H = boolHiTyRel pc),
        (br.rel (.scalar s) H hres a b ↔
          cast (ctx.carrier_bool) (cast (congrArg (fun x => ctx.carrier (.scalar x)) hs) a) =
            cast (congrArg HiTyRel.HiTy heq) b)) ∧
      (∀ uty al (hsz : Target.validSize T (UIntTy.toMiniIntType T uty).size = true)
         (hal : (UIntTy.toMiniIntType T uty).align? T = some al)
         (hs : s = .Integer (.Unsigned uty)),
        ∃ (heq : H = uScalarHiTyRel pc uty al hsz hal),
          (br.rel (.scalar s) H hres a b ↔
            (cast (ctx.carrier_uint uty) (cast (congrArg (fun x => ctx.carrier (.scalar x)) hs) a)).val =
              (cast (congrArg HiTyRel.HiTy heq) b).val)) ∧
      (∀ ity al (hsz : Target.validSize T (IntTy.toMiniIntType T ity).size = true)
         (hal : (IntTy.toMiniIntType T ity).align? T = some al)
         (hs : s = .Integer (.Signed ity)),
        ∃ (heq : H = iScalarHiTyRel pc ity al hsz hal),
          (br.rel (.scalar s) H hres a b ↔
            (cast (ctx.carrier_int ity) (cast (congrArg (fun x => ctx.carrier (.scalar x)) hs) a)).val =
              (cast (congrArg HiTyRel.HiTy heq) b).val)) ∧
      (∀ (hs : s = .Char), ∃ (heq : H = charHiTyRel pc),
        (br.rel (.scalar s) H hres a b ↔
          cast (ctx.carrier_char) (cast (congrArg (fun x => ctx.carrier (.scalar x)) hs) a) =
            cast (congrArg HiTyRel.HiTy heq) b)) := by
  intro s H hres a b
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    have hEq : H = boolHiTyRel pc := by
      dsimp only [HiTypeEnv.resolve?] at hres
      rw [resolveSymHiTyRel?_bool] at hres; cases hres; rfl
    subst hEq
    exact ⟨rfl, by simpa using br.rel_bool hres a b⟩
  · rintro uty al hsz hal rfl
    have hEq : H = uScalarHiTyRel pc uty al hsz hal := by
      dsimp only [HiTypeEnv.resolve?] at hres
      rw [resolveSymHiTyRel?_uint] at hres; unfold resolveUScalarHiTyRel? at hres
      dsimp only at hres
      simp only [hsz, ↓reduceDIte] at hres
      split at hres <;> try cases hres
      rename_i hal'
      rw [hal] at hal'; cases hal'; rfl
    subst hEq
    exact ⟨rfl, by simpa using br.rel_uint uty al hsz hal hres a b⟩
  · rintro ity al hsz hal rfl
    have hEq : H = iScalarHiTyRel pc ity al hsz hal := by
      dsimp only [HiTypeEnv.resolve?] at hres
      rw [resolveSymHiTyRel?_int] at hres; unfold resolveIScalarHiTyRel? at hres
      dsimp only at hres
      simp only [hsz, ↓reduceDIte] at hres
      split at hres <;> try cases hres
      rename_i hal'
      rw [hal] at hal'; cases hal'; rfl
    subst hEq
    exact ⟨rfl, by simpa using br.rel_sint ity al hsz hal hres a b⟩
  · rintro rfl
    have hEq : H = charHiTyRel pc := by
      dsimp only [HiTypeEnv.resolve?] at hres
      rw [resolveSymHiTyRel?_char] at hres; cases hres; rfl
    subst hEq
    exact ⟨rfl, by simpa using br.rel_char hres a b⟩

/-- Reference transport helper: `ctx.carrier (.ref ρ inner k) = ctx.carrier inner`, bridging
    any borrowed place's pointee carrier with `H_inner.HiTy`. -/
def rel_ref (br : HiCarrierBridge env ctx)
    (ρ : RegionVar) (inner : SymTy) (k : RefKind)
    {H_in : HiTyRel T GF Eff pc} (hres : env.resolve? inner = some H_in)
    (a : ctx.carrier (.ref ρ inner k)) (b : H_in.HiTy) : Prop :=
  br.rel inner H_in hres (cast (ctx.carrier_ref ρ inner k) a) b

end HiCarrierBridge

/-- Drop-glue readiness obligation when `dropCalleeNeedsDrop? ... = .ok true`:
    the resolved pointee type has a `SemTyInterp` (`HiTyRel` / `SemTyInterp`) whose `ownPlace`
    matches `ownValPlace hκ.toInstCtx`, is `ShareablePoly`, and has `NoopDestruct` clauses backed
    by `HiPureDrop`. -/
structure ValidHiInst (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (krate : Crate) (fd : FunDecl)
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {}) : Type 2 where
  hκ            : HiInstCtx T GF Eff pc
  env           : HiTypeEnv T GF Eff pc
  henv_krate    : env.krate = krate
  henv_hκ       : env.hκ = hκ
  tyCarriers    : Fin fd.generics.numTypes → Type
  constVals     : Fin fd.generics.numConsts → Int
  layouts       : Fin fd.generics.numTypes → RustLayout
  dicts         : TraitDictTuple Eff krate fd tyCarriers constVals layouts
  ctx           : PolyTyCtx Eff krate fd :=
    { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel,
      adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts,
      copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts }
  hstd          :
    let c0 : PolyTyCtx Eff krate fd :=
      { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel,
        adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts,
        copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts }
    ctx = c0 := by rfl
  hctx_consts   : ctx.constVals = constVals := by rfl
  hctx_layouts  : ctx.layouts = layouts := by rfl
  bridge        : HiCarrierBridge env ctx
  arityTypes    : hκ.hiTyArgs.length = fd.generics.numTypes
  arityConsts   : hκ.constArgs.length = fd.generics.numConsts
  arityTraits   : hκ.traitArgs.length = fd.generics.numTraitClauses
  constsEq      : ∀ i : Fin fd.generics.numConsts, hκ.constArgs[i.1]? = some (constVals i)
  layoutsEq     : ∀ i : Fin fd.generics.numTypes,
    ∃ H_i, hκ.hiTyArgs[i.1]? = some H_i ∧
      match H_i.semInterp.resolvedTy.pointee.layout with
      | .Sized sz al => sz.bytesNat = (layouts i).size ∧ al.bytesNat = (layouts i).align
      | _ => True
  allShareable  : ∀ pty rty, hκ.resolvePoly? pty false 64 = .ok rty → ShareablePoly hκ.toInstCtx pty
  polySymRel       : PolyTyId → SymTy → Prop
  clauseSelfSymTy? : TraitClauseId → Option SymTy
  polySemMatch     :
    ∀ (pty : PolyTyId) (τ : SymTy) (I : SemTyInterp T GF pc) (rty : ResolvedTy),
      polySymRel pty τ →
      hκ.resolvePoly? pty false 64 = .ok rty →
      env.resolveSem? τ = some I →
      PolyTyMatchesSem hκ.toInstCtx pty I
  noopDestructPure :
    ∀ (cid : TraitClauseId) (s : HiTraitClauseSpec T GF Eff pc)
      (selfSymTy : SymTy) (H : HiTyRel T GF Eff pc),
      hκ.traitArgs[cid]? = some s →
      s.resolvedRef = .NoopDestruct →
      clauseSelfSymTy? cid = some selfSymTy →
      env.resolve? selfSymTy = some H →
      HiPureDrop H
  dropGlueReady :
    ∀ (callee : PolyCallee) (resolvedCallee : ResolvedCallee),
      MiniRust.Poly.dropCalleeNeedsDrop? T pc.bundle hκ.monoEnv callee resolvedCallee = .ok true →
      ∃ (pty : PolyTyId) (rty : ResolvedTy),
        hκ.resolvePoly? pty false 64 = .ok rty ∧
        ShareablePoly hκ.toInstCtx pty

end CarrierBridgeAndValidInst

/-! ## Section 2: `SymEnvCoherence` & Total `EvalSymVal` -/

section SymEnvCoherenceSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Structural Layer-1 evaluation readiness predicate for a `SymVal` at expected `SymTy` inside `Ω`:
    tracks absence of dead/uninitialized/mut-loan/fake-borrow nodes, scalar integer representability,
    exact structural/ADT field matching, and ADT codec packability (`adtCodec`). -/
inductive SymValTypedForEval {Eff : _root_.ITree.Effect.{0}} (krate : Crate)
    (opaqueAdts : List TypeDeclId) {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (Γ_l1 : SymValEnv ctx := SymValEnv.empty ctx) :
    SymVal → SymTy → Prop where
  | bool (b : Bool) : SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.bool b) (.scalar .Bool)
  | uint (uty : UIntTy) (n : Int) (h : (_root_.Aeneas.Std.UScalar.ofInt? 64 uty n).isSome) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.int (.Unsigned uty) n) (.scalar (.Integer (.Unsigned uty)))
  | sint (ity : IntTy) (n : Int) (h : (_root_.Aeneas.Std.IScalar.ofInt? 64 ity n).isSome) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.int (.Signed ity) n) (.scalar (.Integer (.Signed ity)))
  | char (c : Char) : SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.char c) (.scalar .Char)
  | fnDef (fp : FnPtr) (rs : List RegionVar) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.fnDef fp) (.fnDef fp rs)
  | boxDerefPtr (bp : SymPlace) (innerTy innerTy' : SymTy) (rk : RefKind)
      (heq : innerTy.eqUpToRegions innerTy' = true) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.boxDerefPtr bp innerTy) (.rawPtr innerTy' rk)
  | sym (σ : SymId) (τ' τ : SymTy) (heq : τ'.eqUpToErasedRegions τ = true)
      (hcar : ctx.carrier τ' = ctx.carrier τ) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.sym σ τ') τ
  | symB (σ : SymId) (τ' τ : SymTy) (heq : τ'.eqUpToErasedRegions τ = true)
      (hcar : ctx.carrier τ' = ctx.carrier τ) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.symB σ τ') τ
  | symSliceAsArray (σ : SymId) (elemTy' elemTy : SymTy) (len : Nat)
      (hbound : (Γ_l1 σ (.array elemTy' len)).isSome = true)
      (heq : elemTy'.eqUpToErasedRegions elemTy = true)
      (hcar : ctx.carrier (.array elemTy' len) = ctx.carrier (.array elemTy len)) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.sym σ (.slice elemTy')) (.array elemTy len)
  | symBSliceAsArray (σ : SymId) (elemTy' elemTy : SymTy) (len : Nat)
      (hbound : (Γ_l1 σ (.array elemTy' len)).isSome = true)
      (heq : elemTy'.eqUpToErasedRegions elemTy = true)
      (hcar : ctx.carrier (.array elemTy' len) = ctx.carrier (.array elemTy len)) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.symB σ (.slice elemTy')) (.array elemTy len)
  | box {inner : SymVal} {τ : SymTy}
      (hinner : SymValTypedForEval krate opaqueAdts ctx Γ_l1 inner τ) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.box inner) (.box τ)
  | borrowMut {ℓ : LLBC.Loan} {ρ : RegionVar} {inner : SymVal} {τ : SymTy}
      (hinner : SymValTypedForEval krate opaqueAdts ctx Γ_l1 inner τ) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.borrowMut ℓ inner) (.ref ρ τ .Mut)
  | borrowShr (ℓ : LLBC.Loan) (ρ : RegionVar) (ty_b τ : SymTy)
      (heq : ty_b.eqUpToErasedRegions τ = true) (hcar : ctx.carrier ty_b = ctx.carrier τ) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.borrowShr ℓ ty_b) (.ref ρ τ .Shared)
  | borrowRes (ℓ : LLBC.Loan) (ρ : RegionVar) (ty_b τ : SymTy)
      (heq : ty_b.eqUpToErasedRegions τ = true) (hcar : ctx.carrier ty_b = ctx.carrier τ) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.borrowRes ℓ ty_b) (.ref ρ τ .Mut)
  | loanShr (ℓ : LLBC.Loan) {snap : SymVal} {τ : SymTy}
      (hsnap : SymValTypedForEval krate opaqueAdts ctx Γ_l1 snap τ) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.loanShr ℓ snap) τ
  | array {elemTy elemTy' : SymTy} {es : List SymVal} {len : Nat}
      (heq : elemTy.eqUpToRegions elemTy' = true)
      (hlen : es.length = len)
      (helems : ∀ e ∈ es, SymValTypedForEval krate opaqueAdts ctx Γ_l1 e elemTy') :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.array elemTy es) (.array elemTy' len)
  | slice {elemTy elemTy' : SymTy} {es : List SymVal}
      (heq : elemTy.eqUpToRegions elemTy' = true)
      (helems : ∀ e ∈ es, SymValTypedForEval krate opaqueAdts ctx Γ_l1 e elemTy') :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.slice elemTy es) (.slice elemTy')
  | arrayAsSlice {elemTy elemTy' : SymTy} {es : List SymVal}
      (heq : elemTy.dagEqUpToErasedRegions elemTy' = true)
      (helems : ∀ e ∈ es, SymValTypedForEval krate opaqueAdts ctx Γ_l1 e elemTy') :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.array elemTy es) (.slice elemTy')
  | sliceAsArray {elemTy elemTy' : SymTy} {es : List SymVal} {len : Nat}
      (heq : elemTy.dagEqUpToErasedRegions elemTy' = true)
      (hlen : es.length = len)
      (helems : ∀ e ∈ es, SymValTypedForEval krate opaqueAdts ctx Γ_l1 e elemTy') :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.slice elemTy es) (.array elemTy' len)
  | tuple {vs : List SymVal} {τs : List SymTy}
      (hlen : vs.length = τs.length)
      (helems : ∀ p ∈ vs.zip τs, SymValTypedForEval krate opaqueAdts ctx Γ_l1 p.1 p.2) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.tuple vs) (.tuple τs)
  | pattern {v : SymVal} {base : SymTy} {pat : TypePattern}
      (hbase : SymValTypedForEval krate opaqueAdts ctx Γ_l1 v base) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 v (.pattern base pat)
  | structAdt {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
      {cs : List Int} {trs : List SymTraitRef} {vs : List SymVal} {fieldTys : List SymTy}
      (hfields : structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (none, fieldTys))
      (hlen : vs.length = fieldTys.length)
      (helems : ∀ p ∈ vs.zip fieldTys, SymValTypedForEval krate opaqueAdts ctx Γ_l1 p.1 p.2)
      (hpack : ∀ tup : rightProdType (fieldTys.map ctx.carrier),
        (ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup).isSome = true) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.tuple vs) (.adt id rs ts cs trs)
  | enumAdt {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
      {cs : List Int} {trs : List SymTraitRef} {vid : VariantId} {disc : Int}
      {vs : List SymVal} {vd : VariantDecl} {fieldTys : List SymTy}
      (hfields : enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) ctx.aliasFuel =
        some (vd, fieldTys))
      (hlen : vs.length = fieldTys.length)
      (helems : ∀ p ∈ vs.zip fieldTys, SymValTypedForEval krate opaqueAdts ctx Γ_l1 p.1 p.2)
      (hpack : ∀ tup : rightProdType (fieldTys.map ctx.carrier),
        (ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup).isSome = true) :
      SymValTypedForEval krate opaqueAdts ctx Γ_l1 (.variant id vid disc vs) (.adt id rs ts cs trs)

/-- Occurrence predicate asserting `.sym σ τ'` occurs in a `SymVal`. -/
inductive SymValContainsSymTy (σ : SymId) (τ' : SymTy) : SymVal → Prop where
  | sym : SymValContainsSymTy σ τ' (.sym σ τ')
  | box {inner} : SymValContainsSymTy σ τ' inner → SymValContainsSymTy σ τ' (.box inner)
  | borrowMut {ℓ inner} : SymValContainsSymTy σ τ' inner → SymValContainsSymTy σ τ' (.borrowMut ℓ inner)
  | loanShr {ℓ inner} : SymValContainsSymTy σ τ' inner → SymValContainsSymTy σ τ' (.loanShr ℓ inner)
  | tuple {fs f} : f ∈ fs → SymValContainsSymTy σ τ' f → SymValContainsSymTy σ τ' (.tuple fs)
  | variant {tid vid d fs f} : f ∈ fs → SymValContainsSymTy σ τ' f → SymValContainsSymTy σ τ' (.variant tid vid d fs)
  | array {et es e} : e ∈ es → SymValContainsSymTy σ τ' e → SymValContainsSymTy σ τ' (.array et es)
  | slice {et es e} : e ∈ es → SymValContainsSymTy σ τ' e → SymValContainsSymTy σ τ' (.slice et es)

/-- Occurrence predicate asserting `.symB σ τ'` occurs in a `SymVal`. -/
inductive SymValContainsSymBTy (σ : SymId) (τ' : SymTy) : SymVal → Prop where
  | symB : SymValContainsSymBTy σ τ' (.symB σ τ')
  | box {inner} : SymValContainsSymBTy σ τ' inner → SymValContainsSymBTy σ τ' (.box inner)
  | borrowMut {ℓ inner} : SymValContainsSymBTy σ τ' inner → SymValContainsSymBTy σ τ' (.borrowMut ℓ inner)
  | loanShr {ℓ inner} : SymValContainsSymBTy σ τ' inner → SymValContainsSymBTy σ τ' (.loanShr ℓ inner)
  | tuple {fs f} : f ∈ fs → SymValContainsSymBTy σ τ' f → SymValContainsSymBTy σ τ' (.tuple fs)
  | variant {tid vid d fs f} : f ∈ fs → SymValContainsSymBTy σ τ' f → SymValContainsSymBTy σ τ' (.variant tid vid d fs)
  | array {et es e} : e ∈ es → SymValContainsSymBTy σ τ' e → SymValContainsSymBTy σ τ' (.array et es)
  | slice {et es e} : e ∈ es → SymValContainsSymBTy σ τ' e → SymValContainsSymBTy σ τ' (.slice et es)

/-- Occurrence predicate asserting `.borrowShr ℓ _` occurs in a `SymVal`. -/
inductive SymValContainsBorrowShrLeaf (ℓ : LLBC.Loan) : SymVal → Prop where
  | borrowShr {ty_b} : SymValContainsBorrowShrLeaf ℓ (.borrowShr ℓ ty_b)
  | box {inner} : SymValContainsBorrowShrLeaf ℓ inner → SymValContainsBorrowShrLeaf ℓ (.box inner)
  | borrowMut {ℓ' inner} : SymValContainsBorrowShrLeaf ℓ inner → SymValContainsBorrowShrLeaf ℓ (.borrowMut ℓ' inner)
  | loanShr {ℓ' inner} : SymValContainsBorrowShrLeaf ℓ inner → SymValContainsBorrowShrLeaf ℓ (.loanShr ℓ' inner)
  | tuple {fs f} : f ∈ fs → SymValContainsBorrowShrLeaf ℓ f → SymValContainsBorrowShrLeaf ℓ (.tuple fs)
  | variant {tid vid d fs f} : f ∈ fs → SymValContainsBorrowShrLeaf ℓ f → SymValContainsBorrowShrLeaf ℓ (.variant tid vid d fs)
  | array {et es e} : e ∈ es → SymValContainsBorrowShrLeaf ℓ e → SymValContainsBorrowShrLeaf ℓ (.array et es)
  | slice {et es e} : e ∈ es → SymValContainsBorrowShrLeaf ℓ e → SymValContainsBorrowShrLeaf ℓ (.slice et es)

/-- Occurrence predicate asserting `.borrowShr ℓ ty_b` occurs in a `SymVal`. -/
inductive SymValContainsBorrowShrTy (ℓ : LLBC.Loan) (ty_b : SymTy) : SymVal → Prop where
  | borrowShr : SymValContainsBorrowShrTy ℓ ty_b (.borrowShr ℓ ty_b)
  | box {inner} : SymValContainsBorrowShrTy ℓ ty_b inner → SymValContainsBorrowShrTy ℓ ty_b (.box inner)
  | borrowMut {ℓ' inner} : SymValContainsBorrowShrTy ℓ ty_b inner → SymValContainsBorrowShrTy ℓ ty_b (.borrowMut ℓ' inner)
  | loanShr {ℓ' inner} : SymValContainsBorrowShrTy ℓ ty_b inner → SymValContainsBorrowShrTy ℓ ty_b (.loanShr ℓ' inner)
  | tuple {fs f} : f ∈ fs → SymValContainsBorrowShrTy ℓ ty_b f → SymValContainsBorrowShrTy ℓ ty_b (.tuple fs)
  | variant {tid vid d fs f} : f ∈ fs → SymValContainsBorrowShrTy ℓ ty_b f → SymValContainsBorrowShrTy ℓ ty_b (.variant tid vid d fs)
  | array {et es e} : e ∈ es → SymValContainsBorrowShrTy ℓ ty_b e → SymValContainsBorrowShrTy ℓ ty_b (.array et es)
  | slice {et es e} : e ∈ es → SymValContainsBorrowShrTy ℓ ty_b e → SymValContainsBorrowShrTy ℓ ty_b (.slice et es)

/-- Occurrence predicate asserting `.borrowRes ℓ ty_b` occurs in a `SymVal`. -/
inductive SymValContainsBorrowResTy (ℓ : LLBC.Loan) (ty_b : SymTy) : SymVal → Prop where
  | borrowRes : SymValContainsBorrowResTy ℓ ty_b (.borrowRes ℓ ty_b)
  | box {inner} : SymValContainsBorrowResTy ℓ ty_b inner → SymValContainsBorrowResTy ℓ ty_b (.box inner)
  | borrowMut {ℓ' inner} : SymValContainsBorrowResTy ℓ ty_b inner → SymValContainsBorrowResTy ℓ ty_b (.borrowMut ℓ' inner)
  | loanShr {ℓ' inner} : SymValContainsBorrowResTy ℓ ty_b inner → SymValContainsBorrowResTy ℓ ty_b (.loanShr ℓ' inner)
  | tuple {fs f} : f ∈ fs → SymValContainsBorrowResTy ℓ ty_b f → SymValContainsBorrowResTy ℓ ty_b (.tuple fs)
  | variant {tid vid d fs f} : f ∈ fs → SymValContainsBorrowResTy ℓ ty_b f → SymValContainsBorrowResTy ℓ ty_b (.variant tid vid d fs)
  | array {et es e} : e ∈ es → SymValContainsBorrowResTy ℓ ty_b e → SymValContainsBorrowResTy ℓ ty_b (.array et es)
  | slice {et es e} : e ∈ es → SymValContainsBorrowResTy ℓ ty_b e → SymValContainsBorrowResTy ℓ ty_b (.slice et es)

abbrev symValContainsSymTy (σ : SymId) (τ' : SymTy) (v : SymVal) : Prop :=
  SymValContainsSymTy σ τ' v

abbrev symValContainsSymBTy (σ : SymId) (τ' : SymTy) (v : SymVal) : Prop :=
  SymValContainsSymBTy σ τ' v

abbrev symValContainsBorrowShrLeaf (ℓ : LLBC.Loan) (v : SymVal) : Prop :=
  SymValContainsBorrowShrLeaf ℓ v

abbrev symValContainsBorrowShrTy (ℓ : LLBC.Loan) (ty_b : SymTy) (v : SymVal) : Prop :=
  SymValContainsBorrowShrTy ℓ ty_b v

abbrev symValContainsBorrowResTy (ℓ : LLBC.Loan) (ty_b : SymTy) (v : SymVal) : Prop :=
  SymValContainsBorrowResTy ℓ ty_b v

theorem symValContainsBorrowShrLeaf_iff_exists_ty {ℓ : LLBC.Loan} {v : SymVal} :
    symValContainsBorrowShrLeaf ℓ v ↔ ∃ ty_b, symValContainsBorrowShrTy ℓ ty_b v := by
  constructor
  · intro h; induction h with
    | borrowShr => exact ⟨_, .borrowShr⟩
    | box _ ih => rcases ih with ⟨ty_b, h'⟩; exact ⟨ty_b, .box h'⟩
    | borrowMut _ ih => rcases ih with ⟨ty_b, h'⟩; exact ⟨ty_b, .borrowMut h'⟩
    | loanShr _ ih => rcases ih with ⟨ty_b, h'⟩; exact ⟨ty_b, .loanShr h'⟩
    | tuple hf _ ih => rcases ih with ⟨ty_b, h'⟩; exact ⟨ty_b, .tuple hf h'⟩
    | variant hf _ ih => rcases ih with ⟨ty_b, h'⟩; exact ⟨ty_b, .variant hf h'⟩
    | array hf _ ih => rcases ih with ⟨ty_b, h'⟩; exact ⟨ty_b, .array hf h'⟩
    | slice hf _ ih => rcases ih with ⟨ty_b, h'⟩; exact ⟨ty_b, .slice hf h'⟩
  · rintro ⟨_, h⟩; induction h with
    | borrowShr => exact .borrowShr
    | box _ ih => exact .box ih
    | borrowMut _ ih => exact .borrowMut ih
    | loanShr _ ih => exact .loanShr ih
    | tuple hf _ ih => exact .tuple hf ih
    | variant hf _ ih => exact .variant hf ih
    | array hf _ ih => exact .array hf ih
    | slice hf _ ih => exact .slice hf ih

theorem containsBorrowRes_eq_true_iff_exists_ty {ℓ : LLBC.Loan} {v : SymVal} :
    v.containsBorrowRes ℓ = true ↔ ∃ ty_b, symValContainsBorrowResTy ℓ ty_b v := by
  constructor
  · induction v using SymVal.ind with
    | borrowRes ℓ' ty_b =>
      intro h; simp only [SymVal.containsBorrowRes, beq_iff_eq] at h; subst h; exact ⟨ty_b, .borrowRes⟩
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      intro h; obtain ⟨ty_b, h'⟩ := ih (by simpa [SymVal.containsBorrowRes] using h)
      first | exact ⟨ty_b, .box h'⟩ | exact ⟨ty_b, .borrowMut h'⟩ | exact ⟨ty_b, .loanShr h'⟩
    | tuple _ ih | variant _ _ _ _ ih | array _ _ ih | slice _ _ ih =>
      intro h
      simp only [SymVal.containsBorrowRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
      rcases h with ⟨f, hf, hc⟩; obtain ⟨ty_b, h'⟩ := ih f hf hc
      first | exact ⟨ty_b, .tuple hf h'⟩ | exact ⟨ty_b, .variant hf h'⟩
            | exact ⟨ty_b, .array hf h'⟩ | exact ⟨ty_b, .slice hf h'⟩
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | borrowShr _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      intro h; simp [SymVal.containsBorrowRes] at h
  · rintro ⟨_, h⟩; induction h with
    | borrowRes => simp [SymVal.containsBorrowRes]
    | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsBorrowRes] using ih
    | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
      simp only [SymVal.containsBorrowRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hf, ih⟩

/-- Occurrence of typed `(σ, τ')` as `.sym` in `Ω.locals`, `Ω.anons`, or `Ω.abs` (`.borrowMut` or `.loanShr`). -/
def SymStateContainsEnvSymTy (Ω : SymState) (σ : SymId) (τ' : SymTy) : Prop :=
  (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsSymTy σ τ' v) ∨
  (∃ u v, Ω.getAnon? u = some v ∧ symValContainsSymTy σ τ' v) ∨
  (∃ A ∈ Ω.abs,
    (∃ ℓ v, .borrowMut ℓ v ∈ A.entries ∧ symValContainsSymTy σ τ' v) ∨
    (∃ ℓ snap, .loanShr ℓ snap ∈ A.entries ∧ symValContainsSymTy σ τ' snap))

/-- Occurrence of typed `(σ, τ')` as `.symB` in `Ω.locals`, `Ω.anons`, or `Ω.abs` (`.borrowMut` or `.loanShr`). -/
def SymStateContainsEnvSymBTy (Ω : SymState) (σ : SymId) (τ' : SymTy) : Prop :=
  (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsSymBTy σ τ' v) ∨
  (∃ u v, Ω.getAnon? u = some v ∧ symValContainsSymBTy σ τ' v) ∨
  (∃ A ∈ Ω.abs,
    (∃ ℓ v, .borrowMut ℓ v ∈ A.entries ∧ symValContainsSymBTy σ τ' v) ∨
    (∃ ℓ snap, .loanShr ℓ snap ∈ A.entries ∧ symValContainsSymBTy σ τ' snap))

/-- Helper lifting `sglob.StaticLoansWf m` to the crate-global filtered map used by `SymEnvCoherence.staticLoansWf`. -/
theorem StaticGlobalEnv.StaticLoansWf_filter_of_all (sglob : StaticGlobalEnv T GF Eff pc)
    {staticLoans : Std.ExtTreeMap LLBC.Loan Aeneas.Sym.SymTy compare}
    (h : sglob.StaticLoansWf staticLoans) :
    sglob.StaticLoansWf (staticLoans.filter (fun ℓ _ => sglob.entries.any (fun e => e.staticLoan == ℓ))) :=
  fun ℓ symTy hget => h ℓ symTy (by
    rw [Std.ExtTreeMap.getElem?_filter'] at hget
    cases h0 : staticLoans[ℓ]? <;> simp_all [Option.filter])

private theorem symState_extTreeMap_mem_contains_of_getElem?_eq_some {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] (base : Std.ExtTreeMap α β cmp) {k : α} {v : β}
    (h : base[k]? = some v) : base.contains k = true := by
  have hi := Option.isSome_of_eq_some h
  rw [← Std.ExtTreeMap.mem_iff_contains]
  exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr hi

private theorem symState_getElem?_foldl_ghost_none {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (base : Std.ExtTreeMap α β cmp) :
    ∀ (ps : List (α × β)) (k : α),
      base[k]? = none →
      (∀ p ∈ ps, p.1 ≠ k) →
      (ps.foldl (fun (m : Std.ExtTreeMap α β cmp) (p : α × β) =>
        if m.contains p.1 then m else m.insert p.1 p.2) base)[k]? = none
  | [], _, hbase, _ => hbase
  | (k', v') :: rest, k, hbase, hne => by
    dsimp only [List.foldl_cons]
    have hk : k' ≠ k := hne (k', v') (.head _)
    have hrest : ∀ p ∈ rest, p.1 ≠ k := fun p hp => hne p (.tail _ hp)
    split
    · exact symState_getElem?_foldl_ghost_none base rest k hbase hrest
    · refine symState_getElem?_foldl_ghost_none (base.insert k' v') rest k ?_ hrest
      rw [Std.ExtTreeMap.getElem?_insert]
      simp [mt Std.LawfulEqCmp.eq_of_compare hk, hbase]

private theorem symState_getElem?_foldl_ghost_some {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (base : Std.ExtTreeMap α β cmp) :
    ∀ (ps : List (α × β)) (k : α) (v : β),
      base[k]? = some v →
      (ps.foldl (fun (m : Std.ExtTreeMap α β cmp) (p : α × β) =>
        if m.contains p.1 then m else m.insert p.1 p.2) base)[k]? = some v
  | [], _, _, hbase => hbase
  | (k', v') :: rest, k, v, hbase => by
    dsimp only [List.foldl_cons]
    split
    · exact symState_getElem?_foldl_ghost_some base rest k v hbase
    · rename_i hnc
      refine symState_getElem?_foldl_ghost_some (base.insert k' v') rest k v ?_
      rw [Std.ExtTreeMap.getElem?_insert]
      split
      · rename_i hcmp
        have heq : k' = k := Std.LawfulEqCmp.eq_of_compare hcmp
        subst heq
        exact absurd (symState_extTreeMap_mem_contains_of_getElem?_eq_some base hbase) hnc
      · exact hbase

private theorem symState_getElem?_foldl_ghost_eq_some_of_mem {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (ext base : Std.ExtTreeMap α β cmp) :
    ∀ (ps : List (α × β)) (k : α) (v : β),
      (∀ p ∈ ps, ext[p.1]? = some p.2) →
      (k, v) ∈ ps →
      base[k]? = none →
      (ps.foldl (fun (m : Std.ExtTreeMap α β cmp) (p : α × β) =>
        if m.contains p.1 then m else m.insert p.1 p.2) base)[k]? = some v
  | [], _, _, _, hm, _ => by cases hm
  | (k', v') :: rest, k, v, hsub, hmem, hbase => by
    dsimp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htl
    · have hnc : base.contains k' = false := by
        rw [← Bool.not_eq_true, Std.ExtTreeMap.mem_iff_contains.symm,
          Std.ExtTreeMap.mem_iff_isSome_getElem?, hbase]
        simp
      simp only [hnc, Bool.false_eq_true, ↓reduceIte]
      have hins : (base.insert k' v')[k']? = some v' := by simp [Std.ReflCmp.compare_self]
      exact symState_getElem?_foldl_ghost_some (base.insert k' v') rest k' v' hins
    · split
      · exact symState_getElem?_foldl_ghost_eq_some_of_mem ext base rest k v (fun p hp => hsub p (.tail _ hp)) htl hbase
      · by_cases heq : k' = k
        · subst heq
          have hv : v' = v := by
            have h1 := hsub (k', v') (.head _)
            have h2 := hsub (k', v) (.tail _ htl)
            rw [h1] at h2; cases h2; rfl
          subst hv
          exact symState_getElem?_foldl_ghost_some (base.insert k' v') rest k' v'
            (by simp [Std.ReflCmp.compare_self])
        · refine symState_getElem?_foldl_ghost_eq_some_of_mem ext (base.insert k' v') rest k v
            (fun p hp => hsub p (.tail _ hp)) htl ?_
          rw [Std.ExtTreeMap.getElem?_insert]
          simp [mt Std.LawfulEqCmp.eq_of_compare heq, hbase]

/-- Overlay ghost caller `'static` shared loans `ext` onto `Ω.staticLoans` without altering
    `locals`, `anons`, `abs`, or existing entries in `Ω.staticLoans` (`[P1-3]`). -/
def _root_.Aeneas.Sym.SymState.withGhostStaticLoans (Ω : SymState)
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) : SymState :=
  { Ω with staticLoans := ext.foldl (fun m ℓ ty => if m.contains ℓ then m else m.insert ℓ ty) Ω.staticLoans }

@[simp] theorem SymState.withGhostStaticLoans_empty (Ω : SymState) :
    Ω.withGhostStaticLoans (∅ : Std.ExtTreeMap LLBC.Loan SymTy compare) = Ω := by
  cases Ω; simp only [SymState.withGhostStaticLoans, Std.ExtTreeMap.foldl_eq_foldl_toList]
  have hem : (∅ : Std.ExtTreeMap LLBC.Loan SymTy compare).toList = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_empty] at hp; cases hp
  rw [hem]; rfl

@[simp] theorem SymState.withGhostStaticLoans_locals (Ω : SymState) (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) :
    (Ω.withGhostStaticLoans ext).locals = Ω.locals := rfl
@[simp] theorem SymState.withGhostStaticLoans_anons (Ω : SymState) (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) :
    (Ω.withGhostStaticLoans ext).anons = Ω.anons := rfl
@[simp] theorem SymState.withGhostStaticLoans_abs (Ω : SymState) (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) :
    (Ω.withGhostStaticLoans ext).abs = Ω.abs := rfl
@[simp] theorem SymState.withGhostStaticLoans_getLocal? (Ω : SymState) (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) (x : LocalId) :
    (Ω.withGhostStaticLoans ext).getLocal? x = Ω.getLocal? x := rfl
@[simp] theorem SymState.withGhostStaticLoans_getAnon? (Ω : SymState) (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) (u : LLBC.Unnamed) :
    (Ω.withGhostStaticLoans ext).getAnon? u = Ω.getAnon? u := rfl
@[simp] theorem SymState.withGhostStaticLoans_findAbs? (Ω : SymState) (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) (aid : AbsId) :
    (Ω.withGhostStaticLoans ext).findAbs? aid = Ω.findAbs? aid := rfl
@[simp] theorem SymState.withGhostStaticLoans_containsSym (Ω : SymState) (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) (σ : SymId) :
    (Ω.withGhostStaticLoans ext).containsSym σ ↔ Ω.containsSym σ := Iff.rfl
@[simp] theorem SymState.withGhostStaticLoans_containsSymB (Ω : SymState) (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) (σ : SymId) :
    (Ω.withGhostStaticLoans ext).containsSymB σ ↔ Ω.containsSymB σ := Iff.rfl

theorem SymState.withGhostStaticLoans_getStaticLoan?_preserved (Ω : SymState)
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) {ℓ : LLBC.Loan} {ty : SymTy}
    (h : Ω.getStaticLoan? ℓ = some ty) :
    (Ω.withGhostStaticLoans ext).getStaticLoan? ℓ = some ty := by
  dsimp only [SymState.withGhostStaticLoans, SymState.getStaticLoan?] at h ⊢
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  exact symState_getElem?_foldl_ghost_some Ω.staticLoans ext.toList ℓ ty h

theorem SymState.withGhostStaticLoans_getStaticLoan?_none (Ω : SymState)
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) {ℓ : LLBC.Loan}
    (hΩ : Ω.getStaticLoan? ℓ = none) (hext : ext[ℓ]? = none) :
    (Ω.withGhostStaticLoans ext).getStaticLoan? ℓ = none := by
  dsimp only [SymState.withGhostStaticLoans, SymState.getStaticLoan?] at hΩ ⊢
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  refine symState_getElem?_foldl_ghost_none Ω.staticLoans ext.toList ℓ hΩ fun p hp heq => ?_
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, heq, hext] at hp
  cases hp

theorem SymState.withGhostStaticLoans_getStaticLoan?_of_mem (Ω : SymState)
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) {ℓ : LLBC.Loan} {ty : SymTy}
    (hΩ : Ω.getStaticLoan? ℓ = none) (hext : ext[ℓ]? = some ty) :
    (Ω.withGhostStaticLoans ext).getStaticLoan? ℓ = some ty := by
  dsimp only [SymState.withGhostStaticLoans, SymState.getStaticLoan?] at hΩ ⊢
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  exact symState_getElem?_foldl_ghost_eq_some_of_mem ext Ω.staticLoans ext.toList ℓ ty
    (fun p hp => Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
    (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hext) hΩ

theorem SymState.withGhostStaticLoans_substLoan (Ω : SymState)
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) (ℓ_new ℓ_old : LLBC.Loan) :
    (Ω.withGhostStaticLoans ext).substLoan ℓ_new ℓ_old =
      (Ω.substLoan ℓ_new ℓ_old).withGhostStaticLoans ext := rfl

theorem SymState.withGhostStaticLoans_staticSigValid {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    (hstat : StaticGlobalSigValid Ω sglobSig)
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) :
    StaticGlobalSigValid (Ω.withGhostStaticLoans ext) sglobSig := fun gid entry hsg =>
  ⟨SymState.withGhostStaticLoans_getStaticLoan?_preserved Ω ext (hstat gid entry hsg).1,
   (hstat gid entry hsg).2⟩

theorem SymState.withGhostStaticLoans_hole_read? (Ω : SymState)
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) (h : SymHole) :
    h.read? (Ω.withGhostStaticLoans ext) = h.read? Ω := by
  cases h <;> rfl

theorem SymState.withGhostStaticLoans_readTarget_read? (Ω : SymState)
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) {t : SymReadTarget}
    (ht : t.isHoleTarget = true) :
    t.read? (Ω.withGhostStaticLoans ext) = t.read? Ω := by
  cases t with
  | symHole _ | absHole _ _ _ => rfl
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

theorem SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff (Ω : SymState)
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) (ℓ : LLBC.Loan) {t : SymReadTarget}
    (ht : t.isHoleTarget = true) :
    findLoanShr? (Ω.withGhostStaticLoans ext) ℓ = some t ↔ findLoanShr? Ω ℓ = some t := by
  unfold findLoanShr?
  dsimp only [SymState.withGhostStaticLoans, SymState.getLocal?, SymState.getAnon?, SymState.findAbs?]
  cases Ω.locals.toList.findSome? _ with
  | some _ => exact Iff.rfl
  | none =>
    cases Ω.anons.toList.findSome? _ with
    | some _ => exact Iff.rfl
    | none =>
      cases Ω.abs.findSome? _ with
      | some _ => exact Iff.rfl
      | none =>
        dsimp only
        constructor
        · intro h; simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, rfl⟩; simp [SymReadTarget.isHoleTarget] at ht
        · intro h; simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, rfl⟩; simp [SymReadTarget.isHoleTarget] at ht

theorem SymState.withGhostStaticLoans_loanFresh (Ω : SymState)
    (ext : Std.ExtTreeMap LLBC.Loan SymTy compare) {ℓ : LLBC.Loan}
    (hf : Ω.LoanFresh ℓ) (hext : ext[ℓ]? = none) :
    (Ω.withGhostStaticLoans ext).LoanFresh ℓ := by
  rintro (h1 | h2 | hstat | h4)
  · exact hf (Or.inl h1)
  · exact hf (Or.inr (Or.inl h2))
  · have hn := SymState.withGhostStaticLoans_getStaticLoan?_none Ω ext hf.getStaticLoan?_eq_none hext
    rw [Option.isSome_iff_exists] at hstat; rcases hstat with ⟨ty, hty⟩; rw [hn] at hty; cases hty
  · exact hf (Or.inr (Or.inr (Or.inr h4)))

/-- Typed plain-`.sym σ τ₀` occurrence predicate inside recursive `SymBInnerSnap` (`[P1-3]`). -/
def SymBInnerContainsSymTy (σ : SymId) (τ₀ : SymTy) : SymBInnerSnap → Prop
  | .none => False
  | .shr v_in _ sub _ _ _ => symValContainsSymTy σ τ₀ v_in ∨ SymBInnerContainsSymTy σ τ₀ sub
  | .fields ss => ∃ (s : SymBInnerSnap), ∃ (_ : s ∈ ss), SymBInnerContainsSymTy σ τ₀ s
termination_by s => sizeOf s
decreasing_by
  all_goals simp_wf
  all_goals try (have := list_mem_sizeOf_lt ‹_›; omega)
  all_goals omega

theorem SymBInnerContainsSymTy.containsPlainSym {σ : SymId} {τ₀ : SymTy} :
    ∀ {s : SymBInnerSnap}, SymBInnerContainsSymTy σ τ₀ s → s.containsPlainSym σ = true := by
  intro s h; induction s using SymBInnerSnap.ind with
  | none => simp [SymBInnerContainsSymTy] at h
  | shr v_in _ _ hns hnl hcm ih =>
    rw [SymBInnerContainsSymTy] at h; rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_true]
    rcases h with hv | hs
    · left; clear ih hns hnl hcm; induction hv with
      | sym => rw [SymVal.containsSym.eq_def]; simp
      | box _ ihv | borrowMut _ ihv | loanShr _ ihv => rw [SymVal.containsSym.eq_def]; exact ihv
      | tuple hf _ ihv | variant hf _ ihv | array hf _ ihv | slice hf _ ihv =>
        rw [SymVal.containsSym.eq_def]; dsimp only; exact List.any_eq_true.mpr ⟨⟨_, hf⟩, List.mem_attach _ _, ihv⟩
    · right; exact ih hs
  | fields ss ih =>
    rw [SymBInnerContainsSymTy] at h
    rcases h with ⟨f, hf, hcf⟩; rw [SymBInnerSnap.containsPlainSym.eq_def]
    exact List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach _ _, ih f hf hcf⟩

mutual
  /-- Recursive `EvalSymVal` coherence for inner shared-borrow snapshots in `SymBValEntry.inner` (`[P1-3]`). -/
  def SymBInnerCoherent {krate : Crate} {fd : FunDecl} (opaqueAdts : List TypeDeclId)
      (ctx : PolyTyCtx Eff krate fd) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) (vals : SymValEnv ctx) : SymBInnerSnap → SymVal → SymTy → Prop
    | .none, _, _ => True
    | .shr v_in _ sub _ _ _, _, τ =>
      match ovsStripPatternsCore τ with
      | .ref _ innerTy .Shared =>
        (∃ a_in : ctx.carrier innerTy, EvalSymVal krate opaqueAdts ctx sglobSig Ω vals v_in innerTy a_in) ∧
        SymBInnerCoherent opaqueAdts ctx sglobSig Ω vals sub v_in innerTy
      | _ => True
    | .fields ss, v_sym, τ =>
      match v_sym, ovsStripPatternsCore τ with
      | .box inner, .box innerTy =>
        match ss with | [s] => SymBInnerCoherent opaqueAdts ctx sglobSig Ω vals s inner innerTy | _ => True
      | .borrowMut _ inner, .ref _ innerTy .Mut =>
        match ss with | [s] => SymBInnerCoherent opaqueAdts ctx sglobSig Ω vals s inner innerTy | _ => True
      | .tuple fs, .tuple τs =>
        if ss.length == fs.length && fs.length == τs.length then SymBInnerCoherentList opaqueAdts ctx sglobSig Ω vals ss fs τs else True
      | .tuple fs, .adt id rs ts cs trs =>
        match structFieldSymTys? krate id rs ts cs trs with
        | some fTys => if ss.length == fs.length && fs.length == fTys.length then SymBInnerCoherentList opaqueAdts ctx sglobSig Ω vals ss fs fTys else True
        | none => True
      | .variant tyId vid disc fs, .adt tyId' rs ts cs trs =>
        if tyId == tyId' then match enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | some vTys => if ss.length == fs.length && fs.length == vTys.length then SymBInnerCoherentList opaqueAdts ctx sglobSig Ω vals ss fs vTys else True
          | none => True
        else True
      | .array _ es, .array elemTy' _ | .slice _ es, .slice elemTy' | .slice _ es, .array elemTy' _ =>
        if ss.length == es.length then SymBInnerCoherentList opaqueAdts ctx sglobSig Ω vals ss es (List.replicate es.length elemTy') else True
      | _, _ => True
  termination_by snap _ _ => sizeOf snap
  decreasing_by all_goals simp_wf; all_goals omega

  def SymBInnerCoherentList {krate : Crate} {fd : FunDecl} (opaqueAdts : List TypeDeclId)
      (ctx : PolyTyCtx Eff krate fd) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) (vals : SymValEnv ctx) : List SymBInnerSnap → List SymVal → List SymTy → Prop
    | [], [], [] => True
    | s :: ss, f :: fs, t :: ts =>
      SymBInnerCoherent opaqueAdts ctx sglobSig Ω vals s f t ∧ SymBInnerCoherentList opaqueAdts ctx sglobSig Ω vals ss fs ts
    | _, _, _ => True
  termination_by ss => sizeOf ss
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- Single-type-per-static-loan invariant on `vals.stat` (`[P1-B107-2]`):
    no dynamic `'static` loan `ℓ` binds two distinct symbolic types in `vals.stat`. -/
def _root_.Aeneas.Sym.SymValEnv.StatTypeUniq {Eff : _root_.ITree.Effect.{0}} {krate : Crate}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} (vals : SymValEnv ctx) : Prop :=
  ∀ ℓ τ₁ τ₂, vals.stat ℓ τ₁ ≠ none → vals.stat ℓ τ₂ ≠ none → τ₁ = τ₂

/-- Full Layer-1 / Layer-2 / Layer-3 symbolic environment coherence (`M47a` §5.2.2). -/
structure SymEnvCoherence {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId)
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    (sglob : StaticGlobalEnv T GF Eff pc)
    (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (env_exec : SymExecEnv ctx) (vals_symB : SymValEnv ctx := env_exec.vals)
    (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare := ∅) : Prop where
  staticSigValid : StaticGlobalSigValid Ω sglobSig
  staticLoansWf  : sglob.StaticLoansWf (Ω.staticLoans.filter (fun ℓ _ => sglob.entries.any (fun e => e.staticLoan == ℓ)))
  symCoherent :
    ∀ (σ : SymId) (τ' : SymTy),
      SymStateContainsEnvSymTy Ω σ τ' →
      (∃ (H : HiTyRel T GF Eff pc) (hres : env.resolve? τ' = some H)
        (a_hi : H.HiTy) (a_l1 : ctx.carrier τ'),
        Γ.Binds σ H a_hi ∧
        env_exec.vals σ τ' = some a_l1 ∧
        bridge.rel τ' H hres a_l1 a_hi) ∨
      (∃ (elemTy' : SymTy) (len : Nat)
        (H : HiTyRel T GF Eff pc) (hres : env.resolve? (.array elemTy' len) = some H)
        (a_hi : H.HiTy) (a_sl : ctx.carrier (.slice elemTy')) (a_arr : ctx.carrier (.array elemTy' len)),
        τ' = .slice elemTy' ∧
        Γ.Binds σ H a_hi ∧
        env_exec.vals σ (.slice elemTy') = some a_sl ∧
        env_exec.vals σ (.array elemTy' len) = some a_arr ∧
        (cast (ctx.carrier_slice elemTy') a_sl).length = len ∧
        cast (ctx.carrier_array elemTy' len) a_arr = cast (ctx.carrier_slice elemTy') a_sl ∧
        bridge.rel (.array elemTy' len) H hres a_arr a_hi)
  symBCoherent :
    ∀ (σ : SymId) (τ' : SymTy),
      SymStateContainsEnvSymBTy Ω σ τ' →
      (∃ (e : SymBValEntry) (a_l1 : ctx.carrier τ') (heq : ctx.carrier e.origTy = ctx.carrier τ'),
        Γ_symB.get? σ = some e ∧
        e.origTy = τ' ∧
        env_exec.vals σ τ' = some a_l1 ∧
        EvalSymVal krate opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB
          e.valSym e.origTy (cast heq.symm a_l1)) ∨
      (∃ (elemTy' : SymTy) (len : Nat) (e : SymBValEntry)
        (a_sl : ctx.carrier (.slice elemTy')) (a_arr : ctx.carrier (.array elemTy' len))
        (heq : ctx.carrier e.origTy = ctx.carrier (.array elemTy' len)),
        τ' = .slice elemTy' ∧
        e.origTy.eqUpToErasedRegions (.array elemTy' len) = true ∧
        Γ_symB.get? σ = some e ∧
        env_exec.vals σ (.slice elemTy') = some a_sl ∧
        env_exec.vals σ (.array elemTy' len) = some a_arr ∧
        (cast (ctx.carrier_slice elemTy') a_sl).length = len ∧
        cast (ctx.carrier_array elemTy' len) a_arr = cast (ctx.carrier_slice elemTy') a_sl ∧
        EvalSymVal krate opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB
          e.valSym e.origTy (cast heq.symm a_arr))
  symBPlainSymCoherent :
    ∀ (σ_b : SymId) (e : SymBValEntry) (σ : SymId) (τ₀ : SymTy),
      Ω.containsSymB σ_b →
      Γ_symB.get? σ_b = some e →
      (SymValContainsSymTy σ τ₀ e.valSym ∨ SymBInnerContainsSymTy σ τ₀ e.inner) →
      (∃ (H : HiTyRel T GF Eff pc) (hres : env.resolve? τ₀ = some H)
        (a_hi : H.HiTy) (a_l1 : ctx.carrier τ₀),
        Γ.Binds σ H a_hi ∧
        vals_symB σ τ₀ = some a_l1 ∧
        bridge.rel τ₀ H hres a_l1 a_hi) ∨
      (∃ (elemTy' : SymTy) (len : Nat)
        (H : HiTyRel T GF Eff pc) (hres : env.resolve? (.array elemTy' len) = some H)
        (a_hi : H.HiTy) (a_sl : ctx.carrier (.slice elemTy')) (a_arr : ctx.carrier (.array elemTy' len)),
        τ₀ = .slice elemTy' ∧
        Γ.Binds σ H a_hi ∧
        vals_symB σ (.slice elemTy') = some a_sl ∧
        vals_symB σ (.array elemTy' len) = some a_arr ∧
        (cast (ctx.carrier_slice elemTy') a_sl).length = len ∧
        cast (ctx.carrier_array elemTy' len) a_arr = cast (ctx.carrier_slice elemTy') a_sl ∧
        bridge.rel (.array elemTy' len) H hres a_arr a_hi)
  symBInnerCoherent :
    ∀ (σ_b : SymId) (e : SymBValEntry),
      Ω.containsSymB σ_b →
      Γ_symB.get? σ_b = some e →
      SymBInnerCoherent opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB
        e.inner e.valSym e.origTy
  pinCoherent :
    ∀ (ℓ_root : LLBC.Loan) (snap : SymVal) (H : HiTyRel T GF Eff pc)
      (a_hi : H.HiTy) (w : H.ShrWit) (u : LLBCVal),
      (∃ h : SymHole, h.read? Ω = some (.loanShr ℓ_root snap)) →
      S.Pins (L ℓ_root) H a_hi w u →
      ∃ (τ_s : SymTy) (hres : env.resolve? τ_s = some H) (a_l1 : ctx.carrier τ_s),
        bridge.rel τ_s H hres a_l1 a_hi ∧
        EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals snap τ_s a_l1
  sglobCoherent :
    ∀ (gid : GlobalDeclId) (entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd ctx),
      sglobSig gid = some entry →
      ∃ (eg : Aeneas.IrisWP.StaticGlobalEntry T GF Eff pc)
        (hsym : entry.symTy = eg.symTy),
        sglob.lookup? gid = some eg ∧
        entry.loanId = eg.staticLoan ∧
        L eg.staticLoan = eg.staticLoan ∧
        (∀ hres : env.resolve? eg.symTy = some eg.H,
          bridge.rel eg.symTy eg.H hres (cast (congrArg ctx.carrier hsym) entry.layer1) eg.hiVal)
  shrLoanSnapEval :
    ∀ (ℓ : LLBC.Loan) (ty_b τ : SymTy),
      ((∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
       (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
       (∃ A ∈ Ω.abs,
         (.borrowShr ℓ ty_b ∈ A.entries) ∨
         (∃ ℓ' v, .loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
         (∃ ℓ' v, .borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v))) →
      ty_b.eqUpToErasedRegions τ = true →
      ctx.carrier ty_b = ctx.carrier τ →
      (∃ t_loan snap, findLoanShr? Ω ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
        t_loan.read? Ω = some (.loanShr ℓ snap) ∧
        ∃ a_snap, EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals snap τ a_snap) ∨
      (∃ gid entry, sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
        entry.symTy.eqUpToRegions τ = true ∧ ctx.carrier entry.symTy = ctx.carrier τ) ∨
      (∃ ty_s a_st, Ω.getStaticLoan? ℓ = some ty_s ∧
        (∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ) ∧
        env_exec.vals.stat ℓ ty_s = some a_st ∧
        ty_s.eqUpToRegions τ = true ∧ ctx.carrier ty_s = ctx.carrier τ)
  resLoanSnapEval :
    ∀ (ℓ : LLBC.Loan) (ty_b τ : SymTy),
      ((∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty_b v) ∨
       (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty_b v)) →
      ty_b.eqUpToErasedRegions τ = true →
      ctx.carrier ty_b = ctx.carrier τ →
      ∃ t_loan snap, findLoanShr? Ω ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
        t_loan.read? Ω = some (.loanShr ℓ snap) ∧
        ∃ a_snap, EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals snap τ a_snap

private theorem evalSymValList_of_forall {Eff : _root_.ITree.Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω : SymState) (Γ_l1 : SymValEnv ctx)
    (elemTy : SymTy) :
    ∀ es : List SymVal,
      (∀ e ∈ es, ∃ a : ctx.carrier elemTy, EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ_l1 e elemTy a) →
      ∃ as' : List (ctx.carrier elemTy), EvalSymValList krate opaqueAdts ctx sglobSig Ω Γ_l1 es elemTy as'
  | [], _ => ⟨[], .nil elemTy⟩
  | e :: es, h => by
    obtain ⟨a, ha⟩ := h e (.head _)
    obtain ⟨as', has'⟩ := evalSymValList_of_forall ctx sglobSig Ω Γ_l1 elemTy es (fun g hg => h g (.tail _ hg))
    exact ⟨a :: as', .cons ha has'⟩

private theorem evalSymValTuple_of_forall {Eff : _root_.ITree.Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω : SymState) (Γ_l1 : SymValEnv ctx) :
    ∀ (vs : List SymVal) (τs : List SymTy),
      vs.length = τs.length →
      (∀ p ∈ vs.zip τs, ∃ a : ctx.carrier p.2, EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ_l1 p.1 p.2 a) →
      ∃ tup : rightProdType (τs.map ctx.carrier), EvalSymValTuple krate opaqueAdts ctx sglobSig Ω Γ_l1 vs τs tup
  | [], [], _, _ => ⟨(), .nil⟩
  | [v], [τ], _, h => by
    obtain ⟨a, ha⟩ := h (v, τ) (by simp)
    exact ⟨a, .single ha⟩
  | v₁ :: v₂ :: vs, τ₁ :: τ₂ :: τs, hlen, h => by
    have hlen' : (v₂ :: vs).length = (τ₂ :: τs).length := Nat.succ.inj hlen
    obtain ⟨a₁, ha₁⟩ := h (v₁, τ₁) (by simp)
    obtain ⟨tl, htl⟩ := evalSymValTuple_of_forall ctx sglobSig Ω Γ_l1 (v₂ :: vs) (τ₂ :: τs) hlen'
      (fun p hp => h p (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp))
    exact ⟨(a₁, tl), .cons ha₁ htl⟩
  | _ :: _, [], hlen, _ | [], _ :: _, hlen, _ => by simp at hlen

private theorem evalSymVal_from_typed_aux {Eff : _root_.ITree.Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω : SymState) (Γ_l1 : SymValEnv ctx)
    (v : SymVal) (τ : SymTy) (hty : SymValTypedForEval krate opaqueAdts ctx Γ_l1 v τ) :
    (∀ σ τ₀, symValContainsSymTy σ τ₀ v → ∃ a', Γ_l1 σ τ₀ = some a') →
    (∀ σ τ₀, symValContainsSymBTy σ τ₀ v → ∃ a', Γ_l1 σ τ₀ = some a') →
    (∀ ℓ ty_b τ₀, symValContainsBorrowShrTy ℓ ty_b v →
      ty_b.eqUpToErasedRegions τ₀ = true → ctx.carrier ty_b = ctx.carrier τ₀ →
      (∃ t_loan snap, findLoanShr? Ω ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
        t_loan.read? Ω = some (.loanShr ℓ snap) ∧
        ∃ a_snap, EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ_l1 snap τ₀ a_snap) ∨
      (∃ gid entry, sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
        entry.symTy.eqUpToRegions τ₀ = true ∧ ctx.carrier entry.symTy = ctx.carrier τ₀) ∨
      (∃ ty_s a_st, Ω.getStaticLoan? ℓ = some ty_s ∧
        (∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ) ∧
        Γ_l1.stat ℓ ty_s = some a_st ∧
        ty_s.eqUpToRegions τ₀ = true ∧ ctx.carrier ty_s = ctx.carrier τ₀)) →
    (∀ ℓ ty_b τ₀, symValContainsBorrowResTy ℓ ty_b v →
      ty_b.eqUpToErasedRegions τ₀ = true → ctx.carrier ty_b = ctx.carrier τ₀ →
      ∃ t_loan snap, findLoanShr? Ω ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
        t_loan.read? Ω = some (.loanShr ℓ snap) ∧
        ∃ a_snap, EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ_l1 snap τ₀ a_snap) →
    ∃ a : ctx.carrier τ, EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ_l1 v τ a := by
  induction hty with
  | bool b => intro _ _ _ _; exact ⟨_, .bool b⟩
  | uint uty n h =>
    intro _ _ _ _
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_, .uint uty n u hu⟩
  | sint ity n h =>
    intro _ _ _ _
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_, .sint ity n i hi⟩
  | char c => intro _ _ _ _; exact ⟨_, .char c⟩
  | fnDef fp rs => intro _ _ _ _; exact ⟨_, .fnDef rfl (ctx.carrier_fnDef fp rs)⟩
  | boxDerefPtr bp innerTy innerTy' rk heq =>
    intro _ _ _ _
    exact ⟨_, .boxDerefPtr heq (ctx.carrier_rawPtr innerTy' rk)⟩
  | sym σ τ' τ heq hcar =>
    intro hsym _ _ _
    obtain ⟨a', hget⟩ := hsym σ τ' .sym
    exact ⟨_, .sym hget heq hcar⟩
  | symB σ τ' τ heq hcar =>
    intro _ hsymB _ _
    obtain ⟨a', hget⟩ := hsymB σ τ' .symB
    exact ⟨_, .symB hget heq hcar⟩
  | symSliceAsArray σ elemTy' elemTy len hbound heq hcar =>
    intro _ _ _ _
    obtain ⟨a', hget⟩ := Option.isSome_iff_exists.mp hbound
    exact ⟨_, .symSliceAsArray hget heq hcar⟩
  | symBSliceAsArray σ elemTy' elemTy len hbound heq hcar =>
    intro _ _ _ _
    obtain ⟨a', hget⟩ := Option.isSome_iff_exists.mp hbound
    exact ⟨_, .symBSliceAsArray hget heq hcar⟩
  | box _ ih =>
    intro hsym hsymB hshr hres
    obtain ⟨a, ha⟩ := ih (fun σ τ₀ h => hsym σ τ₀ (.box h)) (fun σ τ₀ h => hsymB σ τ₀ (.box h))
      (fun ℓ ty_b τ₀ h => hshr ℓ ty_b τ₀ (.box h))
      (fun ℓ ty_b τ₀ hr => hres ℓ ty_b τ₀ (.box hr))
    exact ⟨_, .box ha⟩
  | borrowMut _ ih =>
    intro hsym hsymB hshr hres
    obtain ⟨a, ha⟩ := ih (fun σ τ₀ h => hsym σ τ₀ (.borrowMut h)) (fun σ τ₀ h => hsymB σ τ₀ (.borrowMut h))
      (fun ℓ ty_b τ₀ h => hshr ℓ ty_b τ₀ (.borrowMut h))
      (fun ℓ ty_b τ₀ hr => hres ℓ ty_b τ₀ (.borrowMut hr))
    exact ⟨_, .borrowMut ha⟩
  | borrowShr ℓ ρ ty_b τ heq hcar =>
    intro _ _ hshr _
    rcases hshr ℓ ty_b τ .borrowShr heq hcar with
      ⟨t_loan, snap, hf, ht, hr, a_snap, hsn⟩ |
      ⟨gid, entry, hsg, rfl, heqTy, heqC⟩ |
      ⟨ty_s, a_st, hstat, hnotGlob, hget, heqTy, heqC⟩
    · exact ⟨_, .borrowShrLocal hf ht hr hsn⟩
    · exact ⟨_, .borrowShrStatic hsg rfl heqTy heqC⟩
    · exact ⟨_, .borrowShrDynStatic hstat hnotGlob hget heqTy heqC⟩
  | borrowRes ℓ ρ ty_b τ heq hcar =>
    intro _ _ _ hres
    obtain ⟨t_loan, snap, hf, ht, hr, a_snap, hsn⟩ := hres ℓ ty_b τ .borrowRes heq hcar
    exact ⟨_, .borrowRes hf ht hr hsn⟩
  | loanShr ℓ _ ih =>
    intro hsym hsymB hshr hres
    obtain ⟨a, ha⟩ := ih (fun σ τ₀ h => hsym σ τ₀ (.loanShr h)) (fun σ τ₀ h => hsymB σ τ₀ (.loanShr h))
      (fun ℓ' ty_b τ₀ h => hshr ℓ' ty_b τ₀ (.loanShr h))
      (fun ℓ' ty_b τ₀ hr => hres ℓ' ty_b τ₀ (.loanShr hr))
    exact ⟨_, .loanShr ha⟩
  | array heq hlen _ ih =>
    intro hsym hsymB hshr hres
    obtain ⟨as', has'⟩ := evalSymValList_of_forall ctx sglobSig Ω Γ_l1 _ _ fun e he =>
      ih e he (fun σ τ₀ hs => hsym σ τ₀ (.array he hs)) (fun σ τ₀ hs => hsymB σ τ₀ (.array he hs))
        (fun ℓ ty_b τ₀ hs => hshr ℓ ty_b τ₀ (.array he hs))
        (fun ℓ ty_b τ₀ hr => hres ℓ ty_b τ₀ (.array he hr))
    exact ⟨_, .array heq hlen has'⟩
  | slice heq _ ih =>
    intro hsym hsymB hshr hres
    obtain ⟨as', has'⟩ := evalSymValList_of_forall ctx sglobSig Ω Γ_l1 _ _ fun e he =>
      ih e he (fun σ τ₀ hs => hsym σ τ₀ (.slice he hs)) (fun σ τ₀ hs => hsymB σ τ₀ (.slice he hs))
        (fun ℓ ty_b τ₀ hs => hshr ℓ ty_b τ₀ (.slice he hs))
        (fun ℓ ty_b τ₀ hr => hres ℓ ty_b τ₀ (.slice he hr))
    exact ⟨_, .slice heq has'⟩
  | arrayAsSlice heq _ ih =>
    intro hsym hsymB hshr hres
    obtain ⟨as', has'⟩ := evalSymValList_of_forall ctx sglobSig Ω Γ_l1 _ _ fun e he =>
      ih e he (fun σ τ₀ hs => hsym σ τ₀ (.array he hs)) (fun σ τ₀ hs => hsymB σ τ₀ (.array he hs))
        (fun ℓ ty_b τ₀ hs => hshr ℓ ty_b τ₀ (.array he hs))
        (fun ℓ ty_b τ₀ hr => hres ℓ ty_b τ₀ (.array he hr))
    exact ⟨_, .arrayAsSlice heq has'⟩
  | sliceAsArray heq hlen _ ih =>
    intro hsym hsymB hshr hres
    obtain ⟨as', has'⟩ := evalSymValList_of_forall ctx sglobSig Ω Γ_l1 _ _ fun e he =>
      ih e he (fun σ τ₀ hs => hsym σ τ₀ (.slice he hs)) (fun σ τ₀ hs => hsymB σ τ₀ (.slice he hs))
        (fun ℓ ty_b τ₀ hs => hshr ℓ ty_b τ₀ (.slice he hs))
        (fun ℓ ty_b τ₀ hr => hres ℓ ty_b τ₀ (.slice he hr))
    exact ⟨_, .sliceAsArray heq hlen has'⟩
  | @tuple vs τs hlen _ ih =>
    intro hsym hsymB hshr hres
    obtain ⟨tup, htup⟩ := evalSymValTuple_of_forall ctx sglobSig Ω Γ_l1 vs τs hlen fun p hp =>
      have hmem1 : p.1 ∈ vs := (List.of_mem_zip hp).1
      ih p hp (fun σ τ₀ hs => hsym σ τ₀ (.tuple hmem1 hs))
        (fun σ τ₀ hs => hsymB σ τ₀ (.tuple hmem1 hs))
        (fun ℓ ty_b τ₀ hs => hshr ℓ ty_b τ₀ (.tuple hmem1 hs))
        (fun ℓ ty_b τ₀ hr => hres ℓ ty_b τ₀ (.tuple hmem1 hr))
    exact ⟨_, .tuple htup (ctx.carrier_tuple τs) rfl⟩
  | pattern _ ih =>
    intro hsym hsymB hshr hres
    obtain ⟨a, ha⟩ := ih hsym hsymB hshr hres
    exact ⟨_, .pattern ha (ctx.carrier_pattern _ _).symm⟩
  | @structAdt id rs ts cs trs vs fieldTys hfields hlen _ hpack ih =>
    intro hsym hsymB hshr hres
    obtain ⟨tup, htup⟩ := evalSymValTuple_of_forall ctx sglobSig Ω Γ_l1 vs fieldTys hlen fun p hp =>
      have hmem1 : p.1 ∈ vs := (List.of_mem_zip hp).1
      ih p hp (fun σ τ₀ hs => hsym σ τ₀ (.tuple hmem1 hs))
        (fun σ τ₀ hs => hsymB σ τ₀ (.tuple hmem1 hs))
        (fun ℓ ty_b τ₀ hs => hshr ℓ ty_b τ₀ (.tuple hmem1 hs))
        (fun ℓ ty_b τ₀ hr => hres ℓ ty_b τ₀ (.tuple hmem1 hr))
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hpack tup)
    exact ⟨a, .structAdt hfields htup ha⟩
  | @enumAdt id rs ts cs trs vid disc vs vd fieldTys hfields hlen _ hpack ih =>
    intro hsym hsymB hshr hres
    obtain ⟨tup, htup⟩ := evalSymValTuple_of_forall ctx sglobSig Ω Γ_l1 vs fieldTys hlen fun p hp =>
      have hmem1 : p.1 ∈ vs := (List.of_mem_zip hp).1
      ih p hp (fun σ τ₀ hs => hsym σ τ₀ (.variant hmem1 hs))
        (fun σ τ₀ hs => hsymB σ τ₀ (.variant hmem1 hs))
        (fun ℓ ty_b τ₀ hs => hshr ℓ ty_b τ₀ (.variant hmem1 hs))
        (fun ℓ ty_b τ₀ hr => hres ℓ ty_b τ₀ (.variant hmem1 hr))
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hpack tup)
    exact ⟨a, .enumAdt hfields htup ha⟩

/-- Total `EvalSymVal` theorem (`M47a` §5.2.2): under `SymEnvCoherence`, every live/snapshot
    `SymValTypedForEval` value inside `Ω.locals` (or `Ω.anons`) evaluates totally under
    `EvalSymVal` to a Layer-1 carrier `a_l1 : ctx.carrier τ`. -/
theorem SymEnvCoherence.evalSymVal_total {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv ctx} {vals_symB : SymValEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    {v : SymVal} {τ : SymTy}
    (hinΩ : (∃ x, Ω.getLocal? x = some (.live v)) ∨ (∃ u, Ω.getAnon? u = some v))
    (hty : SymValTypedForEval krate opaqueAdts ctx env_exec.vals v τ) :
    ∃ a_l1 : ctx.carrier τ,
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v τ a_l1 := by
  refine evalSymVal_from_typed_aux ctx sglobSig Ω env_exec.vals v τ hty
    (fun σ τ₀ hsym => by
      have hc : SymStateContainsEnvSymTy Ω σ τ₀ := by
        rcases hinΩ with ⟨x, hx⟩ | ⟨u, hu⟩
        · exact Or.inl ⟨x, v, hx, hsym⟩
        · exact Or.inr (Or.inl ⟨u, v, hu, hsym⟩)
      rcases coh.symCoherent σ τ₀ hc with
        ⟨_, _, _, a_l1, _, hget, _⟩ |
        ⟨_, _, _, _, _, a_sl, _, hτ, _, hget_sl, _, _, _, _⟩
      · exact ⟨a_l1, hget⟩
      · subst hτ; exact ⟨a_sl, hget_sl⟩)
    (fun σ τ₀ hsymB => by
      have hc : SymStateContainsEnvSymBTy Ω σ τ₀ := by
        rcases hinΩ with ⟨x, hx⟩ | ⟨u, hu⟩
        · exact Or.inl ⟨x, v, hx, hsymB⟩
        · exact Or.inr (Or.inl ⟨u, v, hu, hsymB⟩)
      rcases coh.symBCoherent σ τ₀ hc with
        ⟨_, a_l1, _, _, _, hget, _⟩ |
        ⟨_, _, _, a_sl, _, _, hτ, _, _, hget_sl, _, _, _, _⟩
      · exact ⟨a_l1, hget⟩
      · subst hτ; exact ⟨a_sl, hget_sl⟩)
    (fun ℓ ty_b τ₀ hshr heq hcar => coh.shrLoanSnapEval ℓ ty_b τ₀ (by
      rcases hinΩ with ⟨x, hx⟩ | ⟨u, hu⟩
      · exact Or.inl ⟨x, v, hx, hshr⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, hshr⟩)) heq hcar)
    (fun ℓ ty_b τ₀ hres heq hcar => coh.resLoanSnapEval ℓ ty_b τ₀ (by
      rcases hinΩ with ⟨x, hx⟩ | ⟨u, hu⟩
      · exact Or.inl ⟨x, v, hx, hres⟩
      · exact Or.inr ⟨u, v, hu, hres⟩) heq hcar)

/-- `SymEnvCoherence` bridge for `.sym σ τ`: yields `a_l1 : ctx.carrier τ` satisfying
    `EvalSymVal ... (.sym σ τ) τ a_l1` paired with `Γ.Binds σ H a_hi` via `bridge.rel`
    (assuming `Γ` does not bind `σ` at an unsized-coerced `.array` type when `τ = .slice _`). -/
theorem SymEnvCoherence.evalSymVal_sym_rel {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv ctx} {vals_symB : SymValEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    {σ : SymId} {τ : SymTy} (hc : SymStateContainsEnvSymTy Ω σ τ)
    (hnotArr : ∀ elemTy' len (H_arr : HiTyRel T GF Eff pc),
      τ = .slice elemTy' → env.resolve? (.array elemTy' len) = some H_arr →
      ∀ a_hi, ¬ Γ.Binds σ H_arr a_hi) :
    ∃ (H : HiTyRel T GF Eff pc) (hres : env.resolve? τ = some H)
      (a_hi : H.HiTy) (a_l1 : ctx.carrier τ),
      Γ.Binds σ H a_hi ∧
      bridge.rel τ H hres a_l1 a_hi ∧
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (.sym σ τ) τ a_l1 := by
  rcases coh.symCoherent σ τ hc with
    ⟨H, hres, a_hi, a_l1, hb, hget, hrel⟩ |
    ⟨elemTy', len, H_arr, hres_arr, a_hi, _, _, hτ, hb_arr, _, _, _, _, _⟩
  · exact ⟨H, hres, a_hi, a_l1, hb, hrel, .sym hget (by simp [SymTy.eqUpToErasedRegions]) rfl⟩
  · exact absurd hb_arr (hnotArr elemTy' len H_arr hτ hres_arr a_hi)

/-- `SymEnvCoherence` companion for `EvalSymVal.symSliceAsArray`: when `Γ.Binds σ H_arr a_hi` at
    `env.resolve? (.array elemTy len) = some H_arr` while `Ω` holds `.sym σ (.slice elemTy')`,
    `env_exec.vals σ (.array elemTy' len)` is populated and `.sym σ (.slice elemTy')` evaluates at
    `.array elemTy len`. -/
theorem SymEnvCoherence.evalSymVal_symSliceAsArray_rel {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv ctx} {vals_symB : SymValEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    {σ : SymId} {elemTy' elemTy : SymTy} {len : Nat}
    (hc : SymStateContainsEnvSymTy Ω σ (.slice elemTy'))
    (heq : elemTy'.eqUpToErasedRegions elemTy = true)
    (hcar : ctx.carrier (.array elemTy' len) = ctx.carrier (.array elemTy len))
    {H_arr : HiTyRel T GF Eff pc} {a_hi : H_arr.HiTy}
    (hres_arr : env.resolve? (.array elemTy len) = some H_arr)
    (hb_arr : Γ.Binds σ H_arr a_hi) :
    ∃ (a_l1 : ctx.carrier (.array elemTy len))
      (a_arr : ctx.carrier (.array elemTy' len))
      (hres' : env.resolve? (.array elemTy' len) = some H_arr),
      (env_exec.vals σ (.array elemTy' len)).isSome = true ∧
      env_exec.vals σ (.array elemTy' len) = some a_arr ∧
      a_l1 = cast hcar a_arr ∧
      bridge.rel (.array elemTy' len) H_arr hres' a_arr a_hi ∧
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals
        (.sym σ (.slice elemTy')) (.array elemTy len) a_l1 := by
  have hres_arr_ty : ∀ {el : SymTy} {n : Nat} {H : HiTyRel T GF Eff pc},
      env.resolve? (.array el n) = some H →
      ∃ el_r, H.semInterp.resolvedTy.ty = .Array el_r (Int.ofNat n) := by
    intro el n H hr
    dsimp only [HiTypeEnv.resolve?] at hr
    rw [resolveSymHiTyRel?_array] at hr
    split at hr
    · cases hr
    · split at hr
      · split at hr
        · simp only [Option.some.injEq] at hr; subst hr
          exact ⟨_, rfl⟩
        · cases hr
      · cases hr
  have hres_sl_ty : ∀ {el : SymTy} {H : HiTyRel T GF Eff pc},
      env.resolve? (.slice el) = some H →
      ∃ el_r, H.semInterp.resolvedTy.ty = .Slice el_r := by
    intro el H hr
    dsimp only [HiTypeEnv.resolve?] at hr
    rw [resolveSymHiTyRel?_slice] at hr
    cases h0 : resolveSymHiTyRel? env el with
    | none => simp [h0] at hr
    | some H_el =>
      simp only [h0] at hr
      split at hr
      · simp only [Option.some.injEq] at hr; subst hr
        exact ⟨H_el.semInterp.resolvedTy.ty, rfl⟩
      · cases hr
  rcases coh.symCoherent σ (.slice elemTy') hc with
    ⟨H_sl, hres_sl, a_hi_sl, _, hb_sl, _, _⟩ |
    ⟨elemTy₁, len₁, H₁, hres₁, a_hi₁, _, a_arr, hτ, hb₁, _, hget_arr, _, _, hrel₁⟩
  · exfalso
    rcases hb_arr with ⟨b1, hg1, hH1, _⟩
    rcases hb_sl with ⟨b2, hg2, hH2, _⟩
    rw [hg1] at hg2; cases hg2
    have hHeq : H_arr = H_sl := hH1.symm.trans hH2
    obtain ⟨_, hta⟩ := hres_arr_ty hres_arr
    obtain ⟨_, hts⟩ := hres_sl_ty hres_sl
    rw [hHeq, hts] at hta; cases hta
  · cases hτ
    rcases hb_arr with ⟨b1, hg1, hH1, ha1⟩
    rcases hb₁ with ⟨b2, hg2, hH2, ha2⟩
    rw [hg1] at hg2; cases hg2
    have hHeq : H₁ = H_arr := hH2.symm.trans hH1
    subst hHeq
    obtain ⟨_, hta⟩ := hres_arr_ty hres_arr
    obtain ⟨_, ht1⟩ := hres_arr_ty hres₁
    rw [hta] at ht1
    have hlen_eq : len₁ = len := Int.ofNat.inj (MiniRust.Ty.Array.inj ht1).2.symm
    subst hlen_eq
    have ha_eq : a_hi₁ = a_hi := ha2.symm.trans ha1
    subst ha_eq
    exact ⟨cast hcar a_arr, a_arr, hres₁, by simp [hget_arr], hget_arr, rfl, hrel₁,
      .symSliceAsArray hget_arr heq hcar⟩

end SymEnvCoherenceSection

/-! ## Section 3: `RootLoanMapInj` (Physical Root Loan Injectivity + Virtual Aliases) -/

section RootLoanMapInjSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- A symbolic shared loan `ℓ` hosted inside a `SymHole` (`locals` or `anons`). -/
def SymHoleHostedLoanShr (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  ∃ h : SymHole, ∃ snap : SymVal, h.read? Ω = some (.loanShr ℓ snap)

/-- A symbolic mutable loan `ℓ` hosted inside a `SymHole` (`locals` or `anons`). -/
def SymHoleHostedLoanMut (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  ∃ h : SymHole, ∃ ty : SymTy, h.read? Ω = some (.loanMut ℓ ty)

/-- An external caller mutable borrow `ℓ ∈ ext.mutLoans` living in a `canEnd = false` abstraction. -/
def ExtMutInNonEndAbs (ext : ExtSigEnv) (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  ℓ ∈ ext.mutLoans ∧ ∃ A ∈ Ω.abs, A.canEnd = false ∧ A.containsBorrowMut ℓ = true

/-- Physical root loans on which `L : LLBC.Loan → LLBC.Loan` must be injective. -/
def IsPhysicalRootLoan (ext : ExtSigEnv) (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  SymHoleHostedLoanShr Ω ℓ ∨ (Ω.getStaticLoan? ℓ).isSome = true ∨
  SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInNonEndAbs ext Ω ℓ

/-- Physical-root-loan injectivity of `L` relative to `ext`, `Ω`, and `sglob`. -/
structure RootLoanMapInj (ext : ExtSigEnv) (Ω : SymState)
    (sglob : StaticGlobalEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) : Prop where
  staticId : ∀ ℓ ty, Ω.getStaticLoan? ℓ = some ty → L ℓ = ℓ
  rootInj : ∀ ℓ₁ ℓ₂, IsPhysicalRootLoan ext Ω ℓ₁ → IsPhysicalRootLoan ext Ω ℓ₂ → L ℓ₁ = L ℓ₂ → ℓ₁ = ℓ₂
  nonStaticDisj :
    ∀ ℓ, (SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInNonEndAbs ext Ω ℓ) →
      ∀ e ∈ sglob.entries, L ℓ ≠ e.staticLoan

theorem RootLoanMapInj.empty (ext : ExtSigEnv) (sglob : StaticGlobalEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) :
    RootLoanMapInj ext SymState.empty sglob L where
  staticId _ _ h := by simp at h
  rootInj ℓ₁ _ h1 := by
    exfalso
    rcases h1 with ⟨h, _, hr⟩ | hst | ⟨h, _, hr⟩ | ⟨_, A, hA, _⟩
    · cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
    · simp at hst
    · cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
    · cases hA
  nonStaticDisj ℓ h := by
    exfalso
    rcases h with ⟨h, _, hr⟩ | ⟨h, _, hr⟩ | ⟨_, A, hA, _⟩
    · cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
    · cases h <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, SymState.empty] at hr
    · cases hA

/-- Adding a 0-step virtual alias `L' ℓ' := if ℓ' == ℓ_fresh then L ℓ₀ else L ℓ'` preserves
    `RootLoanMapInj` whenever `ℓ_fresh` is not a physical root in `Ω'` and all physical roots
    in `Ω'` were physical roots in `Ω` (covering `expandSymRefMut`, `expandSymRefShr`,
    `reborrowMutBorAbs`, and `reborrowMutLoanAbs`). -/
theorem RootLoanMapInj.alias_update {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hinj : RootLoanMapInj ext Ω sglob L) (ℓ_fresh ℓ₀ : LLBC.Loan)
    (hnotRoot : ¬ IsPhysicalRootLoan ext Ω' ℓ_fresh)
    (hsubRoot : ∀ ℓ, IsPhysicalRootLoan ext Ω' ℓ → IsPhysicalRootLoan ext Ω ℓ)
    (hsubNonStat : ∀ ℓ, (SymHoleHostedLoanShr Ω' ℓ ∨ SymHoleHostedLoanMut Ω' ℓ ∨ ExtMutInNonEndAbs ext Ω' ℓ) →
      SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInNonEndAbs ext Ω ℓ)
    (hstatEq : ∀ ℓ ty, Ω'.getStaticLoan? ℓ = some ty → Ω.getStaticLoan? ℓ = some ty) :
    RootLoanMapInj ext Ω' sglob (fun ℓ' => if ℓ' == ℓ_fresh then L ℓ₀ else L ℓ') where
  staticId ℓ ty h := by
    have hne : ℓ ≠ ℓ_fresh := fun heq => hnotRoot (heq ▸ Or.inr (Or.inl (by simp [h])))
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact hinj.staticId ℓ ty (hstatEq ℓ ty h)
  rootInj ℓ₁ ℓ₂ h1 h2 heq := by
    have hne1 : ℓ₁ ≠ ℓ_fresh := fun h => hnotRoot (h ▸ h1)
    have hne2 : ℓ₂ ≠ ℓ_fresh := fun h => hnotRoot (h ▸ h2)
    simp only [beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.false_eq_true, ↓reduceIte] at heq
    exact hinj.rootInj ℓ₁ ℓ₂ (hsubRoot ℓ₁ h1) (hsubRoot ℓ₂ h2) heq
  nonStaticDisj ℓ hns e he := by
    have hr : IsPhysicalRootLoan ext Ω' ℓ := by
      rcases hns with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
    have hne : ℓ ≠ ℓ_fresh := fun h => hnotRoot (h ▸ hr)
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact hinj.nonStaticDisj ℓ (hsubNonStat ℓ hns) e he

/-- Extending `L` with a fresh physical root loan `(ℓ_new ↦ ℓ_phys)` preserves `RootLoanMapInj`
    whenever `ℓ_new` was not a physical root in `Ω`, `ℓ_phys` is outside all existing mapped
    physical roots and `sglob.entries`, and new physical roots in `Ω'` are either `ℓ_new` or
    existing roots in `Ω`. -/
theorem RootLoanMapInj.fresh_root_update {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    (hinj : RootLoanMapInj ext Ω sglob L) (ℓ_new ℓ_phys : LLBC.Loan)
    (hfreshRoot : ¬ IsPhysicalRootLoan ext Ω ℓ_new)
    (hnewNotStat : ∀ ty, Ω'.getStaticLoan? ℓ_new ≠ some ty)
    (hphysFresh : ∀ ℓ, IsPhysicalRootLoan ext Ω ℓ → L ℓ ≠ ℓ_phys)
    (hphysNonStat : ∀ e ∈ sglob.entries, ℓ_phys ≠ e.staticLoan)
    (hsubRoot : ∀ ℓ, IsPhysicalRootLoan ext Ω' ℓ → ℓ = ℓ_new ∨ IsPhysicalRootLoan ext Ω ℓ)
    (hsubNonStat : ∀ ℓ, (SymHoleHostedLoanShr Ω' ℓ ∨ SymHoleHostedLoanMut Ω' ℓ ∨ ExtMutInNonEndAbs ext Ω' ℓ) →
      ℓ = ℓ_new ∨ SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInNonEndAbs ext Ω ℓ)
    (hstatEq : ∀ ℓ ty, Ω'.getStaticLoan? ℓ = some ty → Ω.getStaticLoan? ℓ = some ty) :
    RootLoanMapInj ext Ω' sglob (fun ℓ' => if ℓ' == ℓ_new then ℓ_phys else L ℓ') where
  staticId ℓ ty h := by
    have hne : ℓ ≠ ℓ_new := fun heq => hnewNotStat ty (heq ▸ h)
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact hinj.staticId ℓ ty (hstatEq ℓ ty h)
  rootInj ℓ₁ ℓ₂ h1 h2 heq := by
    rcases hsubRoot ℓ₁ h1 with rfl | h1' <;> rcases hsubRoot ℓ₂ h2 with rfl | h2'
    · rfl
    · have hne2 : ℓ₂ ≠ ℓ₁ := fun h => hfreshRoot (h ▸ h2')
      simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne2] at heq
      exact absurd heq.symm (hphysFresh ℓ₂ h2')
    · have hne1 : ℓ₁ ≠ ℓ₂ := fun h => hfreshRoot (h ▸ h1')
      simp only [beq_false_of_ne hne1, beq_self_eq_true, ↓reduceIte] at heq
      exact absurd heq (hphysFresh ℓ₁ h1')
    · have hne1 : ℓ₁ ≠ ℓ_new := fun h => hfreshRoot (h ▸ h1')
      have hne2 : ℓ₂ ≠ ℓ_new := fun h => hfreshRoot (h ▸ h2')
      simp only [beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.false_eq_true, ↓reduceIte] at heq
      exact hinj.rootInj ℓ₁ ℓ₂ h1' h2' heq
  nonStaticDisj ℓ hns e he := by
    rcases hsubNonStat ℓ hns with rfl | hns'
    · simp only [beq_self_eq_true, ↓reduceIte]; exact hphysNonStat e he
    · have hr : IsPhysicalRootLoan ext Ω ℓ := by
        rcases hns' with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr h3))
      have hne : ℓ ≠ ℓ_new := fun h => hfreshRoot (h ▸ hr)
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact hinj.nonStaticDisj ℓ hns' e he

/-- Cofinite fresh physical root loan allocation via `loanAddrTok_alloc_cofinite`, avoiding
    `usedPhys` and all `'static` global loans in `sglob.entries`. -/
theorem alloc_fresh_phys_root_loan (sglob : StaticGlobalEnv T GF Eff pc)
    (usedPhys : List LLBC.Loan) (p : MrPlace) (E : CoPset) :
    ⊢@{IProp GF} |={E}=>
      ∃ ℓ_phys : LLBC.Loan,
        ⌜ℓ_phys ∉ usedPhys ∧ ∀ e ∈ sglob.entries, ℓ_phys ≠ e.staticLoan⌝ ∗
        (ℓ_phys ↦addr p) := by
  imod (loanAddrTok_alloc_cofinite (GF := GF) (usedPhys ++ sglob.entries.map (·.staticLoan)) p) with
    ⟨%ℓ_phys, %hnot, #Haddr⟩
  imodintro
  iexists ℓ_phys
  isplitr
  · ipureintro
    refine ⟨fun hm => hnot (List.mem_append_left _ hm), fun e he heq => ?_⟩
    exact hnot (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, heq.symm⟩))
  · iexact Haddr

end RootLoanMapInjSection

/-! ## Section 4: `SymHole`-Only `LocalShrLoanLedger`, Fraction Sums, & `StaticShrLoanReserve` -/

section ShrLoanPoolSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-! ### 4.1 Pure `Rat` State Fraction Extractors (`stateShrFracSumSym`, `stateShrFracSumPhys`) -/

mutual
  /-- Pure `Rat` fraction sum of `.borrowRes ℓ _` leaves (including `!ownsSnap (L ℓ)` `.loanShr`)
      inside `(v, F)` with `L ℓ = ℓ_phys`. -/
  def valResFracSum (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) (v : SymVal) : Rat :=
    match v with
    | .borrowRes ℓ _ => if L ℓ == ℓ_phys then optQpVal (F.get? [] ℓ) else 0
    | .loanShr ℓ snap =>
      if ownsSnap (L ℓ) then 0 else valResFracSum ownsSnap L F.atInner ℓ_phys snap
    | .box inner | .borrowMut _ inner => valResFracSum ownsSnap L F.atInner ℓ_phys inner
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
      valResFracSumList ownsSnap L F ℓ_phys 0 fs
    | _ => 0
  termination_by (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  def valResFracSumList (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) (k : Nat) : List SymVal → Rat
    | [] => 0
    | f :: fs =>
      valResFracSum ownsSnap L (F.atIdx k) ℓ_phys f + valResFracSumList ownsSnap L F ℓ_phys (k + 1) fs
  termination_by fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

def absEntryResFracVal (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (e : AbsProjEntry) (f : AbsEntryFrac) : Rat :=
  match e, f with
  | .borrowMut _ v, .sub F_in =>
    match v with | .ignored _ => 0 | _ => valResFracSum ownsSnap L F_in ℓ_phys v
  | .loanShr ℓ snap, .sub F_in =>
    if ownsSnap (L ℓ) then 0 else valResFracSum ownsSnap L F_in ℓ_phys snap
  | _, _ => 0

def absEntriesResFracSum (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (es : List AbsProjEntry) (fs : List AbsEntryFrac) (ℓ_phys : LLBC.Loan) : Rat :=
  ((es.zip fs).map fun p => absEntryResFracVal ownsSnap L ℓ_phys p.1 p.2).sum

theorem absEntriesResFracSum_cons (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (e : AbsProjEntry) (es : List AbsProjEntry) (f : AbsEntryFrac) (fs : List AbsEntryFrac)
    (ℓ_phys : LLBC.Loan) :
    absEntriesResFracSum ownsSnap L (e :: es) (f :: fs) ℓ_phys =
      absEntryResFracVal ownsSnap L ℓ_phys e f + absEntriesResFracSum ownsSnap L es fs ℓ_phys := by
  simp only [absEntriesResFracSum, List.zip_cons_cons, List.map_cons, List.sum_cons]

theorem optQpVal_nonneg : ∀ q? : Option Qp, 0 ≤ optQpVal q?
  | none => Rat.le_refl
  | some q => Rat.le_of_lt q.2

mutual
  theorem valShrFracSum_nonneg (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (v : SymVal), 0 ≤ valShrFracSum ownsSnap L F ℓ_phys v
    | F, .borrowShr ℓ _ | F, .borrowRes ℓ _ => by
      rw [valShrFracSum.eq_def]; dsimp only
      split
      · exact optQpVal_nonneg _
      · exact Rat.le_refl
    | F, .loanShr ℓ snap => by
      rw [valShrFracSum.eq_def]; dsimp only
      split
      · exact Rat.le_refl
      · exact valShrFracSum_nonneg ownsSnap L ℓ_phys F.atInner snap
    | F, .box inner | F, .borrowMut _ inner => by
      rw [valShrFracSum.eq_def]; exact valShrFracSum_nonneg ownsSnap L ℓ_phys F.atInner inner
    | F, .tuple fs | F, .variant _ _ _ fs | F, .array _ fs | F, .slice _ fs => by
      rw [valShrFracSum.eq_def]; exact valShrFracSumList_nonneg ownsSnap L ℓ_phys F 0 fs
    | _, .bot _ | _, .loanMut _ _ | _, .ignored _ | _, .sym _ _ | _, .symB _ _
    | _, .bool _ | _, .int _ _ | _, .char _ | _, .fnDef _
    | _, .boxDerefPtr _ _ | _, .borrowFake _ => by
      rw [valShrFracSum.eq_def]; exact Rat.le_refl
  termination_by _ v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem valShrFracSumList_nonneg (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal), 0 ≤ valShrFracSumList ownsSnap L F ℓ_phys k fs
    | _, _, [] => by rw [valShrFracSumList.eq_def]; exact Rat.le_refl
    | F, k, f :: fs => by
      rw [valShrFracSumList.eq_def]
      exact Rat.add_nonneg (valShrFracSum_nonneg ownsSnap L ℓ_phys (F.atIdx k) f)
        (valShrFracSumList_nonneg ownsSnap L ℓ_phys F (k + 1) fs)
  termination_by _ _ fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  theorem valResFracSum_nonneg (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (v : SymVal), 0 ≤ valResFracSum ownsSnap L F ℓ_phys v
    | F, .borrowRes ℓ _ => by
      rw [valResFracSum.eq_def]; dsimp only
      split
      · exact optQpVal_nonneg _
      · exact Rat.le_refl
    | F, .loanShr ℓ snap => by
      rw [valResFracSum.eq_def]; dsimp only
      split
      · exact Rat.le_refl
      · exact valResFracSum_nonneg ownsSnap L ℓ_phys F.atInner snap
    | F, .box inner | F, .borrowMut _ inner => by
      rw [valResFracSum.eq_def]; exact valResFracSum_nonneg ownsSnap L ℓ_phys F.atInner inner
    | F, .tuple fs | F, .variant _ _ _ fs | F, .array _ fs | F, .slice _ fs => by
      rw [valResFracSum.eq_def]; exact valResFracSumList_nonneg ownsSnap L ℓ_phys F 0 fs
    | _, .bot _ | _, .loanMut _ _ | _, .ignored _ | _, .sym _ _ | _, .symB _ _
    | _, .bool _ | _, .int _ _ | _, .char _ | _, .fnDef _
    | _, .boxDerefPtr _ _ | _, .borrowShr _ _ | _, .borrowFake _ => by
      rw [valResFracSum.eq_def]; exact Rat.le_refl
  termination_by _ v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem valResFracSumList_nonneg (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal), 0 ≤ valResFracSumList ownsSnap L F ℓ_phys k fs
    | _, _, [] => by rw [valResFracSumList.eq_def]; exact Rat.le_refl
    | F, k, f :: fs => by
      rw [valResFracSumList.eq_def]
      exact Rat.add_nonneg (valResFracSum_nonneg ownsSnap L ℓ_phys (F.atIdx k) f)
        (valResFracSumList_nonneg ownsSnap L ℓ_phys F (k + 1) fs)
  termination_by _ _ fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem absEntryFracVal_nonneg (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (e : AbsProjEntry) (f : AbsEntryFrac) :
    0 ≤ absEntryFracVal ownsSnap L ℓ_phys e f := by
  cases e with
  | borrowShr ℓ _ =>
    cases f with
    | none | parked | sub _ => exact Rat.le_refl
    | shr q =>
      dsimp only [absEntryFracVal]; split
      · exact Rat.le_of_lt q.2
      · exact Rat.le_refl
  | borrowMut _ v =>
    cases f with
    | none | parked | shr _ => exact Rat.le_refl
    | sub F_in =>
      cases v with
      | ignored _ => exact Rat.le_refl
      | _ => exact valShrFracSum_nonneg ownsSnap L ℓ_phys F_in _
  | loanShr ℓ snap =>
    cases f with
    | none | parked | shr _ => exact Rat.le_refl
    | sub F_in =>
      dsimp only [absEntryFracVal]; split
      · exact Rat.le_refl
      · exact valShrFracSum_nonneg ownsSnap L ℓ_phys F_in snap
  | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    cases f <;> exact Rat.le_refl

theorem absEntriesShrFracSum_nonneg (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      0 ≤ absEntriesShrFracSum ownsSnap L es fs ℓ_phys
  | [], _ | _, [] => by simp [absEntriesShrFracSum]
  | e :: es, f :: fs => by
    rw [absEntriesShrFracSum_cons]
    exact Rat.add_nonneg (absEntryFracVal_nonneg ownsSnap L ℓ_phys e f)
      (absEntriesShrFracSum_nonneg ownsSnap L ℓ_phys es fs)

theorem absEntryResFracVal_nonneg (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (e : AbsProjEntry) (f : AbsEntryFrac) :
    0 ≤ absEntryResFracVal ownsSnap L ℓ_phys e f := by
  cases e with
  | borrowMut _ v =>
    cases f with
    | none | parked | shr _ => exact Rat.le_refl
    | sub F_in =>
      cases v with
      | ignored _ => exact Rat.le_refl
      | _ => exact valResFracSum_nonneg ownsSnap L ℓ_phys F_in _
  | loanShr ℓ snap =>
    cases f with
    | none | parked | shr _ => exact Rat.le_refl
    | sub F_in =>
      dsimp only [absEntryResFracVal]; split
      · exact Rat.le_refl
      · exact valResFracSum_nonneg ownsSnap L ℓ_phys F_in snap
  | loanMut _ _ | borrowShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    cases f <;> exact Rat.le_refl

theorem absEntriesResFracSum_nonneg (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      0 ≤ absEntriesResFracSum ownsSnap L es fs ℓ_phys
  | [], _ | _, [] => by simp [absEntriesResFracSum]
  | e :: es, f :: fs => by
    rw [absEntriesResFracSum_cons]
    exact Rat.add_nonneg (absEntryResFracVal_nonneg ownsSnap L ℓ_phys e f)
      (absEntriesResFracSum_nonneg ownsSnap L ℓ_phys es fs)

private theorem rat_add_eq_zero_iff_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 0) : a = 0 ∧ b = 0 := by
  have _ := ha; have _ := hb; have _ := hab
  constructor <;> grind

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have _ := h1; have _ := h2; grind

mutual
  theorem valShrFracSum_id_le_phys (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      {ℓ_sym ℓ_phys : LLBC.Loan} (hL : L ℓ_sym = ℓ_phys) :
      ∀ (F : BorShrFracMap) (v : SymVal),
        valShrFracSum (fun ℓ => ownsSnap (L ℓ)) id F ℓ_sym v ≤
          valShrFracSum ownsSnap L F ℓ_phys v
    | F, .borrowShr ℓ _ | F, .borrowRes ℓ _ => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
      by_cases h1 : ℓ = ℓ_sym
      · subst h1; simp only [id, beq_self_eq_true, ↓reduceIte, hL]; exact Rat.le_refl
      · have hf : (id ℓ == ℓ_sym) = false := beq_false_of_ne h1
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · exact optQpVal_nonneg _
        · exact Rat.le_refl
    | F, .loanShr ℓ snap => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
      simp only [id]
      split
      · exact Rat.le_refl
      · exact valShrFracSum_id_le_phys ownsSnap L hL F.atInner snap
    | F, .box inner | F, .borrowMut _ inner => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
      exact valShrFracSum_id_le_phys ownsSnap L hL F.atInner inner
    | F, .tuple fs | F, .variant _ _ _ fs | F, .array _ fs | F, .slice _ fs => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
      exact valShrFracSumList_id_le_phys ownsSnap L hL F 0 fs
    | _, .bot _ | _, .loanMut _ _ | _, .ignored _ | _, .sym _ _ | _, .symB _ _
    | _, .bool _ | _, .int _ _ | _, .char _ | _, .fnDef _
    | _, .boxDerefPtr _ _ | _, .borrowFake _ => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; exact Rat.le_refl
  termination_by _ v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem valShrFracSumList_id_le_phys (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      {ℓ_sym ℓ_phys : LLBC.Loan} (hL : L ℓ_sym = ℓ_phys) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal),
        valShrFracSumList (fun ℓ => ownsSnap (L ℓ)) id F ℓ_sym k fs ≤
          valShrFracSumList ownsSnap L F ℓ_phys k fs
    | _, _, [] => by rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; exact Rat.le_refl
    | F, k, f :: fs => by
      rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]
      exact rat_add_le_add (valShrFracSum_id_le_phys ownsSnap L hL (F.atIdx k) f)
        (valShrFracSumList_id_le_phys ownsSnap L hL F (k + 1) fs)
  termination_by _ _ fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem absEntriesShrFracSum_id_le_phys (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    {ℓ_sym ℓ_phys : LLBC.Loan} (hL : L ℓ_sym = ℓ_phys) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      absEntriesShrFracSum (fun ℓ => ownsSnap (L ℓ)) id es fs ℓ_sym ≤
        absEntriesShrFracSum ownsSnap L es fs ℓ_phys
  | [], _ | _, [] => by simp [absEntriesShrFracSum]
  | e :: es, f :: fs => by
    rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_cons]
    refine rat_add_le_add ?_ (absEntriesShrFracSum_id_le_phys ownsSnap L hL es fs)
    cases e with
    | borrowShr ℓ _ =>
      cases f with
      | none | parked | sub _ => exact Rat.le_refl
      | shr q =>
        dsimp only [absEntryFracVal]
        by_cases h1 : ℓ = ℓ_sym
        · subst h1; simp only [id, beq_self_eq_true, ↓reduceIte, hL]; exact Rat.le_refl
        · have hf : (id ℓ == ℓ_sym) = false := beq_false_of_ne h1
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · exact Rat.le_of_lt q.2
          · exact Rat.le_refl
    | borrowMut _ v =>
      cases f with
      | none | parked | shr _ => exact Rat.le_refl
      | sub F_in =>
        cases v with
        | ignored _ => exact Rat.le_refl
        | _ => exact valShrFracSum_id_le_phys ownsSnap L hL F_in _
    | loanShr ℓ snap =>
      cases f with
      | none | parked | shr _ => exact Rat.le_refl
      | sub F_in =>
        dsimp only [absEntryFracVal, id]
        split
        · exact Rat.le_refl
        · exact valShrFracSum_id_le_phys ownsSnap L hL F_in snap
    | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
      cases f <;> exact Rat.le_refl

/-- Direct `.borrowShr ℓ _` containment (excluding `.borrowRes`!) across `Ω`. -/
def SymStateContainsBorrowShr (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrLeaf ℓ v) ∨
  (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrLeaf ℓ v) ∨
  (∃ A ∈ Ω.abs, ∃ e ∈ A.entries, match e with
    | .borrowShr ℓ' _ => ℓ = ℓ'
    | .borrowMut _ v | .loanShr _ v => symValContainsBorrowShrLeaf ℓ v
    | _ => False)

/-- Sum of `Rat` fractions over `symValErasedComplBag` entries (`complSyms : List SymId`). -/
def complSymsShrFracSum (krate : Crate) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (complSyms : List SymId) : Rat :=
  (complSyms.map fun σ =>
    match Γ_symB.get? σ with
    | some e =>
      typedValShrFracSum krate L [.erased] e.fracMap ℓ_phys e.valSym e.origTy +
        symBInnerFracSum krate L [.erased] ℓ_phys e
    | none => 0).sum

/-- Sum of `Rat` fractions over `.projBorrows σ _ R` entries in `Ω.abs` (`typedValShrTokBag` + `symBInnerTokBag`). -/
def absProjBorrowsShrFracSum (krate : Crate) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (es : List AbsProjEntry) : Rat :=
  (es.map fun e =>
    match e with
    | .projBorrows σ _ R =>
      match Γ_symB.get? σ with
      | some entry =>
        typedValShrFracSum krate L R entry.fracMap ℓ_phys entry.valSym entry.origTy +
          symBInnerFracSum krate L R ℓ_phys entry
      | none => 0
    | _ => 0).sum

mutual
  /-- Pure untyped `Rat` fraction sum over a detached `SymBInnerSnap` tree (`[P1-1]`). -/
  def SymBInnerSnap.shrFracSum (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) : SymBInnerSnap → Rat
    | .none => 0
    | .shr v_in F_in sub _ _ _ =>
      valShrFracSum ownsSnap L F_in ℓ_phys v_in + sub.shrFracSum ownsSnap L ℓ_phys
    | .fields ss => SymBInnerSnap.shrFracSumList ownsSnap L ℓ_phys ss
  termination_by s => (sizeOf s, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  def SymBInnerSnap.shrFracSumList (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) : List SymBInnerSnap → Rat
    | [] => 0
    | s :: ss => s.shrFracSum ownsSnap L ℓ_phys + SymBInnerSnap.shrFracSumList ownsSnap L ℓ_phys ss
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

@[simp] theorem SymBInnerSnap.shrFracSum_none (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    SymBInnerSnap.shrFracSum ownsSnap L ℓ_phys .none = 0 := by
  rw [SymBInnerSnap.shrFracSum.eq_def]

mutual
  theorem SymBInnerSnap.shrFracSum_nonneg (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) :
      ∀ s : SymBInnerSnap, 0 ≤ s.shrFracSum ownsSnap L ℓ_phys
    | .none => by rw [SymBInnerSnap.shrFracSum.eq_def]; exact Rat.le_refl
    | .shr v_in F_in sub _ _ _ => by
      rw [SymBInnerSnap.shrFracSum.eq_def]
      exact Rat.add_nonneg (valShrFracSum_nonneg ownsSnap L ℓ_phys F_in v_in)
        (SymBInnerSnap.shrFracSum_nonneg ownsSnap L ℓ_phys sub)
    | .fields ss => by
      rw [SymBInnerSnap.shrFracSum.eq_def]
      exact SymBInnerSnap.shrFracSumList_nonneg ownsSnap L ℓ_phys ss
  termination_by s => (sizeOf s, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem SymBInnerSnap.shrFracSumList_nonneg (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) :
      ∀ ss : List SymBInnerSnap, 0 ≤ SymBInnerSnap.shrFracSumList ownsSnap L ℓ_phys ss
    | [] => by rw [SymBInnerSnap.shrFracSumList.eq_def]; exact Rat.le_refl
    | s :: ss => by
      rw [SymBInnerSnap.shrFracSumList.eq_def]
      exact Rat.add_nonneg (SymBInnerSnap.shrFracSum_nonneg ownsSnap L ℓ_phys s)
        (SymBInnerSnap.shrFracSumList_nonneg ownsSnap L ℓ_phys ss)
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

/- Sum of `Rat` fractions held by direct `.symB σ _` nodes inside `v` (`Γ_symB`). -/
mutual
  def valSymBShrFracSum (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
      (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (v : SymVal) : Rat :=
    match v with
    | .symB σ _ =>
      match Γ_symB.get? σ with
      | some e =>
        valShrFracSum ownsSnap L e.fracMap ℓ_phys e.valSym +
          e.inner.shrFracSum ownsSnap L ℓ_phys
      | none => 0
    | .loanShr ℓ snap =>
      if ownsSnap (L ℓ) then 0 else valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys snap
    | .box inner | .borrowMut _ inner => valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys inner
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
      valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys fs
    | _ => 0
  termination_by (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  def valSymBShrFracSumList (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
      (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) : List SymVal → Rat
    | [] => 0
    | f :: fs =>
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys f + valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys fs
  termination_by fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  theorem valSymBShrFracSum_nonneg (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
      (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
      ∀ (v : SymVal), 0 ≤ valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v
    | .symB σ _ => by
      rw [valSymBShrFracSum.eq_def]; dsimp only
      cases Γ_symB.get? σ with
      | none => exact Rat.le_refl
      | some e =>
        exact Rat.add_nonneg (valShrFracSum_nonneg ownsSnap L ℓ_phys _ _)
          (SymBInnerSnap.shrFracSum_nonneg ownsSnap L ℓ_phys e.inner)
    | .loanShr ℓ snap => by
      rw [valSymBShrFracSum.eq_def]; dsimp only
      split
      · exact Rat.le_refl
      · exact valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys snap
    | .box inner | .borrowMut _ inner => by
      rw [valSymBShrFracSum.eq_def]; exact valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys inner
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs => by
      rw [valSymBShrFracSum.eq_def]; exact valSymBShrFracSumList_nonneg ownsSnap Γ_symB L ℓ_phys fs
    | .bot _ | .loanMut _ _ | .ignored _ | .sym _ _ | .bool _ | .int _ _
    | .char _ | .fnDef _ | .boxDerefPtr _ _ | .borrowShr _ _ | .borrowRes _ _ | .borrowFake _ => by
      rw [valSymBShrFracSum.eq_def]; exact Rat.le_refl
  termination_by v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem valSymBShrFracSumList_nonneg (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
      (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
      ∀ (fs : List SymVal), 0 ≤ valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys fs
    | [] => by rw [valSymBShrFracSumList.eq_def]; exact Rat.le_refl
    | f :: fs => by
      rw [valSymBShrFracSumList.eq_def]
      exact Rat.add_nonneg (valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys f)
        (valSymBShrFracSumList_nonneg ownsSnap Γ_symB L ℓ_phys fs)
  termination_by fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- Pure `Rat` fraction contribution of `.symB` leaves inside a single `(e : AbsProjEntry, f : AbsEntryFrac)` pair. -/
def absEntrySymBShrFracVal (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (e : AbsProjEntry) (f : AbsEntryFrac) : Rat :=
  match e, f with
  | .borrowMut _ v, .sub _ =>
    match v with
    | .ignored _ => 0
    | _ => valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v
  | .loanShr ℓ snap, .sub _ =>
    if ownsSnap (L ℓ) then 0 else valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys snap
  | _, _ => 0

/-- Pure `Rat` fraction sum of `.symB` leaves over explicit-fraction `AbsProjEntry` pairs `(es, fs)`. -/
def absEntriesSymBShrFracSum (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (es : List AbsProjEntry) (fs : List AbsEntryFrac)
    (ℓ_phys : LLBC.Loan) : Rat :=
  ((es.zip fs).map fun p => absEntrySymBShrFracVal ownsSnap Γ_symB L ℓ_phys p.1 p.2).sum

@[simp] theorem absEntriesSymBShrFracSum_nil (ownsSnap : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    absEntriesSymBShrFracSum ownsSnap Γ_symB L [] [] ℓ_phys = 0 := rfl

theorem absEntriesSymBShrFracSum_cons (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (e : AbsProjEntry) (es : List AbsProjEntry)
    (f : AbsEntryFrac) (fs : List AbsEntryFrac) (ℓ_phys : LLBC.Loan) :
    absEntriesSymBShrFracSum ownsSnap Γ_symB L (e :: es) (f :: fs) ℓ_phys =
      absEntrySymBShrFracVal ownsSnap Γ_symB L ℓ_phys e f +
        absEntriesSymBShrFracSum ownsSnap Γ_symB L es fs ℓ_phys := by
  simp only [absEntriesSymBShrFracSum, List.zip_cons_cons, List.map_cons, List.sum_cons]

theorem absEntrySymBShrFracVal_nonneg (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (e : AbsProjEntry) (f : AbsEntryFrac) :
    0 ≤ absEntrySymBShrFracVal ownsSnap Γ_symB L ℓ_phys e f := by
  cases e with
  | borrowMut _ v =>
    cases f with
    | none | parked | shr _ => exact Rat.le_refl
    | sub _ =>
      cases v with
      | ignored _ => exact Rat.le_refl
      | _ => exact valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys _
  | loanShr ℓ snap =>
    cases f with
    | none | parked | shr _ => exact Rat.le_refl
    | sub _ =>
      dsimp only [absEntrySymBShrFracVal]; split
      · exact Rat.le_refl
      · exact valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys snap
  | loanMut _ _ | borrowShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    cases f <;> exact Rat.le_refl

theorem absEntriesSymBShrFracSum_nonneg (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      0 ≤ absEntriesSymBShrFracSum ownsSnap Γ_symB L es fs ℓ_phys
  | [], _ | _, [] => by simp [absEntriesSymBShrFracSum]
  | e :: es, f :: fs => by
    rw [absEntriesSymBShrFracSum_cons]
    exact Rat.add_nonneg (absEntrySymBShrFracVal_nonneg ownsSnap Γ_symB L ℓ_phys e f)
      (absEntriesSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys es fs)

/-- Pure `Rat` fraction sum of all **`.borrowRes`** occurrences across `Ω.locals`, `Ω.anons`,
    and `Ω.abs` (`.sub` payloads). -/
def stateResOnlyFracSum (ownsSnap : LLBC.Loan → Bool) (Ω : SymState) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (ℓ_phys : LLBC.Loan) : Rat :=
  (Ω.locals.toList.map fun (x, s) =>
    match s with | .dead _ => 0 | .live v => valResFracSum ownsSnap L (F_loc x) ℓ_phys v).sum +
  (Ω.anons.toList.map fun (u, v) => valResFracSum ownsSnap L (F_anon u) ℓ_phys v).sum +
  (Ω.abs.map fun A => absEntriesResFracSum ownsSnap L A.entries (F_abs A.id) ℓ_phys).sum

/-- Unified physical-loan-indexed total `Rat` fraction sum (`[P1-1]`, `[P1-2a]`) across `Ω.locals`,
    `Ω.anons`, `Ω.abs` (`absEntriesShrFracSum` + `.projBorrows` + `absEntriesSymBShrFracSum`),
    active `.symB`, `.borrowRes`, unowned `.loanShr`, and `.erased`-region complement bags
    (`complSyms`) mapped to `ℓ_phys`. -/
def stateShrFracSumPhys (ownsSnap : LLBC.Loan → Bool) (krate : Crate) (Ω : SymState)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (F_loc : LocalId → BorShrFracMap)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ_phys : LLBC.Loan) (complSyms : List SymId := []) : Rat :=
  (Ω.locals.toList.map fun (x, s) =>
    match s with
    | .dead _ => 0
    | .live v =>
      valShrFracSum ownsSnap L (F_loc x) ℓ_phys v +
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v).sum +
  (Ω.anons.toList.map fun (u, v) =>
    valShrFracSum ownsSnap L (F_anon u) ℓ_phys v +
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v).sum +
  (Ω.abs.map fun A =>
    absEntriesShrFracSum ownsSnap L A.entries (F_abs A.id) ℓ_phys +
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys A.entries +
      absEntriesSymBShrFracSum ownsSnap Γ_symB L A.entries (F_abs A.id) ℓ_phys).sum +
  complSymsShrFracSum krate Γ_symB L ℓ_phys complSyms

/-- Symbolic-loan-indexed total `Rat` fraction sum (`[P1-1]`). -/
def stateShrFracSumSym (ownsSnapSym : LLBC.Loan → Bool) (krate : Crate) (Ω : SymState)
    (Γ_symB : SymBValEnv) (F_loc : LocalId → BorShrFracMap)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ : LLBC.Loan) (complSyms : List SymId := []) : Rat :=
  stateShrFracSumPhys ownsSnapSym krate Ω Γ_symB id F_loc F_anon F_abs ℓ complSyms

private theorem rat_sum_nonneg {α : Type _} (xs : List α) (f : α → Rat)
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Rat.add_nonneg (hf x (.head _)) (ih fun y hy => hf y (.tail _ hy))

private theorem rat_sum_eq_zero {α : Type _} (xs : List α) (f : α → Rat)
    (hf : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, hf x (.head _), ih fun y hy => hf y (.tail _ hy), Rat.add_zero]

private theorem rat_sum_eq {α : Type _} (xs : List α) (f g : α → Rat)
    (hf : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, hf x (.head _), ih fun y hy => hf y (.tail _ hy)]

private theorem typedValShrFracSumList_nonneg_of (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (ℓ_phys : LLBC.Loan) (F₀ : BorShrFracMap) :
    ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
      (∀ g ∈ gs, ∀ F' τ', 0 ≤ typedValShrFracSum krate L R F' ℓ_phys g τ') →
      0 ≤ typedValShrFracSumList krate L R F₀ ℓ_phys k gs τs
  | _, [], [], _ | _, [], _ :: _, _ | _, _ :: _, [], _ => by
    rw [typedValShrFracSumList.eq_def]; exact Rat.le_refl
  | k, g :: gs', t :: ts, hg => by
    rw [typedValShrFracSumList.eq_def]
    exact Rat.add_nonneg (hg g (.head _) _ _)
      (typedValShrFracSumList_nonneg_of krate L R ℓ_phys F₀ (k + 1) gs' ts
        fun z hz => hg z (.tail _ hz))

theorem typedValShrFracSum_nonneg (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (ℓ_phys : LLBC.Loan) :
    ∀ (v : SymVal) (F : BorShrFracMap) (τ : SymTy), 0 ≤ typedValShrFracSum krate L R F ℓ_phys v τ := by
  intro v; induction v using SymVal.ind with
  | borrowShr ℓ _ =>
    intro F τ; rw [typedValShrFracSum.eq_def]; dsimp only
    cases ovsStripPatterns τ with
    | ref ρ _ rk =>
      cases rk with
      | Shared => dsimp only; split; · { exact optQpVal_nonneg _ }; exact Rat.le_refl
      | Mut => exact Rat.le_refl
    | _ => exact Rat.le_refl
  | box inner ih =>
    intro F τ; rw [typedValShrFracSum.eq_def]; dsimp only
    cases ovsStripPatterns τ with | box _ => exact ih _ _ | _ => exact Rat.le_refl
  | tuple fs ih =>
    intro F τ; rw [typedValShrFracSum.eq_def]; dsimp only
    cases ovsStripPatterns τ with
    | tuple τs => exact typedValShrFracSumList_nonneg_of krate L R ℓ_phys F 0 fs τs ih
    | adt id rs ts cs trs =>
      dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
      | none => exact Rat.le_refl
      | some fTys => exact typedValShrFracSumList_nonneg_of krate L R ℓ_phys F 0 fs fTys ih
    | _ => exact Rat.le_refl
  | variant tyId vid disc fs ih =>
    intro F τ; rw [typedValShrFracSum.eq_def]; dsimp only
    cases ovsStripPatterns τ with
    | adt tyId' rs ts cs trs =>
      dsimp only; split
      · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => exact Rat.le_refl
        | some vTys => exact typedValShrFracSumList_nonneg_of krate L R ℓ_phys F 0 fs vTys ih
      · exact Rat.le_refl
    | _ => exact Rat.le_refl
  | array _ es ih =>
    intro F τ; rw [typedValShrFracSum.eq_def]; dsimp only
    cases ovsStripPatterns τ with
    | array _ _ => exact typedValShrFracSumList_nonneg_of krate L R ℓ_phys F 0 es _ ih | _ => exact Rat.le_refl
  | slice _ es ih =>
    intro F τ; rw [typedValShrFracSum.eq_def]; dsimp only
    cases ovsStripPatterns τ with
    | slice _ | array _ _ => exact typedValShrFracSumList_nonneg_of krate L R ℓ_phys F 0 es _ ih | _ => exact Rat.le_refl
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | borrowMut _ _
  | loanShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro _ _; rw [typedValShrFracSum.eq_def]; exact Rat.le_refl

mutual
  theorem symBInnerFracSumCore_nonneg (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (R : List RegionVar) (ℓ_phys : LLBC.Loan) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        0 ≤ symBInnerFracSumCore krate L R ℓ_phys snap v_sym τ
    | .none, _, _ => by rw [symBInnerFracSumCore.eq_def]; exact Rat.le_refl
    | .shr v_in F_in sub _ _ _, _, τ => by
      rw [symBInnerFracSumCore.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | ref _ innerTy k =>
        cases k with
        | Mut => exact Rat.le_refl
        | Shared =>
          dsimp only
          exact Rat.add_nonneg (typedValShrFracSum_nonneg krate L R ℓ_phys v_in F_in innerTy)
            (symBInnerFracSumCore_nonneg krate L R ℓ_phys sub v_in innerTy)
      | _ => exact Rat.le_refl
    | .fields ss, v_sym, τ => by
      rw [symBInnerFracSumCore.eq_def]; dsimp only
      cases v_sym with
      | box inner =>
        cases ovsStripPatterns τ <;> (try dsimp only) <;> try exact Rat.le_refl
        rename_i innerTy; cases h1 : ss with | nil => exact Rat.le_refl | cons s r => cases h2 : r with
          | nil => have : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
                   exact symBInnerFracSumCore_nonneg krate L R ℓ_phys s inner innerTy | cons _ _ => exact Rat.le_refl
      | borrowMut _ inner =>
        cases ovsStripPatterns τ <;> (try dsimp only) <;> try exact Rat.le_refl
        rename_i _ innerTy k; cases k <;> (try dsimp only) <;> try exact Rat.le_refl
        cases h1 : ss with | nil => exact Rat.le_refl | cons s r => cases h2 : r with
          | nil => have : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
                   exact symBInnerFracSumCore_nonneg krate L R ℓ_phys s inner innerTy | cons _ _ => exact Rat.le_refl
      | tuple fs =>
        cases ovsStripPatterns τ <;> (try dsimp only) <;> try exact Rat.le_refl
        · split; · { exact symBInnerFracSumListCore_nonneg krate L R ℓ_phys ss fs _ }; exact Rat.le_refl
        · cases structFieldSymTys? krate _ _ _ _ _ <;> (try dsimp only) <;> try exact Rat.le_refl
          split; · { exact symBInnerFracSumListCore_nonneg krate L R ℓ_phys ss fs _ }; exact Rat.le_refl
      | variant _ _ _ fs =>
        cases ovsStripPatterns τ <;> (try dsimp only) <;> try exact Rat.le_refl
        split; · { cases enumVariantFieldSymTys? krate _ _ _ _ _ _ _ <;> (try dsimp only) <;> try exact Rat.le_refl
                   split; · { exact symBInnerFracSumListCore_nonneg krate L R ℓ_phys ss fs _ }; exact Rat.le_refl }; exact Rat.le_refl
      | array _ es | slice _ es =>
        cases ovsStripPatterns τ <;> (try dsimp only) <;> try exact Rat.le_refl
        all_goals (split; · { exact symBInnerFracSumListCore_nonneg krate L R ℓ_phys ss es _ }; exact Rat.le_refl)
      | _ => exact Rat.le_refl
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals first | omega | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

  theorem symBInnerFracSumListCore_nonneg (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (R : List RegionVar) (ℓ_phys : LLBC.Loan) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        0 ≤ symBInnerFracSumListCore krate L R ℓ_phys ss fs τs
    | [], [], [] | [], _ :: _, _ | [], [], _ :: _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by
      rw [symBInnerFracSumListCore.eq_def]; exact Rat.le_refl
    | s :: ss, f :: fs, t :: ts => by
      rw [symBInnerFracSumListCore.eq_def]; dsimp only
      exact Rat.add_nonneg (symBInnerFracSumCore_nonneg krate L R ℓ_phys s f t)
        (symBInnerFracSumListCore_nonneg krate L R ℓ_phys ss fs ts)
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals first | omega | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)
end

theorem symBInnerFracSum_nonneg (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (ℓ_phys : LLBC.Loan) (e : SymBValEntry) :
    0 ≤ symBInnerFracSum krate L R ℓ_phys e :=
  symBInnerFracSumCore_nonneg krate L R ℓ_phys e.inner e.valSym e.origTy

private theorem absProjBorrowsShrFracSum_nonneg (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (es : List AbsProjEntry) :
    0 ≤ absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es := by
  unfold absProjBorrowsShrFracSum
  refine rat_sum_nonneg _ _ fun e _ => ?_
  cases e with
  | projBorrows σ _ R =>
    dsimp only
    cases Γ_symB.get? σ with
    | none => exact Rat.le_refl
    | some _ =>
      exact Rat.add_nonneg (typedValShrFracSum_nonneg krate L R ℓ_phys _ _ _)
        (symBInnerFracSum_nonneg krate L R ℓ_phys _)
  | _ => exact Rat.le_refl

theorem stateResOnlyFracSum_nonneg (ownsSnap : LLBC.Loan → Bool) (Ω : SymState)
    (L : LLBC.Loan → LLBC.Loan) (F_loc : LocalId → BorShrFracMap)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ_phys : LLBC.Loan) :
    0 ≤ stateResOnlyFracSum ownsSnap Ω L F_loc F_anon F_abs ℓ_phys := by
  unfold stateResOnlyFracSum
  refine Rat.add_nonneg (Rat.add_nonneg (rat_sum_nonneg _ _ ?_) (rat_sum_nonneg _ _ ?_))
    (rat_sum_nonneg _ _ fun A _ => absEntriesResFracSum_nonneg ownsSnap L ℓ_phys A.entries (F_abs A.id))
  · rintro ⟨x, s⟩ _
    cases s with
    | dead _ => exact Rat.le_refl
    | live v => exact valResFracSum_nonneg ownsSnap L ℓ_phys _ _
  · rintro ⟨u, v⟩ _; exact valResFracSum_nonneg ownsSnap L ℓ_phys _ _

theorem stateShrFracSumPhys_nonneg (ownsSnap : LLBC.Loan → Bool) (krate : Crate) (Ω : SymState)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (F_loc : LocalId → BorShrFracMap)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ_phys : LLBC.Loan) (complSyms : List SymId := []) :
    0 ≤ stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms := by
  have hsymB := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys
  unfold stateShrFracSumPhys
  refine Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg ?_ ?_) ?_) ?_
  · refine rat_sum_nonneg _ _ fun ⟨x, s⟩ _ => ?_
    cases s with
    | dead _ => exact Rat.le_refl
    | live v => exact Rat.add_nonneg (valShrFracSum_nonneg ownsSnap L ℓ_phys _ v) (hsymB v)
  · refine rat_sum_nonneg _ _ fun ⟨u, v⟩ _ => ?_
    exact Rat.add_nonneg (valShrFracSum_nonneg ownsSnap L ℓ_phys _ v) (hsymB v)
  · refine rat_sum_nonneg _ _ fun A _ => ?_
    refine Rat.add_nonneg (Rat.add_nonneg (absEntriesShrFracSum_nonneg ownsSnap L ℓ_phys A.entries (F_abs A.id))
      (absProjBorrowsShrFracSum_nonneg krate Γ_symB L ℓ_phys A.entries))
      (absEntriesSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys A.entries (F_abs A.id))
  · unfold complSymsShrFracSum
    refine rat_sum_nonneg _ _ fun σ _ => ?_
    cases Γ_symB.get? σ with
    | none => exact Rat.le_refl
    | some _ =>
      exact Rat.add_nonneg (typedValShrFracSum_nonneg krate L [.erased] ℓ_phys _ _ _)
        (symBInnerFracSum_nonneg krate L [.erased] ℓ_phys _)

theorem stateShrFracSumSym_nonneg (ownsSnapSym : LLBC.Loan → Bool) (krate : Crate) (Ω : SymState)
    (Γ_symB : SymBValEnv) (F_loc : LocalId → BorShrFracMap)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ : LLBC.Loan) (complSyms : List SymId := []) :
    0 ≤ stateShrFracSumSym ownsSnapSym krate Ω Γ_symB F_loc F_anon F_abs ℓ complSyms :=
  stateShrFracSumPhys_nonneg ownsSnapSym krate Ω Γ_symB id F_loc F_anon F_abs ℓ complSyms

/-! ### 4.1b Pure `Rat` Conservation Laws for `absProjBorrowsShrFracSum` Across `splitProj*` (`[P2-1a]`) -/

private theorem osc_sum_map_add {α : Type _} (xs : List α) (f g : α → Rat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => exact (Rat.add_zero 0).symm
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem absProjBorrowsShrFracSum_append (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (es₁ es₂ : List AbsProjEntry) :
    absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (es₁ ++ es₂) =
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es₁ +
        absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es₂ := by
  simp only [absProjBorrowsShrFracSum, List.map_append, List.sum_append]

private theorem absProjBorrowsShrFracSum_replace (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (hmid : absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys [e] =
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys repl) :
    absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (pre ++ [e] ++ suf) =
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (pre ++ repl ++ suf) := by
  simp only [absProjBorrowsShrFracSum_append, hmid]

mutual
  theorem typedValShrFracSum_eq_of_set_eq (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      {R₁ R₂ : List RegionVar} (heq : ∀ r, R₁.contains r = R₂.contains r)
      (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) :
      ∀ (v : SymVal) (τ : SymTy),
        typedValShrFracSum krate L R₁ F ℓ_phys v τ = typedValShrFracSum krate L R₂ F ℓ_phys v τ
    | .borrowShr _ _, τ => by
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | ref ρ _ k =>
        cases k with
        | Mut => rfl
        | Shared =>
          dsimp only
          by_cases h1 : ρ ∈ R₁
          · have h2 : ρ ∈ R₂ := List.contains_iff_mem.mp (by rw [← heq ρ]; exact List.contains_iff_mem.mpr h1)
            simp [h1, h2]
          · have h2 : ρ ∉ R₂ := fun hm => h1 (List.contains_iff_mem.mp (by rw [heq ρ]; exact List.contains_iff_mem.mpr hm))
            simp [h1, h2]
      | _ => rfl
    | .box inner, τ => by
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | box innerTy => exact typedValShrFracSum_eq_of_set_eq krate L heq F.atInner ℓ_phys inner innerTy | _ => rfl
    | .tuple fs, τ => by
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | tuple τs => exact typedValShrFracSumList_eq_of_set_eq krate L heq F ℓ_phys 0 fs τs
      | adt id rs ts cs trs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl | some fTys => exact typedValShrFracSumList_eq_of_set_eq krate L heq F ℓ_phys 0 fs fTys
      | _ => rfl
    | .variant tyId vid disc fs, τ => by
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => rfl | some vTys => exact typedValShrFracSumList_eq_of_set_eq krate L heq F ℓ_phys 0 fs vTys
        · rfl
      | _ => rfl
    | .array _ es, τ => by
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | array _ _ => exact typedValShrFracSumList_eq_of_set_eq krate L heq F ℓ_phys 0 es _ | _ => rfl
    | .slice _ es, τ => by
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | slice _ | array _ _ => exact typedValShrFracSumList_eq_of_set_eq krate L heq F ℓ_phys 0 es _ | _ => rfl
    | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _ | .bot _, _
    | .loanMut _ _, _ | .borrowMut _ _, _ | .loanShr _ _, _ | .borrowRes _ _, _
    | .borrowFake _, _ | .sym _ _, _ | .symB _ _, _ | .ignored _, _ => by
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]
  termination_by v _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem typedValShrFracSumList_eq_of_set_eq (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      {R₁ R₂ : List RegionVar} (heq : ∀ r, R₁.contains r = R₂.contains r)
      (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy),
        typedValShrFracSumList krate L R₁ F ℓ_phys k fs τs =
          typedValShrFracSumList krate L R₂ F ℓ_phys k fs τs
    | _, [], [] | _, [], _ :: _ | _, _ :: _, [] => by
      rw [typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]
    | k, f :: fs, t :: ts => by
      rw [typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; dsimp only
      rw [typedValShrFracSum_eq_of_set_eq krate L heq (F.atIdx k) ℓ_phys f t,
          typedValShrFracSumList_eq_of_set_eq krate L heq F ℓ_phys (k + 1) fs ts]
  termination_by _ fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem typedValShrFracSum_split_pairwise (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) (v : SymVal) (τ : SymTy) :
    ∀ (Rs : List (List RegionVar)), Rs.Pairwise List.Disjoint →
      typedValShrFracSum krate L Rs.flatten F ℓ_phys v τ =
        (Rs.map fun R => typedValShrFracSum krate L R F ℓ_phys v τ).sum
  | [], _ => by simp [typedValShrFracSum_empty]
  | R :: Rs, hp => by
    rw [List.pairwise_cons] at hp
    have hdisj : R.Disjoint Rs.flatten := fun x hx hm => by
      obtain ⟨R', hR', hm'⟩ := List.mem_flatten.mp hm
      exact hp.1 R' hR' hx hm'
    simp only [List.flatten_cons, List.map_cons, List.sum_cons]
    rw [typedValShrFracSum_split_append krate L hdisj F ℓ_phys v τ,
        typedValShrFracSum_split_pairwise krate L F ℓ_phys v τ Rs hp.2]

theorem typedValShrFracSum_split_of_set_union (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) (v : SymVal) (τ : SymTy)
    {rs R₁ R₂ : List RegionVar} (hdisj : R₁.Disjoint R₂)
    (hcov : ∀ r, rs.contains r = (R₁.contains r || R₂.contains r)) :
    typedValShrFracSum krate L rs F ℓ_phys v τ =
      typedValShrFracSum krate L R₁ F ℓ_phys v τ + typedValShrFracSum krate L R₂ F ℓ_phys v τ := by
  have heq : ∀ r, rs.contains r = (R₁ ++ R₂).contains r := fun r => by
    simpa [List.contains_eq_mem, List.mem_append] using hcov r
  rw [typedValShrFracSum_eq_of_set_eq krate L heq F ℓ_phys v τ]
  exact typedValShrFracSum_split_append krate L hdisj F ℓ_phys v τ

mutual
  theorem symBInnerFracSumCore_eq_of_set_eq (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      {R₁ R₂ : List RegionVar} (heq : ∀ r, R₁.contains r = R₂.contains r) (ℓ_phys : LLBC.Loan) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        symBInnerFracSumCore krate L R₁ ℓ_phys snap v_sym τ =
          symBInnerFracSumCore krate L R₂ ℓ_phys snap v_sym τ
    | .none, _, _ => by
      rw [symBInnerFracSumCore.eq_def (R := R₁), symBInnerFracSumCore.eq_def (R := R₂)]
    | .shr v_in F_in sub _ _ _, _, τ => by
      rw [symBInnerFracSumCore.eq_def (R := R₁), symBInnerFracSumCore.eq_def (R := R₂)]; dsimp only
      cases ovsStripPatterns τ with
      | ref _ innerTy k =>
        cases k with
        | Mut => rfl
        | Shared =>
          dsimp only
          rw [typedValShrFracSum_eq_of_set_eq krate L heq F_in ℓ_phys v_in innerTy,
              symBInnerFracSumCore_eq_of_set_eq krate L heq ℓ_phys sub v_in innerTy]
      | _ => rfl
    | .fields ss, v_sym, τ => by
      rw [symBInnerFracSumCore.eq_def (R := R₁), symBInnerFracSumCore.eq_def (R := R₂)]; dsimp only
      cases v_sym with
      | box inner =>
        cases ovsStripPatterns τ <;> (try dsimp only) <;> try rfl
        rename_i innerTy; cases h1 : ss with | nil => rfl | cons s r => cases h2 : r with
          | nil => have : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
                   exact symBInnerFracSumCore_eq_of_set_eq krate L heq ℓ_phys s inner innerTy | cons _ _ => rfl
      | borrowMut _ inner =>
        cases ovsStripPatterns τ <;> (try dsimp only) <;> try rfl
        rename_i _ innerTy k; cases k <;> (try dsimp only) <;> try rfl
        cases h1 : ss with | nil => rfl | cons s r => cases h2 : r with
          | nil => have : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
                   exact symBInnerFracSumCore_eq_of_set_eq krate L heq ℓ_phys s inner innerTy | cons _ _ => rfl
      | tuple fs =>
        cases ovsStripPatterns τ <;> (try dsimp only) <;> try rfl
        · split; · { exact symBInnerFracSumListCore_eq_of_set_eq krate L heq ℓ_phys ss fs _ }; rfl
        · cases structFieldSymTys? krate _ _ _ _ _ <;> (try dsimp only) <;> try rfl
          split; · { exact symBInnerFracSumListCore_eq_of_set_eq krate L heq ℓ_phys ss fs _ }; rfl
      | variant _ _ _ fs =>
        cases ovsStripPatterns τ <;> (try dsimp only) <;> try rfl
        split; · { cases enumVariantFieldSymTys? krate _ _ _ _ _ _ _ <;> (try dsimp only) <;> try rfl
                   split; · { exact symBInnerFracSumListCore_eq_of_set_eq krate L heq ℓ_phys ss fs _ }; rfl }; rfl
      | array _ es | slice _ es =>
        cases ovsStripPatterns τ <;> (try dsimp only) <;> try rfl
        all_goals (split; · { exact symBInnerFracSumListCore_eq_of_set_eq krate L heq ℓ_phys ss es _ }; rfl)
      | _ => rfl
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals first | omega | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

  theorem symBInnerFracSumListCore_eq_of_set_eq (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      {R₁ R₂ : List RegionVar} (heq : ∀ r, R₁.contains r = R₂.contains r) (ℓ_phys : LLBC.Loan) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        symBInnerFracSumListCore krate L R₁ ℓ_phys ss fs τs =
          symBInnerFracSumListCore krate L R₂ ℓ_phys ss fs τs
    | [], [], [] | [], _ :: _, _ | [], [], _ :: _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by
      rw [symBInnerFracSumListCore.eq_def (R := R₁), symBInnerFracSumListCore.eq_def (R := R₂)]
    | s :: ss, f :: fs, t :: ts => by
      rw [symBInnerFracSumListCore.eq_def (R := R₁), symBInnerFracSumListCore.eq_def (R := R₂)]; dsimp only
      rw [symBInnerFracSumCore_eq_of_set_eq krate L heq ℓ_phys s f t,
          symBInnerFracSumListCore_eq_of_set_eq krate L heq ℓ_phys ss fs ts]
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals first | omega | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)
end

theorem symBInnerFracSum_eq_of_set_eq (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    {R₁ R₂ : List RegionVar} (heq : ∀ r, R₁.contains r = R₂.contains r)
    (ℓ_phys : LLBC.Loan) (e : SymBValEntry) :
    symBInnerFracSum krate L R₁ ℓ_phys e = symBInnerFracSum krate L R₂ ℓ_phys e :=
  symBInnerFracSumCore_eq_of_set_eq krate L heq ℓ_phys e.inner e.valSym e.origTy

theorem symBInnerFracSum_split_pairwise (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (e : SymBValEntry) :
    ∀ (Rs : List (List RegionVar)), Rs.Pairwise List.Disjoint →
      symBInnerFracSum krate L Rs.flatten ℓ_phys e = (Rs.map fun R => symBInnerFracSum krate L R ℓ_phys e).sum
  | [], _ => by simp [symBInnerFracSum_empty]
  | R :: Rs, hp => by
    rw [List.pairwise_cons] at hp
    have hdisj : R.Disjoint Rs.flatten := fun x hx hm =>
      let ⟨R', hR', hm'⟩ := List.mem_flatten.mp hm; hp.1 R' hR' hx hm'
    simp only [List.flatten_cons, List.map_cons, List.sum_cons]
    rw [symBInnerFracSum_split_append krate L hdisj ℓ_phys e, symBInnerFracSum_split_pairwise krate L ℓ_phys e Rs hp.2]

theorem symBInnerFracSum_split_of_set_union (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (e : SymBValEntry) {rs R₁ R₂ : List RegionVar}
    (hdisj : R₁.Disjoint R₂) (hcov : ∀ r, rs.contains r = (R₁.contains r || R₂.contains r)) :
    symBInnerFracSum krate L rs ℓ_phys e =
      symBInnerFracSum krate L R₁ ℓ_phys e + symBInnerFracSum krate L R₂ ℓ_phys e := by
  have heq : ∀ r, rs.contains r = (R₁ ++ R₂).contains r := fun r => by
    simpa [List.contains_eq_mem, List.mem_append] using hcov r
  rw [symBInnerFracSum_eq_of_set_eq krate L heq ℓ_phys e]; exact symBInnerFracSum_split_append krate L hdisj ℓ_phys e

private def oscSplitProjRegsList (rs : List RegionVar) (fieldTys : List SymTy) :
    List (List RegionVar) :=
  fieldTys.filterMap fun ft =>
    let rs_f := rs.filter (ft.containsRegion ·)
    if ft.hasBorrows && !rs_f.isEmpty then some rs_f else none

private theorem osc_splitProjRegsList_disjoint_and_cov (rs : List RegionVar) :
    ∀ (fieldTys : List SymTy),
      (∀ r ∈ rs, fieldTys.countP (fun ft => ft.hasBorrows && ft.containsRegion r) ≤ 1) →
      (oscSplitProjRegsList rs fieldTys).Pairwise List.Disjoint ∧
      ∀ r, r ∈ (oscSplitProjRegsList rs fieldTys).flatten ↔
        r ∈ rs ∧ 1 ≤ fieldTys.countP (fun ft => ft.hasBorrows && ft.containsRegion r)
  | [], _ => ⟨.nil, fun r => by simp [oscSplitProjRegsList]⟩
  | ft :: fts, hcp => by
    have hcp_rest : ∀ r ∈ rs, fts.countP (fun f => f.hasBorrows && f.containsRegion r) ≤ 1 := by
      intro r hr; have h := hcp r hr; simp only [List.countP_cons] at h; split at h <;> omega
    obtain ⟨hp_rest, hcov_rest⟩ := osc_splitProjRegsList_disjoint_and_cov rs fts hcp_rest
    by_cases hc : (ft.hasBorrows && !(rs.filter (ft.containsRegion ·)).isEmpty) = true
    · have h2 : oscSplitProjRegsList rs (ft :: fts) =
          rs.filter (ft.containsRegion ·) :: oscSplitProjRegsList rs fts := by
        rw [oscSplitProjRegsList, List.filterMap_cons]; dsimp only; simp only [hc, ↓reduceIte]; rfl
      have hbc : ft.hasBorrows = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
      have hdisj_head : ∀ R' ∈ oscSplitProjRegsList rs fts, (rs.filter (ft.containsRegion ·)).Disjoint R' := by
        intro R' hR' r hr1 hr2
        simp only [List.mem_filter] at hr1
        have h1_rest := ((hcov_rest r).mp (List.mem_flatten.mpr ⟨R', hR', hr2⟩)).2
        have hle := hcp r hr1.1
        simp only [List.countP_cons, hbc, hr1.2, Bool.and_self, ↓reduceIte] at hle; omega
      rw [h2]; refine ⟨List.pairwise_cons.mpr ⟨hdisj_head, hp_rest⟩, fun r => ?_⟩
      simp only [List.flatten_cons, List.mem_append, List.mem_filter, List.countP_cons]; rw [hcov_rest r]
      by_cases hb : ft.hasBorrows = true ∧ ft.containsRegion r = true
      · simp only [hb.1, hb.2, Bool.and_self, ↓reduceIte]
        exact ⟨fun h => h.elim (fun ⟨hr, _⟩ => ⟨hr, by omega⟩) (fun ⟨hr, _⟩ => ⟨hr, by omega⟩),
          fun ⟨hr, _⟩ => Or.inl ⟨hr, trivial⟩⟩
      · have hbf : (ft.hasBorrows && ft.containsRegion r) = false :=
          Bool.eq_false_iff.mpr fun h => by simp only [Bool.and_eq_true] at h; exact hb h
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ⟨fun h => h.elim (fun ⟨_, hcr⟩ => absurd ⟨hbc, hcr⟩ hb) id, Or.inr⟩
    · have h2 : oscSplitProjRegsList rs (ft :: fts) = oscSplitProjRegsList rs fts := by
        rw [oscSplitProjRegsList, List.filterMap_cons]; dsimp only; simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [h2]; refine ⟨hp_rest, fun r => ?_⟩; rw [hcov_rest r]; simp only [List.countP_cons]
      by_cases hb : ft.hasBorrows = true ∧ ft.containsRegion r = true
      · simp only [hb.1, hb.2, Bool.and_self, ↓reduceIte]
        refine ⟨fun ⟨hr, _⟩ => ⟨hr, by omega⟩, fun ⟨hr, _⟩ => ?_⟩
        have hne : (rs.filter (ft.containsRegion ·)).isEmpty = false :=
          List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hr, hb.2⟩))
        exact absurd (by simp [hb.1, hne]) hc
      · have hbf : (ft.hasBorrows && ft.containsRegion r) = false :=
          Bool.eq_false_iff.mpr fun h => by simp only [Bool.and_eq_true] at h; exact hb h
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem osc_absProjBorrowsShrFracSum_splitProjEntriesForTys_false
    (krate : Crate) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (σ : SymId) {entry : SymBValEntry} (hget : Γ_symB.get? σ = some entry)
    (rs : List RegionVar) (fieldTys : List SymTy) :
    absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (splitProjEntriesForTys false σ rs fieldTys) =
      ((oscSplitProjRegsList rs fieldTys).map fun R =>
        typedValShrFracSum krate L R entry.fracMap ℓ_phys entry.valSym entry.origTy +
          symBInnerFracSum krate L R ℓ_phys entry).sum := by
  induction fieldTys with
  | nil => simp [splitProjEntriesForTys, oscSplitProjRegsList, absProjBorrowsShrFracSum]
  | cons ft fts ih =>
    by_cases hc : (ft.hasBorrows && !(rs.filter (ft.containsRegion ·)).isEmpty) = true
    · have h1 : splitProjEntriesForTys false σ rs (ft :: fts) =
          .projBorrows σ ft (rs.filter (ft.containsRegion ·)) :: splitProjEntriesForTys false σ rs fts := by
        rw [splitProjEntriesForTys, List.filterMap_cons]; dsimp only; simp only [hc, ↓reduceIte]; rfl
      have h2 : oscSplitProjRegsList rs (ft :: fts) =
          rs.filter (ft.containsRegion ·) :: oscSplitProjRegsList rs fts := by
        rw [oscSplitProjRegsList, List.filterMap_cons]; dsimp only; simp only [hc, ↓reduceIte]; rfl
      rw [h1, h2]
      simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [hget]; dsimp only; rw [ih]
    · have h1 : splitProjEntriesForTys false σ rs (ft :: fts) = splitProjEntriesForTys false σ rs fts := by
        rw [splitProjEntriesForTys, List.filterMap_cons]; dsimp only; simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
      have h2 : oscSplitProjRegsList rs (ft :: fts) = oscSplitProjRegsList rs fts := by
        rw [oscSplitProjRegsList, List.filterMap_cons]; dsimp only; simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [h1, h2, ih]

private theorem osc_absProjBorrowsShrFracSum_splitProjEntriesForTys
    (krate : Crate) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (σ : SymId) (ty : SymTy) (rs : List RegionVar) (fieldTys : List SymTy)
    (hcp : rs.all (fun r => fieldTys.countP (fun ft => ft.hasBorrows && ft.containsRegion r) == 1) = true) :
    absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys [.projBorrows σ ty rs] =
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (splitProjEntriesForTys false σ rs fieldTys) := by
  cases hget : Γ_symB.get? σ with
  | none =>
    simp only [absProjBorrowsShrFracSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Rat.add_zero, hget]
    symm; refine rat_sum_eq_zero _ _ fun x hx => ?_
    simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
    rcases hx with ⟨ft, _, hsome⟩; split at hsome <;> try contradiction
    cases hsome; simp [hget]
  | some entry =>
    have hcp' : ∀ r ∈ rs, fieldTys.countP (fun ft => ft.hasBorrows && ft.containsRegion r) ≤ 1 := fun r hr => by
      have := beq_iff_eq.mp (List.all_eq_true.mp hcp r hr); omega
    obtain ⟨hdisj, hcov⟩ := osc_splitProjRegsList_disjoint_and_cov rs fieldTys hcp'
    have heq : ∀ r, rs.contains r = (oscSplitProjRegsList rs fieldTys).flatten.contains r := fun r => by
      cases hr : rs.contains r with
      | true =>
        have hrm := List.contains_iff_mem.mp hr
        have hc := beq_iff_eq.mp (List.all_eq_true.mp hcp r hrm)
        exact (List.contains_iff_mem.mpr ((hcov r).mpr ⟨hrm, by omega⟩)).symm
      | false =>
        refine (Bool.eq_false_iff.mpr fun hm => ?_).symm
        have hrm := ((hcov r).mp (List.contains_iff_mem.mp hm)).1
        rw [List.contains_iff_mem.mpr hrm] at hr; cases hr
    rw [osc_absProjBorrowsShrFracSum_splitProjEntriesForTys_false krate Γ_symB L ℓ_phys σ hget rs fieldTys]
    rw [osc_sum_map_add]
    rw [← typedValShrFracSum_split_pairwise krate L entry.fracMap ℓ_phys entry.valSym entry.origTy _ hdisj,
        ← symBInnerFracSum_split_pairwise krate L ℓ_phys entry _ hdisj]
    rw [← typedValShrFracSum_eq_of_set_eq krate L heq entry.fracMap ℓ_phys entry.valSym entry.origTy,
        ← symBInnerFracSum_eq_of_set_eq krate L heq ℓ_phys entry]
    simp only [absProjBorrowsShrFracSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Rat.add_zero, hget]

private theorem osc_absProjBorrowsShrFracSum_projLoans_zero
    (krate : Crate) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (σ : SymId) (rs : List RegionVar) (fieldTys : List SymTy) :
    absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (splitProjEntriesForTys true σ rs fieldTys) = 0 := by
  unfold absProjBorrowsShrFracSum
  refine rat_sum_eq_zero _ _ fun x hx => ?_
  simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
  rcases hx with ⟨ft, _, hsome⟩; split at hsome <;> try contradiction
  cases hsome; rfl

/-- Pure `Rat` conservation across `splitProjTuple` (`[P2-1a]`). -/
theorem absProjBorrowsShrFracSum_splitProjTuple (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (hsplit : splitProjTupleEntry? e = some repl) :
    absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (pre ++ [e] ++ suf) =
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (pre ++ repl ++ suf) := by
  apply absProjBorrowsShrFracSum_replace
  cases e with
  | projLoans σ ty rs =>
    cases ty with
    | tuple elems =>
      simp only [splitProjTupleEntry?] at hsplit; split at hsplit <;> try contradiction
      cases hsplit
      rw [osc_absProjBorrowsShrFracSum_projLoans_zero]
      simp [absProjBorrowsShrFracSum, Rat.add_zero]
    | _ => simp [splitProjTupleEntry?] at hsplit
  | projBorrows σ ty rs =>
    cases ty with
    | tuple elems =>
      simp only [splitProjTupleEntry?] at hsplit; split at hsplit <;> try contradiction
      rename_i hcp; cases hsplit
      exact osc_absProjBorrowsShrFracSum_splitProjEntriesForTys krate Γ_symB L ℓ_phys σ (.tuple elems) rs elems hcp
    | _ => simp [splitProjTupleEntry?] at hsplit
  | _ => simp [splitProjTupleEntry?] at hsplit

/-- Pure `Rat` conservation across `splitProjAdt` (`[P2-1a]`). -/
theorem absProjBorrowsShrFracSum_splitProjAdt (krate : Crate) (opaqueAdts : List TypeDeclId)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (hsplit : splitProjAdtEntry? krate opaqueAdts 16 e = some repl) :
    absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (pre ++ [e] ++ suf) =
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (pre ++ repl ++ suf) := by
  apply absProjBorrowsShrFracSum_replace
  cases e with
  | projLoans σ ty rs =>
    cases ty with
    | adt id rsArgs tsArgs csArgs trsArgs =>
      simp only [splitProjAdtEntry?, Option.bind_eq_some_iff] at hsplit
      rcases hsplit with ⟨fieldTys, _, hsp⟩
      split at hsp <;> try contradiction
      injection hsp with hrepl; subst hrepl
      rw [osc_absProjBorrowsShrFracSum_projLoans_zero]
      simp [absProjBorrowsShrFracSum, Rat.add_zero]
    | _ => simp [splitProjAdtEntry?] at hsplit
  | projBorrows σ ty rs =>
    cases ty with
    | adt id rsArgs tsArgs csArgs trsArgs =>
      simp only [splitProjAdtEntry?, Option.bind_eq_some_iff] at hsplit
      rcases hsplit with ⟨fieldTys, _, hsp⟩
      split at hsp <;> try contradiction
      rename_i hcp; injection hsp with hrepl; subst hrepl
      exact osc_absProjBorrowsShrFracSum_splitProjEntriesForTys krate Γ_symB L ℓ_phys
        σ (.adt id rsArgs tsArgs csArgs trsArgs) rs fieldTys hcp
    | _ => simp [splitProjAdtEntry?] at hsplit
  | _ => simp [splitProjAdtEntry?] at hsplit

/-- Pure `Rat` conservation across `splitProjRegions` (`[P2-1a]`). -/
theorem absProjBorrowsShrFracSum_splitProjRegions (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (R₁ R₂ : List RegionVar)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (hsplit : splitProjRegionsEntry? R₁ R₂ e = some repl) :
    absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (pre ++ [e] ++ suf) =
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (pre ++ repl ++ suf) := by
  apply absProjBorrowsShrFracSum_replace
  cases e with
  | projLoans σ ty rs =>
    simp only [splitProjRegionsEntry?] at hsplit; split at hsplit <;> try contradiction
    injection hsplit with hrepl; subst hrepl
    simp [absProjBorrowsShrFracSum, Rat.add_zero]
  | projBorrows σ ty rs =>
    simp only [splitProjRegionsEntry?] at hsplit; split at hsplit <;> try contradiction
    rename_i hcond; injection hsplit with hrepl; subst hrepl
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hR1⟩, hR2⟩, hdisjB⟩, hcovB⟩, _⟩, _⟩
    have hdisj : R₁.Disjoint R₂ := fun r hr1 hr2 => by
      have hf := hdisjB r hr1; rw [List.contains_iff_mem.mpr hr2] at hf; cases hf
    have hcov : ∀ r, rs.contains r = (R₁.contains r || R₂.contains r) := fun r => by
      cases h1 : R₁.contains r with
      | true => simp only [Bool.true_or]; exact hR1 r (List.contains_iff_mem.mp h1)
      | false =>
        cases h2 : R₂.contains r with
        | true => simp only [Bool.false_or]; exact hR2 r (List.contains_iff_mem.mp h2)
        | false =>
          simp only [Bool.false_or]; cases hrs : rs.contains r with
          | false => rfl
          | true => have hor := hcovB r (List.contains_iff_mem.mp hrs); rw [h1, h2] at hor; cases hor
    simp only [absProjBorrowsShrFracSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
    cases Γ_symB.get? σ with
    | none => simp [Rat.add_zero]
    | some entry =>
      dsimp only
      rw [typedValShrFracSum_split_of_set_union krate L entry.fracMap ℓ_phys entry.valSym entry.origTy hdisj hcov,
          symBInnerFracSum_split_of_set_union krate L ℓ_phys entry hdisj hcov]
      grind
  | _ => simp [splitProjRegionsEntry?] at hsplit

/-! ### 4.2 `RootShrShadowed`, `SymBShrReachableShadowed`, `AliasLoanShadowed`, & `LocalShrLoanLedger` -/

/-- `AbsProjEntry` holds `.borrowShr ℓ` directly or inside a `.borrowMut` / `.loanShr` payload. -/
def AbsEntryContainsBorrowShr (ℓ : LLBC.Loan) : AbsProjEntry → Prop
  | .borrowShr ℓ' _ => ℓ = ℓ'
  | .borrowMut _ v | .loanShr _ v => symValContainsBorrowShrLeaf ℓ v
  | _ => False

/-- Inductive `Ω.abs` borrow chain from an active non-`.loanMut` head entry (`head e_act`) to `.borrowShr ℓ`. -/
inductive AbsHeadShadowsBorrowShr (Ω : SymState) (head : AbsProjEntry → Prop) : LLBC.Loan → Prop where
  | direct {B : RegionAbs} {e_act e_bor : AbsProjEntry} {ℓ : LLBC.Loan} :
      B ∈ Ω.abs → e_act ∈ B.entries → head e_act →
      e_bor ∈ B.entries → AbsEntryContainsBorrowShr ℓ e_bor →
      AbsHeadShadowsBorrowShr Ω head ℓ
  | step {B : RegionAbs} {ℓ_mid : LLBC.Loan} {snap : SymVal} {e_bor : AbsProjEntry} {ℓ : LLBC.Loan} :
      B ∈ Ω.abs → .loanShr ℓ_mid snap ∈ B.entries →
      e_bor ∈ B.entries → AbsEntryContainsBorrowShr ℓ e_bor →
      AbsHeadShadowsBorrowShr Ω head ℓ_mid →
      AbsHeadShadowsBorrowShr Ω head ℓ

def AbsProjShadowsBorrowShr (Ω : SymState) (ℓ_root : LLBC.Loan) : Prop :=
  AbsHeadShadowsBorrowShr Ω (fun e => match e with | .projLoans _ _ _ => True | _ => False) ℓ_root

def AbsLoanShrShadowsBorrowShr (Ω : SymState) (ℓ_v ℓ_root : LLBC.Loan) : Prop :=
  AbsHeadShadowsBorrowShr Ω (fun e => match e with | .loanShr ℓ' _ => ℓ' = ℓ_v | _ => False) ℓ_root

theorem AbsHeadShadowsBorrowShr.toContainsBorrowShr {Ω : SymState} {head : AbsProjEntry → Prop} {ℓ : LLBC.Loan} :
    AbsHeadShadowsBorrowShr Ω head ℓ → SymStateContainsBorrowShr Ω ℓ
  | .direct hB _ _ he_bor hm => Or.inr (Or.inr ⟨_, hB, _, he_bor, hm⟩)
  | .step hB _ he_bor hm _ => Or.inr (Or.inr ⟨_, hB, _, he_bor, hm⟩)

theorem AbsHeadShadowsBorrowShr.map_abs {Ω₁ Ω₂ : SymState} {head₁ head₂ : AbsProjEntry → Prop}
    (habs : ∀ B ∈ Ω₁.abs, ∃ B' ∈ Ω₂.abs,
      (∀ e ∈ B.entries, head₁ e → ∃ e' ∈ B'.entries, head₂ e') ∧
      (∀ ℓ_m sn, .loanShr ℓ_m sn ∈ B.entries → ∃ sn', .loanShr ℓ_m sn' ∈ B'.entries) ∧
      (∀ ℓ₀ e, e ∈ B.entries → AbsEntryContainsBorrowShr ℓ₀ e → ∃ e' ∈ B'.entries, AbsEntryContainsBorrowShr ℓ₀ e'))
    {ℓ : LLBC.Loan} (h : AbsHeadShadowsBorrowShr Ω₁ head₁ ℓ) : AbsHeadShadowsBorrowShr Ω₂ head₂ ℓ := by
  induction h with
  | direct hB he_act hhd he_bor hm =>
    obtain ⟨B', hB', hh, _, hb⟩ := habs _ hB
    obtain ⟨e_act', he_act', hhd'⟩ := hh _ he_act hhd
    obtain ⟨e_bor', he_bor', hm'⟩ := hb _ _ he_bor hm
    exact .direct hB' he_act' hhd' he_bor' hm'
  | step hB hls he_bor hm _ ih =>
    obtain ⟨B', hB', _, hls', hb⟩ := habs _ hB
    obtain ⟨sn', hls_m⟩ := hls' _ _ hls
    obtain ⟨e_bor', he_bor', hm'⟩ := hb _ _ he_bor hm
    exact .step hB' hls_m he_bor' hm' ih

theorem AbsHeadShadowsBorrowShr.trans_loanShr {Ω : SymState} {head : AbsProjEntry → Prop} {ℓ_v ℓ_root : LLBC.Loan}
    (h1 : AbsHeadShadowsBorrowShr Ω head ℓ_v) (h2 : AbsLoanShrShadowsBorrowShr Ω ℓ_v ℓ_root) :
    AbsHeadShadowsBorrowShr Ω head ℓ_root := by
  induction h2 with
  | @direct B e_act e_bor ℓ hB he_act hhd he_bor hm =>
    cases e_act <;> try contradiction
    dsimp only at hhd; subst hhd; exact .step hB he_act he_bor hm h1
  | step hB hls he_bor hm _ ih => exact .step hB hls he_bor hm ih

def SymBShrReachableShadowed (krate : Crate) (ownsSnap : LLBC.Loan → Bool) (Ω : SymState)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ_root ℓ_phys : LLBC.Loan) (complSyms : List SymId := []) : Prop :=
  (∀ x v, Ω.getLocal? x = some (.live v) →
    valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v = 0 ∨ AbsProjShadowsBorrowShr Ω ℓ_root) ∧
  (∀ u v, Ω.getAnon? u = some v →
    valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v = 0 ∨ AbsProjShadowsBorrowShr Ω ℓ_root) ∧
  (∀ A ∈ Ω.abs,
    absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys A.entries +
      absEntriesSymBShrFracSum ownsSnap Γ_symB L A.entries (F_abs A.id) ℓ_phys = 0 ∨
    AbsProjShadowsBorrowShr Ω ℓ_root) ∧
  (complSymsShrFracSum krate Γ_symB L ℓ_phys complSyms = 0 ∨ AbsProjShadowsBorrowShr Ω ℓ_root)

def AliasLoanShadowed (krate : Crate) (ownsSnap : LLBC.Loan → Bool) (Ω : SymState)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (F_loc : LocalId → BorShrFracMap)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ_root ℓ_phys : LLBC.Loan) (complSyms : List SymId := []) : Prop :=
  (∀ ℓ_v, ℓ_v ≠ ℓ_root → L ℓ_v = ℓ_phys →
    stateShrFracSumSym (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB F_loc F_anon F_abs ℓ_v complSyms = 0 ∨
    AbsLoanShrShadowsBorrowShr Ω ℓ_v ℓ_root) ∧
  (∀ ℓ_v, ℓ_v ≠ ℓ_root → L ℓ_v = ℓ_phys →
    stateResOnlyFracSum (fun ℓ => ownsSnap (L ℓ)) Ω id F_loc F_anon F_abs ℓ_v = 0)

def RootShrShadowed (krate : Crate) (ownsSnap : LLBC.Loan → Bool) (Ω : SymState)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (F_loc : LocalId → BorShrFracMap)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ_root ℓ_phys : LLBC.Loan) (complSyms : List SymId := []) : Prop :=
  SymBShrReachableShadowed krate ownsSnap Ω Γ_symB L F_abs ℓ_root ℓ_phys complSyms ∧
  AliasLoanShadowed krate ownsSnap Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms

/-- Single entry in the `SymHole`-only physical shared-loan ledger (`LocalShrLoanLedger`). -/
structure LocalShrLoanLedgerEntry (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (Ω : SymState) (F_loc : LocalId → BorShrFracMap)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (complSyms : List SymId := []) : Type 2 where
  ℓ_root   : LLBC.Loan
  snap     : SymVal
  τ_snap   : SymTy
  polyTy   : PolyTyId
  place    : MrPlace
  ℓ_phys   : LLBC.Loan
  pin      : ShrLoanPinEntry T GF Eff pc
  q_ret    : Option Qp
  F_snap   : BorShrFracMap
  ownSnapRel : LLBCVal → IProp GF
  hosted   : ∃ h : SymHole, h.read? Ω = some (.loanShr ℓ_root snap)
  hL       : L ℓ_root = ℓ_phys
  hS       : S.get? ℓ_phys = some pin
  hsum     : optQpVal q_ret +
    stateShrFracSumPhys S.ownsSnapFn env.krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms = 1
  hshadow  : RootShrShadowed env.krate S.ownsSnapFn Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms
  hsnap_noLoans : snap.hasLoans = false
  hsnap_noBdp   : boxDerefPtrPlacesInVal snap = []
  howns_noBor   : pin.ownsSnap = true → snap.hasBorrows = false
  unshareWand :
    ∀ (E F_na : CoPset), ⌜↑syncN ⊆ E⌝ -∗
      pin.tokOf γt 1 ℓ_phys -∗ (ℓ_phys ↦addr place) -∗ NaPool γt F_na -∗
        |={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' pin.valLlbc⌝ ∗
          ownValPlace env.hκ.toInstCtx γt place polyTy v' ∗
          (if pin.ownsSnap then ownSnapRel v' else emp) ∗
          NaPool γt F_na
  ownSnapToFrac :
    ∀ v', ownSnapRel v' ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F_snap snap τ_snap v'

namespace LocalShrLoanLedgerEntry

/-- Project a tightened `hosted` witness to `SymHoleHostedLoanShr Ω e.ℓ_root`. -/
theorem hostedShr {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms) :
    SymHoleHostedLoanShr Ω e.ℓ_root :=
  let ⟨h, hr⟩ := e.hosted; ⟨h, e.snap, hr⟩

/-- Return-bucket resource owned by a ledger entry (`pin.tokOf γt q ℓ_phys` or `emp`). -/
noncomputable def retTok {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms) :
    IProp GF :=
  match e.q_ret with
  | some q => e.pin.tokOf γt q e.ℓ_phys
  | none => iprop(emp)

end LocalShrLoanLedgerEntry

private theorem rat_mem_le_sum {α : Type _} (xs : List α) (f : α → Rat) (x : α)
    (hnn : ∀ y ∈ xs, 0 ≤ f y) (hx : x ∈ xs) : f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · have h2 := rat_sum_nonneg ys f (fun z hz => hnn z (.tail _ hz)); grind
    · have h1 := hnn y (.head _); have h2 := ih (fun z hz => hnn z (.tail _ hz)) htl; grind

private theorem valShrFracSum_le_list {krate : Crate} {ownsSnap : LLBC.Loan → Bool}
    {Ω : SymState} {Γ_symB : SymBValEnv}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId} (ℓ : LLBC.Loan) :
    (∀ x v, Ω.getLocal? x = some (.live v) →
      valShrFracSum ownsSnap id (F_loc x) ℓ v ≤
        stateShrFracSumSym ownsSnap krate Ω Γ_symB F_loc F_anon F_abs ℓ complSyms) ∧
    (∀ u v, Ω.getAnon? u = some v →
      valShrFracSum ownsSnap id (F_anon u) ℓ v ≤
        stateShrFracSumSym ownsSnap krate Ω Γ_symB F_loc F_anon F_abs ℓ complSyms) ∧
    (∀ A ∈ Ω.abs,
      absEntriesShrFracSum ownsSnap id A.entries (F_abs A.id) ℓ ≤
        stateShrFracSumSym ownsSnap krate Ω Γ_symB F_loc F_anon F_abs ℓ complSyms) := by
  have hsymB := valSymBShrFracSum_nonneg ownsSnap Γ_symB id ℓ
  have hloc_nn : 0 ≤ (Ω.locals.toList.map fun (p : LocalId × LocalSlot) =>
      match p.2 with | .dead _ => 0 | .live v => valShrFracSum ownsSnap id (F_loc p.1) ℓ v + valSymBShrFracSum ownsSnap Γ_symB id ℓ v).sum :=
    rat_sum_nonneg _ _ fun ⟨_, s⟩ _ => by
      cases s with | dead _ => exact Rat.le_refl | live v => exact Rat.add_nonneg (valShrFracSum_nonneg ownsSnap id ℓ _ v) (hsymB v)
  have han_nn : 0 ≤ (Ω.anons.toList.map fun (p : LLBC.Unnamed × SymVal) =>
      valShrFracSum ownsSnap id (F_anon p.1) ℓ p.2 + valSymBShrFracSum ownsSnap Γ_symB id ℓ p.2).sum :=
    rat_sum_nonneg _ _ fun ⟨_, v⟩ _ => Rat.add_nonneg (valShrFracSum_nonneg ownsSnap id ℓ _ v) (hsymB v)
  have habs_nn : 0 ≤ (Ω.abs.map fun A =>
      absEntriesShrFracSum ownsSnap id A.entries (F_abs A.id) ℓ + absProjBorrowsShrFracSum krate Γ_symB id ℓ A.entries +
        absEntriesSymBShrFracSum ownsSnap Γ_symB id A.entries (F_abs A.id) ℓ).sum :=
    rat_sum_nonneg _ _ fun A _ => Rat.add_nonneg (Rat.add_nonneg (absEntriesShrFracSum_nonneg ownsSnap id ℓ _ _)
      (absProjBorrowsShrFracSum_nonneg krate Γ_symB id ℓ A.entries)) (absEntriesSymBShrFracSum_nonneg ownsSnap Γ_symB id ℓ _ _)
  have hcomp_nn : 0 ≤ complSymsShrFracSum krate Γ_symB id ℓ complSyms := by
    unfold complSymsShrFracSum; refine rat_sum_nonneg _ _ fun σ _ => ?_
    cases Γ_symB.get? σ with
    | none => exact Rat.le_refl
    | some _ => exact Rat.add_nonneg (typedValShrFracSum_nonneg krate id [.erased] ℓ _ _ _) (symBInnerFracSum_nonneg krate id [.erased] ℓ _)
  refine ⟨?_, ?_, ?_⟩
  · intro x v hx
    have hle1 := rat_mem_le_sum Ω.locals.toList (fun (p : LocalId × LocalSlot) =>
      match p.2 with | .dead _ => 0 | .live w => valShrFracSum ownsSnap id (F_loc p.1) ℓ w + valSymBShrFracSum ownsSnap Γ_symB id ℓ w)
      (x, .live v) (fun ⟨_, s⟩ _ => by
        cases s with | dead _ => exact Rat.le_refl | live w => exact Rat.add_nonneg (valShrFracSum_nonneg ownsSnap id ℓ _ w) (hsymB w))
      ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
    have hle2 : valShrFracSum ownsSnap id (F_loc x) ℓ v ≤ valShrFracSum ownsSnap id (F_loc x) ℓ v + valSymBShrFracSum ownsSnap Γ_symB id ℓ v := by
      have := hsymB v; grind
    unfold stateShrFracSumSym stateShrFracSumPhys; grind
  · intro u v hu
    have hle1 := rat_mem_le_sum Ω.anons.toList (fun (p : LLBC.Unnamed × SymVal) =>
      valShrFracSum ownsSnap id (F_anon p.1) ℓ p.2 + valSymBShrFracSum ownsSnap Γ_symB id ℓ p.2)
      (u, v) (fun ⟨_, w⟩ _ => Rat.add_nonneg (valShrFracSum_nonneg ownsSnap id ℓ _ w) (hsymB w))
      ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
    have hle2 : valShrFracSum ownsSnap id (F_anon u) ℓ v ≤ valShrFracSum ownsSnap id (F_anon u) ℓ v + valSymBShrFracSum ownsSnap Γ_symB id ℓ v := by
      have := hsymB v; grind
    unfold stateShrFracSumSym stateShrFracSumPhys; grind
  · intro A hA
    have hle1 := rat_mem_le_sum Ω.abs (fun B =>
      absEntriesShrFracSum ownsSnap id B.entries (F_abs B.id) ℓ + absProjBorrowsShrFracSum krate Γ_symB id ℓ B.entries +
        absEntriesSymBShrFracSum ownsSnap Γ_symB id B.entries (F_abs B.id) ℓ)
      A (fun B _ => Rat.add_nonneg (Rat.add_nonneg (absEntriesShrFracSum_nonneg ownsSnap id ℓ _ _)
        (absProjBorrowsShrFracSum_nonneg krate Γ_symB id ℓ B.entries))
        (absEntriesSymBShrFracSum_nonneg ownsSnap Γ_symB id ℓ _ _)) hA
    have hpb_nn := absProjBorrowsShrFracSum_nonneg krate Γ_symB id ℓ A.entries
    have hsb_nn := absEntriesSymBShrFracSum_nonneg ownsSnap Γ_symB id ℓ A.entries (F_abs A.id)
    unfold stateShrFracSumSym stateShrFracSumPhys; grind

private theorem valResFracSum_le_state {ownsSnap : LLBC.Loan → Bool} {Ω : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac} (ℓ : LLBC.Loan) :
    (∀ x v, Ω.getLocal? x = some (.live v) →
      valResFracSum ownsSnap id (F_loc x) ℓ v ≤ stateResOnlyFracSum ownsSnap Ω id F_loc F_anon F_abs ℓ) ∧
    (∀ u v, Ω.getAnon? u = some v →
      valResFracSum ownsSnap id (F_anon u) ℓ v ≤ stateResOnlyFracSum ownsSnap Ω id F_loc F_anon F_abs ℓ) ∧
    (∀ A ∈ Ω.abs,
      absEntriesResFracSum ownsSnap id A.entries (F_abs A.id) ℓ ≤
        stateResOnlyFracSum ownsSnap Ω id F_loc F_anon F_abs ℓ) := by
  have hloc_nn : 0 ≤ (Ω.locals.toList.map fun (p : LocalId × LocalSlot) =>
      match p.2 with | .dead _ => 0 | .live v => valResFracSum ownsSnap id (F_loc p.1) ℓ v).sum :=
    rat_sum_nonneg _ _ fun ⟨_, s⟩ _ => by cases s with | dead _ => exact Rat.le_refl | live _ => exact valResFracSum_nonneg ownsSnap id ℓ _ _
  have han_nn : 0 ≤ (Ω.anons.toList.map fun (p : LLBC.Unnamed × SymVal) =>
      valResFracSum ownsSnap id (F_anon p.1) ℓ p.2).sum :=
    rat_sum_nonneg _ _ fun ⟨_, _⟩ _ => valResFracSum_nonneg ownsSnap id ℓ _ _
  have habs_nn : 0 ≤ (Ω.abs.map fun A => absEntriesResFracSum ownsSnap id A.entries (F_abs A.id) ℓ).sum :=
    rat_sum_nonneg _ _ fun A _ => absEntriesResFracSum_nonneg ownsSnap id ℓ A.entries (F_abs A.id)
  refine ⟨?_, ?_, ?_⟩
  · intro x v hx
    have hle1 := rat_mem_le_sum Ω.locals.toList (fun (p : LocalId × LocalSlot) =>
      match p.2 with | .dead _ => 0 | .live w => valResFracSum ownsSnap id (F_loc p.1) ℓ w)
      (x, .live v) (fun ⟨_, s⟩ _ => by cases s with | dead _ => exact Rat.le_refl | live _ => exact valResFracSum_nonneg ownsSnap id ℓ _ _)
      ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
    unfold stateResOnlyFracSum; grind
  · intro u v hu
    have hle1 := rat_mem_le_sum Ω.anons.toList (fun (p : LLBC.Unnamed × SymVal) =>
      valResFracSum ownsSnap id (F_anon p.1) ℓ p.2)
      (u, v) (fun ⟨_, _⟩ _ => valResFracSum_nonneg ownsSnap id ℓ _ _) ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
    unfold stateResOnlyFracSum; grind
  · intro A hA
    have hle1 := rat_mem_le_sum Ω.abs (fun B => absEntriesResFracSum ownsSnap id B.entries (F_abs B.id) ℓ)
      A (fun B _ => absEntriesResFracSum_nonneg ownsSnap id ℓ _ _) hA
    unfold stateResOnlyFracSum; grind

mutual
  private theorem valShrFracSum_eq_valResFracSum_of_alias_zero (ownsSnap : LLBC.Loan → Bool)
      (L : LLBC.Loan → LLBC.Loan) (ℓ_root ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (v : SymVal),
        (¬ symValContainsBorrowShrLeaf ℓ_root v) →
        (∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
          valShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id F ℓ v = 0) →
        valShrFracSum ownsSnap L F ℓ_phys v = valResFracSum ownsSnap L F ℓ_phys v
    | F, .borrowShr ℓ _ => fun hroot halias => by
      rw [valShrFracSum.eq_def, valResFracSum.eq_def]; dsimp only; split
      · rename_i hEq
        have hL : L ℓ = ℓ_phys := beq_iff_eq.mp hEq
        have hne : ℓ ≠ ℓ_root := fun he => by subst he; exact hroot .borrowShr
        have h0 := halias ℓ hne hL
        rw [valShrFracSum.eq_def] at h0; simpa using h0
      · rfl
    | F, .borrowRes ℓ _ => fun _ _ => by
      rw [valShrFracSum.eq_def, valResFracSum.eq_def]
    | F, .loanShr ℓ snap => fun hroot halias => by
      rw [valShrFracSum.eq_def, valResFracSum.eq_def]; dsimp only; split
      · rfl
      · rename_i hos
        refine valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys F.atInner snap
          (fun h => hroot (.loanShr h)) (fun ℓ' hne hL => ?_)
        have h0 := halias ℓ' hne hL
        rw [valShrFracSum.eq_def] at h0; dsimp only at h0
        simpa [hos] using h0
    | F, .box inner => fun hroot halias => by
      rw [valShrFracSum.eq_def, valResFracSum.eq_def]
      refine valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys F.atInner inner
        (fun h => hroot (.box h)) (fun ℓ hne hL => ?_)
      have h0 := halias ℓ hne hL; rw [valShrFracSum.eq_def] at h0; exact h0
    | F, .borrowMut _ inner => fun hroot halias => by
      rw [valShrFracSum.eq_def, valResFracSum.eq_def]
      refine valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys F.atInner inner
        (fun h => hroot (.borrowMut h)) (fun ℓ hne hL => ?_)
      have h0 := halias ℓ hne hL; rw [valShrFracSum.eq_def] at h0; exact h0
    | F, .tuple fs | F, .variant _ _ _ fs | F, .array _ fs | F, .slice _ fs => fun hroot halias => by
      rw [valShrFracSum.eq_def, valResFracSum.eq_def]
      refine valShrFracSumList_eq_valResFracSumList_of_alias_zero ownsSnap L ℓ_root ℓ_phys F 0 fs
        (fun f hf h => by
          first | exact hroot (.tuple hf h) | exact hroot (.variant hf h)
                | exact hroot (.array hf h) | exact hroot (.slice hf h))
        (fun ℓ hne hL => ?_)
      have h0 := halias ℓ hne hL; rw [valShrFracSum.eq_def] at h0; exact h0
    | _, .bot _ | _, .loanMut _ _ | _, .ignored _ | _, .sym _ _ | _, .symB _ _
    | _, .bool _ | _, .int _ _ | _, .char _ | _, .fnDef _
    | _, .boxDerefPtr _ _ | _, .borrowFake _ => fun _ _ => by
      rw [valShrFracSum.eq_def, valResFracSum.eq_def]
  termination_by _ v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem valShrFracSumList_eq_valResFracSumList_of_alias_zero (ownsSnap : LLBC.Loan → Bool)
      (L : LLBC.Loan → LLBC.Loan) (ℓ_root ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal),
        (∀ f ∈ fs, ¬ symValContainsBorrowShrLeaf ℓ_root f) →
        (∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
          valShrFracSumList (fun ℓ' => ownsSnap (L ℓ')) id F ℓ k fs = 0) →
        valShrFracSumList ownsSnap L F ℓ_phys k fs = valResFracSumList ownsSnap L F ℓ_phys k fs
    | _, _, [] => fun _ _ => by rw [valShrFracSumList.eq_def, valResFracSumList.eq_def]
    | F, k, f :: fs => fun hroot halias => by
      rw [valShrFracSumList.eq_def, valResFracSumList.eq_def]; dsimp only
      have hpart : ∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
          valShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F.atIdx k) ℓ f = 0 ∧
          valShrFracSumList (fun ℓ' => ownsSnap (L ℓ')) id F ℓ (k + 1) fs = 0 := by
        intro ℓ hne hL
        have h0 := halias ℓ hne hL; rw [valShrFracSumList.eq_def] at h0; dsimp only at h0
        exact rat_add_eq_zero_iff_nonneg (valShrFracSum_nonneg _ id ℓ _ f)
          (valShrFracSumList_nonneg _ id ℓ F (k + 1) fs) h0
      rw [valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys (F.atIdx k) f
          (hroot f (.head _)) (fun ℓ hne hL => (hpart ℓ hne hL).1),
        valShrFracSumList_eq_valResFracSumList_of_alias_zero ownsSnap L ℓ_root ℓ_phys F (k + 1) fs
          (fun g hg => hroot g (.tail _ hg)) (fun ℓ hne hL => (hpart ℓ hne hL).2)]
  termination_by _ _ fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem ovs_list_containsBorrowRes_false {ℓ : LLBC.Loan} {fs : List SymVal}
    (h : (fs.attach.any fun ⟨f, _⟩ => f.containsBorrowRes ℓ) = false) :
    ∀ f ∈ fs, f.containsBorrowRes ℓ = false := by
  rw [List.any_eq_false] at h
  exact fun f hf => Bool.eq_false_iff.mpr fun hc => h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩) hc

mutual
  private theorem valResFracSum_eq_zero_of_alias_zero (ownsSnap : LLBC.Loan → Bool)
      (L : LLBC.Loan → LLBC.Loan) (ℓ_root ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (v : SymVal),
        (v.containsBorrowRes ℓ_root = false) →
        (∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys → valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id F ℓ v = 0) →
        valResFracSum ownsSnap L F ℓ_phys v = 0
    | F, .borrowRes ℓ _ => fun hroot halias => by
      rw [valResFracSum.eq_def]; dsimp only; split
      · rename_i hEq
        have hL : L ℓ = ℓ_phys := beq_iff_eq.mp hEq
        have hne : ℓ ≠ ℓ_root := fun he => by subst he; simp [SymVal.containsBorrowRes] at hroot
        have h0 := halias ℓ hne hL
        rw [valResFracSum.eq_def] at h0; simpa using h0
      · rfl
    | F, .loanShr ℓ snap => fun hroot halias => by
      rw [valResFracSum.eq_def]; dsimp only; split
      · rfl
      · rename_i hos
        refine valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F.atInner snap
          (by simpa [SymVal.containsBorrowRes] using hroot) (fun ℓ' hne hL => ?_)
        have h0 := halias ℓ' hne hL; rw [valResFracSum.eq_def] at h0; dsimp only at h0; simpa [hos] using h0
    | F, .box inner | F, .borrowMut _ inner => fun hroot halias => by
      rw [valResFracSum.eq_def]
      refine valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F.atInner inner
        (by simpa [SymVal.containsBorrowRes] using hroot) (fun ℓ hne hL => ?_)
      have h0 := halias ℓ hne hL; rw [valResFracSum.eq_def] at h0; exact h0
    | F, .tuple fs | F, .variant _ _ _ fs | F, .array _ fs | F, .slice _ fs => fun hroot halias => by
      rw [valResFracSum.eq_def]
      refine valResFracSumList_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F 0 fs
        (ovs_list_containsBorrowRes_false (by simpa [SymVal.containsBorrowRes] using hroot)) (fun ℓ hne hL => ?_)
      have h0 := halias ℓ hne hL; rw [valResFracSum.eq_def] at h0; exact h0
    | _, .bot _ | _, .loanMut _ _ | _, .ignored _ | _, .sym _ _ | _, .symB _ _
    | _, .bool _ | _, .int _ _ | _, .char _ | _, .fnDef _
    | _, .boxDerefPtr _ _ | _, .borrowShr _ _ | _, .borrowFake _ => fun _ _ => by
      rw [valResFracSum.eq_def]
  termination_by _ v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem valResFracSumList_eq_zero_of_alias_zero (ownsSnap : LLBC.Loan → Bool)
      (L : LLBC.Loan → LLBC.Loan) (ℓ_root ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal),
        (∀ f ∈ fs, f.containsBorrowRes ℓ_root = false) →
        (∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys → valResFracSumList (fun ℓ' => ownsSnap (L ℓ')) id F ℓ k fs = 0) →
        valResFracSumList ownsSnap L F ℓ_phys k fs = 0
    | _, _, [] => fun _ _ => by rw [valResFracSumList.eq_def]
    | F, k, f :: fs => fun hroot halias => by
      rw [valResFracSumList.eq_def]; dsimp only
      have hpart : ∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
          valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F.atIdx k) ℓ f = 0 ∧
          valResFracSumList (fun ℓ' => ownsSnap (L ℓ')) id F ℓ (k + 1) fs = 0 := by
        intro ℓ hne hL
        have h0 := halias ℓ hne hL; rw [valResFracSumList.eq_def] at h0; dsimp only at h0
        exact rat_add_eq_zero_iff_nonneg (valResFracSum_nonneg _ id ℓ _ f)
          (valResFracSumList_nonneg _ id ℓ F (k + 1) fs) h0
      rw [valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys (F.atIdx k) f
          (hroot f (.head _)) (fun ℓ hne hL => (hpart ℓ hne hL).1),
        valResFracSumList_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F (k + 1) fs
          (fun g hg => hroot g (.tail _ hg)) (fun ℓ hne hL => (hpart ℓ hne hL).2),
        Rat.add_zero]
  termination_by _ _ fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem absEntriesShrFracSum_eq_absEntriesResFracSum_of_alias_zero
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_root ℓ_phys : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, (∀ ty, e ≠ .borrowShr ℓ_root ty) ∧
        (∀ ℓ v, e = .borrowMut ℓ v → ¬ symValContainsBorrowShrLeaf ℓ_root v) ∧
        (∀ ℓ snap, e = .loanShr ℓ snap → ¬ symValContainsBorrowShrLeaf ℓ_root snap)) →
      (∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
        absEntriesShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id es fs ℓ = 0) →
      absEntriesShrFracSum ownsSnap L es fs ℓ_phys = absEntriesResFracSum ownsSnap L es fs ℓ_phys
  | [], _, _, _ | _, [], _, _ => by simp [absEntriesShrFracSum, absEntriesResFracSum]
  | e :: es, f :: fs, hroot, halias => by
    rw [absEntriesShrFracSum_cons, absEntriesResFracSum_cons]
    have hpart : ∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
        absEntryFracVal (fun ℓ' => ownsSnap (L ℓ')) id ℓ e f = 0 ∧
        absEntriesShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id es fs ℓ = 0 := by
      intro ℓ hne hL
      have h0 := halias ℓ hne hL; rw [absEntriesShrFracSum_cons] at h0
      exact rat_add_eq_zero_iff_nonneg (absEntryFracVal_nonneg _ id ℓ e f)
        (absEntriesShrFracSum_nonneg _ id ℓ es fs) h0
    have ⟨hbs, hbm, hls⟩ := hroot e (.head _)
    have hhd : absEntryFracVal ownsSnap L ℓ_phys e f = absEntryResFracVal ownsSnap L ℓ_phys e f := by
      cases e with
      | borrowShr ℓ' ty => cases f with | none | parked | sub _ => rfl | shr q =>
        dsimp only [absEntryFracVal, absEntryResFracVal]; split
        · rename_i hEq
          have hh := (hpart ℓ' (fun he => by subst he; exact hbs ty rfl) (beq_iff_eq.mp hEq)).1
          dsimp only [absEntryFracVal, id] at hh; simpa using hh
        · rfl
      | borrowMut ℓ' v => cases f with | none | parked | shr _ => rfl | sub F_in => cases v with
        | ignored _ => rfl
        | _ => exact valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys F_in _ (hbm ℓ' _ rfl) (fun ℓ hne hL => (hpart ℓ hne hL).1)
      | loanShr ℓ' snap => cases f with | none | parked | shr _ => rfl | sub F_in =>
        dsimp only [absEntryFracVal, absEntryResFracVal]; split
        · rfl
        · rename_i hos; refine valShrFracSum_eq_valResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys F_in snap (hls ℓ' snap rfl) (fun ℓ hne hL => ?_)
          have hh := (hpart ℓ hne hL).1; dsimp only [absEntryFracVal] at hh; simpa [hos] using hh
      | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => cases f <;> rfl
    rw [hhd, absEntriesShrFracSum_eq_absEntriesResFracSum_of_alias_zero ownsSnap L ℓ_root ℓ_phys es fs
      (fun g hg => hroot g (.tail _ hg)) (fun ℓ hne hL => (hpart ℓ hne hL).2)]

private theorem absEntriesResFracSum_eq_zero_of_alias_zero (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_root ℓ_phys : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es,
        (∀ ℓ v, e = .borrowMut ℓ v → v.containsBorrowRes ℓ_root = false) ∧
        (∀ ℓ snap, e = .loanShr ℓ snap → snap.containsBorrowRes ℓ_root = false)) →
      (∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
        absEntriesResFracSum (fun ℓ' => ownsSnap (L ℓ')) id es fs ℓ = 0) →
      absEntriesResFracSum ownsSnap L es fs ℓ_phys = 0
  | [], _, _, _ | _, [], _, _ => by simp [absEntriesResFracSum]
  | e :: es, f :: fs, hroot, halias => by
    rw [absEntriesResFracSum_cons]
    have hpart : ∀ ℓ, ℓ ≠ ℓ_root → L ℓ = ℓ_phys →
        absEntryResFracVal (fun ℓ' => ownsSnap (L ℓ')) id ℓ e f = 0 ∧
        absEntriesResFracSum (fun ℓ' => ownsSnap (L ℓ')) id es fs ℓ = 0 := by
      intro ℓ hne hL
      have h0 := halias ℓ hne hL; rw [absEntriesResFracSum_cons] at h0
      exact rat_add_eq_zero_iff_nonneg (absEntryResFracVal_nonneg _ id ℓ e f)
        (absEntriesResFracSum_nonneg _ id ℓ es fs) h0
    have ⟨hbm, hls⟩ := hroot e (.head _)
    have hhd0 : absEntryResFracVal ownsSnap L ℓ_phys e f = 0 := by
      cases e with
      | borrowMut ℓ' v => cases f with | none | parked | shr _ => rfl | sub F_in => cases v with
        | ignored _ => rfl
        | _ => exact valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F_in _ (hbm ℓ' _ rfl) (fun ℓ hne hL => (hpart ℓ hne hL).1)
      | loanShr ℓ' snap => cases f with | none | parked | shr _ => rfl | sub F_in =>
        dsimp only [absEntryResFracVal]; split
        · rfl
        · rename_i hos; refine valResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys F_in snap (hls ℓ' snap rfl) (fun ℓ hne hL => ?_)
          have hh := (hpart ℓ hne hL).1; dsimp only [absEntryResFracVal] at hh; simpa [hos] using hh
      | loanMut _ _ | borrowShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => cases f <;> rfl
    rw [hhd0, Rat.zero_add]
    exact absEntriesResFracSum_eq_zero_of_alias_zero ownsSnap L ℓ_root ℓ_phys es fs
      (fun g hg => hroot g (.tail _ hg)) (fun ℓ hne hL => (hpart ℓ hne hL).2)

/-- Whenever `¬ SymStateContainsBorrowShr Ω e.ℓ_root`, `RootShrShadowed` forces all `.borrowShr`,
    `.symB`, `.projBorrows`, alias, and complement-bag fractions mapped to `e.ℓ_phys` to vanish,
    reducing `stateShrFracSumPhys` identically to `stateResOnlyFracSum`. -/
theorem stateShrFracSumPhys_eq_stateResOnlyFracSum_of_not_containsBorrowShr
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (hnoShr : ¬ SymStateContainsBorrowShr Ω e.ℓ_root) :
    stateShrFracSumPhys S.ownsSnapFn env.krate Ω Γ_symB L F_loc F_anon F_abs e.ℓ_phys complSyms =
      stateResOnlyFracSum S.ownsSnapFn Ω L F_loc F_anon F_abs e.ℓ_phys := by
  obtain ⟨⟨hsym_loc, hsym_an, hsym_abs, hsym_comp⟩, ⟨hal_shr, _⟩⟩ := e.hshadow
  unfold stateShrFracSumPhys stateResOnlyFracSum
  have hnoAbs : ∀ {head}, ¬ AbsHeadShadowsBorrowShr Ω head e.ℓ_root := fun h => hnoShr h.toContainsBorrowShr
  rw [rat_sum_eq Ω.locals.toList _ (fun p =>
      match p.2 with | .dead _ => 0 | .live v => valResFracSum S.ownsSnapFn L (F_loc p.1) e.ℓ_phys v)
    (fun ⟨x, s⟩ hm => by
      cases s with
      | dead _ => rfl
      | live v =>
        have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
        have h1 := valShrFracSum_eq_valResFracSum_of_alias_zero S.ownsSnapFn L e.ℓ_root e.ℓ_phys (F_loc x) v
          (fun hc => hnoShr (Or.inl ⟨x, v, hx, hc⟩)) (fun ℓ hne hL => by
            have h0 := (hal_shr ℓ hne hL).resolve_right hnoAbs
            have hle := (valShrFracSum_le_list (krate := env.krate) (ownsSnap := fun ℓ' => S.ownsSnapFn (L ℓ'))
              (Ω := Ω) (Γ_symB := Γ_symB) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) (complSyms := complSyms) ℓ).1 x v hx
            have hnn := valShrFracSum_nonneg (fun ℓ' => S.ownsSnapFn (L ℓ')) id ℓ (F_loc x) v; grind)
        dsimp only; rw [h1, (hsym_loc x v hx).resolve_right hnoAbs, Rat.add_zero])]
  rw [rat_sum_eq Ω.anons.toList _ (fun p => valResFracSum S.ownsSnapFn L (F_anon p.1) e.ℓ_phys p.2)
    (fun ⟨u, v⟩ hm => by
      have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
      have h1 := valShrFracSum_eq_valResFracSum_of_alias_zero S.ownsSnapFn L e.ℓ_root e.ℓ_phys (F_anon u) v
        (fun hc => hnoShr (Or.inr (Or.inl ⟨u, v, hu, hc⟩))) (fun ℓ hne hL => by
          have h0 := (hal_shr ℓ hne hL).resolve_right hnoAbs
          have hle := (valShrFracSum_le_list (krate := env.krate) (ownsSnap := fun ℓ' => S.ownsSnapFn (L ℓ'))
            (Ω := Ω) (Γ_symB := Γ_symB) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) (complSyms := complSyms) ℓ).2.1 u v hu
          have hnn := valShrFracSum_nonneg (fun ℓ' => S.ownsSnapFn (L ℓ')) id ℓ (F_anon u) v; grind)
      dsimp only; rw [h1, (hsym_an u v hu).resolve_right hnoAbs, Rat.add_zero])]
  rw [rat_sum_eq Ω.abs _ (fun A => absEntriesResFracSum S.ownsSnapFn L A.entries (F_abs A.id) e.ℓ_phys)
    (fun A hA => by
      have h1 := absEntriesShrFracSum_eq_absEntriesResFracSum_of_alias_zero S.ownsSnapFn L e.ℓ_root e.ℓ_phys A.entries (F_abs A.id)
        (fun en hen => ⟨fun ty heq => by subst heq; exact hnoShr (Or.inr (Or.inr ⟨A, hA, .borrowShr e.ℓ_root ty, hen, rfl⟩)),
          fun ℓ v heq hc => by subst heq; exact hnoShr (Or.inr (Or.inr ⟨A, hA, .borrowMut ℓ v, hen, hc⟩)),
          fun ℓ snap heq hc => by subst heq; exact hnoShr (Or.inr (Or.inr ⟨A, hA, .loanShr ℓ snap, hen, hc⟩))⟩)
        (fun ℓ hne hL => by
          have h0 := (hal_shr ℓ hne hL).resolve_right hnoAbs
          have hle := (valShrFracSum_le_list (krate := env.krate) (ownsSnap := fun ℓ' => S.ownsSnapFn (L ℓ'))
            (Ω := Ω) (Γ_symB := Γ_symB) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) (complSyms := complSyms) ℓ).2.2 A hA
          have hnn := absEntriesShrFracSum_nonneg (fun ℓ' => S.ownsSnapFn (L ℓ')) id ℓ A.entries (F_abs A.id); grind)
      rw [h1, Rat.add_assoc, (hsym_abs A hA).resolve_right hnoAbs, Rat.add_zero])]
  have hcomp0 := hsym_comp.resolve_right hnoAbs
  rw [hcomp0, Rat.add_zero]

namespace LocalShrLoanLedgerEntry

private theorem ovs_containsBorrowShrRes_of_leaf {ℓ : LLBC.Loan} :
    ∀ {v : SymVal}, symValContainsBorrowShrLeaf ℓ v → v.containsBorrowShrRes ℓ = true
  | _, .borrowShr => by simp [SymVal.containsBorrowShrRes]
  | _, .box h | _, .borrowMut h | _, .loanShr h => by
    simpa [SymVal.containsBorrowShrRes] using ovs_containsBorrowShrRes_of_leaf h
  | _, .tuple hm h | _, .variant hm h | _, .array hm h | _, .slice hm h => by
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, ovs_containsBorrowShrRes_of_leaf h⟩

/-- Pure `endShrLoan` helper (`¬ Ω.containsBorrowShrRes ℓ_root → q_ret = some 1`). -/
theorem q_ret_eq_one_of_not_containsBorrowShrRes
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (hno : ¬ Ω.containsBorrowShrRes e.ℓ_root) : e.q_ret = some 1 := by
  have hnoShr : ¬ SymStateContainsBorrowShr Ω e.ℓ_root := by
    rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, en, hen, hm⟩)
    · exact hno (Or.inl ⟨x, v, hx, ovs_containsBorrowShrRes_of_leaf hv⟩)
    · exact hno (Or.inr (Or.inl ⟨u, v, hu, ovs_containsBorrowShrRes_of_leaf hv⟩))
    · have hce : en.containsBorrowShrRes e.ℓ_root = true := by
        cases en with
        | borrowShr ℓ' _ => dsimp only at hm; subst hm; simp [AbsProjEntry.containsBorrowShrRes]
        | borrowMut _ v | loanShr _ v =>
          dsimp only at hm; simp [AbsProjEntry.containsBorrowShrRes, ovs_containsBorrowShrRes_of_leaf hm]
        | _ => exact False.elim hm
      exact hno (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨en, hen, hce⟩⟩))
  have hphys_eq := stateShrFracSumPhys_eq_stateResOnlyFracSum_of_not_containsBorrowShr e hnoShr
  obtain ⟨_, hal⟩ := e.hshadow
  have hres0 : stateResOnlyFracSum S.ownsSnapFn Ω L F_loc F_anon F_abs e.ℓ_phys = 0 := by
    unfold stateResOnlyFracSum
    rw [rat_sum_eq_zero Ω.locals.toList _ (fun ⟨x, s⟩ hm => by
      cases s with | dead _ => rfl | live v =>
        have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
        refine valResFracSum_eq_zero_of_alias_zero S.ownsSnapFn L e.ℓ_root e.ℓ_phys (F_loc x) v
          (Bool.eq_false_iff.mpr fun hc => hno (Or.inl ⟨x, v, hx, SymVal.containsBorrowShrRes_of_containsBorrowRes hc⟩))
          (fun ℓ hne hL => by
            have h0 := hal.2 ℓ hne hL
            have hle := (valResFracSum_le_state (ownsSnap := fun ℓ' => S.ownsSnapFn (L ℓ')) (Ω := Ω) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) ℓ).1 x v hx
            have hnn := valResFracSum_nonneg (fun ℓ' => S.ownsSnapFn (L ℓ')) id ℓ (F_loc x) v; grind)),
      rat_sum_eq_zero Ω.anons.toList _ (fun ⟨u, v⟩ hm => by
        have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
        refine valResFracSum_eq_zero_of_alias_zero S.ownsSnapFn L e.ℓ_root e.ℓ_phys (F_anon u) v
          (Bool.eq_false_iff.mpr fun hc => hno (Or.inr (Or.inl ⟨u, v, hu, SymVal.containsBorrowShrRes_of_containsBorrowRes hc⟩)))
          (fun ℓ hne hL => by
            have h0 := hal.2 ℓ hne hL
            have hle := (valResFracSum_le_state (ownsSnap := fun ℓ' => S.ownsSnapFn (L ℓ')) (Ω := Ω) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) ℓ).2.1 u v hu
            have hnn := valResFracSum_nonneg (fun ℓ' => S.ownsSnapFn (L ℓ')) id ℓ (F_anon u) v; grind)),
      rat_sum_eq_zero Ω.abs _ (fun A hA =>
        absEntriesResFracSum_eq_zero_of_alias_zero S.ownsSnapFn L e.ℓ_root e.ℓ_phys A.entries (F_abs A.id)
          (fun en hen => ⟨fun ℓ v heq => Bool.eq_false_iff.mpr fun hc => by subst heq; exact hno (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ v, hen, by simp [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes_of_containsBorrowRes hc]⟩⟩)),
            fun ℓ snap heq => Bool.eq_false_iff.mpr fun hc => by subst heq; exact hno (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ snap, hen, by simp [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes_of_containsBorrowRes hc]⟩⟩))⟩)
          (fun ℓ hne hL => by
            have h0 := hal.2 ℓ hne hL
            have hle := (valResFracSum_le_state (ownsSnap := fun ℓ' => S.ownsSnapFn (L ℓ')) (Ω := Ω) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) ℓ).2.2 A hA
            have hnn := absEntriesResFracSum_nonneg (fun ℓ' => S.ownsSnapFn (L ℓ')) id ℓ A.entries (F_abs A.id); grind))]
    simp [Rat.add_zero]
  have hsum := e.hsum
  rw [hphys_eq, hres0, Rat.add_zero] at hsum
  cases hqr : e.q_ret with
  | none => rw [hqr] at hsum; simp at hsum
  | some q =>
    rw [hqr, optQpVal_some] at hsum
    congr 1; exact Subtype.ext hsum

/-- Pure `activateResBor` helper (`¬ Ω.containsBorrowShr ℓ_root → optQpVal q_ret + q_resBor = 1`). -/
theorem optQpVal_q_ret_add_q_resBor_eq_one_of_not_containsBorrowShr
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (hnoShr : ¬ SymStateContainsBorrowShr Ω e.ℓ_root) (q_resBor : Qp)
    (hres_eq : stateResOnlyFracSum S.ownsSnapFn Ω L F_loc F_anon F_abs e.ℓ_phys = q_resBor.val) :
    optQpVal e.q_ret + q_resBor.val = 1 := by
  have hphys_eq := stateShrFracSumPhys_eq_stateResOnlyFracSum_of_not_containsBorrowShr e hnoShr
  have hsum := e.hsum; rw [hphys_eq, hres_eq] at hsum; exact hsum

/-- Reassemble `e.pin.tokOf γt 1 e.ℓ_phys` and fire `e.unshareWand` when `¬ Ω.containsBorrowShrRes e.ℓ_root`
    (`endShrLoan` on a `SymHole`-hosted `.loanShr`). -/
theorem reassemble_unshare_of_not_containsBorrowShrRes
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (hno : ¬ Ω.containsBorrowShrRes e.ℓ_root)
    (E F_na : CoPset) (hsub : ↑syncN ⊆ E) :
    e.retTok ∗ (e.ℓ_phys ↦addr e.place) ∗ NaPool γt F_na ⊢@{IProp GF}
      |={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' e.pin.valLlbc⌝ ∗
        ownValPlace env.hκ.toInstCtx γt e.place e.polyTy v' ∗
        (if e.pin.ownsSnap then e.ownSnapRel v' else emp) ∗
        NaPool γt F_na := by
  have hq1 := e.q_ret_eq_one_of_not_containsBorrowShrRes hno
  unfold retTok; rw [hq1]
  iintro ⟨Htok, #Haddr, Hpool⟩
  iapply (e.unshareWand E F_na) $$ [] Htok Haddr Hpool
  ipureintro; exact hsub

/-- Reassemble `e.pin.tokOf γt 1 e.ℓ_phys` from `e.retTok ∗ e.pin.tokOf γt q_resBor e.ℓ_phys` and
    fire `e.unshareWand` when `¬ SymStateContainsBorrowShr Ω e.ℓ_root` (`activateResBor`). -/
theorem reassemble_unshare_activateResBor
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (hnoShr : ¬ SymStateContainsBorrowShr Ω e.ℓ_root)
    (q_resBor : Qp)
    (hres_eq : stateResOnlyFracSum S.ownsSnapFn Ω L F_loc F_anon F_abs e.ℓ_phys = q_resBor.val)
    (E F_na : CoPset) (hsub : ↑syncN ⊆ E) :
    e.retTok ∗ e.pin.tokOf γt q_resBor e.ℓ_phys ∗ (e.ℓ_phys ↦addr e.place) ∗ NaPool γt F_na ⊢@{IProp GF}
      |={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' e.pin.valLlbc⌝ ∗
        ownValPlace env.hκ.toInstCtx γt e.place e.polyTy v' ∗
        (if e.pin.ownsSnap then e.ownSnapRel v' else emp) ∗
        NaPool γt F_na := by
  have h1 := e.optQpVal_q_ret_add_q_resBor_eq_one_of_not_containsBorrowShr hnoShr q_resBor hres_eq
  unfold retTok
  cases hqr : e.q_ret with
  | none =>
    rw [hqr, optQpVal_none, Rat.zero_add] at h1
    have hq1 : q_resBor = 1 := Subtype.ext h1
    subst hq1
    iintro ⟨_, Htok, #Haddr, Hpool⟩
    iapply (e.unshareWand E F_na) $$ [] Htok Haddr Hpool
    ipureintro; exact hsub
  | some q_r =>
    rw [hqr, optQpVal_some] at h1
    have hq1 : q_r + q_resBor = 1 := Subtype.ext h1
    iintro ⟨Hr, Hb, #Haddr, Hpool⟩
    have hadd := ((e.pin.instFractionalTokOf γt e.ℓ_phys).fractional q_r q_resBor).mpr
    rw [hq1] at hadd
    icases hadd $$ [Hr Hb] with Htok1
    · iframe Hr Hb
    iapply (e.unshareWand E F_na) $$ [] Htok1 Haddr Hpool
    ipureintro; exact hsub

end LocalShrLoanLedgerEntry

/-- Complete `SymHole`-only shared-loan ledger (`LocalShrLoanLedger`). -/
structure LocalShrLoanLedger (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (Ω : SymState) (F_loc : LocalId → BorShrFracMap)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (complSyms : List SymId := []) : Type 2 where
  entries : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
  nodupRoot : (entries.map (·.ℓ_root)).Nodup
  covers : ∀ ℓ_root : LLBC.Loan, SymHoleHostedLoanShr Ω ℓ_root → ∃ e ∈ entries, e.ℓ_root = ℓ_root

/-- Iris invariant bundled by `LocalShrLoanLedger`: owns all return-bucket tokens `e.retTok`. -/
noncomputable def LocalShrLoanLedger.inv {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    (ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms) : IProp GF :=
  [∗list] e ∈ ledger.entries, e.retTok

/-! ### 4.3 `StaticShrLoanReserve` (Persistent `'static` Globals & Lazy/Literal Materialization) -/

/-- State of a single `'static` loan `ℓ ∈ Ω.staticLoans` (`L ℓ = ℓ`) relative to `sglob` and `S`. -/
inductive StaticShrLoanReserveEntry (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (sglob : StaticGlobalEnv T GF Eff pc) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (ℓ : LLBC.Loan) (symTy : SymTy) : Type 1 where
  | unmaterialized (eg : StaticGlobalEntry T GF Eff pc) (hmem : eg ∈ sglob.entries)
      (hloan : eg.staticLoan = ℓ) (hsym : eg.symTy = symTy) (hunpin : S.get? ℓ = none)
  | pinned (eg : StaticGlobalEntry T GF Eff pc) (hmem : eg ∈ sglob.entries)
      (hloan : eg.staticLoan = ℓ) (hsym : eg.symTy = symTy)
      (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_res : Qp) (hpin : S.Pins ℓ eg.H eg.hiVal w_pin u_pin)

namespace StaticShrLoanReserveEntry

noncomputable def resTok {sglob : StaticGlobalEnv T GF Eff pc} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {ℓ : LLBC.Loan} {symTy : SymTy} :
    StaticShrLoanReserveEntry T GF Eff pc sglob S γt ℓ symTy → IProp GF
  | .unmaterialized _ _ _ _ _ => iprop(emp)
  | .pinned eg _ _ _ w_pin u_pin q_res _ => hiLoanShrTok eg.H γt q_res ℓ eg.hiVal w_pin u_pin

/-- Halve `q_res` on a subsequent read of a pinned `'static` global in 0 steps. -/
theorem halve_pinned {sglob : StaticGlobalEnv T GF Eff pc} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {ℓ : LLBC.Loan} {symTy : SymTy}
    {eg : StaticGlobalEntry T GF Eff pc} (hmem : eg ∈ sglob.entries) (hloan : eg.staticLoan = ℓ)
    (hsym : eg.symTy = symTy) (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_res : Qp)
    (hpin : S.Pins ℓ eg.H eg.hiVal w_pin u_pin) :
    let e₀ : StaticShrLoanReserveEntry T GF Eff pc sglob S γt ℓ symTy := pinned eg hmem hloan hsym w_pin u_pin q_res hpin
    let e₁ : StaticShrLoanReserveEntry T GF Eff pc sglob S γt ℓ symTy := pinned eg hmem hloan hsym w_pin u_pin q_res.half hpin
    e₀.resTok ⊢@{IProp GF} e₁.resTok ∗ hiLoanShrTok eg.H γt q_res.half eg.staticLoan eg.hiVal w_pin u_pin := by
  subst hloan; dsimp only [resTok]; exact (hiLoanShrTok_half eg.H γt q_res eg.staticLoan eg.hiVal w_pin u_pin).1

/-- First materialization of a literal `'static` global (`sglob.inv ⊢ |={⊤}=> pinned ∗ hiLoanShrTok`). -/
theorem materialize_literal {sglob : StaticGlobalEnv T GF Eff pc} {γt : LLBCThreadId} {ℓ : LLBC.Loan}
    {eg : StaticGlobalEntry T GF Eff pc} (hmem : eg ∈ sglob.entries) (hloan : eg.staticLoan = ℓ)
    {gName : GlobalName} {vaultN : Namespace} (hbak : eg.backing = .literal gName vaultN) :
    sglob.inv ⊢@{IProp GF} |={⊤}=> ∃ (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_half : Qp),
      hiLoanShrTok eg.H γt q_half ℓ eg.hiVal w_pin u_pin ∗ hiLoanShrTok eg.H γt q_half ℓ eg.hiVal w_pin u_pin := by
  iintro #Hinv; imod (sglob.access_literal_hiLoanShrTok_top hmem hbak γt) $$ Hinv with ⟨%q, %w_pin, %u_pin, Htok⟩
  imodintro; icases (hiLoanShrTok_half eg.H γt q eg.staticLoan eg.hiVal w_pin u_pin).mp $$ Htok with ⟨H1, H2⟩
  iexists w_pin, u_pin, q.half; subst hloan; iframe H1 H2

end StaticShrLoanReserveEntry

/-- Reserve tracking all `'static` global loans in `Ω.staticLoans` (`L ℓ = ℓ`). -/
structure StaticShrLoanReserve (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (sglob : StaticGlobalEnv T GF Eff pc) (S : ShrLoanPin T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (Ω : SymState) : Type 1 where
  entries : List (Σ p : LLBC.Loan × SymTy, StaticShrLoanReserveEntry T GF Eff pc sglob S γt p.1 p.2)
  nodupLoans : (entries.map (fun x => x.1.1)).Nodup
  staticL : ∀ x ∈ entries, L x.1.1 = x.1.1
  inView : ∀ x ∈ entries, Ω.getStaticLoan? x.1.1 = some x.1.2
  covers : ∀ ℓ symTy, Ω.getStaticLoan? ℓ = some symTy →
    ∃ x ∈ entries, x.1 = (ℓ, symTy)

noncomputable def StaticShrLoanReserve.inv {sglob : StaticGlobalEnv T GF Eff pc}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {Ω : SymState}
    (res : StaticShrLoanReserve T GF Eff pc sglob S L γt Ω) : IProp GF :=
  [∗list] x ∈ res.entries, x.2.resTok

end ShrLoanPoolSection

/-! ## Section 5: Silent Kernel Sanity Canaries -/

section SanityCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (ext : ExtSigEnv) (sglob : StaticGlobalEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) :
    RootLoanMapInj ext SymState.empty sglob L := RootLoanMapInj.empty ext sglob L

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {krate : Crate} {fd : FunDecl} {opaqueAdts : List TypeDeclId} {env : HiTypeEnv T GF Eff pc}
    {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {env_exec : SymExecEnv ctx}
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec)
    {v : SymVal} {τ : SymTy} (hinΩ : (∃ x, Ω.getLocal? x = some (.live v)) ∨ (∃ u, Ω.getAnon? u = some v))
    (hty : SymValTypedForEval krate opaqueAdts ctx env_exec.vals v τ) :
    ∃ a_l1 : ctx.carrier τ, EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v τ a_l1 :=
  coh.evalSymVal_total hinΩ hty

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (hno : ¬ Ω.containsBorrowShrRes e.ℓ_root) : e.q_ret = some 1 :=
  e.q_ret_eq_one_of_not_containsBorrowShrRes hno

end SanityCanaries

end Aeneas.IrisWP
