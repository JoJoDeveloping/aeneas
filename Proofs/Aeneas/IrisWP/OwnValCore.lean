/-
  Wave-3A Sealed Value-Level Logical Relation & Detached Loan Tokens (`Aeneas.IrisWP.OwnVal`).

  Implements `M44` (`AENEAS_LLBC_PORT_PLAN.md` §4.3 items 5–7, §5.2.1–5.2.2, §7.2, §7.3 row 1)
  over untouched Layer-3 `ValOwn` (`SemCtx.empty` + `ValOwnDst`):
  - **Section 1**: Extensible symbolic-type to `HiTyRel` environment (`HiTypeEnv`,
      `resolveSymHiTyRel?`), ADT struct/enum field-type extraction, lookup equations, and
      `[HiCopy]` / `isSized` transport helpers.
  - **Section 2**: Combined Layer 2+3 detached loan tokens (`hiLoanMutTok`, `hiLoanShrTok`),
      `Fractional` / `AsFractional` instances, 0-step sharing & unsharing (`hiLoanMutTok_share`,
      `hiLoanShrTok_unshare`), `'static` `StaticGlobalEnv` bridges (`M46`), and contexts
      (`SymValTypedEnv`, `ShrLoanPin`, `BorShrFracMap`).
  - **Section 3**: Sealed value-level logical relation (`OwnValLoanFrac`, `OwnValLoanFracList`)
      handling all 20 `SymVal` constructors (including moved-out `SymVal.box (.bot innerTy)` for
      shallow `Box::drop`, `SymVal.boxDerefPtr`, DST `&mut [T]` as `.borrowRes ℓ`, `TwoPhaseMut`
      `.borrowRes`, and `Shallow`/`Fake` `.borrowFake`), sealed via `@[irreducible]` with
      per-constructor `OwnValLoanFrac_*_iff` rewrite lemmas to prevent `whnf` timeouts.
  - **Section 4**: Core value-relation transport laws (`OwnValLoanFrac_bot`, `_sym_iff`,
      `_copy_dup`, `OwnValPlace` bridge to `H_τ.ownHiPlace`, `hi_load_val`, `hi_store_val`,
      and `OwnValPlace_box_bot_iff`).
  - **Section 5**: Silent typeclass & surface sanity canaries (`private example`).
-/
import Proofs.Aeneas.HiRel.StructuralAdts
import Proofs.Aeneas.HiRel.BoxAndSliceHiRel
import Proofs.Aeneas.Stdlib.VecHiRel
import Proofs.Aeneas.Stdlib.CellAndArcHiRel
import Proofs.Aeneas.Stdlib.SpinMutexHiRel
import Proofs.Aeneas.IrisWP.StaticGlobals
import Proofs.Aeneas.Sym.StateWF.BasicWF
import Proofs.Aeneas.Sym.DagAndSig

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

/-! ## Section 1: Extensible Symbolic-Type to `HiTyRel` Environment (`HiTypeEnv` / `resolveSymHiTyRel?`) -/

section HiTypeEnvSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

def _root_.MiniRust.LLBC.Reg.TypeDecl.isUnsafeCell (td : MiniRust.LLBC.Reg.TypeDecl) : Bool :=
  td.itemMeta.langItem == some "UnsafeCell"
def _root_.MiniRust.LLBC.Reg.TypeDecl.isUnsafePinned (td : MiniRust.LLBC.Reg.TypeDecl) : Bool :=
  td.itemMeta.langItem == some "UnsafePinned"

private def intToConstExprOv (n : Int) : MiniRust.LLBC.Reg.ConstExpr :=
  { kind := .Integer { ty := .Unsigned .Usize, value := n }
    ty := .Scalar (.Integer (.Unsigned .Usize)) }

/-- Substitute integer const generic arguments into an LLBC `Ty` (mirroring `DagAndSig`). -/
def substLLBCConstsSym (cs : List Int) (ty : MiniRust.LLBC.Reg.Ty) : MiniRust.LLBC.Reg.Ty :=
  if cs.isEmpty then ty
  else substLLBCTy
    { types := [], constGenerics := cs.map intToConstExprOv, traitRefs := [], regions := [] } ty

/-- Extract instantiated field `SymTy`s for a `Struct` ADT declaration from `krate`. -/
def structFieldSymTys? (krate : Crate) (id : TypeDeclId) (rs : List RegionVar)
    (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) : Option (List SymTy) :=
  match (krate.typeDecls[id]?).join with
  | none => none
  | some td =>
    if td.isUnsafeCell || td.isUnsafePinned then none
    else match td.kind with
    | .Struct fields =>
      match SymTy.ofLLBCTyList? krate 16 (fields.map fun f => substLLBCConstsSym cs f.ty) 0 with
      | none => none
      | some rawTys => some (rawTys.map (SymTy.substGenerics rs ts trs))
    | _ => none

/-- Extract instantiated field `SymTy`s for an `Enum` ADT variant from `krate`, checking
    that the discriminant matches `disc`. -/
def enumVariantFieldSymTys? (krate : Crate) (id : TypeDeclId) (vid : VariantId) (disc : Int)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) :
    Option (List SymTy) :=
  match (krate.typeDecls[id]?).join with
  | none => none
  | some td =>
    if td.isUnsafeCell || td.isUnsafePinned then none
    else match td.kind with
    | .Enum variants =>
      match variants[vid]? with
      | some vd =>
        if vd.discriminant.value == disc then
          match SymTy.ofLLBCTyList? krate 16
              (vd.fields.map fun f => substLLBCConstsSym cs f.ty) 0 with
          | none => none
          | some rawTys => some (rawTys.map (SymTy.substGenerics rs ts trs))
        else none
      | none => none
    | _ => none

/-- Resolve `uScalarHiTyRel` for `uty` on target `T`. -/
noncomputable def resolveUScalarHiTyRel? (pc : ProgCtx T) (uty : MiniRust.LLBC.UIntTy) :
    Option (HiTyRel T GF Eff pc) := by
  classical
  let it := UIntTy.toMiniIntType T uty
  exact if hsz : Target.validSize T it.size = true then
    match hal : it.align? T with
    | some al => some (uScalarHiTyRel pc uty al hsz hal)
    | none => none
  else none

/-- Resolve `iScalarHiTyRel` for `ity` on target `T`. -/
noncomputable def resolveIScalarHiTyRel? (pc : ProgCtx T) (ity : MiniRust.LLBC.IntTy) :
    Option (HiTyRel T GF Eff pc) := by
  classical
  let it := IntTy.toMiniIntType T ity
  exact if hsz : Target.validSize T it.size = true then
    match hal : it.align? T with
    | some al => some (iScalarHiTyRel pc ity al hsz hal)
    | none => none
  else none

/-- Resolve `rawPtrHiTyRel` for metadata kind `mk` on target `T`. -/
noncomputable def resolveRawPtrHiTyRel? (pc : ProgCtx T) (mk : PointerMetaKind) :
    Option (HiTyRel T GF Eff pc) := by
  classical
  exact if hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok () then
    some (rawPtrHiTyRel pc mk hpt)
  else none

/-- Extensible symbolic-type to `HiTyRel` resolution environment packaging `(hκ : HiInstCtx)`
    with open resolvers for ADTs (`structHiTyRel`, `enumHiTyRel`, `vecHiTyRel`, `cellHiTyRel`,
    `arcHiTyRel`, `spinMutexHiTyRel`, etc.), non-empty tuples (`tupleHiTyRel`), trait impls /
    associated types, patterned types, and optional `SemTyInterp` overrides (for DSTs over
    non-`HiTyRel` elements). -/
structure HiTypeEnv (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 2 where
  krate : Crate
  hκ : HiInstCtx T GF Eff pc
  adtResolver : TypeDeclId → List RegionVar → List SymTy →
    List (Option (HiTyRel T GF Eff pc)) → List Int → List SymTraitRef →
    Option (HiTyRel T GF Eff pc) := fun _ _ _ _ _ _ => none
  tupleResolver : List SymTy → List (Option (HiTyRel T GF Eff pc)) →
    Option (HiTyRel T GF Eff pc) := fun _ _ => none
  assocResolver : SymTraitRef → AssocTypeId → Option (HiTyRel T GF Eff pc) := fun _ _ => none
  patternResolver : SymTy → TypePattern → HiTyRel T GF Eff pc →
    Option (HiTyRel T GF Eff pc) := fun _ _ _ => none
  traitImplResolver : TraitImplId → List RegionVar → List SymTy → List Int →
    List SymTraitRef → Option (HiTraitClauseSpec T GF Eff pc) := fun _ _ _ _ _ => none
  semResolver? : SymTy → Option (SemTyInterp T GF pc) := fun _ => none
  floatResolver? : String → Option (HiTyRel T GF Eff pc) := fun _ => none
  opaqueAdts : List TypeDeclId := []

namespace HiTypeEnv

/-- Minimal `HiTypeEnv` with only primitive/builtin combinators and `hκ`. -/
def ofCtx (krate : Crate) (hκ : HiInstCtx T GF Eff pc) : HiTypeEnv T GF Eff pc where
  krate := krate
  hκ := hκ

/-- Extend `env.adtResolver` with an open handler checked before the previous resolver. -/
def withAdt (env : HiTypeEnv T GF Eff pc)
    (f : TypeDeclId → List RegionVar → List SymTy → List (Option (HiTyRel T GF Eff pc)) →
      List Int → List SymTraitRef → Option (HiTyRel T GF Eff pc)) : HiTypeEnv T GF Eff pc :=
  { env with adtResolver := fun id rs ts hs cs trs => f id rs ts hs cs trs <|> env.adtResolver id rs ts hs cs trs }

/-- Extend `env.tupleResolver` with a custom handler checked before the previous resolver. -/
def withTuple (env : HiTypeEnv T GF Eff pc)
    (f : List SymTy → List (Option (HiTyRel T GF Eff pc)) → Option (HiTyRel T GF Eff pc)) :
    HiTypeEnv T GF Eff pc :=
  { env with tupleResolver := fun ts hs => f ts hs <|> env.tupleResolver ts hs }

/-- Extend `env.assocResolver` with an open handler for concrete trait-impl associated types. -/
def withAssoc (env : HiTypeEnv T GF Eff pc)
    (f : SymTraitRef → AssocTypeId → Option (HiTyRel T GF Eff pc)) : HiTypeEnv T GF Eff pc :=
  { env with assocResolver := fun tr aid => f tr aid <|> env.assocResolver tr aid }

/-- Resolve a `SymTraitRef` to its Layer-2 `HiTraitClauseSpec` using `env.hκ.traitArgs` and
    `env.traitImplResolver`. -/
def resolveTraitSpec? (env : HiTypeEnv T GF Eff pc) :
    SymTraitRef → Option (HiTraitClauseSpec T GF Eff pc)
  | .clause cid => env.hκ.getTrait? cid
  | .parentClause base cid => (resolveTraitSpec? env base).bind (·.parentSpecs[cid]?)
  | .traitImpl implId rs ts cs trs => env.traitImplResolver implId rs ts cs trs
  | _ => none

end HiTypeEnv

private def listToFieldHiList {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} :
    List (HiTyRel T GF Eff pc) → FieldHiList T GF Eff pc
  | [] => .nil
  | H :: rest => .cons H (listToFieldHiList rest)

private theorem listToFieldHiList_tys {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (Hs : List (HiTyRel T GF Eff pc)) :
    (listToFieldHiList Hs).tys = Hs.map (·.semInterp.resolvedTy.ty) := by
  induction Hs with
  | nil => rfl
  | cons H rest ih =>
    unfold FieldHiList.tys at ih ⊢
    simp [listToFieldHiList, FieldHiList.semInterps, ih]

/-- Build a `tupleHiTyRel` for a non-empty list of resolved `HiTyRel`s given MiniRust layout proofs. -/
def mkTupleHiTyRelFromList (pc : ProgCtx T) (Hs : List (HiTyRel T GF Eff pc))
    (sizedFields : List (Offset × _root_.MiniRust.Ty)) (head : TupleHeadLayout)
    (hwf : (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = Hs.map (·.semInterp.resolvedTy.ty))
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) :
    HiTyRel T GF Eff pc :=
  tupleHiTyRel (listToFieldHiList Hs) sizedFields head hwf
    (htys.trans (listToFieldHiList_tys Hs).symm) hnp

/-- Core recursive resolver from `SymTy` to `Option (HiTyRel T GF Eff pc)` under `env`.
    Terminates structurally on `sizeOf τ` (zero fuel required). -/
noncomputable def resolveSymHiTyRel? (env : HiTypeEnv T GF Eff pc) :
    SymTy → Option (HiTyRel T GF Eff pc)
  | .scalar (.Integer (.Unsigned uty)) => resolveUScalarHiTyRel? pc uty
  | .scalar (.Integer (.Signed ity)) => resolveIScalarHiTyRel? pc ity
  | .scalar .Bool => some (boolHiTyRel pc)
  | .scalar .Char => some (charHiTyRel pc)
  | .scalar (.Float name) => env.floatResolver? name
  | .fnDef _ _ => some (fnDefHiTyRel pc)
  | .tuple elems =>
    if elems.isEmpty then some (unitHiTyRel pc)
    else
      let hs := elems.attach.map fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        resolveSymHiTyRel? env e
      env.tupleResolver elems hs
  | .array elem N =>
    match resolveSymHiTyRel? env elem with
    | none => none
    | some H_elem =>
      match helay : H_elem.semInterp.resolvedTy.ty.layout? T with
      | some (.Sized elemSz elemAl) =>
        by
          classical
          exact if hwf : (Ty.Array H_elem.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog then
            some (arrayHiTyRel H_elem N elemSz elemAl helay hwf)
          else none
      | _ => none
  | .slice elem =>
    match resolveSymHiTyRel? env elem with
    | none => none
    | some H_elem =>
      by
        classical
        exact if hsz : H_elem.semInterp.resolvedTy.pointee.layout.isSized = true then
          some (sliceHiTyRel H_elem hsz)
        else none
  | .box inner =>
    match resolveSymHiTyRel? env inner with
    | none => none
    | some H_inner =>
      by
        classical
        exact if hsz : H_inner.semInterp.resolvedTy.pointee.layout.isSized = true then
          some (boxHiTyRel H_inner hsz)
        else none
  | .rawPtr inner _ =>
    let mk :=
      match resolveSymHiTyRel? env inner with
      | some H_in => H_in.semInterp.resolvedTy.pointee.layout.metaKind
      | none =>
        match inner with
        | .slice _ => .ElementCount
        | _ => .None
    resolveRawPtrHiTyRel? pc mk
  | .pattern base pat =>
    match resolveSymHiTyRel? env base with
    | none => none
    | some H_base => env.patternResolver base pat H_base
  | .typeVar vid => env.hκ.getTy? vid
  | .traitType tr aid =>
    match tr with
    | .builtinOrAuto tid assocTys =>
      (assocTys.attach.findSome? fun ⟨⟨aid', t⟩, ht⟩ =>
        if aid' == aid then
          have : sizeOf t < sizeOf (SymTy.traitType (.builtinOrAuto tid assocTys) aid) :=
            Nat.lt_of_lt_of_le (SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht)
              (by simp only [SymTy.traitType.sizeOf_spec]; omega)
          resolveSymHiTyRel? env t
        else none) <|> env.assocResolver tr aid
    | _ =>
      match env.resolveTraitSpec? tr with
      | some s => (HiTraitClauseSpec.assocHi s aid) <|> env.assocResolver tr aid
      | none => env.assocResolver tr aid
  | .adt id rs ts cs trs =>
    let hs := ts.attach.map fun ⟨t, ht⟩ =>
      have : sizeOf t < 1 + id + sizeOf rs + sizeOf ts + sizeOf cs + sizeOf trs := by
        have h := SymTy.mem_adt_types_sizeOf_lt (id := id) (rs := rs) (cs := cs) (trs := trs) ht
        simp only [SymTy.adt.sizeOf_spec, sizeOf_nat] at h
        exact h
      resolveSymHiTyRel? env t
    env.adtResolver id rs ts hs cs trs
  | .ref _ _ _ | .fnPtr _ _ | .never => none
termination_by τ => sizeOf τ
decreasing_by
  all_goals simp_wf
  all_goals try simp only [SymTy.tuple.sizeOf_spec, SymTy.traitType.sizeOf_spec,
    SymTraitRef.builtinOrAuto.sizeOf_spec] at *
  all_goals omega

/-- Shorthand for `resolveSymHiTyRel? env τ`. -/
noncomputable abbrev HiTypeEnv.resolve? (env : HiTypeEnv T GF Eff pc) (τ : SymTy) :
    Option (HiTyRel T GF Eff pc) :=
  resolveSymHiTyRel? env τ

/-- Resolve `τ` to a Layer-3 `SemTyInterp` via `env.resolve?` with fallback to `env.semResolver?`. -/
noncomputable def HiTypeEnv.resolveSem? (env : HiTypeEnv T GF Eff pc) (τ : SymTy) :
    Option (SemTyInterp T GF pc) :=
  (env.resolve? τ).map (·.semInterp) <|> env.semResolver? τ

section ResolveSymEquations

variable (env : HiTypeEnv T GF Eff pc)

@[simp] theorem resolveSymHiTyRel?_uint (uty : MiniRust.LLBC.UIntTy) :
    resolveSymHiTyRel? env (.scalar (.Integer (.Unsigned uty))) = resolveUScalarHiTyRel? pc uty := by
  rw [resolveSymHiTyRel?.eq_def]

@[simp] theorem resolveSymHiTyRel?_int (ity : MiniRust.LLBC.IntTy) :
    resolveSymHiTyRel? env (.scalar (.Integer (.Signed ity))) = resolveIScalarHiTyRel? pc ity := by
  rw [resolveSymHiTyRel?.eq_def]

@[simp] theorem resolveSymHiTyRel?_bool :
    resolveSymHiTyRel? env (.scalar .Bool) = some (boolHiTyRel pc) := by
  rw [resolveSymHiTyRel?.eq_def]

@[simp] theorem resolveSymHiTyRel?_char :
    resolveSymHiTyRel? env (.scalar .Char) = some (charHiTyRel pc) := by
  rw [resolveSymHiTyRel?.eq_def]

@[simp] theorem resolveSymHiTyRel?_float (name : String) :
    resolveSymHiTyRel? env (.scalar (.Float name)) = env.floatResolver? name := by
  rw [resolveSymHiTyRel?.eq_def]

@[simp] theorem resolveSymHiTyRel?_fnDef (fp : FnPtr) (rs : List RegionVar) :
    resolveSymHiTyRel? env (.fnDef fp rs) = some (fnDefHiTyRel pc) := by
  rw [resolveSymHiTyRel?.eq_def]

@[simp] theorem resolveSymHiTyRel?_unit :
    resolveSymHiTyRel? env .unit = some (unitHiTyRel pc) := by
  rw [resolveSymHiTyRel?.eq_def]; rfl

private theorem list_map_attach_mem {α : Type} {β : Type 1} (f : α → β) :
    ∀ (xs : List α) (g : {a : α // a ∈ xs} → β),
      (∀ x, g x = f x.1) → xs.attach.map g = xs.map f
  | [], _, _ => rfl
  | x :: xs, g, hg => by
    rw [List.attach_cons, List.map_cons, List.map_map]
    congr 1
    · exact hg ⟨x, .head _⟩
    · exact list_map_attach_mem f xs (fun y => g ⟨y.1, .tail _ y.2⟩) (fun y => hg _)

theorem resolveSymHiTyRel?_tuple_cons (e : SymTy) (elems : List SymTy) :
    resolveSymHiTyRel? env (.tuple (e :: elems)) =
      env.tupleResolver (e :: elems) ((e :: elems).map (resolveSymHiTyRel? env)) := by
  conv => lhs; rw [resolveSymHiTyRel?.eq_def]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  refine congrArg (env.tupleResolver (e :: elems)) ?_
  exact list_map_attach_mem (resolveSymHiTyRel? env) (e :: elems) _ (fun ⟨_, _⟩ => rfl)

theorem resolveSymHiTyRel?_array (elem : SymTy) (N : Nat) :
    resolveSymHiTyRel? env (.array elem N) =
      match resolveSymHiTyRel? env elem with
      | none => none
      | some H_elem =>
        match helay : H_elem.semInterp.resolvedTy.ty.layout? T with
        | some (.Sized elemSz elemAl) =>
          if hwf : (Ty.Array H_elem.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog then
            some (arrayHiTyRel H_elem N elemSz elemAl helay hwf)
          else none
        | _ => none := by
  rw [resolveSymHiTyRel?.eq_def]

theorem resolveSymHiTyRel?_slice (elem : SymTy) :
    resolveSymHiTyRel? env (.slice elem) =
      match resolveSymHiTyRel? env elem with
      | none => none
      | some H_elem =>
        if hsz : H_elem.semInterp.resolvedTy.pointee.layout.isSized = true then
          some (sliceHiTyRel H_elem hsz)
        else none := by
  rw [resolveSymHiTyRel?.eq_def]

theorem resolveSymHiTyRel?_box (inner : SymTy) :
    resolveSymHiTyRel? env (.box inner) =
      match resolveSymHiTyRel? env inner with
      | none => none
      | some H_inner =>
        if hsz : H_inner.semInterp.resolvedTy.pointee.layout.isSized = true then
          some (boxHiTyRel H_inner hsz)
        else none := by
  rw [resolveSymHiTyRel?.eq_def]

@[simp] theorem resolveSymHiTyRel?_typeVar (vid : TypeVarId) :
    resolveSymHiTyRel? env (.typeVar vid) = env.hκ.getTy? vid := by
  rw [resolveSymHiTyRel?.eq_def]

@[simp] theorem resolveSymHiTyRel?_traitType_clause (cid : TraitClauseId) (aid : AssocTypeId) :
    resolveSymHiTyRel? env (.traitType (.clause cid) aid) =
      ((env.hκ.getAssoc? cid aid) <|> env.assocResolver (.clause cid) aid) := by
  rw [resolveSymHiTyRel?.eq_def]
  simp only [HiTypeEnv.resolveTraitSpec?, HiInstCtx.getAssoc?, HiInstCtx.getTrait?]
  cases env.hκ.traitArgs[cid]? <;> rfl

theorem resolveSymHiTyRel?_adt (id : TypeDeclId) (rs : List RegionVar)
    (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) :
    resolveSymHiTyRel? env (.adt id rs ts cs trs) =
      env.adtResolver id rs ts (ts.map (resolveSymHiTyRel? env)) cs trs := by
  conv => lhs; rw [resolveSymHiTyRel?.eq_def]
  refine congrArg (env.adtResolver id rs ts · cs trs) ?_
  exact list_map_attach_mem (resolveSymHiTyRel? env) ts _ (fun ⟨_, _⟩ => rfl)

@[simp] theorem resolveSymHiTyRel?_ref (ρ : RegionVar) (inner : SymTy) (k : RefKind) :
    resolveSymHiTyRel? env (.ref ρ inner k) = none := by
  rw [resolveSymHiTyRel?.eq_def]

@[simp] theorem resolveSymHiTyRel?_never :
    resolveSymHiTyRel? env .never = none := by
  rw [resolveSymHiTyRel?.eq_def]

theorem resolveSymHiTyRel?_pattern (base : SymTy) (pat : TypePattern) :
    resolveSymHiTyRel? env (.pattern base pat) =
      (resolveSymHiTyRel? env base).bind (env.patternResolver base pat) := by
  conv => lhs; rw [resolveSymHiTyRel?.eq_def]; dsimp only
  cases resolveSymHiTyRel? env base <;> rfl

theorem resolveUScalarHiTyRel?_x86_64 [BasicMemGS X86_64 GF] {pc : ProgCtx X86_64}
    (uty : MiniRust.LLBC.UIntTy) :
    resolveUScalarHiTyRel? (GF := GF) (Eff := Eff) pc uty =
      some (uScalarHiTyRel pc uty ⟨(UIntTy.toMiniIntType X86_64 uty).size.bytesNat.log2⟩
        (UIntTy.toMiniIntType_validSize_x86_64 uty) (UIntTy.toMiniIntType_align?_x86_64 uty)) := by
  unfold resolveUScalarHiTyRel?
  have hsz := UIntTy.toMiniIntType_validSize_x86_64 uty
  simp only [hsz, ↓reduceDIte]
  split
  · rename_i heq
    rw [UIntTy.toMiniIntType_align?_x86_64 uty] at heq
    cases heq; rfl
  · rename_i heq
    rw [UIntTy.toMiniIntType_align?_x86_64 uty] at heq
    cases heq

theorem resolveIScalarHiTyRel?_x86_64 [BasicMemGS X86_64 GF] {pc : ProgCtx X86_64}
    (ity : MiniRust.LLBC.IntTy) :
    resolveIScalarHiTyRel? (GF := GF) (Eff := Eff) pc ity =
      some (iScalarHiTyRel pc ity ⟨(IntTy.toMiniIntType X86_64 ity).size.bytesNat.log2⟩
        (IntTy.toMiniIntType_validSize_x86_64 ity) (IntTy.toMiniIntType_align?_x86_64 ity)) := by
  unfold resolveIScalarHiTyRel?
  have hsz := IntTy.toMiniIntType_validSize_x86_64 ity
  simp only [hsz, ↓reduceDIte]
  split
  · rename_i heq
    rw [IntTy.toMiniIntType_align?_x86_64 ity] at heq
    cases heq; rfl
  · rename_i heq
    rw [IntTy.toMiniIntType_align?_x86_64 ity] at heq
    cases heq

/-- Convenience `HiCopy` transport helper for resolved primitives and arrays. -/
theorem resolveSymHiTyRel?_hiCopy_of_primitive {H : HiTyRel T GF Eff pc}
    {s : ScalarTy} (h : resolveSymHiTyRel? env (.scalar s) = some H)
    (hnoF : ∀ name, s ≠ .Float name) : HiCopy H := by
  cases s with
  | Integer it =>
    cases it with
    | Unsigned uty =>
      rw [resolveSymHiTyRel?_uint] at h; unfold resolveUScalarHiTyRel? at h
      dsimp only at h
      split at h <;> try cases h
      split at h <;> cases h; infer_instance
    | Signed ity =>
      rw [resolveSymHiTyRel?_int] at h; unfold resolveIScalarHiTyRel? at h
      dsimp only at h
      split at h <;> try cases h
      split at h <;> cases h; infer_instance
  | Bool => rw [resolveSymHiTyRel?_bool] at h; cases h; infer_instance
  | Char => rw [resolveSymHiTyRel?_char] at h; cases h; infer_instance
  | Float name => exact absurd rfl (hnoF name)

theorem resolveSymHiTyRel?_slice_unsized {elem : SymTy} {H : HiTyRel T GF Eff pc}
    (h : resolveSymHiTyRel? env (.slice elem) = some H) :
    H.semInterp.resolvedTy.pointee.layout.isSized = false := by
  rw [resolveSymHiTyRel?_slice] at h
  cases h_el : resolveSymHiTyRel? env elem with
  | none => rw [h_el] at h; cases h
  | some H_elem =>
    rw [h_el] at h; dsimp only at h
    split at h <;> cases h
    rfl

theorem resolveSymHiTyRel?_box_sized {inner : SymTy} {H : HiTyRel T GF Eff pc}
    (h : resolveSymHiTyRel? env (.box inner) = some H) :
    H.semInterp.resolvedTy.pointee.layout.isSized = true := by
  rw [resolveSymHiTyRel?_box] at h
  cases h_in : resolveSymHiTyRel? env inner with
  | none => rw [h_in] at h; cases h
  | some H_in =>
    rw [h_in] at h; dsimp only at h
    split at h <;> cases h
    dsimp [boxHiTyRel, boxHiTyRelWithSem, boxSemTyInterp, boxResolvedTy]
    by_cases hmk : H_in.semInterp.resolvedTy.pointee.layout.metaKind = .None <;>
      simp [hmk, LayoutStrategy.isSized]

end ResolveSymEquations

end HiTypeEnvSection

/-! ## Section 2: Detached Loan Tokens (`hiLoanMutTok`, `hiLoanShrTok`) & Contexts -/

section LoanTokensAndContexts

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-! ### 2.1 Combined Layer 2+3 Detached Mutable Loan Token (`hiLoanMutTok`) -/

/-- Combined Layer 2+3 detached mutable loan token for loan `ℓ` at type `H`:
    covers both sized types (`H.semInterp.ownPlace`) and unsized DSTs (`[T]` via
    `sliceHiTyRel`, where `v = .slice vs`). -/
def hiLoanMutTok (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (ℓ : LLBC.Loan)
    (a : H.HiTy) : IProp GF :=
  iprop(∃ (p : MrPlace) (v : LLBCVal), (ℓ ↦addr p) ∗ H.ownHiPlace γt p a v)

theorem hiLoanMutTok_of_ownHiPlace (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (ℓ : LLBC.Loan) (p : MrPlace) (a : H.HiTy) (v : LLBCVal) :
    (ℓ ↦addr p) -∗ H.ownHiPlace γt p a v -∗ hiLoanMutTok H γt ℓ a := by
  unfold hiLoanMutTok
  iintro #Haddr Hhi
  iexists p, v
  iframe Haddr Hhi

theorem hiLoanMutTok_addr_agree (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (ℓ : LLBC.Loan) (p₀ : MrPlace) (a : H.HiTy) :
    (ℓ ↦addr p₀) -∗ hiLoanMutTok H γt ℓ a -∗
      ∃ v : LLBCVal, (ℓ ↦addr p₀) ∗ H.ownHiPlace γt p₀ a v := by
  unfold hiLoanMutTok
  iintro #Haddr0 ⟨%p, %v, #Haddr, Hhi⟩
  ihave %heq := loanAddrTok_agree_wand $$ Haddr0 Haddr
  subst heq
  iexists v
  iframe Haddr0 Hhi

theorem hiLoanMutTok_send (H : HiTyRel T GF Eff pc) [HiSend H]
    (γt₁ γt₂ : LLBCThreadId) (ℓ : LLBC.Loan) (a : H.HiTy) :
    hiLoanMutTok H γt₁ ℓ a ⊢@{IProp GF} hiLoanMutTok H γt₂ ℓ a := by
  unfold hiLoanMutTok
  iintro ⟨%p, %v, #Haddr, Hhi⟩
  iexists p, v
  isplitr; · iexact Haddr
  iapply send_ownHiPlace γt₁ γt₂ p a v $$ Hhi

theorem hiLoanMutTok_send_iff (H : HiTyRel T GF Eff pc) [HiSend H]
    (γt₁ γt₂ : LLBCThreadId) (ℓ : LLBC.Loan) (a : H.HiTy) :
    hiLoanMutTok H γt₁ ℓ a ⊣⊢@{IProp GF} hiLoanMutTok H γt₂ ℓ a :=
  ⟨hiLoanMutTok_send H γt₁ γt₂ ℓ a, hiLoanMutTok_send H γt₂ γt₁ ℓ a⟩

/-! ### 2.2 Combined Layer 2+3 Fractional Shared Loan Token (`hiLoanShrTok`) -/

/-- Combined Layer 2+3 fractional shared loan token at fraction `q : Qp` for loan `ℓ`,
    pinned at `(a : H.HiTy, w : H.ShrWit, u : LLBCVal)`. -/
def hiLoanShrTok (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp) (ℓ : LLBC.Loan)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) : IProp GF :=
  iprop(∃ (p : MrPlace), (ℓ ↦addr p) ∗ H.shrHiPlace γt q p a w u)

theorem hiLoanShrTok_of_shrHiPlace (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp)
    (ℓ : LLBC.Loan) (p : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    (ℓ ↦addr p) -∗ H.shrHiPlace γt q p a w u -∗ hiLoanShrTok H γt q ℓ a w u := by
  unfold hiLoanShrTok
  iintro #Haddr Hshr
  iexists p
  iframe Haddr Hshr

theorem hiLoanShrTok_addr_agree (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp)
    (ℓ : LLBC.Loan) (p₀ : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    (ℓ ↦addr p₀) -∗ hiLoanShrTok H γt q ℓ a w u -∗
      (ℓ ↦addr p₀) ∗ H.shrHiPlace γt q p₀ a w u := by
  unfold hiLoanShrTok
  iintro #Haddr0 ⟨%p, #Haddr, Hshr⟩
  ihave %heq := loanAddrTok_agree_wand $$ Haddr0 Haddr
  subst heq
  iframe Haddr0 Hshr

instance instFractionalHiLoanShrTok (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (ℓ : LLBC.Loan) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => hiLoanShrTok H γt q ℓ a w u) where
  fractional q₁ q₂ := by
    unfold hiLoanShrTok
    isplit
    · iintro ⟨%p, #Haddr, Hshr⟩
      icases (H.shrHiPlace_split γt q₁ q₂ p a w u).mp $$ Hshr with ⟨Hs1, Hs2⟩
      isplitl [Hs1]
      · iexists p; iframe Haddr Hs1
      · iexists p; iframe Haddr Hs2
    · iintro ⟨⟨%p₁, #Ha1, Hs1⟩, ⟨%p₂, #Ha2, Hs2⟩⟩
      ihave %heq := loanAddrTok_agree_wand $$ Ha1 Ha2
      subst heq
      iexists p₁
      isplitr; · iexact Ha1
      iapply (H.shrHiPlace_split γt q₁ q₂ p₁ a w u).mpr
      iframe Hs1 Hs2

instance instAsFractionalHiLoanShrTok {ioΦ ioq} (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (q : Qp) (ℓ : LLBC.Loan) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    AsFractional (PROP := IProp GF) (hiLoanShrTok H γt q ℓ a w u) ioΦ
      (fun r => hiLoanShrTok H γt r ℓ a w u) ioq q where
  as_fractional := BIBase.BiEntails.rfl
  as_fractional_fractional := instFractionalHiLoanShrTok H γt ℓ a w u

theorem hiLoanShrTok_split (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q₁ q₂ : Qp)
    (ℓ : LLBC.Loan) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    hiLoanShrTok H γt (q₁ + q₂) ℓ a w u ⊣⊢@{IProp GF}
      hiLoanShrTok H γt q₁ ℓ a w u ∗ hiLoanShrTok H γt q₂ ℓ a w u :=
  (instFractionalHiLoanShrTok H γt ℓ a w u).fractional q₁ q₂

theorem hiLoanShrTok_half (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp)
    (ℓ : LLBC.Loan) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    hiLoanShrTok H γt q ℓ a w u ⊣⊢@{IProp GF}
      hiLoanShrTok H γt q.half ℓ a w u ∗ hiLoanShrTok H γt q.half ℓ a w u := by
  have h := hiLoanShrTok_split H γt q.half q.half ℓ a w u
  rw [Qp.half_add_half] at h
  exact h

theorem hiLoanShrTok_combine (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q₁ q₂ : Qp)
    (ℓ : LLBC.Loan) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    hiLoanShrTok H γt q₁ ℓ a w u -∗ hiLoanShrTok H γt q₂ ℓ a w u -∗
      hiLoanShrTok H γt (q₁ + q₂) ℓ a w u := by
  iintro H1 H2
  iapply (hiLoanShrTok_split H γt q₁ q₂ ℓ a w u).mpr
  iframe H1 H2

theorem hiLoanShrTok_sync (H : HiTyRel T GF Eff pc) [HiSync H]
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (ℓ : LLBC.Loan)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    hiLoanShrTok H γt₁ q ℓ a w u ⊢@{IProp GF} hiLoanShrTok H γt₂ q ℓ a w u := by
  unfold hiLoanShrTok
  iintro ⟨%p, #Haddr, Hshr⟩
  iexists p
  isplitr; · iexact Haddr
  iapply sync_shrHiPlace γt₁ γt₂ q p a w u $$ Hshr

theorem hiLoanShrTok_sync_iff (H : HiTyRel T GF Eff pc) [HiSync H]
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (ℓ : LLBC.Loan)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    hiLoanShrTok H γt₁ q ℓ a w u ⊣⊢@{IProp GF} hiLoanShrTok H γt₂ q ℓ a w u :=
  ⟨hiLoanShrTok_sync H γt₁ γt₂ q ℓ a w u, hiLoanShrTok_sync H γt₂ γt₁ q ℓ a w u⟩

theorem hiLoanShrTok_cross_thread_split (H : HiTyRel T GF Eff pc) [HiSync H]
    (γt₁ γt₂ γt₃ : LLBCThreadId) (q₁ q₂ : Qp) (ℓ : LLBC.Loan)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    hiLoanShrTok H γt₁ (q₁ + q₂) ℓ a w u ⊢@{IProp GF}
      hiLoanShrTok H γt₂ q₁ ℓ a w u ∗ hiLoanShrTok H γt₃ q₂ ℓ a w u := by
  iintro Htok
  icases (hiLoanShrTok_split H γt₁ q₁ q₂ ℓ a w u).mp $$ Htok with ⟨H1, H2⟩
  isplitl [H1]
  · iapply hiLoanShrTok_sync H γt₁ γt₂ q₁ ℓ a w u $$ H1
  · iapply hiLoanShrTok_sync H γt₁ γt₃ q₂ ℓ a w u $$ H2

theorem hiLoanShrTok_agree (H : HiTyRel T GF Eff pc) [HiAgree H]
    (γt : LLBCThreadId) (q₁ q₂ : Qp) (ℓ : LLBC.Loan)
    (a₁ a₂ : H.HiTy) (w₁ w₂ : H.ShrWit) (u : LLBCVal) :
    hiLoanShrTok H γt q₁ ℓ a₁ w₁ u -∗ hiLoanShrTok H γt q₂ ℓ a₂ w₂ u -∗
      (⌜a₁ = a₂⌝ : IProp GF) := by
  unfold hiLoanShrTok
  iintro ⟨%p₁, _, H1⟩ ⟨%p₂, _, H2⟩
  iapply shrHiPlace_agree γt q₁ q₂ p₁ p₂ a₁ a₂ w₁ w₂ u $$ H1 H2

/-! ### 2.3 0-Step Sharing & Unsharing (`hiLoanMutTok_share`, `hiLoanShrTok_unshare`) -/

theorem hiLoanMutTok_share (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (ℓ : LLBC.Loan) (a : H.HiTy) (E F : CoPset) (hsub : ↑syncN ⊆ E) :
    hiLoanMutTok H γt ℓ a ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ (p : MrPlace) (v : LLBCVal) (w : H.ShrWit) (u : LLBCVal),
        ⌜ShareRel v u⌝ ∗ (ℓ ↦addr p) ∗ hiLoanShrTok H γt 1 ℓ a w u ∗ NaPool γt F := by
  unfold hiLoanMutTok hiLoanShrTok
  iintro ⟨⟨%p, %v, #Haddr, Hhi⟩, Hpool⟩
  imod (H.hi_share_hiPlace γt p a v E F hsub) $$ [Hhi Hpool] with ⟨%w, %u, %hsh, Hshr, Hpool'⟩
  · iframe Hhi Hpool
  imodintro
  iexists p, v, w, u
  isplitr; · ipureintro; exact hsh
  isplitr; · iexact Haddr
  isplitr [Hpool']
  · iexists p; iframe Haddr Hshr
  · iexact Hpool'

theorem hiLoanMutTok_share_copy (H : HiTyRel T GF Eff pc) [HiCopy H]
    (γt : LLBCThreadId) (ℓ : LLBC.Loan) (a : H.HiTy) (E F : CoPset) (hsub : ↑syncN ⊆ E) :
    hiLoanMutTok H γt ℓ a ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ (p : MrPlace) (w : H.ShrWit) (u : LLBCVal),
        (ℓ ↦addr p) ∗ hiLoanShrTok H γt 1 ℓ a w u ∗ NaPool γt F := by
  unfold hiLoanMutTok hiLoanShrTok
  iintro ⟨⟨%p, %v, #Haddr, Hhi⟩, Hpool⟩
  imod (hi_share_hiPlace_of_copy γt p a v E F hsub) $$ [Hhi Hpool] with ⟨%w, Hshr, Hpool'⟩
  · iframe Hhi Hpool
  imodintro
  iexists p, w, v
  isplitr; · iexact Haddr
  isplitr [Hpool']
  · iexists p; iframe Haddr Hshr
  · iexact Hpool'

theorem hiLoanShrTok_unshare (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (ℓ : LLBC.Loan) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) (E F : CoPset)
    (hsub : H.hiUnshareMask a w u ⊆ E) :
    hiLoanShrTok H γt 1 ℓ a w u ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ (p : MrPlace) (v : LLBCVal),
        ⌜ShareRel v u⌝ ∗ (ℓ ↦addr p) ∗ hiLoanMutTok H γt ℓ a ∗ NaPool γt F := by
  unfold hiLoanShrTok hiLoanMutTok
  iintro ⟨⟨%p, #Haddr, Hshr⟩, Hpool⟩
  imod (H.hi_unshare_hiPlace γt p a w u E F hsub) $$ [Hshr Hpool] with ⟨%v, %hsh, Hown, Hpool'⟩
  · iframe Hshr Hpool
  imodintro
  iexists p, v
  isplitr; · ipureintro; exact hsh
  isplitr; · iexact Haddr
  isplitr [Hpool']
  · iexists p, v; iframe Haddr Hown
  · iexact Hpool'

theorem hiLoanShrTok_unshare_syncN (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (ℓ : LLBC.Loan) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) (E F : CoPset)
    (hsub : ↑syncN ⊆ E) :
    hiLoanShrTok H γt 1 ℓ a w u ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ (p : MrPlace) (v : LLBCVal),
        ⌜ShareRel v u⌝ ∗ (ℓ ↦addr p) ∗ hiLoanMutTok H γt ℓ a ∗ NaPool γt F :=
  hiLoanShrTok_unshare H γt ℓ a w u E F (CoPset.subseteq_trans (H.hiUnshareMask_sub a w u) hsub)

/-! ### 2.4 `'static` Global Bridges (`StaticGlobalEnv` → `hiLoanShrTok`) -/

theorem StaticGlobalEntry.hiLoanShrTok_of_shrHiPlace (e : StaticGlobalEntry T GF Eff pc)
    (γt : LLBCThreadId) (q : Qp) (w : e.H.ShrWit) (u : LLBCVal) :
    (e.staticLoan ↦addr e.place) -∗ e.H.shrHiPlace γt q e.place e.hiVal w u -∗
      hiLoanShrTok e.H γt q e.staticLoan e.hiVal w u :=
  _root_.Aeneas.IrisWP.hiLoanShrTok_of_shrHiPlace e.H γt q e.staticLoan e.place e.hiVal w u

/-- 0-step `'static` literal global access minting `hiLoanShrTok` at `|={E}=>` (`0` laters). -/
theorem StaticGlobalEnv.access_literal_hiLoanShrTok (sglob : StaticGlobalEnv T GF Eff pc)
    {e : StaticGlobalEntry T GF Eff pc} {gName : GlobalName} {vaultN : Namespace}
    (hmem : e ∈ sglob.entries) (hbak : e.backing = .literal gName vaultN)
    (E : CoPset) (hsub : ↑vaultN ⊆ E) (γt : LLBCThreadId) :
    sglob.inv ⊢@{IProp GF}
      |={E}=> ∃ (q : Qp) (w : e.H.ShrWit) (u : LLBCVal),
        hiLoanShrTok e.H γt q e.staticLoan e.hiVal w u := by
  iintro #Hinv
  imod (sglob.access_literal_mask hmem hbak E hsub γt) $$ Hinv with ⟨%q, %w, %u, #Haddr, Hshr⟩
  imodintro
  iexists q, w, u
  iapply e.hiLoanShrTok_of_shrHiPlace γt q w u $$ Haddr Hshr

theorem StaticGlobalEnv.access_literal_hiLoanShrTok_top (sglob : StaticGlobalEnv T GF Eff pc)
    {e : StaticGlobalEntry T GF Eff pc} {gName : GlobalName} {vaultN : Namespace}
    (hmem : e ∈ sglob.entries) (hbak : e.backing = .literal gName vaultN) (γt : LLBCThreadId) :
    sglob.inv ⊢@{IProp GF}
      |={⊤}=> ∃ (q : Qp) (w : e.H.ShrWit) (u : LLBCVal),
        hiLoanShrTok e.H γt q e.staticLoan e.hiVal w u :=
  sglob.access_literal_hiLoanShrTok hmem hbak ⊤ (inv_coPset_sub_top_sg vaultN) γt

theorem StaticGlobalEnv.access_literal_lookup_hiLoanShrTok (sglob : StaticGlobalEnv T GF Eff pc)
    {gid : MiniRust.LLBC.GlobalDeclId} {e : StaticGlobalEntry T GF Eff pc}
    {gName : GlobalName} {vaultN : Namespace}
    (hlook : sglob.lookup? gid = some e) (hbak : e.backing = .literal gName vaultN)
    (γt : LLBCThreadId) :
    sglob.inv ⊢@{IProp GF}
      |={⊤}=> ∃ (q : Qp) (w : e.H.ShrWit) (u : LLBCVal),
        hiLoanShrTok e.H γt q e.staticLoan e.hiVal w u :=
  sglob.access_literal_hiLoanShrTok_top (sglob.lookup?_some_mem hlook) hbak γt

/-- Lazy `'static` global `lfn_spec` bridge minting `hiLoanShrTok` directly from `sglob.inv`. -/
theorem StaticGlobalEnv.access_lazy_hiLoanShrTok (sglob : StaticGlobalEnv T GF Eff pc)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (TermPost : TerminationInfo → IProp GF)
    {lockName : GlobalName} (hlock : sglob.lockName? = some lockName)
    {e : StaticGlobalEntry T GF Eff pc}
    {flagName retBufName : GlobalName} {pointee : PointeeInfo}
    {hlay_pt : pointee.layout.metaKind = .None} {InitRes : IProp GF} {vaultN : Namespace}
    (hmem : e ∈ sglob.entries)
    (hbak : e.backing = .lazy flagName retBufName pointee hlay_pt InitRes vaultN)
    (func innerFn : Function) (innerFnName : FnName)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName flagName retBufName (.Ptr (.Ref .Immutable pointee))
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [flagName])
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : (Ty.Ptr (.Ref .Immutable pointee)).Wf T pc.env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf T pc.env.prog) (hunit_wf : MiniRust.unitTy.Wf T pc.env.prog)
    (hLocalsValid : func.localsValidSize T = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit))
    (hInnerPtr : pc.env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (pc.env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn pc.env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention)
    (hInnerRet : innerFn.locals.get innerFn.ret = some (.Ptr (.Ref .Immutable pointee)))
    (hAbi : checkAbiCompatibility (.Ptr (.Ref .Immutable pointee)) (.Ptr (.Ref .Immutable pointee)) = .ret true)
    (hInnerArgs : innerFn.args = []) :
    let entry := lazyHiSyncCacheEntry e.H flagName retBufName pointee e.place e.hiVal InitRes vaultN
    sglob.inv ∗
      cacheCheckDerefProp T pc.env TermPost (.Ptr (.Ref .Immutable pointee))
        (lazyRefPromotedPred e.H e.place e.hiVal vaultN) ∗
      lfn_spec pc TermPost innerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T pc.env entry 0)
          Post := fun _ ret_val => iprop(lazyRefPromotedPred e.H e.place e.hiVal vaultN ret_val ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T pc.env entry fPub) } ⊢
      lfn_spec pc TermPost func
        { Pre := fun _ args => iprop(⌜args = []⌝)
          Post := fun γt ret_val =>
            iprop(⌜ret_val = .Ptr e.place.ptr⌝ ∗
              |={⊤}=> ∃ (q : Qp) (w : e.H.ShrWit) (u : LLBCVal),
                hiLoanShrTok e.H γt q e.staticLoan e.hiVal w u) } := by
  intro entry
  iintro ⟨#Hinv, #Hderef, #Hinner⟩
  ihave #Hs := sglob.access_lazy hwide TermPost hlock hmem hbak func innerFn innerFnName
    retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb hwf hbb6 hbb7 hbb8 hret_wf hu8_wf
    hunit_wf hLocalsValid hmax1 innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid
    hInnerConv hInnerRet hAbi hInnerArgs $$ [Hinv Hderef Hinner]
  · isplitr; · iexact Hinv
    isplitr; · iexact Hderef
    iexact Hinner
  unfold lfn_spec lfn_wp live_fn_wp
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre Hret Hargs Hdst Hcont
  iapply Hs $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · iintro %rv %cth %hj ⟨⟨%hrv, Hmint⟩, Hpool⟩ Hpts
    iapply Hcont $$ %rv %cth [] [Hmint Hpool] Hpts
    · ipureintro; exact hj
    · isplitl [Hmint]
      · isplitr; · ipureintro; exact hrv
        imod Hmint with ⟨%q, %w, %u, #Haddr, Hshr⟩
        imodintro
        iexists q, w, u
        iapply e.hiLoanShrTok_of_shrHiPlace γt q w u $$ Haddr Hshr
      · iexact Hpool

/-! ### 2.5 Typing, Shared-Loan Pinning, and Fractional Permission Contexts -/

/-- Typed Layer-1 value binding `(H, val : H.HiTy)` assigned to a symbolic variable `σ`. -/
structure SymValBinding (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 1 where
  H : HiTyRel T GF Eff pc
  val : H.HiTy

/-- Typed symbolic environment `Γ_sym` assigning `(H, a : H.HiTy)` to each `.sym σ τ`. -/
structure SymValTypedEnv (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 1 where
  get? : SymId → Option (SymValBinding T GF Eff pc)

namespace SymValTypedEnv

def empty : SymValTypedEnv T GF Eff pc := ⟨fun _ => none⟩

instance : Inhabited (SymValTypedEnv T GF Eff pc) := ⟨empty⟩

def insert (Γ : SymValTypedEnv T GF Eff pc) (σ : SymId) (H : HiTyRel T GF Eff pc)
    (a : H.HiTy) : SymValTypedEnv T GF Eff pc :=
  ⟨fun σ' => if σ' == σ then some ⟨H, a⟩ else Γ.get? σ'⟩

def erase (Γ : SymValTypedEnv T GF Eff pc) (σ : SymId) : SymValTypedEnv T GF Eff pc :=
  ⟨fun σ' => if σ' == σ then none else Γ.get? σ'⟩

/-- Proposition witnessing that `Γ` binds `σ` at `HiTyRel` `H` to `a : H.HiTy`. -/
def Binds (Γ : SymValTypedEnv T GF Eff pc) (σ : SymId)
    (H : HiTyRel T GF Eff pc) (a : H.HiTy) : Prop :=
  ∃ b : SymValBinding T GF Eff pc, Γ.get? σ = some b ∧ ∃ hH : b.H = H, (hH ▸ b.val) = a

@[simp] theorem get?_empty (σ : SymId) : (empty (T := T) (GF := GF) (Eff := Eff) (pc := pc)).get? σ = none := rfl

@[simp] theorem get?_insert_self (Γ : SymValTypedEnv T GF Eff pc) (σ : SymId)
    (H : HiTyRel T GF Eff pc) (a : H.HiTy) :
    (Γ.insert σ H a).get? σ = some ⟨H, a⟩ := by
  simp [insert]

theorem get?_insert_ne (Γ : SymValTypedEnv T GF Eff pc) {σ σ' : SymId}
    (hne : σ' ≠ σ) (H : HiTyRel T GF Eff pc) (a : H.HiTy) :
    (Γ.insert σ H a).get? σ' = Γ.get? σ' := by
  simp [insert, hne]

theorem binds_insert_self (Γ : SymValTypedEnv T GF Eff pc) (σ : SymId)
    (H : HiTyRel T GF Eff pc) (a : H.HiTy) :
    (Γ.insert σ H a).Binds σ H a :=
  ⟨⟨H, a⟩, get?_insert_self Γ σ H a, rfl, rfl⟩

theorem binds_insert_ne (Γ : SymValTypedEnv T GF Eff pc) {σ σ' : SymId}
    (hne : σ' ≠ σ) (H : HiTyRel T GF Eff pc) (a : H.HiTy)
    {H' : HiTyRel T GF Eff pc} {a' : H'.HiTy} :
    (Γ.insert σ H a).Binds σ' H' a' ↔ Γ.Binds σ' H' a' := by
  simp [Binds, get?_insert_ne Γ hne H a]

theorem Binds.inj {Γ : SymValTypedEnv T GF Eff pc} {σ : SymId}
    {H : HiTyRel T GF Eff pc} {a₁ a₂ : H.HiTy}
    (h₁ : Γ.Binds σ H a₁) (h₂ : Γ.Binds σ H a₂) : a₁ = a₂ := by
  rcases h₁ with ⟨b₁, hb₁, hH₁, rfl⟩
  rcases h₂ with ⟨b₂, hb₂, hH₂, rfl⟩
  rw [hb₁] at hb₂; cases hb₂; rfl

end SymValTypedEnv

/-- Fractional multiplication on `Qp` (for sub-pinning `.symB` shared borrows). -/
def _root_.Iris.Qp.mul (x y : Qp) : Qp := ⟨x.val * y.val, Rat.mul_pos x.2 y.2⟩

theorem _root_.Iris.Qp.add_mul (a b c : Qp) : (a + b).mul c = a.mul c + b.mul c :=
  Subtype.ext (Rat.add_mul a.val b.val c.val)

theorem _root_.Iris.Qp.one_mul (c : Qp) : (1 : Qp).mul c = c :=
  Subtype.ext (Rat.one_mul c.val)

theorem _root_.Iris.Qp.mul_one (c : Qp) : c.mul 1 = c :=
  Subtype.ext (Rat.mul_one c.val)

/-- Occurrence-path-indexed fractional permission map `BorShrFracMap` assigning `q : Qp`
    per shared borrow (`.borrowShr` / `.borrowRes`) occurrence inside a symbolic value tree. -/
structure BorShrFracMap where
  get? : List Nat → LLBC.Loan → Option Qp

namespace BorShrFracMap

def empty : BorShrFracMap := ⟨fun _ _ => none⟩

instance : Inhabited BorShrFracMap := ⟨empty⟩

def singleton (ℓ : LLBC.Loan) (q : Qp) : BorShrFracMap :=
  ⟨fun p ℓ' => if p == [] && ℓ' == ℓ then some q else none⟩

def const (q : Qp) : BorShrFracMap := ⟨fun _ _ => some q⟩

def ofLoanMap (m : LLBC.Loan → Option Qp) : BorShrFracMap := ⟨fun _ ℓ => m ℓ⟩

def atIdx (i : Nat) (F : BorShrFracMap) : BorShrFracMap :=
  ⟨fun p ℓ => F.get? (i :: p) ℓ⟩

def atInner (F : BorShrFracMap) : BorShrFracMap := F.atIdx 0

def atPath (path : List Nat) (F : BorShrFracMap) : BorShrFracMap :=
  ⟨fun p ℓ => F.get? (path ++ p) ℓ⟩

def half (F : BorShrFracMap) : BorShrFracMap :=
  ⟨fun p ℓ => (F.get? p ℓ).map Qp.half⟩

def setAt (path : List Nat) (ℓ : LLBC.Loan) (q : Qp) (F : BorShrFracMap) : BorShrFracMap :=
  ⟨fun p ℓ' => if p == path && ℓ' == ℓ then some q else F.get? p ℓ'⟩

def plugPath (path : List Nat) (F F_hole : BorShrFracMap) : BorShrFracMap :=
  ⟨fun p ℓ => if p.take path.length == path then F_hole.get? (p.drop path.length) ℓ else F.get? p ℓ⟩

def renameLoan (ℓ_new ℓ_old : LLBC.Loan) (F : BorShrFracMap) : BorShrFracMap :=
  ⟨fun p ℓ => if ℓ == ℓ_new then F.get? p ℓ_old else F.get? p ℓ⟩

@[simp] theorem renameLoan_get? (ℓ_new ℓ_old : LLBC.Loan) (F : BorShrFracMap)
    (p : List Nat) (ℓ : LLBC.Loan) :
    (F.renameLoan ℓ_new ℓ_old).get? p ℓ = if ℓ == ℓ_new then F.get? p ℓ_old else F.get? p ℓ := rfl

@[simp] theorem get?_empty (p : List Nat) (ℓ : LLBC.Loan) : empty.get? p ℓ = none := rfl

@[simp] theorem get?_singleton_self (ℓ : LLBC.Loan) (q : Qp) :
    (singleton ℓ q).get? [] ℓ = some q := by
  simp [singleton]

@[simp] theorem get?_const (q : Qp) (p : List Nat) (ℓ : LLBC.Loan) :
    (const q).get? p ℓ = some q := rfl

@[simp] theorem get?_ofLoanMap (m : LLBC.Loan → Option Qp) (p : List Nat) (ℓ : LLBC.Loan) :
    (ofLoanMap m).get? p ℓ = m ℓ := rfl

@[simp] theorem atPath_nil (F : BorShrFracMap) : F.atPath [] = F := by
  cases F; rfl

@[simp] theorem atPath_singleton (i : Nat) (F : BorShrFracMap) :
    F.atPath [i] = F.atIdx i := rfl

@[simp] theorem atPath_append (p₁ p₂ : List Nat) (F : BorShrFracMap) :
    (F.atPath p₁).atPath p₂ = F.atPath (p₁ ++ p₂) := by
  cases F; simp [atPath, List.append_assoc]

@[simp] theorem half_get? (F : BorShrFracMap) (p : List Nat) (ℓ : LLBC.Loan) :
    F.half.get? p ℓ = (F.get? p ℓ).map Qp.half := rfl

@[simp] theorem half_atIdx (i : Nat) (F : BorShrFracMap) :
    (F.atIdx i).half = F.half.atIdx i := rfl

@[simp] theorem half_atInner (F : BorShrFracMap) :
    F.atInner.half = F.half.atInner := rfl

@[simp] theorem half_atPath (path : List Nat) (F : BorShrFracMap) :
    (F.atPath path).half = F.half.atPath path := rfl

@[simp] theorem plugPath_atPath (path : List Nat) (F F_hole : BorShrFracMap) :
    (F.plugPath path F_hole).atPath path = F_hole := by
  cases F_hole; apply congrArg BorShrFracMap.mk
  funext p ℓ
  simp [plugPath]

end BorShrFracMap

/-! ### 2.3a `SymBInnerSnap`: Self-Contained Recursive Inner Snapshot Tree (`[P1-1]`) -/

private theorem ovs_hasNoSymB_list_mem' {fs : List SymVal}
    (h : (!(fs.attach.any fun ⟨f, _⟩ => !f.hasNoSymB)) = true) :
    ∀ f ∈ fs, f.hasNoSymB = true := by
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_attach, Bool.not_eq_false,
    true_implies] at h
  exact fun f hf => h ⟨f, hf⟩

private theorem ovs_map_attach_substLoan' (ℓ_new ℓ_old : LLBC.Loan) (fs : List SymVal) :
    (fs.attach.map fun x => x.val.substLoan ℓ_new ℓ_old) = fs.map (SymVal.substLoan ℓ_new ℓ_old) := by
  induction fs with | nil => rfl | cons x xs _ => simp [List.attach_cons]

theorem ovsSubstLoanHasNoSymB (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ v : SymVal, v.hasNoSymB = true → (v.substLoan ℓ_new ℓ_old).hasNoSymB = true := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    intro h; simp [SymVal.substLoan, SymVal.hasNoSymB] at h ⊢
  | symB _ _ => intro h; simp [SymVal.hasNoSymB] at h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; simpa [SymVal.substLoan, SymVal.hasNoSymB] using ih (by simpa [SymVal.hasNoSymB] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
    simp only [SymVal.substLoan, ovs_map_attach_substLoan', SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false]
    rintro ⟨_, hm⟩ _; simp only [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
    have hf_no : f.hasNoSymB = true := by
      cases hb : f.hasNoSymB with
      | true => rfl
      | false => have := h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩); simp [hb] at this
    simp [ih f hf hf_no]

theorem ovsSubstLoanHasLoans (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ v : SymVal, v.hasLoans = false → (v.substLoan ℓ_new ℓ_old).hasLoans = false := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro _; simp [SymVal.substLoan, SymVal.hasLoans]
  | loanMut _ _ | loanShr _ _ _ => intro h; simp [SymVal.hasLoans] at h
  | box _ ih | borrowMut _ _ ih =>
    intro h; simpa [SymVal.substLoan, SymVal.hasLoans] using ih (by simpa [SymVal.hasLoans] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; rw [SymVal.hasLoans, List.any_eq_false] at h
    simp only [SymVal.substLoan, ovs_map_attach_substLoan', SymVal.hasLoans, List.any_eq_false]
    rintro ⟨_, hm⟩ _; simp only [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
    have hf_nl : f.hasLoans = false := Bool.eq_false_iff.mpr fun ht => by
      have := h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩); simp [ht] at this
    simp [ih f hf hf_nl]

theorem ovsSubstLoanCanMove (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ v : SymVal, v.canMove = true → (v.substLoan ℓ_new ℓ_old).canMove = true := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ =>
    intro _; simp [SymVal.substLoan, SymVal.canMove]
  | bot _ | ignored _ | loanMut _ _ | loanShr _ _ _ => intro h; simp [SymVal.canMove] at h
  | box _ ih | borrowMut _ _ ih =>
    intro h; simpa [SymVal.substLoan, SymVal.canMove] using ih (by simpa [SymVal.canMove] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; rw [SymVal.canMove, List.all_eq_true] at h
    simp only [SymVal.substLoan, ovs_map_attach_substLoan', SymVal.canMove, List.all_eq_true]
    rintro ⟨_, hm⟩ _; simp only [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
    have hf_cm : f.canMove = true := by simpa using h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩)
    exact ih f hf hf_cm

/-- Rename plain `.sym σ_old ty ↦ .sym σ_new ty` (leaving `.symB` unchanged). -/
def _root_.Aeneas.Sym.SymVal.renamePlainSym (σ_new σ_old : SymId) (v : SymVal) : SymVal :=
  match v with
  | .sym σ ty => .sym (if σ == σ_old then σ_new else σ) ty
  | .tuple fs => .tuple (fs.attach.map fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      f.renamePlainSym σ_new σ_old)
  | .variant tid vid disc fs => .variant tid vid disc (fs.attach.map fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      f.renamePlainSym σ_new σ_old)
  | .array ty es => .array ty (es.attach.map fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he
      e.renamePlainSym σ_new σ_old)
  | .slice ty es => .slice ty (es.attach.map fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he
      e.renamePlainSym σ_new σ_old)
  | .box inner => .box (inner.renamePlainSym σ_new σ_old)
  | .borrowMut ℓ inner => .borrowMut ℓ (inner.renamePlainSym σ_new σ_old)
  | .loanShr ℓ snap => .loanShr ℓ (snap.renamePlainSym σ_new σ_old)
  | other => other
termination_by sizeOf v

private theorem ovs_map_attach_renamePlainSym (σ_new σ_old : SymId) (fs : List SymVal) :
    (fs.attach.map fun x => x.val.renamePlainSym σ_new σ_old) =
      fs.map (SymVal.renamePlainSym σ_new σ_old) := by
  induction fs with | nil => rfl | cons x xs _ => simp [List.attach_cons]

theorem ovsRenamePlainSymHasNoSymB (σ_new σ_old : SymId) :
    ∀ v : SymVal, v.hasNoSymB = true → (v.renamePlainSym σ_new σ_old).hasNoSymB = true := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    intro h; simp [SymVal.renamePlainSym, SymVal.hasNoSymB] at h ⊢
  | symB _ _ => intro h; simp [SymVal.hasNoSymB] at h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; simpa [SymVal.renamePlainSym, SymVal.hasNoSymB] using ih (by simpa [SymVal.hasNoSymB] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
    simp only [SymVal.renamePlainSym, ovs_map_attach_renamePlainSym, SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false]
    rintro ⟨_, hm⟩ _; simp only [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
    have hf_no : f.hasNoSymB = true := by
      cases hb : f.hasNoSymB with
      | true => rfl
      | false => have := h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩); simp [hb] at this
    simp [ih f hf hf_no]

theorem ovsRenamePlainSymHasLoans (σ_new σ_old : SymId) :
    ∀ v : SymVal, v.hasLoans = false → (v.renamePlainSym σ_new σ_old).hasLoans = false := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro _; simp [SymVal.renamePlainSym, SymVal.hasLoans]
  | loanMut _ _ | loanShr _ _ _ => intro h; simp [SymVal.hasLoans] at h
  | box _ ih | borrowMut _ _ ih =>
    intro h; simpa [SymVal.renamePlainSym, SymVal.hasLoans] using ih (by simpa [SymVal.hasLoans] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; rw [SymVal.hasLoans, List.any_eq_false] at h
    simp only [SymVal.renamePlainSym, ovs_map_attach_renamePlainSym, SymVal.hasLoans, List.any_eq_false]
    rintro ⟨_, hm⟩ _; simp only [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
    have hf_nl : f.hasLoans = false := Bool.eq_false_iff.mpr fun ht => by
      have := h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩); simp [ht] at this
    simp [ih f hf hf_nl]

theorem ovsRenamePlainSymCanMove (σ_new σ_old : SymId) :
    ∀ v : SymVal, v.canMove = true → (v.renamePlainSym σ_new σ_old).canMove = true := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ =>
    intro _; simp [SymVal.renamePlainSym, SymVal.canMove]
  | bot _ | ignored _ | loanMut _ _ | loanShr _ _ _ => intro h; simp [SymVal.canMove] at h
  | box _ ih | borrowMut _ _ ih =>
    intro h; simpa [SymVal.renamePlainSym, SymVal.canMove] using ih (by simpa [SymVal.canMove] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; rw [SymVal.canMove, List.all_eq_true] at h
    simp only [SymVal.renamePlainSym, ovs_map_attach_renamePlainSym, SymVal.canMove, List.all_eq_true]
    rintro ⟨_, hm⟩ _; simp only [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
    have hf_cm : f.canMove = true := by simpa using h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩)
    exact ih f hf hf_cm

/-- Self-contained recursive inner shared-borrow snapshot tree on `SymBValEntry` (`[P1-1]`):
    - `.none`: no detached inner borrow permission (`emp`),
    - `.shr v_in F_in sub noSymB noLoans canMove`: detached inner borrow permission for `&'a &'b T`
      (supporting arbitrary nesting depth `≥ 2` and `'a = 'b`), owned inside `OwnValLoanFrac (.symB σ _)`,
    - `.fields fs`: per-field / container-child inner snapshots across `expandSymB{Tuple,Struct,Variant,Box}`. -/
inductive SymBInnerSnap where
  | none
  | shr (v_in : SymVal) (F_in : BorShrFracMap) (sub : SymBInnerSnap)
      (noSymB : v_in.hasNoSymB = true)
      (noLoans : v_in.hasLoans = false)
      (canMove : v_in.canMove = true)
  | fields (fs : List SymBInnerSnap)

namespace SymBInnerSnap

instance : Inhabited SymBInnerSnap := ⟨.none⟩

/-- Structural induction principle for `SymBInnerSnap` handling `.fields`. -/
@[elab_as_elim]
theorem ind {motive : SymBInnerSnap → Prop}
    (none : motive .none)
    (shr : ∀ v_in F_in sub hns hnl hcm, motive sub → motive (.shr v_in F_in sub hns hnl hcm))
    (fields : ∀ fs, (∀ f ∈ fs, motive f) → motive (.fields fs)) :
    ∀ s, motive s
  | .none => none
  | .shr v_in F_in sub hns hnl hcm =>
    shr v_in F_in sub hns hnl hcm (ind none shr fields sub)
  | .fields fs => fields fs (fun f hf =>
      have : sizeOf f < sizeOf (SymBInnerSnap.fields fs) := by
        have := list_mem_sizeOf_lt hf; simp_wf; omega
      ind none shr fields f)
termination_by s => sizeOf s

def fieldAt : SymBInnerSnap → Nat → SymBInnerSnap
  | .fields fs, i => (fs[i]?).getD .none
  | _, _ => .none

@[simp] theorem fieldAt_none (i : Nat) : SymBInnerSnap.none.fieldAt i = .none := rfl
@[simp] theorem fieldAt_shr (v_in : SymVal) (F_in : BorShrFracMap) (sub : SymBInnerSnap)
    (hns hnl hcm) (i : Nat) :
    (SymBInnerSnap.shr v_in F_in sub hns hnl hcm).fieldAt i = .none := rfl
@[simp] theorem fieldAt_fields (fs : List SymBInnerSnap) (i : Nat) :
    (SymBInnerSnap.fields fs).fieldAt i = (fs[i]?).getD .none := rfl

def containsLoan (ℓ : LLBC.Loan) : SymBInnerSnap → Bool
  | .none => false
  | .shr v_in _ sub _ _ _ => v_in.containsLoan ℓ || sub.containsLoan ℓ
  | .fields fs => fs.attach.any fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      f.containsLoan ℓ
termination_by s => sizeOf s

def containsLoanShr (ℓ : LLBC.Loan) : SymBInnerSnap → Bool
  | .none => false
  | .shr v_in _ sub _ _ _ => v_in.containsLoanShr ℓ || sub.containsLoanShr ℓ
  | .fields fs => fs.attach.any fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      f.containsLoanShr ℓ
termination_by s => sizeOf s

def containsBorrowShrRes (ℓ : LLBC.Loan) : SymBInnerSnap → Bool
  | .none => false
  | .shr v_in _ sub _ _ _ => v_in.containsBorrowShrRes ℓ || sub.containsBorrowShrRes ℓ
  | .fields fs => fs.attach.any fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      f.containsBorrowShrRes ℓ
termination_by s => sizeOf s

def containsPlainSym (σ : SymId) : SymBInnerSnap → Bool
  | .none => false
  | .shr v_in _ sub _ _ _ => v_in.containsSym σ || sub.containsPlainSym σ
  | .fields fs => fs.attach.any fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      f.containsPlainSym σ
termination_by s => sizeOf s

def substLoan (ℓ_new ℓ_old : LLBC.Loan) : SymBInnerSnap → SymBInnerSnap
  | .none => .none
  | .shr v_in F_in sub hns hnl hcm =>
    .shr (v_in.substLoan ℓ_new ℓ_old) (F_in.renameLoan ℓ_new ℓ_old) (sub.substLoan ℓ_new ℓ_old)
      (ovsSubstLoanHasNoSymB ℓ_new ℓ_old v_in hns)
      (ovsSubstLoanHasLoans ℓ_new ℓ_old v_in hnl)
      (ovsSubstLoanCanMove ℓ_new ℓ_old v_in hcm)
  | .fields fs => .fields (fs.attach.map fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      f.substLoan ℓ_new ℓ_old)
termination_by s => sizeOf s

def renamePlainSym (σ_new σ_old : SymId) : SymBInnerSnap → SymBInnerSnap
  | .none => .none
  | .shr v_in F_in sub hns hnl hcm =>
    .shr (v_in.renamePlainSym σ_new σ_old) F_in (sub.renamePlainSym σ_new σ_old)
      (ovsRenamePlainSymHasNoSymB σ_new σ_old v_in hns)
      (ovsRenamePlainSymHasLoans σ_new σ_old v_in hnl)
      (ovsRenamePlainSymCanMove σ_new σ_old v_in hcm)
  | .fields fs => .fields (fs.attach.map fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      f.renamePlainSym σ_new σ_old)
termination_by s => sizeOf s

theorem map_attach_substLoan (ℓ_new ℓ_old : LLBC.Loan) (fs : List SymBInnerSnap) :
    (fs.attach.map fun x => x.val.substLoan ℓ_new ℓ_old) = fs.map (substLoan ℓ_new ℓ_old) := by
  induction fs with | nil => rfl | cons x xs _ => simp [List.attach_cons]

theorem map_attach_renamePlainSym (σ_new σ_old : SymId) (fs : List SymBInnerSnap) :
    (fs.attach.map fun x => x.val.renamePlainSym σ_new σ_old) = fs.map (renamePlainSym σ_new σ_old) := by
  induction fs with | nil => rfl | cons x xs _ => simp [List.attach_cons]

@[simp] theorem containsLoan_none (ℓ : LLBC.Loan) : containsLoan ℓ .none = false := by simp [containsLoan]
@[simp] theorem containsLoanShr_none (ℓ : LLBC.Loan) : containsLoanShr ℓ .none = false := by simp [containsLoanShr]
@[simp] theorem containsBorrowShrRes_none (ℓ : LLBC.Loan) : containsBorrowShrRes ℓ .none = false := by simp [containsBorrowShrRes]
@[simp] theorem containsPlainSym_none (σ : SymId) : containsPlainSym σ .none = false := by simp [containsPlainSym]
@[simp] theorem substLoan_none (ℓ_new ℓ_old : LLBC.Loan) : substLoan ℓ_new ℓ_old .none = .none := by simp [substLoan]
@[simp] theorem renamePlainSym_none (σ_new σ_old : SymId) : renamePlainSym σ_new σ_old .none = .none := by simp [renamePlainSym]

theorem substLoan_self (ℓ_new : LLBC.Loan) (s : SymBInnerSnap)
    (h_val : ∀ v : SymVal, v.substLoan ℓ_new ℓ_new = v)
    (h_F : ∀ F : BorShrFracMap, F.renameLoan ℓ_new ℓ_new = F) :
    s.substLoan ℓ_new ℓ_new = s := by
  induction s using SymBInnerSnap.ind with
  | none => simp
  | shr v_in F_in sub _ _ _ ih => simp [substLoan, h_val, h_F, ih]
  | fields fs ih =>
    simp only [substLoan, map_attach_substLoan]
    congr 1; induction fs with
    | nil => rfl
    | cons f gs ihg => simp [ih f (.head _), ihg (fun g hg => ih g (.tail _ hg))]

theorem containsLoan_fields_false {ℓ : LLBC.Loan} {fs : List SymBInnerSnap}
    (h : containsLoan ℓ (.fields fs) = false) : ∀ f ∈ fs, containsLoan ℓ f = false := by
  rw [containsLoan, List.any_eq_false] at h
  exact fun f hf => Bool.eq_false_iff.mpr (h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))

theorem containsLoanShr_fields_false {ℓ : LLBC.Loan} {fs : List SymBInnerSnap}
    (h : containsLoanShr ℓ (.fields fs) = false) : ∀ f ∈ fs, containsLoanShr ℓ f = false := by
  rw [containsLoanShr, List.any_eq_false] at h
  exact fun f hf => Bool.eq_false_iff.mpr (h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))

theorem containsBorrowShrRes_fields_false {ℓ : LLBC.Loan} {fs : List SymBInnerSnap}
    (h : containsBorrowShrRes ℓ (.fields fs) = false) :
    ∀ f ∈ fs, containsBorrowShrRes ℓ f = false := by
  rw [containsBorrowShrRes, List.any_eq_false] at h
  exact fun f hf => Bool.eq_false_iff.mpr (h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))

theorem containsPlainSym_fields_false {σ : SymId} {fs : List SymBInnerSnap}
    (h : containsPlainSym σ (.fields fs) = false) :
    ∀ f ∈ fs, containsPlainSym σ f = false := by
  rw [containsPlainSym, List.any_eq_false] at h
  exact fun f hf => Bool.eq_false_iff.mpr (h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))

theorem containsLoan_of_containsLoanShr {ℓ : LLBC.Loan} :
    ∀ {s : SymBInnerSnap}, s.containsLoanShr ℓ = true → s.containsLoan ℓ = true := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro h; simp at h
  | shr v_in _ sub _ _ _ ih =>
    intro h; simp only [containsLoanShr, Bool.or_eq_true] at h
    simp only [containsLoan, Bool.or_eq_true]
    exact h.elim (fun h1 => Or.inl (SymVal.containsLoan_of_containsLoanShr h1)) (fun h2 => Or.inr (ih h2))
  | fields fs ih =>
    intro h; simp only [containsLoanShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hfc⟩
    simp only [containsLoan, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨f, hf, ih f hf hfc⟩

theorem containsLoan_of_containsBorrowShrRes {ℓ : LLBC.Loan} :
    ∀ {s : SymBInnerSnap}, s.containsBorrowShrRes ℓ = true → s.containsLoan ℓ = true := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro h; simp at h
  | shr v_in _ sub _ _ _ ih =>
    intro h; simp only [containsBorrowShrRes, Bool.or_eq_true] at h
    simp only [containsLoan, Bool.or_eq_true]
    exact h.elim (fun h1 => Or.inl (SymVal.containsLoan_of_containsBorrowShrRes h1)) (fun h2 => Or.inr (ih h2))
  | fields fs ih =>
    intro h; simp only [containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hfc⟩
    simp only [containsLoan, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨f, hf, ih f hf hfc⟩

end SymBInnerSnap

structure SymBValEntry where
  valSym   : SymVal
  origTy   : SymTy
  fracMap  : BorShrFracMap
  noSymB   : valSym.hasNoSymB = true
  noLoans  : valSym.hasLoans = false
  canMove  : valSym.canMove = true
  inner    : SymBInnerSnap := .none

/-- Environment `Γ_symB` mapping borrow-bearing symbolic variable IDs `σ` to `SymBValEntry`. -/
structure SymBValEnv where
  map : Std.ExtTreeMap SymId SymBValEntry compare := ∅

namespace SymBValEnv

def empty : SymBValEnv := ⟨∅⟩

instance : Inhabited SymBValEnv := ⟨empty⟩

def get? (Γ : SymBValEnv) (σ : SymId) : Option SymBValEntry := Γ.map[σ]?

def insert (Γ : SymBValEnv) (σ : SymId) (e : SymBValEntry) : SymBValEnv :=
  ⟨Γ.map.insert σ e⟩

def erase (Γ : SymBValEnv) (σ : SymId) : SymBValEnv :=
  ⟨Γ.map.erase σ⟩

@[simp] theorem get?_empty (σ : SymId) : empty.get? σ = none :=
  Std.ExtTreeMap.getElem?_empty

@[simp] theorem get?_insert_self (Γ : SymBValEnv) (σ : SymId) (e : SymBValEntry) :
    (Γ.insert σ e).get? σ = some e := by
  simp [get?, insert, Std.ReflCmp.compare_self]

theorem get?_insert_ne (Γ : SymBValEnv) {σ σ' : SymId} (hne : σ' ≠ σ) (e : SymBValEntry) :
    (Γ.insert σ e).get? σ' = Γ.get? σ' := by
  simp only [get?, insert, Std.ExtTreeMap.getElem?_insert]
  split
  · rename_i hcmp; exact absurd (Std.LawfulEqCmp.eq_of_compare hcmp) (Ne.symm hne)
  · rfl

end SymBValEnv

/-- Optional `Qp` multiplier (`none ↦ 1`, `some s ↦ q.mul s`). -/
def optScaleQp (scale? : Option Qp) (q : Qp) : Qp :=
  match scale? with
  | none => q
  | some s => q.mul s

/-- Pinned Layer-2/3 witness for an active shared loan `ℓ_phys`:
    - `.hi`: `HiTyRel`-backed type (`H`, `val`, `wit`, `valLlbc`, optional sub-`1` scale `scale?`)
      with `ownsSnap = true`.
    - `.compound`: borrow-bearing or non-`HiTyRel` type (e.g., `&'a T`, `(&'a T, U)`) backed by a
      `Fractional` token `tok` (e.g., `shrValPlace`) with `ownsSnap : Bool` (`false` when the
      snapshot retains inner `hiLoanShrTok` ownership at `F.atInner`). -/
inductive ShrLoanPinEntry (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 1 where
  | hi (H : HiTyRel T GF Eff pc) (val : H.HiTy) (wit : H.ShrWit) (valLlbc : LLBCVal)
      (scale? : Option Qp := none)
  | compound (valLlbc : LLBCVal) (ownsSnap : Bool)
      (tok : LLBCThreadId → Qp → LLBC.Loan → IProp GF)
      (hfrac : ∀ γt ℓ_p, Fractional (PROP := IProp GF) (fun q => tok γt q ℓ_p))
      (semPlace? : Option (SemTyInterp T GF pc) := none)
      (hsemPlace : ∀ I, semPlace? = some I → ∀ γt q ℓ_p p,
        (ℓ_p ↦addr p) -∗ tok γt q ℓ_p -∗
          ∃ q_eff : Qp, I.shrPlace γt q_eff p valLlbc ∗
            (I.shrPlace γt q_eff p valLlbc -∗ tok γt q ℓ_p) :=
        by intros _ h; cases h)

namespace ShrLoanPinEntry

abbrev hiScaled (H : HiTyRel T GF Eff pc) (val : H.HiTy) (wit : H.ShrWit)
    (valLlbc : LLBCVal) (s : Qp) : ShrLoanPinEntry T GF Eff pc :=
  .hi H val wit valLlbc (some s)

def valLlbc : ShrLoanPinEntry T GF Eff pc → LLBCVal
  | .hi _ _ _ u _ => u
  | .compound u _ _ _ .. => u

def ownsSnap : ShrLoanPinEntry T GF Eff pc → Bool
  | .hi _ _ _ _ _ => true
  | .compound _ os _ _ .. => os

def semPlace? : ShrLoanPinEntry T GF Eff pc → Option (SemTyInterp T GF pc)
  | .hi H _ _ _ _ => some H.semInterp
  | .compound _ _ _ _ sp? _ => sp?

def tokOf (e : ShrLoanPinEntry T GF Eff pc) (γt : LLBCThreadId) (q : Qp)
    (ℓ_phys : LLBC.Loan) : IProp GF :=
  match e with
  | .hi H a w u none => hiLoanShrTok H γt q ℓ_phys a w u
  | .hi H a w u (some s) => hiLoanShrTok H γt (q.mul s) ℓ_phys a w u
  | .compound _ _ tok _ .. => tok γt q ℓ_phys

@[simp] theorem valLlbc_hi (H : HiTyRel T GF Eff pc) (a : H.HiTy) (w : H.ShrWit)
    (u : LLBCVal) (scale? : Option Qp) :
    (ShrLoanPinEntry.hi H a w u scale?).valLlbc = u := rfl

@[simp] theorem semPlace?_hi (H : HiTyRel T GF Eff pc) (a : H.HiTy) (w : H.ShrWit)
    (u : LLBCVal) (scale? : Option Qp) :
    (ShrLoanPinEntry.hi H a w u scale?).semPlace? = some H.semInterp := rfl

@[simp] theorem semPlace?_compound (u : LLBCVal) (os : Bool)
    (tok : LLBCThreadId → Qp → LLBC.Loan → IProp GF)
    (hfrac : ∀ γt ℓ_p, Fractional (PROP := IProp GF) (fun q => tok γt q ℓ_p))
    (sp? : Option (SemTyInterp T GF pc))
    (hsp : ∀ I, sp? = some I → ∀ γt q ℓ_p p,
      (ℓ_p ↦addr p) -∗ tok γt q ℓ_p -∗
        ∃ q_eff : Qp, I.shrPlace γt q_eff p u ∗ (I.shrPlace γt q_eff p u -∗ tok γt q ℓ_p)) :
    (ShrLoanPinEntry.compound (Eff := Eff) u os tok hfrac sp? hsp).semPlace? = sp? := rfl

@[simp] theorem tokOf_hi_one (H : HiTyRel T GF Eff pc) (a : H.HiTy) (w : H.ShrWit)
    (u : LLBCVal) (γt : LLBCThreadId) (q : Qp) (ℓ_phys : LLBC.Loan) :
    (ShrLoanPinEntry.hi H a w u).tokOf γt q ℓ_phys = hiLoanShrTok H γt q ℓ_phys a w u := rfl

@[simp] theorem tokOf_hi_scaled (H : HiTyRel T GF Eff pc) (a : H.HiTy) (w : H.ShrWit)
    (u : LLBCVal) (scale? : Option Qp) (γt : LLBCThreadId) (q : Qp) (ℓ_phys : LLBC.Loan) :
    (ShrLoanPinEntry.hi H a w u scale?).tokOf γt q ℓ_phys =
      hiLoanShrTok H γt (optScaleQp scale? q) ℓ_phys a w u := by
  cases scale? <;> rfl

theorem extract_shrPlace (e : ShrLoanPinEntry T GF Eff pc)
    {I : SemTyInterp T GF pc} (hI : e.semPlace? = some I)
    (γt : LLBCThreadId) (q : Qp) (ℓ_p : LLBC.Loan) (p : MrPlace) :
    (ℓ_p ↦addr p) -∗ e.tokOf γt q ℓ_p -∗
      ∃ q_eff : Qp, I.shrPlace γt q_eff p e.valLlbc ∗
        (I.shrPlace γt q_eff p e.valLlbc -∗ e.tokOf γt q ℓ_p) := by
  cases e with
  | hi H a w u scale? =>
    simp only [semPlace?, Option.some.injEq] at hI; subst hI
    dsimp only [valLlbc]; rw [tokOf_hi_scaled]
    unfold hiLoanShrTok HiTyRel.shrHiPlace
    iintro #Haddr ⟨%p', #Haddr', Hrel, Hshr⟩
    ihave %heq := loanAddrTok_agree_wand $$ Haddr Haddr'
    subst heq
    iexists (optScaleQp scale? q)
    isplitl [Hshr]; · iexact Hshr
    iintro Hshr'
    iexists p; iframe Haddr Hrel Hshr'
  | compound u os tok hfrac sp? hsp =>
    exact hsp I hI γt q ℓ_p p

instance instFractionalTokOf (e : ShrLoanPinEntry T GF Eff pc)
    (γt : LLBCThreadId) (ℓ_phys : LLBC.Loan) :
    Fractional (PROP := IProp GF) (fun q => e.tokOf γt q ℓ_phys) := by
  cases e with
  | hi H a w u scale? =>
    cases scale? with
    | none => exact instFractionalHiLoanShrTok H γt ℓ_phys a w u
    | some s =>
      exact ⟨fun q₁ q₂ => by
        dsimp only [tokOf]; rw [Qp.add_mul]
        exact (instFractionalHiLoanShrTok H γt ℓ_phys a w u).fractional (q₁.mul s) (q₂.mul s)⟩
  | compound _ _ tok hfrac _ _ => exact hfrac γt ℓ_phys

theorem tokOf_half (e : ShrLoanPinEntry T GF Eff pc)
    (γt : LLBCThreadId) (q : Qp) (ℓ_phys : LLBC.Loan) :
    e.tokOf γt q ℓ_phys ⊣⊢@{IProp GF}
      e.tokOf γt q.half ℓ_phys ∗ e.tokOf γt q.half ℓ_phys := by
  have h := (instFractionalTokOf e γt ℓ_phys).fractional q.half q.half
  rw [Qp.half_add_half] at h
  exact h

end ShrLoanPinEntry

/-- Shared-loan pinning map `S` pinning each active physical shared loan `ℓ_phys` to a
    `ShrLoanPinEntry`. -/
structure ShrLoanPin (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 1 where
  get? : LLBC.Loan → Option (ShrLoanPinEntry T GF Eff pc)

namespace ShrLoanPin

def empty : ShrLoanPin T GF Eff pc := ⟨fun _ => none⟩

instance : Inhabited (ShrLoanPin T GF Eff pc) := ⟨empty⟩

def insertEntry (S : ShrLoanPin T GF Eff pc) (ℓ : LLBC.Loan)
    (e : ShrLoanPinEntry T GF Eff pc) : ShrLoanPin T GF Eff pc :=
  ⟨fun ℓ' => if ℓ' == ℓ then some e else S.get? ℓ'⟩

def insert (S : ShrLoanPin T GF Eff pc) (ℓ : LLBC.Loan) (H : HiTyRel T GF Eff pc)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) : ShrLoanPin T GF Eff pc :=
  S.insertEntry ℓ (.hi H a w u)

def insertCompound (S : ShrLoanPin T GF Eff pc) (ℓ : LLBC.Loan) (u : LLBCVal)
    (ownsSnap : Bool) (tok : LLBCThreadId → Qp → LLBC.Loan → IProp GF)
    (hfrac : ∀ γt ℓ_p, Fractional (PROP := IProp GF) (fun q => tok γt q ℓ_p))
    (semPlace? : Option (SemTyInterp T GF pc) := none)
    (hsemPlace : ∀ I, semPlace? = some I → ∀ γt q ℓ_p p,
      (ℓ_p ↦addr p) -∗ tok γt q ℓ_p -∗
        ∃ q_eff : Qp, I.shrPlace γt q_eff p u ∗ (I.shrPlace γt q_eff p u -∗ tok γt q ℓ_p) :=
      by intros _ h; cases h) :
    ShrLoanPin T GF Eff pc :=
  S.insertEntry ℓ (.compound u ownsSnap tok hfrac semPlace? hsemPlace)

def erase (S : ShrLoanPin T GF Eff pc) (ℓ : LLBC.Loan) : ShrLoanPin T GF Eff pc :=
  ⟨fun ℓ' => if ℓ' == ℓ then none else S.get? ℓ'⟩

/-- Proposition witnessing that `S` pins physical loan `ℓ` at `HiTyRel` `H` to `(a, w, u)`. -/
def Pins (S : ShrLoanPin T GF Eff pc) (ℓ : LLBC.Loan)
    (H : HiTyRel T GF Eff pc) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) : Prop :=
  S.get? ℓ = some (.hi H a w u)

/-- Scaled `.hi` pin predicate allowing sub-`1` scaling `scale? : Option Qp`. -/
def PinsScaled (S : ShrLoanPin T GF Eff pc) (ℓ : LLBC.Loan)
    (H : HiTyRel T GF Eff pc) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal)
    (scale? : Option Qp) : Prop :=
  S.get? ℓ = some (.hi H a w u scale?)

theorem pinsScaled_none_iff_pins (S : ShrLoanPin T GF Eff pc) (ℓ : LLBC.Loan)
    (H : HiTyRel T GF Eff pc) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    S.PinsScaled ℓ H a w u none ↔ S.Pins ℓ H a w u := .rfl

@[simp] theorem get?_empty (ℓ : LLBC.Loan) : (empty (T := T) (GF := GF) (Eff := Eff) (pc := pc)).get? ℓ = none := rfl

@[simp] theorem get?_insertEntry_self (S : ShrLoanPin T GF Eff pc) (ℓ : LLBC.Loan)
    (e : ShrLoanPinEntry T GF Eff pc) :
    (S.insertEntry ℓ e).get? ℓ = some e := by
  simp [insertEntry]

theorem get?_insertEntry_ne (S : ShrLoanPin T GF Eff pc) {ℓ ℓ' : LLBC.Loan}
    (hne : ℓ' ≠ ℓ) (e : ShrLoanPinEntry T GF Eff pc) :
    (S.insertEntry ℓ e).get? ℓ' = S.get? ℓ' := by
  simp [insertEntry, hne]

@[simp] theorem get?_insert_self (S : ShrLoanPin T GF Eff pc) (ℓ : LLBC.Loan)
    (H : HiTyRel T GF Eff pc) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    (S.insert ℓ H a w u).get? ℓ = some (.hi H a w u) :=
  get?_insertEntry_self S ℓ (.hi H a w u)

theorem get?_insert_ne (S : ShrLoanPin T GF Eff pc) {ℓ ℓ' : LLBC.Loan}
    (hne : ℓ' ≠ ℓ) (H : HiTyRel T GF Eff pc) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    (S.insert ℓ H a w u).get? ℓ' = S.get? ℓ' :=
  get?_insertEntry_ne S hne (.hi H a w u)

@[simp] theorem get?_insertCompound_self (S : ShrLoanPin T GF Eff pc) (ℓ : LLBC.Loan)
    (u : LLBCVal) (ownsSnap : Bool) (tok : LLBCThreadId → Qp → LLBC.Loan → IProp GF)
    (hfrac : ∀ γt ℓ_p, Fractional (PROP := IProp GF) (fun q => tok γt q ℓ_p))
    (semPlace? : Option (SemTyInterp T GF pc) := none)
    (hsemPlace : ∀ I, semPlace? = some I → ∀ γt q ℓ_p p,
      (ℓ_p ↦addr p) -∗ tok γt q ℓ_p -∗
        ∃ q_eff : Qp, I.shrPlace γt q_eff p u ∗ (I.shrPlace γt q_eff p u -∗ tok γt q ℓ_p) :=
      by intros _ h; cases h) :
    (S.insertCompound ℓ u ownsSnap tok hfrac semPlace? hsemPlace).get? ℓ =
      some (.compound u ownsSnap tok hfrac semPlace? hsemPlace) :=
  get?_insertEntry_self S ℓ (.compound u ownsSnap tok hfrac semPlace? hsemPlace)

theorem get?_insertCompound_ne (S : ShrLoanPin T GF Eff pc) {ℓ ℓ' : LLBC.Loan}
    (hne : ℓ' ≠ ℓ) (u : LLBCVal) (ownsSnap : Bool)
    (tok : LLBCThreadId → Qp → LLBC.Loan → IProp GF)
    (hfrac : ∀ γt ℓ_p, Fractional (PROP := IProp GF) (fun q => tok γt q ℓ_p))
    (semPlace? : Option (SemTyInterp T GF pc) := none)
    (hsemPlace : ∀ I, semPlace? = some I → ∀ γt q ℓ_p p,
      (ℓ_p ↦addr p) -∗ tok γt q ℓ_p -∗
        ∃ q_eff : Qp, I.shrPlace γt q_eff p u ∗ (I.shrPlace γt q_eff p u -∗ tok γt q ℓ_p) :=
      by intros _ h; cases h) :
    (S.insertCompound ℓ u ownsSnap tok hfrac semPlace? hsemPlace).get? ℓ' = S.get? ℓ' :=
  get?_insertEntry_ne S hne (.compound u ownsSnap tok hfrac semPlace? hsemPlace)

theorem pinsScaled_insertEntry_self (S : ShrLoanPin T GF Eff pc) (ℓ : LLBC.Loan)
    (H : HiTyRel T GF Eff pc) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) (scale? : Option Qp) :
    (S.insertEntry ℓ (.hi H a w u scale?)).PinsScaled ℓ H a w u scale? :=
  get?_insertEntry_self S ℓ (.hi H a w u scale?)

theorem pinsScaled_insertEntry_ne (S : ShrLoanPin T GF Eff pc) {ℓ ℓ' : LLBC.Loan}
    (hne : ℓ' ≠ ℓ) (e : ShrLoanPinEntry T GF Eff pc)
    {H' : HiTyRel T GF Eff pc} {a' : H'.HiTy} {w' : H'.ShrWit} {u' : LLBCVal} {sc' : Option Qp} :
    (S.insertEntry ℓ e).PinsScaled ℓ' H' a' w' u' sc' ↔ S.PinsScaled ℓ' H' a' w' u' sc' := by
  simp [PinsScaled, get?_insertEntry_ne S hne e]

theorem PinsScaled.inj {S : ShrLoanPin T GF Eff pc} {ℓ : LLBC.Loan}
    {H : HiTyRel T GF Eff pc} {a₁ a₂ : H.HiTy} {w₁ w₂ : H.ShrWit} {u₁ u₂ : LLBCVal}
    {s₁ s₂ : Option Qp}
    (h₁ : S.PinsScaled ℓ H a₁ w₁ u₁ s₁) (h₂ : S.PinsScaled ℓ H a₂ w₂ u₂ s₂) :
    a₁ = a₂ ∧ w₁ = w₂ ∧ u₁ = u₂ ∧ s₁ = s₂ := by
  rw [PinsScaled] at h₁ h₂
  rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl, rfl, rfl⟩

theorem pins_insert_self (S : ShrLoanPin T GF Eff pc) (ℓ : LLBC.Loan)
    (H : HiTyRel T GF Eff pc) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    (S.insert ℓ H a w u).Pins ℓ H a w u :=
  get?_insert_self S ℓ H a w u

theorem pins_insert_ne (S : ShrLoanPin T GF Eff pc) {ℓ ℓ' : LLBC.Loan}
    (hne : ℓ' ≠ ℓ) (H : HiTyRel T GF Eff pc) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal)
    {H' : HiTyRel T GF Eff pc} {a' : H'.HiTy} {w' : H'.ShrWit} {u' : LLBCVal} :
    (S.insert ℓ H a w u).Pins ℓ' H' a' w' u' ↔ S.Pins ℓ' H' a' w' u' := by
  simp [Pins, get?_insert_ne S hne H a w u]

theorem Pins.inj {S : ShrLoanPin T GF Eff pc} {ℓ : LLBC.Loan}
    {H : HiTyRel T GF Eff pc} {a₁ a₂ : H.HiTy} {w₁ w₂ : H.ShrWit} {u₁ u₂ : LLBCVal}
    (h₁ : S.Pins ℓ H a₁ w₁ u₁) (h₂ : S.Pins ℓ H a₂ w₂ u₂) :
    a₁ = a₂ ∧ w₁ = w₂ ∧ u₁ = u₂ := by
  rw [Pins] at h₁ h₂
  rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl, rfl⟩

/-- Boolean `ownsSnap` lookup for a physical shared loan (`none ↦ false`). -/
def ownsSnapFn (S : ShrLoanPin T GF Eff pc) (ℓ_p : LLBC.Loan) : Bool :=
  match S.get? ℓ_p with
  | some e => e.ownsSnap
  | none => false

end ShrLoanPin

end LoanTokensAndContexts

/-! ## Section 3: Sealed Value-Level Logical Relation (`OwnValLoanFrac`) -/

section OwnValLoanFracSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

def ovsStripPatternsCore : SymTy → SymTy
  | .pattern base _ => ovsStripPatternsCore base
  | τ => τ

noncomputable def isUnsizedTarget (env : HiTypeEnv T GF Eff pc) (τ : SymTy) : Bool :=
  match env.resolveSem? τ with
  | some I => !I.resolvedTy.pointee.layout.isSized
  | none => match ovsStripPatternsCore τ with | .slice _ => true | _ => false

mutual
  /-- Core value-level logical relation relating `(v_sym : SymVal)` of symbolic type `τ : SymTy`
      to Layer-3 `v_llbc : LLBCVal` under `(env, L, Γ, Γ_symB, S, γt, allowSymB, F)`.
      Parameterized by `allowSymB : Bool` (`true` at top level, `false` inside `Γ_symB` entries)
      with single-column outer `match v_sym with` for fast equation-compiler unfolding.
      Wrapped in `@[irreducible] OwnValLoanFrac` below so `whnf` never unfolds it implicitly. -/
  noncomputable def ownValLoanFracCore (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (allowSymB : Bool) (F : BorShrFracMap)
      (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal) : IProp GF :=
    match v_sym with
    | .bot _ => iprop(⌜v_llbc = .bot⌝)
    | .loanMut ℓ _ => iprop(⌜v_llbc = .loanMut (L ℓ)⌝)
    | .ignored _ => iprop(emp)
    | .sym σ _ =>
      match env.resolve? τ with
      | some H_τ => iprop(∃ a : H_τ.HiTy, ⌜Γ.Binds σ H_τ a⌝ ∗ H_τ.ownRel γt a v_llbc)
      | none => iprop(⌜False⌝)
    | .symB σ _ =>
      if _hallow : allowSymB then
        match Γ_symB.get? σ with
        | some e =>
          iprop(ownValLoanFracCore env L Γ Γ_symB S γt false e.fracMap e.valSym τ v_llbc ∗
            ownSymBInnerCore env L Γ Γ_symB S γt e.inner e.valSym e.origTy)
        | none => iprop(⌜False⌝)
      else iprop(⌜False⌝)
    | .loanShr ℓ snap =>
      match S.get? (L ℓ) with
      | some e =>
        if e.ownsSnap then iprop(⌜v_llbc = .loanShr (L ℓ) e.valLlbc⌝)
        else iprop(⌜v_llbc = .loanShr (L ℓ) e.valLlbc⌝ ∗
          ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F.atInner snap τ e.valLlbc)
      | none =>
        iprop(∃ u_snap : LLBCVal, ⌜v_llbc = .loanShr (L ℓ) u_snap⌝ ∗
          ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F.atInner snap τ u_snap)
    | .bool b =>
      match τ with
      | .pattern base _ => ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F (.bool b) base v_llbc
      | .scalar .Bool => iprop(⌜v_llbc = .bool b⌝)
      | _ => iprop(⌜False⌝)
    | .int it n =>
      match τ with
      | .pattern base _ => ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F (.int it n) base v_llbc
      | .scalar (.Integer it') => iprop(⌜it = it' ∧ v_llbc = .int n⌝)
      | _ => iprop(⌜False⌝)
    | .char c =>
      match τ with
      | .pattern base _ => ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F (.char c) base v_llbc
      | .scalar .Char => iprop(⌜v_llbc = .char c.val⌝)
      | _ => iprop(⌜False⌝)
    | .fnDef fp =>
      match τ with
      | .pattern base _ => ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F (.fnDef fp) base v_llbc
      | .fnDef _ _ => iprop(⌜v_llbc = .fnDef⌝)
      | _ => iprop(⌜False⌝)
    | .boxDerefPtr bp innerTy =>
      match τ with
      | .pattern base _ => ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F (.boxDerefPtr bp innerTy) base v_llbc
      | .rawPtr innerTy' _ =>
        iprop(∃ p_heap : MrPlace,
          ⌜v_llbc = .rawPtr p_heap.ptr ∧ p_heap.aligned = true ∧
            innerTy.dagEqUpToErasedRegions innerTy' = true⌝)
      | _ => iprop(⌜False⌝)
    | .tuple fs =>
      match τ with
      | .pattern base _ => ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F (.tuple fs) base v_llbc
      | .tuple τs =>
        match v_llbc with
        | .tuple vs =>
          if fs.length == τs.length && vs.length == fs.length then
            ownValLoanFracListCore env L Γ Γ_symB S γt allowSymB F 0 fs τs vs
          else iprop(⌜False⌝)
        | _ => iprop(⌜False⌝)
      | .adt id rs ts cs trs =>
        match v_llbc with
        | .tuple vs =>
          match structFieldSymTys? env.krate id rs ts cs trs with
          | some fTys =>
            if fs.length == fTys.length && vs.length == fs.length then
              ownValLoanFracListCore env L Γ Γ_symB S γt allowSymB F 0 fs fTys vs
            else iprop(⌜False⌝)
          | none => iprop(⌜False⌝)
        | _ => iprop(⌜False⌝)
      | _ => iprop(⌜False⌝)
    | .variant tyId vid disc fs =>
      match τ with
      | .pattern base _ =>
        ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F (.variant tyId vid disc fs) base v_llbc
      | .adt tyId' rs ts cs trs =>
        match v_llbc with
        | .variant d' vs =>
          if tyId == tyId' && disc == d' then
            match enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
            | some vTys =>
              if fs.length == vTys.length && vs.length == fs.length then
                ownValLoanFracListCore env L Γ Γ_symB S γt allowSymB F 0 fs vTys vs
              else iprop(⌜False⌝)
            | none => iprop(⌜False⌝)
          else iprop(⌜False⌝)
        | _ => iprop(⌜False⌝)
      | _ => iprop(⌜False⌝)
    | .array elemTy es =>
      match τ with
      | .pattern base _ =>
        ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F (.array elemTy es) base v_llbc
      | .array elemTy' len =>
        match v_llbc with
        | .array vs =>
          if es.length == len && vs.length == es.length then
            ownValLoanFracListCore env L Γ Γ_symB S γt allowSymB F 0 es (List.replicate es.length elemTy') vs
          else iprop(⌜False⌝)
        | _ => iprop(⌜False⌝)
      | _ => iprop(⌜False⌝)
    | .slice elemTy es =>
      match τ with
      | .pattern base _ =>
        ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F (.slice elemTy es) base v_llbc
      | .slice elemTy' =>
        match v_llbc with
        | .slice vs =>
          if vs.length == es.length then
            ownValLoanFracListCore env L Γ Γ_symB S γt allowSymB F 0 es (List.replicate es.length elemTy') vs
          else iprop(⌜False⌝)
        | _ => iprop(⌜False⌝)
      | .array elemTy' len =>
        match v_llbc with
        | .array vs =>
          if es.length == len && vs.length == es.length then
            ownValLoanFracListCore env L Γ Γ_symB S γt allowSymB F 0 es (List.replicate es.length elemTy') vs
          else iprop(⌜False⌝)
        | _ => iprop(⌜False⌝)
      | _ => iprop(⌜False⌝)
    | .box inner =>
      match τ with
      | .pattern base _ =>
        ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F (.box inner) base v_llbc
      | .box innerTy =>
        match v_llbc with
        | .box _ inner_v => ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F.atInner inner innerTy inner_v
        | _ => iprop(⌜False⌝)
      | _ => iprop(⌜False⌝)
    | .borrowMut ℓ inner =>
      match τ with
      | .pattern base _ =>
        ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F (.borrowMut ℓ inner) base v_llbc
      | .ref _ innerTy .Mut =>
        if isUnsizedTarget env innerTy then
          match env.resolveSem? innerTy with
          | some I =>
            iprop(∃ (ℓ_w : LLBC.Loan) (p' : MrPlace) (v_in : LLBCVal),
              ⌜v_llbc = .borrowRes ℓ_w⌝ ∗ (ℓ_w ↦addr p') ∗
              (⌜ℓ_w = L ℓ⌝ ∨
                ∃ (p_thin : MrPlace) (N : Nat) (arrMiniTy : _root_.MiniRust.Ty)
                    (id : AllocId) (off : Offset),
                  (L ℓ ↦addr p_thin) ∗
                  place_meta T p_thin arrMiniTy id off ∗
                  ⌜p_thin.ptr.metadata = none ∧
                    p'.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                    p'.aligned = p_thin.aligned ∧
                    (match inner with | .slice _ es => es.length = N | _ => True) ∧
                    (∀ elemMiniTy, I.resolvedTy.ty = .Slice elemMiniTy →
                      arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝) ∗
              I.ownPlace γt p' v_in ∗
              ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F.atInner inner innerTy v_in)
          | none => iprop(⌜False⌝)
        else
          match v_llbc with
          | .borrowMut ℓ' v_in =>
            iprop(⌜ℓ' = L ℓ⌝ ∗ ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F.atInner inner innerTy v_in)
          | .borrowRes ℓ_r =>
            if _hna : !allowSymB then
              match env.resolveSem? innerTy with
              | some I =>
                iprop(∃ (p' : MrPlace) (v_in : LLBCVal),
                  ⌜ℓ_r = L ℓ⌝ ∗ (ℓ_r ↦addr p') ∗ I.ownPlace γt p' v_in ∗
                  ownValLoanFracCore env L Γ Γ_symB S γt false F.atInner inner innerTy v_in)
              | none => iprop(⌜False⌝)
            else iprop(⌜False⌝)
          | _ => iprop(⌜False⌝)
      | _ => iprop(⌜False⌝)
    | .borrowShr ℓ tb =>
      match τ with
      | .pattern base _ =>
        ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F (.borrowShr ℓ tb) base v_llbc
      | .ref _ innerTy .Shared =>
        match S.get? (L ℓ) with
        | some e =>
          if isUnsizedTarget env innerTy then
            iprop(∃ (ℓ_w : LLBC.Loan) (q : Qp),
              ⌜v_llbc = .borrowShr ℓ_w ∧ F.get? [] ℓ = some q⌝ ∗
              (⌜ℓ_w = L ℓ⌝ ∨
                ∃ (p_thin p_wide : MrPlace) (N : Nat),
                  (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
                  ⌜p_thin.ptr.metadata = none ∧
                    p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                    p_wide.aligned = p_thin.aligned ∧
                    (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                    (∃ vs, e.valLlbc = .array vs ∧ vs.length = N)⌝) ∗
              e.tokOf γt q (L ℓ))
          else
            iprop(∃ q : Qp, ⌜v_llbc = .borrowShr (L ℓ) ∧ F.get? [] ℓ = some q⌝ ∗ e.tokOf γt q (L ℓ))
        | none => iprop(⌜False⌝)
      | _ => iprop(⌜False⌝)
    | .borrowRes ℓ tb =>
      match τ with
      | .pattern base _ =>
        ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F (.borrowRes ℓ tb) base v_llbc
      | .ref _ innerTy .Mut =>
        match S.get? (L ℓ) with
        | some e =>
          if isUnsizedTarget env innerTy then
            iprop(∃ (ℓ_w : LLBC.Loan) (q : Qp),
              ⌜v_llbc = .borrowRes ℓ_w ∧ F.get? [] ℓ = some q⌝ ∗
              (⌜ℓ_w = L ℓ ∧ (∀ vs, e.valLlbc ≠ .array vs)⌝ ∨
                ∃ (p_thin p_wide : MrPlace) (N : Nat),
                  (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
                  ⌜p_thin.ptr.metadata = none ∧
                    p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                    p_wide.aligned = p_thin.aligned ∧
                    (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                    (∃ vs, e.valLlbc = .array vs ∧ vs.length = N)⌝) ∗
              e.tokOf γt q (L ℓ))
          else
            iprop(∃ q : Qp, ⌜v_llbc = .borrowRes (L ℓ) ∧ F.get? [] ℓ = some q⌝ ∗ e.tokOf γt q (L ℓ))
        | none => iprop(⌜False⌝)
      | _ => iprop(⌜False⌝)
    | .borrowFake tb =>
      match τ with
      | .pattern base _ =>
        ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F (.borrowFake tb) base v_llbc
      | .ref _ _ _ =>
        iprop(∃ (ℓ_f : LLBC.Loan) (p_f : MrPlace), ⌜v_llbc = .borrowShr ℓ_f⌝ ∗ (ℓ_f ↦addr p_f))
      | _ => iprop(⌜False⌝)
  termination_by (if allowSymB then 2 else 0, sizeOf v_sym, sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.left; simp [_hallow]; done)
      | (cases allowSymB; (· apply Prod.Lex.right; apply Prod.Lex.left; omega); (· simp at _hna))
      | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)

  /-- List-level companion for `ownValLoanFracCore`, shifting `BorShrFracMap` by field index `k`. -/
  noncomputable def ownValLoanFracListCore (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (allowSymB : Bool) (F : BorShrFracMap) (k : Nat) :
      List SymVal → List SymTy → List LLBCVal → IProp GF
    | [], [], [] => iprop(emp)
    | f :: fs, t :: ts, v :: vs =>
      iprop(ownValLoanFracCore env L Γ Γ_symB S γt allowSymB (F.atIdx k) f t v ∗
        ownValLoanFracListCore env L Γ Γ_symB S γt allowSymB F (k + 1) fs ts vs)
    | _, _, _ => iprop(⌜False⌝)
  termination_by fs ts _ => (if allowSymB then 2 else 0, sizeOf fs, sizeOf ts, 1)
  decreasing_by
    all_goals simp_wf
    all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  /-- Inner shared-borrow snapshot ownership (`[P1-1]`): directly owns `e.inner` inside
      `OwnValLoanFrac (.symB σ _)` with `allowSymB = false` (`v_in.hasNoSymB = true`). -/
  noncomputable def ownSymBInnerCore (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy) : IProp GF :=
    match snap with
    | .none => iprop(emp)
    | .shr v_in F_in sub _ _ _ =>
      match ovsStripPatternsCore τ with
      | .ref _ innerTy .Shared =>
        iprop(∃ u_in : LLBCVal,
          ownValLoanFracCore env L Γ Γ_symB S γt false F_in v_in innerTy u_in ∗
          ownSymBInnerCore env L Γ Γ_symB S γt sub v_in innerTy)
      | _ => iprop(emp)
    | .fields ss =>
      match v_sym, ovsStripPatternsCore τ with
      | .box inner, .box innerTy =>
        match ss with
        | [s] => ownSymBInnerCore env L Γ Γ_symB S γt s inner innerTy
        | _ => iprop(⌜False⌝)
      | .borrowMut _ inner, .ref _ innerTy .Mut =>
        match ss with
        | [s] => ownSymBInnerCore env L Γ Γ_symB S γt s inner innerTy
        | _ => iprop(⌜False⌝)
      | .tuple fs, .tuple τs =>
        if ss.length == fs.length && fs.length == τs.length then
          ownSymBInnerListCore env L Γ Γ_symB S γt ss fs τs
        else iprop(⌜False⌝)
      | .tuple fs, .adt id rs ts cs trs =>
        match structFieldSymTys? env.krate id rs ts cs trs with
        | some fTys =>
          if ss.length == fs.length && fs.length == fTys.length then
            ownSymBInnerListCore env L Γ Γ_symB S γt ss fs fTys
          else iprop(⌜False⌝)
        | none => iprop(emp)
      | .variant tyId vid disc fs, .adt tyId' rs ts cs trs =>
        if tyId == tyId' then
          match enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
          | some vTys =>
            if ss.length == fs.length && fs.length == vTys.length then
              ownSymBInnerListCore env L Γ Γ_symB S γt ss fs vTys
            else iprop(⌜False⌝)
          | none => iprop(emp)
        else iprop(emp)
      | .array _ es, .array elemTy' _ =>
        if ss.length == es.length then
          ownSymBInnerListCore env L Γ Γ_symB S γt ss es (List.replicate es.length elemTy')
        else iprop(⌜False⌝)
      | .slice _ es, .slice elemTy' | .slice _ es, .array elemTy' _ =>
        if ss.length == es.length then
          ownSymBInnerListCore env L Γ Γ_symB S γt ss es (List.replicate es.length elemTy')
        else iprop(⌜False⌝)
      | _, _ => iprop(emp)
  termination_by (1, sizeOf snap, sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  noncomputable def ownSymBInnerListCore (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) : List SymBInnerSnap → List SymVal → List SymTy → IProp GF
    | [], [], [] => iprop(emp)
    | s :: ss, f :: fs, t :: ts =>
      iprop(ownSymBInnerCore env L Γ Γ_symB S γt s f t ∗
        ownSymBInnerListCore env L Γ Γ_symB S γt ss fs ts)
    | _, _, _ => iprop(⌜False⌝)
  termination_by ss => (1, sizeOf ss, 0, 1)
  decreasing_by
    all_goals simp_wf
    all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)
end

theorem hasNoSymB_list_mem {fs : List SymVal}
    (h : (!(fs.attach.any fun ⟨f, _⟩ => !f.hasNoSymB)) = true) :
    ∀ f ∈ fs, f.hasNoSymB = true := by
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_attach, Bool.not_eq_false,
    true_implies] at h
  intro f hf
  exact h ⟨f, hf⟩

private theorem containsSymB_false_of_hasNoSymB :
    ∀ (v : SymVal) (_ : v.hasNoSymB = true) (σ : SymId), v.containsSymB σ = false
  | .symB _ _, h, _ => by simp [SymVal.hasNoSymB] at h
  | .borrowMut _ inner, h, σ => by
    simpa [SymVal.containsSymB] using
      containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .loanShr _ inner, h, σ => by
    simpa [SymVal.containsSymB] using
      containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .box inner, h, σ => by
    simpa [SymVal.containsSymB] using
      containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .tuple fs, h, σ | .variant _ _ _ fs, h, σ | .array _ fs, h, σ | .slice _ fs, h, σ => by
    have hmem := hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using h)
    simp only [SymVal.containsSymB, List.any_eq_false, List.mem_attach, true_implies]
    intro ⟨f, hf⟩
    rw [containsSymB_false_of_hasNoSymB f (hmem f hf) σ]; decide
  | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _
  | .boxDerefPtr _ _, _, _ | .bot _, _, _ | .loanMut _ _, _, _
  | .borrowShr _ _, _, _ | .borrowRes _ _, _, _ | .borrowFake _, _, _
  | .sym _ _, _, _ | .ignored _, _, _ => by simp [SymVal.containsSymB]
termination_by v => sizeOf v

private theorem containsBorrowMut_list_false {fs : List SymVal}
    (h : ∀ ℓ, (fs.attach.any fun ⟨f, _⟩ => f.containsBorrowMut ℓ) = false) :
    ∀ f ∈ fs, ∀ ℓ, f.containsBorrowMut ℓ = false := fun f hf ℓ =>
  Bool.eq_false_iff.mpr ((List.any_eq_false.mp (h ℓ)) ⟨f, hf⟩ (List.mem_attach _ _))

private theorem ownValLoanFracCore_leaf_allowSymB_eq (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (b₁ b₂ : Bool) (F : BorShrFracMap) (v_sym : SymVal)
    (hleaf : match v_sym with
      | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _
      | .borrowShr _ _ | .borrowRes _ _ | .borrowFake _ => True
      | _ => False) :
    ∀ (τ : SymTy) (v_llbc : LLBCVal),
      ownValLoanFracCore env L Γ Γ_symB S γt b₁ F v_sym τ v_llbc =
        ownValLoanFracCore env L Γ Γ_symB S γt b₂ F v_sym τ v_llbc
  | .pattern base _, v_llbc => by
    have ih := ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt b₁ b₂ F v_sym hleaf base v_llbc
    cases v_sym <;> dsimp only at hleaf <;> first | exact False.elim hleaf |
      ((conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); exact ih)
  | .scalar s, _ => by
    cases s <;> cases v_sym <;> dsimp only at hleaf <;> first | exact False.elim hleaf |
      ((conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]))
  | .ref _ _ k, _ => by
    cases k <;> cases v_sym <;> dsimp only at hleaf <;> first | exact False.elim hleaf |
      ((conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]))
  | .tuple _, _ | .array _ _, _ | .slice _, _ | .adt _ _ _ _ _, _ | .box _, _
  | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _
  | .traitType _ _, _ | .never, _ => by
    cases v_sym <;> dsimp only at hleaf <;> first | exact False.elim hleaf |
      ((conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]))

mutual
  private theorem ownValLoanFracCore_true_to_false (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        v_sym.hasNoSymB = true →
        ownValLoanFracCore env L Γ Γ_symB S γt true F v_sym τ v_llbc ⊢@{IProp GF}
          ownValLoanFracCore env L Γ Γ_symB S γt false F v_sym τ v_llbc
    | _, .bot _, _, _, _ | _, .loanMut _ _, _, _, _ | _, .ignored _, _, _, _
    | _, .sym _ _, _, _, _ => by rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _, .symB _ _, _, _, hno => by simp [SymVal.hasNoSymB] at hno
    | F, .loanShr ℓ snap, τ, v_llbc, hno => by
      have hno' : snap.hasNoSymB = true := by simpa [SymVal.hasNoSymB] using hno
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases S.get? (L ℓ) <;> dsimp only
      · iintro ⟨%u_snap, H1, H2⟩; iexists u_snap; isplitl [H1]; (· iexact H1)
        iapply (ownValLoanFracCore_true_to_false env L Γ Γ_symB S γt F.atInner snap τ u_snap hno') $$ H2
      · rename_i e; cases e.ownsSnap
        · exact BI.sep_mono .rfl (ownValLoanFracCore_true_to_false env L Γ Γ_symB S γt F.atInner snap τ e.valLlbc hno')
        · exact .rfl
    | F, .bool b, τ, v_llbc, _ => by rw [ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt true false F (.bool b) trivial τ v_llbc]
    | F, .int it n, τ, v_llbc, _ => by rw [ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt true false F (.int it n) trivial τ v_llbc]
    | F, .char c, τ, v_llbc, _ => by rw [ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt true false F (.char c) trivial τ v_llbc]
    | F, .fnDef fp, τ, v_llbc, _ => by rw [ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt true false F (.fnDef fp) trivial τ v_llbc]
    | F, .boxDerefPtr bp it, τ, v_llbc, _ => by rw [ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt true false F (.boxDerefPtr bp it) trivial τ v_llbc]
    | F, .borrowShr ℓ tb, τ, v_llbc, _ => by rw [ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt true false F (.borrowShr ℓ tb) trivial τ v_llbc]
    | F, .borrowRes ℓ tb, τ, v_llbc, _ => by rw [ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt true false F (.borrowRes ℓ tb) trivial τ v_llbc]
    | F, .borrowFake tb, τ, v_llbc, _ => by rw [ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt true false F (.borrowFake tb) trivial τ v_llbc]
    | F, .tuple fs, τ, v_llbc, hno => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_true_to_false env L Γ Γ_symB S γt F (.tuple fs) base v_llbc hno
      | tuple τs =>
        cases v_llbc with
        | tuple vs => dsimp only; split; (· exact ownValLoanFracListCore_true_to_false env L Γ Γ_symB S γt F 0 fs τs vs (hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hno))); exact .rfl
        | _ => exact .rfl
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with
          | none => exact .rfl
          | some fTys => dsimp only; split; (· exact ownValLoanFracListCore_true_to_false env L Γ Γ_symB S γt F 0 fs fTys vs (hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hno))); exact .rfl
        | _ => exact .rfl
      | _ => exact .rfl
    | F, .variant tyId vid disc fs, τ, v_llbc, hno => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_true_to_false env L Γ Γ_symB S γt F (.variant tyId vid disc fs) base v_llbc hno
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          dsimp only; split
          · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
            | none => exact .rfl
            | some vTys => dsimp only; split; (· exact ownValLoanFracListCore_true_to_false env L Γ Γ_symB S γt F 0 fs vTys vs (hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hno))); exact .rfl
          · exact .rfl
        | _ => exact .rfl
      | _ => exact .rfl
    | F, .array elemTy es, τ, v_llbc, hno => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_true_to_false env L Γ Γ_symB S γt F (.array elemTy es) base v_llbc hno
      | array elemTy' _ =>
        cases v_llbc with
        | array vs => dsimp only; split; (· exact ownValLoanFracListCore_true_to_false env L Γ Γ_symB S γt F 0 es _ vs (hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hno))); exact .rfl
        | _ => exact .rfl
      | _ => exact .rfl
    | F, .slice elemTy es, τ, v_llbc, hno => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_true_to_false env L Γ Γ_symB S γt F (.slice elemTy es) base v_llbc hno
      | slice elemTy' =>
        cases v_llbc with
        | slice vs => dsimp only; split; (· exact ownValLoanFracListCore_true_to_false env L Γ Γ_symB S γt F 0 es _ vs (hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hno))); exact .rfl
        | _ => exact .rfl
      | array elemTy' _ =>
        cases v_llbc with
        | array vs => dsimp only; split; (· exact ownValLoanFracListCore_true_to_false env L Γ Γ_symB S γt F 0 es _ vs (hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hno))); exact .rfl
        | _ => exact .rfl
      | _ => exact .rfl
    | F, .box inner, τ, v_llbc, hno => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_true_to_false env L Γ Γ_symB S γt F (.box inner) base v_llbc hno
      | box innerTy =>
        cases v_llbc with
        | box _ inner_v => exact ownValLoanFracCore_true_to_false env L Γ Γ_symB S γt F.atInner inner innerTy inner_v (by simpa [SymVal.hasNoSymB] using hno)
        | _ => exact .rfl
      | _ => exact .rfl
    | F, .borrowMut ℓ inner, τ, v_llbc, hno => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_true_to_false env L Γ Γ_symB S γt F (.borrowMut ℓ inner) base v_llbc hno
      | ref _ innerTy k =>
        cases k with
        | Shared => exact .rfl
        | Mut =>
          have hno' : inner.hasNoSymB = true := by simpa [SymVal.hasNoSymB] using hno
          dsimp only; split
          · cases env.resolveSem? innerTy with
            | none => exact .rfl
            | some I =>
              dsimp only; iintro ⟨%ℓ_w, %p', %v_in, H1, H2, H3, H4, H5⟩
              iexists ℓ_w, p', v_in; iframe H1 H2 H3 H4
              iapply (ownValLoanFracCore_true_to_false env L Γ Γ_symB S γt F.atInner inner innerTy v_in hno') $$ H5
          · cases v_llbc with
            | borrowMut _ v_in =>
              exact BI.sep_mono .rfl (ownValLoanFracCore_true_to_false env L Γ Γ_symB S γt F.atInner inner innerTy v_in hno')
            | borrowRes _ => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceDIte]; iintro %hf; cases hf
            | _ => exact .rfl
      | _ => exact .rfl
  termination_by _ v_sym τ _ => (sizeOf v_sym, sizeOf τ, 0)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem ownValLoanFracListCore_true_to_false (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.hasNoSymB = true) →
        ownValLoanFracListCore env L Γ Γ_symB S γt true F k fs τs vs ⊢@{IProp GF}
          ownValLoanFracListCore env L Γ Γ_symB S γt false F k fs τs vs
    | _, _, [], [], [], _ => by rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
    | F, k, f :: fs, t :: ts, v :: vs, hno => by
      rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; dsimp only
      exact BI.sep_mono
        (ownValLoanFracCore_true_to_false env L Γ Γ_symB S γt (F.atIdx k) f t v (hno f (.head _)))
        (ownValLoanFracListCore_true_to_false env L Γ Γ_symB S γt F (k + 1) fs ts vs (fun g hg => hno g (.tail _ hg)))
    | _, _, [], _ :: _, _, _ | _, _, [], [], _ :: _, _
    | _, _, _ :: _, [], _, _ | _, _, _ :: _, _ :: _, [], _ => by
      rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
  termination_by _ _ fs τs _ => (sizeOf fs, sizeOf τs, 1)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

mutual
  theorem ownValLoanFracCore_allowSymB_irrel (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        v_sym.hasNoSymB = true →
        (∀ ℓ, v_sym.containsBorrowMut ℓ = false) →
        ownValLoanFracCore env L Γ Γ_symB S γt false F v_sym τ v_llbc =
          ownValLoanFracCore env L Γ Γ_symB S γt true F v_sym τ v_llbc
    | _, .bot _, _, _, _, _ | _, .loanMut _ _, _, _, _, _ | _, .ignored _, _, _, _, _
    | _, .sym _ _, _, _, _, _ => by rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _, .symB _ _, _, _, hno, _ => by simp [SymVal.hasNoSymB] at hno
    | F, .loanShr ℓ snap, τ, v_llbc, hno, hnb => by
      have hno' : snap.hasNoSymB = true := by simpa [SymVal.hasNoSymB] using hno
      have hnb' : ∀ ℓ', snap.containsBorrowMut ℓ' = false := fun ℓ' => by simpa [SymVal.containsBorrowMut] using hnb ℓ'
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases S.get? (L ℓ) <;> dsimp only
      · congr 1; funext u_snap
        rw [ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F.atInner snap τ u_snap hno' hnb']
      · rename_i e; cases e.ownsSnap
        · rw [ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F.atInner snap τ e.valLlbc hno' hnb']
        · rfl
    | F, .bool b, τ, v_llbc, _, _ => ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt false true F (.bool b) trivial τ v_llbc
    | F, .int it n, τ, v_llbc, _, _ => ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt false true F (.int it n) trivial τ v_llbc
    | F, .char c, τ, v_llbc, _, _ => ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt false true F (.char c) trivial τ v_llbc
    | F, .fnDef fp, τ, v_llbc, _, _ => ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt false true F (.fnDef fp) trivial τ v_llbc
    | F, .boxDerefPtr bp it, τ, v_llbc, _, _ => ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt false true F (.boxDerefPtr bp it) trivial τ v_llbc
    | F, .borrowShr ℓ tb, τ, v_llbc, _, _ => ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt false true F (.borrowShr ℓ tb) trivial τ v_llbc
    | F, .borrowRes ℓ tb, τ, v_llbc, _, _ => ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt false true F (.borrowRes ℓ tb) trivial τ v_llbc
    | F, .borrowFake tb, τ, v_llbc, _, _ => ownValLoanFracCore_leaf_allowSymB_eq env L Γ Γ_symB S γt false true F (.borrowFake tb) trivial τ v_llbc
    | F, .tuple fs, τ, v_llbc, hno, hnb => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F (.tuple fs) base v_llbc hno hnb
      | tuple τs =>
        cases v_llbc with
        | tuple vs =>
          dsimp only; split
          · exact ownValLoanFracListCore_allowSymB_irrel env L Γ Γ_symB S γt F 0 fs τs vs
              (hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hno))
              (containsBorrowMut_list_false (fun ℓ => by simpa [SymVal.containsBorrowMut] using hnb ℓ))
          · rfl
        | _ => rfl
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with
          | none => rfl
          | some fTys =>
            dsimp only; split
            · exact ownValLoanFracListCore_allowSymB_irrel env L Γ Γ_symB S γt F 0 fs fTys vs
                (hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hno))
                (containsBorrowMut_list_false (fun ℓ => by simpa [SymVal.containsBorrowMut] using hnb ℓ))
            · rfl
        | _ => rfl
      | _ => rfl
    | F, .variant tyId vid disc fs, τ, v_llbc, hno, hnb => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F (.variant tyId vid disc fs) base v_llbc hno hnb
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          dsimp only; split
          · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
            | none => rfl
            | some vTys =>
              dsimp only; split
              · exact ownValLoanFracListCore_allowSymB_irrel env L Γ Γ_symB S γt F 0 fs vTys vs
                  (hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hno))
                  (containsBorrowMut_list_false (fun ℓ => by simpa [SymVal.containsBorrowMut] using hnb ℓ))
              · rfl
          · rfl
        | _ => rfl
      | _ => rfl
    | F, .array elemTy es, τ, v_llbc, hno, hnb => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F (.array elemTy es) base v_llbc hno hnb
      | array elemTy' _ =>
        cases v_llbc with
        | array vs =>
          dsimp only; split
          · exact ownValLoanFracListCore_allowSymB_irrel env L Γ Γ_symB S γt F 0 es _ vs
              (hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hno))
              (containsBorrowMut_list_false (fun ℓ => by simpa [SymVal.containsBorrowMut] using hnb ℓ))
          · rfl
        | _ => rfl
      | _ => rfl
    | F, .slice elemTy es, τ, v_llbc, hno, hnb => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F (.slice elemTy es) base v_llbc hno hnb
      | slice elemTy' =>
        cases v_llbc with
        | slice vs =>
          dsimp only; split
          · exact ownValLoanFracListCore_allowSymB_irrel env L Γ Γ_symB S γt F 0 es _ vs
              (hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hno))
              (containsBorrowMut_list_false (fun ℓ => by simpa [SymVal.containsBorrowMut] using hnb ℓ))
          · rfl
        | _ => rfl
      | array elemTy' _ =>
        cases v_llbc with
        | array vs =>
          dsimp only; split
          · exact ownValLoanFracListCore_allowSymB_irrel env L Γ Γ_symB S γt F 0 es _ vs
              (hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hno))
              (containsBorrowMut_list_false (fun ℓ => by simpa [SymVal.containsBorrowMut] using hnb ℓ))
          · rfl
        | _ => rfl
      | _ => rfl
    | F, .box inner, τ, v_llbc, hno, hnb => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F (.box inner) base v_llbc hno hnb
      | box innerTy =>
        cases v_llbc with
        | box _ inner_v =>
          exact ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F.atInner inner innerTy inner_v
            (by simpa [SymVal.hasNoSymB] using hno) (fun ℓ => by simpa [SymVal.containsBorrowMut] using hnb ℓ)
        | _ => rfl
      | _ => rfl
    | _, .borrowMut ℓ _, _, _, _, hnb => by have := hnb ℓ; simp [SymVal.containsBorrowMut] at this
  termination_by _ v_sym τ _ => (sizeOf v_sym, sizeOf τ, 0)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  theorem ownValLoanFracListCore_allowSymB_irrel (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.hasNoSymB = true) →
        (∀ f ∈ fs, ∀ ℓ, f.containsBorrowMut ℓ = false) →
        ownValLoanFracListCore env L Γ Γ_symB S γt false F k fs τs vs =
          ownValLoanFracListCore env L Γ Γ_symB S γt true F k fs τs vs
    | _, _, [], [], [], _, _ => by rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
    | F, k, f :: fs, t :: ts, v :: vs, hno, hnb => by
      rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; dsimp only
      rw [ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt (F.atIdx k) f t v (hno f (.head _)) (hnb f (.head _)),
          ownValLoanFracListCore_allowSymB_irrel env L Γ Γ_symB S γt F (k + 1) fs ts vs
            (fun g hg => hno g (.tail _ hg)) (fun g hg => hnb g (.tail _ hg))]
    | _, _, [], _ :: _, _, _, _ | _, _, [], [], _ :: _, _, _
    | _, _, _ :: _, [], _, _, _ | _, _, _ :: _, _ :: _, [], _, _ => by
      rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
  termination_by _ _ fs τs _ => (sizeOf fs, sizeOf τs, 1)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

/-- **Sealed Value-Level Logical Relation (`OwnValLoanFrac`)**:
    Relates symbolic value `v_sym : SymVal` of type `τ : SymTy` to Layer-3 `v_llbc : LLBCVal`
    under `(env, L, Γ, Γ_symB, S, γt, F)`. Marked `@[irreducible]` to prevent `whnf` timeouts;
    unfold exclusively via `OwnValLoanFrac_*_iff`. -/
@[irreducible] noncomputable def OwnValLoanFrac (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap)
    (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal) : IProp GF :=
  ownValLoanFracCore env L Γ Γ_symB S γt true F v_sym τ v_llbc

/-- **Sealed List-Level Companion (`OwnValLoanFracList`)** for tuple/struct/enum/array/slice
    elements indexed starting at field position `k`. -/
@[irreducible] noncomputable def OwnValLoanFracList (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (k : Nat)
    (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal) : IProp GF :=
  ownValLoanFracListCore env L Γ Γ_symB S γt true F k fs τs vs

/-- **Sealed Inner Snapshot Ownership (`OwnSymBInner`)** for `SymBValEntry.inner : SymBInnerSnap` (`[P1-1]`). -/
@[irreducible] noncomputable def OwnSymBInner (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy) : IProp GF :=
  ownSymBInnerCore env L Γ Γ_symB S γt snap v_sym τ

/-- **Sealed List-Level Companion (`OwnSymBInnerList`)** for `.fields` child snapshots. -/
@[irreducible] noncomputable def OwnSymBInnerList (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (snaps : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy) : IProp GF :=
  ownSymBInnerListCore env L Γ Γ_symB S γt snaps fs τs

section OwnValLoanFracUnfoldings

variable (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
  (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
  (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)

theorem OwnValLoanFracList_nil_iff (k : Nat) :
    OwnValLoanFracList env L Γ Γ_symB S γt F k [] [] [] ⊣⊢@{IProp GF} emp := by
  unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def]; exact .rfl

theorem OwnValLoanFracList_cons_iff (k : Nat) (f : SymVal) (fs : List SymVal)
    (t : SymTy) (ts : List SymTy) (v : LLBCVal) (vs : List LLBCVal) :
    OwnValLoanFracList env L Γ Γ_symB S γt F k (f :: fs) (t :: ts) (v :: vs) ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx k) f t v ∗
        OwnValLoanFracList env L Γ Γ_symB S γt F (k + 1) fs ts vs := by
  unfold OwnValLoanFracList OwnValLoanFrac
  conv => lhs; rw [ownValLoanFracListCore.eq_def]
  exact .rfl

theorem OwnValLoanFracList_mismatch_len_false (k : Nat)
    (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal)
    (hne : ¬ (fs.length = τs.length ∧ vs.length = fs.length)) :
    OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs ⊣⊢@{IProp GF} ⌜False⌝ := by
  induction fs generalizing τs vs k with
  | nil =>
    cases τs <;> cases vs
    · exfalso; exact hne ⟨rfl, rfl⟩
    all_goals (unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def]; exact .rfl)
  | cons f fs ih =>
    cases τs with
    | nil => unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def]; exact .rfl
    | cons t ts =>
      cases vs with
      | nil => unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def]; exact .rfl
      | cons v vs =>
        have hne' : ¬ (fs.length = ts.length ∧ vs.length = fs.length) := by
          intro h; exact hne ⟨by simp [h.1], by simp [h.2]⟩
        refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs t ts v vs).trans ?_
        have htl := ih (k + 1) ts vs hne'
        isplit
        · iintro ⟨_, Ht⟩; iapply htl.mp; iexact Ht
        · iintro %hf; cases hf

theorem OwnValLoanFrac_bot_iff (τ_b τ : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.bot τ_b) τ v_llbc ⊣⊢@{IProp GF} ⌜v_llbc = .bot⌝ := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact .rfl

theorem OwnValLoanFrac_loanMut_iff (ℓ : LLBC.Loan) (τ_b τ : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.loanMut ℓ τ_b) τ v_llbc ⊣⊢@{IProp GF} ⌜v_llbc = .loanMut (L ℓ)⌝ := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact .rfl

theorem OwnValLoanFrac_ignored_iff (τ_b τ : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.ignored τ_b) τ v_llbc ⊣⊢@{IProp GF} emp := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact .rfl

theorem OwnValLoanFrac_sym_of_resolve_iff (σ : SymId) (τ_b τ : SymTy) (v_llbc : LLBCVal)
    {H_τ : HiTyRel T GF Eff pc} (hres : env.resolve? τ = some H_τ) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ τ_b) τ v_llbc ⊣⊢@{IProp GF}
      ∃ a : H_τ.HiTy, ⌜Γ.Binds σ H_τ a⌝ ∗ H_τ.ownRel γt a v_llbc := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hres]

theorem OwnValLoanFrac_sym_iff (σ : SymId) (τ_b τ : SymTy) (v_llbc : LLBCVal)
    {H_τ : HiTyRel T GF Eff pc} (a : H_τ.HiTy)
    (hres : env.resolve? τ = some H_τ) (hb : Γ.Binds σ H_τ a) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ τ_b) τ v_llbc ⊣⊢@{IProp GF}
      H_τ.ownRel γt a v_llbc := by
  refine (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt F σ τ_b τ v_llbc hres).trans ?_
  isplit
  · iintro ⟨%a', %hb', Hown⟩
    have heq := SymValTypedEnv.Binds.inj hb' hb
    subst heq; iexact Hown
  · iintro Hown
    iexists a; isplitr; · ipureintro; exact hb
    iexact Hown

theorem OwnValLoanFrac_to_core_false (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hno : v_sym.hasNoSymB = true) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      ownValLoanFracCore env L Γ Γ_symB S γt false F v_sym τ v_llbc := by
  unfold OwnValLoanFrac
  exact ownValLoanFracCore_true_to_false env L Γ Γ_symB S γt F v_sym τ v_llbc hno

theorem ownValLoanFracCore_false_iff_of_noBorrowMut (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hno : v_sym.hasNoSymB = true) (hnb : ∀ ℓ, v_sym.containsBorrowMut ℓ = false) :
    ownValLoanFracCore env L Γ Γ_symB S γt false F v_sym τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc := by
  unfold OwnValLoanFrac
  rw [ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt F v_sym τ v_llbc hno hnb]
  exact .rfl

theorem OwnSymBInner_none_iff (v_sym : SymVal) (τ : SymTy) :
    OwnSymBInner env L Γ Γ_symB S γt .none v_sym τ ⊣⊢@{IProp GF} emp := by
  unfold OwnSymBInner; rw [ownSymBInnerCore.eq_def]; exact .rfl

theorem OwnSymBInner_shr_iff (v_in : SymVal) (F_in : BorShrFracMap) (sub : SymBInnerSnap)
    (hns hnl hcm) (v_sym : SymVal) (ρ : RegionVar) (innerTy : SymTy) :
    OwnSymBInner env L Γ Γ_symB S γt (.shr v_in F_in sub hns hnl hcm) v_sym (.ref ρ innerTy .Shared) ⊣⊢@{IProp GF}
      ∃ u_in : LLBCVal,
        ownValLoanFracCore env L Γ Γ_symB S γt false F_in v_in innerTy u_in ∗
        OwnSymBInner env L Γ Γ_symB S γt sub v_in innerTy := by
  unfold OwnSymBInner
  conv => lhs; rw [ownSymBInnerCore.eq_def]
  simp only [ovsStripPatternsCore]
  exact .rfl

theorem OwnSymBInner_shr_of_strip_iff (v_in : SymVal) (F_in : BorShrFracMap) (sub : SymBInnerSnap)
    (hns hnl hcm) (v_sym : SymVal) {τ : SymTy} {ρ : RegionVar} {innerTy : SymTy}
    (hstrip : ovsStripPatternsCore τ = .ref ρ innerTy .Shared) :
    OwnSymBInner env L Γ Γ_symB S γt (.shr v_in F_in sub hns hnl hcm) v_sym τ ⊣⊢@{IProp GF}
      ∃ u_in : LLBCVal,
        ownValLoanFracCore env L Γ Γ_symB S γt false F_in v_in innerTy u_in ∗
        OwnSymBInner env L Γ Γ_symB S γt sub v_in innerTy := by
  unfold OwnSymBInner
  conv => lhs; rw [ownSymBInnerCore.eq_def]
  simp only [hstrip]
  exact .rfl

theorem OwnSymBInnerList_nil_iff :
    OwnSymBInnerList env L Γ Γ_symB S γt [] [] [] ⊣⊢@{IProp GF} emp := by
  unfold OwnSymBInnerList; rw [ownSymBInnerListCore.eq_def]; exact .rfl

theorem OwnSymBInnerList_cons_iff (s : SymBInnerSnap) (ss : List SymBInnerSnap)
    (f : SymVal) (fs : List SymVal) (t : SymTy) (ts : List SymTy) :
    OwnSymBInnerList env L Γ Γ_symB S γt (s :: ss) (f :: fs) (t :: ts) ⊣⊢@{IProp GF}
      OwnSymBInner env L Γ Γ_symB S γt s f t ∗
        OwnSymBInnerList env L Γ Γ_symB S γt ss fs ts := by
  unfold OwnSymBInnerList OwnSymBInner
  conv => lhs; rw [ownSymBInnerListCore.eq_def]
  exact .rfl

theorem OwnSymBInner_fields_box_iff (s : SymBInnerSnap) (inner : SymVal) (innerTy : SymTy) :
    OwnSymBInner env L Γ Γ_symB S γt (.fields [s]) (.box inner) (.box innerTy) ⊣⊢@{IProp GF}
      OwnSymBInner env L Γ Γ_symB S γt s inner innerTy := by
  unfold OwnSymBInner
  conv => lhs; rw [ownSymBInnerCore.eq_def]
  exact .rfl

theorem OwnSymBInner_fields_tuple_iff (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy) :
    OwnSymBInner env L Γ Γ_symB S γt (.fields ss) (.tuple fs) (.tuple τs) ⊣⊢@{IProp GF}
      ⌜ss.length = fs.length ∧ fs.length = τs.length⌝ ∗ OwnSymBInnerList env L Γ Γ_symB S γt ss fs τs := by
  unfold OwnSymBInner OwnSymBInnerList; conv => lhs; rw [ownSymBInnerCore.eq_def]
  dsimp only [ovsStripPatternsCore]
  by_cases h : (ss.length == fs.length && fs.length == τs.length) = true
  · simp only [h, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h
    isplit; (· iintro H; isplitr; · { ipureintro; exact h }; iexact H); (· iintro ⟨_, H⟩; iexact H)
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
    isplit; (· iintro %hf'; cases hf'); (· iintro ⟨%h', _⟩; exfalso; apply h; simp [h'])

theorem OwnSymBInner_fields_struct_iff (ss : List SymBInnerSnap) (fs : List SymVal)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int)
    (trs : List SymTraitRef) {fTys : List SymTy}
    (hstruct : structFieldSymTys? env.krate id rs ts cs trs = some fTys) :
    OwnSymBInner env L Γ Γ_symB S γt (.fields ss) (.tuple fs) (.adt id rs ts cs trs) ⊣⊢@{IProp GF}
      ⌜ss.length = fs.length ∧ fs.length = fTys.length⌝ ∗ OwnSymBInnerList env L Γ Γ_symB S γt ss fs fTys := by
  unfold OwnSymBInner OwnSymBInnerList; conv => lhs; rw [ownSymBInnerCore.eq_def]
  simp only [ovsStripPatternsCore, hstruct]
  by_cases h : (ss.length == fs.length && fs.length == fTys.length) = true
  · simp only [h, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h
    isplit; (· iintro H; isplitr; · { ipureintro; exact h }; iexact H); (· iintro ⟨_, H⟩; iexact H)
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
    isplit; (· iintro %hf'; cases hf'); (· iintro ⟨%h', _⟩; exfalso; apply h; simp [h'])

theorem OwnSymBInner_pattern_iff (snap : SymBInnerSnap) (v_sym : SymVal) (base : SymTy) (pat : TypePattern) :
    OwnSymBInner env L Γ Γ_symB S γt snap v_sym (.pattern base pat) ⊣⊢@{IProp GF}
      OwnSymBInner env L Γ Γ_symB S γt snap v_sym base := by
  cases snap <;>
  · unfold OwnSymBInner; (conv => lhs; rw [ownSymBInnerCore.eq_def]); (conv => rhs; rw [ownSymBInnerCore.eq_def])
    simp only [ovsStripPatternsCore]; exact .rfl

theorem OwnSymBInner_fields_borrowMut_iff (s : SymBInnerSnap) (ℓ : LLBC.Loan) (inner : SymVal)
    (ρ : RegionVar) (innerTy : SymTy) :
    OwnSymBInner env L Γ Γ_symB S γt (.fields [s]) (.borrowMut ℓ inner) (.ref ρ innerTy .Mut) ⊣⊢@{IProp GF}
      OwnSymBInner env L Γ Γ_symB S γt s inner innerTy := by
  unfold OwnSymBInner; (conv => lhs; rw [ownSymBInnerCore.eq_def]); exact .rfl

theorem OwnSymBInner_fields_array_iff (ss : List SymBInnerSnap) (elemTy elemTy' : SymTy)
    (es : List SymVal) (len : Nat) :
    OwnSymBInner env L Γ Γ_symB S γt (.fields ss) (.array elemTy es) (.array elemTy' len) ⊣⊢@{IProp GF}
      ⌜ss.length = es.length⌝ ∗ OwnSymBInnerList env L Γ Γ_symB S γt ss es (List.replicate es.length elemTy') := by
  unfold OwnSymBInner OwnSymBInnerList; conv => lhs; rw [ownSymBInnerCore.eq_def]
  dsimp only [ovsStripPatternsCore]
  by_cases h : (ss.length == es.length) = true
  · simp only [h, ↓reduceIte]; simp only [beq_iff_eq] at h
    isplit; (· iintro H; isplitr; · { ipureintro; exact h }; iexact H); (· iintro ⟨_, H⟩; iexact H)
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
    isplit; (· iintro %hf'; cases hf'); (· iintro ⟨%h', _⟩; exfalso; apply h; simp [h'])

theorem OwnSymBInner_fields_slice_iff (ss : List SymBInnerSnap) (elemTy elemTy' : SymTy)
    (es : List SymVal) :
    OwnSymBInner env L Γ Γ_symB S γt (.fields ss) (.slice elemTy es) (.slice elemTy') ⊣⊢@{IProp GF}
      ⌜ss.length = es.length⌝ ∗ OwnSymBInnerList env L Γ Γ_symB S γt ss es (List.replicate es.length elemTy') := by
  unfold OwnSymBInner OwnSymBInnerList; conv => lhs; rw [ownSymBInnerCore.eq_def]
  dsimp only [ovsStripPatternsCore]
  by_cases h : (ss.length == es.length) = true
  · simp only [h, ↓reduceIte]; simp only [beq_iff_eq] at h
    isplit; (· iintro H; isplitr; · { ipureintro; exact h }; iexact H); (· iintro ⟨_, H⟩; iexact H)
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
    isplit; (· iintro %hf'; cases hf'); (· iintro ⟨%h', _⟩; exfalso; apply h; simp [h'])

theorem OwnSymBInner_fields_slice_at_array_iff (ss : List SymBInnerSnap) (elemTy elemTy' : SymTy)
    (es : List SymVal) (len : Nat) :
    OwnSymBInner env L Γ Γ_symB S γt (.fields ss) (.slice elemTy es) (.array elemTy' len) ⊣⊢@{IProp GF}
      ⌜ss.length = es.length⌝ ∗ OwnSymBInnerList env L Γ Γ_symB S γt ss es (List.replicate es.length elemTy') := by
  unfold OwnSymBInner OwnSymBInnerList; conv => lhs; rw [ownSymBInnerCore.eq_def]
  dsimp only [ovsStripPatternsCore]
  by_cases h : (ss.length == es.length) = true
  · simp only [h, ↓reduceIte]; simp only [beq_iff_eq] at h
    isplit; (· iintro H; isplitr; · { ipureintro; exact h }; iexact H); (· iintro ⟨_, H⟩; iexact H)
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
    isplit; (· iintro %hf'; cases hf'); (· iintro ⟨%h', _⟩; exfalso; apply h; simp [h'])

theorem OwnSymBInner_fields_variant_iff (ss : List SymBInnerSnap) (tyId : TypeDeclId)
    (vid : VariantId) (disc : Int) (fs : List SymVal) (rs : List RegionVar)
    (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) {vTys : List SymTy}
    (henum : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs = some vTys) :
    OwnSymBInner env L Γ Γ_symB S γt (.fields ss) (.variant tyId vid disc fs) (.adt tyId rs ts cs trs) ⊣⊢@{IProp GF}
      ⌜ss.length = fs.length ∧ fs.length = vTys.length⌝ ∗ OwnSymBInnerList env L Γ Γ_symB S γt ss fs vTys := by
  unfold OwnSymBInner OwnSymBInnerList; conv => lhs; rw [ownSymBInnerCore.eq_def]
  simp only [ovsStripPatternsCore, beq_self_eq_true, ↓reduceIte, henum]
  by_cases h : (ss.length == fs.length && fs.length == vTys.length) = true
  · simp only [h, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h
    isplit; (· iintro H; isplitr; · { ipureintro; exact h }; iexact H); (· iintro ⟨_, H⟩; iexact H)
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
    isplit; (· iintro %hf'; cases hf'); (· iintro ⟨%h', _⟩; exfalso; apply h; simp [h'])

theorem OwnValLoanFrac_symB_iff (σ : SymId) (τ_b τ : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ τ_b) τ v_llbc ⊣⊢@{IProp GF}
      ∃ e : SymBValEntry, ⌜Γ_symB.get? σ = some e⌝ ∗
        ownValLoanFracCore env L Γ Γ_symB S γt false e.fracMap e.valSym τ v_llbc ∗
        OwnSymBInner env L Γ Γ_symB S γt e.inner e.valSym e.origTy := by
  unfold OwnValLoanFrac OwnSymBInner; (conv => lhs; rw [ownValLoanFracCore.eq_def]); simp only [↓reduceDIte]
  cases hget : Γ_symB.get? σ with
  | none => dsimp only; isplit; (· iintro %hf; cases hf); (· iintro ⟨%_, %he, _⟩; cases he)
  | some e =>
    dsimp only; isplit
    · iintro ⟨H1, H2⟩; iexists e; isplitr; · { ipureintro; rfl }; iframe H1 H2
    · iintro ⟨%e', %he', H1, H2⟩; cases he'; iframe H1 H2

theorem OwnValLoanFrac_symB_of_get?_iff (σ : SymId) (τ_b τ : SymTy) (v_llbc : LLBCVal)
    {e : SymBValEntry} (hget : Γ_symB.get? σ = some e) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ τ_b) τ v_llbc ⊣⊢@{IProp GF}
      ownValLoanFracCore env L Γ Γ_symB S γt false e.fracMap e.valSym τ v_llbc ∗
        OwnSymBInner env L Γ Γ_symB S γt e.inner e.valSym e.origTy := by
  refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ τ_b τ v_llbc).trans ?_
  isplit
  · iintro ⟨%e', %he', H⟩; rw [hget] at he'; cases he'; iexact H
  · iintro H; iexists e; isplitr; · { ipureintro; exact hget }; iexact H

theorem OwnValLoanFrac_symB_of_get?_none_iff (σ : SymId) (τ_b τ : SymTy) (v_llbc : LLBCVal)
    {e : SymBValEntry} (hget : Γ_symB.get? σ = some e) (hnone : e.inner = .none) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ τ_b) τ v_llbc ⊣⊢@{IProp GF}
      ownValLoanFracCore env L Γ Γ_symB S γt false e.fracMap e.valSym τ v_llbc := by
  refine (OwnValLoanFrac_symB_of_get?_iff env L Γ Γ_symB S γt F σ τ_b τ v_llbc hget).trans ?_
  rw [hnone]
  refine (BI.sep_congr .rfl (OwnSymBInner_none_iff env L Γ Γ_symB S γt e.valSym e.origTy)).trans ?_
  exact BI.sep_emp

theorem OwnValLoanFrac_loanShr_pinned_iff (ℓ : LLBC.Loan) (snap : SymVal) (τ : SymTy)
    (v_llbc : LLBCVal) {e : ShrLoanPinEntry T GF Eff pc}
    (hp : S.get? (L ℓ) = some e) (hos : e.ownsSnap = true) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.loanShr ℓ snap) τ v_llbc ⊣⊢@{IProp GF}
      ⌜v_llbc = .loanShr (L ℓ) e.valLlbc⌝ := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hp, hos]

theorem OwnValLoanFrac_loanShr_compound_iff (ℓ : LLBC.Loan) (snap : SymVal) (τ : SymTy)
    (v_llbc : LLBCVal) {e : ShrLoanPinEntry T GF Eff pc}
    (hp : S.get? (L ℓ) = some e) (hos : e.ownsSnap = false) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.loanShr ℓ snap) τ v_llbc ⊣⊢@{IProp GF}
      ⌜v_llbc = .loanShr (L ℓ) e.valLlbc⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.atInner snap τ e.valLlbc := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hp, hos]

theorem OwnValLoanFrac_loanShr_unfolded_iff (ℓ : LLBC.Loan) (snap : SymVal) (τ : SymTy)
    (v_llbc : LLBCVal) (hp : S.get? (L ℓ) = none) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.loanShr ℓ snap) τ v_llbc ⊣⊢@{IProp GF}
      ∃ u_snap : LLBCVal, ⌜v_llbc = .loanShr (L ℓ) u_snap⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.atInner snap τ u_snap := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hp]

theorem OwnValLoanFrac_bool_iff (b : Bool) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.bool b) (.scalar .Bool) v_llbc ⊣⊢@{IProp GF}
      ⌜v_llbc = .bool b⌝ := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact .rfl

theorem OwnValLoanFrac_int_iff (it it' : IntegerTy) (n : Int) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.int it n) (.scalar (.Integer it')) v_llbc ⊣⊢@{IProp GF}
      ⌜it = it' ∧ v_llbc = .int n⌝ := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact .rfl

theorem OwnValLoanFrac_char_iff (c : Char) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.char c) (.scalar .Char) v_llbc ⊣⊢@{IProp GF}
      ⌜v_llbc = .char c.val⌝ := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact .rfl

theorem OwnValLoanFrac_fnDef_iff (fp fp' : FnPtr) (rs : List RegionVar) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.fnDef fp) (.fnDef fp' rs) v_llbc ⊣⊢@{IProp GF}
      ⌜v_llbc = .fnDef⌝ := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact .rfl

theorem OwnValLoanFrac_boxDerefPtr_iff (p_box : SymPlace) (innerTy innerTy' : SymTy)
    (k : RefKind) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.boxDerefPtr p_box innerTy) (.rawPtr innerTy' k) v_llbc ⊣⊢@{IProp GF}
      ∃ p_heap : MrPlace,
        ⌜v_llbc = .rawPtr p_heap.ptr ∧ p_heap.aligned = true ∧
          innerTy.dagEqUpToErasedRegions innerTy' = true⌝ := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact .rfl

private theorem ite_beq_and_sep_iff {GF : BundledGFunctors} (a b c : Nat) (P : IProp GF) :
    (if (a == b && c == a) = true then P else iprop(⌜False⌝)) ⊣⊢@{IProp GF} ⌜a = b ∧ c = a⌝ ∗ P := by
  by_cases h : (a == b && c == a) = true
  · simp only [h, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h
    isplit
    · iintro HP; isplitr; · { ipureintro; exact h }; iexact HP
    · iintro ⟨_, HP⟩; iexact HP
  · have hf : (a == b && c == a) = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    isplit
    · iintro %hf'; cases hf'
    · iintro ⟨%h', _⟩; exfalso; apply h; simp [h']

private theorem ite_beq_sep_iff {GF : BundledGFunctors} (a b : Nat) (P : IProp GF) :
    (if (a == b) = true then P else iprop(⌜False⌝)) ⊣⊢@{IProp GF} ⌜a = b⌝ ∗ P := by
  by_cases h : (a == b) = true
  · simp only [h, ↓reduceIte]; simp only [beq_iff_eq] at h
    isplit
    · iintro HP; isplitr; · { ipureintro; exact h }; iexact HP
    · iintro ⟨_, HP⟩; iexact HP
  · have hf : (a == b) = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    isplit
    · iintro %hf'; cases hf'
    · iintro ⟨%h', _⟩; exfalso; apply h; simp [h']

theorem OwnValLoanFrac_tuple_iff (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.tuple fs) (.tuple τs) (.tuple vs) ⊣⊢@{IProp GF}
      ⌜fs.length = τs.length ∧ vs.length = fs.length⌝ ∗
        OwnValLoanFracList env L Γ Γ_symB S γt F 0 fs τs vs := by
  unfold OwnValLoanFrac OwnValLoanFracList; rw [ownValLoanFracCore.eq_def]
  exact ite_beq_and_sep_iff _ _ _ _

theorem OwnValLoanFrac_struct_iff (fs : List SymVal) (id : TypeDeclId) (rs : List RegionVar)
    (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) (vs : List LLBCVal)
    {fTys : List SymTy} (hstruct : structFieldSymTys? env.krate id rs ts cs trs = some fTys) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.tuple fs) (.adt id rs ts cs trs) (.tuple vs) ⊣⊢@{IProp GF}
      ⌜fs.length = fTys.length ∧ vs.length = fs.length⌝ ∗
        OwnValLoanFracList env L Γ Γ_symB S γt F 0 fs fTys vs := by
  unfold OwnValLoanFrac OwnValLoanFracList; rw [ownValLoanFracCore.eq_def]; simp only [hstruct]
  exact ite_beq_and_sep_iff _ _ _ _

theorem OwnValLoanFrac_variant_iff (tyId : TypeDeclId) (vid : VariantId) (disc : Int)
    (fs : List SymVal) (rs : List RegionVar) (ts : List SymTy) (cs : List Int)
    (trs : List SymTraitRef) (vs : List LLBCVal) {vTys : List SymTy}
    (henum : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs = some vTys) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.variant tyId vid disc fs) (.adt tyId rs ts cs trs)
        (.variant disc vs) ⊣⊢@{IProp GF}
      ⌜fs.length = vTys.length ∧ vs.length = fs.length⌝ ∗
        OwnValLoanFracList env L Γ Γ_symB S γt F 0 fs vTys vs := by
  unfold OwnValLoanFrac OwnValLoanFracList; rw [ownValLoanFracCore.eq_def]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, henum]
  exact ite_beq_and_sep_iff _ _ _ _

theorem OwnValLoanFrac_array_iff (elemTy elemTy' : SymTy) (es : List SymVal)
    (len : Nat) (vs : List LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.array elemTy es) (.array elemTy' len) (.array vs) ⊣⊢@{IProp GF}
      ⌜es.length = len ∧ vs.length = es.length⌝ ∗
        OwnValLoanFracList env L Γ Γ_symB S γt F 0 es (List.replicate es.length elemTy') vs := by
  unfold OwnValLoanFrac OwnValLoanFracList; rw [ownValLoanFracCore.eq_def]
  exact ite_beq_and_sep_iff _ _ _ _

theorem OwnValLoanFrac_slice_iff (elemTy elemTy' : SymTy) (es : List SymVal) (vs : List LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.slice elemTy es) (.slice elemTy') (.slice vs) ⊣⊢@{IProp GF}
      ⌜vs.length = es.length⌝ ∗
        OwnValLoanFracList env L Γ Γ_symB S γt F 0 es (List.replicate es.length elemTy') vs := by
  unfold OwnValLoanFrac OwnValLoanFracList; rw [ownValLoanFracCore.eq_def]
  exact ite_beq_sep_iff _ _ _

@[simp] theorem OwnValLoanFrac_slice_at_array_iff (elemTy elemTy' : SymTy) (es : List SymVal)
    (len : Nat) (vs : List LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.slice elemTy es) (.array elemTy' len) (.array vs) ⊣⊢@{IProp GF}
      ⌜es.length = len ∧ vs.length = es.length⌝ ∗
        OwnValLoanFracList env L Γ Γ_symB S γt F 0 es (List.replicate es.length elemTy') vs := by
  unfold OwnValLoanFrac OwnValLoanFracList; rw [ownValLoanFracCore.eq_def]
  exact ite_beq_and_sep_iff _ _ _ _

theorem OwnValLoanFrac_box_iff (inner : SymVal) (innerTy : SymTy)
    (p_heap : MrPlace) (inner_v : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.box inner) (.box innerTy) (.box p_heap inner_v) ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F.atInner inner innerTy inner_v := by
  unfold OwnValLoanFrac
  conv => lhs; rw [ownValLoanFracCore.eq_def]
  exact .rfl

theorem OwnValLoanFrac_box_bot_iff (innerTy innerTy' : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.box (.bot innerTy)) (.box innerTy') v_llbc ⊣⊢@{IProp GF}
      ∃ p_heap : MrPlace, ⌜v_llbc = .box p_heap .bot⌝ := by
  cases v_llbc with
  | box p_heap inner_v =>
    refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (.bot innerTy) innerTy' p_heap inner_v).trans ?_
    refine (OwnValLoanFrac_bot_iff env L Γ Γ_symB S γt F.atInner innerTy innerTy' inner_v).trans ?_
    isplit
    · iintro %h; subst h; iexists p_heap; ipureintro; rfl
    · iintro ⟨%p', %h⟩; cases h; ipureintro; rfl
  | _ =>
    unfold OwnValLoanFrac
    conv => lhs; rw [ownValLoanFracCore.eq_def]
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%p', %h⟩; cases h

theorem OwnValLoanFrac_borrowMut_sized_iff (ℓ : LLBC.Loan) (inner : SymVal)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    (hsized : isUnsizedTarget env innerTy = false) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ inner) (.ref ρ innerTy .Mut) v_llbc ⊣⊢@{IProp GF}
      ∃ v_in : LLBCVal, ⌜v_llbc = .borrowMut (L ℓ) v_in⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.atInner inner innerTy v_in := by
  unfold OwnValLoanFrac
  conv => lhs; rw [ownValLoanFracCore.eq_def]
  simp only [hsized, Bool.false_eq_true, Bool.not_true, ↓reduceIte, ↓reduceDIte]
  cases v_llbc with
  | borrowMut ℓ' v_in =>
    isplit
    · iintro ⟨%heq, H⟩; subst heq; iexists v_in; isplitr; · { ipureintro; rfl }; iexact H
    · iintro ⟨%v', %heq, H⟩; cases heq; isplitr; · { ipureintro; rfl }; iexact H
  | _ =>
    dsimp only
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%v', %heq, _⟩; cases heq

theorem OwnValLoanFrac_symB_borrowMut_borrowRes_iff (ℓ : LLBC.Loan) (inner : SymVal)
    (ρ : RegionVar) (innerTy : SymTy) (ℓ_r : LLBC.Loan)
    (hsized : isUnsizedTarget env innerTy = false)
    {I : SemTyInterp T GF pc} (hsem : env.resolveSem? innerTy = some I) :
    ownValLoanFracCore env L Γ Γ_symB S γt false F (.borrowMut ℓ inner)
        (.ref ρ innerTy .Mut) (.borrowRes ℓ_r) ⊣⊢@{IProp GF}
      ∃ (p' : MrPlace) (v_in : LLBCVal),
        ⌜ℓ_r = L ℓ⌝ ∗ (ℓ_r ↦addr p') ∗ I.ownPlace γt p' v_in ∗
        ownValLoanFracCore env L Γ Γ_symB S γt false F.atInner inner innerTy v_in := by
  conv => lhs; rw [ownValLoanFracCore.eq_def]
  simp only [hsized, Bool.false_eq_true, Bool.not_false, ↓reduceIte, ↓reduceDIte, hsem]
  exact .rfl

theorem OwnValLoanFrac_symB_borrowMut_borrowRes (ℓ : LLBC.Loan) (inner : SymVal)
    (ρ : RegionVar) (innerTy : SymTy) (p' : MrPlace) (v_in : LLBCVal)
    (hsized : isUnsizedTarget env innerTy = false)
    {I : SemTyInterp T GF pc} (hsem : env.resolveSem? innerTy = some I) :
    (L ℓ ↦addr p') ∗ I.ownPlace γt p' v_in ∗
      ownValLoanFracCore env L Γ Γ_symB S γt false F.atInner inner innerTy v_in ⊢@{IProp GF}
      ownValLoanFracCore env L Γ Γ_symB S γt false F (.borrowMut ℓ inner)
        (.ref ρ innerTy .Mut) (.borrowRes (L ℓ)) := by
  iintro ⟨#Haddr, Hpl, Hin⟩
  iapply (OwnValLoanFrac_symB_borrowMut_borrowRes_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy
    (L ℓ) hsized hsem).mpr
  iexists p', v_in
  isplitr; · ipureintro; rfl
  iframe Haddr Hpl Hin

theorem OwnValLoanFrac_borrowMut_unsized_iff (ℓ : LLBC.Loan) (inner : SymVal)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    {I : SemTyInterp T GF pc} (hsem : env.resolveSem? innerTy = some I)
    (hunsized : I.resolvedTy.pointee.layout.isSized = false) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ inner) (.ref ρ innerTy .Mut) v_llbc ⊣⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (p' : MrPlace) (v_in : LLBCVal),
        ⌜v_llbc = .borrowRes ℓ_w⌝ ∗ (ℓ_w ↦addr p') ∗
        (⌜ℓ_w = L ℓ⌝ ∨
          ∃ (p_thin : MrPlace) (N : Nat) (arrMiniTy : _root_.MiniRust.Ty)
              (id : AllocId) (off : Offset),
            (L ℓ ↦addr p_thin) ∗
            place_meta T p_thin arrMiniTy id off ∗
            ⌜p_thin.ptr.metadata = none ∧
              p'.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
              p'.aligned = p_thin.aligned ∧
              (match inner with | .slice _ es => es.length = N | _ => True) ∧
              (∀ elemMiniTy, I.resolvedTy.ty = .Slice elemMiniTy →
                arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝) ∗
        I.ownPlace γt p' v_in ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.atInner inner innerTy v_in := by
  have hflag : isUnsizedTarget env innerTy = true := by
    simp [isUnsizedTarget, hsem, hunsized]
  unfold OwnValLoanFrac
  conv => lhs; rw [ownValLoanFracCore.eq_def]
  simp only [hflag, ↓reduceIte, hsem]
  exact .rfl

theorem OwnValLoanFrac_borrowMut_unsized_of_native (ℓ : LLBC.Loan) (inner : SymVal)
    (ρ : RegionVar) (innerTy : SymTy) (p' : MrPlace) (v_in : LLBCVal)
    {I : SemTyInterp T GF pc} (hsem : env.resolveSem? innerTy = some I)
    (hunsized : I.resolvedTy.pointee.layout.isSized = false) :
    (L ℓ ↦addr p') ∗ I.ownPlace γt p' v_in ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F.atInner inner innerTy v_in ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ inner) (.ref ρ innerTy .Mut) (.borrowRes (L ℓ)) := by
  iintro ⟨#Haddr, Hpl, Hin⟩
  iapply (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy
    (.borrowRes (L ℓ)) hsem hunsized).mpr
  iexists (L ℓ), p', v_in
  isplitr; · ipureintro; rfl
  isplitr; · iexact Haddr
  isplitr; · ileft; ipureintro; rfl
  isplitl [Hpl]; · iexact Hpl
  iexact Hin

theorem OwnValLoanFrac_borrowMut_unsized_of_wide (ℓ ℓ_w : LLBC.Loan) (inner : SymVal)
    (ρ : RegionVar) (innerTy : SymTy) (p_thin p' : MrPlace) (N : Nat)
    (arrMiniTy : _root_.MiniRust.Ty) (id : AllocId) (off : Offset) (v_in : LLBCVal)
    {I : SemTyInterp T GF pc} (hsem : env.resolveSem? innerTy = some I)
    (hunsized : I.resolvedTy.pointee.layout.isSized = false)
    (hmeta : p_thin.ptr.metadata = none)
    (hwiden : p'.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))))
    (hal : p'.aligned = p_thin.aligned)
    (hlen : match inner with | .slice _ es => es.length = N | _ => True)
    (harrTy : ∀ elemMiniTy, I.resolvedTy.ty = .Slice elemMiniTy →
      arrMiniTy = .Array elemMiniTy (Int.ofNat N)) :
    (ℓ_w ↦addr p') ∗ (L ℓ ↦addr p_thin) ∗
      place_meta T p_thin arrMiniTy id off ∗
      I.ownPlace γt p' v_in ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F.atInner inner innerTy v_in ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ inner) (.ref ρ innerTy .Mut) (.borrowRes ℓ_w) := by
  iintro ⟨#Haddr_w, #Haddr_thin, #Hpm, Hpl, Hin⟩
  iapply (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy
    (.borrowRes ℓ_w) hsem hunsized).mpr
  iexists ℓ_w, p', v_in
  isplitr; · ipureintro; rfl
  isplitr; · iexact Haddr_w
  isplitr
  · iright; iexists p_thin, N, arrMiniTy, id, off
    isplitr; · iexact Haddr_thin
    isplitr; · iexact Hpm
    ipureintro; exact ⟨hmeta, hwiden, hal, hlen, harrTy⟩
  isplitl [Hpl]; · iexact Hpl
  iexact Hin

theorem OwnValLoanFrac_borrowShr_sized_pinned_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    (hsized : isUnsizedTarget env innerTy = false)
    {e : ShrLoanPinEntry T GF Eff pc} (hp : S.get? (L ℓ) = some e) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc ⊣⊢@{IProp GF}
      ∃ q : Qp, ⌜v_llbc = .borrowShr (L ℓ) ∧ F.get? [] ℓ = some q⌝ ∗ e.tokOf γt q (L ℓ) := by
  unfold OwnValLoanFrac
  conv => lhs; rw [ownValLoanFracCore.eq_def]
  simp only [hp, hsized, Bool.false_eq_true, ↓reduceIte]
  exact .rfl

theorem OwnValLoanFrac_borrowShr_sized_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    (hsized : isUnsizedTarget env innerTy = false)
    {q : Qp} {e : ShrLoanPinEntry T GF Eff pc}
    (hq : F.get? [] ℓ = some q) (hp : S.get? (L ℓ) = some e) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc ⊣⊢@{IProp GF}
      ⌜v_llbc = .borrowShr (L ℓ)⌝ ∗ e.tokOf γt q (L ℓ) := by
  refine (OwnValLoanFrac_borrowShr_sized_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc
    hsized hp).trans ?_
  isplit
  · iintro ⟨%q', %⟨hv, hq'⟩, Htok⟩
    rw [hq] at hq'; cases hq'
    isplitr; · ipureintro; exact hv
    iexact Htok
  · iintro ⟨%hv, Htok⟩
    iexists q
    isplitr; · ipureintro; exact ⟨hv, hq⟩
    iexact Htok

theorem OwnValLoanFrac_borrowShr_sized_hi_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    (hsized : isUnsizedTarget env innerTy = false)
    {H_inner : HiTyRel T GF Eff pc} {q : Qp} {a : H_inner.HiTy}
    {w : H_inner.ShrWit} {u : LLBCVal}
    (hq : F.get? [] ℓ = some q) (hp : S.Pins (L ℓ) H_inner a w u) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc ⊣⊢@{IProp GF}
      ⌜v_llbc = .borrowShr (L ℓ)⌝ ∗ hiLoanShrTok H_inner γt q (L ℓ) a w u := by
  simpa only [ShrLoanPinEntry.tokOf_hi_one] using
    OwnValLoanFrac_borrowShr_sized_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hsized hq hp

theorem OwnValLoanFrac_borrowShr_unsized_pinned_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    (hunsized : isUnsizedTarget env innerTy = true)
    {e : ShrLoanPinEntry T GF Eff pc} (hp : S.get? (L ℓ) = some e) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc ⊣⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (q : Qp),
        ⌜v_llbc = .borrowShr ℓ_w ∧ F.get? [] ℓ = some q⌝ ∗
        (⌜ℓ_w = L ℓ⌝ ∨
          ∃ (p_thin p_wide : MrPlace) (N : Nat),
            (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
            ⌜p_thin.ptr.metadata = none ∧
              p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
              p_wide.aligned = p_thin.aligned ∧
              (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
              (∃ vs, e.valLlbc = .array vs ∧ vs.length = N)⌝) ∗
        e.tokOf γt q (L ℓ) := by
  unfold OwnValLoanFrac
  conv => lhs; rw [ownValLoanFracCore.eq_def]
  simp only [hp, hunsized, ↓reduceIte]
  exact .rfl

theorem OwnValLoanFrac_borrowShr_unsized_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    (hunsized : isUnsizedTarget env innerTy = true)
    {q : Qp} {e : ShrLoanPinEntry T GF Eff pc}
    (hq : F.get? [] ℓ = some q) (hp : S.get? (L ℓ) = some e) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc ⊣⊢@{IProp GF}
      ∃ ℓ_w : LLBC.Loan, ⌜v_llbc = .borrowShr ℓ_w⌝ ∗
        (⌜ℓ_w = L ℓ⌝ ∨
          ∃ (p_thin p_wide : MrPlace) (N : Nat),
            (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
            ⌜p_thin.ptr.metadata = none ∧
              p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
              p_wide.aligned = p_thin.aligned ∧
              (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
              (∃ vs, e.valLlbc = .array vs ∧ vs.length = N)⌝) ∗
        e.tokOf γt q (L ℓ) := by
  refine (OwnValLoanFrac_borrowShr_unsized_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc
    hunsized hp).trans ?_
  isplit
  · iintro ⟨%ℓ_w, %q', %⟨hv, hq'⟩, Hdisj, Htok⟩; rw [hq] at hq'; cases hq'
    iexists ℓ_w; isplitr; (· ipureintro; exact hv); iframe Hdisj Htok
  · iintro ⟨%ℓ_w, %hv, Hdisj, Htok⟩
    iexists ℓ_w, q; isplitr; (· ipureintro; exact ⟨hv, hq⟩); iframe Hdisj Htok

theorem OwnValLoanFrac_borrowShr_pinned_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    {e : ShrLoanPinEntry T GF Eff pc} (hp : S.get? (L ℓ) = some e) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc ⊣⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (q : Qp),
        ⌜v_llbc = .borrowShr ℓ_w ∧ F.get? [] ℓ = some q⌝ ∗
        (⌜ℓ_w = L ℓ⌝ ∨
          ⌜isUnsizedTarget env innerTy = true⌝ ∗
            ∃ (p_thin p_wide : MrPlace) (N : Nat),
              (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
              ⌜p_thin.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p_thin.aligned ∧
                (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                (∃ vs, e.valLlbc = .array vs ∧ vs.length = N)⌝) ∗
        e.tokOf γt q (L ℓ) := by
  unfold OwnValLoanFrac; conv => lhs; rw [ownValLoanFracCore.eq_def]; simp only [hp]
  cases huns : isUnsizedTarget env innerTy
  · simp only [Bool.false_eq_true, ↓reduceIte]; isplit
    · iintro ⟨%q, %⟨hv, hq⟩, Htok⟩; iexists (L ℓ), q
      isplitr; (· ipureintro; exact ⟨hv, hq⟩); isplitr; (· ileft; ipureintro; rfl); iexact Htok
    · iintro ⟨%ℓ_w, %q, %⟨hv, hq⟩, Hdisj, Htok⟩; icases Hdisj with ⟨%heq | ⟨%hf, _⟩⟩
      · subst heq; iexists q; isplitr; (· ipureintro; exact ⟨hv, hq⟩); iexact Htok
      · cases hf
  · simp only [↓reduceIte]; isplit
    · iintro ⟨%ℓ_w, %q, %⟨hv, hq⟩, Hdisj, Htok⟩; iexists ℓ_w, q
      isplitr; (· ipureintro; exact ⟨hv, hq⟩); isplitl [Hdisj]
      · icases Hdisj with ⟨%heq | ⟨%p_thin, %p_wide, %N, #Ha1, #Ha2, %hpw⟩⟩
        · ileft; ipureintro; exact heq
        · iright; isplitr; (· ipureintro; trivial); iexists p_thin, p_wide, N; iframe Ha1 Ha2; ipureintro; exact hpw
      · iexact Htok
    · iintro ⟨%ℓ_w, %q, %⟨hv, hq⟩, Hdisj, Htok⟩; iexists ℓ_w, q
      isplitr; (· ipureintro; exact ⟨hv, hq⟩); isplitl [Hdisj]
      · icases Hdisj with ⟨%heq | ⟨_, %p_thin, %p_wide, %N, #Ha1, #Ha2, %hpw⟩⟩
        · ileft; ipureintro; exact heq
        · iright; iexists p_thin, p_wide, N; iframe Ha1 Ha2; ipureintro; exact hpw
      · iexact Htok

theorem OwnValLoanFrac_borrowShr_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    {q : Qp} {e : ShrLoanPinEntry T GF Eff pc}
    (hq : F.get? [] ℓ = some q) (hp : S.get? (L ℓ) = some e) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc ⊣⊢@{IProp GF}
      ∃ ℓ_w : LLBC.Loan, ⌜v_llbc = .borrowShr ℓ_w⌝ ∗
        (⌜ℓ_w = L ℓ⌝ ∨
          ⌜isUnsizedTarget env innerTy = true⌝ ∗
            ∃ (p_thin p_wide : MrPlace) (N : Nat),
              (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
              ⌜p_thin.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p_thin.aligned ∧
                (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                (∃ vs, e.valLlbc = .array vs ∧ vs.length = N)⌝) ∗
        e.tokOf γt q (L ℓ) := by
  refine (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hp).trans ?_
  isplit
  · iintro ⟨%ℓ_w, %q', %⟨hv, hq'⟩, Hdisj, Htok⟩; rw [hq] at hq'; cases hq'
    iexists ℓ_w; isplitr; (· ipureintro; exact hv); iframe Hdisj Htok
  · iintro ⟨%ℓ_w, %hv, Hdisj, Htok⟩
    iexists ℓ_w, q; isplitr; (· ipureintro; exact ⟨hv, hq⟩); iframe Hdisj Htok

theorem OwnValLoanFrac_borrowShr_hi_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    {H_inner : HiTyRel T GF Eff pc} {q : Qp} {a : H_inner.HiTy}
    {w : H_inner.ShrWit} {u : LLBCVal}
    (hq : F.get? [] ℓ = some q) (hp : S.Pins (L ℓ) H_inner a w u) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc ⊣⊢@{IProp GF}
      ∃ ℓ_w : LLBC.Loan, ⌜v_llbc = .borrowShr ℓ_w⌝ ∗
        (⌜ℓ_w = L ℓ⌝ ∨
          ⌜isUnsizedTarget env innerTy = true⌝ ∗
            ∃ (p_thin p_wide : MrPlace) (N : Nat),
              (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
              ⌜p_thin.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p_thin.aligned ∧
                (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                (∃ vs, u = .array vs ∧ vs.length = N)⌝) ∗
        hiLoanShrTok H_inner γt q (L ℓ) a w u := by
  simpa only [ShrLoanPinEntry.tokOf_hi_one, ShrLoanPinEntry.valLlbc_hi] using
    OwnValLoanFrac_borrowShr_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hq hp

theorem OwnValLoanFrac_borrowShr_hi_scaled_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    {H_inner : HiTyRel T GF Eff pc} {q : Qp} {a : H_inner.HiTy}
    {w : H_inner.ShrWit} {u : LLBCVal} {scale? : Option Qp}
    (hq : F.get? [] ℓ = some q) (hp : S.PinsScaled (L ℓ) H_inner a w u scale?) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc ⊣⊢@{IProp GF}
      ∃ ℓ_w : LLBC.Loan, ⌜v_llbc = .borrowShr ℓ_w⌝ ∗
        (⌜ℓ_w = L ℓ⌝ ∨
          ⌜isUnsizedTarget env innerTy = true⌝ ∗
            ∃ (p_thin p_wide : MrPlace) (N : Nat),
              (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
              ⌜p_thin.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p_thin.aligned ∧
                (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                (∃ vs, u = .array vs ∧ vs.length = N)⌝) ∗
        hiLoanShrTok H_inner γt (optScaleQp scale? q) (L ℓ) a w u := by
  simpa only [ShrLoanPinEntry.tokOf_hi_scaled, ShrLoanPinEntry.valLlbc_hi] using
    OwnValLoanFrac_borrowShr_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hq hp

theorem OwnValLoanFrac_borrowShr_of_native (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy)
    {q : Qp} {e : ShrLoanPinEntry T GF Eff pc}
    (hq : F.get? [] ℓ = some q) (hp : S.get? (L ℓ) = some e) :
    e.tokOf γt q (L ℓ) ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared)
        (.borrowShr (L ℓ)) := by
  iintro Htok
  iapply (OwnValLoanFrac_borrowShr_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy
    (.borrowShr (L ℓ)) hq hp).mpr
  iexists (L ℓ)
  isplitr; · ipureintro; rfl
  isplitr; · ileft; ipureintro; rfl
  iexact Htok

theorem OwnValLoanFrac_borrowShr_of_wide (ℓ ℓ_w : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (p_thin p_wide : MrPlace) (N : Nat)
    (hunsized : isUnsizedTarget env innerTy = true)
    {q : Qp} {e : ShrLoanPinEntry T GF Eff pc}
    (hq : F.get? [] ℓ = some q) (hp : S.get? (L ℓ) = some e)
    (hmeta : p_thin.ptr.metadata = none)
    (hwiden : p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))))
    (hal : p_wide.aligned = p_thin.aligned)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat N) = true)
    (harr : ∃ vs, e.valLlbc = .array vs ∧ vs.length = N) :
    (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗ e.tokOf γt q (L ℓ) ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared)
        (.borrowShr ℓ_w) := by
  iintro ⟨#Haddr_thin, #Haddr_wide, Htok⟩
  iapply (OwnValLoanFrac_borrowShr_unsized_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy
    (.borrowShr ℓ_w) hunsized hq hp).mpr
  iexists ℓ_w
  isplitr; · ipureintro; rfl
  isplitr
  · iright; iexists p_thin, p_wide, N
    isplitr; · iexact Haddr_thin
    isplitr; · iexact Haddr_wide
    ipureintro; exact ⟨hmeta, hwiden, hal, husize, harr⟩
  iexact Htok

theorem OwnValLoanFrac_borrowShr_tokOf (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    {e : ShrLoanPinEntry T GF Eff pc} (hp : S.get? (L ℓ) = some e) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc ⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (q : Qp),
        ⌜v_llbc = .borrowShr ℓ_w ∧ F.get? [] ℓ = some q⌝ ∗ e.tokOf γt q (L ℓ) := by
  refine (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hp).1.trans ?_
  iintro ⟨%ℓ_w, %q, %⟨hv, hq⟩, _, Htok⟩
  iexists ℓ_w, q
  isplitr; · ipureintro; exact ⟨hv, hq⟩
  iexact Htok

theorem OwnValLoanFrac_borrowRes_sized_pinned_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    (hsized : isUnsizedTarget env innerTy = false)
    {e : ShrLoanPinEntry T GF Eff pc} (hp : S.get? (L ℓ) = some e) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ innerTy .Mut) v_llbc ⊣⊢@{IProp GF}
      ∃ q : Qp, ⌜v_llbc = .borrowRes (L ℓ) ∧ F.get? [] ℓ = some q⌝ ∗ e.tokOf γt q (L ℓ) := by
  unfold OwnValLoanFrac
  conv => lhs; rw [ownValLoanFracCore.eq_def]
  simp only [hp, hsized, Bool.false_eq_true, ↓reduceIte]
  exact .rfl

theorem OwnValLoanFrac_borrowRes_sized_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    (hsized : isUnsizedTarget env innerTy = false)
    {q : Qp} {e : ShrLoanPinEntry T GF Eff pc}
    (hq : F.get? [] ℓ = some q) (hp : S.get? (L ℓ) = some e) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ innerTy .Mut) v_llbc ⊣⊢@{IProp GF}
      ⌜v_llbc = .borrowRes (L ℓ)⌝ ∗ e.tokOf γt q (L ℓ) := by
  refine (OwnValLoanFrac_borrowRes_sized_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc
    hsized hp).trans ?_
  isplit
  · iintro ⟨%q', %⟨hv, hq'⟩, Htok⟩
    rw [hq] at hq'; cases hq'
    isplitr; · ipureintro; exact hv
    iexact Htok
  · iintro ⟨%hv, Htok⟩
    iexists q
    isplitr; · ipureintro; exact ⟨hv, hq⟩
    iexact Htok

theorem OwnValLoanFrac_borrowRes_sized_hi_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    (hsized : isUnsizedTarget env innerTy = false)
    {H_inner : HiTyRel T GF Eff pc} {q : Qp} {a : H_inner.HiTy}
    {w : H_inner.ShrWit} {u : LLBCVal}
    (hq : F.get? [] ℓ = some q) (hp : S.Pins (L ℓ) H_inner a w u) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ innerTy .Mut) v_llbc ⊣⊢@{IProp GF}
      ⌜v_llbc = .borrowRes (L ℓ)⌝ ∗ hiLoanShrTok H_inner γt q (L ℓ) a w u := by
  simpa only [ShrLoanPinEntry.tokOf_hi_one] using
    OwnValLoanFrac_borrowRes_sized_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hsized hq hp

theorem OwnValLoanFrac_borrowRes_unsized_pinned_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    (hunsized : isUnsizedTarget env innerTy = true)
    {e : ShrLoanPinEntry T GF Eff pc} (hp : S.get? (L ℓ) = some e) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ innerTy .Mut) v_llbc ⊣⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (q : Qp),
        ⌜v_llbc = .borrowRes ℓ_w ∧ F.get? [] ℓ = some q⌝ ∗
        (⌜ℓ_w = L ℓ ∧ (∀ vs, e.valLlbc ≠ .array vs)⌝ ∨
          ∃ (p_thin p_wide : MrPlace) (N : Nat),
            (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
            ⌜p_thin.ptr.metadata = none ∧
              p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
              p_wide.aligned = p_thin.aligned ∧
              (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
              (∃ vs, e.valLlbc = .array vs ∧ vs.length = N)⌝) ∗
        e.tokOf γt q (L ℓ) := by
  unfold OwnValLoanFrac
  conv => lhs; rw [ownValLoanFracCore.eq_def]
  simp only [hp, hunsized, ↓reduceIte]
  exact .rfl

theorem OwnValLoanFrac_borrowRes_unsized_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    (hunsized : isUnsizedTarget env innerTy = true)
    {q : Qp} {e : ShrLoanPinEntry T GF Eff pc}
    (hq : F.get? [] ℓ = some q) (hp : S.get? (L ℓ) = some e) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ innerTy .Mut) v_llbc ⊣⊢@{IProp GF}
      ∃ ℓ_w : LLBC.Loan, ⌜v_llbc = .borrowRes ℓ_w⌝ ∗
        (⌜ℓ_w = L ℓ ∧ (∀ vs, e.valLlbc ≠ .array vs)⌝ ∨
          ∃ (p_thin p_wide : MrPlace) (N : Nat),
            (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
            ⌜p_thin.ptr.metadata = none ∧
              p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
              p_wide.aligned = p_thin.aligned ∧
              (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
              (∃ vs, e.valLlbc = .array vs ∧ vs.length = N)⌝) ∗
        e.tokOf γt q (L ℓ) := by
  refine (OwnValLoanFrac_borrowRes_unsized_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc
    hunsized hp).trans ?_
  isplit
  · iintro ⟨%ℓ_w, %q', %⟨hv, hq'⟩, Hdisj, Htok⟩
    rw [hq] at hq'; cases hq'
    iexists ℓ_w
    isplitr; · ipureintro; exact hv
    isplitl [Hdisj]; · iexact Hdisj
    iexact Htok
  · iintro ⟨%ℓ_w, %hv, Hdisj, Htok⟩
    iexists ℓ_w, q
    isplitr; · ipureintro; exact ⟨hv, hq⟩
    isplitl [Hdisj]; · iexact Hdisj
    iexact Htok

theorem OwnValLoanFrac_borrowRes_pinned_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    {e : ShrLoanPinEntry T GF Eff pc} (hp : S.get? (L ℓ) = some e) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ innerTy .Mut) v_llbc ⊣⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (q : Qp),
        ⌜v_llbc = .borrowRes ℓ_w ∧ F.get? [] ℓ = some q⌝ ∗
        (⌜ℓ_w = L ℓ ∧ (isUnsizedTarget env innerTy = true → ∀ vs, e.valLlbc ≠ .array vs)⌝ ∨
          ⌜isUnsizedTarget env innerTy = true⌝ ∗
            ∃ (p_thin p_wide : MrPlace) (N : Nat),
              (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
              ⌜p_thin.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p_thin.aligned ∧
                (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                (∃ vs, e.valLlbc = .array vs ∧ vs.length = N)⌝) ∗
        e.tokOf γt q (L ℓ) := by
  unfold OwnValLoanFrac
  conv => lhs; rw [ownValLoanFracCore.eq_def]
  simp only [hp]
  cases huns : isUnsizedTarget env innerTy
  · simp only [Bool.false_eq_true, ↓reduceIte]
    isplit
    · iintro ⟨%q, %⟨hv, hq⟩, Htok⟩
      iexists (L ℓ), q
      isplitr; · ipureintro; exact ⟨hv, hq⟩
      isplitr; · ileft; ipureintro; exact ⟨rfl, fun h => by cases h⟩
      iexact Htok
    · iintro ⟨%ℓ_w, %q, %⟨hv, hq⟩, Hdisj, Htok⟩
      icases Hdisj with ⟨%⟨heq, _⟩ | ⟨%hf, _⟩⟩
      · subst heq; iexists q; isplitr; · { ipureintro; exact ⟨hv, hq⟩ }; iexact Htok
      · cases hf
  · simp only [↓reduceIte]
    isplit
    · iintro ⟨%ℓ_w, %q, %⟨hv, hq⟩, Hdisj, Htok⟩
      iexists ℓ_w, q
      isplitr; · ipureintro; exact ⟨hv, hq⟩
      isplitl [Hdisj]
      · icases Hdisj with ⟨%⟨heq, hna⟩ | ⟨%p_thin, %p_wide, %N, #Ha1, #Ha2, %hpw⟩⟩
        · ileft; ipureintro; exact ⟨heq, fun _ => hna⟩
        · iright; isplitr
          · ipureintro; trivial
          · iexists p_thin, p_wide, N
            isplitr; · iexact Ha1
            isplitr; · iexact Ha2
            ipureintro; exact hpw
      · iexact Htok
    · iintro ⟨%ℓ_w, %q, %⟨hv, hq⟩, Hdisj, Htok⟩
      iexists ℓ_w, q
      isplitr; · ipureintro; exact ⟨hv, hq⟩
      isplitl [Hdisj]
      · icases Hdisj with ⟨%⟨heq, hna⟩ | ⟨_, %p_thin, %p_wide, %N, #Ha1, #Ha2, %hpw⟩⟩
        · ileft; ipureintro; exact ⟨heq, hna (by trivial)⟩
        · iright; iexists p_thin, p_wide, N
          isplitr; · iexact Ha1
          isplitr; · iexact Ha2
          ipureintro; exact hpw
      · iexact Htok

theorem OwnValLoanFrac_borrowRes_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    {q : Qp} {e : ShrLoanPinEntry T GF Eff pc}
    (hq : F.get? [] ℓ = some q) (hp : S.get? (L ℓ) = some e) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ innerTy .Mut) v_llbc ⊣⊢@{IProp GF}
      ∃ ℓ_w : LLBC.Loan, ⌜v_llbc = .borrowRes ℓ_w⌝ ∗
        (⌜ℓ_w = L ℓ ∧ (isUnsizedTarget env innerTy = true → ∀ vs, e.valLlbc ≠ .array vs)⌝ ∨
          ⌜isUnsizedTarget env innerTy = true⌝ ∗
            ∃ (p_thin p_wide : MrPlace) (N : Nat),
              (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
              ⌜p_thin.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p_thin.aligned ∧
                (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                (∃ vs, e.valLlbc = .array vs ∧ vs.length = N)⌝) ∗
        e.tokOf γt q (L ℓ) := by
  refine (OwnValLoanFrac_borrowRes_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hp).trans ?_
  isplit
  · iintro ⟨%ℓ_w, %q', %⟨hv, hq'⟩, Hdisj, Htok⟩; rw [hq] at hq'; cases hq'
    iexists ℓ_w; isplitr; (· ipureintro; exact hv); iframe Hdisj Htok
  · iintro ⟨%ℓ_w, %hv, Hdisj, Htok⟩
    iexists ℓ_w, q; isplitr; (· ipureintro; exact ⟨hv, hq⟩); iframe Hdisj Htok

theorem OwnValLoanFrac_borrowRes_hi_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    {H_inner : HiTyRel T GF Eff pc} {q : Qp} {a : H_inner.HiTy}
    {w : H_inner.ShrWit} {u : LLBCVal}
    (hq : F.get? [] ℓ = some q) (hp : S.Pins (L ℓ) H_inner a w u) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ innerTy .Mut) v_llbc ⊣⊢@{IProp GF}
      ∃ ℓ_w : LLBC.Loan, ⌜v_llbc = .borrowRes ℓ_w⌝ ∗
        (⌜ℓ_w = L ℓ ∧ (isUnsizedTarget env innerTy = true → ∀ vs, u ≠ .array vs)⌝ ∨
          ⌜isUnsizedTarget env innerTy = true⌝ ∗
            ∃ (p_thin p_wide : MrPlace) (N : Nat),
              (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
              ⌜p_thin.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p_thin.aligned ∧
                (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                (∃ vs, u = .array vs ∧ vs.length = N)⌝) ∗
        hiLoanShrTok H_inner γt q (L ℓ) a w u := by
  simpa only [ShrLoanPinEntry.tokOf_hi_one, ShrLoanPinEntry.valLlbc_hi] using
    OwnValLoanFrac_borrowRes_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hq hp

theorem OwnValLoanFrac_borrowRes_hi_scaled_iff (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    {H_inner : HiTyRel T GF Eff pc} {q : Qp} {a : H_inner.HiTy}
    {w : H_inner.ShrWit} {u : LLBCVal} {scale? : Option Qp}
    (hq : F.get? [] ℓ = some q) (hp : S.PinsScaled (L ℓ) H_inner a w u scale?) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ innerTy .Mut) v_llbc ⊣⊢@{IProp GF}
      ∃ ℓ_w : LLBC.Loan, ⌜v_llbc = .borrowRes ℓ_w⌝ ∗
        (⌜ℓ_w = L ℓ ∧ (isUnsizedTarget env innerTy = true → ∀ vs, u ≠ .array vs)⌝ ∨
          ⌜isUnsizedTarget env innerTy = true⌝ ∗
            ∃ (p_thin p_wide : MrPlace) (N : Nat),
              (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
              ⌜p_thin.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p_thin.aligned ∧
                (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                (∃ vs, u = .array vs ∧ vs.length = N)⌝) ∗
        hiLoanShrTok H_inner γt (optScaleQp scale? q) (L ℓ) a w u := by
  simpa only [ShrLoanPinEntry.tokOf_hi_scaled, ShrLoanPinEntry.valLlbc_hi] using
    OwnValLoanFrac_borrowRes_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hq hp

theorem OwnValLoanFrac_borrowRes_of_native (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy)
    {q : Qp} {e : ShrLoanPinEntry T GF Eff pc}
    (hq : F.get? [] ℓ = some q) (hp : S.get? (L ℓ) = some e)
    (hnotArr : isUnsizedTarget env innerTy = true → ∀ vs, e.valLlbc ≠ .array vs) :
    e.tokOf γt q (L ℓ) ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ innerTy .Mut)
        (.borrowRes (L ℓ)) := by
  iintro Htok
  iapply (OwnValLoanFrac_borrowRes_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy
    (.borrowRes (L ℓ)) hq hp).mpr
  iexists (L ℓ)
  isplitr; · ipureintro; rfl
  isplitr; · ileft; ipureintro; exact ⟨rfl, hnotArr⟩
  iexact Htok

theorem OwnValLoanFrac_borrowRes_of_wide (ℓ ℓ_w : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (p_thin p_wide : MrPlace) (N : Nat)
    (hunsized : isUnsizedTarget env innerTy = true)
    {q : Qp} {e : ShrLoanPinEntry T GF Eff pc}
    (hq : F.get? [] ℓ = some q) (hp : S.get? (L ℓ) = some e)
    (hmeta : p_thin.ptr.metadata = none)
    (hwiden : p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))))
    (hal : p_wide.aligned = p_thin.aligned)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat N) = true)
    (harr : ∃ vs, e.valLlbc = .array vs ∧ vs.length = N) :
    (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗ e.tokOf γt q (L ℓ) ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ innerTy .Mut)
        (.borrowRes ℓ_w) := by
  iintro ⟨#Haddr_thin, #Haddr_wide, Htok⟩
  iapply (OwnValLoanFrac_borrowRes_unsized_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy
    (.borrowRes ℓ_w) hunsized hq hp).mpr
  iexists ℓ_w
  isplitr; · ipureintro; rfl
  isplitr
  · iright; iexists p_thin, p_wide, N
    isplitr; · iexact Haddr_thin
    isplitr; · iexact Haddr_wide
    ipureintro; exact ⟨hmeta, hwiden, hal, husize, harr⟩
  iexact Htok

theorem OwnValLoanFrac_borrowRes_tokOf (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    {e : ShrLoanPinEntry T GF Eff pc} (hp : S.get? (L ℓ) = some e) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ innerTy .Mut) v_llbc ⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (q : Qp),
        ⌜v_llbc = .borrowRes ℓ_w ∧ F.get? [] ℓ = some q⌝ ∗ e.tokOf γt q (L ℓ) := by
  refine (OwnValLoanFrac_borrowRes_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hp).1.trans ?_
  iintro ⟨%ℓ_w, %q, %⟨hv, hq⟩, _, Htok⟩
  iexists ℓ_w, q
  isplitr; · ipureintro; exact ⟨hv, hq⟩
  iexact Htok

theorem OwnValLoanFrac_borrowFake_iff (ty_b : SymTy) (ρ : RegionVar) (innerTy : SymTy)
    (k : RefKind) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowFake ty_b) (.ref ρ innerTy k) v_llbc ⊣⊢@{IProp GF}
      ∃ (ℓ_f : LLBC.Loan) (p_f : MrPlace), ⌜v_llbc = .borrowShr ℓ_f⌝ ∗ (ℓ_f ↦addr p_f) := by
  unfold OwnValLoanFrac
  conv => lhs; rw [ownValLoanFracCore.eq_def]
  exact .rfl

theorem OwnValLoanFrac_pattern_iff (v_sym : SymVal) (base : SymTy) (pat : TypePattern)
    (v_llbc : LLBCVal)
    (hnot : ∀ t ℓ σ snap, v_sym ≠ .bot t ∧ v_sym ≠ .loanMut ℓ t ∧ v_sym ≠ .ignored t ∧
      v_sym ≠ .sym σ t ∧ v_sym ≠ .symB σ t ∧ v_sym ≠ .loanShr ℓ snap) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_sym (.pattern base pat) v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym base v_llbc := by
  unfold OwnValLoanFrac
  conv => lhs; rw [ownValLoanFracCore.eq_def]
  cases v_sym
  case bot t => exact absurd rfl (hnot t 0 0 .unit).1
  case loanMut ℓ t => exact absurd rfl (hnot t ℓ 0 .unit).2.1
  case ignored t => exact absurd rfl (hnot t 0 0 .unit).2.2.1
  case sym σ t => exact absurd rfl (hnot t 0 σ .unit).2.2.2.1
  case symB σ t => exact absurd rfl (hnot t 0 σ .unit).2.2.2.2.1
  case loanShr ℓ snap => exact absurd rfl (hnot .never ℓ 0 snap).2.2.2.2.2
  all_goals exact .rfl

end OwnValLoanFracUnfoldings

end OwnValLoanFracSection

end Aeneas.IrisWP
