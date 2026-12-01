import MiniRustSpec.Lang.Step.Operators

namespace MiniRust

open Specr

namespace GlobalEnv

/-- Convert a compile-time `Constant` to its runtime `Value` (`spec/lang/step/expressions.md`). -/
def evalConstant {M : Type} [inst : Memory M] (self : GlobalEnv M) (constant : Constant) :
    ResultPanicM (Value inst.Provenance) := do
  match constant with
  | .Int i => return .Int i
  | .Bool b => return .Bool b
  | .GlobalPointer relocation =>
    let ptr ← liftM (self.global_ptrs.indexAtM relocation.name)
    return .Ptr ((ptr.wrappingOffset inst.T relocation.offset.bytes).widen none)
  | .FnPointer fn_name =>
    let ptr ← liftM (self.fn_ptrs.indexAtM fn_name)
    return .Ptr (ptr.widen none)
  | .VTablePointer vtable_name =>
    let ptr ← liftM (self.vtable_ptrs.indexAtM vtable_name)
    return .Ptr (ptr.widen none)
  | .PointerWithoutProvenance addr =>
    return .Ptr (ThinPointer.mk addr none |>.widen none)

/-- Load a typed value from `place`, checking alignment (`spec/lang/step/expressions.md`). -/
def placeLoad {M : Type} [inst : Memory M] (self : GlobalEnv M) (mem : ConcurrentMemory M)
    (place : Place inst.Provenance) (ty : Ty) :
    ResultPanicM (Value inst.Provenance × ConcurrentMemory M) := do
  if !place.aligned then
    throwUb "loading from a place based on a misaligned pointer"
  self.typedLoad mem place.ptr.thin_pointer ty Align.ONE .None

end GlobalEnv

namespace ThreadExec

def placeLoad {M : Type} [inst : Memory M] (self : ThreadExec M) (env : GlobalEnv M)
    (place : Place inst.Provenance) (ty : Ty) :
    ResultPanicM (Value inst.Provenance × ThreadExec M) := do
  let (v, mem') ← env.placeLoad self.mem place ty
  return (v, { self with mem := mem' })

mutual
  /-- Evaluate a well-formed `ValueExpr` on a single `ThreadExec M` state (`spec/lang/step/expressions.md`). -/
  def evalValue {M : Type} [inst : Memory M] (self : ThreadExec M) (env : GlobalEnv M)
      (val : ValueExpr) : ResultPanicM ((Value inst.Provenance × Ty) × ThreadExec M) := do
    match val with
    | .Constant constant ty =>
      let v ← env.evalConstant constant
      return ((v, ty), self)
    | .Tuple exprs ty =>
      let (vals, self') ← evalValueList self env exprs
      return ((.Tuple vals, ty), self')
    | .Union field expr union_ty =>
      let .Union fields _ size _ := union_ty
        | liftM (specPanic "ValueExpr::Union requires union type")
      let (offset, expr_ty) ← liftM (SpecList.indexAtM fields field)
      let data0 : SpecList (AbstractByte inst.Provenance) := List.replicate size.bytesNat .Uninit
      let ((v, _), self') ← evalValue self env expr
      let enc ← liftM (expr_ty.encode inst.T v)
      let data1 ← liftM (SpecList.writeSubsliceAtIndexM data0 offset.bytes enc)
      let decOpt ← liftM (OptionT.run (union_ty.decode inst.T data1))
      let dec ← liftM (decOpt.unwrapM "ValueExpr::Union: decode failed")
      return ((dec, union_ty), self')
    | .Variant discriminant data enum_ty =>
      let ((v, _), self') ← evalValue self env data
      return ((.Variant discriminant v, enum_ty), self')
    | .GetDiscriminant placeExpr =>
      let ((place, ty), self1) ← evalPlace self env placeExpr
      let .Enum _ discriminant_ty discriminator _ _ := ty
        | liftM (specPanic "ValueExpr::GetDiscriminant requires enum type")
      if !place.aligned then
        throwUb "Getting the discriminant of a place based on a misaligned pointer."
      let accessor : Offset → Size → StateT (ThreadExec M) ResultPanicM (SpecList (AbstractByte inst.Provenance)) :=
        fun idx size => do
          let ex ← get
          let ptr ← StateT.lift (env.ptrOffsetInbounds ex.mem place.ptr.thin_pointer idx.bytes)
          let (bytes, mem') ← StateT.lift (ex.mem.load ptr size Align.ONE .None)
          set { ex with mem := mem' }
          return bytes
      let (discOpt, self2) ← StateT.run (decodeDiscriminant inst.T accessor discriminator) self1
      let some discriminant := discOpt
        | throwUb "ValueExpr::GetDiscriminant encountered invalid discriminant."
      return ((.Int discriminant, .Int discriminant_ty), self2)
    | .Load source =>
      let ((place, ty), self1) ← evalPlace self env source
      let (v, self2) ← self1.placeLoad env place ty
      return ((v, ty), self2)
    | .AddrOf target ptr_ty =>
      let ((place, _ty), self1) ← evalPlace self env target
      env.checkValue (.Ptr place.ptr) (.Ptr ptr_ty)
      env.checkPtrDeref self1.mem place.ptr ptr_ty
      let lookup := env.vtableLookup
      let (ptr, self2) ← self1.mutateCurFrame fun frame mem => do
        let (ptr', mem', extra') ← mem.retagPtr frame.extra place.ptr ptr_ty false true lookup
        return (ptr', { frame with extra := extra' }, mem')
      return ((.Ptr ptr, .Ptr ptr_ty), self2)
    | .UnOp operator operand =>
      let (operandVal, self1) ← evalValue self env operand
      let res ← env.evalUnOp self1.mem operator operandVal
      return (res, self1)
    | .BinOp operator left right =>
      let (leftVal, self1) ← evalValue self env left
      let (rightVal, self2) ← evalValue self1 env right
      let res ← env.evalBinOp self2.mem operator leftVal rightVal
      return (res, self2)

  /-- Evaluate a list of `ValueExpr` left-to-right while threading `ThreadExec` state. -/
  def evalValueList {M : Type} [inst : Memory M] (self : ThreadExec M) (env : GlobalEnv M) :
      List ValueExpr → ResultPanicM (List (Value inst.Provenance) × ThreadExec M)
    | [] => return ([], self)
    | e :: rest => do
      let ((v, _), self1) ← evalValue self env e
      let (vs, self2) ← evalValueList self1 env rest
      return (v :: vs, self2)

  /-- Evaluate a `PlaceExpr` on a single `ThreadExec M` state (`spec/lang/step/expressions.md`). -/
  def evalPlace {M : Type} [inst : Memory M] (self : ThreadExec M) (env : GlobalEnv M)
      (place : PlaceExpr) : ResultPanicM ((Place inst.Provenance × Ty) × ThreadExec M) := do
    match place with
    | .Local name =>
      let cur ← liftM self.curFrame
      let ty ← liftM (cur.func.locals.indexAtM name)
      let some ptr := cur.locals.get name
        | throwUb "access to a dead local"
      return (({ ptr := ptr.widen none, aligned := true }, ty), self)
    | .Deref operand ty =>
      let ((val, opTy), self1) ← evalValue self env operand
      let (.Ptr ptr, .Ptr ptr_type) := (val, opTy)
        | liftM (specPanic "dereferencing a non-pointer")
      if let some pointee := ptr_type.safePointee then
        let pAlign ← liftM (env.computeAlign pointee.layout ptr.metadata)
        liftM (assertM (pAlign.isAligned ptr.thin_pointer.addr) "evalPlace Deref: unaligned safe pointer")
        let pSize ← liftM (env.computeSize pointee.layout ptr.metadata)
        self1.mem.dereferenceable ptr.thin_pointer pSize
      let tyLay ← liftM (ty.layout inst.T)
      let tyAlign ← liftM (env.computeAlign tyLay ptr.metadata)
      let aligned := tyAlign.isAligned ptr.thin_pointer.addr
      return (({ ptr := ptr, aligned := aligned }, ty), self1)
    | .Field rootExpr field =>
      let ((root, ty), self1) ← evalPlace self env rootExpr
      let (offset, field_ty) ← match ty with
        | .Tuple sized_fields sized_head_layout unsized_field =>
          if field ≥ 0 && field < SpecList.len sized_fields then
            liftM (SpecList.indexAtM sized_fields field)
          else if field == SpecList.len sized_fields then
            let tail_ty ← liftM (unsized_field.unwrapM "field projection to non-existing unsized tail")
            let tailLay ← liftM (tail_ty.layout inst.T)
            let tail_align ← liftM (env.computeAlign tailLay root.ptr.metadata)
            let offset := sized_head_layout.tailOffset tail_align
            pure (offset, tail_ty)
          else
            liftM (specPanic "field projection to invalid field")
        | .Union fields _ _ _ =>
          liftM (SpecList.indexAtM fields field)
        | _ => liftM (specPanic "field projection on non-projectable type")
      let tyLay ← liftM (ty.layout inst.T)
      let totalSize ← liftM (env.computeSize tyLay root.ptr.metadata)
      liftM (assertM (offset ≤ totalSize) "evalPlace Field: offset exceeds type size")
      let ptr ← env.ptrOffsetInbounds self1.mem root.ptr.thin_pointer offset.bytes
      let fieldLay ← liftM (field_ty.layout inst.T)
      let ptr' := if !fieldLay.isSized then ptr.widen root.ptr.metadata else ptr.widen none
      return (({ root with ptr := ptr' }, field_ty), self1)
    | .Index rootExpr indexExpr =>
      let ((root, ty), self1) ← evalPlace self env rootExpr
      let ((idxVal, _), self2) ← evalValue self1 env indexExpr
      let .Int index := idxVal
        | liftM (specPanic "non-integer operand for array index")
      let (elem_ty, count) ← match ty with
        | .Array elem count => pure (elem, count)
        | .Slice elem =>
          let some (.ElementCount count) := root.ptr.metadata
            | liftM (specPanic "eval_place should always return a ptr which matches meta for the LayoutStrategy of ty")
          pure (elem, count)
        | _ => liftM (specPanic "index projection on non-indexable type")
      if index < 0 || index ≥ count then
        throwUb "access to out-of-bounds index"
      let elemLay ← liftM (elem_ty.layout inst.T)
      let elem_size ← liftM (elemLay.expectSize "WF ensures array & slice elements are sized")
      let offset ← liftM (elem_size.mulM index)
      let tyLay ← liftM (ty.layout inst.T)
      let totalSize ← liftM (env.computeSize tyLay root.ptr.metadata)
      liftM (assertM (offset ≤ totalSize)
        "sanity check: the indexed offset should not be outside what the type allows.")
      let ptr ← env.ptrOffsetInbounds self2.mem root.ptr.thin_pointer offset.bytes
      return (({ root with ptr := ptr.widen none }, elem_ty), self2)
    | .Downcast rootExpr discriminant =>
      let ((root, ty), self1) ← evalPlace self env rootExpr
      let var_ty ← match ty with
        | .Enum variants _ _ _ _ =>
          let v ← liftM (variants.indexAtM discriminant)
          pure v.ty
        | _ => liftM (specPanic "enum downcast on non-enum")
      return ((root, var_ty), self1)
end

end ThreadExec

namespace Machine

@[inline] def evalConstant {M : Type} [inst : Memory M] (self : Machine M) (constant : Constant) :
    ResultPanicM (Value inst.Provenance) :=
  self.toGlobalEnv.evalConstant constant

def placeLoad {M : Type} [inst : Memory M] (self : Machine M)
    (place : Place inst.Provenance) (ty : Ty) :
    ResultPanicM (Value inst.Provenance × Machine M) := do
  let (v, mem') ← self.toGlobalEnv.placeLoad self.mem place ty
  return (v, { self with mem := mem' })

def evalValue {M : Type} [inst : Memory M] (self : Machine M)
    (val : ValueExpr) : ResultPanicM ((Value inst.Provenance × Ty) × Machine M) := do
  let exec ← liftM self.extractActive
  let (res, exec') ← exec.evalValue self.toGlobalEnv val
  return (res, self.applyThreadExec exec')

def evalPlace {M : Type} [inst : Memory M] (self : Machine M)
    (place : PlaceExpr) : ResultPanicM ((Place inst.Provenance × Ty) × Machine M) := do
  let exec ← liftM self.extractActive
  let (res, exec') ← exec.evalPlace self.toGlobalEnv place
  return (res, self.applyThreadExec exec')

end Machine

end MiniRust
