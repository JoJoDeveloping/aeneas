import MiniRustSpec.Lang.MachineState

namespace MiniRust

open Specr

namespace GlobalEnv

def evalCountOnes (operand : Int) (int_ty : IntType) : PanicM Int := do
  let mut ones : Int := 0
  let mut remaining_bits := operand
  for _ in List.range int_ty.size.bits.toNat do
    ones := ones + SpecInt.bitAnd remaining_bits 1
    remaining_bits ← SpecInt.shrM remaining_bits 1
  return ones

def evalIntUnOp (op : IntUnOp) (operand : Int) (operand_ty : IntType) : ResultPanicM Int := do
  match op with
  | .Neg => return operand_ty.bringInBounds (-operand)
  | .BitNot => return operand_ty.bringInBounds (SpecInt.bitNot operand)
  | .CountOnes => liftM (evalCountOnes operand operand_ty)

def evalCastOp {M : Type} [inst : Memory M] (self : GlobalEnv M) (mem : ConcurrentMemory M)
    (cast_op : CastOp) : Value inst.Provenance × Ty → ResultPanicM (Value inst.Provenance × Ty)
  | (operand, old_ty) =>
    match cast_op with
    | .IntToInt int_ty => do
      let .Int opInt := operand | liftM (specPanic "non-integer input to int-to-int cast")
      return (.Int (int_ty.bringInBounds opInt), .Int int_ty)
    | .Transmute new_ty => do
      let oldLay ← liftM (old_ty.layout inst.T)
      let newLay ← liftM (new_ty.layout inst.T)
      let oldSize ← liftM (oldLay.expectSize "WF ensures transmutes are sized")
      let newSize ← liftM (newLay.expectSize "WF ensures transmutes are sized")
      if oldSize != newSize then
        throwUb "transmute between types of different size"
      let val ← self.transmute mem operand old_ty new_ty
      return (val, new_ty)

def evalUnOp {M : Type} [inst : Memory M] (self : GlobalEnv M) (mem : ConcurrentMemory M)
    (operator : UnOp) : Value inst.Provenance × Ty → ResultPanicM (Value inst.Provenance × Ty)
  | (operand, op_ty) =>
    match operator with
    | .Int op => do
      let .Int int_ty := op_ty | liftM (specPanic "non-integer input to integer operation")
      let .Int opInt := operand | liftM (specPanic "non-integer input to integer operation")
      let ret_ty := match op with
        | .CountOnes => { signed := .Unsigned, size := Size.fromBytesConst 4 }
        | _ => int_ty
      let resInt ← evalIntUnOp op opInt int_ty
      let result : Value inst.Provenance := .Int resInt
      let _ ← liftM (ResultPanicM.unwrapM (self.checkValue result (.Int ret_ty)))
      return (result, .Int ret_ty)
    | .Cast cast_op =>
      self.evalCastOp mem cast_op (operand, op_ty)
    | .GetThinPointer => do
      let .Ptr ptr := operand | liftM (specPanic "non-pointer GetThinPointer")
      let thin_ptr := { ptr with metadata := none }
      return (.Ptr thin_ptr, .Ptr (.Raw .None))
    | .GetMetadata => do
      let .Ptr ptr := operand | liftM (specPanic "non-pointer GetMetadata")
      let .Ptr ptr_ty := op_ty | liftM (specPanic "non-pointer GetMetadata")
      let meta_value ← liftM (ptr_ty.metaKind.encodeAsValue ptr.metadata)
      let meta_ty := ptr_ty.metaKind.ty inst.T
      let _ ← liftM (ResultPanicM.unwrapM (self.checkValue meta_value meta_ty))
      return (meta_value, meta_ty)
    | .ComputeSize ty => do
      let metaVal ← liftM (ty.metaKind.decodeValue operand)
      let lay ← liftM (ty.layout inst.T)
      let sz ← liftM (self.computeSize lay metaVal)
      return (.Int sz.bytes, .Int (IntType.usizeTy inst.T))
    | .ComputeAlign ty => do
      let metaVal ← liftM (ty.metaKind.decodeValue operand)
      let lay ← liftM (ty.layout inst.T)
      let al ← liftM (self.computeAlign lay metaVal)
      return (.Int al.bytes, .Int (IntType.usizeTy inst.T))
    | .VTableMethodLookup method => do
      let (.Ptr ptr, .Ptr _) := (operand, op_ty)
        | liftM (specPanic "vtable lookup on non-pointer")
      let vtable ← liftM (self.vtableLookup ptr.thin_pointer)
      let fn_name ← liftM (vtable.methods.indexAtM method)
      let fn_thin ← liftM (self.fn_ptrs.indexAtM fn_name)
      return (.Ptr (fn_thin.widen none), .Ptr .FnPtr)

def evalIntBinOp (op : IntBinOp) (left right : Int) (left_ty : IntType) : ResultPanicM Int := do
  match op with
  | .Add => return left + right
  | .AddUnchecked =>
    let result := left + right
    if !left_ty.canRepresent result then
      throwUb "overflow in unchecked add"
    return result
  | .Sub => return left - right
  | .SubUnchecked =>
    let result := left - right
    if !left_ty.canRepresent result then
      throwUb "overflow in unchecked sub"
    return result
  | .Mul => return left * right
  | .MulUnchecked =>
    let result := left * right
    if !left_ty.canRepresent result then
      throwUb "overflow in unchecked mul"
    return result
  | .Div =>
    if right == 0 then
      throwUb "division by zero"
    let result := SpecInt.tdiv left right
    if !left_ty.canRepresent result then
      throwUb "overflow in division"
    return result
  | .DivExact =>
    if right == 0 then
      throwUb "division by zero"
    let result := SpecInt.tdiv left right
    if !left_ty.canRepresent result then
      throwUb "overflow in division"
    if SpecInt.tmod left right != 0 then
      throwUb "non-zero remainder in exact division"
    return result
  | .Rem =>
    if right == 0 then
      throwUb "modulus of remainder is zero"
    if !left_ty.canRepresent (SpecInt.tdiv left right) then
      throwUb "overflow in remainder"
    return SpecInt.tmod left right
  | .Shl | .Shr =>
    let bits := left_ty.size.bits
    let offset := SpecInt.remEuclid right bits
    match op with
    | .Shl => liftM (SpecInt.shlM left offset)
    | .Shr => liftM (SpecInt.shrM left offset)
    | _ => liftM (specPanic "unreachable")
  | .ShlUnchecked | .ShrUnchecked =>
    let bits := left_ty.size.bits
    if right < 0 || right ≥ bits then
      throwUb "overflow in unchecked shift"
    match op with
    | .ShlUnchecked => liftM (SpecInt.shlM left right)
    | .ShrUnchecked => liftM (SpecInt.shrM left right)
    | _ => liftM (specPanic "unreachable")
  | .BitAnd => return SpecInt.bitAnd left right
  | .BitOr => return SpecInt.bitOr left right
  | .BitXor => return SpecInt.bitXor left right

def evalRelOp {Prov : Type} (rel : RelOp) (ord : Ordering) : Value Prov × Ty :=
  match rel with
  | .Lt => (.Bool (ord == .lt), .Bool)
  | .Gt => (.Bool (ord == .gt), .Bool)
  | .Le => (.Bool (ord != .gt), .Bool)
  | .Ge => (.Bool (ord != .lt), .Bool)
  | .Eq => (.Bool (ord == .eq), .Bool)
  | .Ne => (.Bool (ord != .eq), .Bool)
  | .Cmp =>
    let val : Int := match ord with
      | .lt => -1
      | .eq => 0
      | .gt => 1
    (.Int val, .Int IntType.I8)

def comparePtr {Prov : Type} (left right : Pointer Prov) : PanicM Ordering := do
  let thin_cmp := compare left.thin_pointer.addr right.thin_pointer.addr
  let meta_cmp ← match left.metadata, right.metadata with
    | none, none => pure .eq
    | some (.ElementCount l), some (.ElementCount r) => pure (compare l r)
    | some (.VTablePointer l), some (.VTablePointer r) => pure (compare l.addr r.addr)
    | _, _ => specPanic "unmatching metadata in wide pointer comparasion"
  return if thin_cmp != .eq then thin_cmp else meta_cmp

def ptrOffsetWrapping {M : Type} [inst : Memory M] (_self : GlobalEnv M)
    (ptr : ThinPointer inst.Provenance) (offset : Int) : ThinPointer inst.Provenance :=
  ptr.wrappingOffset inst.T offset

def ptrOffsetInbounds {M : Type} [inst : Memory M] (_self : GlobalEnv M) (mem : ConcurrentMemory M)
    (ptr : ThinPointer inst.Provenance) (offset : Int) :
    ResultPanicM (ThinPointer inst.Provenance) := do
  mem.signedDereferenceable ptr offset
  liftM (assertM (SpecInt.inBounds offset .Signed (Target.ptrSize inst.T))
    "ptr_offset_inbounds: offset out of isize")
  liftM (assertM (SpecInt.inBounds (ptr.addr + offset) .Unsigned (Target.ptrSize inst.T))
    "ptr_offset_inbounds: ptr + offset out of usize")
  return { ptr with addr := ptr.addr + offset }

def evalBinOp {M : Type} [inst : Memory M] (self : GlobalEnv M) (mem : ConcurrentMemory M)
    (operator : BinOp) :
    Value inst.Provenance × Ty → Value inst.Provenance × Ty →
    ResultPanicM (Value inst.Provenance × Ty)
  | (left, l_ty), (right, _r_ty) =>
    match operator with
    | .Int op => do
      let .Int int_ty := l_ty | liftM (specPanic "non-integer input to integer operation")
      let .Int leftInt := left | liftM (specPanic "non-integer input to integer operation")
      let .Int rightInt := right | liftM (specPanic "non-integer input to integer operation")
      let result ← evalIntBinOp op leftInt rightInt int_ty
      let result := int_ty.bringInBounds result
      return (.Int result, .Int int_ty)
    | .IntWithOverflow op => do
      let .Int int_ty := l_ty | liftM (specPanic "non-integer input to integer operation")
      let .Int leftInt := left | liftM (specPanic "non-integer input to integer operation")
      let .Int rightInt := right | liftM (specPanic "non-integer input to integer operation")
      let result := match op with
        | .Add => leftInt + rightInt
        | .Sub => leftInt - rightInt
        | .Mul => leftInt * rightInt
      let overflow := !int_ty.canRepresent result
      let result := int_ty.bringInBounds result
      let value : Value inst.Provenance := .Tuple [.Int result, .Bool overflow]
      let ty ← liftM (int_ty.withOverflow inst.T)
      return (value, ty)
    | .Rel rel_op => do
      let ord ← match l_ty, left, right with
        | .Int _, .Int l, .Int r => pure (compare l r)
        | .Bool, .Bool l, .Bool r =>
          pure (match l, r with
            | false, false | true, true => .eq
            | false, true => .lt
            | true, false => .gt)
        | .Ptr _, .Ptr l, .Ptr r => liftM (comparePtr l r)
        | _, _, _ => liftM (specPanic "relational operator on incomparable type or value-type mismatch")
      return evalRelOp rel_op ord
    | .PtrOffset inbounds => do
      let .Ptr { thin_pointer := leftPtr, metadata := none } := left
        | liftM (specPanic "non-thin-pointer left input to `PtrOffset`")
      let .Int rightInt := right | liftM (specPanic "non-integer right input to `PtrOffset`")
      let offset_ptr ←
        if inbounds then self.ptrOffsetInbounds mem leftPtr rightInt
        else pure (self.ptrOffsetWrapping leftPtr rightInt)
      return (.Ptr (offset_ptr.widen none), l_ty)
    | .PtrOffsetFrom inbounds nonneg => do
      let .Ptr { thin_pointer := leftPtr, metadata := none } := left
        | liftM (specPanic "non-thin-pointer left input to `PtrOffsetFrom`")
      let .Ptr { thin_pointer := rightPtr, metadata := none } := right
        | liftM (specPanic "non-thin-pointer right input to `PtrOffsetFrom`")
      let raw_distance := leftPtr.addr - rightPtr.addr
      let distance ←
        if inbounds then
          mem.signedDereferenceable leftPtr (-raw_distance)
          mem.signedDereferenceable rightPtr raw_distance
          pure raw_distance
        else
          pure (SpecInt.bringInBounds raw_distance .Signed (Target.ptrSize inst.T))
      if nonneg && distance < 0 then
        throwUb "PtrOffsetFrom: negative result with `nonneg` flag set"
      let isize_int : IntType := { signed := .Signed, size := Target.ptrSize inst.T }
      return (.Int distance, .Int isize_int)
    | .ConstructWidePointer ptr_ty => do
      let .Ptr { thin_pointer := thin_ptr, metadata := none } := left
        | liftM (specPanic "non-thin-pointer left input to `ConstructWidePointer`")
      let metadata ← liftM (ptr_ty.metaKind.decodeValue right)
      let wide_ptr : Value inst.Provenance := .Ptr { thin_pointer := thin_ptr, metadata := metadata }
      self.checkValue wide_ptr (.Ptr ptr_ty)
      self.checkPtrDeref mem { thin_pointer := thin_ptr, metadata := metadata } ptr_ty
      return (wide_ptr, .Ptr ptr_ty)

end GlobalEnv

namespace Machine

@[inline] def evalIntBinOp := GlobalEnv.evalIntBinOp

@[inline] def evalCastOp {M : Type} [inst : Memory M] (self : Machine M)
    (cast_op : CastOp) (op : Value inst.Provenance × Ty) : ResultPanicM (Value inst.Provenance × Ty) :=
  self.toGlobalEnv.evalCastOp self.mem cast_op op

@[inline] def evalUnOp {M : Type} [inst : Memory M] (self : Machine M)
    (operator : UnOp) (op : Value inst.Provenance × Ty) : ResultPanicM (Value inst.Provenance × Ty) :=
  self.toGlobalEnv.evalUnOp self.mem operator op

@[inline] def ptrOffsetWrapping {M : Type} [inst : Memory M] (self : Machine M)
    (ptr : ThinPointer inst.Provenance) (offset : Int) : ThinPointer inst.Provenance :=
  self.toGlobalEnv.ptrOffsetWrapping ptr offset

@[inline] def ptrOffsetInbounds {M : Type} [inst : Memory M] (self : Machine M)
    (ptr : ThinPointer inst.Provenance) (offset : Int) : ResultPanicM (ThinPointer inst.Provenance) :=
  self.toGlobalEnv.ptrOffsetInbounds self.mem ptr offset

@[inline] def evalBinOp {M : Type} [inst : Memory M] (self : Machine M)
    (operator : BinOp) (l r : Value inst.Provenance × Ty) : ResultPanicM (Value inst.Provenance × Ty) :=
  self.toGlobalEnv.evalBinOp self.mem operator l r

end Machine

end MiniRust
