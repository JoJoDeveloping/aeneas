import Lean
import Tools.LlbcRegSyntax
import Tools.LlbcRegions

/-!
# Safe (`compile := false`-Compatible, Zero-`unsafe`) `MiniRust.LLBC.Reg.Crate` Decoder (`Aeneas.Elab.GenTypesDecoder`)

Decodes reflected `MiniRust.LLBC.Reg.Crate` kernel expressions (including `listToBalancedExpr`
`List.nil`/`cons`/`append`, `Array.mk`, `Option`, `Nat`, `Int`, `String`, and all `MiniRust.LLBC.Reg.*`
AST constructors) in `MetaM` with zero `unsafe`, plus JSON `.llbc` loading via `parseLlbcRegJson`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Elab

open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
  RawReprAlgorithm RawAlignmentModifier
)
open MiniRust.LLBC.Reg

/-! ## Section 1: Safe `MetaM` `Crate` Expr Decoder & JSON Loader (Zero `unsafe`) -/

section SafeCrateDecoder

open Lean Meta Elab Command

private partial def unfoldNonCtor (ctors : List Name) (e : Expr) : MetaM Expr := do
  let e := e.headBeta.consumeMData
  match e with
  | .letE _ _ val body _ => unfoldNonCtor ctors (body.instantiate1 val)
  | _ =>
    if let .const n _ := e.getAppFn then
      if ctors.contains n then return e
      if let some e' ← unfoldDefinition? e then
        return ← unfoldNonCtor ctors e'
    return e

private partial def decodeNat? (e : Expr) : MetaM (Option Nat) := do
  let e ← unfoldNonCtor [``Nat.zero, ``Nat.succ, ``OfNat.ofNat] e
  match e with
  | .lit (.natVal n) => return some n
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``Nat.zero then return some 0
    if fn.isConstOf ``Nat.succ && args.size == 1 then
      return (← decodeNat? args[0]!).map (· + 1)
    if fn.isConstOf ``OfNat.ofNat && args.size == 3 then
      return ← decodeNat? args[1]!
    return none

private partial def decodeInt? (e : Expr) : MetaM (Option Int) := do
  let e ← unfoldNonCtor [``Int.ofNat, ``Int.negSucc, ``OfNat.ofNat, ``Neg.neg] e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``Int.ofNat && args.size == 1 then
    return (← decodeNat? args[0]!).map Int.ofNat
  if fn.isConstOf ``Int.negSucc && args.size == 1 then
    return (← decodeNat? args[0]!).map Int.negSucc
  if fn.isConstOf ``OfNat.ofNat && args.size == 3 then
    return (← decodeNat? args[1]!).map Int.ofNat
  if fn.isConstOf ``Neg.neg && args.size == 3 then
    return (← decodeInt? args[2]!).map (- ·)
  if let some n ← decodeNat? e then
    return some (Int.ofNat n)
  return none

private partial def decodeBool? (e : Expr) : MetaM (Option Bool) := do
  let e ← unfoldNonCtor [``Bool.true, ``Bool.false] e
  let fn := e.getAppFn
  if fn.isConstOf ``Bool.true then return some true
  if fn.isConstOf ``Bool.false then return some false
  return none

private partial def decodeChar? (e : Expr) : MetaM (Option Char) := do
  let e ← unfoldNonCtor [``Char.ofNat, ``Char.mk] e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``Char.ofNat && args.size == 1 then
    return (← decodeNat? args[0]!).map Char.ofNat
  if fn.isConstOf ``Char.mk && args.size == 2 then
    let u ← unfoldNonCtor [``UInt32.ofNat, ``UInt32.ofBitVec, ``OfNat.ofNat] args[0]!
    let uFn := u.getAppFn
    let uArgs := u.getAppArgs
    if uFn.isConstOf ``UInt32.ofNat && uArgs.size == 1 then
      return (← decodeNat? uArgs[0]!).map Char.ofNat
    if uFn.isConstOf ``OfNat.ofNat && uArgs.size == 3 then
      return (← decodeNat? uArgs[1]!).map Char.ofNat
    if uFn.isConstOf ``UInt32.ofBitVec && uArgs.size == 1 then
      let bv := uArgs[0]!.consumeMData
      if bv.getAppFn.isConstOf ``BitVec.ofNat && bv.getAppArgs.size == 2 then
        return (← decodeNat? bv.getAppArgs[1]!).map Char.ofNat
  return none

private partial def decodeUInt8? (e : Expr) : MetaM (Option UInt8) := do
  let e ← unfoldNonCtor [``UInt8.ofNat, ``UInt8.ofBitVec, ``OfNat.ofNat] e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``UInt8.ofNat && args.size == 1 then
    return (← decodeNat? args[0]!).map UInt8.ofNat
  if fn.isConstOf ``OfNat.ofNat && args.size == 3 then
    return (← decodeNat? args[1]!).map UInt8.ofNat
  if fn.isConstOf ``UInt8.ofBitVec && args.size == 1 then
    let bv := args[0]!.consumeMData
    if bv.getAppFn.isConstOf ``BitVec.ofNat && bv.getAppArgs.size == 2 then
      return (← decodeNat? bv.getAppArgs[1]!).map UInt8.ofNat
  return none

private partial def decodeList? {α : Type} (dec : Expr → MetaM (Option α)) (e : Expr) :
    MetaM (Option (List α)) := do
  let e ← unfoldNonCtor [``List.nil, ``List.cons, ``List.append, ``HAppend.hAppend] e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``List.nil then
    return some []
  if fn.isConstOf ``List.cons && args.size == 3 then
    let some h ← dec args[1]! | return none
    let some t ← decodeList? dec args[2]! | return none
    return some (h :: t)
  if fn.isConstOf ``List.append && args.size == 3 then
    let some l ← decodeList? dec args[1]! | return none
    let some r ← decodeList? dec args[2]! | return none
    return some (l ++ r)
  if fn.isConstOf ``HAppend.hAppend && args.size == 6 then
    let some l ← decodeList? dec args[4]! | return none
    let some r ← decodeList? dec args[5]! | return none
    return some (l ++ r)
  return none

private partial def decodeString? (e : Expr) : MetaM (Option String) := do
  let e ← unfoldNonCtor [``String.mk, ``String.ofList] e
  match e with
  | .lit (.strVal s) => return some s
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if (fn.isConstOf ``String.mk || fn.isConstOf ``String.ofList) && args.size == 1 then
      return (← decodeList? decodeChar? args[0]!).map String.ofList
    return none

private partial def decodeArray? {α : Type} (dec : Expr → MetaM (Option α)) (e : Expr) :
    MetaM (Option (Array α)) := do
  let e ← unfoldNonCtor [``Array.mk, ``List.toArray, ``Array.empty, ``Array.emptyWithCapacity] e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if (fn.isConstOf ``Array.mk || fn.isConstOf ``List.toArray) && args.size == 2 then
    return (← decodeList? dec args[1]!).map Array.mk
  if fn.isConstOf ``Array.empty || fn.isConstOf ``Array.emptyWithCapacity then
    return some #[]
  return none

private partial def decodeOption? {α : Type} (dec : Expr → MetaM (Option α)) (e : Expr) :
    MetaM (Option (Option α)) := do
  let e ← unfoldNonCtor [``Option.none, ``Option.some] e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``Option.none then return some none
  if fn.isConstOf ``Option.some && args.size == 2 then
    return (← dec args[1]!).map some
  return none

private partial def decodeProd? {α β : Type} (da : Expr → MetaM (Option α))
    (db : Expr → MetaM (Option β)) (e : Expr) : MetaM (Option (α × β)) := do
  let e ← unfoldNonCtor [``Prod.mk] e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``Prod.mk && args.size == 4 then
    let some a ← da args[2]! | return none
    let some b ← db args[3]! | return none
    return some (a, b)
  return none

private partial def decodeIntTy? (e : Expr) : MetaM (Option IntTy) := do
  let e ← unfoldNonCtor [``IntTy.Isize, ``IntTy.I8, ``IntTy.I16, ``IntTy.I32, ``IntTy.I64, ``IntTy.I128] e
  match e.getAppFn.constName? with
  | some ``IntTy.Isize => return some .Isize
  | some ``IntTy.I8 => return some .I8
  | some ``IntTy.I16 => return some .I16
  | some ``IntTy.I32 => return some .I32
  | some ``IntTy.I64 => return some .I64
  | some ``IntTy.I128 => return some .I128
  | _ => return none

private partial def decodeUIntTy? (e : Expr) : MetaM (Option UIntTy) := do
  let e ← unfoldNonCtor [``UIntTy.Usize, ``UIntTy.U8, ``UIntTy.U16, ``UIntTy.U32, ``UIntTy.U64, ``UIntTy.U128] e
  match e.getAppFn.constName? with
  | some ``UIntTy.Usize => return some .Usize
  | some ``UIntTy.U8 => return some .U8
  | some ``UIntTy.U16 => return some .U16
  | some ``UIntTy.U32 => return some .U32
  | some ``UIntTy.U64 => return some .U64
  | some ``UIntTy.U128 => return some .U128
  | _ => return none

private partial def decodeIntegerTy? (e : Expr) : MetaM (Option IntegerTy) := do
  let e ← unfoldNonCtor [``IntegerTy.Signed, ``IntegerTy.Unsigned] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``IntegerTy.Signed =>
    if args.size == 1 then return (← decodeIntTy? args[0]!).map .Signed else return none
  | some ``IntegerTy.Unsigned =>
    if args.size == 1 then return (← decodeUIntTy? args[0]!).map .Unsigned else return none
  | _ => return none

private partial def decodeIntegerValue? (e : Expr) : MetaM (Option IntegerValue) := do
  let e ← unfoldNonCtor [``IntegerValue.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``IntegerValue.mk && args.size == 2 then
    let some ty ← decodeIntegerTy? args[0]! | return none
    let some val ← decodeInt? args[1]! | return none
    return some { ty := ty, value := val }
  return none

private partial def decodeScalarTy? (e : Expr) : MetaM (Option ScalarTy) := do
  let e ← unfoldNonCtor [``ScalarTy.Integer, ``ScalarTy.Float, ``ScalarTy.Bool, ``ScalarTy.Char] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``ScalarTy.Integer => if args.size == 1 then return (← decodeIntegerTy? args[0]!).map .Integer else return none
  | some ``ScalarTy.Float => if args.size == 1 then return (← decodeString? args[0]!).map .Float else return none
  | some ``ScalarTy.Bool => return some .Bool
  | some ``ScalarTy.Char => return some .Char
  | _ => return none

private partial def decodeTargetInfo? (e : Expr) : MetaM (Option TargetInfo) := do
  let e ← unfoldNonCtor [``TargetInfo.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``TargetInfo.mk && args.size == 6 then
    let some triple ← decodeString? args[0]! | return none
    let some ptrSize ← decodeNat? args[1]! | return none
    let some isLittleEndian ← decodeBool? args[2]! | return none
    let some panicUnwind ← decodeBool? args[3]! | return none
    let some cEnumSmallestBytes ← decodeNat? args[4]! | return none
    let some primitiveAlignments ← decodeList? (decodeProd? decodeScalarTy? decodeNat?) args[5]! | return none
    return some { triple := triple, ptrSize := ptrSize, isLittleEndian := isLittleEndian, panicUnwind := panicUnwind, cEnumSmallestBytes := cEnumSmallestBytes, primitiveAlignments := primitiveAlignments }
  return none

private partial def decodeRefKind? (e : Expr) : MetaM (Option RefKind) := do
  let e ← unfoldNonCtor [``RefKind.Mut, ``RefKind.Shared] e
  match e.getAppFn.constName? with
  | some ``RefKind.Mut => return some .Mut
  | some ``RefKind.Shared => return some .Shared
  | _ => return none

private partial def decodeBuiltinTy? (e : Expr) : MetaM (Option BuiltinTy) := do
  let e ← unfoldNonCtor [``BuiltinTy.Tuple, ``BuiltinTy.Box, ``BuiltinTy.Str, ``BuiltinTy.Other] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``BuiltinTy.Tuple => if args.size == 1 then return (← decodeNat? args[0]!).map .Tuple else return none
  | some ``BuiltinTy.Box => return some .Box
  | some ``BuiltinTy.Str => return some .Str
  | some ``BuiltinTy.Other => if args.size == 1 then return (← decodeString? args[0]!).map .Other else return none
  | _ => return none

private partial def decodeDbVar? (e : Expr) : MetaM (Option DbVar) := do
  let e ← unfoldNonCtor [``DbVar.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``DbVar.mk && args.size == 3 then
    let some depth ← decodeNat? args[0]! | return none
    let some id ← decodeNat? args[1]! | return none
    let some isFree ← decodeBool? args[2]! | return none
    return some { depth := depth, id := id, isFree := isFree }
  return none

private partial def decodeOverflowMode? (e : Expr) : MetaM (Option OverflowMode) := do
  let e ← unfoldNonCtor [``OverflowMode.Wrap, ``OverflowMode.Panic, ``OverflowMode.UB] e
  match e.getAppFn.constName? with
  | some ``OverflowMode.Wrap => return some .Wrap
  | some ``OverflowMode.Panic => return some .Panic
  | some ``OverflowMode.UB => return some .UB
  | _ => return none

private partial def decodeBinOp? (e : Expr) : MetaM (Option MiniRust.LLBC.BinOp) := do
  let e ← unfoldNonCtor [``MiniRust.LLBC.BinOp.BitXor, ``MiniRust.LLBC.BinOp.BitAnd,
    ``MiniRust.LLBC.BinOp.BitOr, ``MiniRust.LLBC.BinOp.Eq, ``MiniRust.LLBC.BinOp.Lt,
    ``MiniRust.LLBC.BinOp.Le, ``MiniRust.LLBC.BinOp.Ne, ``MiniRust.LLBC.BinOp.Ge,
    ``MiniRust.LLBC.BinOp.Gt, ``MiniRust.LLBC.BinOp.Add, ``MiniRust.LLBC.BinOp.Sub,
    ``MiniRust.LLBC.BinOp.Mul, ``MiniRust.LLBC.BinOp.Div, ``MiniRust.LLBC.BinOp.Rem,
    ``MiniRust.LLBC.BinOp.AddChecked, ``MiniRust.LLBC.BinOp.SubChecked, ``MiniRust.LLBC.BinOp.MulChecked,
    ``MiniRust.LLBC.BinOp.Shl, ``MiniRust.LLBC.BinOp.Shr, ``MiniRust.LLBC.BinOp.Offset,
    ``MiniRust.LLBC.BinOp.Cmp] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``MiniRust.LLBC.BinOp.BitXor => return some .BitXor
  | some ``MiniRust.LLBC.BinOp.BitAnd => return some .BitAnd
  | some ``MiniRust.LLBC.BinOp.BitOr => return some .BitOr
  | some ``MiniRust.LLBC.BinOp.Eq => return some .Eq
  | some ``MiniRust.LLBC.BinOp.Lt => return some .Lt
  | some ``MiniRust.LLBC.BinOp.Le => return some .Le
  | some ``MiniRust.LLBC.BinOp.Ne => return some .Ne
  | some ``MiniRust.LLBC.BinOp.Ge => return some .Ge
  | some ``MiniRust.LLBC.BinOp.Gt => return some .Gt
  | some ``MiniRust.LLBC.BinOp.Add => if args.size == 1 then return (← decodeOverflowMode? args[0]!).map .Add else return none
  | some ``MiniRust.LLBC.BinOp.Sub => if args.size == 1 then return (← decodeOverflowMode? args[0]!).map .Sub else return none
  | some ``MiniRust.LLBC.BinOp.Mul => if args.size == 1 then return (← decodeOverflowMode? args[0]!).map .Mul else return none
  | some ``MiniRust.LLBC.BinOp.Div => if args.size == 1 then return (← decodeOverflowMode? args[0]!).map .Div else return none
  | some ``MiniRust.LLBC.BinOp.Rem => if args.size == 1 then return (← decodeOverflowMode? args[0]!).map .Rem else return none
  | some ``MiniRust.LLBC.BinOp.AddChecked => return some .AddChecked
  | some ``MiniRust.LLBC.BinOp.SubChecked => return some .SubChecked
  | some ``MiniRust.LLBC.BinOp.MulChecked => return some .MulChecked
  | some ``MiniRust.LLBC.BinOp.Shl => if args.size == 1 then return (← decodeOverflowMode? args[0]!).map .Shl else return none
  | some ``MiniRust.LLBC.BinOp.Shr => if args.size == 1 then return (← decodeOverflowMode? args[0]!).map .Shr else return none
  | some ``MiniRust.LLBC.BinOp.Offset => return some .Offset
  | some ``MiniRust.LLBC.BinOp.Cmp => return some .Cmp
  | _ => return none

private partial def decodeBorrowKind? (e : Expr) : MetaM (Option BorrowKind) := do
  let e ← unfoldNonCtor [``BorrowKind.Shared, ``BorrowKind.Mut, ``BorrowKind.TwoPhaseMut,
    ``BorrowKind.Shallow, ``BorrowKind.UniqueImmutable, ``BorrowKind.Fake] e
  match e.getAppFn.constName? with
  | some ``BorrowKind.Shared => return some .Shared
  | some ``BorrowKind.Mut => return some .Mut
  | some ``BorrowKind.TwoPhaseMut => return some .TwoPhaseMut
  | some ``BorrowKind.Shallow => return some .Shallow
  | some ``BorrowKind.UniqueImmutable => return some .UniqueImmutable
  | some ``BorrowKind.Fake => return some .Fake
  | _ => return none

private partial def decodeBuiltinFunId? (e : Expr) : MetaM (Option BuiltinFunId) := do
  let e ← unfoldNonCtor [``BuiltinFunId.ArrayToSliceShared, ``BuiltinFunId.ArrayToSliceMut,
    ``BuiltinFunId.ArrayRepeat, ``BuiltinFunId.Index, ``BuiltinFunId.Other] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``BuiltinFunId.ArrayToSliceShared => return some .ArrayToSliceShared
  | some ``BuiltinFunId.ArrayToSliceMut => return some .ArrayToSliceMut
  | some ``BuiltinFunId.ArrayRepeat => return some .ArrayRepeat
  | some ``BuiltinFunId.Index =>
    if args.size == 3 then
      let some a ← decodeBool? args[0]! | return none
      let some b ← decodeBool? args[1]! | return none
      let some c ← decodeBool? args[2]! | return none
      return some (.Index a b c)
    else return none
  | some ``BuiltinFunId.Other => if args.size == 1 then return (← decodeString? args[0]!).map .Other else return none
  | _ => return none

private partial def decodeItemMeta? (e : Expr) : MetaM (Option ItemMeta) := do
  let e ← unfoldNonCtor [``ItemMeta.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``ItemMeta.mk && args.size == 16 then
    let some name ← decodeString? args[0]! | return none
    let some shortName ← decodeString? args[1]! | return none
    let some langItem ← decodeOption? decodeString? args[2]! | return none
    let some isLocal ← decodeBool? args[3]! | return none
    let some isExtern ← decodeBool? args[4]! | return none
    let some noWritable ← decodeBool? args[5]! | return none
    let some isPromotedConst ← decodeBool? args[6]! | return none
    let some isBuiltinTuple ← decodeBool? args[7]! | return none
    let some rustcAlign? ← decodeOption? decodeNat? args[8]! | return none
    let some hasRustcAllocatorAttr ← decodeBool? args[9]! | return none
    let some targetFeatures ← decodeList? decodeString? args[10]! | return none
    let some diagnosticItem? ← decodeOption? decodeString? args[11]! | return none
    let some crateRoot ← decodeString? args[12]! | return none
    let some isClosureOrCoroutine ← decodeBool? args[13]! | return none
    let some hasTargetPathElem ← decodeBool? args[14]! | return none
    let some isPublic ← decodeBool? args[15]! | return none
    return some { name := name, shortName := shortName, langItem := langItem, isLocal := isLocal, isExtern := isExtern, noWritable := noWritable, isPromotedConst := isPromotedConst, isBuiltinTuple := isBuiltinTuple, rustcAlign? := rustcAlign?, hasRustcAllocatorAttr := hasRustcAllocatorAttr, targetFeatures := targetFeatures, diagnosticItem? := diagnosticItem?, crateRoot := crateRoot, isClosureOrCoroutine := isClosureOrCoroutine, hasTargetPathElem := hasTargetPathElem, isPublic := isPublic }
  return none

private partial def decodeMarkerTraits? (e : Expr) : MetaM (Option MarkerTraits) := do
  let e ← unfoldNonCtor [``MarkerTraits.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``MarkerTraits.mk && args.size == 5 then
    let some isSized ← decodeBool? args[0]! | return none
    let some isSend ← decodeBool? args[1]! | return none
    let some isSync ← decodeBool? args[2]! | return none
    let some isFreeze ← decodeBool? args[3]! | return none
    let some isUnpin ← decodeBool? args[4]! | return none
    return some { isSized := isSized, isSend := isSend, isSync := isSync, isFreeze := isFreeze, isUnpin := isUnpin }
  return none

private partial def decodeGlobalReloc? (e : Expr) : MetaM (Option GlobalReloc) := do
  let e ← unfoldNonCtor [``GlobalReloc.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``GlobalReloc.mk && args.size == 3 then
    let some offset ← decodeNat? args[0]! | return none
    let some globalId ← decodeNat? args[1]! | return none
    let some targetOffset ← decodeNat? args[2]! | return none
    return some { offset := offset, globalId := globalId, targetOffset := targetOffset }
  return none

mutual
  private partial def decodeRegion? (e : Expr) : MetaM (Option Region) := do
    let e ← unfoldNonCtor [``Region.Static, ``Region.Var, ``Region.Body, ``Region.Lub,
      ``Region.Llo, ``Region.Intersection, ``Region.Erased] e
    let args := e.getAppArgs
    match e.getAppFn.constName? with
    | some ``Region.Static => return some .Static
    | some ``Region.Var => if args.size == 1 then return (← decodeDbVar? args[0]!).map .Var else return none
    | some ``Region.Body => if args.size == 1 then return (← decodeNat? args[0]!).map .Body else return none
    | some ``Region.Lub => if args.size == 1 then return (← decodeTy? args[0]!).map .Lub else return none
    | some ``Region.Llo => if args.size == 1 then return (← decodeTy? args[0]!).map .Llo else return none
    | some ``Region.Intersection =>
      if args.size == 2 then
        let some r1 ← decodeRegion? args[0]! | return none
        let some r2 ← decodeRegion? args[1]! | return none
        return some (.Intersection r1 r2)
      else return none
    | some ``Region.Erased => return some .Erased
    | _ => return none

  private partial def decodeGenericArgs? (e : Expr) : MetaM (Option GenericArgs) := do
    let e ← unfoldNonCtor [``GenericArgs.mk] e
    let args := e.getAppArgs
    if e.getAppFn.isConstOf ``GenericArgs.mk && args.size == 4 then
      let some types ← decodeList? decodeTy? args[0]! | return none
      let some constGenerics ← decodeList? decodeConstExpr? args[1]! | return none
      let some traitRefs ← decodeList? decodeTraitRef? args[2]! | return none
      let some regions ← decodeList? decodeRegion? args[3]! | return none
      return some { types := types, constGenerics := constGenerics, traitRefs := traitRefs, regions := regions }
    return none

  private partial def decodeTypeDeclRef? (e : Expr) : MetaM (Option TypeDeclRef) := do
    let e ← unfoldNonCtor [``TypeDeclRef.mk] e
    let args := e.getAppArgs
    if e.getAppFn.isConstOf ``TypeDeclRef.mk && args.size == 3 then
      let some id ← decodeNat? args[0]! | return none
      let some generics ← decodeGenericArgs? args[1]! | return none
      let some builtin ← decodeOption? decodeBuiltinTy? args[2]! | return none
      return some { id := id, generics := generics, builtin := builtin }
    return none

  private partial def decodeTraitDeclRef? (e : Expr) : MetaM (Option TraitDeclRef) := do
    let e ← unfoldNonCtor [``TraitDeclRef.mk] e
    let args := e.getAppArgs
    if e.getAppFn.isConstOf ``TraitDeclRef.mk && args.size == 2 then
      let some id ← decodeNat? args[0]! | return none
      let some generics ← decodeGenericArgs? args[1]! | return none
      return some { id := id, generics := generics }
    return none

  private partial def decodeTraitImplRef? (e : Expr) : MetaM (Option TraitImplRef) := do
    let e ← unfoldNonCtor [``TraitImplRef.mk] e
    let args := e.getAppArgs
    if e.getAppFn.isConstOf ``TraitImplRef.mk && args.size == 2 then
      let some id ← decodeNat? args[0]! | return none
      let some generics ← decodeGenericArgs? args[1]! | return none
      return some { id := id, generics := generics }
    return none

  private partial def decodeTypePattern? (e : Expr) : MetaM (Option MiniRust.LLBC.Reg.TypePattern) := do
    let e ← unfoldNonCtor [``MiniRust.LLBC.Reg.TypePattern.NotNull, ``MiniRust.LLBC.Reg.TypePattern.Range,
      ``MiniRust.LLBC.Reg.TypePattern.OrPattern, ``MiniRust.LLBC.Reg.TypePattern.Other] e
    let args := e.getAppArgs
    match e.getAppFn.constName? with
    | some ``MiniRust.LLBC.Reg.TypePattern.NotNull => return some .NotNull
    | some ``MiniRust.LLBC.Reg.TypePattern.Range =>
      if args.size == 2 then
        let some lo ← decodeOption? decodeConstExpr? args[0]! | return none
        let some hi ← decodeOption? decodeConstExpr? args[1]! | return none
        return some (.Range lo hi)
      else return none
    | some ``MiniRust.LLBC.Reg.TypePattern.OrPattern =>
      if args.size == 1 then return (← decodeList? decodeTypePattern? args[0]!).map .OrPattern else return none
    | some ``MiniRust.LLBC.Reg.TypePattern.Other =>
      if args.size == 1 then return (← decodeString? args[0]!).map .Other else return none
    | _ => return none

  private partial def decodeTy? (e : Expr) : MetaM (Option MiniRust.LLBC.Reg.Ty) := do
    let e ← unfoldNonCtor [``MiniRust.LLBC.Reg.Ty.Scalar, ``MiniRust.LLBC.Reg.Ty.Array, ``MiniRust.LLBC.Reg.Ty.Slice,
      ``MiniRust.LLBC.Reg.Ty.Adt, ``MiniRust.LLBC.Reg.Ty.Ref, ``MiniRust.LLBC.Reg.Ty.RawPtr, ``MiniRust.LLBC.Reg.Ty.FnDef,
      ``MiniRust.LLBC.Reg.Ty.FnPtr, ``MiniRust.LLBC.Reg.Ty.DynTrait, ``MiniRust.LLBC.Reg.Ty.Pattern,
      ``MiniRust.LLBC.Reg.Ty.Never, ``MiniRust.LLBC.Reg.Ty.TypeVar, ``MiniRust.LLBC.Reg.Ty.TraitType,
      ``MiniRust.LLBC.Reg.Ty.PtrMetadata, ``MiniRust.LLBC.Reg.Ty.Error] e
    let args := e.getAppArgs
    match e.getAppFn.constName? with
    | some ``MiniRust.LLBC.Reg.Ty.Scalar => if args.size == 1 then return (← decodeScalarTy? args[0]!).map .Scalar else return none
    | some ``MiniRust.LLBC.Reg.Ty.Array =>
      if args.size == 2 then
        let some elem ← decodeTy? args[0]! | return none
        let some len ← decodeConstExpr? args[1]! | return none
        return some (.Array elem len)
      else return none
    | some ``MiniRust.LLBC.Reg.Ty.Slice => if args.size == 1 then return (← decodeTy? args[0]!).map .Slice else return none
    | some ``MiniRust.LLBC.Reg.Ty.Adt => if args.size == 1 then return (← decodeTypeDeclRef? args[0]!).map .Adt else return none
    | some ``MiniRust.LLBC.Reg.Ty.Ref =>
      if args.size == 3 then
        let some p ← decodeTy? args[0]! | return none
        let some k ← decodeRefKind? args[1]! | return none
        let some r ← decodeRegion? args[2]! | return none
        return some (.Ref p k r)
      else return none
    | some ``MiniRust.LLBC.Reg.Ty.RawPtr =>
      if args.size == 2 then
        let some p ← decodeTy? args[0]! | return none
        let some k ← decodeRefKind? args[1]! | return none
        return some (.RawPtr p k)
      else return none
    | some ``MiniRust.LLBC.Reg.Ty.FnDef => if args.size == 1 then return (← decodeFnPtr? args[0]!).map .FnDef else return none
    | some ``MiniRust.LLBC.Reg.Ty.FnPtr =>
      if args.size == 7 then
        let some abi ← decodeString? args[0]! | return none
        let some recvTy? ← decodeOption? decodeTy? args[1]! | return none
        let some isVariadic ← decodeBool? args[2]! | return none
        let some inputs ← decodeList? decodeTy? args[3]! | return none
        let some output? ← decodeOption? decodeTy? args[4]! | return none
        let some boundRegions ← decodeNat? args[5]! | return none
        let some regionsOutlive ← decodeList? (decodeProd? decodeRegion? decodeRegion?) args[6]! | return none
        return some (.FnPtr abi recvTy? isVariadic inputs output? boundRegions regionsOutlive)
      else return none
    | some ``MiniRust.LLBC.Reg.Ty.DynTrait =>
      if args.size == 4 then
        let some vtableTraitId ← decodeOption? decodeNat? args[0]! | return none
        let some assocTypes ← decodeList? (decodeProd? decodeNat? (decodeProd? decodeNat? (decodeProd? (decodeList? decodeNat?) (decodeOption? decodeTy?)))) args[1]! | return none
        let some clauseTraitIds ← decodeList? decodeNat? args[2]! | return none
        let some assocTraitArgs ← decodeList? (decodeOption? (decodeProd? (decodeList? decodeTy?) (decodeList? decodeConstExpr?))) args[3]! | return none
        return some (.DynTrait vtableTraitId assocTypes clauseTraitIds assocTraitArgs)
      else return none
    | some ``MiniRust.LLBC.Reg.Ty.Pattern =>
      if args.size == 2 then
        let some b ← decodeTy? args[0]! | return none
        let some pat ← decodeTypePattern? args[1]! | return none
        return some (.Pattern b pat)
      else return none
    | some ``MiniRust.LLBC.Reg.Ty.Never => return some .Never
    | some ``MiniRust.LLBC.Reg.Ty.TypeVar => if args.size == 1 then return (← decodeDbVar? args[0]!).map .TypeVar else return none
    | some ``MiniRust.LLBC.Reg.Ty.TraitType =>
      if args.size == 3 then
        let some tr ← decodeTraitRef? args[0]! | return none
        let some aid ← decodeNat? args[1]! | return none
        let some g ← decodeGenericArgs? args[2]! | return none
        return some (.TraitType tr aid g)
      else return none
    | some ``MiniRust.LLBC.Reg.Ty.PtrMetadata => if args.size == 1 then return (← decodeTy? args[0]!).map .PtrMetadata else return none
    | some ``MiniRust.LLBC.Reg.Ty.Error => if args.size == 1 then return (← decodeString? args[0]!).map .Error else return none
    | _ => return none

  private partial def decodeTraitRefKind? (e : Expr) : MetaM (Option TraitRefKind) := do
    let e ← unfoldNonCtor [``TraitRefKind.TraitImpl, ``TraitRefKind.Clause, ``TraitRefKind.ParentClause,
      ``TraitRefKind.ItemClause, ``TraitRefKind.SelfId, ``TraitRefKind.BuiltinOrAuto,
      ``TraitRefKind.Dyn, ``TraitRefKind.Unknown] e
    let args := e.getAppArgs
    match e.getAppFn.constName? with
    | some ``TraitRefKind.TraitImpl => if args.size == 1 then return (← decodeTraitImplRef? args[0]!).map .TraitImpl else return none
    | some ``TraitRefKind.Clause => if args.size == 1 then return (← decodeDbVar? args[0]!).map .Clause else return none
    | some ``TraitRefKind.ParentClause =>
      if args.size == 2 then
        let some b ← decodeTraitRef? args[0]! | return none
        let some cid ← decodeNat? args[1]! | return none
        return some (.ParentClause b cid)
      else return none
    | some ``TraitRefKind.ItemClause =>
      if args.size == 4 then
        let some b ← decodeTraitRef? args[0]! | return none
        let some aid ← decodeNat? args[1]! | return none
        let some cid ← decodeNat? args[2]! | return none
        let some g ← decodeGenericArgs? args[3]! | return none
        return some (.ItemClause b aid cid g)
      else return none
    | some ``TraitRefKind.SelfId => return some .SelfId
    | some ``TraitRefKind.BuiltinOrAuto =>
      if args.size == 4 then
        let some b ← decodeBool? args[0]! | return none
        let some ps ← decodeList? decodeTraitRef? args[1]! | return none
        let some ts ← decodeList? (decodeProd? decodeNat? decodeTy?) args[2]! | return none
        let some c ← decodeBool? args[3]! | return none
        return some (.BuiltinOrAuto b ps ts c)
      else return none
    | some ``TraitRefKind.Dyn => return some .Dyn
    | some ``TraitRefKind.Unknown => if args.size == 1 then return (← decodeString? args[0]!).map .Unknown else return none
    | _ => return none

  private partial def decodeTraitRef? (e : Expr) : MetaM (Option TraitRef) := do
    let e ← unfoldNonCtor [``TraitRef.mk] e
    let args := e.getAppArgs
    if e.getAppFn.isConstOf ``TraitRef.mk && args.size == 3 then
      let some kind ← decodeTraitRefKind? args[0]! | return none
      let some traitDeclId ← decodeNat? args[1]! | return none
      let some traitGenerics ← decodeGenericArgs? args[2]! | return none
      return some { kind := kind, traitDeclId := traitDeclId, traitGenerics := traitGenerics }
    return none

  private partial def decodeFnId? (e : Expr) : MetaM (Option FnId) := do
    let e ← unfoldNonCtor [``FnId.Fun, ``FnId.Trait, ``FnId.Builtin] e
    let args := e.getAppArgs
    match e.getAppFn.constName? with
    | some ``FnId.Fun => if args.size == 1 then return (← decodeNat? args[0]!).map .Fun else return none
    | some ``FnId.Trait =>
      if args.size == 2 then
        let some tr ← decodeTraitRef? args[0]! | return none
        let some mid ← decodeNat? args[1]! | return none
        return some (.Trait tr mid)
      else return none
    | some ``FnId.Builtin => if args.size == 1 then return (← decodeBuiltinFunId? args[0]!).map .Builtin else return none
    | _ => return none

  private partial def decodeFnPtr? (e : Expr) : MetaM (Option MiniRust.LLBC.Reg.FnPtr) := do
    let e ← unfoldNonCtor [``MiniRust.LLBC.Reg.FnPtr.mk] e
    let args := e.getAppArgs
    if e.getAppFn.isConstOf ``MiniRust.LLBC.Reg.FnPtr.mk && args.size == 2 then
      let some kind ← decodeFnId? args[0]! | return none
      let some generics ← decodeGenericArgs? args[1]! | return none
      return some { kind := kind, generics := generics }
    return none

  private partial def decodeConstExprKind? (e : Expr) : MetaM (Option ConstExprKind) := do
    let e ← unfoldNonCtor [``ConstExprKind.Bool, ``ConstExprKind.Integer, ``ConstExprKind.Char,
      ``ConstExprKind.Float, ``ConstExprKind.Str, ``ConstExprKind.ByteStr, ``ConstExprKind.FnDef,
      ``ConstExprKind.FnPtr, ``ConstExprKind.PtrNoProvenance, ``ConstExprKind.Var, ``ConstExprKind.Global,
      ``ConstExprKind.SizeOf, ``ConstExprKind.AlignOf, ``ConstExprKind.OffsetOf, ``ConstExprKind.Discriminant,
      ``ConstExprKind.RawMemory, ``ConstExprKind.RefGlobal, ``ConstExprKind.VTableRef, ``ConstExprKind.Adt,
      ``ConstExprKind.Repeat, ``ConstExprKind.Call, ``ConstExprKind.TraitConst, ``ConstExprKind.Cast,
      ``ConstExprKind.TypeId, ``ConstExprKind.Opaque] e
    let args := e.getAppArgs
    match e.getAppFn.constName? with
    | some ``ConstExprKind.Bool => if args.size == 1 then return (← decodeBool? args[0]!).map .Bool else return none
    | some ``ConstExprKind.Integer => if args.size == 1 then return (← decodeIntegerValue? args[0]!).map .Integer else return none
    | some ``ConstExprKind.Char => if args.size == 1 then return (← decodeChar? args[0]!).map .Char else return none
    | some ``ConstExprKind.Float => if args.size == 1 then return (← decodeString? args[0]!).map .Float else return none
    | some ``ConstExprKind.Str => if args.size == 1 then return (← decodeString? args[0]!).map .Str else return none
    | some ``ConstExprKind.ByteStr => if args.size == 1 then return (← decodeList? decodeUInt8? args[0]!).map .ByteStr else return none
    | some ``ConstExprKind.FnDef => if args.size == 1 then return (← decodeFnPtr? args[0]!).map .FnDef else return none
    | some ``ConstExprKind.FnPtr => if args.size == 1 then return (← decodeFnPtr? args[0]!).map .FnPtr else return none
    | some ``ConstExprKind.PtrNoProvenance => if args.size == 1 then return (← decodeInt? args[0]!).map .PtrNoProvenance else return none
    | some ``ConstExprKind.Var => if args.size == 1 then return (← decodeDbVar? args[0]!).map .Var else return none
    | some ``ConstExprKind.Global =>
      if args.size == 2 then
        let some id ← decodeNat? args[0]! | return none
        let some g ← decodeGenericArgs? args[1]! | return none
        return some (.Global id g)
      else return none
    | some ``ConstExprKind.SizeOf => if args.size == 1 then return (← decodeTy? args[0]!).map .SizeOf else return none
    | some ``ConstExprKind.AlignOf => if args.size == 1 then return (← decodeTy? args[0]!).map .AlignOf else return none
    | some ``ConstExprKind.OffsetOf =>
      if args.size == 3 then
        let some r ← decodeTypeDeclRef? args[0]! | return none
        let some v ← decodeOption? decodeNat? args[1]! | return none
        let some f ← decodeNat? args[2]! | return none
        return some (.OffsetOf r v f)
      else return none
    | some ``ConstExprKind.Discriminant =>
      if args.size == 2 then
        let some r ← decodeTypeDeclRef? args[0]! | return none
        let some v ← decodeNat? args[1]! | return none
        return some (.Discriminant r v)
      else return none
    | some ``ConstExprKind.RawMemory =>
      if args.size == 2 then
        let some bs ← decodeList? (decodeOption? decodeUInt8?) args[0]! | return none
        let some rs ← decodeList? decodeGlobalReloc? args[1]! | return none
        return some (.RawMemory bs rs)
      else return none
    | some ``ConstExprKind.RefGlobal =>
      if args.size == 2 then
        let some id ← decodeNat? args[0]! | return none
        let some g ← decodeGenericArgs? args[1]! | return none
        return some (.RefGlobal id g)
      else return none
    | some ``ConstExprKind.VTableRef => if args.size == 1 then return (← decodeTraitRef? args[0]!).map .VTableRef else return none
    | some ``ConstExprKind.Adt =>
      if args.size == 2 then
        let some vid ← decodeOption? decodeNat? args[0]! | return none
        let some fs ← decodeList? decodeConstExpr? args[1]! | return none
        return some (.Adt vid fs)
      else return none
    | some ``ConstExprKind.Repeat =>
      if args.size == 2 then
        let some v ← decodeConstExpr? args[0]! | return none
        let some c ← decodeConstExpr? args[1]! | return none
        return some (.Repeat v c)
      else return none
    | some ``ConstExprKind.Call =>
      if args.size == 2 then
        let some f ← decodeFnPtr? args[0]! | return none
        let some cargs ← decodeList? decodeConstExpr? args[1]! | return none
        return some (.Call f cargs)
      else return none
    | some ``ConstExprKind.TraitConst =>
      if args.size == 2 then
        let some tr ← decodeTraitRef? args[0]! | return none
        let some cid ← decodeNat? args[1]! | return none
        return some (.TraitConst tr cid)
      else return none
    | some ``ConstExprKind.Cast => if args.size == 1 then return (← decodeConstExpr? args[0]!).map .Cast else return none
    | some ``ConstExprKind.TypeId => if args.size == 1 then return (← decodeTy? args[0]!).map .TypeId else return none
    | some ``ConstExprKind.Opaque => if args.size == 1 then return (← decodeString? args[0]!).map .Opaque else return none
    | _ => return none

  private partial def decodeConstExpr? (e : Expr) : MetaM (Option ConstExpr) := do
    let e ← unfoldNonCtor [``ConstExpr.mk] e
    let args := e.getAppArgs
    if e.getAppFn.isConstOf ``ConstExpr.mk && args.size == 2 then
      let some kind ← decodeConstExprKind? args[0]! | return none
      let some ty ← decodeTy? args[1]! | return none
      return some { kind := kind, ty := ty }
    return none
end

private partial def decodeInhabitedPred? (e : Expr) : MetaM (Option InhabitedPred) := do
  let e ← unfoldNonCtor [``InhabitedPred.True, ``InhabitedPred.False, ``InhabitedPred.ConstIsZero,
    ``InhabitedPred.GenericType, ``InhabitedPred.And, ``InhabitedPred.Or] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``InhabitedPred.True => return some .True
  | some ``InhabitedPred.False => return some .False
  | some ``InhabitedPred.ConstIsZero => if args.size == 1 then return (← decodeConstExpr? args[0]!).map .ConstIsZero else return none
  | some ``InhabitedPred.GenericType => if args.size == 1 then return (← decodeTy? args[0]!).map .GenericType else return none
  | some ``InhabitedPred.And => if args.size == 1 then return (← decodeList? decodeInhabitedPred? args[0]!).map .And else return none
  | some ``InhabitedPred.Or => if args.size == 1 then return (← decodeList? decodeInhabitedPred? args[0]!).map .Or else return none
  | _ => return none

private partial def decodeRawDiscriminator? (e : Expr) : MetaM (Option RawDiscriminator) := do
  let e ← unfoldNonCtor [``RawDiscriminator.Known, ``RawDiscriminator.Invalid, ``RawDiscriminator.Branch] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``RawDiscriminator.Known => if args.size == 1 then return (← decodeNat? args[0]!).map .Known else return none
  | some ``RawDiscriminator.Invalid => return some .Invalid
  | some ``RawDiscriminator.Branch =>
    if args.size == 4 then
      let some o ← decodeOption? decodeNat? args[0]! | return none
      let some it ← decodeIntegerTy? args[1]! | return none
      let some cs ← decodeList? (decodeProd? decodeIntegerValue? (decodeProd? decodeIntegerValue? decodeRawDiscriminator?)) args[2]! | return none
      let some fb ← decodeRawDiscriminator? args[3]! | return none
      return some (.Branch o it cs fb)
    else return none
  | _ => return none

private partial def decodeRawVariantLayout? (e : Expr) : MetaM (Option RawVariantLayout) := do
  let e ← unfoldNonCtor [``RawVariantLayout.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``RawVariantLayout.mk && args.size == 3 then
    let some fieldOffsets ← decodeList? (decodeOption? decodeNat?) args[0]! | return none
    let some inhabited ← decodeInhabitedPred? args[1]! | return none
    let some tagger ← decodeList? (decodeProd? decodeNat? decodeIntegerValue?) args[2]! | return none
    return some { fieldOffsets := fieldOffsets, inhabited := inhabited, tagger := tagger }
  return none

private partial def decodeRawReprAlgorithm? (e : Expr) : MetaM (Option RawReprAlgorithm) := do
  let e ← unfoldNonCtor [``RawReprAlgorithm.Rust, ``RawReprAlgorithm.C, ``RawReprAlgorithm.Simd] e
  match e.getAppFn.constName? with
  | some ``RawReprAlgorithm.Rust => return some .Rust
  | some ``RawReprAlgorithm.C => return some .C
  | some ``RawReprAlgorithm.Simd => return some .Simd
  | _ => return none

private partial def decodeRawAlignmentModifier? (e : Expr) : MetaM (Option RawAlignmentModifier) := do
  let e ← unfoldNonCtor [``RawAlignmentModifier.Align, ``RawAlignmentModifier.Pack] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``RawAlignmentModifier.Align => if args.size == 1 then return (← decodeNat? args[0]!).map .Align else return none
  | some ``RawAlignmentModifier.Pack => if args.size == 1 then return (← decodeNat? args[0]!).map .Pack else return none
  | _ => return none

private partial def decodeRawReprOptions? (e : Expr) : MetaM (Option RawReprOptions) := do
  let e ← unfoldNonCtor [``RawReprOptions.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``RawReprOptions.mk && args.size == 4 then
    let some reprAlgo ← decodeRawReprAlgorithm? args[0]! | return none
    let some alignModif ← decodeOption? decodeRawAlignmentModifier? args[1]! | return none
    let some transparent ← decodeBool? args[2]! | return none
    let some explicitDiscrType ← decodeOption? decodeIntegerTy? args[3]! | return none
    return some { reprAlgo := reprAlgo, alignModif := alignModif, transparent := transparent, explicitDiscrType := explicitDiscrType }
  return none

private partial def decodeRawLayout? (e : Expr) : MetaM (Option RawLayout) := do
  let e ← unfoldNonCtor [``RawLayout.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``RawLayout.mk && args.size == 7 then
    let some size ← decodeOption? decodeNat? args[0]! | return none
    let some align ← decodeOption? decodeNat? args[1]! | return none
    let some discriminator ← decodeOption? decodeRawDiscriminator? args[2]! | return none
    let some inhabited ← decodeInhabitedPred? args[3]! | return none
    let some variantLayouts ← decodeList? (decodeOption? decodeRawVariantLayout?) args[4]! | return none
    let some unionChunks ← decodeOption? (decodeList? (decodeProd? decodeNat? decodeNat?)) args[5]! | return none
    let some repr ← decodeRawReprOptions? args[6]! | return none
    return some { size := size, align := align, discriminator := discriminator, inhabited := inhabited, variantLayouts := variantLayouts, unionChunks := unionChunks, repr := repr }
  return none

private partial def decodeGenericParams? (e : Expr) : MetaM (Option GenericParams) := do
  let e ← unfoldNonCtor [``GenericParams.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``GenericParams.mk && args.size == 9 then
    let some numRegions ← decodeNat? args[0]! | return none
    let some numTypes ← decodeNat? args[1]! | return none
    let some numConsts ← decodeNat? args[2]! | return none
    let some numTraitClauses ← decodeNat? args[3]! | return none
    let some regionsOutlive ← decodeList? (decodeProd? decodeRegion? decodeRegion?) args[4]! | return none
    let some typesOutlive ← decodeList? (decodeProd? decodeTy? decodeRegion?) args[5]! | return none
    let some traitClauseRegionBinders ← decodeList? (decodeProd? decodeNat? (decodeList? (decodeProd? decodeRegion? decodeRegion?))) args[6]! | return none
    let some regionsOutliveBinders ← decodeList? decodeNat? args[7]! | return none
    let some typesOutliveBinders ← decodeList? decodeNat? args[8]! | return none
    return some { numRegions := numRegions, numTypes := numTypes, numConsts := numConsts, numTraitClauses := numTraitClauses, regionsOutlive := regionsOutlive, typesOutlive := typesOutlive, traitClauseRegionBinders := traitClauseRegionBinders, regionsOutliveBinders := regionsOutliveBinders, typesOutliveBinders := typesOutliveBinders }
  return none

private partial def decodeFieldDecl? (e : Expr) : MetaM (Option FieldDecl) := do
  let e ← unfoldNonCtor [``FieldDecl.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``FieldDecl.mk && args.size == 2 then
    let some name ← decodeString? args[0]! | return none
    let some ty ← decodeTy? args[1]! | return none
    return some { name := name, ty := ty }
  return none

private partial def decodeVariantDecl? (e : Expr) : MetaM (Option VariantDecl) := do
  let e ← unfoldNonCtor [``VariantDecl.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``VariantDecl.mk && args.size == 3 then
    let some name ← decodeString? args[0]! | return none
    let some fields ← decodeList? decodeFieldDecl? args[1]! | return none
    let some discriminant ← decodeIntegerValue? args[2]! | return none
    return some { name := name, fields := fields, discriminant := discriminant }
  return none

private partial def decodeTypeDeclKind? (e : Expr) : MetaM (Option TypeDeclKind) := do
  let e ← unfoldNonCtor [``TypeDeclKind.Struct, ``TypeDeclKind.Enum, ``TypeDeclKind.Union,
    ``TypeDeclKind.Opaque, ``TypeDeclKind.Alias, ``TypeDeclKind.Error] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``TypeDeclKind.Struct => if args.size == 1 then return (← decodeList? decodeFieldDecl? args[0]!).map .Struct else return none
  | some ``TypeDeclKind.Enum => if args.size == 1 then return (← decodeList? decodeVariantDecl? args[0]!).map .Enum else return none
  | some ``TypeDeclKind.Union => if args.size == 1 then return (← decodeList? decodeFieldDecl? args[0]!).map .Union else return none
  | some ``TypeDeclKind.Opaque => return some .Opaque
  | some ``TypeDeclKind.Alias => if args.size == 1 then return (← decodeTy? args[0]!).map .Alias else return none
  | some ``TypeDeclKind.Error => if args.size == 1 then return (← decodeString? args[0]!).map .Error else return none
  | _ => return none

private partial def decodeRawPtrMetadata? (e : Expr) : MetaM (Option RawPtrMetadata) := do
  let e ← unfoldNonCtor [``RawPtrMetadata.None, ``RawPtrMetadata.Length,
    ``RawPtrMetadata.VTable, ``RawPtrMetadata.InheritFrom] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``RawPtrMetadata.None => return some .None
  | some ``RawPtrMetadata.Length => return some .Length
  | some ``RawPtrMetadata.VTable => if args.size == 1 then return (← decodeNat? args[0]!).map .VTable else return none
  | some ``RawPtrMetadata.InheritFrom => if args.size == 1 then return (← decodeTy? args[0]!).map .InheritFrom else return none
  | _ => return none

private partial def decodeTypeDecl? (e : Expr) : MetaM (Option TypeDecl) := do
  let e ← unfoldNonCtor [``TypeDecl.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``TypeDecl.mk && args.size == 15 then
    let some id ← decodeNat? args[0]! | return none
    let some itemMeta ← decodeItemMeta? args[1]! | return none
    let some generics ← decodeGenericParams? args[2]! | return none
    let some kind ← decodeTypeDeclKind? args[3]! | return none
    let some layouts ← decodeList? (decodeProd? decodeString? decodeRawLayout?) args[4]! | return none
    let some monoLayouts ← decodeList? (decodeProd? decodeGenericArgs? (decodeList? (decodeProd? decodeString? decodeRawLayout?))) args[5]! | return none
    let some ptrMetadata ← decodeRawPtrMetadata? args[6]! | return none
    let some vtableTraitId ← decodeOption? decodeNat? args[7]! | return none
    let some markerTraits ← decodeOption? decodeMarkerTraits? args[8]! | return none
    let some vtableFields ← decodeList? (decodeProd? decodeString? decodeNat?) args[9]! | return none
    let some isClosure ← decodeBool? args[10]! | return none
    let some isCoroutine ← decodeBool? args[11]! | return none
    let some traitClauseTraitIds ← decodeList? decodeNat? args[12]! | return none
    let some instantiatedGenerics? ← decodeOption? decodeGenericArgs? args[13]! | return none
    let some traitClauses ← decodeList? decodeTraitDeclRef? args[14]! | return none
    return some { id := id, itemMeta := itemMeta, generics := generics, kind := kind, layouts := layouts, monoLayouts := monoLayouts, ptrMetadata := ptrMetadata, vtableTraitId := vtableTraitId, markerTraits := markerTraits, vtableFields := vtableFields, isClosure := isClosure, isCoroutine := isCoroutine, traitClauseTraitIds := traitClauseTraitIds, instantiatedGenerics? := instantiatedGenerics?, traitClauses := traitClauses }
  return none

private partial def decodeTraitMethodSig? (e : Expr) : MetaM (Option TraitMethodSig) := do
  let e ← unfoldNonCtor [``TraitMethodSig.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``TraitMethodSig.mk && args.size == 11 then
    let some inputs ← decodeList? decodeTy? args[0]! | return none
    let some output ← decodeTy? args[1]! | return none
    let some abi ← decodeString? args[2]! | return none
    let some isVariadic ← decodeBool? args[3]! | return none
    let some rustcAlign? ← decodeOption? decodeNat? args[4]! | return none
    let some boundRegions ← decodeNat? args[5]! | return none
    let some regionsOutlive ← decodeList? (decodeProd? decodeRegion? decodeRegion?) args[6]! | return none
    let some regionsOutliveBinders ← decodeList? decodeNat? args[7]! | return none
    let some numTypes ← decodeNat? args[8]! | return none
    let some numConsts ← decodeNat? args[9]! | return none
    let some numTraitClauses ← decodeNat? args[10]! | return none
    return some { inputs := inputs, output := output, abi := abi, isVariadic := isVariadic, rustcAlign? := rustcAlign?, boundRegions := boundRegions, regionsOutlive := regionsOutlive, regionsOutliveBinders := regionsOutliveBinders, numTypes := numTypes, numConsts := numConsts, numTraitClauses := numTraitClauses }
  return none

private partial def decodeTraitDecl? (e : Expr) : MetaM (Option TraitDecl) := do
  let e ← unfoldNonCtor [``TraitDecl.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``TraitDecl.mk && args.size == 13 then
    let some id ← decodeNat? args[0]! | return none
    let some itemMeta ← decodeItemMeta? args[1]! | return none
    let some methods ← decodeList? decodeString? args[2]! | return none
    let some vtableMethodSlots ← decodeOption? (decodeList? decodeNat?) args[3]! | return none
    let some methodSigs ← decodeList? (decodeOption? decodeTraitMethodSig?) args[4]! | return none
    let some vtableMethodMap ← decodeList? (decodeProd? decodeNat? decodeNat?) args[5]! | return none
    let some superTraitSlots ← decodeList? (decodeProd? decodeNat? (decodeProd? decodeNat? decodeNat?)) args[6]! | return none
    let some dropSlot? ← decodeOption? decodeNat? args[7]! | return none
    let some impliedSelfClauses ← decodeList? (decodeProd? decodeNat? decodeNat?) args[8]! | return none
    let some generics ← decodeGenericParams? args[9]! | return none
    let some traitClauses ← decodeList? decodeTraitDeclRef? args[10]! | return none
    let some traitClauseRegionBinders ← decodeList? (decodeProd? decodeNat? (decodeList? (decodeProd? decodeRegion? decodeRegion?))) args[11]! | return none
    let some impliedClauses ← decodeList? decodeTraitDeclRef? args[12]! | return none
    return some { id := id, itemMeta := itemMeta, methods := methods, vtableMethodSlots := vtableMethodSlots, methodSigs := methodSigs, vtableMethodMap := vtableMethodMap, superTraitSlots := superTraitSlots, dropSlot? := dropSlot?, impliedSelfClauses := impliedSelfClauses, generics := generics, traitClauses := traitClauses, traitClauseRegionBinders := traitClauseRegionBinders, impliedClauses := impliedClauses }
  return none

private partial def decodeTraitImpl? (e : Expr) : MetaM (Option TraitImpl) := do
  let e ← unfoldNonCtor [``TraitImpl.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``TraitImpl.mk && args.size == 22 then
    let some id ← decodeNat? args[0]! | return none
    let some itemMeta ← decodeItemMeta? args[1]! | return none
    let some traitId ← decodeNat? args[2]! | return none
    let some isBuiltin ← decodeBool? args[3]! | return none
    let some isNegative ← decodeBool? args[4]! | return none
    let some hasRegionOrTypeConstraint ← decodeBool? args[5]! | return none
    let some implTypeArgs ← decodeList? decodeTy? args[6]! | return none
    let some generics ← decodeGenericParams? args[7]! | return none
    let some traitClauses ← decodeList? decodeTraitDeclRef? args[8]! | return none
    let some impliedTraitRefs ← decodeList? decodeTraitRef? args[9]! | return none
    let some types ← decodeList? (decodeProd? decodeNat? decodeTy?) args[10]! | return none
    let some typeClauses ← decodeList? (decodeProd? decodeNat? (decodeList? decodeTraitRef?)) args[11]! | return none
    let some consts ← decodeList? (decodeProd? decodeNat? (decodeProd? decodeNat? decodeGenericArgs?)) args[12]! | return none
    let some methods ← decodeList? (decodeProd? decodeNat? decodeFnPtr?) args[13]! | return none
    let some vtableGlobalId ← decodeOption? decodeNat? args[14]! | return none
    let some implRegions ← decodeList? decodeRegion? args[15]! | return none
    let some methodRegionBinders ← decodeList? (decodeProd? decodeNat? (decodeProd? decodeNat? (decodeList? (decodeProd? decodeRegion? decodeRegion?)))) args[16]! | return none
    let some traitClauseRegionBinders ← decodeList? (decodeProd? decodeNat? (decodeList? (decodeProd? decodeRegion? decodeRegion?))) args[17]! | return none
    let some typeRegionBinders ← decodeList? (decodeProd? decodeNat? (decodeProd? decodeNat? (decodeList? (decodeProd? decodeRegion? decodeRegion?)))) args[18]! | return none
    let some methodOutliveBinders ← decodeList? (decodeProd? decodeNat? (decodeList? decodeNat?)) args[19]! | return none
    let some typeOutliveBinders ← decodeList? (decodeProd? decodeNat? (decodeList? decodeNat?)) args[20]! | return none
    let some implConstArgs ← decodeList? decodeConstExpr? args[21]! | return none
    return some { id := id, itemMeta := itemMeta, traitId := traitId, isBuiltin := isBuiltin, isNegative := isNegative, hasRegionOrTypeConstraint := hasRegionOrTypeConstraint, implTypeArgs := implTypeArgs, generics := generics, traitClauses := traitClauses, impliedTraitRefs := impliedTraitRefs, types := types, typeClauses := typeClauses, consts := consts, methods := methods, vtableGlobalId := vtableGlobalId, implRegions := implRegions, methodRegionBinders := methodRegionBinders, traitClauseRegionBinders := traitClauseRegionBinders, typeRegionBinders := typeRegionBinders, methodOutliveBinders := methodOutliveBinders, typeOutliveBinders := typeOutliveBinders, implConstArgs := implConstArgs }
  return none

private partial def decodeVTableSuperTarget? (e : Expr) : MetaM (Option VTableSuperTarget) := do
  let e ← unfoldNonCtor [``VTableSuperTarget.Global, ``VTableSuperTarget.TraitRef] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``VTableSuperTarget.Global =>
    if args.size == 2 then
      let some gid ← decodeNat? args[0]! | return none
      let some g ← decodeGenericArgs? args[1]! | return none
      return some (.Global gid g)
    else return none
  | some ``VTableSuperTarget.TraitRef =>
    if args.size == 1 then return (← decodeTraitRef? args[0]!).map .TraitRef else return none
  | _ => return none

private partial def decodeGlobalDecl? (e : Expr) : MetaM (Option GlobalDecl) := do
  let e ← unfoldNonCtor [``GlobalDecl.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``GlobalDecl.mk && args.size == 19 then
    let some id ← decodeNat? args[0]! | return none
    let some itemMeta ← decodeItemMeta? args[1]! | return none
    let some generics ← decodeGenericParams? args[2]! | return none
    let some ty ← decodeTy? args[3]! | return none
    let some bytes ← decodeOption? (decodeList? (decodeOption? decodeUInt8?)) args[4]! | return none
    let some relocations ← decodeList? decodeGlobalReloc? args[5]! | return none
    let some align ← decodeOption? decodeNat? args[6]! | return none
    let some ptrMetadata ← decodeOption? decodeConstExpr? args[7]! | return none
    let some isVTable ← decodeBool? args[8]! | return none
    let some isStatic ← decodeBool? args[9]! | return none
    let some isThreadLocal ← decodeBool? args[10]! | return none
    let some vtableSelfTy ← decodeOption? decodeTy? args[11]! | return none
    let some vtableTraitDeclId ← decodeOption? decodeNat? args[12]! | return none
    let some vtableMethods ← decodeList? (decodeProd? decodeNat? decodeFnPtr?) args[13]! | return none
    let some vtableSuperTraits ← decodeList? (decodeProd? decodeNat? (decodeProd? decodeNat? decodeVTableSuperTarget?)) args[14]! | return none
    let some initFun? ← decodeOption? decodeNat? args[15]! | return none
    let some initGenerics? ← decodeOption? decodeGenericArgs? args[16]! | return none
    let some value? ← decodeOption? decodeConstExpr? args[17]! | return none
    let some isCtfeOrRawMem ← decodeBool? args[18]! | return none
    return some { id := id, itemMeta := itemMeta, generics := generics, ty := ty, bytes := bytes, relocations := relocations, align := align, ptrMetadata := ptrMetadata, isVTable := isVTable, isStatic := isStatic, isThreadLocal := isThreadLocal, vtableSelfTy := vtableSelfTy, vtableTraitDeclId := vtableTraitDeclId, vtableMethods := vtableMethods, vtableSuperTraits := vtableSuperTraits, initFun? := initFun?, initGenerics? := initGenerics?, value? := value?, isCtfeOrRawMem := isCtfeOrRawMem }
  return none

private partial def decodeUnsizingMetadata? (e : Expr) : MetaM (Option UnsizingMetadata) := do
  let e ← unfoldNonCtor [``UnsizingMetadata.Length, ``UnsizingMetadata.VTable,
    ``UnsizingMetadata.VTableUpcast, ``UnsizingMetadata.UnsizeClause,
    ``UnsizingMetadata.CoerceUnsizedClause, ``UnsizingMetadata.Unknown] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``UnsizingMetadata.Length => if args.size == 1 then return (← decodeConstExpr? args[0]!).map .Length else return none
  | some ``UnsizingMetadata.VTable =>
    if args.size == 2 then
      let some tr ← decodeTraitRef? args[0]! | return none
      let some vt ← decodeConstExpr? args[1]! | return none
      return some (.VTable tr vt)
    else return none
  | some ``UnsizingMetadata.VTableUpcast => if args.size == 1 then return (← decodeList? decodeNat? args[0]!).map .VTableUpcast else return none
  | some ``UnsizingMetadata.UnsizeClause => if args.size == 1 then return (← decodeTraitRef? args[0]!).map .UnsizeClause else return none
  | some ``UnsizingMetadata.CoerceUnsizedClause => if args.size == 1 then return (← decodeTraitRef? args[0]!).map .CoerceUnsizedClause else return none
  | some ``UnsizingMetadata.Unknown => return some .Unknown
  | _ => return none

private partial def decodeCastKind? (e : Expr) : MetaM (Option CastKind) := do
  let e ← unfoldNonCtor [``CastKind.Scalar, ``CastKind.RawPtr, ``CastKind.FnPtr, ``CastKind.Unsize,
    ``CastKind.Transmute, ``CastKind.Concretize, ``CastKind.Other] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``CastKind.Scalar => if args.size == 1 then return (← decodeScalarTy? args[0]!).map .Scalar else return none
  | some ``CastKind.RawPtr => if args.size == 1 then return (← decodeTy? args[0]!).map .RawPtr else return none
  | some ``CastKind.FnPtr => if args.size == 1 then return (← decodeTy? args[0]!).map .FnPtr else return none
  | some ``CastKind.Unsize =>
    if args.size == 3 then
      let some t ← decodeTy? args[0]! | return none
      let some m ← decodeUnsizingMetadata? args[1]! | return none
      let some p ← decodeList? decodeNat? args[2]! | return none
      return some (.Unsize t m p)
    else return none
  | some ``CastKind.Transmute => if args.size == 1 then return (← decodeTy? args[0]!).map .Transmute else return none
  | some ``CastKind.Concretize =>
    if args.size == 2 then
      let some t ← decodeTy? args[0]! | return none
      let some p ← decodeList? decodeNat? args[1]! | return none
      return some (.Concretize t p)
    else return none
  | some ``CastKind.Other => if args.size == 1 then return (← decodeString? args[0]!).map .Other else return none
  | _ => return none

private partial def decodeUnOp? (e : Expr) : MetaM (Option UnOp) := do
  let e ← unfoldNonCtor [``UnOp.Not, ``UnOp.Neg, ``UnOp.Cast, ``UnOp.PtrMetadata, ``UnOp.VTableLookup] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``UnOp.Not => return some .Not
  | some ``UnOp.Neg => if args.size == 1 then return (← decodeOverflowMode? args[0]!).map .Neg else return none
  | some ``UnOp.Cast => if args.size == 1 then return (← decodeCastKind? args[0]!).map .Cast else return none
  | some ``UnOp.PtrMetadata => return some .PtrMetadata
  | some ``UnOp.VTableLookup =>
    if args.size == 2 then
      let some tref ← decodeTypeDeclRef? args[0]! | return none
      let some fk ← decodeString? args[1]! | return none
      return some (.VTableLookup tref fk)
    else return none
  | _ => return none

private partial def decodeNullOp? (e : Expr) : MetaM (Option NullOp) := do
  let e ← unfoldNonCtor [``NullOp.SizeOf, ``NullOp.AlignOf, ``NullOp.OffsetOf, ``NullOp.UbChecks,
    ``NullOp.ContractChecks, ``NullOp.OverflowChecks] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``NullOp.SizeOf => return some .SizeOf
  | some ``NullOp.AlignOf => return some .AlignOf
  | some ``NullOp.OffsetOf => if args.size == 1 then return (← decodeList? (decodeProd? decodeNat? decodeNat?) args[0]!).map .OffsetOf else return none
  | some ``NullOp.UbChecks => return some .UbChecks
  | some ``NullOp.ContractChecks => return some .ContractChecks
  | some ``NullOp.OverflowChecks => return some .OverflowChecks
  | _ => return none

private partial def decodeAggregateKind? (e : Expr) : MetaM (Option AggregateKind) := do
  let e ← unfoldNonCtor [``AggregateKind.Adt, ``AggregateKind.Array, ``AggregateKind.RawPtr] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``AggregateKind.Adt =>
    if args.size == 3 then
      let some r ← decodeTypeDeclRef? args[0]! | return none
      let some v ← decodeOption? decodeNat? args[1]! | return none
      let some f ← decodeOption? decodeNat? args[2]! | return none
      return some (.Adt r v f)
    else return none
  | some ``AggregateKind.Array =>
    if args.size == 2 then
      let some t ← decodeTy? args[0]! | return none
      let some c ← decodeConstExpr? args[1]! | return none
      return some (.Array t c)
    else return none
  | some ``AggregateKind.RawPtr =>
    if args.size == 2 then
      let some t ← decodeTy? args[0]! | return none
      let some k ← decodeRefKind? args[1]! | return none
      return some (.RawPtr t k)
    else return none
  | _ => return none

mutual
  private partial def decodeProjectionElem? (e : Expr) : MetaM (Option ProjectionElem) := do
    let e ← unfoldNonCtor [``ProjectionElem.Deref, ``ProjectionElem.Field, ``ProjectionElem.Index,
      ``ProjectionElem.Subslice, ``ProjectionElem.Offset, ``ProjectionElem.PtrMetadata] e
    let args := e.getAppArgs
    match e.getAppFn.constName? with
    | some ``ProjectionElem.Deref => return some .Deref
    | some ``ProjectionElem.Field =>
      if args.size == 2 then
        let some v ← decodeOption? decodeNat? args[0]! | return none
        let some f ← decodeNat? args[1]! | return none
        return some (.Field v f)
      else return none
    | some ``ProjectionElem.Index =>
      if args.size == 2 then
        let some op ← decodeOperand? args[0]! | return none
        let some fe ← decodeBool? args[1]! | return none
        return some (.Index op fe)
      else return none
    | some ``ProjectionElem.Subslice =>
      if args.size == 3 then
        let some op1 ← decodeOperand? args[0]! | return none
        let some op2 ← decodeOperand? args[1]! | return none
        let some fe ← decodeBool? args[2]! | return none
        return some (.Subslice op1 op2 fe)
      else return none
    | some ``ProjectionElem.Offset =>
      if args.size == 2 then
        let some op ← decodeOperand? args[0]! | return none
        let some ib ← decodeBool? args[1]! | return none
        return some (.Offset op ib)
      else return none
    | some ``ProjectionElem.PtrMetadata => return some .PtrMetadata
    | _ => return none

  private partial def decodePlaceKind? (e : Expr) : MetaM (Option PlaceKind) := do
    let e ← unfoldNonCtor [``PlaceKind.Local, ``PlaceKind.Global, ``PlaceKind.Projection] e
    let args := e.getAppArgs
    match e.getAppFn.constName? with
    | some ``PlaceKind.Local => if args.size == 1 then return (← decodeNat? args[0]!).map .Local else return none
    | some ``PlaceKind.Global =>
      if args.size == 2 then
        let some id ← decodeNat? args[0]! | return none
        let some g ← decodeGenericArgs? args[1]! | return none
        return some (.Global id g)
      else return none
    | some ``PlaceKind.Projection =>
      if args.size == 2 then
        let some base ← decodePlace? args[0]! | return none
        let some elem ← decodeProjectionElem? args[1]! | return none
        return some (.Projection base elem)
      else return none
    | _ => return none

  private partial def decodePlace? (e : Expr) : MetaM (Option MiniRust.LLBC.Reg.Place) := do
    let e ← unfoldNonCtor [``MiniRust.LLBC.Reg.Place.mk] e
    let args := e.getAppArgs
    if e.getAppFn.isConstOf ``MiniRust.LLBC.Reg.Place.mk && args.size == 2 then
      let some kind ← decodePlaceKind? args[0]! | return none
      let some ty ← decodeTy? args[1]! | return none
      return some { kind := kind, ty := ty }
    return none

  private partial def decodeOperand? (e : Expr) : MetaM (Option Operand) := do
    let e ← unfoldNonCtor [``Operand.Copy, ``Operand.Move, ``Operand.Const] e
    let args := e.getAppArgs
    match e.getAppFn.constName? with
    | some ``Operand.Copy => if args.size == 1 then return (← decodePlace? args[0]!).map .Copy else return none
    | some ``Operand.Move => if args.size == 1 then return (← decodePlace? args[0]!).map .Move else return none
    | some ``Operand.Const => if args.size == 1 then return (← decodeConstExpr? args[0]!).map .Const else return none
    | _ => return none
end

private partial def decodeRvalue? (e : Expr) : MetaM (Option Rvalue) := do
  let e ← unfoldNonCtor [``Rvalue.Use, ``Rvalue.Ref, ``Rvalue.RawPtr, ``Rvalue.BinaryOp,
    ``Rvalue.UnaryOp, ``Rvalue.NullaryOp, ``Rvalue.Discriminant, ``Rvalue.Aggregate,
    ``Rvalue.Len, ``Rvalue.Repeat, ``Rvalue.ShallowInitBox, ``Rvalue.Unsupported] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``Rvalue.Use =>
    if args.size == 2 then
      let some op ← decodeOperand? args[0]! | return none
      let some wr ← decodeBool? args[1]! | return none
      return some (.Use op wr)
    else return none
  | some ``Rvalue.Ref =>
    if args.size == 2 then
      let some p ← decodePlace? args[0]! | return none
      let some k ← decodeBorrowKind? args[1]! | return none
      return some (.Ref p k)
    else return none
  | some ``Rvalue.RawPtr =>
    if args.size == 2 then
      let some p ← decodePlace? args[0]! | return none
      let some k ← decodeRefKind? args[1]! | return none
      return some (.RawPtr p k)
    else return none
  | some ``Rvalue.BinaryOp =>
    if args.size == 3 then
      let some op ← decodeBinOp? args[0]! | return none
      let some l ← decodeOperand? args[1]! | return none
      let some r ← decodeOperand? args[2]! | return none
      return some (.BinaryOp op l r)
    else return none
  | some ``Rvalue.UnaryOp =>
    if args.size == 2 then
      let some op ← decodeUnOp? args[0]! | return none
      let some x ← decodeOperand? args[1]! | return none
      return some (.UnaryOp op x)
    else return none
  | some ``Rvalue.NullaryOp =>
    if args.size == 2 then
      let some op ← decodeNullOp? args[0]! | return none
      let some ty ← decodeTy? args[1]! | return none
      return some (.NullaryOp op ty)
    else return none
  | some ``Rvalue.Discriminant => if args.size == 1 then return (← decodePlace? args[0]!).map .Discriminant else return none
  | some ``Rvalue.Aggregate =>
    if args.size == 2 then
      let some k ← decodeAggregateKind? args[0]! | return none
      let some ops ← decodeList? decodeOperand? args[1]! | return none
      return some (.Aggregate k ops)
    else return none
  | some ``Rvalue.Len =>
    if args.size == 3 then
      let some p ← decodePlace? args[0]! | return none
      let some ty ← decodeTy? args[1]! | return none
      let some sz ← decodeOption? decodeConstExpr? args[2]! | return none
      return some (.Len p ty sz)
    else return none
  | some ``Rvalue.Repeat =>
    if args.size == 3 then
      let some v ← decodeOperand? args[0]! | return none
      let some et ← decodeTy? args[1]! | return none
      let some c ← decodeConstExpr? args[2]! | return none
      return some (.Repeat v et c)
    else return none
  | some ``Rvalue.ShallowInitBox =>
    if args.size == 2 then
      let some op ← decodeOperand? args[0]! | return none
      let some ty ← decodeTy? args[1]! | return none
      return some (.ShallowInitBox op ty)
    else return none
  | some ``Rvalue.Unsupported => if args.size == 1 then return (← decodeString? args[0]!).map .Unsupported else return none
  | _ => return none

private partial def decodeFnOperand? (e : Expr) : MetaM (Option FnOperand) := do
  let e ← unfoldNonCtor [``FnOperand.Regular, ``FnOperand.Move, ``FnOperand.Const] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``FnOperand.Regular => if args.size == 1 then return (← decodeFnPtr? args[0]!).map .Regular else return none
  | some ``FnOperand.Move => if args.size == 1 then return (← decodePlace? args[0]!).map .Move else return none
  | some ``FnOperand.Const => if args.size == 1 then return (← decodeConstExpr? args[0]!).map .Const else return none
  | _ => return none

private partial def decodeCall? (e : Expr) : MetaM (Option MiniRust.LLBC.Reg.Call) := do
  let e ← unfoldNonCtor [``MiniRust.LLBC.Reg.Call.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``MiniRust.LLBC.Reg.Call.mk && args.size == 2 then
    let some func ← decodeFnOperand? args[0]! | return none
    let some cargs ← decodeList? decodeOperand? args[1]! | return none
    return some { func := func, args := cargs }
  return none

private partial def decodeDropKind? (e : Expr) : MetaM (Option DropKind) := do
  let e ← unfoldNonCtor [``DropKind.Precise, ``DropKind.Conditional] e
  match e.getAppFn.constName? with
  | some ``DropKind.Precise => return some .Precise
  | some ``DropKind.Conditional => return some .Conditional
  | _ => return none

private partial def decodeAssertData? (e : Expr) : MetaM (Option AssertData) := do
  let e ← unfoldNonCtor [``AssertData.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``AssertData.mk && args.size == 3 then
    let some cond ← decodeOperand? args[0]! | return none
    let some expected ← decodeBool? args[1]! | return none
    let some onFailureIsUb ← decodeBool? args[2]! | return none
    return some { cond := cond, expected := expected, onFailureIsUb := onFailureIsUb }
  return none

private partial def decodeSwitchData? (e : Expr) : MetaM (Option SwitchData) := do
  let e ← unfoldNonCtor [``SwitchData.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``SwitchData.mk && args.size == 3 then
    let some scrutinee ← decodeOperand? args[0]! | return none
    let some branches ← decodeList? (decodeProd? decodeConstExpr? decodeNat?) args[1]! | return none
    let some fallback ← decodeNat? args[2]! | return none
    return some { scrutinee := scrutinee, branches := branches, fallback := fallback }
  return none

mutual
  private partial def decodeBlock? (e : Expr) : MetaM (Option Block) := do
    let e ← unfoldNonCtor [``Block.mk] e
    let args := e.getAppArgs
    if e.getAppFn.isConstOf ``Block.mk && args.size == 1 then
      return (← decodeList? decodeStatement? args[0]!).map fun stmts => { statements := stmts }
    return none

  private partial def decodeStatement? (e : Expr) : MetaM (Option MiniRust.LLBC.Reg.Statement) := do
    let e ← unfoldNonCtor [``MiniRust.LLBC.Reg.Statement.Assign, ``MiniRust.LLBC.Reg.Statement.SetDiscriminant,
      ``MiniRust.LLBC.Reg.Statement.StorageLive, ``MiniRust.LLBC.Reg.Statement.StorageDead,
      ``MiniRust.LLBC.Reg.Statement.PlaceMention, ``MiniRust.LLBC.Reg.Statement.Drop,
      ``MiniRust.LLBC.Reg.Statement.Assert, ``MiniRust.LLBC.Reg.Statement.Call,
      ``MiniRust.LLBC.Reg.Statement.Panic, ``MiniRust.LLBC.Reg.Statement.Switch,
      ``MiniRust.LLBC.Reg.Statement.Loop, ``MiniRust.LLBC.Reg.Statement.Break,
      ``MiniRust.LLBC.Reg.Statement.Continue, ``MiniRust.LLBC.Reg.Statement.UnwindTerminate,
      ``MiniRust.LLBC.Reg.Statement.UnwindResume, ``MiniRust.LLBC.Reg.Statement.Return,
      ``MiniRust.LLBC.Reg.Statement.UndefinedBehavior, ``MiniRust.LLBC.Reg.Statement.Nop,
      ``MiniRust.LLBC.Reg.Statement.Unsupported] e
    let args := e.getAppArgs
    match e.getAppFn.constName? with
    | some ``MiniRust.LLBC.Reg.Statement.Assign =>
      if args.size == 2 then
        let some d ← decodePlace? args[0]! | return none
        let some r ← decodeRvalue? args[1]! | return none
        return some (.Assign d r)
      else return none
    | some ``MiniRust.LLBC.Reg.Statement.SetDiscriminant =>
      if args.size == 2 then
        let some d ← decodePlace? args[0]! | return none
        let some v ← decodeNat? args[1]! | return none
        return some (.SetDiscriminant d v)
      else return none
    | some ``MiniRust.LLBC.Reg.Statement.StorageLive => if args.size == 1 then return (← decodeNat? args[0]!).map .StorageLive else return none
    | some ``MiniRust.LLBC.Reg.Statement.StorageDead => if args.size == 1 then return (← decodeNat? args[0]!).map .StorageDead else return none
    | some ``MiniRust.LLBC.Reg.Statement.PlaceMention => if args.size == 1 then return (← decodePlace? args[0]!).map .PlaceMention else return none
    | some ``MiniRust.LLBC.Reg.Statement.Drop =>
      if args.size == 4 then
        let some p ← decodePlace? args[0]! | return none
        let some fp ← decodeFnPtr? args[1]! | return none
        let some k ← decodeDropKind? args[2]! | return none
        let some uw ← decodeBlock? args[3]! | return none
        return some (.Drop p fp k uw)
      else return none
    | some ``MiniRust.LLBC.Reg.Statement.Assert =>
      if args.size == 2 then
        let some d ← decodeAssertData? args[0]! | return none
        let some uw ← decodeBlock? args[1]! | return none
        return some (.Assert d uw)
      else return none
    | some ``MiniRust.LLBC.Reg.Statement.Call =>
      if args.size == 3 then
        let some c ← decodeCall? args[0]! | return none
        let some d ← decodePlace? args[1]! | return none
        let some uw ← decodeBlock? args[2]! | return none
        return some (.Call c d uw)
      else return none
    | some ``MiniRust.LLBC.Reg.Statement.Panic =>
      if args.size == 2 then
        let some c ← decodeCall? args[0]! | return none
        let some uw ← decodeBlock? args[1]! | return none
        return some (.Panic c uw)
      else return none
    | some ``MiniRust.LLBC.Reg.Statement.Switch =>
      if args.size == 2 then
        let some d ← decodeSwitchData? args[0]! | return none
        let some bs ← decodeList? decodeBlock? args[1]! | return none
        return some (.Switch d bs)
      else return none
    | some ``MiniRust.LLBC.Reg.Statement.Loop => if args.size == 1 then return (← decodeBlock? args[0]!).map .Loop else return none
    | some ``MiniRust.LLBC.Reg.Statement.Break => if args.size == 1 then return (← decodeNat? args[0]!).map .Break else return none
    | some ``MiniRust.LLBC.Reg.Statement.Continue => if args.size == 1 then return (← decodeNat? args[0]!).map .Continue else return none
    | some ``MiniRust.LLBC.Reg.Statement.UnwindTerminate => if args.size == 1 then return (← decodeNat? args[0]!).map .UnwindTerminate else return none
    | some ``MiniRust.LLBC.Reg.Statement.UnwindResume => return some .UnwindResume
    | some ``MiniRust.LLBC.Reg.Statement.Return => return some .Return
    | some ``MiniRust.LLBC.Reg.Statement.UndefinedBehavior => return some .UndefinedBehavior
    | some ``MiniRust.LLBC.Reg.Statement.Nop => return some .Nop
    | some ``MiniRust.LLBC.Reg.Statement.Unsupported => if args.size == 1 then return (← decodeString? args[0]!).map .Unsupported else return none
    | _ => return none
end

private partial def decodeLocalDecl? (e : Expr) : MetaM (Option MiniRust.LLBC.Reg.LocalDecl) := do
  let e ← unfoldNonCtor [``LocalDecl.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``LocalDecl.mk && args.size == 3 then
    let some index ← decodeNat? args[0]! | return none
    let some name ← decodeOption? decodeString? args[1]! | return none
    let some ty ← decodeTy? args[2]! | return none
    return some { index := index, name := name, ty := ty }
  return none

private partial def decodeStructuredBody? (e : Expr) : MetaM (Option StructuredBody) := do
  let e ← unfoldNonCtor [``StructuredBody.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``StructuredBody.mk && args.size == 3 then
    let some argCount ← decodeNat? args[0]! | return none
    let some locals ← decodeList? decodeLocalDecl? args[1]! | return none
    let some body ← decodeBlock? args[2]! | return none
    return some { argCount := argCount, locals := locals, body := body }
  return none

private partial def decodeFunSig? (e : Expr) : MetaM (Option FunSig) := do
  let e ← unfoldNonCtor [``FunSig.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``FunSig.mk && args.size == 5 then
    let some isUnsafe ← decodeBool? args[0]! | return none
    let some abi ← decodeString? args[1]! | return none
    let some inputs ← decodeList? decodeTy? args[2]! | return none
    let some output ← decodeTy? args[3]! | return none
    let some isVariadic ← decodeBool? args[4]! | return none
    return some { isUnsafe := isUnsafe, abi := abi, inputs := inputs, output := output, isVariadic := isVariadic }
  return none

private partial def decodeFunDecl? (e : Expr) : MetaM (Option FunDecl) := do
  let e ← unfoldNonCtor [``FunDecl.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``FunDecl.mk && args.size == 16 then
    let some id ← decodeNat? args[0]! | return none
    let some itemMeta ← decodeItemMeta? args[1]! | return none
    let some generics ← decodeGenericParams? args[2]! | return none
    let some traitClauseIds ← decodeList? decodeNat? args[3]! | return none
    let some signature ← decodeFunSig? args[4]! | return none
    let some body ← decodeOption? decodeStructuredBody? args[5]! | return none
    let some intrinsicName ← decodeOption? decodeString? args[6]! | return none
    let some intrinsicFallback? ← decodeOption? (decodeProd? decodeNat? decodeGenericArgs?) args[7]! | return none
    let some isGlobalInitializer ← decodeBool? args[8]! | return none
    let some isVTableShim ← decodeBool? args[9]! | return none
    let some isLinkedCustomExtern ← decodeBool? args[10]! | return none
    let some traitImplId? ← decodeOption? decodeNat? args[11]! | return none
    let some traitDeclId? ← decodeOption? decodeNat? args[12]! | return none
    let some intrinsicFallbackIsSpec ← decodeBool? args[13]! | return none
    let some isRustcStdInternalExtern ← decodeBool? args[14]! | return none
    let some isUnlinkedExtern ← decodeBool? args[15]! | return none
    return some { id := id, itemMeta := itemMeta, generics := generics, traitClauseIds := traitClauseIds, signature := signature, body := body, intrinsicName := intrinsicName, intrinsicFallback? := intrinsicFallback?, isGlobalInitializer := isGlobalInitializer, isVTableShim := isVTableShim, isLinkedCustomExtern := isLinkedCustomExtern, traitImplId? := traitImplId?, traitDeclId? := traitDeclId?, intrinsicFallbackIsSpec := intrinsicFallbackIsSpec, isRustcStdInternalExtern := isRustcStdInternalExtern, isUnlinkedExtern := isUnlinkedExtern }
  return none

private partial def decodeRuntimeChecks? (e : Expr) : MetaM (Option RuntimeChecks) := do
  let e ← unfoldNonCtor [``RuntimeChecks.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``RuntimeChecks.mk && args.size == 3 then
    let some ubChecks ← decodeBool? args[0]! | return none
    let some overflowChecks ← decodeBool? args[1]! | return none
    let some contractChecks ← decodeBool? args[2]! | return none
    return some { ubChecks := ubChecks, overflowChecks := overflowChecks, contractChecks := contractChecks }
  return none

private partial def decodeConstPlaceRoot? (e : Expr) : MetaM (Option ConstPlaceRoot) := do
  let e ← unfoldNonCtor [``ConstPlaceRoot.global, ``ConstPlaceRoot.value, ``ConstPlaceRoot.fnPtr] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``ConstPlaceRoot.global =>
    if args.size == 2 then
      let some id ← decodeNat? args[0]! | return none
      let some g ← decodeGenericArgs? args[1]! | return none
      return some (.global id g)
    else return none
  | some ``ConstPlaceRoot.value =>
    if args.size == 1 then return (← decodeConstExpr? args[0]!).map .value else return none
  | some ``ConstPlaceRoot.fnPtr =>
    if args.size == 2 then
      let some fn ← decodeFnPtr? args[0]! | return none
      let some fnTy ← decodeTy? args[1]! | return none
      return some (.fnPtr fn fnTy)
    else return none
  | _ => return none

private partial def decodeConstProjElem? (e : Expr) : MetaM (Option ConstProjElem) := do
  let e ← unfoldNonCtor [``ConstProjElem.field, ``ConstProjElem.index, ``ConstProjElem.subslice,
    ``ConstProjElem.offset] e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``ConstProjElem.field =>
    if args.size == 2 then
      let some v ← decodeOption? decodeNat? args[0]! | return none
      let some f ← decodeNat? args[1]! | return none
      return some (.field v f)
    else return none
  | some ``ConstProjElem.index =>
    if args.size == 1 then return (← decodeInt? args[0]!).map .index else return none
  | some ``ConstProjElem.subslice =>
    if args.size == 3 then
      let some f ← decodeInt? args[0]! | return none
      let some t ← decodeInt? args[1]! | return none
      let some fe ← decodeBool? args[2]! | return none
      return some (.subslice f t fe)
    else return none
  | some ``ConstProjElem.offset =>
    if args.size == 3 then
      let some c ← decodeInt? args[0]! | return none
      let some et ← decodeOption? decodeTy? args[1]! | return none
      let some ib ← decodeBool? args[2]! | return none
      return some (.offset c et ib)
    else return none
  | _ => return none

private partial def decodeSynthConstUnsize? (e : Expr) : MetaM (Option SynthConstUnsize) := do
  let e ← unfoldNonCtor [``SynthConstUnsize.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``SynthConstUnsize.mk && args.size == 4 then
    let some inner ← decodeConstExpr? args[0]! | return none
    let some srcTy ← decodeTy? args[1]! | return none
    let some dstTy ← decodeTy? args[2]! | return none
    let some unsizeMeta ← decodeUnsizingMetadata? args[3]! | return none
    return some { inner := inner, srcTy := srcTy, dstTy := dstTy, unsizeMeta := unsizeMeta }
  return none

private partial def decodeSynthConstPtr? (e : Expr) : MetaM (Option SynthConstPtr) := do
  let e ← unfoldNonCtor [``SynthConstPtr.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``SynthConstPtr.mk && args.size == 6 then
    let some isRawPtr ← decodeBool? args[0]! | return none
    let some mutability ← decodeRefKind? args[1]! | return none
    let some root ← decodeConstPlaceRoot? args[2]! | return none
    let some rootTy ← decodeTy? args[3]! | return none
    let some projs ← decodeList? (decodeProd? decodeConstProjElem? decodeTy?) args[4]! | return none
    let some unsizeMeta? ← decodeOption? decodeUnsizingMetadata? args[5]! | return none
    return some { isRawPtr := isRawPtr, mutability := mutability, root := root, rootTy := rootTy, projs := projs, unsizeMeta? := unsizeMeta? }
  return none

/-- Safely decode a reflected `MiniRust.LLBC.Reg.Crate` kernel `Expr` in `MetaM` (zero `unsafe`,
    works on `import_llbc (withRegions := true)` definitions). -/
partial def decodeCrateExpr? (e : Expr) : MetaM (Option Crate) := do
  let e ← unfoldNonCtor [``Crate.mk] e
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``Crate.mk && args.size == 18 then
    let some crateName ← decodeString? args[0]! | return none
    let some charonVersion ← decodeString? args[1]! | return none
    let some hasErrors ← decodeBool? args[2]! | return none
    let some runtimeChecks ← decodeRuntimeChecks? args[3]! | return none
    let some targets ← decodeList? decodeTargetInfo? args[4]! | return none
    let some typeDecls ← decodeArray? (decodeOption? decodeTypeDecl?) args[5]! | return none
    let some funDecls ← decodeArray? (decodeOption? decodeFunDecl?) args[6]! | return none
    let some globalDecls ← decodeArray? (decodeOption? decodeGlobalDecl?) args[7]! | return none
    let some traitDecls ← decodeArray? (decodeOption? decodeTraitDecl?) args[8]! | return none
    let some traitImpls ← decodeArray? (decodeOption? decodeTraitImpl?) args[9]! | return none
    let some customUnpinImpls ← decodeList? decodeTraitImpl? args[10]! | return none
    let some customUnsafeUnpinImpls ← decodeList? decodeTraitImpl? args[11]! | return none
    let some customFreezeImpls ← decodeList? decodeTraitImpl? args[12]! | return none
    let some hasEntryPointField ← decodeBool? args[13]! | return none
    let some entryPoint? ← decodeOption? decodeNat? args[14]! | return none
    let some hasDefaultSpecialization ← decodeBool? args[15]! | return none
    let some synthConstPtrs ← decodeArray? decodeSynthConstPtr? args[16]! | return none
    let some synthConstUnsizeCasts ← decodeArray? decodeSynthConstUnsize? args[17]! | return none
    return some { crateName := crateName, charonVersion := charonVersion, hasErrors := hasErrors, runtimeChecks := runtimeChecks, targets := targets, typeDecls := typeDecls, funDecls := funDecls, globalDecls := globalDecls, traitDecls := traitDecls, traitImpls := traitImpls, customUnpinImpls := customUnpinImpls, customUnsafeUnpinImpls := customUnsafeUnpinImpls, customFreezeImpls := customFreezeImpls, hasEntryPointField := hasEntryPointField, entryPoint? := entryPoint?, hasDefaultSpecialization := hasDefaultSpecialization, synthConstPtrs := synthConstPtrs, synthConstUnsizeCasts := synthConstUnsizeCasts }
  return none

/-- Safely decode a `MiniRust.LLBC.Reg.Crate` constant from the environment without `unsafe`. -/
def decodeCrateConst? (constName : Name) : MetaM (Option Crate) := do
  let env ← getEnv
  let some (.defnInfo val) := env.find? constName | return none
  decodeCrateExpr? val.value

private def isRegularLlbcFile (p : System.FilePath) : IO Bool := do
  return (← p.pathExists) && !(← p.isDir)

private def resolveLlbcFilePath (rawPath : String) : CommandElabM System.FilePath := do
  let fp := System.FilePath.mk rawPath
  if fp.isAbsolute then
    if ← isRegularLlbcFile fp then return fp
    throwError "aeneas_gen_types: file not found `{rawPath}`"
  let mut candidates : Array System.FilePath := #[]
  let srcFile ← getFileName
  let mut dir? := (System.FilePath.mk srcFile).parent
  for _ in [:6] do
    let some dir := dir? | break
    candidates := candidates.push (dir / fp)
    if (← (dir / "lakefile.toml").pathExists) || (← (dir / "lakefile.lean").pathExists) then
      break
    dir? := dir.parent
  candidates := candidates.push fp
  for c in candidates do
    if ← isRegularLlbcFile c then
      return c
  throwError "aeneas_gen_types: file not found `{rawPath}`; tried: {candidates.toList.map toString}"

/-- Load a `MiniRust.LLBC.Reg.Crate` either from a reflected Lean constant (`Sum.inl constName`)
    or from a `.llbc` JSON file on disk (`Sum.inr rawPath`). -/
def loadCrateFromJsonOrConst (src : Sum Name String) : CommandElabM Crate := do
  match src with
  | .inl constName =>
    let some krate ← liftTermElabM (decodeCrateConst? constName)
      | throwError "aeneas_gen_types: failed to safely decode `MiniRust.LLBC.Reg.Crate` constant `{constName}`"
    return krate
  | .inr rawPath =>
    let resolved ← resolveLlbcFilePath rawPath
    let rawJson ← IO.FS.readFile resolved
    let json ← match Lean.Json.parse rawJson with
      | .ok j => pure j
      | .error err => throwError "aeneas_gen_types: JSON parse error in `{resolved}`: {err}"
    match MiniRust.LLBC.Reg.parseLlbcRegJson json with
    | .ok krate => return krate
    | .error err => throwError "aeneas_gen_types: parseLlbcRegJson error in `{resolved}`: {err}"

end SafeCrateDecoder

end Aeneas.Elab
