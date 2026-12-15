import PolyMiniRust.MonoSpec
import Tools.Monomorphize
import Proofs.PolyMiniRust.Proofs
import Proofs.PolyMiniRust.MonoCertBeq
import Proofs.PolyMiniRust.MonoCertExpr
import Proofs.PolyMiniRust.MonoCertStmt

/-!
# Kernel-Checked Monomorphization Certificate Verifier (`checkMonoInst_sound`)

Connects the untrusted monomorphizer certificate (`MonoCert` in `Tools/Monomorphize.lean`)
to the TCB declarative specification (`MonoInst` in `tcb/PolyMiniRust/MonoSpec.lean`):
- `MonoTables.ofCert` (in `MonoCertExpr.lean`)
- `checkMonoInst`: total, kernel-reducible (`Nat.rec` / `List.rec`) certificate checker.
- `checkMonoInst_sound`: zero-sorry, strict-axiom (`propext`, `Classical.choice`, `Quot.sound`)
  soundness theorem `checkMonoInst T bundle mono cert = true → MonoInst T bundle mono`.
-/

namespace MiniRust.Poly

open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty TupleHeadLayout CallingConvention BbKind
  IntUnOp IntBinOp IntBinOpWithOverflow RelOp UnOp BinOp CastOp Constant
  PlaceExpr ValueExpr ArgumentExpr Statement Terminator BasicBlock Function
  Global Relocation VTable Program FnName GlobalName VTableName TraitName TraitMethodName
  LocalName BbName Offset Target)

/-! ## Section 6: `PromotedSubsOk`, `FunInst`, `GlobalInst`, and `VTableInst` -/

def checkPromotedSubsOk (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (pf : PolyFunction) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty)) : Bool :=
  if pf.constInitKind == .None then promotedSubs.isEmpty
  else
    (pf.promotedLocals.all fun (targetLoc, ptPolyId) =>
      match resolvePolyTy? T bundle env ptPolyId with
      | .error _ => false
      | .ok pointeeTy =>
        match pointeeTy.layout? T with
        | some (.Sized sz al) =>
          match promotedSubs.find? (·.1 == targetLoc) with
          | some (tl', bufName, pointeeTy') =>
            tl' == targetLoc &&
            fastEqTy certEqFuel pointeeTy' pointeeTy &&
            match prog.globals.get bufName with
            | some bg => fastEqGlobal bg { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
            | none => false
          | none => false
        | _ => false) &&
    (promotedSubs.all fun (targetLoc, _, pointeeTy) =>
      pf.promotedLocals.any fun (tl, ptPolyId) =>
        tl == targetLoc &&
        match resolvePolyTy? T bundle env ptPolyId with
        | .ok ty' => fastEqTy certEqFuel pointeeTy ty'
        | .error _ => false)

theorem checkPromotedSubsOk_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (pf : PolyFunction) (env : MonoEnv) (promotedSubs : List (Nat × GlobalName × Ty))
    (h : checkPromotedSubsOk T bundle prog pf env promotedSubs = true) :
    PromotedSubsOk T bundle prog pf env promotedSubs := by
  unfold checkPromotedSubsOk at h
  unfold PromotedSubsOk
  cases hcik : (pf.constInitKind == .None)
  · simp only [hcik, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
    rcases h with ⟨hfwd, hrev⟩
    constructor
    · intro targetLoc ptPolyId hmem
      have h1 := hfwd (targetLoc, ptPolyId) hmem
      dsimp only [] at h1
      cases hr : resolvePolyTy? T bundle env ptPolyId with
      | error _ => simp [hr] at h1
      | ok pointeeTy =>
        cases hlay : pointeeTy.layout? T with
        | none => simp [hr, hlay] at h1
        | some lay =>
          cases lay with
          | Slice _ _ | TraitObject _ | Tuple _ _ => simp [hr, hlay] at h1
          | Sized sz al =>
            simp only [hr, hlay] at h1
            cases hf : promotedSubs.find? (·.1 == targetLoc) with
            | none => simp [hf] at h1
            | some sub =>
              rcases sub with ⟨tl', bufName, pointeeTy'⟩
              simp only [hf, Bool.and_eq_true] at h1
              obtain ⟨hsubMem, _⟩ := list_find?_some_mem _ _ hf
              have htl : tl' = targetLoc := beq_iff_eq.mp h1.1.1
              have hty : pointeeTy' = pointeeTy := fastEqTy_eq certEqFuel h1.1.2
              subst htl; subst hty
              cases hbg : prog.globals.get bufName with
              | none => simp [hbg] at h1
              | some bg =>
                simp only [hbg] at h1
                rw [fastEqGlobal_eq h1.2] at hbg
                exact ⟨bufName, pointeeTy', sz, al, hsubMem,
                  by first | rfl | exact hr,
                  by first | rfl | exact hlay,
                  by first | rfl | exact hbg⟩
    · intro targetLoc bufName pointeeTy hmem
      obtain ⟨⟨tl, ptPolyId⟩, hplMem, hcond⟩ := hrev (targetLoc, bufName, pointeeTy) hmem
      simp only at hcond
      have htl : tl = targetLoc := beq_iff_eq.mp hcond.1
      subst htl
      cases hr : resolvePolyTy? T bundle env ptPolyId with
      | error _ => simp [hr] at hcond
      | ok ty' =>
        simp only [hr] at hcond
        rw [← fastEqTy_eq certEqFuel hcond.2] at hr
        exact ⟨ptPolyId, hplMem, hr⟩
  · simp only [hcik, ↓reduceIte, List.isEmpty_iff] at h
    exact h

def checkStandardFunInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (pf : PolyFunction) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (inStaticInit : Bool) (fn : Function) : Bool :=
  fastEqList (· == ·) fn.args (pf.args.map (fun id => ⟨mkName id⟩)) &&
  (fn.ret == ⟨mkName pf.ret⟩) &&
  (fn.start == ⟨mkName pf.start⟩) &&
  (fn.calling_convention == pf.callingConvention) &&
  (fn.implicit_writes == pf.implicitWrites) &&
  checkPromotedSubsOk T bundle prog pf env promotedSubs &&
  (pf.locals.all fun (lid, pty) =>
    match resolvePoly? T bundle env pty false with
    | .ok rty =>
      match fn.locals.get ⟨mkName lid⟩ with
      | some lty => fastEqTy certEqFuel lty rty.ty
      | none => false
    | .error _ => false) &&
  (pf.blocks.all fun (bid, pbb) =>
    match fn.blocks.get ⟨mkName bid⟩ with
    | some bb =>
      checkBlockInst T bundle prog tbl cert env promotedSubs pf.locals inStaticInit fn.blocks fn.locals pbb bb
    | none => false)

theorem checkStandardFunInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (pf : PolyFunction) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (inStaticInit : Bool) (fn : Function)
    (h : checkStandardFunInst T bundle prog tbl cert pf env promotedSubs inStaticInit fn = true) :
    StandardFunInst T bundle prog tbl pf env promotedSubs inStaticInit fn := by
  unfold checkStandardFunInst at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hargs, hret⟩, hstart⟩, hcc⟩, hiw⟩, hprom⟩, hlocs⟩, hblks⟩
  refine {
    args_eq := fastEqList_eq _ (fun _ _ hx => localName_eq_of_beq hx) hargs
    ret_eq := localName_eq_of_beq hret
    start_eq := bbName_eq_of_beq hstart
    cc_eq := callingConvention_eq_of_beq hcc
    iw_eq := beq_iff_eq.mp hiw
    prom_ok := checkPromotedSubsOk_sound T bundle prog pf env promotedSubs hprom
    locals_ok := ?_
    blocks_ok := ?_
  }
  · intro lid pty hmem
    have hl := hlocs (lid, pty) hmem
    dsimp only [] at hl
    cases hr : resolvePoly? T bundle env pty false with
    | error _ => simp [hr] at hl
    | ok rty =>
      simp only [hr] at hl
      cases hg : fn.locals.get ⟨mkName lid⟩ with
      | none => simp [hg] at hl
      | some lty =>
        simp only [hg] at hl
        exact ⟨rty, by first | rfl | exact hr, by rw [fastEqTy_eq certEqFuel hl]⟩
  · intro bid pbb hmem
    have hb := hblks (bid, pbb) hmem
    dsimp only [] at hb
    cases hg : fn.blocks.get ⟨mkName bid⟩ with
    | none => simp [hg] at hb
    | some bb =>
      simp only [hg] at hb
      exact ⟨bb, by first | rfl | exact hg, checkBlockInst_sound T bundle prog tbl cert env promotedSubs pf.locals inStaticInit
        fn.blocks fn.locals pbb bb hb⟩

private def needsDropVal? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (sop : String) (tyArg : ResolvedTy) : Option Bool :=
  let destructIdx? : Option Nat := if sop.startsWith "needs_drop:" then (sop.drop 11).toNat? else none
  match destructIdx?.bind (env.traitArgs[·]?) with
  | some dRef =>
    match destructRefNeedsDrop? T bundle dRef with
    | .ok b => some b
    | .error _ =>
      match dRef with
      | .Builtin _ _ _ => if !tyArg.isPointeeOnly && isKnownNoDropTy tyArg.ty then some false else none
      | _ => none
  | none => if !tyArg.isPointeeOnly && isKnownNoDropTy tyArg.ty then some false else none

private theorem needsDropVal?_sound (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (sop : String) (tyArg : ResolvedTy) (ndv : Bool)
    (h : needsDropVal? T bundle env sop tyArg = some ndv) :
    match (if sop.startsWith "needs_drop:" then (sop.drop 11).toNat? else none).bind (env.traitArgs[·]?) with
    | some dRef =>
      destructRefNeedsDrop? T bundle dRef = .ok ndv ∨
      ∃ err tid assocs isCC,
        destructRefNeedsDrop? T bundle dRef = .error err ∧
        dRef = .Builtin tid assocs isCC ∧
        (!tyArg.isPointeeOnly) = true ∧ isKnownNoDropTy tyArg.ty = true ∧ ndv = false
    | none => (!tyArg.isPointeeOnly) = true ∧ isKnownNoDropTy tyArg.ty = true ∧ ndv = false := by
  unfold needsDropVal? at h
  cases htr : (if sop.startsWith "needs_drop:" then (sop.drop 11).toNat? else none).bind (env.traitArgs[·]?) with
  | none =>
    simp only [htr] at h
    split at h
    · rename_i hok; simp only [Bool.and_eq_true] at hok; simp at h
      exact ⟨hok.1, hok.2, h⟩
    · simp at h
  | some dRef =>
    simp only [htr] at h
    cases hdr : destructRefNeedsDrop? T bundle dRef with
    | ok b =>
      simp only [hdr, Option.some.injEq] at h
      subst h
      exact Or.inl (by first | exact hdr | exact rfl)
    | error err =>
      simp only [hdr] at h
      cases dRef with
      | Builtin tid assocs isCC =>
        dsimp only [] at h
        split at h
        · rename_i hok; simp only [Bool.and_eq_true] at hok; simp at h
          exact Or.inr ⟨err, tid, assocs, isCC, by first | exact hdr | exact rfl, rfl, hok.1, hok.2, h⟩
        · simp at h
      | _ => simp at h

def checkSpecialOpFunInst (T : Type) [Target T] (bundle : PolyBundle)
    (pf : PolyFunction) (env : MonoEnv) (fn : Function) (sop : String) : Bool :=
  match (pf.locals.foldlM (fun (acc : SpecMap LocalName Ty) (lid, pty) =>
    match (resolvePoly? T bundle env pty false).toOption with
    | some rty => some (acc.insert ⟨mkName lid⟩ rty.ty).2
    | none => none) SpecMap.empty) with
  | none => false
  | some baseLocals =>
    let locsOk := pf.locals.all fun (lid, pty) =>
      match resolvePoly? T bundle env pty false with
      | .ok rty =>
        match baseLocals.get ⟨mkName lid⟩ with
        | some lty => fastEqTy certEqFuel lty rty.ty
        | none => false
      | .error _ => false
    match baseLocals.get ⟨mkName pf.ret⟩,
          pf.args.mapM (fun id => baseLocals.get ⟨mkName id⟩) with
    | some retTy, some argTys =>
      let valStmts := pf.args.map (fun l => Statement.Validate (.Local ⟨mkName l⟩) true)
      let hdrOk :=
        fastEqList (· == ·) fn.args (pf.args.map (fun l => ⟨mkName l⟩)) &&
        (fn.ret == ⟨mkName pf.ret⟩) &&
        (fn.start == ⟨mkName 0⟩) &&
        (fn.calling_convention == pf.callingConvention) &&
        (fn.implicit_writes == pf.implicitWrites) &&
        locsOk
      let bodyOk : Bool :=
        if sop == "is_val_statically_known" then
          fastEqSpecMap (· == ·) (fastEqTy certEqFuel) fn.locals baseLocals &&
          fastEqSpecMap (· == ·) (fastEqBasicBlock certEqFuel) fn.blocks
            (SpecMap.empty.insert ⟨mkName 0⟩ {
              statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Constant (.Bool false) .Bool)]
              terminator := .Return, kind := .Regular
            }).2
        else if sop == "std::thread::join_handle_drop" then
          fastEqTy certEqFuel retTy unitTy &&
          fastEqSpecMap (· == ·) (fastEqTy certEqFuel) fn.locals baseLocals &&
          fastEqSpecMap (· == ·) (fastEqBasicBlock certEqFuel) fn.blocks
            (SpecMap.empty.insert ⟨mkName 0⟩ {
              statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple [] unitTy)]
              terminator := .Return, kind := .Regular
            }).2
        else if sop == "needs_drop" || sop.startsWith "needs_drop:" then
          match env.tyArgs.head? with
          | none => false
          | some tyArg =>
            match needsDropVal? T bundle env sop tyArg with
            | none => false
            | some needsDropVal =>
              fastEqSpecMap (· == ·) (fastEqTy certEqFuel) fn.locals baseLocals &&
              fastEqSpecMap (· == ·) (fastEqBasicBlock certEqFuel) fn.blocks
                (SpecMap.empty.insert ⟨mkName 0⟩ {
                  statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Constant (.Bool needsDropVal) .Bool)]
                  terminator := .Return, kind := .Regular
                }).2
        else if sop == "assert_zero_valid" then
          match env.tyArgs.head? with
          | none => false
          | some tyArg =>
            !tyArg.isPointeeOnly &&
            fastEqSpecMap (· == ·) (fastEqTy certEqFuel) fn.locals baseLocals &&
            (fastEqSpecMap (· == ·) (fastEqBasicBlock certEqFuel) fn.blocks
              (SpecMap.empty.insert ⟨mkName 0⟩ {
                statements := valStmts, terminator := .Intrinsic .Abort [] (.Local ⟨mkName pf.ret⟩) none, kind := .Regular
              }).2 ||
             (tyZeroValidSimple T tyArg.ty &&
              fastEqSpecMap (· == ·) (fastEqBasicBlock certEqFuel) fn.blocks
                (SpecMap.empty.insert ⟨mkName 0⟩ {
                  statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple [] retTy)],
                  terminator := .Return, kind := .Regular
                }).2))
        else if sop == "assert_inhabited" then
          match env.tyArgs.head? with
          | none => false
          | some tyArg =>
            !tyArg.isPointeeOnly &&
            fastEqSpecMap (· == ·) (fastEqTy certEqFuel) fn.locals baseLocals &&
            let inhabited := tyLayoutInhabited tyArg.ty
            fastEqSpecMap (· == ·) (fastEqBasicBlock certEqFuel) fn.blocks
              (SpecMap.empty.insert ⟨mkName 0⟩ (
                if inhabited then
                  { statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple [] retTy)],
                    terminator := .Return, kind := .Regular }
                else
                  { statements := valStmts,
                    terminator := .Intrinsic .Abort [] (.Local ⟨mkName pf.ret⟩) none, kind := .Regular })).2
        else if sop == "atomic:fence" then
          (match env.constArgs with
           | [] => true
           | [ord] => ord == 1 || ord == 2 || ord == 3 || ord == 4
           | _ => false) &&
          fastEqSpecMap (· == ·) (fastEqTy certEqFuel) fn.locals baseLocals &&
          fastEqSpecMap (· == ·) (fastEqBasicBlock certEqFuel) fn.blocks
            (SpecMap.empty.insert ⟨mkName 0⟩ {
              statements := valStmts ++ [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple [] retTy)],
              terminator := .Return, kind := .Regular
            }).2
        else if sop == "atomic:load" then
          match pf.args, argTys with
          | [ptrId], [_] =>
            (match env.constArgs with
             | [] => true
             | [ord] => ord == 0 || ord == 2 || ord == 4
             | [ord, 0] => ord == 0 || ord == 2 || ord == 4
             | _ => false) &&
            isAtomicScalarOrThinPtrTy retTy &&
            (checkAtomicSize? T retTy "atomic_load").isOk &&
            fastEqSpecMap (· == ·) (fastEqTy certEqFuel) fn.locals baseLocals &&
            fastEqSpecMap (· == ·) (fastEqBasicBlock certEqFuel) fn.blocks
              ((SpecMap.empty.insert ⟨mkName 0⟩ {
                statements := valStmts
                terminator := .Intrinsic .AtomicLoad [.Load (.Local ⟨mkName ptrId⟩)] (.Local ⟨mkName pf.ret⟩) (some ⟨mkName 1⟩)
                kind := .Regular
              }).2.insert ⟨mkName 1⟩ { statements := [], terminator := .Return, kind := .Regular }).2
          | _, _ => false
        else if sop == "atomic:store" then
          match pf.args, argTys with
          | [ptrId, valId], [_, valTy] =>
            (match env.constArgs with
             | [] => true
             | [ord] => ord == 0 || ord == 1 || ord == 4
             | [ord, 0] => ord == 0 || ord == 1 || ord == 4
             | _ => false) &&
            isAtomicScalarOrThinPtrTy valTy &&
            (checkAtomicSize? T valTy "atomic_store").isOk &&
            fastEqSpecMap (· == ·) (fastEqTy certEqFuel) fn.locals baseLocals &&
            fastEqSpecMap (· == ·) (fastEqBasicBlock certEqFuel) fn.blocks
              ((SpecMap.empty.insert ⟨mkName 0⟩ {
                statements := valStmts
                terminator := .Intrinsic .AtomicStore [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName valId⟩)]
                  (.Local ⟨mkName pf.ret⟩) (some ⟨mkName 1⟩)
                kind := .Regular
              }).2.insert ⟨mkName 1⟩ { statements := [], terminator := .Return, kind := .Regular }).2
          | _, _ => false
        else if sop == "atomic:xadd" || sop == "atomic:xsub" || sop == "atomic:xchg" ||
                sop == "atomic:or" || sop == "atomic:and" || sop == "atomic:xor" || sop == "atomic:nand" then
          match pf.args, argTys with
          | [ptrId, valId], [_, .Int it] =>
            fastEqTy certEqFuel retTy (.Int it) &&
            (match env.constArgs with
             | [] => true
             | [ord] => decide (0 ≤ ord ∧ ord ≤ 4)
             | _ => false) &&
            (checkAtomicSize? T (.Int it) sop).isOk &&
            let maxLid := pf.locals.foldl (fun m p => max m p.1) 0
            let nextVal : ValueExpr := match sop with
              | "atomic:xadd" => .BinOp (.Int .Add) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
              | "atomic:xsub" => .BinOp (.Int .Sub) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
              | "atomic:xchg" => .Load (.Local ⟨mkName valId⟩)
              | "atomic:or" => .BinOp (.Int .BitOr) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
              | "atomic:and" => .BinOp (.Int .BitAnd) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
              | "atomic:nand" =>
                let uIt : IntType := { signed := .Unsigned, size := it.size }
                if it.signed == .Signed then
                  .UnOp (.Cast (.IntToInt it)) (.UnOp (.Int .BitNot) (.BinOp (.Int .BitAnd)
                    (.UnOp (.Cast (.IntToInt uIt)) (.Load (.Local ⟨mkName (maxLid + 1)⟩)))
                    (.UnOp (.Cast (.IntToInt uIt)) (.Load (.Local ⟨mkName valId⟩)))))
                else .UnOp (.Int .BitNot) (.BinOp (.Int .BitAnd) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩)))
              | _ => .BinOp (.Int .BitXor) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName valId⟩))
            fastEqSpecMap (· == ·) (fastEqTy certEqFuel) fn.locals
              ((((baseLocals.insert ⟨mkName (maxLid + 1)⟩ (.Int it)).2.insert ⟨mkName (maxLid + 2)⟩ (.Int it)).2.insert
                ⟨mkName (maxLid + 3)⟩ (.Int it)).2) &&
            fastEqSpecMap (· == ·) (fastEqBasicBlock certEqFuel) fn.blocks
              (((((SpecMap.empty.insert ⟨mkName 0⟩ {
                statements := valStmts ++ [.StorageLive ⟨mkName (maxLid + 1)⟩, .StorageLive ⟨mkName (maxLid + 2)⟩, .StorageLive ⟨mkName (maxLid + 3)⟩]
                terminator := .Intrinsic .AtomicLoad [.Load (.Local ⟨mkName ptrId⟩)] (.Local ⟨mkName (maxLid + 1)⟩) (some ⟨mkName 1⟩)
                kind := .Regular
              }).2.insert ⟨mkName 1⟩ {
                statements := [.Assign (.Local ⟨mkName (maxLid + 3)⟩) nextVal]
                terminator := .Intrinsic .AtomicCompareExchange
                  [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName (maxLid + 1)⟩), .Load (.Local ⟨mkName (maxLid + 3)⟩)]
                  (.Local ⟨mkName (maxLid + 2)⟩) (some ⟨mkName 2⟩)
                kind := .Regular
              }).2.insert ⟨mkName 2⟩ {
                statements := []
                terminator := .Switch
                  (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
                    (.BinOp (.Rel .Eq) (.Load (.Local ⟨mkName (maxLid + 2)⟩)) (.Load (.Local ⟨mkName (maxLid + 1)⟩))))
                  ((SpecMap.empty.insert 1 ⟨mkName 4⟩).2) ⟨mkName 3⟩
                kind := .Regular
              }).2.insert ⟨mkName 3⟩ {
                statements := [.Assign (.Local ⟨mkName (maxLid + 1)⟩) (.Load (.Local ⟨mkName (maxLid + 2)⟩))]
                terminator := .Goto ⟨mkName 1⟩
                kind := .Regular
              }).2.insert ⟨mkName 4⟩ {
                statements := [
                  .Assign (.Local ⟨mkName pf.ret⟩) (.Load (.Local ⟨mkName (maxLid + 2)⟩)),
                  .StorageDead ⟨mkName (maxLid + 1)⟩, .StorageDead ⟨mkName (maxLid + 2)⟩, .StorageDead ⟨mkName (maxLid + 3)⟩
                ]
                terminator := .Return, kind := .Regular
              }).2
          | _, _ => false
        else if sop == "atomic:max" || sop == "atomic:umax" || sop == "atomic:min" || sop == "atomic:umin" then
          match pf.args, argTys with
          | [ptrId, valId], [_, .Int it] =>
            fastEqTy certEqFuel retTy (.Int it) &&
            (match env.constArgs with
             | [] => true
             | [ord] => decide (0 ≤ ord ∧ ord ≤ 4)
             | _ => false) &&
            (checkAtomicSize? T (.Int it) sop).isOk &&
            let maxLid := pf.locals.foldl (fun m p => max m p.1) 0
            let cmpIt : IntType := { signed := if sop == "atomic:umax" || sop == "atomic:umin" then .Unsigned else .Signed, size := it.size }
            let curCmp := if it.signed == cmpIt.signed then .Load (.Local ⟨mkName (maxLid + 1)⟩)
                          else .UnOp (.Cast (.IntToInt cmpIt)) (.Load (.Local ⟨mkName (maxLid + 1)⟩))
            let valCmp := if it.signed == cmpIt.signed then .Load (.Local ⟨mkName valId⟩)
                          else .UnOp (.Cast (.IntToInt cmpIt)) (.Load (.Local ⟨mkName valId⟩))
            let cmpExpr := if sop == "atomic:max" || sop == "atomic:umax" then .BinOp (.Rel .Lt) curCmp valCmp
                           else .BinOp (.Rel .Lt) valCmp curCmp
            fastEqSpecMap (· == ·) (fastEqTy certEqFuel) fn.locals
              ((((baseLocals.insert ⟨mkName (maxLid + 1)⟩ (.Int it)).2.insert ⟨mkName (maxLid + 2)⟩ (.Int it)).2.insert
                ⟨mkName (maxLid + 3)⟩ (.Int it)).2) &&
            fastEqSpecMap (· == ·) (fastEqBasicBlock certEqFuel) fn.blocks
              ((((((((SpecMap.empty.insert ⟨mkName 0⟩ {
                statements := valStmts ++ [.StorageLive ⟨mkName (maxLid + 1)⟩, .StorageLive ⟨mkName (maxLid + 2)⟩, .StorageLive ⟨mkName (maxLid + 3)⟩]
                terminator := .Intrinsic .AtomicLoad [.Load (.Local ⟨mkName ptrId⟩)] (.Local ⟨mkName (maxLid + 1)⟩) (some ⟨mkName 1⟩)
                kind := .Regular
              }).2.insert ⟨mkName 1⟩ {
                statements := []
                terminator := .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) cmpExpr) ((SpecMap.empty.insert 1 ⟨mkName 5⟩).2) ⟨mkName 6⟩
                kind := .Regular
              }).2.insert ⟨mkName 5⟩ {
                statements := [.Assign (.Local ⟨mkName (maxLid + 3)⟩) (.Load (.Local ⟨mkName valId⟩))]
                terminator := .Goto ⟨mkName 7⟩, kind := .Regular
              }).2.insert ⟨mkName 6⟩ {
                statements := [.Assign (.Local ⟨mkName (maxLid + 3)⟩) (.Load (.Local ⟨mkName (maxLid + 1)⟩))]
                terminator := .Goto ⟨mkName 7⟩, kind := .Regular
              }).2.insert ⟨mkName 7⟩ {
                statements := []
                terminator := .Intrinsic .AtomicCompareExchange
                  [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName (maxLid + 1)⟩), .Load (.Local ⟨mkName (maxLid + 3)⟩)]
                  (.Local ⟨mkName (maxLid + 2)⟩) (some ⟨mkName 2⟩)
                kind := .Regular
              }).2.insert ⟨mkName 2⟩ {
                statements := []
                terminator := .Switch
                  (.UnOp (.Cast (.Transmute (.Int u8IntTy)))
                    (.BinOp (.Rel .Eq) (.Load (.Local ⟨mkName (maxLid + 2)⟩)) (.Load (.Local ⟨mkName (maxLid + 1)⟩))))
                  ((SpecMap.empty.insert 1 ⟨mkName 4⟩).2) ⟨mkName 3⟩
                kind := .Regular
              }).2.insert ⟨mkName 3⟩ {
                statements := [.Assign (.Local ⟨mkName (maxLid + 1)⟩) (.Load (.Local ⟨mkName (maxLid + 2)⟩))]
                terminator := .Goto ⟨mkName 1⟩, kind := .Regular
              }).2.insert ⟨mkName 4⟩ {
                statements := [
                  .Assign (.Local ⟨mkName pf.ret⟩) (.Load (.Local ⟨mkName (maxLid + 2)⟩)),
                  .StorageDead ⟨mkName (maxLid + 1)⟩, .StorageDead ⟨mkName (maxLid + 2)⟩, .StorageDead ⟨mkName (maxLid + 3)⟩
                ]
                terminator := .Return, kind := .Regular
              }).2
          | _, _ => false
        else if sop == "atomic:cxchg" || sop == "atomic:cxchgweak" then
          match pf.args, argTys with
          | [ptrId, oldId, newId], [_, .Int it, _] =>
            (match env.constArgs with
             | [] => true
             | [succ, fail] => decide (0 ≤ succ ∧ succ ≤ 4) && (fail == 0 || fail == 2 || fail == 4)
             | _ => false) &&
            (checkAtomicSize? T (.Int it) sop).isOk &&
            let maxLid := pf.locals.foldl (fun m p => max m p.1) 0
            let okExpr := ValueExpr.BinOp (.Rel .Eq) (.Load (.Local ⟨mkName (maxLid + 1)⟩)) (.Load (.Local ⟨mkName oldId⟩))
            let tupElems := match retTy with
              | .Tuple [(_, .Bool), _] _ none => [okExpr, .Load (.Local ⟨mkName (maxLid + 1)⟩)]
              | _ => [.Load (.Local ⟨mkName (maxLid + 1)⟩), okExpr]
            fastEqSpecMap (· == ·) (fastEqTy certEqFuel) fn.locals
              (baseLocals.insert ⟨mkName (maxLid + 1)⟩ (.Int it)).2 &&
            fastEqSpecMap (· == ·) (fastEqBasicBlock certEqFuel) fn.blocks
              ((SpecMap.empty.insert ⟨mkName 0⟩ {
                statements := valStmts ++ [.StorageLive ⟨mkName (maxLid + 1)⟩]
                terminator := .Intrinsic .AtomicCompareExchange
                  [.Load (.Local ⟨mkName ptrId⟩), .Load (.Local ⟨mkName oldId⟩), .Load (.Local ⟨mkName newId⟩)]
                  (.Local ⟨mkName (maxLid + 1)⟩) (some ⟨mkName 1⟩)
                kind := .Regular
              }).2.insert ⟨mkName 1⟩ {
                statements := [.Assign (.Local ⟨mkName pf.ret⟩) (.Tuple tupElems retTy), .StorageDead ⟨mkName (maxLid + 1)⟩]
                terminator := .Return, kind := .Regular
              }).2
          | _, _ => false
        else false
      hdrOk && bodyOk
    | _, _ => false

private theorem listRel_mapM_some {α β : Type} {R : α → β → Prop} {f : α → Option β}
    (hf : ∀ a b, f a = some b → R a b) :
    ∀ (as : List α) (bs : List β), as.mapM f = some bs → ListRel R as bs
  | [], bs, h => by simp at h; subst h; exact .nil
  | a :: as, bs, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      simp only [hfa] at h
      cases hfas : as.mapM f with
      | none => simp [hfas] at h
      | some bs' =>
        simp only [hfas, Option.some.injEq, pure] at h
        subst h
        exact .cons (hf a b hfa) (listRel_mapM_some hf as bs' hfas)

theorem checkSpecialOpFunInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv) (fn : Function) (sop : String)
    (h : checkSpecialOpFunInst T bundle pf env fn sop = true) :
    SpecialOpFunInst T bundle prog tbl pf env fn sop := by
  unfold checkSpecialOpFunInst at h
  cases hbl : (pf.locals.foldlM (fun (acc : SpecMap LocalName Ty) (lid, pty) =>
    match (resolvePoly? T bundle env pty false).toOption with
    | some rty => some (acc.insert ⟨mkName lid⟩ rty.ty).2
    | none => none) SpecMap.empty) with
  | none => simp [hbl] at h
  | some baseLocals =>
    simp only [hbl] at h
    cases hret : baseLocals.get ⟨mkName pf.ret⟩ with
    | none => simp [hret] at h
    | some retTy =>
      cases hargs : pf.args.mapM (fun id => baseLocals.get ⟨mkName id⟩) with
      | none => simp [hret, hargs] at h
      | some argTys =>
        simp only [hret, hargs, Bool.and_eq_true, List.all_eq_true] at h
        rcases h with ⟨⟨⟨⟨⟨⟨hfargs, hfret⟩, hfstart⟩, hfcc⟩, hfiw⟩, hlocs⟩, hbody⟩
        refine {
          args_eq := fastEqList_eq _ (fun _ _ hx => localName_eq_of_beq hx) hfargs
          ret_eq := localName_eq_of_beq hfret
          start_eq := bbName_eq_of_beq hfstart
          cc_eq := callingConvention_eq_of_beq hfcc
          iw_eq := beq_iff_eq.mp hfiw
          body_ok := ?_
        }
        refine ⟨baseLocals, argTys, retTy, ?_, hret, ?_, ?_⟩
        · intro lid pty hmem
          have hl := hlocs (lid, pty) hmem
          dsimp only [] at hl
          cases hr : resolvePoly? T bundle env pty false with
          | error _ => simp [hr] at hl
          | ok rty =>
            simp only [hr] at hl
            cases hg : baseLocals.get ⟨mkName lid⟩ with
            | none => simp [hg] at hl
            | some lty => simp only [hg] at hl; exact ⟨rty, by first | rfl | exact hr, by rw [fastEqTy_eq certEqFuel hl]⟩
        · exact listRel_mapM_some (fun _ _ hx => hx) pf.args argTys hargs
        have eqLocs : ∀ m, fastEqSpecMap (· == ·) (fastEqTy certEqFuel) fn.locals m = true → fn.locals = m :=
          fun _ hx => fastEqSpecMap_eq (· == ·) (fastEqTy certEqFuel)
            (fun _ _ ha => localName_eq_of_beq ha) (fun _ _ hb => fastEqTy_eq certEqFuel hb) hx
        have eqBlks : ∀ m, fastEqSpecMap (· == ·) (fastEqBasicBlock certEqFuel) fn.blocks m = true → fn.blocks = m :=
          fun _ hx => fastEqSpecMap_eq (· == ·) (fastEqBasicBlock certEqFuel)
            (fun _ _ ha => bbName_eq_of_beq ha) (fun _ _ hb => fastEqBasicBlock_eq certEqFuel hb) hx
        by_cases hs1 : sop = "is_val_statically_known"
        · subst hs1
          simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hbody
          rw [eqLocs _ hbody.1, eqBlks _ hbody.2]
          exact .isValStaticallyKnown
        · simp only [beq_iff_eq, hs1, ↓reduceIte] at hbody
          by_cases hs2 : sop = "std::thread::join_handle_drop"
          · subst hs2
            simp only [↓reduceIte, Bool.and_eq_true] at hbody
            rw [eqLocs _ hbody.1.2, eqBlks _ hbody.2]
            exact .joinHandleDrop (fastEqTy_eq certEqFuel hbody.1.1)
          · simp only [hs2, ↓reduceIte] at hbody
            by_cases hs3 : (sop == "needs_drop" || sop.startsWith "needs_drop:") = true
            · simp only [hs3, ↓reduceIte] at hbody
              cases hta : env.tyArgs.head? with
              | none => simp [hta] at hbody
              | some tyArg =>
                simp only [hta] at hbody
                cases hnd : needsDropVal? T bundle env sop tyArg with
                | none => simp [hnd] at hbody
                | some ndv =>
                  simp only [hnd, Bool.and_eq_true] at hbody
                  rw [eqLocs _ hbody.1, eqBlks _ hbody.2]
                  exact .needsDrop sop tyArg ndv hs3 hta (needsDropVal?_sound T bundle env sop tyArg ndv hnd)
            · simp only [hs3, Bool.false_eq_true, ↓reduceIte] at hbody
              by_cases hs4 : sop = "assert_zero_valid"
              · subst hs4
                simp only [↓reduceIte] at hbody
                cases hta : env.tyArgs.head? with
                | none => simp [hta] at hbody
                | some tyArg =>
                  simp only [hta, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hbody
                  rcases hbody with ⟨⟨hpo, hlocs⟩, hblk⟩
                  rw [eqLocs _ hlocs]
                  rcases hblk with hAbort | ⟨hzv, hPass⟩
                  · rw [eqBlks _ hAbort]; exact .assertZeroValidAbort tyArg hta hpo
                  · rw [eqBlks _ hPass]; exact .assertZeroValidPass tyArg hta hpo hzv
              · simp only [hs4, ↓reduceIte] at hbody
                by_cases hs5 : sop = "assert_inhabited"
                · subst hs5
                  simp only [↓reduceIte] at hbody
                  cases hta : env.tyArgs.head? with
                  | none => simp [hta] at hbody
                  | some tyArg =>
                    simp only [hta, Bool.and_eq_true, Bool.not_eq_true'] at hbody
                    rw [eqLocs _ hbody.1.2, eqBlks _ hbody.2]
                    exact .assertInhabited tyArg (tyLayoutInhabited tyArg.ty) hta hbody.1.1 rfl
                · simp only [hs5, ↓reduceIte] at hbody
                  by_cases hs6 : sop = "atomic:fence"
                  · subst hs6
                    simp only [↓reduceIte, Bool.and_eq_true] at hbody
                    rw [eqLocs _ hbody.1.2, eqBlks _ hbody.2]
                    refine .atomicFence ?_
                    have hord := hbody.1.1
                    cases hc : env.constArgs with
                    | nil => exact Or.inl rfl
                    | cons ord rest =>
                      cases rest with
                      | cons _ _ => simp [hc] at hord
                      | nil =>
                        simp only [hc, Bool.or_eq_true, beq_iff_eq] at hord
                        exact Or.inr ⟨ord, rfl, by rcases hord with ((h|h)|h)|h <;> simp [h]⟩
                  · simp only [hs6, ↓reduceIte] at hbody
                    by_cases hs7 : sop = "atomic:load"
                    · subst hs7
                      simp only [↓reduceIte] at hbody
                      cases hpa : pf.args with
                      | nil => simp [hpa] at hbody
                      | cons ptrId pRest =>
                        cases pRest with
                        | cons _ _ => simp [hpa] at hbody
                        | nil =>
                          cases haa : argTys with
                          | nil => simp [hpa, haa] at hbody
                          | cons ptrTy aRest =>
                            cases aRest with
                            | cons _ _ => simp [hpa, haa] at hbody
                            | nil =>
                              simp only [hpa, haa, Bool.and_eq_true] at hbody
                              rcases hbody with ⟨⟨⟨⟨hord, hat⟩, hsz⟩, hlocs⟩, hblks⟩
                              have hsz' : checkAtomicSize? T retTy "atomic_load" = .ok () := by
                                cases hcs : checkAtomicSize? T retTy "atomic_load" with
                                | error _ => simp [hcs, Except.isOk, Except.toBool] at hsz
                                | ok u => cases u; rfl
                              rw [eqLocs _ hlocs, eqBlks _ hblks]
                              refine .atomicLoad ptrId ptrTy (by first | rfl | exact hpa) (by first | rfl | exact haa) ?_ hat hsz'
                              cases hc : env.constArgs with
                              | nil => exact Or.inl rfl
                              | cons ord crest =>
                                cases crest with
                                | nil =>
                                  simp only [hc, Bool.or_eq_true, beq_iff_eq] at hord
                                  exact Or.inr (Or.inl ⟨ord, rfl, by rcases hord with (h|h)|h <;> simp [h]⟩)
                                | cons vol crest2 =>
                                  cases crest2 with
                                  | cons _ _ => simp [hc] at hord
                                  | nil =>
                                    by_cases hv0 : vol = 0
                                    · subst hv0
                                      simp only [hc, Bool.or_eq_true, beq_iff_eq] at hord
                                      exact Or.inr (Or.inr ⟨ord, rfl, by rcases hord with (h|h)|h <;> simp [h]⟩)
                                    · simp [hc, hv0] at hord
                    · simp only [hs7, ↓reduceIte] at hbody
                      by_cases hs8 : sop = "atomic:store"
                      · subst hs8
                        simp only [↓reduceIte] at hbody
                        cases hpa : pf.args with
                        | nil => simp [hpa] at hbody
                        | cons ptrId pRest =>
                          cases pRest with
                          | nil => simp [hpa] at hbody
                          | cons valId pRest2 =>
                            cases pRest2 with
                            | cons _ _ => simp [hpa] at hbody
                            | nil =>
                              cases haa : argTys with
                              | nil => simp [hpa, haa] at hbody
                              | cons ptrTy aRest =>
                                cases aRest with
                                | nil => simp [hpa, haa] at hbody
                                | cons valTy aRest2 =>
                                  cases aRest2 with
                                  | cons _ _ => simp [hpa, haa] at hbody
                                  | nil =>
                                    simp only [hpa, haa, Bool.and_eq_true] at hbody
                                    rcases hbody with ⟨⟨⟨⟨hord, hat⟩, hsz⟩, hlocs⟩, hblks⟩
                                    have hsz' : checkAtomicSize? T valTy "atomic_store" = .ok () := by
                                      cases hcs : checkAtomicSize? T valTy "atomic_store" with
                                      | error _ => simp [hcs, Except.isOk, Except.toBool] at hsz
                                      | ok u => cases u; rfl
                                    rw [eqLocs _ hlocs, eqBlks _ hblks]
                                    refine .atomicStore ptrId valId ptrTy valTy (by first | rfl | exact hpa) (by first | rfl | exact haa) ?_ hat hsz'
                                    cases hc : env.constArgs with
                                    | nil => exact Or.inl rfl
                                    | cons ord crest =>
                                      cases crest with
                                      | nil =>
                                        simp only [hc, Bool.or_eq_true, beq_iff_eq] at hord
                                        exact Or.inr (Or.inl ⟨ord, rfl, by rcases hord with (h|h)|h <;> simp [h]⟩)
                                      | cons vol crest2 =>
                                        cases crest2 with
                                        | cons _ _ => simp [hc] at hord
                                        | nil =>
                                          by_cases hv0 : vol = 0
                                          · subst hv0
                                            simp only [hc, Bool.or_eq_true, beq_iff_eq] at hord
                                            exact Or.inr (Or.inr ⟨ord, rfl, by rcases hord with (h|h)|h <;> simp [h]⟩)
                                          · simp [hc, hv0] at hord
                      · simp only [hs8, ↓reduceIte] at hbody
                        by_cases hs9 : (sop == "atomic:xadd" || sop == "atomic:xsub" || sop == "atomic:xchg" ||
                            sop == "atomic:or" || sop == "atomic:and" || sop == "atomic:xor" || sop == "atomic:nand") = true
                        · simp only [hs9, ↓reduceIte] at hbody
                          cases hpa : pf.args with
                          | nil => simp [hpa] at hbody
                          | cons ptrId pRest =>
                            cases pRest with
                            | nil => simp [hpa] at hbody
                            | cons valId pRest2 =>
                              cases pRest2 with
                              | cons _ _ => simp [hpa] at hbody
                              | nil =>
                                cases haa : argTys with
                                | nil => simp [hpa, haa] at hbody
                                | cons ptrTy aRest =>
                                  cases aRest with
                                  | nil => simp [hpa, haa] at hbody
                                  | cons valTy aRest2 =>
                                    cases aRest2 with
                                    | cons _ _ => simp [hpa, haa] at hbody
                                    | nil =>
                                      cases valTy with
                                      | Int it =>
                                        simp only [hpa, haa, Bool.and_eq_true] at hbody
                                        rcases hbody with ⟨⟨⟨hretTy, hord⟩, hsz⟩, hlocs, hblks⟩
                                        have hsz' : checkAtomicSize? T (.Int it) sop = .ok () := by
                                          cases hcs : checkAtomicSize? T (.Int it) sop with
                                          | error _ => simp [hcs, Except.isOk, Except.toBool] at hsz
                                          | ok u => cases u; rfl
                                        have hord' : env.constArgs = [] ∨ ∃ ord, env.constArgs = [ord] ∧ 0 ≤ ord ∧ ord ≤ 4 := by
                                          cases hc : env.constArgs with
                                          | nil => exact Or.inl rfl
                                          | cons ord crest =>
                                            cases crest with
                                            | cons _ _ => simp [hc] at hord
                                            | nil =>
                                              simp only [hc, decide_eq_true_eq] at hord
                                              exact Or.inr ⟨ord, rfl, hord⟩
                                        have hsop' : sop = "atomic:xadd" ∨ sop = "atomic:xsub" ∨ sop = "atomic:xchg" ∨
                                            sop = "atomic:or" ∨ sop = "atomic:and" ∨ sop = "atomic:xor" ∨ sop = "atomic:nand" := by
                                          simp only [Bool.or_eq_true, beq_iff_eq] at hs9
                                          rcases hs9 with (((((h|h)|h)|h)|h)|h)|h <;> simp [h]
                                        rw [eqLocs _ hlocs, eqBlks _ hblks]
                                        exact .atomicCasLoop sop ptrId valId ptrTy it _ _ hsop'
                                          (by first | rfl | exact hpa) (by first | rfl | exact haa)
                                          (fastEqTy_eq certEqFuel hretTy) hord' hsz' rfl rfl
                                      | _ => simp [hpa, haa] at hbody
                        · simp only [hs9, Bool.false_eq_true, ↓reduceIte] at hbody
                          by_cases hs10 : (sop == "atomic:max" || sop == "atomic:umax" ||
                              sop == "atomic:min" || sop == "atomic:umin") = true
                          · simp only [hs10, ↓reduceIte] at hbody
                            cases hpa : pf.args with
                            | nil => simp [hpa] at hbody
                            | cons ptrId pRest =>
                              cases pRest with
                              | nil => simp [hpa] at hbody
                              | cons valId pRest2 =>
                                cases pRest2 with
                                | cons _ _ => simp [hpa] at hbody
                                | nil =>
                                  cases haa : argTys with
                                  | nil => simp [hpa, haa] at hbody
                                  | cons ptrTy aRest =>
                                    cases aRest with
                                    | nil => simp [hpa, haa] at hbody
                                    | cons valTy aRest2 =>
                                      cases aRest2 with
                                      | cons _ _ => simp [hpa, haa] at hbody
                                      | nil =>
                                        cases valTy with
                                        | Int it =>
                                          simp only [hpa, haa, Bool.and_eq_true] at hbody
                                          rcases hbody with ⟨⟨⟨hretTy, hord⟩, hsz⟩, hlocs, hblks⟩
                                          have hsz' : checkAtomicSize? T (.Int it) sop = .ok () := by
                                            cases hcs : checkAtomicSize? T (.Int it) sop with
                                            | error _ => simp [hcs, Except.isOk, Except.toBool] at hsz
                                            | ok u => cases u; rfl
                                          have hord' : env.constArgs = [] ∨ ∃ ord, env.constArgs = [ord] ∧ 0 ≤ ord ∧ ord ≤ 4 := by
                                            cases hc : env.constArgs with
                                            | nil => exact Or.inl rfl
                                            | cons ord crest =>
                                              cases crest with
                                              | cons _ _ => simp [hc] at hord
                                              | nil =>
                                                simp only [hc, decide_eq_true_eq] at hord
                                                exact Or.inr ⟨ord, rfl, hord⟩
                                          have hsop' : sop = "atomic:max" ∨ sop = "atomic:umax" ∨
                                              sop = "atomic:min" ∨ sop = "atomic:umin" := by
                                            simp only [Bool.or_eq_true, beq_iff_eq] at hs10
                                            rcases hs10 with ((h|h)|h)|h <;> simp [h]
                                          rw [eqLocs _ hlocs, eqBlks _ hblks]
                                          exact .atomicMinMax sop ptrId valId ptrTy it _ _ _ _ _ hsop'
                                            (by first | rfl | exact hpa) (by first | rfl | exact haa)
                                            (fastEqTy_eq certEqFuel hretTy) hord' hsz' rfl rfl rfl rfl rfl
                                        | _ => simp [hpa, haa] at hbody
                          · simp only [hs10, Bool.false_eq_true, ↓reduceIte] at hbody
                            by_cases hs11 : (sop == "atomic:cxchg" || sop == "atomic:cxchgweak") = true
                            · simp only [hs11, ↓reduceIte] at hbody
                              cases hpa : pf.args with
                              | nil => simp [hpa] at hbody
                              | cons ptrId pRest =>
                                cases pRest with
                                | nil => simp [hpa] at hbody
                                | cons oldId pRest2 =>
                                  cases pRest2 with
                                  | nil => simp [hpa] at hbody
                                  | cons newId pRest3 =>
                                    cases pRest3 with
                                    | cons _ _ => simp [hpa] at hbody
                                    | nil =>
                                      cases haa : argTys with
                                      | nil => simp [hpa, haa] at hbody
                                      | cons ptrTy aRest =>
                                        cases aRest with
                                        | nil => simp [hpa, haa] at hbody
                                        | cons oldTy aRest2 =>
                                          cases aRest2 with
                                          | nil => simp [hpa, haa] at hbody
                                          | cons newTy aRest3 =>
                                            cases aRest3 with
                                            | cons _ _ => simp [hpa, haa] at hbody
                                            | nil =>
                                              cases oldTy with
                                              | Int it =>
                                                simp only [hpa, haa, Bool.and_eq_true] at hbody
                                                rcases hbody with ⟨⟨hord, hsz⟩, hlocs, hblks⟩
                                                have hsz' : checkAtomicSize? T (.Int it) sop = .ok () := by
                                                  cases hcs : checkAtomicSize? T (.Int it) sop with
                                                  | error _ => simp [hcs, Except.isOk, Except.toBool] at hsz
                                                  | ok u => cases u; rfl
                                                have hord' : env.constArgs = [] ∨
                                                    ∃ succ fail, env.constArgs = [succ, fail] ∧ 0 ≤ succ ∧ succ ≤ 4 ∧
                                                      (fail = 0 ∨ fail = 2 ∨ fail = 4) := by
                                                  cases hc : env.constArgs with
                                                  | nil => exact Or.inl rfl
                                                  | cons succ crest =>
                                                    cases crest with
                                                    | nil => simp [hc] at hord
                                                    | cons fail crest2 =>
                                                      cases crest2 with
                                                      | cons _ _ => simp [hc] at hord
                                                      | nil =>
                                                        simp only [hc, Bool.and_eq_true, decide_eq_true_eq,
                                                          Bool.or_eq_true, beq_iff_eq] at hord
                                                        exact Or.inr ⟨succ, fail, rfl, hord.1.1, hord.1.2,
                                                          by rcases hord.2 with (h|h)|h <;> simp [h]⟩
                                                have hsop' : sop = "atomic:cxchg" ∨ sop = "atomic:cxchgweak" := by
                                                  simp only [Bool.or_eq_true, beq_iff_eq] at hs11
                                                  rcases hs11 with h|h <;> simp [h]
                                                rw [eqLocs _ hlocs, eqBlks _ hblks]
                                                exact .atomicCompareExchange sop ptrId oldId newId ptrTy it newTy _ _
                                                  hsop' (by first | rfl | exact hpa) (by first | rfl | exact haa) hord' hsz' rfl rfl
                                              | _ => simp [hpa, haa] at hbody
                            · simp [hs11] at hbody

def checkFunInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (pf : PolyFunction) (key : MonoKey)
    (promotedSubs : List (Nat × GlobalName × Ty)) (fn : Function) : Bool :=
  match pf.specialOp? with
  | some sop => checkSpecialOpFunInst T bundle pf key.env fn sop
  | none =>
    if pf.constInitKind != .ConstOrPromoted then
      checkStandardFunInst T bundle prog tbl cert pf key.env promotedSubs key.inStaticInit fn
    else if !key.inStaticInit then
      pf.args.isEmpty &&
      match pf.locals.find? (·.1 == pf.ret) with
      | none => false
      | some (_, retPoly) =>
        match resolvePolyTy? T bundle key.env retPoly with
        | .error _ => false
        | .ok retTy =>
          match retTy.layout? T with
          | some (.Sized sz al) =>
            match tbl.staticInitLock, tbl.constInitCache pf.id key.env with
            | some lockName, some (retBufName, flagName) =>
              match prog.globals.get lockName, prog.globals.get retBufName, prog.globals.get flagName with
              | some lg, some rbg, some fg =>
                fastEqGlobal lg { bytes := [some 0], relocations := [], align := Align.ONE } &&
                fastEqGlobal rbg { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al } &&
                fastEqGlobal fg { bytes := [some 0], relocations := [], align := Align.ONE } &&
                match cert.constOuterChains.find? (fun (k, _, _, _) => fastEqMonoKey certEqFuel k key) with
                | none => false
                | some (_, preSpec, postSpec, innerKey) =>
                  innerKey.funId == key.funId &&
                  fastEqMonoEnv certEqFuel innerKey.env key.env &&
                  innerKey.inStaticInit &&
                  match tbl.fnOfKey innerKey,
                        buildStaticInitEntries? T bundle prog tbl preSpec,
                        buildStaticInitEntries? T bundle prog tbl postSpec with
                  | some innerFnName, some preEntries, some postEntries =>
                    fastEqFunction certEqFuel fn
                      (buildConstOuterWrapperFn pf retTy retBufName flagName lockName innerFnName preEntries postEntries)
                  | _, _, _ => false
              | _, _, _ => false
            | _, _ => false
          | _ => false
    else
      -- ConstInner: reconstruct `entryBid`, `flagTmpLoc`, `unitTmpLoc`, `baseLocals`, `baseBlocks`
      let entryBid := fn.start.raw.raw.toNat
      let entryBb : BbName := ⟨mkName entryBid⟩
      let checkBb := entryBid + 1
      let goBb := entryBid + 2
      let storeRetId := entryBid + 3
      let storeRetBb : BbName := ⟨mkName storeRetId⟩
      let doneRetBb := entryBid + 4
      let cachedBb := entryBid + 5
      if fn.start != entryBb then false
      else match fn.blocks.get entryBb, fn.blocks.get ⟨mkName doneRetBb⟩ with
      | some { statements := [.StorageLive flagTmpName], .. },
        some { statements := [.StorageDead unitTmpName], .. } =>
        let flagTmpLoc := flagTmpName.raw.raw.toNat
        let unitTmpLoc := unitTmpName.raw.raw.toNat
        if flagTmpName != ⟨mkName flagTmpLoc⟩ || unitTmpName != ⟨mkName unitTmpLoc⟩ then false
        else
          let baseLocals := ((fn.locals.remove ⟨mkName unitTmpLoc⟩).2.remove ⟨mkName flagTmpLoc⟩).2
          let stripped := [entryBb, ⟨mkName checkBb⟩, ⟨mkName goBb⟩, storeRetBb, ⟨mkName doneRetBb⟩, ⟨mkName cachedBb⟩].foldl
            (fun (acc : SpecMap BbName BasicBlock) bn => (acc.remove bn).2) fn.blocks
          let baseBlocks : SpecMap BbName BasicBlock := {
            entries := stripped.entries.map fun (bn, b) =>
              let b' := match b.terminator with
                | .Goto tb => if b.kind == .Regular && tb == storeRetBb then { b with terminator := .Return } else b
                | _ => b
              (bn, b')
          }
          let baseFn : Function := {
            locals := baseLocals, args := fn.args, ret := fn.ret,
            calling_convention := fn.calling_convention, blocks := baseBlocks,
            start := ⟨mkName pf.start⟩, implicit_writes := fn.implicit_writes
          }
          match baseLocals.get ⟨mkName pf.ret⟩, tbl.constInitCache pf.id key.env with
          | some retTy, some (retBufName, flagName) =>
            match retTy.layout? T with
            | some (.Sized sz al) =>
              match prog.globals.get retBufName, prog.globals.get flagName with
              | some rbg, some fg =>
                checkStandardFunInst T bundle prog tbl cert pf key.env promotedSubs true baseFn &&
                fastEqGlobal rbg { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al } &&
                fastEqGlobal fg { bytes := [some 0], relocations := [], align := Align.ONE } &&
                fastEqSpecMap (· == ·) (fastEqTy certEqFuel) fn.locals
                  ((baseLocals.insert ⟨mkName flagTmpLoc⟩ (.Int u8IntTy)).2.insert ⟨mkName unitTmpLoc⟩ unitTy).2 &&
                let rawPtrTy : Ty := .Ptr (.Raw .None)
                let retBufPtrExpr : ValueExpr := .Constant (.GlobalPointer { name := retBufName, offset := Size.ZERO }) rawPtrTy
                let flagPtrExpr : ValueExpr := .Constant (.GlobalPointer { name := flagName, offset := Size.ZERO }) rawPtrTy
                let retBufPlace : PlaceExpr := .Deref retBufPtrExpr retTy
                let constU8 := fun (v : Int) => ValueExpr.Constant (.Int v) (.Int u8IntTy)
                let blocksRewritten := baseBlocks.entries.foldl (fun acc (bn, b) =>
                  let b' := match b.terminator with
                    | .Return => if b.kind == .Regular then { b with terminator := .Goto storeRetBb } else b
                    | _ => b
                  (acc.insert bn b').2) SpecMap.empty
                let extraBlks : List (BbName × BasicBlock) := [
                  (entryBb, { statements := [.StorageLive ⟨mkName flagTmpLoc⟩], terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local ⟨mkName flagTmpLoc⟩) (some ⟨mkName checkBb⟩), kind := .Regular }),
                  (⟨mkName checkBb⟩, { statements := [], terminator := .Switch (.Load (.Local ⟨mkName flagTmpLoc⟩)) ((SpecMap.empty.insert 0 ⟨mkName goBb⟩).2) ⟨mkName cachedBb⟩, kind := .Regular }),
                  (⟨mkName goBb⟩, { statements := [.StorageDead ⟨mkName flagTmpLoc⟩], terminator := .Goto ⟨mkName pf.start⟩, kind := .Regular }),
                  (storeRetBb, { statements := [.Assign retBufPlace (.Load (.Local ⟨mkName pf.ret⟩)), .StorageLive ⟨mkName unitTmpLoc⟩], terminator := .Intrinsic .AtomicStore [flagPtrExpr, constU8 1] (.Local ⟨mkName unitTmpLoc⟩) (some ⟨mkName doneRetBb⟩), kind := .Regular }),
                  (⟨mkName doneRetBb⟩, { statements := [.StorageDead ⟨mkName unitTmpLoc⟩], terminator := .Return, kind := .Regular }),
                  (⟨mkName cachedBb⟩, { statements := [.StorageDead ⟨mkName flagTmpLoc⟩, .Assign (.Local ⟨mkName pf.ret⟩) (.Load retBufPlace)], terminator := .Return, kind := .Regular })
                ]
                fastEqSpecMap (· == ·) (fastEqBasicBlock certEqFuel) fn.blocks
                  (extraBlks.foldl (fun acc (bn, b) => (acc.insert bn b).2) blocksRewritten)
              | _, _ => false
            | _ => false
          | _, _ => false
      | _, _ => false

theorem checkFunInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (pf : PolyFunction) (key : MonoKey)
    (promotedSubs : List (Nat × GlobalName × Ty)) (fn : Function)
    (h : checkFunInst T bundle prog tbl cert pf key promotedSubs fn = true) :
    FunInst T bundle prog tbl pf key fn := by
  unfold checkFunInst at h
  cases hsop : pf.specialOp? with
  | some sop =>
    simp only [hsop] at h
    exact .specialOp sop hsop (checkSpecialOpFunInst_sound T bundle prog tbl pf key.env fn sop h)
  | none =>
    simp only [hsop] at h
    cases hcik : (pf.constInitKind != .ConstOrPromoted)
    · simp only [hcik, Bool.false_eq_true, ↓reduceIte] at h
      have hcp : pf.constInitKind = .ConstOrPromoted := by
        cases hc : pf.constInitKind <;> first | rfl | exact absurd hcik (by rw [hc]; decide)
      cases hst : key.inStaticInit with
      | false =>
        simp only [hst, Bool.not_false, ↓reduceIte, Bool.and_eq_true] at h
        rcases h with ⟨hargs, hrest⟩
        have hargs' : pf.args = [] := List.isEmpty_iff.mp hargs
        cases hrp : pf.locals.find? (·.1 == pf.ret) with
        | none => simp [hrp] at hrest
        | some rp =>
          rcases rp with ⟨rpid, retPoly⟩
          simp only [hrp] at hrest
          have hrpid : rpid = pf.ret := Nat.eq_of_beq_eq_true (list_find?_some_mem _ _ hrp).2
          subst hrpid
          cases hrt : resolvePolyTy? T bundle key.env retPoly with
          | error _ => simp [hrt] at hrest
          | ok retTy =>
            cases hlay : retTy.layout? T with
            | none => simp [hrt, hlay] at hrest
            | some lay =>
              cases lay with
              | Slice _ _ | TraitObject _ | Tuple _ _ => simp [hrt, hlay] at hrest
              | Sized sz al =>
                cases hlck : tbl.staticInitLock with
                | none => simp [hrt, hlay, hlck] at hrest
                | some lockName =>
                  cases hcic : tbl.constInitCache pf.id key.env with
                  | none => simp [hrt, hlay, hlck, hcic] at hrest
                  | some bf =>
                    rcases bf with ⟨retBufName, flagName⟩
                    simp only [hrt, hlay, hlck, hcic] at hrest
                    cases hlg : prog.globals.get lockName with
                    | none => simp [hlg] at hrest
                    | some lg =>
                      cases hrbg : prog.globals.get retBufName with
                      | none => simp [hlg, hrbg] at hrest
                      | some rbg =>
                        cases hfg : prog.globals.get flagName with
                        | none => simp [hlg, hrbg, hfg] at hrest
                        | some fg =>
                          simp only [hlg, hrbg, hfg, Bool.and_eq_true] at hrest
                          rcases hrest with ⟨⟨⟨hglg, hgrbg⟩, hgfg⟩, hchain⟩
                          rw [fastEqGlobal_eq hglg] at hlg
                          rw [fastEqGlobal_eq hgrbg] at hrbg
                          rw [fastEqGlobal_eq hgfg] at hfg
                          cases hco : cert.constOuterChains.find? (fun (k, _, _, _) => fastEqMonoKey certEqFuel k key) with
                          | none => simp [hco] at hchain
                          | some entry =>
                            rcases entry with ⟨k, preSpec, postSpec, innerKey⟩
                            simp only [hco, Bool.and_eq_true] at hchain
                            rcases hchain with ⟨⟨⟨hfid, henv⟩, hin⟩, hfn⟩
                            cases hifn : tbl.fnOfKey innerKey with
                            | none => simp [hifn] at hfn
                            | some innerFnName =>
                              cases hpre : buildStaticInitEntries? T bundle prog tbl preSpec with
                              | none => simp [hifn, hpre] at hfn
                              | some preEntries =>
                                cases hpost : buildStaticInitEntries? T bundle prog tbl postSpec with
                                | none => simp [hifn, hpre, hpost] at hfn
                                | some postEntries =>
                                  simp only [hifn, hpre, hpost] at hfn
                                  obtain ⟨hpreLen, hpreAll⟩ := buildStaticInitEntries?_sound T bundle prog tbl preSpec preEntries hpre
                                  obtain ⟨hpostLen, hpostAll⟩ := buildStaticInitEntries?_sound T bundle prog tbl postSpec postEntries hpost
                                  exact .constOuter lockName retBufName flagName innerKey innerFnName
                                    preEntries postEntries (preSpec.map Prod.snd) (postSpec.map Prod.snd) retTy
                                    hsop hcp hst hargs' ⟨retPoly, hrp, hrt⟩ hlck hlg hcic
                                    ⟨sz, al, hlay, hrbg, hfg⟩ (by simp [hpreLen]) (by simp [hpostLen])
                                    hpreAll hpostAll (beq_iff_eq.mp hfid) (fastEqMonoEnv_eq certEqFuel henv) hin hifn
                                    (fastEqFunction_eq certEqFuel hfn)
      | true =>
        simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · simp at h
        · rename_i hnotStart
          have hStartEq : fn.start = ⟨mkName fn.start.raw.raw.toNat⟩ := by
            cases hst' : (fn.start != ⟨mkName fn.start.raw.raw.toNat⟩)
            · simp [bne] at hst'; exact bbName_eq_of_beq hst'
            · simp [hst'] at hnotStart
          cases hb0 : fn.blocks.get ⟨mkName fn.start.raw.raw.toNat⟩ with
          | none => simp [hb0] at h
          | some b0 =>
            cases b0 with | mk s0 t0 k0 =>
            cases s0 with
            | nil => simp [hb0] at h
            | cons st0 s0rest =>
              cases s0rest with
              | cons _ _ => simp [hb0] at h
              | nil =>
                cases st0 with
                | StorageLive flagTmpName =>
                  cases hb4 : fn.blocks.get ⟨mkName (fn.start.raw.raw.toNat + 4)⟩ with
                  | none => simp [hb0, hb4] at h
                  | some b4 =>
                    cases b4 with | mk s4 t4 k4 =>
                    cases s4 with
                    | nil => simp [hb0, hb4] at h
                    | cons st4 s4rest =>
                      cases s4rest with
                      | cons _ _ => simp [hb0, hb4] at h
                      | nil =>
                        cases st4 with
                        | StorageDead unitTmpName =>
                          simp only [hb0, hb4] at h
                          split at h
                          · simp at h
                          · rename_i htmpNe
                            have hFlagEq : flagTmpName = ⟨mkName flagTmpName.raw.raw.toNat⟩ := by
                              cases hf' : (flagTmpName != ⟨mkName flagTmpName.raw.raw.toNat⟩)
                              · simp [bne] at hf'; exact localName_eq_of_beq hf'
                              · simp [hf'] at htmpNe
                            have hUnitEq : unitTmpName = ⟨mkName unitTmpName.raw.raw.toNat⟩ := by
                              cases hu' : (unitTmpName != ⟨mkName unitTmpName.raw.raw.toNat⟩)
                              · simp [bne] at hu'; exact localName_eq_of_beq hu'
                              · simp [hu'] at htmpNe
                            cases hret : (((fn.locals.remove ⟨mkName unitTmpName.raw.raw.toNat⟩).2.remove ⟨mkName flagTmpName.raw.raw.toNat⟩).2).get ⟨mkName pf.ret⟩ with
                            | none => simp [hret] at h
                            | some retTy =>
                              cases hcic : tbl.constInitCache pf.id key.env with
                              | none => simp [hret, hcic] at h
                              | some bf =>
                                rcases bf with ⟨retBufName, flagName⟩
                                simp only [hret, hcic] at h
                                cases hlay : retTy.layout? T with
                                | none => simp [hlay] at h
                                | some lay =>
                                  cases lay with
                                  | Slice _ _ | TraitObject _ | Tuple _ _ => simp [hlay] at h
                                  | Sized sz al =>
                                    cases hrbg : prog.globals.get retBufName with
                                    | none => simp [hlay, hrbg] at h
                                    | some rbg =>
                                      cases hfg : prog.globals.get flagName with
                                      | none => simp [hlay, hrbg, hfg] at h
                                      | some fg =>
                                        simp only [hlay, hrbg, hfg, Bool.and_eq_true] at h
                                        rcases h with ⟨⟨⟨⟨hsf, hrbgEq⟩, hfgEq⟩, hlocsEq⟩, hblksEq⟩
                                        rw [fastEqGlobal_eq hrbgEq] at hrbg
                                        rw [fastEqGlobal_eq hfgEq] at hfg
                                        have hlocsEq' := fastEqSpecMap_eq (· == ·) (fastEqTy certEqFuel)
                                          (fun _ _ ha => localName_eq_of_beq ha) (fun _ _ hb => fastEqTy_eq certEqFuel hb) hlocsEq
                                        have hblksEq' := fastEqSpecMap_eq (· == ·) (fastEqBasicBlock certEqFuel)
                                          (fun _ _ ha => bbName_eq_of_beq ha) (fun _ _ hb => fastEqBasicBlock_eq certEqFuel hb) hblksEq
                                        exact .constInner promotedSubs retBufName flagName retTy
                                          ⟨mkName fn.start.raw.raw.toNat⟩ ⟨mkName (fn.start.raw.raw.toNat + 3)⟩ _ _
                                          hsop hcp hst
                                          (checkStandardFunInst_sound T bundle prog tbl cert pf key.env promotedSubs true _ hsf)
                                          hret hcic ⟨sz, al, hlay, hrbg, hfg⟩
                                          ⟨fn.start.raw.raw.toNat, flagTmpName.raw.raw.toNat, unitTmpName.raw.raw.toNat,
                                            fn.start.raw.raw.toNat + 1, fn.start.raw.raw.toNat + 2,
                                            fn.start.raw.raw.toNat + 4, fn.start.raw.raw.toNat + 5,
                                            hlocsEq', rfl, rfl, hStartEq, hblksEq'⟩
                        | _ => simp [hb0, hb4] at h
                | _ => simp [hb0] at h
    · simp only [hcik, ↓reduceIte] at h
      exact .standard promotedSubs hsop hcik
        (checkStandardFunInst_sound T bundle prog tbl cert pf key.env promotedSubs key.inStaticInit fn h)

def checkGlobalInst (T : Type) [Target T] (bundle : PolyBundle) (tbl : MonoTables)
    (g : PolyGlobalDecl) (mg : Global) : Bool :=
  !g.isThreadLocal &&
  match g.bytes with
  | none => false
  | some bytes =>
    match resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty with
    | .error _ => false
    | .ok effTy =>
      (if g.bytesFromRustc then
        match g.rustcTy with
        | some rTy => sameByteLayout rTy effTy
        | none => false
       else true) &&
      match (match effTy.layout? T with
        | some (.Sized sz al) =>
          if bytes.length == sz.bytes.toNat then
            some (if al.bytes > g.align.bytes then al else g.align)
          else none
        | some (.Slice elemSz al) =>
          if elemSz.bytes.toNat == 0 || bytes.length % elemSz.bytes.toNat == 0 then
            some (if al.bytes > g.align.bytes then al else g.align)
          else none
        | some (.Tuple head _) =>
          if bytes.length ≥ head.«end».bytes.toNat then
            some (if head.align.bytes > g.align.bytes then head.align else g.align)
          else none
        | _ => some g.align) with
      | none => false
      | some gAlign =>
        decide (gAlign.bytes ≥ 0) &&
        Target.validSize T ⟨gAlign.bytes.toNat⟩ &&
        let expectedRelocs := g.relocations.map fun r =>
          let targetName : GlobalName := match tbl.staticInitData r.globalId with
            | some (bn, _) => bn
            | none => ⟨mkName r.globalId⟩
          (⟨r.offset⟩, { name := targetName, offset := ⟨r.targetOffset⟩ })
        fastEqGlobal mg { bytes := bytes, relocations := expectedRelocs, align := gAlign }

theorem checkGlobalInst_sound (T : Type) [Target T] (bundle : PolyBundle) (tbl : MonoTables)
    (g : PolyGlobalDecl) (mg : Global)
    (h : checkGlobalInst T bundle tbl g mg = true) :
    GlobalInst T bundle tbl g mg := by
  unfold checkGlobalInst at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨htls, hrest⟩
  have htls' : g.isThreadLocal = false := by cases hb : g.isThreadLocal <;> first | rfl | simp [hb] at htls
  cases hb : g.bytes with
  | none => simp [hb] at hrest
  | some bytes =>
    cases hr : resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty with
    | error _ => simp [hb, hr] at hrest
    | ok effTy =>
      simp only [hb, hr, Bool.and_eq_true] at hrest
      rcases hrest with ⟨hrustc, hlay⟩
      have hrustc' : g.bytesFromRustc = true → ∃ rTy, g.rustcTy = some rTy ∧ sameByteLayout rTy effTy = true := by
        intro hbf; simp only [hbf, ↓reduceIte] at hrustc
        cases hrt : g.rustcTy with
        | none => simp [hrt] at hrustc
        | some rTy => simp only [hrt] at hrustc; exact ⟨rTy, rfl, hrustc⟩
      split at hlay
      · simp at hlay
      · rename_i gAlign hga
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlay
        rcases hlay with ⟨⟨hge0, hvs⟩, hmg⟩
        have hlayCond : match effTy.layout? T with
          | some (.Sized sz al) =>
            bytes.length = sz.bytes.toNat ∧
            gAlign = (if al.bytes > g.align.bytes then al else g.align)
          | some (.Slice elemSz al) =>
            (elemSz.bytes.toNat ≠ 0 → bytes.length % elemSz.bytes.toNat = 0) ∧
            gAlign = (if al.bytes > g.align.bytes then al else g.align)
          | some (.Tuple head _) =>
            bytes.length ≥ head.«end».bytes.toNat ∧
            gAlign = (if head.align.bytes > g.align.bytes then head.align else g.align)
          | _ => gAlign = g.align := by
          cases hel : effTy.layout? T with
          | none => simp [hel] at hga; exact hga.symm
          | some lay =>
            cases lay with
            | Sized sz al =>
              simp only [hel] at hga
              split at hga
              · rename_i hlen; simp only [Option.some.injEq] at hga
                exact ⟨beq_iff_eq.mp hlen, hga.symm⟩
              · simp at hga
            | Slice elemSz al =>
              simp only [hel] at hga
              split at hga
              · rename_i hmod; simp only [Option.some.injEq] at hga
                simp only [Bool.or_eq_true, beq_iff_eq] at hmod
                exact ⟨fun hne => by rcases hmod with h0 | hm; exact absurd h0 hne; exact hm, hga.symm⟩
              · simp at hga
            | Tuple head tail =>
              simp only [hel] at hga
              split at hga
              · rename_i hge; simp only [Option.some.injEq] at hga hge
                exact ⟨hge, hga.symm⟩
              · simp at hga
            | TraitObject tn => simp [hel] at hga; exact hga.symm
        exact {
          not_tls := htls'
          has_bytes := ⟨bytes, effTy, gAlign, hb, hr, hrustc', hlayCond, hge0, hvs, fastEqGlobal_eq hmg⟩
        }

def checkDropShimOk (T : Type) [Target T] (bundle : PolyBundle) (prog : Program) (tbl : MonoTables)
    (traitId : Nat) (dRef : ResolvedTraitRef) (fn : Function) : Bool :=
  let dynRawPtrTy : Ty := .Ptr (.Raw (.VTablePointer ⟨mkName traitId⟩))
  let loc0 : LocalName := ⟨mkName 0⟩
  let loc1 : LocalName := ⟨mkName 1⟩
  let bb0 : BbName := ⟨mkName 0⟩
  match dRef with
  | .NoopDestruct =>
    fastEqFunction certEqFuel fn {
      locals := ((SpecMap.empty.insert loc0 unitTy).2.insert loc1 dynRawPtrTy).2
      args := [loc1], ret := loc0, calling_convention := .Rust
      blocks := (SpecMap.empty.insert bb0 {
        statements := [.Validate (.Local loc1) true, .Assign (.Local loc0) (.Tuple [] unitTy)]
        terminator := .Return, kind := .Regular
      }).2
      start := bb0, implicit_writes := true
    }
  | .Impl destructImplId dTys dConsts dTrs =>
    match findTraitImpl? bundle destructImplId with
    | .error _ => false
    | .ok destructImpl =>
      match destructImpl.methods.find? (·.1 == 0) with
      | some (0, methodFun) =>
        let dEnv : MonoEnv := { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs }
        match (methodFun.typeArgs.mapM (resolvePoly? T bundle dEnv · true)).toOption,
              (methodFun.constArgs.mapM (resolveConstInt? T bundle dEnv)).toOption,
              (methodFun.traitRefs.mapM (resolveTraitRef? T bundle dEnv)).toOption with
        | some fTys, some fConsts, some fTrs =>
          let dropGlueKey : MonoKey := { funId := methodFun.funId, env := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs } }
          match tbl.fnOfKey dropGlueKey with
          | none => false
          | some dropGlueFn =>
            (prog.functions.get dropGlueFn).isSome &&
            let loc2 : LocalName := ⟨mkName 2⟩
            let bb1 : BbName := ⟨mkName 1⟩
            fastEqFunction certEqFuel fn {
              locals := (((SpecMap.empty.insert loc0 unitTy).2.insert loc1 dynRawPtrTy).2.insert loc2 (.Ptr (.Raw .None))).2
              args := [loc1], ret := loc0, calling_convention := .Rust
              blocks := ((SpecMap.empty.insert bb0 {
                statements := [.Validate (.Local loc1) true, .StorageLive loc2, .Assign (.Local loc2) (.UnOp .GetThinPointer (.Load (.Local loc1)))]
                terminator := .Call (.Constant (.FnPointer dropGlueFn) (.Ptr .FnPtr)) .Rust
                  [.ByValue (.Load (.Local loc2))] (.Local loc0) (some bb1) none
                kind := .Regular
              }).2.insert bb1 { statements := [.StorageDead loc2], terminator := .Return, kind := .Regular }).2
              start := bb0, implicit_writes := true
            }
        | _, _, _ => false
      | _ => false
  | _ => false

theorem checkDropShimOk_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program) (tbl : MonoTables)
    (traitId : Nat) (dRef : ResolvedTraitRef) (fn : Function)
    (h : checkDropShimOk T bundle prog tbl traitId dRef fn = true) :
    DropShimOk T bundle prog tbl traitId dRef fn := by
  unfold checkDropShimOk at h
  cases dRef with
  | NoopDestruct => exact Or.inl ⟨rfl, fastEqFunction_eq certEqFuel h⟩
  | Impl destructImplId dTys dConsts dTrs =>
    dsimp only [] at h
    cases hti : findTraitImpl? bundle destructImplId with
    | error _ => simp [hti] at h
    | ok destructImpl =>
      simp only [hti] at h
      cases hm : destructImpl.methods.find? (·.1 == 0) with
      | none => simp [hm] at h
      | some p =>
        rcases p with ⟨mid, methodFun⟩
        have hmid : mid = 0 := Nat.eq_of_beq_eq_true (list_find?_some_mem _ _ hm).2
        subst hmid
        simp only [hm] at h
        cases hts : (methodFun.typeArgs.mapM (resolvePoly? T bundle { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs } · true)).toOption with
        | none => simp [hts] at h
        | some fTys =>
          cases hcs : (methodFun.constArgs.mapM (resolveConstInt? T bundle { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs })).toOption with
          | none => simp [hts, hcs] at h
          | some fConsts =>
            cases htrs : (methodFun.traitRefs.mapM (resolveTraitRef? T bundle { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs })).toOption with
            | none => simp [hts, hcs, htrs] at h
            | some fTrs =>
              simp only [hts, hcs, htrs] at h
              cases hdg : tbl.fnOfKey { funId := methodFun.funId, env := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs } } with
              | none => simp [hdg] at h
              | some dropGlueFn =>
                simp only [hdg, Bool.and_eq_true, Option.isSome_iff_exists] at h
                rcases h with ⟨⟨gfn, hgfn⟩, hfnEq⟩
                have hts' : methodFun.typeArgs.mapM (resolvePoly? T bundle { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs } · true) = .ok fTys := by
                  cases hx : methodFun.typeArgs.mapM (resolvePoly? T bundle { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs } · true) <;> simp_all [Except.toOption]
                have hcs' : methodFun.constArgs.mapM (resolveConstInt? T bundle { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs }) = .ok fConsts := by
                  cases hx : methodFun.constArgs.mapM (resolveConstInt? T bundle { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs }) <;> simp_all [Except.toOption]
                have htrs' : methodFun.traitRefs.mapM (resolveTraitRef? T bundle { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs }) = .ok fTrs := by
                  cases hx : methodFun.traitRefs.mapM (resolveTraitRef? T bundle { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs }) <;> simp_all [Except.toOption]
                exact Or.inr ⟨destructImplId, dTys, dConsts, dTrs, destructImpl, methodFun,
                  { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs }, _, dropGlueFn,
                  rfl, hti, hm, rfl, ⟨fTys, fConsts, fTrs, hts', hcs', htrs', rfl⟩,
                  hdg, ⟨gfn, hgfn⟩, fastEqFunction_eq certEqFuel hfnEq⟩
  | _ => simp at h

def checkBuiltinSizedVTableInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (traitId : Nat) (selfTy : Ty) (pi : PointeeInfo)
    (dRef? : Option ResolvedTraitRef) (vt : VTable) : Bool :=
  match findTraitDecl? bundle traitId, pi.layout, pi.unsafe_cells with
  | .ok td, .Sized sz al, .Sized cells =>
    (vt.trait_name == ⟨mkName traitId⟩) &&
    (vt.size == sz) &&
    (vt.align == al) &&
    (vt.cells == cells) &&
    let slots := td.vtableMethodSlots.getD (List.range td.methods.length)
    (slots.all fun slotIdx =>
      td.dropSlot? == some slotIdx && (vt.methods.get ⟨mkName slotIdx⟩).isSome) &&
    (vt.methods.entries.all fun (slot, fnName) =>
      let slotIdx := slot.raw.raw.toNat
      (slot == ⟨mkName slotIdx⟩) &&
      slots.contains slotIdx &&
      (td.dropSlot? == some slotIdx) &&
      match dRef? with
      | none => false
      | some dRef =>
        (match tbl.dropShim traitId selfTy dRef with | some nm => nm == fnName | none => false) &&
        match prog.functions.get fnName with
        | some fn => checkDropShimOk T bundle prog tbl traitId dRef fn
        | none => false)
  | _, _, _ => false

private theorem traitMethodName_eq_of_compare {a b : TraitMethodName} (h : compare a b = .eq) : a = b := by
  cases a with | mk r1 => cases r1 with | mk u1 =>
  cases b with | mk r2 => cases r2 with | mk u2 =>
  unfold compare MiniRust.instOrdTraitMethodName MiniRust.instOrdTraitMethodName.ord
    Specr.instOrdName Specr.instOrdName.ord at h
  have hu : u1 = u2 := Std.LawfulEqOrd.eq_of_compare (by
    cases hc : compare u1 u2 <;> simp_all)
  subst hu; rfl

theorem checkBuiltinSizedVTableInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (traitId : Nat) (selfTy : Ty) (pi : PointeeInfo)
    (dRef? : Option ResolvedTraitRef) (vt : VTable)
    (h : checkBuiltinSizedVTableInst T bundle prog tbl traitId selfTy pi dRef? vt = true) :
    BuiltinSizedVTableInst T bundle prog tbl traitId selfTy pi dRef? vt := by
  unfold checkBuiltinSizedVTableInst at h
  cases htd : findTraitDecl? bundle traitId with
  | error _ => simp [htd] at h
  | ok td =>
    cases hlay : pi.layout with
    | Slice _ _ | TraitObject _ | Tuple _ _ => simp [htd, hlay] at h
    | Sized sz al =>
      cases huc : pi.unsafe_cells with
      | Slice _ | TraitObject | Tuple _ _ => simp [htd, hlay, huc] at h
      | Sized cells =>
        simp only [htd, hlay, huc, Bool.and_eq_true, List.all_eq_true] at h
        rcases h with ⟨⟨⟨⟨htn, hsz⟩, hal⟩, hcells⟩, hslots, hmeths⟩
        have hsz' := size_eq_of_beq hsz
        have hal' := align_eq_of_beq hal
        have hcells' : vt.cells = cells := beq_iff_eq.mp hcells
        rw [← hsz', ← hal'] at hlay
        rw [← hcells'] at huc
        refine ⟨⟨td, vt.align, htd, traitName_eq_of_beq htn, hlay, rfl, huc, ?_, ?_⟩⟩
        · intro slotIdx hmem
          have hs := hslots slotIdx hmem
          simp only [Option.isSome_iff_exists] at hs
          exact ⟨by cases hds : td.dropSlot? with | none => simp [hds] at hs | some v => simp only [hds] at hs; exact congrArg some (Nat.eq_of_beq_eq_true hs.1), hs.2⟩
        · intro slot fnName hget
          have hmem : (slot, fnName) ∈ vt.methods.entries := by
            unfold SpecMap.get at hget
            split at hget
            · rename_i ek ev hfind
              cases hget
              obtain ⟨hm, hcmp⟩ := list_find?_some_mem _ _ hfind
              have hek : ek = slot := traitMethodName_eq_of_compare (beq_iff_eq.mp hcmp)
              subst hek; exact hm
            · cases hget
          have hm := hmeths (slot, fnName) hmem
          simp only [List.contains_eq_mem, decide_eq_true_eq] at hm
          rcases hm with ⟨⟨⟨hslot, hin⟩, hdrop⟩, hdref⟩
          cases hd : dRef? with
          | none => simp [hd] at hdref
          | some dRef =>
            simp only [hd, Bool.and_eq_true] at hdref
            have hdrop' : td.dropSlot? = some slot.raw.raw.toNat := by
              cases hds : td.dropSlot? with | none => simp [hds] at hdrop | some v => simp only [hds] at hdrop; exact congrArg some (Nat.eq_of_beq_eq_true hdrop)
            have htbl' : tbl.dropShim traitId selfTy dRef = some fnName := by
              cases hl : tbl.dropShim traitId selfTy dRef <;> simp_all [BEq.beq]
              exact fnName_eq_of_beq hdref.1
            cases hfn : prog.functions.get fnName with
            | none => simp [hfn] at hdref
            | some fn =>
              simp only [hfn] at hdref
              exact ⟨slot.raw.raw.toNat, dRef, fn, traitMethodName_eq_of_beq hslot,
                hin, hdrop', rfl, htbl', by first | rfl | exact hfn, checkDropShimOk_sound T bundle prog tbl traitId dRef fn hdref.2⟩

private def extractSuperVtName? (fn : Function) : Option VTableName :=
  match fn.blocks.get ⟨mkName 0⟩ with
  | some { statements := [.Assign (.Local _) (.Constant (.VTablePointer superVtName) _)], .. } =>
    some superVtName
  | _ => none

def checkDeclaredVTableInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (globalId : Nat) (vtEnv : MonoEnv) (vt : VTable) : Bool :=
  match findVTableDecl? bundle globalId with
  | .error _ => false
  | .ok vtd =>
    match resolvePoly? T bundle vtEnv vtd.selfTy true with
    | .error _ => false
    | .ok rSelf =>
      match rSelf.pointee.layout, rSelf.pointee.unsafe_cells with
      | .Sized sz al, .Sized cells =>
        (vt.size == sz) &&
        (vt.align == al) &&
        (vt.cells == cells) &&
        (vt.trait_name == ⟨mkName vtd.traitId⟩) &&
        (vtd.methods.all fun (slotIdx, mFun) =>
          match vt.methods.get ⟨mkName slotIdx⟩ with
          | none => false
          | some fnName => checkCalleeInst T bundle prog tbl cert vtEnv false (.Fun mFun) (some fnName)) &&
        (vtd.superSlots.all fun ss =>
          match vt.methods.get ⟨mkName ss.slotIdx⟩ with
          | none => false
          | some fnName =>
            match prog.functions.get fnName with
            | none => false
            | some fn =>
              match extractSuperVtName? fn with
              | none => false
              | some superVtName =>
                (match tbl.superGetter superVtName ss.superTraitId with | some nm => nm == fnName | none => false) &&
                fastEqFunction certEqFuel fn (buildSuperVTableGetterFn superVtName ss.superTraitId)) &&
        (vt.methods.entries.all fun (slot, _) =>
          vtd.methods.any (fun (slotIdx, _) => slot == ⟨mkName slotIdx⟩) ||
          vtd.superSlots.any (fun ss => slot == ⟨mkName ss.slotIdx⟩))
      | _, _ => false

theorem checkDeclaredVTableInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (globalId : Nat) (vtEnv : MonoEnv) (vt : VTable)
    (h : checkDeclaredVTableInst T bundle prog tbl cert globalId vtEnv vt = true) :
    DeclaredVTableInst T bundle prog tbl globalId vtEnv vt := by
  unfold checkDeclaredVTableInst at h
  cases hvtd : findVTableDecl? bundle globalId with
  | error _ => simp [hvtd] at h
  | ok vtd =>
    cases hrs : resolvePoly? T bundle vtEnv vtd.selfTy true with
    | error _ => simp [hvtd, hrs] at h
    | ok rSelf =>
      cases hlay : rSelf.pointee.layout with
      | Slice _ _ | TraitObject _ | Tuple _ _ => simp [hvtd, hrs, hlay] at h
      | Sized sz al =>
        cases huc : rSelf.pointee.unsafe_cells with
        | Slice _ | TraitObject | Tuple _ _ => simp [hvtd, hrs, hlay, huc] at h
        | Sized cells =>
          simp only [hvtd, hrs, hlay, huc, Bool.and_eq_true, List.all_eq_true] at h
          rcases h with ⟨⟨⟨⟨⟨⟨hsz, hal⟩, hcells⟩, htn⟩, hmeths⟩, hsupers⟩, hentries⟩
          have hsz' := size_eq_of_beq hsz
          have hal' := align_eq_of_beq hal
          have hcells' : vt.cells = cells := beq_iff_eq.mp hcells
          rw [← hsz', ← hal'] at hlay
          rw [← hcells'] at huc
          refine ⟨⟨vtd, rSelf, vt.align, hvtd, hrs, hlay, rfl, huc, traitName_eq_of_beq htn, ?_, ?_, ?_⟩⟩
          · intro slotIdx mFun hmem
            have hm := hmeths (slotIdx, mFun) hmem
            dsimp only [] at hm
            cases hg : vt.methods.get ⟨mkName slotIdx⟩ with
            | none => simp [hg] at hm
            | some fnName =>
              simp only [hg] at hm
              exact ⟨fnName, rfl, checkCalleeInst_sound T bundle prog tbl cert vtEnv false (.Fun mFun) (some fnName) hm⟩
          · intro ss hmem
            have hs := hsupers ss hmem
            cases hg : vt.methods.get ⟨mkName ss.slotIdx⟩ with
            | none => simp [hg] at hs
            | some fnName =>
              simp only [hg] at hs
              cases hfn : prog.functions.get fnName with
              | none => simp [hfn] at hs
              | some fn =>
                simp only [hfn] at hs
                cases hx : extractSuperVtName? fn with
                | none => simp [hx] at hs
                | some superVtName =>
                  simp only [hx, Bool.and_eq_true] at hs
                  have htbl' : tbl.superGetter superVtName ss.superTraitId = some fnName := by
                    cases hl : tbl.superGetter superVtName ss.superTraitId with
                    | none => simp [hl] at hs
                    | some nm => simp only [hl] at hs; rw [fnName_eq_of_beq hs.1]
                  rw [fastEqFunction_eq certEqFuel hs.2] at hfn
                  exact ⟨superVtName, fnName, rfl, htbl', hfn⟩
          · intro slot fnName hget
            have hmem : (slot, fnName) ∈ vt.methods.entries := by
              unfold SpecMap.get at hget
              split at hget
              · rename_i ek ev hfind
                cases hget
                obtain ⟨hm, hcmp⟩ := list_find?_some_mem _ _ hfind
                have hek : ek = slot := traitMethodName_eq_of_compare (beq_iff_eq.mp hcmp)
                subst hek; exact hm
              · cases hget
            have he := hentries (slot, fnName) hmem
            dsimp only [] at he
            simp only [Bool.or_eq_true, List.any_eq_true] at he
            rcases he with ⟨⟨slotIdx, mFun⟩, h1, h2⟩ | ⟨ss, h1, h2⟩
            · exact Or.inl ⟨slotIdx, mFun, traitMethodName_eq_of_beq h2, h1⟩
            · exact Or.inr ⟨ss, traitMethodName_eq_of_beq h2, h1⟩

private def checkSuperVTableStep (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef)
    (superRef : ResolvedTraitRef) (superVtName : VTableName) : Bool :=
  match superRef with
  | .Impl sImplId sTys sConsts sTrs =>
    let sEnv : MonoEnv := { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs }
    match findTraitImpl? bundle sImplId with
    | .error _ => false
    | .ok sTimpl =>
      match sTimpl.vtableGlobalId with
      | some sVtGid =>
        (match tbl.vtOfKey { globalId := sVtGid, env := sEnv } with | some nm => nm == superVtName | none => false) &&
        (prog.vtables.get superVtName).isSome
      | none =>
        (match tbl.synthVtOf sImplId sEnv with | some nm => nm == superVtName | none => false) &&
        (prog.vtables.get superVtName).isSome
  | .Builtin sTid _ _ =>
    (match tbl.builtinVtOf sTid rSelf.ty rSelf.pointee selfDestructRef? with | some nm => nm == superVtName | none => false) &&
    (prog.vtables.get superVtName).isSome
  | _ => false

private theorem checkSuperVTableStep_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (vtEnv : MonoEnv) (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef)
    (superRef : ResolvedTraitRef) (superVtName : VTableName)
    (h : checkSuperVTableStep T bundle prog tbl rSelf selfDestructRef? superRef superVtName = true) :
    SuperVTableStep T bundle prog tbl vtEnv rSelf selfDestructRef? superRef superVtName := by
  unfold checkSuperVTableStep at h
  cases superRef with
  | Impl sImplId sTys sConsts sTrs =>
    dsimp only [] at h
    cases hti : findTraitImpl? bundle sImplId with
    | error _ => simp [hti] at h
    | ok sTimpl =>
      simp only [hti] at h
      cases hvg : sTimpl.vtableGlobalId with
      | some sVtGid =>
        simp only [hvg, Bool.and_eq_true, Option.isSome_iff_exists] at h
        have htbl' : tbl.vtOfKey { globalId := sVtGid, env := { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs } } = some superVtName := by
          cases hl : tbl.vtOfKey _ <;> simp_all [BEq.beq]; exact vtableName_eq_of_beq h.1
        exact .implVt sImplId { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs } sTimpl sVtGid superVtName
          hti hvg htbl' h.2
      | none =>
        simp only [hvg, Bool.and_eq_true, Option.isSome_iff_exists] at h
        have htbl' : tbl.synthVtOf sImplId { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs } = some superVtName := by
          cases hl : tbl.synthVtOf _ _ <;> simp_all [BEq.beq]; exact vtableName_eq_of_beq h.1
        exact .synthVt sImplId { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs } sTimpl superVtName
          hti hvg htbl' h.2
  | Builtin sTid assocs isCC =>
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    have htbl' : tbl.builtinVtOf sTid rSelf.ty rSelf.pointee selfDestructRef? = some superVtName := by
      cases hl : tbl.builtinVtOf _ _ _ _ <;> simp_all [BEq.beq]; exact vtableName_eq_of_beq h.1
    exact .builtinVt sTid assocs isCC superVtName htbl' h.2
  | _ => simp at h

private def extractMethodShimInfo? (fn : Function) : Option (FnName × Ty × CallingConvention × Bool) :=
  match fn.locals.get ⟨mkName 1⟩, fn.blocks.get ⟨mkName 0⟩ with
  | some dynRecvTy, some { terminator := .Call (.Constant (.FnPointer concreteFn) (.Ptr .FnPtr)) _ (arg0 :: _) _ _ _, .. } =>
    let isByVal := match arg0 with | .InPlace _ => true | .ByValue _ => false
    some (concreteFn, dynRecvTy, fn.calling_convention, isByVal)
  | _, _ => none

def checkSynthesizedVTableInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (implId : Nat) (vtEnv : MonoEnv) (vt : VTable) : Bool :=
  match findTraitImpl? bundle implId with
  | .error _ => false
  | .ok timpl =>
    match findTraitDecl? bundle timpl.traitId, timpl.implTypeArgs[0]? with
    | .ok td, some selfPolyTy =>
      match resolvePoly? T bundle vtEnv selfPolyTy true with
      | .error _ => false
      | .ok rSelf =>
        let selfDestructRef? : Option (Option ResolvedTraitRef) :=
          match td.selfDestructClauseIdx? with
          | none => some none
          | some dIdx =>
            match timpl.impliedTraitRefs[dIdx]? with
            | none => none
            | some dTrId => (resolveTraitRef? T bundle vtEnv dTrId).toOption.map some
        match selfDestructRef?, rSelf.pointee.layout, rSelf.pointee.unsafe_cells with
        | some sdr?, .Sized sz al, .Sized cells =>
          (vt.trait_name == ⟨mkName td.id⟩) &&
          (vt.size == sz) &&
          (vt.align == al) &&
          (vt.cells == cells) &&
          let slots := td.vtableMethodSlots.getD (List.range td.methods.length)
          (slots.all fun slotIdx => (vt.methods.get ⟨mkName slotIdx⟩).isSome) &&
          (vt.methods.entries.all fun (slot, fnName) =>
            let slotIdx := slot.raw.raw.toNat
            (slot == ⟨mkName slotIdx⟩) &&
            slots.contains slotIdx &&
            match prog.functions.get fnName with
            | none => false
            | some fn =>
              match td.vtableMethodMap.find? (·.2 == slotIdx) with
              | some (methodId, _) =>
                match timpl.methods.find? (·.1 == methodId), extractMethodShimInfo? fn with
                | some (_, methodFun), some (concreteFn, dynRecvTy, shimAbi, isByVal) =>
                  checkCalleeInst T bundle prog tbl cert vtEnv false (.Fun methodFun) (some concreteFn) &&
                  (match tbl.vtableMethodShim td.id concreteFn dynRecvTy shimAbi isByVal with | some nm => nm == fnName | none => false)
                | _, _ => false
              | none =>
                if td.vtableMethodSlots.isNone then
                  match timpl.methods.find? (·.1 == slotIdx), extractMethodShimInfo? fn with
                  | some (_, methodFun), some (concreteFn, dynRecvTy, shimAbi, isByVal) =>
                    checkCalleeInst T bundle prog tbl cert vtEnv false (.Fun methodFun) (some concreteFn) &&
                    (match tbl.vtableMethodShim td.id concreteFn dynRecvTy shimAbi isByVal with | some nm => nm == fnName | none => false)
                  | _, _ => false
                else if td.dropSlot? == some slotIdx then
                  match sdr? with
                  | none => false
                  | some dRef =>
                    (match tbl.dropShim td.id rSelf.ty dRef with | some nm => nm == fnName | none => false) &&
                    checkDropShimOk T bundle prog tbl td.id dRef fn
                else
                  match td.superTraitSlots.find? (·.1 == slotIdx) with
                  | none => false
                  | some (_, impIdx, superTraitId) =>
                    match timpl.impliedTraitRefs[impIdx]? with
                    | none => false
                    | some superTrId =>
                      match resolveTraitRef? T bundle vtEnv superTrId, extractSuperVtName? fn with
                      | .ok superRef, some superVtName =>
                        checkSuperVTableStep T bundle prog tbl rSelf sdr? superRef superVtName &&
                        (match tbl.superGetter superVtName superTraitId with | some nm => nm == fnName | none => false) &&
                        fastEqFunction certEqFuel fn (buildSuperVTableGetterFn superVtName superTraitId)
                      | _, _ => false)
        | _, _, _ => false
    | _, _ => false

theorem checkSynthesizedVTableInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (implId : Nat) (vtEnv : MonoEnv) (vt : VTable)
    (h : checkSynthesizedVTableInst T bundle prog tbl cert implId vtEnv vt = true) :
    SynthesizedVTableInst T bundle prog tbl implId vtEnv vt := by
  unfold checkSynthesizedVTableInst at h
  cases hti : findTraitImpl? bundle implId with
  | error _ => simp [hti] at h
  | ok timpl =>
    cases htd : findTraitDecl? bundle timpl.traitId with
    | error _ => simp [hti, htd] at h
    | ok td =>
      cases hst : timpl.implTypeArgs[0]? with
      | none => simp [hti, htd, hst] at h
      | some selfPolyTy =>
        cases hrs : resolvePoly? T bundle vtEnv selfPolyTy true with
        | error _ => simp [hti, htd, hst, hrs] at h
        | ok rSelf =>
          simp only [hti, htd, hst, hrs] at h
          cases hsdr : (match td.selfDestructClauseIdx? with
            | none => some none
            | some dIdx =>
              match timpl.impliedTraitRefs[dIdx]? with
              | none => none
              | some dTrId => (resolveTraitRef? T bundle vtEnv dTrId).toOption.map some) with
          | none => simp [hsdr] at h
          | some sdr? =>
            simp only [hsdr] at h
            cases hlay : rSelf.pointee.layout with
            | Slice _ _ | TraitObject _ | Tuple _ _ => simp [hlay] at h
            | Sized sz al =>
              cases huc : rSelf.pointee.unsafe_cells with
              | Slice _ | TraitObject | Tuple _ _ => simp [hlay, huc] at h
              | Sized cells =>
                simp only [hlay, huc, Bool.and_eq_true, List.all_eq_true] at h
                rcases h with ⟨⟨⟨⟨htn, hsz⟩, hal⟩, hcells⟩, hslots, hmeths⟩
                have hsz' := size_eq_of_beq hsz
                have hal' := align_eq_of_beq hal
                have hcells' : vt.cells = cells := beq_iff_eq.mp hcells
                rw [← hsz', ← hal'] at hlay
                rw [← hcells'] at huc
                have hsdrMatch : match td.selfDestructClauseIdx? with
                  | some dIdx => ∃ dTrId dRef, timpl.impliedTraitRefs[dIdx]? = some dTrId ∧
                      resolveTraitRef? T bundle vtEnv dTrId = .ok dRef ∧ sdr? = some dRef
                  | none => sdr? = none := by
                  cases hd : td.selfDestructClauseIdx? with
                  | none => simp [hd] at hsdr; exact hsdr.symm
                  | some dIdx =>
                    simp only [hd] at hsdr
                    cases hitr : timpl.impliedTraitRefs[dIdx]? with
                    | none => simp [hitr] at hsdr
                    | some dTrId =>
                      simp only [hitr] at hsdr
                      cases hrt : resolveTraitRef? T bundle vtEnv dTrId with
                      | error _ => simp [hrt, Except.toOption] at hsdr
                      | ok dRef => simp [hrt, Except.toOption] at hsdr; exact ⟨dTrId, dRef, by first | exact hitr | exact rfl, by first | exact hrt | exact rfl, hsdr.symm⟩
                refine ⟨⟨timpl, td, selfPolyTy, rSelf, vt.align, sdr?, hti, htd, hst, hrs, hsdrMatch,
                  traitName_eq_of_beq htn, hlay, rfl, huc, ?_, ?_⟩⟩
                · intro slotIdx hmem
                  have hs := hslots slotIdx hmem
                  simp only [Option.isSome_iff_exists] at hs
                  exact hs
                · intro slot fnName hget
                  have hmem : (slot, fnName) ∈ vt.methods.entries := by
                    unfold SpecMap.get at hget
                    split at hget
                    · rename_i ek ev hfind
                      cases hget
                      obtain ⟨hm, hcmp⟩ := list_find?_some_mem _ _ hfind
                      have hek : ek = slot := traitMethodName_eq_of_compare (beq_iff_eq.mp hcmp)
                      subst hek; exact hm
                    · cases hget
                  have hm := hmeths (slot, fnName) hmem
                  simp only [List.contains_eq_mem, decide_eq_true_eq] at hm
                  rcases hm with ⟨⟨hslot, hin⟩, hfnCase⟩
                  refine ⟨slot.raw.raw.toNat, traitMethodName_eq_of_beq hslot, hin, ?_⟩
                  cases hfn : prog.functions.get fnName with
                  | none => simp [hfn] at hfnCase
                  | some fn =>
                    simp only [hfn] at hfnCase
                    cases hvmm : td.vtableMethodMap.find? (·.2 == slot.raw.raw.toNat) with
                    | some pair =>
                      rcases pair with ⟨methodId, sidx⟩
                      have hsidx : sidx = slot.raw.raw.toNat := Nat.eq_of_beq_eq_true (list_find?_some_mem _ _ hvmm).2
                      subst hsidx
                      simp only [hvmm] at hfnCase
                      cases htm : timpl.methods.find? (·.1 == methodId) with
                      | none => simp [htm] at hfnCase
                      | some mpair =>
                        rcases mpair with ⟨mid', methodFun⟩
                        have hmid' : mid' = methodId := Nat.eq_of_beq_eq_true (list_find?_some_mem _ _ htm).2
                        subst mid'
                        simp only [htm] at hfnCase
                        cases hsh : extractMethodShimInfo? fn with
                        | none => simp [hsh] at hfnCase
                        | some shinfo =>
                          rcases shinfo with ⟨concreteFn, dynRecvTy, shimAbi, isByVal⟩
                          simp only [hsh, Bool.and_eq_true] at hfnCase
                          have htbl' : tbl.vtableMethodShim td.id concreteFn dynRecvTy shimAbi isByVal = some fnName := by
                            cases hl : tbl.vtableMethodShim td.id concreteFn dynRecvTy shimAbi isByVal <;>
                              simp_all [BEq.beq]; exact fnName_eq_of_beq hfnCase.2
                          exact Or.inl ⟨methodId, methodFun, concreteFn, dynRecvTy, shimAbi, isByVal,
                            Or.inl (by first | rfl | exact hvmm), htm,
                            checkCalleeInst_sound T bundle prog tbl cert vtEnv false (.Fun methodFun) (some concreteFn) hfnCase.1,
                            htbl', fn, by first | rfl | exact hfn⟩
                    | none =>
                      simp only [hvmm] at hfnCase
                      cases hsn : td.vtableMethodSlots.isNone with
                      | true =>
                        simp only [hsn, ↓reduceIte] at hfnCase
                        cases htm : timpl.methods.find? (·.1 == slot.raw.raw.toNat) with
                        | none => simp [htm] at hfnCase
                        | some mpair =>
                          rcases mpair with ⟨mid', methodFun⟩
                          have hmid' : mid' = slot.raw.raw.toNat := Nat.eq_of_beq_eq_true (list_find?_some_mem _ _ htm).2
                          subst hmid'
                          cases hsh : extractMethodShimInfo? fn with
                          | none => simp [htm, hsh] at hfnCase
                          | some shinfo =>
                            rcases shinfo with ⟨concreteFn, dynRecvTy, shimAbi, isByVal⟩
                            simp only [htm, hsh, Bool.and_eq_true] at hfnCase
                            have htbl' : tbl.vtableMethodShim td.id concreteFn dynRecvTy shimAbi isByVal = some fnName := by
                              cases hl : tbl.vtableMethodShim td.id concreteFn dynRecvTy shimAbi isByVal <;>
                                simp_all [BEq.beq]; exact fnName_eq_of_beq hfnCase.2
                            exact Or.inl ⟨slot.raw.raw.toNat, methodFun, concreteFn, dynRecvTy, shimAbi, isByVal,
                              Or.inr ⟨by first | rfl | exact hvmm, by first | rfl | exact hsn, rfl⟩, htm,
                              checkCalleeInst_sound T bundle prog tbl cert vtEnv false (.Fun methodFun) (some concreteFn) hfnCase.1,
                              htbl', fn, by first | rfl | exact hfn⟩
                      | false =>
                        simp only [hsn, Bool.false_eq_true, ↓reduceIte] at hfnCase
                        cases hds : (td.dropSlot? == some slot.raw.raw.toNat) with
                        | true =>
                          simp only [hds, ↓reduceIte] at hfnCase
                          have hds' : td.dropSlot? = some slot.raw.raw.toNat := by
                            cases hd' : td.dropSlot? with
                            | none => simp [hd'] at hds
                            | some v => simp only [hd'] at hds; exact congrArg some (Nat.eq_of_beq_eq_true hds)
                          cases hsdrV : sdr? with
                          | none => simp [hsdrV] at hfnCase
                          | some dRef =>
                            simp only [hsdrV, Bool.and_eq_true] at hfnCase
                            have htbl' : tbl.dropShim td.id rSelf.ty dRef = some fnName := by
                              cases hl : tbl.dropShim td.id rSelf.ty dRef <;> simp_all [BEq.beq]
                              exact fnName_eq_of_beq hfnCase.1
                            exact Or.inr (Or.inl ⟨dRef, fn, by first | rfl | exact hvmm, by first | rfl | exact hsn,
                              hds', rfl, htbl', by first | rfl | exact hfn,
                              checkDropShimOk_sound T bundle prog tbl td.id dRef fn hfnCase.2⟩)
                        | false =>
                          simp only [hds, Bool.false_eq_true, ↓reduceIte] at hfnCase
                          have hdsNe : td.dropSlot? ≠ some slot.raw.raw.toNat := by
                            intro heq; rw [heq] at hds; simp at hds
                          cases hstSlot : td.superTraitSlots.find? (·.1 == slot.raw.raw.toNat) with
                          | none => simp [hstSlot] at hfnCase
                          | some triple =>
                            rcases triple with ⟨sidx, impIdx, superTraitId⟩
                            have hsidx : sidx = slot.raw.raw.toNat := Nat.eq_of_beq_eq_true (list_find?_some_mem _ _ hstSlot).2
                            subst hsidx
                            simp only [hstSlot] at hfnCase
                            cases hitr : timpl.impliedTraitRefs[impIdx]? with
                            | none => simp [hitr] at hfnCase
                            | some superTrId =>
                              simp only [hitr] at hfnCase
                              cases hsr : resolveTraitRef? T bundle vtEnv superTrId with
                              | error _ => simp [hsr] at hfnCase
                              | ok superRef =>
                                cases hx : extractSuperVtName? fn with
                                | none => simp [hsr, hx] at hfnCase
                                | some superVtName =>
                                  simp only [hsr, hx, Bool.and_eq_true] at hfnCase
                                  rcases hfnCase with ⟨⟨hstep, hget⟩, heqFn⟩
                                  have htbl' : tbl.superGetter superVtName superTraitId = some fnName := by
                                    cases hl : tbl.superGetter superVtName superTraitId <;> simp_all [BEq.beq]
                                    exact fnName_eq_of_beq hget
                                  exact Or.inr (Or.inr ⟨impIdx, superTraitId, superTrId, superRef, superVtName,
                                    by first | rfl | exact hvmm, by first | rfl | exact hsn, hdsNe,
                                    by first | rfl | exact hstSlot, hitr, hsr,
                                    checkSuperVTableStep_sound T bundle prog tbl vtEnv rSelf sdr? superRef superVtName hstep,
                                    htbl', by rw [fastEqFunction_eq certEqFuel heqFn]⟩)

/-! ## Section 7: `checkMonoInst` and `checkMonoInst_sound` -/

def checkMonoInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program) (cert : MonoCert) : Bool :=
  let tbl := MonoTables.ofCert cert
  let mainKey : MonoKey := { funId := cert.mainId, env := { tyArgs := [], constArgs := [], traitArgs := [] } }
  checkProgramWfFuel T prog cert.wfFuel &&
  (bundle.startFn == some cert.mainId) &&
  (match tbl.fnOfKey mainKey with | some nm => nm == cert.mainName | none => false) &&
  (match prog.functions.get prog.start with
   | some startFn => fastEqFunction certEqFuel startFn (makeStartFunction cert.mainName)
   | none => false) &&
  fastEqTraitMap prog.traits (buildTraitsMap bundle) &&
  (cert.fns.all fun (key, fnName, promSubs) =>
    match findFun? bundle key.funId, prog.functions.get fnName with
    | .ok pf, some fn => checkFunInst T bundle prog tbl cert pf key promSubs fn
    | _, _ => false) &&
  (cert.globals.all fun (gid, gName) =>
    (gName == ⟨mkName gid⟩) &&
    match bundle.globals.find? (·.id == gid), prog.globals.get gName with
    | some g, some mg => checkGlobalInst T bundle tbl g mg
    | _, _ => false) &&
  (cert.vtables.all fun (k, vn) =>
    match prog.vtables.get vn with
    | some vt => checkDeclaredVTableInst T bundle prog tbl cert k.globalId k.env vt
    | none => false) &&
  (cert.synthVTables.all fun (implId, env, vn) =>
    match prog.vtables.get vn with
    | some vt => checkSynthesizedVTableInst T bundle prog tbl cert implId env vt
    | none => false) &&
  (cert.builtinVTs.all fun (tid, selfTy, pi, dRef?, vn) =>
    match prog.vtables.get vn with
    | some vt => checkBuiltinSizedVTableInst T bundle prog tbl tid selfTy pi dRef? vt
    | none => false)

theorem checkMonoInst_sound (T : Type) [Target T] (bundle : PolyBundle)
    (mono : Program) (cert : MonoCert)
    (h : checkMonoInst T bundle mono cert = true) :
    MonoInst T bundle mono := by
  unfold checkMonoInst at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hstart⟩, hmain⟩, hstartFn⟩, htraits⟩, hfns⟩, hglobs⟩, hvts⟩, hsynth⟩, hbuilts⟩
  let tbl := MonoTables.ofCert cert
  have hstart' : bundle.startFn = some cert.mainId := by
    cases hbs : bundle.startFn with
    | none => simp [hbs] at hstart
    | some id => simp only [hbs] at hstart; exact congrArg some (Nat.eq_of_beq_eq_true hstart)
  have hmain' : tbl.fnOfKey { funId := cert.mainId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } = some cert.mainName := by
    dsimp only [tbl]
    cases hl : (MonoTables.ofCert cert).fnOfKey { funId := cert.mainId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } with
    | none => simp [hl] at hmain
    | some nm => simp only [hl] at hmain; rw [fnName_eq_of_beq hmain]
  have hstartFn' : mono.functions.get mono.start = some (makeStartFunction cert.mainName) := by
    cases hg : mono.functions.get mono.start with
    | none => simp [hg] at hstartFn
    | some sfn => simp only [hg] at hstartFn; rw [fastEqFunction_eq certEqFuel hstartFn]
  refine ⟨tbl, cert.mainId, cert.mainName, {
    prog_wf := checkProgramWfFuel_sound T mono cert.wfFuel hwf
    start_id := hstart'
    main_entry := hmain'
    start_fn := hstartFn'
    traits_eq := fastEqTraitMap_eq htraits
    fns_ok := ?_
    globals_ok := ?_
    vtables_ok := ⟨?_, ?_, ?_⟩
  }⟩
  · intro key fnName hlook
    change (cert.fns.find? (fun p => fastEqMonoKey certEqFuel p.1 key)).map (·.2.1) = some fnName at hlook
    cases hf : cert.fns.find? (fun p => fastEqMonoKey certEqFuel p.1 key) with
    | none => simp [hf] at hlook
    | some entry =>
      rcases entry with ⟨k, fnm, promSubs⟩
      simp only [hf, Option.map_some, Option.some.injEq] at hlook
      subst hlook
      obtain ⟨hmem, hkeyEq⟩ := list_find?_some_mem _ _ hf
      have hk : k = key := fastEqMonoKey_eq certEqFuel hkeyEq
      subst hk
      have hall := hfns (k, fnm, promSubs) hmem
      dsimp only [] at hall
      cases hpf : findFun? bundle k.funId with
      | error _ => simp [hpf] at hall
      | ok pf =>
        cases hfn : mono.functions.get fnm with
        | none => simp [hpf, hfn] at hall
        | some fn =>
          simp only [hpf, hfn] at hall
          exact ⟨pf, fn, by first | rfl | exact hpf, by first | rfl | exact hfn,
            checkFunInst_sound T bundle mono tbl cert pf k promSubs fn hall⟩
  · intro gid gName hlook
    change (cert.globals.find? (fun p => p.1 == gid)).map (·.2) = some gName at hlook
    cases hf : cert.globals.find? (fun p => p.1 == gid) with
    | none => simp [hf] at hlook
    | some entry =>
      rcases entry with ⟨gId', gnm⟩
      simp only [hf, Option.map_some, Option.some.injEq] at hlook
      subst hlook
      obtain ⟨hmem, hgidEq⟩ := list_find?_some_mem _ _ hf
      have hgid : gId' = gid := beq_iff_eq.mp hgidEq
      subst hgid
      have hall := hglobs (gId', gnm) hmem
      simp only at hall
      rcases hall with ⟨hgnm, hrest⟩
      have hgnm' := globalName_eq_of_beq hgnm
      cases hg : bundle.globals.find? (·.id == gId') with
      | none => simp [hg] at hrest
      | some g =>
        cases hmg : mono.globals.get gnm with
        | none => simp [hg, hmg] at hrest
        | some mg =>
          simp only [hg, hmg] at hrest
          have hg' : bundle.globals.toList.find? (·.id == gId') = some g := by
            simpa [Array.find?_toList] using hg
          obtain ⟨hgMem, hgId⟩ := list_find?_some_mem _ _ hg'
          exact ⟨g, mg, hgMem, beq_iff_eq.mp hgId, hgnm', by first | rfl | exact hmg,
            checkGlobalInst_sound T bundle tbl g mg hrest⟩
  · intro k vn hlook
    change (cert.vtables.find? (fun p => fastEqVTableMonoKey certEqFuel p.1 k)).map (·.2) = some vn at hlook
    cases hf : cert.vtables.find? (fun p => fastEqVTableMonoKey certEqFuel p.1 k) with
    | none => simp [hf] at hlook
    | some entry =>
      rcases entry with ⟨k', vn'⟩
      simp only [hf, Option.map_some, Option.some.injEq] at hlook
      subst hlook
      obtain ⟨hmem, hkEq⟩ := list_find?_some_mem _ _ hf
      have hk : k' = k := fastEqVTableMonoKey_eq certEqFuel hkEq
      subst hk
      have hall := hvts (k', vn') hmem
      dsimp only [] at hall
      cases hvt : mono.vtables.get vn' with
      | none => simp [hvt] at hall
      | some vt =>
        simp only [hvt] at hall
        exact ⟨vt, by first | rfl | exact hvt, checkDeclaredVTableInst_sound T bundle mono tbl cert k'.globalId k'.env vt hall⟩
  · intro implId env vn hlook
    change (cert.synthVTables.find? (fun p => p.1 == implId && fastEqMonoEnv certEqFuel p.2.1 env)).map (·.2.2) = some vn at hlook
    cases hf : cert.synthVTables.find? (fun p => p.1 == implId && fastEqMonoEnv certEqFuel p.2.1 env) with
    | none => simp [hf] at hlook
    | some entry =>
      rcases entry with ⟨iid', env', vn'⟩
      simp only [hf, Option.map_some, Option.some.injEq] at hlook
      subst hlook
      obtain ⟨hmem, hpairEq⟩ := list_find?_some_mem _ _ hf
      simp only [Bool.and_eq_true] at hpairEq
      have hiid : iid' = implId := beq_iff_eq.mp hpairEq.1
      have henv : env' = env := fastEqMonoEnv_eq certEqFuel hpairEq.2
      subst hiid; subst henv
      have hall := hsynth (iid', env', vn') hmem
      dsimp only [] at hall
      cases hvt : mono.vtables.get vn' with
      | none => simp [hvt] at hall
      | some vt =>
        simp only [hvt] at hall
        exact ⟨vt, by first | rfl | exact hvt, checkSynthesizedVTableInst_sound T bundle mono tbl cert iid' env' vt hall⟩
  · intro tid selfTy pi dRef? vn hlook
    change (cert.builtinVTs.find? (fun p =>
      p.1 == tid && fastEqTy certEqFuel p.2.1 selfTy && p.2.2.1 == pi &&
      fastEqOption (fastEqResolvedTraitRef certEqFuel) p.2.2.2.1 dRef?)).map (·.2.2.2.2) = some vn at hlook
    cases hf : cert.builtinVTs.find? (fun p =>
      p.1 == tid && fastEqTy certEqFuel p.2.1 selfTy && p.2.2.1 == pi &&
      fastEqOption (fastEqResolvedTraitRef certEqFuel) p.2.2.2.1 dRef?) with
    | none => simp [hf] at hlook
    | some entry =>
      rcases entry with ⟨tid', selfTy', pi', dRef'?, vn'⟩
      simp only [hf, Option.map_some, Option.some.injEq] at hlook
      subst hlook
      obtain ⟨hmem, hkeyEq⟩ := list_find?_some_mem _ _ hf
      simp only [Bool.and_eq_true] at hkeyEq
      have htid : tid' = tid := beq_iff_eq.mp hkeyEq.1.1.1
      have hty : selfTy' = selfTy := fastEqTy_eq certEqFuel hkeyEq.1.1.2
      have hpi : pi' = pi := pointeeInfo_eq_of_beq hkeyEq.1.2
      have hdr : dRef'? = dRef? :=
        fastEqOption_eq _ (fun _ _ hx => fastEqResolvedTraitRef_eq certEqFuel hx) hkeyEq.2
      subst htid; subst hty; subst hpi; subst hdr
      have hall := hbuilts (tid', selfTy', pi', dRef'?, vn') hmem
      dsimp only [] at hall
      cases hvt : mono.vtables.get vn' with
      | none => simp [hvt] at hall
      | some vt =>
        simp only [hvt] at hall
        exact ⟨vt, by first | rfl | exact hvt, checkBuiltinSizedVTableInst_sound T bundle mono tbl tid' selfTy' pi' dRef'? vt hall⟩

end MiniRust.Poly



