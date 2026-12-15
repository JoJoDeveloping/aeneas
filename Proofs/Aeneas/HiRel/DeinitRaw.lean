/-
  Layer-3 Stack/Place Deinitialization & Raw-Byte Relocation Bridges (`Aeneas.HiRel.DeinitRaw`).
  - Section 3 (`OwnRawBytesDefs`): Place-independent byte payload `evalOwnRawBytesWith` / `ownRawBytes`.
  - Section 4 (`RawMemcpyAndRelocate`): `ownValPlace_memcpy`, `ownValPlace_of_rawBytes`, `ownValPlace_relocate_raw`.
  - Section 5 (`PlaceDeinit`): `deinit_ownValPlace`, `ownValPlace_bot_iff_uninit`, `lupd_deinit_stack_slot`, `deinit_ownHiPlace`.
-/
import Proofs.Aeneas.HiRel.DeinitRawAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.HiRel

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC _root_.LLBC.Poly

local notation "ByteVal" => _root_.LLBC.ByteVal

/-! ## Section 3: Place-Independent Byte Payload (`evalOwnRawBytesWith`, `ownRawBytes`) -/

section OwnRawBytesDefs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

mutual
  /-- Polymorphic application body for `evalOwnRawBytesWith`, capturing the place-independent
      byte invariant and ghost resources associated with `ownValPlace` under `SemCtx.empty`. -/
  noncomputable def evalOwnRawBytesPolyWith
      (baseRaw : SemTyInterp T GF pc → LLBCThreadId → LLBCVal → List ByteVal → IProp GF)
      (κ : InstCtx T GF pc sem) (nst : Bool) (id : PolyTyId)
      (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
      (γt : LLBCThreadId) (v : LLBCVal) (bs : List ByteVal) (aliasFuel : Nat := 64) : IProp GF :=
    match TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64,
          TyApp.resolveList? T pc κ tyApps true 64, TyApp.resolveTraitArgs? T pc κ trArgs,
          getPolyTy? pc.bundle id with
    | .ok rty, .ok rTys, .ok rTrs, .ok pty =>
      let outerLoanRaw? : Option (IProp GF) :=
        match v with | .bot => some iprop(emp) | .loanMut _ | .loanShr _ _ => some iprop(⌜False⌝) | _ => none
      match outerLoanRaw? with
      | some P => P
      | none =>
        let monoEnv : MonoEnv := { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
        match pty with
        | .Int it _ =>
          iprop(∃ n : Int, ⌜v = .int n ∧ it.canRepresent n = true ∧
              OptionT.run (rty.ty.decode T bs) = ITree.ret (some (.Int n))⌝ ∗
            val_valid T pc.env (.Int n) rty.ty)
        | .Bool =>
          iprop(∃ b : Bool, ⌜v = .bool b ∧
              OptionT.run (rty.ty.decode T bs) = ITree.ret (some (.Bool b))⌝ ∗
            val_valid T pc.env (.Bool b) rty.ty)
        | .Char =>
          iprop(∃ c : UInt32, ⌜v = .char c ∧
              [(0xD800, 0xE000), (0x110000, 0x100000000)].any
                (fun (s, e) => s ≤ Int.ofNat c.toNat && Int.ofNat c.toNat < e) = false ∧
              OptionT.run (rty.ty.decode T bs) = ITree.ret (some (.Int (Int.ofNat c.toNat)))⌝ ∗
            val_valid T pc.env (.Int (Int.ofNat c.toNat)) rty.ty)
        | .RawByte =>
          iprop(∃ b : ByteVal, ⌜v = .rawByte b ∧
              OptionT.run (rty.ty.decode T bs) = ITree.ret (some (.Union [[b]]))⌝ ∗
            val_valid T pc.env (.Union [[b]]) rty.ty)
        | .FnDef _ =>
          iprop(⌜v = .fnDef ∧ OptionT.run (rty.ty.decode T bs) = ITree.ret (some (.Tuple []))⌝ ∗
            val_valid T pc.env (.Tuple []) rty.ty)
        | .FnPtr _ _ _ _ =>
          iprop(∃ ptr : MrThinPtr, ⌜v = .fnPtr ptr ∧
              OptionT.run (rty.ty.decode T bs) = ITree.ret (some (.Ptr (ptr.widen none)))⌝ ∗
            val_valid T pc.env (.Ptr (ptr.widen none)) rty.ty)
        | .RawPtr _ _ | .DynMetadata _ | .VTablePtr _ =>
          iprop(∃ ptr : MrPtr, ⌜v = .rawPtr ptr ∧
              OptionT.run (rty.ty.decode T bs) = ITree.ret (some (.Ptr ptr))⌝ ∗
            val_valid T pc.env (.Ptr ptr) rty.ty)
        | .Never => iprop(⌜False⌝)
        | .PtrMetadata _ =>
          iprop(∃ mv : MrValue, ⌜OptionT.run (rty.ty.decode T bs) = ITree.ret (some mv)⌝ ∗
            val_valid T pc.env mv rty.ty ∗
            concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv 64)
        | .Ref .Mutable inner =>
          match v with
          | .borrowMut ℓ v_in =>
            iprop(∃ p' : MrPlace, ⌜OptionT.run (rty.ty.decode T bs) = ITree.ret (some (.Ptr p'.ptr))⌝ ∗
              val_valid T pc.env (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p') ∗
              evalOwnPlace κ (evalTyAppPreds κ) (.poly inner tyApps cArgs trArgs) γt p' v_in 64)
          | .borrowRes ℓ =>
            iprop(∃ p' : MrPlace, ⌜OptionT.run (rty.ty.decode T bs) = ITree.ret (some (.Ptr p'.ptr))⌝ ∗
              val_valid T pc.env (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p'))
          | _ => iprop(⌜False⌝)
        | .Ref .Immutable _ =>
          iprop(∃ (ℓ : Loan) (p' : MrPlace), ⌜v = .borrowShr ℓ ∧
              OptionT.run (rty.ty.decode T bs) = ITree.ret (some (.Ptr p'.ptr))⌝ ∗
            val_valid T pc.env (.Ptr p'.ptr) rty.ty ∗ (ℓ ↦addr p'))
        | .Box inner _ =>
          let innerApp := TyApp.poly inner tyApps cArgs trArgs
          match v with
          | .box p' inner_v => iprop(∃ (bid : AllocId) (sz : Size) (al : Align),
              ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧ p'.ptr.metadata = none ∧
                p'.aligned = true ∧ 0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
                (match TyApp.resolve? T pc κ innerApp false 64 with | .ok irty => irty.ty.layout? T = some (.Sized sz al) | .error _ => False) ∧
                OptionT.run (rty.ty.decode T bs) = ITree.ret (some (.Ptr p'.ptr))⌝ ∗
              val_valid T pc.env (.Ptr p'.ptr) rty.ty ∗ stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al ∗
              evalOwnPlace κ (evalTyAppPreds κ) innerApp γt p' inner_v 64)
          | _ => iprop(⌜False⌝)
        | .Array elem _ =>
          match rty.ty, v with
          | .Array mElem mCount, .array vs =>
            match mElem.layout? T with
            | some (.Sized elemSz _) =>
              if vs.length == mCount.toNat then
                iprop(⌜bs.length = mCount.toNat * elemSz.bytesNat⌝ ∗
                  evalOwnRawBytesArrayElemsWith baseRaw κ (TyApp.polyWith nst elem tyApps cArgs trArgs) elemSz 0 γt vs bs aliasFuel)
              else iprop(⌜False⌝)
            | _ => iprop(⌜False⌝)
          | _, _ => iprop(⌜False⌝)
        | .Pattern base _ =>
          match aliasFuel with
          | 0 => iprop(⌜False⌝)
          | aliasFuel' + 1 =>
            iprop(∃ mv : MrValue, ⌜OptionT.run (rty.ty.decode T bs) = ITree.ret (some mv)⌝ ∗ val_valid T pc.env mv rty.ty ∗
              concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv (aliasFuel' + 1) ∗
              evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst base tyApps cArgs trArgs) γt v aliasFuel')
        | .TypeVar depth vid =>
          if depth == 0 then
            match harg : tyApps[vid]? with
            | some a =>
              have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg); rw [TyApp.polyWith_sizeOf]; omega
              evalOwnRawBytesWith baseRaw κ a γt v bs aliasFuel
            | none => iprop(⌜False⌝)
          else iprop(⌜False⌝)
        | .TraitType trId assocId extraTys extraConsts extraTrs =>
          match aliasFuel with
          | 0 => iprop(⌜False⌝)
          | aliasFuel' + 1 =>
            match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs trId assocId extraTys extraConsts extraTrs nst with
            | some a => iprop(⌜∃ r_a, TyApp.resolve? T pc κ a false 64 = .ok r_a ∧ r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee⌝ ∗
                evalOwnRawBytesWith baseRaw κ a γt v bs aliasFuel')
            | none =>
              if isPureScalarTy rty.ty then
                iprop(∃ mv : MrValue, ⌜OptionT.run (rty.ty.decode T bs) = ITree.ret (some mv)⌝ ∗
                  val_valid T pc.env mv rty.ty ∗ concretizesResolvedTy T pc rty.ty v mv)
              else iprop(⌜False⌝)
        | .Adt declId tArgs cArgs' trArgs' =>
          match findAdt? pc.bundle declId, resolveConstsAndTraitsLocal T pc.bundle monoEnv cArgs' trArgs' 63 with
          | .ok adt, .ok (mConsts', rTraits') =>
            let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
            let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
            match adt.kind with
            | .Alias inner =>
              match aliasFuel with
              | 0 => iprop(⌜False⌝)
              | aliasFuel' + 1 => guardAliasResolve (TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty)
                  (evalOwnRawBytesWith baseRaw κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) γt v bs aliasFuel')
            | _ =>
              match sem.adtEnv declId with
              | some _ => iprop(⌜False⌝)
              | none =>
                if adt.isBox then
                  match tArgs[0]? with
                  | some inner =>
                    let innerApp := TyApp.poly inner tyApps cArgs trArgs
                    match v with
                    | .box p' inner_v => iprop(∃ (bid : AllocId) (sz : Size) (al : Align),
                        ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧ p'.ptr.metadata = none ∧
                          p'.aligned = true ∧ 0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
                          (match TyApp.resolve? T pc κ innerApp false 64 with | .ok irty => irty.ty.layout? T = some (.Sized sz al) | .error _ => False) ∧
                          OptionT.run (rty.ty.decode T bs) = ITree.ret (some (.Ptr p'.ptr))⌝ ∗
                        val_valid T pc.env (.Ptr p'.ptr) rty.ty ∗ stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al ∗
                        evalOwnPlace κ (evalTyAppPreds κ) innerApp γt p' inner_v 64)
                    | _ => iprop(⌜False⌝)
                  | none => iprop(⌜False⌝)
                else if adt.isUnsafeCell || adt.isUnsafePinned then
                  match v, rty.ty.layout? T with
                  | .unsafeCell cid bs', some (.Sized sz _) => iprop(⌜bs = bs' ∧ bs'.length = sz.bytesNat⌝ ∗ pcellAuth cid (some bs') ∗ (∃ q_idle, pcellPark cid 1 q_idle))
                  | _, _ => iprop(⌜False⌝)
                else
                  match adt.kind with
                  | .Struct fields =>
                    let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                    match rty.ty, v with
                    | .Tuple sizedFields head none, .tuple vs =>
                      if vs.length == sizedFields.length && vs.length == fieldApps.length then
                        iprop(⌜bs.length = head.headSizeAndAlign.1.bytesNat⌝ ∗
                          evalOwnRawBytesFieldListWith baseRaw κ fieldApps sizedFields γt vs bs aliasFuel)
                      else iprop(⌜False⌝)
                    | _, _ => iprop(⌜False⌝)
                  | .Enum variants =>
                    match rty.ty, v with
                    | .Enum vmap _ _ size _, .variant d vs =>
                      match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
                      | some (_, _, vFields), some var =>
                        let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
                        match var.ty with
                        | .Tuple vSized _ none =>
                          if vs.length == vSized.length && vs.length == vFieldApps.length then
                            iprop(⌜bs.length = size.bytesNat ∧
                                ∀ e ∈ var.tagger.entries,
                                  tagBytesCheck T e (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)⌝ ∗
                              evalOwnRawBytesFieldListWith baseRaw κ vFieldApps vSized γt vs bs aliasFuel)
                          else iprop(⌜False⌝)
                        | _ => iprop(⌜False⌝)
                      | _, _ => iprop(⌜False⌝)
                    | _, _ => iprop(⌜False⌝)
                  | .Union _ =>
                    iprop(∃ cs : List (List ByteVal), ⌜v = .union cs ∧
                        OptionT.run (rty.ty.decode T bs) = ITree.ret (some (.Union cs))⌝ ∗
                      val_valid T pc.env (.Union cs) rty.ty)
                  | .Opaque | .Alias _ => iprop(⌜False⌝)
          | _, _ => iprop(⌜False⌝)
        | .Str | .Slice _ | .DynTrait _ _ _ _ _ _ _ _ | .Unsupported _ => iprop(⌜False⌝)
    | _, _, _, _ => iprop(⌜False⌝)
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; change _ < _; assumption)
      | (apply Prod.Lex.left; change _ < _; simp only [LLBCVal.array.sizeOf_spec]; omega)
      | (apply Prod.Lex.left; change _ < _; simp only [LLBCVal.tuple.sizeOf_spec]; omega)
      | (apply Prod.Lex.left; change _ < _; simp only [LLBCVal.variant.sizeOf_spec]; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  /-- Place-independent raw-byte ownership at syntactic `TyApp` `t` parameterized by `baseRaw`. -/
  noncomputable def evalOwnRawBytesWith
      (baseRaw : SemTyInterp T GF pc → LLBCThreadId → LLBCVal → List ByteVal → IProp GF)
      (κ : InstCtx T GF pc sem) (t : TyApp)
      (γt : LLBCThreadId) (v : LLBCVal) (bs : List ByteVal) (aliasFuel : Nat := 64) : IProp GF :=
    match t with
    | .base i => (match κ.tyArgs[i]? with | some I => baseRaw I γt v bs | none => iprop(⌜False⌝))
    | .assoc c a => (match κ.traitArgs[c]?.bind (·.assocSem a) with | some I => baseRaw I γt v bs | none => iprop(⌜False⌝))
    | .poly id tyApps cArgs trArgs => evalOwnRawBytesPolyWith baseRaw κ true id tyApps cArgs trArgs γt v bs aliasFuel
    | .polyNoTrees id tyApps cArgs trArgs => evalOwnRawBytesPolyWith baseRaw κ false id tyApps cArgs trArgs γt v bs aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by all_goals (simp only [TyApp.polyWith]; apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega)

  /-- Field-list raw-byte ownership helper for structs and enum variants. -/
  noncomputable def evalOwnRawBytesFieldListWith
      (baseRaw : SemTyInterp T GF pc → LLBCThreadId → LLBCVal → List ByteVal → IProp GF)
      (κ : InstCtx T GF pc sem) :
      List TyApp → List (Offset × Ty) → LLBCThreadId → List LLBCVal → List ByteVal → Nat → IProp GF
    | [], [], _, [], _, _ => iprop(emp)
    | ft :: fts, f :: fs, γt, v :: vs, bs, aliasFuel =>
      iprop(evalOwnRawBytesWith baseRaw κ ft γt v (subsliceBytes bs f.1.bytesNat (tyBytesSize T f.2)) aliasFuel ∗
        evalOwnRawBytesFieldListWith baseRaw κ fts fs γt vs bs aliasFuel)
    | _, _, _, _, _, _ => iprop(⌜False⌝)
  termination_by _ _ _ vs _ _ => (sizeOf vs, 0, 0, 2)
  decreasing_by all_goals (apply Prod.Lex.left; simp_wf; omega)

  /-- Array-element raw-byte ownership helper. -/
  noncomputable def evalOwnRawBytesArrayElemsWith
      (baseRaw : SemTyInterp T GF pc → LLBCThreadId → LLBCVal → List ByteVal → IProp GF)
      (κ : InstCtx T GF pc sem) (elemApp : TyApp) (elemSz : Size) (idx : Nat) (γt : LLBCThreadId) :
      List LLBCVal → List ByteVal → Nat → IProp GF
    | [], _, _ => iprop(emp)
    | w :: ws, bs, aliasFuel =>
      iprop(evalOwnRawBytesWith baseRaw κ elemApp γt w (subsliceBytes bs (idx * elemSz.bytesNat) elemSz.bytesNat) aliasFuel ∗
        evalOwnRawBytesArrayElemsWith baseRaw κ elemApp elemSz (idx + 1) γt ws bs aliasFuel)
  termination_by vs _ _ => (sizeOf vs, 0, 0, 2)
  decreasing_by all_goals (apply Prod.Lex.left; simp_wf; omega)
end

/-- Default base-leaf raw-byte interpretation for any sized `SemTyInterp` satisfying
    `ownPlace_bot` and `ownPlace_iff_ownVal` (i.e., when `v = .bot` or
    `v.hasNoBot ∧ v.hasNoOuterUnsafeCell ∧ (freeze ∨ hasNoOuterAdt)`). -/
noncomputable def defaultBaseRaw (I : SemTyInterp T GF pc)
    (γt : LLBCThreadId) (v : LLBCVal) (bs : List ByteVal) : IProp GF :=
  match v with
  | .bot => iprop(⌜I.resolvedTy.pointee.layout.isSized = true⌝)
  | _ =>
    if v.hasOuterLoan = false ∧ v.hasNoBot = true ∧ v.hasNoOuterUnsafeCell = true ∧
       (I.resolvedTy.pointee.freeze = true ∨ v.hasNoOuterAdt = true) then
      iprop(∃ mv : MrValue, ⌜I.resolvedTy.pointee.layout.isSized = true ∧
          OptionT.run (I.resolvedTy.ty.decode T bs) = ITree.ret (some mv)⌝ ∗
        val_valid T pc.env mv I.resolvedTy.ty ∗ I.concretizes v mv ∗ I.ownNoAddr γt v)
    else iprop(⌜False⌝)

/-- Place-independent raw-byte ownership at syntactic `TyApp` `t` (using `defaultBaseRaw`). -/
noncomputable def evalOwnRawBytes (κ : InstCtx T GF pc sem) (t : TyApp)
    (γt : LLBCThreadId) (v : LLBCVal) (bs : List ByteVal) (aliasFuel : Nat := 64) : IProp GF :=
  evalOwnRawBytesWith defaultBaseRaw κ t γt v bs aliasFuel

/-- Place-independent raw-byte ownership at polymorphic type `pty` with custom `baseRaw`. -/
noncomputable def ownRawBytesWith
    (baseRaw : SemTyInterp T GF pc → LLBCThreadId → LLBCVal → List ByteVal → IProp GF)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (pty : PolyTyId) (v : LLBCVal) (bs : List ByteVal) : IProp GF :=
  evalOwnRawBytesWith baseRaw κ (TyApp.ofPoly κ pty) γt v bs 64

/-- Place-independent raw-byte ownership at polymorphic type `pty` (using `defaultBaseRaw`). Independent of `p`. -/
noncomputable def ownRawBytes (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (pty : PolyTyId) (v : LLBCVal) (bs : List ByteVal) : IProp GF :=
  evalOwnRawBytes κ (TyApp.ofPoly κ pty) γt v bs 64

/-- Witness that a `SemTyInterp` factors `I.ownPlace` into `live_place_pts_raw ∗ rawBytes`
    (independent of base address `p`) for all `v.hasOuterLoan = false`. -/
structure SemInterpRawOk (I : SemTyInterp T GF pc) where
  rawBytes : LLBCThreadId → LLBCVal → List ByteVal → IProp GF
  ownPlace_raw_iff : ∀ γt p v, v.hasOuterLoan = false →
    I.ownPlace γt p v ⊣⊢@{IProp GF}
      iprop(∃ bs : List ByteVal, live_place_pts_raw T pc.env p (.own 1) bs I.resolvedTy.ty ∗ rawBytes γt v bs)

/-- Witness that a `SemTyInterp` can always be deinitialized to `live_place_pts_uninit` for `v.hasNoLoans = true`. -/
class SemInterpDeinitOk (I : SemTyInterp T GF pc) : Prop where
  ownPlace_deinit : ∀ γt p v, v.hasNoLoans = true →
    I.ownPlace γt p v ⊢@{IProp GF} live_place_pts_uninit T pc.env p (.own 1) I.resolvedTy.ty

/-- Membership of a `SemTyInterp` in `κ.tyArgs` or `κ.traitArgs`. -/
def InstCtxMem (κ : InstCtx T GF pc sem) (I : SemTyInterp T GF pc) : Prop :=
  (∃ i : Nat, κ.tyArgs[i]? = some I) ∨
  (∃ c a : Nat, Option.bind κ.traitArgs[c]? (fun (s : TraitClauseSpec T GF pc) => s.assocSem a) = some I)

/-- Collection of `SemInterpRawOk` witnesses for all type/assoc args in `κ`. -/
structure InstCtxRawOk (κ : InstCtx T GF pc sem) where
  forBase : ∀ I : SemTyInterp T GF pc, InstCtxMem κ I → SemInterpRawOk I

/-- Base-leaf handler extracted from `InstCtxRawOk`. -/
noncomputable def InstCtxRawOk.baseRaw {κ : InstCtx T GF pc sem} (h : InstCtxRawOk κ)
    (I : SemTyInterp T GF pc) (γt : LLBCThreadId) (v : LLBCVal) (bs : List ByteVal) : IProp GF := by
  classical
  exact if hmem : InstCtxMem κ I then (h.forBase I hmem).rawBytes γt v bs else iprop(⌜False⌝)

/-- Empty `InstCtxRawOk` when `κ.tyArgs = [] ∧ κ.traitArgs = []`. -/
noncomputable def InstCtxRawOk.empty (κ : InstCtx T GF pc sem) (hty : κ.tyArgs = []) (htr : κ.traitArgs = []) : InstCtxRawOk κ where
  forBase I hmem := by
    exfalso; rcases hmem with ⟨i, hi⟩ | ⟨c, a, ha⟩
    · rw [hty] at hi; simp at hi
    · rw [htr] at ha; simp at ha

/-- Deinitialization compatibility for all type/assoc args in `κ`. -/
def InstCtxDeinitOk (κ : InstCtx T GF pc sem) : Prop := ∀ I : SemTyInterp T GF pc, InstCtxMem κ I → SemInterpDeinitOk I

theorem InstCtxDeinitOk.empty (κ : InstCtx T GF pc sem) (hty : κ.tyArgs = []) (htr : κ.traitArgs = []) : InstCtxDeinitOk κ := by
  intro I hmem; rcases hmem with ⟨i, hi⟩ | ⟨c, a, ha⟩
  · rw [hty] at hi; simp at hi
  · rw [htr] at ha; simp at ha

theorem SemInterpRawOk.toDeinitOk {I : SemTyInterp T GF pc} (h : SemInterpRawOk I) : SemInterpDeinitOk I where
  ownPlace_deinit γt p v hno := by
    iintro Hown; icases (h.ownPlace_raw_iff γt p v (LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans hno)).mp $$ Hown with ⟨%bs, Hraw, _⟩
    iapply live_place_pts_raw_to_uninit; iexact Hraw

theorem InstCtxRawOk.toDeinitOk {κ : InstCtx T GF pc sem} (h : InstCtxRawOk κ) : InstCtxDeinitOk κ := fun I hmem => (h.forBase I hmem).toDeinitOk

/-- Leaf compatibility condition under which `defaultBaseRaw` is exact for `(I, v)`. -/
def BaseLeafRawCompat (I : SemTyInterp T GF pc) (v : LLBCVal) : Prop :=
  I.resolvedTy.pointee.layout.isSized = true ∧
  (v = .bot ∨ (v.hasNoBot = true ∧ v.hasNoOuterUnsafeCell = true ∧ (I.resolvedTy.pointee.freeze = true ∨ v.hasNoOuterAdt = true)))

theorem defaultBaseRaw_iff_ownPlace (I : SemTyInterp T GF pc) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) (hcompat : BaseLeafRawCompat I v) :
    I.ownPlace γt p v ⊣⊢@{IProp GF} iprop(∃ bs : List ByteVal, live_place_pts_raw T pc.env p (.own 1) bs I.resolvedTy.ty ∗ defaultBaseRaw I γt v bs) := by
  rcases hcompat with ⟨hsized, rfl | ⟨hbot, huc, hadt⟩⟩
  · rw [(I.ownPlace_bot γt p hsized).to_eq]; unfold live_place_pts_uninit defaultBaseRaw
    isplit
    · iintro ⟨%bs, Hraw⟩; iexists bs; isplitl [Hraw]; · iexact Hraw
      ipureintro; exact hsized
    · iintro ⟨%bs, Hraw, _⟩; iexists bs; iexact Hraw
  · have hne : v ≠ .bot := fun h => by subst h; simp at hbot
    have hmatch : ∀ bs, defaultBaseRaw I γt v bs =
        iprop(∃ mv : MrValue, ⌜I.resolvedTy.pointee.layout.isSized = true ∧ OptionT.run (I.resolvedTy.ty.decode T bs) = ITree.ret (some mv)⌝ ∗
          val_valid T pc.env mv I.resolvedTy.ty ∗ I.concretizes v mv ∗ I.ownNoAddr γt v) := fun bs => by
      unfold defaultBaseRaw; cases v <;> first | exact absurd rfl hne | (dsimp only; split; rfl; rename_i hfail; exact absurd ⟨hno, hbot, huc, hadt⟩ hfail)
    simp only [hmatch]; rw [(I.ownPlace_iff_ownVal γt p v hsized hno hbot huc hadt).to_eq]; unfold live_place_pts
    isplit
    · iintro ⟨%mv, ⟨%bs, %hdec, Hraw, Hvv⟩, Hc, Hna⟩
      iexists bs; isplitl [Hraw]; · iexact Hraw
      iexists mv; isplitr; · ipureintro; exact ⟨hsized, hdec⟩
      iframe Hvv Hc Hna
    · iintro ⟨%bs, Hraw, %mv, ⟨_, %hdec⟩, Hvv, Hc, Hna⟩
      iexists mv; isplitl [Hraw Hvv]
      · iexists bs; isplitr; · ipureintro; exact hdec
        iframe Hraw Hvv
      · iframe Hc Hna

end OwnRawBytesDefs

local macro "clean_outer_loan_dr" hno:ident hne:ident : tactic =>
  `(tactic| (
    split
    { rename_i heq_ol; split at heq_ol
      { exact absurd rfl $hne:ident }
      { simp [LLBCVal.hasOuterLoan] at $hno:ident }
      { simp [LLBCVal.hasOuterLoan] at $hno:ident }
      { cases heq_ol } }
    try dsimp only))

/-! ## Section 4: Master Byte-Factorization & Relocation (`ownValPlace_memcpy`, `ownValPlace_relocate_raw`) -/

section RawMemcpyAndRelocate

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T}

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem live_place_pts_raw_factor (env : GlobalEnv (BasicMem T)) (p : MrPlace) (mv : MrValue) (ty : Ty) (R : IProp GF) :
    live_place_pts T env p (.own 1) mv ty ∗ R ⊣⊢@{IProp GF}
      iprop(∃ bs : List ByteVal, live_place_pts_raw T env p (.own 1) bs ty ∗ ⌜OptionT.run (ty.decode T bs) = ITree.ret (some mv)⌝ ∗ val_valid T env mv ty ∗ R) := by
  unfold live_place_pts; isplit
  · iintro ⟨⟨%bs, %hdec, Hraw, Hvv⟩, HR⟩; iexists bs; isplitl [Hraw]; · iexact Hraw
    isplitr; · ipureintro; exact hdec
    iframe Hvv HR
  · iintro ⟨%bs, Hraw, %hdec, Hvv, HR⟩; isplitr [HR]
    · iexists bs; isplitr; · ipureintro; exact hdec
      iframe Hraw Hvv
    · iexact HR

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem match_clean_val_place_raw_dr (v : LLBCVal) (hno : v.hasOuterLoan = false) (hne : v ≠ .bot) (A : IProp GF) (p : MrPlace) (D : IProp GF) :
    (match (match v with | .bot => some A | .loanMut ℓ => some iprop(ℓ ↦addr p) | .loanShr ℓ _ => some iprop(ℓ ↦addr p) | _ => none) with
     | some P => P | none => D) = D := by cases v <;> first | exact False.elim (hne rfl) | exact False.elim (Bool.noConfusion hno) | rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem match_clean_val_bytes_raw_dr (v : LLBCVal) (hno : v.hasOuterLoan = false) (hne : v ≠ .bot) {GF' : BundledGFunctors} (A B D : IProp GF') :
    (match (match v with | .bot => some A | .loanMut _ | .loanShr _ _ => some B | _ => none) with
     | some P => P | none => D) = D := by cases v <;> first | exact False.elim (hne rfl) | exact False.elim (Bool.noConfusion hno) | rfl

private theorem evalOwnRawBytesFieldList_poly_error_dr {sem : SemCtx T GF pc}
    (baseRaw : SemTyInterp T GF pc → LLBCThreadId → LLBCVal → List ByteVal → IProp GF) (κ : InstCtx T GF pc sem) (aliasFuel : Nat) :
    ∀ (fieldApps : List TyApp) (sizedFields : List (Offset × Ty)) (γt : LLBCThreadId) (vs : List LLBCVal) (bs : List ByteVal)
      (i : Nat) (hi1 : i < fieldApps.length) (_hi2 : i < sizedFields.length) (_hi3 : i < vs.length)
      {fid : PolyTyId} {subApps : List TyApp} {mConsts : List Int} {subTrArgs : List (TraitArg TyApp)} {e : String},
      fieldApps[i]'hi1 = .poly fid subApps mConsts subTrArgs → TyApp.resolve? T pc κ (.poly fid subApps mConsts subTrArgs) false 64 = .error e →
      evalOwnRawBytesFieldListWith baseRaw κ fieldApps sizedFields γt vs bs aliasFuel ⊢@{IProp GF} iprop(⌜False⌝)
  | [], _, _, _, _, _, hi1, _, _, _, _, _, _, _, _, _ => absurd hi1 (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, _, _, hi2, _, _, _, _, _, _, _, _ => absurd hi2 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, _, [], _, _, _, _, hi3, _, _, _, _, _, _, _ => absurd hi3 (Nat.not_lt_zero _)
  | _ :: ts, f0 :: fs, γt, v0 :: vs, bs, 0, _, _, _, fid, subApps, mConsts, subTrArgs, _, hfa, herr => by
    simp only [List.getElem_cons_zero] at hfa
    have h0 : evalOwnRawBytesWith baseRaw κ (.poly fid subApps mConsts subTrArgs) γt v0 (subsliceBytes bs f0.1.bytesNat (tyBytesSize T f0.2)) aliasFuel = iprop(⌜False⌝) := by
      rw [evalOwnRawBytesWith]; unfold evalOwnRawBytesPolyWith; simp only [TyApp.polyWith_true, herr]
    unfold evalOwnRawBytesFieldListWith; rw [hfa, h0]; iintro ⟨%hf, _⟩; exact False.elim hf
  | _ :: ts, _ :: fs, γt, _ :: vs, bs, j + 1, hi1, hi2, hi3, _, _, _, _, _, hfa, herr => by
    simp only [List.getElem_cons_succ] at hfa; unfold evalOwnRawBytesFieldListWith; iintro ⟨_, Hrest⟩
    iapply (evalOwnRawBytesFieldList_poly_error_dr baseRaw κ aliasFuel ts fs γt vs bs j (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2) (Nat.lt_of_succ_lt_succ hi3) hfa herr); iexact Hrest

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem raw_factor_ex {α : Type _} (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (mv : α → MrValue) (P : α → Prop) :
    iprop(∃ x : α, ⌜P x⌝ ∗ live_place_pts T env p (.own 1) (mv x) ty) ⊣⊢@{IProp GF}
      iprop(∃ bs : List ByteVal, live_place_pts_raw T env p (.own 1) bs ty ∗ ∃ x : α, ⌜P x ∧ OptionT.run (ty.decode T bs) = ITree.ret (some (mv x))⌝ ∗ val_valid T env (mv x) ty) := by
  isplit
  · iintro ⟨%x, %hx, Hpts⟩; icases (live_place_pts_raw_factor env p (mv x) ty iprop(emp)).mp $$ [Hpts] with ⟨%bs, Hraw, %hdec, Hvv, _⟩; · iframe Hpts
    iexists bs; isplitl [Hraw]; · iexact Hraw
    iexists x; isplitr; · ipureintro; exact ⟨hx, hdec⟩
    iexact Hvv
  · iintro ⟨%bs, Hraw, %x, ⟨%hx, %hdec⟩, Hvv⟩; iexists x; isplitr; · ipureintro; exact hx
    unfold live_place_pts; iexists bs; isplitr; · ipureintro; exact hdec
    iframe Hraw Hvv

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem raw_factor_ex2 {α : Type _} (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (mv : α → MrValue) (P1 P2 : α → Prop) :
    iprop(∃ x : α, ⌜P1 x ∧ P2 x⌝ ∗ live_place_pts T env p (.own 1) (mv x) ty) ⊣⊢@{IProp GF}
      iprop(∃ bs : List ByteVal, live_place_pts_raw T env p (.own 1) bs ty ∗ ∃ x : α, ⌜P1 x ∧ P2 x ∧ OptionT.run (ty.decode T bs) = ITree.ret (some (mv x))⌝ ∗ val_valid T env (mv x) ty) := by
  simpa [and_assoc] using raw_factor_ex (GF := GF) env p ty mv (fun x => P1 x ∧ P2 x)

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem raw_factor_pure_pt (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (mv : MrValue) (P : Prop) :
    iprop(⌜P⌝ ∗ live_place_pts T env p (.own 1) mv ty) ⊣⊢@{IProp GF}
      iprop(∃ bs : List ByteVal, live_place_pts_raw T env p (.own 1) bs ty ∗ ⌜P ∧ OptionT.run (ty.decode T bs) = ITree.ret (some mv)⌝ ∗ val_valid T env mv ty) := by
  isplit
  · iintro ⟨%hx, Hpts⟩; icases (live_place_pts_raw_factor env p mv ty iprop(emp)).mp $$ [Hpts] with ⟨%bs, Hraw, %hdec, Hvv, _⟩; · iframe Hpts
    iexists bs; isplitl [Hraw]; · iexact Hraw
    isplitr; · ipureintro; exact ⟨hx, hdec⟩
    iexact Hvv
  · iintro ⟨%bs, Hraw, ⟨%hx, %hdec⟩, Hvv⟩; isplitr; · ipureintro; exact hx
    unfold live_place_pts; iexists bs; isplitr; · ipureintro; exact hdec
    iframe Hraw Hvv

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem raw_factor_ex_mv (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (R : MrValue → IProp GF) :
    iprop(∃ mv : MrValue, live_place_pts T env p (.own 1) mv ty ∗ R mv) ⊣⊢@{IProp GF}
      iprop(∃ bs : List ByteVal, live_place_pts_raw T env p (.own 1) bs ty ∗ ∃ mv : MrValue, ⌜OptionT.run (ty.decode T bs) = ITree.ret (some mv)⌝ ∗ val_valid T env mv ty ∗ R mv) := by
  isplit
  · iintro ⟨%mv, Hpts, HR⟩; icases (live_place_pts_raw_factor env p mv ty (R mv)).mp $$ [Hpts HR] with ⟨%bs, Hraw, %hdec, Hvv, HR'⟩; · iframe Hpts HR
    iexists bs; isplitl [Hraw]; · iexact Hraw
    iexists mv; isplitr; · ipureintro; exact hdec
    iframe Hvv HR'
  · iintro ⟨%bs, Hraw, %mv, %hdec, Hvv, HR⟩; iexists mv; iapply (live_place_pts_raw_factor env p mv ty (R mv)).mpr
    iexists bs; isplitl [Hraw]; · iexact Hraw
    isplitr; · ipureintro; exact hdec
    iframe Hvv HR

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem raw_factor_ex_ptr (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (R : MrPlace → IProp GF) :
    iprop(∃ p' : MrPlace, live_place_pts T env p (.own 1) (.Ptr p'.ptr) ty ∗ R p') ⊣⊢@{IProp GF}
      iprop(∃ bs : List ByteVal, live_place_pts_raw T env p (.own 1) bs ty ∗ ∃ p' : MrPlace, ⌜OptionT.run (ty.decode T bs) = ITree.ret (some (.Ptr p'.ptr))⌝ ∗ val_valid T env (.Ptr p'.ptr) ty ∗ R p') := by
  isplit
  · iintro ⟨%p', Hpts, HR⟩; icases (live_place_pts_raw_factor env p (.Ptr p'.ptr) ty (R p')).mp $$ [Hpts HR] with ⟨%bs, Hraw, %hdec, Hvv, HR'⟩; · iframe Hpts HR
    iexists bs; isplitl [Hraw]; · iexact Hraw
    iexists p'; isplitr; · ipureintro; exact hdec
    iframe Hvv HR'
  · iintro ⟨%bs, Hraw, %p', %hdec, Hvv, HR⟩; iexists p'; iapply (live_place_pts_raw_factor env p (.Ptr p'.ptr) ty (R p')).mpr
    iexists bs; isplitl [Hraw]; · iexact Hraw
    isplitr; · ipureintro; exact hdec
    iframe Hvv HR

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem raw_factor_box (env : GlobalEnv (BasicMem T)) (p : MrPlace) (ty : Ty) (p' : MrPlace)
    (P1 P2 P3 P4 P5 P6 : AllocId → Size → Align → Prop) (R : AllocId → Size → Align → IProp GF) :
    iprop(∃ (bid : AllocId) (sz : Size) (al : Align), ⌜P1 bid sz al ∧ P2 bid sz al ∧ P3 bid sz al ∧ P4 bid sz al ∧ P5 bid sz al ∧ P6 bid sz al⌝ ∗
        live_place_pts T env p (.own 1) (.Ptr p'.ptr) ty ∗ R bid sz al) ⊣⊢@{IProp GF}
      iprop(∃ bs : List ByteVal, live_place_pts_raw T env p (.own 1) bs ty ∗ ∃ (bid : AllocId) (sz : Size) (al : Align),
          ⌜P1 bid sz al ∧ P2 bid sz al ∧ P3 bid sz al ∧ P4 bid sz al ∧ P5 bid sz al ∧ P6 bid sz al ∧
            OptionT.run (ty.decode T bs) = ITree.ret (some (.Ptr p'.ptr))⌝ ∗ val_valid T env (.Ptr p'.ptr) ty ∗ R bid sz al) := by
  isplit
  · iintro ⟨%bid, %sz, %al, %hp, Hpts, HR⟩
    icases (live_place_pts_raw_factor env p (.Ptr p'.ptr) ty (R bid sz al)).mp $$ [Hpts HR] with ⟨%bs, Hraw, %hdec, Hvv, HR'⟩; · iframe Hpts HR
    iexists bs; isplitl [Hraw]; · iexact Hraw
    iexists bid, sz, al; isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hdec⟩
    iframe Hvv HR'
  · iintro ⟨%bs, Hraw, %bid, %sz, %al, %hp, Hvv, HR⟩
    iexists bid, sz, al; isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
    iapply (live_place_pts_raw_factor env p (.Ptr p'.ptr) ty (R bid sz al)).mpr
    iexists bs; isplitl [Hraw]; · iexact Hraw
    isplitr; · ipureintro; exact hp.2.2.2.2.2.2
    iframe Hvv HR

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem false_elim_dr (P : IProp GF) : iprop(⌜False⌝) ⊢@{IProp GF} P := by iintro %hf; exact False.elim hf

private theorem resolve_array_inv_dr {sem : SemCtx T GF pc} (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {elem : PolyTyId} {count : PolyConst}
    (htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst id tyApps cArgs trArgs)) (hnc : TyAppNoCycleStubs (TyApp.polyWith nst id tyApps cArgs trArgs))
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys) (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Array elem count)) :
    ∃ (mCount : Int) (rElem : ResolvedTy) (elemSz : Size) (elemAl : Align),
      rty'.ty = rElem.ty.Array mCount ∧ TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst elem tyApps cArgs trArgs) ∧
      TyAppNoCycleStubs (TyApp.polyWith nst elem tyApps cArgs trArgs) ∧ TyApp.resolve? T pc κ (TyApp.polyWith nst elem tyApps cArgs trArgs) true 64 = .ok rElem ∧
      rElem.ty.layout? T = some (.Sized elemSz elemAl) ∧ Ty.Wf T pc.env.prog (rElem.ty.Array mCount) := by
  have htr_poly := TyApp.traitRefsWf_polyWith.mp htr; have hnc_poly := tyAppNoCycleStubs_polyWith.mp hnc
  have hres' := hres_f; rw [TyApp.resolve?_polyWith pc κ nst id tyApps cArgs trArgs false 64, hlist] at hres'
  dsimp only [bind, Except.bind] at hres'; rw [htrs] at hres'; unfold MiniRust.Poly.resolvePoly? at hres'; rw [hget_p] at hres'; dsimp only [bind, Except.bind] at hres'
  obtain ⟨mCount, _, hrest1⟩ := except_bind_ok_dr hres'
  by_cases hneg : mCount < 0
  · simp [hneg, throw, throwThe, MonadExceptOf.throw] at hrest1
  · simp only [hneg, ↓reduceIte] at hrest1; obtain ⟨rElem, helem63, hrest2⟩ := except_bind_ok_dr hrest1
    cases hl : Ty.layout? T (rElem.ty.Array mCount) with
    | none => rw [hl] at hrest2; simp [throw, throwThe, MonadExceptOf.throw] at hrest2
    | some lay =>
      rw [hl] at hrest2; dsimp only at hrest2; cases hlay_arr : lay
      case Sized arrSz arrAl =>
        rw [hlay_arr] at hrest2; dsimp only at hrest2; replace hrest2 := except_ite_throw_ok_dr hrest2; cases hpl : rElem.pointee.layout
        case Sized elemSz elemAl =>
          rw [hpl] at hrest2; dsimp only at hrest2; cases huc_r : rElem.pointee.unsafe_cells
          case Sized _ =>
            rw [huc_r] at hrest2; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hrest2
            have hr_ty : rty'.ty = rElem.ty.Array mCount := by rw [← hrest2]
            have htr_elem : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst elem tyApps cArgs trArgs) := by rw [TyApp.traitRefsWf_polyWith]; exact htr_poly
            have hnc_elem : TyAppNoCycleStubs (TyApp.polyWith nst elem tyApps cArgs trArgs) := by rw [tyAppNoCycleStubs_polyWith]; exact hnc_poly
            have helem_res : TyApp.resolve? T pc κ (TyApp.polyWith nst elem tyApps cArgs trArgs) (false || mCount == 0) 64 = .ok rElem := by
              rw [TyApp.resolve?_polyWith pc κ nst elem tyApps cArgs trArgs (false || mCount == 0) 64, hlist]; dsimp only [bind, Except.bind]; rw [htrs]; exact hFuel.up63 helem63
            have helem_res_t := TyApp.resolve?_allowPo_mono pc κ helem_res
            have hlay_elem : rElem.ty.layout? T = some (.Sized elemSz elemAl) := by rw [← hpl]; exact (TyApp.resolve?_wf pc κ htr_elem helem_res_t).layout_eq
            have hwf_arr : Ty.Wf T pc.env.prog (rElem.ty.Array mCount) := by rw [← hr_ty]; exact (TyApp.resolve?_wf pc κ htr hres_f).ty_wf
            exact ⟨mCount, rElem, elemSz, elemAl, hr_ty, htr_elem, hnc_elem, helem_res_t, hlay_elem, hwf_arr⟩
          all_goals (try rw [huc_r] at hrest2); simp [throw, throwThe, MonadExceptOf.throw] at hrest2
        all_goals (try rw [hpl] at hrest2); simp [throw, throwThe, MonadExceptOf.throw] at hrest2
      all_goals (try rw [hlay_arr] at hrest2); simp [throw, throwThe, MonadExceptOf.throw] at hrest2

private theorem resolve_typeVar_inv_dr {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {depth vid : Nat}
    (htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst id tyApps cArgs trArgs)) (hnc : TyAppNoCycleStubs (TyApp.polyWith nst id tyApps cArgs trArgs))
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys) (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.TypeVar depth vid)) :
    depth = 0 ∧ ∃ (a : TyApp) (r0 : ResolvedTy), tyApps[vid]? = some a ∧ r0.ty = rty'.ty ∧
      TyApp.resolve? T pc κ a true 64 = .ok r0 ∧ TyApp.TraitRefsWf T pc.env.prog a ∧ TyAppNoCycleStubs a := by
  have htr_poly := TyApp.traitRefsWf_polyWith.mp htr; have hnc_poly := tyAppNoCycleStubs_polyWith.mp hnc
  have hres' := hres_f; rw [TyApp.resolve?_polyWith pc κ nst id tyApps cArgs trArgs false 64, hlist] at hres'
  dsimp only [bind, Except.bind] at hres'; rw [htrs] at hres'; unfold MiniRust.Poly.resolvePoly? at hres'; rw [hget_p] at hres'; dsimp only [bind, Except.bind] at hres'
  by_cases hd : depth = 0
  · subst hd; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hres'
    cases harg : tyApps[vid]? with
    | none =>
      have hlen_r := TyApp.resolveList?_length pc κ hlist
      have hrn : rTys[vid]? = none := List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp harg; omega)
      rw [hrn] at hres'; simp [throw, throwThe, MonadExceptOf.throw] at hres'
    | some a => cases hgetR : rTys[vid]? with
      | none => rw [hgetR] at hres'; simp [throw, throwThe, MonadExceptOf.throw] at hres'
      | some r0 =>
        rw [hgetR] at hres'; dsimp only at hres'; split at hres'
        · simp [throw, throwThe, MonadExceptOf.throw] at hres'
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hres'
          obtain ⟨h1, he1⟩ := List.getElem?_eq_some_iff.mp harg; obtain ⟨h2, he2⟩ := List.getElem?_eq_some_iff.mp hgetR
          have hzip : (a, r0) ∈ tyApps.zip rTys := by rw [← he1, ← he2]; exact List.mem_iff_getElem.mpr ⟨vid, by simp only [List.length_zip]; exact Nat.lt_min.mpr ⟨h1, h2⟩, by simp⟩
          exact ⟨rfl, a, r0, rfl, by rw [← hres'], resolveList?_zip_mem_resolve?_dr κ tyApps rTys hlist a r0 hzip, htr_poly.1 a (List.mem_of_getElem? harg), hnc_poly.1 a (List.mem_of_getElem? harg)⟩
  · have hne_d : (depth != 0) = true := bne_iff_ne.mpr hd; simp only [hne_d, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hres'; cases hres'

omit [LLBCBaseGS GF] in
private theorem enum_tagger_wrap_dr (id : AllocId) (off : Offset) (bs : List ByteVal) :
    ∀ (es : List (Offset × IntType × Int)), (∀ e ∈ es, tagBytesCheck T e (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)) →
      ([∗list] e ∈ es, live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)) ⊢@{IProp GF}
      ([∗list] e ∈ es, ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗ live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs)
  | [], _ => by rw [BigSepL.bigSepL_nil.to_eq, BigSepL.bigSepL_nil.to_eq]
  | e :: es', hes => by
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]; iintro ⟨H0, Hrest⟩; isplitl [H0]
    · iexists _; isplitr; · ipureintro; exact hes e (by simp)
      iexact H0
    · iapply (enum_tagger_wrap_dr id off bs es' (fun y hy => hes y (List.mem_cons_of_mem _ hy))); iexact Hrest

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem all_hasOuterLoan_false_of_list {vs : List LLBCVal} (h : vs.any LLBCVal.hasOuterLoan = false) : ∀ w ∈ vs, w.hasOuterLoan = false :=
  fun _ hw => hasOuterLoan_mem_of_list hw h

private theorem evalOwnPlaceFieldList_to_raw_bss {sem : SemCtx T GF pc}
    (baseRaw : SemTyInterp T GF pc → LLBCThreadId → LLBCVal → List ByteVal → IProp GF)
    (κ : InstCtx T GF pc sem) (p : MrPlace) (γt : LLBCThreadId) (aliasFuel : Nat) :
    ∀ (fieldApps : List TyApp) (sizedFields : List (Offset × Ty)) (vs : List LLBCVal),
      (∀ f ∈ sizedFields, ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal)) → fieldApps.length = sizedFields.length → vs.length = sizedFields.length →
      (∀ (i : Nat) (hi1 : i < fieldApps.length) (hi2 : i < sizedFields.length) (hi3 : i < vs.length),
        evalOwnPlace κ (evalTyAppPreds κ) (fieldApps[i]'hi1) γt (placeOffset p (sizedFields[i]'hi2).1) (vs[i]'hi3) aliasFuel ⊢@{IProp GF}
          iprop(∃ b : List ByteVal, live_place_pts_raw T pc.env (placeOffset p (sizedFields[i]'hi2).1) (.own 1) b (sizedFields[i]'hi2).2 ∗
            evalOwnRawBytesWith baseRaw κ (fieldApps[i]'hi1) γt (vs[i]'hi3) b aliasFuel)) →
      evalOwnPlaceFieldList κ (evalTyAppPreds κ) fieldApps p sizedFields γt vs aliasFuel ⊢@{IProp GF}
        iprop(∃ bss : List (List ByteVal), ⌜bss.length = sizedFields.length ∧ ∀ (i : Nat) (hi1 : i < sizedFields.length) (hi2 : i < bss.length),
              (bss[i]'hi2).length = tyBytesSize T (sizedFields[i]'hi1).2⌝ ∗
          ([∗list] f; b ∈ sizedFields; bss, live_place_pts_raw T pc.env (placeOffset p f.1) (.own 1) b f.2) ∗
          (∀ bs : List ByteVal, ⌜∀ (i : Nat) (hi1 : i < sizedFields.length) (hi2 : i < bss.length),
              subsliceBytes bs (sizedFields[i]'hi1).1.bytesNat (tyBytesSize T (sizedFields[i]'hi1).2) = bss[i]'hi2⌝ -∗
            evalOwnRawBytesFieldListWith baseRaw κ fieldApps sizedFields γt vs bs aliasFuel))
  | [], [], [], _, _, _, _ => by
    unfold evalOwnPlaceFieldList; iintro _; iexists []; isplitr; · ipureintro; exact ⟨rfl, fun _ h => by simp at h⟩
    isplitr
    · rw [BigSepL2.bigSepL2_nil.to_eq]; itrivial
    · iintro %bs _; unfold evalOwnRawBytesFieldListWith; itrivial
  | _ :: _, [], _, _, h1, _, _ => by simp at h1 | [], _ :: _, _, _, h1, _, _ => by simp at h1 | _ :: _, _ :: _, [], _, _, h2, _ => by simp at h2
  | ft :: fts, f :: fs, v :: vs, hflay, h1, h2, hstep => by
    obtain ⟨fsz, fal, hlayf⟩ := hflay f (by simp); have hts : tyBytesSize T f.2 = fsz.bytesNat := by simp [tyBytesSize, hlayf]
    have h0 := hstep 0 (by simp) (by simp) (by simp); simp only [List.getElem_cons_zero] at h0
    have ih := evalOwnPlaceFieldList_to_raw_bss baseRaw κ p γt aliasFuel fts fs vs (fun g hg => hflay g (List.mem_cons_of_mem _ hg))
      (by simpa using h1) (by simpa using h2) (fun j hj1 hj2 hj3 => hstep (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2) (Nat.succ_lt_succ hj3))
    rw [evalOwnPlaceFieldList.eq_2]; iintro ⟨H0, Hrest⟩; icases h0 $$ H0 with ⟨%b0, Hraw0, Hrb0⟩
    icases (live_place_pts_raw_aligned pc.env (placeOffset p f.1) (.own 1) b0 f.2 fsz fal hlayf) $$ Hraw0 with ⟨⟨_, _, %hb0_len⟩, Hraw0'⟩
    icases ih $$ Hrest with ⟨%bss, ⟨%hbss_len, %hbss_sz⟩, Hraws, Hwand⟩; iexists b0 :: bss
    isplitr; · ipureintro; refine ⟨by simp [hbss_len], fun i hi1 hi2 => ?_⟩; cases i with | zero => simp only [List.getElem_cons_zero] at *; rw [hts]; exact hb0_len | succ j => exact hbss_sz j _ _
    isplitl [Hraw0' Hraws]; · rw [BigSepL2.bigSepL2_cons.to_eq]; iframe Hraw0' Hraws
    · iintro %bs %hsubs; rw [evalOwnRawBytesFieldListWith]; have hs0 := hsubs 0 (by simp) (by simp); simp only [List.getElem_cons_zero] at hs0
      isplitl [Hrb0]
      · rw [hs0]; iexact Hrb0
      · iapply Hwand $$ %bs; ipureintro; intro j hj1 hj2; exact hsubs (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2)

private theorem evalOwnPlaceFieldList_of_raw {sem : SemCtx T GF pc}
    (baseRaw : SemTyInterp T GF pc → LLBCThreadId → LLBCVal → List ByteVal → IProp GF) (κ : InstCtx T GF pc sem) (p : MrPlace) (γt : LLBCThreadId) (bs : List ByteVal) (aliasFuel : Nat) :
    ∀ (fieldApps : List TyApp) (sizedFields : List (Offset × Ty)) (vs : List LLBCVal), fieldApps.length = sizedFields.length → vs.length = sizedFields.length →
      (∀ (i : Nat) (hi1 : i < fieldApps.length) (hi2 : i < sizedFields.length) (hi3 : i < vs.length),
        live_place_pts_raw T pc.env (placeOffset p (sizedFields[i]'hi2).1) (.own 1) (subsliceBytes bs (sizedFields[i]'hi2).1.bytesNat (tyBytesSize T (sizedFields[i]'hi2).2)) (sizedFields[i]'hi2).2 ∗
          evalOwnRawBytesWith baseRaw κ (fieldApps[i]'hi1) γt (vs[i]'hi3) (subsliceBytes bs (sizedFields[i]'hi2).1.bytesNat (tyBytesSize T (sizedFields[i]'hi2).2)) aliasFuel ⊢@{IProp GF}
          evalOwnPlace κ (evalTyAppPreds κ) (fieldApps[i]'hi1) γt (placeOffset p (sizedFields[i]'hi2).1) (vs[i]'hi3) aliasFuel) →
      ([∗list] f ∈ sizedFields, live_place_pts_raw T pc.env (placeOffset p f.1) (.own 1) (subsliceBytes bs f.1.bytesNat (tyBytesSize T f.2)) f.2) ∗
        evalOwnRawBytesFieldListWith baseRaw κ fieldApps sizedFields γt vs bs aliasFuel ⊢@{IProp GF}
        evalOwnPlaceFieldList κ (evalTyAppPreds κ) fieldApps p sizedFields γt vs aliasFuel
  | [], [], [], _, _, _ => by unfold evalOwnPlaceFieldList; iintro _; itrivial
  | _ :: _, [], _, h1, _, _ => by simp at h1 | [], _ :: _, _, h1, _, _ => by simp at h1 | _ :: _, _ :: _, [], _, h2, _ => by simp at h2
  | ft :: fts, f :: fs, v :: vs, h1, h2, hstep => by
    have h0 := hstep 0 (by simp) (by simp) (by simp); simp only [List.getElem_cons_zero] at h0
    have ih := evalOwnPlaceFieldList_of_raw baseRaw κ p γt bs aliasFuel fts fs vs (by simpa using h1) (by simpa using h2)
      (fun j hj1 hj2 hj3 => hstep (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2) (Nat.succ_lt_succ hj3))
    rw [BigSepL.bigSepL_cons.to_eq, evalOwnPlaceFieldList.eq_2]; unfold evalOwnRawBytesFieldListWith
    iintro ⟨⟨Hp0, Hps⟩, ⟨Hr0, Hrs⟩⟩; isplitl [Hp0 Hr0]
    · iapply h0; iframe Hp0 Hr0
    · iapply ih; iframe Hps Hrs

private theorem evalOwnPlaceArrayElems_to_raw_bss {sem : SemCtx T GF pc}
    (baseRaw : SemTyInterp T GF pc → LLBCThreadId → LLBCVal → List ByteVal → IProp GF)
    (κ : InstCtx T GF pc sem) (elemApp : TyApp) (elem : Ty) (p : MrPlace) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (aliasFuel : Nat) (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    ∀ (idx : Nat) (vs : List LLBCVal),
      (∀ (k : Nat) (w : LLBCVal), w ∈ vs → evalOwnPlace κ (evalTyAppPreds κ) elemApp γt (placeOffset p ⟨k * elemSz.raw⟩) w aliasFuel ⊢@{IProp GF}
          iprop(∃ b : List ByteVal, live_place_pts_raw T pc.env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) b elem ∗ evalOwnRawBytesWith baseRaw κ elemApp γt w b aliasFuel)) →
      evalOwnPlaceArrayElems κ (evalTyAppPreds κ) elemApp p elemSz idx γt vs aliasFuel ⊢@{IProp GF}
        iprop(∃ bss : List (List ByteVal), ⌜bss.length = vs.length ∧ ∀ b ∈ bss, b.length = elemSz.bytesNat⌝ ∗
          ([∗list] i ↦ b ∈ bss, live_place_pts_raw T pc.env (placeOffset p ⟨(idx + i) * elemSz.raw⟩) (.own 1) b elem) ∗
          (∀ bs : List ByteVal, ⌜∀ (i : Nat) (hi : i < bss.length), subsliceBytes bs ((idx + i) * elemSz.bytesNat) elemSz.bytesNat = bss[i]'hi⌝ -∗
            evalOwnRawBytesArrayElemsWith baseRaw κ elemApp elemSz idx γt vs bs aliasFuel))
  | _, [], _ => by
    unfold evalOwnPlaceArrayElems; iintro _; iexists []; isplitr; · ipureintro; exact ⟨rfl, fun _ h => by cases h⟩
    isplitr
    · rw [BigSepL.bigSepL_nil.to_eq]; itrivial
    · iintro %bs _; unfold evalOwnRawBytesArrayElemsWith; itrivial
  | idx, w :: ws, hstep => by
    have h0 := hstep idx w (by simp)
    have ih := evalOwnPlaceArrayElems_to_raw_bss baseRaw κ elemApp elem p elemSz elemAl γt aliasFuel helay (idx + 1) ws (fun k u hu => hstep k u (by simp [hu]))
    rw [evalOwnPlaceArrayElems.eq_2]; iintro ⟨H0, Hrest⟩; icases h0 $$ H0 with ⟨%b0, Hraw0, Hrb0⟩
    icases (live_place_pts_raw_aligned pc.env (placeOffset p ⟨idx * elemSz.raw⟩) (.own 1) b0 elem elemSz elemAl helay) $$ Hraw0 with ⟨⟨_, _, %hb0_len⟩, Hraw0'⟩
    icases ih $$ Hrest with ⟨%bss, ⟨%hbss_len, %hbss_sz⟩, Hraws, Hwand⟩; iexists b0 :: bss
    isplitr; · ipureintro; refine ⟨by simp [hbss_len], fun b hb => by rcases List.mem_cons.mp hb with rfl | hb'; exact hb0_len; exact hbss_sz b hb'⟩
    isplitl [Hraw0' Hraws]
    · rw [BigSepL.bigSepL_cons.to_eq]; simp only [Nat.add_zero]; isplitl [Hraw0']; · iexact Hraw0'
      have hcomm : (([∗list] i ↦ b ∈ bss, live_place_pts_raw T pc.env (placeOffset p ⟨(idx + (i + 1)) * elemSz.raw⟩) (.own 1) b elem) : IProp GF) =
          ([∗list] i ↦ b ∈ bss, live_place_pts_raw T pc.env (placeOffset p ⟨(idx + 1 + i) * elemSz.raw⟩) (.own 1) b elem) := by
        apply BigSepL.bigSepL_eq; intro i b _; congr 3; exact congrArg (· * elemSz.raw) (by omega)
      rw [hcomm]; iexact Hraws
    · iintro %bs %hsubs; rw [evalOwnRawBytesArrayElemsWith]; have hs0 := hsubs 0 (by simp); simp only [Nat.add_zero, List.getElem_cons_zero] at hs0
      isplitl [Hrb0]
      · rw [hs0]; iexact Hrb0
      · iapply Hwand $$ %bs; ipureintro; intro j hj; simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsubs (j + 1) (Nat.succ_lt_succ hj)

private theorem evalOwnPlaceArrayElems_of_raw {sem : SemCtx T GF pc}
    (baseRaw : SemTyInterp T GF pc → LLBCThreadId → LLBCVal → List ByteVal → IProp GF)
    (κ : InstCtx T GF pc sem) (elemApp : TyApp) (elem : Ty) (p : MrPlace) (elemSz : Size) (γt : LLBCThreadId) (bs : List ByteVal) (aliasFuel : Nat) :
    ∀ (idx : Nat) (vs : List LLBCVal),
      (∀ (k : Nat) (w : LLBCVal), w ∈ vs → live_place_pts_raw T pc.env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) (subsliceBytes bs (k * elemSz.bytesNat) elemSz.bytesNat) elem ∗
          evalOwnRawBytesWith baseRaw κ elemApp γt w (subsliceBytes bs (k * elemSz.bytesNat) elemSz.bytesNat) aliasFuel ⊢@{IProp GF}
          evalOwnPlace κ (evalTyAppPreds κ) elemApp γt (placeOffset p ⟨k * elemSz.raw⟩) w aliasFuel) →
      ([∗list] i ∈ List.range' idx vs.length, live_place_pts_raw T pc.env (placeOffset p ⟨i * elemSz.raw⟩) (.own 1)
          (subsliceBytes bs (i * elemSz.bytesNat) elemSz.bytesNat) elem) ∗
        evalOwnRawBytesArrayElemsWith baseRaw κ elemApp elemSz idx γt vs bs aliasFuel ⊢@{IProp GF}
        evalOwnPlaceArrayElems κ (evalTyAppPreds κ) elemApp p elemSz idx γt vs aliasFuel
  | _, [], _ => by unfold evalOwnPlaceArrayElems; iintro _; itrivial
  | idx, w :: ws, hstep => by
    have h0 := hstep idx w (by simp)
    have ih := evalOwnPlaceArrayElems_of_raw baseRaw κ elemApp elem p elemSz γt bs aliasFuel (idx + 1) ws (fun k u hu => hstep k u (by simp [hu]))
    rw [List.length_cons, List.range'_succ, BigSepL.bigSepL_cons.to_eq, evalOwnPlaceArrayElems.eq_2]; unfold evalOwnRawBytesArrayElemsWith
    iintro ⟨⟨Hp0, Hps⟩, ⟨Hr0, Hrs⟩⟩; isplitl [Hp0 Hr0]
    · iapply h0; iframe Hp0 Hr0
    · iapply ih; iframe Hps Hrs

private theorem evalOwnPlace_adt_nonAlias_dr
    (κ : InstCtx T GF pc SemCtx.empty) (Φ : TyApp → SemTyPreds GF) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys) (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs')) (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hna : ∀ inner, adt.kind ≠ .Alias inner) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v ≠ .bot →
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    evalOwnPlace κ Φ (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel =
      (if adt.isBox then
         match tArgs[0]? with
         | some inner =>
           let innerApp := TyApp.poly inner tyApps cArgs trArgs
           match v with
           | .box p' inner_v => iprop(∃ (bid : AllocId) (sz : Size) (al : Align),
               ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧ p'.ptr.metadata = none ∧
                 p'.aligned = true ∧ 0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
                 (match TyApp.resolve? T pc κ innerApp false 64 with | .ok irty => irty.ty.layout? T = some (.Sized sz al) | .error _ => False)⌝ ∗
               live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty'.ty ∗ stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al ∗ evalOwnPlace κ Φ innerApp γt p' inner_v 64)
           | _ => iprop(⌜False⌝)
         | none => iprop(⌜False⌝)
       else if adt.isUnsafeCell || adt.isUnsafePinned then
         match v, rty'.ty.layout? T with
         | .unsafeCell cid bs, some (.Sized sz _) => iprop(⌜bs.length = sz.bytesNat⌝ ∗ live_place_pts_raw T pc.env p (.own 1) bs rty'.ty ∗ pcellAuth cid (some bs) ∗ (∃ q_idle, pcellPark cid 1 q_idle))
         | _, _ => iprop(⌜False⌝)
       else match adt.kind with
         | .Struct fields =>
           let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
           match rty'.ty, v with
           | .Tuple sizedFields head none, .tuple vs =>
             if vs.length == sizedFields.length && vs.length == fieldApps.length then
               if tupleFieldsAligned T p sizedFields then
                 iprop(∃ id off, place_meta T p rty'.ty id off ∗ evalOwnPlaceFieldList κ Φ fieldApps p sizedFields γt vs aliasFuel ∗
                   ([∗list] g ∈ tuplePaddingGaps T head sizedFields, ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
               else iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗ live_place_pts T pc.env p (.own 1) (.Tuple mvs) rty'.ty ∗
                 concretizesList κ aliasFuel fieldApps vs mvs ∗ evalOwnNoAddrList κ Φ fieldApps γt vs aliasFuel)
             else iprop(⌜False⌝)
           | _, _ => iprop(⌜False⌝)
         | .Enum variants =>
           match rty'.ty, v with
           | .Enum vmap _ _ size _, .variant d vs =>
             match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
             | some (_, _, vFields), some var =>
               let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
               match var.ty with
               | .Tuple vSized _ none =>
                 if vs.length == vSized.length && vs.length == vFieldApps.length then
                   if intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized then
                     iprop(∃ id off, place_meta T p rty'.ty id off ∗ evalOwnPlaceFieldList κ Φ vFieldApps p vSized γt vs aliasFuel ∗
                       ([∗list] e ∈ var.tagger.entries, ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗ live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ∗
                       ([∗list] g ∈ complementGaps size (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
                         ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
                   else iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗ live_place_pts T pc.env p (.own 1) (.Variant d (.Tuple mvs)) rty'.ty ∗
                     concretizesList κ aliasFuel vFieldApps vs mvs ∗ evalOwnNoAddrList κ Φ vFieldApps γt vs aliasFuel)
                 else iprop(⌜False⌝)
               | _ => iprop(⌜False⌝)
             | _, _ => iprop(⌜False⌝)
           | _, _ => iprop(⌜False⌝)
         | .Union _ => iprop(∃ cs : List (List ByteVal), ⌜v = .union cs⌝ ∗ live_place_pts T pc.env p (.own 1) (.Union cs) rty'.ty)
         | .Opaque | .Alias _ => iprop(⌜False⌝)) := by
  intro hno hne; dsimp only; conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly
  rw [hres_f, hlist, htrs, hget_p]; dsimp only; apply Eq.trans; · exact match_clean_val_place_raw_dr v hno hne _ p _
  rw [hadt, hct]; dsimp only; refine (match_adtKind_nonAlias adt.kind _ _ hna).trans ?_
  rw [show (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none from rfl]; dsimp only; rfl

private theorem evalOwnRawBytes_adt_nonAlias_dr
    (baseRaw : SemTyInterp T GF pc → LLBCThreadId → LLBCVal → List ByteVal → IProp GF) (κ : InstCtx T GF pc SemCtx.empty) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys) (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs')) (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hna : ∀ inner, adt.kind ≠ .Alias inner) (γt : LLBCThreadId) (v : LLBCVal) (bs : List ByteVal) (aliasFuel : Nat) :
    v.hasOuterLoan = false → v ≠ .bot →
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    evalOwnRawBytesWith baseRaw κ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v bs aliasFuel =
      (if adt.isBox then
         match tArgs[0]? with
         | some inner =>
           let innerApp := TyApp.poly inner tyApps cArgs trArgs
           match v with
           | .box p' inner_v => iprop(∃ (bid : AllocId) (sz : Size) (al : Align),
               ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧ p'.ptr.metadata = none ∧
                 p'.aligned = true ∧ 0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
                 (match TyApp.resolve? T pc κ innerApp false 64 with | .ok irty => irty.ty.layout? T = some (.Sized sz al) | .error _ => False) ∧
                 OptionT.run (rty'.ty.decode T bs) = ITree.ret (some (.Ptr p'.ptr))⌝ ∗
               val_valid T pc.env (.Ptr p'.ptr) rty'.ty ∗ stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al ∗ evalOwnPlace κ (evalTyAppPreds κ) innerApp γt p' inner_v 64)
           | _ => iprop(⌜False⌝)
         | none => iprop(⌜False⌝)
       else if adt.isUnsafeCell || adt.isUnsafePinned then
         match v, rty'.ty.layout? T with
         | .unsafeCell cid bs', some (.Sized sz _) => iprop(⌜bs = bs' ∧ bs'.length = sz.bytesNat⌝ ∗ pcellAuth cid (some bs') ∗ (∃ q_idle, pcellPark cid 1 q_idle))
         | _, _ => iprop(⌜False⌝)
       else match adt.kind with
         | .Struct fields =>
           let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
           match rty'.ty, v with
           | .Tuple sizedFields head none, .tuple vs =>
             if vs.length == sizedFields.length && vs.length == fieldApps.length then
               iprop(⌜bs.length = head.headSizeAndAlign.1.bytesNat⌝ ∗ evalOwnRawBytesFieldListWith baseRaw κ fieldApps sizedFields γt vs bs aliasFuel)
             else iprop(⌜False⌝)
           | _, _ => iprop(⌜False⌝)
         | .Enum variants =>
           match rty'.ty, v with
           | .Enum vmap _ _ size _, .variant d vs =>
             match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
             | some (_, _, vFields), some var =>
               let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
               match var.ty with
               | .Tuple vSized _ none =>
                 if vs.length == vSized.length && vs.length == vFieldApps.length then
                   iprop(⌜bs.length = size.bytesNat ∧ ∀ e ∈ var.tagger.entries, tagBytesCheck T e (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)⌝ ∗
                     evalOwnRawBytesFieldListWith baseRaw κ vFieldApps vSized γt vs bs aliasFuel)
                 else iprop(⌜False⌝)
               | _ => iprop(⌜False⌝)
             | _, _ => iprop(⌜False⌝)
           | _, _ => iprop(⌜False⌝)
         | .Union _ => iprop(∃ cs : List (List ByteVal), ⌜v = .union cs ∧ OptionT.run (rty'.ty.decode T bs) = ITree.ret (some (.Union cs))⌝ ∗ val_valid T pc.env (.Union cs) rty'.ty)
         | .Opaque | .Alias _ => iprop(⌜False⌝)) := by
  intro hno hne; dsimp only
  cases nst <;> (
    conv => lhs; first | rw [TyApp.polyWith_false, evalOwnRawBytesWith] | rw [TyApp.polyWith_true, evalOwnRawBytesWith]
    unfold evalOwnRawBytesPolyWith; rw [hres_f, hlist, htrs, hget_p]; dsimp only
    apply Eq.trans; · exact match_clean_val_bytes_raw_dr v hno hne iprop(emp) iprop(⌜False⌝) _
    rw [hadt, hct]; dsimp only; exact (match_adtKind_nonAlias adt.kind _ _ hna).trans rfl)

private theorem adt_sub_wf_dr {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (nst : Bool)
    {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {adt : PolyAdtDecl} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (htr_poly : (∀ t ∈ tyApps, TyApp.TraitRefsWf T pc.env.prog t) ∧ ∀ ta ∈ trArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog ta)
    (hnc_poly : (∀ t ∈ tyApps, TyAppNoCycleStubs t) ∧ ∀ ta ∈ trArgs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg ta)
    (hrTys_wf : ∀ r ∈ rTys, ResolvedTyWf T pc.env.prog r) (hrTrs_wf : ∀ r ∈ rTrs, ResolvedTraitRefWf T pc.env.prog r)
    (henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs })
    (hct : resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits')) :
    TyApp.resolveTraitArgs? T pc κ (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits') = .ok rTraits' ∧
      (∀ x ∈ mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst, TyApp.TraitRefsWf T pc.env.prog x) ∧
      (∀ ta ∈ buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits', TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog ta) ∧
      (∀ x ∈ mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst, TyAppNoCycleStubs x) ∧
      (∀ ta ∈ buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits', TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg ta) := by
  have hmonoWf : LLBC.Poly.MonoEnvWf T pc.env.prog { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } :=
    LLBC.Poly.MonoEnvWf.of_empty_parents rfl hrTys_wf hrTrs_wf (fun _ h => by cases h)
  exact ⟨resolveTraitArgs?_buildTraitArgs κ htrs hct,
    mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htr_poly.1 htr_poly.2 nst (cArgs := cArgs),
    buildTraitArgs_traitRefsWf (bundle := pc.bundle) (cArgs := cArgs) (trIds := trArgs') htr_poly.1 htr_poly.2
      (resolveConstsAndTraitsLocal_traitsWf _ hmonoWf cArgs' trArgs' mConsts' rTraits' hct),
    mkAdtSubApps_noCycleStubs pc.bundle adt tArgs hnc_poly.1 hnc_poly.2 nst (cArgs := cArgs),
    buildTraitArgs_noCycleStubs (bundle := pc.bundle) (cArgs := cArgs) (trIds := trArgs') hnc_poly.1 hnc_poly.2
      (resolveConstsAndTraitsLocal_traitsNoCycleStubs henv_nc hct)⟩

private theorem adt_field_ctx_dr {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)} {adt : PolyAdtDecl} {tArgs : List PolyTyId} {trArgs' : List TraitRefId}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef} (nst : Bool) {rTys63 : List ResolvedTy} {fields : List PolyTyId} {rFields' : List ResolvedTy}
    (htr_sub : ∀ x ∈ mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst, TyApp.TraitRefsWf T pc.env.prog x)
    (htr_subTrs : ∀ ta ∈ buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits', TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog ta)
    (hnc_sub : ∀ x ∈ mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst, TyAppNoCycleStubs x)
    (hnc_subTrs : ∀ ta ∈ buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits', TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg ta)
    (hsubTrs : TyApp.resolveTraitArgs? T pc κ (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits') = .ok rTraits')
    (hsub_list : TyApp.resolveList? T pc κ (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 = .ok rTys63)
    (hmap_adt : fields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) = .ok rFields')
    (i : Nat) (hi_f : i < fields.length) (hi_r : i < rFields'.length) :
    let fApp := TyApp.poly (fields[i]'hi_f) (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')
    TyApp.resolve? T pc κ fApp false 64 = .ok (rFields'[i]'hi_r) ∧ TyApp.TraitRefsWf T pc.env.prog fApp ∧ TyAppNoCycleStubs fApp := by
  refine ⟨?_, by rw [TyApp.traitRefsWf_poly]; exact ⟨htr_sub, htr_subTrs⟩, by rw [tyAppNoCycleStubs_poly]; exact ⟨hnc_sub, hnc_subTrs⟩⟩
  unfold TyApp.resolve?; rw [hsub_list]; dsimp only [bind, Except.bind]; rw [hsubTrs]
  exact (mapM_resolvePoly_getElem_dr { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' } fields rFields' hmap_adt).2 i hi_f hi_r

private theorem adt_struct_raw_iff_dr (hFuel : BundleFuelStable T pc.bundle)
    (baseRaw : SemTyInterp T GF pc → LLBCThreadId → LLBCVal → List ByteVal → IProp GF) (κ : InstCtx T GF pc SemCtx.empty) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)} {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef} {fields : List PolyTyId}
    (htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst id tyApps cArgs trArgs))
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys) (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hShareable : ShareableApp κ (TyApp.polyWith nst id tyApps cArgs trArgs)) (hget_p : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 = .ok rty')
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs })
    (hbox_f : adt.isBox = false) (huc_f : (adt.isUnsafeCell || adt.isUnsafePinned) = false) (hkind2 : adt.kind = .Struct fields)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat)
    (hstep_fields : ∀ (vs : List LLBCVal) (_hv_eq : v = .tuple vs) (rFields' rTys63 : List ResolvedTy),
      let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
      let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
      let fieldApps := fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
      TyApp.resolveList? T pc κ subApps true 64 = .ok rTys63 →
      fields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) = .ok rFields' →
      ∀ (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout), rty'.ty = .Tuple sizedFields head none →
        (∀ i (hi : i < rFields'.length) (hs : i < sizedFields.length), (sizedFields[i]'hs).2 = (rFields'[i]'hi).ty) →
        ∀ (i : Nat) (hi1 : i < fieldApps.length) (hi2 : i < sizedFields.length) (hi3 : i < vs.length),
          evalOwnPlace κ (evalTyAppPreds κ) (fieldApps[i]'hi1) γt (placeOffset p (sizedFields[i]'hi2).1) (vs[i]'hi3) aliasFuel ⊣⊢@{IProp GF}
            iprop(∃ b : List ByteVal, live_place_pts_raw T pc.env (placeOffset p (sizedFields[i]'hi2).1) (.own 1) b (sizedFields[i]'hi2).2 ∗
              evalOwnRawBytesWith baseRaw κ (fieldApps[i]'hi1) γt (vs[i]'hi3) b aliasFuel)) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
    (match rty'.ty, v with
     | .Tuple sizedFields head none, .tuple vs =>
       if vs.length == sizedFields.length && vs.length == fieldApps.length then
         if tupleFieldsAligned T p sizedFields then
           iprop(∃ id off, place_meta T p rty'.ty id off ∗ evalOwnPlaceFieldList κ (evalTyAppPreds κ) fieldApps p sizedFields γt vs aliasFuel ∗
             ([∗list] g ∈ tuplePaddingGaps T head sizedFields, ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
         else iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗ live_place_pts T pc.env p (.own 1) (.Tuple mvs) rty'.ty ∗
             concretizesList κ aliasFuel fieldApps vs mvs ∗ evalOwnNoAddrList κ (evalTyAppPreds κ) fieldApps γt vs aliasFuel)
       else iprop(⌜False⌝)
     | _, _ => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
      iprop(∃ bs : List ByteVal, live_place_pts_raw T pc.env p (.own 1) bs rty'.ty ∗
        match rty'.ty, v with
        | .Tuple sizedFields head none, .tuple vs =>
          if vs.length == sizedFields.length && vs.length == fieldApps.length then
            iprop(⌜bs.length = head.headSizeAndAlign.1.bytesNat⌝ ∗ evalOwnRawBytesFieldListWith baseRaw κ fieldApps sizedFields γt vs bs aliasFuel)
          else iprop(⌜False⌝)
        | _, _ => iprop(⌜False⌝)) := by
  intro subApps subTrArgs fieldApps
  have hfalse : iprop(⌜False⌝) ⊣⊢@{IProp GF} iprop(∃ bs : List ByteVal, live_place_pts_raw T pc.env p (.own 1) bs rty'.ty ∗ ⌜False⌝) := by
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%bs, _, %hf⟩; cases hf
  have hsubTrs : TyApp.resolveTraitArgs? T pc κ subTrArgs = .ok rTraits' := resolveTraitArgs?_buildTraitArgs κ htrs hct
  have ⟨htr_ty, htr_tr⟩ := TyApp.traitRefsWf_polyWith.mp htr
  have henv_wf : LLBC.Poly.MonoEnvWf T pc.env.prog { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } :=
    LLBC.Poly.MonoEnvWf.of_empty_parents rfl (TyApp.resolveList?_wf pc κ htr_ty hlist)
      (TyApp.resolveTraitArgs?_wf pc κ htr_tr htrs) (fun _ h => by cases h)
  obtain ⟨rTys63, entryTys, mConsts63, rTraits63, entryTraits, rFields, sizedFields, head, unsizedField,
    hforT, hct63, hmap, hcongr, hr_ty, hu_none⟩ := resolvePoly?_struct_fields_direct_dr henv_wf henv_nc hget_p hadt hbox_f hkind2 hpoly
  rw [hct] at hct63; cases hct63
  have hsub_list : TyApp.resolveList? T pc κ subApps true 64 = .ok rTys63 := by
    obtain ⟨rSub', hsubEq, hsubL⟩ := forIn_zipIdx_to_resolveList_dr hFuel κ hlist htrs adt nst tArgs 0 [] rTys63 hforT
    simp only [List.nil_append] at hsubEq; subst hsubEq; exact hsubL
  rw [hr_ty] at hfalse ⊢
  cases unsizedField with
  | some _ => dsimp only; exact hfalse
  | none =>
    obtain ⟨hlen_sf_rf, hfield_tys⟩ := hu_none rfl
    have hwf_ty : Ty.Wf T pc.env.prog (.Tuple sizedFields head none) := by rw [← hr_ty]; exact (TyApp.resolve?_wf pc κ htr hres_f).ty_wf
    have hnode := hShareable.here; rw [ShareableNode.polyWith] at hnode; have hnp_rty := hnode rty' hres_f; rw [hget_p] at hnp_rty
    have hnp_tup : NonPackedTy T (.Tuple sizedFields head none) = true := by rw [← hr_ty]; exact hnp_rty adt hadt rfl hbox_f huc_f (Or.inl ⟨fields, hkind2⟩)
    cases hv_eq : v with
    | tuple vs =>
      dsimp only
      have hlen_fa : fieldApps.length = sizedFields.length := by
        have := (mapM_resolvePoly_getElem_dr { tyArgs := entryTys, constArgs := mConsts', traitArgs := entryTraits } fields rFields hmap).1
        simp only [fieldApps, List.length_map]; omega
      by_cases hlen_vs : vs.length = fieldApps.length
      · have hlen_sf : vs.length = sizedFields.length := by omega
        have h_if : (vs.length == sizedFields.length && vs.length == fieldApps.length) = true := by rw [← hlen_vs, ← hlen_sf, beq_self_eq_true, Bool.and_self]
        rw [h_if]; simp only [↓reduceIte]
        cases hmap_adt : fields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) with
        | ok rFields' =>
          obtain ⟨hlen_rf, hrf_rel⟩ := mapM_rel_of_pointwise_dr (R := fun a b => a.ty = b.ty ∧ a.pointee = b.pointee)
            hmap_adt hmap (fun fid hfid a b ha hb => ⟨(hcongr fid hfid b a hb ha).1.symm, (hcongr fid hfid b a hb ha).2.symm⟩)
          have hlen_sf_rf' : sizedFields.length = rFields'.length := by omega
          have hfield_tys' : ∀ i (hi : i < rFields'.length) (hs : i < sizedFields.length), (sizedFields[i]'hs).2 = (rFields'[i]'hi).ty :=
            fun i hi hs => by rw [(hrf_rel i hi (by omega)).1]; exact hfield_tys i (by omega) hs
          have hstep := hstep_fields vs hv_eq rFields' rTys63 hsub_list hmap_adt sizedFields head hr_ty hfield_tys'
          have hflay : ∀ f ∈ sizedFields, ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal) := by
            obtain ⟨hfw, _⟩ := Ty.wf_tuple_none T pc.env.prog sizedFields head hwf_ty; exact fun f hf => let ⟨_, fsz, fal, hl, _⟩ := hfw f hf; ⟨fsz, fal, hl⟩
          isplit
          · by_cases halign : tupleFieldsAligned T p sizedFields = true
            · simp only [halign, ↓reduceIte]; iintro ⟨%id, %off, #Hm, Hfl, Hgaps⟩
              icases (evalOwnPlaceFieldList_to_raw_bss baseRaw κ p γt aliasFuel fieldApps sizedFields vs hflay hlen_fa hlen_sf (fun i h1 h2 h3 => (hstep i h1 h2 h3).1)) $$
                Hfl with ⟨%bss, ⟨%hbss_len, %hbss_sz⟩, Hraws, Hwand⟩
              icases (live_place_pts_raw_tuple_recombine_bss pc.env p (.own 1) id off sizedFields head hwf_ty halign bss hbss_len hbss_sz) $$
                [Hraws Hgaps] with ⟨%bs, ⟨%hbs_len, %hbs_sub⟩, Hraw⟩; · iframe Hm Hraws Hgaps
              iexists bs; isplitl [Hraw]; · iexact Hraw
              isplitr; · ipureintro; exact hbs_len
              iapply Hwand $$ %bs; ipureintro; exact hbs_sub
            · have halign_f : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr halign
              simp only [halign_f, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%mvs, _, Hpts, _⟩; iexfalso
              ihave %hpa := live_place_pts_tuple_aligned pc.env p (.own 1) (.Tuple mvs) sizedFields head $$ Hpts
              exact absurd (tupleFieldsAligned_of_nonPacked T p sizedFields head hnp_tup hpa) (by simp [halign_f])
          · iintro ⟨%bs, Hraw, %hbs_len, Hrfl⟩
            icases (live_place_pts_raw_aligned pc.env p (.own 1) bs (.Tuple sizedFields head none) head.headSizeAndAlign.1 head.align rfl) $$ Hraw with ⟨⟨_, %hpa, _⟩, Hraw'⟩
            have halign := tupleFieldsAligned_of_nonPacked T p sizedFields head hnp_tup hpa; simp only [halign, ↓reduceIte]
            icases (live_place_pts_raw_tuple_split pc.env p (.own 1) bs sizedFields head hwf_ty halign) $$ Hraw' with ⟨%id, %off, #Hm, _, Hraws, Hgaps⟩
            iexists id, off; isplitr; · iexact Hm
            isplitr [Hgaps]
            · dsimp only [subApps, subTrArgs, fieldApps] at hstep ⊢
              iapply (evalOwnPlaceFieldList_of_raw baseRaw κ p γt bs aliasFuel
                (fields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                  (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))) sizedFields vs hlen_fa hlen_sf
                (fun i h1 h2 h3 => by iintro ⟨Hp, Hr⟩; iapply (hstep i h1 h2 h3).2; iexists _; iframe Hp Hr)); iframe Hraws Hrfl
            · iexact Hgaps
        | error herr =>
          obtain ⟨i, hi_f, err, herr_i⟩ := exists_getElem_error_of_mapM_error_dr hmap_adt
          have hi_fa : i < fieldApps.length := by simpa [fieldApps] using hi_f
          have hfa_i : fieldApps[i]'hi_fa = .poly (fields[i]'hi_f) subApps mConsts' subTrArgs := by simp [fieldApps]
          have hres_err : TyApp.resolve? T pc κ (.poly (fields[i]'hi_f) subApps mConsts' subTrArgs) false 64 = .error err := by
            unfold TyApp.resolve?; rw [hsub_list]; dsimp only [bind, Except.bind]; rw [hsubTrs]; exact herr_i
          have hfl_err := evalOwnPlaceFieldList_poly_error_dr κ (evalTyAppPreds κ) aliasFuel fieldApps p sizedFields γt vs i hi_fa (by omega) (by omega) hfa_i hres_err
          isplit
          · by_cases halign : tupleFieldsAligned T p sizedFields = true
            · simp only [halign, ↓reduceIte]; iintro ⟨%id, %off, _, Hfl, _⟩; iexfalso; iapply hfl_err; iexact Hfl
            · have halign_f : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr halign
              simp only [halign_f, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%mvs, _, Hpts, _⟩; iexfalso
              ihave %hpa := live_place_pts_tuple_aligned pc.env p (.own 1) (.Tuple mvs) sizedFields head $$ Hpts
              exact absurd (tupleFieldsAligned_of_nonPacked T p sizedFields head hnp_tup hpa) (by simp [halign_f])
          · iintro ⟨%bs, _, _, Hrf⟩; iexfalso
            iapply (evalOwnRawBytesFieldList_poly_error_dr baseRaw κ aliasFuel fieldApps sizedFields γt vs bs i hi_fa (by omega) (by omega) hfa_i hres_err); iexact Hrf
      · have h_if_f : (vs.length == sizedFields.length && vs.length == fieldApps.length) = false := by rw [beq_false_of_ne hlen_vs, Bool.and_false]
        rw [h_if_f]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hfalse
    | _ => dsimp only; exact hfalse

private theorem adt_enum_raw_iff_dr (hFuel : BundleFuelStable T pc.bundle)
    (baseRaw : SemTyInterp T GF pc → LLBCThreadId → LLBCVal → List ByteVal → IProp GF) (κ : InstCtx T GF pc SemCtx.empty) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)} {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {variants : List (String × Int × List PolyTyId)}
    (htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst id tyApps cArgs trArgs))
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys) (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hShareable : ShareableApp κ (TyApp.polyWith nst id tyApps cArgs trArgs)) (hget_p : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 = .ok rty')
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs })
    (hbox_f : adt.isBox = false) (huc_f : (adt.isUnsafeCell || adt.isUnsafePinned) = false) (hkind2 : adt.kind = .Enum variants)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat)
    (hstep_fields : ∀ (d : Int) (vs : List LLBCVal) (_hv_eq : v = .variant d vs) (vn : String) (vd : Int) (vFields : List PolyTyId)
      (_hvf : variants.find? (fun (_, vd', _) => vd' == d) = some (vn, vd, vFields)) (rFs' rTys63 : List ResolvedTy),
      let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
      let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
      let vFieldApps := vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
      TyApp.resolveList? T pc κ subApps true 64 = .ok rTys63 →
      vFields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) = .ok rFs' →
      ∀ {vmap} (discTy : IntType) (disc : Discriminator) (size : Size) (align : Align) (var : Variant) (vSized : List (Offset × Ty)) (vHead : TupleHeadLayout),
        rty'.ty = .Enum vmap discTy disc size align → vmap.get d = some var → var.ty = .Tuple vSized vHead none →
        (∀ i (hi : i < rFs'.length) (hs : i < vSized.length), (vSized[i]'hs).2 = (rFs'[i]'hi).ty) →
        ∀ (i : Nat) (hi1 : i < vFieldApps.length) (hi2 : i < vSized.length) (hi3 : i < vs.length),
          evalOwnPlace κ (evalTyAppPreds κ) (vFieldApps[i]'hi1) γt (placeOffset p (vSized[i]'hi2).1) (vs[i]'hi3) aliasFuel ⊣⊢@{IProp GF}
            iprop(∃ b : List ByteVal, live_place_pts_raw T pc.env (placeOffset p (vSized[i]'hi2).1) (.own 1) b (vSized[i]'hi2).2 ∗
              evalOwnRawBytesWith baseRaw κ (vFieldApps[i]'hi1) γt (vs[i]'hi3) b aliasFuel)) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    (match rty'.ty, v with
     | .Enum vmap _ _ size _, .variant d vs =>
       match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
       | some (_, _, vFields), some var =>
         let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
         match var.ty with
         | .Tuple vSized _ none =>
           if vs.length == vSized.length && vs.length == vFieldApps.length then
             if intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized then
               iprop(∃ id off, place_meta T p rty'.ty id off ∗ evalOwnPlaceFieldList κ (evalTyAppPreds κ) vFieldApps p vSized γt vs aliasFuel ∗
                 ([∗list] e ∈ var.tagger.entries, ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗ live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ∗
                 ([∗list] g ∈ complementGaps size (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
                   ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
             else iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗ live_place_pts T pc.env p (.own 1) (.Variant d (.Tuple mvs)) rty'.ty ∗
                 concretizesList κ aliasFuel vFieldApps vs mvs ∗ evalOwnNoAddrList κ (evalTyAppPreds κ) vFieldApps γt vs aliasFuel)
           else iprop(⌜False⌝)
         | _ => iprop(⌜False⌝)
       | _, _ => iprop(⌜False⌝)
     | _, _ => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
      iprop(∃ bs : List ByteVal, live_place_pts_raw T pc.env p (.own 1) bs rty'.ty ∗
        match rty'.ty, v with
        | .Enum vmap _ _ size _, .variant d vs =>
          match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
          | some (_, _, vFields), some var =>
            let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
            match var.ty with
            | .Tuple vSized _ none =>
              if vs.length == vSized.length && vs.length == vFieldApps.length then
                iprop(⌜bs.length = size.bytesNat ∧ ∀ e ∈ var.tagger.entries, tagBytesCheck T e (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)⌝ ∗
                  evalOwnRawBytesFieldListWith baseRaw κ vFieldApps vSized γt vs bs aliasFuel)
              else iprop(⌜False⌝)
            | _ => iprop(⌜False⌝)
          | _, _ => iprop(⌜False⌝)
        | _, _ => iprop(⌜False⌝)) := by
  intro subApps subTrArgs
  have hfalse : iprop(⌜False⌝) ⊣⊢@{IProp GF} iprop(∃ bs : List ByteVal, live_place_pts_raw T pc.env p (.own 1) bs rty'.ty ∗ ⌜False⌝) := by
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%bs, _, %hf⟩; cases hf
  have hsubTrs : TyApp.resolveTraitArgs? T pc κ subTrArgs = .ok rTraits' := resolveTraitArgs?_buildTraitArgs κ htrs hct
  have ⟨htr_ty, htr_tr⟩ := TyApp.traitRefsWf_polyWith.mp htr
  have henv_wf : LLBC.Poly.MonoEnvWf T pc.env.prog { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } :=
    LLBC.Poly.MonoEnvWf.of_empty_parents rfl (TyApp.resolveList?_wf pc κ htr_ty hlist)
      (TyApp.resolveTraitArgs?_wf pc κ htr_tr htrs) (fun _ h => by cases h)
  obtain ⟨rTys63, entryTys, mConsts63, rTraits63, entryTraits, rVariants, vmap, discTy, disc, size, align,
    hforT, hct63, hmap, hcongr, hr_ty, hvar_inv⟩ := resolvePoly?_enum_fields_direct_dr henv_wf henv_nc hget_p hadt hbox_f hkind2 hpoly
  rw [hct] at hct63; cases hct63
  have hsub_list : TyApp.resolveList? T pc κ subApps true 64 = .ok rTys63 := by
    obtain ⟨rSub', hsubEq, hsubL⟩ := forIn_zipIdx_to_resolveList_dr hFuel κ hlist htrs adt nst tArgs 0 [] rTys63 hforT
    simp only [List.nil_append] at hsubEq; subst hsubEq; exact hsubL
  rw [hr_ty] at hfalse ⊢
  have hwf_ty : Ty.Wf T pc.env.prog (.Enum vmap discTy disc size align) := by rw [← hr_ty]; exact (TyApp.resolve?_wf pc κ htr hres_f).ty_wf
  have hnode := hShareable.here; rw [ShareableNode.polyWith] at hnode; have hnp_rty := hnode rty' hres_f; rw [hget_p] at hnp_rty
  have hnp_enum : NonPackedTy T (.Enum vmap discTy disc size align) = true := by rw [← hr_ty]; exact hnp_rty adt hadt rfl hbox_f huc_f (Or.inr ⟨variants, hkind2⟩)
  cases hv_eq : v with
  | variant d vs =>
    dsimp only
    cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
    | none => dsimp only; exact hfalse
    | some vd_res =>
      rcases vd_res with ⟨vn, vd, vFields⟩
      cases hvg : vmap.get d with
      | none => dsimp only; exact hfalse
      | some var =>
        obtain ⟨rFs, hrFs_mem, hmap_rFs⟩ := enum_variants_find_mapM_dr { tyArgs := entryTys, constArgs := mConsts', traitArgs := entryTraits } d vn vd vFields variants rVariants hvf hmap
        obtain ⟨var', vSized', vHead', hvg', hvt', hlen_vs_rf, hfield_tys⟩ := hvar_inv d rFs hrFs_mem
        rw [hvg] at hvg'; cases hvg'; dsimp only; rw [hvt']; dsimp only
        let vFieldApps := vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
        have hlen_fa : vFieldApps.length = vSized'.length := by
          have := (mapM_resolvePoly_getElem_dr { tyArgs := entryTys, constArgs := mConsts', traitArgs := entryTraits } vFields rFs hmap_rFs).1
          simp only [vFieldApps, List.length_map]; omega
        by_cases hlen_vs : vs.length = vFieldApps.length
        · have hlen_vs' : vs.length = vSized'.length := by omega
          have h_if : (vs.length == vSized'.length && vs.length == vFieldApps.length) = true := by rw [← hlen_vs, ← hlen_vs', beq_self_eq_true, Bool.and_self]
          rw [h_if]; simp only [↓reduceIte]
          cases hmap_adt : vFields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) with
          | ok rFs' =>
            have hvf_mem : (vn, vd, vFields) ∈ variants := List.mem_of_find?_eq_some hvf
            obtain ⟨hlen_rfs, hrfs_rel⟩ := mapM_rel_of_pointwise_dr (R := fun a b => a.ty = b.ty ∧ a.pointee = b.pointee)
              hmap_adt hmap_rFs (fun fid hfid a b ha hb => ⟨(hcongr vn vd vFields hvf_mem fid hfid b a hb ha).1.symm, (hcongr vn vd vFields hvf_mem fid hfid b a hb ha).2.symm⟩)
            have hlen_vs_rf' : vSized'.length = rFs'.length := by omega
            have hfield_tys' : ∀ i (hi : i < rFs'.length) (hs : i < vSized'.length), (vSized'[i]'hs).2 = (rFs'[i]'hi).ty :=
              fun i hi hs => by rw [(hrfs_rel i hi (by omega)).1]; exact hfield_tys i (by omega) hs
            have hstep := hstep_fields d vs hv_eq vn vd vFields hvf rFs' rTys63 hsub_list hmap_adt discTy disc size align var vSized' vHead' hr_ty hvg hvt' hfield_tys'
            obtain ⟨hvar_wf, _, _, _, _, _, _⟩ := enum_variant_wf_props T pc.env.prog vmap discTy disc size align hwf_ty d var hvg
            rw [hvt'] at hvar_wf; obtain ⟨hvwf, _⟩ := Ty.wf_tuple_none T pc.env.prog vSized' vHead' hvar_wf
            have hflay : ∀ f ∈ vSized', ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal) := fun f hf => let ⟨_, fsz, fal, hl, _⟩ := hvwf f hf; ⟨fsz, fal, hl⟩
            isplit
            · by_cases hcond : (intervalsDisjoint (tupleFieldIntervals T vSized') (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized') = true
              · simp only [hcond, ↓reduceIte]; simp only [Bool.and_eq_true] at hcond
                iintro ⟨%id, %off, #Hm, Hfl, Htags, Hgaps⟩
                icases (evalOwnPlaceFieldList_to_raw_bss baseRaw κ p γt aliasFuel vFieldApps vSized' vs hflay hlen_fa hlen_vs' (fun i h1 h2 h3 => (hstep i h1 h2 h3).1)) $$
                  Hfl with ⟨%bss, ⟨%hbss_len, %hbss_sz⟩, Hraws, Hwand⟩
                icases (live_place_pts_raw_enum_recombine_bss pc.env p id off d vmap discTy disc size align var vSized' vHead' hwf_ty hvg hvt' hcond.1 hcond.2 bss hbss_len hbss_sz) $$
                  [Hraws Htags Hgaps] with ⟨%bs, ⟨%hbs_len, %hbs_sub, %hbs_tags⟩, Hraw⟩; · iframe Hm Hraws Htags Hgaps
                iexists bs; isplitl [Hraw]; · iexact Hraw
                isplitr; · ipureintro; exact ⟨hbs_len, hbs_tags⟩
                iapply Hwand $$ %bs; ipureintro; exact hbs_sub
              · have hcond_f : (intervalsDisjoint (tupleFieldIntervals T vSized') (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized') = false := Bool.eq_false_iff.mpr hcond
                simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%mvs, _, Hpts, _⟩; iexfalso
                ihave %hpa := live_place_pts_enum_aligned pc.env p (.own 1) (.Variant d (.Tuple mvs)) vmap discTy disc size align $$ Hpts
                exact absurd (enumVariant_splittable_of_nonPacked T p vmap discTy disc size align d var vSized' vHead' hnp_enum hpa hvg hvt') (by simp [hcond_f])
            · iintro ⟨%bs, Hraw, ⟨%hbs_len, %hbs_tags⟩, Hrfl⟩
              icases (live_place_pts_raw_aligned pc.env p (.own 1) bs (.Enum vmap discTy disc size align) size align rfl) $$ Hraw with ⟨⟨_, %hpa, _⟩, Hraw'⟩
              have hcond := enumVariant_splittable_of_nonPacked T p vmap discTy disc size align d var vSized' vHead' hnp_enum hpa hvg hvt'
              simp only [hcond, ↓reduceIte]; simp only [Bool.and_eq_true] at hcond
              icases (live_place_pts_raw_enum_split pc.env p bs d vmap discTy disc size align var vSized' vHead' hwf_ty hvg hvt' hcond.1 hcond.2) $$ Hraw' with
                ⟨%id, %off, #Hm, _, Hraws, Htags_sl, Hgaps⟩
              iexists id, off; isplitr; · iexact Hm
              isplitr [Htags_sl Hgaps]
              · dsimp only [subApps, subTrArgs, vFieldApps] at hstep ⊢
                iapply (evalOwnPlaceFieldList_of_raw baseRaw κ p γt bs aliasFuel
                  (vFields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                    (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))) vSized' vs hlen_fa hlen_vs'
                  (fun i h1 h2 h3 => by iintro ⟨Hp, Hr⟩; iapply (hstep i h1 h2 h3).2; iexists _; iframe Hp Hr)); iframe Hraws Hrfl
              isplitr [Hgaps]
              · iapply (enum_tagger_wrap_dr id off bs var.tagger.entries hbs_tags); iexact Htags_sl
              · iexact Hgaps
          | error err' =>
            obtain ⟨i, hi_f, err'', herr_i⟩ := exists_getElem_error_of_mapM_error_dr hmap_adt
            have hi_fa : i < vFieldApps.length := by simpa [vFieldApps] using hi_f
            have hfa_i : vFieldApps[i]'hi_fa = .poly (vFields[i]'hi_f) subApps mConsts' subTrArgs := by simp [vFieldApps]
            have hres_err : TyApp.resolve? T pc κ (.poly (vFields[i]'hi_f) subApps mConsts' subTrArgs) false 64 = .error err'' := by
              unfold TyApp.resolve?; rw [hsub_list]; dsimp only [bind, Except.bind]; rw [hsubTrs]; exact herr_i
            have hfl_err := evalOwnPlaceFieldList_poly_error_dr κ (evalTyAppPreds κ) aliasFuel vFieldApps p vSized' γt vs i hi_fa (by omega) (by omega) hfa_i hres_err
            isplit
            · by_cases hcond : (intervalsDisjoint (tupleFieldIntervals T vSized') (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized') = true
              · simp only [hcond, ↓reduceIte]; iintro ⟨%id, %off, _, Hfl, _⟩; iexfalso; iapply hfl_err; iexact Hfl
              · have hcond_f : (intervalsDisjoint (tupleFieldIntervals T vSized') (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized') = false := Bool.eq_false_iff.mpr hcond
                simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%mvs, _, Hpts, _⟩; iexfalso
                ihave %hpa := live_place_pts_enum_aligned pc.env p (.own 1) (.Variant d (.Tuple mvs)) vmap discTy disc size align $$ Hpts
                exact absurd (enumVariant_splittable_of_nonPacked T p vmap discTy disc size align d var vSized' vHead' hnp_enum hpa hvg hvt') (by simp [hcond_f])
            · iintro ⟨%bs, _, _, Hrf⟩; iexfalso
              iapply (evalOwnRawBytesFieldList_poly_error_dr baseRaw κ aliasFuel vFieldApps vSized' γt vs bs i hi_fa (by omega) (by omega) hfa_i hres_err); iexact Hrf
        · have h_if_f : (vs.length == vSized'.length && vs.length == vFieldApps.length) = false := by rw [beq_false_of_ne hlen_vs, Bool.and_false]
          rw [h_if_f]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hfalse
  | _ => dsimp only; exact hfalse

mutual
  private theorem evalOwnPlacePoly_raw_iff_with (hFuel : BundleFuelStable T pc.bundle)
      (baseRaw : SemTyInterp T GF pc → LLBCThreadId → LLBCVal → List ByteVal → IProp GF)
      (κ : InstCtx T GF pc SemCtx.empty)
      (hBase : ∀ (I : SemTyInterp T GF pc) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
        InstCtxMem κ I → v.hasOuterLoan = false →
        I.ownPlace γt p v ⊣⊢@{IProp GF}
          iprop(∃ bs : List ByteVal, live_place_pts_raw T pc.env p (.own 1) bs I.resolvedTy.ty ∗ baseRaw I γt v bs))
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
      (rty : ResolvedTy) (htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst id tyApps cArgs trArgs))
      (hnc : TyAppNoCycleStubs (TyApp.polyWith nst id tyApps cArgs trArgs))
      (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) true 64 = .ok rty)
      (hShareable : ShareableApp κ (TyApp.polyWith nst id tyApps cArgs trArgs))
      (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (hno : v.hasOuterLoan = false) (aliasFuel : Nat) :
      evalOwnPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel ⊣⊢@{IProp GF}
        iprop(∃ bs : List ByteVal, live_place_pts_raw T pc.env p (.own 1) bs rty.ty ∗
          evalOwnRawBytesWith baseRaw κ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v bs aliasFuel) := by
    have hfalse : iprop(⌜False⌝) ⊣⊢@{IProp GF} iprop(∃ bs : List ByteVal, live_place_pts_raw T pc.env p (.own 1) bs rty.ty ∗ ⌜False⌝) := by
      isplit
      · iintro %hf; cases hf
      · iintro ⟨%bs, _, %hf⟩; cases hf
    cases hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ =>
      have hopl_err : evalOwnPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel = iprop(⌜False⌝) := by
        rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f]
      have hraw_err : ∀ bs, evalOwnRawBytesWith baseRaw κ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v bs aliasFuel = iprop(⌜False⌝) := fun bs => by
        cases nst <;> ((first | rw [TyApp.polyWith_false, evalOwnRawBytesWith] | rw [TyApp.polyWith_true, evalOwnRawBytesWith]); unfold evalOwnRawBytesPolyWith; rw [hres_f])
      rw [hopl_err]; simp only [hraw_err]; exact hfalse
    | ok rty' =>
      have hr_eq : rty' = rty := by have ht' := TyApp.resolve?_allowPo_mono pc κ hres_f; rw [hres] at ht'; exact (Except.ok.inj ht').symm
      subst hr_eq; have hres_f' := hres_f
      rw [TyApp.resolve?_polyWith pc κ nst id tyApps cArgs trArgs false 64] at hres_f'
      obtain ⟨rTys, hlist, hrest0⟩ := except_bind_ok_dr hres_f'; obtain ⟨rTrs, htrs, hpoly⟩ := except_bind_ok_dr hrest0
      have hpoly' := hpoly; unfold MiniRust.Poly.resolvePoly? at hpoly'; obtain ⟨pty, hget_p, hrest⟩ := except_bind_ok_dr hpoly'
      have htr_poly := TyApp.traitRefsWf_polyWith.mp htr; have hnc_poly := tyAppNoCycleStubs_polyWith.mp hnc
      have hrTys_wf := TyApp.resolveList?_wf pc κ htr_poly.1 hlist; have hrTrs_wf := TyApp.resolveTraitArgs?_wf pc κ htr_poly.2 htrs
      have henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } :=
        LLBC.Poly.MonoEnvAll.of_empty_parents rfl (TyApp.resolveList?_isCycleStub_false κ hnc_poly.1 hlist)
          (TyApp.resolveTraitArgs?_noCycleStubs κ hnc_poly.2 htrs) (fun _ h => by cases h)
      by_cases hv_bot : v = .bot
      · subst hv_bot
        have h1 : evalOwnPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt p .bot aliasFuel =
            live_place_pts_uninit T pc.env p (.own 1) rty'.ty := by
          rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]
        have h2 : ∀ bs, evalOwnRawBytesWith baseRaw κ (TyApp.polyWith nst id tyApps cArgs trArgs) γt .bot bs aliasFuel = iprop(emp) := fun bs => by
          cases nst <;> ((first | rw [TyApp.polyWith_false, evalOwnRawBytesWith] | rw [TyApp.polyWith_true, evalOwnRawBytesWith]); unfold evalOwnRawBytesPolyWith; rw [hres_f, hlist, htrs, hget_p])
        rw [h1]; simp only [h2]; unfold live_place_pts_uninit
        isplit
        · iintro ⟨%bs, Hraw⟩; iexists bs; isplitl [Hraw]; · iexact Hraw
          itrivial
        · iintro ⟨%bs, Hraw, _⟩; iexists bs; iexact Hraw
      · have hne : v ≠ .bot := hv_bot; have hno' : v.hasOuterLoan = false := hno
        have hraw_un : ∀ bs, evalOwnRawBytesWith baseRaw κ (TyApp.polyWith nst id tyApps cArgs trArgs) γt v bs aliasFuel =
            evalOwnRawBytesPolyWith baseRaw κ nst id tyApps cArgs trArgs γt v bs aliasFuel := fun bs => by
          cases nst <;> first | rw [TyApp.polyWith_false, evalOwnRawBytesWith] | rw [TyApp.polyWith_true, evalOwnRawBytesWith]
        by_cases hadt_ty : ∃ declId tArgs cArgs' trArgs', pty = .Adt declId tArgs cArgs' trArgs'
        · rcases hadt_ty with ⟨declId, tArgs, cArgs', trArgs', rfl⟩
          cases hadt : findAdt? pc.bundle declId with
          | error _ =>
            conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]; dsimp only
            clean_outer_loan_dr hno' hne; rw [hadt]; dsimp only
            conv => rhs; arg 1; ext bs; arg 2; rw [hraw_un]; unfold evalOwnRawBytesPolyWith; rw [hres_f, hlist, htrs, hget_p]; dsimp only; tactic => exact match_clean_val_bytes_raw_dr v hno' hne iprop(emp) iprop(⌜False⌝) _
            (conv => rhs; arg 1; ext bs; arg 2; rw [hadt]; dsimp only); exact hfalse
          | ok adt =>
            cases hct : resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
            | error _ =>
              conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]; dsimp only
              clean_outer_loan_dr hno' hne; rw [hadt, hct]; dsimp only
              conv => rhs; arg 1; ext bs; arg 2; rw [hraw_un]; unfold evalOwnRawBytesPolyWith; rw [hres_f, hlist, htrs, hget_p]; dsimp only; tactic => exact match_clean_val_bytes_raw_dr v hno' hne iprop(emp) iprop(⌜False⌝) _
              (conv => rhs; arg 1; ext bs; arg 2; rw [hadt, hct]; dsimp only); exact hfalse
            | ok cr =>
              rcases cr with ⟨mConsts', rTraits'⟩
              let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
              let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
              obtain ⟨hsubTrs, htr_sub, htr_subTrs, hnc_sub, hnc_subTrs⟩ :=
                adt_sub_wf_dr κ nst htrs htr_poly hnc_poly hrTys_wf hrTrs_wf henv_nc hct
              by_cases halias : ∃ inner, adt.kind = .Alias inner
              · rcases halias with ⟨inner, hkind⟩
                conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]; dsimp only
                clean_outer_loan_dr hno' hne; rw [hadt, hct]; dsimp only; rw [hkind]
                conv => rhs; arg 1; ext bs; arg 2; rw [hraw_un]; unfold evalOwnRawBytesPolyWith; rw [hres_f, hlist, htrs, hget_p]; dsimp only; tactic => exact match_clean_val_bytes_raw_dr v hno' hne iprop(emp) iprop(⌜False⌝) _
                conv => rhs; arg 1; ext bs; arg 2; rw [hadt, hct]; dsimp only; rw [hkind]; try dsimp only
                cases aliasFuel with
                | zero => dsimp only; exact hfalse
                | succ af' =>
                  dsimp only
                  by_cases hmid : TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty'
                  · have hmid' : TyApp.resolve? T pc κ (TyApp.polyWith nst inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                        mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) false 64 = .ok rty' := hmid
                    rw [guardAliasResolve_true hmid]; conv => rhs; arg 1; ext bs; arg 2; rw [guardAliasResolve_true hmid']
                    have htr_in : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst inner subApps mConsts' subTrArgs) := by rw [TyApp.traitRefsWf_polyWith]; exact ⟨htr_sub, htr_subTrs⟩
                    have hnc_in : TyAppNoCycleStubs (TyApp.polyWith nst inner subApps mConsts' subTrArgs) := by rw [tyAppNoCycleStubs_polyWith]; exact ⟨hnc_sub, hnc_subTrs⟩
                    exact evalOwnPlace_raw_iff_with hFuel baseRaw κ hBase _ rty' htr_in hnc_in
                      (TyApp.resolve?_allowPo_mono pc κ hmid) (hShareable.step (.adtAlias hget_p hlist htrs hadt hct hkind)) γt p v hno' af'
                  · have hmid' : ¬ TyApp.resolve? T pc κ (TyApp.polyWith nst inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                        mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) false 64 = .ok rty' := hmid
                    rw [guardAliasResolve_false hmid]; (conv => rhs; arg 1; ext bs; arg 2; rw [guardAliasResolve_false hmid']); exact hfalse
              · have hna : ∀ inner, adt.kind ≠ .Alias inner := fun inner h => halias ⟨inner, h⟩
                rw [evalOwnPlace_adt_nonAlias_dr κ (evalTyAppPreds κ) nst hres_f hlist htrs hget_p hadt hct hna γt p v aliasFuel hno' hne]
                simp only [evalOwnRawBytes_adt_nonAlias_dr baseRaw κ nst hres_f hlist htrs hget_p hadt hct hna γt v _ aliasFuel hno' hne]; try dsimp only
                by_cases hbox : adt.isBox = true
                · simp only [hbox, ↓reduceIte]
                  cases tArgs[0]? with
                  | none => dsimp only; exact hfalse
                  | some inner =>
                    let innerApp := TyApp.poly inner tyApps cArgs trArgs
                    cases hv_eq : v with
                    | box p' inner_v =>
                      dsimp only
                      exact raw_factor_box (GF := GF) pc.env p rty'.ty p'
                        (fun bid _ _ => p'.ptr.thin_pointer.provenance = some (bid, ())) (fun _ _ _ => p'.ptr.metadata = none)
                        (fun _ _ _ => p'.aligned = true) (fun _ _ _ => 0 < p'.ptr.thin_pointer.addr)
                        (fun _ _ al => al.isAligned p'.ptr.thin_pointer.addr = true)
                        (fun _ sz al => match TyApp.resolve? T pc κ innerApp false 64 with | .ok irty => irty.ty.layout? T = some (.Sized sz al) | .error _ => False)
                        (fun bid sz al => iprop(stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al ∗ evalOwnPlace κ (evalTyAppPreds κ) innerApp γt p' inner_v 64))
                    | _ => dsimp only; exact hfalse
                · have hbox_f : adt.isBox = false := Bool.eq_false_iff.mpr hbox
                  simp only [hbox_f, Bool.false_eq_true, ↓reduceIte]
                  by_cases huc_adt : (adt.isUnsafeCell || adt.isUnsafePinned) = true
                  · simp only [huc_adt, ↓reduceIte]
                    cases hv_eq : v with
                    | unsafeCell cid bs' =>
                      cases hlay : rty'.ty.layout? T with
                      | none => dsimp only; exact hfalse
                      | some lay =>
                        cases lay with
                        | Sized sz _ =>
                          dsimp only; isplit
                          · iintro ⟨%hlen, Hraw, Hauth, Hpark⟩; iexists bs'; isplitl [Hraw]; · iexact Hraw
                            isplitr; · ipureintro; exact ⟨rfl, hlen⟩
                            iframe Hauth Hpark
                          · iintro ⟨%bs, Hraw, ⟨%hbs, %hlen⟩, Hauth, Hpark⟩; subst hbs; isplitr; · ipureintro; exact hlen
                            iframe Hraw Hauth Hpark
                        | _ => dsimp only; exact hfalse
                    | _ => dsimp only; exact hfalse
                  · have huc_f : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr huc_adt
                    simp only [huc_f, Bool.false_eq_true, ↓reduceIte]
                    cases hkind2 : adt.kind with
                    | Opaque => exact hfalse
                    | Alias inner => exact absurd hkind2 (hna inner)
                    | Union _ => exact raw_factor_ex (GF := GF) pc.env p rty'.ty Value.Union (fun cs => v = .union cs)
                    | Struct fields =>
                      refine adt_struct_raw_iff_dr hFuel baseRaw κ nst htr hres_f hlist htrs hShareable hget_p hpoly hadt hct henv_nc hbox_f huc_f hkind2 γt p v aliasFuel ?_
                      intro vs hv_eq rFields' rTys63 subApps' subTrArgs' fieldApps' hsub_list hmap_adt sizedFields head hr_ty hfield_tys' i hi1 hi2 hi3
                      have hi_f : i < fields.length := by simpa [fieldApps'] using hi1
                      have hlen_m := (mapM_resolvePoly_getElem_dr { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' } fields rFields' hmap_adt)
                      have hi_r : i < rFields'.length := by rw [hlen_m.1]; exact hi_f
                      have hfa_i : fieldApps'[i]'hi1 = .poly (fields[i]'hi_f) subApps mConsts' subTrArgs := by simp only [fieldApps', subApps', subTrArgs', subApps, subTrArgs, List.getElem_map]
                      obtain ⟨hres_fi, htr_fi, hnc_fi⟩ := adt_field_ctx_dr κ nst htr_sub htr_subTrs hnc_sub hnc_subTrs hsubTrs hsub_list hmap_adt i hi_f hi_r
                      have hsh_fi := hShareable.step (.adtStruct hget_p hlist htrs hadt hct rfl hbox_f huc_f hkind2 (List.getElem_mem hi_f))
                      have _hlt : sizeOf (vs[i]'hi3) < sizeOf v := by rw [hv_eq]; exact LLBCVal.mem_tuple_sizeOf_lt (List.getElem_mem hi3)
                      have hno_vi := all_hasOuterLoan_false_of_list (by simpa [hv_eq] using hno') _ (List.getElem_mem hi3)
                      rw [hfa_i, hfield_tys' i hi_r hi2]
                      exact evalOwnPlace_raw_iff_with hFuel baseRaw κ hBase _ (rFields'[i]'hi_r) htr_fi hnc_fi
                        (TyApp.resolve?_allowPo_mono pc κ hres_fi) hsh_fi γt (placeOffset p (sizedFields[i]'hi2).1) (vs[i]'hi3) hno_vi aliasFuel
                    | Enum variants =>
                      refine adt_enum_raw_iff_dr hFuel baseRaw κ nst htr hres_f hlist htrs hShareable hget_p hpoly hadt hct henv_nc hbox_f huc_f hkind2 γt p v aliasFuel ?_
                      intro d vs hv_eq vn vd vFields hvf rFs' rTys63 subApps' subTrArgs' vFieldApps' hsub_list hmap_adt vmap discTy disc size align
                        var vSized vHead hr_ty hvg hvt hfield_tys' i hi1 hi2 hi3
                      have hi_f : i < vFields.length := by simpa [vFieldApps'] using hi1
                      have hlen_m := (mapM_resolvePoly_getElem_dr { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' } vFields rFs' hmap_adt)
                      have hi_r : i < rFs'.length := by rw [hlen_m.1]; exact hi_f
                      have hfa_i : vFieldApps'[i]'hi1 = .poly (vFields[i]'hi_f) subApps mConsts' subTrArgs := by simp only [vFieldApps', subApps', subTrArgs', subApps, subTrArgs, List.getElem_map]
                      obtain ⟨hres_fi, htr_fi, hnc_fi⟩ := adt_field_ctx_dr κ nst htr_sub htr_subTrs hnc_sub hnc_subTrs hsubTrs hsub_list hmap_adt i hi_f hi_r
                      have hsh_fi := hShareable.step (.adtEnum hget_p hlist htrs hadt hct rfl hbox_f huc_f hkind2 (List.mem_of_find?_eq_some hvf) (List.getElem_mem hi_f))
                      have _hlt : sizeOf (vs[i]'hi3) < sizeOf v := by rw [hv_eq]; exact LLBCVal.mem_variant_sizeOf_lt (List.getElem_mem hi3)
                      have hno_vi := all_hasOuterLoan_false_of_list (by simpa [hv_eq] using hno') _ (List.getElem_mem hi3)
                      rw [hfa_i, hfield_tys' i hi_r hi2]
                      exact evalOwnPlace_raw_iff_with hFuel baseRaw κ hBase _ (rFs'[i]'hi_r) htr_fi hnc_fi
                        (TyApp.resolve?_allowPo_mono pc κ hres_fi) hsh_fi γt (placeOffset p (vSized[i]'hi2).1) (vs[i]'hi3) hno_vi aliasFuel
        · conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]
          dsimp only; clean_outer_loan_dr hno' hne
          conv => rhs; arg 1; ext bs; arg 2; rw [hraw_un]; unfold evalOwnRawBytesPolyWith; rw [hres_f, hlist, htrs, hget_p]; dsimp only; tactic => exact match_clean_val_bytes_raw_dr v hno' hne iprop(emp) iprop(⌜False⌝) _
          conv => rhs; arg 1; ext bs; arg 2; dsimp only
          cases hpty : pty with
          | Adt _ _ _ _ => exact absurd ⟨_, _, _, _, hpty⟩ hadt_ty
          | Int it _ => dsimp only; exact raw_factor_ex2 (GF := GF) pc.env p rty'.ty Value.Int (fun n => v = .int n) (fun n => it.canRepresent n = true)
          | Bool => dsimp only; exact raw_factor_ex (GF := GF) pc.env p rty'.ty Value.Bool (fun b => v = .bool b)
          | Char =>
            dsimp only; exact raw_factor_ex2 (GF := GF) pc.env p rty'.ty (fun c : UInt32 => Value.Int (Int.ofNat c.toNat))
              (fun c => v = .char c) (fun c => [(0xD800, 0xE000), (0x110000, 0x100000000)].any (fun (s, e) => s ≤ Int.ofNat c.toNat && Int.ofNat c.toNat < e) = false)
          | RawByte => dsimp only; exact raw_factor_ex (GF := GF) pc.env p rty'.ty (fun b => Value.Union [[b]]) (fun b => v = .rawByte b)
          | FnDef _ => dsimp only; exact raw_factor_pure_pt (GF := GF) pc.env p rty'.ty (.Tuple []) (v = .fnDef)
          | FnPtr _ _ _ _ => dsimp only; exact raw_factor_ex (GF := GF) pc.env p rty'.ty (fun ptr : MrThinPtr => Value.Ptr (ptr.widen none)) (fun ptr => v = .fnPtr ptr)
          | RawPtr _ _ | DynMetadata _ | VTablePtr _ => dsimp only; exact raw_factor_ex (GF := GF) pc.env p rty'.ty Value.Ptr (fun ptr => v = .rawPtr ptr)
          | Never | Str | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ => dsimp only; exact hfalse
          | PtrMetadata _ => dsimp only; exact raw_factor_ex_mv (GF := GF) pc.env p rty'.ty (fun mv => concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv 64)
          | Ref mutbl inner =>
            cases mutbl with
            | Immutable =>
              dsimp only; isplit
              · iintro ⟨%ℓ, %p', %hv, Hpts, Htok⟩
                icases (live_place_pts_raw_factor pc.env p (.Ptr p'.ptr) rty'.ty (iprop(ℓ ↦addr p'))).mp $$ [Hpts Htok] with ⟨%bs, Hraw, %hdec, Hvv, Htok'⟩; · iframe Hpts Htok
                iexists bs; isplitl [Hraw]; · iexact Hraw
                iexists ℓ, p'; isplitr; · ipureintro; exact ⟨hv, hdec⟩
                iframe Hvv Htok'
              · iintro ⟨%bs, Hraw, %ℓ, %p', ⟨%hv, %hdec⟩, Hvv, Htok⟩
                iexists ℓ, p'; isplitr; · ipureintro; exact hv
                iapply (live_place_pts_raw_factor pc.env p (.Ptr p'.ptr) rty'.ty (iprop(ℓ ↦addr p'))).mpr
                iexists bs; isplitl [Hraw]; · iexact Hraw
                isplitr; · ipureintro; exact hdec
                iframe Hvv Htok
            | Mutable =>
              cases hv_eq : v with
              | borrowMut ℓ v_in =>
                dsimp only; exact raw_factor_ex_ptr (GF := GF) pc.env p rty'.ty (fun p' => iprop((ℓ ↦addr p') ∗ evalOwnPlace κ (evalTyAppPreds κ) (.poly inner tyApps cArgs trArgs) γt p' v_in 64))
              | borrowRes ℓ => dsimp only; exact raw_factor_ex_ptr (GF := GF) pc.env p rty'.ty (fun p' => iprop(ℓ ↦addr p'))
              | _ => dsimp only; exact hfalse
          | Box inner _ =>
            let innerApp := TyApp.poly inner tyApps cArgs trArgs
            cases hv_eq : v with
            | box p' inner_v =>
              dsimp only
              exact raw_factor_box (GF := GF) pc.env p rty'.ty p'
                (fun bid _ _ => p'.ptr.thin_pointer.provenance = some (bid, ())) (fun _ _ _ => p'.ptr.metadata = none)
                (fun _ _ _ => p'.aligned = true) (fun _ _ _ => 0 < p'.ptr.thin_pointer.addr)
                (fun _ _ al => al.isAligned p'.ptr.thin_pointer.addr = true)
                (fun _ sz al => match TyApp.resolve? T pc κ innerApp false 64 with | .ok irty => irty.ty.layout? T = some (.Sized sz al) | .error _ => False)
                (fun bid sz al => iprop(stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al ∗ evalOwnPlace κ (evalTyAppPreds κ) innerApp γt p' inner_v 64))
            | _ => dsimp only; exact hfalse
          | Pattern base _ =>
            cases aliasFuel with
            | zero => dsimp only; exact hfalse
            | succ af' =>
              dsimp only; exact raw_factor_ex_mv (GF := GF) pc.env p rty'.ty
                (fun mv => iprop(concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv (af' + 1) ∗
                  evalOwnNoAddr κ (evalTyAppPreds κ) (TyApp.polyWith nst base tyApps cArgs trArgs) γt v af'))
          | Array elem count =>
            obtain ⟨mCount, rElem, elemSz, elemAl, hr_ty, htr_elem, hnc_elem, helem_res_t, hlay_elem, hwf_arr⟩ :=
              resolve_array_inv_dr hFuel κ htr hnc hres_f hlist htrs (by rw [← hpty]; exact hget_p)
            have hstep_elem := hShareable.step (.array (by rw [← hpty]; exact hget_p)); rw [hr_ty] at hfalse ⊢
            cases hv_arr : v with
            | array vs =>
              dsimp only; rw [hlay_elem]
              by_cases hlen : vs.length = mCount.toNat
              · have hlen_b : (vs.length == mCount.toNat) = true := beq_iff_eq.mpr hlen; simp only [hlen_b, ↓reduceIte]
                have hstep_rec : ∀ k w, w ∈ vs →
                    evalOwnPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst elem tyApps cArgs trArgs) γt (placeOffset p ⟨k * elemSz.raw⟩) w aliasFuel ⊣⊢@{IProp GF}
                      iprop(∃ b : List ByteVal, live_place_pts_raw T pc.env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) b rElem.ty ∗
                        evalOwnRawBytesWith baseRaw κ (TyApp.polyWith nst elem tyApps cArgs trArgs) γt w b aliasFuel) := fun k w hw => by
                  have _hlt : sizeOf w < sizeOf v := by rw [hv_arr]; exact LLBCVal.mem_array_sizeOf_lt hw
                  exact evalOwnPlace_raw_iff_with hFuel baseRaw κ hBase _ rElem htr_elem hnc_elem helem_res_t hstep_elem γt
                    (placeOffset p ⟨k * elemSz.raw⟩) w (all_hasOuterLoan_false_of_list (by simpa [hv_arr] using hno') _ hw) aliasFuel
                isplit
                · iintro ⟨%id, %off, #Hm, Helems⟩
                  icases (evalOwnPlaceArrayElems_to_raw_bss baseRaw κ (TyApp.polyWith nst elem tyApps cArgs trArgs) rElem.ty p elemSz elemAl γt aliasFuel
                      hlay_elem 0 vs (fun k w hw => (hstep_rec k w hw).1)) $$ Helems with ⟨%bss, ⟨%hbss_len, %hbss_sz⟩, Hraws, Hwand⟩
                  have hrec_bs := live_place_pts_raw_array_recombine_bss (GF := GF) pc.env p (.own 1) rElem.ty mCount elemSz elemAl id off hwf_arr hlay_elem bss (hbss_len.trans hlen) hbss_sz
                  have hraws0 : (([∗list] i ↦ b ∈ bss, live_place_pts_raw T pc.env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) (.own 1) b rElem.ty) : IProp GF) =
                      ([∗list] i ↦ b ∈ bss, live_place_pts_raw T pc.env (placeOffset p ⟨i * elemSz.raw⟩) (.own 1) b rElem.ty) := by
                    apply BigSepL.bigSepL_eq; intro i b _; simp
                  have hrec_bs' : place_meta T p (rElem.ty.Array mCount) id off ∗
                      ([∗list] i ↦ b ∈ bss, live_place_pts_raw T pc.env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) (.own 1) b rElem.ty) ⊢@{IProp GF}
                      live_place_pts_raw T pc.env p (.own 1) bss.flatten (rElem.ty.Array mCount) := by rw [hraws0]; exact hrec_bs
                  ihave Hraw := hrec_bs' $$ [Hraws]; · iframe Hm Hraws
                  obtain ⟨hfl_len, hfl_sub⟩ := bss_flatten_subslice elemSz.bytesNat bss hbss_sz
                  iexists bss.flatten; isplitl [Hraw]; · iexact Hraw
                  isplitr; · ipureintro; rw [hfl_len, hbss_len, hlen]
                  ihave Hres_arr := Hwand $$ %bss.flatten []
                  · ipureintro; intro i hi; simp only [Nat.zero_add]; exact hfl_sub i hi
                  · iexact Hres_arr
                · iintro ⟨%bs, Hraw, %hlen_bs, Hrelems⟩
                  icases (live_place_pts_raw_array_split pc.env p (.own 1) bs rElem.ty mCount elemSz elemAl hwf_arr hlay_elem) $$ Hraw with ⟨%id, %off, #Hm, _, Hraws⟩
                  iexists id, off; isplitr; · iexact Hm
                  iapply (evalOwnPlaceArrayElems_of_raw baseRaw κ (TyApp.polyWith nst elem tyApps cArgs trArgs) rElem.ty p elemSz γt bs aliasFuel 0 vs
                    (fun k w hw => by iintro ⟨Hp, Hr⟩; iapply (hstep_rec k w hw).2; iexists _; iframe Hp Hr))
                  isplitl [Hraws]
                  · rw [← hlen, ← List.range_eq_range']; iexact Hraws
                  · iexact Hrelems
              · have hlen_f : (vs.length == mCount.toNat) = false := beq_false_of_ne hlen; simp only [hlen_f, Bool.false_eq_true, ↓reduceIte]; exact hfalse
            | _ => dsimp only; exact hfalse
          | TypeVar depth vid =>
            obtain ⟨rfl, a, r0, harg, hty_eq, hatrue, htr_a, hnc_a⟩ := resolve_typeVar_inv_dr κ htr hnc hres_f hlist htrs (by rw [← hpty]; exact hget_p)
            have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by have hm := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg); rw [TyApp.polyWith_sizeOf]; omega
            have ih := evalOwnPlace_raw_iff_with hFuel baseRaw κ hBase a r0 htr_a hnc_a hatrue (hShareable.step (.typeVar (by rw [← hpty]; exact hget_p) harg)) γt p v hno' aliasFuel
            rw [hty_eq] at ih; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
            split
            · rename_i heq; rw [harg] at heq; cases heq
              isplit
              · iintro H; icases ih.mp $$ H with ⟨%bs, Hraw, Hrb⟩; iexists bs; isplitl [Hraw]; · iexact Hraw
                split
                · rename_i h'; rw [harg] at h'; cases h'; iexact Hrb
                · rename_i h'; rw [harg] at h'; cases h'
              · iintro ⟨%bs, Hraw, Hrb⟩
                have hrb_eq : (match harg : tyApps[vid]? with | some a => evalOwnRawBytesWith baseRaw κ a γt v bs aliasFuel | none => iprop(⌜False⌝)) ⊢@{IProp GF}
                    evalOwnRawBytesWith baseRaw κ a γt v bs aliasFuel := by
                  split
                  · rename_i h'; rw [harg] at h'; cases h'; exact .rfl
                  · rename_i h'; rw [harg] at h'; cases h'
                iapply ih.mpr; iexists bs; isplitl [Hraw]; · iexact Hraw
                iapply hrb_eq; iexact Hrb
            · rename_i heq; rw [harg] at heq; cases heq
          | TraitType trId assocId extraTys extraConsts extraTrs =>
            dsimp only
            cases aliasFuel with
            | zero => dsimp only; exact hfalse
            | succ af' =>
              dsimp only
              cases hresTT : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs trId assocId extraTys extraConsts extraTrs nst with
              | none =>
                dsimp only
                by_cases hpure : isPureScalarTy rty'.ty = true
                · simp only [hpure, ↓reduceIte]; exact raw_factor_ex_mv (GF := GF) pc.env p rty'.ty (fun mv => concretizesResolvedTy T pc rty'.ty v mv)
                · have hpure_f : isPureScalarTy rty'.ty = false := Bool.eq_false_iff.mpr hpure; simp only [hpure_f, Bool.false_eq_true, ↓reduceIte]; exact hfalse
              | some a =>
                dsimp only
                have htr_a := resolveTraitTypeApp?_traitRefsWf pc hrTys_wf hrTrs_wf htr_poly.1 htr_poly.2 hresTT
                have hnc_a := resolveTraitTypeApp?_noCycleStubs pc (TyApp.resolveList?_isCycleStub_false κ hnc_poly.1 hlist)
                  (TyApp.resolveTraitArgs?_noCycleStubs κ hnc_poly.2 htrs) hnc_poly.1 hnc_poly.2 hresTT
                have hstep := hShareable.step (.traitType (by rw [hpty] at hget_p; exact hget_p) hlist htrs hresTT)
                isplit
                · iintro ⟨⟨%r_a, %ha, %hty_eq, %hpt_eq⟩, Hopl⟩
                  have ih := evalOwnPlace_raw_iff_with hFuel baseRaw κ hBase a r_a htr_a hnc_a (TyApp.resolve?_allowPo_mono pc κ ha) hstep γt p v hno' af'
                  rw [hty_eq] at ih; icases ih.mp $$ Hopl with ⟨%bs, Hraw, Hrb⟩
                  iexists bs; isplitl [Hraw]; · iexact Hraw
                  isplitr; · ipureintro; exact ⟨r_a, ha, hty_eq, hpt_eq⟩
                  iexact Hrb
                · iintro ⟨%bs, Hraw, ⟨%r_a, %ha, %hty_eq, %hpt_eq⟩, Hrb⟩
                  have ih := evalOwnPlace_raw_iff_with hFuel baseRaw κ hBase a r_a htr_a hnc_a (TyApp.resolve?_allowPo_mono pc κ ha) hstep γt p v hno' af'
                  rw [hty_eq] at ih; isplitr; · ipureintro; exact ⟨r_a, ha, hty_eq, hpt_eq⟩
                  iapply ih.mpr; iexists bs; iframe Hraw Hrb
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals first | (apply Prod.Lex.left; exact _hlt) | (apply Prod.Lex.right; apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  /-- Master byte-factorization theorem for `evalOwnPlace` under `SemCtx.empty` and `ShareableApp`. -/
  theorem evalOwnPlace_raw_iff_with (hFuel : BundleFuelStable T pc.bundle)
      (baseRaw : SemTyInterp T GF pc → LLBCThreadId → LLBCVal → List ByteVal → IProp GF)
      (κ : InstCtx T GF pc SemCtx.empty)
      (hBase : ∀ (I : SemTyInterp T GF pc) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
        InstCtxMem κ I → v.hasOuterLoan = false →
        I.ownPlace γt p v ⊣⊢@{IProp GF} iprop(∃ bs : List ByteVal, live_place_pts_raw T pc.env p (.own 1) bs I.resolvedTy.ty ∗ baseRaw I γt v bs))
      (t : TyApp) (rty : ResolvedTy) (htr : TyApp.TraitRefsWf T pc.env.prog t) (hnc : TyAppNoCycleStubs t)
      (hres : TyApp.resolve? T pc κ t true 64 = .ok rty) (hShareable : ShareableApp κ t)
      (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (hno : v.hasOuterLoan = false) (aliasFuel : Nat) :
      evalOwnPlace κ (evalTyAppPreds κ) t γt p v aliasFuel ⊣⊢@{IProp GF}
        iprop(∃ bs : List ByteVal, live_place_pts_raw T pc.env p (.own 1) bs rty.ty ∗ evalOwnRawBytesWith baseRaw κ t γt v bs aliasFuel) := by
    cases t with
    | base i =>
      unfold TyApp.resolve? at hres; unfold evalOwnPlace
      conv => rhs; arg 1; ext bs; arg 2; rw [evalOwnRawBytesWith.eq_def]; dsimp only
      cases hget : κ.tyArgs[i]? with
      | none => rw [hget] at hres; simp [throw, throwThe, MonadExceptOf.throw] at hres
      | some I =>
        rw [hget] at hres; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hres
        subst hres; exact hBase I γt p v (Or.inl ⟨i, hget⟩) hno
    | assoc c a =>
      unfold TyApp.resolve? at hres; unfold evalOwnPlace
      conv => rhs; arg 1; ext bs; arg 2; rw [evalOwnRawBytesWith.eq_def]; dsimp only
      cases hget : κ.traitArgs[c]?.bind (fun (s : TraitClauseSpec T GF pc) => s.assocSem a) with
      | none => rw [hget] at hres; simp [throw, throwThe, MonadExceptOf.throw] at hres
      | some I =>
        rw [hget] at hres; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hres
        subst hres; exact hBase I γt p v (Or.inr ⟨c, a, hget⟩) hno
    | poly id tyApps cArgs trArgs => exact evalOwnPlacePoly_raw_iff_with hFuel baseRaw κ hBase true id tyApps cArgs trArgs rty htr hnc hres hShareable γt p v hno aliasFuel
    | polyNoTrees id tyApps cArgs trArgs => exact evalOwnPlacePoly_raw_iff_with hFuel baseRaw κ hBase false id tyApps cArgs trArgs rty htr hnc hres hShareable γt p v hno aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by all_goals ((try rename_i ht_rw; try rw [ht_rw]); simp only [TyApp.polyWith, Bool.false_eq_true, ↓reduceIte]; apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega)
end

/-- Polymorphic raw-byte factorization `ownValPlace ↔ ∃ bs, live_place_pts_raw ∗ ownRawBytesWith`
    under `SemCtx.empty`, `ShareablePoly`, and `InstCtxRawOk`. -/
theorem ownValPlace_memcpy_with (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc SemCtx.empty) (hRaw : InstCtxRawOk κ) {pty : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty) (hShareable : ShareablePoly κ pty)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (hno : v.hasOuterLoan = false) :
    ownValPlace κ γt p pty v ⊣⊢@{IProp GF}
      iprop(∃ bs : List ByteVal, live_place_pts_raw T pc.env p (.own 1) bs rty.ty ∗
        ownRawBytesWith hRaw.baseRaw κ γt pty v bs) := by
  have hbase : ∀ (I : SemTyInterp T GF pc) (γt' : LLBCThreadId) (p' : MrPlace) (v' : LLBCVal),
      InstCtxMem κ I → v'.hasOuterLoan = false →
      I.ownPlace γt' p' v' ⊣⊢@{IProp GF}
        iprop(∃ bs : List ByteVal, live_place_pts_raw T pc.env p' (.own 1) bs I.resolvedTy.ty ∗
          hRaw.baseRaw I γt' v' bs) := fun I γt' p' v' hmem hv' => by
    simpa [InstCtxRawOk.baseRaw, hmem] using (hRaw.forBase I hmem).ownPlace_raw_iff γt' p' v' hv'
  unfold ownValPlace ownRawBytesWith; rw [evalTyAppPreds_ownPlace]
  exact evalOwnPlace_raw_iff_with hFuel hRaw.baseRaw κ hbase (TyApp.ofPoly κ pty) rty
    (TyApp.traitRefsWf_ofPoly κ pty) (tyAppNoCycleStubs_ofPoly κ pty)
    (TyApp.resolve?_allowPo_mono pc κ ((TyApp.resolve?_ofPoly pc κ pty false 64).trans hres))
    hShareable γt p v hno 64

/-- Monomorphic raw-byte factorization (`κ.tyArgs = [] ∧ κ.traitArgs = []`) into
    `live_place_pts_raw ∗ ownRawBytes` (covering freeze types, partial `.bot`s, and inline `UnsafeCell`s
    like `Cell<u32>` and `SpinMutex<u32>`). -/
theorem ownValPlace_memcpy (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc SemCtx.empty) (hty : κ.tyArgs = []) (htr : κ.traitArgs = [])
    {pty : PolyTyId} {rty : ResolvedTy} (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hShareable : ShareablePoly κ pty) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) :
    ownValPlace κ γt p pty v ⊣⊢@{IProp GF}
      iprop(∃ bs : List ByteVal, live_place_pts_raw T pc.env p (.own 1) bs rty.ty ∗
        ownRawBytes κ γt pty v bs) := by
  have hbase : ∀ (I : SemTyInterp T GF pc) (γt' : LLBCThreadId) (p' : MrPlace) (v' : LLBCVal),
      InstCtxMem κ I → v'.hasOuterLoan = false →
      I.ownPlace γt' p' v' ⊣⊢@{IProp GF}
        iprop(∃ bs : List ByteVal, live_place_pts_raw T pc.env p' (.own 1) bs I.resolvedTy.ty ∗
          defaultBaseRaw I γt' v' bs) := fun I _ _ _ hmem _ => by
    exfalso; rcases hmem with ⟨i, hi⟩ | ⟨c, a, ha⟩
    · rw [hty] at hi; simp at hi
    · rw [htr] at ha; simp at ha
  unfold ownValPlace ownRawBytes evalOwnRawBytes; rw [evalTyAppPreds_ownPlace]
  exact evalOwnPlace_raw_iff_with hFuel defaultBaseRaw κ hbase (TyApp.ofPoly κ pty) rty
    (TyApp.traitRefsWf_ofPoly κ pty) (tyAppNoCycleStubs_ofPoly κ pty)
    (TyApp.resolve?_allowPo_mono pc κ ((TyApp.resolve?_ofPoly pc κ pty false 64).trans hres))
    hShareable γt p v hno 64

/-- 1-step relocation corollary (polymorphic `InstCtxRawOk`): given `ownRawBytesWith` and
    `live_place_pts_raw` at destination `p'`, reconstruct `ownValPlace κ γt p' pty v`. -/
theorem ownValPlace_of_rawBytes_with (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc SemCtx.empty) (hRaw : InstCtxRawOk κ) {pty : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty) (hShareable : ShareablePoly κ pty)
    (γt : LLBCThreadId) (p' : MrPlace) (v : LLBCVal) (bs : List ByteVal)
    (hno : v.hasOuterLoan = false) :
    live_place_pts_raw T pc.env p' (.own 1) bs rty.ty ∗
      ownRawBytesWith hRaw.baseRaw κ γt pty v bs ⊢@{IProp GF} ownValPlace κ γt p' pty v := by
  iintro ⟨Hraw, Hrb⟩; iapply (ownValPlace_memcpy_with hFuel κ hRaw hres hShareable γt p' v hno).mpr
  iexists bs; iframe Hraw Hrb

/-- 1-step relocation corollary (monomorphic `κ` with `ownRawBytes`): given `ownRawBytes κ γt pty v bs`
    and `live_place_pts_raw T pc.env p' (.own 1) bs rty.ty`, reconstruct `ownValPlace κ γt p' pty v`. -/
theorem ownValPlace_of_rawBytes (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc SemCtx.empty) (hty : κ.tyArgs = []) (htr : κ.traitArgs = [])
    {pty : PolyTyId} {rty : ResolvedTy} (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hShareable : ShareablePoly κ pty) (γt : LLBCThreadId) (p' : MrPlace) (v : LLBCVal)
    (bs : List ByteVal) (hno : v.hasOuterLoan = false) :
    live_place_pts_raw T pc.env p' (.own 1) bs rty.ty ∗
      ownRawBytes κ γt pty v bs ⊢@{IProp GF} ownValPlace κ γt p' pty v := by
  iintro ⟨Hraw, Hrb⟩; iapply (ownValPlace_memcpy hFuel κ hty htr hres hShareable γt p' v hno).mpr
  iexists bs; iframe Hraw Hrb

/-- 1-step raw-byte place-to-place relocation view-shift (`memcpy` / `ptr::copy_nonoverlapping`):
    relocates `ownValPlace κ γt p pty v` to `ownValPlace κ γt p' pty v` given a byte-preserving
    transfer `live_place_pts_raw p bs -∗ |={E}=> live_place_pts_raw p' bs ∗ Q`. -/
theorem ownValPlace_relocate_raw_with (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc SemCtx.empty) (hRaw : InstCtxRawOk κ) {pty : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty) (hShareable : ShareablePoly κ pty)
    (γt : LLBCThreadId) (p p' : MrPlace) (v : LLBCVal) (hno : v.hasOuterLoan = false)
    {E : CoPset} {Q : IProp GF} :
    ownValPlace κ γt p pty v ∗
      (∀ bs : List ByteVal, live_place_pts_raw T pc.env p (.own 1) bs rty.ty -∗
        |={E}=> live_place_pts_raw T pc.env p' (.own 1) bs rty.ty ∗ Q) ⊢@{IProp GF}
      |={E}=> ownValPlace κ γt p' pty v ∗ Q := by
  iintro ⟨Hown, Hmove⟩
  icases (ownValPlace_memcpy_with hFuel κ hRaw hres hShareable γt p v hno).mp $$ Hown with ⟨%bs, Hraw, Hrb⟩
  imod Hmove $$ %bs Hraw with ⟨Hraw', HQ⟩; imodintro; isplitr [HQ]
  · iapply (ownValPlace_of_rawBytes_with hFuel κ hRaw hres hShareable γt p' v bs hno); iframe Hraw' Hrb
  · iexact HQ

/-- Monomorphic 1-step raw-byte place-to-place relocation view-shift (`κ.tyArgs = [] ∧ κ.traitArgs = []`). -/
theorem ownValPlace_relocate_raw (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc SemCtx.empty) (hty : κ.tyArgs = []) (htr : κ.traitArgs = [])
    {pty : PolyTyId} {rty : ResolvedTy} (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hShareable : ShareablePoly κ pty) (γt : LLBCThreadId) (p p' : MrPlace) (v : LLBCVal)
    (hno : v.hasOuterLoan = false) {E : CoPset} {Q : IProp GF} :
    ownValPlace κ γt p pty v ∗
      (∀ bs : List ByteVal, live_place_pts_raw T pc.env p (.own 1) bs rty.ty -∗
        |={E}=> live_place_pts_raw T pc.env p' (.own 1) bs rty.ty ∗ Q) ⊢@{IProp GF}
      |={E}=> ownValPlace κ γt p' pty v ∗ Q := by
  iintro ⟨Hown, Hmove⟩
  icases (ownValPlace_memcpy hFuel κ hty htr hres hShareable γt p v hno).mp $$ Hown with ⟨%bs, Hraw, Hrb⟩
  imod Hmove $$ %bs Hraw with ⟨Hraw', HQ⟩; imodintro; isplitr [HQ]
  · iapply (ownValPlace_of_rawBytes hFuel κ hty htr hres hShareable γt p' v bs hno); iframe Hraw' Hrb
  · iexact HQ

/-- Construct `SemInterpRawOk` automatically for any `evalTyAppSem` over `SemCtx.empty`
    whose context args satisfy `InstCtxRawOk κ`. -/
noncomputable def SemInterpRawOk.of_evalTyAppSem (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)))
    (hSemOwnWf : SemCtxOwnValWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)))
    (hShareWf : SemCtxShareWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)))
    (κ : InstCtx T GF pc SemCtx.empty) (hRaw : InstCtxRawOk κ) {t : TyApp} {rty : ResolvedTy}
    (htr : TyApp.TraitRefsWf T pc.env.prog t) (hnc : TyAppNoCycleStubs t)
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty) (hShareable : ShareableApp κ t) :
    SemInterpRawOk (evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ htr hnc hres hShareable) where
  rawBytes := fun γt v bs => evalOwnRawBytesWith hRaw.baseRaw κ t γt v bs 64
  ownPlace_raw_iff := fun γt p v hno => by
    have hbase : ∀ (I : SemTyInterp T GF pc) (γt' : LLBCThreadId) (p' : MrPlace) (v' : LLBCVal),
        InstCtxMem κ I → v'.hasOuterLoan = false →
        I.ownPlace γt' p' v' ⊣⊢@{IProp GF}
          iprop(∃ bs : List ByteVal, live_place_pts_raw T pc.env p' (.own 1) bs I.resolvedTy.ty ∗
            hRaw.baseRaw I γt' v' bs) := fun I γt' p' v' hmem hv' => by
      simpa [InstCtxRawOk.baseRaw, hmem] using (hRaw.forBase I hmem).ownPlace_raw_iff γt' p' v' hv'
    change (evalTyAppPreds κ t).ownPlace γt p v ⊣⊢ _; rw [evalTyAppPreds_ownPlace]
    exact evalOwnPlace_raw_iff_with hFuel hRaw.baseRaw κ hbase t rty htr hnc
      (TyApp.resolve?_allowPo_mono pc κ hres) hShareable γt p v hno 64

/-- Construct `SemInterpRawOk` automatically for any `evalPolyTySem` over `SemCtx.empty`
    whose context args satisfy `InstCtxRawOk κ`. -/
noncomputable def SemInterpRawOk.of_evalPolyTySem (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)))
    (hSemOwnWf : SemCtxOwnValWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)))
    (hShareWf : SemCtxShareWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)))
    (κ : InstCtx T GF pc SemCtx.empty) (hRaw : InstCtxRawOk κ) {pty : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty) (hShareable : ShareablePoly κ pty) :
    SemInterpRawOk (evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ hres hShareable) :=
  SemInterpRawOk.of_evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ hRaw
    (TyApp.traitRefsWf_ofPoly κ pty) (tyAppNoCycleStubs_ofPoly κ pty)
    ((TyApp.resolve?_ofPoly pc κ pty false 64).trans hres) hShareable

end RawMemcpyAndRelocate

/-! ## Section 5: Place & Frame Deinitialization (`deinit_ownValPlace`, `lupd_deinit_stack_slot`, `deinit_ownHiPlace`) -/

section PlaceDeinit

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem all_hasNoLoans_of_list {vs : List LLBCVal}
    (h : vs.all LLBCVal.hasNoLoans = true) : ∀ w ∈ vs, w.hasNoLoans = true :=
  fun w hw => List.all_eq_true.mp h w hw

private theorem evalOwnPlaceFieldList_deinit (κ : InstCtx T GF pc SemCtx.empty) (p : MrPlace) (γt : LLBCThreadId) (aliasFuel : Nat) :
    ∀ (fieldApps : List TyApp) (sizedFields : List (Offset × Ty)) (vs : List LLBCVal), fieldApps.length = sizedFields.length → vs.length = sizedFields.length →
      (∀ (i : Nat) (hi1 : i < fieldApps.length) (hi2 : i < sizedFields.length) (hi3 : i < vs.length),
        evalOwnPlace κ (evalTyAppPreds κ) (fieldApps[i]'hi1) γt (placeOffset p (sizedFields[i]'hi2).1) (vs[i]'hi3) aliasFuel ⊢@{IProp GF}
          live_place_pts_uninit T pc.env (placeOffset p (sizedFields[i]'hi2).1) (.own 1) (sizedFields[i]'hi2).2) →
      evalOwnPlaceFieldList κ (evalTyAppPreds κ) fieldApps p sizedFields γt vs aliasFuel ⊢@{IProp GF} [∗list] f ∈ sizedFields, live_place_pts_uninit T pc.env (placeOffset p f.1) (.own 1) f.2
  | [], [], [], _, _, _ => by unfold evalOwnPlaceFieldList; rw [BigSepL.bigSepL_nil.to_eq]
  | _ :: _, [], _, h1, _, _ => by simp at h1 | [], _ :: _, _, h1, _, _ => by simp at h1 | _ :: _, _ :: _, [], _, h2, _ => by simp at h2
  | _ :: fts, f :: fs, _ :: vs, h1, h2, hstep => by
    have h0 := hstep 0 (by simp) (by simp) (by simp); simp only [List.getElem_cons_zero] at h0
    have ih := evalOwnPlaceFieldList_deinit κ p γt aliasFuel fts fs vs (by simpa using h1) (by simpa using h2)
      (fun j hj1 hj2 hj3 => hstep (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2) (Nat.succ_lt_succ hj3))
    rw [evalOwnPlaceFieldList.eq_2, BigSepL.bigSepL_cons.to_eq]; iintro ⟨H0, Hrest⟩; isplitl [H0]
    · iapply h0; iexact H0
    · iapply ih; iexact Hrest

private theorem evalOwnPlaceArrayElems_deinit (κ : InstCtx T GF pc SemCtx.empty) (elemApp : TyApp) (elem : Ty) (p : MrPlace) (elemSz : Size) (γt : LLBCThreadId) (aliasFuel : Nat) :
    ∀ (idx : Nat) (vs : List LLBCVal),
      (∀ (k : Nat) (w : LLBCVal), w ∈ vs → evalOwnPlace κ (evalTyAppPreds κ) elemApp γt (placeOffset p ⟨k * elemSz.raw⟩) w aliasFuel ⊢@{IProp GF}
          live_place_pts_uninit T pc.env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) elem) →
      evalOwnPlaceArrayElems κ (evalTyAppPreds κ) elemApp p elemSz idx γt vs aliasFuel ⊢@{IProp GF} [∗list] i ∈ List.range' idx vs.length, live_place_pts_uninit T pc.env (placeOffset p ⟨i * elemSz.raw⟩) (.own 1) elem
  | _, [], _ => by unfold evalOwnPlaceArrayElems; simp only [List.length_nil, List.range'_zero]; rw [BigSepL.bigSepL_nil.to_eq]
  | idx, w :: ws, hstep => by
    have h0 := hstep idx w (by simp)
    have ih := evalOwnPlaceArrayElems_deinit κ elemApp elem p elemSz γt aliasFuel (idx + 1) ws (fun k u hu => hstep k u (by simp [hu]))
    rw [evalOwnPlaceArrayElems.eq_2, List.length_cons, List.range'_succ, BigSepL.bigSepL_cons.to_eq]
    iintro ⟨H0, Hrest⟩; isplitl [H0]
    · iapply h0; iexact H0
    · iapply ih; iexact Hrest

private theorem adt_struct_deinit_dr (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc SemCtx.empty) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)} {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef} {fields : List PolyTyId}
    (htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst id tyApps cArgs trArgs))
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys) (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 = .ok rty')
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs })
    (hbox_f : adt.isBox = false) (hkind2 : adt.kind = .Struct fields) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat)
    (hstep_fields : ∀ (vs : List LLBCVal) (_hv_eq : v = .tuple vs) (rFields' rTys63 : List ResolvedTy),
      let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
      let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
      let fieldApps := fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
      TyApp.resolveList? T pc κ subApps true 64 = .ok rTys63 →
      fields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) = .ok rFields' →
      ∀ (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout), rty'.ty = .Tuple sizedFields head none →
        (∀ i (hi : i < rFields'.length) (hs : i < sizedFields.length), (sizedFields[i]'hs).2 = (rFields'[i]'hi).ty) →
        ∀ (i : Nat) (hi1 : i < fieldApps.length) (hi2 : i < sizedFields.length) (hi3 : i < vs.length),
          evalOwnPlace κ (evalTyAppPreds κ) (fieldApps[i]'hi1) γt (placeOffset p (sizedFields[i]'hi2).1) (vs[i]'hi3) aliasFuel ⊢@{IProp GF}
            live_place_pts_uninit T pc.env (placeOffset p (sizedFields[i]'hi2).1) (.own 1) (sizedFields[i]'hi2).2) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
    (match rty'.ty, v with
     | .Tuple sizedFields head none, .tuple vs =>
       if vs.length == sizedFields.length && vs.length == fieldApps.length then
         if tupleFieldsAligned T p sizedFields then
           iprop(∃ id off, place_meta T p rty'.ty id off ∗ evalOwnPlaceFieldList κ (evalTyAppPreds κ) fieldApps p sizedFields γt vs aliasFuel ∗
             ([∗list] g ∈ tuplePaddingGaps T head sizedFields, ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
         else iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗ live_place_pts T pc.env p (.own 1) (.Tuple mvs) rty'.ty ∗
             concretizesList κ aliasFuel fieldApps vs mvs ∗ evalOwnNoAddrList κ (evalTyAppPreds κ) fieldApps γt vs aliasFuel)
       else iprop(⌜False⌝)
     | _, _ => iprop(⌜False⌝)) ⊢@{IProp GF} live_place_pts_uninit T pc.env p (.own 1) rty'.ty := by
  intro subApps subTrArgs fieldApps
  have hsubTrs : TyApp.resolveTraitArgs? T pc κ subTrArgs = .ok rTraits' := resolveTraitArgs?_buildTraitArgs κ htrs hct
  have ⟨htr_ty, htr_tr⟩ := TyApp.traitRefsWf_polyWith.mp htr
  have henv_wf : LLBC.Poly.MonoEnvWf T pc.env.prog { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } :=
    LLBC.Poly.MonoEnvWf.of_empty_parents rfl (TyApp.resolveList?_wf pc κ htr_ty hlist)
      (TyApp.resolveTraitArgs?_wf pc κ htr_tr htrs) (fun _ h => by cases h)
  obtain ⟨rTys63, entryTys, mConsts63, rTraits63, entryTraits, rFields, sizedFields, head, unsizedField,
    hforT, hct63, hmap, hcongr, hr_ty, hu_none⟩ := resolvePoly?_struct_fields_direct_dr henv_wf henv_nc hget_p hadt hbox_f hkind2 hpoly
  rw [hct] at hct63; cases hct63
  have hsub_list : TyApp.resolveList? T pc κ subApps true 64 = .ok rTys63 := by
    obtain ⟨rSub', hsubEq, hsubL⟩ := forIn_zipIdx_to_resolveList_dr hFuel κ hlist htrs adt nst tArgs 0 [] rTys63 hforT
    simp only [List.nil_append] at hsubEq; subst hsubEq; exact hsubL
  rw [hr_ty]
  cases unsizedField with
  | some _ => dsimp only; exact false_elim_dr _
  | none =>
    obtain ⟨hlen_sf_rf, hfield_tys⟩ := hu_none rfl
    have hwf_ty : Ty.Wf T pc.env.prog (.Tuple sizedFields head none) := by rw [← hr_ty]; exact (TyApp.resolve?_wf pc κ htr hres_f).ty_wf
    cases hv_eq : v with
    | tuple vs =>
      dsimp only
      have hlen_fa : fieldApps.length = sizedFields.length := by
        have := (mapM_resolvePoly_getElem_dr { tyArgs := entryTys, constArgs := mConsts', traitArgs := entryTraits } fields rFields hmap).1
        simp only [fieldApps, List.length_map]; omega
      by_cases hlen_vs : vs.length = fieldApps.length
      · have hlen_sf : vs.length = sizedFields.length := by omega
        have h_if : (vs.length == sizedFields.length && vs.length == fieldApps.length) = true := by rw [← hlen_vs, ← hlen_sf, beq_self_eq_true, Bool.and_self]
        rw [h_if]; simp only [↓reduceIte]
        cases hmap_adt : fields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) with
        | error herr =>
          obtain ⟨i, hi_f, err, herr_i⟩ := exists_getElem_error_of_mapM_error_dr hmap_adt
          have hi_fa : i < fieldApps.length := by simpa [fieldApps] using hi_f
          have hfa_i : fieldApps[i]'hi_fa = .poly (fields[i]'hi_f) subApps mConsts' subTrArgs := by simp [fieldApps]
          have hres_err : TyApp.resolve? T pc κ (.poly (fields[i]'hi_f) subApps mConsts' subTrArgs) false 64 = .error err := by
            unfold TyApp.resolve?; rw [hsub_list]; dsimp only [bind, Except.bind]; rw [hsubTrs]; exact herr_i
          have hfl_err := evalOwnPlaceFieldList_poly_error_dr κ (evalTyAppPreds κ) aliasFuel fieldApps p sizedFields γt vs i hi_fa (by omega) (by omega) hfa_i hres_err
          by_cases halign : tupleFieldsAligned T p sizedFields = true
          · simp only [halign, ↓reduceIte]; iintro ⟨%id, %off, _, Hfl, _⟩; iexfalso; iapply hfl_err; iexact Hfl
          · have halign_f : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr halign
            simp only [halign_f, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%mvs, _, Hpts, _⟩; iapply live_place_pts_to_uninit; iexact Hpts
        | ok rFields' =>
          obtain ⟨hlen_rf, hrf_rel⟩ := mapM_rel_of_pointwise_dr (R := fun a b => a.ty = b.ty ∧ a.pointee = b.pointee)
            hmap_adt hmap (fun fid hfid a b ha hb => ⟨(hcongr fid hfid b a hb ha).1.symm, (hcongr fid hfid b a hb ha).2.symm⟩)
          have hlen_sf_rf' : sizedFields.length = rFields'.length := by omega
          have hfield_tys' : ∀ i (hi : i < rFields'.length) (hs : i < sizedFields.length), (sizedFields[i]'hs).2 = (rFields'[i]'hi).ty :=
            fun i hi hs => by rw [(hrf_rel i hi (by omega)).1]; exact hfield_tys i (by omega) hs
          by_cases halign : tupleFieldsAligned T p sizedFields = true
          · simp only [halign, ↓reduceIte]
            have hstep := hstep_fields vs hv_eq rFields' rTys63 hsub_list hmap_adt sizedFields head hr_ty hfield_tys'
            iintro ⟨%id, %off, #Hm, Hfl, Hgaps⟩
            ihave Hun := (evalOwnPlaceFieldList_deinit κ p γt aliasFuel fieldApps sizedFields vs hlen_fa hlen_sf hstep) $$ Hfl
            iapply (live_place_pts_uninit_tuple_split pc.env p (.own 1) sizedFields head hwf_ty (tupleFieldsAligned_implies p sizedFields halign)).mpr
            iexists id, off; iframe Hm Hun Hgaps
          · have halign_f : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr halign
            simp only [halign_f, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%mvs, _, Hpts, _⟩; iapply live_place_pts_to_uninit; iexact Hpts
      · have h_if_f : (vs.length == sizedFields.length && vs.length == fieldApps.length) = false := by rw [beq_false_of_ne hlen_vs, Bool.and_false]
        rw [h_if_f]; simp only [Bool.false_eq_true, ↓reduceIte]; exact false_elim_dr _
    | _ => dsimp only; exact false_elim_dr _

private theorem adt_enum_deinit_dr (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc SemCtx.empty) (nst : Bool)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)} {rty' : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {variants : List (String × Int × List PolyTyId)}
    (htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst id tyApps cArgs trArgs))
    (hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty')
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys) (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hget_p : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 = .ok rty')
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hct : resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs })
    (hbox_f : adt.isBox = false) (hkind2 : adt.kind = .Enum variants) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat)
    (hstep_fields : ∀ (d : Int) (vs : List LLBCVal) (_hv_eq : v = .variant d vs) (vn : String) (vd : Int) (vFields : List PolyTyId)
      (_hvf : variants.find? (fun (_, vd', _) => vd' == d) = some (vn, vd, vFields)) (rFs' rTys63 : List ResolvedTy),
      let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
      let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
      let vFieldApps := vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
      TyApp.resolveList? T pc κ subApps true 64 = .ok rTys63 →
      vFields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) = .ok rFs' →
      ∀ {vmap} (discTy : IntType) (disc : Discriminator) (size : Size) (align : Align) (var : Variant) (vSized : List (Offset × Ty)) (vHead : TupleHeadLayout),
        rty'.ty = .Enum vmap discTy disc size align → vmap.get d = some var → var.ty = .Tuple vSized vHead none →
        (∀ i (hi : i < rFs'.length) (hs : i < vSized.length), (vSized[i]'hs).2 = (rFs'[i]'hi).ty) →
        ∀ (i : Nat) (hi1 : i < vFieldApps.length) (hi2 : i < vSized.length) (hi3 : i < vs.length),
          evalOwnPlace κ (evalTyAppPreds κ) (vFieldApps[i]'hi1) γt (placeOffset p (vSized[i]'hi2).1) (vs[i]'hi3) aliasFuel ⊢@{IProp GF}
            live_place_pts_uninit T pc.env (placeOffset p (vSized[i]'hi2).1) (.own 1) (vSized[i]'hi2).2) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    (match rty'.ty, v with
     | .Enum vmap _ _ size _, .variant d vs =>
       match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
       | some (_, _, vFields), some var =>
         let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
         match var.ty with
         | .Tuple vSized _ none =>
           if vs.length == vSized.length && vs.length == vFieldApps.length then
             if intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized then
               iprop(∃ id off, place_meta T p rty'.ty id off ∗ evalOwnPlaceFieldList κ (evalTyAppPreds κ) vFieldApps p vSized γt vs aliasFuel ∗
                 ([∗list] e ∈ var.tagger.entries, ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗ live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ∗
                 ([∗list] g ∈ complementGaps size (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
                   ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs))
             else iprop(∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗ live_place_pts T pc.env p (.own 1) (.Variant d (.Tuple mvs)) rty'.ty ∗
                 concretizesList κ aliasFuel vFieldApps vs mvs ∗ evalOwnNoAddrList κ (evalTyAppPreds κ) vFieldApps γt vs aliasFuel)
           else iprop(⌜False⌝)
         | _ => iprop(⌜False⌝)
       | _, _ => iprop(⌜False⌝)
     | _, _ => iprop(⌜False⌝)) ⊢@{IProp GF} live_place_pts_uninit T pc.env p (.own 1) rty'.ty := by
  intro subApps subTrArgs
  have hsubTrs : TyApp.resolveTraitArgs? T pc κ subTrArgs = .ok rTraits' := resolveTraitArgs?_buildTraitArgs κ htrs hct
  have ⟨htr_ty, htr_tr⟩ := TyApp.traitRefsWf_polyWith.mp htr
  have henv_wf : LLBC.Poly.MonoEnvWf T pc.env.prog { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } :=
    LLBC.Poly.MonoEnvWf.of_empty_parents rfl (TyApp.resolveList?_wf pc κ htr_ty hlist)
      (TyApp.resolveTraitArgs?_wf pc κ htr_tr htrs) (fun _ h => by cases h)
  obtain ⟨rTys63, entryTys, mConsts63, rTraits63, entryTraits, rVariants, vmap, discTy, disc, size, align,
    hforT, hct63, hmap, hcongr, hr_ty, hvar_inv⟩ := resolvePoly?_enum_fields_direct_dr henv_wf henv_nc hget_p hadt hbox_f hkind2 hpoly
  rw [hct] at hct63; cases hct63
  have hsub_list : TyApp.resolveList? T pc κ subApps true 64 = .ok rTys63 := by
    obtain ⟨rSub', hsubEq, hsubL⟩ := forIn_zipIdx_to_resolveList_dr hFuel κ hlist htrs adt nst tArgs 0 [] rTys63 hforT
    simp only [List.nil_append] at hsubEq; subst hsubEq; exact hsubL
  rw [hr_ty]
  have hwf_ty : Ty.Wf T pc.env.prog (.Enum vmap discTy disc size align) := by rw [← hr_ty]; exact (TyApp.resolve?_wf pc κ htr hres_f).ty_wf
  cases hv_eq : v with
  | variant d vs =>
    dsimp only
    cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
    | none => dsimp only; exact false_elim_dr _
    | some vd_res =>
      rcases vd_res with ⟨vn, vd, vFields⟩
      cases hvg : vmap.get d with
      | none => dsimp only; exact false_elim_dr _
      | some var =>
        obtain ⟨rFs, hrFs_mem, hmap_rFs⟩ := enum_variants_find_mapM_dr { tyArgs := entryTys, constArgs := mConsts', traitArgs := entryTraits } d vn vd vFields variants rVariants hvf hmap
        obtain ⟨var', vSized', vHead', hvg', hvt', hlen_vs_rf, hfield_tys⟩ := hvar_inv d rFs hrFs_mem
        rw [hvg] at hvg'; cases hvg'; dsimp only; rw [hvt']; dsimp only
        let vFieldApps := vFields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
        have hlen_fa : vFieldApps.length = vSized'.length := by
          have := (mapM_resolvePoly_getElem_dr { tyArgs := entryTys, constArgs := mConsts', traitArgs := entryTraits } vFields rFs hmap_rFs).1
          simp only [vFieldApps, List.length_map]; omega
        by_cases hlen_vs : vs.length = vFieldApps.length
        · have hlen_vs' : vs.length = vSized'.length := by omega
          have h_if : (vs.length == vSized'.length && vs.length == vFieldApps.length) = true := by rw [← hlen_vs, ← hlen_vs', beq_self_eq_true, Bool.and_self]
          rw [h_if]; simp only [↓reduceIte]
          cases hmap_adt : vFields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' }) with
          | error err' =>
            obtain ⟨i, hi_f, err'', herr_i⟩ := exists_getElem_error_of_mapM_error_dr hmap_adt
            have hi_fa : i < vFieldApps.length := by simpa [vFieldApps] using hi_f
            have hfa_i : vFieldApps[i]'hi_fa = .poly (vFields[i]'hi_f) subApps mConsts' subTrArgs := by simp [vFieldApps]
            have hres_err : TyApp.resolve? T pc κ (.poly (vFields[i]'hi_f) subApps mConsts' subTrArgs) false 64 = .error err'' := by
              unfold TyApp.resolve?; rw [hsub_list]; dsimp only [bind, Except.bind]; rw [hsubTrs]; exact herr_i
            have hfl_err := evalOwnPlaceFieldList_poly_error_dr κ (evalTyAppPreds κ) aliasFuel vFieldApps p vSized' γt vs i hi_fa (by omega) (by omega) hfa_i hres_err
            by_cases hcond : (intervalsDisjoint (tupleFieldIntervals T vSized') (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized') = true
            · simp only [hcond, ↓reduceIte]; iintro ⟨%id, %off, _, Hfl, _⟩; iexfalso; iapply hfl_err; iexact Hfl
            · have hcond_f : (intervalsDisjoint (tupleFieldIntervals T vSized') (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized') = false := Bool.eq_false_iff.mpr hcond
              simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%mvs, _, Hpts, _⟩; iapply live_place_pts_to_uninit; iexact Hpts
          | ok rFs' =>
            have hvf_mem : (vn, vd, vFields) ∈ variants := List.mem_of_find?_eq_some hvf
            obtain ⟨hlen_rfs, hrfs_rel⟩ := mapM_rel_of_pointwise_dr (R := fun a b => a.ty = b.ty ∧ a.pointee = b.pointee)
              hmap_adt hmap_rFs (fun fid hfid a b ha hb => ⟨(hcongr vn vd vFields hvf_mem fid hfid b a hb ha).1.symm, (hcongr vn vd vFields hvf_mem fid hfid b a hb ha).2.symm⟩)
            have hlen_vs_rf' : vSized'.length = rFs'.length := by omega
            have hfield_tys' : ∀ i (hi : i < rFs'.length) (hs : i < vSized'.length), (vSized'[i]'hs).2 = (rFs'[i]'hi).ty :=
              fun i hi hs => by rw [(hrfs_rel i hi (by omega)).1]; exact hfield_tys i (by omega) hs
            by_cases hcond : (intervalsDisjoint (tupleFieldIntervals T vSized') (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized') = true
            · simp only [hcond, ↓reduceIte]; simp only [Bool.and_eq_true] at hcond
              have hstep := hstep_fields d vs hv_eq vn vd vFields hvf rFs' rTys63 hsub_list hmap_adt discTy disc size align var vSized' vHead' hr_ty hvg hvt' hfield_tys'
              iintro ⟨%id, %off, #Hm, Hfl, Htags, Hgaps⟩
              ihave Hun := (evalOwnPlaceFieldList_deinit κ p γt aliasFuel vFieldApps vSized' vs hlen_fa hlen_vs' hstep) $$ Hfl
              iapply (live_place_pts_uninit_enum_recombine pc.env p id off d vmap discTy disc size align var vSized' vHead' hwf_ty hvg hvt' hcond.1 hcond.2)
              iframe Hm Hun Htags Hgaps
            · have hcond_f : (intervalsDisjoint (tupleFieldIntervals T vSized') (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized') = false := Bool.eq_false_iff.mpr hcond
              simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%mvs, _, Hpts, _⟩; iapply live_place_pts_to_uninit; iexact Hpts
        · have h_if_f : (vs.length == vSized'.length && vs.length == vFieldApps.length) = false := by rw [beq_false_of_ne hlen_vs, Bool.and_false]
          rw [h_if_f]; simp only [Bool.false_eq_true, ↓reduceIte]; exact false_elim_dr _
  | _ => dsimp only; exact false_elim_dr _

mutual
  private theorem deinit_evalOwnPlacePoly_with
      (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc SemCtx.empty) (hDeinit : InstCtxDeinitOk κ)
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp)) (rty : ResolvedTy)
      (htr : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst id tyApps cArgs trArgs))
      (hnc : TyAppNoCycleStubs (TyApp.polyWith nst id tyApps cArgs trArgs))
      (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) true 64 = .ok rty)
      (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (hno : v.hasNoLoans = true) (aliasFuel : Nat) :
      evalOwnPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst id tyApps cArgs trArgs) γt p v aliasFuel ⊢@{IProp GF}
        live_place_pts_uninit T pc.env p (.own 1) rty.ty := by
    cases hres_f : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ => rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f]; iintro %hf; exact False.elim hf
    | ok rty' =>
      have hr_eq : rty' = rty := by have ht' := TyApp.resolve?_allowPo_mono pc κ hres_f; rw [hres] at ht'; exact (Except.ok.inj ht').symm
      subst hr_eq
      have hres_f' := hres_f; rw [TyApp.resolve?_polyWith pc κ nst id tyApps cArgs trArgs false 64] at hres_f'
      obtain ⟨rTys, hlist, hrest0⟩ := except_bind_ok_dr hres_f'
      obtain ⟨rTrs, htrs, hpoly⟩ := except_bind_ok_dr hrest0
      have hpoly' := hpoly; unfold MiniRust.Poly.resolvePoly? at hpoly'
      obtain ⟨pty, hget_p, hrest⟩ := except_bind_ok_dr hpoly'
      have htr_poly := TyApp.traitRefsWf_polyWith.mp htr; have hnc_poly := tyAppNoCycleStubs_polyWith.mp hnc
      have hrTys_wf := TyApp.resolveList?_wf pc κ htr_poly.1 hlist
      have hrTrs_wf := TyApp.resolveTraitArgs?_wf pc κ htr_poly.2 htrs
      have henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } :=
        LLBC.Poly.MonoEnvAll.of_empty_parents rfl (TyApp.resolveList?_isCycleStub_false κ hnc_poly.1 hlist)
          (TyApp.resolveTraitArgs?_noCycleStubs κ hnc_poly.2 htrs) (fun _ h => by cases h)
      by_cases hv_bot : v = .bot
      · subst hv_bot; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]
      · have hne : v ≠ .bot := hv_bot
        have houter : v.hasOuterLoan = false := LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans hno
        by_cases hadt_ty : ∃ declId tArgs cArgs' trArgs', pty = .Adt declId tArgs cArgs' trArgs'
        · rcases hadt_ty with ⟨declId, tArgs, cArgs', trArgs', rfl⟩
          cases hadt : findAdt? pc.bundle declId with
          | error _ =>
            conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]; dsimp only
            clean_outer_loan_dr houter hne; rw [hadt]; dsimp only; exact false_elim_dr _
          | ok adt =>
            cases hct : resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
            | error _ =>
              conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]; dsimp only
              clean_outer_loan_dr houter hne; rw [hadt, hct]; dsimp only; exact false_elim_dr _
            | ok cr =>
              rcases cr with ⟨mConsts', rTraits'⟩
              let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
              let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
              obtain ⟨hsubTrs, htr_sub, htr_subTrs, hnc_sub, hnc_subTrs⟩ :=
                adt_sub_wf_dr κ nst htrs htr_poly hnc_poly hrTys_wf hrTrs_wf henv_nc hct
              by_cases halias : ∃ inner, adt.kind = .Alias inner
              · rcases halias with ⟨inner, hkind⟩
                conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]; dsimp only
                clean_outer_loan_dr houter hne; rw [hadt, hct]; dsimp only; rw [hkind]
                cases aliasFuel with
                | zero => dsimp only; exact false_elim_dr _
                | succ af' =>
                  dsimp only
                  by_cases hmid : TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrArgs) false 64 = .ok rty'
                  · rw [guardAliasResolve_true hmid]
                    have htr_in : TyApp.TraitRefsWf T pc.env.prog (TyApp.polyWith nst inner subApps mConsts' subTrArgs) := by rw [TyApp.traitRefsWf_polyWith]; exact ⟨htr_sub, htr_subTrs⟩
                    have hnc_in : TyAppNoCycleStubs (TyApp.polyWith nst inner subApps mConsts' subTrArgs) := by rw [tyAppNoCycleStubs_polyWith]; exact ⟨hnc_sub, hnc_subTrs⟩
                    exact deinit_evalOwnPlace_with hFuel κ hDeinit (TyApp.polyWith nst inner subApps mConsts' subTrArgs) rty' htr_in hnc_in
                      (TyApp.resolve?_allowPo_mono pc κ hmid) γt p v hno af'
                  · rw [guardAliasResolve_false hmid]; exact false_elim_dr _
              · have hna : ∀ inner, adt.kind ≠ .Alias inner := fun inner h => halias ⟨inner, h⟩
                rw [evalOwnPlace_adt_nonAlias_dr κ (evalTyAppPreds κ) nst hres_f hlist htrs hget_p hadt hct hna γt p v aliasFuel houter hne]
                dsimp only
                by_cases hbox : adt.isBox = true
                · simp only [hbox, ↓reduceIte]
                  cases tArgs[0]? with
                  | none => dsimp only; exact false_elim_dr _
                  | some _ => cases v with
                    | box _ _ => dsimp only; iintro ⟨%id, %sz, %al, _, Hpts, _, _⟩; iapply live_place_pts_to_uninit; iexact Hpts
                    | _ => dsimp only; exact false_elim_dr _
                · have hbox_f : adt.isBox = false := Bool.eq_false_iff.mpr hbox; simp only [hbox_f, Bool.false_eq_true, ↓reduceIte]
                  by_cases huc_adt : (adt.isUnsafeCell || adt.isUnsafePinned) = true
                  · simp only [huc_adt, ↓reduceIte]
                    cases v with
                    | unsafeCell _ _ => cases rty'.ty.layout? T with
                      | none => dsimp only; exact false_elim_dr _
                      | some lay => cases lay with
                        | Sized _ _ => dsimp only; iintro ⟨_, Hraw, _, _⟩; iapply live_place_pts_raw_to_uninit; iexact Hraw
                        | _ => dsimp only; exact false_elim_dr _
                    | _ => dsimp only; exact false_elim_dr _
                  · have huc_f : (adt.isUnsafeCell || adt.isUnsafePinned) = false := Bool.eq_false_iff.mpr huc_adt; simp only [huc_f, Bool.false_eq_true, ↓reduceIte]
                    cases hkind2 : adt.kind with
                    | Opaque => exact false_elim_dr _
                    | Alias inner => exact absurd hkind2 (hna inner)
                    | Union _ => iintro ⟨%cs, _, Hpts⟩; iapply live_place_pts_to_uninit; iexact Hpts
                    | Struct fields =>
                      refine adt_struct_deinit_dr hFuel κ nst htr hres_f hlist htrs hget_p hpoly hadt hct henv_nc hbox_f hkind2 γt p v aliasFuel ?_
                      intro vs hv_eq rFields' rTys63 subApps' subTrArgs' fieldApps' hsub_list hmap_adt sizedFields head hr_ty hfield_tys' i hi1 hi2 hi3
                      have hi_f : i < fields.length := by simpa [fieldApps'] using hi1
                      have hlen_m := (mapM_resolvePoly_getElem_dr { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' } fields rFields' hmap_adt)
                      have hi_r : i < rFields'.length := by rw [hlen_m.1]; exact hi_f
                      have hfa_i : fieldApps'[i]'hi1 = .poly (fields[i]'hi_f) subApps mConsts' subTrArgs := by simp only [fieldApps', subApps', subTrArgs', subApps, subTrArgs, List.getElem_map]
                      obtain ⟨hres_fi, htr_fi, hnc_fi⟩ := adt_field_ctx_dr κ nst htr_sub htr_subTrs hnc_sub hnc_subTrs hsubTrs hsub_list hmap_adt i hi_f hi_r
                      have _hlt : sizeOf (vs[i]'hi3) < sizeOf v := by rw [hv_eq]; exact LLBCVal.mem_tuple_sizeOf_lt (List.getElem_mem hi3)
                      have hno_vi := all_hasNoLoans_of_list (by simpa [hv_eq] using hno) _ (List.getElem_mem hi3)
                      rw [hfa_i, hfield_tys' i hi_r hi2]
                      exact deinit_evalOwnPlace_with hFuel κ hDeinit _ (rFields'[i]'hi_r) htr_fi hnc_fi (TyApp.resolve?_allowPo_mono pc κ hres_fi) γt
                        (placeOffset p (sizedFields[i]'hi2).1) (vs[i]'hi3) hno_vi aliasFuel
                    | Enum variants =>
                      refine adt_enum_deinit_dr hFuel κ nst htr hres_f hlist htrs hget_p hpoly hadt hct henv_nc hbox_f hkind2 γt p v aliasFuel ?_
                      intro d vs hv_eq vn vd vFields hvf rFs' rTys63 subApps' subTrArgs' vFieldApps' hsub_list hmap_adt vmap discTy disc size align
                        var vSized vHead hr_ty hvg hvt hfield_tys' i hi1 hi2 hi3
                      have hi_f : i < vFields.length := by simpa [vFieldApps'] using hi1
                      have hlen_m := (mapM_resolvePoly_getElem_dr { tyArgs := rTys63, constArgs := mConsts', traitArgs := rTraits' } vFields rFs' hmap_adt)
                      have hi_r : i < rFs'.length := by rw [hlen_m.1]; exact hi_f
                      have hfa_i : vFieldApps'[i]'hi1 = .poly (vFields[i]'hi_f) subApps mConsts' subTrArgs := by simp only [vFieldApps', subApps', subTrArgs', subApps, subTrArgs, List.getElem_map]
                      obtain ⟨hres_fi, htr_fi, hnc_fi⟩ := adt_field_ctx_dr κ nst htr_sub htr_subTrs hnc_sub hnc_subTrs hsubTrs hsub_list hmap_adt i hi_f hi_r
                      have _hlt : sizeOf (vs[i]'hi3) < sizeOf v := by rw [hv_eq]; exact LLBCVal.mem_variant_sizeOf_lt (List.getElem_mem hi3)
                      have hno_vi := all_hasNoLoans_of_list (by simpa [hv_eq] using hno) _ (List.getElem_mem hi3)
                      rw [hfa_i, hfield_tys' i hi_r hi2]
                      exact deinit_evalOwnPlace_with hFuel κ hDeinit _ (rFs'[i]'hi_r) htr_fi hnc_fi (TyApp.resolve?_allowPo_mono pc κ hres_fi) γt
                        (placeOffset p (vSized[i]'hi2).1) (vs[i]'hi3) hno_vi aliasFuel
        · conv => lhs; rw [evalOwnPlace_polyWith (aliasFuel := _)]; unfold evalOwnPlacePoly; rw [hres_f, hlist, htrs, hget_p]
          dsimp only; clean_outer_loan_dr houter hne
          cases hpty : pty with
          | Int _ _ | Bool | Char | RawByte | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ =>
            dsimp only; iintro ⟨%x, _, Hpts⟩; iapply live_place_pts_to_uninit; iexact Hpts
          | FnDef _ => dsimp only; iintro ⟨_, Hpts⟩; iapply live_place_pts_to_uninit; iexact Hpts
          | Never | Str | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ => dsimp only; iintro %hf; exact False.elim hf
          | PtrMetadata _ => dsimp only; iintro ⟨%mv, Hpts, _⟩; iapply live_place_pts_to_uninit; iexact Hpts
          | Ref mutbl _ => cases mutbl with
            | Immutable => dsimp only; iintro ⟨%ℓ, %p', _, Hpts, _⟩; iapply live_place_pts_to_uninit; iexact Hpts
            | Mutable => cases v with
              | borrowMut _ _ => dsimp only; iintro ⟨%p', Hpts, _, _⟩; iapply live_place_pts_to_uninit; iexact Hpts
              | borrowRes _ => dsimp only; iintro ⟨%p', Hpts, _⟩; iapply live_place_pts_to_uninit; iexact Hpts
              | _ => dsimp only; iintro %hf; exact False.elim hf
          | Box _ _ => cases v with
            | box _ _ => dsimp only; iintro ⟨%bid, %sz, %al, _, Hpts, _, _⟩; iapply live_place_pts_to_uninit; iexact Hpts
            | _ => dsimp only; iintro %hf; exact False.elim hf
          | Pattern _ _ => cases aliasFuel with
            | zero => dsimp only; iintro %hf; exact False.elim hf
            | succ _ => dsimp only; iintro ⟨%mv, Hpts, _, _⟩; iapply live_place_pts_to_uninit; iexact Hpts
          | Array elem count =>
            obtain ⟨mCount, rElem, elemSz, elemAl, hr_ty, htr_elem, hnc_elem, helem_res_t, hlay_elem, hwf_arr⟩ :=
              resolve_array_inv_dr hFuel κ htr hnc hres_f hlist htrs (by rw [← hpty]; exact hget_p)
            rw [hr_ty]
            cases hv_arr : v with
            | array vs =>
              dsimp only; rw [hlay_elem]
              by_cases hlen : vs.length = mCount.toNat
              · have hlen_b : (vs.length == mCount.toNat) = true := beq_iff_eq.mpr hlen; simp only [hlen_b, ↓reduceIte]
                have hstep_rec : ∀ k w, w ∈ vs →
                    evalOwnPlace κ (evalTyAppPreds κ) (TyApp.polyWith nst elem tyApps cArgs trArgs) γt (placeOffset p ⟨k * elemSz.raw⟩) w aliasFuel ⊢@{IProp GF}
                      live_place_pts_uninit T pc.env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) rElem.ty := fun k w hw => by
                  have _hlt : sizeOf w < sizeOf v := by rw [hv_arr]; exact LLBCVal.mem_array_sizeOf_lt hw
                  exact deinit_evalOwnPlace_with hFuel κ hDeinit (TyApp.polyWith nst elem tyApps cArgs trArgs) rElem htr_elem hnc_elem helem_res_t
                    γt (placeOffset p ⟨k * elemSz.raw⟩) w (all_hasNoLoans_of_list (by simpa [hv_arr] using hno) _ hw) aliasFuel
                iintro ⟨%id, %off, #Hm, Helems⟩
                ihave Hun := (evalOwnPlaceArrayElems_deinit κ (TyApp.polyWith nst elem tyApps cArgs trArgs) rElem.ty p elemSz γt aliasFuel 0 vs hstep_rec) $$ Helems
                iapply (live_place_pts_uninit_array_split pc.env p (.own 1) rElem.ty mCount elemSz elemAl hwf_arr hlay_elem).mpr
                iexists id, off; isplitr; · iexact Hm
                rw [← hlen, ← List.range_eq_range']; iexact Hun
              · have hlen_f : (vs.length == mCount.toNat) = false := beq_false_of_ne hlen; simp only [hlen_f, Bool.false_eq_true, ↓reduceIte]; iintro %hf; exact False.elim hf
            | _ => dsimp only; iintro %hf; exact False.elim hf
          | TypeVar depth vid =>
            obtain ⟨rfl, a, r0, harg, hty_eq, hatrue, htr_a, hnc_a⟩ := resolve_typeVar_inv_dr κ htr hnc hres_f hlist htrs (by rw [← hpty]; exact hget_p)
            have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by have hm := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg); rw [TyApp.polyWith_sizeOf]; omega
            have ih := deinit_evalOwnPlace_with hFuel κ hDeinit a r0 htr_a hnc_a hatrue γt p v hno aliasFuel
            rw [hty_eq] at ih; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
            split
            · rename_i heq; rw [harg] at heq; cases heq; exact ih
            · rename_i heq; rw [harg] at heq; cases heq
          | TraitType trId assocId extraTys extraConsts extraTrs =>
            dsimp only
            cases aliasFuel with
            | zero => dsimp only; iintro %hf; exact False.elim hf
            | succ af' =>
              cases hresTT : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs trId assocId extraTys extraConsts extraTrs nst with
              | none =>
                dsimp only
                by_cases hpure : isPureScalarTy rty'.ty = true
                · simp only [hpure, ↓reduceIte]; iintro ⟨%mv, Hpts, _⟩; iapply live_place_pts_to_uninit; iexact Hpts
                · have hpure_f : isPureScalarTy rty'.ty = false := Bool.eq_false_iff.mpr hpure; simp only [hpure_f, Bool.false_eq_true, ↓reduceIte]; iintro %hf; exact False.elim hf
              | some a =>
                have htr_a := resolveTraitTypeApp?_traitRefsWf pc hrTys_wf hrTrs_wf htr_poly.1 htr_poly.2 hresTT
                have hnc_a := resolveTraitTypeApp?_noCycleStubs pc (TyApp.resolveList?_isCycleStub_false κ hnc_poly.1 hlist)
                  (TyApp.resolveTraitArgs?_noCycleStubs κ hnc_poly.2 htrs) hnc_poly.1 hnc_poly.2 hresTT
                iintro ⟨⟨%r_a, %ha, %hty_eq, _⟩, Hopl⟩
                have ih := deinit_evalOwnPlace_with hFuel κ hDeinit a r_a htr_a hnc_a (TyApp.resolve?_allowPo_mono pc κ ha) γt p v hno af'
                rw [hty_eq] at ih; iapply ih; iexact Hopl
          | Adt _ _ _ _ => exact absurd ⟨_, _, _, _, hpty⟩ hadt_ty
  termination_by (sizeOf v, aliasFuel, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals first | (apply Prod.Lex.left; exact _hlt) | (apply Prod.Lex.right; apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; exact _hlt)

  /-- Deinitialize `evalOwnPlace` into `live_place_pts_uninit` for any `v.hasNoLoans = true`
      under `SemCtx.empty` and `InstCtxDeinitOk κ` (no `ShareableApp` needed). -/
  theorem deinit_evalOwnPlace_with
      (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc SemCtx.empty) (hDeinit : InstCtxDeinitOk κ)
      (t : TyApp) (rty : ResolvedTy) (htr : TyApp.TraitRefsWf T pc.env.prog t) (hnc : TyAppNoCycleStubs t)
      (hres : TyApp.resolve? T pc κ t true 64 = .ok rty)
      (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (hno : v.hasNoLoans = true) (aliasFuel : Nat) :
      evalOwnPlace κ (evalTyAppPreds κ) t γt p v aliasFuel ⊢@{IProp GF} live_place_pts_uninit T pc.env p (.own 1) rty.ty := by
    cases t with
    | base i =>
      unfold TyApp.resolve? at hres; unfold evalOwnPlace
      cases hget : κ.tyArgs[i]? with
      | none => rw [hget] at hres; simp [throw, throwThe, MonadExceptOf.throw] at hres
      | some I =>
        rw [hget] at hres; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hres
        subst hres; exact (hDeinit I (Or.inl ⟨i, hget⟩)).ownPlace_deinit γt p v hno
    | assoc c a =>
      unfold TyApp.resolve? at hres; unfold evalOwnPlace
      cases hget : κ.traitArgs[c]?.bind (fun (s : TraitClauseSpec T GF pc) => s.assocSem a) with
      | none => rw [hget] at hres; simp [throw, throwThe, MonadExceptOf.throw] at hres
      | some I =>
        rw [hget] at hres; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hres
        subst hres; exact (hDeinit I (Or.inr ⟨c, a, hget⟩)).ownPlace_deinit γt p v hno
    | poly id tyApps cArgs trArgs => exact deinit_evalOwnPlacePoly_with hFuel κ hDeinit true id tyApps cArgs trArgs rty htr hnc hres γt p v hno aliasFuel
    | polyNoTrees id tyApps cArgs trArgs => exact deinit_evalOwnPlacePoly_with hFuel κ hDeinit false id tyApps cArgs trArgs rty htr hnc hres γt p v hno aliasFuel
  termination_by (sizeOf v, aliasFuel, sizeOf t, 1)
  decreasing_by all_goals ((try rename_i ht_rw; try rw [ht_rw]); simp only [TyApp.polyWith, Bool.false_eq_true, ↓reduceIte]; apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega)
end

/-- Polymorphic place deinitialization (`ownValPlace ⊢ live_place_pts_uninit`) under
    `SemCtx.empty`, `InstCtxDeinitOk κ`, and `v.hasNoLoans = true` (covering partially-moved `.bot`s). -/
theorem deinit_ownValPlace (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc SemCtx.empty) (hDeinit : InstCtxDeinitOk κ)
    {pty : PolyTyId} {rty : ResolvedTy} (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (hno : v.hasNoLoans = true) :
    ownValPlace κ γt p pty v ⊢@{IProp GF} live_place_pts_uninit T pc.env p (.own 1) rty.ty := by
  unfold ownValPlace; rw [evalTyAppPreds_ownPlace]
  exact deinit_evalOwnPlace_with hFuel κ hDeinit (TyApp.ofPoly κ pty) rty (TyApp.traitRefsWf_ofPoly κ pty)
    (tyAppNoCycleStubs_ofPoly κ pty) (TyApp.resolve?_allowPo_mono pc κ ((TyApp.resolve?_ofPoly pc κ pty false 64).trans hres)) γt p v hno 64

/-- Monomorphic place deinitialization (`κ.tyArgs = [] ∧ κ.traitArgs = []`). -/
theorem deinit_ownValPlace_mono (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc SemCtx.empty) (hty : κ.tyArgs = []) (htr : κ.traitArgs = [])
    {pty : PolyTyId} {rty : ResolvedTy} (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (hno : v.hasNoLoans = true) :
    ownValPlace κ γt p pty v ⊢@{IProp GF} live_place_pts_uninit T pc.env p (.own 1) rty.ty :=
  deinit_ownValPlace hFuel κ (InstCtxDeinitOk.empty κ hty htr) hres γt p v hno

/-- `InstCtxRawOk` specialization of `deinit_ownValPlace`. -/
theorem deinit_ownValPlace_of_rawOk (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc SemCtx.empty) (hRaw : InstCtxRawOk κ) {pty : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (hno : v.hasNoLoans = true) :
    ownValPlace κ γt p pty v ⊢@{IProp GF} live_place_pts_uninit T pc.env p (.own 1) rty.ty :=
  deinit_ownValPlace hFuel κ hRaw.toDeinitOk hres γt p v hno

/-- Construct `SemInterpDeinitOk` for any `evalTyAppSem` over `SemCtx.empty` with `InstCtxDeinitOk κ`. -/
theorem SemInterpDeinitOk.of_evalTyAppSem (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)))
    (hSemOwnWf : SemCtxOwnValWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)))
    (hShareWf : SemCtxShareWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)))
    (κ : InstCtx T GF pc SemCtx.empty) (hDeinit : InstCtxDeinitOk κ) {t : TyApp} {rty : ResolvedTy}
    (htr : TyApp.TraitRefsWf T pc.env.prog t) (hnc : TyAppNoCycleStubs t)
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty) (hShareable : ShareableApp κ t) :
    SemInterpDeinitOk (evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ htr hnc hres hShareable) where
  ownPlace_deinit γt p v hno := by
    change (evalTyAppPreds κ t).ownPlace γt p v ⊢ _; rw [evalTyAppPreds_ownPlace]
    exact deinit_evalOwnPlace_with hFuel κ hDeinit t rty htr hnc (TyApp.resolve?_allowPo_mono pc κ hres) γt p v hno 64

/-- Construct `SemInterpDeinitOk` for any `evalPolyTySem` over `SemCtx.empty` with `InstCtxDeinitOk κ`. -/
theorem SemInterpDeinitOk.of_evalPolyTySem (hFuel : BundleFuelStable T pc.bundle)
    (hSemPredsWf : SemCtxPredsWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)))
    (hSemOwnWf : SemCtxOwnValWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)))
    (hShareWf : SemCtxShareWf (SemCtx.empty (T := T) (GF := GF) (pc := pc)))
    (κ : InstCtx T GF pc SemCtx.empty) (hDeinit : InstCtxDeinitOk κ) {pty : PolyTyId} {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty) (hShareable : ShareablePoly κ pty) :
    SemInterpDeinitOk (evalPolyTySem hFuel hSemPredsWf hSemOwnWf hShareWf κ hres hShareable) :=
  SemInterpDeinitOk.of_evalTyAppSem hFuel hSemPredsWf hSemOwnWf hShareWf κ hDeinit
    (TyApp.traitRefsWf_ofPoly κ pty) (tyAppNoCycleStubs_ofPoly κ pty) ((TyApp.resolve?_ofPoly pc κ pty false 64).trans hres) hShareable

/-- Exact characterization of fully-deinitialized (`.bot`) place ownership. -/
theorem ownValPlace_bot_iff_uninit {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {pty : PolyTyId} {rty : ResolvedTy} (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (γt : LLBCThreadId) (p : MrPlace) (hsized : rty.pointee.layout.isSized = true) :
    ownValPlace κ γt p pty .bot ⊣⊢@{IProp GF} live_place_pts_uninit T pc.env p (.own 1) rty.ty := by
  unfold ownValPlace; exact evalTyAppPreds_ownPlace_bot κ ((TyApp.resolve?_ofPoly pc κ pty false 64).trans hres) γt p hsized

/-- 0-step `LUpd1` deinitialization of stack slot `(.alloc id)` in `LLBCFrame` down to `.bot`
    (replacing any `v.hasNoLoans = true`, e.g. partial moves or scalars, with `.bot`). -/
theorem lupd_deinit_stack_slot_to_bot (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc SemCtx.empty) (hDeinit : InstCtxDeinitOk κ)
    (γt : LLBCThreadId) (γf : GName) {E F : CoPset} (id : AllocId) (pty : PolyTyId) (v : LLBCVal) (hno : v.hasNoLoans = true) :
    locOwn (GF := GF) γf (.alloc id) pty v ⊢@{IProp GF} LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty .bot) := by
  iintro Hown; iapply (lupd_loc_update κ γt γf (.alloc id) pty v .bot) $$ Hown; unfold locCells
  iintro ⟨%ba, %sz, %al, %rty, ⟨%hres, %hlay⟩, Htok, Hval⟩
  have hwf := TyApp.resolve?_wf pc κ (TyApp.traitRefsWf_ofPoly κ pty) ((TyApp.resolve?_ofPoly pc κ pty false 64).trans hres)
  have hsized : rty.pointee.layout.isSized = true := by
    have hl := hwf.layout_eq; rw [hlay] at hl; have hpeq : rty.pointee.layout = .Sized sz al := (Option.some.inj hl).symm; rw [hpeq]; rfl
  iexists ba, sz, al, rty; isplitr; · ipureintro; exact ⟨hres, hlay⟩
  isplitl [Htok]; · iexact Htok
  iapply (ownValPlace_bot_iff_uninit κ hres γt (stackPlace id ba) hsized).mpr
  iapply (deinit_ownValPlace hFuel κ hDeinit hres γt (stackPlace id ba) v hno); iexact Hval

/-- Monomorphic `LUpd1` stack-slot deinitialization to `.bot` (`κ.tyArgs = [] ∧ κ.traitArgs = []`). -/
theorem lupd_deinit_stack_slot_to_bot_mono (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc SemCtx.empty) (hty : κ.tyArgs = []) (htr : κ.traitArgs = [])
    (γt : LLBCThreadId) (γf : GName) {E F : CoPset} (id : AllocId) (pty : PolyTyId) (v : LLBCVal) (hno : v.hasNoLoans = true) :
    locOwn (GF := GF) γf (.alloc id) pty v ⊢@{IProp GF} LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty .bot) :=
  lupd_deinit_stack_slot_to_bot hFuel κ (InstCtxDeinitOk.empty κ hty htr) γt γf id pty v hno

/-- End-to-end 0-step `StorageDead` / stack-slot deinitialization & unregistration inside `LUpd1`:
    given `locOwn γf (.alloc id) pty v` with `v.hasNoLoans = true` (possibly containing `.bot`s),
    deinitializes `ownValPlace`, unregisters `(.alloc id)` from `LLBCFrame`, and yields
    `stackSlotTok ∗ live_place_pts_uninit` ready for MiniRust `deinit` / stack free. -/
theorem lupd_deinit_stack_slot (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc SemCtx.empty) (hDeinit : InstCtxDeinitOk κ)
    (γt : LLBCThreadId) (γf : GName) {E F : CoPset} (id : AllocId) (pty : PolyTyId) (v : LLBCVal) (hno : v.hasNoLoans = true) :
    locOwn (GF := GF) γf (.alloc id) pty v ⊢@{IProp GF} LUpd1 κ γt γf E F
        iprop(∃ (baseAddr : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜κ.resolvePoly? pty false 64 = .ok rty ∧ rty.ty.layout? T = some (.Sized sz al)⌝ ∗
          stackSlotTok T id .Stack baseAddr sz al ∗ live_place_pts_uninit T pc.env (stackPlace id baseAddr) (.own 1) rty.ty) := by
  iintro Hown; ihave Hupd1 := lupd_deinit_stack_slot_to_bot hFuel κ hDeinit γt γf (E := E) (F := F) id pty v hno $$ Hown
  iapply (LUpd_bind κ γt γf) $$ Hupd1; iintro Hbot; iapply (lupd_loc_free_stack κ γt γf id pty) $$ Hbot

/-- Monomorphic `lupd_deinit_stack_slot` (`κ.tyArgs = [] ∧ κ.traitArgs = []`). -/
theorem lupd_deinit_stack_slot_mono (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc SemCtx.empty) (hty : κ.tyArgs = []) (htr : κ.traitArgs = [])
    (γt : LLBCThreadId) (γf : GName) {E F : CoPset} (id : AllocId) (pty : PolyTyId) (v : LLBCVal) (hno : v.hasNoLoans = true) :
    locOwn (GF := GF) γf (.alloc id) pty v ⊢@{IProp GF} LUpd1 κ γt γf E F
        iprop(∃ (baseAddr : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜κ.resolvePoly? pty false 64 = .ok rty ∧ rty.ty.layout? T = some (.Sized sz al)⌝ ∗
          stackSlotTok T id .Stack baseAddr sz al ∗ live_place_pts_uninit T pc.env (stackPlace id baseAddr) (.own 1) rty.ty) :=
  lupd_deinit_stack_slot hFuel κ (InstCtxDeinitOk.empty κ hty htr) γt γf id pty v hno

/-- Deinitialize any sized Layer-2 `H.ownHiPlace γt p a v` into `live_place_pts_uninit`
    (consuming the linear `H.ownRel` + `H.semInterp.ownPlace`). -/
theorem deinit_ownHiPlace {Eff : _root_.ITree.Effect.{0}} (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p : MrPlace) (a : H.HiTy) (v : LLBCVal)
    (hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true) :
    H.ownHiPlace γt p a v ⊢@{IProp GF} live_place_pts_uninit T pc.env p (.own 1) H.semInterp.resolvedTy.ty := by
  iintro Hown; icases H.hi_load_val_hiPlace γt p a v hsized $$ Hown with ⟨%mv, Hpts, _, _⟩
  iapply live_place_pts_to_uninit; iexact Hpts

/-- `TermInst.dropNoop` specialization for `[HiPureDrop H]`:
    combines `H.dropItree a = pure ()` with deinitialization to `live_place_pts_uninit`. -/
theorem deinit_ownHiPlace_pureDrop {Eff : _root_.ITree.Effect.{0}} (H : HiTyRel T GF Eff pc) [hd : HiPureDrop H]
    (γt : LLBCThreadId) (p : MrPlace) (a : H.HiTy) (v : LLBCVal) (hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true) :
    H.ownHiPlace γt p a v ⊢@{IProp GF} ⌜H.dropItree a = pure ()⌝ ∗ live_place_pts_uninit T pc.env p (.own 1) H.semInterp.resolvedTy.ty := by
  iintro Hown; isplitr; · ipureintro; exact hd.dropItree_eq a
  iapply (deinit_ownHiPlace H γt p a v hsized) $$ Hown

end PlaceDeinit

end Aeneas.HiRel
